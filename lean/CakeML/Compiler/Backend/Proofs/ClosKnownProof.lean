import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.Proofs.ClosKnownProps
import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Compiler.Backend.Proofs.ClosOpProof
import CakeML.Compiler.Backend.Proofs.ClosLetopProof
import CakeML.Compiler.Backend.Proofs.ClosTicksProof
import CakeML.Compiler.Backend.Proofs.ClosFvsProof
import CakeML.Prelude.BagExtra
import CakeML.Aux.M10PartB.ChangedGlobals
import CakeML.Aux.M10PartB.KnownStruct
import CakeML.Aux.M10PartB.KnownApprox

open Classical
noncomputable section
namespace clos_knownProof
open HOL closLang closSem closProps backend_common backendProps clos_known
set_option maxHeartbeats 4000000

abbrev G := spt val_approx
/- HOL4: Overload fvs_compile = clos_fvs$compile -/
abbrev fvs_compile := clos_fvs.compile
/- HOL4: Definition first_n_exps_def:
  first_n_exps co n = GENLIST (FST o SND o co) n -/
def first_n_exps {α β γ : Type} (co : Nat → α × β × γ) (n : Nat) := GENLIST (fun i => (co i).2.1) n
/- HOL4: Definition unique_set_globals_def:
  unique_set_globals es co <=>
    !n. BAG_ALL_DISTINCT (elist_globals (es ++ FLAT (first_n_exps co n))) -/
def unique_set_globals {α β : Type} (es : List exp) (co : Nat → α × List exp × β) :=
  ∀ n, BAG_ALL_DISTINCT (elist_globals (es ++ (first_n_exps co n).flatten))
mutual
/- HOL4: Definition val_approx_sgc_free_def:
  (val_approx_sgc_free (ClosNoInline m n) <=> T) /\
  (val_approx_sgc_free (Clos m n e s) <=> set_globals e = {||}) /\
  (val_approx_sgc_free (Tuple tag vas) <=> EVERY val_approx_sgc_free vas) /\
  (val_approx_sgc_free _ <=> T) -/
def Aux.all (P : exp → Prop) : val_approx → Prop
  | .Clos _ _ e _ => P e
  | .Tuple _ xs => Aux.alls P xs
  | _ => True
/- HOL4: EVERY val_approx_sgc_free vas -/
def Aux.alls (P : exp → Prop) : List val_approx → Prop
  | [] => True
  | x::xs => Aux.all P x ∧ Aux.alls P xs
end
/- HOL4: Definition val_approx_sgc_free_def:
  (val_approx_sgc_free (ClosNoInline m n) <=> T) /\
  (val_approx_sgc_free (Clos m n e s) <=> set_globals e = {||}) /\
  (val_approx_sgc_free (Tuple tag vas) <=> EVERY val_approx_sgc_free vas) /\
  (val_approx_sgc_free _ <=> T) -/
def val_approx_sgc_free  := Aux.all (fun e => set_globals e = EMPTY_BAG)
/- HOL4: Definition globals_approx_sgc_free_def:
  globals_approx_sgc_free g <=>
  !n a. lookup n g = SOME a ==> val_approx_sgc_free a -/
def globals_approx_sgc_free (g : G) :=
  ∀ i a, sptree.lookup i g = some a → val_approx_sgc_free a
mutual
/- HOL4: Inductive val_approx_val:
  (!v. val_approx_val Other v) /\
  (!i. val_approx_val (Int i) (Number i)) /\
  (!tg vas vs.
     LIST_REL val_approx_val vas vs ==>
     val_approx_val (Tuple tg vas) (Block tg vs)) /\
  (!m n env b. val_approx_val (ClosNoInline m n) (Closure (SOME m) [] env n b)) /\
  (!m n env base fs j.
     m = base + 2*j /\ j < LENGTH fs /\ n = FST (EL j fs) ==>
     val_approx_val (ClosNoInline m n) (Recclosure (SOME base) [] env fs j)) /\
  (!m n b s env. val_approx_val (Clos m n b s) (Closure (SOME m) [] env n b)) -/
inductive val_approx_val : val_approx → v → Prop where
  | other (x) : val_approx_val .Other x
  | int (i) : val_approx_val (.Int i) (.Number i)
  | tuple (t) {xs ys} : Aux.apxs xs ys → val_approx_val (.Tuple t xs) (.Block t ys)
  | noinline (m n env b) : val_approx_val (.ClosNoInline m n) (.Closure (some m) [] env n b)
  | recursive (base env) (fs : List (Nat × exp)) (i : Nat) : i < fs.length →
      val_approx_val (.ClosNoInline (base+2*i) (EL i fs).1) (.Recclosure (some base) [] env fs i)
  | clos (m n b s env) : val_approx_val (.Clos m n b s) (.Closure (some m) [] env n b)
/- HOL4: LIST_REL val_approx_val vas vs -/
inductive Aux.apxs : List val_approx → List v → Prop where
  | nil : Aux.apxs [] []
  | cons {x xs y ys} : val_approx_val x y → Aux.apxs xs ys → Aux.apxs (x::xs) (y::ys)
end
/- HOL4: Definition state_globals_approx_def:
  state_globals_approx s g <=>
    !k v a.
      get_global k s.globals = SOME (SOME v) /\ lookup k g = SOME a ==> val_approx_val a v -/
def state_globals_approx {κ φ : Type} (s : state κ φ) (g : G) :=
  ∀ k x a, get_global k s.globals = some (some x) ∧ sptree.lookup k g = some a → val_approx_val a x
/- HOL4: Definition mapped_globals_def:
  mapped_globals g =
    { i | ∃v. get_global i g = SOME (SOME v) } -/
def mapped_globals {α : Type} (g : List (Option α)) : set Nat := fun i => ∃ x, get_global i g = some (some x)
/- HOL4: Definition mglobals_extend_def:
  mglobals_extend g1 mgs g2 ⇔
     mapped_globals g2 ⊆ mapped_globals g1 ∪ mgs ∧
     ∀k v. get_global k g2 = SOME (SOME v) ∧ k ∉ mgs ⇒
           get_global k g1 = SOME (SOME v) -/
def mglobals_extend {α : Type} (x : List (Option α)) (ms : set Nat) (y : List (Option α)) :=
  SUBSET (mapped_globals y) (UNION (mapped_globals x) ms) ∧
  ∀ k a, get_global k y = some (some a) ∧ k ∉ ms → get_global k x = some (some a)
/- HOL4: Definition fv_max_def:
  fv_max n xs = !v. fv v xs ==> v < n -/
def fv_max (n : Nat) (xs : List exp) := ∀ i, fv i xs → i < n
/- HOL4: Definition gapprox_disjoint_def:
  gapprox_disjoint g xs <=> DISJOINT (domain g) (SET_OF_BAG (elist_globals xs)) -/
def gapprox_disjoint {α : Type} (g : spt α) (xs : List exp) :=
  DISJOINT (sptree.domain g) (SET_OF_BAG (elist_globals xs))
/- HOL4: Definition oracle_gapprox_disjoint_def:
  oracle_gapprox_disjoint g co <=> !n. gapprox_disjoint g (FST (SND (co n))) -/
def oracle_gapprox_disjoint {α β γ δ : Type} (g : spt α) (co : β → γ × List exp × δ) :=
  ∀ n, gapprox_disjoint g (co n).2.1
/- HOL4: Definition loptrel_def:
  loptrel fv numargs lopt1 lopt2 ⇔
     lopt2 = lopt1 ∨
     lopt1 = NONE ∧
     case (fv,lopt2) of
       | (Closure (SOME loc1) ae _ n bod, SOME loc2) =>
            loc1 = loc2 ∧ n = numargs ∧ ae = []
       | (Recclosure (SOME loc1) ae _ fns i, SOME loc2) =>
         i < LENGTH fns ∧ loc2 = loc1 + 2 * i ∧ numargs = FST (EL i fns) ∧
         ae = []
       | _ => F -/
def loptrel (x : v) (a : Nat) (l r : Option Nat) :=
  r = l ∨ l = none ∧ match x,r with
  | .Closure (some p) xs _ n _,some q => p = q ∧ n = a ∧ xs = []
  | .Recclosure (some p) xs _ fs i,some q =>
    i < fs.length ∧ q = p+2*i ∧ a = (EL i fs).1 ∧ xs = []
  | _,_ => False
/- HOL4: Definition every_var_def:
  (every_var P Empty = T) /\
  (every_var P (Var v) <=> P v) /\
  (every_var P (Shift k d) <=> every_var (\v. k <= v ==> P (v - k)) d) /\
  (every_var P (Union d1 d2) <=> every_var P d1 /\ every_var P d2) -/
def every_var (P : Nat → Prop) : db_vars.db_var_set → Prop
  | .Empty => True
  | .Var v => P v
  | .Shift k d => every_var (fun v => k ≤ v → P (v-k)) d
  | .Union a b => every_var P a ∧ every_var P b
/- HOL4: Definition oracle_gapprox_subspt_def:
  oracle_gapprox_subspt co <=>
    !n. subspt (FST (FST (co n))) (FST (FST (co (SUC n)))) -/
def oracle_gapprox_subspt {α β γ : Type} (co : Nat → (spt α × β) × γ) :=
  ∀ n, sptree.subspt (co n).1.1 (co (n+1)).1.1
/- HOL4: Definition oracle_state_sgc_free_def:
  oracle_state_sgc_free co = !n. globals_approx_sgc_free (FST (FST (co n))) -/
def oracle_state_sgc_free {α β γ : Type} (co : α → (G × β) × γ) := ∀ n, globals_approx_sgc_free (co n).1.1
/- HOL4: Definition next_g_def:
  next_g (s:(val_approx num_map#'c,'ffi) closSem$state) =
    FST (FST (s.compile_oracle 0n)) -/
def next_g {κ φ : Type} (s : state (G × κ) φ) := (s.compile_oracle 0).1.1
/- HOL4: Definition mglobals_disjoint_def:
  mglobals_disjoint s xs <=> DISJOINT (mapped_globals s) (SET_OF_BAG (elist_globals xs)) -/
def mglobals_disjoint {α : Type} (s : List (Option α)) (xs : List exp) :=
  DISJOINT (mapped_globals s) (SET_OF_BAG (elist_globals xs))
/- HOL4: Definition gapprox_extend_def:
  gapprox_extend g1 gd g2 <=>
    !i. i ∈ domain g2 ∧ (i ∈ domain g1 ==> lookup i g2 ≠ lookup i g1) ==>
        i ∈ gd -/
def gapprox_extend {α : Type} (g : spt α) (gd : set Nat) (h : spt α) :=
  ∀ i, i ∈ sptree.domain h ∧ (i ∈ sptree.domain g → sptree.lookup i h ≠ sptree.lookup i g) → i ∈ gd
/- HOL4: Definition exp_rel_def:
  exp_rel c aenv g' e1 e2 <=>
    ?g0 g apx k.
      subspt g g' /\
      EVERY val_approx_sgc_free aenv /\
      globals_approx_sgc_free g0 /\
      known (c with inline_factor := k) [e1] aenv g0 = ([(e2, apx)], g) -/
def exp_rel (c : config) (vs : List val_approx) (h : G) (x y : exp) :=
  ∃ g₀ g a k, sptree.subspt g h ∧ EVERY val_approx_sgc_free vs ∧ globals_approx_sgc_free g₀ ∧
    known { c with inline_factor := k } [x] vs g₀ = ([(y,a)],g)
/- HOL4: Definition f_rel_def:
  f_rel c aenv g (n1, e1) (n2, e2) <=>
     n1 = n2 /\ exp_rel c (REPLICATE n1 Other ++ aenv) g e1 e2 -/
def f_rel (c : config) (vs : List val_approx) (g : G) (x y : Nat × exp) :=
  x.1 = y.1 ∧ exp_rel c (List.replicate x.1 Other ++ vs) g x.2 y.2
mutual
/- HOL4: Definition v_rel_def:
  (v_rel c g (Number i) v <=> v = Number i) /\
  (v_rel c g (Word64 w) v <=> v = Word64 w) /\
  (v_rel c g (ByteVector ws) v <=> v = ByteVector ws) /\
  (v_rel c g (RefPtr b n) v <=> v = RefPtr b n) /\
  (v_rel c g (Block n xs) v <=>
     ?ys. v = Block n ys /\ LIST_REL (v_rel c g) xs ys) /\
  (v_rel c g (Closure loc_opt args1 env1 num_args e1) v <=>
     every_Fn_vs_NONE [e1] /\
     ?aenv env1a env1b args2 env2a env2b e2.
       if env1 = env1a ++ env1b then
       fv_max (num_args + LENGTH env1a) [e1] /\
       LIST_REL (v_rel c g) args1 args2 /\
       LIST_REL (v_rel c g) env1a env2a /\
       LIST_REL val_approx_val aenv env1a /\
       exp_rel c (REPLICATE num_args Other ++ aenv) g e1 e2 /\
       v = Closure loc_opt args2 (env2a ++ env2b) num_args e2 else F) /\
  (v_rel c g (Recclosure loc_opt args1 env1 funs1 i) v <=>
     EVERY (\(n, e). every_Fn_vs_NONE [e]) funs1 /\
     let clos = case loc_opt of
                  | NONE => REPLICATE (LENGTH funs1) Other
                  | SOME loc => clos_gen_noinline loc 0 funs1
     in ?aenv env1a env1b args2 env2a env2b funs2.
       if env1 = env1a ++ env1b then
       EVERY (\(num_args, exp). fv_max (num_args + LENGTH funs1 + LENGTH env1a) [exp]) funs1 /\
       LIST_REL (v_rel c g) args1 args2 /\
       LIST_REL (v_rel c g) env1a env2a /\
       LIST_REL val_approx_val aenv env1a /\
       LIST_REL (f_rel c (clos ++ aenv) g) funs1 funs2 /\
       v = Recclosure loc_opt args2 (env2a ++ env2b) funs2 i else F) -/
inductive v_rel (c : config) (g : G) : v → v → Prop where
  | num (i) : v_rel c g (.Number i) (.Number i)
  | word (w) : v_rel c g (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs c g xs ys → v_rel c g (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel c g (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel c g (.RefPtr b n) (.RefPtr b n)
  | closure {x y a xs ys} {es fs : List v} (p n u w) :
      every_Fn_vs_NONE [x] → fv_max (n+es.length) [x] → Aux.vs c g xs ys → Aux.vs c g es fs →
      LIST_REL val_approx_val a es → exp_rel c (List.replicate n Other ++ a) g x y →
      v_rel c g (.Closure p xs (es++u) n x) (.Closure p ys (fs++w) n y)
  | recclosure {a xs ys} {es fs : List v} {ms ns : List (Nat × exp)} (p : Option Nat) (i u w) :
      EVERY (fun z => every_Fn_vs_NONE [z.2]) ms →
      EVERY (fun z => fv_max (z.1+ms.length+es.length) [z.2]) ms →
      Aux.vs c g xs ys → Aux.vs c g es fs → LIST_REL val_approx_val a es →
      LIST_REL (f_rel c (((p.map fun l => clos_gen_noinline l 0 ms).getD (List.replicate ms.length Other)) ++ a) g) ms ns →
      v_rel c g (.Recclosure p xs (es++u) ms i) (.Recclosure p ys (fs++w) ns i)
/- HOL4: LIST_REL (v_rel c g) -/
inductive Aux.vs (c : config) (g : G) : List v → List v → Prop where
  | nil : Aux.vs c g [] []
  | cons {x y xs ys} : v_rel c g x y → Aux.vs c g xs ys → Aux.vs c g (x::xs) (y::ys)
end
/- HOL4: Definition v_rel_app_def:
  (v_rel_app c g (Number i) v args1 <=> v_rel c g (Number i) v) /\
  (v_rel_app c g (Word64 w) v args1 <=> v_rel c g (Word64 w) v) /\
  (v_rel_app c g (ByteVector ws) v args1 <=> v_rel c g (ByteVector ws) v) /\
  (v_rel_app c g (RefPtr b n) v args1 <=> v_rel c g (RefPtr b n) v) /\
  (v_rel_app c g (Block n xs) v args1 <=> v_rel c g (Block n xs) v) /\
  (v_rel_app c g (Closure loc_opt pargs1 env1 num_args e1) v args1 <=>
     every_Fn_vs_NONE [e1] /\
     ?aenv env1a env1b pargs2 env2a env2b e2 aargs.
       env1 = env1a ++ env1b /\
       fv_max (num_args + LENGTH env1a) [e1] /\
       LIST_REL (v_rel c g) pargs1 pargs2 /\
       LIST_REL (v_rel c g) env1a env2a /\
       LIST_REL val_approx_val aenv env1a /\
       (case args1 of
         | NONE => aargs = REPLICATE num_args Other
         | SOME args1' => LIST_REL val_approx_val aargs args1' /\
                          pargs1 = []) /\
       exp_rel c (aargs ++ aenv) g e1 e2 /\
       v = Closure loc_opt pargs2 (env2a ++ env2b) num_args e2) /\
  (v_rel_app c g (Recclosure loc_opt pargs1 env1 funs1 i) v args1 <=>
     v_rel c g (Recclosure loc_opt pargs1 env1 funs1 i) v) -/
def v_rel_app (c : config) (g : G) (x y : v) (args : Option (List v)) :=
  match x with
  | .Closure p xs env n b =>
    every_Fn_vs_NONE [b] ∧ ∃ (a : List val_approx) (es e ys fs f : List v) (d : exp) (aa : List val_approx),
      env = es ++ e ∧ fv_max (n+List.length es) [b] ∧ LIST_REL (v_rel c g) xs ys ∧
      LIST_REL (v_rel c g) es fs ∧ LIST_REL val_approx_val a es ∧
      (match args with
       | none => aa = List.replicate n Other
       | some vs => LIST_REL val_approx_val aa vs ∧ xs = []) ∧
      exp_rel c (aa++a) g b d ∧ y = closSem.Closure p ys (fs++f) n d
  | _ => v_rel c g x y
/- HOL4: Inductive ref_rel:
  (!bs. ref_rel c g (ByteArray bs) (ByteArray bs)) /\
  (!xs ys.
    LIST_REL (v_rel c g) xs ys ==>
    ref_rel c g (ValueArray xs) (ValueArray ys)) /\
  (!m v w.
    v_rel c g v w ==>
      ref_rel c g (Thunk m v) (Thunk m w)) -/
inductive ref_rel (c : config) (g : G) : ref v → ref v → Prop where
  | bytes (bs) : ref_rel c g (.ByteArray bs) (.ByteArray bs)
  | array {xs ys} : LIST_REL (v_rel c g) xs ys → ref_rel c g (.ValueArray xs) (.ValueArray ys)
  | thunk {x y} (m) : v_rel c g x y → ref_rel c g (.Thunk m x) (.Thunk m y)
/- HOL4: Definition state_rel_def:
  state_rel c g (s:(val_approx num_map#'c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) /\
    (!n. fv_max 0 (FST (SND (s.compile_oracle n)))) /\
    s.code = FEMPTY /\ t.code = FEMPTY /\
    s.clock = t.clock /\ s.ffi = t.ffi /\ s.max_app = t.max_app /\
    LIST_REL (OPTREL (v_rel c g)) s.globals t.globals /\
    fmap_rel (ref_rel c g) s.refs t.refs /\
    s.compile = state_cc (compile_inc c) t.compile  /\
    t.compile_oracle = state_co (compile_inc c) s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (c : config) (g : G) (s : state (G × κ) φ) (t : state κ φ) :=
  (∀ n, (s.compile_oracle n).2.2 = []) ∧ (∀ n, fv_max 0 (s.compile_oracle n).2.1) ∧
  s.code = FEMPTY ∧ t.code = FEMPTY ∧ s.clock = t.clock ∧ s.ffi = t.ffi ∧ s.max_app = t.max_app ∧
  LIST_REL (OPTREL (v_rel c g)) s.globals t.globals ∧ fmap_rel (ref_rel c g) s.refs t.refs ∧
  s.compile = state_cc (compile_inc c) t.compile ∧ t.compile_oracle = state_co (compile_inc c) s.compile_oracle ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle
/- HOL4: Definition co_every_Fn_vs_NONE_def:
  co_every_Fn_vs_NONE co =
    !n exps aux. SND (co n) = (exps, aux) ==>
      every_Fn_vs_NONE exps /\
      every_Fn_vs_NONE (MAP (FST o SND o SND) aux) -/
def co_every_Fn_vs_NONE {α β γ δ ε : Type} (co : α → β × List exp × List (γ × δ × exp × ε)) :=
  ∀ n xs a, (co n).2 = (xs,a) → every_Fn_vs_NONE xs ∧ every_Fn_vs_NONE (a.map (fun z => z.2.2.1))
/- HOL4: Definition state_oracle_mglobals_disjoint_def:
  state_oracle_mglobals_disjoint s <=> !n. mglobals_disjoint s.globals (FST (SND (s.compile_oracle n))) -/
def state_oracle_mglobals_disjoint {κ φ : Type} (s : state κ φ) :=
  ∀ n, mglobals_disjoint s.globals (s.compile_oracle n).2.1
/- HOL4: Definition syntax_ok_def:
  syntax_ok xs ⇔
    every_Fn_vs_NONE xs /\
    BAG_ALL_DISTINCT (elist_globals xs) /\
    EVERY esgc_free xs -/
def syntax_ok (xs : List exp) := every_Fn_vs_NONE xs ∧ BAG_ALL_DISTINCT (elist_globals xs) ∧ EVERY esgc_free xs
/- HOL4: Definition syntax_oracle_ok_def:
  syntax_oracle_ok c xs co conf ⇔
    syntax_ok xs /\
    is_state_oracle (compile_inc c) (pure_co ^fvs_inc o co) /\
    conf = FST (FST (co 0)) /\
    oracle_monotonic (SET_OF_BAG o elist_globals o FST o SND) (<)
      (SET_OF_BAG (elist_globals xs)) co /\
    (!n. syntax_ok (FST (SND (co n))) /\ SND (SND (co n)) = []) -/
def syntax_oracle_ok {α : Type} (c : config) (xs : List exp) (co : clos_co (G × α)) (conf : G) :=
  syntax_ok xs ∧ is_state_oracle (compile_inc c) (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ co) ∧
  conf = (co 0).1.1 ∧ oracle_monotonic (fun z => SET_OF_BAG (elist_globals z.2.1)) (· < ·)
    (SET_OF_BAG (elist_globals xs)) co ∧ ∀ n, syntax_ok (co n).2.1 ∧ (co n).2.2 = []
/- HOL4: Definition known_cc_def:
  known_cc known_conf cc =
    (case known_conf of
     | SOME kcfg =>
       (pure_cc clos_fvs$compile_inc
         (state_cc (compile_inc kcfg)
           (pure_cc clos_ticks$compile_inc
             (pure_cc clos_letop$compile_inc
               (cc:'b clos_cc):'b clos_cc):'b clos_cc)))
     | NONE      => state_cc (CURRY I) cc :(val_approx num_map # 'b) clos_cc) -/
def known_cc {κ : Type} (kc : Option config) (cc : clos_cc κ) : clos_cc (G × κ) :=
  match kc with
  | some c => pure_cc (clos_fvs.compile_inc : clos_prog → clos_prog)
    (state_cc (compile_inc c) (pure_cc (clos_ticks.compile_inc : clos_prog → clos_prog) (pure_cc clos_letop.compile_inc cc)))
  | none => state_cc Prod.mk cc
/- HOL4: Definition known_co_def:
  known_co known_conf (co : (val_approx num_map # 'b) clos_co) =
    (case known_conf of
     | SOME kcfg => (pure_co clos_letop$compile_inc o
                       ((pure_co clos_ticks$compile_inc o
                          (state_co (compile_inc kcfg)
                            (pure_co clos_fvs$compile_inc o co)
                            : 'b clos_co)) : 'b clos_co))
     | NONE      => (state_co (CURRY I) co) : 'b clos_co) -/
def known_co {κ : Type} (kc : Option config) (co : clos_co (G × κ)) : clos_co κ :=
  match kc with
  | some c => pure_co clos_letop.compile_inc ∘ pure_co (clos_ticks.compile_inc : clos_prog → clos_prog) ∘
      state_co (compile_inc c) (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ co)
  | none => state_co Prod.mk co
/- HOL4: Definition known_mk_co_def:
  known_mk_co kc kc' mk =
    add_state_co (if IS_SOME kc then clos_known$compile_inc (THE kc)
        else CURRY I)
    (option_val_approx_spt kc')
    (mk o pure_co_progs (if IS_SOME kc then
          clos_letop$compile_inc
              ∘ (clos_ticks$compile_inc : clos_prog -> clos_prog)
        else I))
    o pure_co_progs (if IS_SOME kc then clos_fvs$compile_inc else I) -/
def known_mk_co {α : Type} (kc kc' : Option config) (mk : (Nat → clos_prog) → Nat → α) :=
  let pass : G → clos_prog → G × clos_prog := if IS_SOME kc then compile_inc (THE kc) else Prod.mk
  let post : clos_prog → clos_prog := if IS_SOME kc then clos_letop.compile_inc ∘ (clos_ticks.compile_inc : clos_prog → clos_prog) else id
  add_state_co pass (option_val_approx_spt kc') (mk ∘ pure_co_progs post) ∘
    pure_co_progs (if IS_SOME kc then clos_fvs.compile_inc else id)
/- HOL4: Definition known_co_progs_def:
  known_co_progs kc kc' =
    pure_co_progs (if IS_SOME kc then
          clos_letop$compile_inc
              ∘ (clos_ticks$compile_inc : clos_prog -> clos_prog)
        else I)
    o state_co_progs (if IS_SOME kc then clos_known$compile_inc (THE kc)
        else CURRY I) (case kc' of NONE => LN | SOME kcfg => kcfg.val_approx_spt)
    o pure_co_progs (if IS_SOME kc then clos_fvs$compile_inc else I) -/
def known_co_progs (kc kc' : Option config) :=
  let pass : G → clos_prog → G × clos_prog := if IS_SOME kc then compile_inc (THE kc) else Prod.mk
  let post : clos_prog → clos_prog := if IS_SOME kc then clos_letop.compile_inc ∘ (clos_ticks.compile_inc : clos_prog → clos_prog) else id
  pure_co_progs post ∘ state_co_progs pass (option_val_approx_spt kc') ∘
    pure_co_progs (if IS_SOME kc then clos_fvs.compile_inc else id)
/- HOL4: Definition val_approx_every_Fn_SOME_def[simp]:
  (val_approx_every_Fn_SOME (Tuple _ vs) ⇔ EVERY val_approx_every_Fn_SOME vs) ∧
  (val_approx_every_Fn_SOME (Clos _ _ b _) ⇔ every_Fn_SOME [b]) ∧
  (val_approx_every_Fn_SOME _ ⇔ T) -/
def val_approx_every_Fn_SOME  := Aux.all (fun e => every_Fn_SOME [e])
/- HOL4: Definition globals_approx_every_Fn_SOME_def:
  globals_approx_every_Fn_SOME g =
    (∀c d. lookup c g = SOME d ⇒ val_approx_every_Fn_SOME d) -/
def globals_approx_every_Fn_SOME (g : G) :=
  ∀ i a, sptree.lookup i g = some a → val_approx_every_Fn_SOME a
/- HOL4: Definition val_approx_every_Fn_vs_NONE_def[simp]:
  (val_approx_every_Fn_vs_NONE (Tuple _ vs) ⇔ EVERY val_approx_every_Fn_vs_NONE vs) ∧
  (val_approx_every_Fn_vs_NONE (Clos _ _ b _) ⇔ every_Fn_vs_NONE [b]) ∧
  (val_approx_every_Fn_vs_NONE _ ⇔ T) -/
def val_approx_every_Fn_vs_NONE  := Aux.all (fun e => every_Fn_vs_NONE [e])
/- HOL4: Definition globals_approx_every_Fn_vs_NONE_def:
  globals_approx_every_Fn_vs_NONE g =
    (∀c d. lookup c g = SOME d ⇒ val_approx_every_Fn_vs_NONE d) -/
def globals_approx_every_Fn_vs_NONE (g : G) :=
  ∀ i a, sptree.lookup i g = some a → val_approx_every_Fn_vs_NONE a
/- HOL4: Definition val_approx_no_Labels_def:
  (val_approx_no_Labels (ClosNoInline m n) <=> T) /\
  (val_approx_no_Labels (Clos m n e s) <=> no_Labels e) /\
  (val_approx_no_Labels (Tuple tag vas) <=> EVERY val_approx_no_Labels vas) /\
  (val_approx_no_Labels _ <=> T) -/
def val_approx_no_Labels  := Aux.all (fun e => no_Labels e)
/- HOL4: Definition globals_approx_no_Labels_def:
  globals_approx_no_Labels g =
    (∀c d. lookup c g = SOME d ⇒ val_approx_no_Labels d) -/
def globals_approx_no_Labels (g : G) :=
  ∀ i a, sptree.lookup i g = some a → val_approx_no_Labels a
/- HOL4: Definition val_approx_obeys_max_app_def:
  (val_approx_obeys_max_app k (ClosNoInline m n) <=> T) /\
  (val_approx_obeys_max_app k (Clos m n e s) <=> obeys_max_app k e) /\
  (val_approx_obeys_max_app k (Tuple tag vas) <=> EVERY (val_approx_obeys_max_app k) vas) /\
  (val_approx_obeys_max_app k _ <=> T) -/
def val_approx_obeys_max_app (k : Nat)  := Aux.all (fun e => obeys_max_app k e)
/- HOL4: Definition globals_approx_obeys_max_app_def:
  globals_approx_obeys_max_app k g =
    (∀c d. lookup c g = SOME d ⇒ val_approx_obeys_max_app k d) -/
def globals_approx_obeys_max_app (k : Nat) (g : G) :=
  ∀ i a, sptree.lookup i g = some a → val_approx_obeys_max_app k a

open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

end clos_knownProof

namespace Aux.M10PartB
open HOL closLang clos_known

theorem known_vs_iff (c : config) (g : clos_knownProof.G) (xs ys : List closSem.v) :
    clos_knownProof.Aux.vs c g xs ys ↔ LIST_REL (clos_knownProof.v_rel c g) xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; trivial
    · cases ys <;> simp [LIST_REL]
      exact .nil
  | cons x xs ih =>
    constructor
    · intro h; cases h
      rename_i h ht
      exact ⟨h, (ih _).mp ht⟩
    · cases ys with
      | nil => simp [LIST_REL]
      | cons y ys =>
        intro h
        exact .cons h.1 ((ih _).mpr h.2)

theorem all_list (P : exp → Prop) (xs : List val_approx) :
    clos_knownProof.Aux.alls P xs ↔ EVERY (clos_knownProof.Aux.all P) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [clos_knownProof.Aux.alls, ih, EVERY]

theorem known_flat_globals (ys : List (List exp)) :
    closProps.elist_globals (FLAT ys) = FOLDR BAG_UNION EMPTY_BAG (MAP closProps.elist_globals ys) := by
  induction ys with
  | nil => simp [FLAT, closProps.elist_globals, FOLDR, MAP]
  | cons xs ys ih =>
    simpa only [FLAT, List.flatten_cons, closProps.elist_globals_append, MAP, List.map_cons,
      FOLDR, List.foldr_cons] using congrArg (BAG_UNION (closProps.elist_globals xs)) ih

theorem known_prefix_succ {α β : Type} (co : Nat → α × List exp × β) (n : Nat) :
    (clos_knownProof.first_n_exps co (n+1)).flatten =
      (clos_knownProof.first_n_exps co n).flatten ++ (co n).2.1 := by
  simp [clos_knownProof.first_n_exps, GENLIST, _root_.Aux.SNOC_eq, List.flatten_append]

theorem known_subspt_refl {α : Type} (s : spt α) : sptree.subspt s s := by
  induction s <;> simp_all [sptree.subspt, sptree.spt_left, sptree.spt_right, sptree.spt_center]

theorem known_subspt_trans {α : Type} (s t u : spt α)
    (hst : sptree.subspt s t) (htu : sptree.subspt t u) : sptree.subspt s u := by
  have left (a b : spt α) (h : sptree.subspt a b) :
      sptree.subspt (sptree.spt_left a) (sptree.spt_left b) := by
    cases a <;> simp_all [sptree.subspt, sptree.spt_left]
  have right (a b : spt α) (h : sptree.subspt a b) :
      sptree.subspt (sptree.spt_right a) (sptree.spt_right b) := by
    cases a <;> simp_all [sptree.subspt, sptree.spt_right]
  have center (a b : spt α) (v : α) (hv : sptree.spt_center a = some v)
      (h : sptree.subspt a b) : sptree.spt_center b = some v := by
    cases a <;> simp_all [sptree.subspt, sptree.spt_center]
  induction s generalizing t u with
  | LN => trivial
  | LS a => exact center t u a hst htu
  | BN a b iha ihb =>
    exact ⟨iha _ _ hst.1 (left t u htu), ihb _ _ hst.2 (right t u htu)⟩
  | BS a v b iha ihb =>
    exact ⟨center t u v hst.1 htu, iha _ _ hst.2.1 (left t u htu), ihb _ _ hst.2.2 (right t u htu)⟩

theorem known_empty (c : config) (g : clos_knownProof.G) (t : Nat) (x : closSem.v) :
    (clos_knownProof.v_rel c g (.Block t []) x ↔ x = .Block t []) ∧
    (clos_knownProof.v_rel c g x (.Block t []) ↔ x = .Block t []) := by
  constructor
  · constructor
    · intro h
      cases h
      rename_i ys hs
      cases hs
      rfl
    · rintro rfl
      exact .block t .nil
  · constructor
    · intro h
      cases h
      rename_i xs hs
      cases hs
      rfl
    · rintro rfl
      exact .block t .nil

theorem known_simple_val_rel (c : config) (g : clos_knownProof.G) :
    closProps.simple_val_rel (clos_knownProof.v_rel c g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num n
  · intro x p n
    constructor
    · intro h
      cases h
      rename_i xs hs
      exact ⟨xs, rfl, (known_vs_iff c g xs p).mp hs⟩
    · rintro ⟨xs, rfl, hs⟩
      exact .block n ((known_vs_iff c g xs p).mpr hs)
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word p
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes p
  · intro x p b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .ptr b p
  · intro x5 x4 x3 x2 x1 x h
    cases h
    trivial
  · intro y5 y4 y3 y2 y1 x h
    cases h
    trivial

mutual
theorem all_merge (P : exp → Prop) (x y : val_approx)
    (hx : clos_knownProof.Aux.all P x) (hy : clos_knownProof.Aux.all P y) :
    clos_knownProof.Aux.all P (clos_known.merge x y) := by
  cases x <;> cases y <;>
    simp only [clos_known.merge, clos_knownProof.Aux.all] at *
  all_goals try assumption
  all_goals try trivial
  all_goals split
  all_goals try assumption
  all_goals try trivial
  exact alls_merge P _ _ hx hy
termination_by sizeOf x + sizeOf y

theorem alls_merge (P : exp → Prop) (xs ys : List val_approx)
    (hx : clos_knownProof.Aux.alls P xs) (hy : clos_knownProof.Aux.alls P ys) :
    clos_knownProof.Aux.alls P (clos_known.Aux.merges xs ys) := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    cases ys with
    | nil => trivial
    | cons y ys =>
      exact ⟨all_merge P x y hx.1 hy.1, alls_merge P xs ys hx.2 hy.2⟩
termination_by sizeOf xs + sizeOf ys
end

theorem all_known_op (P : exp → Prop) (op : op) (args : List val_approx) (g : spt val_approx)
    (hx : EVERY (clos_knownProof.Aux.all P) args)
    (hg : ∀ i a, sptree.lookup i g = some a → clos_knownProof.Aux.all P a) :
    clos_knownProof.Aux.all P (known_op op args g).1 ∧
      ∀ i a, sptree.lookup i (known_op op args g).2 = some a → clos_knownProof.Aux.all P a := by
  unfold known_op
  split
  · rename_i n
    constructor
    · cases he : sptree.lookup n g with
      | none => trivial
      | some a => exact hg n a he
    · exact hg
  · rename_i n a xs
    constructor
    · trivial
    · intro k v hv
      rw [_root_.Aux.lookup_insert] at hv
      split at hv
      · cases hv
        cases he : sptree.lookup n g with
        | none => exact hx.1
        | some b => exact all_merge P b a (hg n b he) hx.1
      · exact hg k v hv
  · exact ⟨(all_list P _).mpr hx, hg⟩
  · exact ⟨True.intro, hg⟩
  · rename_i xs i
    split
    · rename_i hi
      refine ⟨?_, hg⟩
      have hb : i.toNat < LENGTH xs := by
        change i.toNat < xs.length
        have hi' : 0 ≤ i ∧ i < (xs.length : Int) := hi
        omega
      exact (_root_.Aux.EVERY_iff _ xs).mp ((all_list P xs).mp hx.1) _
        (clos_known.EL_MEM_LEMMA xs i.toNat _ ⟨hb, rfl⟩)
    · exact ⟨True.intro, hg⟩
  · exact ⟨True.intro, hg⟩
  · exact ⟨True.intro, hg⟩
  · exact ⟨True.intro, hg⟩

theorem all_ok (P : exp → Prop) : ApproxOk P (clos_knownProof.Aux.all P) where
  other := by simp only [clos_knownProof.Aux.all]
  imp := by simp only [clos_knownProof.Aux.all]
  noinl := by intros; simp only [clos_knownProof.Aux.all]
  clos := by intros; simp only [clos_knownProof.Aux.all]
  merge := all_merge P
  kop := all_known_op P

theorem known_op_lookup (op : op) (args : List val_approx) (g : spt val_approx) (k : Nat)
    (hk : k ∉ SET_OF_BAG (closProps.op_gbag op)) :
    sptree.lookup k (known_op op args g).2 = sptree.lookup k g := by
  unfold known_op
  split
  · rfl
  · rename_i n a xs
    rw [_root_.Aux.lookup_insert]
    have hne : k ≠ n := by
      intro he
      subst k
      apply hk
      change 1 ≤ BAG_INSERT n EMPTY_BAG n
      simp [BAG_INSERT, EMPTY_BAG]
    simp [hne]
  · rfl
  · rfl
  · split <;> rfl
  · rfl
  · rfl
  · rfl

theorem bag_set_union {α : Type} (a b : bag α) :
    SET_OF_BAG (BAG_UNION a b) = UNION (SET_OF_BAG a) (SET_OF_BAG b) := by
  funext x
  apply propext
  change 1 ≤ a x + b x ↔ 1 ≤ a x ∨ 1 ≤ b x
  omega

theorem disjoint_bag_union {α : Type} (s : set α) (a b : bag α) :
    DISJOINT s (SET_OF_BAG (BAG_UNION a b)) ↔
      DISJOINT s (SET_OF_BAG a) ∧ DISJOINT s (SET_OF_BAG b) := by
  rw [bag_set_union]
  simp only [_root_.Aux.DISJOINT_iff, UNION]
  constructor
  · intro h
    exact ⟨fun x hx => h x ⟨hx.1, Or.inl hx.2⟩,
      fun x hx => h x ⟨hx.1, Or.inr hx.2⟩⟩
  · rintro ⟨ha, hb⟩ x ⟨hs, pa | pb⟩
    · exact ha x ⟨hs, pa⟩
    · exact hb x ⟨hs, pb⟩

theorem known_notin_union (k : Nat) (a b : bag Nat) :
    k ∉ SET_OF_BAG (BAG_UNION a b) ↔ k ∉ SET_OF_BAG a ∧ k ∉ SET_OF_BAG b := by
  change (¬1 ≤ a k + b k) ↔ (¬1 ≤ a k) ∧ (¬1 ≤ b k)
  omega

theorem spt_subspt_of_lookup {α : Type} (s t : spt α)
    (h : ∀ k v, sptree.lookup k s = some v → sptree.lookup k t = some v) :
    sptree.subspt s t := by
  induction s generalizing t with
  | LN => trivial
  | LS a =>
    simpa only [_root_.Aux.lookup_zero_center] using h 0 a (by
      rw [_root_.Aux.lookup_zero_center]; rfl)
  | BN l r il ir =>
    refine ⟨il _ ?_, ir _ ?_⟩
    · intro k v hv
      simpa only [_root_.Aux.lookup_even_left] using h (2*k+2) v (by
        rw [_root_.Aux.lookup_even_left]; exact hv)
    · intro k v hv
      simpa only [_root_.Aux.lookup_odd_right] using h (2*k+1) v (by
        rw [_root_.Aux.lookup_odd_right]; exact hv)
  | BS l a r il ir =>
    refine ⟨?_, il _ ?_, ir _ ?_⟩
    · simpa only [_root_.Aux.lookup_zero_center] using h 0 a (by
        rw [_root_.Aux.lookup_zero_center]; rfl)
    · intro k v hv
      simpa only [_root_.Aux.lookup_even_left] using h (2*k+2) v (by
        rw [_root_.Aux.lookup_even_left]; exact hv)
    · intro k v hv
      simpa only [_root_.Aux.lookup_odd_right] using h (2*k+1) v (by
        rw [_root_.Aux.lookup_odd_right]; exact hv)

theorem spt_subspt_disjoint {α : Type} (g0 g1 g2 : spt α) (a b : bag Nat)
    (hsub : sptree.subspt g0 g2) (hd : BAG_DISJOINT a b)
    (h1 : ∀ k, k ∉ SET_OF_BAG a → sptree.lookup k g1 = sptree.lookup k g0)
    (h2 : ∀ k, k ∉ SET_OF_BAG b → sptree.lookup k g2 = sptree.lookup k g1) :
    sptree.subspt g0 g1 ∧ sptree.subspt g1 g2 := by
  have disj := (_root_.Aux.DISJOINT_iff _ _).mp hd
  constructor
  · apply spt_subspt_of_lookup
    intro k v hv
    by_cases ha : k ∈ SET_OF_BAG a
    · have hb : k ∉ SET_OF_BAG b := fun hb => disj k ⟨ha, hb⟩
      rw [← h2 k hb]
      exact _root_.Aux.subspt_lookup _ _ k v hsub hv
    · exact (h1 k ha).trans hv
  · apply spt_subspt_of_lookup
    intro k v hv
    by_cases hb : k ∈ SET_OF_BAG b
    · have ha : k ∉ SET_OF_BAG a := fun ha => disj k ⟨ha, hb⟩
      exact _root_.Aux.subspt_lookup _ _ k v hsub ((h1 k ha).symm.trans hv)
    · exact (h2 k hb).trans hv

mutual
theorem known_one_lookup (c : config) (recBody : clos_known.Aux.Inline) (e : exp)
    (vs : List val_approx) (g : spt val_approx) (k : Nat)
    (hk : k ∉ SET_OF_BAG (closProps.set_globals e)) :
    sptree.lookup k (clos_known.Aux.one c recBody e vs g).2 = sptree.lookup k g := by
  cases e <;> simp only [closProps.set_globals, known_notin_union] at hk
  case Var t v => rfl
  case If t x y z =>
    simp only [clos_known.Aux.one]
    rw [known_one_lookup c recBody z _ _ k hk.2,
      known_one_lookup c recBody y _ _ k hk.1.2,
      known_one_lookup c recBody x _ _ k hk.1.1]
  case Let t xs x =>
    simp only [clos_known.Aux.one]
    rw [known_one_lookup c recBody x _ _ k hk.1, known_many_lookup c recBody xs _ _ k hk.2]
  case Raise t x => simpa only [clos_known.Aux.one] using known_one_lookup c recBody x vs g k hk
  case Tick t x => simpa only [clos_known.Aux.one] using known_one_lookup c recBody x vs g k hk
  case Handle t x y =>
    simp only [clos_known.Aux.one]
    rw [known_one_lookup c recBody y _ _ k hk.2, known_one_lookup c recBody x _ _ k hk.1]
  case Call t ticks dest xs =>
    simpa only [clos_known.Aux.one] using known_many_lookup c recBody xs vs g k hk
  case Op t op xs =>
    simp only [clos_known.Aux.one]
    rw [known_op_lookup op _ _ k hk.1, known_many_lookup c recBody xs _ _ k hk.2]
  case App t loc x xs =>
    simp only [clos_known.Aux.one]
    have he := known_one_lookup c recBody x vs (clos_known.Aux.many c recBody xs vs g).2 k hk.1
    have hs := known_many_lookup c recBody xs vs g k hk.2
    split <;> exact he.trans hs
  case Fn t loc ws n x =>
    simpa only [clos_known.Aux.one] using known_one_lookup c recBody x _ g k hk
  case Letrec t loc ws fs x =>
    simpa only [clos_known.Aux.one] using known_one_lookup c recBody x _ g k hk.1
termination_by sizeOf e

theorem known_many_lookup (c : config) (recBody : clos_known.Aux.Inline) (es : List exp)
    (vs : List val_approx) (g : spt val_approx) (k : Nat)
    (hk : k ∉ SET_OF_BAG (closProps.elist_globals es)) :
    sptree.lookup k (clos_known.Aux.many c recBody es vs g).2 = sptree.lookup k g := by
  cases es with
  | nil => rfl
  | cons x xs =>
    simp only [closProps.elist_globals, known_notin_union] at hk
    simp only [clos_known.Aux.many]
    rw [known_many_lookup c recBody xs _ _ k hk.2, known_one_lookup c recBody x _ _ k hk.1]
termination_by sizeOf es
end

theorem known_lookup (c : config) (es : List exp) (vs : List val_approx)
    (g : spt val_approx) (k : Nat) (hk : k ∉ SET_OF_BAG (closProps.elist_globals es)) :
    sptree.lookup k (known c es vs g).2 = sptree.lookup k g := by
  unfold known
  exact known_many_lookup c _ es vs g k hk

theorem bag_union_zero {α : Type} (a b : bag α) :
    BAG_UNION a b = EMPTY_BAG ↔ a = EMPTY_BAG ∧ b = EMPTY_BAG := by
  constructor
  · intro h
    constructor <;> funext i <;> have hi := congrFun h i
    all_goals change a i + b i = 0 at hi
    all_goals change _ = 0
    all_goals omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem known_op_unchanged (op : op) (args : List val_approx) (g : spt val_approx)
    (hk : closProps.op_gbag op = EMPTY_BAG) : (known_op op args g).2 = g := by
  unfold known_op
  split <;> try rfl
  · rename_i n a xs
    have hz := congrFun hk n
    simp [closProps.op_gbag, BAG_INSERT, EMPTY_BAG] at hz
  · split <;> rfl

mutual
theorem known_one_unchanged (c : config) (recBody : clos_known.Aux.Inline) (e : exp)
    (vs : List val_approx) (g : spt val_approx)
    (hk : closProps.set_globals e = EMPTY_BAG) :
    (clos_known.Aux.one c recBody e vs g).2 = g := by
  cases e <;> simp only [closProps.set_globals, bag_union_zero] at hk
  case Var t v => rfl
  case If t x y z =>
    simp only [clos_known.Aux.one]
    rw [known_one_unchanged c recBody z _ _ hk.2,
      known_one_unchanged c recBody y _ _ hk.1.2,
      known_one_unchanged c recBody x _ _ hk.1.1]
  case Let t xs x =>
    simp only [clos_known.Aux.one]
    rw [known_one_unchanged c recBody x _ _ hk.1, known_many_unchanged c recBody xs _ _ hk.2]
  case Raise t x => simpa only [clos_known.Aux.one] using known_one_unchanged c recBody x vs g hk
  case Tick t x => simpa only [clos_known.Aux.one] using known_one_unchanged c recBody x vs g hk
  case Handle t x y =>
    simp only [clos_known.Aux.one]
    rw [known_one_unchanged c recBody y _ _ hk.2, known_one_unchanged c recBody x _ _ hk.1]
  case Call t ticks dest xs =>
    simpa only [clos_known.Aux.one] using known_many_unchanged c recBody xs vs g hk
  case Op t op xs =>
    simp only [clos_known.Aux.one]
    rw [known_op_unchanged op _ _ hk.1, known_many_unchanged c recBody xs _ _ hk.2]
  case App t loc x xs =>
    simp only [clos_known.Aux.one]
    have he := known_one_unchanged c recBody x vs (clos_known.Aux.many c recBody xs vs g).2 hk.1
    have hs := known_many_unchanged c recBody xs vs g hk.2
    split <;> exact he.trans hs
  case Fn t loc ws n x =>
    simpa only [clos_known.Aux.one] using known_one_unchanged c recBody x _ g hk
  case Letrec t loc ws fs x =>
    simpa only [clos_known.Aux.one] using known_one_unchanged c recBody x _ g hk.1
termination_by sizeOf e

theorem known_many_unchanged (c : config) (recBody : clos_known.Aux.Inline) (es : List exp)
    (vs : List val_approx) (g : spt val_approx)
    (hk : closProps.elist_globals es = EMPTY_BAG) :
    (clos_known.Aux.many c recBody es vs g).2 = g := by
  cases es with
  | nil => rfl
  | cons x xs =>
    simp only [closProps.elist_globals, bag_union_zero] at hk
    simp only [clos_known.Aux.many]
    rw [known_many_unchanged c recBody xs _ _ hk.2, known_one_unchanged c recBody x _ _ hk.1]
termination_by sizeOf es
end

theorem all_noinline (P : exp → Prop) (xs : List (Nat × exp)) (n l : Nat) :
    EVERY (clos_knownProof.Aux.all P) (clos_gen_noinline l n xs) := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    simp [clos_gen_noinline, clos_knownProof.Aux.all, EVERY]
    exact ih (n+1)

theorem fmap_update_list_property {α β : Type} (P : β → Prop) (xs : List (α × β))
    (f : fmap α β) (hf : ∀ k v, FLOOKUP f k = some v → P v)
    (hx : ∀ p ∈ xs, P p.2) :
    ∀ k v, FLOOKUP (FUPDATE_LIST f xs) k = some v → P v := by
  induction xs generalizing f with
  | nil => exact hf
  | cons p ps ih =>
    apply ih (FUPDATE f p) ?_ (fun q hq => hx q (List.mem_cons_of_mem _ hq))
    intro k v hv
    by_cases hk : k = p.1
    · have he : p.2 = v := by simpa [FLOOKUP, FUPDATE, hk] using hv
      exact he ▸ hx p (List.mem_cons_self)
    · exact hf k v (by simpa [FLOOKUP, FUPDATE, hk] using hv)

theorem every_append {α : Type} (P : α → Prop) (xs ys : List α)
    (hx : EVERY P xs) (hy : EVERY P ys) : EVERY P (xs ++ ys) := by
  apply (_root_.Aux.EVERY_iff _ _).mpr
  intro x hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (_root_.Aux.EVERY_iff _ _).mp hx x hm
  · exact (_root_.Aux.EVERY_iff _ _).mp hy x hm

theorem every_reverse_take_drop {α : Type} (P : α → Prop) (xs : List α)
    (n : Nat) (h : EVERY P xs) :
    EVERY P (REVERSE (TAKE n (REVERSE xs))) ∧
    EVERY P (REVERSE (DROP n (REVERSE xs))) := by
  rw [_root_.Aux.EVERY_iff] at h
  constructor <;> apply (_root_.Aux.EVERY_iff _ _).mpr <;> intro x hx
  · simp only [REVERSE, TAKE, List.mem_reverse] at hx
    exact h x (List.mem_reverse.mp (List.mem_of_mem_take hx))
  · simp only [REVERSE, DROP, List.mem_reverse] at hx
    exact h x (List.mem_reverse.mp (List.mem_of_mem_drop hx))

mutual
theorem known_merge_comm (x y : val_approx) : clos_known.merge x y = clos_known.merge y x := by
  cases x <;> cases y <;> simp only [clos_known.merge]
  all_goals try rfl
  all_goals try (split <;> simp_all [eq_comm]; done)
  rename_i t xs u ys
  by_cases h : xs.length = ys.length ∧ t = u
  · rcases h with ⟨hl, rfl⟩
    simp only [hl, and_self, if_true]
    rw [known_merges_comm xs ys]
  · have h' : ¬(ys.length = xs.length ∧ u = t) := by
      intro hh
      exact h ⟨hh.1.symm, hh.2.symm⟩
    simp only [if_neg h, if_neg h']
termination_by sizeOf x + sizeOf y

theorem known_merges_comm (xs ys : List val_approx) :
    clos_known.Aux.merges xs ys = clos_known.Aux.merges ys xs := by
  cases xs <;> cases ys <;> simp only [clos_known.Aux.merges]
  all_goals try rfl
  rename_i x xs y ys
  rw [known_merge_comm x y, known_merges_comm xs ys]
termination_by sizeOf xs + sizeOf ys
end

mutual
theorem no_closure_code_one (e : exp) (h : ¬clos_known.Aux.contains e) :
    closProps.code_locs [e] = [] := by
  cases e with
  | Var t v => simp [closProps.code_locs]
  | If t x y z =>
    simp only [clos_known.Aux.contains, not_or] at h
    simp only [closProps.code_locs, no_closure_code_one x h.1,
      no_closure_code_one y h.2.1, no_closure_code_one z h.2.2, List.nil_append]
  | Let t xs x =>
    simp only [clos_known.Aux.contains, not_or] at h
    simp only [closProps.code_locs, no_closure_code_list xs h.1,
      no_closure_code_one x h.2, List.nil_append]
  | Raise t x => simpa only [closProps.code_locs] using no_closure_code_one x h
  | Tick t x => simpa only [closProps.code_locs] using no_closure_code_one x h
  | Handle t x y =>
    simp only [clos_known.Aux.contains, not_or] at h
    simp only [closProps.code_locs, no_closure_code_one x h.1,
      no_closure_code_one y h.2, List.nil_append]
  | Op t o xs => simpa only [closProps.code_locs] using no_closure_code_list xs h
  | Call t k l xs => simpa only [closProps.code_locs] using no_closure_code_list xs h
  | App t l x xs =>
    simp only [clos_known.Aux.contains, not_or] at h
    simp only [closProps.code_locs, no_closure_code_list xs h.1,
      no_closure_code_one x h.2, List.nil_append]
  | Fn t l w a x => simp [clos_known.Aux.contains] at h
  | Letrec t l w fs x => simp [clos_known.Aux.contains] at h
termination_by sizeOf e

theorem no_closure_code_list (es : List exp) (h : ¬contains_closures es) :
    closProps.code_locs es = [] := by
  cases es with
  | nil => simp [closProps.code_locs]
  | cons x xs =>
    simp only [contains_closures, not_or] at h
    rw [closProps.code_locs_cons, no_closure_code_one x h.1, no_closure_code_list xs h.2]
    rfl
termination_by sizeOf es
end

theorem known_unique_subbag {α β : Type} (xs es : List exp)
    (co : Nat → α × List exp × β)
    (h : clos_knownProof.unique_set_globals es co)
    (hs : SUB_BAG (closProps.elist_globals xs) (closProps.elist_globals es)) :
    clos_knownProof.unique_set_globals xs co := by
  intro n i
  have hb := h n i
  rw [closProps.elist_globals_append] at hb ⊢
  have hi := hs i (closProps.elist_globals xs i) (Nat.le_refl _)
  change closProps.elist_globals xs i ≤ closProps.elist_globals es i at hi
  change closProps.elist_globals xs i + _ ≤ 1
  change closProps.elist_globals es i + _ ≤ 1 at hb
  omega

open clos_knownProof closSem closProps

theorem known_apxs_iff (xs : List val_approx) (ys : List v) :
    clos_knownProof.Aux.apxs xs ys ↔ LIST_REL val_approx_val xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h
      cases h
      trivial
    · cases ys <;> simp [LIST_REL]
      exact .nil
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons hx ht => exact ⟨hx, (ih _).mp ht⟩
    · cases ys with
      | nil => simp [LIST_REL]
      | cons y ys =>
        intro h
        exact .cons h.1 ((ih _).mpr h.2)

theorem shifted_bound (P : Nat → Prop) (n k : Nat) :
    (∀ i, P (i+k) → i < n) ↔ ∀ j, P j → j < n+k := by
  constructor
  · intro h j hj
    by_cases hk : j < k
    · omega
    · have he : j-k+k = j := by omega
      have hb := h (j-k) (he.symm ▸ hj)
      omega
  · intro h i hi
    have hb := h (i+k) hi
    omega

theorem fv_shifted_bound (es : List exp) (n k : Nat) :
    (∀ i, fv (i+k) es → i < n) ↔ ∀ j, fv j es → j < n+k :=
  shifted_bound (fun i => fv i es) n k

theorem fv_function_bound (fns : List (Nat × exp)) (n : Nat) :
    (∀ i, (∃ p, ∃ _ : p ∈ fns, fv (i+(p.1+LENGTH fns)) [p.2]) → i < n) ↔
      ∀ p ∈ fns, ∀ j, fv j [p.2] → j < n+(p.1+LENGTH fns) := by
  constructor
  · intro h p hp
    exact (fv_shifted_bound [p.2] n (p.1+LENGTH fns)).mp (fun i hi => h i ⟨p, hp, hi⟩)
  · intro h i ⟨p, hp, hi⟩
    exact (fv_shifted_bound [p.2] n (p.1+LENGTH fns)).mpr (h p hp) i hi

mutual
theorem approx_merge_left (a b : val_approx) (v : closSem.v)
    (h : val_approx_val a v) : val_approx_val (merge a b) v := by
  cases a <;> cases b <;> simp only [clos_known.merge]
  all_goals try exact h
  all_goals try (solve | cases h)
  all_goals split
  all_goals try exact h
  all_goals try exact .other _
  rename_i t xs u ys hb
  cases h with
  | tuple _ hr => exact .tuple t (approx_merges_left xs ys _ hr hb.1)
termination_by sizeOf a + sizeOf b

theorem approx_merges_left (xs ys : List val_approx) (vs : List closSem.v)
    (h : clos_knownProof.Aux.apxs xs vs) (hl : xs.length = ys.length) :
    clos_knownProof.Aux.apxs (clos_known.Aux.merges xs ys) vs := by
  cases h with
  | nil => cases ys <;> simp_all [clos_known.Aux.merges]; exact .nil
  | @cons x xs v vs hx ht =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      exact .cons (approx_merge_left x y v hx) (approx_merges_left xs ys vs ht (by simpa using hl))
termination_by sizeOf xs + sizeOf ys
end

mutual
theorem approx_merge_right (a b : val_approx) (v : closSem.v)
    (h : val_approx_val b v) : val_approx_val (merge a b) v := by
  cases a <;> cases b <;> simp only [clos_known.merge]
  all_goals try exact h
  all_goals try (solve | cases h)
  all_goals split
  all_goals try exact .other _
  all_goals try (rename_i he; rw [he]; exact h)
  rename_i t xs u ys hb
  cases h with
  | tuple _ hr =>
    rw [hb.2]
    exact .tuple u (approx_merges_right xs ys _ hr hb.1)
termination_by sizeOf a + sizeOf b

theorem approx_merges_right (xs ys : List val_approx) (vs : List closSem.v)
    (h : clos_knownProof.Aux.apxs ys vs) (hl : xs.length = ys.length) :
    clos_knownProof.Aux.apxs (clos_known.Aux.merges xs ys) vs := by
  cases h with
  | nil => cases xs <;> simp_all [clos_known.Aux.merges]; exact .nil
  | @cons y ys v vs hy ht =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      exact .cons (approx_merge_right x y v hy) (approx_merges_right xs ys vs ht (by simpa using hl))
termination_by sizeOf xs + sizeOf ys
end

theorem list_size_append_left {α : Type} [SizeOf α] (xs ys : List α) :
    sizeOf xs ≤ sizeOf (xs ++ ys) := by
  induction xs with
  | nil => cases ys <;> simp <;> omega
  | cons x xs ih => simp_all

theorem known_has_union (n : Nat) (a b : db_vars.db_var_set) :
    db_vars.has_var n (db_vars.mk_Union a b) ↔ db_vars.has_var n a ∨ db_vars.has_var n b := by
  by_cases ha : a = .Empty <;> by_cases hb : b = .Empty <;>
    simp [db_vars.mk_Union, ha, hb, db_vars.has_var]

mutual
theorem known_free_one (e : exp) (n : Nat) :
    fv n [e] ↔ db_vars.has_var n (clos_known.Aux.freeOne e).2 := by
  cases e with
  | Var t v => simp [clos_known.Aux.freeOne, fv, db_vars.has_var]
  | If t x y z =>
    simp only [clos_known.Aux.freeOne, fv, known_has_union,
      ← known_free_one x, ← known_free_one y, ← known_free_one z]
  | Let t xs x =>
    simp only [clos_known.Aux.freeOne, fv, known_has_union, db_vars.has_var,
      ← known_free_one x, ← known_free_list xs]
  | Raise t x => simp only [clos_known.Aux.freeOne, fv, ← known_free_one x]
  | Tick t x => simp only [clos_known.Aux.freeOne, fv, ← known_free_one x]
  | Op t o xs => simp only [clos_known.Aux.freeOne, fv, ← known_free_list xs]
  | App t l x xs =>
    simp only [clos_known.Aux.freeOne, fv, known_has_union, ← known_free_one x, ← known_free_list xs]
  | Fn t l vs k x => simp only [clos_known.Aux.freeOne, fv, db_vars.has_var, ← known_free_one x]
  | Letrec t l vs fs x =>
    simp only [clos_known.Aux.freeOne, fv, known_has_union, db_vars.has_var,
      ← known_free_one x, known_free_functions fs, Nat.add_assoc]
  | Handle t x y =>
    simp only [clos_known.Aux.freeOne, fv, known_has_union, db_vars.has_var,
      ← known_free_one x, ← known_free_one y]
  | Call t k l xs => simp only [clos_known.Aux.freeOne, fv, ← known_free_list xs]
termination_by sizeOf e

theorem known_free_list (es : List exp) (n : Nat) :
    fv n es ↔ db_vars.has_var n (clos_known.free es).2 := by
  cases es with
  | nil => simp [clos_known.free, fv, db_vars.has_var]
  | cons x xs =>
    rw [fv_cons]
    simp only [fv1, clos_known.free, known_has_union, ← known_free_one x, ← known_free_list xs]
termination_by sizeOf es

theorem known_free_functions (fs : List (Nat × exp)) (m n : Nat) :
    db_vars.has_var n (db_vars.list_mk_Union ((clos_known.Aux.free_letrec m fs).map Prod.snd)) ↔
      ∃ p, ∃ _ : p ∈ fs, fv (n+p.1+m) [p.2] := by
  cases fs with
  | nil => simp [clos_known.Aux.free_letrec, db_vars.list_mk_Union, db_vars.has_var]
  | cons p fs =>
    rcases p with ⟨k, x⟩
    simp only [clos_known.Aux.free_letrec, List.map_cons, db_vars.list_mk_Union,
      known_has_union, db_vars.has_var, ← known_free_one x, known_free_functions fs, Nat.add_assoc]
    constructor
    · rintro (hx | ⟨p, hp, hx⟩)
      · exact ⟨(k,x), List.mem_cons_self, hx⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, hx⟩
    · rintro ⟨p, hp, hx⟩
      rcases List.mem_cons.mp hp with he | hp
      · subst p
        exact Or.inl hx
      · exact Or.inr ⟨p, hp, hx⟩
termination_by sizeOf fs
end

theorem list_size_append {α : Type} [SizeOf α] (xs ys : List α) :
    sizeOf (xs ++ ys) = sizeOf xs + (sizeOf ys - 1) := by
  induction xs with
  | nil => cases ys <;> simp <;> omega
  | cons x xs ih => simp_all <;> omega

mutual
theorem known_inline_value (c : config) (k : Nat) (g : G) (x y : v)
    (h : v_rel c g x y) : v_rel { c with inline_factor := k } g x y := by
  cases h with
  | num i => exact .num i
  | word w => exact .word w
  | bytes ws => exact .bytes ws
  | ptr b n => exact .ptr b n
  | block t hs => exact .block t (known_inline_values c k g _ _ hs)
  | closure p n u w hn hf ha he hv hx =>
    exact .closure p n u w hn hf (known_inline_values c k g _ _ ha)
      (known_inline_values c k g _ _ he) hv hx
  | recclosure p i u w hn hf ha he hv hx =>
    exact .recclosure p i u w hn hf (known_inline_values c k g _ _ ha)
      (known_inline_values c k g _ _ he) hv hx
termination_by sizeOf x
decreasing_by
  all_goals simp_all [list_size_append]
  all_goals omega

theorem known_inline_values (c : config) (k : Nat) (g : G) (xs ys : List v)
    (h : clos_knownProof.Aux.vs c g xs ys) :
    clos_knownProof.Aux.vs { c with inline_factor := k } g xs ys := by
  cases h with
  | nil => exact .nil
  | cons h hs =>
    exact .cons (known_inline_value c k g _ _ h)
      (known_inline_values c k g _ _ hs)
termination_by sizeOf xs
end

theorem known_exp_subspt (c : config) (vs : List val_approx) (g g' : G) (x y : exp)
    (h : exp_rel c vs g x y) (hs : sptree.subspt g g') : exp_rel c vs g' x y := by
  obtain ⟨g0, g1, a, k, hsub, hfree, hg, he⟩ := h
  exact ⟨g0, g1, a, k, known_subspt_trans _ _ _ hsub hs, hfree, hg, he⟩

theorem known_f_subspt (c : config) (vs : List val_approx) (g g' : G)
    (xs ys : List (Nat × exp)) (h : LIST_REL (f_rel c vs g) xs ys)
    (hs : sptree.subspt g g') : LIST_REL (f_rel c vs g') xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact ⟨⟨h.1.1, known_exp_subspt c _ g g' _ _ h.1.2 hs⟩, ih ys h.2⟩

mutual
theorem known_value_subspt (c : config) (g g' : G) (x y : v)
    (h : v_rel c g x y) (hs : sptree.subspt g g') : v_rel c g' x y := by
  cases h with
  | num i => exact .num i
  | word w => exact .word w
  | bytes ws => exact .bytes ws
  | ptr b n => exact .ptr b n
  | block t hv => exact .block t (known_values_subspt c g g' _ _ hv hs)
  | closure p n u w hn hf ha he hv hx =>
    exact .closure p n u w hn hf (known_values_subspt c g g' _ _ ha hs)
      (known_values_subspt c g g' _ _ he hs) hv (known_exp_subspt c _ g g' _ _ hx hs)
  | recclosure p i u w hn hf ha he hv hx =>
    exact .recclosure p i u w hn hf (known_values_subspt c g g' _ _ ha hs)
      (known_values_subspt c g g' _ _ he hs) hv (known_f_subspt c _ g g' _ _ hx hs)
termination_by sizeOf x
decreasing_by
  all_goals simp_all [list_size_append]
  all_goals omega

theorem known_values_subspt (c : config) (g g' : G) (xs ys : List v)
    (h : clos_knownProof.Aux.vs c g xs ys) (hs : sptree.subspt g g') :
    clos_knownProof.Aux.vs c g' xs ys := by
  cases h with
  | nil => exact .nil
  | cons h ht =>
    exact .cons (known_value_subspt c g g' _ _ h hs)
      (known_values_subspt c g g' _ _ ht hs)
termination_by sizeOf xs
end

theorem known_ref_eq (c : config) (g : G) :
    ref_rel c g = closProps.ref_rel (v_rel c g) := by
  funext x y
  apply propext
  constructor
  · intro h
    cases h with
    | bytes bs => rfl
    | array h => exact h
    | thunk m h => exact ⟨rfl, h⟩
  · cases x <;> cases y <;> simp only [closProps.ref_rel]
    all_goals intro h
    all_goals first
      | contradiction
      | (subst_vars; exact .bytes _)
      | exact .array h
      | (rcases h with ⟨rfl, h⟩; exact .thunk _ h)

theorem known_simple_state {κ φ : Type} (c : config) (g : G) :
    closProps.simple_state_rel (v_rel c g) (@state_rel κ φ c g) := by
  apply simple_state_from_fields
  · intro s t ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩
    simpa only [known_ref_eq] using hr
  · intro s t ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩
    exact hf
  · intro s t ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩
    exact hg
  · intro f s t ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩
    exact ⟨ho, hv, hs, ht, hc, rfl, hm, hg, hr, hco, hto, hp⟩
  · intro s t rs rt ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩ hn
    exact ⟨ho, hv, hs, ht, hc, hf, hm, hg,
      by simpa only [known_ref_eq] using hn, hco, hto, hp⟩
  · intro s t xs ys ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩ hn
    exact ⟨ho, hv, hs, ht, hc, hf, hm, hn, hr, hco, hto, hp⟩
  · intro s t ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩
    exact hp.symm
  · intro s t pe ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩
    exact ⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, rfl⟩

mutual
theorem known_one_pure (c : config) (recBody : clos_known.Aux.Inline) (e : exp)
    (vs : List val_approx) (g : G) (h : closLang.pure e) :
    closLang.pure (clos_known.Aux.one c recBody e vs g).1.1 := by
  cases e <;> simp only [clos_known.Aux.one, closLang.pure] at h ⊢
  case If t x y z =>
    exact ⟨known_one_pure c recBody x _ _ h.1,
      known_one_pure c recBody y _ _ h.2.1, known_one_pure c recBody z _ _ h.2.2⟩
  case Let t xs x =>
    exact ⟨known_many_pure c recBody xs _ _ h.1,
      known_one_pure c recBody x _ _ h.2⟩
  case Handle t x y => exact known_one_pure c recBody x _ _ h
  case Letrec t l ws fs x => exact known_one_pure c recBody x _ _ h
  case Op t o xs =>
    have ha := known_many_pure c recBody xs vs g h.1
    have hp : closLang.pure (Op t o ((clos_known.Aux.many c recBody xs vs g).1.map Prod.fst)) :=
      by simpa only [closLang.pure] using And.intro ha h.2
    split
    · exact (clos_opProof.SmartOp_simp t o _).1.mpr hp
    · simpa only [closLang.pure, pure_op] using And.intro ha True.intro
    · simpa only [closLang.pure, pure_op] using And.intro ha True.intro
termination_by sizeOf e

theorem known_many_pure (c : config) (recBody : clos_known.Aux.Inline) (es : List exp)
    (vs : List val_approx) (g : G) (h : ∀ e ∈ es, closLang.pure e) :
    ∀ e ∈ (clos_known.Aux.many c recBody es vs g).1.map Prod.fst, closLang.pure e := by
  cases es with
  | nil => simp [clos_known.Aux.many]
  | cons x xs =>
    simp only [clos_known.Aux.many, List.map_cons, List.forall_mem_cons]
    exact ⟨known_one_pure c recBody x _ _ (h x (List.mem_cons_self)),
      known_many_pure c recBody xs _ _ (fun e he => h e (List.mem_cons_of_mem _ he))⟩
termination_by sizeOf es
end

theorem known_db_lookup (d : db_vars.db_var_set) (n k : Nat) (s : num_set) :
    sptree.lookup n (db_vars.db_to_set_acc k d s) =
      if db_vars.has_var (n+k) d then some () else sptree.lookup n s := by
  induction d generalizing k s with
  | Empty => simp [db_vars.db_to_set_acc, db_vars.has_var]
  | Var v =>
    simp only [db_vars.db_to_set_acc, db_vars.has_var]
    by_cases hv : v < k
    · have hn : ¬n+k = v := by omega
      simp only [if_pos hv, if_neg hn]
    · rw [if_neg hv, _root_.Aux.lookup_insert]
      have he : n = v-k ↔ n+k = v := by omega
      simp only [he]
      by_cases h : n+k = v <;> simp [h]
  | Shift j d ih =>
    simpa only [db_vars.db_to_set_acc, db_vars.has_var, Nat.add_assoc] using ih (k+j) s
  | Union a b ia ib =>
    simp only [db_vars.db_to_set_acc, db_vars.has_var, ia, ib]
    by_cases ha : db_vars.has_var (n+k) a <;> by_cases hb : db_vars.has_var (n+k) b <;>
      simp [ha, hb]

theorem known_closed_fv (e : exp) (h : clos_known.closed e) (i : Nat) : ¬fv i [e] := by
  intro hi
  have hd := known_db_lookup (clos_known.free [e]).2 i 0 LN
  have hh := (known_free_list [e] i).mp hi
  simp only [Nat.add_zero, if_pos hh] at hd
  have he : db_vars.db_to_set (clos_known.free [e]).2 = LN := h
  change sptree.lookup i (db_vars.db_to_set (clos_known.free [e]).2) = some () at hd
  rw [he] at hd
  simp only [sptree.lookup] at hd
  cases hd

end Aux.M10PartB

namespace clos_knownProof
open HOL closLang closSem closProps backend_common backendProps clos_known
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: !opn aenv g0 a g.
     known_op opn aenv g0 = (a, g) ==>
     !i. i ∈ domain g /\ (i ∈ domain g0 ==> lookup i g <> lookup i g0) ==>
         i ∈ SET_OF_BAG (op_gbag opn) -/
theorem known_op_changed_globals :
    ∀ opn aenv g0 a g,
       known_op opn aenv g0 = (a, g) →
       ∀ i, i ∈ sptree.domain g ∧ (i ∈ sptree.domain g0 → sptree.lookup i g ≠ sptree.lookup i g0) →
           i ∈ SET_OF_BAG (op_gbag opn) := by
  intro opn aenv g0 a g h i ⟨hd, hc⟩
  apply Classical.byContradiction
  intro hn
  have he : sptree.lookup i g = sptree.lookup i g0 := by
    simpa only [h] using _root_.Aux.M10PartB.known_op_lookup opn aenv g0 i hn
  obtain ⟨v, hv⟩ := (_root_.Aux.mem_domain g i).mp hd
  have hv0 : sptree.lookup i g0 = some v := he.symm.trans hv
  exact hc ((_root_.Aux.mem_domain g0 i).mpr ⟨v, hv0⟩) he

/- HOL4: !c xs aenv g0 alist g.
     known c xs aenv g0 = (alist, g) ==>
     !i. i ∈ domain g ∧ (i ∈ domain g0 ==> lookup i g <> lookup i g0) ==>
         i ∈ SET_OF_BAG (elist_globals xs) -/
theorem known_changed_globals :
    ∀ c xs aenv g0 alist g,
       known c xs aenv g0 = (alist, g) →
       ∀ i, i ∈ sptree.domain g ∧ (i ∈ sptree.domain g0 → sptree.lookup i g ≠ sptree.lookup i g0) →
           i ∈ SET_OF_BAG (elist_globals xs) := by
  intro c xs aenv g0 alist g h i ⟨hd, hc⟩
  apply Classical.byContradiction
  intro hn
  have he : sptree.lookup i (known c xs aenv g0).2 = sptree.lookup i g0 := by
    unfold known
    exact _root_.Aux.M10PartB.known_many_lookup c _ xs aenv g0 i hn
  rw [h] at he
  obtain ⟨v, hv⟩ := (_root_.Aux.mem_domain g i).mp hd
  exact hc ((_root_.Aux.mem_domain g0 i).mpr ⟨v, he.symm.trans hv⟩) he

/- HOL4: !c xs aenv g0 eas1 g1.
     known c xs aenv g0 = (eas1, g1) /\
     elist_globals xs = {||} ==> g0 = g1 -/
theorem known_unchanged_globals :
    ∀ c xs aenv g0 eas1 g1,
       known c xs aenv g0 = (eas1, g1) ∧
       elist_globals xs = EMPTY_BAG → g0 = g1 := by
  intro c xs aenv g0 eas1 g1 ⟨he, hz⟩
  have hh : (known c xs aenv g0).2 = g0 := by
    unfold known
    exact _root_.Aux.M10PartB.known_many_unchanged c _ xs aenv g0 hz
  simpa only [he] using hh.symm

/- HOL4: !opn aenv g0 a g.
     known_op opn aenv g0 = (a, g) ==>
       BAG_OF_SET (domain g) ≤ BAG_OF_SET (domain g0) ⊎ (op_gbag opn) -/
theorem known_op_changed_globals_alt :
    ∀ opn aenv g0 a g,
       known_op opn aenv g0 = (a, g) →
         SUB_BAG (BAG_OF_SET (sptree.domain g)) (BAG_UNION (BAG_OF_SET (sptree.domain g0)) (op_gbag opn)) := by
  intro opn aenv g0 a g h i n hn
  change n ≤ (if i ∈ sptree.domain g then 1 else 0) at hn
  change n ≤ (if i ∈ sptree.domain g0 then 1 else 0) + op_gbag opn i
  by_cases hd : i ∈ sptree.domain g
  · simp only [if_pos hd] at hn
    by_cases hd0 : i ∈ sptree.domain g0
    · simp only [if_pos hd0]
      omega
    · simp only [if_neg hd0]
      have hm := known_op_changed_globals opn aenv g0 a g h i
        ⟨hd, fun hi => False.elim (hd0 hi)⟩
      change 1 ≤ op_gbag opn i at hm
      omega
  · simp only [if_neg hd] at hn
    omega

/- HOL4: !opn aenv g0 a g.
     known_op opn aenv g0 = (a, g) ==>
       domain g ⊆ domain g0 ∪ SET_OF_BAG (op_gbag opn) -/
theorem known_op_changed_globals_alt_set :
    ∀ opn aenv g0 a g,
       known_op opn aenv g0 = (a, g) →
         SUBSET (sptree.domain g) (UNION (sptree.domain g0) (SET_OF_BAG (op_gbag opn))) := by
  intro opn aenv g0 a g h i hd
  by_cases hn : i ∈ SET_OF_BAG (op_gbag opn)
  · exact Or.inr hn
  · have he : sptree.lookup i g = sptree.lookup i g0 := by
      simpa only [h] using _root_.Aux.M10PartB.known_op_lookup opn aenv g0 i hn
    obtain ⟨v, hv⟩ := (_root_.Aux.mem_domain g i).mp hd
    exact Or.inl ((_root_.Aux.mem_domain g0 i).mpr ⟨v, he.symm.trans hv⟩)

/- HOL4: !c xs aenv g0 alist g.
     known c xs aenv g0 = (alist, g) ==>
       BAG_OF_SET (domain g) ≤ BAG_OF_SET (domain g0) ⊎ (elist_globals xs) -/
theorem known_changed_globals_alt :
    ∀ c xs aenv g0 alist g,
       known c xs aenv g0 = (alist, g) →
         SUB_BAG (BAG_OF_SET (sptree.domain g)) (BAG_UNION (BAG_OF_SET (sptree.domain g0)) (elist_globals xs)) := by
  intro c xs aenv g0 alist g h i n hn
  change n ≤ (if i ∈ sptree.domain g then 1 else 0) at hn
  change n ≤ (if i ∈ sptree.domain g0 then 1 else 0) + elist_globals xs i
  by_cases hd : i ∈ sptree.domain g
  · simp only [if_pos hd] at hn
    by_cases hd0 : i ∈ sptree.domain g0
    · simp only [if_pos hd0]; omega
    · simp only [if_neg hd0]
      have hm := known_changed_globals c xs aenv g0 alist g h i
        ⟨hd, fun hi => False.elim (hd0 hi)⟩
      change 1 ≤ elist_globals xs i at hm
      omega
  · simp only [if_neg hd] at hn
    omega

/- HOL4: !c xs aenv g0 alist g.
     known c xs aenv g0 = (alist, g) ==>
       domain g ⊆ domain g0 ∪ SET_OF_BAG (elist_globals xs) -/
theorem known_changed_globals_alt_set :
    ∀ c xs aenv g0 alist g,
       known c xs aenv g0 = (alist, g) →
         SUBSET (sptree.domain g) (UNION (sptree.domain g0) (SET_OF_BAG (elist_globals xs))) := by
  intro c xs aenv g0 alist g h i hi
  by_cases hd : i ∈ sptree.domain g0
  · exact Or.inl hd
  · exact Or.inr (known_changed_globals c xs aenv g0 alist g h i ⟨hi, fun h => False.elim (hd h)⟩)

/- HOL4: !co n k. first_n_exps co (n + k) = first_n_exps co k ++ first_n_exps (shift_seq k co) n -/
theorem first_n_exps_shift_seq {α β γ : Type} :
    ∀ (co : Nat → α × β × γ) n k, first_n_exps co (n + k) = first_n_exps co k ++ first_n_exps (shift_seq k co) n := by
  intro co n k
  unfold first_n_exps
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
    simp only [Nat.succ_add, GENLIST, _root_.Aux.SNOC_eq, ih, shift_seq, List.append_assoc]

/- HOL4: !k n. k < n ==> !co. MEM (FST (SND (co k))) (first_n_exps co n) -/
theorem MEM_first_n_exps {α β γ : Type} :
    ∀ k n, k < n → ∀ (co : Nat → α × β × γ), MEM (Prod.fst (Prod.snd (co k))) (first_n_exps co n) := by
  intro k n h co
  unfold first_n_exps
  rw [_root_.Aux.GENLIST_eq]
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩

/- HOL4: !es co. unique_set_globals es co ==> !k. unique_set_globals es (shift_seq k co) -/
theorem unique_set_globals_shift_seq {α β : Type} :
    ∀ es (co : Nat → α × List exp × β), unique_set_globals es co → ∀ k, unique_set_globals es (shift_seq k co) := by
  intro es co h k n i
  have hb := h (n+k) i
  rw [first_n_exps_shift_seq, List.flatten_append, ← List.append_assoc,
    elist_globals_append, elist_globals_append] at hb
  rw [elist_globals_append]
  change elist_globals es i + elist_globals ((first_n_exps (shift_seq k co) n).flatten) i ≤ 1
  change (elist_globals es i + elist_globals ((first_n_exps co k).flatten) i) +
    elist_globals ((first_n_exps (shift_seq k co) n).flatten) i ≤ 1 at hb
  omega

/- HOL4: !es xs env s1 s2 res. unique_set_globals xs s1.compile_oracle /\
   evaluate (es,env,s1) = (res, s2) ==> unique_set_globals xs s2.compile_oracle -/
theorem unique_set_globals_evaluate {κ φ : Type} :
    ∀ es xs env (s1 : state κ φ) s2 res, unique_set_globals xs s1.compile_oracle ∧
     evaluate (es, env, s1) = (res, s2) → unique_set_globals xs s2.compile_oracle := by
  intro es xs env s1 s2 res ⟨hu, he⟩
  obtain ⟨n, hn, _⟩ := closProps.evaluate_code he
  rw [hn]
  exact unique_set_globals_shift_seq xs s1.compile_oracle hu n

/- HOL4: (unique_set_globals (x1::x2::xs) co ==>
     unique_set_globals [x1] co /\ unique_set_globals (x2::xs) co) /\
  (unique_set_globals [If t x1 x2 x3] co ==>
     unique_set_globals [x1] co /\ unique_set_globals [x2] co /\ unique_set_globals [x3] co) /\
  (unique_set_globals [Let t xs x2] co ==>
     unique_set_globals xs co /\ unique_set_globals [x2] co) /\
  (unique_set_globals [Raise t x1] co ==>
     unique_set_globals [x1] co) /\
  (unique_set_globals [Handle t x1 x2] co ==>
     unique_set_globals [x1] co /\ unique_set_globals [x2] co) /\
  (unique_set_globals [Op t opn xs] co ==>
     unique_set_globals xs co) /\
  (unique_set_globals [Fn src_name loc_opt vsopt num_args x1] co ==>
     unique_set_globals [x1] co) /\
  (unique_set_globals [Letrec src_names loc_opt vsopt fns x1] co ==>
     unique_set_globals [x1] co /\ unique_set_globals (MAP SND fns) co) /\
  (unique_set_globals [App t loc_opt x1 xs] co ==>
     unique_set_globals [x1] co /\ unique_set_globals xs co) /\
  (unique_set_globals [Tick t x1] co ==>
     unique_set_globals [x1] co) /\
  (unique_set_globals [Call t ticks dest xs] co ==>
     unique_set_globals xs co) -/
theorem unique_set_globals_subexps {α β : Type} :
    ∀ x1 x2 xs (co : Nat → α × List exp × β) t x3 opn src_name loc_opt vsopt num_args src_names fns ticks dest,
    (unique_set_globals (x1::x2::xs) co →
       unique_set_globals [x1] co ∧ unique_set_globals (x2::xs) co) ∧
    (unique_set_globals [If t x1 x2 x3] co →
       unique_set_globals [x1] co ∧ unique_set_globals [x2] co ∧ unique_set_globals [x3] co) ∧
    (unique_set_globals [Let t xs x2] co →
       unique_set_globals xs co ∧ unique_set_globals [x2] co) ∧
    (unique_set_globals [Raise t x1] co →
       unique_set_globals [x1] co) ∧
    (unique_set_globals [Handle t x1 x2] co →
       unique_set_globals [x1] co ∧ unique_set_globals [x2] co) ∧
    (unique_set_globals [Op t opn xs] co →
       unique_set_globals xs co) ∧
    (unique_set_globals [Fn src_name loc_opt vsopt num_args x1] co →
       unique_set_globals [x1] co) ∧
    (unique_set_globals [Letrec src_names loc_opt vsopt fns x1] co →
       unique_set_globals [x1] co ∧ unique_set_globals (MAP Prod.snd fns) co) ∧
    (unique_set_globals [App t loc_opt x1 xs] co →
       unique_set_globals [x1] co ∧ unique_set_globals xs co) ∧
    (unique_set_globals [Tick t x1] co →
       unique_set_globals [x1] co) ∧
    (unique_set_globals [Call t ticks dest xs] co →
       unique_set_globals xs co) := by
  intro x1 x2 xs co t x3 opn src_name loc_opt vsopt num_args src_names fns ticks dest
  repeat' apply And.intro
  all_goals intro h
  all_goals repeat' apply And.intro
  all_goals
    apply _root_.Aux.M10PartB.known_unique_subbag _ _ co h
    intro i n hi
    simp only [BAG_INN, elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hi ⊢
    omega

/- HOL4: !es co. unique_set_globals es co ==> BAG_ALL_DISTINCT (elist_globals es) -/
theorem unique_set_globals_IMP_es_distinct_elist_globals {α β : Type} :
    ∀ es (co : Nat → α × List exp × β), unique_set_globals es co → BAG_ALL_DISTINCT (elist_globals es) := by
  intro es co h
  simpa only [first_n_exps, GENLIST, List.flatten_nil, List.append_nil] using h 0

/- HOL4: set_globals e = {||} ==> (unique_set_globals [e] co <=> unique_set_globals [] co) -/
theorem set_globals_empty_unique_set_globals {α β : Type} :
    ∀ e (co : Nat → α × List exp × β),
    set_globals e = EMPTY_BAG → (unique_set_globals [e] co ↔ unique_set_globals [] co) := by
  intro e co he
  constructor <;> intro h n <;>
    simpa only [List.singleton_append, List.nil_append, elist_globals, he,
      HOL.BAG_ALL_DISTINCT, HOL.BAG_UNION, HOL.EMPTY_BAG, Nat.zero_add] using h n

/- HOL4: unique_set_globals es co ==> unique_set_globals [] co -/
theorem nil_unique_set_globals {α β : Type} :
    ∀ es (co : Nat → α × List exp × β), unique_set_globals es co → unique_set_globals [] co := by
  intro es co h n i
  have hb := h n i
  rw [elist_globals_append] at hb
  change elist_globals ((first_n_exps co n).flatten) i ≤ 1
  change elist_globals es i + elist_globals ((first_n_exps co n).flatten) i ≤ 1 at hb
  omega

/- HOL4: (∀n m. val_approx_sgc_free (ClosNoInline m n)) ∧
  (∀s n m e. val_approx_sgc_free (Clos m n e s) ⇔ set_globals e = {||}) ∧
  (∀vas tag. val_approx_sgc_free (Tuple tag vas) ⇔ EVERY val_approx_sgc_free vas) ∧
  (∀v8. val_approx_sgc_free (Int v8)) ∧ val_approx_sgc_free Other ∧ val_approx_sgc_free Impossible -/
theorem val_approx_sgc_free_def :
    (∀ n m, val_approx_sgc_free (ClosNoInline m n)) ∧
    (∀ s n m e, val_approx_sgc_free (Clos m n e s) ↔ set_globals e = EMPTY_BAG) ∧
    (∀ vas tag, val_approx_sgc_free (Tuple tag vas) ↔ EVERY val_approx_sgc_free vas) ∧
    (∀ v8, val_approx_sgc_free (.Int v8)) ∧ val_approx_sgc_free Other ∧ val_approx_sgc_free Impossible := by
  simp [val_approx_sgc_free, Aux.all, _root_.Aux.M10PartB.all_list]

/- HOL4: !a1 a2. val_approx_sgc_free a1 /\ val_approx_sgc_free a2 ==>
   val_approx_sgc_free (merge a1 a2) -/
theorem val_approx_sgc_free_merge :
    ∀ a1 a2, val_approx_sgc_free a1 ∧ val_approx_sgc_free a2 →
     val_approx_sgc_free (merge a1 a2) := by
  intro a1 a2 h
  exact _root_.Aux.M10PartB.all_merge _ a1 a2 h.1 h.2

/- HOL4: (val_approx_val Other v ⇔ T) ∧ (val_approx_val (Int i) v ⇔ v = Number i) ∧
  (val_approx_val (Tuple tg vas) v ⇔ ∃vs. v = Block tg vs ∧ LIST_REL val_approx_val vas vs) ∧
  (val_approx_val (ClosNoInline m n) v ⇔
   (∃env b. v = Closure (SOME m) [] env n b) ∨
   ∃env base fs j. (m = base + 2 * j ∧ n = FST fs❲j❳) ∧ v = Recclosure (SOME base) [] env fs j ∧ j < LENGTH fs) ∧
  (val_approx_val (Clos m n b1 s) v ⇔ ∃env. v = Closure (SOME m) [] env n b1) ∧ (val_approx_val Impossible v ⇔ F) -/
theorem val_approx_val_simps :
    ∀ v i tg vas m n b1 s,
    (val_approx_val Other v ↔ True) ∧ (val_approx_val (.Int i) v ↔ v = Number i) ∧
    (val_approx_val (Tuple tg vas) v ↔ ∃ vs, v = Block tg vs ∧ LIST_REL val_approx_val vas vs) ∧
    (val_approx_val (ClosNoInline m n) v ↔
     (∃ env b, v = Closure (some m) [] env n b) ∨
     ∃ env base fs j, (m = base + 2 * j ∧ n = Prod.fst (EL j fs)) ∧ v = Recclosure (some base) [] env fs j ∧ j < LENGTH fs) ∧
    (val_approx_val (Clos m n b1 s) v ↔ ∃ env, v = Closure (some m) [] env n b1) ∧ (val_approx_val Impossible v ↔ False) := by
  intro v i tg vas m n b1 s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => True.intro, fun _ => .other v⟩
  · constructor
    · intro h
      cases h
      rfl
    · rintro rfl
      exact .int i
  · constructor
    · intro h
      cases h with
      | tuple _ h => exact ⟨_, rfl, (_root_.Aux.M10PartB.known_apxs_iff _ _).mp h⟩
    · rintro ⟨vs, rfl, h⟩
      exact .tuple tg ((_root_.Aux.M10PartB.known_apxs_iff _ _).mpr h)
  · constructor
    · intro h
      cases h with
      | noinline _ _ env b => exact Or.inl ⟨env, b, rfl⟩
      | recursive base env fs j hj => exact Or.inr ⟨env, base, fs, j, ⟨rfl, rfl⟩, rfl, hj⟩
    · rintro (⟨env, b, rfl⟩ | ⟨env, base, fs, j, ⟨hm, hn⟩, hv, hj⟩)
      · exact .noinline m n env b
      · subst m
        subst n
        subst v
        exact .recursive base env fs j hj
  · constructor
    · intro h
      cases h
      exact ⟨_, rfl⟩
    · rintro ⟨env, rfl⟩
      exact .clos m n b1 s env
  · constructor
    · intro h
      cases h
    · intro h
      exact False.elim h

/- HOL4: !a1 v. val_approx_val a1 v ==> !a2. val_approx_val (merge a1 a2) v -/
theorem val_approx_val_merge_I_lemma :
    ∀ a1 v, val_approx_val a1 v → ∀ a2, val_approx_val (merge a1 a2) v := by
  intro a1 v h a2
  exact _root_.Aux.M10PartB.approx_merge_left a1 a2 v h

/- HOL4: !a1 v a2.
     val_approx_val a1 v \/ val_approx_val a2 v ==>
     val_approx_val (merge a1 a2) v -/
theorem val_approx_val_merge_I :
    ∀ a1 v a2,
       val_approx_val a1 v ∨ val_approx_val a2 v →
       val_approx_val (merge a1 a2) v := by
  intro a1 v a2 h
  rcases h with h | h
  · exact _root_.Aux.M10PartB.approx_merge_left a1 a2 v h
  · exact _root_.Aux.M10PartB.approx_merge_right a1 a2 v h

/- HOL4: !es env s0 res s.
     closSem$evaluate (es, env, s0) = (res, s) ==>
       ?k. s.compile_oracle = shift_seq k s0.compile_oracle -/
theorem evaluate_IMP_shift_seq {κ φ : Type} :
    ∀ es env (s0 : state κ φ) res s,
       closSem.evaluate (es, env, s0) = (res, s) →
         ∃ k, s.compile_oracle = shift_seq k s0.compile_oracle := by
  intro es env s0 res s h
  obtain ⟨n, hn, _⟩ := closProps.evaluate_code h
  exact ⟨n, hn⟩

/- HOL4: !co. shift_seq 0 co = co -/
theorem shift_seq_zero {α : Type} :
    ∀ (co : Nat → α), shift_seq 0 co = co := by
  intro co
  funext n
  simp [shift_seq]

/- HOL4: !co k1 k2. shift_seq k2 (shift_seq k1 co) = shift_seq (k1 + k2) co -/
theorem shift_seq_add {α : Type} :
    ∀ (co : Nat → α) k1 k2, shift_seq k2 (shift_seq k1 co) = shift_seq (k1 + k2) co := by
  intro co k1 k2
  funext n
  simp [shift_seq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/- HOL4: do_install xs s0 = (res, s) ==>
     ?k. s.compile_oracle = shift_seq k s0.compile_oracle -/
theorem do_install_IMP_shift_seq {κ φ : Type} :
    ∀ xs (s0 : state κ φ) res s,
    do_install xs s0 = (res, s) →
       ∃ k, s.compile_oracle = shift_seq k s0.compile_oracle := by
  intro xs s0 res s h
  unfold do_install at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · split at h
        · split at h
          · split at h <;> cases h <;> exact ⟨1, rfl⟩
          · cases h; exact ⟨0, (shift_seq_zero _).symm⟩
        · cases h; exact ⟨0, (shift_seq_zero _).symm⟩
      · cases h; exact ⟨0, (shift_seq_zero _).symm⟩
    · cases h; exact ⟨0, (shift_seq_zero _).symm⟩
  · cases h; exact ⟨0, (shift_seq_zero _).symm⟩

/- HOL4: evaluate_app lopt f args s0 = (res, s) ==>
     ?k. s.compile_oracle = shift_seq k s0.compile_oracle -/
theorem evaluate_app_IMP_shift_seq {κ φ : Type} :
    ∀ lopt f args (s0 : state κ φ) res s,
    evaluate_app lopt f args s0 = (res, s) →
       ∃ k, s.compile_oracle = shift_seq k s0.compile_oracle := by
  intro lopt f args s0 res s h
  obtain ⟨n, hn, _⟩ := closProps.evaluate_app_code h
  exact ⟨n, hn⟩

/- HOL4: state_globals_approx (s with clock updated_by f) g ⇔
   state_globals_approx s g -/
theorem state_globals_approx_clock_fupd {κ φ : Type} :
    ∀ (s : state κ φ) (f : Nat → Nat) g,
    state_globals_approx { s with clock := f s.clock } g ↔
     state_globals_approx s g := by
  intros
  rfl

/- HOL4: state_globals_approx (dec_clock n s) g ⇔ state_globals_approx s g -/
theorem state_globals_approx_dec_clock {κ φ : Type} :
    ∀ n (s : state κ φ) g, state_globals_approx (dec_clock n s) g ↔ state_globals_approx s g := by
  intros
  rfl

/- HOL4: state_globals_approx (s with refs updated_by f) g ⇔
   state_globals_approx s g -/
theorem state_globals_approx_refsfupd {κ φ : Type} :
    ∀ (s : state κ φ) (f : fmap Nat (closSem.ref v) → fmap Nat (closSem.ref v)) g,
    state_globals_approx { s with refs := f s.refs } g ↔
     state_globals_approx s g := by
  intros
  rfl

/- HOL4: state_globals_approx (s with ffi updated_by f) g ⇔
   state_globals_approx s g -/
theorem state_globals_approx_ffifupd {κ φ ψ : Type} :
    ∀ (s : state κ φ) (f : ffi_state φ → ffi_state ψ) g,
    state_globals_approx
      (⟨s.globals, s.refs, f s.ffi, s.clock, s.compile, s.compile_oracle,
        s.code, s.max_app, s.ptr_eq_oracle⟩ : state κ ψ) g ↔ state_globals_approx s g := by
  intros
  rfl

/- HOL4: state_globals_approx (s with code updated_by f) g ⇔
   state_globals_approx s g -/
theorem state_globals_approx_codeupd {κ φ : Type} :
    ∀ (s : state κ φ) (f : fmap Nat (Nat × exp × metadata) → fmap Nat (Nat × exp × metadata)) g,
    state_globals_approx { s with code := f s.code } g ↔
     state_globals_approx s g := by
  intros
  rfl

/- HOL4: state_globals_approx (s with compile_oracle updated_by f) g ⇔
   state_globals_approx s g -/
theorem state_globals_approx_coupd {κ φ : Type} :
    ∀ (s : state κ φ) (f : clos_co κ → clos_co κ) g,
    state_globals_approx { s with compile_oracle := f s.compile_oracle } g ↔
     state_globals_approx s g := by
  intros
  rfl

/- HOL4: state_globals_approx (s with ptr_eq_oracle updated_by f) g ⇔
   state_globals_approx s g -/
theorem state_globals_approx_ptr_eq_oracleupd {κ φ : Type} :
    ∀ (s : state κ φ) (f : (Nat → Nat → Prop) → (Nat → Nat → Prop)) g,
    state_globals_approx { s with ptr_eq_oracle := f s.ptr_eq_oracle } g ↔
     state_globals_approx s g := by
  intros
  rfl

/- HOL4: mglobals_extend s gs s -/
theorem mglobals_extend_refl {α : Type} :
    ∀ (s : List (Option α)) gs, mglobals_extend s gs s := by
  intro s gs
  constructor
  · intro k h
    exact Or.inl h
  · intro k a h
    exact h.1

/- HOL4: !s0 s1 s2 g1 g2. mglobals_extend s0 g1 s1 ∧ mglobals_extend s1 g2 s2 ⇒
   mglobals_extend s0 (g1 ∪ g2) s2 -/
theorem mglobals_extend_trans {α : Type} :
    ∀ (s0 : List (Option α)) s1 s2 g1 g2, mglobals_extend s0 g1 s1 ∧ mglobals_extend s1 g2 s2 →
     mglobals_extend s0 (UNION g1 g2) s2 := by
  intro s0 s1 s2 g1 g2 ⟨h1, h2⟩
  constructor
  · intro k hk
    rcases h2.1 k hk with hm | hg
    · rcases h1.1 k hm with hm | hg
      · exact Or.inl hm
      · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr hg)
  · intro k a ⟨hk, hn⟩
    apply h1.2 k a
    constructor
    · exact h2.2 k a ⟨hk, fun hg => hn (Or.inr hg)⟩
    · exact fun hg => hn (Or.inl hg)

/- HOL4: !s0 s g1 g2. mglobals_extend s0 g1 s ∧ g1 ⊆ g2 ⇒ mglobals_extend s0 g2 s -/
theorem mglobals_extend_SUBSET {α : Type} :
    ∀ (s0 : List (Option α)) s g1 g2, mglobals_extend s0 g1 s ∧ SUBSET g1 g2 → mglobals_extend s0 g2 s := by
  intro s0 s g1 g2 ⟨h, hsub⟩
  constructor
  · intro k hk
    rcases h.1 k hk with hm | hg
    · exact Or.inl hm
    · exact Or.inr (hsub k hg)
  · intro k a ⟨hk, hn⟩
    exact h.2 k a ⟨hk, fun hg => hn (hsub k hg)⟩

/- HOL4: !sp1 sp2 sp3. subspt sp1 sp3 ∧ better_definedg sp1 sp2 ∧ better_definedg sp2 sp3 ⇒
   subspt sp1 sp2 -/
theorem subspt_better_definedg :
    ∀ sp1 sp2 sp3, sptree.subspt sp1 sp3 ∧ clos_knownProps.better_definedg sp1 sp2 ∧ clos_knownProps.better_definedg sp2 sp3 →
     sptree.subspt sp1 sp2 := by
  intro sp1 sp2 sp3 ⟨hsub, h12, h23⟩
  apply _root_.Aux.M10PartB.spt_subspt_of_lookup
  intro k v hv
  have hd : k ∈ sptree.domain sp1 := (_root_.Aux.mem_domain sp1 k).mpr ⟨v, hv⟩
  obtain ⟨hd2, ha⟩ := h12 k hd
  have hb := (h23 k hd2).2
  have h3 := _root_.Aux.subspt_lookup sp1 sp3 k v hsub hv
  obtain ⟨w, hw⟩ := (_root_.Aux.mem_domain sp2 k).mp hd2
  simp only [hv, hw, h3, THE, clos_knownProps.subapprox] at ha hb
  have he : v = w := by
    rw [← hb, _root_.Aux.M10PartB.known_merge_comm, ha]
  simpa only [he] using hw

/- HOL4: ∀c es1 as1 g0 al1 g1 es2 as2 al2 g2.
     known c es1 as1 g0 = (al1, g1) ∧ known c es2 as2 g1 = (al2, g2) ∧
     subspt g0 g2 ∧ BAG_DISJOINT (elist_globals es1) (elist_globals es2) ⇒
     subspt g0 g1 ∧ subspt g1 g2 -/
theorem subspt_known_elist_globals :
    ∀ c es1 as1 g0 al1 g1 es2 as2 al2 g2,
       known c es1 as1 g0 = (al1, g1) ∧ known c es2 as2 g1 = (al2, g2) ∧
       sptree.subspt g0 g2 ∧ BAG_DISJOINT (elist_globals es1) (elist_globals es2) →
       sptree.subspt g0 g1 ∧ sptree.subspt g1 g2 := by
  intro c es1 as1 g0 al1 g1 es2 as2 al2 g2 ⟨he1, he2, hs, hd⟩
  apply _root_.Aux.M10PartB.spt_subspt_disjoint g0 g1 g2 _ _ hs hd
  · intro k hk
    simpa only [he1] using _root_.Aux.M10PartB.known_lookup c es1 as1 g0 k hk
  · intro k hk
    simpa only [he2] using _root_.Aux.M10PartB.known_lookup c es2 as2 g1 k hk

/- HOL4: ∀c es as1 g0 al1 g1 opn as2 g2 a.
      known c es as1 g0 = (al1,g1) ∧ known_op opn as2 g1 = (a,g2) ∧ subspt g0 g2 ∧
      BAG_DISJOINT (op_gbag opn) (elist_globals es) ⇒
      subspt g0 g1 ∧ subspt g1 g2 -/
theorem subspt_known_op_elist_globals :
    ∀ c es as1 g0 al1 g1 opn as2 g2 a,
        known c es as1 g0 = (al1, g1) ∧ known_op opn as2 g1 = (a, g2) ∧ sptree.subspt g0 g2 ∧
        BAG_DISJOINT (op_gbag opn) (elist_globals es) →
        sptree.subspt g0 g1 ∧ sptree.subspt g1 g2 := by
  intro c es as1 g0 al1 g1 opn as2 g2 a ⟨he1, he2, hs, hd⟩
  have hd' : BAG_DISJOINT (elist_globals es) (op_gbag opn) := by
    apply (_root_.Aux.DISJOINT_iff _ _).mpr
    intro k ⟨hk, ho⟩
    exact (_root_.Aux.DISJOINT_iff _ _).mp hd k ⟨ho, hk⟩
  apply _root_.Aux.M10PartB.spt_subspt_disjoint g0 g1 g2 _ _ hs hd'
  · intro k hk
    simpa only [he1] using _root_.Aux.M10PartB.known_lookup c es as1 g0 k hk
  · intro k hk
    simpa only [he2] using _root_.Aux.M10PartB.known_op_lookup opn as2 g1 k hk

/- HOL4: fv_max n [Op t op xs] ⇒ fv_max n [SmartOp t op xs] -/
theorem fv_max_SmartOp :
    ∀ n t op xs, fv_max n [Op t op xs] → fv_max n [clos_op.SmartOp t op xs] := by
  intro n t op xs h i hi
  exact h i (clos_opProof.fv1_SmartOp t op xs i hi)

/- HOL4: !n xs. fv n xs <=> has_var n (SND (free xs)) -/
theorem fv_alt :
    ∀ n xs, fv n xs ↔ db_vars.has_var n (Prod.snd (free xs)) := by
  intro n xs
  exact _root_.Aux.M10PartB.known_free_list xs n

/- HOL4: fv1 n x = has_var n (SND (free [x])) -/
theorem fv1_alt :
    ∀ n x, fv1 n x = db_vars.has_var n (Prod.snd (free [x])) := by
  intro n x
  exact propext (_root_.Aux.M10PartB.known_free_list [x] n)

/- HOL4: (fv_max n [] <=> T) /\
   (fv_max n (x::y::xs) <=> fv_max n [x] /\ fv_max n (y::xs)) /\
   (fv_max n [Var tr v] <=> v < n) /\
   (fv_max n [If tr x1 x2 x3] <=> fv_max n [x1] /\ fv_max n [x2] /\ fv_max n [x3]) /\
   (fv_max n [Let tr xs x1] <=> fv_max n xs /\ fv_max (n + LENGTH xs) [x1]) /\
   (fv_max n [Raise tr x1] <=> fv_max n [x1]) /\
   (fv_max n [Tick tr x1] <=> fv_max n [x1]) /\
   (fv_max n [Op tr opn xs] <=> fv_max n xs) /\
   (fv_max n [App tr lopt x1 xs] <=> fv_max n [x1] /\ fv_max n xs) /\
   (fv_max n [Fn src_name loc vs num_args x1] <=> fv_max (n + num_args) [x1]) /\
   (fv_max n [Letrec src_names loc vs fns x1] <=>
      EVERY (\(num_args, x). fv_max (n + num_args + LENGTH fns) [x]) fns /\
      fv_max (n + LENGTH fns) [x1]) /\
   (fv_max n [Handle tr x1 x2] <=> fv_max n [x1] /\ fv_max (n + 1) [x2]) /\
   (fv_max n [Call tr ticks dest xs] <=> fv_max n xs) -/
theorem fv_max_rw :
    ∀ n x y xs tr v x1 x2 x3 opn lopt src_name loc vs num_args src_names fns ticks dest,
    (fv_max n [] ↔ True) ∧
     (fv_max n (x::y::xs) ↔ fv_max n [x] ∧ fv_max n (y::xs)) ∧
     (fv_max n [Var tr v] ↔ v < n) ∧
     (fv_max n [If tr x1 x2 x3] ↔ fv_max n [x1] ∧ fv_max n [x2] ∧ fv_max n [x3]) ∧
     (fv_max n [Let tr xs x1] ↔ fv_max n xs ∧ fv_max (n + LENGTH xs) [x1]) ∧
     (fv_max n [Raise tr x1] ↔ fv_max n [x1]) ∧
     (fv_max n [Tick tr x1] ↔ fv_max n [x1]) ∧
     (fv_max n [Op tr opn xs] ↔ fv_max n xs) ∧
     (fv_max n [App tr lopt x1 xs] ↔ fv_max n [x1] ∧ fv_max n xs) ∧
     (fv_max n [Fn src_name loc vs num_args x1] ↔ fv_max (n + num_args) [x1]) ∧
     (fv_max n [Letrec src_names loc vs fns x1] ↔
        EVERY (fun (num_args, x) => fv_max (n + num_args + LENGTH fns) [x]) fns ∧
        fv_max (n + LENGTH fns) [x1]) ∧
     (fv_max n [Handle tr x1 x2] ↔ fv_max n [x1] ∧ fv_max (n + 1) [x2]) ∧
     (fv_max n [Call tr ticks dest xs] ↔ fv_max n xs) := by
  intro n x y xs tr v x1 x2 x3 opn lopt src_name loc vs num_args src_names fns ticks dest
  simp only [fv_max, fv, or_imp, forall_and, false_implies, implies_true, forall_const,
    forall_eq, Nat.add_assoc, _root_.Aux.M10PartB.shifted_bound, _root_.Aux.EVERY_iff]
  simp only [_root_.Aux.M10PartB.fv_shifted_bound,
    _root_.Aux.M10PartB.fv_function_bound, true_and, and_true, iff_self]

/- HOL4: !t trc i e. fv_max n [mk_Ticks t trc i e] <=> fv_max n [e] -/
theorem fv_max_mk_Ticks :
    ∀ n, ∀ t trc i e, fv_max n [mk_Ticks t trc i e] ↔ fv_max n [e] := by
  intro n t trc i e
  induction i generalizing trc e with
  | zero => rfl
  | succ i ih => simpa [mk_Ticks, fv_max, fv] using ih (trc+1) (Tick (t § trc) e)

/- HOL4: fv_max n (h::t) <=> fv_max n [h] /\ fv_max n t -/
theorem fv_max_cons :
    ∀ n h t, fv_max n (h::t) ↔ fv_max n [h] ∧ fv_max n t := by
  intro n h t
  cases t <;> simp [fv_max, fv, or_imp, forall_and]

/- HOL4: !xs ys n. fv_max n (xs ++ ys) <=> fv_max n xs /\ fv_max n ys -/
theorem fv_max_append :
    ∀ xs ys n, fv_max n (xs ++ ys) ↔ fv_max n xs ∧ fv_max n ys := by
  intro xs ys n
  simp [fv_max, fv_append, or_imp, forall_and]

/- HOL4: !m n xs. fv_max m xs /\ m <= n ==> fv_max n xs -/
theorem fv_max_less :
    ∀ m n xs, fv_max m xs ∧ m ≤ n → fv_max n xs := by
  intro m n xs ⟨h, hmn⟩ i hi
  exact Nat.lt_of_lt_of_le (h i hi) hmn

/- HOL4: ∀opn args g0 a g vs s0 v s.
    known_op opn args g0 = (a, g) /\ do_app opn vs s0 = Rval (v, s) /\
    LIST_REL val_approx_val args vs /\ state_globals_approx s0 g0 ==>
      state_globals_approx s g /\ val_approx_val a v -/
theorem known_op_correct_approx {κ φ : Type} :
    ∀ opn args g0 a g vs (s0 : state κ φ) v s,
      known_op opn args g0 = (a, g) ∧ do_app opn vs s0 = Rval (v, s) ∧
      LIST_REL val_approx_val args vs ∧ state_globals_approx s0 g0 →
        state_globals_approx s g ∧ val_approx_val a v := by
  intro opn args g0 a g vs s0 x s ⟨hk, hd, hl, hs⟩
  have hg := (_root_.Aux.M10PartB.app_globals hd).2.2
  have keep (hne : ∀ n, opn ≠ GlobOp (SetGlobal n)) : state_globals_approx s g0 := by
    rintro k y b ⟨hy, hb⟩
    rcases hg with h | ⟨n, _, ho, _⟩ | ⟨_, i, h⟩
    · rw [h] at hy; exact hs k y b ⟨hy, hb⟩
    · exact False.elim (hne n ho)
    · rw [h] at hy; exact hs k y b ⟨_root_.Aux.M10PartB.global_alloc hy, hb⟩
  have fail {β : Type} {p : β} (h : (Rerr (Rabort Rtype_error) : semanticPrimitives.result β v) = Rval p) :
      False := by cases h
  unfold known_op at hk
  split at hk
  · rename_i n
    cases hk
    refine ⟨keep (by intro m h; cases h), ?_⟩
    cases vs with
    | cons _ _ => exact False.elim hl
    | nil =>
      simp only [closSem.do_app] at hd
      split at hd
      · rename_i y hy
        cases hd
        cases hz : sptree.lookup n g0 with
        | none => exact .other _
        | some b => exact hs n x b ⟨hy, hz⟩
      · exact False.elim (fail hd)
  · rename_i n b bs
    cases hk
    refine ⟨?_, .other _⟩
    cases vs with
    | nil => exact False.elim hl
    | cons y ys =>
      cases ys with
      | cons _ _ => simp only [closSem.do_app] at hd; exact False.elim (fail hd)
      | nil =>
        simp only [closSem.do_app] at hd
        split at hd
        · cases hd
          rintro k z c ⟨hz, hc⟩
          rw [_root_.Aux.lookup_insert] at hc
          rcases _root_.Aux.M10PartB.global_set hz with ⟨rfl, rfl⟩ | ⟨hne, hz⟩
          · rw [if_pos rfl] at hc
            cases hc
            cases sptree.lookup k g0 with
            | none => exact hl.1
            | some b' => exact _root_.Aux.M10PartB.approx_merge_right b' b _ hl.1
          · rw [if_neg hne] at hc
            exact hs k z c ⟨hz, hc⟩
        · exact False.elim (fail hd)
  · rename_i t
    cases hk
    refine ⟨keep (by intro m h; cases h), ?_⟩
    simp only [closSem.do_app] at hd
    cases hd
    exact .tuple t ((_root_.Aux.M10PartB.known_apxs_iff _ _).mpr hl)
  · rename_i i
    cases hk
    refine ⟨keep (by intro m h; cases h), ?_⟩
    simp only [closSem.do_app] at hd
    cases vs with
    | nil => simp only [do_int_app] at hd; cases hd; exact .int i
    | cons _ _ => simp only [do_int_app] at hd; exact False.elim (fail hd)
  · rename_i t xs i
    have hkeep := keep (by intro m h; cases h)
    split at hk
    · rename_i hi
      cases hk
      refine ⟨hkeep, ?_⟩
      cases vs with
      | nil => exact False.elim hl
      | cons y ys => cases ys with
        | nil => exact False.elim hl.2
        | cons z zs => cases zs with
          | cons _ _ => exact False.elim hl.2.2
          | nil =>
            obtain ⟨h1, h2, _⟩ := hl
            cases h2
            cases h1 with
            | tuple _ hv =>
              have hv := _root_.Aux.M10PartB.related_list_index _ _ _
                ((_root_.Aux.M10PartB.known_apxs_iff _ _).mp hv)
              simp only [closSem.do_app] at hd
              split at hd
              · cases hd
                have hn : Num i = i.toNat := by
                  have hp : ∃ n : Nat, (if 0 ≤ i then i = (n : _root_.Int) else i = -(n : _root_.Int)) :=
                    ⟨i.toNat, by rw [if_pos hi.1]; omega⟩
                  have hh := Classical.epsilon_spec hp
                  rw [if_pos hi.1] at hh
                  have hh' : i = (Num i : _root_.Int) := hh
                  omega
                rw [hn]
                apply hv.2
                have := hi.2
                simp only [Int.ofNat_eq_natCast] at this
                omega
              · exact False.elim (fail hd)
    · cases hk
      exact ⟨hkeep, .other _⟩
  · cases vs with
    | nil => exact False.elim hl
    | cons _ _ => cases hl.1
  · cases vs with
    | nil => exact False.elim hl
    | cons y ys => cases ys with
      | nil => exact False.elim hl.2
      | cons _ _ => cases hl.2.1
  · rename_i h1 _ _ _ _ _ _ _
    cases hk
    refine ⟨?_, .other _⟩
    by_cases hx : ∃ n, opn = GlobOp (SetGlobal n)
    · obtain ⟨n, rfl⟩ := hx
      cases args with
      | cons b bs => exact False.elim (by simp_all)
      | nil => cases vs with
        | cons _ _ => exact False.elim hl
        | nil => simp only [closSem.do_app] at hd; exact False.elim (fail hd)
    · exact keep (fun n h => hx ⟨n, h⟩)

/- HOL4: ssgc_free s ==> !k. ssgc_free (s with compile_oracle := shift_seq k s.compile_oracle) -/
theorem ssgc_free_co_shift_seq {κ φ : Type} :
    ∀ (s : state κ φ),
    ssgc_free s → ∀ k, ssgc_free { s with compile_oracle := shift_seq k s.compile_oracle } := by
  intro s ⟨hc, hr, ht, hg, ho⟩ k
  exact ⟨hc, hr, ht, hg, fun n es aux h => ho (n+k) es aux h⟩

/- HOL4: !s. ssgc_free s ==>
   ssgc_free (s with <|compile_oracle := shift_seq 1 (s.compile_oracle);
                       code := s.code |++ SND (SND (s.compile_oracle 0));
                       ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle|>) -/
theorem ssgc_free_do_install {κ φ : Type} :
    ∀ (s : state κ φ), ssgc_free s →
      ssgc_free { s with
        compile_oracle := shift_seq 1 s.compile_oracle
        code := FUPDATE_LIST s.code (s.compile_oracle 0).2.2
        ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle } := by
  intro s hs
  refine ⟨?_, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
  · intro n m e md he
    have hz := (hs.2.2.2.2 0 _ _ rfl).2
    exact _root_.Aux.M10PartB.fmap_update_list_property
      (fun p : Nat × exp × metadata => set_globals p.2.1 = EMPTY_BAG)
      (s.compile_oracle 0).2.2 s.code
      (fun k p hp => hs.1 k p.1 p.2.1 p.2.2 hp)
      (fun p hp => (elglobals_EQ_EMPTY.mp hz) _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      n (m,e,md) he
  · intro n es aux he
    exact hs.2.2.2.2 (n+1) es aux he

/- HOL4: !vs s0 es s1. do_install vs s0 = (Rval es, s1) /\ ssgc_free s0 ==>
   ssgc_free s1 /\ EVERY esgc_free es /\ es ≠ [] /\
   s1.compile_oracle = shift_seq 1 s0.compile_oracle /\
   first_n_exps s0.compile_oracle 1 = [es] /\
   mglobals_extend s0.globals EMPTY s1.globals -/
theorem do_install_ssgc {κ φ : Type} :
    ∀ vs (s0 : state κ φ) es s1, do_install vs s0 = (Rval es, s1) ∧ ssgc_free s0 →
     ssgc_free s1 ∧ EVERY esgc_free es ∧ es ≠ [] ∧
     s1.compile_oracle = shift_seq 1 s0.compile_oracle ∧
     first_n_exps s0.compile_oracle 1 = [es] ∧
     mglobals_extend s0.globals EMPTY s1.globals := by
  intro vs s0 es s1 ⟨he, hs⟩
  unfold do_install at he
  split at he <;> try (simp at he; done)
  split at he <;> try (simp at he; done)
  dsimp only at he
  split at he <;> try (simp at he; done)
  split at he <;> try (simp at he; done)
  split at he <;> try (simp at he; done)
  rename_i hgood
  split at he <;> try (simp at he; done)
  simp only [Prod.mk.injEq, semanticPrimitives.result.Rval.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨?_, ?_, hgood.2.2.2, rfl, ?_, mglobals_extend_refl _ _⟩
  · exact ssgc_free_do_install s0 hs
  · exact (hs.2.2.2.2 0 _ _ rfl).1
  · simp [first_n_exps, GENLIST, SNOC]

/- HOL4: ~(i < 0:int) ⇒ ∃k. i = & k -/
theorem not_less_zero_imp :
    ∀ (i : Int), ¬(i < 0) → ∃ k : Nat, i = Int.ofNat k := by
  intro i h
  cases i with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc n => omega

/- HOL4: !opn args s0 res.
     do_app opn args s0 = res /\
     EVERY vsgc_free args /\ ssgc_free s0 ==>
     (!v s. res = Rval (v, s) ==>
            vsgc_free v /\ ssgc_free s /\
            s.compile_oracle = s0.compile_oracle /\
            mglobals_extend s0.globals (SET_OF_BAG (op_gbag opn)) s.globals) /\
     (!v. res = Rerr (Rraise v) ==> vsgc_free v) -/
theorem do_app_ssgc {κ φ : Type} :
    ∀ opn args (s0 : state κ φ) res,
       do_app opn args s0 = res ∧
       EVERY vsgc_free args ∧ ssgc_free s0 →
       (∀ v s, res = Rval (v, s) →
              vsgc_free v ∧ ssgc_free s ∧
              s.compile_oracle = s0.compile_oracle ∧
              mglobals_extend s0.globals (SET_OF_BAG (op_gbag opn)) s.globals) ∧
       (∀ v, res = Rerr (Rraise v) → vsgc_free v) := by
  rintro opn args s0 res ⟨rfl, ha, hs⟩
  constructor
  · intro v s h
    have hh := _root_.Aux.M10PartB.app_sgc_free h ha hs
    exact ⟨hh.1, hh.2, (_root_.Aux.M10PartB.app_globals h).1, _root_.Aux.M10PartB.app_gext h⟩
  · intro v h
    exact False.elim (_root_.Aux.M10PartB.app_no_raise h)

/- HOL4: dest_closure max_app loc_opt f (arg0::args) =
     SOME (Full_app fbody env rest_args) /\
   vsgc_free f /\ vsgc_free arg0 /\ EVERY vsgc_free args ==>
   set_globals fbody = {||} /\ EVERY vsgc_free env /\ EVERY vsgc_free rest_args -/
theorem dest_closure_Full_sgc_free :
    ∀ max_app loc_opt f arg0 args fbody env rest_args,
    dest_closure max_app loc_opt f (arg0::args) =
       some (Full_app fbody env rest_args) ∧
     vsgc_free f ∧ vsgc_free arg0 ∧ EVERY vsgc_free args →
     set_globals fbody = EMPTY_BAG ∧ EVERY vsgc_free env ∧ EVERY vsgc_free rest_args := by
  intro m loc f arg0 args body env rest ⟨hd, hf, ha, has⟩
  have hargs : EVERY vsgc_free (arg0::args) := ⟨ha, has⟩
  cases f <;> simp only [dest_closure] at hd <;> try (simp at hd; done)
  case Closure p xs es ar e =>
    obtain ⟨he, hx, hs⟩ := (vsgc_free_def.1 ar p e es xs).mp hf
    split at hd <;> try (simp at hd; done)
    split at hd <;> try (simp at hd; done)
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    have hp := _root_.Aux.M10PartB.every_reverse_take_drop vsgc_free (arg0::args) (ar-LENGTH xs) hargs
    exact ⟨he, _root_.Aux.M10PartB.every_append _ _ _
      (_root_.Aux.M10PartB.every_append _ _ _ hp.1 hx) hs, hp.2⟩
  case Recclosure p xs es fs i =>
    obtain ⟨he, hx, hs⟩ := (vsgc_free_def.2.1 i p fs es xs).mp hf
    split at hd <;> try (simp at hd; done)
    rename_i hgood
    have hi : i < fs.length := by
      change ¬(LENGTH fs ≤ i ∨ _) at hgood
      simp only [LENGTH, not_or] at hgood
      omega
    split at hd <;> try (simp at hd; done)
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    have hp := _root_.Aux.M10PartB.every_reverse_take_drop vsgc_free (arg0::args) ((EL i fs).1-LENGTH xs) hargs
    have hb : set_globals (EL i fs).2 = EMPTY_BAG := by
      apply elglobals_EQ_EMPTY.mp he
      apply List.mem_map.mpr
      refine ⟨EL i fs, ?_, rfl⟩
      rw [_root_.Aux.EL_eq _ _ hi]
      exact List.getElem_mem hi
    have hr : EVERY vsgc_free (GENLIST (Recclosure p [] es fs) (LENGTH fs)) := by
      rw [_root_.Aux.EVERY_iff, _root_.Aux.GENLIST_eq]
      intro x hm
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
      exact (vsgc_free_def.2.1 j p fs es []).mpr ⟨he, True.intro, hs⟩
    exact ⟨hb, _root_.Aux.M10PartB.every_append _ _ _
      (_root_.Aux.M10PartB.every_append _ _ _
        (_root_.Aux.M10PartB.every_append _ _ _ hp.1 hx) hr) hs, hp.2⟩

/- HOL4: ssgc_free s ∧
  EVERY vsgc_free vs ∧
  update_thunk [RefPtr v ptr] s.refs vs = SOME refs ⇒
    ssgc_free (s with refs := refs) -/
theorem update_thunk_ssgc_free {κ φ : Type} :
    ∀ (s : state κ φ) vs v ptr refs,
    ssgc_free s ∧
    EVERY vsgc_free vs ∧
    update_thunk [RefPtr v ptr] s.refs vs = some refs →
      ssgc_free { s with refs := refs } := by
  intro s vs v ptr refs ⟨hs, hv, he⟩
  unfold update_thunk at he
  split at he <;> try contradiction
  rename_i vs' ws' b' ptr' w hvs
  split at he <;> try contradiction
  split at he <;> try contradiction
  unfold store_thunk at he
  split at he <;> try contradiction
  simp only [Option.some.injEq] at he
  subst refs
  refine ⟨hs.1, ?_, ?_, hs.2.2.2.1, hs.2.2.2.2⟩
  · intro n xs hx
    by_cases hn : n = ptr'
    · simp [FLOOKUP, FUPDATE, hn] at hx
    · apply hs.2.1 n xs
      simpa [FLOOKUP, FUPDATE, hn] using hx
  · intro n m x hx
    by_cases hn : n = ptr'
    · simp only [FLOOKUP, FUPDATE, if_pos hn, Option.some.injEq, ref.Thunk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩
      exact hv.1
    · apply hs.2.2.1 n m x
      simpa [FLOOKUP, FUPDATE, hn] using hx

/- HOL4: (!es env (s0:('c,'ffi) closSem$state) res s.
      evaluate (es, env, s0) = (res, s) /\
      ssgc_free s0 /\ EVERY esgc_free es /\
      EVERY vsgc_free env ==>
        ssgc_free s /\ rsgc_free res /\
        ?n.
          s.compile_oracle = shift_seq n s0.compile_oracle /\
          mglobals_extend s0.globals
            (SET_OF_BAG (elist_globals es) ∪
             SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n)))) s.globals) /\
   (!loc_opt f args (s0:('c,'ffi) closSem$state) res s.
      evaluate_app loc_opt f args s0 = (res, s) /\
      ssgc_free s0 /\ vsgc_free f /\ EVERY vsgc_free args ==>
        ssgc_free s /\ rsgc_free res /\
        ?n.
          s.compile_oracle = shift_seq n s0.compile_oracle /\
          mglobals_extend s0.globals
            (SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n)))) s.globals) -/
theorem evaluate_changed_globals_0 {κ φ : Type} :
    (∀ es env (s0:state κ φ) res s,
        evaluate (es, env, s0) = (res, s) ∧
        ssgc_free s0 ∧ EVERY esgc_free es ∧
        EVERY vsgc_free env →
          ssgc_free s ∧ rsgc_free res ∧
          ∃ n,
            s.compile_oracle = shift_seq n s0.compile_oracle ∧
            mglobals_extend s0.globals
              (UNION (SET_OF_BAG (elist_globals es))
               (SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n))))) s.globals) ∧
     (∀ loc_opt f args (s0:state κ φ) res s,
        evaluate_app loc_opt f args s0 = (res, s) ∧
        ssgc_free s0 ∧ vsgc_free f ∧ EVERY vsgc_free args →
          ssgc_free s ∧ rsgc_free res ∧
          ∃ n,
            s.compile_oracle = shift_seq n s0.compile_oracle ∧
            mglobals_extend s0.globals
              (SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n)))) s.globals) := by
  have h := _root_.Aux.M10PartB.changed_globals (κ := κ) (φ := φ)
    dest_closure_Full_sgc_free update_thunk_ssgc_free ssgc_free_do_install
  constructor
  · intro es env s0 res s ⟨he, hs, hes, hv⟩
    have hh := h.1 es env s0 _ (fun i hi => hi) hs hes hv
    rw [he] at hh
    exact hh
  · intro l f args s0 res s ⟨he, hs, hf, ha⟩
    have hh := h.2 l f args s0 EMPTY hs hf ha
    rw [he] at hh
    obtain ⟨h1, h2, n, h3, h4⟩ := hh
    refine ⟨h1, h2, n, h3, ?_⟩
    apply mglobals_extend_SUBSET _ _ _ _ ⟨h4, ?_⟩
    rintro i (hi | hi)
    · exact False.elim hi
    · exact hi

/- HOL4: ∀es env s0 res s.
    evaluate (es,env,s0) = (res,s) ∧ ssgc_free s0 ∧ EVERY esgc_free es ∧ EVERY vsgc_free env ⇒
    ssgc_free s ∧ rsgc_free res ∧
    ∃n. s.compile_oracle = shift_seq n s0.compile_oracle ∧
        mglobals_extend s0.globals
          (SET_OF_BAG (elist_globals es) ∪ SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n))))
          s.globals -/
theorem evaluate_changed_globals {κ φ : Type} :
    ∀ es env (s0 : state κ φ) res s,
      evaluate (es, env, s0) = (res, s) ∧ ssgc_free s0 ∧ EVERY esgc_free es ∧ EVERY vsgc_free env →
      ssgc_free s ∧ rsgc_free res ∧
      ∃ n, s.compile_oracle = shift_seq n s0.compile_oracle ∧
          mglobals_extend s0.globals
            (UNION (SET_OF_BAG (elist_globals es)) (SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n)))))
            s.globals := by
  exact evaluate_changed_globals_0.1

/- HOL4: ∀loc_opt f args s0 res s.
    evaluate_app loc_opt f args s0 = (res,s) ∧ ssgc_free s0 ∧ vsgc_free f ∧ EVERY vsgc_free args ⇒
    ssgc_free s ∧ rsgc_free res ∧
    ∃n. s.compile_oracle = shift_seq n s0.compile_oracle ∧
        mglobals_extend s0.globals (SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n)))) s.globals -/
theorem evaluate_app_changed_globals {κ φ : Type} :
    ∀ loc_opt f args (s0 : state κ φ) res s,
      evaluate_app loc_opt f args s0 = (res, s) ∧ ssgc_free s0 ∧ vsgc_free f ∧ EVERY vsgc_free args →
      ssgc_free s ∧ rsgc_free res ∧
      ∃ n, s.compile_oracle = shift_seq n s0.compile_oracle ∧
          mglobals_extend s0.globals (SET_OF_BAG (elist_globals (FLAT (first_n_exps s0.compile_oracle n)))) s.globals := by
  exact evaluate_changed_globals_0.2

/- HOL4: !t tc n exp. set_globals (mk_Ticks t tc n exp) = set_globals exp -/
theorem mk_Ticks_set_globals :
    ∀ t tc n exp, set_globals (mk_Ticks t tc n exp) = set_globals exp := by
  intro t tc n exp
  induction n generalizing tc exp with
  | zero => rfl
  | succ n ih => simpa [mk_Ticks, set_globals] using ih (tc+1) (Tick (t § tc) exp)

/- HOL4: (gapprox_disjoint g (x::y::xs) <=>
     gapprox_disjoint g [x] /\ gapprox_disjoint g (y::xs)) /\
  (gapprox_disjoint g [Op tr opn xs] <=>
     gapprox_disjoint g xs /\ DISJOINT (domain g) (SET_OF_BAG (op_gbag opn))) -/
theorem gapprox_disjoint_rw {α : Type} :
    ∀ (g : spt α) x y xs tr opn,
    (gapprox_disjoint g (x::y::xs) ↔
       gapprox_disjoint g [x] ∧ gapprox_disjoint g (y::xs)) ∧
    (gapprox_disjoint g [Op tr opn xs] ↔
       gapprox_disjoint g xs ∧ DISJOINT (sptree.domain g) (SET_OF_BAG (op_gbag opn))) := by
  intro g x y xs tr opn
  have he (a : bag Nat) : BAG_UNION a EMPTY_BAG = a := by
    funext i
    simp [BAG_UNION, EMPTY_BAG]
  simp only [gapprox_disjoint, elist_globals, set_globals, he,
    _root_.Aux.M10PartB.disjoint_bag_union]
  exact ⟨True.intro, and_comm⟩

/- HOL4: oracle_gapprox_disjoint g co ==>
   !k. oracle_gapprox_disjoint g (shift_seq k co) -/
theorem oracle_gapprox_disjoint_shift_seq {α β γ : Type} :
    ∀ (g : spt γ) (co : Nat → α × List exp × β),
    oracle_gapprox_disjoint g co →
     ∀ k, oracle_gapprox_disjoint g (shift_seq k co) := by
  intro g co h k n
  exact h (n+k)

/- HOL4: !g s0 es env res s1.
     oracle_gapprox_disjoint g s0.compile_oracle /\
     evaluate (es, env, s0) = (res, s1) ==>
     oracle_gapprox_disjoint g s1.compile_oracle -/
theorem oracle_gapprox_disjoint_evaluate {α κ φ : Type} :
    ∀ (g : spt α) (s0 : state κ φ) es env res s1,
       oracle_gapprox_disjoint g s0.compile_oracle ∧
       evaluate (es, env, s0) = (res, s1) →
       oracle_gapprox_disjoint g s1.compile_oracle := by
  intro g s0 es env res s1 ⟨hd, he⟩
  obtain ⟨n, hn⟩ := evaluate_IMP_shift_seq es env s0 res s1 he
  rw [hn]
  exact oracle_gapprox_disjoint_shift_seq g s0.compile_oracle hd n

/- HOL4: !g co. oracle_gapprox_disjoint g co <=>
     !n. gapprox_disjoint g (FLAT (first_n_exps co n)) -/
theorem oracle_gapprox_disjoint_first_n_exps {α β γ : Type} :
    ∀ (g : spt γ) (co : Nat → α × List exp × β), oracle_gapprox_disjoint g co ↔
       ∀ n, gapprox_disjoint g (FLAT (first_n_exps co n)) := by
  intro g co
  have ha (xs ys : List exp) :
      gapprox_disjoint g (xs ++ ys) ↔ gapprox_disjoint g xs ∧ gapprox_disjoint g ys := by
    unfold gapprox_disjoint
    rw [elist_globals_append, _root_.Aux.M10PartB.disjoint_bag_union]
  have hf (ess : List (List exp)) :
      gapprox_disjoint g (FLAT ess) ↔ EVERY (gapprox_disjoint g) ess := by
    induction ess with
    | nil => simp [FLAT, gapprox_disjoint, elist_globals, SET_OF_BAG, BAG_IN, EMPTY_BAG,
        _root_.Aux.DISJOINT_iff, EVERY]
    | cons es ess ih =>
      simpa only [FLAT, EVERY] using (ha es (FLAT ess)).trans (and_congr Iff.rfl ih)
  constructor
  · intro h n
    apply (hf _).mpr
    rw [_root_.Aux.EVERY_iff]
    intro es he
    unfold first_n_exps at he
    rw [_root_.Aux.GENLIST_eq] at he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact h k
  · intro h k
    have hh := (_root_.Aux.EVERY_iff _ _).mp ((hf _).mp (h (k+1)))
    exact hh _ (MEM_first_n_exps k (k+1) (by omega) co)

/- HOL4: !t tc n exp. esgc_free (mk_Ticks t tc n exp) <=> esgc_free exp -/
theorem mk_Ticks_esgc_free :
    ∀ t tc n exp, esgc_free (mk_Ticks t tc n exp) ↔ esgc_free exp := by
  intro t tc n exp
  induction n generalizing tc exp with
  | zero => rfl
  | succ n ih => simpa [mk_Ticks, esgc_free] using ih (tc+1) (Tick (t § tc) exp)

/- HOL4: !opn args g0 a g.
     known_op opn args g0 = (a, g) /\
     EVERY val_approx_sgc_free args /\
     globals_approx_sgc_free g0 ==>
     val_approx_sgc_free a /\ globals_approx_sgc_free g -/
theorem known_op_preserves_esgc_free :
    ∀ opn args g0 a g,
       known_op opn args g0 = (a, g) ∧
       EVERY val_approx_sgc_free args ∧
       globals_approx_sgc_free g0 →
       val_approx_sgc_free a ∧ globals_approx_sgc_free g := by
  intro opn args g0 a g ⟨h, hx, hy⟩
  simpa only [h] using _root_.Aux.M10PartB.all_known_op (fun e => set_globals e = EMPTY_BAG) opn args g0 hx hy

/- HOL4: !es. elist_globals es = {||} <=>
        !e. MEM e es ==> set_globals e = {||} -/
theorem elist_globals_empty :
    ∀ es, elist_globals es = EMPTY_BAG ↔
          ∀ e, MEM e es → set_globals e = EMPTY_BAG := by
  intro es
  exact closProps.elglobals_EQ_EMPTY

/- HOL4: !n i fns. EVERY val_approx_sgc_free (clos_gen_noinline n i fns) -/
theorem clos_gen_noinline_val_approx_sgc_free {α : Type} :
    ∀ n i (fns : List (Nat × α)), EVERY val_approx_sgc_free (clos_gen_noinline n i fns) := by
  intro n i fns
  induction fns generalizing i with
  | nil => trivial
  | cons f fns ih =>
    simp [clos_gen_noinline, EVERY, val_approx_sgc_free, Aux.all]
    exact ih (i+1)

/- HOL4: !c fapx lopt arity body.
     decide_inline c fapx lopt arity = inlD_LetInline body ==>
       ?m s. fapx = Clos m arity body s -/
theorem decide_inline_LetInline_IMP_Clos {α : Type} :
    ∀ c fapx (lopt : Option α) arity body,
       decide_inline c fapx lopt arity = inlD_LetInline body →
         ∃ m s, fapx = Clos m arity body s := by
  intro c fapx lopt arity body h
  cases fapx <;> simp [decide_inline] at h
  all_goals split at h <;> simp_all
  all_goals split at h <;> simp_all

/- HOL4: !c fapx lopt arity body.
     decide_inline c fapx lopt arity = inlD_LetInline body ==>
       ?m s. fapx = Clos m arity body s /\
             (lopt = NONE \/ lopt = SOME m) -/
theorem decide_inline_LetInline_IMP_Clos_lopt :
    ∀ c fapx lopt arity body,
       decide_inline c fapx lopt arity = inlD_LetInline body →
         ∃ m s, fapx = Clos m arity body s ∧
               (lopt = none ∨ lopt = some m) := by
  intro c fapx lopt arity body h
  cases fapx <;> simp [decide_inline] at h
  all_goals split at h <;> simp_all
  all_goals split at h <;> simp_all

/- HOL4: !c es aenv g0 eas1 g.
     known c es aenv g0 = (eas1, g) /\
     EVERY esgc_free es /\
     EVERY val_approx_sgc_free aenv /\
     globals_approx_sgc_free g0 ==>
     elist_globals (MAP FST eas1) ≤ elist_globals es /\
     EVERY esgc_free (MAP FST eas1) /\
     EVERY val_approx_sgc_free (MAP SND eas1) /\
     globals_approx_sgc_free g -/
theorem known_preserves_esgc_free_0 :
    ∀ c es aenv g0 eas1 g,
       known c es aenv g0 = (eas1, g) ∧
       EVERY esgc_free es ∧
       EVERY val_approx_sgc_free aenv ∧
       globals_approx_sgc_free g0 →
       SUB_BAG (elist_globals (MAP Prod.fst eas1)) (elist_globals es) ∧
       EVERY esgc_free (MAP Prod.fst eas1) ∧
       EVERY val_approx_sgc_free (MAP Prod.snd eas1) ∧
       globals_approx_sgc_free g := by
  intro c es aenv g0 eas1 g ⟨hk, he, hv, hg⟩
  have h := _root_.Aux.M10PartB.known_free (_root_.Aux.M10PartB.all_ok _) _ c es aenv g0 rfl he hv hg
  rw [hk] at h
  exact ⟨fun i n hn => Nat.le_trans hn (h.1 i), h.2⟩

/- HOL4: !c es aenv g0 eas1 g.
     known c es aenv g0 = (eas1, g) /\
     EVERY esgc_free es /\
     EVERY val_approx_sgc_free aenv /\
     globals_approx_sgc_free g0 ==>
     EVERY esgc_free (MAP FST eas1) /\
     EVERY val_approx_sgc_free (MAP SND eas1) /\
     globals_approx_sgc_free g -/
theorem known_preserves_esgc_free :
    ∀ c es aenv g0 eas1 g,
       known c es aenv g0 = (eas1, g) ∧
       EVERY esgc_free es ∧
       EVERY val_approx_sgc_free aenv ∧
       globals_approx_sgc_free g0 →
       EVERY esgc_free (MAP Prod.fst eas1) ∧
       EVERY val_approx_sgc_free (MAP Prod.snd eas1) ∧
       globals_approx_sgc_free g := by
  intro c es aenv g0 eas1 g h
  exact (known_preserves_esgc_free_0 c es aenv g0 eas1 g h).2

/- HOL4: !c es aenv g0 eas1 g.
     known c es aenv g0 = (eas1, g) /\
     EVERY esgc_free es /\
     EVERY val_approx_sgc_free aenv /\
     globals_approx_sgc_free g0 ==>
     elist_globals (MAP FST eas1) ≤ elist_globals es -/
theorem known_elglobals_dont_grow :
    ∀ c es aenv g0 eas1 g,
       known c es aenv g0 = (eas1, g) ∧
       EVERY esgc_free es ∧
       EVERY val_approx_sgc_free aenv ∧
       globals_approx_sgc_free g0 →
       SUB_BAG (elist_globals (MAP Prod.fst eas1)) (elist_globals es) := by
  intro c es aenv g0 eas1 g h
  exact (known_preserves_esgc_free_0 c es aenv g0 eas1 g h).1

/- HOL4: !c es aenv g0 eas1 g.
     known c es aenv g0 = (eas1, g) /\
     EVERY pure es ==>
     EVERY pure (MAP FST eas1) -/
theorem known_preserves_pure :
    ∀ c es aenv g0 eas1 g,
       known c es aenv g0 = (eas1, g) ∧
       EVERY closLang.pure es →
       EVERY closLang.pure (MAP Prod.fst eas1) := by
  intro c es aenv g0 eas1 g ⟨he, hp⟩
  have hh := congrArg Prod.fst he
  change (known c es aenv g0).1 = eas1 at hh
  rw [← hh]
  unfold known
  apply (_root_.Aux.EVERY_iff _ _).mpr
  exact _root_.Aux.M10PartB.known_many_pure c _ es aenv g0
    ((_root_.Aux.EVERY_iff _ _).mp hp)

/- HOL4: !t tc n exp env (s:('c,'ffi) closSem$state).
     evaluate ([mk_Ticks t tc n exp], env, s) =
     if s.clock < n then (Rerr (Rabort Rtimeout_error), s with clock := 0)
     else evaluate ([exp], env, dec_clock n s) -/
theorem evaluate_mk_Ticks_rw {κ φ : Type} :
    ∀ t tc n exp env (s:state κ φ),
       evaluate ([mk_Ticks t tc n exp], env, s) =
       if s.clock < n then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
       else evaluate ([exp], env, dec_clock n s) := by
  intro t tc n exp env s
  induction n generalizing tc exp with
  | zero => simp [mk_Ticks, dec_clock]
  | succ n ih =>
    rw [mk_Ticks, ih]
    by_cases hn : s.clock < n
    · have hs : s.clock < n+1 := by omega
      simp only [if_pos hn, if_pos hs]
    · rw [if_neg hn, evaluate.eq_def]
      dsimp only
      by_cases hz : s.clock = n
      · have hs : s.clock < n+1 := by omega
        simp [dec_clock, hz]
      · have hs : ¬s.clock < n+1 := by omega
        have hnz : (dec_clock n s).clock ≠ 0 := by simp only [dec_clock]; omega
        rw [if_neg hnz, if_neg hs]
        have he : dec_clock 1 (dec_clock n s) = dec_clock (n+1) s := by
          simp [dec_clock, Nat.sub_sub, Nat.add_comm]
        rw [he]

/- HOL4: !t tc n exp env (s0:('c,'ffi) closSem$state) res s.
     evaluate ([mk_Ticks t tc n exp], env, s0) = (res, s) ==>
     (res = Rerr (Rabort Rtimeout_error) /\ s = s0 with clock := 0) \/
     (evaluate ([exp], env, dec_clock n s0) = (res, s)) -/
theorem evaluate_mk_Ticks_IMP {κ φ : Type} :
    ∀ t tc n exp env (s0:state κ φ) res s,
       evaluate ([mk_Ticks t tc n exp], env, s0) = (res, s) →
       (res = Rerr (Rabort Rtimeout_error) ∧ s = { s0 with clock := 0 }) ∨
       (evaluate ([exp], env, dec_clock n s0) = (res, s)) := by
  intro t tc n exp env s0 res s h
  rw [evaluate_mk_Ticks_rw] at h
  split at h
  · cases h
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr h

/- HOL4: !n c fns.
  clos_gen_noinline n c fns =
  GENLIST (λi. ClosNoInline (2 * (i+c) + n) (FST (EL i fns))) (LENGTH fns) -/
theorem clos_gen_noinline_eq {α : Type} [Nonempty α] :
    ∀ n c (fns : List (Nat × α)),
    clos_gen_noinline n c fns =
    GENLIST (fun i => ClosNoInline (2 * (i+c) + n) (Prod.fst (EL i fns))) (LENGTH fns) := by
  intro n c fns
  induction fns generalizing c with
  | nil => simp [clos_gen_noinline, GENLIST]
  | cons p fns ih =>
    rcases p with ⟨a, e⟩
    rw [clos_gen_noinline, ih]
    simp only [_root_.Aux.GENLIST_eq, LENGTH, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, EL, HD, TL, Nat.zero_add]
    congr 1
    · congr 1 <;> omega
    · apply List.map_congr_left
      intro i hi
      congr 1
      omega

/- HOL4: !limit loc fns.
  (case loc of
    NONE => REPLICATE (LENGTH fns) Other
  | SOME n => clos_gen_noinline n 0 fns) =
  GENLIST (case loc of NONE => K Other |
                       SOME n => λi. ClosNoInline (n + 2*i) (FST (EL i fns))) (LENGTH fns) -/
theorem letrec_case_eq {α β : Type} [Nonempty α] :
    ∀ (_limit : β) loc (fns : List (Nat × α)),
      (match loc with
       | none => REPLICATE (LENGTH fns) Other
       | some n => clos_gen_noinline n 0 fns) =
      GENLIST (match loc with
               | none => K Other
               | some n => fun i => ClosNoInline (n + 2*i) (Prod.fst (EL i fns))) (LENGTH fns) := by
  intro limit loc fns
  cases loc with
  | none =>
    simp only [REPLICATE, _root_.Aux.GENLIST_eq, K]
    induction fns with
    | nil => rfl
    | cons p fns ih =>
      simpa only [LENGTH, List.length_cons, List.replicate_succ, List.range_succ_eq_map,
        List.map_cons, List.map_map, Function.comp_def] using congrArg (Other :: ·) ih
  | some n =>
    change clos_gen_noinline n 0 fns =
      GENLIST (fun i => ClosNoInline (n+2*i) (Prod.fst (EL i fns))) (LENGTH fns)
    rw [clos_gen_noinline_eq]
    simp only [Nat.add_zero, Nat.add_comm]

/- HOL4: every_var P (mk_Union d1 d2) <=> every_var P d1 /\ every_var P d2 -/
theorem every_var_mk_Union :
    ∀ P d1 d2, every_var P (db_vars.mk_Union d1 d2) ↔ every_var P d1 ∧ every_var P d2 := by
  intro P d1 d2
  by_cases h1 : d1 = db_vars.Empty
  · subst d1
    simp [db_vars.mk_Union, every_var]
  · by_cases h2 : d2 = db_vars.Empty
    · subst d2
      simp [db_vars.mk_Union, h1, every_var]
    · simp [db_vars.mk_Union, h1, h2, every_var]

/- HOL4: !c fapx lopt arity body.
     decide_inline c fapx lopt arity = inlD_LetInline body ==>
       ?m s. fapx = Clos m arity body s /\
             fv_max arity [body] -/
theorem decide_inline_LetInline_IMP_Clos_fv_max {α : Type} :
    ∀ c fapx (lopt : Option α) arity body,
       decide_inline c fapx lopt arity = inlD_LetInline body →
         ∃ m s, fapx = Clos m arity body s ∧
               fv_max arity [body] := by
  intro c fapx lopt arity body h
  obtain ⟨m, s, rfl⟩ := decide_inline_LetInline_IMP_Clos c fapx lopt arity body h
  refine ⟨m, s, rfl, ?_⟩
  simp only [decide_inline] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hgood
  intro i hi
  apply Nat.lt_of_not_ge
  intro hn
  apply _root_.Aux.M10PartB.known_closed_fv _ hgood.2.2 (i-arity)
  simpa only [fv, show i-arity+arity = i from by omega] using hi

end clos_knownProof

namespace Aux.M10PartB
open HOL closLang closProps clos_known clos_knownProof

theorem approx_facts (κ φ : Type) : Facts val_approx_val val_approx_sgc_free κ φ where
  ok := all_ok _
  other := .other
  left := approx_merge_left
  right := approx_merge_right
  fn := by
    intro m p n x env
    unfold clos_approx
    split
    · exact .noinline _ _ _ _
    · exact .clos _ _ _ _ _
  rc := by intro p env fs i hi; exact .recursive p env fs i hi
  inv := by intro m n b z w h; cases h; exact ⟨_, rfl⟩
  kop := by
    intro o args g vs s w t h1 h2 h3
    exact known_op_correct_approx o args g _ _ vs s w t ⟨rfl, h1, h2, h3⟩
  eval := by
    intro es env s hs he hv
    exact evaluate_changed_globals es env s _ _ ⟨rfl, hs, he, hv⟩
  appl := by
    intro l f args s hs hf ha
    obtain ⟨h1, h2, n, h3, h4⟩ := evaluate_app_changed_globals l f args s _ _ ⟨rfl, hs, hf, ha⟩
    exact ⟨h1, h2, n, h3, gext_trans h4 (gext_refl _ EMPTY) (fun _ h => Or.inr h) (fun _ h => Or.inl h)⟩
  look1 := fun c rb e vs g k h => known_one_lookup c rb e vs g k h
  lookm := fun c rb es vs g k h => known_many_lookup c rb es vs g k h
  lookop := fun o args g k h => known_op_lookup o args g k h

theorem st_make {κ φ : Type} {s : closSem.state κ φ} {g : G} {xs : List exp}
    (hu : unique_set_globals xs s.compile_oracle) (hap : state_globals_approx s g)
    (hd : mglobals_disjoint s.globals xs) (ho : oracle_gapprox_disjoint g s.compile_oracle)
    (hs : ssgc_free s) (hg : globals_approx_sgc_free g) :
    St val_approx_val val_approx_sgc_free s g (elist_globals xs) := by
  have hu' (n i : Nat) : elist_globals xs i + elist_globals ((first_n_exps s.compile_oracle n).flatten) i ≤ 1 := by
    have h := hu n i
    rw [elist_globals_append] at h
    exact h
  constructor
  · intro i; have := hu' 0 i; omega
  · intro i k hi
    have h := hu' (k+1) i
    by_cases hk : 1 ≤ elist_globals (s.compile_oracle k).2.1 i
    · have hp := (progSet_iff s.compile_oracle (k+1) i).mpr ⟨k, by omega, hk⟩
      change 1 ≤ elist_globals (FLAT (first_n_exps s.compile_oracle (k+1))) i at hp
      rw [_root_.Aux.FLAT_eq] at hp
      omega
    · omega
  · exact hap
  · intro i hi
    have h := (_root_.Aux.DISJOINT_iff _ _).mp hd i
    by_cases hx : 1 ≤ elist_globals xs i
    · exact False.elim (h ⟨hi, hx⟩)
    · omega
  · intro i a k hi
    have h := (_root_.Aux.DISJOINT_iff _ _).mp (ho k) i
    by_cases hx : 1 ≤ elist_globals (s.compile_oracle k).2.1 i
    · exact False.elim (h ⟨(_root_.Aux.mem_domain g i).mpr ⟨a, hi⟩, hx⟩)
    · omega
  · exact hs
  · exact hg

theorem known_many_length (c : config) (recBody : clos_known.Aux.Inline)
    (es : List exp) (vs : List val_approx) (g : G) :
    (clos_known.Aux.many c recBody es vs g).1.length = es.length := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp only [clos_known.Aux.many, List.length_cons, ih]

theorem known_funs_length (c : config) (recBody : clos_known.Aux.Inline)
    (fs : List (Nat × exp)) (vs : List val_approx) (g : G) :
    (clos_known.Aux.funs c recBody fs vs g).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons p fs ih => cases p; simp only [clos_known.Aux.funs, List.length_cons, ih]

theorem known_bound_if (n : Nat) (t : backend_common.tra) (x y z : exp) :
    fv_max n [If t x y z] ↔ fv_max n [x] ∧ fv_max n [y] ∧ fv_max n [z] := by
  simp only [fv_max, fv, or_imp, forall_and]

theorem known_bound_let (n : Nat) (t : backend_common.tra) (xs : List exp) (x : exp) :
    fv_max n [Let t xs x] ↔ fv_max n xs ∧ fv_max (n+xs.length) [x] := by
  simp only [fv_max, fv, or_imp, forall_and, LENGTH, fv_shifted_bound]

theorem known_bound_handle (n : Nat) (t : backend_common.tra) (x y : exp) :
    fv_max n [Handle t x y] ↔ fv_max n [x] ∧ fv_max (n+1) [y] := by
  simp only [fv_max, fv, or_imp, forall_and, fv_shifted_bound]

theorem known_bound_app (n : Nat) (t : backend_common.tra) (l : Option Nat)
    (x : exp) (xs : List exp) :
    fv_max n [App t l x xs] ↔ fv_max n [x] ∧ fv_max n xs := by
  simp only [fv_max, fv, or_imp, forall_and]

theorem known_bound_fn (n : Nat) (t : mlstring.mlstring) (l : Option Nat)
    (ws : Option (List Nat)) (k : Nat) (x : exp) :
    fv_max n [Fn t l ws k x] ↔ fv_max (n+k) [x] := by
  simp only [fv_max, fv, fv_shifted_bound]

theorem known_bound_letrec (n : Nat) (t : List mlstring.mlstring) (l : Option Nat)
    (ws : Option (List Nat)) (fs : List (Nat × exp)) (x : exp) :
    fv_max n [Letrec t l ws fs x] ↔
      (∀ p ∈ fs, fv_max (n+(p.1+fs.length)) [p.2]) ∧ fv_max (n+fs.length) [x] := by
  simp only [fv_max, fv, or_imp, forall_and, LENGTH, Nat.add_assoc, fv_shifted_bound, fv_function_bound]

theorem known_bound_raise (n : Nat) (t : backend_common.tra) (x : exp) :
    fv_max n [Raise t x] ↔ fv_max n [x] := by simp only [fv_max, fv]

theorem known_bound_tick (n : Nat) (t : backend_common.tra) (x : exp) :
    fv_max n [Tick t x] ↔ fv_max n [x] := by simp only [fv_max, fv]

theorem known_bound_call (n : Nat) (t : backend_common.tra) (k l : Nat) (xs : List exp) :
    fv_max n [Call t k l xs] ↔ fv_max n xs := by simp only [fv_max, fv]

theorem known_bound_op (n : Nat) (t : backend_common.tra) (o : op) (xs : List exp) :
    fv_max n [Op t o xs] ↔ fv_max n xs := by simp only [fv_max, fv]

mutual
theorem known_one_bound (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, fv_max vs.length [b] → fv_max vs.length [(recBody b vs g).1])
    (e : exp) (vs : List val_approx) (g : G) (n : Nat) (h : fv_max n [e]) :
    fv_max n [(clos_known.Aux.one c recBody e vs g).1.1] := by
  cases e <;> simp only [clos_known.Aux.one, known_bound_if, known_bound_let,
    known_bound_handle, known_bound_app, known_bound_fn, known_bound_letrec,
    known_bound_raise, known_bound_tick, known_bound_call, known_bound_op] at h ⊢
  case Var t v => exact h
  case If t x y z =>
    exact ⟨known_one_bound c recBody hr x _ _ _ h.1,
      known_one_bound c recBody hr y _ _ _ h.2.1,
      known_one_bound c recBody hr z _ _ _ h.2.2⟩
  case Let t xs x =>
    refine ⟨known_many_bound c recBody hr xs _ _ _ h.1, ?_⟩
    simpa only [List.length_map, known_many_length] using
      known_one_bound c recBody hr x _ _ _ h.2
  case Raise t x =>
    exact known_one_bound c recBody hr x _ _ _ h
  case Tick t x =>
    exact known_one_bound c recBody hr x _ _ _ h
  case Handle t x y =>
    exact ⟨known_one_bound c recBody hr x _ _ _ h.1,
      known_one_bound c recBody hr y _ _ _ h.2⟩
  case Call t k l xs =>
    exact known_many_bound c recBody hr xs _ _ _ h
  case Fn t l ws k x =>
    exact known_one_bound c recBody hr x _ _ _ h
  case Letrec t l ws fs x =>
    refine ⟨?_, ?_⟩
    · simpa only [known_funs_length] using
        known_funs_bound c recBody hr fs _ _ fs.length n h.1
    · simpa only [known_funs_length] using
        known_one_bound c recBody hr x _ _ _ h.2
  case Op t o xs =>
    have hx := known_many_bound c recBody hr xs vs g n h
    split
    · apply fv_max_SmartOp
      exact (known_bound_op _ _ _ _).mpr hx
    · exact (known_bound_op _ _ _ _).mpr hx
    · exact (known_bound_op _ _ _ _).mpr hx
  case App t l x xs =>
    have hx := known_many_bound c recBody hr xs vs g n h.2
    have he := known_one_bound c recBody hr x vs (clos_known.Aux.many c recBody xs vs g).2 n h.1
    split
    · exact (known_bound_app _ _ _ _ _).mpr ⟨he, hx⟩
    · exact (known_bound_app _ _ _ _ _).mpr ⟨he, hx⟩
    · rename_i b hb
      obtain ⟨_, _, _, hbody⟩ := decide_inline_LetInline_IMP_Clos_fv_max _ _ _ _ _ hb
      have hb' := hr b ((clos_known.Aux.many c recBody xs vs g).1.map Prod.snd)
        (clos_known.Aux.one c recBody x vs (clos_known.Aux.many c recBody xs vs g).2).2
        (by simpa only [List.length_map, known_many_length] using hbody)
      simp only [known_bound_let, fv_max_mk_Ticks]
      split
      · refine ⟨hx, fv_max_less _ _ _ ⟨hb', ?_⟩⟩
        simp only [List.length_map]
        omega
      · refine ⟨(fv_max_append _ _ _).mpr ⟨hx, he⟩,
          fv_max_less _ _ _ ⟨hb', ?_⟩⟩
        simp only [List.length_map, List.length_append, List.length_cons, List.length_nil]
        omega
termination_by sizeOf e

theorem known_many_bound (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, fv_max vs.length [b] → fv_max vs.length [(recBody b vs g).1])
    (es : List exp) (vs : List val_approx) (g : G) (n : Nat) (h : fv_max n es) :
    fv_max n ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) := by
  cases es with
  | nil => exact h
  | cons x xs =>
    rw [fv_max_cons] at h
    simp only [clos_known.Aux.many, List.map_cons]
    apply (fv_max_cons _ _ _).mpr
    exact ⟨known_one_bound c recBody hr x _ _ _ h.1,
      known_many_bound c recBody hr xs _ _ _ h.2⟩
termination_by sizeOf es

theorem known_funs_bound (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, fv_max vs.length [b] → fv_max vs.length [(recBody b vs g).1])
    (fs : List (Nat × exp)) (vs : List val_approx) (g : G) (m n : Nat)
    (h : ∀ p ∈ fs, fv_max (n+(p.1+m)) [p.2]) :
    ∀ p ∈ clos_known.Aux.funs c recBody fs vs g, fv_max (n+(p.1+m)) [p.2] := by
  cases fs with
  | nil => simp [clos_known.Aux.funs]
  | cons p fs =>
    have hsize : sizeOf p.2 < sizeOf (p::fs) := _root_.Aux.sizeOf_lt_of_mem_snd List.mem_cons_self
    rcases hp : p with ⟨k, x⟩
    simp only [clos_known.Aux.funs, List.forall_mem_cons]
    exact ⟨known_one_bound c recBody hr x _ _ _ (h (k,x) (by rw [hp]; exact List.mem_cons_self)),
      known_funs_bound c recBody hr fs _ _ _ _ (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩
termination_by sizeOf fs
decreasing_by all_goals simp_all <;> omega
end

end Aux.M10PartB

namespace clos_knownProof
open HOL closLang closSem closProps backend_common backendProps clos_known
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: !c es aenv g0 eas1 g n.
     known c es aenv g0 = (eas1, g) /\
     fv_max n es ==>
     fv_max n (MAP FST eas1) -/
theorem known_preserves_fv_max :
    ∀ c es aenv g0 eas1 g n,
       known c es aenv g0 = (eas1, g) ∧
       fv_max n es →
       fv_max n (MAP Prod.fst eas1) := by
  have hmain : ∀ k c es vs g n, c.inline_factor = k → fv_max n es →
      fv_max n (MAP Prod.fst (known c es vs g).1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro c es vs g n hc hb
      unfold known
      apply _root_.Aux.M10PartB.known_many_bound c _ ?_ es vs g n hb
      intro b ws s hbody
      split
      · exact hbody
      · rename_i hn
        have hdec : (dec_inline_factor c).inline_factor < k := by
          simp only [dec_inline_factor]
          omega
        have hh := ih _ hdec (dec_inline_factor c) [b] ws s ws.length rfl hbody
        obtain ⟨e, a, g', he⟩ := known_sing (dec_inline_factor c) b ws s
        rw [he] at hh ⊢
        simpa only [MAP, List.map_cons, List.map_nil, HD] using hh
  intro c es vs g eas g' n ⟨he, hb⟩
  simpa only [he] using hmain c.inline_factor c es vs g n rfl hb

/- HOL4: oracle_gapprox_subspt co <=>
     !(n:num) k. subspt (FST (FST (co n))) (FST (FST (co (n + k)))) -/
theorem oracle_gapprox_subspt_add {α β γ : Type} :
    ∀ (co : Nat → (spt α × β) × γ),
    oracle_gapprox_subspt co ↔
       ∀ (n : Nat) k, sptree.subspt (Prod.fst (Prod.fst (co n))) (Prod.fst (Prod.fst (co (n + k)))) := by
  intro co
  constructor
  · intro h n k
    induction k with
    | zero => exact _root_.Aux.M10PartB.known_subspt_refl _
    | succ k ih => exact _root_.Aux.M10PartB.known_subspt_trans _ _ _ ih (h (n+k))
  · intro h n
    exact h n 1

/- HOL4: !co n k. oracle_gapprox_subspt co /\ n <= k ==>
     subspt (FST (FST (co n))) (FST (FST (co k))) -/
theorem oracle_gapprox_subspt_alt {α β γ : Type} :
    ∀ (co : Nat → (spt α × β) × γ) n k, oracle_gapprox_subspt co ∧ n ≤ k →
       sptree.subspt (Prod.fst (Prod.fst (co n))) (Prod.fst (Prod.fst (co k))) := by
  intro co n k ⟨h, hle⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact (oracle_gapprox_subspt_add co).mp h n d

/- HOL4: oracle_gapprox_subspt co ==> !k. oracle_gapprox_subspt (shift_seq k co) -/
theorem oracle_gapprox_subspt_shift_seq {α β γ : Type} :
    ∀ (co : Nat → (spt α × β) × γ), oracle_gapprox_subspt co → ∀ k, oracle_gapprox_subspt (shift_seq k co) := by
  intro co h k n
  simpa [shift_seq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (n+k)

/- HOL4: !s0 xs env s0 res s.
     oracle_gapprox_subspt s0.compile_oracle /\
     closSem$evaluate (xs, env, s0) = (res, s) ==>
     oracle_gapprox_subspt s.compile_oracle -/
theorem oracle_gapprox_subspt_evaluate {δ α κ φ : Type} :
    ∀ (_s0 : δ) xs env (s0 : state (spt α × κ) φ) res s,
       oracle_gapprox_subspt s0.compile_oracle ∧
       closSem.evaluate (xs, env, s0) = (res, s) →
       oracle_gapprox_subspt s.compile_oracle := by
  intro _ xs env s0 res s ⟨ho, he⟩
  obtain ⟨n, hn⟩ := evaluate_IMP_shift_seq xs env s0 res s he
  rw [hn]
  exact oracle_gapprox_subspt_shift_seq s0.compile_oracle ho n

/- HOL4: !co. oracle_state_sgc_free co ==> !n. oracle_state_sgc_free (shift_seq n co) -/
theorem oracle_state_sgc_free_shift_seq {α β : Type} :
    ∀ (co : Nat → (G × α) × β), oracle_state_sgc_free co → ∀ n, oracle_state_sgc_free (shift_seq n co) := by
  intro co h n k
  exact h (k+n)

/- HOL4: (mglobals_disjoint s (x::y::xs) <=>
     mglobals_disjoint s [x] /\ mglobals_disjoint s (y::xs)) /\
  (mglobals_disjoint s [Let tr xs x] <=>
     mglobals_disjoint s xs /\ mglobals_disjoint s [x]) /\
  (mglobals_disjoint s [Handle tr x1 x2] <=>
     mglobals_disjoint s [x1] /\ mglobals_disjoint s [x2]) /\
  (mglobals_disjoint s [If tr x1 x2 x3] <=>
     mglobals_disjoint s [x1] /\ mglobals_disjoint s [x2] /\ mglobals_disjoint s [x3]) /\
  (mglobals_disjoint s [Raise tr x] <=>
     mglobals_disjoint s [x]) /\
  (mglobals_disjoint s [Tick tr x] <=>
     mglobals_disjoint s [x]) /\
  (mglobals_disjoint s [Call tr ticks dest xs] <=>
     mglobals_disjoint s xs) /\
  (mglobals_disjoint s [Op tr opn xs] <=>
     mglobals_disjoint s xs /\ DISJOINT (mapped_globals s) (SET_OF_BAG (op_gbag opn))) /\
  (mglobals_disjoint s [App tr lopt x1 xs] <=>
     mglobals_disjoint s [x1] /\ mglobals_disjoint s xs) /\
  (mglobals_disjoint s [Letrec src_names lopt vs fns x1] <=>
     mglobals_disjoint s (MAP SND fns) /\ mglobals_disjoint s [x1]) -/
theorem mglobals_disjoint_rw {α : Type} :
    ∀ (s : List (Option α)) x y xs tr x1 x2 x3 ticks dest opn lopt src_names vs fns,
    (mglobals_disjoint s (x::y::xs) ↔
       mglobals_disjoint s [x] ∧ mglobals_disjoint s (y::xs)) ∧
    (mglobals_disjoint s [Let tr xs x] ↔
       mglobals_disjoint s xs ∧ mglobals_disjoint s [x]) ∧
    (mglobals_disjoint s [Handle tr x1 x2] ↔
       mglobals_disjoint s [x1] ∧ mglobals_disjoint s [x2]) ∧
    (mglobals_disjoint s [If tr x1 x2 x3] ↔
       mglobals_disjoint s [x1] ∧ mglobals_disjoint s [x2] ∧ mglobals_disjoint s [x3]) ∧
    (mglobals_disjoint s [Raise tr x] ↔
       mglobals_disjoint s [x]) ∧
    (mglobals_disjoint s [Tick tr x] ↔
       mglobals_disjoint s [x]) ∧
    (mglobals_disjoint s [Call tr ticks dest xs] ↔
       mglobals_disjoint s xs) ∧
    (mglobals_disjoint s [Op tr opn xs] ↔
       mglobals_disjoint s xs ∧ DISJOINT (mapped_globals s) (SET_OF_BAG (op_gbag opn))) ∧
    (mglobals_disjoint s [App tr lopt x1 xs] ↔
       mglobals_disjoint s [x1] ∧ mglobals_disjoint s xs) ∧
    (mglobals_disjoint s [Letrec src_names lopt vs fns x1] ↔
       mglobals_disjoint s (MAP Prod.snd fns) ∧ mglobals_disjoint s [x1]) := by
  intro s x y xs tr x1 x2 x3 ticks dest opn lopt src_names vs fns
  have he (a : bag Nat) : BAG_UNION a EMPTY_BAG = a := by
    funext i
    simp [BAG_UNION, EMPTY_BAG]
  simp only [mglobals_disjoint, elist_globals, set_globals, he,
    _root_.Aux.M10PartB.disjoint_bag_union, and_assoc, iff_self, true_and, and_true]
  exact ⟨and_comm, and_comm, and_comm⟩

/- HOL4: !c xs aenv g0 alist g.
     known c xs aenv g0 = (alist,g) ==>
     !k a. lookup k g = SOME a ==> lookup k g0 = SOME a \/ k ∈ SET_OF_BAG (elist_globals xs) -/
theorem known_changed_globals_cases :
    ∀ c xs aenv g0 alist g,
       known c xs aenv g0 = (alist, g) →
       ∀ k a, sptree.lookup k g = some a → sptree.lookup k g0 = some a ∨ k ∈ SET_OF_BAG (elist_globals xs) := by
  intro c xs aenv g0 alist g h k a hv
  by_cases hn : k ∈ SET_OF_BAG (elist_globals xs)
  · exact Or.inr hn
  · have he : sptree.lookup k (known c xs aenv g0).2 = sptree.lookup k g0 := by
      unfold known
      exact _root_.Aux.M10PartB.known_many_lookup c _ xs aenv g0 k hn
    rw [h] at he
    exact Or.inl (he.symm.trans hv)

/- HOL4: !opn aenv g0 ea g.
     known_op opn aenv g0 = (ea,g) ==>
     !k a. lookup k g = SOME a ==> lookup k g0 = SOME a \/ k ∈ SET_OF_BAG (op_gbag opn) -/
theorem known_op_changed_globals_cases :
    ∀ opn aenv g0 ea g,
       known_op opn aenv g0 = (ea, g) →
       ∀ k a, sptree.lookup k g = some a → sptree.lookup k g0 = some a ∨ k ∈ SET_OF_BAG (op_gbag opn) := by
  intro opn aenv g0 ea g h k a hv
  by_cases hn : k ∈ SET_OF_BAG (op_gbag opn)
  · exact Or.inr hn
  · left
    have he : sptree.lookup k g = sptree.lookup k g0 := by
      simpa only [h] using _root_.Aux.M10PartB.known_op_lookup opn aenv g0 k hn
    exact he.symm.trans hv

/- HOL4: !c xs aenv g0 eas g s.
   known c xs aenv g0 = (eas, g) /\
   mglobals_disjoint s.globals xs /\
   state_globals_approx s g0 ==>
   state_globals_approx s g -/
theorem state_globals_approx_known_mglobals_disjoint {κ φ : Type} :
    ∀ c xs aenv g0 eas g (s : state κ φ),
     known c xs aenv g0 = (eas, g) ∧
     mglobals_disjoint s.globals xs ∧
     state_globals_approx s g0 →
     state_globals_approx s g := by
  intro c xs aenv g0 eas g s ⟨he, hd, ha⟩ k v a ⟨hg, hl⟩
  rcases known_changed_globals_cases c xs aenv g0 eas g he k a hl with hi | hi
  · exact ha k v a ⟨hg, hi⟩
  · exact False.elim ((_root_.Aux.DISJOINT_iff _ _).mp hd k ⟨⟨v, hg⟩, hi⟩)

/- HOL4: !s0 xs ys env res s.
   evaluate (ys, env, s0) = (res, s) /\
   ssgc_free s0 /\ EVERY vsgc_free env /\ EVERY esgc_free ys /\
   unique_set_globals (xs ++ ys) s0.compile_oracle /\
   mglobals_disjoint s0.globals xs ==>
   mglobals_disjoint s.globals xs -/
theorem mglobals_disjoint_evaluate {κ φ : Type} :
    ∀ (s0 : state κ φ) xs ys env res s,
     evaluate (ys, env, s0) = (res, s) ∧
     ssgc_free s0 ∧ EVERY vsgc_free env ∧ EVERY esgc_free ys ∧
     unique_set_globals (xs ++ ys) s0.compile_oracle ∧
     mglobals_disjoint s0.globals xs →
     mglobals_disjoint s.globals xs := by
  intro s0 xs ys env res s ⟨he, hs, hv, hys, hu, hd⟩
  obtain ⟨_, _, n, _, hm⟩ := evaluate_changed_globals ys env s0 res s ⟨he, hs, hys, hv⟩
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  intro i ⟨hi, hix⟩
  rcases hm.1 i hi with hold | hnew
  · exact (_root_.Aux.DISJOINT_iff _ _).mp hd i ⟨hold, hix⟩
  · have hb := hu n i
    rw [elist_globals_append, elist_globals_append] at hb
    have hx : 1 ≤ elist_globals xs i := hix
    change (elist_globals xs i + elist_globals ys i) +
      elist_globals ((first_n_exps s0.compile_oracle n).flatten) i ≤ 1 at hb
    rcases hnew with hy | hp
    · change 1 ≤ elist_globals ys i at hy
      omega
    · rw [_root_.Aux.FLAT_eq] at hp
      change 1 ≤ elist_globals ((first_n_exps s0.compile_oracle n).flatten) i at hp
      omega

/- HOL4: !s1 mgx s2 g1 gax g2.
     mglobals_extend s1.globals mgx s2.globals /\ gapprox_extend g1 gax g2 /\
     DISJOINT (mapped_globals s1.globals) gax /\ DISJOINT gax mgx /\
     state_globals_approx s2 g1 ==>
     state_globals_approx s2 g2 -/
theorem state_globals_approx_disjoint_extends {κ φ κ' φ' : Type} :
    ∀ (s1 : state κ φ) mgx (s2 : state κ' φ') g1 gax g2,
       mglobals_extend s1.globals mgx s2.globals ∧ gapprox_extend g1 gax g2 ∧
       DISJOINT (mapped_globals s1.globals) gax ∧ DISJOINT gax mgx ∧
       state_globals_approx s2 g1 →
       state_globals_approx s2 g2 := by
  intro s1 mgx s2 g1 gax g2 ⟨hm, hext, hd1, hd2, happrox⟩ k x a ⟨hg, ha⟩
  by_cases heq : sptree.lookup k g2 = sptree.lookup k g1
  · exact happrox k x a ⟨hg, heq ▸ ha⟩
  · have hdom : k ∈ sptree.domain g2 := (_root_.Aux.domain_iff g2 k).mpr ⟨a, ha⟩
    have hax : k ∈ gax := hext k ⟨hdom, fun _ => heq⟩
    have hnmg : k ∉ mgx := by
      intro hmg
      exact Eq.mp (congrFun hd2 k) ⟨hax, hmg⟩
    have hold := hm.2 k x ⟨hg, hnmg⟩
    exact False.elim (Eq.mp (congrFun hd1 k) ⟨⟨x, hold⟩, hax⟩)

/- HOL4: !xs env s0 res s c ys aenv g0 eas g.
   evaluate (xs,env,s0) = (res, s) /\
   known c ys aenv g0 = (eas, g) /\
   ssgc_free s0 /\ EVERY vsgc_free env /\ EVERY esgc_free xs /\
   mglobals_disjoint s0.globals ys /\
   unique_set_globals (xs ++ ys) s0.compile_oracle /\
   state_globals_approx s g0 ==>
   state_globals_approx s g -/
theorem state_globals_approx_evaluate {κ φ : Type} :
    ∀ xs env (s0 : state κ φ) res s c ys aenv g0 eas g,
     evaluate (xs, env, s0) = (res, s) ∧
     known c ys aenv g0 = (eas, g) ∧
     ssgc_free s0 ∧ EVERY vsgc_free env ∧ EVERY esgc_free xs ∧
     mglobals_disjoint s0.globals ys ∧
     unique_set_globals (xs ++ ys) s0.compile_oracle ∧
     state_globals_approx s g0 →
     state_globals_approx s g := by
  intro xs env s0 res s c ys aenv g0 eas g ⟨he, hk, hs, hv, hx, hd, hu, ha⟩
  apply state_globals_approx_known_mglobals_disjoint c ys aenv g0 eas g s
  refine ⟨hk, ?_, ha⟩
  apply mglobals_disjoint_evaluate s0 ys xs env res s
  refine ⟨he, hs, hv, hx, ?_, hd⟩
  intro n i
  have hb := hu n i
  simpa only [elist_globals_append, BAG_UNION, Nat.add_comm] using hb

/- HOL4: evaluate (xs,env,s0) = (res, s) /\
   known_op opn aargs g0 = (ea, g) /\
   ssgc_free s0 /\ EVERY vsgc_free env /\ EVERY esgc_free xs /\
   DISJOINT (mapped_globals s0.globals) (SET_OF_BAG (op_gbag opn)) /\
   unique_set_globals [Op tr opn xs] s0.compile_oracle /\
   state_globals_approx s g0 ==>
   state_globals_approx s g -/
theorem state_globals_approx_known_op_evaluate {κ φ : Type} :
    ∀ xs env (s0 : state κ φ) res s opn aargs g0 ea g tr,
    evaluate (xs, env, s0) = (res, s) ∧
     known_op opn aargs g0 = (ea, g) ∧
     ssgc_free s0 ∧ EVERY vsgc_free env ∧ EVERY esgc_free xs ∧
     DISJOINT (mapped_globals s0.globals) (SET_OF_BAG (op_gbag opn)) ∧
     unique_set_globals [Op tr opn xs] s0.compile_oracle ∧
     state_globals_approx s g0 →
     state_globals_approx s g := by
  intro xs env s0 res s opn aargs g0 ea g tr ⟨he, hk, hs, hv, hx, hd, hu, ha⟩
  have hdis : mglobals_disjoint s.globals [Op tr opn []] := by
    apply mglobals_disjoint_evaluate s0 [Op tr opn []] xs env res s
    refine ⟨he, hs, hv, hx, ?_, ?_⟩
    · intro n i
      have hb := hu n i
      simpa only [elist_globals_append, elist_globals, set_globals, BAG_UNION, EMPTY_BAG,
        Nat.add_zero, Nat.zero_add, Nat.add_comm, Nat.add_assoc] using hb
    · simpa only [mglobals_disjoint, elist_globals, set_globals, BAG_UNION, EMPTY_BAG,
        Nat.add_zero, Nat.zero_add] using hd
  intro k v a ⟨hg, hl⟩
  rcases known_op_changed_globals_cases opn aargs g0 ea g hk k a hl with hold | hnew
  · exact ha k v a ⟨hg, hold⟩
  · apply False.elim
    apply (_root_.Aux.DISJOINT_iff _ _).mp hdis k
    refine ⟨⟨v, hg⟩, ?_⟩
    simpa only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG,
      Nat.add_zero, Nat.zero_add] using hnew

/- HOL4: !i k co. i ⋲ elist_globals (FST (SND (co k))) ==>
         !n. k < n ==> i ⋲ elist_globals (FLAT (first_n_exps co n)) -/
theorem elist_globals_first_n_exps_lemma {α β : Type} :
    ∀ i k (co : Nat → α × List exp × β), BAG_IN i (elist_globals (Prod.fst (Prod.snd (co k)))) →
           ∀ n, k < n → BAG_IN i (elist_globals (FLAT (first_n_exps co n))) := by
  intro i k co hi n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hk
    rw [_root_.Aux.FLAT_eq, _root_.Aux.M10PartB.known_prefix_succ, elist_globals_append]
    change 1 ≤ elist_globals ((first_n_exps co n).flatten) i + elist_globals (co n).2.1 i
    by_cases hn : k < n
    · have hh := ih hn
      rw [_root_.Aux.FLAT_eq] at hh
      change 1 ≤ elist_globals ((first_n_exps co n).flatten) i at hh
      omega
    · have he : k = n := by omega
      subst k
      change 1 ≤ elist_globals (co n).2.1 i at hi
      omega

/- HOL4: !i k co. i ⋲ elist_globals (FST (SND (co k))) ==>
         !m n. m < k /\ k < m + n ==> i ⋲ elist_globals (FLAT (first_n_exps (shift_seq m co) n)) -/
theorem elist_globals_first_n_exps_shift_seq_lemma {α β : Type} :
    ∀ i k (co : Nat → α × List exp × β), BAG_IN i (elist_globals (Prod.fst (Prod.snd (co k)))) →
           ∀ m n, m < k ∧ k < m + n → BAG_IN i (elist_globals (FLAT (first_n_exps (shift_seq m co) n))) := by
  intro i k co hi m n ⟨hm, hn⟩
  apply elist_globals_first_n_exps_lemma i (k-m) (shift_seq m co)
  · simpa only [shift_seq, Nat.sub_add_cancel (by omega : m ≤ k)] using hi
  · omega

/- HOL4: !i co n. i ⋲ elist_globals (FLAT (first_n_exps co n)) ==>
     ?k. k < n /\ i ⋲ elist_globals (FST (SND (co k))) -/
theorem elist_globals_first_n_exps_exists {α β : Type} :
    ∀ i (co : Nat → α × List exp × β) n, BAG_IN i (elist_globals (FLAT (first_n_exps co n))) →
       ∃ k, k < n ∧ BAG_IN i (elist_globals (Prod.fst (Prod.snd (co k)))) := by
  intro i co n
  induction n with
  | zero => simp [first_n_exps, GENLIST, FLAT, elist_globals, BAG_IN, EMPTY_BAG]
  | succ n ih =>
    rw [_root_.Aux.FLAT_eq, _root_.Aux.M10PartB.known_prefix_succ, elist_globals_append]
    intro hi
    change 1 ≤ elist_globals ((first_n_exps co n).flatten) i + elist_globals (co n).2.1 i at hi
    by_cases hn : BAG_IN i (elist_globals (co n).2.1)
    · exact ⟨n, by omega, hn⟩
    · have hp : BAG_IN i (elist_globals ((first_n_exps co n).flatten)) := by
        change ¬1 ≤ elist_globals (co n).2.1 i at hn
        change 1 ≤ elist_globals ((first_n_exps co n).flatten) i
        omega
      obtain ⟨k, hk, hh⟩ := ih (by simpa only [_root_.Aux.FLAT_eq] using hp)
      exact ⟨k, by omega, hh⟩

/- HOL4: !c co g0 eas g.
     known c (FST (SND (co 0))) [] g0 = (eas, g) /\
     unique_set_globals [] co /\
     oracle_gapprox_disjoint g0 co ==>
     oracle_gapprox_disjoint g (shift_seq 1 co) -/
theorem oracle_gapprox_disjoint_Install {α β : Type} :
    ∀ c (co : Nat → α × List exp × β) g0 eas g,
       known c (Prod.fst (Prod.snd (co 0))) [] g0 = (eas, g) ∧
       unique_set_globals [] co ∧
       oracle_gapprox_disjoint g0 co →
       oracle_gapprox_disjoint g (shift_seq 1 co) := by
  intro c co g0 eas g ⟨he, hu, hd⟩ n
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  intro i ⟨hg, hi⟩
  rcases known_changed_globals_alt_set c _ [] g0 eas g he i hg with hi0 | hx
  · exact (_root_.Aux.DISJOINT_iff _ _).mp (hd (n+1)) i ⟨hi0, hi⟩
  · have hb := hu ((n+1)+1) i
    rw [first_n_exps_shift_seq co (n+1) 1, List.nil_append,
      List.flatten_append, elist_globals_append] at hb
    have hh : (first_n_exps co 1).flatten = (co 0).2.1 := by
      simp [first_n_exps, GENLIST, SNOC]
    rw [hh] at hb
    have hp := elist_globals_first_n_exps_lemma i n (shift_seq 1 co) hi (n+1) (by omega)
    rw [_root_.Aux.FLAT_eq] at hp
    change elist_globals (co 0).2.1 i +
      elist_globals ((first_n_exps (shift_seq 1 co) (n+1)).flatten) i ≤ 1 at hb
    change 1 ≤ elist_globals (co 0).2.1 i at hx
    change 1 ≤ elist_globals ((first_n_exps (shift_seq 1 co) (n+1)).flatten) i at hp
    omega

/- HOL4: !c xs aenv g0 eas g s0 k.
     known c xs aenv g0 = (eas, g) /\
     unique_set_globals xs s0.compile_oracle /\
     oracle_gapprox_disjoint g0 s0.compile_oracle ==>
     oracle_gapprox_disjoint g (shift_seq k s0.compile_oracle) -/
theorem oracle_gapprox_disjoint_shift_seq_unique_set_globals {κ φ : Type} :
    ∀ c xs aenv g0 eas g (s0 : state κ φ) k,
       known c xs aenv g0 = (eas, g) ∧
       unique_set_globals xs s0.compile_oracle ∧
       oracle_gapprox_disjoint g0 s0.compile_oracle →
       oracle_gapprox_disjoint g (shift_seq k s0.compile_oracle) := by
  intro c xs aenv g0 eas g s0 k ⟨he, hu, hd⟩ n
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  intro i ⟨hg, hi⟩
  rcases known_changed_globals_alt_set c xs aenv g0 eas g he i hg with hi0 | hx
  · exact (_root_.Aux.DISJOINT_iff _ _).mp (hd (n+k)) i ⟨hi0, hi⟩
  · have hp := elist_globals_first_n_exps_lemma i (n+k) s0.compile_oracle hi (n+k+1) (by omega)
    rw [_root_.Aux.FLAT_eq] at hp
    have hb := hu (n+k+1) i
    rw [elist_globals_append] at hb
    change elist_globals xs i + elist_globals ((first_n_exps s0.compile_oracle (n+k+1)).flatten) i ≤ 1 at hb
    change 1 ≤ elist_globals xs i at hx
    change 1 ≤ elist_globals ((first_n_exps s0.compile_oracle (n+k+1)).flatten) i at hp
    omega

/- HOL4: !xs env s0 res s c aenv g0 eas g.
     evaluate (xs,env,s0) = (res,s) /\
     known c xs aenv g0 = (eas, g) /\
     unique_set_globals xs s0.compile_oracle /\
     oracle_gapprox_disjoint g0 s0.compile_oracle ==>
     oracle_gapprox_disjoint g s.compile_oracle -/
theorem oracle_gapprox_disjoint_lemma {κ φ : Type} :
    ∀ xs env (s0 : state κ φ) res s c aenv g0 eas g,
       evaluate (xs, env, s0) = (res, s) ∧
       known c xs aenv g0 = (eas, g) ∧
       unique_set_globals xs s0.compile_oracle ∧
       oracle_gapprox_disjoint g0 s0.compile_oracle →
       oracle_gapprox_disjoint g s.compile_oracle := by
  intro xs env s0 res s c aenv g0 eas g ⟨hev, he, hu, hd⟩
  obtain ⟨k, hk⟩ := evaluate_IMP_shift_seq xs env s0 res s hev
  rw [hk]
  exact oracle_gapprox_disjoint_shift_seq_unique_set_globals c xs aenv g0 eas g s0 k ⟨he, hu, hd⟩

/- HOL4: !c xs aenv g0 eas g env extra s0:((val_approx num_map#'c,'ffi) closSem$state) res s.
   known c xs aenv g0 = (eas, g) /\
   evaluate (xs, env ++ extra, s0) = (res, s) /\
   unique_set_globals xs s0.compile_oracle /\
   LIST_REL val_approx_val aenv env /\
   state_globals_approx s0 g0 /\
   mglobals_disjoint s0.globals xs /\
   oracle_gapprox_disjoint g0 s0.compile_oracle /\
   ssgc_free s0 /\ EVERY vsgc_free (env ++ extra) /\ EVERY esgc_free xs /\
   EVERY val_approx_sgc_free aenv /\ globals_approx_sgc_free g0
   ==>
     state_globals_approx s g /\
     !vs. res = Rval vs ==> LIST_REL val_approx_val (MAP SND eas) vs -/
theorem known_correct_approx {κ φ : Type} :
    ∀ c xs aenv g0 eas g env extra (s0 : state (G × κ) φ) res s,
     known c xs aenv g0 = (eas, g) ∧
     evaluate (xs, env ++ extra, s0) = (res, s) ∧
     unique_set_globals xs s0.compile_oracle ∧
     LIST_REL val_approx_val aenv env ∧
     state_globals_approx s0 g0 ∧
     mglobals_disjoint s0.globals xs ∧
     oracle_gapprox_disjoint g0 s0.compile_oracle ∧
     ssgc_free s0 ∧ EVERY vsgc_free (env ++ extra) ∧ EVERY esgc_free xs ∧
     EVERY val_approx_sgc_free aenv ∧ globals_approx_sgc_free g0
     →
       state_globals_approx s g ∧
       ∀ vs, res = Rval vs → LIST_REL val_approx_val (MAP Prod.snd eas) vs := by
  intro c xs aenv g0 eas g env extra s0 res s ⟨hk, hev, hu, hl, hap, hd, ho, hs, hv, hx, ha, hg⟩
  have h := _root_.Aux.M10PartB.known_ap (_root_.Aux.M10PartB.approx_facts (G × κ) φ) _ c xs aenv env extra g0
    s0 res s _ (fun _ => 0) rfl hl ha hv hx (_root_.Aux.M10PartB.st_make hu hap hd ho hs hg)
    (fun i => Nat.le_refl _) hev
  rw [hk] at h
  exact ⟨h.1.app, h.2.2⟩

/- HOL4: known c xs aenv LN = (ys, g) ==>
  oracle_monotonic (SET_OF_BAG o elist_globals o FST o SND)
      (<) (SET_OF_BAG b) co ==>
  b = elist_globals xs ==>
  oracle_gapprox_disjoint g co -/
theorem monotonic_gapprox_disjoint {α β : Type} :
    ∀ c xs aenv ys g b (co : Nat → α × List exp × β),
    known c xs aenv LN = (ys, g) →
    oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd)
        (· < ·) (SET_OF_BAG b) co →
    b = elist_globals xs →
    oracle_gapprox_disjoint g co := by
  intro c xs aenv ys g b co he hm hb n
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  intro i ⟨hi, hn⟩
  have hh := known_changed_globals_alt_set c xs aenv LN ys g he i hi
  rcases hh with h0 | hx
  · simpa [sptree.domain] using h0
  · have hf := hm.2 n i i ⟨by simpa only [hb] using hx, hn⟩
    omega

/- HOL4: elist_globals (xs ++ FLAT ys) = FOLDR $⊎ {||} (MAP elist_globals (xs :: ys)) -/
theorem elist_globals_FLAT_APPEND_FOLDR :
    ∀ xs ys,
    elist_globals (xs ++ FLAT ys) = FOLDR BAG_UNION EMPTY_BAG (MAP elist_globals (xs :: ys)) := by
  intro xs ys
  rw [elist_globals_append, _root_.Aux.M10PartB.known_flat_globals]
  rfl

/- HOL4: elist_globals (FLAT ys) = elist_globals [] ⊎ FOLDR $⊎ {||} (MAP elist_globals ys) -/
theorem elist_globals_FLAT_FOLDR :
    ∀ ys,
    elist_globals (FLAT ys) = BAG_UNION (elist_globals []) (FOLDR BAG_UNION EMPTY_BAG (MAP elist_globals ys)) := by
  intro ys
  rw [_root_.Aux.M10PartB.known_flat_globals]
  funext i
  simp [elist_globals, BAG_UNION, EMPTY_BAG]

/- HOL4: oracle_monotonic (SET_OF_BAG o elist_globals o FST o SND) (<)
      (SET_OF_BAG (elist_globals xs)) co ==>
  BAG_ALL_DISTINCT (elist_globals xs) /\
  (!n. BAG_ALL_DISTINCT (elist_globals (FST (SND (co n))))) ==>
  unique_set_globals xs co -/
theorem monotonic_unique_set_globals {α β : Type} :
    ∀ xs (co : Nat → α × List exp × β),
    oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·)
        (SET_OF_BAG (elist_globals xs)) co →
    BAG_ALL_DISTINCT (elist_globals xs) ∧
    (∀ n, BAG_ALL_DISTINCT (elist_globals (Prod.fst (Prod.snd (co n))))) →
    unique_set_globals xs co := by
  intro xs co hm ⟨hx, hc⟩ n
  induction n with
  | zero => simpa [first_n_exps, GENLIST] using hx
  | succ n ih =>
    rw [_root_.Aux.M10PartB.known_prefix_succ, ← List.append_assoc,
      elist_globals_append]
    intro i
    have hp := ih i
    have hn := hc n i
    change elist_globals (xs ++ (first_n_exps co n).flatten) i ≤ 1 at hp
    change elist_globals (co n).2.1 i ≤ 1 at hn
    change elist_globals (xs ++ (first_n_exps co n).flatten) i + elist_globals (co n).2.1 i ≤ 1
    by_cases he : elist_globals (co n).2.1 i = 0
    · omega
    · have hmemb : BAG_IN i (elist_globals (co n).2.1) := by change 1 ≤ _; omega
      have hxs : elist_globals xs i = 0 := by
        apply Classical.byContradiction
        intro hne
        have hb : BAG_IN i (elist_globals xs) := by change 1 ≤ _; omega
        have := hm.2 n i i ⟨hb, hmemb⟩
        omega
      have hpre : elist_globals ((first_n_exps co n).flatten) i = 0 := by
        apply Classical.byContradiction
        intro hne
        have hb : BAG_IN i (elist_globals (FLAT (first_n_exps co n))) := by
          rw [_root_.Aux.FLAT_eq]
          change 1 ≤ _
          omega
        obtain ⟨k, hk, hi⟩ := elist_globals_first_n_exps_exists i co n hb
        have := hm.1 k n i i ⟨hk, hi, hmemb⟩
        omega
      rw [elist_globals_append]
      change elist_globals xs i + elist_globals ((first_n_exps co n).flatten) i + _ ≤ 1
      omega

/- HOL4: oracle_gapprox_subspt (pure_co f ∘ co) = oracle_gapprox_subspt co /\
  oracle_state_sgc_free (pure_co f ∘ co) = oracle_state_sgc_free co -/
theorem pure_co_oracle_props {α β γ : Type} :
    ∀ (f : β → γ) (co : Nat → (G × α) × β),
    oracle_gapprox_subspt (pure_co f ∘ co) = oracle_gapprox_subspt co ∧
    oracle_state_sgc_free (pure_co f ∘ co) = oracle_state_sgc_free co := by
  intros
  exact ⟨rfl, rfl⟩

/- HOL4: is_state_oracle (compile_inc c) co ==>
  BAG_OF_SET (domain (FST (FST (co n)))) <= BAG_UNION
    (BAG_OF_SET (domain (FST (FST (co 0)))))
    (elist_globals (FLAT (first_n_exps co n))) -/
theorem state_oracle_domain {α β : Type} :
    ∀ c (co : Nat → (G × α) × List exp × β) n,
    is_state_oracle (compile_inc c) co →
      SUB_BAG (BAG_OF_SET (sptree.domain (co n).1.1))
        (BAG_UNION (BAG_OF_SET (sptree.domain (co 0).1.1))
          (elist_globals (FLAT (first_n_exps co n)))) := by
  intro c co n ho
  induction n with
  | zero =>
    intro i k hk
    simpa [first_n_exps, GENLIST, FLAT, elist_globals, BAG_UNION, EMPTY_BAG] using hk
  | succ n ih =>
    have he : known (reset_inline_factor c) (co n).2.1 [] (co n).1.1 =
        ((known (reset_inline_factor c) (co n).2.1 [] (co n).1.1).1, (co (n+1)).1.1) := by
      rw [ho n]
      rfl
    have hn := known_changed_globals_alt _ _ _ _ _ _ he
    intro i k hk
    have hb := hn i k hk
    have hi := ih i (BAG_OF_SET (sptree.domain (co n).1.1) i) (Nat.le_refl _)
    rw [_root_.Aux.FLAT_eq, _root_.Aux.M10PartB.known_prefix_succ, elist_globals_append]
    rw [_root_.Aux.FLAT_eq] at hi
    change k ≤ BAG_OF_SET (sptree.domain (co n).1.1) i + elist_globals (co n).2.1 i at hb
    change BAG_OF_SET (sptree.domain (co n).1.1) i ≤
      BAG_OF_SET (sptree.domain (co 0).1.1) i + elist_globals ((first_n_exps co n).flatten) i at hi
    change k ≤ BAG_OF_SET (sptree.domain (co 0).1.1) i +
      (elist_globals ((first_n_exps co n).flatten) i + elist_globals (co n).2.1 i)
    omega

/- HOL4: exp_rel (dec_inline_factor c) aenv g e1 e2 <=> exp_rel c aenv g e1 e2 -/
theorem exp_rel_dec_inline_factor :
    ∀ c aenv g e1 e2, exp_rel (dec_inline_factor c) aenv g e1 e2 ↔ exp_rel c aenv g e1 e2 := by
  intros
  rfl

/- HOL4: (∀v i g c. v_rel c g (Number i) v ⇔ v = Number i) ∧ (∀w v g c. v_rel c g (Word64 w) v ⇔ v = Word64 w) ∧
  (∀ws v g c. v_rel c g (ByteVector ws) v ⇔ v = ByteVector ws) ∧
  (∀v n g c b. v_rel c g (RefPtr b n) v ⇔ v = RefPtr b n) ∧
  (∀xs v n g c. v_rel c g (Block n xs) v ⇔ ∃ys. v = Block n ys ∧ LIST_REL (v_rel c g) xs ys) ∧
  (∀v num_args loc_opt g env1 e1 c args1.
     v_rel c g (Closure loc_opt args1 env1 num_args e1) v ⇔
     every_Fn_vs_NONE [e1] ∧
     ∃aenv env1a env1b args2 env2a env2b e2.
       env1 = env1a ++ env1b ∧ fv_max (num_args + LENGTH env1a) [e1] ∧ LIST_REL (v_rel c g) args1 args2 ∧
       LIST_REL (v_rel c g) env1a env2a ∧ LIST_REL val_approx_val aenv env1a ∧
       exp_rel c (REPLICATE num_args Other ++ aenv) g e1 e2 ∧ v = Closure loc_opt args2 (env2a ++ env2b) num_args e2) ∧
  ∀v loc_opt i g funs1 env1 c args1.
    v_rel c g (Recclosure loc_opt args1 env1 funs1 i) v ⇔
    EVERY (λ(n,e). every_Fn_vs_NONE [e]) funs1 ∧
    (let
       clos = case loc_opt of NONE => REPLICATE (LENGTH funs1) Other | SOME loc => clos_gen_noinline loc 0 funs1
     in
       ∃aenv env1a env1b args2 env2a env2b funs2.
         env1 = env1a ++ env1b ∧ EVERY (λ(num_args,exp). fv_max (num_args + LENGTH funs1 + LENGTH env1a) [exp]) funs1 ∧
         LIST_REL (v_rel c g) args1 args2 ∧ LIST_REL (v_rel c g) env1a env2a ∧ LIST_REL val_approx_val aenv env1a ∧
         LIST_REL (f_rel c (clos ++ aenv) g) funs1 funs2 ∧ v = Recclosure loc_opt args2 (env2a ++ env2b) funs2 i) -/
theorem v_rel_def :
    (∀ v i g c, v_rel c g (Number i) v ↔ v = Number i) ∧ (∀ w v g c, v_rel c g (Word64 w) v ↔ v = Word64 w) ∧
    (∀ ws v g c, v_rel c g (ByteVector ws) v ↔ v = ByteVector ws) ∧
    (∀ v n g c b, v_rel c g (RefPtr b n) v ↔ v = RefPtr b n) ∧
    (∀ xs v n g c, v_rel c g (Block n xs) v ↔ ∃ ys, v = Block n ys ∧ LIST_REL (v_rel c g) xs ys) ∧
    (∀ v num_args loc_opt g env1 e1 c args1,
       v_rel c g (Closure loc_opt args1 env1 num_args e1) v ↔
       every_Fn_vs_NONE [e1] ∧
       ∃ aenv env1a env1b args2 env2a env2b e2,
         env1 = env1a ++ env1b ∧ fv_max (num_args + LENGTH env1a) [e1] ∧ LIST_REL (v_rel c g) args1 args2 ∧
         LIST_REL (v_rel c g) env1a env2a ∧ LIST_REL val_approx_val aenv env1a ∧
         exp_rel c (REPLICATE num_args Other ++ aenv) g e1 e2 ∧ v = Closure loc_opt args2 (env2a ++ env2b) num_args e2) ∧
    ∀ v loc_opt i g funs1 env1 c args1,
      v_rel c g (Recclosure loc_opt args1 env1 funs1 i) v ↔
      EVERY (fun (_, e) => every_Fn_vs_NONE [e]) funs1 ∧
      (let clos := match loc_opt with | none => REPLICATE (LENGTH funs1) Other | some loc => clos_gen_noinline loc 0 funs1
       ∃ aenv env1a env1b args2 env2a env2b funs2,
           env1 = env1a ++ env1b ∧ EVERY (fun (num_args, exp) => fv_max (num_args + LENGTH funs1 + LENGTH env1a) [exp]) funs1 ∧
           LIST_REL (v_rel c g) args1 args2 ∧ LIST_REL (v_rel c g) env1a env2a ∧ LIST_REL val_approx_val aenv env1a ∧
           LIST_REL (f_rel c (clos ++ aenv) g) funs1 funs2 ∧ v = Recclosure loc_opt args2 (env2a ++ env2b) funs2 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v i g c
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num i
  · intro w v g c
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word w
  · intro ws v g c
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes ws
  · intro v n g c b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .ptr b n
  · intro xs v n g c
    constructor
    · intro h
      cases h with
      | block _ hs => exact ⟨_, rfl, (_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mp hs⟩
    · rintro ⟨ys, rfl, hs⟩
      exact .block n ((_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mpr hs)
  · intro v n p g env x c args
    simp only [_root_.Aux.REPLICATE_eq, LENGTH]
    constructor
    · intro h
      cases h with
      | closure p n u w hn hf ha he hv hx =>
        exact ⟨hn, _, _, u, _, _, w, _, rfl, hf,
          (_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mp ha,
          (_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mp he, hv, hx, rfl⟩
    · rintro ⟨hn, a, es, u, ys, fs, w, y, rfl, hf, ha, he, hv, hx, rfl⟩
      exact .closure p n u w hn hf
        ((_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mpr ha)
        ((_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mpr he) hv hx
  · intro v p i g ms env c args
    simp only [_root_.Aux.REPLICATE_eq, LENGTH]
    constructor
    · intro h
      cases h with
      | recclosure p i u w hn hf ha he hv hx =>
        refine ⟨hn, _, _, u, _, _, w, _, rfl, hf,
          (_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mp ha,
          (_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mp he, hv, ?_, rfl⟩
        cases p <;> exact hx
    · rintro ⟨hn, a, es, u, ys, fs, w, ns, rfl, hf, ha, he, hv, hx, rfl⟩
      apply v_rel.recclosure p i u w hn hf
        ((_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mpr ha)
        ((_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mpr he) hv
      cases p <;> exact hx

/- HOL4: v_rel_app c g v1 v2 NONE = v_rel c g v1 v2 -/
theorem v_rel_app_NONE :
    ∀ c g v1 v2, v_rel_app c g v1 v2 none = v_rel c g v1 v2 := by
  intro c g v1 v2
  apply propext
  cases v1 <;> try exact Iff.rfl
  rename_i p args env n x
  rw [v_rel_def.2.2.2.2.2.1]
  simp only [v_rel_app, _root_.Aux.REPLICATE_eq, LENGTH]
  constructor
  · rintro ⟨hn, a, es, u, ys, fs, w, y, aa, he, hf, ha, hv, hap, rfl, hx, hy⟩
    exact ⟨hn, a, es, u, ys, fs, w, y, he, hf, ha, hv, hap, hx, hy⟩
  · rintro ⟨hn, a, es, u, ys, fs, w, y, he, hf, ha, hv, hap, hx, hy⟩
    exact ⟨hn, a, es, u, ys, fs, w, y, _, he, hf, ha, hv, hap, rfl, hx, hy⟩

/- HOL4: exp_rel (c with inline_factor := k) = exp_rel c -/
theorem exp_rel_upd_inline_factor :
    ∀ (c : config) k, exp_rel { c with inline_factor := k } = exp_rel c := by
  intros
  rfl

/- HOL4: f_rel (c with inline_factor := k) = f_rel c -/
theorem f_rel_upd_inline_factor :
    ∀ (c : config) k, f_rel { c with inline_factor := k } = f_rel c := by
  intros
  rfl

/- HOL4: !c. v_rel (c with inline_factor := k) = v_rel c -/
theorem v_rel_upd_inline_factor :
    ∀ k, ∀ c, v_rel { c with inline_factor := k } = v_rel c := by
  intro k c
  funext g x y
  apply propext
  constructor
  · intro h
    simpa only using _root_.Aux.M10PartB.known_inline_value
      { c with inline_factor := k } c.inline_factor g x y h
  · exact _root_.Aux.M10PartB.known_inline_value c k g x y

/- HOL4: v_rel c g x (Block n ys) <=>
     ?xs. x = Block n xs /\ LIST_REL (v_rel c g) xs ys -/
theorem v_rel_Block :
    ∀ c g x n ys,
    v_rel c g x (Block n ys) ↔
       ∃ xs, x = Block n xs ∧ LIST_REL (v_rel c g) xs ys := by
  intro c g x n ys
  constructor
  · intro h
    cases h
    rename_i xs hs
    exact ⟨xs, rfl, (_root_.Aux.M10PartB.known_vs_iff c g xs ys).mp hs⟩
  · rintro ⟨xs, rfl, hs⟩
    exact .block n ((_root_.Aux.M10PartB.known_vs_iff c g xs ys).mpr hs)

/- HOL4: (v_rel c g (Boolv b) v ⇔ v = Boolv b) ∧
   (v_rel c g v (Boolv b) ⇔ v = Boolv b) -/
theorem v_rel_Boolv :
    ∀ c g b v,
    (v_rel c g (Boolv b) v ↔ v = Boolv b) ∧
     (v_rel c g v (Boolv b) ↔ v = Boolv b) := by
  intro c g b v
  unfold Boolv
  split <;> exact _root_.Aux.M10PartB.known_empty c g _ v

/- HOL4: (v_rel c g Unit v ⇔ v = Unit) ∧ (v_rel c g v Unit ⇔ v = Unit) -/
theorem v_rel_Unit :
    ∀ c g v,
    (v_rel c g closSem.Unit v ↔ v = closSem.Unit) ∧ (v_rel c g v closSem.Unit ↔ v = closSem.Unit) := by
  intro c g v
  exact _root_.Aux.M10PartB.known_empty c g _ v

/- HOL4: v_rel c g x y ==> v_to_mlstring y = v_to_mlstring x -/
theorem v_rel_IMP_v_to_mlstring :
    ∀ c g x y, v_rel c g x y → v_to_mlstring y = v_to_mlstring x := by
  intro c g x y h
  cases h <;> rfl

/- HOL4: !x y c g.
      v_rel c g x y ==>
      !ns. (v_to_list x = SOME (MAP Word64 ns)) <=>
           (v_to_list y = SOME (MAP Word64 ns)) -/
theorem v_rel_IMP_v_to_words_lemma :
    ∀ x y c g,
        v_rel c g x y →
        ∀ ns, (v_to_list x = some (MAP Word64 ns)) ↔
             (v_to_list y = some (MAP Word64 ns)) := by
  intro x y c g h ns
  exact _root_.Aux.M9PartB.mapLiteral (_root_.Aux.M10PartB.known_simple_val_rel c g) Word64
    (fun z w => (_root_.Aux.M10PartB.known_simple_val_rel c g).2.2.1 z w)
    (fun z w => Iff.of_eq (closProps.simple_val_rel_Word64_left
      (_root_.Aux.M10PartB.known_simple_val_rel c g) z w)) x y h ns

/- HOL4: v_rel c g x y ==> v_to_words y = v_to_words x -/
theorem v_rel_IMP_v_to_words :
    ∀ c g x y, v_rel c g x y → v_to_words y = v_to_words x := by
  intro c g x y h
  exact (closProps.simple_val_rel_v_to_words x y ⟨_root_.Aux.M10PartB.known_simple_val_rel c g, h⟩).symm

/- HOL4: (ref_rel c g (ValueArray vs) x ⇔ ∃ys. x = ValueArray ys ∧ LIST_REL (v_rel c g) vs ys) ∧
  (ref_rel c g (ByteArray bs) x ⇔ x = ByteArray bs) ∧ (ref_rel c g (Thunk m v) x ⇔ ∃w. x = Thunk m w ∧ v_rel c g v w) -/
theorem ref_rel_simps :
    ∀ c g vs x bs m v,
    (ref_rel c g (ValueArray vs) x ↔ ∃ ys, x = ValueArray ys ∧ LIST_REL (v_rel c g) vs ys) ∧
    (ref_rel c g (ByteArray bs) x ↔ x = ByteArray bs) ∧ (ref_rel c g (.Thunk m v) x ↔ ∃ w, x = .Thunk m w ∧ v_rel c g v w) := by
  intro c g vs x bs m v
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; cases h; exact ⟨_, rfl, ‹_›⟩
    · rintro ⟨ys, rfl, h⟩; exact .array h
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes bs
  · constructor
    · intro h; cases h; exact ⟨_, rfl, ‹_›⟩
    · rintro ⟨w, rfl, h⟩; exact .thunk m h

/- HOL4: ref_rel (c with inline_factor := k) = ref_rel c -/
theorem ref_rel_upd_inline_factor :
    ∀ (c : config) k, ref_rel { c with inline_factor := k } = ref_rel c := by
  intro c k
  funext g x y
  apply propext
  constructor <;> intro h <;> cases h with
  | bytes bs => exact .bytes bs
  | array h => exact .array (by simpa only [v_rel_upd_inline_factor] using h)
  | thunk m h => exact .thunk m (by simpa only [v_rel_upd_inline_factor] using h)

/- HOL4: compile_inc (c with inline_factor := k) = compile_inc c -/
theorem compile_inc_upd_inline_factor {α : Type} :
    ∀ (c : config) k, @compile_inc α { c with inline_factor := k } = compile_inc c := by
  intros
  rfl

/- HOL4: state_rel (c with inline_factor := k) = state_rel c -/
theorem state_rel_upd_inline_factor {κ φ : Type} :
    ∀ (c : config) k, @state_rel κ φ { c with inline_factor := k } = state_rel c := by
  intro c k
  funext g s t
  simp only [state_rel, v_rel_upd_inline_factor, ref_rel_upd_inline_factor,
    compile_inc_upd_inline_factor]

/- HOL4: !c g v1 v2 g'. v_rel c g v1 v2 ∧ subspt g g' ⇒ v_rel c g' v1 v2 -/
theorem v_rel_subspt :
    ∀ c g v1 v2 g', v_rel c g v1 v2 ∧ sptree.subspt g g' → v_rel c g' v1 v2 := by
  intro c g v1 v2 g' ⟨h, hs⟩
  exact _root_.Aux.M10PartB.known_value_subspt c g g' v1 v2 h hs

/- HOL4: ∀vs1 vs2. LIST_REL (v_rel c g) vs1 vs2 ⇒
             ∀g'. subspt g g' ⇒ LIST_REL (v_rel c g') vs1 vs2 -/
theorem v_rel_LIST_REL_subspt :
    ∀ c g,
    ∀ vs1 vs2, LIST_REL (v_rel c g) vs1 vs2 →
               ∀ g', sptree.subspt g g' → LIST_REL (v_rel c g') vs1 vs2 := by
  intro c g xs ys h g' hs
  exact (_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mp
    (_root_.Aux.M10PartB.known_values_subspt c g g' xs ys
      ((_root_.Aux.M10PartB.known_vs_iff _ _ _ _).mpr h) hs)

/- HOL4: !c g r1 r2 g'. ref_rel c g r1 r2 /\ subspt g g' ==> ref_rel c g' r1 r2 -/
theorem ref_rel_subspt :
    ∀ c g r1 r2 g', ref_rel c g r1 r2 ∧ sptree.subspt g g' → ref_rel c g' r1 r2 := by
  intro c g r1 r2 g' ⟨h, hs⟩
  cases h with
  | bytes bs => exact .bytes bs
  | array h => exact .array (v_rel_LIST_REL_subspt c g _ _ h g' hs)
  | thunk m h => exact .thunk m (v_rel_subspt c g _ _ g' ⟨h, hs⟩)

/- HOL4: !c g s1 s2 g'. state_rel c g s1 s2 /\ subspt g g' ==> state_rel c g' s1 s2 -/
theorem state_rel_subspt {κ φ : Type} :
    ∀ c g (s1 : state (G × κ) φ) s2 g', state_rel c g s1 s2 ∧ sptree.subspt g g' → state_rel c g' s1 s2 := by
  intro c g s1 s2 g' ⟨⟨ho, hv, hs, ht, hc, hf, hm, hg, hr, hco, hto, hp⟩, hsub⟩
  refine ⟨ho, hv, hs, ht, hc, hf, hm, ?_, ?_, hco, hto, hp⟩
  · apply _root_.Aux.M10PartB.related_list_mono _ _ _ hg
    intro x y h
    exact _root_.Aux.M10PartB.related_option_mono
      (fun x y h => v_rel_subspt c g x y g' ⟨h, hsub⟩) x y h
  · exact ⟨hr.1, fun i hi => ref_rel_subspt c g _ _ g' ⟨hr.2 i hi, hsub⟩⟩

/- HOL4: !co. co_every_Fn_vs_NONE co ==> !n. co_every_Fn_vs_NONE (shift_seq n co) -/
theorem co_every_Fn_vs_NONE_shift_seq {α β γ δ : Type} :
    ∀ (co : Nat → α × List exp × List (β × γ × exp × δ)), co_every_Fn_vs_NONE co → ∀ n, co_every_Fn_vs_NONE (shift_seq n co) := by
  intro co h n k
  exact h (k+n)

/- HOL4: state_rel c g s t /\ ssgc_free s /\ oracle_state_sgc_free s.compile_oracle ==>
     elist_globals (FST (SND (t.compile_oracle n))) <= elist_globals (FST (SND (s.compile_oracle n))) -/
theorem state_rel_co_elist_globals {κ φ : Type} :
    ∀ c g (s : state (G × κ) φ) t n,
    state_rel c g s t ∧ ssgc_free s ∧ oracle_state_sgc_free s.compile_oracle →
       SUB_BAG (elist_globals (Prod.fst (Prod.snd (t.compile_oracle n)))) (elist_globals (Prod.fst (Prod.snd (s.compile_oracle n)))) := by
  intro c g s t n ⟨hr, hs, ho⟩
  have hc := hr.2.2.2.2.2.2.2.2.2.2.1
  rw [hc]
  exact known_elglobals_dont_grow (reset_inline_factor c) _ [] _ _ _
    ⟨rfl, (hs.2.2.2.2 n _ _ rfl).1, True.intro, ho n⟩

/- HOL4: state_rel c g s t /\ ssgc_free s /\ oracle_state_sgc_free s.compile_oracle ==>
     elist_globals (FLAT (first_n_exps t.compile_oracle n)) <= elist_globals (FLAT (first_n_exps s.compile_oracle n)) -/
theorem state_rel_first_n_exps {κ φ : Type} :
    ∀ c g (s : state (G × κ) φ) t n,
    state_rel c g s t ∧ ssgc_free s ∧ oracle_state_sgc_free s.compile_oracle →
       SUB_BAG (elist_globals (FLAT (first_n_exps t.compile_oracle n))) (elist_globals (FLAT (first_n_exps s.compile_oracle n))) := by
  intro c g s t n h
  induction n with
  | zero => exact fun k i hi => hi
  | succ n ih =>
    rw [_root_.Aux.FLAT_eq, _root_.Aux.FLAT_eq,
      _root_.Aux.M10PartB.known_prefix_succ, _root_.Aux.M10PartB.known_prefix_succ,
      elist_globals_append, elist_globals_append]
    intro k i hi
    have hp := ih k (elist_globals (FLAT (first_n_exps t.compile_oracle n)) k) (Nat.le_refl _)
    rw [_root_.Aux.FLAT_eq, _root_.Aux.FLAT_eq] at hp
    have hn := state_rel_co_elist_globals c g s t n h k
      (elist_globals (t.compile_oracle n).2.1 k) (Nat.le_refl _)
    change i ≤ _ + _ at hi ⊢
    change elist_globals ((first_n_exps t.compile_oracle n).flatten) k ≤ _ at hp
    change elist_globals (t.compile_oracle n).2.1 k ≤ _ at hn
    omega

/- HOL4: !xs. state_rel c g s t /\ ssgc_free s /\ oracle_state_sgc_free s.compile_oracle /\
   unique_set_globals xs s.compile_oracle ==> unique_set_globals xs t.compile_oracle -/
theorem state_rel_unique_set_globals {κ φ : Type} :
    ∀ c g (s : state (G × κ) φ) t,
    ∀ xs, state_rel c g s t ∧ ssgc_free s ∧ oracle_state_sgc_free s.compile_oracle ∧
     unique_set_globals xs s.compile_oracle → unique_set_globals xs t.compile_oracle := by
  intro c g s t xs ⟨hr, hs, ho, hu⟩ n k
  have hb := hu n k
  have hh := state_rel_first_n_exps c g s t n ⟨hr, hs, ho⟩ k
    (elist_globals (FLAT (first_n_exps t.compile_oracle n)) k) (Nat.le_refl _)
  rw [_root_.Aux.FLAT_eq, _root_.Aux.FLAT_eq] at hh
  rw [elist_globals_append] at hb ⊢
  change elist_globals xs k + elist_globals ((first_n_exps t.compile_oracle n).flatten) k ≤ 1
  change elist_globals xs k + elist_globals ((first_n_exps s.compile_oracle n).flatten) k ≤ 1 at hb
  change elist_globals ((first_n_exps t.compile_oracle n).flatten) k ≤ _ at hh
  omega

/- HOL4: !c g s t n v1. state_rel c g s t /\ get_global n s.globals = SOME (SOME v1) ==>
   ?v2. get_global n t.globals = SOME (SOME v2) /\ v_rel c g v1 v2 -/
theorem state_rel_get_global_IMP {κ φ : Type} :
    ∀ c g (s : state (G × κ) φ) t n v1, state_rel c g s t ∧ get_global n s.globals = some (some v1) →
     ∃ v2, get_global n t.globals = some (some v2) ∧ v_rel c g v1 v2 := by
  intro c g s t n v1 ⟨h, hn⟩
  have hg := h.2.2.2.2.2.2.2.1
  obtain ⟨hl, hi⟩ := _root_.Aux.M10PartB.related_list_index _ _ _ hg
  simp only [get_global] at hn
  split at hn
  · have hr := hi n (by assumption)
    have he := Option.some.inj hn
    rw [he] at hr
    cases hx : EL n t.globals with
    | none => simp [hx, OPTREL] at hr
    | some v2 =>
      exact ⟨v2, by simp [get_global, ← hl, hx, show n < s.globals.length from by assumption],
        by simpa only [hx, OPTREL] using hr⟩
  · contradiction

/- HOL4: !c g s t xs ys opp. state_rel c g s t /\ LIST_REL (v_rel c g) xs ys ==>
    case do_app opp xs s of
      | Rerr err1 => ?err2. do_app opp ys t = Rerr err2 /\
                            exc_rel (v_rel c g) err1 err2
      | Rval (x, s1) => ?y t1. v_rel c g x y /\ state_rel c g s1 t1 /\
                               do_app opp ys t = Rval (y, t1) -/
theorem do_app_lemma {κ φ : Type} :
    ∀ c g (s : state (G × κ) φ) t xs ys opp, state_rel c g s t ∧ LIST_REL (v_rel c g) xs ys →
      match do_app opp xs s with
        | Rerr err1 => ∃ err2, do_app opp ys t = Rerr err2 ∧
                              exc_rel (v_rel c g) err1 err2
        | Rval (x, s1) => ∃ y t1, v_rel c g x y ∧ state_rel c g s1 t1 ∧
                                 do_app opp ys t = Rval (y, t1) := by
  intro c g s t xs ys opp h
  have hh := closProps.simple_val_rel_do_app (opp := opp) (s := s) (t := t)
    ⟨_root_.Aux.M10PartB.known_simple_val_rel c g,
      _root_.Aux.M10PartB.known_simple_state c g⟩ h
  cases hx : closSem.do_app opp xs s <;> simpa only [hx] using hh

/- HOL4: args <> [] /\ num_args = LENGTH args
   ==>
   evaluate_app (SOME loc) (Closure (SOME loc) [] env num_args body) args s =
   if s.clock < LENGTH args then
     (Rerr (Rabort Rtimeout_error), s with clock := 0)
   else
     evaluate ([body], args ++ env, dec_clock num_args s) -/
theorem evaluate_app_exact_rw {κ φ : Type} :
    ∀ args num_args loc env body (s : state κ φ),
    args ≠ [] ∧ num_args = LENGTH args
     →
     evaluate_app (some loc) (Closure (some loc) [] env num_args body) args s =
     if s.clock < LENGTH args then
       (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
     else
       evaluate ([body], args ++ env, dec_clock num_args s) := by
  rintro (_ | ⟨a, args⟩) num_args loc env body s ⟨hne, hn⟩
  · exact False.elim (hne rfl)
  subst num_args
  have ht : TAKE (LENGTH (a::args)) (REVERSE (a::args)) = REVERSE (a::args) := by
    apply List.take_of_length_le
    simp [LENGTH, REVERSE]
  have hd : DROP (LENGTH (a::args)) (REVERSE (a::args)) = [] := by
    apply List.drop_eq_nil_iff.mpr
    simp [LENGTH, REVERSE]
  have hc : dest_closure s.max_app (some loc)
      (Closure (some loc) [] env (LENGTH (a::args)) body) (a::args) =
      some (Full_app body ((a::args) ++ env) []) := by
    simp only [dest_closure, check_loc]
    simp only [LENGTH] at ht hd ⊢
    simp [TAKE, DROP, REVERSE] at ht hd
    simp [ht, hd, LENGTH, TAKE, DROP, REVERSE]
  rw [evaluate_app, hc]
  simp only [LENGTH, List.length_nil, Nat.sub_zero]
  split
  · rfl
  · rw [fix_clock_evaluate]
    generalize evaluate ([body], (a::args) ++ env, dec_clock ((a::args).length) s) = res
    rcases res with ⟨res, t⟩
    cases res with
    | Rerr e => rfl
    | Rval vs =>
      cases vs with
      | nil => rfl
      | cons x xs => cases xs <;> simp [evaluate_app_NIL]

/- HOL4: loptrel fv numargs (SOME loc1) lopt2 ⇔ lopt2 = SOME loc1 -/
theorem loptrel_arg1_SOME :
    ∀ fv numargs loc1 lopt2, loptrel fv numargs (some loc1) lopt2 ↔ lopt2 = some loc1 := by
  intros
  simp [loptrel]

/- HOL4: loptrel fv numargs NONE lopt2 ⇔
  lopt2 = NONE ∨
  ∃loc2.
    lopt2 = SOME loc2 ∧
    ((∃v32 bod. fv = Closure (SOME loc2) [] v32 numargs bod) ∨
     ∃v35 ae' v37 fns i.
       fv = Recclosure v35 ae' v37 fns i ∧
       ∃loc1'. v35 = SOME loc1' ∧ i < LENGTH fns ∧ loc2 = loc1' + 2 * i ∧ numargs = FST fns❲i❳ ∧ ae' = []) -/
theorem loptrel_arg1_NONE :
    ∀ fv numargs lopt2,
    loptrel fv numargs none lopt2 ↔
    lopt2 = none ∨
    ∃ loc2,
      lopt2 = some loc2 ∧
      ((∃ v32 bod, fv = Closure (some loc2) [] v32 numargs bod) ∨
       ∃ v35 ae' v37 fns i,
         fv = Recclosure v35 ae' v37 fns i ∧
         ∃ loc1', v35 = some loc1' ∧ i < LENGTH fns ∧ loc2 = loc1' + 2 * i ∧ numargs = Prod.fst (EL i fns) ∧ ae' = []) := by
  intro fv numargs lopt2
  cases lopt2 with
  | none => simp [loptrel]
  | some loc =>
    cases fv <;> simp [loptrel]
    all_goals first
      | rename_i l xs env n body
        cases l <;> simp [eq_comm, and_assoc, and_comm]
      | rename_i l xs env fs i
        cases l <;> simp

/- HOL4: dest_closure max_app loc_opt f2 xs = SOME x ==>
    (?loc arg_env clo_env num_args e. f2 = Closure loc arg_env clo_env num_args e) \/
    (?loc arg_env clo_env fns i. f2 = Recclosure loc arg_env clo_env fns i) -/
theorem dest_closure_SOME_IMP :
    ∀ max_app loc_opt f2 xs x,
    dest_closure max_app loc_opt f2 xs = some x →
      (∃ loc arg_env clo_env num_args e, f2 = Closure loc arg_env clo_env num_args e) ∨
      (∃ loc arg_env clo_env fns i, f2 = Recclosure loc arg_env clo_env fns i) := by
  intro max_app loc_opt f2 xs x h
  cases f2 <;> simp_all [dest_closure]

/- HOL4: !g0 g s. subspt g0 g /\ state_globals_approx s g ==>
   state_globals_approx s g0 -/
theorem state_globals_approx_subspt {κ φ : Type} :
    ∀ g0 g (s : state κ φ), sptree.subspt g0 g ∧ state_globals_approx s g →
     state_globals_approx s g0 := by
  intro g0 g s ⟨hsub, h⟩ k x a ⟨hg, ha⟩
  exact h k x a ⟨hg, _root_.Aux.subspt_lookup g0 g k a hsub ha⟩

/- HOL4: !g0 g co. subspt g0 g /\ oracle_gapprox_disjoint g co ==>
   oracle_gapprox_disjoint g0 co -/
theorem oracle_gapprox_disjoint_subspt {α β γ δ : Type} :
    ∀ (g0 : spt α) g (co : β → γ × List exp × δ), sptree.subspt g0 g ∧ oracle_gapprox_disjoint g co →
     oracle_gapprox_disjoint g0 co := by
  intro g0 g co ⟨hsub, h⟩ n
  funext k
  apply propext
  constructor
  · intro ⟨hk, hx⟩
    have hd := congrFun (h n) k
    have : False := Eq.mp hd ⟨misc.subspt_domain_SUBSET g0 g hsub k hk, hx⟩
    exact this
  · intro hf
    exact False.elim hf

/- HOL4: !c a lopt n body. decide_inline c a lopt n = inlD_LetInline body /\ val_approx_sgc_free a ==> set_globals body = {||} -/
theorem decide_inline_inlD_LetInline_sgc_free {α : Type} :
    ∀ c a (lopt : Option α) n body, decide_inline c a lopt n = inlD_LetInline body ∧ val_approx_sgc_free a → set_globals body = EMPTY_BAG := by
  intro c a lopt n body ⟨h, ha⟩
  obtain ⟨m, s, rfl⟩ := decide_inline_LetInline_IMP_Clos c a lopt n body h
  exact ha

/- HOL4: !opn aargs g0 a g.
     known_op opn aargs g0 = (a, g) /\
     BAG_DISJOINT (BAG_OF_SET (domain g0)) (op_gbag opn) ==>
     BAG_OF_SET (domain g) ≤ BAG_OF_SET (domain g0) ⊎ op_gbag opn /\
     subspt g0 g -/
theorem known_op_subspt :
    ∀ opn aargs g0 a g,
       known_op opn aargs g0 = (a, g) ∧
       BAG_DISJOINT (BAG_OF_SET (sptree.domain g0)) (op_gbag opn) →
       SUB_BAG (BAG_OF_SET (sptree.domain g)) (BAG_UNION (BAG_OF_SET (sptree.domain g0)) (op_gbag opn)) ∧
       sptree.subspt g0 g := by
  intro opn aargs g0 a g ⟨he, hd⟩
  refine ⟨known_op_changed_globals_alt opn aargs g0 a g he, ?_⟩
  unfold known_op at he
  split at he
  · cases he; exact _root_.Aux.M10PartB.known_subspt_refl _
  · rename_i n av xs
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    have hn : n ∉ sptree.domain g0 := by
      intro hn
      apply (_root_.Aux.DISJOINT_iff _ _).mp hd n
      constructor
      · simp [BAG_IN, BAG_OF_SET, hn]
      · simp [op_gbag, BAG_IN, BAG_INSERT, EMPTY_BAG]
    apply _root_.Aux.M10PartB.spt_subspt_of_lookup
    intro k v hv
    rw [_root_.Aux.lookup_insert]
    by_cases hk : k = n
    · subst k
      exact False.elim (hn ((_root_.Aux.mem_domain g0 n).mpr ⟨v, hv⟩))
    · simpa only [if_neg hk] using hv
  · cases he; exact _root_.Aux.M10PartB.known_subspt_refl _
  · cases he; exact _root_.Aux.M10PartB.known_subspt_refl _
  · split at he <;> cases he <;> exact _root_.Aux.M10PartB.known_subspt_refl _
  · cases he; exact _root_.Aux.M10PartB.known_subspt_refl _
  · cases he; exact _root_.Aux.M10PartB.known_subspt_refl _
  · cases he; exact _root_.Aux.M10PartB.known_subspt_refl _

/- HOL4: !c xs aenv g0 eas g.
     known c xs aenv g0 = (eas, g) /\
     EVERY esgc_free xs /\ EVERY val_approx_sgc_free aenv /\ globals_approx_sgc_free g0 /\
     BAG_ALL_DISTINCT (BAG_OF_SET (domain g0) ⊎ elist_globals xs) ==>
     BAG_OF_SET (domain g) ≤ BAG_OF_SET (domain g0) ⊎ elist_globals xs /\
     subspt g0 g -/
theorem known_subspt :
    ∀ c xs aenv g0 eas g,
       known c xs aenv g0 = (eas, g) ∧
       EVERY esgc_free xs ∧ EVERY val_approx_sgc_free aenv ∧ globals_approx_sgc_free g0 ∧
       BAG_ALL_DISTINCT (BAG_UNION (BAG_OF_SET (sptree.domain g0)) (elist_globals xs)) →
       SUB_BAG (BAG_OF_SET (sptree.domain g)) (BAG_UNION (BAG_OF_SET (sptree.domain g0)) (elist_globals xs)) ∧
       sptree.subspt g0 g := by
  intro c xs aenv g0 eas g ⟨he, _, _, _, hd⟩
  refine ⟨known_changed_globals_alt c xs aenv g0 eas g he, ?_⟩
  apply _root_.Aux.M10PartB.spt_subspt_of_lookup
  intro k v hv
  have hk : k ∈ sptree.domain g0 := (_root_.Aux.mem_domain g0 k).mpr ⟨v, hv⟩
  have hnot : k ∉ SET_OF_BAG (elist_globals xs) := by
    intro hmem
    have hb := hd k
    have hi : 1 ≤ elist_globals xs k := hmem
    change (if k ∈ sptree.domain g0 then 1 else 0) + elist_globals xs k ≤ 1 at hb
    rw [if_pos hk] at hb
    omega
  have hl := _root_.Aux.M10PartB.known_lookup c xs aenv g0 k hnot
  simpa only [he] using hl.trans hv

/- HOL4: !xs env s0 res s. evaluate (xs, env, s0) = (res, s) /\
   ssgc_free s0 /\ EVERY esgc_free xs /\ EVERY vsgc_free env /\
   unique_set_globals xs s0.compile_oracle /\
   mglobals_disjoint s0.globals xs /\
   state_oracle_mglobals_disjoint s0 ==>
   state_oracle_mglobals_disjoint s -/
theorem state_oracle_mglobals_disjoint_evaluate_suff {κ φ : Type} :
    ∀ xs env (s0 : state κ φ) res s, evaluate (xs, env, s0) = (res, s) ∧
     ssgc_free s0 ∧ EVERY esgc_free xs ∧ EVERY vsgc_free env ∧
     unique_set_globals xs s0.compile_oracle ∧
     mglobals_disjoint s0.globals xs ∧
     state_oracle_mglobals_disjoint s0 →
     state_oracle_mglobals_disjoint s := by
  intro xs env s0 res s ⟨he, hs, hx, hv, hu, hd, ho⟩
  obtain ⟨_, _, n, hco, hm⟩ := evaluate_changed_globals xs env s0 res s ⟨he, hs, hx, hv⟩
  intro k
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  intro i ⟨hi, hf⟩
  have hf' : BAG_IN i (elist_globals (s0.compile_oracle (k+n)).2.1) := by
    simpa only [hco, shift_seq] using hf
  rcases hm.1 i hi with hold | hnew
  · exact (_root_.Aux.DISJOINT_iff _ _).mp (ho (k+n)) i ⟨hold, hf'⟩
  · have htail : BAG_IN i (elist_globals (FLAT (first_n_exps (shift_seq n s0.compile_oracle) (k+1)))) := by
      apply elist_globals_first_n_exps_lemma i k (shift_seq n s0.compile_oracle)
      · simpa only [shift_seq] using hf'
      · omega
    have hb := hu ((k+1)+n) i
    rw [first_n_exps_shift_seq, List.flatten_append, elist_globals_append,
      elist_globals_append] at hb
    rw [_root_.Aux.FLAT_eq] at htail
    change elist_globals xs i +
      (elist_globals ((first_n_exps s0.compile_oracle n).flatten) i +
        elist_globals ((first_n_exps (shift_seq n s0.compile_oracle) (k+1)).flatten) i) ≤ 1 at hb
    change 1 ≤ elist_globals ((first_n_exps (shift_seq n s0.compile_oracle) (k+1)).flatten) i at htail
    rcases hnew with hnew | hnew
    · change 1 ≤ elist_globals xs i at hnew
      omega
    · rw [_root_.Aux.FLAT_eq] at hnew
      change 1 ≤ elist_globals ((first_n_exps s0.compile_oracle n).flatten) i at hnew
      omega

/- HOL4: (state_rel c g s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧ OPTREL (ref_rel c g) r1 r2) ∧
  (state_rel c g s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧ OPTREL (ref_rel c g) r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} :
    ∀ c g (s1 : state (G × κ) φ) s2 n r1 r2,
    (state_rel c g s1 s2 ∧ FLOOKUP s1.refs n = r1 →
       ∃ r2, FLOOKUP s2.refs n = r2 ∧ OPTREL (ref_rel c g) r1 r2) ∧
    (state_rel c g s1 s2 ∧ FLOOKUP s2.refs n = r2 →
       ∃ r1, FLOOKUP s1.refs n = r1 ∧ OPTREL (ref_rel c g) r1 r2) := by
  intro c g s1 s2 n r1 r2
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, rfl, _root_.Aux.M10PartB.related_fmap_lookup _ _ _
      h.2.2.2.2.2.2.2.2.1 n⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, rfl, _root_.Aux.M10PartB.related_fmap_lookup _ _ _
      h.2.2.2.2.2.2.2.2.1 n⟩

/- HOL4: state_rel c g s1 s2 ∧
  LIST_REL (v_rel c g) vs ys ⇒
    (update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
       ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
               state_rel c g (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} :
    ∀ c g (s1 : state (G × κ) φ) s2 vs ys v ptr refs1,
    state_rel c g s1 s2 ∧
    LIST_REL (v_rel c g) vs ys →
      (update_thunk [RefPtr v ptr] s1.refs vs = some refs1 →
         ∃ refs2, update_thunk [RefPtr v ptr] s2.refs ys = some refs2 ∧
                 state_rel c g { s1 with refs := refs1 } { s2 with refs := refs2 }) := by
  intro c g s1 s2 vs ys b p rs ⟨hr, hl⟩ he
  exact _root_.Aux.M10PartB.related_update_thunk
    (_root_.Aux.M10PartB.known_simple_val_rel c g)
    (_root_.Aux.M10PartB.known_simple_state c g) s1 s2 vs ys b p rs hr hl he

end clos_knownProof

namespace Aux.M10PartB
open HOL closLang closSem closProps clos_known clos_knownProof backend_common backendProps
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
set_option maxHeartbeats 4000000

/-! ### Simulation of `known`: definitions -/

abbrev Sub (g g' : G) : Prop := sptree.subspt g g'

theorem Sub.look {g g' : G} (h : Sub g g') {i : Nat} {a : val_approx} (hi : sptree.lookup i g = some a) :
    sptree.lookup i g' = some a := _root_.Aux.subspt_lookup g g' i a h hi

theorem Sub.trans {g g' g'' : G} (h : Sub g g') (h' : Sub g' g'') : Sub g g'' := known_subspt_trans _ _ _ h h'

abbrev cf (c : config) (k : Nat) : config := { c with inline_factor := k }

def rbOf (c : config) : clos_known.Aux.Inline := fun b v s =>
  if h : c.inline_factor = 0 then (b, Other) else HD (known (dec_inline_factor c) [b] v s).1

theorem known_rb (c : config) (es : List exp) (vs : List val_approx) (g : G) :
    known c es vs g = clos_known.Aux.many c (rbOf c) es vs g := by
  unfold known; rfl

abbrev O (c : config) (k : Nat) (e : exp) (vs : List val_approx) (g : G) :=
  clos_known.Aux.one (cf c k) (rbOf (cf c k)) e vs g
abbrev M (c : config) (k : Nat) (es : List exp) (vs : List val_approx) (g : G) :=
  clos_known.Aux.many (cf c k) (rbOf (cf c k)) es vs g

theorem M_single (c : config) (k : Nat) (e : exp) (vs : List val_approx) (g : G) :
    M c k [e] vs g = ([(O c k e vs g).1], (O c k e vs g).2) := by
  simp only [M, O, clos_known.Aux.many]

theorem M_cons (c : config) (k : Nat) (e : exp) (es : List exp) (vs : List val_approx) (g : G) :
    M c k (e::es) vs g = ((O c k e vs g).1 :: (M c k es vs (O c k e vs g).2).1, (M c k es vs (O c k e vs g).2).2) := by
  simp only [M, O, clos_known.Aux.many]

theorem M_length (c : config) (k : Nat) (es : List exp) (vs : List val_approx) (g : G) :
    (M c k es vs g).1.length = es.length := ks_many_length _ _ _ _ _

theorem look1 (c : config) (k : Nat) (e : exp) (vs : List val_approx) (g : G) :
    ∀ i, i ∉ SET_OF_BAG (set_globals e) → sptree.lookup i (O c k e vs g).2 = sptree.lookup i g :=
  fun i h => known_one_lookup _ _ e vs g i h

theorem lookm (c : config) (k : Nat) (es : List exp) (vs : List val_approx) (g : G) :
    ∀ i, i ∉ SET_OF_BAG (elist_globals es) → sptree.lookup i (M c k es vs g).2 = sptree.lookup i g :=
  fun i h => known_many_lookup _ _ es vs g i h

theorem chain {g0 g1 g2 : G} (a b : bag Nat) {B : Nat → Nat} (hB : ∀ i, B i ≤ 1) (hab : ∀ i, a i + b i ≤ B i)
    (h : Sub g0 g2) (h1 : ∀ k, k ∉ SET_OF_BAG a → sptree.lookup k g1 = sptree.lookup k g0)
    (h2 : ∀ k, k ∉ SET_OF_BAG b → sptree.lookup k g2 = sptree.lookup k g1) : Sub g0 g1 ∧ Sub g1 g2 := by
  refine spt_subspt_disjoint g0 g1 g2 a b h ?_ h1 h2
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  rintro i ⟨h1, h2⟩
  change 1 ≤ a i at h1
  change 1 ≤ b i at h2
  have := hB i
  have := hab i
  omega

variable {κ φ : Type}

/-- What holds of every state of the source evaluation. -/
structure Good (c : config) (s : state (G × κ) φ) : Prop where
  orc : ∀ i a k, sptree.lookup i (next_g s) = some a → elist_globals (s.compile_oracle k).2.1 i = 0
  u1 : ∀ i k, elist_globals (s.compile_oracle k).2.1 i ≤ 1
  u2 : ∀ i j k, j ≠ k → 1 ≤ elist_globals (s.compile_oracle j).2.1 i → elist_globals (s.compile_oracle k).2.1 i = 0
  map : ∀ i k, gmapped s.globals i → elist_globals (s.compile_oracle k).2.1 i = 0
  sgc : ssgc_free s
  gs : ∀ n, globals_approx_sgc_free (s.compile_oracle n).1.1
  vn : ∀ n, every_Fn_vs_NONE (s.compile_oracle n).2.1
  iso : is_state_oracle (compile_inc c) s.compile_oracle
  sub : ∀ n, Sub (s.compile_oracle n).1.1 (s.compile_oracle (n+1)).1.1
  ap : approxOn val_approx_val s (next_g s)

theorem Good.clock {c : config} {s : state (G × κ) φ} (h : Good c s) (n : Nat) : Good c { s with clock := n } :=
  ⟨h.orc, h.u1, h.u2, h.map, h.sgc, h.gs, h.vn, h.iso, h.sub, h.ap⟩

theorem Good.grow_ev {c : config} {s s' : state (G × κ) φ} (h : Good c s) {xs : List exp} {env : List v}
    {r : result (List v) v} (he : evaluate (xs, env, s) = (r, s')) : Sub (next_g s) (next_g s') := by
  obtain ⟨n, hn⟩ := clos_knownProof.evaluate_IMP_shift_seq xs env s r s' he
  have := (oracle_gapprox_subspt_add s.compile_oracle).mp h.sub 0 n
  unfold next_g
  rw [hn]
  exact this

theorem Good.st0 {c : config} {s : state (G × κ) φ} (h : Good c s) {g : G} (hg : Sub g (next_g s))
    (hs : globals_approx_sgc_free g) : St val_approx_val val_approx_sgc_free s g (fun _ => 0) :=
  ⟨fun _ => by simp, fun _ _ h => by simp at h, fun k x a ⟨h1, h2⟩ => h.ap k x a ⟨h1, hg.look h2⟩,
    fun _ _ => rfl, fun i a k hi => h.orc i a k (hg.look hi), h.sgc, hs⟩

def SR (c : config) (s : state (G × κ) φ) (t : state κ φ) : Prop := Good c s ∧ state_rel c (next_g s) s t

theorem SR.clock {c : config} {s : state (G × κ) φ} {t : state κ φ} (h : SR c s t) (n : Nat) :
    SR c { s with clock := n } { t with clock := n } := by
  obtain ⟨h1, a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨h1.clock n, a1, a2, a3, a4, rfl, a6⟩

theorem SR.clk {c : config} {s : state (G × κ) φ} {t : state κ φ} (h : SR c s t) : t.clock = s.clock :=
  h.2.2.2.2.2.1.symm

theorem SR.mx {c : config} {s : state (G × κ) φ} {t : state κ φ} (h : SR c s t) : t.max_app = s.max_app :=
  h.2.2.2.2.2.2.2.1.symm

theorem SR.dec {c : config} {s : state (G × κ) φ} {t : state κ φ} (h : SR c s t) (n : Nat) :
    SR c (dec_clock n s) (dec_clock n t) := by
  have := h.clock (s.clock - n)
  unfold dec_clock
  rw [h.clk]
  exact this

def ok (c : config) (p : Out (G × κ) φ) (q : Out κ φ) : Prop :=
  okR True (v_rel c (next_g p.2)) (fun s t => Good c s ∧ state_rel c (next_g p.2) s t) p q

theorem ok_ty (c : config) (s : state (G × κ) φ) (q : Out κ φ) : ok c (failR s) q := Or.inl ⟨True.intro, rfl⟩

theorem ok_val {c : config} {s : state (G × κ) φ} {t : state κ φ} {vs ws : List v}
    (h : LIST_REL (v_rel c (next_g s)) vs ws) (hs : SR c s t) : ok c (Rval vs, s) (Rval ws, t) := Or.inr ⟨h, hs⟩

theorem ok_ab {c : config} {s : state (G × κ) φ} {t : state κ φ} (a : abort) (hs : SR c s t) :
    ok c (Rerr (Rabort a), s) (Rerr (Rabort a), t) := Or.inr ⟨rfl, hs⟩

theorem ok_bind {c : config} {p : Out (G × κ) φ} {q : Out κ φ} {f : List v → state (G × κ) φ → Out (G × κ) φ}
    {g : List v → state κ φ → Out κ φ} (h : ok c p q)
    (hk : ∀ vs ws s t, p = (Rval vs, s) → q = (Rval ws, t) → LIST_REL (v_rel c (next_g s)) vs ws → SR c s t →
      ok c (f vs s) (g ws t)) : ok c (bindR p f) (bindR q g) := by
  rcases p with ⟨vs | e, s⟩ <;> rcases q with ⟨ws | e', t⟩
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · exact hk vs ws s t rfl rfl h hs
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · exact False.elim h
  · rcases h with h | ⟨h, hs⟩
    · exact Or.inl h
    · exact False.elim h
  · exact h

theorem ok_bindE {c : config} {p : Out (G × κ) φ} {q : Out κ φ} {f : v → state (G × κ) φ → Out (G × κ) φ}
    {g : v → state κ φ → Out κ φ} (h : ok c p q)
    (hk : ∀ x y s t, p = (Rerr (Rraise x), s) → q = (Rerr (Rraise y), t) → v_rel c (next_g s) x y → SR c s t →
      ok c (f x s) (g y t)) : ok c (bindE p f) (bindE q g) := by
  rcases p with ⟨vs | (x | a), s⟩
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · rcases q with ⟨ws | (y | b), t⟩
      · exact Or.inr ⟨h, hs⟩
      · exact False.elim h
      · exact False.elim h
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · rcases q with ⟨ws | (y | b), t⟩
      · exact False.elim h
      · exact hk x y s t rfl rfl h hs
      · exact False.elim h
  · rcases h with h | ⟨h, hs⟩
    · exact Or.inl h
    · rcases q with ⟨ws | (y | b), t⟩
      · exact False.elim h
      · exact False.elim h
      · exact Or.inr ⟨h, hs⟩

theorem vs_mono {c : config} {g g' : G} (h : Sub g g') {xs ys : List v} (hl : LIST_REL (v_rel c g) xs ys) :
    LIST_REL (v_rel c g') xs ys := v_rel_LIST_REL_subspt c g xs ys hl g' h

/-- Related environments; `x1` is the part that the compiled code cannot use. -/
structure CEnv (c : config) (s : state (G × κ) φ) (aenv : List val_approx) (env1 x1 env2 : List v) : Prop where
  ap : LIST_REL val_approx_val aenv env1
  ag : EVERY val_approx_sgc_free aenv
  sg : EVERY vsgc_free (env1 ++ x1)
  vr : LIST_REL (v_rel c (next_g s)) env1 env2

theorem CEnv.mono {c : config} {s s' : state (G × κ) φ} {aenv : List val_approx} {env1 x1 env2 : List v}
    (h : CEnv c s aenv env1 x1 env2) (hs : Sub (next_g s) (next_g s')) : CEnv c s' aenv env1 x1 env2 :=
  ⟨h.ap, h.ag, h.sg, vs_mono hs h.vr⟩

theorem CEnv.push {c : config} {s : state (G × κ) φ} {aenv apx : List val_approx} {env1 x1 env2 ws ws2 : List v}
    (h : CEnv c s aenv env1 x1 env2) (h1 : LIST_REL val_approx_val apx ws) (h2 : EVERY val_approx_sgc_free apx)
    (h3 : EVERY vsgc_free ws) (h4 : LIST_REL (v_rel c (next_g s)) ws ws2) :
    CEnv c s (apx ++ aenv) (ws ++ env1) x1 (ws2 ++ env2) :=
  ⟨rel_append h1 h.ap, ks_append h2 h.ag, by rw [List.append_assoc]; exact ks_append h3 h.sg, rel_append h4 h.vr⟩

abbrev SK (s : state (G × κ) φ) (g : G) (B : Nat → Nat) : Prop := St val_approx_val val_approx_sgc_free s g B

theorem apm {c : config} (k : Nat) {es : List exp} {s s' : state (G × κ) φ} {aenv : List val_approx}
    {env1 x1 env2 : List v} {g : G} {r : result (List v) v} {B : Nat → Nat} (D : Nat → Nat)
    (hc : CEnv c s aenv env1 x1 env2) (hs : EVERY esgc_free es) (hst : SK s g B)
    (hb : ∀ i, elist_globals es i + D i ≤ B i) (hev : evaluate (es, env1 ++ x1, s) = (r, s')) :
    SK s' (M c k es aenv g).2 D ∧ rsgc_free r ∧
      (∀ ws, r = Rval ws → LIST_REL val_approx_val ((M c k es aenv g).1.map Prod.snd) ws) := by
  have h := known_ap (approx_facts (G × κ) φ) _ (cf c k) es aenv env1 x1 g s r s' B D rfl hc.ap hc.ag hc.sg hs
    hst hb hev
  rw [known_rb] at h
  exact h

theorem apg (c : config) (k : Nat) {es : List exp} {aenv : List val_approx} {g : G}
    (hc : EVERY val_approx_sgc_free aenv) (hs : EVERY esgc_free es) (hg : Gok val_approx_sgc_free g) :
    EVERY val_approx_sgc_free ((M c k es aenv g).1.map Prod.snd) ∧ Gok val_approx_sgc_free (M c k es aenv g).2 := by
  have h2 := known_free (all_ok _) _ (cf c k) es aenv g rfl hs hc hg
  rw [known_rb] at h2
  exact h2.2.2

theorem ap1 {c : config} (k : Nat) {e : exp} {s s' : state (G × κ) φ} {aenv : List val_approx}
    {env1 x1 env2 : List v} {g : G} {r : result (List v) v} {B : Nat → Nat} (D : Nat → Nat)
    (hc : CEnv c s aenv env1 x1 env2) (hs : esgc_free e) (hst : SK s g B)
    (hb : ∀ i, set_globals e i + D i ≤ B i) (hev : evaluate ([e], env1 ++ x1, s) = (r, s')) :
    SK s' (O c k e aenv g).2 D ∧ rsgc_free r ∧
      (∀ w, r = Rval [w] → val_approx_val (O c k e aenv g).1.2 w) := by
  have h := apm k D hc (es := [e]) ⟨hs, True.intro⟩ hst
    (fun i => by simpa only [elist_globals, BAG_UNION, EMPTY_BAG, Nat.add_zero] using hb i) hev
  rw [M_single] at h
  exact ⟨h.1, h.2.1, fun w hw => (h.2.2 _ hw).1⟩

theorem skip1 (c : config) (k : Nat) {e : exp} {s : state (G × κ) φ} {aenv : List val_approx} {g : G}
    {B : Nat → Nat} {D : Nat → Nat} (hc : EVERY val_approx_sgc_free aenv) (hs : esgc_free e) (hst : SK s g B)
    (hb : ∀ i, set_globals e i + D i ≤ B i) : SK s (O c k e aenv g).2 D := by
  have h := (apg c k (es := [e]) hc ⟨hs, True.intro⟩ hst.gsg).2
  rw [M_single] at h
  exact hst.skip _ hb h (look_cases (look1 c k e aenv g))

/-! ### The predicates of the induction -/

def PE (c : config) (xs : List exp) (env : List v) (s : state (G × κ) φ) : Prop :=
  ∀ k aenv g B env1 x1 env2 x2 (t : state κ φ), env = env1 ++ x1 → CEnv c s aenv env1 x1 env2 →
    EVERY esgc_free xs → SK s g B → (∀ i, elist_globals xs i ≤ B i) →
    Sub g (M c k xs aenv g).2 → Sub (M c k xs aenv g).2 (next_g s) → every_Fn_vs_NONE xs →
    fv_max env1.length xs → SR c s t →
    ok c (evaluate (xs, env, s)) (evaluate ((M c k xs aenv g).1.map Prod.fst, env2 ++ x2, t))

def PA (c : config) (l1 : Option Nat) (f1 : v) (args1 : List v) (s : state (G × κ) φ) : Prop :=
  ∀ l2 f2 args2 (t : state κ φ) (ao : Option (List v)), v_rel_app c (next_g s) f1 f2 ao → vsgc_free f1 →
    EVERY vsgc_free args1 → LIST_REL (v_rel c (next_g s)) args1 args2 → SR c s t →
    loptrel f2 args1.length l1 l2 →
    (∀ a, ao = some a → a = args1 ∧ args1 ≠ [] ∧
      ∃ e env, dest_closure s.max_app l1 f1 args1 = some (Full_app e env [])) →
    ok c (evaluate_app l1 f1 args1 s) (evaluate_app l2 f2 args2 t)

theorem PE.one {c : config} {x : exp} {env : List v} {s : state (G × κ) φ} (h : PE c [x] env s) {k : Nat}
    {aenv : List val_approx} {g : G} {B : Nat → Nat} {env1 x1 env2 x2 : List v} {t : state κ φ}
    (he : env = env1 ++ x1) (hc : CEnv c s aenv env1 x1 env2) (hs : esgc_free x) (hst : SK s g B)
    (hb : ∀ i, set_globals x i ≤ B i) (h1 : Sub g (O c k x aenv g).2) (h2 : Sub (O c k x aenv g).2 (next_g s))
    (hvn : every_Fn_vs_NONE [x]) (hfv : fv_max env1.length [x]) (hsr : SR c s t) :
    ok c (evaluate ([x], env, s)) (evaluate ([(O c k x aenv g).1.1], env2 ++ x2, t)) := by
  have hh := h k aenv g B env1 x1 env2 x2 t he hc ⟨hs, True.intro⟩ hst
    (fun i => by simpa only [elist_globals, BAG_UNION, EMPTY_BAG, Nat.add_zero] using hb i)
  rw [M_single] at hh
  exact hh h1 h2 hvn hfv hsr

theorem ev_cons_all {κ : Type} (x : exp) (xs : List exp) (env : List v) (s : state κ φ) :
    evaluate (x :: xs, env, s) = bindR (evaluate ([x], env, s)) fun v1 s1 =>
      bindR (evaluate (xs, env, s1)) fun vs s2 => (Rval (HD v1 :: vs), s2) := by
  cases xs with
  | cons y ys => exact ev_cons _ _ _ _ _
  | nil =>
    rcases h : evaluate ([x], env, s) with ⟨vs | e, s1⟩
    · obtain ⟨w, rfl⟩ := ev_single h
      simp only [bindR, ev_nil, HD]
    · rfl

theorem ev_append {κ : Type} (xs ys : List exp) (env : List v) (s : state κ φ) :
    evaluate (xs ++ ys, env, s) = bindR (evaluate (xs, env, s)) fun us s1 =>
      bindR (evaluate (ys, env, s1)) fun vs s2 => (Rval (us ++ vs), s2) := by
  rw [closProps.evaluate_append]
  rcases evaluate (xs, env, s) with ⟨us | e, s1⟩
  · simp only [bindR]
    rcases evaluate (ys, env, s1) with ⟨vs | e, s2⟩ <;> rfl
  · rfl

/-! ### Operators -/

theorem good_app {c : config} {s s' : state (G × κ) φ} {o : closLang.op} {vs : List v} {x : v} {g : G}
    {B : Nat → Nat} {apx : List val_approx} (hg : Good c s) (ha : do_app o (REVERSE vs) s = Rval (x, s'))
    (hv : EVERY vsgc_free vs) (hst : SK s g B) (hb : ∀ i, op_gbag o i ≤ B i)
    (hap : LIST_REL val_approx_val apx vs) (hsub : Sub (known_op o apx.reverse g).2 (next_g s)) :
    Good c s' ∧ next_g s' = next_g s := by
  obtain ⟨hco, _, hglob⟩ := app_globals ha
  have hn : next_g s' = next_g s := by unfold next_g; rw [hco]
  have hext := app_gext ha
  have hk := (known_op_correct_approx o apx.reverse g _ _ (REVERSE vs) s x s' ⟨rfl, ha, rel_reverse hap, hst.app⟩).1
  refine ⟨?_, hn⟩
  constructor
  · rw [hn, hco]; exact hg.orc
  · rw [hco]; exact hg.u1
  · rw [hco]; exact hg.u2
  · rw [hco]
    intro i k hi
    rcases hext.1 i hi with hi | hi
    · exact hg.map i k hi
    · change 1 ≤ op_gbag o i at hi
      exact hst.u2 i k (by have := hb i; omega)
  · exact (app_sgc_free ha ((every_reverse _ _).mpr hv) hg.sgc).2
  · rw [hco]; exact hg.gs
  · rw [hco]; exact hg.vn
  · rw [hco]; exact hg.iso
  · rw [hco]; exact hg.sub
  · rw [hn]
    rintro k y a ⟨h1, h2⟩
    rcases hglob with h | ⟨n, z, rfl, hvs, _, h⟩ | ⟨_, i, h⟩
    · rw [h] at h1; exact hg.ap k y a ⟨h1, h2⟩
    · have h1' := h1
      rw [h] at h1'
      rcases global_set h1' with ⟨rfl, rfl⟩ | ⟨_, h1'⟩
      · have hl : ∃ b, sptree.lookup k (known_op (GlobOp (SetGlobal k)) apx.reverse g).2 = some b := by
          have hlen := rel_length (rel_reverse hap)
          rw [show vs.reverse = [y] from hvs] at hlen
          cases har : apx.reverse with
          | nil => rw [har] at hlen; simp at hlen
          | cons b bs =>
            cases hq : sptree.lookup k g with
            | none => exact ⟨b, by simp [known_op, _root_.Aux.lookup_insert, hq]⟩
            | some d => exact ⟨clos_known.merge d b, by simp [known_op, _root_.Aux.lookup_insert, hq]⟩
        obtain ⟨b, hb⟩ := hl
        have := hsub.look hb
        rw [h2] at this
        cases this
        exact hk k y a ⟨h1, hb⟩
      · exact hg.ap k y a ⟨h1', h2⟩
    · rw [h] at h1; exact hg.ap k y a ⟨global_alloc h1, h2⟩

theorem app_sim {c : config} {s : state (G × κ) φ} {t : state κ φ} {o : closLang.op} {vs ws : List v} {g : G}
    {B : Nat → Nat} {apx : List val_approx} (hsr : SR c s t) (hl : LIST_REL (v_rel c (next_g s)) vs ws)
    (hv : EVERY vsgc_free vs) (hst : SK s g B) (hb : ∀ i, op_gbag o i ≤ B i)
    (hap : LIST_REL val_approx_val apx vs) (hsub : Sub (known_op o apx.reverse g).2 (next_g s)) :
    ok c (appStep o vs s) (appStep o ws t) := by
  have h := okR_appStep (E := True) (known_simple_val_rel c (next_g s)) (known_simple_state c (next_g s)) o hl hsr.2
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · cases hd : do_app o (REVERSE vs) s with
    | Rerr e =>
      have he : appStep o vs s = (Rerr e, s) := by unfold appStep; rw [hd]
      rw [he] at h1 h2 ⊢
      exact Or.inr ⟨h1, hsr.1, h2⟩
    | Rval p =>
      rcases p with ⟨x, s'⟩
      have he : appStep o vs s = (Rval [x], s') := by unfold appStep; rw [hd]
      obtain ⟨hg, hn⟩ := good_app hsr.1 hd hv hst hb hap hsub
      rw [he] at h1 h2 ⊢
      refine Or.inr ⟨?_, hg, ?_⟩
      · dsimp only; rw [hn]; exact h1
      · dsimp only; rw [hn]; exact h2

theorem install_args {κ : Type} {vs : List v} {s s' : state κ φ} {r : result (List exp) v}
    (h : do_install vs s = (r, s')) (hr : r ≠ Rerr (Rabort Rtype_error)) :
    ∃ v1 v2 bytes data, vs = [v1, v2] ∧ v_to_mlstring v1 = some bytes ∧ v_to_words v2 = some data ∧
      s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 = some (bytes, data, (s.compile_oracle 1).1) := by
  have bad (h : ((Rerr (Rabort Rtype_error), s) : result (List exp) v × state κ φ) = (r, s')) : False := by
    cases h; exact hr rfl
  unfold do_install at h
  split at h
  · split at h
    · rename_i bytes data h1 h2
      dsimp only at h
      split at h
      · split at h
        · rename_i b' d' c' hcomp
          by_cases hg : bytes = b' ∧ data = d' ∧ (shift_seq 1 s.compile_oracle 0).1 = c' ∧ (s.compile_oracle 0).2.1 ≠ []
          · refine ⟨_, _, bytes, data, rfl, h1, h2, ?_⟩
            rw [hcomp, hg.1, hg.2.1, ← hg.2.2.1]
            rfl
          · rw [if_neg hg] at h; exact False.elim (bad h)
        · exact False.elim (bad h)
      · exact False.elim (bad h)
    · exact False.elim (bad h)
  · exact False.elim (bad h)

theorem install_fwd {κ : Type} {v1 v2 : v} {bytes : mlstring.mlstring} {data : List word64} {s : state κ φ}
    (h1 : v_to_mlstring v1 = some bytes) (h2 : v_to_words v2 = some data)
    (h3 : s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 = some (bytes, data, (s.compile_oracle 1).1))
    (h4 : (s.compile_oracle 0).2.1 ≠ []) (h5 : (s.compile_oracle 0).2.2 = []) :
    do_install [v1, v2] s =
      (if s.clock = 0 then Rerr (Rabort Rtimeout_error) else Rval (s.compile_oracle 0).2.1,
        { s with
          code := s.code
          compile_oracle := shift_seq 1 s.compile_oracle
          ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle
          clock := s.clock - 1 }) := by
  have hd : DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst (s.compile_oracle 0).2.2)) ∧
      ALL_DISTINCT (MAP Prod.fst (s.compile_oracle 0).2.2) := by
    rw [h5]
    constructor
    · apply (_root_.Aux.DISJOINT_iff _ _).mpr
      rintro i ⟨_, hi⟩
      simp [LIST_TO_SET] at hi
    · simp [ALL_DISTINCT]
  unfold do_install
  simp only [h1, h2]
  rw [if_pos hd]
  simp only [h3]
  rw [if_pos ⟨trivial, trivial, rfl, h4⟩]
  have hc : FUPDATE_LIST s.code (s.compile_oracle 0).2.2 = s.code := by rw [h5]; rfl
  rw [hc]
  split <;> rfl

theorem state_cc_eq {σ τ ρ π α β γ δ : Type} (f : σ → α → τ × β) (cc : ρ → β → Option (γ × δ × π)) (sc : σ × ρ)
    (prog : α) : state_cc f cc sc prog = match cc sc.2 (f sc.1 prog).2 with
      | none => none
      | some (code, data, cfg1) => some (code, data, (f sc.1 prog).1, cfg1) := by
  unfold state_cc
  rcases f sc.1 prog with ⟨a, b⟩
  rfl

theorem install_rel {c : config} {s s2 : state (G × κ) φ} {t : state κ φ} {vs ws : List v}
    {r : result (List exp) v} (hsr : SR c s t) (hl : LIST_REL (v_rel c (next_g s)) vs ws)
    (h : do_install vs s = (r, s2)) :
    r = Rerr (Rabort Rtype_error) ∨
    ∃ t2, SR c s2 t2 ∧ Sub (next_g s) (next_g s2) ∧
      (known (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s)).2 = next_g s2 ∧
      SK s2 (next_g s) (elist_globals (s.compile_oracle 0).2.1) ∧
      ((r = Rerr (Rabort Rtimeout_error) ∧ do_install ws t = (Rerr (Rabort Rtimeout_error), t2)) ∨
       (r = Rval (s.compile_oracle 0).2.1 ∧
        do_install ws t =
          (Rval ((known (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s)).1.map Prod.fst), t2))) := by
  by_cases hr : r = Rerr (Rabort Rtype_error)
  · exact Or.inl hr
  right
  obtain ⟨v1, v2, bytes, data, rfl, h1, h2, h3⟩ := install_args h hr
  rcases install_inv h with ⟨h, _⟩ | ⟨hcase, hne, _, _, _, hs2⟩
  · exact False.elim (hr h)
  obtain ⟨hg, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsr
  cases ws with
  | nil => exact False.elim hl
  | cons w1 ws =>
  cases ws with
  | nil => exact False.elim hl.2
  | cons w2 ws =>
  cases ws with
  | cons _ _ => exact False.elim hl.2.2
  | nil =>
  have hw1 := (v_rel_IMP_v_to_mlstring c _ _ _ hl.1).trans h1
  have hw2 := (v_rel_IMP_v_to_words c _ _ _ hl.2.1).trans h2
  have hnext : (known (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s)).2 = (s.compile_oracle 1).1.1 :=
    (hg.iso 0).symm
  have hto : t.compile_oracle 0 = ((s.compile_oracle 0).1.2,
      (known (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s)).1.map Prod.fst, []) := by
    rw [a11, ← a1 0]; rfl
  have hto1 : (t.compile_oracle 1).1 = (s.compile_oracle 1).1.2 := by rw [a11]; rfl
  have hcomp : t.compile (t.compile_oracle 0).1 (t.compile_oracle 0).2 = some (bytes, data, (t.compile_oracle 1).1) := by
    rw [a10] at h3
    rw [hto1, hto]
    have hp : (compile_inc c (s.compile_oracle 0).1.1 (s.compile_oracle 0).2).2 =
      ((known (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s)).1.map Prod.fst, []) := by
      rw [← a1 0]; rfl
    have h3 : (match t.compile (s.compile_oracle 0).1.2 (compile_inc c (s.compile_oracle 0).1.1 (s.compile_oracle 0).2).2 with
        | none => none
        | some (code, data, cfg1) =>
          some (code, data, (compile_inc c (s.compile_oracle 0).1.1 (s.compile_oracle 0).2).1, cfg1)) =
        some (bytes, data, (s.compile_oracle 1).1) := by
      rw [← h3, state_cc_eq]
      cases t.compile (s.compile_oracle 0).1.2 (compile_inc c (s.compile_oracle 0).1.1 (s.compile_oracle 0).2).2 <;> rfl
    rw [hp] at h3
    split at h3
    · cases h3
    · rename_i he
      rw [he]
      simp only [Option.some.injEq, Prod.mk.injEq] at h3 ⊢
      refine ⟨h3.1, h3.2.1, ?_⟩
      rw [← h3.2.2]
  have hne' : (t.compile_oracle 0).2.1 ≠ [] := by
    rw [hto]
    intro hh
    have hlen := congrArg List.length hh
    simp only [List.length_map] at hlen
    have := known_LENGTH (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s)
    simp only [LENGTH] at this
    rw [this] at hlen
    exact hne (List.length_eq_zero_iff.mp hlen)
  have hf := install_fwd hw1 hw2 hcomp hne' (by rw [hto])
  have hn2 : next_g s2 = (s.compile_oracle 1).1.1 := by rw [hs2]; rfl
  have hsub : Sub (next_g s) (next_g s2) := by rw [hn2]; exact hg.sub 0
  have hcode : FUPDATE_LIST s.code (s.compile_oracle 0).2.2 = s.code := by rw [a1 0]; rfl
  have hgok : Gok val_approx_sgc_free (next_g s) := hg.gs 0
  have hgood : Good c s2 := by
    rw [hs2]
    constructor
    · intro i a k hi
      change sptree.lookup i (s.compile_oracle 1).1.1 = some a at hi
      change elist_globals (s.compile_oracle (k+1)).2.1 i = 0
      rw [← hnext, known_rb] at hi
      rcases look_cases (known_many_lookup (reset_inline_factor c) (rbOf (reset_inline_factor c)) _ [] (next_g s)) i a hi with hi | hi
      · exact hg.orc i a (k+1) hi
      · exact hg.u2 i 0 (k+1) (by omega) hi
    · exact fun i k => hg.u1 i (k+1)
    · exact fun i j k hjk => hg.u2 i (j+1) (k+1) (by omega)
    · exact fun i k => hg.map i (k+1)
    · exact ssgc_free_do_install s hg.sgc
    · exact fun n => hg.gs (n+1)
    · exact fun n => hg.vn (n+1)
    · exact fun n => hg.iso (n+1)
    · exact fun n => hg.sub (n+1)
    · rintro k x a ⟨h1, h2⟩
      change sptree.lookup k (s.compile_oracle 1).1.1 = some a at h2
      rw [← hnext, known_rb] at h2
      rcases look_cases (known_many_lookup (reset_inline_factor c) (rbOf (reset_inline_factor c)) _ [] (next_g s)) k a h2 with h2 | h2
      · exact hg.ap k x a ⟨h1, h2⟩
      · have := hg.map k 0 ⟨x, h1⟩
        omega
  refine ⟨{ t with
          code := t.code
          compile_oracle := shift_seq 1 t.compile_oracle
          ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle
          clock := t.clock - 1 }, ⟨hgood, ?_⟩, hsub, hnext.trans hn2.symm, ?_, ?_⟩
  · apply state_rel_subspt c (next_g s)
    refine ⟨?_, hsub⟩
    rw [hs2]
    refine ⟨fun n => a1 (n+1), fun n => a2 (n+1), hcode.trans a3, a4, ?_, a6, a7, a8, a9, a10, ?_, ?_⟩
    · change s.clock - 1 = t.clock - 1; rw [a5]
    · change shift_seq 1 t.compile_oracle = _; rw [a11]; rfl
    · change shift_seq 1 t.ptr_eq_oracle = shift_seq 1 s.ptr_eq_oracle; rw [a12]
  · constructor
    · exact fun i => hg.u1 i 0
    · intro i k hi
      rw [hs2]
      exact hg.u2 i 0 (k+1) (by omega) hi
    · rw [hs2]; exact hg.ap
    · intro i hi
      rw [hs2] at hi
      exact hg.map i 0 hi
    · intro i a k hi
      rw [hs2]
      exact hg.orc i a (k+1) hi
    · exact hgood.sgc
    · exact hgok
  · rw [hf]
    rcases hcase with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
    · left; rw [if_pos (a5 ▸ hz)]; exact ⟨rfl, rfl⟩
    · right; rw [if_neg (a5 ▸ hz)]; rw [hto]; exact ⟨rfl, rfl⟩

theorem last_rel {α : Type} [Nonempty α] {R : α → α → Prop} {xs ys : List α} (h : LIST_REL R xs ys) (hn : xs ≠ []) :
    R (LAST xs) (LAST ys) := by
  induction xs generalizing ys with
  | nil => exact False.elim (hn rfl)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      cases xs with
      | nil => cases ys with
        | nil => simpa [LAST] using h.1
        | cons _ _ => exact False.elim h.2
      | cons x' xs => cases ys with
        | nil => exact False.elim h.2
        | cons y' ys =>
          have := ih h.2 (by simp)
          simpa [LAST] using this

theorem install_sim {c : config} {s : state (G × κ) φ} {t : state κ φ} {vs ws : List v} (hsr : SR c s t)
    (hl : LIST_REL (v_rel c (next_g s)) vs ws)
    (ih : ∀ es s2, do_install (REVERSE vs) s = (Rval es, s2) → PE c es [] s2) :
    ok c (installStep vs s) (installStep ws t) := by
  unfold installStep
  rcases h : do_install (REVERSE vs) s with ⟨r, s2⟩
  rcases install_rel hsr (related_reverse hl) h with rfl | ⟨t2, hsr2, hsub, hnext, hst, ⟨rfl, ht⟩ | ⟨rfl, ht⟩⟩
  · exact Or.inl ⟨True.intro, rfl⟩
  · rw [ht]; exact ok_ab _ hsr2
  · rw [ht]
    dsimp only
    have hg := hsr.1
    have hne := install_ne h
    have hh := ih _ _ h c.initial_inline_factor [] (next_g s) _ [] [] [] [] t2 rfl
      ⟨True.intro, True.intro, True.intro, True.intro⟩ (hg.sgc.2.2.2.2 0 _ _ rfl).1 hst (fun i => Nat.le_refl _)
    have hM : M c c.initial_inline_factor (s.compile_oracle 0).2.1 [] (next_g s) =
        known (reset_inline_factor c) (s.compile_oracle 0).2.1 [] (next_g s) := (known_rb _ _ _ _).symm
    rw [hM, hnext] at hh
    apply ok_bind (hh hsub (known_subspt_refl _) (hg.vn 0) (hsr.2.2.1 0) hsr2)
    intro us us2 s3 t3 h3 _ hl3 hsr3
    refine ok_val ⟨last_rel hl3 ?_, True.intro⟩ hsr3
    rintro rfl
    exact hne (List.length_eq_zero_iff.mp (evaluate_IMP_LENGTH h3))

theorem appUnit_eval {κ : Type} (c : config) (k : Nat) (vs : List val_approx) (g : G) (y : v) (t : state κ φ) :
    evaluate ([(O c k (AppUnit (closLang.Var .None 0)) [Other] g).1.1], [y], t) =
      evaluate ([AppUnit (closLang.Var .None 0)], [y], t) := by
  have h1 : (O c k (AppUnit (closLang.Var .None 0)) [Other] g).1.1 =
      closLang.App .None none (closLang.Var .None 0) [clos_op.SmartOp .None (BlockOp (block_op.Cons 0)) []] := by
    simp [O, AppUnit, clos_known.Aux.one, clos_known.Aux.many, misc.any_el, decide_inline, isGlobal]
  have h2 : evaluate ([closLang.Op .None (BlockOp (block_op.Cons 0)) []], [y], t) = (Rval [Block 0 []], t) := by
    rw [ev_op, ev_nil]
    simp [bindR, opStep, appStep, do_app, REVERSE]
  have h3 := clos_opProof.SmartOp_thm t t .None (BlockOp (block_op.Cons 0)) [] [y] _ ⟨h2, by simp⟩
  rw [h1]
  unfold AppUnit
  rw [ev_app, ev_app]
  simp only [h2, h3]
  rfl

theorem force_sim {c : config} {s : state (G × κ) φ} {t : state κ φ} {vs ws : List v} (hsr : SR c s t)
    (hl : LIST_REL (v_rel c (next_g s)) vs ws)
    (ih : ∀ w, dest_thunk vs s.refs = IsThunk ast.NotEvaluated w → PE c [AppUnit (closLang.Var .None 0)] [w] s) :
    ok c (forceStep vs s) (forceStep ws t) := by
  have hv := known_simple_val_rel c (next_g s)
  have hs := known_simple_state (κ := κ) (φ := φ) c (next_g s)
  by_cases hd : ∃ w, dest_thunk vs s.refs = IsThunk ast.NotEvaluated w
  · obtain ⟨w, hd⟩ := hd
    obtain ⟨b, p, rfl, hf⟩ := thunk_shape hd
    cases ws with
    | nil => exact False.elim hl
    | cons y ys =>
    cases ys with
    | cons _ _ => exact False.elim hl.2
    | nil =>
    have hy : y = RefPtr b p := ((v_rel_def.2.2.2.1 _ _ _ _ _).mp hl.1)
    subst hy
    obtain ⟨z, h2, hw⟩ := (_root_.Aux.M9PartB.flipState hs).2.2.2.1 ast.NotEvaluated w s t p ⟨hf, hsr.2⟩
    have hb : ¬ b := by
      intro hb
      simp only [dest_thunk, hf, if_pos hb] at hd
      cases hd
    have hd2 : dest_thunk [RefPtr b p] t.refs = IsThunk ast.NotEvaluated z := by
      simp only [dest_thunk, h2, if_neg hb]
    have hsg : vsgc_free w := hsr.1.sgc.2.2.1 p _ w hf
    have hz : set_globals (AppUnit (closLang.Var .None 0)) = EMPTY_BAG := by
      funext i
      simp [AppUnit, set_globals, elist_globals, BAG_UNION, EMPTY_BAG, op_gbag]
    have hst := hsr.1.st0 (known_subspt_refl _) (hsr.1.gs 0)
    have hu : (O c 0 (AppUnit (closLang.Var .None 0)) [Other] (next_g s)).2 = next_g s :=
      known_one_unchanged _ _ _ _ _ hz
    have hh := (ih w hd).one (k := 0) (aenv := [Other]) (g := next_g s) (env1 := [w]) (x1 := []) (env2 := [z])
      (x2 := []) (t := t) rfl
      ⟨⟨.other _, True.intro⟩, ⟨(all_ok _).other, True.intro⟩, ⟨hsg, True.intro⟩, ⟨hw, True.intro⟩⟩
      (set_globals_empty_esgc_free hz) hst (fun i => by rw [hz]; exact Nat.le_refl _)
      (by rw [hu]; exact known_subspt_refl _) (by rw [hu]; exact known_subspt_refl _)
      (by simp [AppUnit, every_Fn_vs_NONE]) (by
        intro i hi
        simp [AppUnit, fv] at hi
        simp [hi]) hsr
    rw [List.append_nil, appUnit_eval c 0 [Other]] at hh
    unfold forceStep
    rw [hd, hd2]
    apply ok_bind hh
    intro us us2 s2 t2 h1 _ hl2 hsr2
    have hv2 := known_simple_val_rel c (next_g s2)
    have hs2 := known_simple_state (κ := κ) (φ := φ) c (next_g s2)
    have hrs : EVERY vsgc_free us := (evaluate_changed_globals _ [w] s _ s2
      ⟨h1, hsr.1.sgc, ⟨set_globals_empty_esgc_free hz, True.intro⟩, ⟨hsg, True.intro⟩⟩).2.1
    cases hu1 : update_thunk [RefPtr b p] s2.refs us with
    | none => exact ok_ty _ _ _
    | some rs =>
      obtain ⟨rt, he, hr3⟩ := related_update_thunk hv2 hs2 s2 t2 us us2 b p rs hsr2.2 hl2 hu1
      simp only [he]
      have hg2 := hsr2.1
      exact ok_val hl2 ⟨⟨hg2.orc, hg2.u1, hg2.u2, hg2.map, update_thunk_ssgc_free s2 us b p rs ⟨hg2.sgc, hrs, hu1⟩,
        hg2.gs, hg2.vn, hg2.iso, hg2.sub, hg2.ap⟩, hr3⟩
  · have h := okR_force (E := True) hv hs hl hsr.2 (fun x y hx => False.elim (hd ⟨x, hx⟩))
    have hst : (forceStep vs s).2 = s := by
      unfold forceStep
      cases ht : dest_thunk vs s.refs with
      | BadRef => rfl
      | NotThunk => rfl
      | IsThunk m w => cases m with
        | Evaluated => rfl
        | NotEvaluated => exact False.elim (hd ⟨w, ht⟩)
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      simp only [hst] at h2 ⊢
      exact ⟨h1, hsr.1, h2⟩

/-! ### Global constants -/

/-- The expression that `known` makes from an operator. -/
def opE (t : tra) (o : closLang.op) (xs : List exp) (a : val_approx) : exp :=
  match if isGlobal o then gO_destApx a else gO_None with
  | gO_None => clos_op.SmartOp t o xs
  | gO_Int i => closLang.Op t (IntOp (Const i)) xs
  | gO_NullTuple tag => closLang.Op t (BlockOp (closLang.Cons tag)) xs

theorem glob_shape {o : closLang.op} {args : List val_approx} {g : G}
    (h : (if isGlobal o then gO_destApx (known_op o args g).1 else gO_None) ≠ gO_None) :
    args = [] ∧ ∃ n, o = GlobOp (Global n) := by
  by_cases hg : isGlobal o
  · rw [if_pos hg] at h
    cases o <;> simp [isGlobal] at hg
    rename_i o
    cases o <;> simp at hg
    rename_i n
    refine ⟨?_, n, rfl⟩
    cases args with
    | nil => rfl
    | cons a as => exact False.elim (h (by simp [known_op, gO_destApx]))
  · rw [if_neg hg] at h; exact False.elim (h rfl)

theorem global_app {κ : Type} (n : Nat) (s : state κ φ) :
    (∃ x, do_app (GlobOp (Global n)) [] s = Rval (x, s)) ∨
      do_app (GlobOp (Global n)) [] s = Rerr (Rabort Rtype_error) := by
  unfold do_app
  dsimp only
  split
  all_goals
    repeat' first
      | exact Or.inl ⟨_, rfl⟩
      | exact Or.inr rfl
      | split

theorem op_finish {c : config} {s : state (G × κ) φ} {t : state κ φ} {tr : tra} {o : closLang.op}
    {xs xs' : List exp} {env env' : List v} {g g1 : G} {B : Nat → Nat} {apx : List val_approx} (hsr : SR c s t)
    (hl : xs'.length = xs.length) (hla : apx.length = xs.length) (hst : SK s g B) (hg1 : xs = [] → g1 = g)
    (h : ok c (evaluate ([closLang.Op tr o xs], env, s)) (evaluate ([closLang.Op tr o xs'], env', t))) :
    ok c (evaluate ([closLang.Op tr o xs], env, s))
      (evaluate ([opE tr o xs' (known_op o apx.reverse g1).1], env', t)) := by
  by_cases hq : (if isGlobal o then gO_destApx (known_op o apx.reverse g1).1 else gO_None) = gO_None
  · have he : opE tr o xs' (known_op o apx.reverse g1).1 = clos_op.SmartOp tr o xs' := by
      unfold opE; rw [hq]
    rw [he]
    by_cases hp : (evaluate ([closLang.Op tr o xs], env, s)).1 = Rerr (Rabort Rtype_error)
    · exact Or.inl ⟨True.intro, hp⟩
    · have hh := okR_result h hp
      rcases hx : evaluate ([closLang.Op tr o xs'], env', t) with ⟨r, t2⟩
      rw [hx] at hh h
      have hr : r ≠ Rerr (Rabort Rtype_error) := by
        rintro rfl
        rcases hy : (evaluate ([closLang.Op tr o xs], env, s)).1 with vs | (x | a)
        · rw [hy] at hh; exact hh.1
        · rw [hy] at hh; exact hh.1
        · rw [hy] at hh hp
          have : a = Rtype_error := by
            have h1 := hh.1
            first | exact h1 | exact h1.symm
          exact hp (by rw [this])
      rw [clos_opProof.SmartOp_thm t t2 tr o xs' env' r ⟨hx, hr⟩]
      exact h
  · obtain ⟨ha, n, rfl⟩ := glob_shape hq
    have hxs : xs = [] := by
      rw [List.reverse_eq_nil_iff] at ha
      rw [ha] at hla
      exact List.length_eq_zero_iff.mp hla.symm
    subst hxs
    have hxs' : xs' = [] := List.length_eq_zero_iff.mp hl
    subst hxs'
    rw [ha, hg1 rfl] at hq ⊢
    rw [ev_op, ev_nil]
    simp only [bindR, opStep, if_neg (show ¬ GlobOp (Global n) = Install by simp),
      if_neg (show ¬ GlobOp (Global n) = ThunkOp ast.ForceThunk by simp), appStep,
      show REVERSE ([] : List v) = [] from rfl]
    rcases global_app n s with ⟨x, hx⟩ | hx
    · rw [hx]
      dsimp only
      have hR : val_approx_val (known_op (GlobOp (Global n)) [] g).1 x :=
        (known_op_correct_approx (GlobOp (Global n)) [] g _ _ [] s x s ⟨rfl, hx, True.intro, hst.app⟩).2
      have hglob : isGlobal (GlobOp (Global n)) := by simp [isGlobal]
      unfold opE
      rw [if_pos hglob] at hq ⊢
      revert hR hq
      generalize (known_op (GlobOp (Global n)) [] g).1 = a
      intro hq hR
      cases a with
      | Int i =>
        cases hR
        simp only [gO_destApx]
        have ht : evaluate ([closLang.Op tr (IntOp (Const i)) []], env', t) = (Rval [Number i], t) := by
          rw [ev_op, ev_nil]
          simp [bindR, opStep, appStep, do_app, do_int_app, REVERSE]
        rw [ht]
        exact ok_val (c := c) (s := s) (vs := [_]) (ws := [_]) ⟨.num i, True.intro⟩ hsr
      | Tuple tag ys =>
        cases ys with
        | nil =>
          cases hR
          rename_i hys
          cases hys
          simp only [gO_destApx]
          have ht : evaluate ([closLang.Op tr (BlockOp (closLang.Cons tag)) []], env', t) = (Rval [Block tag []], t) := by
            rw [ev_op, ev_nil]
            simp [bindR, opStep, appStep, do_app, REVERSE]
          rw [ht]
          exact ok_val (c := c) (s := s) (vs := [_]) (ws := [_]) ⟨.block tag .nil, True.intro⟩ hsr
        | cons _ _ => exact False.elim (hq rfl)
      | _ => exact False.elim (hq rfl)
    · rw [hx]; exact Or.inl ⟨True.intro, rfl⟩

/-! ### Closures -/

theorem rel_take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : LIST_REL R xs ys) (n : Nat) :
    LIST_REL R (xs.take n) (ys.take n) := by
  induction xs generalizing ys n with
  | nil => cases ys with
    | nil => simp [LIST_REL]
    | cons _ _ => exact False.elim h
  | cons x xs ih => cases ys with
    | nil => exact False.elim h
    | cons y ys => cases n with
      | zero => simp [LIST_REL]
      | succ n => exact ⟨h.1, ih h.2 n⟩

theorem rel_drop {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : LIST_REL R xs ys) (n : Nat) :
    LIST_REL R (xs.drop n) (ys.drop n) := by
  induction xs generalizing ys n with
  | nil => cases ys with
    | nil => simp [LIST_REL]
    | cons _ _ => exact False.elim h
  | cons x xs ih => cases ys with
    | nil => exact False.elim h
    | cons y ys => cases n with
      | zero => exact h
      | succ n => exact ih h.2 n

theorem rel_other' {R : val_approx → v → Prop} (h : ∀ v, R Other v) {n : Nat} {ys : List v} (hn : ys.length = n) :
    LIST_REL R (List.replicate n Other) ys := by
  subst hn; exact rel_other h ys

theorem rec_apx (p : Option Nat) (env : List v) (fs : List (Nat × exp)) :
    LIST_REL val_approx_val ((p.map fun l => clos_gen_noinline l 0 fs).getD (List.replicate fs.length Other))
      (GENLIST (Recclosure p [] env fs) (LENGTH fs)) := by
  rw [_root_.Aux.GENLIST_eq]
  cases p with
  | none => exact rel_other' .other (by simp)
  | some p =>
    have := rel_noinline (R := val_approx_val) p (Recclosure (some p) [] env fs) fs 0
      (fun i hi => by simpa only [Nat.zero_add] using val_approx_val.recursive p env fs i hi)
    simpa only [Nat.zero_add] using this

theorem closure_step {κ : Type} (p : Option Nat) (env ws : List v) (n : Nat) (b : exp) (s : state κ φ)
    (hn : ws.length = n) (h0 : 0 < n) :
    evaluate_app none (Closure p [] env n b) ws s =
      if n ≤ s.max_app then
        (if s.clock < n then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
         else evaluate ([b], ws ++ env, dec_clock n s))
      else failR s := by
  cases ws with
  | nil => simp at hn; omega
  | cons a as =>
    rw [ev_app_cons, full_closure _ _ _ _ _ _ hn h0]
    by_cases hm : n ≤ s.max_app
    · rw [if_pos hm, if_pos hm]
      simp only [LENGTH, List.length_nil, Nat.sub_zero, hn]
      split
      · rfl
      · rcases h : evaluate ([b], (a::as) ++ env, dec_clock n s) with ⟨vs | e, s1⟩
        · obtain ⟨w, rfl⟩ := ev_single h
          simp only [bindR, HD, ev_app_nil]
        · rfl
    · rw [if_neg hm, if_neg hm]

/-- What related closures do when they are applied. -/
theorem dest_rel {c : config} {g : G} {mx : Nat} {f1 f2 : v} {args1 args2 : List v} {l1 l2 : Option Nat}
    {ao : Option (List v)} (hv : v_rel_app c g f1 f2 ao) (hl : LIST_REL (v_rel c g) args1 args2)
    (hlop : loptrel f2 args1.length l1 l2)
    (hao : ∀ a, ao = some a → a = args1 ∧ ∃ e env, dest_closure mx l1 f1 args1 = some (Full_app e env [])) :
    match dest_closure mx l1 f1 args1 with
    | none => True
    | some (Partial_app w) => ∃ w2, dest_closure mx l2 f2 args2 = some (Partial_app w2) ∧ v_rel c g w w2
    | some (Full_app e env rest) => ∃ e2 env1 x1 env2 x2 rest2 aenv,
        dest_closure mx l2 f2 args2 = some (Full_app e2 (env2 ++ x2) rest2) ∧ env = env1 ++ x1 ∧
        LIST_REL (v_rel c g) env1 env2 ∧ LIST_REL val_approx_val aenv env1 ∧ exp_rel c aenv g e e2 ∧
        every_Fn_vs_NONE [e] ∧ fv_max env1.length [e] ∧ LIST_REL (v_rel c g) rest rest2 ∧ (l2 = l1 ∨ rest = []) := by
  have hla := rel_length hl
  cases f1
  case Closure p xs env n b =>
    have hv0 := hv
    obtain ⟨hvn, a, es, e, ys, fs, f, d, aa, rfl, hfv, hxs, hes, ha, haa, hexp, rfl⟩ := hv
    have hlx := rel_length hxs
    have hlop' : l2 = l1 ∨ (l1 = none ∧ l2 = p ∧ p ≠ none ∧ n = args1.length ∧ xs = []) := by
      rcases hlop with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right
        cases p with
        | none => cases l2 <;> exact False.elim h2
        | some p => cases l2 with
          | none => exact False.elim h2
          | some q =>
            obtain ⟨rfl, rfl, rfl⟩ := h2
            exact ⟨h1, rfl, by simp, rfl, List.length_eq_zero_iff.mp hlx⟩
    simp only [dest_closure, LENGTH]
    by_cases hc : check_loc mx l1 p n args1.length xs.length ∧ xs.length < n
    · have hc2 : check_loc mx l2 p n args2.length ys.length ∧ ys.length < n := by
        rw [← hla, ← hlx]
        rcases hlop' with rfl | ⟨rfl, rfl, hp, hn, rfl⟩
        · exact hc
        · cases l2 with
          | none => exact False.elim (hp rfl)
          | some p => exact ⟨⟨hn, rfl, rfl⟩, hc.2⟩
      rw [if_pos hc, if_pos hc2, ← hla, ← hlx]
      by_cases hf : ¬ (args1.length + xs.length < n)
      · rw [if_pos hf, if_pos hf]
        dsimp only
        have hfl : ((REVERSE (TAKE (n - xs.length) (REVERSE args1))) ++ xs).length = n := by
          simp only [REVERSE, TAKE, List.length_append, List.length_reverse, List.length_take]
          omega
        refine ⟨d, (REVERSE (TAKE (n - xs.length) (REVERSE args1)) ++ xs) ++ es, e,
          (REVERSE (TAKE (n - xs.length) (REVERSE args2)) ++ ys) ++ fs, f,
          REVERSE (DROP (n - xs.length) (REVERSE args2)), aa ++ a,
          by simp only [List.append_assoc], by simp only [List.append_assoc], ?_, ?_, hexp, hvn, ?_, ?_, ?_⟩
        · exact rel_append (rel_append (rel_reverse (rel_take (rel_reverse hl) _)) hxs) hes
        · refine rel_append ?_ ha
          cases ao with
          | none =>
            dsimp only at haa
            subst haa
            exact rel_other' .other hfl
          | some vs =>
            obtain ⟨haa, rfl⟩ := haa
            obtain ⟨rfl, e', env', he'⟩ := hao vs rfl
            simp only [dest_closure, LENGTH] at he'
            rw [if_pos hc, if_pos hf] at he'
            simp only [Option.some.injEq, app_kind.Full_app.injEq] at he'
            have hdr := congrArg List.length he'.2.2
            simp only [REVERSE, DROP, List.length_reverse, List.length_drop, List.length_nil] at hdr
            have ht : REVERSE (TAKE (n - ([] : List v).length) (REVERSE vs)) = vs := by
              simp only [REVERSE, TAKE, List.length_nil]
              rw [List.take_of_length_le (by simp; omega), List.reverse_reverse]
            rw [ht, List.append_nil]
            exact haa
        · rw [List.length_append, hfl]; exact hfv
        · exact rel_reverse (rel_drop (rel_reverse hl) _)
        · rcases hlop' with h | ⟨_, _, _, hn, rfl⟩
          · exact Or.inl h
          · right
            simp only [REVERSE, DROP, List.length_nil]
            rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
      · rw [if_neg hf, if_neg hf]
        dsimp only
        refine ⟨_, rfl, ?_⟩
        cases ao with
        | some vs =>
          obtain ⟨_, e', env', he'⟩ := hao vs rfl
          simp only [dest_closure, LENGTH] at he'
          rw [if_pos hc, if_neg hf] at he'
          simp at he'
        | none =>
          dsimp only at haa
          subst haa
          exact .closure p n e f hvn hfv ((known_vs_iff _ _ _ _).mpr (rel_append hl hxs))
            ((known_vs_iff _ _ _ _).mpr hes) ha hexp
    · rw [if_neg hc]; trivial
  case Recclosure p xs env ms i =>
    have hv : v_rel c g (Recclosure p xs env ms i) f2 := hv
    cases hv with
    | @recclosure a xs ys es fs ms ns p i u w hvn hfv hxs' hes' ha hf =>
    have hxs := (known_vs_iff _ _ _ _).mp hxs'
    have hes := (known_vs_iff _ _ _ _).mp hes'
    have hlx := rel_length hxs
    have hlf := rel_length hf
    simp only [dest_closure, LENGTH]
    by_cases hi : ms.length ≤ i
    · rw [if_pos (Or.inl hi)]; trivial
    have hi' : i < ms.length := by omega
    obtain ⟨hf1, hf2⟩ := (related_list_index _ _ _ hf).2 i hi'
    have hmem : EL i ms ∈ ms := by rw [_root_.Aux.EL_eq _ _ hi']; exact List.getElem_mem hi'
    have hvni := (_root_.Aux.EVERY_iff _ _).mp hvn _ hmem
    have hfvi := (_root_.Aux.EVERY_iff _ _).mp hfv _ hmem
    have hlop' : l2 = l1 ∨ (l1 = none ∧ l2 = OPTION_MAP (fun n => 2 * i + n) p ∧ p ≠ none ∧
        (EL i ms).1 = args1.length ∧ xs = []) := by
      rcases hlop with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right
        cases p with
        | none => cases l2 <;> exact False.elim h2
        | some p => cases l2 with
          | none => exact False.elim h2
          | some q =>
            obtain ⟨_, rfl, h3, rfl⟩ := h2
            exact ⟨h1, by simp [OPTION_MAP, Nat.add_comm], by simp, hf1.trans h3.symm,
              List.length_eq_zero_iff.mp hlx⟩
    rw [← hlf, ← hla, ← hlx, ← hf1]
    by_cases hc : ms.length ≤ i ∨
        ¬ check_loc mx l1 (OPTION_MAP (fun n => 2 * i + n) p) (EL i ms).1 args1.length xs.length ∨
        ¬ (xs.length < (EL i ms).1)
    · rw [if_pos hc]; trivial
    · have hc' : check_loc mx l1 (OPTION_MAP (fun n => 2 * i + n) p) (EL i ms).1 args1.length xs.length ∧
          xs.length < (EL i ms).1 :=
        ⟨Classical.byContradiction fun h => hc (Or.inr (Or.inl h)),
          Classical.byContradiction fun h => hc (Or.inr (Or.inr h))⟩
      have hc2 : ¬ (ms.length ≤ i ∨
          ¬ check_loc mx l2 (OPTION_MAP (fun n => 2 * i + n) p) (EL i ms).1 args1.length xs.length ∨
          ¬ (xs.length < (EL i ms).1)) := by
        rintro (h | h | h)
        · exact hi h
        · apply h
          rcases hlop' with rfl | ⟨rfl, h2, hp, hn, rfl⟩
          · exact hc'.1
          · cases p with
            | none => exact False.elim (hp rfl)
            | some p => rw [h2]; exact ⟨hn, rfl, rfl⟩
        · exact h hc'.2
      rw [if_neg hc, if_neg hc2]
      by_cases hful : ¬ (args1.length + xs.length < (EL i ms).1)
      · rw [if_pos hful, if_pos hful]
        dsimp only
        have hfl : ((REVERSE (TAKE ((EL i ms).1 - xs.length) (REVERSE args1))) ++ xs).length = (EL i ms).1 := by
          simp only [REVERSE, TAKE, List.length_append, List.length_reverse, List.length_take]
          omega
        refine ⟨(EL i ns).2, ((REVERSE (TAKE ((EL i ms).1 - xs.length) (REVERSE args1)) ++ xs) ++
            GENLIST (Recclosure p [] (es ++ u) ms) ms.length) ++ es, u,
          ((REVERSE (TAKE ((EL i ms).1 - xs.length) (REVERSE args2)) ++ ys) ++
            GENLIST (Recclosure p [] (fs ++ w) ns) ms.length) ++ fs, w,
          REVERSE (DROP ((EL i ms).1 - xs.length) (REVERSE args2)), _,
          by simp only [List.append_assoc], by simp only [List.append_assoc], ?_, ?_, hf2, hvni, ?_, ?_, ?_⟩
        · refine rel_append (rel_append (rel_append (rel_reverse (rel_take (rel_reverse hl) _)) hxs) ?_) hes
          apply related_genlist
          intro j _
          exact .recclosure p j u w hvn hfv .nil hes' ha hf
        · rw [← List.append_assoc]
          exact rel_append (rel_append (rel_other' .other hfl) (rec_apx p _ ms)) ha
        · rw [List.length_append, List.length_append, hfl, _root_.Aux.GENLIST_eq, List.length_map, List.length_range]
          exact hfvi
        · exact rel_reverse (rel_drop (rel_reverse hl) _)
        · rcases hlop' with h | ⟨_, _, _, hn, rfl⟩
          · exact Or.inl h
          · right
            simp only [REVERSE, DROP, List.length_nil]
            rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
      · rw [if_neg hful, if_neg hful]
        dsimp only
        exact ⟨_, rfl, .recclosure p i u w hvn hfv ((known_vs_iff _ _ _ _).mpr (rel_append hl hxs)) hes' ha hf⟩
  all_goals trivial

theorem annot_rel {c c' : config} {g : G} {a : val_approx} {l : Option Nat} {n p : Nat} {f1 f2 : v}
    (h : decide_inline c' a l n = inlD_Annotate p) (ha : val_approx_val a f1) (hv : v_rel c g f1 f2) :
    loptrel f2 n l (some p) := by
  have key : l = none ∧ ((∃ m, a = ClosNoInline p m ∧ n = m) ∨ ∃ m b z, a = Clos p m b z ∧ n = m) := by
    cases a <;> simp only [decide_inline] at h <;> try (cases h; done)
    · split at h <;> cases h
      rename_i hh
      exact ⟨hh.1, Or.inl ⟨_, rfl, hh.2⟩⟩
    · split at h
      · split at h <;> cases h
        rename_i hh _
        exact ⟨hh.1, Or.inr ⟨_, _, _, rfl, hh.2⟩⟩
      · cases h
  obtain ⟨rfl, key⟩ := key
  rcases key with ⟨m, rfl, rfl⟩ | ⟨m, b, z, rfl, rfl⟩
  · cases ha with
    | noinline m n env b =>
      cases hv with
      | closure p n u w _ _ hx _ _ _ =>
        cases hx
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    | recursive base env fs i hi =>
      cases hv with
      | recclosure p i u w _ _ hx _ _ hf =>
        cases hx
        have hlf := rel_length hf
        exact Or.inr ⟨rfl, by omega, rfl, ((related_list_index _ _ _ hf).2 i hi).1, rfl⟩
  · cases ha with
    | clos m n b z env =>
      cases hv with
      | closure p n u w _ _ hx _ _ _ =>
        cases hx
        exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

theorem inline_sim {c : config} {k : Nat} {s : state (G × κ) φ} {t : state κ φ} {f1 : v} {ws1 ws2 : List v}
    {a : val_approx} {n : Nat} {b : exp} {apx : List val_approx} {g : G} {tr : tra} {l : Option Nat}
    (junk : List v) (hq : PA (κ := κ) c l f1 ws1 s) (hd : decide_inline (cf c k) a l n = inlD_LetInline b)
    (ha : val_approx_val a f1) (hv : ∃ f2, v_rel c (next_g s) f1 f2) (hf : vsgc_free f1) (hw : EVERY vsgc_free ws1)
    (hl : LIST_REL (v_rel c (next_g s)) ws1 ws2) (hsr : SR c s t) (hap : LIST_REL val_approx_val apx ws1)
    (hag : EVERY val_approx_sgc_free apx) (hg : Sub g (next_g s)) (hgs : globals_approx_sgc_free g)
    (hn : ws1.length = n) (h0 : 0 < n) :
    ok c (evaluate_app l f1 ws1 s)
      (evaluate ([mk_Ticks tr 1 n (rbOf (cf c k) b apx g).1], ws2 ++ junk, t)) := by
  have hln := inline_none hd
  subst hln
  obtain ⟨m, z, rfl, hfv⟩ := decide_inline_LetInline_IMP_Clos_fv_max _ _ _ _ _ hd
  have hk := decide_inline_LetInline _ _ _ _ _ hd
  cases ha with
  | clos m n b z env =>
  obtain ⟨f2, hv⟩ := hv
  have hvn := ((v_rel_def.2.2.2.2.2.1 _ _ _ _ _ _ _ _).mp hv).1
  have hz := ((vsgc_free_def.1 _ _ _ _ _).mp hf).1
  by_cases hmx : n ≤ s.max_app
  · obtain ⟨e', ap, g', he⟩ := known_sing (dec_inline_factor (cf c k)) b apx g
    have hgg : g = g' := known_unchanged_globals _ _ _ _ _ _ ⟨he, by simp [elist_globals, hz, BAG_UNION]; rfl⟩
    have hrb : (rbOf (cf c k) b apx g).1 = e' := by
      unfold rbOf
      rw [dif_neg (by omega), he]
      rfl
    rw [hrb]
    have hexp : exp_rel c (apx ++ []) (next_g s) b e' := by
      rw [List.append_nil]
      exact ⟨g, g', ap, k / 2, hgg ▸ hg, hag, hgs, he⟩
    have hh := hq none (Closure (some m) [] junk n e') ws2 t (some ws1)
      ⟨hvn, [], [], env, [], [], junk, e', apx, rfl, hfv, True.intro, True.intro, True.intro, ⟨hap, rfl⟩, hexp, rfl⟩
      hf hw hl hsr (Or.inl rfl) (by
        intro a ha
        cases ha
        refine ⟨rfl, ?_, b, ws1 ++ env, ?_⟩
        · rintro rfl; simp at hn; omega
        · rw [full_closure _ _ _ _ _ _ hn h0, if_pos hmx])
    rw [closure_step (some m) junk ws2 n e' t ((rel_length hl).symm.trans hn) h0, if_pos (by rw [hsr.mx]; exact hmx)] at hh
    rw [evaluate_mk_Ticks_rw]
    exact hh
  · rw [closure_step _ _ _ _ _ _ hn h0, if_neg hmx]
    exact ok_ty _ _ _

/-! ### The induction -/

theorem notin_union {a b : bag Nat} {i : Nat} (h : i ∉ SET_OF_BAG (BAG_UNION a b)) :
    i ∉ SET_OF_BAG a ∧ i ∉ SET_OF_BAG b := by
  constructor
  · intro h1; apply h; change 1 ≤ a i at h1; change 1 ≤ a i + b i; omega
  · intro h1; apply h; change 1 ≤ b i at h1; change 1 ≤ a i + b i; omega

theorem O_app2 (c : config) (k : Nat) (t : tra) (l : Option Nat) (x : exp) (xs : List exp) (vs : List val_approx) (g : G) :
    (O c k (closLang.App t l x xs) vs g).2 = (O c k x vs (M c k xs vs g).2).2 := by
  simp only [O, M, clos_known.Aux.one]
  split <;> rfl

theorem O_app1 (c : config) (k : Nat) (t : tra) (l : Option Nat) (x : exp) (xs : List exp) (vs : List val_approx) (g : G) :
    (O c k (closLang.App t l x xs) vs g).1.1 =
      match decide_inline (cf c k) (O c k x vs (M c k xs vs g).2).1.2 l xs.length with
      | inlD_Nothing => closLang.App t l (O c k x vs (M c k xs vs g).2).1.1 ((M c k xs vs g).1.map Prod.fst)
      | inlD_Annotate p => closLang.App t (some p) (O c k x vs (M c k xs vs g).2).1.1 ((M c k xs vs g).1.map Prod.fst)
      | inlD_LetInline b => closLang.Let (mk_cons t 0)
          (if closLang.pure x then (M c k xs vs g).1.map Prod.fst
            else (M c k xs vs g).1.map Prod.fst ++ [(O c k x vs (M c k xs vs g).2).1.1])
          (mk_Ticks t 1 xs.length (rbOf (cf c k) b ((M c k xs vs g).1.map Prod.snd)
            (O c k x vs (M c k xs vs g).2).2).1) := by
  generalize hr : decide_inline (cf c k) (O c k x vs (M c k xs vs g).2).1.2 l xs.length = r
  simp only [O, M, clos_known.Aux.one]
  split
  all_goals
    rename_i h
    have h' := hr.symm.trans h
    subst h'
    rfl

theorem fn_rel {c : config} {k : Nat} {x : exp} {aenv : List val_approx} {g g' : G}
    (hz : set_globals x = EMPTY_BAG) (ha : EVERY val_approx_sgc_free aenv) (hg : Sub g g')
    (hgs : globals_approx_sgc_free g) : exp_rel c aenv g' x (O c k x aenv g).1.1 := by
  refine ⟨g, g, (O c k x aenv g).1.2, k, hg, ha, hgs, ?_⟩
  rw [known_rb]
  change M c k [x] aenv g = _
  rw [M_single, show (O c k x aenv g).2 = g from known_one_unchanged _ _ _ _ _ hz]

theorem funs_rel {c : config} {k : Nat} (fs : List (Nat × exp)) {aenv : List val_approx} {g g' : G}
    (hz : elist_globals (fs.map Prod.snd) = EMPTY_BAG) (ha : EVERY val_approx_sgc_free aenv) (hg : Sub g g')
    (hgs : globals_approx_sgc_free g) :
    LIST_REL (f_rel c aenv g') fs (clos_known.Aux.funs (cf c k) (rbOf (cf c k)) fs aenv g) := by
  induction fs with
  | nil => simp only [clos_known.Aux.funs]; trivial
  | cons p fs ih =>
    rcases p with ⟨n, x⟩
    simp only [List.map_cons, elist_globals, bag_union_zero] at hz
    simp only [clos_known.Aux.funs]
    exact ⟨⟨rfl, fn_rel hz.1 (ks_other (all_ok _) n ha) hg hgs⟩, ih hz.2⟩

theorem funs_fst (c : config) (rb : clos_known.Aux.Inline) (fs : List (Nat × exp)) (cs : List val_approx) (g : G)
    (p : Nat → Prop) : EVERY (fun z : Nat × exp => p z.1) fs ↔
      EVERY (fun z : Nat × exp => p z.1) (clos_known.Aux.funs c rb fs cs g) := by
  induction fs with
  | nil => simp only [clos_known.Aux.funs]
  | cons q fs ih =>
    rcases q with ⟨n, y⟩
    simp only [clos_known.Aux.funs, EVERY]
    rw [ih]

theorem known_sim (c : config) :
    (∀ xs env (s : state (G × κ) φ), PE (κ := κ) c xs env s) ∧
      ∀ l f args (s : state (G × κ) φ), PA (κ := κ) c l f args s := by
  have de := esgc_free_def
  apply ev_ind
  case nil =>
    intro env s k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    simp only [M, clos_known.Aux.many, List.map_nil]
    rw [ev_nil, ev_nil]
    exact ok_val True.intro hsr
  case cons =>
    intro x y xs env s ih1 ih2 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    rw [M_cons] at hs1 hs2 ⊢
    dsimp only at hs1 hs2 ⊢
    rw [List.map_cons, ev_cons, ev_cons_all (O c k x aenv g).1.1]
    simp only [elist_globals.eq_2 x, BAG_UNION] at hb
    rw [every_Fn_vs_NONE] at hvn
    have hfv := (fv_max_cons _ _ _).mp hfv
    have hch := chain (set_globals x) (elist_globals (y::xs)) hst.u1 hb hs1 (look1 c k x aenv g) (lookm c k (y::xs) aenv _)
    apply ok_bind (ih1.one rfl hc hes.1 hst (fun i => by have := hb i; omega) hch.1 (hch.2.trans hs2) hvn.1 hfv.1 hsr)
    intro vs ws s1 t1 h1 _ hl hsr1
    have hgr := hsr.1.grow_ev h1
    have ha := ap1 k (elist_globals (y::xs)) hc hes.1 hst hb h1
    apply ok_bind (ih2 vs s1 h1 k aenv _ _ env1 x1 env2 x2 t1 rfl (hc.mono hgr) hes.2 ha.1 (fun i => Nat.le_refl _)
      hch.2 (hs2.trans hgr) hvn.2 hfv.2 hsr1)
    intro vs2 ws2 s2 t2 h2 _ hl2 hsr2
    exact ok_val ⟨v_rel_subspt c _ _ _ _ ⟨okR_head hl h1, hsr1.1.grow_ev h2⟩, hl2⟩ hsr2
  case var =>
    intro tr n env s k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hn : n < env1.length := ((fv_max_rw _ (closLang.Var tr 0) (closLang.Var tr 0) [] tr n (closLang.Var tr 0) (closLang.Var tr 0) (closLang.Var tr 0) Install none
      default none none 0 [] [] 0 0).2.2.1).mp hfv
    rw [M_single]
    simp only [List.map_cons, List.map_nil, O, clos_known.Aux.one]
    obtain ⟨hl, hi⟩ := related_list_index _ _ _ hc.vr
    have hn1 : n < (env1 ++ x1).length := by rw [List.length_append]; omega
    have hn2 : n < (env2 ++ x2).length := by rw [List.length_append]; omega
    rw [ev_var, ev_var, if_pos hn1, if_pos hn2]
    refine ok_val ⟨?_, True.intro⟩ hsr
    have hh := hi n hn
    rw [_root_.Aux.EL_eq _ _ hn1, _root_.Aux.EL_eq _ _ hn2, List.getElem_append_left hn,
      List.getElem_append_left (by omega)]
    rw [_root_.Aux.EL_eq _ _ hn, _root_.Aux.EL_eq _ _ (by omega)] at hh
    exact hh
  case ite =>
    intro tr x y z env s ih1 ih2 ih3 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (If tr x y z) aenv g = ((If tr (O c k x aenv g).1.1 (O c k y aenv (O c k x aenv g).2).1.1
        (O c k z aenv (O c k y aenv (O c k x aenv g).2).2).1.1,
        merge (O c k y aenv (O c k x aenv g).2).1.2 (O c k z aenv (O c k y aenv (O c k x aenv g).2).2).1.2),
        (O c k z aenv (O c k y aenv (O c k x aenv g).2).2).2) := by simp only [O, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    rw [ev_if, ev_if]
    have hes := (de.2.1 _ _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_if _ _ _ _ _).mp hfv
    have c1 := chain (set_globals x) (BAG_UNION (set_globals y) (set_globals z)) hst.u1
      (fun i => by have := hb i; simp only [BAG_UNION]; omega) hs1 (look1 c k x aenv g)
      (fun i hi => (look1 c k z aenv _ i (notin_union hi).2).trans (look1 c k y aenv _ i (notin_union hi).1))
    have c2 := chain (set_globals y) (set_globals z) hst.u1
      (fun i => by have := hb i; omega) c1.2 (look1 c k y aenv _) (look1 c k z aenv _)
    apply ok_bind (ih1.one rfl hc hes.1 hst (fun i => by have := hb i; omega) c1.1 (c1.2.trans hs2) hvn.1 hfv.1 hsr)
    intro vs ws s1 t1 h1 _ hl hsr1
    have hgr := hsr.1.grow_ev h1
    have ha := ap1 k (fun i => set_globals y i + set_globals z i) hc hes.1 hst
      (fun i => by have := hb i; dsimp only; omega) h1
    have hc1 := hc.mono hgr
    have hh := okR_head hl h1
    rw [← bool_rel (known_simple_val_rel c _) True hh, ← bool_rel (known_simple_val_rel c _) False hh]
    by_cases hb1 : Boolv True = HD vs
    · rw [if_pos hb1, if_pos hb1]
      exact (ih2 vs s1 h1 hb1).one rfl hc1 hes.2.1 ha.1 (fun i => Nat.le_add_right _ _) c2.1
        ((c2.2.trans hs2).trans hgr) hvn.2.1 hfv.2.1 hsr1
    · by_cases hb2 : Boolv False = HD vs
      · rw [if_neg hb1, if_pos hb2, if_neg hb1, if_pos hb2]
        exact (ih3 vs s1 h1 hb1 hb2).one rfl hc1 hes.2.2 (skip1 c k hc.ag hes.2.1 ha.1 (fun i => Nat.le_refl _))
          (fun i => Nat.le_refl _) c2.2 (hs2.trans hgr) hvn.2.2 hfv.2.2 hsr1
      · rw [if_neg hb1, if_neg hb2]
        exact ok_ty _ _ _
  case lets =>
    intro tr xs x env s ih1 ih2 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (Let tr xs x) aenv g = ((Let tr ((M c k xs aenv g).1.map Prod.fst)
        (O c k x ((M c k xs aenv g).1.map Prod.snd ++ aenv) (M c k xs aenv g).2).1.1,
        (O c k x ((M c k xs aenv g).1.map Prod.snd ++ aenv) (M c k xs aenv g).2).1.2),
        (O c k x ((M c k xs aenv g).1.map Prod.snd ++ aenv) (M c k xs aenv g).2).2) := by
      simp only [O, M, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    rw [ev_let, ev_let]
    have hes := (de.2.2.1 _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_let _ _ _ _).mp hfv
    have c1 := chain (elist_globals xs) (set_globals x) hst.u1 (fun i => by have := hb i; omega) hs1
      (lookm c k xs aenv g) (look1 c k x _ _)
    apply ok_bind (ih1 k aenv g B env1 x1 env2 x2 t rfl hc hes.1 hst (fun i => by have := hb i; omega) c1.1
      (c1.2.trans hs2) hvn.2 hfv.1 hsr)
    intro vs ws s1 t1 h1 _ hl hsr1
    have hgr := hsr.1.grow_ev h1
    have ha := apm k (set_globals x) hc hes.1 hst (fun i => by have := hb i; omega) h1
    rw [← List.append_assoc _ env2 x2]
    refine (ih2 vs s1 h1).one (List.append_assoc _ _ _).symm
      ((hc.mono hgr).push (ha.2.2 vs rfl) (apg c k hc.ag hes.1 hst.gsg).1 ha.2.1 hl) hes.2 ha.1
      (fun i => Nat.le_refl _) c1.2 (hs2.trans hgr) hvn.1 ?_ hsr1
    rw [List.length_append, show vs.length = xs.length from (evaluate_IMP_LENGTH h1).symm, Nat.add_comm]
    exact hfv.2
  case raise =>
    intro tr x env s ih1 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (closLang.Raise tr x) aenv g = ((closLang.Raise tr (O c k x aenv g).1.1, Impossible), (O c k x aenv g).2) := by
      simp only [O, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    rw [ev_raise, ev_raise]
    have hes := (de.2.2.2.1 _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_raise _ _ _).mp hfv
    apply ok_bind (ih1.one rfl hc hes hst hb hs1 hs2 hvn hfv hsr)
    intro vs ws s1 t1 h1 _ hl hsr1
    exact Or.inr ⟨okR_head hl h1, hsr1⟩
  case handle =>
    intro tr x y env s ih1 ih2 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (closLang.Handle tr x y) aenv g = ((closLang.Handle tr (O c k x aenv g).1.1
        (O c k y (Other :: aenv) (O c k x aenv g).2).1.1,
        merge (O c k x aenv g).1.2 (O c k y (Other :: aenv) (O c k x aenv g).2).1.2),
        (O c k y (Other :: aenv) (O c k x aenv g).2).2) := by
      simp only [O, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    rw [ev_handle, ev_handle]
    have hes := (de.2.2.2.2.1 _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_handle _ _ _ _).mp hfv
    have c1 := chain (set_globals x) (set_globals y) hst.u1 (fun i => by have := hb i; omega) hs1
      (look1 c k x aenv g) (look1 c k y _ _)
    apply ok_bindE (ih1.one rfl hc hes.1 hst (fun i => by have := hb i; omega) c1.1 (c1.2.trans hs2) hvn.1 hfv.1 hsr)
    intro u w s1 t1 h1 _ hl hsr1
    have hgr := hsr.1.grow_ev h1
    have ha := ap1 k (set_globals y) hc hes.1 hst (fun i => by have := hb i; omega) h1
    exact (ih2 u s1 h1).one (env1 := [u] ++ env1) (env2 := [w] ++ env2) rfl
      ((hc.mono hgr).push (apx := [Other]) ⟨.other _, True.intro⟩ ⟨(all_ok _).other, True.intro⟩ ⟨ha.2.1, True.intro⟩
        ⟨hl, True.intro⟩) hes.2 ha.1 (fun i => Nat.le_refl _) c1.2 (hs2.trans hgr) hvn.2 hfv.2 hsr1
  case op =>
    intro tr o xs env s ih1 ih2 ih3 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (closLang.Op tr o xs) aenv g =
        ((opE tr o ((M c k xs aenv g).1.map Prod.fst)
            (known_op o ((M c k xs aenv g).1.map Prod.snd).reverse (M c k xs aenv g).2).1,
          (known_op o ((M c k xs aenv g).1.map Prod.snd).reverse (M c k xs aenv g).2).1),
          (known_op o ((M c k xs aenv g).1.map Prod.snd).reverse (M c k xs aenv g).2).2) := by
      simp only [O, M, clos_known.Aux.one]
      rfl
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    have hes := (de.2.2.2.2.2.2.2.2.2.2 _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_op _ _ _ _).mp hfv
    have c1 := chain (elist_globals xs) (op_gbag o) hst.u1 (fun i => by have := hb i; omega) hs1
      (lookm c k xs aenv g) (known_op_lookup o _ _)
    apply op_finish hsr (by rw [List.length_map, M_length]) (by rw [List.length_map, M_length]) hst
      (by rintro rfl; simp only [M, clos_known.Aux.many])
    rw [ev_op, ev_op]
    apply ok_bind (ih1 k aenv g B env1 x1 env2 x2 t rfl hc hes hst (fun i => by have := hb i; omega) c1.1
      (c1.2.trans hs2) hvn hfv hsr)
    intro vs ws s1 t1 h1 _ hl hsr1
    have hgr := hsr.1.grow_ev h1
    have ha := apm k (op_gbag o) hc hes hst (fun i => by have := hb i; omega) h1
    unfold opStep
    by_cases ho : o = Install
    · rw [if_pos ho, if_pos ho]
      exact install_sim hsr1 hl (fun es s2 hi => ih2 vs s1 es s2 h1 ho hi)
    · rw [if_neg ho, if_neg ho]
      by_cases hf : o = ThunkOp ast.ForceThunk
      · rw [if_pos hf, if_pos hf]
        exact force_sim hsr1 hl (fun w hd => ih3 vs s1 w h1 hf hd)
      · rw [if_neg hf, if_neg hf]
        exact app_sim hsr1 hl ha.2.1 ha.1 (fun i => Nat.le_refl _) (ha.2.2 vs rfl) (hs2.trans hgr)
  case fn =>
    intro tr l w n x env s k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO1 : (O c k (closLang.Fn tr l w n x) aenv g).1.1 =
        closLang.Fn tr l none n (O c k x (List.replicate n Other ++ aenv) g).1.1 := by
      simp only [O, clos_known.Aux.one]
    have hO2 : (O c k (closLang.Fn tr l w n x) aenv g).2 = (O c k x (List.replicate n Other ++ aenv) g).2 := by
      simp only [O, clos_known.Aux.one]
    rw [M_single] at hs1 hs2 ⊢
    dsimp only at hs1 hs2 ⊢
    rw [hO2] at hs1 hs2
    rw [List.map_cons, List.map_nil, hO1]
    have hz := (de.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp hes.1
    rw [show (O c k x (List.replicate n Other ++ aenv) g).2 = g from known_one_unchanged _ _ _ _ _ hz] at hs2
    simp only [every_Fn_vs_NONE] at hvn
    have hw : w = none := by cases w with | none => rfl | some _ => simp [IS_NONE] at hvn
    subst hw
    have hfv := (known_bound_fn _ _ _ _ _ _).mp hfv
    rw [ev_fn, ev_fn, hsr.mx]
    split
    · refine ok_val ⟨?_, True.intro⟩ hsr
      exact .closure l n x1 x2 hvn.2 (by rw [Nat.add_comm]; exact hfv) .nil ((known_vs_iff _ _ _ _).mpr hc.vr) hc.ap
        (fn_rel hz (ks_other (all_ok _) n hc.ag) hs2 hst.gsg)
    · exact ok_ty _ _ _
  case letrec =>
    intro tr l w fs x env s ih k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hw : w = none := by
      simp only [every_Fn_vs_NONE] at hvn
      cases w with | none => rfl | some _ => simp [IS_NONE] at hvn
    subst hw
    have hO : O c k (closLang.Letrec tr l none fs x) aenv g = ((closLang.Letrec tr l none
        (clos_known.Aux.funs (cf c k) (rbOf (cf c k)) fs
          ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g)
        (O c k x ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g).1.1,
        (O c k x ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g).1.2),
        (O c k x ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g).2) := by
      simp only [O, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    have hes := (de.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_letrec _ _ _ _ _ _).mp hfv
    have hcs := ks_env (all_ok (fun e => set_globals e = EMPTY_BAG)) l fs hc.ag
    have hfr := funs_rel (c := c) (k := k) fs hes.1 hcs (hs1.trans hs2) hst.gsg
    have hlf := rel_length hfr
    have hfst := funs_fst (cf c k) (rbOf (cf c k)) fs
          ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g
    rw [ev_letrec, ev_letrec, hsr.mx]
    by_cases hok : EVERY (fun p : Nat × exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fs
    · rw [if_pos hok, if_pos ((hfst fun n => n ≤ s.max_app ∧ n ≠ 0).mp hok)]
      simp only [closEnv]
      have hvn2 : EVERY (fun z : Nat × exp => every_Fn_vs_NONE [z.2]) fs := by
        have := (every_Fn_vs_NONE_EVERY _).mp hvn.2.1
        rw [_root_.Aux.EVERY_iff] at this ⊢
        intro z hz
        exact this z.2 (List.mem_map_of_mem hz)
      have hfv2 : EVERY (fun z : Nat × exp => fv_max (z.1+fs.length+env1.length) [z.2]) fs := by
        rw [_root_.Aux.EVERY_iff]
        intro z hz
        have := hfv.1 z hz
        rwa [show z.1+fs.length+env1.length = env1.length+(z.1+fs.length) by omega]
      have hrecs : LIST_REL (v_rel c (next_g s)) (GENLIST (Recclosure l [] (env1 ++ x1) fs) (LENGTH fs))
          (GENLIST (Recclosure l [] (env2 ++ x2) (clos_known.Aux.funs (cf c k) (rbOf (cf c k)) fs
            ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g)) (LENGTH fs)) := by
        apply related_genlist
        intro j _
        exact .recclosure l j x1 x2 hvn2 hfv2 .nil ((known_vs_iff _ _ _ _).mpr hc.vr) hc.ap hfr
      rw [show LENGTH (clos_known.Aux.funs (cf c k) (rbOf (cf c k)) fs
            ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ aenv) g) = LENGTH fs from hlf.symm,
        ← List.append_assoc _ env2 x2]
      refine (ih _ hok rfl).one (List.append_assoc _ _ _).symm (hc.push (rec_apx l _ fs)
        (by simpa only [List.append_nil] using ks_env (all_ok (fun e => set_globals e = EMPTY_BAG)) l fs (vs := []) True.intro)
        ?_ hrecs) hes.2 hst (fun i => by have := hb i; omega) hs1 hs2 hvn.2.2 ?_ hsr
      · rw [_root_.Aux.EVERY_iff, _root_.Aux.GENLIST_eq]
        intro z hz
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
        exact (vsgc_free_def.2.1 _ _ _ _ _).mpr ⟨hes.1, True.intro, hc.sg⟩
      · rw [List.length_append, _root_.Aux.GENLIST_eq, List.length_map, List.length_range, Nat.add_comm]
        exact hfv.2
    · rw [if_neg hok]; exact ok_ty _ _ _
  case app =>
    intro tr l x xs env s ih1 ih2 ih3 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    rw [M_single] at hs1 hs2 ⊢
    dsimp only at hs1 hs2 ⊢
    rw [O_app2] at hs1 hs2
    rw [List.map_cons, List.map_nil, O_app1, ev_app]
    have hes := (de.2.2.2.2.2.2.2.1 _ _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_app _ _ _ _ _).mp hfv
    by_cases hlen : LENGTH xs > 0
    case neg => rw [if_neg hlen]; exact ok_ty _ _ _
    rw [if_pos hlen]
    have c1 := chain (elist_globals xs) (set_globals x) hst.u1 (fun i => by have := hb i; omega) hs1
      (lookm c k xs aenv g) (look1 c k x _ _)
    have hX := ih1 hlen k aenv g B env1 x1 env2 x2 t rfl hc hes.2 hst (fun i => by have := hb i; omega) c1.1
      (c1.2.trans hs2) hvn.2 hfv.2 hsr
    have hY : ∀ ws1 s1 t1, evaluate (xs, env1 ++ x1, s) = (Rval ws1, s1) → SR c s1 t1 →
        ok c (evaluate ([x], env1 ++ x1, s1))
          (evaluate ([(O c k x aenv (M c k xs aenv g).2).1.1], env2 ++ x2, t1)) := by
      intro ws1 s1 t1 h1 hsr1
      have hgr := hsr.1.grow_ev h1
      have ha := apm k (set_globals x) hc hes.2 hst (fun i => by have := hb i; omega) h1
      exact (ih2 ws1 s1 hlen h1).one rfl (hc.mono hgr) hes.1 ha.1 (fun i => Nat.le_refl _) c1.2 (hs2.trans hgr)
        hvn.1 hfv.1 hsr1
    have hF : ∀ ws1 s1 u s2, evaluate (xs, env1 ++ x1, s) = (Rval ws1, s1) →
        evaluate ([x], env1 ++ x1, s1) = (Rval [u], s2) →
        EVERY vsgc_free ws1 ∧ LIST_REL val_approx_val ((M c k xs aenv g).1.map Prod.snd) ws1 ∧ vsgc_free u ∧
          val_approx_val (O c k x aenv (M c k xs aenv g).2).1.2 u ∧
          SK s2 (O c k x aenv (M c k xs aenv g).2).2 (fun _ => 0) := by
      intro ws1 s1 u s2 h1 h2
      have ha := apm k (set_globals x) hc hes.2 hst (fun i => by have := hb i; omega) h1
      have ha2 := ap1 k (fun _ => 0) (hc.mono (hsr.1.grow_ev h1)) hes.1 ha.1 (fun i => Nat.le_refl _) h2
      exact ⟨ha.2.1, ha.2.2 _ rfl, ha2.2.1.1, ha2.2.2 _ rfl, ha2.1⟩
    have hgo : ∀ l', (∀ f1 f2 (s2 : state (G × κ) φ), val_approx_val (O c k x aenv (M c k xs aenv g).2).1.2 f1 →
          v_rel c (next_g s2) f1 f2 → loptrel f2 xs.length l l') →
        ok c (bindR (evaluate (xs, env1 ++ x1, s)) fun ws s1 =>
            bindR (evaluate ([x], env1 ++ x1, s1)) fun y s2 => evaluate_app l (HD y) ws s2)
          (evaluate ([closLang.App tr l' (O c k x aenv (M c k xs aenv g).2).1.1 ((M c k xs aenv g).1.map Prod.fst)],
            env2 ++ x2, t)) := by
      intro l' hl'
      rw [ev_app, if_pos (by change (List.map Prod.fst (M c k xs aenv g).1).length > 0; rw [List.length_map, M_length]; exact hlen)]
      apply ok_bind hX
      intro ws1 ws2 s1 t1 h1 _ hl1 hsr1
      apply ok_bind (hY ws1 s1 t1 h1 hsr1)
      intro us us2 s2 t2 h2 _ hl2 hsr2
      obtain ⟨u, rfl⟩ := ev_single h2
      cases us2 with
      | nil => exact False.elim hl2
      | cons u2 us2 =>
      obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hF ws1 s1 u s2 h1 h2
      refine ih3 ws1 s1 [u] s2 hlen h1 h2 l' u2 ws2 t2 none ?_ hf3 hf1 (vs_mono (hsr1.1.grow_ev h2) hl1) hsr2 ?_
        (fun a ha => by cases ha)
      · rw [v_rel_app_NONE]; exact hl2.1
      · rw [show ws1.length = xs.length from (evaluate_IMP_LENGTH h1).symm]
        exact hl' u u2 s2 hf4 hl2.1
    cases hd : decide_inline (cf c k) (O c k x aenv (M c k xs aenv g).2).1.2 l xs.length with
    | inlD_Nothing => exact hgo l (fun _ _ _ _ _ => Or.inl rfl)
    | inlD_Annotate p => exact hgo (some p) (fun f1 f2 s2 h1 h2 => annot_rel hd h1 h2)
    | inlD_LetInline b =>
      dsimp only
      rw [ev_let]
      have hgs2 := (apg c k (es := [x]) hc.ag ⟨hes.1, True.intro⟩ (apg c k hc.ag hes.2 hst.gsg).2).2
      rw [M_single] at hgs2
      by_cases hp : closLang.pure x
      · rw [if_pos hp]
        apply ok_bind hX
        intro ws1 ws2 s1 t1 h1 _ hl1 hsr1
        have hy := hY ws1 s1 t1 h1 hsr1
        have hpc := pure_correct (env := env1 ++ x1) (s := s1) hp
        rcases h2 : evaluate ([x], env1 ++ x1, s1) with ⟨us | (e | a), s2⟩
        · rw [h2] at hpc hy
          obtain ⟨rfl, _⟩ := hpc
          obtain ⟨u, rfl⟩ := ev_single h2
          obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hF ws1 _ u _ h1 h2
          have hv : ∃ f2, v_rel c (next_g s2) u f2 := by
            rcases hy with ⟨_, hy⟩ | ⟨hy, _⟩
            · cases hy
            · revert hy
              rcases (evaluate ([(O c k x aenv (M c k xs aenv g).2).1.1], env2 ++ x2, t1)).1 with qs | e
              · intro hy
                cases qs with
                | nil => exact False.elim hy
                | cons q qs => exact ⟨q, hy.1⟩
              · intro hy; exact False.elim hy
          simp only [bindR, HD]
          exact inline_sim (env2 ++ x2) (ih3 ws1 _ [u] _ hlen h1 h2) hd hf4 hv hf3 hf1 hl1 hsr1 hf2
            (apg c k hc.ag hes.2 hst.gsg).1 (hs2.trans (hsr.1.grow_ev h1)) hgs2 (evaluate_IMP_LENGTH h1).symm hlen
        · rw [h2] at hpc; exact False.elim hpc
        · rw [h2] at hpc
          have hpc : a = Rtype_error := hpc
          subst hpc
          exact ok_ty _ _ _
      · rw [if_neg hp, ev_append, bindR_assoc]
        apply ok_bind hX
        intro ws1 ws2 s1 t1 h1 _ hl1 hsr1
        dsimp only
        rw [bindR_assoc]
        apply ok_bind (hY ws1 s1 t1 h1 hsr1)
        intro us us2 s2 t2 h2 _ hl2 hsr2
        obtain ⟨u, rfl⟩ := ev_single h2
        cases us2 with
        | nil => exact False.elim hl2
        | cons u2 us2 =>
        obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hF ws1 s1 u s2 h1 h2
        simp only [bindR]
        rw [List.append_assoc]
        exact inline_sim _ (ih3 ws1 s1 [u] s2 hlen h1 h2) hd hf4 ⟨u2, hl2.1⟩ hf3 hf1
          (vs_mono (hsr1.1.grow_ev h2) hl1) hsr2 hf2 (apg c k hc.ag hes.2 hst.gsg).1
          ((hs2.trans (hsr.1.grow_ev h1)).trans (hsr1.1.grow_ev h2)) hgs2 (evaluate_IMP_LENGTH h1).symm hlen
  case tick =>
    intro tr x env s ih k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (Tick tr x) aenv g = ((Tick tr (O c k x aenv g).1.1, (O c k x aenv g).1.2), (O c k x aenv g).2) := by
      simp only [O, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    rw [ev_tick, ev_tick, hsr.clk]
    have hes := (de.2.2.2.2.2.1 _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_tick _ _ _).mp hfv
    split
    · exact ok_ab _ hsr
    · rename_i hcl
      exact (ih hcl).one rfl ⟨hc.ap, hc.ag, hc.sg, hc.vr⟩ hes (hst.clock 1) hb hs1 hs2 hvn hfv (hsr.dec 1)
  case call =>
    intro tr j d xs env s ih1 ih2 k aenv g B env1 x1 env2 x2 t he hc hes hst hb hs1 hs2 hvn hfv hsr
    subst he
    have hO : O c k (closLang.Call tr j d xs) aenv g = ((closLang.Call tr j d ((M c k xs aenv g).1.map Prod.fst), Other), (M c k xs aenv g).2) := by
      simp only [O, M, clos_known.Aux.one]
    rw [M_single, hO] at hs1 hs2 ⊢
    simp only [List.map_cons, List.map_nil] at hs1 hs2 ⊢
    rw [ev_call, ev_call]
    have hes := (de.2.2.2.2.2.2.1 _ _ _ _).mp hes.1
    simp only [elist_globals, set_globals, BAG_UNION, EMPTY_BAG] at hb
    simp only [every_Fn_vs_NONE] at hvn
    have hfv := (known_bound_call _ _ _ _ _).mp hfv
    apply ok_bind (ih1 k aenv g B env1 x1 env2 x2 t rfl hc hes hst hb hs1 hs2 hvn hfv hsr)
    intro vs ws s1 t1 h1 _ hl hsr1
    have hcode : s1.code = FEMPTY := hsr1.2.2.2.1
    have hn : find_code d vs s1.code = none := by rw [hcode]; rfl
    rw [hn]
    exact ok_ty _ _ _
  case app_nil =>
    intro l f s l2 f2 args2 t ao hv hvf hva hl hsr hlop hao
    cases args2 with
    | cons _ _ => exact False.elim hl
    | nil =>
      rw [ev_app_nil, ev_app_nil]
      cases ao with
      | some a => exact False.elim ((hao a rfl).2.1 rfl)
      | none =>
        rw [v_rel_app_NONE] at hv
        exact ok_val ⟨hv, True.intro⟩ hsr
  case app_cons =>
    intro l f a as s ih1 ih2 l2 f2 args2 t ao hv hvf hva hl hsr hlop hao
    cases args2 with
    | nil => exact False.elim hl
    | cons b bs =>
    have hla : (b::bs).length = (a::as).length := (rel_length hl).symm
    have hd := dest_rel (mx := s.max_app) hv hl hlop (fun a ha => ⟨(hao a ha).1, (hao a ha).2.2⟩)
    have hz0 := hsr.clock 0
    rw [hsr.mx] at hz0
    rw [ev_app_cons, ev_app_cons, hsr.mx, hsr.clk]
    simp only [LENGTH] at ih1 ih2 ⊢
    rw [hla]
    cases hdc : dest_closure s.max_app l f (a::as) with
    | none => exact ok_ty _ _ _
    | some r =>
      cases r with
      | Partial_app w =>
        rw [hdc] at hd
        obtain ⟨w2, h2, hw⟩ := hd
        rw [h2]
        dsimp only
        split
        · exact ok_ab _ hz0
        · exact ok_val ⟨hw, True.intro⟩ (hsr.dec _)
      | Full_app e env rest =>
        rw [hdc] at hd
        obtain ⟨e2, env1, x1, env2, x2, rest2, aenv, h2, rfl, hl1, hap, hexp, hvn, hfv, hlr, hlo⟩ := hd
        obtain ⟨hz, henv, hrest⟩ := dest_closure_Full_sgc_free _ _ _ _ _ _ _ _ ⟨hdc, hvf, hva.1, hva.2⟩
        rw [h2]
        dsimp only
        rw [show rest2.length = rest.length from (rel_length hlr).symm]
        split
        · exact ok_ab _ hz0
        · rename_i hcl
          obtain ⟨g0, g1, ap, k, hsub, hag, hg0, hkn⟩ := hexp
          have hgg : g0 = g1 := known_unchanged_globals _ _ _ _ _ _ ⟨hkn, by simp [elist_globals, hz, BAG_UNION]; rfl⟩
          subst hgg
          have hM : M c k [e] aenv g0 = ([(e2, ap)], g0) := by rw [← hkn]; exact (known_rb _ _ _ _).symm
          have hh := ih1 e _ rest hdc hcl k aenv g0 (fun _ => 0) env1 x1 env2 x2 (dec_clock ((a::as).length - rest.length) t) rfl
            ⟨hap, hag, henv, hl1⟩ ⟨set_globals_empty_esgc_free hz, True.intro⟩ ((hsr.1.st0 hsub hg0).clock _)
            (fun i => by simp [elist_globals, hz, BAG_UNION, EMPTY_BAG])
          rw [hM] at hh
          apply ok_bind (hh (known_subspt_refl _) hsub hvn hfv (hsr.dec _))
          intro us us2 s1 t1 h1 _ hl2 hsr1
          have hgr : Sub (next_g s) (next_g s1) := (hsr.dec ((a::as).length - rest.length)).1.grow_ev h1
          have hus : EVERY vsgc_free us := (evaluate_changed_globals _ _ _ _ _
            ⟨h1, (hsr.dec ((a::as).length - rest.length)).1.sgc, ⟨set_globals_empty_esgc_free hz, True.intro⟩, henv⟩).2.1
          have hhd := okR_head hl2 h1
          rcases hlo with rfl | rfl
          · refine ih2 e _ rest us s1 hdc hcl h1 l2 _ rest2 t1 none ?_ (every_head h1 hus) hrest (vs_mono hgr hlr) hsr1
              (Or.inl rfl) (fun a ha => by cases ha)
            rw [v_rel_app_NONE]; exact hhd
          · cases rest2 with
            | cons _ _ => exact False.elim hlr
            | nil =>
              rw [ev_app_nil, ev_app_nil]
              exact ok_val ⟨hhd, True.intro⟩ hsr1

theorem good_make {c : config} {s : state (G × κ) φ} {xs : List exp}
    (hu : unique_set_globals xs s.compile_oracle) (ho : oracle_gapprox_disjoint (next_g s) s.compile_oracle)
    (hm : state_oracle_mglobals_disjoint s) (hs : ssgc_free s) (hgs : oracle_state_sgc_free s.compile_oracle)
    (hvn : co_every_Fn_vs_NONE s.compile_oracle) (hi : is_state_oracle (compile_inc c) s.compile_oracle)
    (hsub : oracle_gapprox_subspt s.compile_oracle) (hap : state_globals_approx s (next_g s)) : Good c s := by
  have hu' (n i : Nat) : elist_globals ((first_n_exps s.compile_oracle n).flatten) i ≤ 1 := by
    have h := hu n i
    rw [elist_globals_append] at h
    exact Nat.le_trans (Nat.le_add_left _ _) h
  have hlt (i j k : Nat) (hjk : j < k) : ¬ (1 ≤ elist_globals (s.compile_oracle j).2.1 i ∧
      1 ≤ elist_globals (s.compile_oracle k).2.1 i) := by
    rintro ⟨h1, h2⟩
    have hp := (progSet_iff s.compile_oracle k i).mpr ⟨j, hjk, h1⟩
    change 1 ≤ elist_globals (FLAT (first_n_exps s.compile_oracle k)) i at hp
    rw [_root_.Aux.FLAT_eq] at hp
    have h := hu' (k+1) i
    rw [known_prefix_succ, elist_globals_append] at h
    change elist_globals ((first_n_exps s.compile_oracle k).flatten) i + elist_globals (s.compile_oracle k).2.1 i ≤ 1 at h
    omega
  constructor
  · intro i a k h
    have h1 := (_root_.Aux.DISJOINT_iff _ _).mp (ho k) i
    by_cases hx : 1 ≤ elist_globals (s.compile_oracle k).2.1 i
    · exact False.elim (h1 ⟨(_root_.Aux.mem_domain _ i).mpr ⟨a, h⟩, hx⟩)
    · omega
  · intro i k
    have h := hu' (k+1) i
    rw [known_prefix_succ, elist_globals_append] at h
    exact Nat.le_trans (Nat.le_add_left _ _) h
  · intro i j k hjk h
    by_cases hx : 1 ≤ elist_globals (s.compile_oracle k).2.1 i
    · rcases Nat.lt_or_gt_of_ne hjk with h' | h'
      · exact False.elim (hlt i j k h' ⟨h, hx⟩)
      · exact False.elim (hlt i k j h' ⟨hx, h⟩)
    · omega
  · intro i k h
    have h1 := (_root_.Aux.DISJOINT_iff _ _).mp (hm k) i
    by_cases hx : 1 ≤ elist_globals (s.compile_oracle k).2.1 i
    · exact False.elim (h1 ⟨h, hx⟩)
    · omega
  · exact hs
  · exact hgs
  · exact fun n => (hvn n _ _ rfl).1
  · exact hi
  · exact hsub
  · exact hap

theorem good_disjoint {c : config} {s : state (G × κ) φ} (h : Good c s) :
    oracle_gapprox_disjoint (next_g s) s.compile_oracle := by
  intro k
  apply (_root_.Aux.DISJOINT_iff _ _).mpr
  rintro i ⟨h1, h2⟩
  obtain ⟨a, ha⟩ := (_root_.Aux.mem_domain _ i).mp h1
  have := h.orc i a k ha
  change 1 ≤ elist_globals (s.compile_oracle k).2.1 i at h2
  omega

theorem init_sgc_free {κ : Type} (io : ffi.ffi_state φ) (mx : Nat) (co : clos_co κ) (cc : clos_cc κ)
    (pe : Nat → Nat → Prop) (k : Nat) (h1 : ∀ n, (co n).2.2 = []) (h2 : ∀ n, EVERY esgc_free (co n).2.1) :
    ssgc_free (initial_state io mx FEMPTY co cc pe k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m e md h; cases h
  · intro n vl h; cases h
  · intro n m x h; cases h
  · intro x h; cases h
  · intro n es aux h
    have h : (co n).2 = (es, aux) := h
    have h1 := h1 n
    have h2 := h2 n
    rw [h] at h1 h2
    dsimp only at h1 h2
    subst h1
    exact ⟨h2, by simp only [MAP, List.map_nil, elist_globals]⟩

end Aux.M10PartB

namespace clos_knownProof
open HOL closLang closSem closProps backend_common backendProps clos_known
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: (!xs env1full (s0:(val_approx num_map#'c,'ffi) closSem$state) res1 s env1 xenv1
     env2 xenv2 t0 c g0 g aenv eas.
      evaluate (xs, env1full, s0) = (res1, s) /\
      known c xs aenv g0 = (eas, g) /\
      state_rel c (next_g s0) s0 t0 /\
      every_Fn_vs_NONE xs /\
      co_every_Fn_vs_NONE s0.compile_oracle /\
      mglobals_disjoint s0.globals xs /\
      oracle_gapprox_disjoint (next_g s0) s0.compile_oracle /\
      state_oracle_mglobals_disjoint s0 /\
      EVERY esgc_free xs /\ ssgc_free s0 /\
      EVERY vsgc_free env1full /\
      LIST_REL val_approx_val aenv env1 /\
      oracle_state_sgc_free s0.compile_oracle /\
      globals_approx_sgc_free g0 /\
      EVERY val_approx_sgc_free aenv /\
      state_globals_approx s0 (next_g s0) /\
      subspt g0 g /\ subspt g (next_g s0) /\
      oracle_gapprox_subspt s0.compile_oracle /\
      fv_max (LENGTH env1) xs /\
      LIST_REL (v_rel c (next_g s0)) env1 env2 /\
      unique_set_globals xs s0.compile_oracle /\
      is_state_oracle (compile_inc c) s0.compile_oracle /\
      env1full = env1 ++ xenv1 /\
      res1 <> Rerr (Rabort Rtype_error) ==>
      ?res2 t.
        evaluate (MAP FST eas, env2 ++ xenv2, t0) = (res2, t) /\
        result_rel (LIST_REL (v_rel c (next_g s))) (v_rel c (next_g s)) res1 res2 /\
        state_rel c (next_g s) s t /\
        state_globals_approx s (next_g s) /\
        is_state_oracle (compile_inc c) s.compile_oracle /\
        oracle_gapprox_disjoint (next_g s) s.compile_oracle) /\
   (!lopt1 f1 args1 (s0:(val_approx num_map#'c,'ffi) closSem$state) res1 s lopt2 f2 args2 t0 c argsopt.
      evaluate_app lopt1 f1 args1 s0 = (res1, s) /\
      v_rel_app c (next_g s0) f1 f2 argsopt /\
      oracle_gapprox_disjoint (next_g s0) s0.compile_oracle /\
      state_oracle_mglobals_disjoint s0 /\
      ssgc_free s0 /\ vsgc_free f1 /\ EVERY vsgc_free args1 /\
      oracle_state_sgc_free s0.compile_oracle /\
      co_every_Fn_vs_NONE s0.compile_oracle /\
      unique_set_globals [] s0.compile_oracle /\
      is_state_oracle (compile_inc c) s0.compile_oracle /\
      LIST_REL (v_rel c (next_g s0)) args1 args2 /\
      state_rel c (next_g s0) s0 t0 /\
      state_globals_approx s0 (next_g s0) /\
      oracle_gapprox_subspt s0.compile_oracle /\
      loptrel f2 (LENGTH args1) lopt1 lopt2 /\
      (IS_SOME argsopt ==> argsopt = SOME args1 /\ args1 <> [] /\ ?exp env. dest_closure s0.max_app lopt1 f1 args1 = SOME (Full_app exp env [])) /\
      res1 <> Rerr (Rabort Rtype_error) ==>
      ?res2 t.
        evaluate_app lopt2 f2 args2 t0 = (res2, t) /\
        result_rel (LIST_REL (v_rel c (next_g s))) (v_rel c (next_g s)) res1 res2 /\
        state_rel c (next_g s) s t /\
        state_globals_approx s (next_g s) /\
        is_state_oracle (compile_inc c) s.compile_oracle /\
        oracle_gapprox_disjoint (next_g s) s.compile_oracle) -/
theorem known_correct0 {κ φ : Type} :
    (∀ xs env1full (s0 : state (G × κ) φ) res1 s env1 xenv1
       env2 xenv2 t0 c g0 g aenv eas,
        evaluate (xs, env1full, s0) = (res1, s) ∧
        known c xs aenv g0 = (eas, g) ∧
        state_rel c (next_g s0) s0 t0 ∧
        every_Fn_vs_NONE xs ∧
        co_every_Fn_vs_NONE s0.compile_oracle ∧
        mglobals_disjoint s0.globals xs ∧
        oracle_gapprox_disjoint (next_g s0) s0.compile_oracle ∧
        state_oracle_mglobals_disjoint s0 ∧
        EVERY esgc_free xs ∧ ssgc_free s0 ∧
        EVERY vsgc_free env1full ∧
        LIST_REL val_approx_val aenv env1 ∧
        oracle_state_sgc_free s0.compile_oracle ∧
        globals_approx_sgc_free g0 ∧
        EVERY val_approx_sgc_free aenv ∧
        state_globals_approx s0 (next_g s0) ∧
        sptree.subspt g0 g ∧ sptree.subspt g (next_g s0) ∧
        oracle_gapprox_subspt s0.compile_oracle ∧
        fv_max (LENGTH env1) xs ∧
        LIST_REL (v_rel c (next_g s0)) env1 env2 ∧
        unique_set_globals xs s0.compile_oracle ∧
        is_state_oracle (compile_inc c) s0.compile_oracle ∧
        env1full = env1 ++ xenv1 ∧
        res1 ≠ Rerr (Rabort Rtype_error) →
        ∃ res2 t,
          evaluate (MAP Prod.fst eas, env2 ++ xenv2, t0) = (res2, t) ∧
          result_rel (LIST_REL (v_rel c (next_g s))) (v_rel c (next_g s)) res1 res2 ∧
          state_rel c (next_g s) s t ∧
          state_globals_approx s (next_g s) ∧
          is_state_oracle (compile_inc c) s.compile_oracle ∧
          oracle_gapprox_disjoint (next_g s) s.compile_oracle) ∧
     (∀ lopt1 f1 args1 (s0 : state (G × κ) φ) res1 s lopt2 f2 args2 t0 c argsopt,
        evaluate_app lopt1 f1 args1 s0 = (res1, s) ∧
        v_rel_app c (next_g s0) f1 f2 argsopt ∧
        oracle_gapprox_disjoint (next_g s0) s0.compile_oracle ∧
        state_oracle_mglobals_disjoint s0 ∧
        ssgc_free s0 ∧ vsgc_free f1 ∧ EVERY vsgc_free args1 ∧
        oracle_state_sgc_free s0.compile_oracle ∧
        co_every_Fn_vs_NONE s0.compile_oracle ∧
        unique_set_globals [] s0.compile_oracle ∧
        is_state_oracle (compile_inc c) s0.compile_oracle ∧
        LIST_REL (v_rel c (next_g s0)) args1 args2 ∧
        state_rel c (next_g s0) s0 t0 ∧
        state_globals_approx s0 (next_g s0) ∧
        oracle_gapprox_subspt s0.compile_oracle ∧
        loptrel f2 (LENGTH args1) lopt1 lopt2 ∧
        (IS_SOME argsopt → argsopt = some args1 ∧ args1 ≠ [] ∧ ∃ exp env, dest_closure s0.max_app lopt1 f1 args1 = some (Full_app exp env [])) ∧
        res1 ≠ Rerr (Rabort Rtype_error) →
        ∃ res2 t,
          evaluate_app lopt2 f2 args2 t0 = (res2, t) ∧
          result_rel (LIST_REL (v_rel c (next_g s))) (v_rel c (next_g s)) res1 res2 ∧
          state_rel c (next_g s) s t ∧
          state_globals_approx s (next_g s) ∧
          is_state_oracle (compile_inc c) s.compile_oracle ∧
          oracle_gapprox_disjoint (next_g s) s.compile_oracle) := by
  constructor
  · intro xs env1full s0 res1 s env1 xenv1 env2 xenv2 t0 c g0 g aenv eas
      ⟨hev, hk, hsr, hvn, hcvn, hmd, hog, hom, hes, hs, hv, hap, hos, hg0, hag, hsa, hs1, hs2, hos2, hfv, hvr, hu,
        hiso, he, hne⟩
    subst he
    have hgood := _root_.Aux.M10PartB.good_make hu hog hom hs hos hcvn hiso hos2 hsa
    have hsub := _root_.Aux.M10PartB.known_subspt_trans _ _ _ hs1 hs2
    have hst := _root_.Aux.M10PartB.st_make hu (state_globals_approx_subspt g0 (next_g s0) s0 ⟨hsub, hsa⟩) hmd
      (oracle_gapprox_disjoint_subspt g0 (next_g s0) _ ⟨hsub, hog⟩) hs hg0
    have hM : _root_.Aux.M10PartB.M c c.inline_factor xs aenv g0 = (eas, g) :=
      (_root_.Aux.M10PartB.known_rb c xs aenv g0).symm.trans hk
    have h := (_root_.Aux.M10PartB.known_sim (κ := κ) (φ := φ) c).1 xs _ s0 c.inline_factor aenv g0 _ env1 xenv1
      env2 xenv2 t0 rfl ⟨hap, hag, hv, hvr⟩ hes hst (fun i => Nat.le_refl _)
    rw [hM, hev] at h
    obtain ⟨h1, h2, h3⟩ := _root_.Aux.M10PartB.okR_result (h hs1 hs2 hvn hfv ⟨hgood, hsr⟩) hne
    exact ⟨_, _, rfl, h1, h3, h2.ap, h2.iso, _root_.Aux.M10PartB.good_disjoint h2⟩
  · intro lopt1 f1 args1 s0 res1 s lopt2 f2 args2 t0 c ao
      ⟨hev, hv, hog, hom, hs, hf, ha, hos, hcvn, hu, hiso, hl, hsr, hsa, hos2, hlop, hao, hne⟩
    have hgood := _root_.Aux.M10PartB.good_make hu hog hom hs hos hcvn hiso hos2 hsa
    have h := (_root_.Aux.M10PartB.known_sim (κ := κ) (φ := φ) c).2 lopt1 f1 args1 s0 lopt2 f2 args2 t0 ao hv hf ha hl
      ⟨hgood, hsr⟩ hlop (by
        rintro a rfl
        obtain ⟨h1, h2, h3⟩ := hao (by simp [IS_SOME])
        exact ⟨Option.some.inj h1, h2, h3⟩)
    rw [hev] at h
    obtain ⟨h1, h2, h3⟩ := _root_.Aux.M10PartB.okR_result h hne
    exact ⟨_, _, rfl, h1, h3, h2.ap, h2.iso, _root_.Aux.M10PartB.good_disjoint h2⟩

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY co
     (state_cc (compile_inc c) cc) pe xs <> Fail ==>
   (!n. SND (SND (co n)) = []) /\
   (!n. fv_max 0 (FST (SND (co n)))) /\
   (!n exps aux. SND (co n) = (exps,aux) ==> EVERY esgc_free exps) /\
   every_Fn_vs_NONE xs /\
   co_every_Fn_vs_NONE co /\
   oracle_gapprox_subspt co /\
   oracle_state_sgc_free co /\
   is_state_oracle (compile_inc c) co /\
   unique_set_globals xs co /\
   EVERY esgc_free xs /\
   fv_max 0 xs /\
   FST (FST (co 0)) = g /\
   oracle_gapprox_disjoint g co /\
   known c xs [] LN = (eas, g) ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (state_co (compile_inc c) co) cc pe (MAP FST eas) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (state_cc (compile_inc c) cc) pe xs -/
theorem semantics_known {κ φ : Type} :
    ∀ (io : ffi_state φ) max_app (co : clos_co (G × κ)) c cc pe xs g eas,
    semantics io max_app FEMPTY co
       (state_cc (compile_inc c) cc) pe xs ≠ Fail →
     (∀ n, Prod.snd (Prod.snd (co n)) = []) ∧
     (∀ n, fv_max 0 (Prod.fst (Prod.snd (co n)))) ∧
     (∀ n exps aux, Prod.snd (co n) = (exps, aux) → EVERY esgc_free exps) ∧
     every_Fn_vs_NONE xs ∧
     co_every_Fn_vs_NONE co ∧
     oracle_gapprox_subspt co ∧
     oracle_state_sgc_free co ∧
     is_state_oracle (compile_inc c) co ∧
     unique_set_globals xs co ∧
     EVERY esgc_free xs ∧
     fv_max 0 xs ∧
     Prod.fst (Prod.fst (co 0)) = g ∧
     oracle_gapprox_disjoint g co ∧
     known c xs [] LN = (eas, g) →
     semantics io max_app FEMPTY
       (state_co (compile_inc c) co) cc pe (MAP Prod.fst eas) =
     semantics io max_app FEMPTY
       co (state_cc (compile_inc c) cc) pe xs := by
  intro io mx co c cc pe xs g eas hn ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  subst h12
  apply IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_, hn⟩ True.intro
  intro k res1 s2 ⟨he, hne, _⟩
  have hglob : ∀ ys, mglobals_disjoint ([] : List (Option closSem.v)) ys := by
    intro ys
    apply (_root_.Aux.DISJOINT_iff _ _).mpr
    rintro i ⟨⟨x, hx⟩, _⟩
    simp [get_global] at hx
  obtain ⟨res2, t2, e1, e2, e3, _⟩ := known_correct0.1 xs [] _ res1 s2 [] [] [] []
    (initial_state io mx FEMPTY (state_co (compile_inc c) co) cc pe k) c LN (co 0).1.1 [] eas
    ⟨he, h14, ⟨h1, h2, rfl, rfl, rfl, rfl, rfl, True.intro, _root_.Aux.M10PartB.fmap_rel_empty _, rfl, rfl, rfl⟩,
      h4, h5, hglob _, h13, fun n => hglob _, h10,
      _root_.Aux.M10PartB.init_sgc_free io mx co _ pe k h1 (fun n => h3 n _ _ rfl),
      True.intro, True.intro, h7, fun i a h => by simp [sptree.lookup] at h, True.intro,
      fun i x a h => by have := h.1; simp [initial_state, get_global] at this,
      True.intro, _root_.Aux.M10PartB.known_subspt_refl _, h6, h11, True.intro, h9, h8, rfl, hne.resolve_left id⟩
  exact ⟨0, res2, t2, e1, _root_.Aux.M10PartB.result_rel_weaken (fun _ _ _ => True.intro)
    (fun _ _ _ => True.intro) e2, e3.2.2.2.2.2.1⟩

/- HOL4: ∀a b c d. code_locs [mk_Ticks a b c d] = code_locs [d] -/
theorem code_locs_mk_Ticks :
    ∀ a b c d, code_locs [mk_Ticks a b c d] = code_locs [d] := by
  intro a b c d
  induction c generalizing b d with
  | zero => rfl
  | succ c ih => simpa [mk_Ticks, code_locs] using ih (b+1) (Tick (a § b) d)

/- HOL4: ∀es. ¬contains_closures es ⇒ code_locs es = [] -/
theorem contains_closures_code_locs :
    ∀ es, ¬contains_closures es → code_locs es = [] := by
  exact _root_.Aux.M10PartB.no_closure_code_list

/- HOL4: decide_inline a b c d = inlD_LetInline e ⇒ code_locs [e] = [] -/
theorem code_locs_decide_inline {α : Type} :
    ∀ a b (c : Option α) d e, decide_inline a b c d = inlD_LetInline e → code_locs [e] = [] := by
  intro a b c d e h
  obtain ⟨m, s, hb⟩ := decide_inline_LetInline_IMP_Clos a b c d e h
  apply contains_closures_code_locs
  rw [hb] at h
  simp only [decide_inline] at h
  split at h <;> simp_all

/- HOL4: !c xs aenv g0 eas g.
     known c xs aenv g0 = (eas, g) ==>
     LIST_TO_BAG (code_locs (MAP FST eas)) ≤ LIST_TO_BAG (code_locs xs) -/
theorem known_code_locs_bag :
    ∀ c xs aenv g0 eas g,
       known c xs aenv g0 = (eas, g) →
       SUB_BAG (LIST_TO_BAG (code_locs (MAP Prod.fst eas))) (LIST_TO_BAG (code_locs xs)) := by
  intro c xs aenv g0 eas g hk i n hn
  have h := _root_.Aux.M10PartB.known_locs
    (fun c a l n b h => code_locs_decide_inline c a l n b h) _ c xs aenv g0 i rfl
  rw [hk] at h
  exact Nat.le_trans hn h

/- HOL4: clos_known$compile kc es = (kc', es') ⇒
     LIST_TO_BAG (code_locs es') ≤ LIST_TO_BAG (code_locs es) -/
theorem compile_code_locs_bag :
    ∀ kc es kc' es',
    clos_known.compile kc es = (kc', es') →
       SUB_BAG (LIST_TO_BAG (code_locs es')) (LIST_TO_BAG (code_locs es)) := by
  intro kc es kc' es' he
  cases kc with
  | none =>
    simp only [compile, Prod.mk.injEq] at he
    rw [← he.2]
    intro i n hn
    exact hn
  | some c =>
    simp only [compile, Prod.mk.injEq] at he
    rw [← he.2, clos_letopProof.code_locs_let_op, clos_ticksProof.code_locs_remove_ticks]
    have hk := known_code_locs_bag c (clos_fvs.compile es) [] LN _ _ rfl
    simpa only [clos_fvs.compile, clos_fvsProof.code_locs_remove_fvs] using hk

/- HOL4: clos_known$compile kc es = (kc', es') ⇒ LENGTH es' = LENGTH es -/
theorem compile_LENGTH :
    ∀ kc es kc' es', clos_known.compile kc es = (kc', es') → LENGTH es' = LENGTH es := by
  have ht : ∀ xs, LENGTH (clos_ticks.remove_ticks xs) = LENGTH xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simpa [clos_ticks.remove_ticks] using congrArg Nat.succ ih
  have hl : ∀ xs, LENGTH (clos_letop.let_op xs) = LENGTH xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simpa [clos_letop.let_op] using congrArg Nat.succ ih
  intro kc es kc' es' h
  cases kc with
  | none => simp [clos_known.compile] at h; rw [← h.2]
  | some c =>
    simp only [clos_known.compile, Prod.mk.injEq] at h
    rw [← h.2, hl, ht]
    simp only [LENGTH, List.length_map]
    change LENGTH (known c (clos_fvs.compile es) [] LN).1 = LENGTH es
    rw [known_LENGTH]
    exact clos_fvsProof.LENGTH_remove_fvs 0 es

/- HOL4: known_co known_conf co =
    pure_co (if IS_SOME known_conf
        then clos_letop$compile_inc
            o (clos_ticks$compile_inc : clos_prog -> clos_prog)
        else I) o
    state_co (case known_conf of SOME kcfg => compile_inc kcfg
        | NONE => CURRY I)
    (pure_co (if IS_SOME known_conf then clos_fvs$compile_inc else I) o co) -/
theorem known_co_eq_pure_state {κ : Type} :
    ∀ known_conf (co : clos_co (G × κ)),
    known_co known_conf co =
      pure_co (if IS_SOME known_conf then clos_letop.compile_inc ∘
        (clos_ticks.compile_inc : clos_prog → clos_prog) else I) ∘
      state_co (match known_conf with
                | some kcfg => compile_inc kcfg
                | none => CURRY I)
        (pure_co (if IS_SOME known_conf then (clos_fvs.compile_inc : clos_prog → clos_prog) else I) ∘ co) := by
  intro known_conf co
  cases known_conf <;> simp only [known_co, IS_SOME, if_true, if_false]
  all_goals funext n; rfl

/- HOL4: clos_knownProof$known_co kc
    (syntax_to_full_oracle (known_mk_co kc kc' mk) co) =
  syntax_to_full_oracle mk (known_co_progs kc kc' co) -/
theorem known_co_known_mk_co {κ : Type} :
    ∀ kc kc' (mk : (Nat → clos_prog) → Nat → κ) co,
    clos_knownProof.known_co kc
      (syntax_to_full_oracle (known_mk_co kc kc' mk) co) =
    syntax_to_full_oracle mk (known_co_progs kc kc' co) := by
  intro kc kc' mk co
  cases kc <;> simp only [known_co, known_mk_co, known_co_progs, IS_SOME, if_true, if_false, THE]
  all_goals rfl

/- HOL4: clos_fvs$compile_inc p = (remove_fvs 0 (FST p), []) -/
theorem fvs_compile_uncurry {α β : Type} :
    ∀ (p : List exp × α), @clos_fvs.compile_inc α β p = (clos_fvs.remove_fvs 0 (Prod.fst p), []) := by
  intro p
  rfl

/- HOL4: syntax_oracle_ok c xs co g ==>
  known c (fvs_compile xs) [] LN = (ys, g) ==>
  oracle_state_sgc_free co -/
theorem syntax_oracle_ok_state_sgc_free {κ : Type} :
    ∀ c xs (co : clos_co (G × κ)) g ys,
    syntax_oracle_ok c xs co g →
    known c (fvs_compile xs) [] LN = (ys, g) →
    oracle_state_sgc_free co := by
  intro c xs co g ys ⟨hx, ho, hg, hm, hc⟩ hk n
  change ∀ n, (co (n+1)).1.1 =
    (known (reset_inline_factor c) (fvs_compile (co n).2.1) [] (co n).1.1).2 at ho
  have hinit := (known_preserves_esgc_free_0 c (fvs_compile xs) [] LN ys g
    ⟨hk, by simpa only [fvs_compile, clos_fvs.compile, clos_fvsProof.remove_fvs_esgc_free] using hx.2.2,
      by trivial, by intro i a h; simp [sptree.lookup] at h⟩).2.2.2
  induction n with
  | zero => simpa only [← hg] using hinit
  | succ n ih =>
    have he : known (reset_inline_factor c) (fvs_compile (co n).2.1) [] (co n).1.1 =
        ((known (reset_inline_factor c) (fvs_compile (co n).2.1) [] (co n).1.1).1,
          (co (n+1)).1.1) := by
      rw [ho n]
    exact (known_preserves_esgc_free_0 _ _ _ _ _ _
      ⟨he, by simpa only [fvs_compile, clos_fvs.compile, clos_fvsProof.remove_fvs_esgc_free] using (hc n).1.2.2,
        by trivial, ih⟩).2.2.2

/- HOL4: syntax_oracle_ok c xs co g ==>
  known c (fvs_compile xs) [] LN = (ys, g) ==>
  oracle_gapprox_subspt co -/
theorem syntax_oracle_ok_gapprox_subspt {κ : Type} :
    ∀ c xs (co : clos_co (G × κ)) g ys,
    syntax_oracle_ok c xs co g →
    known c (fvs_compile xs) [] LN = (ys, g) →
    oracle_gapprox_subspt co := by
  intro c xs co g ys ⟨hx, ho, hg, hm, hc⟩ hk
  change ∀ n, (co (n+1)).1.1 =
    (known (reset_inline_factor c) (fvs_compile (co n).2.1) [] (co n).1.1).2 at ho
  have hdom : ∀ n i, i ∈ sptree.domain (co n).1.1 →
      i ∈ SET_OF_BAG (elist_globals xs) ∨
        ∃ k, k < n ∧ i ∈ SET_OF_BAG (elist_globals (co k).2.1) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [← hg] at hi
      rcases known_changed_globals_alt_set _ _ _ _ _ _ hk i hi with hnil | hxs
      · simp [sptree.domain, EMPTY] at hnil
      · left
        simpa only [fvs_compile, clos_fvs.compile, clos_fvsProof.remove_fvs_elist_globals] using hxs
    | succ n ih =>
      intro i hi
      have he : known (reset_inline_factor c) (fvs_compile (co n).2.1) [] (co n).1.1 =
          ((known (reset_inline_factor c) (fvs_compile (co n).2.1) [] (co n).1.1).1,
            (co (n+1)).1.1) := by rw [ho n]
      rcases known_changed_globals_alt_set _ _ _ _ _ _ he i hi with hold | hnew
      · rcases ih i hold with hs | ⟨k, hkn, hmem⟩
        · exact Or.inl hs
        · exact Or.inr ⟨k, by omega, hmem⟩
      · exact Or.inr ⟨n, by omega,
          by simpa only [fvs_compile, clos_fvs.compile, clos_fvsProof.remove_fvs_elist_globals] using hnew⟩
  intro n
  apply _root_.Aux.M10PartB.spt_subspt_of_lookup
  intro i a ha
  have hi := hdom n i ((_root_.Aux.mem_domain _ _).mpr ⟨a, ha⟩)
  have hnot : i ∉ SET_OF_BAG (elist_globals (fvs_compile (co n).2.1)) := by
    intro hmem
    have hcur : i ∈ SET_OF_BAG (elist_globals (co n).2.1) := by
      simpa only [fvs_compile, clos_fvs.compile, clos_fvsProof.remove_fvs_elist_globals] using hmem
    rcases hi with hs | ⟨k, hkn, hmem⟩
    · have := hm.2 n i i ⟨hs, hcur⟩
      omega
    · have := hm.1 k n i i ⟨hkn, hmem, hcur⟩
      omega
  rw [ho n]
  exact (_root_.Aux.M10PartB.known_lookup _ _ _ _ _ hnot).trans ha

/- HOL4: closSem$semantics ffi max_app FEMPTY co cc1 pe xs ≠ Fail ∧
   (cc1 = known_cc known_conf cc) ∧
   (co1 = known_co known_conf co) ∧
   (compile known_conf xs = (known_conf', es)) ∧
   (IS_SOME known_conf ⇒
      syntax_oracle_ok (THE known_conf) xs co (THE known_conf').val_approx_spt ∧
      1 ≤ max_app)
   ⇒
   semantics ffi max_app FEMPTY co1 cc pe es =
   semantics ffi max_app FEMPTY co cc1 pe xs -/
theorem semantics_compile {κ φ : Type} :
    ∀ (ffi : ffi_state φ) max_app (co : clos_co (G × κ)) cc1 pe xs known_conf cc co1 known_conf' es,
    closSem.semantics ffi max_app FEMPTY co cc1 pe xs ≠ Fail ∧
     (cc1 = known_cc known_conf cc) ∧
     (co1 = known_co known_conf co) ∧
     (compile known_conf xs = (known_conf', es)) ∧
     (IS_SOME known_conf →
        syntax_oracle_ok (THE known_conf) xs co (THE known_conf').val_approx_spt ∧
        1 ≤ max_app)
     →
     semantics ffi max_app FEMPTY co1 cc pe es =
     semantics ffi max_app FEMPTY co cc1 pe xs := by
  intro io mx co cc1 pe xs kc cc co1 kc' es ⟨hn, h1, h2, h3, h4⟩
  subst h1 h2
  cases kc with
  | none =>
    simp only [compile, Prod.mk.injEq] at h3
    obtain ⟨_, rfl⟩ := h3
    exact semantics_CURRY_I hn
  | some c =>
    obtain ⟨hok, hm⟩ := h4 (by simp [IS_SOME])
    rcases hk : known c (clos_fvs.compile xs) [] LN with ⟨eas, g⟩
    simp only [compile, hk, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    have hok : syntax_oracle_ok c xs co g := hok
    have hos := syntax_oracle_ok_state_sgc_free c xs co g eas hok hk
    have hsub := syntax_oracle_ok_gapprox_subspt c xs co g eas hok hk
    obtain ⟨hx, hi, hg, hmon, hco⟩ := hok
    have hg1 := clos_fvsProof.remove_fvs_elist_globals 0
    have hmon' : oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·)
        (SET_OF_BAG (elist_globals (clos_fvs.compile xs)))
        (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ co) := by
      have key (ys : List exp) (x : Nat) (h : x ∈ SET_OF_BAG (elist_globals (clos_fvs.compile ys))) :
          x ∈ SET_OF_BAG (elist_globals ys) := by
        have h : x ∈ SET_OF_BAG (elist_globals (clos_fvs.remove_fvs 0 ys)) := h
        rwa [hg1 ys] at h
      exact ⟨fun i j x y ⟨hij, h1, h2⟩ => hmon.1 i j x y ⟨hij, key _ x h1, key _ y h2⟩,
        fun i x y ⟨h1, h2⟩ => hmon.2 i x y ⟨key _ x h1, key _ y h2⟩⟩
    have s1 := clos_fvsProof.semantics_compile io mx co _ pe xs hn ⟨fun n => (hco n).2, hm⟩
    have hn1 := hn
    change semantics io mx FEMPTY co (pure_cc (clos_fvs.compile_inc : clos_prog → clos_prog)
      (state_cc (compile_inc c) (pure_cc (clos_ticks.compile_inc : clos_prog → clos_prog)
        (pure_cc clos_letop.compile_inc cc)))) pe xs ≠ Fail at hn1
    rw [← s1] at hn1
    have s2 := semantics_known io mx (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ co) c _ pe
      (clos_fvs.compile xs) g eas hn1
      ⟨fun n => rfl, fun n => clos_fvsProof.fv_max_remove_fvs 0 _ (hco n).1.1,
        fun n exps aux h => by
          have h1 : clos_fvs.compile (co n).2.1 = exps := congrArg Prod.fst h
          rw [← h1]; exact (clos_fvsProof.remove_fvs_esgc_free 0 _).mpr (hco n).1.2.2,
        (clos_fvsProof.remove_fvs_every_Fn_vs_NONE 0 _).mpr hx.1,
        fun n ys a h => by
          have h1 : clos_fvs.compile (co n).2.1 = ys := congrArg Prod.fst h
          have h2 : [] = a := congrArg Prod.snd h
          rw [← h1, ← h2]
          exact ⟨(clos_fvsProof.remove_fvs_every_Fn_vs_NONE 0 _).mpr (hco n).1.1, by simp [every_Fn_vs_NONE]⟩,
        hsub, hos, hi,
        monotonic_unique_set_globals _ _ hmon' ⟨by
          have := hx.2.1
          rwa [← hg1 xs] at this, fun n => by
          have := (hco n).1.2.1
          rwa [← hg1 (co n).2.1] at this⟩,
        (clos_fvsProof.remove_fvs_esgc_free 0 _).mpr hx.2.2, clos_fvsProof.fv_max_remove_fvs 0 _ hx.1, hg.symm,
        monotonic_gapprox_disjoint c _ [] eas g _ _ hk hmon' rfl, hk⟩
    have hn2 := hn1
    rw [← s2] at hn2
    have s3 := clos_ticksProof.semantics_remove_ticks io mx _ _ pe _ hn2 ⟨fun n => rfl, hm⟩
    have hn3 := hn2
    rw [s3] at hn3
    have s4 := clos_letopProof.semantics_let_op io mx _ _ pe _ hn3 ⟨fun n => rfl, hm⟩
    exact s4.trans (s3.symm.trans (s2.trans s1))

/- HOL4: ∀t tc n e. every_Fn_SOME [e] ⇒ every_Fn_SOME [mk_Ticks t tc n e] -/
theorem every_Fn_SOME_mk_Ticks :
    ∀ t tc n e, every_Fn_SOME [e] → every_Fn_SOME [mk_Ticks t tc n e] := by
  intro t tc n e h
  induction n generalizing tc e with
  | zero => exact h
  | succ n ih =>
    simpa [mk_Ticks] using ih (tc+1) (Tick (t § tc) e) (by simpa [every_Fn_SOME] using h)

/- HOL4: ∀t tc n e. every_Fn_vs_NONE [e] ⇒ every_Fn_vs_NONE [mk_Ticks t tc n e] -/
theorem every_Fn_vs_NONE_mk_Ticks :
    ∀ t tc n e, every_Fn_vs_NONE [e] → every_Fn_vs_NONE [mk_Ticks t tc n e] := by
  intro t tc n e h
  induction n generalizing tc e with
  | zero => exact h
  | succ n ih =>
    simpa [mk_Ticks] using ih (tc+1) (Tick (t § tc) e) (by simpa [every_Fn_vs_NONE] using h)

/- HOL4: ∀a b. val_approx_every_Fn_SOME a ∧ val_approx_every_Fn_SOME b ⇒
     val_approx_every_Fn_SOME (merge a b) -/
theorem val_approx_every_Fn_SOME_merge :
    ∀ a b, val_approx_every_Fn_SOME a ∧ val_approx_every_Fn_SOME b →
       val_approx_every_Fn_SOME (merge a b) := by
  intro a b h
  exact _root_.Aux.M10PartB.all_merge _ a b h.1 h.2

/- HOL4: val_approx_every_Fn_SOME b ∧ decide_inline a b c d = inlD_LetInline e ⇒
   every_Fn_SOME [e] -/
theorem decide_inline_every_Fn_SOME {α : Type} :
    ∀ a b (c : Option α) d e,
    val_approx_every_Fn_SOME b ∧ decide_inline a b c d = inlD_LetInline e →
     every_Fn_SOME [e] := by
  intro a b c d e h
  obtain ⟨m, s, ha⟩ := decide_inline_LetInline_IMP_Clos a b c d e h.2
  simpa [ha, val_approx_every_Fn_SOME, Aux.all] using h.1

/- HOL4: known_op op x y = (a,b) ∧
  EVERY val_approx_every_Fn_SOME x ∧
  globals_approx_every_Fn_SOME y
   ⇒ val_approx_every_Fn_SOME a ∧
     globals_approx_every_Fn_SOME b -/
theorem known_op_every_Fn_SOME :
    ∀ op x y a b,
    known_op op x y = (a, b) ∧
    EVERY val_approx_every_Fn_SOME x ∧
    globals_approx_every_Fn_SOME y
     → val_approx_every_Fn_SOME a ∧
       globals_approx_every_Fn_SOME b := by
  intro op x y a b ⟨h, hx, hy⟩
  simpa only [h] using _root_.Aux.M10PartB.all_known_op (fun e => every_Fn_SOME [e]) op x y hx hy

/- HOL4: !(xs:(num,closLang$exp) alist) n x.
   EVERY val_approx_every_Fn_SOME (clos_gen_noinline x n xs) -/
theorem clos_gen_no_inline_every_Fn_SOME :
    ∀ (xs:List (Nat × exp)) n x,
     EVERY val_approx_every_Fn_SOME (clos_gen_noinline x n xs) := by
  exact _root_.Aux.M10PartB.all_noinline _

/- HOL4: ∀a b c d.
    every_Fn_SOME b ∧ EVERY val_approx_every_Fn_SOME c ∧
    globals_approx_every_Fn_SOME d
    ⇒
    every_Fn_SOME (MAP FST (FST (known a b c d))) ∧
    EVERY val_approx_every_Fn_SOME (MAP SND (FST (known a b c d))) ∧
    globals_approx_every_Fn_SOME (SND (known a b c d)) -/
theorem known_every_Fn_SOME :
    ∀ a b c d,
      every_Fn_SOME b ∧ EVERY val_approx_every_Fn_SOME c ∧
      globals_approx_every_Fn_SOME d
      →
      every_Fn_SOME (MAP Prod.fst (Prod.fst (known a b c d))) ∧
      EVERY val_approx_every_Fn_SOME (MAP Prod.snd (Prod.fst (known a b c d))) ∧
      globals_approx_every_Fn_SOME (Prod.snd (known a b c d)) := by
  intro a b c d ⟨hb, hc, hd⟩
  have h := _root_.Aux.M10PartB.known_kept _root_.Aux.M10PartB.kept_some
    (_root_.Aux.M10PartB.all_ok _) _ a b c d rfl ((every_Fn_SOME_EVERY b).mp hb) hc hd
  exact ⟨(every_Fn_SOME_EVERY _).mpr h.1, h.2⟩

/- HOL4: ∀a b. val_approx_every_Fn_vs_NONE a ∧ val_approx_every_Fn_vs_NONE b ⇒
     val_approx_every_Fn_vs_NONE (merge a b) -/
theorem val_approx_every_Fn_vs_NONE_merge :
    ∀ a b, val_approx_every_Fn_vs_NONE a ∧ val_approx_every_Fn_vs_NONE b →
       val_approx_every_Fn_vs_NONE (merge a b) := by
  intro a b h
  exact _root_.Aux.M10PartB.all_merge _ a b h.1 h.2

/- HOL4: val_approx_every_Fn_vs_NONE b ∧ decide_inline a b c d = inlD_LetInline e ⇒
   every_Fn_vs_NONE [e] -/
theorem decide_inline_every_Fn_vs_NONE {α : Type} :
    ∀ a b (c : Option α) d e,
    val_approx_every_Fn_vs_NONE b ∧ decide_inline a b c d = inlD_LetInline e →
     every_Fn_vs_NONE [e] := by
  intro a b c d e h
  obtain ⟨m, s, ha⟩ := decide_inline_LetInline_IMP_Clos a b c d e h.2
  simpa [ha, val_approx_every_Fn_vs_NONE, Aux.all] using h.1

/- HOL4: known_op op x y = (a,b) ∧
  EVERY val_approx_every_Fn_vs_NONE x ∧
  globals_approx_every_Fn_vs_NONE y
   ⇒ val_approx_every_Fn_vs_NONE a ∧
     globals_approx_every_Fn_vs_NONE b -/
theorem known_op_every_Fn_vs_NONE :
    ∀ op x y a b,
    known_op op x y = (a, b) ∧
    EVERY val_approx_every_Fn_vs_NONE x ∧
    globals_approx_every_Fn_vs_NONE y
     → val_approx_every_Fn_vs_NONE a ∧
       globals_approx_every_Fn_vs_NONE b := by
  intro op x y a b ⟨h, hx, hy⟩
  simpa only [h] using _root_.Aux.M10PartB.all_known_op (fun e => every_Fn_vs_NONE [e]) op x y hx hy

/- HOL4: !(xs:(num,closLang$exp) alist) n x.
   EVERY val_approx_every_Fn_vs_NONE (clos_gen_noinline x n xs) -/
theorem clos_gen_no_inline_every_Fn_vs_NONE :
    ∀ (xs:List (Nat × exp)) n x,
     EVERY val_approx_every_Fn_vs_NONE (clos_gen_noinline x n xs) := by
  exact _root_.Aux.M10PartB.all_noinline _

/- HOL4: ∀a b c d.
    every_Fn_vs_NONE b ∧ EVERY val_approx_every_Fn_vs_NONE c ∧
    globals_approx_every_Fn_vs_NONE d
    ⇒
    every_Fn_vs_NONE (MAP FST (FST (known a b c d))) ∧
    EVERY val_approx_every_Fn_vs_NONE (MAP SND (FST (known a b c d))) ∧
    globals_approx_every_Fn_vs_NONE (SND (known a b c d)) -/
theorem known_every_Fn_vs_NONE :
    ∀ a b c d,
      every_Fn_vs_NONE b ∧ EVERY val_approx_every_Fn_vs_NONE c ∧
      globals_approx_every_Fn_vs_NONE d
      →
      every_Fn_vs_NONE (MAP Prod.fst (Prod.fst (known a b c d))) ∧
      EVERY val_approx_every_Fn_vs_NONE (MAP Prod.snd (Prod.fst (known a b c d))) ∧
      globals_approx_every_Fn_vs_NONE (Prod.snd (known a b c d)) := by
  intro a b c d ⟨hb, hc, hd⟩
  have h := _root_.Aux.M10PartB.known_kept _root_.Aux.M10PartB.kept_none
    (_root_.Aux.M10PartB.all_ok _) _ a b c d rfl ((every_Fn_vs_NONE_EVERY b).mp hb) hc hd
  exact ⟨(every_Fn_vs_NONE_EVERY _).mpr h.1, h.2⟩

/- HOL4: (∀n m. val_approx_no_Labels (ClosNoInline m n) ⇔ T) ∧
  (∀v8. val_approx_no_Labels (Int v8) ⇔ T) ∧ (val_approx_no_Labels Other ⇔ T) ∧
  (val_approx_no_Labels Impossible ⇔ T) -/
theorem val_approx_no_Labels_simp :
    (∀ n m, val_approx_no_Labels (ClosNoInline m n) ↔ True) ∧
    (∀ v8, val_approx_no_Labels (.Int v8) ↔ True) ∧ (val_approx_no_Labels Other ↔ True) ∧
    (val_approx_no_Labels Impossible ↔ True) := by
  simp [val_approx_no_Labels, Aux.all]

/- HOL4: val_approx_no_Labels b ∧ decide_inline a b c d = inlD_LetInline e ⇒
   no_Labels e -/
theorem decide_inline_no_Labels {α : Type} :
    ∀ a b (c : Option α) d e,
    val_approx_no_Labels b ∧ decide_inline a b c d = inlD_LetInline e →
     no_Labels e := by
  intro a b c d e h
  obtain ⟨m, s, ha⟩ := decide_inline_LetInline_IMP_Clos a b c d e h.2
  simpa [ha, val_approx_no_Labels, Aux.all] using h.1

/- HOL4: ∀a b. val_approx_no_Labels a ∧ val_approx_no_Labels b ⇒
         val_approx_no_Labels (merge a b) -/
theorem val_approx_no_Labels_merge :
    ∀ a b, val_approx_no_Labels a ∧ val_approx_no_Labels b →
           val_approx_no_Labels (merge a b) := by
  intro a b h
  exact _root_.Aux.M10PartB.all_merge _ a b h.1 h.2

/- HOL4: known_op op x y = (a,b) ∧
  EVERY val_approx_no_Labels x ∧
  globals_approx_no_Labels y
   ⇒ val_approx_no_Labels a ∧
     globals_approx_no_Labels b -/
theorem known_op_no_Labels :
    ∀ op x y a b,
    known_op op x y = (a, b) ∧
    EVERY val_approx_no_Labels x ∧
    globals_approx_no_Labels y
     → val_approx_no_Labels a ∧
       globals_approx_no_Labels b := by
  intro op x y a b ⟨h, hx, hy⟩
  simpa only [h] using _root_.Aux.M10PartB.all_known_op (no_Labels) op x y hx hy

/- HOL4: ∀t tc n e. no_Labels e ⇒ no_Labels (mk_Ticks t tc n e) -/
theorem no_Labels_mk_Ticks :
    ∀ t tc n e, no_Labels e → no_Labels (mk_Ticks t tc n e) := by
  intro t tc n e h
  induction n generalizing tc e with
  | zero => exact h
  | succ n ih =>
    simpa [mk_Ticks] using ih (tc+1) (Tick (t § tc) e) (by simpa [no_Labels] using h)

/- HOL4: !(xs:(num,closLang$exp) alist) n x.
   EVERY val_approx_no_Labels (clos_gen_noinline x n xs) -/
theorem clos_gen_no_inline_no_Labels :
    ∀ (xs:List (Nat × exp)) n x,
     EVERY val_approx_no_Labels (clos_gen_noinline x n xs) := by
  exact _root_.Aux.M10PartB.all_noinline _

end clos_knownProof

namespace Aux.M10PartB
open HOL closLang closProps clos_known clos_knownProof

theorem known_every_any_el {α : Type} (P : α → Prop) (vs : List α) (d : α)
    (hv : EVERY P vs) (hd : P d) (n : Nat) : P (misc.any_el n vs d) := by
  induction vs generalizing n with
  | nil => exact hd
  | cons v vs ih =>
    simp only [misc.any_el]
    split
    · exact hv.1
    · exact ih hv.2 _

theorem known_every_reverse {α : Type} (P : α → Prop) (xs : List α) (h : EVERY P xs) :
    EVERY P xs.reverse := by
  rw [_root_.Aux.EVERY_iff] at h ⊢
  intro x hx
  exact h x (List.mem_reverse.mp hx)

theorem known_other_env (P : exp → Prop) (n : Nat) (vs : List val_approx)
    (h : EVERY (clos_knownProof.Aux.all P) vs) :
    EVERY (clos_knownProof.Aux.all P) (List.replicate n Other ++ vs) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨True.intro, ih⟩

mutual
theorem known_one_labels (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, no_Labels b → EVERY val_approx_no_Labels vs → globals_approx_no_Labels g →
      no_Labels (recBody b vs g).1 ∧ val_approx_no_Labels (recBody b vs g).2)
    (e : exp) (vs : List val_approx) (g : G)
    (h : no_Labels e) (hv : EVERY val_approx_no_Labels vs) (hg : globals_approx_no_Labels g) :
    no_Labels (clos_known.Aux.one c recBody e vs g).1.1 ∧
      val_approx_no_Labels (clos_known.Aux.one c recBody e vs g).1.2 ∧
      globals_approx_no_Labels (clos_known.Aux.one c recBody e vs g).2 := by
  cases e <;> simp only [no_Labels] at h <;> simp only [clos_known.Aux.one]
  case Var t v =>
    exact ⟨by simp only [no_Labels], known_every_any_el _ _ Other hv True.intro v, hg⟩
  case If t x y z =>
    have hx := known_one_labels c recBody hr x vs g h.1 hv hg
    have hy := known_one_labels c recBody hr y vs _ h.2.1 hv hx.2.2
    have hz := known_one_labels c recBody hr z vs _ h.2.2 hv hy.2.2
    exact ⟨by simpa only [no_Labels] using And.intro hx.1 (And.intro hy.1 hz.1),
      val_approx_no_Labels_merge _ _ ⟨hy.2.1, hz.2.1⟩, hz.2.2⟩
  case Let t xs x =>
    have hx := known_many_labels c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h.1) hv hg
    have he := known_one_labels c recBody hr x _ _ h.2 (every_append _ _ _ hx.2.1 hv) hx.2.2
    exact ⟨by simpa only [no_Labels, ← _root_.Aux.EVERY_iff] using And.intro hx.1 he.1,
      he.2⟩
  case Raise t x =>
    have hx := known_one_labels c recBody hr x vs g h hv hg
    exact ⟨by simpa only [no_Labels] using hx.1, True.intro, hx.2.2⟩
  case Tick t x =>
    have hx := known_one_labels c recBody hr x vs g h hv hg
    exact ⟨by simpa only [no_Labels] using hx.1, hx.2⟩
  case Handle t x y =>
    have hx := known_one_labels c recBody hr x vs g h.1 hv hg
    have hy := known_one_labels c recBody hr y (Other::vs) _ h.2 ⟨True.intro, hv⟩ hx.2.2
    exact ⟨by simpa only [no_Labels] using And.intro hx.1 hy.1,
      val_approx_no_Labels_merge _ _ ⟨hx.2.1, hy.2.1⟩, hy.2.2⟩
  case Call t k l xs =>
    have hx := known_many_labels c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h) hv hg
    exact ⟨by simpa only [no_Labels, ← _root_.Aux.EVERY_iff] using hx.1, True.intro, hx.2.2⟩
  case Fn t l ws k x =>
    have hx := known_one_labels c recBody hr x _ g h (known_other_env _ k vs hv) hg
    refine ⟨by simpa only [no_Labels] using hx.1, ?_, hx.2.2⟩
    cases l with
    | none => trivial
    | some l =>
      simp only [Option.map_some, Option.getD_some, clos_approx]
      split
      · trivial
      · exact h
  case Letrec t l ws fs x =>
    have hcs : EVERY val_approx_no_Labels
        ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ vs) := by
      cases l with
      | none => exact known_other_env _ _ _ hv
      | some l => exact every_append _ _ _ (clos_gen_no_inline_no_Labels fs 0 l) hv
    have hf := known_funs_labels c recBody hr fs _ g h.1 hcs hg
    have hx := known_one_labels c recBody hr x _ g h.2 hcs hg
    exact ⟨by simpa only [no_Labels] using And.intro hf hx.1, hx.2⟩
  case Op t o xs =>
    have hx := known_many_labels c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h.2) hv hg
    have hop := known_op_no_Labels o _ _ _ _ ⟨rfl, known_every_reverse _ _ hx.2.1, hx.2.2⟩
    refine ⟨?_, hop⟩
    split
    · apply (clos_opProof.no_Labels_SmartOp _ _ _).mpr
      simpa only [no_Labels, ← _root_.Aux.EVERY_iff] using And.intro h.1 hx.1
    · simp only [no_Labels]
      exact ⟨(by intro n he; cases he), (_root_.Aux.EVERY_iff _ _).mp hx.1⟩
    · simp only [no_Labels]
      exact ⟨(by intro n he; cases he), (_root_.Aux.EVERY_iff _ _).mp hx.1⟩
  case App t l x xs =>
    have hx := known_many_labels c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h.2) hv hg
    have he := known_one_labels c recBody hr x vs _ h.1 hv hx.2.2
    split
    · exact ⟨by simpa only [no_Labels, ← _root_.Aux.EVERY_iff] using And.intro he.1 hx.1,
        True.intro, he.2.2⟩
    · exact ⟨by simpa only [no_Labels, ← _root_.Aux.EVERY_iff] using And.intro he.1 hx.1,
        True.intro, he.2.2⟩
    · rename_i b hb
      have hb' := hr b _ _ (decide_inline_no_Labels _ _ _ _ _ ⟨he.2.1, hb⟩) hx.2.1 he.2.2
      refine ⟨?_, hb'.2, he.2.2⟩
      simp only [no_Labels]
      refine ⟨?_, no_Labels_mk_Ticks _ _ _ _ hb'.1⟩
      split
      · exact (_root_.Aux.EVERY_iff _ _).mp hx.1
      · exact (_root_.Aux.EVERY_iff _ _).mp (every_append _ _ _ hx.1 ⟨he.1, True.intro⟩)
termination_by sizeOf e

theorem known_many_labels (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, no_Labels b → EVERY val_approx_no_Labels vs → globals_approx_no_Labels g →
      no_Labels (recBody b vs g).1 ∧ val_approx_no_Labels (recBody b vs g).2)
    (es : List exp) (vs : List val_approx) (g : G)
    (h : EVERY no_Labels es) (hv : EVERY val_approx_no_Labels vs) (hg : globals_approx_no_Labels g) :
    EVERY no_Labels ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) ∧
      EVERY val_approx_no_Labels ((clos_known.Aux.many c recBody es vs g).1.map Prod.snd) ∧
      globals_approx_no_Labels (clos_known.Aux.many c recBody es vs g).2 := by
  cases es with
  | nil => exact ⟨True.intro, True.intro, hg⟩
  | cons x xs =>
    have hx := known_one_labels c recBody hr x vs g h.1 hv hg
    have hs := known_many_labels c recBody hr xs vs _ h.2 hv hx.2.2
    simp only [clos_known.Aux.many, List.map_cons, EVERY]
    exact ⟨⟨hx.1, hs.1⟩, ⟨hx.2.1, hs.2.1⟩, hs.2.2⟩
termination_by sizeOf es

theorem known_funs_labels (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, no_Labels b → EVERY val_approx_no_Labels vs → globals_approx_no_Labels g →
      no_Labels (recBody b vs g).1 ∧ val_approx_no_Labels (recBody b vs g).2)
    (fs : List (Nat × exp)) (vs : List val_approx) (g : G)
    (h : ∀ p ∈ fs, no_Labels p.2) (hv : EVERY val_approx_no_Labels vs) (hg : globals_approx_no_Labels g) :
    ∀ p ∈ clos_known.Aux.funs c recBody fs vs g, no_Labels p.2 := by
  cases fs with
  | nil => simp [clos_known.Aux.funs]
  | cons p fs =>
    have hsize : sizeOf p.2 < sizeOf (p::fs) := _root_.Aux.sizeOf_lt_of_mem_snd List.mem_cons_self
    rcases hp : p with ⟨k, x⟩
    simp only [clos_known.Aux.funs, List.forall_mem_cons]
    exact ⟨(known_one_labels c recBody hr x _ g (h (k,x) (by rw [hp]; exact List.mem_cons_self))
        (known_other_env _ _ _ hv) hg).1,
      known_funs_labels c recBody hr fs vs g (fun p hp => h p (List.mem_cons_of_mem _ hp)) hv hg⟩
termination_by sizeOf fs
decreasing_by all_goals simp_all <;> omega
end

end Aux.M10PartB

namespace clos_knownProof
open HOL closLang closSem closProps backend_common backendProps clos_known
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: ∀a b c d.
    EVERY no_Labels b ∧ EVERY val_approx_no_Labels c ∧
    globals_approx_no_Labels d
    ⇒
    EVERY no_Labels (MAP FST (FST (known a b c d))) ∧
    EVERY val_approx_no_Labels (MAP SND (FST (known a b c d))) ∧
    globals_approx_no_Labels (SND (known a b c d)) -/
theorem known_no_Labels :
    ∀ a b c d,
      EVERY no_Labels b ∧ EVERY val_approx_no_Labels c ∧
      globals_approx_no_Labels d
      →
      EVERY no_Labels (MAP Prod.fst (Prod.fst (known a b c d))) ∧
      EVERY val_approx_no_Labels (MAP Prod.snd (Prod.fst (known a b c d))) ∧
      globals_approx_no_Labels (Prod.snd (known a b c d)) := by
  have hmain : ∀ k a b c d, a.inline_factor = k →
      EVERY no_Labels b → EVERY val_approx_no_Labels c → globals_approx_no_Labels d →
      EVERY no_Labels (MAP Prod.fst (known a b c d).1) ∧
      EVERY val_approx_no_Labels (MAP Prod.snd (known a b c d).1) ∧
      globals_approx_no_Labels (known a b c d).2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a b c d ha hb hc hd
      unfold known
      apply _root_.Aux.M10PartB.known_many_labels a _ ?_ b c d hb hc hd
      intro e vs g he hv hg
      split
      · exact ⟨he, True.intro⟩
      · rename_i hn
        have hdec : (dec_inline_factor a).inline_factor < k := by
          simp only [dec_inline_factor]
          omega
        have hh := ih _ hdec (dec_inline_factor a) [e] vs g rfl ⟨he, True.intro⟩ hv hg
        obtain ⟨e', apx, g', heq⟩ := known_sing (dec_inline_factor a) e vs g
        rw [heq] at hh ⊢
        exact ⟨hh.1.1, hh.2.1.1⟩
  intro a b c d ⟨hb, hc, hd⟩
  exact hmain a.inline_factor a b c d rfl hb hc hd

/- HOL4: compile (SOME c) xs = (res,ys) /\ EVERY no_Labels xs ==>
    ?c1. res = SOME c1 /\ EVERY no_Labels ys /\
         globals_approx_no_Labels c1.val_approx_spt -/
theorem compile_no_Labels :
    ∀ c xs res ys,
    compile (some c) xs = (res, ys) ∧ EVERY no_Labels xs →
      ∃ c1, res = some c1 ∧ EVERY no_Labels ys ∧
           globals_approx_no_Labels c1.val_approx_spt := by
  intro c xs res ys ⟨he, hp⟩
  have hs : EVERY no_Labels (clos_fvs.compile xs) := by
    simpa only [clos_fvs.compile, clos_fvsProof.remove_fvs_no_Labels] using hp
  have hk := known_no_Labels c (clos_fvs.compile xs) [] LN
    ⟨hs, by trivial, by intro i a h; simp [sptree.lookup] at h⟩
  simp only [compile, Prod.mk.injEq] at he
  refine ⟨_, he.1.symm, ?_, hk.2.2⟩
  rw [← he.2]
  exact (clos_letopProof.let_op_no_Labels _).mpr
    (clos_ticksProof.remove_ticks_no_Labels _ hk.1)

/- HOL4: val_approx_obeys_max_app k b ∧ decide_inline a b c d = inlD_LetInline e ⇒
   obeys_max_app k e -/
theorem decide_inline_obeys_max_app {α : Type} :
    ∀ a b (c : Option α) d e k,
    val_approx_obeys_max_app k b ∧ decide_inline a b c d = inlD_LetInline e →
     obeys_max_app k e := by
  intro a b c d e k h
  obtain ⟨m, s, ha⟩ := decide_inline_LetInline_IMP_Clos a b c d e h.2
  simpa [ha, val_approx_obeys_max_app, Aux.all] using h.1

/- HOL4: ∀a b. val_approx_obeys_max_app k a ∧ val_approx_obeys_max_app k b ⇒
         val_approx_obeys_max_app k (merge a b) -/
theorem val_approx_obeys_max_app_merge :
    ∀ k,
    ∀ a b, val_approx_obeys_max_app k a ∧ val_approx_obeys_max_app k b →
           val_approx_obeys_max_app k (merge a b) := by
  intro k a b h
  exact _root_.Aux.M10PartB.all_merge _ a b h.1 h.2

/- HOL4: known_op op x y = (a,b) ∧
  EVERY (val_approx_obeys_max_app k) x ∧
  globals_approx_obeys_max_app k y
   ⇒ val_approx_obeys_max_app k a ∧
     globals_approx_obeys_max_app k b -/
theorem known_op_obeys_max_app :
    ∀ op x y a b k,
    known_op op x y = (a, b) ∧
    EVERY (val_approx_obeys_max_app k) x ∧
    globals_approx_obeys_max_app k y
     → val_approx_obeys_max_app k a ∧
       globals_approx_obeys_max_app k b := by
  intro op x y a b k ⟨h, hx, hy⟩
  simpa only [h] using _root_.Aux.M10PartB.all_known_op (obeys_max_app k) op x y hx hy

/- HOL4: ∀t tc n e. obeys_max_app k e ⇒ obeys_max_app k (mk_Ticks t tc n e) -/
theorem obeys_max_app_mk_Ticks :
    ∀ k, ∀ t tc n e, obeys_max_app k e → obeys_max_app k (mk_Ticks t tc n e) := by
  intro k t tc n e h
  induction n generalizing tc e with
  | zero => exact h
  | succ n ih =>
    simpa [mk_Ticks] using ih (tc+1) (Tick (t § tc) e) (by simpa [obeys_max_app] using h)

/- HOL4: !(xs:(num,closLang$exp) alist) n x.
   EVERY (val_approx_obeys_max_app k) (clos_gen_noinline x n xs) -/
theorem clos_gen_no_inline_obeys_max_app :
    ∀ k,
    ∀ (xs:List (Nat × exp)) n x,
     EVERY (val_approx_obeys_max_app k) (clos_gen_noinline x n xs) := by
  intro k
  exact _root_.Aux.M10PartB.all_noinline _

/- HOL4: known c xs vs g = (ys,g') ==> LENGTH ys = LENGTH xs -/
theorem known_IMP_LENGTH :
    ∀ c xs vs g ys g', known c xs vs g = (ys, g') → LENGTH ys = LENGTH xs := by
  exact known_LENGTH_EQ_E

end clos_knownProof

namespace Aux.M10PartB
open HOL closLang closProps clos_known clos_knownProof

mutual
theorem known_one_maxapp (k : Nat) (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, obeys_max_app k b → EVERY (val_approx_obeys_max_app k) vs →
      globals_approx_obeys_max_app k g →
      obeys_max_app k (recBody b vs g).1 ∧ val_approx_obeys_max_app k (recBody b vs g).2)
    (e : exp) (vs : List val_approx) (g : G)
    (h : obeys_max_app k e) (hv : EVERY (val_approx_obeys_max_app k) vs)
    (hg : globals_approx_obeys_max_app k g) :
    obeys_max_app k (clos_known.Aux.one c recBody e vs g).1.1 ∧
      val_approx_obeys_max_app k (clos_known.Aux.one c recBody e vs g).1.2 ∧
      globals_approx_obeys_max_app k (clos_known.Aux.one c recBody e vs g).2 := by
  cases e <;> simp only [obeys_max_app] at h <;> simp only [clos_known.Aux.one]
  case Var t v =>
    exact ⟨by simp only [obeys_max_app], known_every_any_el _ _ Other hv True.intro v, hg⟩
  case If t x y z =>
    have hx := known_one_maxapp k c recBody hr x vs g h.1 hv hg
    have hy := known_one_maxapp k c recBody hr y vs _ h.2.1 hv hx.2.2
    have hz := known_one_maxapp k c recBody hr z vs _ h.2.2 hv hy.2.2
    exact ⟨by simpa only [obeys_max_app] using And.intro hx.1 (And.intro hy.1 hz.1),
      val_approx_obeys_max_app_merge k _ _ ⟨hy.2.1, hz.2.1⟩, hz.2.2⟩
  case Let t xs x =>
    have hx := known_many_maxapp k c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h.1) hv hg
    have he := known_one_maxapp k c recBody hr x _ _ h.2 (every_append _ _ _ hx.2.1 hv) hx.2.2
    exact ⟨by simpa only [obeys_max_app, ← _root_.Aux.EVERY_iff] using And.intro hx.1 he.1,
      he.2⟩
  case Raise t x =>
    have hx := known_one_maxapp k c recBody hr x vs g h hv hg
    exact ⟨by simpa only [obeys_max_app] using hx.1, True.intro, hx.2.2⟩
  case Tick t x =>
    have hx := known_one_maxapp k c recBody hr x vs g h hv hg
    exact ⟨by simpa only [obeys_max_app] using hx.1, hx.2⟩
  case Handle t x y =>
    have hx := known_one_maxapp k c recBody hr x vs g h.1 hv hg
    have hy := known_one_maxapp k c recBody hr y (Other::vs) _ h.2 ⟨True.intro, hv⟩ hx.2.2
    exact ⟨by simpa only [obeys_max_app] using And.intro hx.1 hy.1,
      val_approx_obeys_max_app_merge k _ _ ⟨hx.2.1, hy.2.1⟩, hy.2.2⟩
  case Call t ticks l xs =>
    have hx := known_many_maxapp k c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h) hv hg
    exact ⟨by simpa only [obeys_max_app, ← _root_.Aux.EVERY_iff] using hx.1, True.intro, hx.2.2⟩
  case Fn t l ws a x =>
    have hx := known_one_maxapp k c recBody hr x _ g h (known_other_env _ a vs hv) hg
    refine ⟨by simpa only [obeys_max_app] using hx.1, ?_, hx.2.2⟩
    cases l with
    | none => trivial
    | some l =>
      simp only [Option.map_some, Option.getD_some, clos_approx]
      split
      · trivial
      · exact h
  case Letrec t l ws fs x =>
    have hcs : EVERY (val_approx_obeys_max_app k)
        ((l.map fun p => clos_gen_noinline p 0 fs).getD (List.replicate fs.length Other) ++ vs) := by
      cases l with
      | none => exact known_other_env _ _ _ hv
      | some l => exact every_append _ _ _ (clos_gen_no_inline_obeys_max_app k fs 0 l) hv
    have hf := known_funs_maxapp k c recBody hr fs _ g h.1 hcs hg
    have hx := known_one_maxapp k c recBody hr x _ g h.2 hcs hg
    exact ⟨by simpa only [obeys_max_app] using And.intro hf hx.1, hx.2⟩
  case Op t o xs =>
    have hx := known_many_maxapp k c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h) hv hg
    have hop := known_op_obeys_max_app o _ _ _ _ k ⟨rfl, known_every_reverse _ _ hx.2.1, hx.2.2⟩
    refine ⟨?_, hop⟩
    split
    · exact clos_opProof.obeys_max_app_SmartOp _ _ _ _ hx.1
    · simpa only [obeys_max_app, ← _root_.Aux.EVERY_iff] using hx.1
    · simpa only [obeys_max_app, ← _root_.Aux.EVERY_iff] using hx.1
  case App t l x xs =>
    have hx := known_many_maxapp k c recBody hr xs vs g ((_root_.Aux.EVERY_iff _ _).mpr h.2.2) hv hg
    have he := known_one_maxapp k c recBody hr x vs _ h.2.1 hv hx.2.2
    have hn : LENGTH ((clos_known.Aux.many c recBody xs vs g).1.map Prod.fst) ≤ k := by
      simpa only [LENGTH, List.length_map, known_many_length] using h.1
    split
    · exact ⟨by simpa only [obeys_max_app, ← _root_.Aux.EVERY_iff] using And.intro hn (And.intro he.1 hx.1),
        True.intro, he.2.2⟩
    · exact ⟨by simpa only [obeys_max_app, ← _root_.Aux.EVERY_iff] using And.intro hn (And.intro he.1 hx.1),
        True.intro, he.2.2⟩
    · rename_i b hb
      have hb' := hr b _ _ (decide_inline_obeys_max_app _ _ _ _ _ k ⟨he.2.1, hb⟩) hx.2.1 he.2.2
      refine ⟨?_, hb'.2, he.2.2⟩
      simp only [obeys_max_app]
      refine ⟨?_, obeys_max_app_mk_Ticks _ _ _ _ _ hb'.1⟩
      split
      · exact (_root_.Aux.EVERY_iff _ _).mp hx.1
      · exact (_root_.Aux.EVERY_iff _ _).mp (every_append _ _ _ hx.1 ⟨he.1, True.intro⟩)
termination_by sizeOf e

theorem known_many_maxapp (k : Nat) (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, obeys_max_app k b → EVERY (val_approx_obeys_max_app k) vs →
      globals_approx_obeys_max_app k g →
      obeys_max_app k (recBody b vs g).1 ∧ val_approx_obeys_max_app k (recBody b vs g).2)
    (es : List exp) (vs : List val_approx) (g : G)
    (h : EVERY (obeys_max_app k) es) (hv : EVERY (val_approx_obeys_max_app k) vs)
    (hg : globals_approx_obeys_max_app k g) :
    EVERY (obeys_max_app k) ((clos_known.Aux.many c recBody es vs g).1.map Prod.fst) ∧
      EVERY (val_approx_obeys_max_app k) ((clos_known.Aux.many c recBody es vs g).1.map Prod.snd) ∧
      globals_approx_obeys_max_app k (clos_known.Aux.many c recBody es vs g).2 := by
  cases es with
  | nil => exact ⟨True.intro, True.intro, hg⟩
  | cons x xs =>
    have hx := known_one_maxapp k c recBody hr x vs g h.1 hv hg
    have hs := known_many_maxapp k c recBody hr xs vs _ h.2 hv hx.2.2
    simp only [clos_known.Aux.many, List.map_cons, EVERY]
    exact ⟨⟨hx.1, hs.1⟩, ⟨hx.2.1, hs.2.1⟩, hs.2.2⟩
termination_by sizeOf es

theorem known_funs_maxapp (k : Nat) (c : config) (recBody : clos_known.Aux.Inline)
    (hr : ∀ b vs g, obeys_max_app k b → EVERY (val_approx_obeys_max_app k) vs →
      globals_approx_obeys_max_app k g →
      obeys_max_app k (recBody b vs g).1 ∧ val_approx_obeys_max_app k (recBody b vs g).2)
    (fs : List (Nat × exp)) (vs : List val_approx) (g : G)
    (h : ∀ p ∈ fs, obeys_max_app k p.2) (hv : EVERY (val_approx_obeys_max_app k) vs)
    (hg : globals_approx_obeys_max_app k g) :
    ∀ p ∈ clos_known.Aux.funs c recBody fs vs g, obeys_max_app k p.2 := by
  cases fs with
  | nil => simp [clos_known.Aux.funs]
  | cons p fs =>
    have hsize : sizeOf p.2 < sizeOf (p::fs) := _root_.Aux.sizeOf_lt_of_mem_snd List.mem_cons_self
    rcases hp : p with ⟨a, x⟩
    simp only [clos_known.Aux.funs, List.forall_mem_cons]
    exact ⟨(known_one_maxapp k c recBody hr x _ g (h (a,x) (by rw [hp]; exact List.mem_cons_self))
        (known_other_env _ _ _ hv) hg).1,
      known_funs_maxapp k c recBody hr fs vs g (fun p hp => h p (List.mem_cons_of_mem _ hp)) hv hg⟩
termination_by sizeOf fs
decreasing_by all_goals simp_all <;> omega
end

end Aux.M10PartB

namespace clos_knownProof
open HOL closLang closSem closProps backend_common backendProps clos_known
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: ∀a b c d.
    EVERY (obeys_max_app k) b ∧ EVERY (val_approx_obeys_max_app k) c ∧
    globals_approx_obeys_max_app k d
    ⇒
    EVERY (obeys_max_app k) (MAP FST (FST (known a b c d))) ∧
    EVERY (val_approx_obeys_max_app k) (MAP SND (FST (known a b c d))) ∧
    globals_approx_obeys_max_app k (SND (known a b c d)) -/
theorem known_obeys_max_app :
    ∀ k,
    ∀ a b c d,
      EVERY (obeys_max_app k) b ∧ EVERY (val_approx_obeys_max_app k) c ∧
      globals_approx_obeys_max_app k d
      →
      EVERY (obeys_max_app k) (MAP Prod.fst (Prod.fst (known a b c d))) ∧
      EVERY (val_approx_obeys_max_app k) (MAP Prod.snd (Prod.fst (known a b c d))) ∧
      globals_approx_obeys_max_app k (Prod.snd (known a b c d)) := by
  intro k
  have hmain : ∀ j a b c d, a.inline_factor = j →
      EVERY (obeys_max_app k) b → EVERY (val_approx_obeys_max_app k) c →
      globals_approx_obeys_max_app k d →
      EVERY (obeys_max_app k) (MAP Prod.fst (known a b c d).1) ∧
      EVERY (val_approx_obeys_max_app k) (MAP Prod.snd (known a b c d).1) ∧
      globals_approx_obeys_max_app k (known a b c d).2 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro a b c d ha hb hc hd
      unfold known
      apply _root_.Aux.M10PartB.known_many_maxapp k a _ ?_ b c d hb hc hd
      intro e vs g he hv hg
      split
      · exact ⟨he, True.intro⟩
      · rename_i hn
        have hdec : (dec_inline_factor a).inline_factor < j := by
          simp only [dec_inline_factor]
          omega
        have hh := ih _ hdec (dec_inline_factor a) [e] vs g rfl ⟨he, True.intro⟩ hv hg
        obtain ⟨e', apx, g', heq⟩ := known_sing (dec_inline_factor a) e vs g
        rw [heq] at hh ⊢
        exact ⟨hh.1.1, hh.2.1.1⟩
  intro a b c d ⟨hb, hc, hd⟩
  exact hmain a.inline_factor a b c d rfl hb hc hd

/- HOL4: compile (SOME c) xs = (res,ys) /\ EVERY (obeys_max_app k) xs ==>
    ?c1. res = SOME c1 /\ EVERY (obeys_max_app k) ys /\
         globals_approx_obeys_max_app k c1.val_approx_spt -/
theorem compile_obeys_max_app :
    ∀ c xs res ys k,
    compile (some c) xs = (res, ys) ∧ EVERY (obeys_max_app k) xs →
      ∃ c1, res = some c1 ∧ EVERY (obeys_max_app k) ys ∧
           globals_approx_obeys_max_app k c1.val_approx_spt := by
  intro c xs res ys k ⟨he, hp⟩
  have hs : EVERY (obeys_max_app k) (clos_fvs.compile xs) := by
    simpa only [clos_fvs.compile, clos_fvsProof.remove_fvs_obeys_max_app] using hp
  have hk := known_obeys_max_app k c (clos_fvs.compile xs) [] LN
    ⟨hs, by trivial, by intro i a h; simp [sptree.lookup] at h⟩
  simp only [compile, Prod.mk.injEq] at he
  refine ⟨_, he.1.symm, ?_, hk.2.2⟩
  rw [← he.2]
  exact (clos_letopProof.let_op_obeys_max_app k _).mpr
    (clos_ticksProof.remove_ticks_obeys_max_app k _ hk.1)

/- HOL4: compile kc es = (kc',es') ⇒ (IS_SOME kc' <=> IS_SOME kc) -/
theorem known_compile_IS_SOME :
    ∀ kc es kc' es', compile kc es = (kc', es') → (IS_SOME kc' ↔ IS_SOME kc) := by
  intro kc es kc' es' h
  cases kc <;> simp [compile] at h <;> simp [← h.1, IS_SOME]

/- HOL4: ∀a b c d. get_code_labels (mk_Ticks a b c d) = get_code_labels d -/
theorem get_code_labels_mk_Ticks :
    ∀ a b c d, get_code_labels (mk_Ticks a b c d) = get_code_labels d := by
  intro a b c d
  induction c generalizing b d with
  | zero => rfl
  | succ c ih => simpa [mk_Ticks, get_code_labels] using ih (b+1) (Tick (a § b) d)

end clos_knownProof
