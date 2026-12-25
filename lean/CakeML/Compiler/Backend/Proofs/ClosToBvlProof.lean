import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.Proofs.ClosConstantProof
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.ClosMtiProof
import CakeML.Compiler.Backend.Proofs.ClosNumberProof
import CakeML.Compiler.Backend.Proofs.ClosKnownProof
import CakeML.Compiler.Backend.Proofs.ClosAnnotateProof
import CakeML.Compiler.Backend.Proofs.ClosCallProof
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.RichListSublist
import CakeML.Aux.M3PartA.Unification

open Classical
noncomputable section
namespace Aux.M10PartA
open HOL
variable {α β : Type}

theorem snoc (x : α) (l : List α) : SNOC x l = l ++ [x] := by
  induction l <;> simp_all [SNOC]

theorem gen (f : Nat → α) (n : Nat) : GENLIST f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST, snoc, ih, List.range_succ, List.map_append]; rfl

theorem genCons (f : Nat → α) (n : Nat) :
    GENLIST f (n+1) = f 0 :: GENLIST (fun i => f (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST, ih, SNOC]; rfl

theorem el [Nonempty α] (l : List α) (i : Nat) (h : i < l.length) : EL i l = l[i] := by
  induction i generalizing l with
  | zero => cases l with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons => rfl
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons a l => exact ih l (Nat.lt_of_succ_lt_succ h)

theorem pref (l r : List α) : isPREFIX l r ↔ ∃ t, r = l ++ t := by
  induction l generalizing r with
  | nil => simp [isPREFIX]
  | cons a l ih => cases r <;> simp [isPREFIX, ih, eq_comm]

theorem sub (l r : List α) : IS_SUBLIST l r ↔ ∃ p t, l = p ++ r ++ t := by
  induction l with
  | nil => cases r <;> simp [IS_SUBLIST]
  | cons a l ih =>
    cases r with
    | nil => exact ⟨fun _ => ⟨[], a::l, rfl⟩, fun _ => trivial⟩
    | cons b r =>
      rw [IS_SUBLIST, pref, ih]
      constructor
      · rintro (⟨rfl,t,rfl⟩ | ⟨p,t,rfl⟩)
        · exact ⟨[],t,rfl⟩
        · exact ⟨a::p,t,rfl⟩
      · rintro ⟨_ | ⟨x,p⟩,t,h⟩
        · cases List.cons.inj h with
          | intro h₁ h₂ => exact .inl ⟨h₁,t,h₂⟩
        · exact .inr ⟨p,t,(List.cons.inj h).2⟩

theorem flat (l : List (List α)) : FLAT l = l.flatten := by
  induction l <;> simp_all [FLAT]

theorem sum (l : List Nat) : SUM l = l.sum := by
  induction l <;> simp_all [SUM]

theorem genAdd (f : Nat → α) (x y : Nat) :
    GENLIST f (x+y) = GENLIST f x ++ GENLIST (fun i => f (i+x)) y := by
  induction y with
  | zero => simp [GENLIST]
  | succ y ih =>
    rw [← Nat.add_assoc, GENLIST, snoc, ih, GENLIST, snoc,
      List.append_assoc, Nat.add_comm x y]
end Aux.M10PartA

namespace clos_to_bvlProof
open Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl
set_option maxHeartbeats 4000000

abbrev B := bvlSem.v
abbrev C := closSem.v
abbrev Refs := fmap Nat (bvlSem.ref B)
abbrev Code (α : Type) := spt (Nat × bvl.exp × α)
abbrev SCode (α : Type) := fmap Nat (Nat × exp × α)
abbrev Fns := List (Nat × exp)
abbrev Ps := List ((Nat × exp) × Nat)
abbrev Env := List C × List B

/- HOL4: Definition global_table_def:
  global_table max_app =
    Block tuple_tag
      (GENLIST (\tot. Block tuple_tag (GENLIST
        (\prev. CodePtr (partial_app_fn_location max_app tot prev)) tot)) max_app) -/
def global_table (m : Nat) : B :=
  .Block tuple_tag (GENLIST (fun t => bvlSem.Block tuple_tag
    (GENLIST (fun p => bvlSem.CodePtr (partial_app_fn_location m t p)) t)) m)
/- HOL4: Inductive unpack_closure:
  (total_args ≥ 0
   ⇒
   unpack_closure (Block closure_tag (CodePtr l :: Number total_args :: fvs))
         ([], Num total_args, Block closure_tag (CodePtr l :: Number total_args :: fvs))) ∧
  (prev_args ≠ [] ∧
   rem_args ≥ 0
   ⇒
   unpack_closure (Block partial_app_tag (CodePtr l :: Number rem_args :: clo :: prev_args))
         (prev_args, Num rem_args + LENGTH prev_args, clo)) -/
inductive unpack_closure : B → List B × Nat × B → Prop where
  | full (l xs) {n : Int} : n ≥ 0 →
      unpack_closure (.Block closure_tag (.CodePtr l::.Number n::xs))
        ([],Num n,.Block closure_tag (.CodePtr l::.Number n::xs))
  | part (l x) {xs : List B} {n : Int} : xs ≠ [] → n ≥ 0 →
      unpack_closure (.Block partial_app_tag (.CodePtr l::.Number n::x::xs)) (xs,Num n + xs.length,x)
/- HOL4: Definition code_installed_def:
  code_installed aux code =
    EVERY (\(n,num_args,exp). ?md. lookup n code = SOME (num_args,exp,md)) aux -/
def code_installed {α β γ : Type} (a : List (Nat × α × β)) (code : spt (α × β × γ)) :=
  EVERY (fun (n,k,e) => ∃ md, sptree.lookup n code = some (k,e,md)) a
/- HOL4: Definition closure_code_installed_def:
  closure_code_installed max_app code exps_ps (env:closSem$v list) =
    EVERY (\((n,exp),p).
      n ≤ max_app ∧
      n ≠ 0 ∧
      ?aux c aux1.
        (compile_exps max_app [exp] aux = ([c],aux1)) /\
        (?md. lookup p code =
           SOME (n+1,SND (code_for_recc_case (LENGTH env + LENGTH exps_ps) n c),
                 md)) /\
        code_installed aux1 code) exps_ps -/
def closure_code_installed {α : Type} (m : Nat) (code : Code α) (ps : Ps) (env : List C) :=
  EVERY (fun ((n,e),p) => n ≤ m ∧ n ≠ 0 ∧ ∃ a c b,
    compile_exps m [e] a = ([c],b) ∧
    (∃ md, sptree.lookup p code = some (n+1,(code_for_recc_case (env.length+ps.length) n c).2,md)) ∧
    code_installed b code) ps
/- HOL4: Inductive cl_rel:
  ( num_args ≤ max_app ∧
    num_args ≠ 0 ∧
    every_Fn_SOME [x] ∧
    every_Fn_vs_SOME [x] ∧
    (compile_exps max_app [x] aux = ([c],aux1)) /\
    code_installed aux1 code /\
    (?md. lookup (p + (num_stubs max_app)) code =
      SOME (num_args + 1:num,Let (GENLIST Var num_args++free_let (Var num_args) (LENGTH env)) c,md))
   ⇒
   cl_rel max_app fs refs code
          (env,ys)
          (Closure (SOME p) [] env num_args x)
          (Block closure_tag (CodePtr (p + (num_stubs max_app)) :: Number (&(num_args-1)) :: ys))) ∧
  ( num_args ≤ max_app ∧
    num_args ≠ 0 ∧
    every_Fn_SOME [x] ∧
    every_Fn_vs_SOME [x] ∧
    compile_exps max_app [x] aux = ([c],aux1) /\
    code_installed aux1 code /\
    (?md. lookup (p + (num_stubs max_app)) code =
      SOME (num_args + 1:num,Let (GENLIST Var (num_args+1)++free_let (Var num_args) (LENGTH env)) c,md))
    ⇒
    cl_rel max_app fs refs code (env,ys)
           (Recclosure (SOME p) [] env [(num_args, x)] 0)
           (Block closure_tag (CodePtr (p + (num_stubs max_app)) :: Number (&(num_args-1)) :: ys)))
    /\
    ((exps = MAP FST exps_ps) /\
     (ps = MAP SND exps_ps) /\ (ps = GENLIST (\n. loc + (num_stubs max_app) + 2*n) (LENGTH exps_ps)) /\
     (rs = MAP (\((n,e),p). Block closure_tag [CodePtr p; Number (&(n-1)); RefPtr T r]) exps_ps) /\
     ~(r IN fs) /\
     (FLOOKUP refs r = SOME (ValueArray (rs ++ ys))) /\
     1 < LENGTH exps /\ k < LENGTH exps /\
     every_Fn_SOME (MAP SND exps) ∧
     every_Fn_vs_SOME (MAP SND exps) ∧
     closure_code_installed max_app code exps_ps env ==>
     cl_rel max_app fs refs code (env,ys) (Recclosure (SOME loc) [] env exps k) (EL k rs)) -/
inductive cl_rel {α : Type} (m : Nat) (fs : set Nat) (rs : Refs) (code : Code α) : Env → C → B → Prop where
  | closure {n x a c b} (p : Nat) (env : List C) (ys : List B) :
      n ≤ m → n ≠ 0 → every_Fn_SOME [x] → every_Fn_vs_SOME [x] →
      compile_exps m [x] a = ([c],b) → code_installed b code →
      (∃ md, sptree.lookup (p+num_stubs m) code =
        some (n+1,bvl.Let (GENLIST bvl.Var n ++ free_let (bvl.Var n) env.length) c,md)) →
      cl_rel m fs rs code (env,ys) (.Closure (some p) [] env n x)
        (.Block closure_tag (.CodePtr (p+num_stubs m)::.Number (Int.ofNat (n-1))::ys))
  | single {n x a c b} (p : Nat) (env : List C) (ys : List B) :
      n ≤ m → n ≠ 0 → every_Fn_SOME [x] → every_Fn_vs_SOME [x] →
      compile_exps m [x] a = ([c],b) → code_installed b code →
      (∃ md, sptree.lookup (p+num_stubs m) code =
        some (n+1,bvl.Let (GENLIST bvl.Var (n+1) ++ free_let (bvl.Var n) env.length) c,md)) →
      cl_rel m fs rs code (env,ys) (.Recclosure (some p) [] env [(n,x)] 0)
        (.Block closure_tag (.CodePtr (p+num_stubs m)::.Number (Int.ofNat (n-1))::ys))
  | group (ps : Ps) (l r k : Nat) (env : List C) (ys : List B) (xs : Fns) (bs : List B) :
      xs = ps.map Prod.fst → ps.map Prod.snd = GENLIST (fun n => l+num_stubs m+2*n) ps.length →
      bs = ps.map (fun ((n,_),p) => bvlSem.Block closure_tag [.CodePtr p,.Number (Int.ofNat (n-1)),.RefPtr True r]) →
      r ∉ fs → FLOOKUP rs r = some (.ValueArray (bs++ys)) →
      1 < xs.length → k < xs.length → every_Fn_SOME (xs.map Prod.snd) → every_Fn_vs_SOME (xs.map Prod.snd) →
      closure_code_installed m code ps env →
      cl_rel m fs rs code (env,ys) (.Recclosure (some l) [] env xs k) (EL k bs)
/- HOL4: Definition add_args_def:
  (add_args (Closure loc_opt args env num_args exp : closSem$v) args' =
    SOME (Closure loc_opt (args'++args) env num_args exp)) ∧
  (add_args (Recclosure loc_opt args env funs i : closSem$v) args' =
    SOME (Recclosure loc_opt (args'++args) env funs i)) ∧
  (add_args _ _ = NONE) -/
def add_args : C → List C → Option C
  | .Closure l a e n x,b => some (.Closure l (b++a) e n x)
  | .Recclosure l a e u i,b => some (.Recclosure l (b++a) e u i)
  | _,_ => none
/- HOL4: Definition get_num_args_def:
  (get_num_args (Closure loc_opt args env num_args exp : closSem$v) =
    SOME num_args) ∧
  (get_num_args (Recclosure loc_opt args env funs i : closSem$v) =
    SOME (FST (EL i funs))) ∧
  (get_num_args _ = NONE) -/
def get_num_args : C → Option Nat
  | .Closure _ _ _ n _ => some n
  | .Recclosure _ _ _ u i => some (EL i u).1
  | _ => none

mutual
/- HOL4: Inductive v_rel:
  (v_rel max_app f refs code (Number n) (Number n))
  /\
  (v_rel max_app f refs code (Word64 w) (Word64 w))
  /\
  (EVERY2 (v_rel max_app f refs code) xs (ys:bvlSem$v list) ==>
   v_rel max_app f refs code (Block t xs) (Block (clos_tag_shift t) ys))
  /\
  (FLOOKUP refs p = SOME (ByteArray T bs) /\ p ∉ FRANGE f ==>
   v_rel max_app f refs code (ByteVector bs) (RefPtr T p))
  /\
  ((FLOOKUP f r1 = SOME r2) ==>
   v_rel max_app f refs code (RefPtr b r1) (RefPtr b r2))
  /\
  (EVERY2 (v_rel max_app f refs code) env fvs ∧
   cl_rel max_app (FRANGE f) refs code (env,fvs) cl (Block closure_tag (CodePtr p :: Number n :: ys))
   ⇒
   v_rel max_app f refs code cl (Block closure_tag (CodePtr p :: Number n :: ys)))
  /\
  (EVERY2 (v_rel max_app f refs code) env fvs /\
   EVERY2 (v_rel max_app f refs code) arg_env ys ∧
   arg_env ≠ [] ∧
   LENGTH arg_env < num_args ∧
   (?md. lookup (partial_app_fn_location max_app (num_args - 1) (LENGTH ys - 1)) code =
     SOME (num_args - LENGTH arg_env + 1, generate_partial_app_closure_fn (num_args-1) (LENGTH ys - 1),md)) ∧
   add_args cl arg_env = SOME cl_app ∧
   get_num_args cl = SOME num_args ∧
   cl_rel max_app (FRANGE f) refs code (env,fvs) cl cl'
   ⇒
   v_rel max_app f refs code cl_app
                       (Block partial_app_tag
                              (CodePtr (partial_app_fn_location max_app (num_args - 1) (LENGTH ys - 1)) ::
                               Number (&(num_args - 1 - LENGTH arg_env)) :: cl' :: ys))) -/
inductive v_rel {α : Type} (m : Nat) (f : fmap Nat Nat) (rs : Refs) (code : Code α) : C → B → Prop where
  | num (n) : v_rel m f rs code (.Number n) (.Number n)
  | word (w) : v_rel m f rs code (.Word64 w) (.Word64 w)
  | block (t) {xs ys} : Aux.vs m f rs code xs ys → v_rel m f rs code (.Block t xs) (.Block (clos_tag_shift t) ys)
  | bytes {p bs} : FLOOKUP rs p = some (.ByteArray True bs) → p ∉ FRANGE f →
      v_rel m f rs code (.ByteVector bs) (.RefPtr True p)
  | ptr (b) {i j} : FLOOKUP f i = some j → v_rel m f rs code (.RefPtr b i) (.RefPtr b j)
  | closure {env vs x p n ys} : Aux.vs m f rs code env vs →
      cl_rel m (FRANGE f) rs code (env,vs) x (.Block closure_tag (.CodePtr p::.Number n::ys)) →
      v_rel m f rs code x (.Block closure_tag (.CodePtr p::.Number n::ys))
  | part {env vs x y z n} {args : List C} {ys : List B} :
      Aux.vs m f rs code env vs → Aux.vs m f rs code args ys → args ≠ [] → args.length < n →
      (∃ md, sptree.lookup (partial_app_fn_location m (n-1) (ys.length-1)) code =
        some (n-args.length+1,generate_partial_app_closure_fn (n-1) (ys.length-1),md)) →
      add_args x args = some z → get_num_args x = some n → cl_rel m (FRANGE f) rs code (env,vs) x y →
      v_rel m f rs code z (.Block partial_app_tag
        (.CodePtr (partial_app_fn_location m (n-1) (ys.length-1))::.Number (Int.ofNat (n-1-args.length))::y::ys))
/- HOL4: EVERY2 (v_rel max_app f refs code) xs ys -/
inductive Aux.vs {α : Type} (m : Nat) (f : fmap Nat Nat) (rs : Refs) (code : Code α) : List C → List B → Prop where
  | nil : Aux.vs m f rs code [] []
  | cons {x y xs ys} : v_rel m f rs code x y → Aux.vs m f rs code xs ys → Aux.vs m f rs code (x::xs) (y::ys)
end
/- HOL4: Definition env_rel_def:
  (env_rel max_app f refs code [] [] = T) /\
  (env_rel max_app f refs code [] ys = T) /\   (* bvl env allowed to contain extra stuff *)
  (env_rel max_app f refs code (x::xs) [] = F) /\
  (env_rel max_app f refs code (x::xs) (y::ys) <=>
     v_rel max_app f refs code x y /\ env_rel max_app f refs code xs ys) -/
def env_rel {α : Type} (m : Nat) (f : fmap Nat Nat) (rs : Refs) (code : Code α) : List C → List B → Prop
  | [],_ => True
  | _::_,[] => False
  | x::xs,y::ys => v_rel m f rs code x y ∧ env_rel m f rs code xs ys
/- HOL4: Definition nth_code_def:
  nth_code t_co 0 = LN /\
  nth_code t_co (SUC n) =
    union (fromAList (SND (t_co 0))) (nth_code (shift_seq 1 t_co) n) -/
def nth_code {α β : Type} (co : Nat → α × List (Nat × β)) : Nat → spt β
  | 0 => LN
  | n+1 => sptree.union (sptree.fromAList (co 0).2) (nth_code (misc.shift_seq 1 co) n)
/- HOL4: Definition compile_oracle_inv_def:
  compile_oracle_inv max_app s_code s_cc s_co t_code t_cc t_co ⇔
     s_cc = pure_cc (compile_inc max_app) t_cc ∧
     t_co = pure_co (compile_inc max_app) ∘ s_co ∧
     (!n cfg ps. t_co n = (cfg,ps) ==> ALL_DISTINCT (MAP FST ps)) /\
     (!n. DISJOINT (domain (union t_code (nth_code t_co n)))
            (set (MAP FST (SND (t_co n))))) /\
     !n cfg e ps.
       s_co n = (cfg,e,ps) ==>
       every_Fn_SOME e ∧ every_Fn_vs_SOME e /\
       EVERY (λp. every_Fn_SOME [FST (SND (SND p))]) ps /\
       EVERY (λp. every_Fn_vs_SOME [FST (SND (SND p))]) ps -/
def compile_oracle_inv {α β γ δ : Type} (m : Nat) (_sc : α) (cc : β → clos_prog → γ) (co : closSem.clos_co δ)
    (tc : bvlSem.Code) (cc' : β → bvlSem.Prog → γ) (co' : bvlSem.CO δ) :=
  cc = pure_cc (compile_inc m) cc' ∧ co' = pure_co (compile_inc m) ∘ co ∧
  (∀ n cfg ps, co' n = (cfg,ps) → ALL_DISTINCT (ps.map Prod.fst)) ∧
  (∀ n, DISJOINT (sptree.domain (sptree.union tc (nth_code co' n))) (LIST_TO_SET ((co' n).2.map Prod.fst))) ∧
  ∀ n cfg e ps, co n = (cfg,e,ps) → every_Fn_SOME e ∧ every_Fn_vs_SOME e ∧
    EVERY (fun p => every_Fn_SOME [p.2.2.1]) ps ∧ EVERY (fun p => every_Fn_vs_SOME [p.2.2.1]) ps
/- HOL4: Definition ref_rel_def[simp]:
  (ref_rel R (closSem$ValueArray vs) (bvlSem$ValueArray ws) ⇔ LIST_REL R vs ws) ∧
  (ref_rel R (closSem$Thunk m1 v) (bvlSem$Thunk m2 w) ⇔ m1 = m2 ∧ R v w) ∧
  (ref_rel R (ByteArray as) (ByteArray g bs) ⇔ ~g ∧ as = bs) ∧
  (ref_rel _ _ _ = F) -/
def ref_rel {α β : Type} (R : α → β → Prop) : closSem.ref α → bvlSem.ref β → Prop
  | .ValueArray xs,.ValueArray ys => LIST_REL R xs ys
  | .Thunk m x,.Thunk n y => m = n ∧ R x y
  | .ByteArray xs,.ByteArray b ys => ¬b ∧ xs = ys
  | _,_ => False

/- HOL4: Definition init_code_def:
  init_code code1 code2 max_app <=>
    max_app ≤ max_app_limit ∧
    (∀n.
       n < max_app ⇒
       ∃md. lookup (generic_app_fn_location n) code2 =
       SOME (n + 2,generate_generic_app max_app n,md)) ∧
    (∀tot prev.
       tot < max_app ∧ prev < tot ⇒
       ∃md. lookup (partial_app_fn_location max_app tot prev) code2 =
       SOME (tot + 1 − prev,generate_partial_app_closure_fn tot prev,md)) ∧
    ∀name arity c md.
      FLOOKUP code1 name = SOME (arity,c,md) ⇒
      ∃aux1 c2 aux2 md2.
        compile_exps max_app [c] aux1 = ([c2],aux2) ∧
        lookup (name + num_stubs max_app) code2 = SOME (arity,c2,md2) ∧
        code_installed aux2 code2 -/
def init_code {α β : Type} (sc : SCode α) (tc : Code β) (m : Nat) :=
  m ≤ max_app_limit ∧
  (∀ n, n < m → ∃ md, sptree.lookup (generic_app_fn_location n) tc = some (n+2,generate_generic_app m n,md)) ∧
  (∀ t p, t < m ∧ p < t → ∃ md, sptree.lookup (partial_app_fn_location m t p) tc =
    some (t+1-p,generate_partial_app_closure_fn t p,md)) ∧
  ∀ l n x md, FLOOKUP sc l = some (n,x,md) → ∃ a y b md',
    compile_exps m [x] a = ([y],b) ∧ sptree.lookup (l+num_stubs m) tc = some (n,y,md') ∧ code_installed b tc
/- HOL4: Definition state_rel_def:
  state_rel f (s:('c,'ffi) closSem$state) (t:('c,'ffi) bvlSem$state) <=>
    (s.ffi = t.ffi) /\
    LIST_REL (OPTREL (v_rel s.max_app f t.refs t.code)) s.globals (DROP num_added_globals t.globals) /\
    get_global 0 t.globals = SOME (SOME (global_table s.max_app)) ∧
    INJ ($' f) (FDOM f) (FRANGE f) /\
    (∀x y bs. FLOOKUP f x = SOME y ⇒ FLOOKUP t.refs y ≠ SOME (ByteArray T bs)) /\
    (FDOM f = FDOM s.refs) /\
    (FRANGE f SUBSET FDOM t.refs) /\
    (!n x. (FLOOKUP s.refs n = SOME x) ==>
           ?y m. (FLOOKUP f n = SOME m) /\
                 (FLOOKUP t.refs m = SOME y) /\
                 ref_rel (v_rel s.max_app f t.refs t.code) x y) /\
    s.max_app ≤ max_app_limit ∧
    (!n. n < s.max_app ⇒
         ?md. lookup (generic_app_fn_location n) t.code =
                SOME (n + 2, generate_generic_app s.max_app n, md)) ∧
    (!tot n. tot < s.max_app ∧ n < tot ⇒
      ?md. lookup (partial_app_fn_location s.max_app tot n) t.code =
             SOME (tot - n + 1, generate_partial_app_closure_fn tot n, md)) ∧
    (?md. lookup (num_stubs s.max_app - 2) t.code =
            SOME (2,force_thunk_code,md)) ∧
    compile_oracle_inv s.max_app s.code s.compile s.compile_oracle
                                 t.code t.compile t.compile_oracle ∧
    (!name arity c md.
      (FLOOKUP s.code name = SOME (arity,c,md)) ==>
      ?aux1 c2 aux2 md2.
        (compile_exps s.max_app [c] aux1 = ([c2],aux2)) /\
        (lookup (name + (num_stubs s.max_app)) t.code = SOME (arity,c2,md2)) /\
        code_installed aux2 t.code) /\
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (f : fmap Nat Nat) (s : closSem.state κ φ) (t : bvlSem.state κ φ) :=
  let R := v_rel s.max_app f t.refs t.code
  s.ffi = t.ffi ∧ LIST_REL (OPTREL R) s.globals (t.globals.drop num_added_globals) ∧
  closSem.get_global 0 t.globals = some (some (global_table s.max_app)) ∧
  INJ (FAPPLY f) (FDOM f) (FRANGE f) ∧
  (∀ x y bs, FLOOKUP f x = some y → FLOOKUP t.refs y ≠ some (.ByteArray True bs)) ∧
  FDOM f = FDOM s.refs ∧ SUBSET (FRANGE f) (FDOM t.refs) ∧
  (∀ n x, FLOOKUP s.refs n = some x → ∃ y i, FLOOKUP f n = some i ∧ FLOOKUP t.refs i = some y ∧ ref_rel R x y) ∧
  init_code s.code t.code s.max_app ∧
  (∃ md, sptree.lookup (num_stubs s.max_app-2) t.code = some (2,force_thunk_code,md)) ∧
  compile_oracle_inv s.max_app s.code s.compile s.compile_oracle t.code t.compile t.compile_oracle ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle
/- HOL4: Definition eq_res_def[simp]:
  eq_res (Eq_val b) = Rval [bvlSem$Boolv b] ∧
  eq_res _ = Rerr (Rabort Rtype_error) -/
def eq_res {α : Type} : semanticPrimitives.eq_result → semanticPrimitives.result (List B) α
  | .Eq_val b => .Rval [bvlSem.Boolv b]
  | _ => .Rerr (.Rabort .Rtype_error)
/- HOL4: Definition num_remaining_args_def:
  (num_remaining_args (Closure loc_opt args env num_args exp : closSem$v) =
    SOME (num_args - LENGTH args)) ∧
  (num_remaining_args (Recclosure loc_opt args env funs i : closSem$v) =
    SOME (FST (EL i funs) - LENGTH args)) ∧
  (num_remaining_args _ = NONE) -/
def num_remaining_args : C → Option Nat
  | .Closure _ a _ n _ => some (n-a.length)
  | .Recclosure _ a _ u i => some ((EL i u).1-a.length)
  | _ => none
/- HOL4: Definition get_loc_def:
  (get_loc (Closure (SOME loc) args env num_args exp) = SOME loc) ∧
  (get_loc (Recclosure (SOME loc) args env fns i) = SOME (loc + 2*i)) ∧
  (get_loc _ = NONE) -/
def get_loc : C → Option Nat
  | .Closure l .. => l
  | .Recclosure l _ _ _ i => l.map (fun p => p+2*i)
  | _ => none
/- HOL4: Definition get_old_args_def:
  (get_old_args (Closure loc args env num_args exp) = SOME args) ∧
  (get_old_args (Recclosure loc args env fns i) = SOME args) ∧
  (get_old_args _ = NONE) -/
def get_old_args : C → Option (List C)
  | .Closure _ a .. | .Recclosure _ a .. => some a
  | _ => none
/- HOL4: Definition get_cl_env_def:
  (get_cl_env (Closure loc args env num_args exp) = SOME env) ∧
  (get_cl_env (Recclosure loc args env fns i) = SOME env) ∧
  (get_cl_env _ = NONE) -/
def get_cl_env : C → Option (List C)
  | .Closure _ _ e .. | .Recclosure _ _ e .. => some e
  | _ => none
/- HOL4: Definition check_loc'_def:
  (check_loc' NONE loc num_params num_args so_far ⇔  T) ∧
  (check_loc' (SOME p) loc num_params num_args so_far ⇔
    (num_params = num_args) ∧ (so_far = 0:num) ∧ (SOME p = loc)) -/
def check_loc' {α β : Type} (p l : Option α) (n a : β) (k : Nat) :=
  p = none ∨ (n = a ∧ k = 0 ∧ p = l)
/- HOL4: Definition dest_closure'_def:
  dest_closure' loc_opt f args =
    case f of
    | Closure loc arg_env clo_env num_args exp =>
        if check_loc' loc_opt loc num_args (LENGTH args) (LENGTH arg_env) ∧ LENGTH arg_env < num_args then
          if ¬(LENGTH args + LENGTH arg_env < num_args) then
            SOME (Full_app exp
                           (REVERSE (TAKE (num_args - LENGTH arg_env) (REVERSE args))++
                            arg_env++clo_env)
                           (REVERSE (DROP (num_args - LENGTH arg_env) (REVERSE args))))
          else
            SOME (Partial_app (Closure loc (args++arg_env) clo_env num_args exp))
        else
          NONE
    | Recclosure loc arg_env clo_env fns i =>
        let (num_args,exp) = EL i fns in
          if LENGTH fns <= i \/
             ~(check_loc' loc_opt (OPTION_MAP ($+ (2 *i)) loc) num_args (LENGTH args) (LENGTH arg_env)) ∨
             ¬(LENGTH arg_env < num_args) then NONE else
            let rs = GENLIST (Recclosure loc [] clo_env fns) (LENGTH fns) in
              if ¬(LENGTH args + LENGTH arg_env < num_args) then
                SOME (Full_app exp
                               (REVERSE (TAKE (num_args - LENGTH arg_env) (REVERSE args))++
                                arg_env++rs++clo_env)
                               (REVERSE (DROP (num_args - LENGTH arg_env) (REVERSE args))))
              else
                SOME (Partial_app (Recclosure loc (args++arg_env) clo_env fns i))
    | _ => NONE -/
def dest_closure' (p : Option Nat) (f : C) (args : List C) : Option closSem.app_kind :=
  let finish := fun (n : Nat) (x : exp) (a e : List C) (y : C) =>
    if ¬ args.length + a.length < n then
      some (closSem.Full_app x ((args.reverse.take (n-a.length)).reverse++a++e) (args.reverse.drop (n-a.length)).reverse)
    else some (closSem.Partial_app y)
  match f with
  | .Closure l a e n x =>
    if check_loc' p l n args.length a.length ∧ a.length < n then
      finish n x a e (.Closure l (args++a) e n x)
    else none
  | .Recclosure l a e u i =>
    let (n,x) := EL i u
    if u.length ≤ i ∨ ¬check_loc' p (l.map (fun j => 2*i+j)) n args.length a.length ∨ ¬a.length < n then none
    else finish n x a (GENLIST (closSem.Recclosure l [] e u) u.length ++ e) (.Recclosure l (args++a) e u i)
  | _ => none
/- HOL4: Definition clos_init_def:
  clos_init max_app s ⇔
  s.globals = [] ∧ s.refs = FEMPTY ∧ s.code = FEMPTY ∧ s.max_app = max_app -/
def clos_init {κ φ : Type} (m : Nat) (s : closSem.state κ φ) :=
  s.globals = [] ∧ s.refs = FEMPTY ∧ s.code = FEMPTY ∧ s.max_app = m
/- HOL4: Definition eval_sim_def:
  eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 start rel =
    !k res1 s2.
      evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k) = (res1,s2) /\
      res1 <> Rerr (Rabort Rtype_error) /\
      rel code1 co1 cc1 es1 code2 co2 cc2 start ==>
      ?ck res2 t2.
        bvlSem$evaluate ([Call 0 (SOME start) []],[],
          initial_state ffi code2 co2 cc2 pe (k+ck)) = (res2,t2) /\
        result_rel (\x y. T) (\x y. T) res1 res2 /\ s2.ffi = t2.ffi -/
def eval_sim {κ δ φ : Type} (io : ffi.ffi_state φ) (m : Nat) (pe : Nat → Nat → Prop)
    (sc : SCode metadata) (co : closSem.clos_co κ) (cc : clos_cc κ) (es : List exp)
    (tc : bvlSem.Code) (co' : bvlSem.CO δ) (cc' : bvlSem.CC δ) (start : Nat)
    (rel : SCode metadata → closSem.clos_co κ → clos_cc κ → List exp →
      bvlSem.Code → bvlSem.CO δ → bvlSem.CC δ → Nat → Prop) :=
  ∀ k r s, closSem.evaluate (es,[],closSem.initial_state io m sc co cc pe k) = (r,s) ∧
    r ≠ .Rerr (.Rabort .Rtype_error) ∧ rel sc co cc es tc co' cc' start →
    ∃ ck q t, bvlSem.evaluate ([.Call 0 (some start) []],[],bvlSem.initial_state io tc co' cc' pe (k+ck)) = (q,t) ∧
      semanticPrimitivesProps.result_rel (fun _ _ => True) (fun _ _ => True) r q ∧ s.ffi = t.ffi
/- HOL4: Definition chain_installed_def:
  chain_installed start (es:closLang$exp list) code ⇔
    (∀i. i < LENGTH es ⇒ closSem$find_code (start + i) ([]:closSem$v list) code =
         SOME ([], if i + 1 < LENGTH es
                     then Let None [EL i es] (Call None 0 (start + i + 1) [])
                     else EL i es)) -/
def chain_installed {α : Type} (start : Nat) (es : List exp) (code : SCode α) :=
  ∀ i, i < es.length → closSem.find_code (start+i) ([] : List C) code =
    some ([],if i+1 < es.length then Let .None [EL i es] (Call .None 0 (start+i+1) []) else EL i es)
/- HOL4: Overload code_loc' = λe. code_locs [e] -/
abbrev code_loc' (e : exp) := code_locs [e]
abbrev Conf (κ : Type) := Nat × spt clos_known.val_approx × num_set × κ
/- HOL4: Definition compile_common_inc_def:
  compile_common_inc c cc =
  (pure_cc (cond_mti_compile_inc c.do_mti c.max_app)
    (state_cc (ignore_table clos_number$compile_inc)
      (clos_knownProof$known_cc c.known_conf
        (state_cc (cond_call_compile_inc c.do_call)
          (pure_cc clos_annotate$compile_inc cc))))) -/
def compile_common_inc {κ : Type} (c : config) (cc : clos_cc κ) : clos_cc (Conf κ) :=
  pure_cc (clos_mti.cond_mti_compile_inc c.do_mti c.max_app)
    (state_cc (clos_number.ignore_table clos_number.compile_inc)
      (clos_knownProof.known_cc c.known_conf
        (state_cc (clos_call.cond_call_compile_inc c.do_call) (pure_cc clos_annotate.compile_inc cc))))
/- HOL4: Definition clos_state_cc_def:
  clos_state_cc inc (cc : 'b clos_cc) = (state_cc inc cc : ('a # 'b) clos_cc) -/
def clos_state_cc {α β : Type} (inc : α → clos_prog → α × clos_prog) (cc : clos_cc β) : clos_cc (α × β) :=
  state_cc inc cc
/- HOL4: Definition compile_inc_post_kcompile_def:
  compile_inc_post_kcompile c exps = compile c.known_conf
    (SND (renumber_code_locs_list
        (make_even (c.next_loc + MAX 1 (LENGTH exps)))
        (compile c.do_mti c.max_app exps))) -/
def compile_inc_post_kcompile (c : config) (xs : List exp) :=
  clos_known.compile c.known_conf (clos_number.renumber_code_locs_list
    (misc.make_even (c.next_loc + max 1 xs.length)) (clos_mti.compile c.do_mti c.max_app xs)).2
/- HOL4: Definition syntax_oracle_ok_def:
  syntax_oracle_ok c c' es co ⇔
   c.max_app ≤ max_app_limit ∧
   (∀n. SND (SND (co n)) = []) ∧
   (c.do_mti ⇒ 1 ≤ c.max_app ∧ EVERY no_mti es ∧
     (∀n. EVERY no_mti (FST(SND(co n))))) ∧
   (?v. FST (co 0) = (c'.next_loc,
       clos_known$option_val_approx_spt c'.known_conf, FST c'.call_state, v)) ∧
   (c.do_call ⇒ every_Fn_vs_NONE es ∧
       is_state_oracle clos_call$compile_inc
           (clos_knownProof$known_co c.known_conf
               (state_co (ignore_table clos_number$compile_inc)
                   (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co)))) ∧
   (IS_SOME c.known_conf ⇒
       1 ≤ c.max_app ∧ every_Fn_vs_NONE es ∧
       oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ FST ∘ SND) $<
           (SET_OF_BAG (elist_globals es)) co ∧
       is_state_oracle (clos_known$compile_inc (THE c.known_conf))
           (pure_co ^fvs_inc ∘
               state_co (ignore_table clos_number$compile_inc)
                   (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co)) ∧
       (∀n'. BAG_ALL_DISTINCT (elist_globals (FST (SND (co n')))) ∧
               EVERY esgc_free (FST (SND (co n'))))) ∧
   ¬contains_App_SOME c.max_app es ∧ clos_knownProof$syntax_ok es ∧
   (∀n. ¬contains_App_SOME c.max_app (FST(SND(co n))) ∧
           every_Fn_vs_NONE (FST (SND (co n)))) ∧
   is_state_oracle (ignore_table clos_number$compile_inc)
       (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co) -/
def syntax_oracle_ok {κ : Type} (c d : config) (es : List exp) (co : closSem.clos_co (Conf κ)) :=
  let first := pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co
  let second := state_co (clos_number.ignore_table clos_number.compile_inc) first
  c.max_app ≤ max_app_limit ∧ (∀ n, (co n).2.2 = []) ∧
  (c.do_mti → 1 ≤ c.max_app ∧ EVERY no_mti es ∧ (∀ n, EVERY no_mti (co n).2.1)) ∧
  (∃ v, (co 0).1 = (d.next_loc,clos_known.option_val_approx_spt d.known_conf,d.call_state.1,v)) ∧
  (c.do_call → every_Fn_vs_NONE es ∧
    is_state_oracle clos_call.compile_inc (clos_knownProof.known_co c.known_conf second)) ∧
  (IS_SOME c.known_conf → 1 ≤ c.max_app ∧ every_Fn_vs_NONE es ∧
    oracle_monotonic (fun z => SET_OF_BAG (elist_globals z.2.1)) (· < ·) (SET_OF_BAG (elist_globals es)) co ∧
    is_state_oracle (clos_known.compile_inc (THE c.known_conf))
      (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ second) ∧
    (∀ n, BAG_ALL_DISTINCT (elist_globals (co n).2.1) ∧ EVERY esgc_free (co n).2.1)) ∧
  ¬contains_App_SOME c.max_app es ∧ clos_knownProof.syntax_ok es ∧
  (∀ n, ¬contains_App_SOME c.max_app (co n).2.1 ∧ every_Fn_vs_NONE (co n).2.1) ∧
  is_state_oracle (clos_number.ignore_table clos_number.compile_inc) first
/- HOL4: Definition extracted_addrs_def:
  extracted_addrs exps = (if exps = [] then [0]
    else (case extract_name exps of
        (n, real_es) => MAP ($+ n) (COUNT_LIST (MAX 1 (LENGTH real_es))))) -/
def extracted_addrs (xs : List exp) :=
  if xs = [] then [0] else
  let (n,ys) := extract_name xs
  (COUNT_LIST (max 1 ys.length)).map (fun i => n+i)
/- HOL4: Definition req_compile_inc_addrs_def:
  req_compile_inc_addrs extra (exps, code) = extracted_addrs exps ++
    code_locs exps ++ MAP FST code ++ code_locs (MAP (FST o SND o SND) code) ++
    FLAT (MAP (\f. MAP f (code_locs exps)) extra) -/
def req_compile_inc_addrs {α β : Type} (extra : List (Nat → Nat)) (p : List exp × List (Nat × α × exp × β)) :=
  extracted_addrs p.1 ++ code_locs p.1 ++ p.2.map Prod.fst ++ code_locs (p.2.map fun z => z.2.2.1) ++
    (extra.map fun f => (code_locs p.1).map f).flatten
/- HOL4: Definition can_extract_def:
  can_extract exps = (?t n exps'.
        exps = Op t (IntOp (Const (& n))) [] :: exps') -/
def can_extract (xs : List exp) :=
  ∃ t n ys, xs = Op t (.IntOp (.Const (Int.ofNat n))) [] :: ys

/- HOL4: !xs.
      (!i. i < LENGTH xs ==> P (EL i xs,f i)) ==>
      EVERY P (ZIP (xs,GENLIST f (LENGTH xs))) -/
theorem EVERY_ZIP_GENLIST {α β : Type} [Nonempty α] (P : α × β → Prop) (f : Nat → β) :
    ∀ xs,
      (∀ i, i < LENGTH xs → P (EL i xs, f i)) →
      EVERY P (ZIP (xs, GENLIST f (LENGTH xs))) := by
  intro xs
  induction xs generalizing f with
  | nil => simp [LENGTH, GENLIST, ZIP, EVERY]
  | cons x xs ih =>
    intro h
    rw [show LENGTH (x::xs) = xs.length + 1 from rfl, genCons, ZIP, EVERY]
    exact ⟨h 0 (Nat.zero_lt_succ _), ih _ (fun i hi => h (i+1) (Nat.succ_lt_succ hi))⟩

/- HOL4: ∀ls ls' x.
  MEM x ls ∧ IS_SUBLIST ls' ls ⇒
  MEM x ls' -/
theorem IS_SUBLIST_MEM {α : Type} :
    ∀ (ls ls' : List α) x,
      MEM x ls ∧ IS_SUBLIST ls' ls →
      MEM x ls' := by
  rintro l r x ⟨h,h'⟩
  obtain ⟨p,t,rfl⟩ := (sub r l).mp h'
  exact List.mem_append_left _ (List.mem_append_right _ h)

/- HOL4: ∀A B C.
  IS_SUBLIST A C ⇒
  IS_SUBLIST (A++B) C -/
theorem IS_SUBLIST_APPEND1 {α : Type} :
    ∀ (A B C : List α),
      IS_SUBLIST A C →
      IS_SUBLIST (A ++ B) C := by
  intro a b c h
  obtain ⟨p,t,rfl⟩ := (sub a c).mp h
  exact (sub _ _).mpr ⟨p,t ++ b, List.append_assoc ..⟩

/- HOL4: ∀A B C.
  IS_SUBLIST B C ⇒
  IS_SUBLIST (A++B) C -/
theorem IS_SUBLIST_APPEND2 {α : Type} :
    ∀ (A B C : List α),
      IS_SUBLIST B C →
      IS_SUBLIST (A ++ B) C := by
  intro a b c h
  obtain ⟨p,t,rfl⟩ := (sub b c).mp h
  exact (sub _ _).mpr ⟨a ++ p,t, by simp⟩

/- HOL4: ∀ls.
  IS_SUBLIST ls ls -/
theorem IS_SUBLIST_REFL {α : Type} :
    ∀ (ls : List α),
      IS_SUBLIST ls ls := by
  intro l
  exact (sub _ _).mpr ⟨[],[], by simp⟩

/- HOL4: !l1 l2 f x y.
    LENGTH l1 = LENGTH l2 ⇒
    MAP2 f (SNOC x l1) (SNOC y l2) = MAP2 f l1 l2 ++ [f x y] -/
theorem map2_snoc {α β γ : Type} :
    ∀ (l1 : List α) (l2 : List β) (f : α → β → γ) x y,
      LENGTH l1 = LENGTH l2 →
      MAP2 f (SNOC x l1) (SNOC y l2) = MAP2 f l1 l2 ++ [f x y] := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [LENGTH, MAP2, SNOC]
  | cons a l ih =>
    intro r f x y h
    cases r <;> simp [LENGTH, SNOC, MAP2] at *
    exact ih _ f x y h

/- HOL4: !x f l1 l2.
    LENGTH l1 = LENGTH l2 ∧ x < LENGTH l1
    ⇒
    EL x (MAP2 f l1 l2) = f (EL x l1) (EL x l2) -/
theorem el_map2 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ x (f : α → β → γ) l1 l2,
      LENGTH l1 = LENGTH l2 ∧ x < LENGTH l1 →
      EL x (MAP2 f l1 l2) = f (EL x l1) (EL x l2) := by
  intro i
  induction i with
  | zero => intro f l r; cases l <;> cases r <;> simp [LENGTH, MAP2, EL, HD]
  | succ i ih =>
    intro f l r h
    cases l <;> cases r <;> simp [LENGTH, MAP2, EL, TL] at *
    exact ih _ _ _ h.1 h.2

/- HOL4: !x l. ¬(x ≤ LENGTH l) ⇒ LENGTH (TAKE x l) = LENGTH l -/
theorem length_take2 {α : Type} :
    ∀ x (l : List α), ¬(x ≤ LENGTH l) → LENGTH (TAKE x l) = LENGTH l := by
  simp [LENGTH, TAKE]; omega

/- HOL4: !n l x l2. n ≤ LENGTH l ⇒ EL n (TAKE n l ++ [x] ++ l2) = x -/
theorem el_take_append {α : Type} [Nonempty α] :
    ∀ n (l : List α) x l2, n ≤ LENGTH l → EL n (TAKE n l ++ [x] ++ l2) = x := by
  intro n l x r h
  simp only [LENGTH] at h
  rw [List.append_assoc, el _ _ (by simp [TAKE, Nat.min_eq_left h])]
  rw [List.getElem_append_right (by simp [TAKE, Nat.min_eq_left h])]
  simp [TAKE, Nat.min_eq_left h]

/- HOL4: ∀l x. EL (LENGTH l) (l++[x]) = x -/
theorem el_append2 {α : Type} [Nonempty α] :
    ∀ (l : List α) x, EL (LENGTH l) (l ++ [x]) = x := by
  intro l x
  rw [el _ _ (by simp [LENGTH]), List.getElem_append_right (by exact Nat.le_refl _)]
  simp [LENGTH]

/- HOL4: !n args.
    n+1 = LENGTH args
    ⇒
    EL (SUC n) (args ++ [x]) = x -/
theorem el_append2_lemma {α : Type} [Nonempty α] (x : α) :
    ∀ n args,
      n + 1 = LENGTH args →
      EL (Nat.succ n) (args ++ [x]) = x := by
  intro n l h
  rw [← Nat.add_one, h, el_append2]

/- HOL4: !l1 l2. 0 < LENGTH l1 ⇒ HD (l1 ++ l2) = HD l1 -/
theorem hd_append {α : Type} [Nonempty α] :
    ∀ (l1 l2 : List α), 0 < LENGTH l1 → HD (l1 ++ l2) = HD l1 := by
  intro l r; cases l <;> simp [LENGTH, HD]

/- HOL4: !l1 l2. 0 < LENGTH l1 ⇒ TL (l1 ++ l2) = TL l1 ++ l2 -/
theorem tl_append {α : Type} :
    ∀ (l1 l2 : List α), 0 < LENGTH l1 → TL (l1 ++ l2) = TL l1 ++ l2 := by
  intro l r; cases l <;> simp [LENGTH, TL]

/- HOL4: !x y z.
    z ≤ y ⇒
    GENLIST (λt. f ((t + x * y) DIV y) ((t + x * y) MOD y)) z
    =
    GENLIST (λt. f x t) z -/
theorem twod_table_lemma {α : Type} (f : Nat → Nat → α) :
    ∀ x y z,
      z ≤ y →
      GENLIST (fun t => f ((t + x * y) / y) ((t + x * y) % y)) z
      =
      GENLIST (fun t => f x t) z := by
  intro x y z h
  rw [gen, gen]
  apply List.map_congr_left
  intro t ht
  have lt := Nat.lt_of_lt_of_le (List.mem_range.mp ht) h
  simp [Nat.mul_comm x y, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt lt),
    Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]

/- HOL4: !f x y.
    0 < y ⇒
    FLAT (GENLIST (\m. GENLIST (\n. f m n) y) x) =
    GENLIST (\n. f (n DIV y) (n MOD y)) (x * y) -/
theorem twod_table {α : Type} :
    ∀ (f : Nat → Nat → α) x y,
      0 < y →
      FLAT (GENLIST (fun m => GENLIST (fun n => f m n) y) x) =
      GENLIST (fun n => f (n / y) (n % y)) (x * y) := by
  intro f x y hy
  induction x with
  | zero => simp [GENLIST, FLAT]
  | succ x ih =>
    rw [GENLIST, snoc, Nat.succ_mul, genAdd _ (x*y), twod_table_lemma f x y y (Nat.le_refl y), ← ih]
    simp [flat]

/- HOL4: !(x:num) y m n. m < x ∧ n < y ⇒ x * n +m < x * y -/
theorem less_rectangle :
    ∀ (x y m n : Nat), m < x ∧ n < y → x * n +m < x * y := by
  rintro x y m n ⟨hm, hn⟩
  have h := Nat.mul_le_mul_left x hn
  rw [Nat.mul_succ] at h
  omega

/- HOL4: !(x:num) y m n. m < x ∧ n < y ⇒ m + n * x< x * y -/
theorem less_rectangle2 :
    ∀ (x y m n : Nat), m < x ∧ n < y → m + n * x< x * y := by
  intro x y m n h
  rw [Nat.add_comm, Nat.mul_comm n]
  exact less_rectangle _ _ _ _ h

/- HOL4: !x. SUM (GENLIST (\y. y) (x+1)) = x * (x + 1) DIV 2 -/
theorem sum_genlist_triangle_help :
    ∀ x, SUM (GENLIST (fun y => y) (x + 1)) = x * (x + 1) / 2 := by
  intro x
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [GENLIST, snoc, sum, List.sum_append, ← sum, ih, List.sum_singleton,
      Nat.succ_mul x (x+1+1), Nat.mul_succ x (x+1)]
    omega

/- HOL4: !x. SUM (GENLIST (\y. y) x) = x * (x - 1) DIV 2 -/
theorem sum_genlist_triangle :
    ∀ x, SUM (GENLIST (fun y => y) x) = x * (x - 1) / 2 := by
  intro x
  cases x with
  | zero => rfl
  | succ x => rw [sum_genlist_triangle_help, Nat.add_sub_cancel, Nat.mul_comm]

/- HOL4: !max f. LENGTH (FLAT (GENLIST (\x. (GENLIST (\y. f x y) x)) max)) =
    max * (max -1) DIV 2 -/
theorem triangle_table_size {α : Type} :
    ∀ max (f : Nat → Nat → α), LENGTH (FLAT (GENLIST (fun x => (GENLIST (fun y => f x y) x)) max)) =
      max * (max - 1) / 2 := by
  intro n f
  rw [← sum_genlist_triangle, sum, flat, LENGTH, List.length_flatten]
  simp [gen, Function.comp_def, LENGTH]

/- HOL4: !tot max_app.
    tot < max_app ⇒
    tot + tot * (tot − 1) DIV 2 < max_app + (max_app − 1) * (max_app − 2) DIV 2 -/
theorem tri_lemma :
    ∀ (tot max_app : Nat),
      tot < max_app →
      tot + tot * (tot - 1) / 2 < max_app + (max_app - 1) * (max_app - 2) / 2 := by
  intro t m h
  have := Nat.mul_le_mul (show t ≤ m-1 by omega) (show t-1 ≤ m-2 by omega)
  omega

/- HOL4: !max_app n tot.
    tot < max_app ∧ n < tot
    ⇒
    n + tot * (tot − 1) DIV 2 < max_app * (max_app − 1) DIV 2 -/
theorem triangle_div_lemma :
    ∀ (max_app n tot : Nat),
      tot < max_app ∧ n < tot →
      n + tot * (tot - 1) / 2 < max_app * (max_app - 1) / 2 := by
  rintro m n t ⟨h,l⟩
  have hh := Nat.mul_le_mul h (show t ≤ m-1 by omega)
  rw [Nat.succ_mul] at hh
  have e : t * (t-1) + t = t*t := by
    conv => lhs; rw [← Nat.mul_succ, show (t-1).succ=t by omega]
  omega

/- HOL4: !n tot max_app stuff f g.
    n < tot ∧ tot < max_app
    ⇒
    EL (n + tot * (tot − 1) DIV 2)
      (FLAT
         (GENLIST
            (λtot.
               GENLIST
                 (λprev. f tot prev) tot)
            max_app) ++
       stuff) =
    f tot n -/
theorem triangle_el {α β : Type} [Nonempty α] :
    ∀ n tot max_app stuff (f : Nat → Nat → α) (g : β),
      n < tot ∧ tot < max_app →
      EL (n + tot * (tot - 1) / 2)
        (FLAT
           (GENLIST
              (fun tot =>
                 GENLIST
                   (fun prev => f tot prev) tot)
              max_app) ++
         stuff) =
      f tot n := by
  rintro n t m s f g ⟨h,l⟩
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    rw [GENLIST, snoc, flat, List.flatten_append, ← flat, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
    by_cases e : t = m
    · subst m
      rw [← triangle_table_size t f, el _ _ (by simp [gen, LENGTH]; omega),
        List.getElem_append_right (by unfold LENGTH; omega)]
      simp only [LENGTH, Nat.add_sub_cancel]
      rw [List.getElem_append_left (by simp [gen, h])]
      simp [gen]
    · exact ih _ (by omega)

/- HOL4: !n tot max_app f g.
    n < tot ∧ tot < max_app
    ⇒
    EL (n + tot * (tot − 1) DIV 2)
      (FLAT
         (GENLIST
            (λtot.
               GENLIST
                 (λprev. f tot prev) tot)
            max_app)) =
    f tot n -/
theorem triangle_el_no_suff {α β : Type} [Nonempty α] :
    ∀ n tot max_app (f : Nat → Nat → α) (g : β),
      n < tot ∧ tot < max_app →
      EL (n + tot * (tot - 1) / 2)
        (FLAT
           (GENLIST
              (fun tot =>
                 GENLIST
                   (fun prev => f tot prev) tot)
              max_app)) =
      f tot n := by
  intro n t m f g h
  simpa using triangle_el n t m [] f g h

/- HOL4: !w x y z. (if x then y else z) = w ⇔ x ∧ y = w ∨ ~x ∧ z = w -/
theorem if_expand {α : Type} :
    ∀ (w : α) (x : Prop) y z, (if x then y else z) = w ↔ x ∧ y = w ∨ ¬x ∧ z = w := by
  intro w x y z; by_cases h : x <;> simp [h]

/- HOL4: !rem_args arg_list.
   LENGTH arg_list > rem_args
   ⇒
   TAKE (rem_args + 1) (DROP (LENGTH arg_list − (rem_args + 1)) (arg_list ++ stuff)) =
   DROP (LENGTH arg_list − (rem_args + 1)) arg_list -/
theorem take_drop_lemma {α : Type} (stuff : List α) :
    ∀ rem_args arg_list,
      LENGTH arg_list > rem_args →
      TAKE (rem_args + 1) (DROP (LENGTH arg_list - (rem_args + 1)) (arg_list ++ stuff)) =
      DROP (LENGTH arg_list - (rem_args + 1)) arg_list := by
  intro n l h
  unfold LENGTH at *
  unfold TAKE DROP
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  exact List.take_of_length_le (by simp; omega)

/- HOL4: (\x y. f a b c x y) = f a b c -/
theorem ETA2_THM {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ) (a : α) (b : β) (c : γ) :
    (fun x y => f a b c x y) = f a b c := by
  rfl

/- HOL4: EL k exps_ps = ((n',e),p) ∧
   MAP SND exps_ps = GENLIST (λn. loc + (num_stubs max_app) + 2*n) (LENGTH exps_ps) ∧
   k < LENGTH exps_ps
   ⇒
   p = EL k (GENLIST (λn. loc + (num_stubs max_app) + 2*n) (LENGTH exps_ps)) -/
theorem p_genlist {α β : Type} [Nonempty α] [Nonempty β] (k loc max_app p : Nat)
    (exps_ps : List ((α × β) × Nat)) (n' : α) (e : β) :
    EL k exps_ps = ((n', e), p) ∧
      MAP Prod.snd exps_ps = GENLIST (fun n => loc + (num_stubs max_app) + 2 * n) (LENGTH exps_ps) ∧
      k < LENGTH exps_ps →
      p = EL k (GENLIST (fun n => loc + (num_stubs max_app) + 2 * n) (LENGTH exps_ps)) := by
  rintro ⟨h,e,l⟩
  rw [← e, el _ _ (by simpa [LENGTH, MAP] using l), List.getElem_map, ← el exps_ps k l, h]

/- HOL4: list_CASE ls (P []) (λx y. P (x::y)) = P ls -/
theorem list_CASE_same {α β : Type} (ls : List α) (P : List α → β) :
    (match ls with | [] => P [] | x :: y => P (x :: y)) = P ls := by
  cases ls <;> rfl

/- HOL4: !prev_args z x tag arg_list st.
    evaluate (REVERSE (GENLIST (λprev_arg.
      mk_elem_at (Var (LENGTH x)) (prev_arg + LENGTH z)) (LENGTH prev_args)),
           x++(Block tag (z++prev_args))::arg_list,
           st)
    =
    (Rval (REVERSE prev_args),st) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {κ φ : Type}

theorem evalCons {env : List B} {s : bvlSem.state κ φ} {e es v vs}
    (h : bvlSem.evaluate ([e],env,s) = (.Rval [v],s))
    (t : bvlSem.evaluate (es,env,s) = (.Rval vs,s)) :
    bvlSem.evaluate (e::es,env,s) = (.Rval (v::vs),s) := by
  cases es with
  | nil => rw [bvlSem.evaluate] at t; cases t; exact h
  | cons x xs =>
    rw [bvlSem.evaluate]
    rw [h]
    simp only [bvlSem.fix_clock,Nat.min_self,t,HD]

theorem evalGen (env : List B) (s : bvlSem.state κ φ) (xs : List B) (f : Nat → bvl.exp)
    (h : ∀ i (hi : i < xs.length), bvlSem.evaluate ([f i],env,s) = (.Rval [xs[i]],s)) :
    bvlSem.evaluate (GENLIST f xs.length,env,s) = (.Rval xs,s) ∧
    bvlSem.evaluate ((GENLIST f xs.length).reverse,env,s) = (.Rval xs.reverse,s) := by
  have go (l : List Nat) (hl : ∀ i ∈ l, i < xs.length) :
      bvlSem.evaluate (l.map f,env,s) = (.Rval (l.map (fun i => EL i xs)),s) := by
    induction l with
    | nil => simp only [List.map_nil]; rw [bvlSem.evaluate]
    | cons i l ih =>
      have hi := hl i (by simp)
      exact evalCons (by simpa only [el xs i hi] using h i hi)
        (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
  have eq : (List.range xs.length).map (fun i => EL i xs) = xs := by
    apply List.ext_getElem <;> simp
    exact fun i h _ => el _ _ h
  rw [gen]
  constructor
  · simpa only [eq] using go (List.range xs.length) (by simp)
  · simpa only [List.map_reverse,eq] using go (List.range xs.length).reverse (by simp)

theorem evalGet (z x : List B) (tag : Nat) (arg_list xs : List B) (st : bvlSem.state κ φ)
    (i : Nat) (hi : i < xs.length) :
    bvlSem.evaluate ([bvl.mk_elem_at (bvl.Var x.length) (i+z.length)],
      x ++ bvlSem.Block tag (z ++ xs) :: arg_list,st) = (.Rval [xs[i]],st) := by
  have he : EL x.length (x ++ bvlSem.Block tag (z ++ xs) :: arg_list) =
      bvlSem.Block tag (z ++ xs) := by
    rw [el _ _ (by simp),List.getElem_append_right (Nat.le_refl _)]
    simp
  have lt : i + z.length < (z ++ xs).length := by simp; omega
  unfold bvl.mk_elem_at
  rw [bvlSem.evaluate,bvlSem.evaluate]
  rw [if_pos (by simp [LENGTH]),he]
  have eq : EL (i+z.length) (z++xs) = xs[i] := by
    rw [el _ _ lt,List.getElem_append_right (by omega)]
    simp
  simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
  simp only [bvlSem.do_app,LENGTH,lt,if_true,eq]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_genlist_prev_args {κ φ : Type} :
    ∀ prev_args z x tag arg_list (st : bvlSem.state κ φ),
      bvlSem.evaluate (REVERSE (GENLIST (fun prev_arg =>
        bvl.mk_elem_at (bvl.Var (LENGTH x)) (prev_arg + LENGTH z)) (LENGTH prev_args)),
             x ++ (bvlSem.Block tag (z ++ prev_args)) :: arg_list,
             st)
      =
      (.Rval (REVERSE prev_args), st) := by
  intro prev z x tag args s
  exact (evalGen _ _ prev _ (evalGet z x tag args prev s)).2

/- HOL4: !prev_args x y tag p n cl a st.
    evaluate (REVERSE (GENLIST (λprev_arg.
      mk_elem_at (Var 3) (prev_arg + 3)) (LENGTH prev_args)),
           [x;y;a; Block tag (p::n::cl::prev_args)],
           st)
    =
    (Rval (REVERSE prev_args),st) -/
theorem evaluate_genlist_prev_args1_simpl {κ φ : Type} :
    ∀ prev_args x y tag p n cl a (st : bvlSem.state κ φ),
      bvlSem.evaluate (REVERSE (GENLIST (fun prev_arg =>
        bvl.mk_elem_at (bvl.Var 3) (prev_arg + 3)) (LENGTH prev_args)),
             [x, y, a, bvlSem.Block tag (p :: n :: cl :: prev_args)],
             st)
      =
      (.Rval (REVERSE prev_args), st) := by
  intro prev x y tag p n cl a st
  exact evaluate_genlist_prev_args prev [p,n,cl] [x,y,a] tag [] st

/- HOL4: !prev_args z x tag arg_list st.
    evaluate (GENLIST (λprev_arg.
      mk_elem_at (Var (LENGTH x)) (prev_arg + LENGTH z)) (LENGTH prev_args),
           x++(Block tag (z++prev_args))::arg_list,
           st)
    =
    (Rval prev_args,st) -/
theorem evaluate_genlist_prev_args_no_rev {κ φ : Type} :
    ∀ prev_args z x tag arg_list (st : bvlSem.state κ φ),
      bvlSem.evaluate (GENLIST (fun prev_arg =>
        bvl.mk_elem_at (bvl.Var (LENGTH x)) (prev_arg + LENGTH z)) (LENGTH prev_args),
             x ++ (bvlSem.Block tag (z ++ prev_args)) :: arg_list,
             st)
      =
      (.Rval prev_args, st) := by
  intro prev z x tag args s
  exact (evalGen _ _ prev _ (evalGet z x tag args prev s)).1

/- HOL4: !prev_args x tag p n cl args st.
    evaluate (GENLIST (λprev_arg.
      mk_elem_at (Var (LENGTH args + 1)) (prev_arg + 3)) (LENGTH prev_args),
           x::(args++[Block tag (p::n::cl::prev_args)]),
           st)
    =
    (Rval prev_args,st) -/
theorem evaluate_genlist_prev_args1_no_rev {κ φ : Type} :
    ∀ prev_args x tag p n cl args (st : bvlSem.state κ φ),
      bvlSem.evaluate (GENLIST (fun prev_arg =>
        bvl.mk_elem_at (bvl.Var (LENGTH args + 1)) (prev_arg + 3)) (LENGTH prev_args),
             x :: (args ++ [bvlSem.Block tag (p :: n :: cl :: prev_args)]),
             st)
      =
      (.Rval prev_args, st) := by
  intro prev x tag p n cl args st
  exact evaluate_genlist_prev_args_no_rev prev [p,n,cl] (x::args) tag [] st

/- HOL4: (∀bound op i j.
    bounded_smallnum_app bound op i j =
    if index_in_bounds bound i ∧ index_in_bounds bound j then
      case smallnum_app op i j of
        NONE => NONE
      | SOME (INL n) => if index_in_bounds bound n then SOME (INL n) else NONE
      | SOME (INR b) => SOME (INR b)
    else NONE) ∧
  ((∀i j. smallnum_app SmallAdd i j = SOME (INL (i + j))) ∧ (∀i j. smallnum_app SmallSub i j = SOME (INL (i − j))) ∧
  (∀i j. smallnum_app SmallMult i j = SOME (INL (i * j))) ∧
  (∀i j. smallnum_app SmallDiv i j = if j = 0 then NONE else SOME (INL (i / j))) ∧
  (∀i j. smallnum_app SmallMod i j = if j = 0 then NONE else SOME (INL (i % j))) ∧
  (∀i j. smallnum_app SmallLess i j = SOME (INR (i < j))) ∧ (∀i j. smallnum_app SmallLessEq i j = SOME (INR (i ≤ j))) ∧
  (∀i j. smallnum_app SmallGreater i j = SOME (INR (i > j))) ∧
  (∀i j. smallnum_app SmallGreaterEq i j = SOME (INR (i ≥ j))) ∧ ∀i j. smallnum_app SmallEqual i j = SOME (INR (i = j))) ∧
  ((∀i. index_in_bounds NONE i ⇔ -(2 ** 30) ≤ i ∧ i < 2 ** 30) ∧
  ∀limit i. index_in_bounds (SOME limit) i ⇔ -&limit ≤ i ∧ i ≤ &limit) ∧
  (!n m. m <= n ==> (&n - &m = &(n - m))) ∧
  (!m n. &m + &n = &(m + n)) ∧
  (!m n. &m * &n = &(m * n)) -/
theorem small_int_app :
    (∀ bound op i j,
        bounded_smallnum_app bound op i j =
        if semanticPrimitives.index_in_bounds bound i ∧ semanticPrimitives.index_in_bounds bound j then
          match smallnum_app op i j with
          | none => none
          | some (Sum.inl n) => if semanticPrimitives.index_in_bounds bound n then some (Sum.inl n) else none
          | some (Sum.inr b) => some (Sum.inr b)
        else none) ∧
      ((∀ i j, smallnum_app .SmallAdd i j = some (Sum.inl (i + j))) ∧ (∀ i j, smallnum_app .SmallSub i j = some (Sum.inl (i - j))) ∧
      (∀ i j, smallnum_app .SmallMult i j = some (Sum.inl (i * j))) ∧
      (∀ i j, smallnum_app .SmallDiv i j = if j = 0 then none else some (Sum.inl (int_div i j))) ∧
      (∀ i j, smallnum_app .SmallMod i j = if j = 0 then none else some (Sum.inl (int_mod i j))) ∧
      (∀ i j, smallnum_app .SmallLess i j = some (Sum.inr (i < j))) ∧ (∀ i j, smallnum_app .SmallLessEq i j = some (Sum.inr (i ≤ j))) ∧
      (∀ i j, smallnum_app .SmallGreater i j = some (Sum.inr (i > j))) ∧
      (∀ i j, smallnum_app .SmallGreaterEq i j = some (Sum.inr (i ≥ j))) ∧ ∀ i j, smallnum_app .SmallEqual i j = some (Sum.inr (i = j))) ∧
      ((∀ i, semanticPrimitives.index_in_bounds none i ↔ -(2 ^ 30) ≤ i ∧ i < 2 ^ 30) ∧
      ∀ limit i, semanticPrimitives.index_in_bounds (some limit) i ↔ -Int.ofNat limit ≤ i ∧ i ≤ Int.ofNat limit) ∧
      (∀ n m, m ≤ n → (Int.ofNat n - Int.ofNat m = Int.ofNat (n - m))) ∧
      (∀ m n, Int.ofNat m + Int.ofNat n = Int.ofNat (m + n)) ∧
      (∀ m n, Int.ofNat m * Int.ofNat n = Int.ofNat (m * n)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro bound op i j; rfl
  · repeat' apply And.intro
    all_goals intros; rfl
  · exact ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  · intro n m h; exact (Int.ofNat_sub h).symm
  · intros; simp
  · intros; simp

/- HOL4: evaluate ([tot_exp],env,st) = (Rval [Number (&tot)],st) ∧
  evaluate ([prev_exp],env,st) = (Rval [Number (&prev)],st) ∧
  get_global 0 st.globals = SOME (SOME (global_table max_app)) ∧
  prev < tot ∧ tot < max_app ⇒
  evaluate ([partial_app_fn_location_code max_app tot_exp prev_exp],env,st) =
  (Rval [CodePtr (partial_app_fn_location max_app tot prev)],st) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem numNat (n : Nat) : Num (Int.ofNat n) = n := by
  have h : ∃ a : Nat, if 0 ≤ Int.ofNat n then Int.ofNat n = (a : Int) else Int.ofNat n = -(a : Int) :=
    ⟨n,by simp⟩
  have e := Classical.epsilon_spec h
  change (if 0 ≤ Int.ofNat n then Int.ofNat n = (Num (Int.ofNat n) : Int)
    else Int.ofNat n = -(Num (Int.ofNat n) : Int)) at e
  rw [if_pos (show 0 ≤ Int.ofNat n from Int.ofNat_nonneg n)] at e
  exact Int.ofNat_inj.mp e.symm

theorem evalIndex {κ φ : Type} {env : List B} {s : bvlSem.state κ φ}
    {b i : bvl.exp} {n k : Nat} {f : Nat → B}
    (hb : bvlSem.evaluate ([b],env,s) = (.Rval [bvlSem.Block tuple_tag (GENLIST f n)],s))
    (hi : bvlSem.evaluate ([i],env,s) = (.Rval [bvlSem.Number (Int.ofNat k)],s))
    (hk : k < n) :
    bvlSem.evaluate ([mk_el b i],env,s) = (.Rval [f k],s) := by
  have hl : k < (GENLIST f n).length := by simpa [gen]
  have he : EL k (GENLIST f n) = f k := by rw [el _ _ hl]; simp [gen]
  unfold mk_el
  rw [bvlSem.evaluate,evalCons hi hb]
  simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
  have hz : 0 ≤ Int.ofNat k := Int.ofNat_nonneg k
  simp only [List.cons_append,List.nil_append,bvlSem.do_app,numNat,LENGTH,hl,he,hz,and_self,if_true]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_partial_app_fn_location_code {κ φ : Type} (tot_exp prev_exp : bvl.exp)
    (env : List B) (st : bvlSem.state κ φ) (tot prev max_app : Nat) :
    bvlSem.evaluate ([tot_exp], env, st) = (.Rval [bvlSem.Number (Int.ofNat tot)], st) ∧
      bvlSem.evaluate ([prev_exp], env, st) = (.Rval [bvlSem.Number (Int.ofNat prev)], st) ∧
      closSem.get_global 0 st.globals = some (some (global_table max_app)) ∧
      prev < tot ∧ tot < max_app →
      bvlSem.evaluate ([partial_app_fn_location_code max_app tot_exp prev_exp], env, st) =
      (.Rval [bvlSem.CodePtr (partial_app_fn_location max_app tot prev)], st) := by
  rintro ⟨ht,hp,hg,h1,h2⟩
  have h : bvlSem.evaluate ([bvl.Op (.GlobOp (.Global 0)) []],env,st) =
      (.Rval [global_table max_app],st) := by
    rw [bvlSem.evaluate,bvlSem.evaluate]
    simp [bvlSem.fix_clock,REVERSE,bvlSem.do_app,hg]
  unfold global_table at h
  exact evalIndex (f := fun p => bvlSem.CodePtr (partial_app_fn_location max_app tot p)) (evalIndex h ht h2) hp h1

/- HOL4: !n args st total_args l fvs cl.
    partial_app_fn_location max_app total_args n ∈ domain st.code ∧
    n < total_args ∧
    total_args < max_app ∧ max_app ≤ max_app_limit ∧
    n + 1 = LENGTH args ∧
    get_global 0 st.globals = SOME (SOME (global_table max_app)) ∧
    cl = Block closure_tag (CodePtr l :: Number (&total_args) :: fvs)
    ⇒
    evaluate ([generate_generic_app max_app n], args++[cl], st) =
      if st.clock < n then
        (Rerr(Rabort Rtimeout_error), st with clock := 0)
      else
        (Rval [Block partial_app_tag (CodePtr (partial_app_fn_location max_app total_args n) ::
                                      Number (&(total_args - (n + 1))) ::
                                      cl::
                                      args)],
         dec_clock n st) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {κ φ : Type} {s : bvlSem.state κ φ} {env : List B}
theorem evalAppend {a b : List bvl.exp} {x y : List B}
    (h : bvlSem.evaluate (a,env,s) = (.Rval x,s))
    (k : bvlSem.evaluate (b,env,s) = (.Rval y,s)) :
    bvlSem.evaluate (a++b,env,s) = (.Rval (x++y),s) := by
  rw [bvlProps.evaluate_APPEND]
  simp only [h,k]

theorem evalVar {i : Nat} {v : B} (h : i < env.length) (e : env[i] = v) :
    bvlSem.evaluate ([bvl.Var i],env,s) = (.Rval [v],s) := by
  rw [bvlSem.evaluate,if_pos h,el _ _ h,e]

theorem evalElem {e : bvl.exp} {t i : Nat} {xs : List B} {v : B}
    (h : bvlSem.evaluate ([e],env,s) = (.Rval [bvlSem.Block t xs],s))
    (hi : i < xs.length) (he : xs[i] = v) :
    bvlSem.evaluate ([bvl.mk_elem_at e i],env,s) = (.Rval [v],s) := by
  unfold bvl.mk_elem_at
  rw [bvlSem.evaluate,h]
  simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
  simp only [bvlSem.do_app,LENGTH,hi,if_true,el _ _ hi,he]

theorem evalTailVar (xs : List B) (x : B) (ys : List B) (s : bvlSem.state κ φ) :
    bvlSem.evaluate ([bvl.Var xs.length],xs ++ x::ys,s) = (.Rval [x],s) := by
  apply evalVar (by simp)
  rw [List.getElem_append_right (by omega)]
  simp

theorem evalDirect {a : List bvl.exp} {xs : List B} {k p : Nat} {e md}
    (h : bvlSem.evaluate (a,env,s) = (.Rval (xs ++ [bvlSem.CodePtr p]),s))
    (hl : sptree.lookup p s.code = some (xs.length,e,md)) :
    bvlSem.evaluate ([bvl.Call k none a],env,s) =
      if s.clock < k+1 then (.Rerr (.Rabort .Rtimeout_error),{s with clock := 0})
      else bvlSem.evaluate ([e],xs,bvlSem.dec_clock (k+1) s) := by
  rw [bvlSem.evaluate,h]
  have ne : xs ++ [bvlSem.CodePtr p] ≠ [] := by simp
  simp [bvlSem.fix_clock,bvlSem.find_code,_root_.Aux.LAST_eq _ ne,_root_.Aux.FRONT_eq,hl]

theorem natNum (i : Int) (h : i ≥ 0) : Int.ofNat (Num i) = i := by
  have e : Int.ofNat i.toNat = i := Int.toNat_of_nonneg h
  calc
    _ = Int.ofNat (Num (Int.ofNat i.toNat)) := by rw [e]
    _ = i := by rw [numNat,e]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {κ φ : Type} {s : bvlSem.state κ φ} {env : List B}
theorem evalLet {a : bvl.exp} {x : B} (h : bvlSem.evaluate ([a],env,s) = (.Rval [x],s))
    (b : bvl.exp) :
    bvlSem.evaluate ([bvl.Let [a] b],env,s) = bvlSem.evaluate ([b],x::env,s) := by
  rw [bvlSem.evaluate,h]
  simp [bvlSem.fix_clock]

theorem evalIf {a : bvl.exp} {p : Prop} (h : bvlSem.evaluate ([a],env,s) = (.Rval [bvlSem.Boolv p],s))
    (b d : bvl.exp) :
    bvlSem.evaluate ([bvl.If a b d],env,s) = if p then bvlSem.evaluate ([b],env,s)
      else bvlSem.evaluate ([d],env,s) := by
  rw [bvlSem.evaluate,h]
  by_cases hp : p <;> simp [hp,bvlSem.fix_clock,HD,bvlSem.Boolv,bool_to_tag,true_tag,false_tag]

theorem evalOp {a : List bvl.exp} {vs : List B} {op : closLang.op} {v : B}
    (h : bvlSem.evaluate (a,env,s) = (.Rval vs,s))
    (e : bvlSem.do_app op vs.reverse s = .Rval (v,s)) :
    bvlSem.evaluate ([bvl.Op op a],env,s) = (.Rval [v],s) := by
  rw [bvlSem.evaluate,h]
  simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,e]

theorem evalConst (env : List B) (s : bvlSem.state κ φ) (n : Nat) :
    bvlSem.evaluate ([mk_const n],env,s) = (.Rval [bvlSem.Number (Int.ofNat n)],s) := by
  unfold mk_const
  apply evalOp (vs := []) (by rw [bvlSem.evaluate])
  simp [bvlSem.do_app,bvlSem.do_int_app]

theorem evalTwo {a b : bvl.exp} {i j : Int} {op : smallnum_op} {v : B}
    (ha : bvlSem.evaluate ([a],env,s) = (.Rval [bvlSem.Number i],s))
    (hb : bvlSem.evaluate ([b],env,s) = (.Rval [bvlSem.Number j],s))
    (he : bvlSem.do_int_app (.Smallnum op) [.Number j,.Number i] = some v) :
    bvlSem.evaluate ([bvl.Op (.IntOp (.Smallnum op)) [a,b]],env,s) = (.Rval [v],s) := by
  apply evalOp (evalCons ha hb)
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,bvlSem.do_app,he]

theorem evalSub {a b : bvl.exp} {i j : Int}
    (ha : bvlSem.evaluate ([a],env,s) = (.Rval [bvlSem.Number i],s))
    (hb : bvlSem.evaluate ([b],env,s) = (.Rval [bvlSem.Number j],s))
    (hi : -5000 ≤ i ∧ i ≤ 5000) (hj : -5000 ≤ j ∧ j ≤ 5000) :
    bvlSem.evaluate ([bvl.Op (.IntOp (.Smallnum .SmallSub)) [a,b]],env,s) = (.Rval [bvlSem.Number (j-i)],s) := by
  apply evalTwo ha hb
  simp only [bvlSem.do_int_app,bounded_smallnum_app,smallnum_app,semanticPrimitives.index_in_bounds]
  rw [if_pos (by omega)]
  simp only [if_pos (show -(2^30 : Int) ≤ j-i ∧ j-i < 2^30 by omega)]
  rfl

theorem evalPlus {a b : bvl.exp} {i j : Nat}
    (ha : bvlSem.evaluate ([a],env,s) = (.Rval [bvlSem.Number (Int.ofNat i)],s))
    (hb : bvlSem.evaluate ([b],env,s) = (.Rval [bvlSem.Number (Int.ofNat j)],s))
    (hi : i ≤ 5000) (hj : j ≤ 5000) :
    bvlSem.evaluate ([bvl.Op (.IntOp (.Smallnum .SmallAdd)) [a,b]],env,s) =
      (.Rval [bvlSem.Number (Int.ofNat (j+i))],s) := by
  apply evalTwo ha hb
  simp only [bvlSem.do_int_app,bounded_smallnum_app,smallnum_app,semanticPrimitives.index_in_bounds,Int.ofNat_eq_natCast]
  rw [if_pos (by omega)]
  simp only [if_pos (show -(2^30 : Int) ≤ (j : Int)+i ∧ (j : Int)+i < 2^30 by omega),Int.natCast_add]
  rfl

theorem evalLess {a b : bvl.exp} {i j : Int}
    (ha : bvlSem.evaluate ([a],env,s) = (.Rval [bvlSem.Number i],s))
    (hb : bvlSem.evaluate ([b],env,s) = (.Rval [bvlSem.Number j],s))
    (hi : -5000 ≤ i ∧ i ≤ 5000) (hj : -5000 ≤ j ∧ j ≤ 5000) :
    bvlSem.evaluate ([bvl.Op (.IntOp (.Smallnum .SmallLess)) [a,b]],env,s) = (.Rval [bvlSem.Boolv (j<i)],s) := by
  apply evalTwo ha hb
  simp only [bvlSem.do_int_app,bounded_smallnum_app,smallnum_app,semanticPrimitives.index_in_bounds]
  rw [if_pos (by omega)]
  rfl

theorem evalTag {e : bvl.exp} {t : Nat} {xs : List B}
    (h : bvlSem.evaluate ([e],env,s) = (.Rval [bvlSem.Block t xs],s)) :
    bvlSem.evaluate ([bvl.Op (.BlockOp (.TagEq closure_tag)) [e]],env,s) = (.Rval [bvlSem.Boolv (t = closure_tag)],s) := by
  apply evalOp h
  simp [bvlSem.do_app]

theorem evalUnder {n m : Nat} {args : List B} {t l : Nat} {xs : List B}
    (ha : n+1 = args.length) (h : n < m) (hm : m ≤ 1000)
    (s : bvlSem.state κ φ) (over normal extend : bvl.exp) :
    let cl := bvlSem.Block t (bvlSem.CodePtr l::bvlSem.Number (Int.ofNat m)::xs)
    bvlSem.evaluate ([bvl.Let [bvl.Op (.IntOp (.Smallnum .SmallSub)) [mk_const (n+1),bvl.mk_elem_at (bvl.Var (n+1)) 1]]
      (bvl.If (bvl.Op (.IntOp (.Smallnum .SmallLess)) [mk_const 0,bvl.Var 0]) over
        (bvl.mk_tick n (bvl.If (bvl.Op (.BlockOp (.TagEq closure_tag)) [bvl.Var (n+2)]) normal extend)))],args++[cl],s) =
    if s.clock < n then (.Rerr (.Rabort .Rtimeout_error),{s with clock := 0}) else
    bvlSem.evaluate ([if t = closure_tag then normal else extend],
      bvlSem.Number (Int.ofNat (m-(n+1))) :: (args++[cl]),bvlSem.dec_clock n s) := by
  intro cl
  have hv := evalTailVar args cl [] s
  rw [← ha] at hv
  have first := evalSub (evalConst _ _ (n+1)) (evalElem hv (i := 1) (v := .Number (Int.ofNat m)) (by simp) rfl)
    (by simp; omega) (by simp; omega)
  rw [show Int.ofNat m - Int.ofNat (n+1) = Int.ofNat (m-(n+1)) from (Int.ofNat_sub h).symm] at first
  let z := bvlSem.Number (Int.ofNat (m-(n+1)))
  have test := evalLess (evalConst (z::(args++[cl])) s 0) (evalVar (i := 0) (v := z) (by simp) rfl)
    (by simp) (by simp; omega)
  have tag := evalTag (evalTailVar (z::args) cl [] (bvlSem.dec_clock n s))
  simp only [List.length_cons,← ha,List.cons_append] at tag
  rw [evalLet first,evalIf test,if_neg (by simp),bvlProps.evaluate_mk_tick]
  split
  · rfl
  · rw [evalIf tag]; split <;> rfl
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem revCons {κ φ : Type} {env : List B} {s : bvlSem.state κ φ} {e es x xs}
    (h : bvlSem.evaluate ([e],env,s) = (.Rval [x],s))
    (k : bvlSem.evaluate (List.reverse es,env,s) = (.Rval (List.reverse xs),s)) :
    bvlSem.evaluate ((e::es).reverse,env,s) = (.Rval (x::xs).reverse,s) := by
  rw [List.reverse_cons,List.reverse_cons]
  exact evalAppend k h

theorem revArgs {κ φ : Type} (args pre post : List B) (s : bvlSem.state κ φ) :
    bvlSem.evaluate ((GENLIST (fun i => bvl.Var (i+pre.length)) args.length).reverse,
      pre++(args++post),s) = (.Rval args.reverse,s) := by
  apply (evalGen _ _ args _ ?_).2
  intro i hi
  apply evalVar (by simp; omega)
  rw [List.getElem_append_right (by omega)]
  simp [hi,List.getElem_append_left]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_generic_app1 {κ φ : Type} (max_app : Nat) :
    ∀ n args (st : bvlSem.state κ φ) total_args l fvs cl,
      partial_app_fn_location max_app total_args n ∈ sptree.domain st.code ∧
      n < total_args ∧
      total_args < max_app ∧ max_app ≤ max_app_limit ∧
      n + 1 = LENGTH args ∧
      closSem.get_global 0 st.globals = some (some (global_table max_app)) ∧
      cl = bvlSem.Block closure_tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat total_args) :: fvs) →
      bvlSem.evaluate ([generate_generic_app max_app n], args ++ [cl], st) =
        if st.clock < n then
          (.Rerr (.Rabort .Rtimeout_error), { (st : bvlSem.state κ φ) with clock := 0 })
        else
          (.Rval [bvlSem.Block partial_app_tag (bvlSem.CodePtr (partial_app_fn_location max_app total_args n) ::
                                        bvlSem.Number (Int.ofNat (total_args - (n + 1))) ::
                                        cl ::
                                        args)],
           bvlSem.dec_clock n st) := by
  rintro n args s m l fvs cl ⟨_,lt,hm,lim,ha,hg,rfl⟩
  unfold max_app_limit at lim
  unfold LENGTH at ha
  unfold generate_generic_app
  rw [evalUnder ha lt (by omega) s]
  split
  · rfl
  rw [if_pos rfl]
  let cl := bvlSem.Block closure_tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat m) :: fvs)
  let z := bvlSem.Number (Int.ofNat (m-(n+1)))
  let t := bvlSem.dec_clock n s
  let env := z::(args++[cl])
  have hv := evalTailVar (z::args) cl [] t
  simp only [List.length_cons,← ha,List.cons_append] at hv
  have he := evalElem hv (i := 1) (v := bvlSem.Number (Int.ofNat m)) (by simp) rfl
  have hp := evaluate_partial_app_fn_location_code _ _ env t m n max_app
    ⟨he,evalConst _ _ _,hg,lt,hm⟩
  have hz : bvlSem.evaluate ([bvl.Var 0],env,t) = (.Rval [z],t) := evalVar (by simp [env]) rfl
  have hargs := revArgs args [z] [cl] t
  rw [← ha] at hargs
  apply evalOp (revCons hp (revCons hz (revCons hv hargs)))
  simp [bvlSem.do_app,cl,z,t]

/- HOL4: !n args st rem_args prev_args l clo cl.
    partial_app_fn_location max_app (rem_args + LENGTH prev_args) (n + LENGTH prev_args) ∈ domain st.code ∧
    n < rem_args ∧
    n + 1 = LENGTH args ∧
    LENGTH prev_args > 0 ∧
    rem_args + LENGTH prev_args < max_app ∧ max_app ≤ max_app_limit ∧
    get_global 0 st.globals = SOME (SOME (global_table max_app)) ∧
    cl = Block partial_app_tag (CodePtr l :: Number (&rem_args) :: clo :: prev_args)
    ⇒
    evaluate ([generate_generic_app max_app n], args++[cl], st) =
      if st.clock < n then
        (Rerr(Rabort Rtimeout_error), st with clock := 0)
      else
        (Rval [Block partial_app_tag (CodePtr (partial_app_fn_location max_app (rem_args + LENGTH prev_args) (n + LENGTH prev_args)) ::
                                      Number (&rem_args - &(n+1)) ::
                                      clo ::
                                      args ++
                                      prev_args)],
         dec_clock n st) -/
theorem evaluate_generic_app2 {κ φ : Type} (max_app : Nat) :
    ∀ n args (st : bvlSem.state κ φ) rem_args prev_args l clo cl,
      partial_app_fn_location max_app (rem_args + LENGTH prev_args) (n + LENGTH prev_args) ∈ sptree.domain st.code ∧
      n < rem_args ∧
      n + 1 = LENGTH args ∧
      LENGTH prev_args > 0 ∧
      rem_args + LENGTH prev_args < max_app ∧ max_app ≤ max_app_limit ∧
      closSem.get_global 0 st.globals = some (some (global_table max_app)) ∧
      cl = bvlSem.Block partial_app_tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat rem_args) :: clo :: prev_args) →
      bvlSem.evaluate ([generate_generic_app max_app n], args ++ [cl], st) =
        if st.clock < n then
          (.Rerr (.Rabort .Rtimeout_error), { (st : bvlSem.state κ φ) with clock := 0 })
        else
          (.Rval [bvlSem.Block partial_app_tag (bvlSem.CodePtr (partial_app_fn_location max_app (rem_args + LENGTH prev_args) (n + LENGTH prev_args)) ::
                                        bvlSem.Number (Int.ofNat rem_args - Int.ofNat (n + 1)) ::
                                        clo ::
                                        args ++
                                        prev_args)],
           bvlSem.dec_clock n st) := by
  rintro n args s m prev l clo cl ⟨_,lt,ha,hpos,hm,lim,hg,rfl⟩
  unfold max_app_limit at lim
  unfold LENGTH at ha hpos hm
  unfold generate_generic_app
  rw [evalUnder ha lt (by omega) s]
  split
  · rfl
  rw [if_neg (by unfold partial_app_tag closure_tag; decide)]
  let cl := bvlSem.Block partial_app_tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat m) :: clo :: prev)
  let z := bvlSem.Number (Int.ofNat (m-(n+1)))
  let t := bvlSem.dec_clock n s
  have hv := evalTailVar (z::args) cl [] t
  simp only [List.length_cons,← ha,List.cons_append] at hv
  have len : bvlSem.evaluate ([bvl.Op (.BlockOp .LengthBlock) [bvl.Var (n+2)]],z::(args++[cl]),t) =
      (.Rval [bvlSem.Number (Int.ofNat (prev.length+3))],t) := by
    apply evalOp hv
    simp [bvlSem.do_app,cl,LENGTH]
    rfl
  have sub := evalSub (evalConst _ _ 3) len (by simp) (by simp; omega)
  rw [show Int.ofNat (prev.length+3) - Int.ofNat 3 = Int.ofNat prev.length by simp] at sub
  rw [evalLet sub]
  let y := bvlSem.Number (Int.ofNat prev.length)
  let env := y::z::(args++[cl])
  have hcl := evalTailVar (y::z::args) cl [] t
  simp only [List.length_cons,← ha,List.cons_append] at hcl
  have hy : bvlSem.evaluate ([bvl.Var 0],env,t) = (.Rval [y],t) := evalVar (by simp [env]) rfl
  have hz : bvlSem.evaluate ([bvl.Var 1],env,t) = (.Rval [z],t) := evalVar (by simp [env]) rfl
  have ht := evalPlus hy (evalConst _ _ (n+4)) (by omega) (by omega)
  have he := evalElem hcl (i := 2) (v := clo) (by simp) rfl
  have hm' := evalPlus (evalConst _ _ (n+1)) hz (by omega) (by omega)
  rw [show m-(n+1)+(n+1) = m by omega] at hm'
  have hp := evaluate_partial_app_fn_location_code _ _ env t (m+prev.length) (n+prev.length) max_app
    ⟨evalPlus hy hm' (by omega) (by omega),evalPlus hy (evalConst _ _ _) (by omega) (by omega),
      hg,by omega,hm⟩
  have hargs := revArgs args [y,z] [cl] t
  rw [← ha] at hargs
  apply evalOp (revCons hcl (revCons (evalConst _ _ 3) (revCons hy (revCons ht
    (revCons hp (revCons hz (revCons he hargs)))))))
  rw [List.reverse_reverse]
  simp only [cl,y,z,bvlSem.do_app,LENGTH,List.length_cons,numNat]
  rw [if_neg (by simp; omega)]
  simp [TAKE,DROP,Int.ofNat_sub (show args.length ≤ m by omega),ha]

/- HOL4: !total_args prev_args st args cl sub_cl.
    partial_app_fn_location
      max_app
      total_args
      (LENGTH prev_args + (LENGTH args - 1)) ∈ domain st.code ∧
    total_args < max_app ∧ max_app ≤ max_app_limit ∧
    LENGTH args < (total_args + 1) - LENGTH prev_args ∧
    LENGTH args ≠ 0 ∧
    get_global 0 st.globals = SOME (SOME (global_table max_app)) ∧
    unpack_closure cl (prev_args, total_args, sub_cl)
    ⇒
    evaluate ([generate_generic_app max_app (LENGTH args-1)], args++[cl], st) =
    if st.clock < LENGTH args - 1 then
      (Rerr(Rabort Rtimeout_error), st with clock := 0)
    else
      (Rval [Block partial_app_tag
                   (CodePtr (partial_app_fn_location
                               max_app total_args
                               (LENGTH prev_args + (LENGTH args - 1))) ::
                            Number (&(total_args -
                                      (LENGTH prev_args + LENGTH args))) ::
                            sub_cl:: args++ prev_args)],
         dec_clock (LENGTH args - 1) st) -/
theorem evaluate_generic_app_partial {κ φ : Type} (max_app : Nat) :
    ∀ total_args prev_args (st : bvlSem.state κ φ) args cl sub_cl,
      partial_app_fn_location
        max_app
        total_args
        (LENGTH prev_args + (LENGTH args - 1)) ∈ sptree.domain st.code ∧
      total_args < max_app ∧ max_app ≤ max_app_limit ∧
      LENGTH args < (total_args + 1) - LENGTH prev_args ∧
      LENGTH args ≠ 0 ∧
      closSem.get_global 0 st.globals = some (some (global_table max_app)) ∧
      unpack_closure cl (prev_args, total_args, sub_cl) →
      bvlSem.evaluate ([generate_generic_app max_app (LENGTH args - 1)], args ++ [cl], st) =
      if st.clock < LENGTH args - 1 then
        (.Rerr (.Rabort .Rtimeout_error), { (st : bvlSem.state κ φ) with clock := 0 })
      else
        (.Rval [bvlSem.Block partial_app_tag
                     (bvlSem.CodePtr (partial_app_fn_location
                                 max_app total_args
                                 (LENGTH prev_args + (LENGTH args - 1))) ::
                              bvlSem.Number (Int.ofNat (total_args -
                                        (LENGTH prev_args + LENGTH args))) ::
                              sub_cl :: args ++ prev_args)],
           bvlSem.dec_clock (LENGTH args - 1) st) := by
  rintro tot prev st args cl sub ⟨hd,hm,lim,lt,ne,hg,hu⟩
  have len : LENGTH args - 1 + 1 = LENGTH args := by omega
  cases hu with
  | @full l xs n hn =>
    simp only [LENGTH,List.length_nil,Nat.zero_add,Nat.sub_zero] at *
    have e := evaluate_generic_app1 max_app (args.length-1) args st (Num n) l xs _
      ⟨hd,by omega,hm,lim,len,hg,rfl⟩
    rw [natNum n hn,len] at e
    simpa [List.append_nil,LENGTH] using e
  | @part l x prev n hp hn =>
    have pos : 0 < LENGTH prev := by cases prev <;> simp [LENGTH] at *
    unfold LENGTH at *
    rw [Nat.add_comm prev.length] at hd
    have e := evaluate_generic_app2 max_app (args.length-1) args st (Num n) prev l sub _
      ⟨hd,by omega,len,pos,hm,lim,hg,rfl⟩
    unfold LENGTH at e
    have eq : Int.ofNat (Num n) - Int.ofNat args.length = Int.ofNat (Num n - args.length) :=
      (Int.ofNat_sub (by omega : args.length ≤ Num n)).symm
    rw [len,eq,natNum n hn] at e
    rw [Nat.add_comm prev.length (args.length-1),show Num n + prev.length - (prev.length + args.length) =
      Num n - args.length by omega]
    exact e

/- HOL4: !n args st rem_args vs l tag exp clo.
    lookup l st.code = SOME (rem_args + 2, exp, md) ∧
    n + 1 = LENGTH args ∧
    n > rem_args ∧
    n < max_app ∧ max_app ≤ max_app_limit
    ⇒
    evaluate ([generate_generic_app max_app n], args++[Block tag (CodePtr l :: Number (&rem_args) :: vs)], st) =
    if st.clock < rem_args + 1 then (Rerr(Rabort Rtimeout_error), st with clock := 0) else
      case evaluate ([exp],
                     DROP (LENGTH args − (rem_args + 1)) args ++
                     [Block tag (CodePtr l::Number (&rem_args)::vs)],
                     dec_clock (rem_args + 1) st) of
        | (Rval [v], st') =>
            (case
               evaluate
                 ([mk_cl_call (Var 0) (GENLIST (λn. Var (n + 3)) (n − rem_args))],
                  v::Number (&rem_args)::Number (&rem_args − &LENGTH args)::
                      args++[Block tag (CodePtr l::Number (&rem_args)::vs)],
                  st')
             of
               (Rval v,s2) => (Rval [HD v],s2)
             | x => x)
        | x => x -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem jumpList {κ φ : Type} (s : bvlSem.state κ φ) (env : List B)
    (i n : Nat) (xs : List bvl.exp) (hn : n ≤ i) (hi : i < n + xs.length) (lim : n + xs.length ≤ 1000) :
    let vs := bvlSem.Number (Int.ofNat i)::env
    bvlSem.evaluate ([bvl_jump.JumpList n xs],vs,s) =
    bvlSem.evaluate ([xs[i-n]'(by omega)],vs,s) := by
  intro vs
  rw [bvl_jump.JumpList]
  by_cases h : xs.length = 1
  · rw [dif_neg (by omega),dif_pos h]
    have eq : HD xs = xs[i-n]'(by omega) := by
      cases xs with
      | nil => contradiction
      | cons a l => have z : i-n = 0 := by omega
                    simp [HD,z]
    rw [eq]
  rw [dif_neg (by omega),dif_neg h]
  let k := xs.length / 2
  have hz : 0 < k ∧ k < xs.length := by unfold k; omega
  have ht := evalLess (evalConst vs s (n+k))
    (evalVar (env := vs) (i := 0) (v := bvlSem.Number (Int.ofNat i)) (by simp [vs]) rfl)
    (by simp; omega) (by simp; omega)
  simp only [if_pos (show n+xs.length < 1000000 ∧ n+xs.length/2 < 1000000 by omega)]
  unfold mk_const at ht
  rw [evalIf ht]
  by_cases e : i < n+k
  · rw [if_pos (by simp; omega),jumpList s env i n (xs.take k) hn (by simp; omega) (by simp; omega)]
    simp [vs]
  · rw [if_neg (by simp; omega),jumpList s env i (n+k) (xs.drop k) (by omega) (by simp; omega) (by simp; omega)]
    simp [vs,show k+(i-(n+k)) = i-n by omega]
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem jumpGen {κ φ : Type} (s : bvlSem.state κ φ) (env : List B) (i n : Nat)
    (f : Nat → bvl.exp) (h : i < n) (lim : n ≤ 1000) :
    bvlSem.evaluate ([bvl_jump.JumpList 0 (GENLIST f n)],bvlSem.Number (Int.ofNat i)::env,s) =
    bvlSem.evaluate ([f i],bvlSem.Number (Int.ofNat i)::env,s) := by
  rw [jumpList s env i 0 _ (by omega) (by simpa [gen]) (by simpa [gen])]
  simp [gen]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_generic_app_full {κ φ α : Type} (max_app : Nat) (md : metadata) :
    ∀ n args (st : bvlSem.state κ φ) rem_args vs l tag exp (clo : α),
      sptree.lookup l st.code = some (rem_args + 2, exp, md) ∧
      n + 1 = LENGTH args ∧
      n > rem_args ∧
      n < max_app ∧ max_app ≤ max_app_limit →
      bvlSem.evaluate ([generate_generic_app max_app n], args ++ [bvlSem.Block tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat rem_args) :: vs)], st) =
      if st.clock < rem_args + 1 then (.Rerr (.Rabort .Rtimeout_error), { st with clock := 0 }) else
        match bvlSem.evaluate ([exp],
                       DROP (LENGTH args - (rem_args + 1)) args ++
                       [bvlSem.Block tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat rem_args) :: vs)],
                       bvlSem.dec_clock (rem_args + 1) st) with
          | (.Rval [v], st') =>
              (match
                 bvlSem.evaluate
                   ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n + 3)) (n - rem_args))],
                    v :: bvlSem.Number (Int.ofNat rem_args) :: bvlSem.Number (Int.ofNat rem_args - Int.ofNat (LENGTH args)) ::
                        args ++ [bvlSem.Block tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat rem_args) :: vs)],
                    st')
               with
               | (.Rval v, s2) => (.Rval [HD v], s2)
               | x => x)
          | x => x := by
  rintro n args s m vs l tag e _ ⟨hl,ha,lt,hm,lim⟩
  unfold LENGTH at *
  unfold max_app_limit at lim
  let cl := bvlSem.Block tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat m) :: vs)
  let z := bvlSem.Number (Int.ofNat m - Int.ofNat (n+1))
  let y := bvlSem.Number (Int.ofNat m)
  have hv := evalTailVar args cl [] s
  rw [← ha] at hv
  have first := evalSub (evalConst _ _ (n+1)) (evalElem hv (i := 1) (v := y) (by simp) rfl)
    (by simp; omega) (by simp; omega)
  have test := evalLess (evalConst (z::(args++[cl])) s 0) (evalVar (i := 0) (v := z) (by simp) rfl)
    (by simp) (by simp; omega)
  have hvar := evalTailVar (z::args) cl [] s
  simp only [List.length_cons,← ha,List.cons_append] at hvar
  have hget := evalElem hvar (i := 1) (v := y) (by simp) rfl
  unfold generate_generic_app
  rw [evalLet first,evalIf test,if_pos (by simp; omega),bvl_jump.Jump,evalLet hget,
    jumpGen s _ m n _ lt (by omega)]
  let env := y::z::(args++[cl])
  have curr : bvlSem.evaluate (GENLIST (fun i => bvl.Var (i+2+n-m)) (m+1),env,s) =
      (.Rval (args.drop (args.length-(m+1))),s) := by
    have eq : (fun i => bvl.Var (i+2+n-m)) = (fun i => bvl.Var (i+(2+(n-m)))) := by
      funext i; congr 1; omega
    rw [eq,bvlProps.evaluate_genlist_vars _ _ _ _ (by simp [env]; omega)]
    have eq' : args.length - (m+1) = n-m := by omega
    have len : (args.drop (n-m)).length = m+1 := by simp; omega
    simp only [env,DROP,TAKE,eq',Nat.add_comm 2 (n-m),List.drop_succ_cons]
    rw [List.drop_append_of_le_length (by omega),← len,List.take_left]
  have hcl := evalTailVar (y::z::args) cl [] s
  simp only [List.length_cons,← ha,List.cons_append] at hcl
  have hp := evalElem hcl (i := 0) (v := .CodePtr l) (by simp) rfl
  have look : sptree.lookup l s.code = some (((args.drop (args.length-(m+1)))++[cl]).length,e,md) := by
    rw [hl]; simp; omega
  have call := evalDirect (k := m) (evalAppend (evalAppend curr hcl) hp) look
  simp only [List.append_assoc,List.singleton_append] at call
  rw [bvlSem.evaluate_def.2.2.2.2.1,call]
  by_cases timeout : s.clock < m+1
  · rw [if_pos timeout,if_pos timeout]
  rw [if_neg timeout,if_neg timeout]
  unfold cl DROP
  generalize eq : bvlSem.evaluate ([e],_,_) = out
  rcases out with ⟨r,t⟩
  cases r with
  | Rerr => rfl
  | Rval vals =>
    obtain ⟨v,rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ eq
    simp only [List.singleton_append,List.cons_append,List.nil_append,← ha,z,y]
    generalize he : bvlSem.evaluate _ = ret
    rcases ret with ⟨q,u⟩
    cases q with
    | Rerr => rfl
    | Rval ws =>
      obtain ⟨w,rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ he
      rfl

/- HOL4: l < LENGTH env
   ⇒
   evaluate (GENLIST (λn. Var (n + 3)) l, a::b::c::env, st) =
   evaluate (GENLIST (λn. Var (n + 1)) l, a::env, st) -/
theorem mk_cl_lem {κ φ : Type} (l : Nat) (env : List B) (a b c : B) (st : bvlSem.state κ φ) :
    l < LENGTH env →
      bvlSem.evaluate (GENLIST (fun n => bvl.Var (n + 3)) l, a :: b :: c :: env, st) =
      bvlSem.evaluate (GENLIST (fun n => bvl.Var (n + 1)) l, a :: env, st) := by
  intro h
  unfold LENGTH at h
  rw [bvlProps.evaluate_genlist_vars _ _ _ _ (by simp; omega),
      bvlProps.evaluate_genlist_vars _ _ _ _ (by simp; omega)]
  rfl

/- HOL4: evaluate ([mk_cl_call (Var 0) (GENLIST (λn. Var (n + 3)) (LENGTH args' − (n + 1)))],
                               v::a::b::(args' ++ [Block tag (CodePtr p::Number (&n)::xs)]),
                               st')
   =
   evaluate ([mk_cl_call (Var 0) (GENLIST (λn. Var (n + 1)) (LENGTH args' − (n + 1)))],
                               v::(args' ++ [Block tag (CodePtr p::Number (&n)::xs)]),
                               st') -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem callShift {κ φ : Type} (s : bvlSem.state κ φ)
    (u w : List B) (c d : bvl.exp) (f g : Nat → bvl.exp) (n : Nat)
    (hc : ∀ t : bvlSem.state κ φ, bvlSem.evaluate ([c],u,t) = bvlSem.evaluate ([d],w,t))
    (ha : ∀ i < n, ∀ t : bvlSem.state κ φ, bvlSem.evaluate ([f i],u,t) = bvlSem.evaluate ([g i],w,t)) :
    bvlSem.evaluate ([mk_cl_call c (GENLIST f n)],u,s) =
      bvlSem.evaluate ([mk_cl_call d (GENLIST g n)],w,s) := by
  have elem (i : Nat) (t : bvlSem.state κ φ) :
      bvlSem.evaluate ([bvl.mk_elem_at c i],u,t) = bvlSem.evaluate ([bvl.mk_elem_at d i],w,t) := by
    unfold bvl.mk_elem_at
    conv => lhs; rw [bvlSem.evaluate]
    conv => rhs; rw [bvlSem.evaluate]
    rw [hc]
  have seq (x y : bvl.exp) (xs ys : List bvl.exp)
      (hx : ∀ t : bvlSem.state κ φ, bvlSem.evaluate ([x],u,t) = bvlSem.evaluate ([y],w,t))
      (ht : ∀ t : bvlSem.state κ φ, bvlSem.evaluate (xs,u,t) = bvlSem.evaluate (ys,w,t))
      (nx : xs ≠ []) (ny : ys ≠ []) (t : bvlSem.state κ φ) :
      bvlSem.evaluate (x::xs,u,t) = bvlSem.evaluate (y::ys,w,t) := by
    cases xs with
    | nil => contradiction
    | cons a xs =>
      cases ys with
      | nil => contradiction
      | cons b ys =>
        conv => lhs; rw [bvlSem.evaluate]
        conv => rhs; rw [bvlSem.evaluate]
        rw [hx]
        simp only [ht]
  have tailEq (xs ys : List bvl.exp)
      (ht : ∀ t : bvlSem.state κ φ, bvlSem.evaluate (c::xs,u,t) = bvlSem.evaluate (d::ys,w,t))
      (t : bvlSem.state κ φ) :
      bvlSem.evaluate (GENLIST f n ++ c::xs,u,t) = bvlSem.evaluate (GENLIST g n ++ d::ys,w,t) := by
    induction n generalizing f g t with
    | zero => exact ht t
    | succ n ih =>
      rw [genCons,genCons g,List.cons_append,List.cons_append]
      exact seq _ _ _ _ (ha 0 (by omega)) (ih _ _ (fun i hi => ha (i+1) (by omega)))
        (by simp) (by simp) t
  have callEq (xs ys : List bvl.exp)
      (ht : ∀ t : bvlSem.state κ φ, bvlSem.evaluate (c::xs,u,t) = bvlSem.evaluate (d::ys,w,t))
      (k : Nat) (p : Option Nat) (t : bvlSem.state κ φ) :
      bvlSem.evaluate ([bvl.Call k p (GENLIST f n ++ c::xs)],u,t) =
      bvlSem.evaluate ([bvl.Call k p (GENLIST g n ++ d::ys)],w,t) := by
    conv => lhs; rw [bvlSem.evaluate]
    conv => rhs; rw [bvlSem.evaluate]
    rw [tailEq xs ys ht]
  have h1 := callEq _ _ (seq _ _ _ _ hc (elem 0) (by simp) (by simp))
  have h2 := callEq _ _ hc
  have test (op : closLang.op) :
      bvlSem.evaluate ([bvl.Op op [bvl.mk_elem_at c 1]],u,s) =
      bvlSem.evaluate ([bvl.Op op [bvl.mk_elem_at d 1]],w,s) := by
    conv => lhs; rw [bvlSem.evaluate]
    conv => rhs; rw [bvlSem.evaluate]
    rw [elem]
  have len (h : Nat → bvl.exp) : (GENLIST h n).length = n := by simp [gen]
  simp only [mk_cl_call,len]
  conv => lhs; rw [bvlSem.evaluate]
  conv => rhs; rw [bvlSem.evaluate]
  rw [test]
  simp only [h1,h2]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_mk_cl_simpl {κ φ : Type} (args' xs : List B) (n p tag : Nat) (v a b : B)
    (st' : bvlSem.state κ φ) :
    bvlSem.evaluate ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n + 3)) (LENGTH args' - (n + 1)))],
                                  v :: a :: b :: (args' ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)]),
                                  st')
      =
      bvlSem.evaluate ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n + 1)) (LENGTH args' - (n + 1)))],
                                  v :: (args' ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)]),
                                  st') := by
  apply callShift
  · intro t; simp [bvlSem.evaluate,LENGTH,EL,HD]
  · intro i hi t
    simp only [LENGTH] at hi
    rw [bvlSem.evaluate]
    conv => rhs; rw [bvlSem.evaluate]
    simp only [LENGTH,List.length_cons,List.length_append,List.length_nil]
    rw [if_pos (by omega),if_pos (by omega)]
    rfl

/- HOL4: !cl env s tag p n args args' exp exp2 xs.
    evaluate ([cl],env,s) = (Rval [Block tag (CodePtr p::Number &n::xs)], s) ∧
    evaluate (args,env,s) = (Rval args', s) ∧
    lookup p s.code = SOME (n+2, exp, md) ∧
    (?md1. lookup (generic_app_fn_location (LENGTH args' - 1)) s.code =
      SOME (LENGTH args' + 1,
            generate_generic_app max_app (LENGTH args' - 1), md1)) ∧
    LENGTH args' - 1 ≥ n ∧
    LENGTH args' ≤ max_app ∧ max_app ≤ max_app_limit ∧
    LENGTH args ≠ 0
    ⇒
    evaluate ([mk_cl_call cl args],env,s) =
     if n = LENGTH args - 1 then
       if s.clock < LENGTH args
       then (Rerr(Rabort Rtimeout_error),s with clock := 0)
       else evaluate ([exp],
                   args' ++ [Block tag (CodePtr p::Number (&(LENGTH args − 1))::xs)],
                   dec_clock (LENGTH args) s)
     else
         if s.clock < n + 2
         then (Rerr(Rabort Rtimeout_error),s with clock := 0)
         else
         case evaluate ([exp],
                     DROP (LENGTH args' − (n + 1)) args' ++ [Block tag (CodePtr p::Number (&n)::xs)],
                     dec_clock (n + 2) s)
           of
            | (Rval [v],st') =>
                (case evaluate ([mk_cl_call (Var 0) (GENLIST (λn. Var (n + 1)) (LENGTH args' − (n + 1)))],
                              v::(args' ++ [Block tag (CodePtr p::Number (&n)::xs)]),
                              st') of
                    | (Rval v,s2) => (Rval [HD v],s2)
                    | x => x)
            | x => x -/
theorem evaluate_mk_cl_call {κ φ α : Type} (max_app : Nat) (md : metadata) :
    ∀ cl env (s : bvlSem.state κ φ) tag p n args args' exp (exp2 : α) xs,
      bvlSem.evaluate ([cl], env, s) = (.Rval [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)], s) ∧
      bvlSem.evaluate (args, env, s) = (.Rval args', s) ∧
      sptree.lookup p s.code = some (n + 2, exp, md) ∧
      (∃ md1, sptree.lookup (generic_app_fn_location (LENGTH args' - 1)) s.code =
        some (LENGTH args' + 1,
              generate_generic_app max_app (LENGTH args' - 1), md1)) ∧
      LENGTH args' - 1 ≥ n ∧
      LENGTH args' ≤ max_app ∧ max_app ≤ max_app_limit ∧
      LENGTH args ≠ 0 →
      bvlSem.evaluate ([mk_cl_call cl args], env, s) =
       if n = LENGTH args - 1 then
         if s.clock < LENGTH args
         then (.Rerr (.Rabort .Rtimeout_error), { s with clock := 0 })
         else bvlSem.evaluate ([exp],
                     args' ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat (LENGTH args - 1)) :: xs)],
                     bvlSem.dec_clock (LENGTH args) s)
       else
           if s.clock < n + 2
           then (.Rerr (.Rabort .Rtimeout_error), { s with clock := 0 })
           else
           match bvlSem.evaluate ([exp],
                       DROP (LENGTH args' - (n + 1)) args' ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)],
                       bvlSem.dec_clock (n + 2) s)
             with
              | (.Rval [v], st') =>
                  (match bvlSem.evaluate ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n + 1)) (LENGTH args' - (n + 1)))],
                                v :: (args' ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)]),
                                st') with
                      | (.Rval v, s2) => (.Rval [HD v], s2)
                      | x => x)
              | x => x := by
  rintro cl env s tag p n args vs e _ xs ⟨hc,ha,hl,⟨md1,hg⟩,hn,hm,hlim,hne⟩
  have len := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ ha
  unfold LENGTH at *
  let v := bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)
  have he := evalElem hc (i := 1) (v := .Number (Int.ofNat n)) (by simp) rfl
  have test : bvlSem.evaluate ([bvl.Op (.BlockOp (.EqualConst (.Int (Int.ofNat (args.length-1)))))
      [bvl.mk_elem_at cl 1]],env,s) = (.Rval [bvlSem.Boolv (n = args.length-1)],s) := by
    apply evalOp he
    simp [bvlSem.do_app]
    congr 1
    apply propext
    omega
  conv => lhs; unfold mk_cl_call
  rw [evalIf test]
  by_cases heq : n = args.length-1
  · rw [if_pos heq,if_pos heq]
    have hp := evalElem hc (i := 0) (v := .CodePtr p) (by simp) rfl
    have look : sptree.lookup p s.code = some ((vs++[v]).length,e,md) := by
      rw [hl,show (vs++[v]).length = n+2 by simp; omega]
    have call := evalDirect (k := args.length-1) (evalAppend (evalAppend ha hc) hp) look
    rw [show args.length-1+1 = args.length by omega] at call
    simpa only [List.append_assoc,List.singleton_append,heq] using call
  · rw [if_neg heq,if_neg heq]
    rw [bvlSem.evaluate,evalAppend ha hc]
    have find : bvlSem.find_code (some (generic_app_fn_location (args.length-1))) (vs++[v]) s.code =
        some (vs++[v],generate_generic_app max_app (vs.length-1)) := by
      simp [bvlSem.find_code,len,hg]
    unfold v at find
    simp only [bvlSem.fix_clock,Nat.min_self,find]
    by_cases zero : s.clock < 0+1
    · rw [dif_pos zero,if_pos (by omega)]
    rw [dif_neg zero]
    have ha' : vs.length-1+1 = vs.length := by omega
    have h := evaluate_generic_app_full max_app md (vs.length-1) vs (bvlSem.dec_clock 1 s)
      n xs p tag e () ⟨hl,ha',by omega,by omega,hlim⟩
    unfold LENGTH at h
    rw [h,show vs.length-1-n = vs.length-(n+1) by omega]
    simp only [bvlSem.dec_clock,Nat.sub_sub,show 1+(n+1) = n+2 by omega]
    by_cases ht : s.clock < n+2
    · rw [if_pos ht,if_pos (by omega)]
    rw [if_neg ht,if_neg (by omega)]
    generalize bvlSem.evaluate ([e],_,_) = out
    rcases out with ⟨(_|_),t⟩
    · rename_i l
      rcases l with _|⟨a,_|⟨b,bs⟩⟩ <;> try rfl
      simp only [List.cons_append]
      have shift := evaluate_mk_cl_simpl vs xs n p tag a (bvlSem.Number (Int.ofNat n))
        (bvlSem.Number (Int.ofNat n - Int.ofNat vs.length)) t
      unfold LENGTH at shift
      rw [shift]
    · rfl

/- HOL4: !num_args args' num_args' prev_args tag num tag' l l' fvs exp md code.
    lookup l code = SOME (LENGTH args' + LENGTH prev_args + 1,exp,md) /\
    LENGTH prev_args ≠ 0 ∧
    LENGTH prev_args < num_args ∧
    num_args = LENGTH prev_args + LENGTH args'
    ⇒
    !st. evaluate ([generate_partial_app_closure_fn (num_args - 1) (LENGTH prev_args - 1)],
           DROP (LENGTH args' + LENGTH prev_args − num_args) args' ++
           [Block tag (l'::num::Block tag' (CodePtr l::num_args'::fvs)::prev_args)],
           (st with code := code)) =
     if st.clock = 0 then
       (Rerr(Rabort Rtimeout_error), (st with code := code))
     else
       evaluate ([exp],
              DROP (LENGTH args' + LENGTH prev_args − num_args) args'++prev_args++[Block tag' (CodePtr l::num_args'::fvs)],
              dec_clock 1 (st with code := code)) -/
theorem evaluate_partial_app_fn {κ φ : Type} :
    ∀ num_args args' num_args' prev_args tag num tag' l l' fvs exp md code,
      sptree.lookup l code = some (LENGTH args' + LENGTH prev_args + 1, exp, md) ∧
      LENGTH prev_args ≠ 0 ∧
      LENGTH prev_args < num_args ∧
      num_args = LENGTH prev_args + LENGTH args' →
      ∀ (st : bvlSem.state κ φ), bvlSem.evaluate ([generate_partial_app_closure_fn (num_args - 1) (LENGTH prev_args - 1)],
             DROP (LENGTH args' + LENGTH prev_args - num_args) args' ++
             [bvlSem.Block tag (l' :: num :: bvlSem.Block tag' (bvlSem.CodePtr l :: num_args' :: fvs) :: prev_args)],
             ({ st with code := code })) =
       if st.clock = 0 then
         (.Rerr (.Rabort .Rtimeout_error), ({ st with code := code }))
       else
         bvlSem.evaluate ([exp],
                DROP (LENGTH args' + LENGTH prev_args - num_args) args' ++ prev_args ++ [bvlSem.Block tag' (bvlSem.CodePtr l :: num_args' :: fvs)],
                bvlSem.dec_clock 1 ({ st with code := code })) := by
  rintro n args arg prev t num tag l ptr fvs e md code ⟨hl,ne,lt,eq⟩ st
  let cl := bvlSem.Block tag (bvlSem.CodePtr l :: arg :: fvs)
  let b := bvlSem.Block t (ptr::num::cl::prev)
  let s := { st with code := code }
  unfold LENGTH at *
  have first := evalElem (evalTailVar args b [] s) (i := 2) (v := cl) (by simp) rfl
  have curr : bvlSem.evaluate (GENLIST (fun i => bvl.Var (i+1)) args.length,cl::(args++[b]),s) =
      (.Rval args,s) := by
    simpa [TAKE,DROP] using bvlProps.evaluate_genlist_vars 1 (cl::(args++[b])) args.length s (by simp)
  have old := (evalGen _ _ prev _ (evalGet [ptr,num,cl] (cl::args) t [] prev s)).1
  have head : bvlSem.evaluate ([bvl.Var 0],cl::(args++[b]),s) = (.Rval [cl],s) :=
    evalVar (by simp) rfl
  have func := evalElem head (i := 0) (v := bvlSem.CodePtr l) (by simp) rfl
  have all := evalAppend (evalAppend (evalAppend curr old) head) func
  have hlook : sptree.lookup l s.code = some ((args++prev++[cl]).length,e,md) := by
    simpa [s] using hl
  have call := evalDirect (k := 0) all hlook
  rw [show args.length + prev.length - n = 0 by omega]
  simp only [DROP,List.drop_zero,generate_partial_app_closure_fn,
    show n-1-(prev.length-1) = args.length by omega,show prev.length-1+1 = prev.length by omega]
  rw [bvlSem.evaluate,first]
  simp only [bvlSem.fix_clock,Nat.min_self,List.singleton_append]
  simp only [List.append_assoc,List.singleton_append,Nat.lt_one_iff] at call
  by_cases he : st.clock = 0
  · simpa [s,b,cl,List.append_assoc,he] using call
  · simpa [s,b,cl,List.append_assoc,he] using call

/- HOL4: MAP (I ## I ## FST)
    (MAP (λ(n,args,exp). (n,args,exp,f n args exp)) aux) = aux -/
theorem MAP_erase_metadata {α β γ δ : Type} (f : α → β → γ → δ) (aux : List (α × β × γ)) :
    MAP (Prod.map HOL.I (Prod.map HOL.I Prod.fst))
      (MAP (fun (n, args, exp) => (n, args, exp, f n args exp)) aux) = aux := by
  induction aux with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

/- HOL4: add_args cl arg_env = SOME func
   ⇒
   add_args cl (args ++ arg_env) = add_args func args -/
theorem add_args_append (cl func : C) (arg_env args : List C) :
    add_args cl arg_env = some func →
      add_args cl (args ++ arg_env) = add_args func args := by
  cases cl <;> simp [add_args] <;> rintro rfl <;> simp [add_args]

/- HOL4: ~cl_rel max_app f refs code (env,ys) (Number i) cl ∧
   ~cl_rel max_app f refs code (env,ys) (Word64 w) cl ∧
   ~cl_rel max_app f refs code (env,ys) (RefPtr b p) cl ∧
   ~cl_rel max_app f refs code (env,ys) (Block tag xs) cl ∧
   ~cl_rel max_app f refs code (env,ys) (ByteVector bs) cl -/
theorem cl_rel_F {α : Type} (max_app : Nat) (f : set Nat) (refs : Refs) (code : Code α)
    (env xs : List C) (ys : List B) (i : Int) (w : word64) (b : Prop) (p tag : Nat)
    (bs : List word8) (cl : B) :
    ¬cl_rel max_app f refs code (env, ys) (closSem.Number i) cl ∧
      ¬cl_rel max_app f refs code (env, ys) (closSem.Word64 w) cl ∧
      ¬cl_rel max_app f refs code (env, ys) (closSem.RefPtr b p) cl ∧
      ¬cl_rel max_app f refs code (env, ys) (closSem.Block tag xs) cl ∧
      ¬cl_rel max_app f refs code (env, ys) (closSem.ByteVector bs) cl := by
  repeat' first | constructor | intro h; cases h

/- HOL4: !cl args p i tag xs.
   add_args cl args ≠ SOME (RefPtr b p) ∧
   add_args cl args ≠ SOME (Number i) ∧
   add_args cl args ≠ SOME (Word64 w) ∧
   add_args cl args ≠ SOME (Block tag xs) ∧
   add_args cl args ≠ SOME (ByteVector bs) -/
theorem add_args_F (b : Prop) (w : word64) (bs : List word8) :
    ∀ cl args p i tag xs,
      add_args cl args ≠ some (closSem.RefPtr b p) ∧
      add_args cl args ≠ some (closSem.Number i) ∧
      add_args cl args ≠ some (closSem.Word64 w) ∧
      add_args cl args ≠ some (closSem.Block tag xs) ∧
      add_args cl args ≠ some (closSem.ByteVector bs) := by
  intro cl; cases cl <;> simp [add_args]

/- HOL4: (v_rel max_app f refs code Unit y ⇔ (y = Unit)) ∧
   (v_rel max_app f refs code x Unit ⇔ (x = Unit)) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {α : Type} {m : Nat} {f : fmap Nat Nat} {r : Refs} {c : Code α}

theorem vsIff {xs ys} : clos_to_bvlProof.Aux.vs m f r c xs ys ↔ LIST_REL (v_rel m f r c) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> constructor <;> intro h <;> cases h <;> constructor
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      constructor
      · intro h
        cases h with
        | cons a b => exact ⟨a,ih.mp b⟩
      · intro h
        exact .cons h.1 (ih.mpr h.2)

theorem blockIff (t : Nat) (xs : List C) (y : B) :
    v_rel m f r c (.Block t xs) y ↔
    ∃ ys, y = bvlSem.Block (clos_tag_shift t) ys ∧ LIST_REL (v_rel m f r c) xs ys := by
  constructor
  · intro h
    cases h with
    | block _ hv => exact ⟨_,rfl,vsIff.mp hv⟩
    | closure _ hc => cases hc
    | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
  · rintro ⟨_,rfl,h⟩
    exact .block _ (vsIff.mpr h)

theorem emptyBlock (t : Nat) (ht : t < 30) (x : C) (y : B) :
    (v_rel m f r c (.Block t []) y ↔ y = .Block t []) ∧
    (v_rel m f r c x (.Block t []) ↔ x = .Block t []) := by
  have e : clos_tag_shift t = t := if_pos ht
  constructor
  · rw [blockIff, e]
    constructor
    · rintro ⟨_ | ⟨a,l⟩, rfl, h⟩ <;> simp_all [LIST_REL]
    · rintro rfl; exact ⟨[],rfl,True.intro⟩
  · constructor
    · intro h
      generalize eq : bvlSem.Block t [] = z at h
      cases h <;> simp [clos_tag_shift] at eq
      case block hv =>
        obtain ⟨h₁,h₂⟩ := eq
        cases h₂
        cases hv
        congr 1
        split at h₁ <;> omega
    · rintro rfl
      apply (blockIff ..).mpr
      exact ⟨[], by rw [e], True.intro⟩

theorem listLen {β γ : Type} {R : β → γ → Prop} {xs ys} (h : LIST_REL R xs ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih h.2)
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem v_rel_Unit {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs) (code : Code α)
    (x : C) (y : B) :
    (v_rel max_app f refs code closSem.Unit y ↔ (y = bvlSem.Unit)) ∧
      (v_rel max_app f refs code x bvlSem.Unit ↔ (x = closSem.Unit)) := by
  exact emptyBlock tuple_tag (by decide) x y

/- HOL4: (v_rel max_app f refs code (Boolv b) y ⇔ (y = Boolv b)) ∧
   (v_rel max_app f refs code x (Boolv b) ⇔ (x = Boolv b)) -/
theorem v_rel_Boolv {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs) (code : Code α)
    (b : Prop) (x : C) (y : B) :
    (v_rel max_app f refs code (closSem.Boolv b) y ↔ (y = bvlSem.Boolv b)) ∧
      (v_rel max_app f refs code x (bvlSem.Boolv b) ↔ (x = closSem.Boolv b)) := by
  exact emptyBlock (bool_to_tag b) (by unfold bool_to_tag; split <;> decide) x y

/- HOL4: (v_rel max_app f refs code (RefPtr b p) y ⇔ ∃r2. y = RefPtr b r2 ∧ FLOOKUP f p = SOME r2) ∧
  (v_rel max_app f refs code (Block tag xs) y ⇔
   ∃ys. y = Block (clos_tag_shift tag) ys ∧ LIST_REL (v_rel max_app f refs code) xs ys) ∧
  (v_rel max_app f refs code (ByteVector bs) y ⇔
   ∃p. y = RefPtr T p ∧ FLOOKUP refs p = SOME (ByteArray T bs) ∧ p ∉ FRANGE f) ∧
  (v_rel max_app f refs code (Number i) y ⇔ y = Number i) ∧ (v_rel max_app f refs code y (Number i) ⇔ y = Number i) ∧
  (v_rel max_app f refs code (Word64 i) y ⇔ y = Word64 i) ∧ (v_rel max_app f refs code y (Word64 i) ⇔ y = Word64 i) ∧
  (v_rel max_app f refs code (Closure loc args env num_args exp) y ⇔
   (∃env' fvs n p ys.
      y = Block closure_tag (CodePtr p::Number n::ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
      cl_rel max_app (FRANGE f) refs code (env',fvs) (Closure loc args env num_args exp)
        (Block closure_tag (CodePtr p::Number n::ys))) ∨
   ∃arg_env cl cl' env' fvs num_args' ys.
     y =
     Block partial_app_tag
       (CodePtr (partial_app_fn_location max_app (num_args' − 1) (LENGTH ys − 1))::
          Number (&(num_args' − 1 − LENGTH arg_env))::cl'::ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
     LIST_REL (v_rel max_app f refs code) arg_env ys ∧ arg_env ≠ [] ∧ LENGTH arg_env < num_args' ∧
     (∃md.
        lookup (partial_app_fn_location max_app (num_args' − 1) (LENGTH ys − 1)) code =
        SOME (num_args' − LENGTH arg_env + 1,generate_partial_app_closure_fn (num_args' − 1) (LENGTH ys − 1),md)) ∧
     add_args cl arg_env = SOME (Closure loc args env num_args exp) ∧ get_num_args cl = SOME num_args' ∧
     cl_rel max_app (FRANGE f) refs code (env',fvs) cl cl') ∧
  (v_rel max_app f refs code (Recclosure loc args env exp k) y ⇔
   (∃env' fvs n p ys.
      y = Block closure_tag (CodePtr p::Number n::ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
      cl_rel max_app (FRANGE f) refs code (env',fvs) (Recclosure loc args env exp k)
        (Block closure_tag (CodePtr p::Number n::ys))) ∨
   ∃arg_env cl cl' env' fvs num_args ys.
     y =
     Block partial_app_tag
       (CodePtr (partial_app_fn_location max_app (num_args − 1) (LENGTH ys − 1))::
          Number (&(num_args − 1 − LENGTH arg_env))::cl'::ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
     LIST_REL (v_rel max_app f refs code) arg_env ys ∧ arg_env ≠ [] ∧ LENGTH arg_env < num_args ∧
     (∃md.
        lookup (partial_app_fn_location max_app (num_args − 1) (LENGTH ys − 1)) code =
        SOME (num_args − LENGTH arg_env + 1,generate_partial_app_closure_fn (num_args − 1) (LENGTH ys − 1),md)) ∧
     add_args cl arg_env = SOME (Recclosure loc args env exp k) ∧ get_num_args cl = SOME num_args ∧
     cl_rel max_app (FRANGE f) refs code (env',fvs) cl cl') -/
theorem v_rel_SIMP {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs) (code : Code α)
    (b : Prop) (p tag num_args k : Nat) (xs args env : List C) (y : B) (x : C) (bs : List word8)
    (i : Int) (w : word64) (loc : Option Nat) (body : exp) (fns : Fns) :
    (v_rel max_app f refs code (closSem.RefPtr b p) y ↔ ∃ r2, y = bvlSem.RefPtr b r2 ∧ FLOOKUP f p = some r2) ∧
      (v_rel max_app f refs code (closSem.Block tag xs) y ↔
       ∃ ys, y = bvlSem.Block (clos_tag_shift tag) ys ∧ LIST_REL (v_rel max_app f refs code) xs ys) ∧
      (v_rel max_app f refs code (closSem.ByteVector bs) y ↔
       ∃ p, y = bvlSem.RefPtr True p ∧ FLOOKUP refs p = some (bvlSem.ByteArray True bs) ∧ p ∉ FRANGE f) ∧
      (v_rel max_app f refs code (closSem.Number i) y ↔ y = bvlSem.Number i) ∧ (v_rel max_app f refs code x (bvlSem.Number i) ↔ x = closSem.Number i) ∧
      (v_rel max_app f refs code (closSem.Word64 w) y ↔ y = bvlSem.Word64 w) ∧ (v_rel max_app f refs code x (bvlSem.Word64 w) ↔ x = closSem.Word64 w) ∧
      (v_rel max_app f refs code (closSem.Closure loc args env num_args body) y ↔
       (∃ env' fvs n p ys,
          y = bvlSem.Block closure_tag (bvlSem.CodePtr p :: bvlSem.Number n :: ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
          cl_rel max_app (FRANGE f) refs code (env', fvs) (closSem.Closure loc args env num_args body)
            (bvlSem.Block closure_tag (bvlSem.CodePtr p :: bvlSem.Number n :: ys))) ∨
       ∃ arg_env cl cl' env' fvs num_args' ys,
         y =
         bvlSem.Block partial_app_tag
           (bvlSem.CodePtr (partial_app_fn_location max_app (num_args' - 1) (LENGTH ys - 1)) ::
              bvlSem.Number (Int.ofNat (num_args' - 1 - LENGTH arg_env)) :: cl' :: ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
         LIST_REL (v_rel max_app f refs code) arg_env ys ∧ arg_env ≠ [] ∧ LENGTH arg_env < num_args' ∧
         (∃ md,
            sptree.lookup (partial_app_fn_location max_app (num_args' - 1) (LENGTH ys - 1)) code =
            some (num_args' - LENGTH arg_env + 1, generate_partial_app_closure_fn (num_args' - 1) (LENGTH ys - 1), md)) ∧
         add_args cl arg_env = some (closSem.Closure loc args env num_args body) ∧ get_num_args cl = some num_args' ∧
         cl_rel max_app (FRANGE f) refs code (env', fvs) cl cl') ∧
      (v_rel max_app f refs code (closSem.Recclosure loc args env fns k) y ↔
       (∃ env' fvs n p ys,
          y = bvlSem.Block closure_tag (bvlSem.CodePtr p :: bvlSem.Number n :: ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
          cl_rel max_app (FRANGE f) refs code (env', fvs) (closSem.Recclosure loc args env fns k)
            (bvlSem.Block closure_tag (bvlSem.CodePtr p :: bvlSem.Number n :: ys))) ∨
       ∃ arg_env cl cl' env' fvs num_args ys,
         y =
         bvlSem.Block partial_app_tag
           (bvlSem.CodePtr (partial_app_fn_location max_app (num_args - 1) (LENGTH ys - 1)) ::
              bvlSem.Number (Int.ofNat (num_args - 1 - LENGTH arg_env)) :: cl' :: ys) ∧ LIST_REL (v_rel max_app f refs code) env' fvs ∧
         LIST_REL (v_rel max_app f refs code) arg_env ys ∧ arg_env ≠ [] ∧ LENGTH arg_env < num_args ∧
         (∃ md,
            sptree.lookup (partial_app_fn_location max_app (num_args - 1) (LENGTH ys - 1)) code =
            some (num_args - LENGTH arg_env + 1, generate_partial_app_closure_fn (num_args - 1) (LENGTH ys - 1), md)) ∧
         add_args cl arg_env = some (closSem.Recclosure loc args env fns k) ∧ get_num_args cl = some num_args ∧
         cl_rel max_app (FRANGE f) refs code (env', fvs) cl cl') := by
  refine ⟨?_,blockIff ..,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · intro h
      cases h with
      | ptr _ h => exact ⟨_,rfl,h⟩
      | closure _ hc => cases hc
      | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
    · rintro ⟨_,rfl,h⟩; exact .ptr _ h
  · constructor
    · intro h
      cases h with
      | bytes h k => exact ⟨_,rfl,h,k⟩
      | closure _ hc => cases hc
      | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
    · rintro ⟨_,rfl,h,k⟩; exact .bytes h k
  · constructor
    · intro h
      cases h with
      | num => rfl
      | closure _ hc => cases hc
      | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
    · rintro rfl; exact .num _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num _
  · constructor
    · intro h
      cases h with
      | word => rfl
      | closure _ hc => cases hc
      | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
    · rintro rfl; exact .word _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word _
  · constructor
    · intro h
      cases h with
      | closure hv hc => exact .inl ⟨_,_,_,_,_,rfl,vsIff.mp hv,hc⟩
      | part hv hw hn hl hp ha hg hc =>
        exact .inr ⟨_,_,_,_,_,_,_,rfl,vsIff.mp hv,vsIff.mp hw,hn,hl,hp,ha,hg,hc⟩
    · rintro (⟨_,_,_,_,_,rfl,hv,hc⟩ | ⟨_,_,_,_,_,_,_,rfl,hv,hw,hn,hl,hp,ha,hg,hc⟩)
      · exact .closure (vsIff.mpr hv) hc
      · exact .part (vsIff.mpr hv) (vsIff.mpr hw) hn hl hp ha hg hc
  · constructor
    · intro h
      cases h with
      | closure hv hc => exact .inl ⟨_,_,_,_,_,rfl,vsIff.mp hv,hc⟩
      | part hv hw hn hl hp ha hg hc =>
        exact .inr ⟨_,_,_,_,_,_,_,rfl,vsIff.mp hv,vsIff.mp hw,hn,hl,hp,ha,hg,hc⟩
    · rintro (⟨_,_,_,_,_,rfl,hv,hc⟩ | ⟨_,_,_,_,_,_,_,rfl,hv,hw,hn,hl,hp,ha,hg,hc⟩)
      · exact .closure (vsIff.mpr hv) hc
      · exact .part (vsIff.mpr hv) (vsIff.mpr hw) hn hl hp ha hg hc

/- HOL4: !xs1 xs2.
      EVERY2 (v_rel max_app f1 refs code) xs1 xs2 /\
      env_rel max_app f1 refs code ys1 ys2 ==>
      env_rel max_app f1 refs code (xs1 ++ ys1) (xs2 ++ ys2) -/
theorem env_rel_APPEND {α : Type} (max_app : Nat) (f1 : fmap Nat Nat) (refs : Refs) (code : Code α)
    (ys1 : List C) (ys2 : List B) :
    ∀ xs1 xs2,
      LIST_REL (v_rel max_app f1 refs code) xs1 xs2 ∧
      env_rel max_app f1 refs code ys1 ys2 →
      env_rel max_app f1 refs code (xs1 ++ ys1) (xs2 ++ ys2) := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL]
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil => exact False.elim h.1
    | cons => exact ⟨h.1.1,ih _ ⟨h.1.2,h.2⟩⟩

/- HOL4: !xs ys.
      LIST_REL (v_rel max_app f refs code) xs ys ==>
      env_rel max_app f refs code xs (ys ++ ts) -/
theorem list_rel_IMP_env_rel {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) (ts : List B) :
    ∀ xs ys,
      LIST_REL (v_rel max_app f refs code) xs ys →
      env_rel max_app f refs code xs (ys ++ ts) := by
  intro xs ys h
  simpa using env_rel_APPEND max_app f refs code [] ts xs ys ⟨h, by simp [env_rel]⟩

/- HOL4: !env1 env2.
      env_rel max_app f refs code env1 env2 ==>
      LENGTH env1 <= LENGTH env2 -/
theorem env_rel_IMP_LENGTH {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) :
    ∀ env1 env2,
      env_rel max_app f refs code env1 env2 →
      LENGTH env1 ≤ LENGTH env2 := by
  intro xs
  induction xs with
  | nil => simp [LENGTH]
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil => contradiction
    | cons => exact Nat.succ_le_succ (ih _ h.2)

/- HOL4: !env env2 n.
      n < LENGTH env /\ env_rel max_app f refs code env env2 ==>
      n < LENGTH env2 /\ v_rel max_app f refs code (EL n env) (EL n env2) -/
theorem LESS_LENGTH_env_rel_IMP {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) :
    ∀ env env2 n,
      n < LENGTH env ∧ env_rel max_app f refs code env env2 →
      n < LENGTH env2 ∧ v_rel max_app f refs code (EL n env) (EL n env2) := by
  intro xs ys n
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp [LENGTH, env_rel, EL, HD] <;> grind
  | succ n ih =>
    rintro ⟨hl,he⟩
    cases xs <;> cases ys <;> simp [LENGTH,env_rel,EL,TL] at *
    exact ih _ _ hl he.2

/- HOL4: (ref_rel R (ValueArray vs) y ⇔ ∃ws. y = ValueArray ws ∧ LIST_REL R vs ws) ∧
   (ref_rel R (Thunk m v) y ⇔ ∃w. y = Thunk m w ∧ R v w) ∧
   (ref_rel R (ByteArray bs) y ⇔ y = ByteArray F bs) -/
theorem ref_rel_simp {α β : Type} (R : α → β → Prop) (vs : List α) (y : bvlSem.ref β)
    (m : ast.thunk_mode) (v : α) (bs : List word8) :
    (ref_rel R (closSem.ValueArray vs) y ↔ ∃ ws, y = bvlSem.ValueArray ws ∧ LIST_REL R vs ws) ∧
      (ref_rel R (closSem.ref.Thunk m v) y ↔ ∃ w, y = bvlSem.Thunk m w ∧ R v w) ∧
      (ref_rel R (closSem.ByteArray bs) y ↔ y = bvlSem.ByteArray False bs) := by
  cases y <;> simp [ref_rel, eq_comm] <;> grind

/- HOL4: state_rel f s t ⇒
    get_global 0 t.globals = SOME (SOME (global_table s.max_app)) ∧
    LIST_REL (OPTREL (v_rel s.max_app f t.refs t.code)) s.globals (DROP num_added_globals t.globals) -/
theorem state_rel_globals {κ φ : Type} (f : fmap Nat Nat) (s : closSem.state κ φ)
    (t : bvlSem.state κ φ) :
    state_rel f s t →
      closSem.get_global 0 t.globals = some (some (global_table s.max_app)) ∧
      LIST_REL (OPTREL (v_rel s.max_app f t.refs t.code)) s.globals (DROP num_added_globals t.globals) := by
  exact fun h => ⟨h.2.2.1,h.2.1⟩

/- HOL4: (!f s t. state_rel f s (t with clock := x) = state_rel f s t) ∧
   (!f s t. state_rel f (s with clock := x) t = state_rel f s t) -/
theorem state_rel_clock {κ φ γ δ : Type} (x : Nat) :
    (∀ f (s : closSem.state κ φ) t, state_rel f s { t with clock := x } ↔ state_rel f s t) ∧
      (∀ f (s : closSem.state γ δ) t, state_rel f { s with clock := x } t ↔ state_rel f s t) := by
  exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

/- HOL4: state_rel f s1 s2 ∧
   FLOOKUP s1.refs p = SOME x ∧
   FLOOKUP f p = SOME p' ⇒
   ∃x'. FLOOKUP s2.refs p' = SOME x' ∧
     ref_rel (v_rel s1.max_app f s2.refs s2.code) x x' -/
theorem state_rel_refs_lookup {κ φ : Type} (f : fmap Nat Nat) (s1 : closSem.state κ φ)
    (s2 : bvlSem.state κ φ) (p p' : Nat) (x : closSem.ref C) :
    state_rel f s1 s2 ∧
      FLOOKUP s1.refs p = some x ∧
      FLOOKUP f p = some p' →
      ∃ x', FLOOKUP s2.refs p' = some x' ∧
        ref_rel (v_rel s1.max_app f s2.refs s2.code) x x' := by
  rintro ⟨h,hp,hf⟩
  obtain ⟨y,i,e,hy,hr⟩ := h.2.2.2.2.2.2.2.1 p x hp
  rw [hf] at e
  cases e
  exact ⟨y,hy,hr⟩

/- HOL4: cl_rel max_app f1 refs1 code (env,ys) x y ∧
   f1 ⊆ f2 /\ FDIFF refs1 f1 SUBMAP FDIFF refs2 f2 ==>
   cl_rel max_app f2 refs2 code (env,ys) x y -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {α : Type} {m : Nat} {f : fmap Nat Nat} {r r' : Refs} {c c' : Code α}

theorem clChange {s s' : set Nat} {a x y}
    (hr : ∀ p v, p ∉ s → FLOOKUP r p = some v → p ∉ s' ∧ FLOOKUP r' p = some v)
    (h : cl_rel m s r c a x y) : cl_rel m s' r' c a x y := by
  cases h with
  | closure p e ys h1 h2 h3 h4 h5 h6 h7 => exact .closure p e ys h1 h2 h3 h4 h5 h6 h7
  | single p e ys h1 h2 h3 h4 h5 h6 h7 => exact .single p e ys h1 h2 h3 h4 h5 h6 h7
  | group ps l p k e ys xs bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    obtain ⟨hp,hv⟩ := hr _ _ h4 h5
    exact .group ps l p k e ys xs bs h1 h2 h3 hp hv h6 h7 h8 h9 h10

theorem upd {p : Nat} {s : set Nat} (t : bvlSem.ref B) (h : p ∉ FDOM r ∨ p ∈ s)
    (q : Nat) (v : bvlSem.ref B) (hq : q ∉ s) (hv : FLOOKUP r q = some v) :
    q ∉ s ∧ FLOOKUP (FUPDATE r (p,t)) q = some v := by
  have ne : q ≠ p := by
    rintro rfl
    exact h.elim (fun hn => hn ((_root_.Aux.FDOM_iff ..).mpr ⟨_,hv⟩)) hq
  exact ⟨hq,by simpa [FLOOKUP,FUPDATE,ne] using hv⟩

theorem transfer {x y}
    (hc : ∀ k v, sptree.lookup k c = some v → sptree.lookup k c' = some v)
    (hr : ∀ p v, p ∉ FRANGE f → FLOOKUP r p = some v → FLOOKUP r' p = some v)
    (hk : ∀ a u w, cl_rel m (FRANGE f) r c a u w → cl_rel m (FRANGE f) r' c' a u w)
    (h : v_rel m f r c x y) : v_rel m f r' c' x y := by
  induction h using v_rel.rec (motive_2 := fun xs ys _ => clos_to_bvlProof.Aux.vs m f r' c' xs ys) with
  | num => exact .num _
  | word => exact .word _
  | block t _ ih => exact .block t ih
  | bytes hv hp => exact .bytes (hr _ _ hp hv) hp
  | ptr b hv => exact .ptr b hv
  | closure _ hcl ih => exact .closure ih (hk _ _ _ hcl)
  | part _ _ hn hl he ha hg hcl ih1 ih2 =>
    obtain ⟨md,e⟩ := he
    exact .part ih1 ih2 hn hl ⟨md,hc _ _ e⟩ ha hg (hk _ _ _ hcl)
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

theorem vUpd {p : Nat} {x y} (t : bvlSem.ref B) (h : p ∉ FDOM r ∨ p ∈ FRANGE f)
    (hv : v_rel m f r c x y) : v_rel m f (FUPDATE r (p,t)) c x y :=
  transfer (fun _ _ e => e) (fun q v hq he => (upd t h q v hq he).2)
    (fun _ _ _ => clChange (upd t h)) hv

theorem lookupMem {β γ : Type} {xs : List (β × γ)} (hd : ALL_DISTINCT (MAP Prod.fst xs))
    {x y} (h : (x,y) ∈ xs) : ALOOKUP xs x = some y := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    rcases List.mem_cons.mp h with e|h
    · cases e; simp [ALOOKUP]
    · have hn : a ≠ x := by
        rintro rfl
        exact hd.1 (List.mem_map.mpr ⟨_,h,rfl⟩)
      simp [ALOOKUP,hn,ih hd.2 h]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem cl_rel_SUBMAP {α : Type} (max_app : Nat) (f1 f2 : set Nat) (refs1 refs2 : Refs)
    (code : Code α) (env : List C) (ys : List B) (x : C) (y : B) :
    cl_rel max_app f1 refs1 code (env, ys) x y ∧
      SUBSET f1 f2 ∧ SUBMAP (FDIFF refs1 f1) (FDIFF refs2 f2) →
      cl_rel max_app f2 refs2 code (env, ys) x y := by
  rintro ⟨h,_,hs⟩
  refine clChange (fun p v hp hv => ?_) h
  have he := (_root_.Aux.SUBMAP_iff ..).mp hs p v (by
    change ¬ f1 p at hp
    simpa [FDIFF,DRESTRICT,COMPL,hp,FLOOKUP] using hv)
  change ¬ f2 p ∧ refs2.look p = some v
  simp [FDIFF,DRESTRICT,COMPL] at he
  exact he

/- HOL4: !x y. cl_rel max_app f1 refs1 code (env,ys) x y ==> ~(r IN FDOM refs1) ==>
         cl_rel max_app f1 (refs1 |+ (r,t)) code (env,ys) x y -/
theorem cl_rel_NEW_REF {α : Type} (max_app : Nat) (f1 : set Nat) (refs1 : Refs) (code : Code α)
    (env : List C) (ys : List B) (r : Nat) (t : bvlSem.ref B) :
    ∀ x y, cl_rel max_app f1 refs1 code (env, ys) x y → ¬(r ∈ FDOM refs1) →
      cl_rel max_app f1 (FUPDATE refs1 (r, t)) code (env, ys) x y := by
  intro x y h hn
  exact clChange (upd t (.inl hn)) h

/- HOL4: !x y. cl_rel max_app f1 refs1 code (env,ys) x y ==>
          (r IN f1) ==>
          cl_rel max_app f1 (refs1 |+ (r,t)) code (env,ys) x y -/
theorem cl_rel_UPDATE_REF {α : Type} (max_app : Nat) (f1 : set Nat) (refs1 : Refs) (code : Code α)
    (env : List C) (ys : List B) (r : Nat) (t : bvlSem.ref B) :
    ∀ x y, cl_rel max_app f1 refs1 code (env, ys) x y →
      (r ∈ f1) →
      cl_rel max_app f1 (FUPDATE refs1 (r, t)) code (env, ys) x y := by
  intro x y h hn
  exact clChange (upd t (.inr hn)) h

/- HOL4: OPTREL (v_rel max_app f1 refs1 code) x y /\ ~(r IN FDOM refs1) ==>
    OPTREL (v_rel max_app f1 (refs1 |+ (r,t)) code) x y -/
theorem OPTREL_v_rel_NEW_REF {α : Type} (max_app : Nat) (f1 : fmap Nat Nat) (refs1 : Refs)
    (code : Code α) (x : Option C) (y : Option B) (r : Nat) (t : bvlSem.ref B) :
    OPTREL (v_rel max_app f1 refs1 code) x y ∧ ¬(r ∈ FDOM refs1) →
      OPTREL (v_rel max_app f1 (FUPDATE refs1 (r, t)) code) x y := by
  rintro ⟨h,hn⟩
  cases x <;> cases y <;> simp [OPTREL] at *
  exact vUpd t (.inl hn) h

/- HOL4: OPTREL (v_rel max_app f1 refs1 code) x y /\ r IN FRANGE f1 ==>
    OPTREL (v_rel max_app f1 (refs1 |+ (r,t)) code) x y -/
theorem OPTREL_v_rel_UPDATE_REF {α : Type} (max_app : Nat) (f1 : fmap Nat Nat) (refs1 : Refs)
    (code : Code α) (x : Option C) (y : Option B) (r : Nat) (t : bvlSem.ref B) :
    OPTREL (v_rel max_app f1 refs1 code) x y ∧ r ∈ FRANGE f1 →
      OPTREL (v_rel max_app f1 (FUPDATE refs1 (r, t)) code) x y := by
  rintro ⟨h,hn⟩
  cases x <;> cases y <;> simp [OPTREL] at *
  exact vUpd t (.inr hn) h

/- HOL4: !x y.
      env_rel max_app f1 refs1 code x y /\ ~(r IN FDOM refs1) ==>
      env_rel max_app f1 (refs1 |+ (r,t)) code x y -/
theorem env_rel_NEW_REF {α : Type} (max_app : Nat) (f1 : fmap Nat Nat) (refs1 : Refs)
    (code : Code α) (r : Nat) (t : bvlSem.ref B) :
    ∀ x y,
      env_rel max_app f1 refs1 code x y ∧ ¬(r ∈ FDOM refs1) →
      env_rel max_app f1 (FUPDATE refs1 (r, t)) code x y := by
  intro x
  induction x with
  | nil => simp [env_rel]
  | cons a xs ih =>
    rintro y ⟨h,hn⟩
    cases y with
    | nil => contradiction
    | cons => exact ⟨vUpd t (.inl hn) h.1,ih _ ⟨h.2,hn⟩⟩

/- HOL4: !x y.
      cl_rel max_app f2 t2.refs t2.code (env,ys) x y ==>
      ~(qq IN FDOM t2.refs) ==>
      cl_rel max_app (qq INSERT f2) t2.refs t2.code (env,ys) x y -/
theorem cl_rel_NEW_F {κ φ : Type} (max_app qq : Nat) (f2 : set Nat) (t2 : bvlSem.state κ φ)
    (env : List C) (ys : List B) :
    ∀ x y,
      cl_rel max_app f2 t2.refs t2.code (env, ys) x y →
      ¬(qq ∈ FDOM t2.refs) →
      cl_rel max_app (INSERT qq f2) t2.refs t2.code (env, ys) x y := by
  intro x y h hn
  refine clChange (fun p v hp hv => ⟨?_,hv⟩) h
  rintro (rfl|h)
  · exact hn ((_root_.Aux.FDOM_iff ..).mpr ⟨_,hv⟩)
  · exact hp h

/- HOL4: state_rel f2 p1 t2 ∧
   FLOOKUP f2 dst = SOME r2 ∧
   FLOOKUP p1.refs dst = SOME v0 ∧
   ref_rel (v_rel p1.max_app f2 t2.refs t2.code) v v' ∧
   (∀bs. v' ≠ ByteArray T bs)
  ⇒
   state_rel f2 (p1 with refs := p1.refs |+ (dst,v))
     (t2 with refs := t2.refs |+ (r2,v')) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem liftList {α β : Type} {R S : α → β → Prop} (h : ∀ x y, R x y → S x y)
    {xs ys} (e : LIST_REL R xs ys) : LIST_REL S xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons => exact ⟨h _ _ e.1,ih e.2⟩

theorem refUpd {α : Type} {m : Nat} {f : fmap Nat Nat} {r : Refs} {c : Code α}
    {p : Nat} {x y} (t : bvlSem.ref B) (h : p ∉ FDOM r ∨ p ∈ FRANGE f)
    (hv : clos_to_bvlProof.ref_rel (v_rel m f r c) x y) :
    clos_to_bvlProof.ref_rel (v_rel m f (FUPDATE r (p,t)) c) x y := by
  cases x <;> cases y <;> simp only [clos_to_bvlProof.ref_rel] at * <;> try contradiction
  all_goals first | exact hv | exact ⟨hv.1,vUpd t h hv.2⟩ | exact liftList (fun _ _ => vUpd t h) hv

theorem inRange {f : fmap Nat Nat} {i j : Nat} (e : FLOOKUP f i = some j) : j ∈ FRANGE f :=
  ⟨i,(_root_.Aux.FDOM_iff ..).mpr ⟨_,e⟩,_root_.Aux.FAPPLY_of_look _ _ _ e⟩

theorem domUpd {α : Type} (f : fmap Nat α) (k : Nat) (v : α) (i : Nat)
    (h : FDOM f i) : FDOM (FUPDATE f (k,v)) i := by
  by_cases he : i = k <;> simp_all [FDOM,FUPDATE]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem state_rel_UPDATE_REF {κ φ : Type} (f2 : fmap Nat Nat) (p1 : closSem.state κ φ)
    (t2 : bvlSem.state κ φ) (dst r2 : Nat) (v0 v : closSem.ref C) (v' : bvlSem.ref B) :
    state_rel f2 p1 t2 ∧
      FLOOKUP f2 dst = some r2 ∧
      FLOOKUP p1.refs dst = some v0 ∧
      ref_rel (v_rel p1.max_app f2 t2.refs t2.code) v v' ∧
      (∀ bs, v' ≠ bvlSem.ByteArray True bs) →
      state_rel f2 { p1 with refs := FUPDATE p1.refs (dst, v) }
        { t2 with refs := FUPDATE t2.refs (r2, v') } := by
  rintro ⟨⟨ff,gl,gt,inj,byts,dom,ran,look,rest⟩,hf,h0,hr,hb⟩
  have hp := inRange hf
  refine ⟨ff,liftList (fun x y e => OPTREL_v_rel_UPDATE_REF _ _ _ _ x y r2 v' ⟨e,hp⟩) gl,
    gt,inj,?_,?_,(fun i hi => domUpd _ _ _ _ (ran _ hi)),?_,rest⟩
  · intro i j bs he
    by_cases e : j = r2
    · subst j; simpa [FLOOKUP,FUPDATE] using hb bs
    · simpa [FLOOKUP,FUPDATE,e] using byts i j bs he
  · rw [dom]
    apply _root_.Aux.set_ext
    intro i
    unfold FLOOKUP at h0
    by_cases e : i = dst <;> simp [FDOM,FUPDATE,e,h0]
  · intro i x he
    by_cases e : i = dst
    · subst i
      simp [FLOOKUP,FUPDATE] at he
      subst x
      exact ⟨v',r2,hf,by simp [FLOOKUP,FUPDATE],refUpd v' (.inr hp) hr⟩
    · have he' : FLOOKUP p1.refs i = some x := by simpa [FLOOKUP,FUPDATE,e] using he
      obtain ⟨y,j,hj,hy,rel⟩ := look i x he'
      have ne : j ≠ r2 := by
        rintro rfl
        exact e (inj.2 i dst ((_root_.Aux.FDOM_iff ..).mpr ⟨_,hj⟩)
          ((_root_.Aux.FDOM_iff ..).mpr ⟨_,hf⟩)
          ((_root_.Aux.FAPPLY_of_look _ _ _ hj).trans (_root_.Aux.FAPPLY_of_look _ _ _ hf).symm))
      exact ⟨y,j,hj,by simpa [FLOOKUP,FUPDATE,ne] using hy,refUpd v' (.inr hp) rel⟩

/- HOL4: state_rel f2 p1 t2 ∧ p ∉ FDOM t2.refs ⇒
   state_rel f2 p1 (t2 with refs := t2.refs |+ (p,v)) -/
theorem state_rel_NEW_REF {κ φ : Type} (f2 : fmap Nat Nat) (p1 : closSem.state κ φ)
    (t2 : bvlSem.state κ φ) (p : Nat) (v : bvlSem.ref B) :
    state_rel f2 p1 t2 ∧ p ∉ FDOM t2.refs →
      state_rel f2 p1 { t2 with refs := FUPDATE t2.refs (p, v) } := by
  rintro ⟨⟨ff,gl,gt,inj,byts,dom,ran,look,rest⟩,hn⟩
  refine ⟨ff,liftList (fun x y e => OPTREL_v_rel_NEW_REF _ _ _ _ x y p v ⟨e,hn⟩) gl,
    gt,inj,?_,dom,(fun i hi => domUpd _ _ _ _ (ran _ hi)),?_,rest⟩
  · intro i j bs he
    have ne : j ≠ p := fun e => hn (e ▸ ran j (inRange he))
    simpa [FLOOKUP,FUPDATE,ne] using byts i j bs he
  · intro i x he
    obtain ⟨y,j,hf,hy,hr⟩ := look i x he
    have ne : j ≠ p := fun e => hn (e ▸ ran j (inRange hf))
    exact ⟨y,j,hf,by simpa [FLOOKUP,FUPDATE,ne] using hy,refUpd v (.inl hn) hr⟩

/- HOL4: ∀v l v'.
   v_to_list v = SOME l ∧
   v_rel max_app f r c v v'
   ⇒
   ∃l'. v_to_list v' = SOME l' ∧
        LIST_REL (v_rel max_app f r c) l l' -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem viewList {α : Type} {m : Nat} {f : fmap Nat Nat} {r : Refs} {c : Code α}
    {x y} (h : v_rel m f r c x y) :
    OPTREL (LIST_REL (v_rel m f r c)) (closSem.v_to_list x) (bvlSem.v_to_list y) := by
  induction h using v_rel.rec (motive_2 := fun xs ys _ =>
    LIST_REL (fun a b => v_rel m f r c a b ∧ OPTREL (LIST_REL (v_rel m f r c))
      (closSem.v_to_list a) (bvlSem.v_to_list b)) xs ys) with
  | nil => exact True.intro
  | cons h _ ih it => exact ⟨⟨h,ih⟩,it⟩
  | block t hv ih =>
    have ht : clos_tag_shift t = 0 ↔ t = 0 := by unfold clos_tag_shift; split <;> omega
    rename_i xs ys
    rcases xs with _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ <;> rcases ys with _|⟨u,_|⟨v,_|⟨_,_⟩⟩⟩
    all_goals try solve | simp [LIST_REL] at ih
    all_goals try solve | simp [closSem.v_to_list,bvlSem.v_to_list,OPTREL]
    · by_cases e : t = 0 <;> simp [closSem.v_to_list,bvlSem.v_to_list,nil_tag,ht,e,OPTREL,LIST_REL,show clos_tag_shift 0 = 0 by rfl]
    ·
      have tail := ih.2.1.2
      have head := ih.1.1
      by_cases e : t = 0
      · have et := ht.mpr e
        simp only [closSem.v_to_list,bvlSem.v_to_list,cons_tag,e,show clos_tag_shift 0 = 0 by rfl,if_true]
        cases ha : closSem.v_to_list b <;> cases hb : bvlSem.v_to_list v <;>
          simp [ha,hb,OPTREL,LIST_REL,head] at tail ⊢ <;> assumption
      · simp [closSem.v_to_list,bvlSem.v_to_list,cons_tag,ht,e,OPTREL]

  | @closure env vs x p n ys _ hc =>
    have hn : closSem.v_to_list x = none := by
      generalize bvlSem.Block _ _ = z at hc
      cases hc <;> simp [closSem.v_to_list]
    rw [hn]
    cases ys <;> simp [bvlSem.v_to_list,closure_tag,cons_tag,OPTREL]
  | @part _ _ cl _ _ _ _ _ _ _ _ _ _ ha =>
    cases cl <;> simp [add_args] at ha <;> cases ha <;>
      simp [closSem.v_to_list,bvlSem.v_to_list,OPTREL]
  | _ => simp [closSem.v_to_list,bvlSem.v_to_list,OPTREL]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem v_to_list {α : Type} (max_app : Nat) (f : fmap Nat Nat) (r : Refs) (c : Code α) :
    ∀ v l v',
      closSem.v_to_list v = some l ∧
      v_rel max_app f r c v v' →
      ∃ l', bvlSem.v_to_list v' = some l' ∧
           LIST_REL (v_rel max_app f r c) l l' := by
  rintro v l w ⟨h,hv⟩
  have hr := viewList hv
  rw [h] at hr
  cases he : bvlSem.v_to_list w with
  | none => rw [he] at hr; contradiction
  | some ys => rw [he] at hr; exact ⟨ys,rfl,hr⟩

/- HOL4: state_rel f s t /\
  v_rel s.max_app f t.refs t.code v w /\
  closSem$smallnum_witness_length s.refs v = SOME len ==>
  ?limit. bvlSem$smallnum_witness_length t.refs w = SOME limit /\ len <= limit -/
theorem smallnum_witness_bound {κ φ : Type} (f : fmap Nat Nat) (s : closSem.state κ φ)
    (t : bvlSem.state κ φ) (v : C) (w : B) (len : Nat) :
    state_rel f s t ∧
      v_rel s.max_app f t.refs t.code v w ∧
      closSem.smallnum_witness_length s.refs v = some len →
      ∃ limit, bvlSem.smallnum_witness_length t.refs w = some limit ∧ len ≤ limit := by
  rintro ⟨hs,h,hv⟩
  cases h with
  | block tag h =>
    have hl := listLen (vsIff.mp h)
    simp [closSem.smallnum_witness_length] at hv
    obtain ⟨rfl,rfl⟩ := hv
    simp [bvlSem.smallnum_witness_length,clos_tag_shift,LENGTH,hl]; omega
  | bytes he _ =>
    simp [closSem.smallnum_witness_length] at hv
    simp [bvlSem.smallnum_witness_length,he,← hv]
  | ptr b hf =>
    rename_i i j
    cases e : FLOOKUP s.refs i with
    | none => simp [closSem.smallnum_witness_length,e] at hv
    | some a =>
      obtain ⟨y,hy,hr⟩ := state_rel_refs_lookup f s t i j a ⟨hs,e,hf⟩
      cases a <;> cases y <;> simp [closSem.smallnum_witness_length,bvlSem.smallnum_witness_length,
        ref_rel,e,hy] at hr hv ⊢
      all_goals first | rw [← hv,LENGTH,LENGTH,listLen hr]; omega | grind
  | closure _ hc =>
    generalize bvlSem.Block _ _ = z at hc
    cases hc <;> simp [closSem.smallnum_witness_length] at hv
  | part _ _ _ _ _ ha =>
    cases ‹C› <;> simp [add_args] at ha <;> cases ha <;> simp [closSem.smallnum_witness_length] at hv
  | _ => simp [closSem.smallnum_witness_length] at hv

/- HOL4: ~isClos (clos_tag_shift n) ys -/
theorem not_isClos {α : Type} (n : Nat) (ys : List α) :
    ¬bvlSem.isClos (clos_tag_shift n) ys := by
  unfold bvlSem.isClos clos_tag_shift closure_tag partial_app_tag
  split <;> omega

/- HOL4: clos_tag_shift left_tag = clos_tag_shift right_tag ⇔ left_tag = right_tag -/
theorem clos_tag_shift_eq (left_tag right_tag : Nat) :
    clos_tag_shift left_tag = clos_tag_shift right_tag ↔ left_tag = right_tag := by
  unfold clos_tag_shift; split <;> split <;> omega

/- HOL4: compare_int (&clos_tag_shift left_tag) (&clos_tag_shift right_tag) =
  compare_int (&left_tag) (&right_tag) -/
theorem compare_int_clos_tag_shift (left_tag right_tag : Nat) :
    semanticPrimitives.compare_int (Int.ofNat (clos_tag_shift left_tag)) (Int.ofNat (clos_tag_shift right_tag)) =
      semanticPrimitives.compare_int (Int.ofNat left_tag) (Int.ofNat right_tag) := by
  simp [semanticPrimitives.compare_int, clos_tag_shift_lt]

/- HOL4: INJ ($' f) (FDOM f) (FRANGE f) ∧
   (∀x y bs. FLOOKUP f x = SOME y ⇒ FLOOKUP r y ≠ SOME (ByteArray T bs)) ⇒
    (∀x y x1 y1.
           v_rel max_app f r c x x1 ∧
           v_rel max_app f r c y y1 ⇒
           do_cmp x y = do_cmp r x1 y1) ∧
    (∀x y x1 y1.
           LIST_REL (v_rel max_app f r c) x x1 ∧
           LIST_REL (v_rel max_app f r c) y y1 ⇒
           do_cmp_list x y = do_cmp_list r x1 y1) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {α : Type} {m : Nat} {f : fmap Nat Nat} {r : Refs} {c : Code α}

theorem cmpCases {P : C → B → Prop}
    (num : ∀ i, P (.Number i) (.Number i))
    (word : ∀ i, P (.Word64 i) (.Word64 i))
    (blk : ∀ t xs ys, LIST_REL (v_rel m f r c) xs ys → P (.Block t xs) (.Block (clos_tag_shift t) ys))
    (byte : ∀ i bs, FLOOKUP r i = some (.ByteArray True bs) → P (.ByteVector bs) (.RefPtr True i))
    (ptr : ∀ b i j, FLOOKUP f i = some j → P (.RefPtr b i) (.RefPtr b j))
    (cl : ∀ a b d n x t l, bvlSem.isClos t l → P (.Closure a b d n x) (.Block t l))
    (reccl : ∀ a b d u n t l, bvlSem.isClos t l → P (.Recclosure a b d u n) (.Block t l))
    {x y} (h : v_rel m f r c x y) : P x y := by
  cases h with
  | num => exact num _
  | word => exact word _
  | block t h => exact blk t _ _ (vsIff.mp h)
  | bytes e => exact byte _ _ e
  | ptr b e => exact ptr _ _ _ e
  | closure _ hc =>
    have go {x y t l} (h : cl_rel m (FRANGE f) r c y x t) (e : bvlSem.isClos closure_tag l) :
        P x (.Block closure_tag l) := by
      cases h <;> first | exact cl _ _ _ _ _ _ _ e | exact reccl _ _ _ _ _ _ _ e
    exact go hc ⟨.inl rfl,by simp⟩
  | @part env vs x y z n args ys _ _ _ _ _ ha _ _ =>
    cases x <;> simp only [add_args,Option.some.injEq,reduceCtorEq] at ha
    all_goals cases ha
    · exact cl _ _ _ _ _ _ _ ⟨.inr rfl,by simp⟩
    · exact reccl _ _ _ _ _ _ _ ⟨.inr rfl,by simp⟩

def cmpBytes (r : Refs) (i : Nat) :=
  match FLOOKUP r i with
  | some (.ByteArray b s) => if b then some s else none
  | _ => none

theorem ptrCmp (r : Refs) (i j : Nat) (b d : Prop) :
    bvlSem.do_cmp r (.RefPtr b i) (.RefPtr d j) =
    if b ∧ d then
      match cmpBytes r i, cmpBytes r j with
      | some x,some y => semanticPrimitives.compare_lit (ast.StrLit (bytes_to_mlstring x)) (ast.StrLit (bytes_to_mlstring y))
      | none,none => semanticPrimitives.Cmp_val (if i = j then 0 else 1)
      | _,_ => semanticPrimitives.Cmp_type_error
    else semanticPrimitives.Cmp_type_error := by
  rw [bvlSem.do_cmp]
  unfold cmpBytes
  dsimp only
  split
  · split <;> split <;> grind
  · rfl
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem do_cmp {α : Type} (f : fmap Nat Nat) (r : Refs) (max_app : Nat) (c : Code α) :
    INJ (FAPPLY f) (FDOM f) (FRANGE f) ∧
      (∀ x y bs, FLOOKUP f x = some y → FLOOKUP r y ≠ some (bvlSem.ByteArray True bs)) →
       (∀ x y x1 y1,
              v_rel max_app f r c x x1 ∧
              v_rel max_app f r c y y1 →
              closSem.do_cmp x y = bvlSem.do_cmp r x1 y1) ∧
       (∀ x y x1 y1,
              LIST_REL (v_rel max_app f r c) x x1 ∧
              LIST_REL (v_rel max_app f r c) y y1 →
              closSem.do_cmp_list x y = bvlSem.do_cmp_list r x1 y1) := by
  rintro ⟨inj,imm⟩
  have byte {i bs} (h : FLOOKUP r i = some (.ByteArray True bs)) : cmpBytes r i = some bs := by
    simp [cmpBytes,h]
  have ptr {i j} (h : FLOOKUP f i = some j) : cmpBytes r j = none := by
    unfold cmpBytes
    split
    · rename_i b bs e
      rw [if_neg (fun hb => imm i j bs h (by rw [e,propext (iff_true_intro hb)]))]
    · rfl
  have inj' {i j k l} (h : FLOOKUP f i = some j) (e : FLOOKUP f k = some l) : j = l ↔ i = k := by
    constructor
    · rintro rfl
      exact inj.2 _ _ ((_root_.Aux.FDOM_iff ..).mpr ⟨_,h⟩) ((_root_.Aux.FDOM_iff ..).mpr ⟨_,e⟩)
        ((_root_.Aux.FAPPLY_of_look _ _ _ h).trans (_root_.Aux.FAPPLY_of_look _ _ _ e).symm)
    · rintro rfl; exact Option.some.inj (h.symm.trans e)
  have step (x : C) (a : B) (hx : v_rel max_app f r c x a) :
      (∀ t xs us, x = .Block t xs → a = .Block (clos_tag_shift t) us →
        ∀ ys vs, LIST_REL (v_rel max_app f r c) ys vs → closSem.do_cmp_list xs ys = bvlSem.do_cmp_list r us vs) →
      ∀ y b, v_rel max_app f r c y b → closSem.do_cmp x y = bvlSem.do_cmp r a b := by
    refine cmpCases (P := fun x a =>
      (∀ t xs us, x = .Block t xs → a = .Block (clos_tag_shift t) us →
        ∀ ys vs, LIST_REL (v_rel max_app f r c) ys vs → closSem.do_cmp_list xs ys = bvlSem.do_cmp_list r us vs) →
      ∀ y b, v_rel max_app f r c y b → closSem.do_cmp x y = bvlSem.do_cmp r a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
    all_goals intros
    all_goals
      intro ih y b hy
      refine cmpCases (P := fun z u => closSem.do_cmp _ z = bvlSem.do_cmp r _ u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy
    all_goals intros
    all_goals try rfl
    all_goals try solve | simp_all only [ptrCmp,closSem.do_cmp,byte,ptr,inj',and_self,if_true] <;> split <;> rfl
    all_goals try solve | simp_all only [closSem.do_cmp,bvlSem.do_cmp,not_isClos,or_true,true_or,
      and_true,true_and,false_and,and_false,if_true,if_false]
    case refine_3.refine_3 =>
      rename_i t xs us h u ys vs g
      have null {γ : Type} (l : List γ) : HOL.NULL l ↔ l.length = 0 := by cases l <;> simp [HOL.NULL]
      have ex : is_exn_tag (clos_tag_shift t) ↔ is_exn_tag t := by
        unfold is_exn_tag clos_tag_shift; split <;> omega
      have cmp : semanticPrimitives.compare_int (clos_tag_shift t) (clos_tag_shift u) =
          semanticPrimitives.compare_int t u := compare_int_clos_tag_shift _ _
      rw [closSem.do_cmp,bvlSem.do_cmp]
      simp only [not_isClos,or_self,if_false,clos_tag_shift_eq,ex,cmp,ih _ _ _ rfl rfl _ _ g,
        null,LENGTH,listLen h,listLen g,List.length_eq_zero_iff]
    case refine_4.refine_5 =>
      rename_i _ _ h _ _ _ g
      simp only [closSem.do_cmp,ptrCmp,byte h,ptr g]
      split <;> rfl
    case refine_5.refine_4 =>
      rename_i _ _ _ h _ _ g
      simp only [closSem.do_cmp,ptrCmp,ptr h,byte g]
      split <;> rfl
    case refine_5.refine_5 =>
      rename_i _ _ _ h _ _ _ g
      rw [closSem.do_cmp,ptrCmp,ptr h,ptr g]
      simp only [inj' h g]
  have single (x : C) (a : B) (hx : v_rel max_app f r c x a) :
      ∀ y b, v_rel max_app f r c y b → closSem.do_cmp x y = bvlSem.do_cmp r a b := by
    induction hx using v_rel.rec (motive_2 := fun xs us _ =>
        ∀ ys vs, LIST_REL (v_rel max_app f r c) ys vs →
        closSem.do_cmp_list xs ys = bvlSem.do_cmp_list r us vs) with
    | nil => rename_i ys vs h; cases ys <;> cases vs <;> simp_all only [LIST_REL,closSem.do_cmp_list,bvlSem.do_cmp_list]
    | cons hx ht ih it =>
      rename_i ys vs h
      cases ys <;> cases vs <;> try contradiction
      · rfl
      · rw [closSem.do_cmp_list,bvlSem.do_cmp_list,ih _ _ h.1,it _ _ h.2]
        generalize bvlSem.do_cmp r _ _ = z; cases z <;> rfl
    | block t hv ih =>
      apply step _ _ (.block t hv)
      intro _ _ _ h e
      cases h; cases e; exact ih
    | num i => exact step _ _ (.num i) (by simp)
    | word i => exact step _ _ (.word i) (by simp)
    | ptr b h => exact step _ _ (.ptr b h) (by simp)
    | bytes h e => exact step _ _ (.bytes h e) (by simp)
    | closure h e =>
      apply step _ _ (.closure h e)
      intro t xs us _ he
      have ht : closure_tag = clos_tag_shift t := (bvlSem.v.Block.inj he).1
      unfold closure_tag clos_tag_shift at ht; split at ht <;> omega
    | part h g ne lt hl ha hg hc =>
      apply step _ _ (.part h g ne lt hl ha hg hc)
      intro t xs us _ he
      have ht : partial_app_tag = clos_tag_shift t := (bvlSem.v.Block.inj he).1
      unfold partial_app_tag clos_tag_shift at ht; split at ht <;> omega
  refine ⟨fun x y a b h => single x a h.1 y b h.2,?_⟩
  intro xs
  induction xs with
  | nil => rintro ys a b ⟨h,k⟩; cases a <;> cases ys <;> cases b <;> first | contradiction | rfl
  | cons x xs ih =>
    rintro ys a b ⟨h,k⟩
    cases a <;> cases ys <;> cases b <;> first | contradiction | rfl | skip
    rw [closSem.do_cmp_list,bvlSem.do_cmp_list,single _ _ h.1 _ _ k.1,ih _ _ _ ⟨h.2,k.2⟩]
    generalize bvlSem.do_cmp r _ _ = z; cases z <;> rfl

/- HOL4: state_rel f source target ∧
  v_rel source.max_app f target.refs target.code left target_left ∧
  v_rel source.max_app f target.refs target.code right target_right ⇒
  closSem$do_cmp left right = bvlSem$do_cmp target.refs target_left target_right -/
theorem do_cmp_state_rel {κ φ : Type} (f : fmap Nat Nat) (source : closSem.state κ φ)
    (target : bvlSem.state κ φ) (left right : C) (target_left target_right : B) :
    state_rel f source target ∧
      v_rel source.max_app f target.refs target.code left target_left ∧
      v_rel source.max_app f target.refs target.code right target_right →
      closSem.do_cmp left right = bvlSem.do_cmp target.refs target_left target_right := by
  rintro ⟨h,hh⟩
  exact (do_cmp f _ source.max_app target.code ⟨h.2.2.2.1,h.2.2.2.2.1⟩).1 _ _ _ _ hh

/- HOL4: ∀vs1 vs2.
    do_cmp_list r vs1 vs2 = Cmp_val 0 ⇔
    LIST_REL (λv1 v2. do_cmp r v1 v2 = Cmp_val 0) vs1 vs2 -/
theorem do_cmp_list_zero_every {α : Type} (r : fmap Nat (bvlSem.ref α)) :
    ∀ vs1 vs2,
      bvlSem.do_cmp_list r vs1 vs2 = .Cmp_val 0 ↔
      LIST_REL (fun v1 v2 => bvlSem.do_cmp r v1 v2 = .Cmp_val 0) vs1 vs2 := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [bvlSem.do_cmp_list, LIST_REL]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [bvlSem.do_cmp_list, LIST_REL]
    | cons y ys =>
      rw [bvlSem.do_cmp_list, LIST_REL]
      cases bvlSem.do_cmp r x y <;> simp [ih]
      split <;> simp_all

/- HOL4: !xs ys.
     LIST_REL (v_rel app f refs code) xs ys ==>
       v_rel app f refs code (list_to_v xs) (list_to_v ys) -/
theorem list_to_v_v_rel {α : Type} (app : Nat) (f : fmap Nat Nat) (refs : Refs) (code : Code α) :
    ∀ xs ys,
      LIST_REL (v_rel app f refs code) xs ys →
        v_rel app f refs code (closSem.list_to_v xs) (bvlSem.list_to_v ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => exact .block _ .nil
    | cons => contradiction
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => contradiction
    | cons => exact .block _ (.cons h.1 (.cons (ih _ h.2) .nil))

/- HOL4: (do_app op xs s1 = Rval (v,s2)) /\
   state_rel f s1 t1 /\
   LIST_REL (v_rel s1.max_app f t1.refs t1.code) xs ys /\
   (op <> MemOp Ref) /\ (op <> MemOp Update) ∧ (op <> MemOp XorByte) ∧
   (op ≠ MemOp RefArray) ∧ (∀f. op ≠ MemOp (RefByte f)) ∧ (op ≠ MemOp UpdateByte) ∧
   (op ≠ MemOp UpdateBit) ∧
   (op ≠ MemOp FromListByte) ∧ op ≠ MemOp ConcatByteVec ∧
   (∀b. op ≠ MemOp (CopyByte b)) ∧ (∀b. op ≠ MemOp (CopyWord b)) ∧
   (∀c. op ≠ BlockOp (Constant c)) ∧
   (∀n. op ≠ (FFI n)) ∧
   (∀t. op ≠ (ThunkOp t)) ==>
   ?w t2.
     (do_app (compile_op op) ys t1 = Rval (w,t2)) /\
     v_rel s1.max_app f t1.refs t1.code v w /\
     state_rel f s2 t2 /\
     (t1.refs = t2.refs) /\ (t1.code = t2.code) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {κ φ : Type} {m : Nat} {f : fmap Nat Nat} {r : Refs} {c : bvlSem.Code}
  {s : closSem.state κ φ} {t : bvlSem.state κ φ}

theorem relNum {n : Int} {y} (h : v_rel m f r c (.Number n) y) : y = .Number n := by
  cases h with
  | num => rfl
  | closure _ hc => cases hc
  | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha

theorem relWord {w : word64} {y} (h : v_rel m f r c (.Word64 w) y) : y = .Word64 w := by
  cases h with
  | word => rfl
  | closure _ hc => cases hc
  | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha

theorem relPtr {p : Nat} {b : Prop} {y} (h : v_rel m f r c (.RefPtr b p) y) :
    ∃ q, y = .RefPtr b q ∧ FLOOKUP f p = some q := by
  cases h with
  | ptr _ h => exact ⟨_,rfl,h⟩
  | closure _ hc => cases hc
  | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha

theorem relBytes {bs : List word8} {y} (h : v_rel m f r c (.ByteVector bs) y) :
    ∃ q, y = .RefPtr True q ∧ FLOOKUP r q = some (.ByteArray True bs) := by
  cases h with
  | bytes h => exact ⟨_,rfl,h⟩
  | closure _ hc => cases hc
  | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha

theorem relBool (p : Prop) : v_rel m f r c (closSem.Boolv p) (bvlSem.Boolv p) :=
  (v_rel_Boolv _ _ _ _ p closSem.Unit _).1.mpr rfl

theorem relUnit : v_rel m f r c closSem.Unit bvlSem.Unit :=
  (v_rel_Unit _ _ _ _ closSem.Unit _).1.mpr rfl

theorem unconsR {α β : Type} {R : α → β → Prop} {x xs ys} (h : LIST_REL R (x::xs) ys) :
    ∃ y zs, ys = y::zs ∧ R x y ∧ LIST_REL R xs zs := by
  cases ys with
  | nil => contradiction
  | cons => exact ⟨_,_,rfl,h⟩

theorem nilR {α β : Type} {R : α → β → Prop} {ys} (h : LIST_REL R [] ys) : ys = [] :=
  List.eq_nil_of_length_eq_zero (listLen h).symm

theorem appendR {α β : Type} {R : α → β → Prop} {xs ys zs ts}
    (h : LIST_REL R xs ys) (g : LIST_REL R zs ts) : LIST_REL R (xs++zs) (ys++ts) := by
  induction xs generalizing ys with
  | nil => rw [nilR h]; exact g
  | cons x xs ih =>
    obtain ⟨y,l,rfl,hy,hl⟩ := unconsR h
    exact ⟨hy,ih hl⟩

theorem atR {α β : Type} [Nonempty α] [Nonempty β] {R : α → β → Prop} {xs ys}
    (h : LIST_REL R xs ys) {n : Nat} (hn : n < xs.length) : R (EL n xs) (EL n ys) := by
  rw [el _ _ hn,el _ _ (by rwa [← listLen h])]
  exact ((_root_.Aux.LIST_REL_iff ..).mp h).choose_spec n hn

theorem bytesLookup {p q : Nat} {bs} (hs : state_rel f s t)
    (hp : FLOOKUP f p = some q) (hl : FLOOKUP s.refs p = some (.ByteArray bs)) :
    FLOOKUP t.refs q = some (.ByteArray False bs) := by
  obtain ⟨v,hv,e⟩ := state_rel_refs_lookup _ _ _ _ _ _ ⟨hs,hl,hp⟩
  have eq : v = .ByteArray False bs := by cases v <;> simp [clos_to_bvlProof.ref_rel] at * <;> grind
  rwa [← eq]

theorem arrayLookup {p q : Nat} {xs} (hs : state_rel f s t)
    (hp : FLOOKUP f p = some q) (hl : FLOOKUP s.refs p = some (.ValueArray xs)) :
    ∃ ys, FLOOKUP t.refs q = some (.ValueArray ys) ∧ LIST_REL (v_rel s.max_app f t.refs t.code) xs ys := by
  obtain ⟨v,hv,e⟩ := state_rel_refs_lookup _ _ _ _ _ _ ⟨hs,hl,hp⟩
  cases v <;> simp only [clos_to_bvlProof.ref_rel] at e <;> try contradiction
  exact ⟨_,hv,e⟩

theorem witnessMono {x y n} (hs : state_rel f s t)
    (h : v_rel s.max_app f t.refs t.code x y)
    (he : closSem.smallnum_witness_length s.refs x = some n) :
    ∃ k, bvlSem.smallnum_witness_length t.refs y = some k ∧ n ≤ k := by
  cases x <;> simp only [closSem.smallnum_witness_length] at he <;> try contradiction
  case Block tag vs =>
    obtain ⟨ys,rfl,hy⟩ := (blockIff ..).mp h
    split at he <;> try contradiction
    rename_i ht
    subst tag; cases he
    simp [bvlSem.smallnum_witness_length,clos_tag_shift,LENGTH,listLen hy]
    exact Nat.le_max_left ..
  case ByteVector =>
    obtain ⟨p,rfl,hp⟩ := relBytes h
    cases he
    simp [bvlSem.smallnum_witness_length,hp]
  case RefPtr =>
    obtain ⟨q,rfl,hq⟩ := relPtr h
    split at he <;> try contradiction
    · rename_i xs hl
      obtain ⟨ys,ht,hy⟩ := arrayLookup hs hq hl
      cases he
      simp [bvlSem.smallnum_witness_length,ht,LENGTH,listLen hy]
    · rename_i bs hl
      cases he
      simp [bvlSem.smallnum_witness_length,bytesLookup hs hq hl]

theorem relNilEq (ys : List B) : LIST_REL (v_rel m f r c) [] ys ↔ ys = [] :=
  ⟨nilR,by rintro rfl; exact True.intro⟩

theorem consNum (v : Int) (xs : List C) (ys : List B) :
    LIST_REL (v_rel m f r c) (.Number v::xs) ys ↔
      ∃ zs, ys = .Number v::zs ∧ LIST_REL (v_rel m f r c) xs zs := by
  constructor
  · intro h
    obtain ⟨y,zs,rfl,hy,hz⟩ := unconsR h
    exact ⟨zs,by rw [relNum hy],hz⟩
  · rintro ⟨zs,rfl,hz⟩
    exact ⟨.num v,hz⟩

theorem consWord (v : word64) (xs : List C) (ys : List B) :
    LIST_REL (v_rel m f r c) (.Word64 v::xs) ys ↔
      ∃ zs, ys = .Word64 v::zs ∧ LIST_REL (v_rel m f r c) xs zs := by
  constructor
  · intro h
    obtain ⟨y,zs,rfl,hy,hz⟩ := unconsR h
    exact ⟨zs,by rw [relWord hy],hz⟩
  · rintro ⟨zs,rfl,hz⟩
    exact ⟨.word v,hz⟩

theorem wordResult {op xs ys x} (h : LIST_REL (v_rel m f r c) xs ys)
    (he : closSem.do_word_app op xs = some x) :
    ∃ y, bvlSem.do_word_app op ys = some y ∧ v_rel m f r c x y := by
  unfold closSem.do_word_app at he
  split at he <;> try contradiction
  all_goals
    simp [consNum,consWord,relNilEq] at h
    subst ys
    simp only [bvlSem.do_word_app]
    repeat' split at he
    all_goals
      cases he <;> try simp_all only [↓reduceIte]
    all_goals exact ⟨_,rfl,by first | exact .num _ | exact .word _ | exact relBool _⟩

def appMatch (f : fmap Nat Nat) (s : closSem.state κ φ) (t : bvlSem.state κ φ)
    (op : closLang.op) (ys : List B) (v : C) (s' : closSem.state κ φ) :=
  ∃ w t', bvlSem.do_app (compile_op op) ys t = .Rval (w,t') ∧
    v_rel s.max_app f t.refs t.code v w ∧ state_rel f s' t' ∧ t.refs = t'.refs ∧ t.code = t'.code

theorem pureMatch {op ys x y} (hs : state_rel f s t)
    (h : v_rel s.max_app f t.refs t.code x y)
    (he : bvlSem.do_app (compile_op op) ys t = .Rval (y,t)) :
    appMatch f s t op ys x s := ⟨_,_,he,h,hs,rfl,rfl⟩

theorem intBody {op xs ys x} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_int_app op xs = some x) : appMatch f s t (.IntOp op) ys x s := by
  unfold closSem.do_int_app at he
  split at he <;> try contradiction
  all_goals
    simp [consNum,consWord,relNilEq] at h
    subst ys
    try simp only [OPTION_MAP,Option.map] at he
    repeat' split at he
    all_goals
      first
      | contradiction
      | cases he
        first
        | apply pureMatch hs (.num _)
        | apply pureMatch hs (relBool _)
        simp_all only [compile_op,bvlSem.do_app,bvlSem.do_int_app,OPTION_MAP,Option.map,↓reduceIte]

theorem smallBody {op xs ys x s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.IntOp (.Smallnum op)) xs s = .Rval (x,s')) :
    appMatch f s t (.IntOp (.Smallnum op)) ys x s' := by
  simp only [closSem.do_app] at he
  split at he
  · rename_i i j w
    obtain ⟨_,_,rfl,h1,h⟩ := unconsR h
    obtain ⟨_,_,rfl,h2,h⟩ := unconsR h
    obtain ⟨y,_,rfl,hy,h⟩ := unconsR h
    rw [relNum h1,relNum h2,nilR h]
    split at he <;> try contradiction
    rename_i n hn
    obtain ⟨k,hk,le⟩ := witnessMono hs hy hn
    have mono (r : Sum Int Prop) (e : bounded_smallnum_app (some n) op i j = some r) :
        bounded_smallnum_app (some k) op i j = some r :=
      bounded_smallnum_app_mono _ _ _ _ _ _ ⟨by
        intro z h
        simp only [semanticPrimitives.index_in_bounds] at *
        omega,e⟩
    split at he <;> try contradiction
    · rename_i v hv
      cases he
      exact pureMatch hs (.num _) (by simp [compile_op,bvlSem.do_app,hk,mono _ hv])
    · rename_i v hv
      cases he
      exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,hk,mono _ hv])
  · split at he <;> try contradiction
    rename_i v hv
    cases he
    exact intBody hs h hv

theorem updateR {α β : Type} {R : α → β → Prop} {x y xs ys}
    (h : LIST_REL R xs ys) (hx : R x y) (n : Nat) :
    LIST_REL R (LUPDATE x n xs) (LUPDATE y n ys) := by
  induction xs generalizing n ys with
  | nil => rw [nilR h]; cases n <;> exact True.intro
  | cons a xs ih =>
    obtain ⟨b,l,rfl,hb,hl⟩ := unconsR h
    cases n with
    | zero => exact ⟨hx,hl⟩
    | succ n => exact ⟨hb,ih hl n⟩

theorem globalsShape (hs : state_rel f s t) :
    ∃ ys, t.globals = some (global_table s.max_app)::ys ∧
      LIST_REL (OPTREL (v_rel s.max_app f t.refs t.code)) s.globals ys := by
  have h := hs.2.2.1
  have g := hs.2.1
  cases e : t.globals with
  | nil => simp [closSem.get_global,e,LENGTH] at h
  | cons y ys =>
    simp [closSem.get_global,e,LENGTH,EL,HD] at h
    rw [e] at g
    exact ⟨ys,by rw [h],g⟩

theorem changeGlobals (hs : state_rel f s t) {xs ys}
    (h : LIST_REL (OPTREL (v_rel s.max_app f t.refs t.code)) xs ys) :
    state_rel f {s with globals := xs} {t with globals := some (global_table s.max_app)::ys} :=
  ⟨hs.1,h,by simp [closSem.get_global,LENGTH,EL,HD],hs.2.2.2⟩

theorem getTail {α : Type} [Nonempty α] (x : α) (xs : List α) (n : Nat) :
    closSem.get_global (n+num_added_globals) (x::xs) = closSem.get_global n xs := by
  simp [closSem.get_global,LENGTH,num_added_globals,EL,TL]

theorem getGlobals {xs ys n v}
    (h : LIST_REL (OPTREL (v_rel m f r c)) xs ys)
    (e : closSem.get_global n xs = some (some v)) :
    ∃ w, closSem.get_global n ys = some (some w) ∧ v_rel m f r c v w := by
  unfold closSem.get_global at *
  split at e <;> try contradiction
  rename_i hn
  have hr := atR h hn
  rw [Option.some.inj e] at hr
  rw [if_pos (by rw [LENGTH,← listLen h]; exact hn)]
  cases eq : EL n ys <;> rw [eq] at hr
  · contradiction
  · exact ⟨_,rfl,hr⟩

theorem globBody {o xs ys x s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.GlobOp o) xs s = .Rval (x,s')) :
    appMatch f s t (.GlobOp o) ys x s' := by
  obtain ⟨gs,hg,hr⟩ := globalsShape hs
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  · rw [nilR h]
    split at he <;> try contradiction
    rename_i v e
    obtain ⟨w,hw,hv⟩ := getGlobals hr e
    cases he
    exact pureMatch hs hv (by simp [compile_op,bvlSem.do_app,hg,getTail,hw])
  · simp [consNum,relNilEq] at h
    subst ys
    split at he <;> try contradiction
    rename_i hn
    split at he <;> try contradiction
    rename_i v e
    obtain ⟨w,hw,hv⟩ := getGlobals hr e
    cases he
    exact pureMatch hs hv (by simp [compile_op,bvlSem.do_app,hg,getTail,hw,hn])
  · rename_i n v
    obtain ⟨w,zs,rfl,hw,hz⟩ := unconsR h
    rw [nilR hz]
    split at he <;> try contradiction
    rename_i e
    have lt : n < LENGTH gs := by
      rw [LENGTH,← listLen hr]
      unfold closSem.get_global at e
      split at e <;> first | assumption | contradiction
    cases he
    refine ⟨_,_,?_,relUnit,changeGlobals hs (updateR hr (x := some v) (y := some w) hw n),rfl,rfl⟩
    simp [compile_op,bvlSem.do_app,hg,getTail,closSem.get_global,num_added_globals,LUPDATE,LENGTH] at *
    rw [if_pos lt]
  · rename_i i
    simp [consNum,relNilEq] at h
    subst ys
    split at he <;> try contradiction
    rename_i hn
    cases he
    have hrp (k : Nat) : LIST_REL (OPTREL (v_rel s.max_app f t.refs t.code))
        (REPLICATE k none) (REPLICATE k none) := by
      induction k with
      | zero => exact True.intro
      | succ k ih => exact ⟨True.intro,ih⟩
    exact ⟨_,_,by simp [compile_op,bvlSem.do_app,hg,hn],relUnit,
      changeGlobals hs (appendR hr (hrp (Num i))),rfl,rfl⟩

theorem sliceR {α β : Type} {R : α → β → Prop} {xs ys} (h : LIST_REL R xs ys)
    (n k : Nat) : LIST_REL R (TAKE n (DROP k xs)) (TAKE n (DROP k ys)) := by
  have hh : LIST_REL R (DROP k xs) (DROP k ys) := by
    induction k generalizing xs ys with
    | zero => exact h
    | succ k ih =>
      cases xs with
      | nil => rw [nilR h]; exact True.intro
      | cons =>
        obtain ⟨_,_,rfl,_,hz⟩ := unconsR h
        exact ih hz
  generalize DROP k xs = a, DROP k ys = b at *
  induction n generalizing a b with
  | zero => simp [TAKE,LIST_REL]
  | succ n ih =>
    cases a with
    | nil => rw [nilR hh]; exact True.intro
    | cons =>
      obtain ⟨_,_,rfl,hy,hz⟩ := unconsR hh
      exact ⟨hy,ih _ _ hz⟩

theorem blockBody {o : block_op} {xs ys x s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (hc : ∀ k, o ≠ .Constant k)
    (he : closSem.do_app (.BlockOp o) xs s = .Rval (x,s')) :
    appMatch f s t (.BlockOp o) ys x s' := by
  simp only [closSem.do_app] at he
  split at he
  · exact False.elim (hc _ rfl)
  · cases he
    exact pureMatch hs (.block _ (vsIff.mpr h)) (by simp [compile_op,bvlSem.do_app])
  · obtain ⟨y,ys,rfl,hy,hl⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    simp only [consNum] at hl
    obtain ⟨_,rfl,_,rfl,_,rfl,hr⟩ := hl
    split at he <;> try contradiction
    rename_i e
    cases he
    apply pureMatch hs (.block _ (vsIff.mpr (appendR hr (sliceR hz _ _))))
    simp only [compile_op,bvlSem.do_app,LENGTH,← listLen hz,← listLen hr]
    exact if_neg e
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨z,_,rfl,hz,hz'⟩ := unconsR tailRel
    rw [nilR hz']
    split at he <;> try contradiction
    rename_i h1
    split at he <;> try contradiction
    rename_i h2
    cases he
    have bool (v : C) (h : ¬ (v ≠ closSem.Boolv True ∧ v ≠ closSem.Boolv False)) :
        v = closSem.Boolv True ∨ v = closSem.Boolv False := by grind
    have h1 := bool _ h1
    have h2 := bool _ h2
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
      rw [(v_rel_Boolv _ _ _ _ _ closSem.Unit _).1.mp hy,
        (v_rel_Boolv _ _ _ _ _ closSem.Unit _).1.mp hz] <;>
      apply pureMatch hs (relBool _) <;>
      simp [compile_op,bvlSem.do_app,bvlSem.Boolv,closSem.Boolv,bool_to_tag,true_tag,false_tag]
  · obtain ⟨y,_,rfl,hy,h⟩ := unconsR h
    rw [nilR h]
    split at he
    · rename_i e; rw [e] at hy
      cases he
      rw [(v_rel_Boolv _ _ _ _ _ closSem.Unit _).1.mp hy]
      exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app])
    split at he <;> try contradiction
    rename_i e; rw [e] at hy
    cases he
    rw [(v_rel_Boolv _ _ _ _ _ closSem.Unit _).1.mp hy]
    exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,bvlSem.Boolv,true_tag,false_tag])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    rw [nilR tailRel]
    split at he <;> try contradiction
    rename_i lt
    cases he
    exact pureMatch hs (atR hz lt) (by
      simp only [compile_op,bvlSem.do_app,LENGTH,← listLen hz]
      exact if_pos lt)
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨z,_,rfl,hz,hz'⟩ := unconsR tailRel
    rw [nilR hz']
    split at he <;> try contradiction
    rename_i xs zs hx hw
    obtain ⟨ys,hyl,yr⟩ := v_to_list _ _ _ _ _ _ _ ⟨hx,hy⟩
    obtain ⟨ws,hwl,wr⟩ := v_to_list _ _ _ _ _ _ _ ⟨hw,hz⟩
    cases he
    exact pureMatch hs (list_to_v_v_rel _ _ _ _ _ _ (appendR yr wr))
      (by simp [compile_op,bvlSem.do_app,hyl,hwl])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    rw [nilR tailRel]
    cases he
    exact pureMatch hs (.num _) (by simp [compile_op,bvlSem.do_app,LENGTH,listLen hz])
  · obtain ⟨y,_,rfl,hy,h⟩ := unconsR h
    rw [nilR h]
    split at he <;> try contradiction
    rename_i xs hx
    obtain ⟨ys,hyl,yr⟩ := v_to_list _ _ _ _ _ _ _ ⟨hx,hy⟩
    cases he
    exact pureMatch hs (.block _ (vsIff.mpr yr)) (by simp [compile_op,bvlSem.do_app,hyl])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    rw [nilR tailRel]
    cases he
    exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,LENGTH,listLen hz,clos_tag_shift_eq])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    rw [nilR tailRel]
    cases he
    exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,LENGTH,listLen hz,clos_tag_shift_eq])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    rw [nilR tailRel]
    cases he
    exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,LENGTH,listLen hz,clos_tag_shift_eq])
  · obtain ⟨y,_,rfl,hy,h⟩ := unconsR h
    rw [nilR h]
    split at he <;> try contradiction
    · cases he
      rw [relNum hy]
      exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app])
    · cases he
      rw [relWord hy]
      exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app])
    · cases he
      obtain ⟨p,rfl,hp⟩ := relBytes hy
      exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,hp])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨z,_,rfl,hz,hz'⟩ := unconsR tailRel
    rw [nilR hz']
    have e := do_cmp_state_rel _ _ _ _ _ _ _ ⟨hs,hy,hz⟩
    split at he <;> try contradiction
    rename_i n hn
    cases he
    exact pureMatch hs (.num _) (by simp [compile_op,bvlSem.do_app,← e,hn])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨z,_,rfl,hz,hz'⟩ := unconsR tailRel
    rw [nilR hz']
    have e := do_cmp_state_rel _ _ _ _ _ _ _ ⟨hs,hy,hz⟩
    split at he <;> try contradiction
    rename_i n hn
    cases he
    exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,← e,hn])
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨z,_,rfl,hz,hz'⟩ := unconsR tailRel
    rw [nilR hz']
    have e := do_cmp_state_rel _ _ _ _ _ _ _ ⟨hs,hy,hz⟩
    split at he <;> try contradiction
    rename_i n hn
    cases he
    have eq := hs.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨_,{t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle},
      ?_,relBool _,?_,rfl,rfl⟩
    · simp [compile_op,bvlSem.do_app,← e,hn,eq]
    · unfold state_rel at hs ⊢
      simpa only [eq] using hs
  · obtain ⟨y,_,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨zs,rfl,hz⟩ := (blockIff ..).mp hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    cases he
    exact pureMatch hs (relBool _) (by simp [compile_op,bvlSem.do_app,LENGTH,listLen hz])
  · contradiction

theorem memBody {o : mem_op} {xs ys x s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (r0 : o ≠ .Ref) (r1 : o ≠ .Update) (r2 : o ≠ .XorByte) (r3 : o ≠ .RefArray)
    (r4 : ∀ b, o ≠ .RefByte b) (r5 : o ≠ .UpdateByte) (r6 : o ≠ .UpdateBit)
    (r7 : o ≠ .FromListByte) (r8 : o ≠ .ConcatByteVec)
    (r9 : ∀ b, o ≠ .CopyByte b) (r10 : ∀ b, o ≠ .CopyWord b)
    (he : closSem.do_app (.MemOp o) xs s = .Rval (x,s')) :
    appMatch f s t (.MemOp o) ys x s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  all_goals try exact False.elim (r4 _ rfl)
  all_goals try exact False.elim (r9 _ rfl)
  all_goals try exact False.elim (r10 _ rfl)
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨l,rfl,hr⟩ := (blockIff ..).mp hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i hn
    cases he
    exact pureMatch hs (atR hr hn.2) (by
      simp only [compile_op,bvlSem.do_app,LENGTH,← listLen hr]; exact if_pos hn)
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    obtain ⟨l,ht,hr⟩ := arrayLookup hs hq hv
    split at he <;> try contradiction
    rename_i hn
    cases he
    have nb {i : Int} {n : Nat} (h : 0 ≤ i ∧ i < (n : Int)) : Num i < n := by
      have eq : i = Int.ofNat i.toNat := by rw [Int.ofNat_eq_natCast,Int.toNat_of_nonneg h.1]
      rw [eq,numNat]; omega
    apply pureMatch hs (atR hr (nb hn))
    simp only [compile_op,bvlSem.do_app,ht,LENGTH,← listLen hr]
    exact if_pos hn
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    obtain ⟨l,ht,hr⟩ := arrayLookup hs hq hv
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht,LENGTH,← listLen hr]
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hq hv
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht]
  · simp only [consNum] at h
    obtain ⟨_,rfl,_,rfl,_,rfl,h⟩ := h
    obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hq hv
    split at he <;> try contradiction
    rename_i hn
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht]
    exact if_pos hn
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hq hv
    split at he <;> try contradiction
    rename_i hn
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht]
    exact if_pos hn
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hq hv
    split at he <;> try contradiction
    rename_i hn
    cases he
    apply pureMatch hs (relBool _)
    simp only [compile_op,bvlSem.do_app,ht]
    exact if_pos hn
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,ht⟩ := relBytes hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    cases he
    have bytes (bs : List word8) : LIST_REL (v_rel s.max_app f t.refs t.code)
        (MAP (fun b => closSem.Number (w2n b : Int)) bs)
        (MAP (fun b => bvlSem.Number (w2n b : Int)) bs) := by
      induction bs with
      | nil => exact True.intro
      | cons _ _ ih => exact ⟨.num _,ih⟩
    rename_i bs
    exact pureMatch hs (list_to_v_v_rel _ _ _ _ _ _ (bytes bs)) (by simp [compile_op,bvlSem.do_app,ht])
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,ht⟩ := relBytes hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht]
  · simp only [consNum] at h
    obtain ⟨_,rfl,_,rfl,_,rfl,h⟩ := h
    obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,ht⟩ := relBytes hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i hn
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht]
    exact if_pos hn
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,ht⟩ := relBytes hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i hn
    cases he
    apply pureMatch hs (.num _)
    simp only [compile_op,bvlSem.do_app,ht]
    exact if_pos hn
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,ht⟩ := relBytes hy
    obtain ⟨z,_,rfl,hz,hz'⟩ := unconsR tailRel
    obtain ⟨p,rfl,hp⟩ := relBytes hz
    rw [nilR hz']
    cases he
    apply pureMatch hs (relBool _)
    simp only [compile_op,bvlSem.do_app,ht,hp,bytes_to_mlstring,Function.comp_def]
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,ht⟩ := relBytes hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    cases he
    apply pureMatch hs (relBool _)
    simp only [compile_op,bvlSem.do_app,ht]
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hq hv
    cases he
    apply pureMatch hs (relBool _)
    simp only [compile_op,bvlSem.do_app,ht]
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hq hv
    cases he
    apply pureMatch hs (relBool _)
    simp only [compile_op,bvlSem.do_app,ht]
  · obtain ⟨y,zs,rfl,hy,tailRel⟩ := unconsR h
    obtain ⟨q,rfl,hq⟩ := relPtr hy
    simp [consNum,relNilEq] at tailRel
    rw [tailRel]
    split at he <;> try contradiction
    rename_i vs hv
    obtain ⟨l,ht,hr⟩ := arrayLookup hs hq hv
    cases he
    apply pureMatch hs (relBool _)
    simp only [compile_op,bvlSem.do_app,ht,LENGTH,← listLen hr]
  · simp [consNum,relNilEq] at h
    subst ys
    cases he
    apply pureMatch hs (relUnit)
    simp only [compile_op,bvlSem.do_app]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem do_app {κ φ : Type} (op : closLang.op) (xs : List C) (s1 : closSem.state κ φ)
    (t1 : bvlSem.state κ φ) (f : fmap Nat Nat) (ys : List B) (v : C) (s2 : closSem.state κ φ) :
    (closSem.do_app op xs s1 = .Rval (v, s2)) ∧
      state_rel f s1 t1 ∧
      LIST_REL (v_rel s1.max_app f t1.refs t1.code) xs ys ∧
      (op ≠ MemOp Ref) ∧ (op ≠ MemOp Update) ∧ (op ≠ MemOp XorByte) ∧
      (op ≠ MemOp RefArray) ∧ (∀ f, op ≠ MemOp (RefByte f)) ∧ (op ≠ MemOp UpdateByte) ∧
      (op ≠ MemOp UpdateBit) ∧
      (op ≠ MemOp FromListByte) ∧ op ≠ MemOp ConcatByteVec ∧
      (∀ b, op ≠ MemOp (CopyByte b)) ∧ (∀ b, op ≠ MemOp (CopyWord b)) ∧
      (∀ c, op ≠ BlockOp (Constant c)) ∧
      (∀ n, op ≠ (FFI n)) ∧
      (∀ t, op ≠ (ThunkOp t)) →
      ∃ w t2,
        (bvlSem.do_app (compile_op op) ys t1 = .Rval (w, t2)) ∧
        v_rel s1.max_app f t1.refs t1.code v w ∧
        state_rel f s2 t2 ∧
        (t1.refs = t2.refs) ∧ (t1.code = t2.code) := by
  rintro ⟨he,hs,h,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,hc,hf,ht⟩
  change appMatch f s1 t1 op ys v s2
  cases op with
  | Label | Install => simp [closSem.do_app] at he
  | FFI => exact False.elim (hf _ rfl)
  | ThunkOp => exact False.elim (ht _ rfl)
  | GlobOp => exact globBody hs h he
  | BlockOp => exact blockBody hs h (fun k e => hc k (congrArg BlockOp e)) he
  | MemOp =>
    exact memBody hs h (fun e => r0 (congrArg MemOp e)) (fun e => r1 (congrArg MemOp e))
      (fun e => r2 (congrArg MemOp e)) (fun e => r3 (congrArg MemOp e))
      (fun b e => r4 b (congrArg MemOp e)) (fun e => r5 (congrArg MemOp e))
      (fun e => r6 (congrArg MemOp e)) (fun e => r7 (congrArg MemOp e))
      (fun e => r8 (congrArg MemOp e)) (fun b e => r9 b (congrArg MemOp e))
      (fun b e => r10 b (congrArg MemOp e)) he
  | WordOp =>
    simp only [closSem.do_app] at he
    split at he <;> try contradiction
    rename_i x hx
    cases he
    obtain ⟨y,hy,hr⟩ := wordResult h hx
    exact pureMatch hs hr (by simp [compile_op,bvlSem.do_app,hy])
  | IntOp o =>
    cases o
    case Smallnum => exact smallBody hs h he
    all_goals
      simp only [closSem.do_app] at he
      split at he <;> try contradiction
    all_goals
      rename_i x hx
      cases he
      exact intBody hs h hx

/- HOL4: do_app op xs s1 = Rerr err ∧
   err ≠ Rabort Rtype_error ∧
   state_rel f s1 t1 ∧
   LIST_REL (v_rel s1.max_app f t1.refs t1.code) xs ys
   ⇒
   ∃e. do_app (compile_op op) ys t1 = Rerr e ∧
       exc_rel (v_rel s1.max_app f t1.refs t1.code) err e -/
theorem do_app_err {κ φ : Type} (op : closLang.op) (xs : List C) (s1 : closSem.state κ φ)
    (t1 : bvlSem.state κ φ) (f : fmap Nat Nat) (ys : List B)
    (err : semanticPrimitives.error_result C) :
    closSem.do_app op xs s1 = .Rerr err ∧
      err ≠ .Rabort .Rtype_error ∧
      state_rel f s1 t1 ∧
      LIST_REL (v_rel s1.max_app f t1.refs t1.code) xs ys →
      ∃ e, bvlSem.do_app (compile_op op) ys t1 = .Rerr e ∧
          semanticPrimitivesProps.exc_rel (v_rel s1.max_app f t1.refs t1.code) err e := by
  rintro ⟨he,hne,hs,hr⟩
  have hf := _root_.Aux.M9PartB.appFacts op xs s1
  rw [he] at hf
  obtain h | ⟨out,n,rfl,rfl⟩ := hf
  · exact False.elim (hne h)
  simp only [closSem.do_app] at he
  split at he <;> try solve | cases he
  rename_i conf b p
  split at he <;> try solve | cases he
  rename_i ws hl
  split at he <;> try solve | cases he
  rename_i oc hc
  cases he
  obtain _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ := ys <;> simp only [LIST_REL] at hr <;> try simp_all only [and_false]
  obtain ⟨hx,hy,_⟩ := hr
  obtain ⟨i,rfl,hi⟩ : ∃ i, x = bvlSem.RefPtr True i ∧ FLOOKUP t1.refs i = some (.ByteArray True conf) := by
    cases hx with
    | bytes h => exact ⟨_,rfl,h⟩
    | closure _ h => cases h
    | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
  obtain ⟨j,rfl,hj⟩ : ∃ j, y = bvlSem.RefPtr b j ∧ FLOOKUP f p = some j := by
    cases hy with
    | ptr _ h => exact ⟨_,rfl,h⟩
    | closure _ h => cases h
    | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
  obtain ⟨w,hw,hw'⟩ := state_rel_refs_lookup f s1 t1 p j _ ⟨hs,hl,hj⟩
  have eq : w = .ByteArray False ws := by cases w <;> simp [ref_rel] at * <;> grind
  subst w
  exact ⟨.Rabort (.Rffi_error out),by simp [compile_op,bvlSem.do_app,hi,hw,← hs.1,hc],rfl⟩

/- HOL4: eq_res x ≠ Rerr (Rabort Rtimeout_error) -/
theorem eq_res_not_timeout {α : Type} (x : semanticPrimitives.eq_result) :
    (eq_res x : semanticPrimitives.result (List B) α) ≠ .Rerr (.Rabort .Rtimeout_error) := by
  cases x <;> simp [eq_res]

/- HOL4: n < LENGTH env ∧
   EL n env = bvlSem$Block t vs
   ⇒
   evaluate ([check_closure n e],env,s) =
   if t = closure_tag ∨ t = partial_app_tag then
     (eq_res (Eq_val T),s)
   else
     evaluate ([e],env,s) -/
theorem evaluate_check_closure {κ φ : Type} (n t : Nat) (env vs : List B) (e : bvl.exp)
    (s : bvlSem.state κ φ) :
    n < LENGTH env ∧
      EL n env = bvlSem.Block t vs →
      bvlSem.evaluate ([check_closure n e], env, s) =
      if t = closure_tag ∨ t = partial_app_tag then
        (eq_res (.Eq_val True), s)
      else
        bvlSem.evaluate ([e], env, s) := by
  rintro ⟨hn,he⟩
  have test (k : Nat) :
      bvlSem.evaluate ([bvl.Op (BlockOp (TagEq k)) [bvl.Var n]],env,s) =
        (.Rval [bvlSem.Boolv (t=k)],s) := by
    rw [bvlSem.evaluate,bvlSem.evaluate,if_pos hn,he]
    simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_singleton]
    simp [bvlSem.do_app]
  have yes : bvlSem.evaluate ([bvl.Bool True],env,s) = (.Rval [bvlSem.Boolv True],s) := by
    rw [bvl.Bool,bvlSem.evaluate,bvlSem.evaluate]
    simp [bvlSem.fix_clock,REVERSE,bvlSem.do_app,bvlSem.Boolv]
  have ne : bvlSem.Boolv True ≠ bvlSem.Boolv False := by
    simp [bvlSem.Boolv,bool_to_tag,true_tag,false_tag]
  rw [check_closure,bvlSem.evaluate,test]
  by_cases a : t = closure_tag
  · simp [a,bvlSem.fix_clock,HD,yes,eq_res]
  · simp only [bvlSem.fix_clock,Nat.min_self,HD,show (t = closure_tag) = False by simp [a],ne,if_false,if_true]
    rw [bvlSem.evaluate,test]
    by_cases b : t = partial_app_tag <;> simp [a,b,bvlSem.fix_clock,HD,yes,eq_res,ne]

/- HOL4: ?x. ~(x IN FDOM (t1:('c,'ffi) bvlSem$state).refs) -/
theorem EXISTS_NOT_IN_refs {κ φ : Type} (t1 : bvlSem.state κ φ) :
    ∃ x, ¬(x ∈ FDOM t1.refs) := by
  obtain ⟨l,h⟩ := t1.refs.finite
  refine ⟨l.sum+1, fun he => ?_⟩
  have hh := h _ he
  suffices ∀ x ∈ l, x ≤ l.sum from Nat.not_succ_le_self _ (this _ hh)
  clear hh he h
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih x h; omega

/- HOL4: !vs env xs env2.
      (lookup_vars vs env = SOME xs) /\
      env_rel max_app f refs code env env2 ==>
      ?ys. (!t1: ('c,'ffi) bvlSem$state. (evaluate (MAP Var vs,env2,t1) = (Rval ys,t1))) /\
           EVERY2 (v_rel max_app f refs code) xs ys /\
           (LENGTH vs = LENGTH xs) -/
theorem lookup_vars_IMP2 {κ φ α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) :
    ∀ vs env xs env2,
      (misc.lookup_vars vs env = some xs) ∧
      env_rel max_app f refs code env env2 →
      ∃ ys, (∀ (t1 : bvlSem.state κ φ), (bvlSem.evaluate (MAP bvl.Var vs, env2, t1) = (.Rval ys, t1))) ∧
           LIST_REL (v_rel max_app f refs code) xs ys ∧
           (LENGTH vs = LENGTH xs) := by
  intro vs
  induction vs with
  | nil =>
    rintro env xs env2 ⟨h,_⟩
    simp [misc.lookup_vars] at h
    subst xs
    exact ⟨[],by intro; rw [MAP,List.map_nil,bvlSem.evaluate],True.intro,rfl⟩
  | cons v vs ih =>
    rintro env xs env2 ⟨h,he⟩
    rw [misc.lookup_vars] at h
    split at h
    · rename_i hv
      cases e : misc.lookup_vars vs env with
      | none => simp [e] at h
      | some l =>
        simp [e] at h
        subst xs
        obtain ⟨ys,ev,hr,hl⟩ := ih env l env2 ⟨e,he⟩
        obtain ⟨hv',hrel⟩ := LESS_LENGTH_env_rel_IMP _ _ _ _ env env2 v ⟨hv,he⟩
        refine ⟨EL v env2 :: ys,?_,⟨hrel,hr⟩,congrArg Nat.succ hl⟩
        intro s
        rw [MAP,List.map_cons]
        have hvv : bvlSem.evaluate ([bvl.Var v],env2,s) = (.Rval [EL v env2],s) := by
          rw [bvlSem.evaluate,if_pos hv']
        exact evalCons hvv (ev s)
    · contradiction

/- HOL4: !vs env xs env2.
      (lookup_vars vs env = SOME xs) /\
      env_rel max_app f refs code env env2 ==>
      ?ys. (evaluate (MAP Var vs,env2,t1) = (Rval ys,t1:('c, 'ffi) bvlSem$state)) /\
           EVERY2 (v_rel max_app f refs code) xs ys /\
           (LENGTH vs = LENGTH xs) -/
theorem lookup_vars_IMP {κ φ α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) (t1 : bvlSem.state κ φ) :
    ∀ vs env xs env2,
      (misc.lookup_vars vs env = some xs) ∧
      env_rel max_app f refs code env env2 →
      ∃ ys, (bvlSem.evaluate (MAP bvl.Var vs, env2, t1) = (.Rval ys, t1)) ∧
           LIST_REL (v_rel max_app f refs code) xs ys ∧
           (LENGTH vs = LENGTH xs) := by
  intro vs env xs env2 h
  obtain ⟨ys,e,r⟩ := lookup_vars_IMP2 (κ := κ) (φ := φ) _ _ _ _ vs env xs env2 h
  exact ⟨ys,e t1,r⟩

/- HOL4: (compile_exps max_app xs aux = (c,aux1)) /\
    code_installed aux1 code ==>
    code_installed aux code -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem buildAppend (xs : List (Nat × bvl.exp)) (n : Nat) (a b : clos_to_bvl.Aux.Code) :
    build_aux n xs (a ++ b) = ((build_aux n xs a).1,(build_aux n xs a).2 ++ b) := by
  induction xs generalizing n a with
  | nil => rfl
  | cons x xs ih => exact ih (n+2) ((n,x)::a)

theorem compileList (m : Nat) (l : List exp) (a : clos_to_bvl.Aux.Code) :
    compile_exps m l a = compile_exp_list m l a := by
  induction l generalizing a with
  | nil => simp [compile_exps,compile_exp_list]
  | cons x xs ih =>
    cases xs with
    | nil => simp [compile_exps,compile_exp_list]
    | cons => rw [compile_exps,compile_exp_list]; simp only [ih]

theorem compLength (m : Nat) (l : List exp) (a : clos_to_bvl.Aux.Code) :
    (compile_exps m l a).1.length = l.length := by
  rw [compileList]
  induction l generalizing a with
  | nil => simp [compile_exp_list]
  | cons x xs ih => simp [compile_exp_list,ih]

theorem compAppend (m : Nat) (l : List exp) (a b : clos_to_bvl.Aux.Code) :
    compile_exps m l (a ++ b) = ((compile_exps m l a).1,(compile_exps m l a).2 ++ b) := by
  simp only [compileList]
  induction l, a using compile_exp_list.induct m
    (motive_1 := fun x a => compile_exp_sing m x (a ++ b) =
      ((compile_exp_sing m x a).1,(compile_exp_sing m x a).2 ++ b))
    (motive_2 := fun xs a => clos_to_bvl.Aux.compileFns m xs (a ++ b) =
      ((clos_to_bvl.Aux.compileFns m xs a).1,(clos_to_bvl.Aux.compileFns m xs a).2 ++ b))
  all_goals
    try simp_all only [List.cons_append]
    first | rw [compile_exp_sing, compile_exp_sing] | rw [compile_exp_list, compile_exp_list]
                | rw [clos_to_bvl.Aux.compileFns, clos_to_bvl.Aux.compileFns]
  all_goals simp_all +zetaDelta only [buildAppend,List.cons_append]

theorem compSuffix (m : Nat) (l : List exp) (a : clos_to_bvl.Aux.Code) :
    (compile_exps m l a).2 = (compile_exps m l []).2 ++ a := by
  simpa using congrArg Prod.snd (compAppend m l [] a)
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_exps_IMP_code_installed {α : Type} (max_app : Nat) (xs : List exp)
    (aux aux1 : List (Nat × Nat × bvl.exp)) (c : List bvl.exp) (code : Code α) :
    (compile_exps max_app xs aux = (c, aux1)) ∧
      code_installed aux1 code →
      code_installed aux code := by
  rintro ⟨h,hc⟩
  have he := compSuffix max_app xs aux
  rw [h] at he
  rw [code_installed,_root_.Aux.EVERY_iff] at *
  intro x hx
  exact hc x (by rw [show aux1 = _ from he]; exact List.mem_append_right _ hx)

/- HOL4: !exps aux1 c7 aux7 i n8 n4 aux5 num_args e.
      EL i exps = (num_args, e) ∧
      (compile_exps max_app (MAP SND exps) aux1 = (c7,aux7)) /\ i < LENGTH exps /\
      (build_aux n8 (MAP2 (code_for_recc_case k) (MAP FST exps) c7) aux7 = (n4,aux5)) /\
      code_installed aux5 t1.code ==>
      ?aux c aux1'.
        compile_exps max_app [e] aux = ([c],aux1') /\
        (?md. lookup (n8 + 2*i) t1.code = SOME (num_args + 1,SND (code_for_recc_case k num_args c),md)) /\
        code_installed aux1' t1.code -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem buildInstalled {α : Type} {n a : Nat} {xs : List (Nat × bvl.exp)}
    {aux b : clos_to_bvl.Aux.Code} {code : Code α}
    (h : build_aux n xs aux = (a,b)) (hi : code_installed b code) :
    code_installed aux code ∧ ∀ i, i < xs.length →
      ∃ md, sptree.lookup (n+2*i) code = some ((EL i xs).1,(EL i xs).2,md) := by
  induction xs generalizing n aux with
  | nil => cases h; exact ⟨hi,by simp⟩
  | cons x xs ih =>
    obtain ⟨ht,hl⟩ := ih (n := n+2) (aux := (n,x)::aux) h
    rw [code_installed,EVERY] at ht
    refine ⟨ht.2,?_⟩
    intro i hi
    cases i with
    | zero => simpa [EL,HD] using ht.1
    | succ i =>
      rw [show n + 2*(i+1) = n+2+2*i by omega]
      exact hl i (Nat.lt_of_succ_lt_succ hi)
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_exps_LIST_IMP_compile_exps_EL {κ φ : Type} (max_app k : Nat) (t1 : bvlSem.state κ φ) :
    ∀ exps aux1 c7 aux7 i n8 n4 aux5 num_args e,
      EL i exps = (num_args, e) ∧
      (compile_exps max_app (MAP Prod.snd exps) aux1 = (c7, aux7)) ∧ i < LENGTH exps ∧
      (build_aux n8 (MAP2 (code_for_recc_case k) (MAP Prod.fst exps) c7) aux7 = (n4, aux5)) ∧
      code_installed aux5 t1.code →
      ∃ aux c aux1',
        compile_exps max_app [e] aux = ([c], aux1') ∧
        (∃ md, sptree.lookup (n8 + 2 * i) t1.code = some (num_args + 1, Prod.snd (code_for_recc_case k num_args c), md)) ∧
        code_installed aux1' t1.code := by
  rintro xs a ys b i n p z k' e ⟨he,hc,hi,hb,hz⟩
  obtain ⟨ht,hl⟩ := buildInstalled hb hz
  clear hb hz
  induction xs generalizing a ys i n with
  | nil => simp [LENGTH] at hi
  | cons x xs ih =>
    simp only [MAP,List.map_cons,compileList,compile_exp_list] at hc
    cases ha : compile_exp_sing max_app x.2 a with
    | mk y a' =>
      cases hd : compile_exp_list max_app (xs.map Prod.snd) a' with
      | mk ys' b' =>
        simp only [ha,hd,Prod.mk.injEq] at hc
        obtain ⟨rfl,rfl⟩ := hc
        rw [← compileList] at hd
        simp only [MAP,List.map_cons,MAP2,List.length_cons] at hl
        cases i with
        | zero =>
          change x = _ at he
          subst x
          exact ⟨a,y,a',by simp [compile_exps,ha],hl 0 (by omega),
            compile_exps_IMP_code_installed _ _ _ _ _ _ ⟨hd,ht⟩⟩
        | succ i =>
          rw [show n+2*(i+1) = n+2+2*i by omega]
          refine ih a' ys' i (n+2) he hd (Nat.lt_of_succ_lt_succ hi) ?_
          intro j hj
          rw [show n+2+2*j = n+2*(j+1) by omega]
          exact hl (j+1) (Nat.succ_lt_succ hj)

/- HOL4: ∀ls aux l2 aux2 n. compile_exps ma ls aux = (l2, aux2) ∧
   n < LENGTH ls
  ⇒
  ∃auxn aux2n.
  compile_exps ma [EL n ls] auxn = ([EL n l2], aux2n) ∧
  IS_SUBLIST aux2 aux2n -/
theorem compile_exps_EL (ma : Nat) :
    ∀ ls aux l2 aux2 n, compile_exps ma ls aux = (l2, aux2) ∧
       n < LENGTH ls →
      ∃ auxn aux2n,
      compile_exps ma [EL n ls] auxn = ([EL n l2], aux2n) ∧
      IS_SUBLIST aux2 aux2n := by
  intro ls
  induction ls with
  | nil => simp [LENGTH]
  | cons x xs ih =>
    rintro a l b n ⟨h,hn⟩
    rw [compileList,compile_exp_list] at h
    cases e : compile_exp_sing ma x a with
    | mk y a' =>
      cases d : compile_exp_list ma xs a' with
      | mk ys b' =>
        simp only [e,d,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [← compileList] at d
        cases n with
        | zero =>
          refine ⟨a,a',by simp [EL,HD,compile_exps,e],?_⟩
          have he := compSuffix ma xs a'
          rw [d] at he
          exact (sub _ _).mpr ⟨_,[],by simpa using he⟩
        | succ n =>
          exact ih _ _ _ _ ⟨d,Nat.lt_of_succ_lt_succ hn⟩

/- HOL4: !(ll:(num#'a) list) n7 rr env' (t1:('c,'ffi) bvlSem$state) ys c8 (x:(num#'a)) (x':(num#'a)) ck.
     EVERY (\n. n7 + ns + 2* n IN domain t1.code) (GENLIST I (LENGTH ll)) ==>
     (evaluate
       ([recc_Lets (n7 + ns) (REVERSE (MAP FST ll)) (LENGTH ll) (HD c8)],
        Block closure_tag [CodePtr (n7 + (ns + 2 * LENGTH ll)); Number (&(FST x-1)); RefPtr T rr]::env',
        t1 with <| refs := t1.refs |+ (rr,
               ValueArray
               (MAP (K (Number 0)) (MAP FST ll) ++
                [Block closure_tag [CodePtr (n7 + (ns + 2* LENGTH ll)); Number (&(FST x'-1)); RefPtr T rr]]++ys));clock := ck |>) =
      evaluate
       ([HD c8],
        MAP2 (\n args. Block closure_tag [CodePtr (n7 + ns + 2* n); Number &(args-1); RefPtr T rr])
                  (GENLIST I (LENGTH ll + 1)) (MAP FST ll ++ [FST x]) ++ env',
        t1 with <| refs := t1.refs |+ (rr,
               ValueArray
               (MAP2 (\n args. Block closure_tag [CodePtr (n7 + ns + 2* n); Number &(args-1); RefPtr T rr])
                  (GENLIST I (LENGTH ll + 1)) (MAP FST ll ++ [FST x']) ++ ys)); clock := ck |>)) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
def slot (base r i a : Nat) : B :=
  .Block closure_tag [.CodePtr (base+2*i),.Number (Int.ofNat (a-1)),.RefPtr True r]

def slots (base r : Nat) (ns : List Nat) :=
  MAP2 (slot base r) (GENLIST HOL.I ns.length) ns

theorem slotsLast (base r a : Nat) (ns : List Nat) :
    slots base r (ns++[a]) = slots base r ns ++ [slot base r ns.length a] := by
  unfold slots
  rw [List.length_append,List.length_singleton,GENLIST]
  simpa only [snoc,HOL.I] using map2_snoc (GENLIST (HOL.I : Nat → Nat) ns.length) ns (slot base r)
    ns.length a (by simp [LENGTH,gen])

theorem writeIndex (x y : B) (xs ys : List B) :
    LUPDATE x xs.length (xs ++ y::ys) = xs ++ x::ys := by
  induction xs <;> simp_all [LUPDATE]

theorem reccStep {κ φ : Type} (s : bvlSem.state κ φ) (r base a p j : Nat) (env pre post : List B)
    (h : base+2*pre.length ∈ sptree.domain s.code) :
    let old := bvlSem.Block closure_tag [.CodePtr p,.Number (Int.ofNat j),.RefPtr True r]
    let v := slot base r pre.length a
    bvlSem.evaluate ([recc_Let (base+2*pre.length) a pre.length],old::env,
        {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ .Number 0 :: post))}) =
      (.Rval [v],{s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ v::post))}) := by
  intro old v
  let t := {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ bvlSem.Number 0::post))}
  let u := {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ v::post))}
  let ptr := bvlSem.RefPtr True r
  let vs := ptr::old::env
  have he : bvlSem.evaluate ([bvl.mk_elem_at (bvl.Var 0) 2],old::env,t) = (.Rval [ptr],t) :=
    evalElem (evalVar (i := 0) (v := old) (by simp) rfl) (by simp) rfl
  have hl : bvlSem.evaluate ([mk_label (base+2*pre.length)],vs,t) =
      (.Rval [.CodePtr (base+2*pre.length)],t) := by
    unfold mk_label
    apply evalOp (vs := []) (by rw [bvlSem.evaluate])
    simp [bvlSem.do_app,t,h]
  have hc : bvlSem.evaluate ([bvl.Op (.BlockOp (.Cons closure_tag))
      [bvl.Var 0,mk_const (a-1),mk_label (base+2*pre.length)]],vs,t) = (.Rval [v],t) := by
    apply evalOp (evalCons (evalVar (i := 0) (v := ptr) (by simp [vs]) rfl) (evalCons (evalConst _ _ _) hl))
    simp [bvlSem.do_app,v,slot,ptr]
  have hu : bvlSem.evaluate ([bvl.Op (.MemOp .Update) [bvl.Var 0,mk_const pre.length,bvl.Var 1]],v::vs,t) =
      (.Rval [bvlSem.Unit],u) := by
    have args := evalCons (evalVar (env := v::vs) (i := 0) (v := v) (by simp) rfl)
      (evalCons (evalConst _ t pre.length) (evalVar (i := 1) (v := ptr) (by simp [vs]) rfl))
    have hr : FLOOKUP t.refs r = some (.ValueArray (pre ++ .Number 0::post)) := by
      simp [t,FLOOKUP,FUPDATE]
    have eq : FUPDATE t.refs (r,.ValueArray (pre ++ v::post)) = u.refs := by
      apply _root_.Aux.fmap_ext
      intro k
      by_cases hkr : k = r <;> simp [t,u,FUPDATE,hkr]
    rw [bvlSem.evaluate,args]
    simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,ptr,bvlSem.do_app,hr,numNat,writeIndex,eq]
    rw [if_pos (by simp [LENGTH]; omega)]
  unfold recc_Let recc_Let0
  rw [evalLet he,evalLet hc,bvlSem.evaluate_def.2.2.2.2.1,hu]
  simp only [List.singleton_append]
  exact evalVar (by simp) rfl

theorem snocInd {α : Type} {motive : List α → Prop} (ns : List α)
    (nil : motive []) (append_singleton : ∀ l x, motive l → motive (l++[x])) : motive ns := by
  suffices ∀ l : List α, motive l.reverse by simpa using this ns.reverse
  intro l
  induction l with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem reccRun {κ φ : Type} (s : bvlSem.state κ φ) (r base : Nat) (ns : List Nat)
    (env post : List B) (p j : Nat) (e : bvl.exp)
    (h : ∀ i < ns.length, base+2*i ∈ sptree.domain s.code) :
    let old := bvlSem.Block closure_tag [.CodePtr p,.Number (Int.ofNat j),.RefPtr True r]
    bvlSem.evaluate ([recc_Lets base ns.reverse ns.length e],old::env,
      {s with refs := FUPDATE s.refs (r,.ValueArray (ns.map (HOL.K (.Number 0)) ++ post))}) =
    bvlSem.evaluate ([e],slots base r ns ++ old::env,
      {s with refs := FUPDATE s.refs (r,.ValueArray (slots base r ns ++ post))}) := by
  intro old
  induction ns using snocInd generalizing p j env post with
  | nil => rfl
  | append_singleton ns a ih =>
    have hh := h ns.length (by simp)
    have step := reccStep s r base a p j env (ns.map (HOL.K (bvlSem.Number 0))) post (by simpa using hh)
    simp only [List.length_map] at step
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.length_append,List.length_singleton,recc_Lets,HD,TL,List.map_append,List.map_cons,
      List.map_nil,HOL.K,List.append_assoc,List.singleton_append,slotsLast]
    try dsimp only at step
    rw [bvlSem.evaluate_def.2.2.2.2.1,step]
    exact ih (old::env) (slot base r ns.length a::post) (base+2*ns.length) (a-1)
      (fun i hi => h i (by simp; omega))
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_recc_Lets {α κ φ : Type} (ns : Nat) :
    ∀ (ll : List (Nat × α)) n7 rr env' (t1 : bvlSem.state κ φ) ys c8 (x : Nat × α) (x' : Nat × α) ck,
      EVERY (fun n => n7 + ns + 2 * n ∈ sptree.domain t1.code) (GENLIST I (LENGTH ll)) →
      (bvlSem.evaluate
        ([recc_Lets (n7 + ns) (REVERSE (MAP Prod.fst ll)) (LENGTH ll) (HD c8)],
         bvlSem.Block closure_tag [bvlSem.CodePtr (n7 + (ns + 2 * LENGTH ll)), bvlSem.Number (Int.ofNat (Prod.fst x - 1)), bvlSem.RefPtr True rr] :: env',
         { t1 with refs := FUPDATE t1.refs (rr,
                bvlSem.ValueArray
                (MAP (K (bvlSem.Number 0)) (MAP Prod.fst ll) ++
                 [bvlSem.Block closure_tag [bvlSem.CodePtr (n7 + (ns + 2 * LENGTH ll)), bvlSem.Number (Int.ofNat (Prod.fst x' - 1)), bvlSem.RefPtr True rr]] ++ ys)), clock := ck }) =
       bvlSem.evaluate
        ([HD c8],
         MAP2 (fun n args => bvlSem.Block closure_tag [bvlSem.CodePtr (n7 + ns + 2 * n), bvlSem.Number (Int.ofNat (args - 1)), bvlSem.RefPtr True rr])
                   (GENLIST I (LENGTH ll + 1)) (MAP Prod.fst ll ++ [Prod.fst x]) ++ env',
         { t1 with refs := FUPDATE t1.refs (rr,
                bvlSem.ValueArray
                (MAP2 (fun n args => bvlSem.Block closure_tag [bvlSem.CodePtr (n7 + ns + 2 * n), bvlSem.Number (Int.ofNat (args - 1)), bvlSem.RefPtr True rr])
                   (GENLIST I (LENGTH ll + 1)) (MAP Prod.fst ll ++ [Prod.fst x']) ++ ys)), clock := ck })) := by
  intro ll n r env s ys c x x' ck h
  let base := n+ns
  let a := ll.map Prod.fst
  have hd (i : Nat) (hi : i < a.length) : base+2*i ∈ sptree.domain s.code := by
    apply (_root_.Aux.EVERY_iff ..).mp h i
    rw [gen]
    exact List.mem_map.mpr ⟨i,by simpa [a] using hi,rfl⟩
  have run := reccRun {s with clock := ck} r base a env (slot base r a.length x'.1::ys)
    (base+2*a.length) (x.1-1) (HD c) hd
  have hx := slotsLast base r x.1 a
  have hx' := slotsLast base r x'.1 a
  unfold slots at hx hx'
  simp only [List.length_append,List.length_singleton] at hx hx'
  simp only [MAP,LENGTH,REVERSE,← Nat.add_assoc]
  unfold a at hx hx'
  simp only [List.length_map] at hx hx'
  unfold base slot at hx hx'
  rw [hx,hx']
  simpa only [a,base,slots,slot,List.length_map,List.append_assoc,List.singleton_append] using run

/- HOL4: (!x. r ≠ Rval x) ∧ evaluate (c8,env,s) = (r,s')
    ⇒
    evaluate
           ([case loc of
              NONE => Let (c8++[c7]) (mk_cl_call (Var (LENGTH c8)) (GENLIST Var (LENGTH c8)))
            | SOME loc => Call (LENGTH c8 - 1) (SOME (loc + num_stubs max_app)) (c8++[c7])],env,s) = (r, s') -/
theorem evaluate_app_helper {κ φ : Type} (r : semanticPrimitives.result (List B) B)
    (c8 : List bvl.exp) (c7 : bvl.exp) (env : List B) (loc : Option Nat) (max_app : Nat)
    (s s' : bvlSem.state κ φ) :
    (∀ x, r ≠ .Rval x) ∧ bvlSem.evaluate (c8, env, s) = (r, s') →
      bvlSem.evaluate
             ([match loc with
              | none => bvl.Let (c8 ++ [c7]) (mk_cl_call (bvl.Var (LENGTH c8)) (GENLIST bvl.Var (LENGTH c8)))
              | some loc => bvl.Call (LENGTH c8 - 1) (some (loc + num_stubs max_app)) (c8 ++ [c7])], env, s) = (r, s') := by
  rintro ⟨h,e⟩
  cases r with
  | Rval => exact False.elim (h _ rfl)
  | Rerr err =>
    have he := bvlProps.evaluate_APPEND c8 env s [c7]
    rw [e] at he
    cases loc
    · rw [bvlSem.evaluate_def.2.2.2.2.1,he]
    · rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,he]

/- HOL4: (!x. r ≠ Rval x) ∧ evaluate (c8,env,s) = (Rval x, s') ∧ evaluate ([c7],env,s') = (r,s'')
    ⇒
    evaluate ([case loc of
              NONE => Let (c8++[c7]) (mk_cl_call (Var (LENGTH c8)) (GENLIST Var (LENGTH c8)))
            | SOME loc => Call (LENGTH c8 - 1) (SOME (loc + num_stubs max_app)) (c8++[c7])],env,s) = (r, s'') -/
theorem evaluate_app_helper2 {κ φ : Type} (r : semanticPrimitives.result (List B) B)
    (c8 : List bvl.exp) (c7 : bvl.exp) (env : List B) (loc : Option Nat) (max_app : Nat)
    (s s' s'' : bvlSem.state κ φ) (x : List B) :
    (∀ x, r ≠ .Rval x) ∧ bvlSem.evaluate (c8, env, s) = (.Rval x, s') ∧ bvlSem.evaluate ([c7], env, s') = (r, s'') →
      bvlSem.evaluate ([match loc with
              | none => bvl.Let (c8 ++ [c7]) (mk_cl_call (bvl.Var (LENGTH c8)) (GENLIST bvl.Var (LENGTH c8)))
              | some loc => bvl.Call (LENGTH c8 - 1) (some (loc + num_stubs max_app)) (c8 ++ [c7])], env, s) = (r, s'') := by
  rintro ⟨h,e,d⟩
  cases r with
  | Rval => exact False.elim (h _ rfl)
  | Rerr err =>
    have he := bvlProps.evaluate_APPEND c8 env s [c7]
    simp only [e,d] at he
    cases loc
    · rw [bvlSem.evaluate_def.2.2.2.2.1,he]
    · rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,he]

/- HOL4: !env1 env2 s.
    0 < LENGTH env1
    ⇒
    evaluate (GENLIST Var (LENGTH env1), env1++env2, s) = (Rval env1, s) -/
theorem evaluate_simple_genlist_vars {κ φ : Type} :
    ∀ env1 env2 (s : bvlSem.state κ φ),
      0 < LENGTH env1 →
      bvlSem.evaluate (GENLIST bvl.Var (LENGTH env1), env1 ++ env2, s) = (.Rval env1, s) := by
  intro env1 env2 s _
  simpa [TAKE,DROP,LENGTH] using bvlProps.evaluate_genlist_vars 0 (env1 ++ env2) env1.length s (by simp)

/- HOL4: !loc_opt func args c f1 t1.
    LENGTH args ≠ 0 ∧
    dest_closure max_app loc_opt func args = SOME (Partial_app c)
    ⇒
    loc_opt = NONE ∧
    SOME c = add_args func args ∧
    ?n. num_remaining_args func = SOME n ∧ LENGTH args < n ∧ LENGTH args ≤ max_app -/
theorem dest_closure_part_app {α β : Type} (max_app : Nat) :
    ∀ loc_opt func args c (f1 : α) (t1 : β),
      LENGTH args ≠ 0 ∧
      closSem.dest_closure max_app loc_opt func args = some (closSem.Partial_app c) →
      loc_opt = none ∧
      some c = add_args func args ∧
      ∃ n, num_remaining_args func = some n ∧ LENGTH args < n ∧ LENGTH args ≤ max_app := by
  intro loc func args c f t
  cases func <;> cases loc <;>
    simp [closSem.dest_closure,closSem.check_loc,num_remaining_args,add_args,LENGTH] <;>
    grind

/- HOL4: !loc_opt func args c f1 t1 exp args1 args2.
    dest_closure max_app loc_opt func args = SOME (Full_app exp args1 args2)
    ⇒
    ?rem_args loc num_args old_args cl_env.
      get_loc func = loc ∧
      num_remaining_args func = SOME rem_args ∧
      get_num_args func = SOME num_args ∧
      get_old_args func = SOME old_args ∧
      get_cl_env func = SOME cl_env ∧
      rem_args ≤ LENGTH args ∧
      rem_args ≤ num_args ∧
      num_args ≤ LENGTH old_args + LENGTH args ∧
      LENGTH args2 = LENGTH args - rem_args ∧
      check_loc max_app loc_opt loc num_args (LENGTH args) (num_args - rem_args) -/
theorem dest_closure_full_app {α β γ : Type} (max_app : Nat) :
    ∀ loc_opt func args (c : α) (f1 : β) (t1 : γ) exp args1 args2,
      closSem.dest_closure max_app loc_opt func args = some (closSem.Full_app exp args1 args2) →
      ∃ rem_args loc num_args old_args cl_env,
        get_loc func = loc ∧
        num_remaining_args func = some rem_args ∧
        get_num_args func = some num_args ∧
        get_old_args func = some old_args ∧
        get_cl_env func = some cl_env ∧
        rem_args ≤ LENGTH args ∧
        rem_args ≤ num_args ∧
        num_args ≤ LENGTH old_args + LENGTH args ∧
        LENGTH args2 = LENGTH args - rem_args ∧
        closSem.check_loc max_app loc_opt loc num_args (LENGTH args) (num_args - rem_args) := by
  intro l f a _ _ _ e a1 a2 h
  cases f <;> simp [closSem.dest_closure,LENGTH,REVERSE,DROP,TAKE,
    _root_.Aux.OPTION_MAP_eq] at h
  all_goals
    simp only [get_loc,get_num_args,get_old_args,get_cl_env,num_remaining_args,LENGTH]
    refine ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,?_⟩
    cases l <;> simp [closSem.check_loc,Nat.add_comm] at * <;> grind

/- HOL4: !f refs code v1 v2 n.
    v_rel max_app f refs code v1 v2 ∧
    num_remaining_args v1 = SOME n
    ⇒
    ?tag ptr rest exp.
      v2 = Block tag (CodePtr ptr::Number (&n-1)::rest) ∧
      n ≠ 0 ∧
      (?md. lookup ptr code = SOME (n+1, exp, md)) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem clLookup {α : Type} {m : Nat} {f : set Nat} {r : Refs} {c : Code α}
    {a : Env} {x y} (h : cl_rel m f r c a x y) :
    ∃ p n ys e, y = bvlSem.Block closure_tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat (n-1)) :: ys) ∧
      num_remaining_args x = some n ∧ n ≠ 0 ∧ ∃ md, sptree.lookup p c = some (n+1,e,md) := by
  cases h with
  | closure p e ys _ hn _ _ _ _ hl => exact ⟨_,_,_,_,rfl,rfl,hn,hl⟩
  | single p e ys _ hn _ _ _ _ hl => exact ⟨_,_,_,_,rfl,rfl,hn,hl⟩
  | group ps l r k env ys xs bs ex ep eb _ _ _ hk _ _ hi =>
    subst xs bs
    simp only [List.length_map] at hk
    have hn := (_root_.Aux.EVERY_iff ..).mp hi ps[k] (List.getElem_mem _)
    obtain ⟨a,b,d,_,hl,_⟩ := hn.2.2
    refine ⟨ps[k].2,ps[k].1.1,[bvlSem.RefPtr True r],_,?_,?_,hn.2.1,hl⟩
    · rw [el _ _ (by simpa),List.getElem_map]; rfl
    · rw [num_remaining_args,el _ _ (by simpa),List.getElem_map]; rfl
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem v_rel_num_rem_args {α : Type} (max_app : Nat) :
    ∀ f refs (code : Code α) v1 v2 n,
      v_rel max_app f refs code v1 v2 ∧
      num_remaining_args v1 = some n →
      ∃ tag ptr rest exp,
        v2 = bvlSem.Block tag (bvlSem.CodePtr ptr :: bvlSem.Number (Int.ofNat n - 1) :: rest) ∧
        n ≠ 0 ∧
        (∃ md, sptree.lookup ptr code = some (n + 1, exp, md)) := by
  rintro f refs code v1 v2 n ⟨hv,hn⟩
  cases hv with
  | closure _ hc =>
    obtain ⟨p,k,ys,e,he,hk,h0,hl⟩ := clLookup hc
    rw [hn] at hk
    cases hk
    rw [show Int.ofNat (n-1) = Int.ofNat n - 1 from Int.ofNat_sub (by omega)] at he
    exact ⟨_,_,_,_,he,h0,hl⟩
  | @part env vs x y z k args ys _ _ _ lt hl ha hg hc =>
    have he : num_remaining_args v1 = some (k - args.length) := by
      cases hc <;> simp only [get_num_args,add_args,Option.some.injEq,List.append_nil] at ha hg <;>
        subst v1 k <;> rfl
    rw [hn] at he
    cases he
    refine ⟨partial_app_tag,_,y::ys,_,?_,by omega,hl⟩
    rw [show Int.ofNat (k-args.length) - 1 = Int.ofNat (k-args.length-1) from
        (Int.ofNat_sub (by omega : 1 ≤ k-args.length)).symm,
      show k - args.length - 1 = k - 1 - args.length by omega]
  | _ => simp [num_remaining_args] at hn

/- HOL4: cl_rel max_app f1 refs code (env,ys) func (Block tag (p::Number (&(total_args) - 1)::fvs))
   ⇒
   get_num_args func = SOME total_args -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem clShape {α : Type} {m : Nat} {f : set Nat} {r : Refs} {c : Code α}
    {a : Env} {x y} (h : cl_rel m f r c a x y) :
    get_old_args x = some [] ∧
    ∃ p n ys, y = bvlSem.Block closure_tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat (n-1)) :: ys) ∧
      get_num_args x = some n ∧ n ≠ 0 ∧ num_stubs m ≤ p ∧ get_loc x = some (p - num_stubs m) := by
  cases h with
  | closure p e ys _ hn => exact ⟨rfl,_,_,_,rfl,rfl,hn,by omega,by simp [get_loc]⟩
  | single p e ys _ hn => exact ⟨rfl,_,_,_,rfl,by rfl,hn,by omega,by simp [get_loc]⟩
  | group ps l r k env ys xs bs ex ep eb _ _ _ hk _ _ hi =>
    subst xs bs
    simp only [List.length_map] at hk
    have he := congrArg (fun t => EL k t) ep
    simp only [gen,el _ _ (show k < (ps.map Prod.snd).length by simpa),
      el _ _ (show k < ((List.range ps.length).map (fun n => l + num_stubs m + 2*n)).length by simpa),
      List.getElem_map,List.getElem_range] at he
    have hn := (_root_.Aux.EVERY_iff ..).mp hi ps[k] (List.getElem_mem _)
    refine ⟨rfl,l+num_stubs m+2*k,ps[k].1.1,[bvlSem.RefPtr True r],?_,?_,hn.2.1,by omega,?_⟩
    · rw [el _ _ (by simpa),List.getElem_map]
      simp [he]
    · rw [get_num_args,el _ _ (by simpa),List.getElem_map]
    · simp [get_loc]; omega

theorem locAppend (a b : List exp) : code_locs (a ++ b) = code_locs a ++ code_locs b := by
  induction a with
  | nil => simp [code_locs]
  | cons x a ih =>
    rw [List.cons_append]
    have cons (l : List exp) : code_locs (x::l) = code_locs [x] ++ code_locs l := by
      cases l <;> simp [code_locs]
    rw [cons,cons a,ih,List.append_assoc]

theorem choiceSpec {α : Type} {P : α → Prop} {x} (h : option_some P = some x) : P x := by
  unfold option_some at h
  split at h
  · rename_i he
    cases h
    exact Classical.epsilon_spec he
  · contradiction

theorem extractCases (xs : List exp) (n : Nat) (ys : List exp) (h : extract_name xs = (n,ys)) :
    xs = ys ∨ ∃ t, xs = Op t (IntOp (Const (Int.ofNat n))) [] :: ys ∧ ys ≠ [] := by
  cases xs with
  | nil => cases h; exact .inl rfl
  | cons x xs =>
    rw [extract_name] at h
    split at h
    · cases h; exact .inl rfl
    · rename_i k he
      obtain ⟨t,rfl⟩ := choiceSpec he
      split at h
      · cases h; simp_all
      · cases h; exact .inr ⟨t,rfl,by assumption⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem cl_rel_get_num_args {α : Type} (max_app tag total_args : Nat) (f1 : set Nat) (refs : Refs)
    (code : Code α) (env : List C) (ys fvs : List B) (func : C) (p : B) :
    cl_rel max_app f1 refs code (env, ys) func (bvlSem.Block tag (p :: bvlSem.Number (Int.ofNat (total_args) - 1) :: fvs)) →
      get_num_args func = some total_args := by
  intro h
  obtain ⟨_,q,n,ys',e,g,hnz,_⟩ := clShape h
  simp only [bvlSem.v.Block.injEq,List.cons.injEq,bvlSem.v.Number.injEq] at e
  rw [g]
  have hn := e.2.2.1
  change (total_args : Int) - 1 = ↑(n-1 : Nat) at hn
  congr 1
  omega

/- HOL4: LENGTH args' ≠ 0 ⇒ x − 1 − (LENGTH args' − 1) = x − LENGTH args' -/
theorem arith_helper_lem {α : Type} (args' : List α) (x : Nat) :
    LENGTH args' ≠ 0 → x - 1 - (LENGTH args' - 1) = x - LENGTH args' := by
  omega

/- HOL4: LENGTH args' < total_args + 1 − LENGTH prev_args ∧
   LENGTH args' ≠ 0 ∧
   total_args − LENGTH prev_args + 1 = num_args − LENGTH prev_args
   ⇒
   total_args − (LENGTH args' + LENGTH prev_args − 1) = total_args + 1 − (LENGTH args' + LENGTH prev_args) ∧
   LENGTH args' + LENGTH prev_args < total_args + 1 ∧
   num_args = total_args+1 -/
theorem arith_helper_lem3 {α β : Type} (args' : List α) (prev_args : List β)
    (total_args num_args : Nat) :
    LENGTH args' < total_args + 1 - LENGTH prev_args ∧
      LENGTH args' ≠ 0 ∧
      total_args - LENGTH prev_args + 1 = num_args - LENGTH prev_args →
      total_args - (LENGTH args' + LENGTH prev_args - 1) = total_args + 1 - (LENGTH args' + LENGTH prev_args) ∧
      LENGTH args' + LENGTH prev_args < total_args + 1 ∧
      num_args = total_args + 1 := by
  omega

/- HOL4: !s env tag p n args exp xs.
    lookup p s.code = SOME (n+2, exp, md) ∧
    (?md1. lookup (generic_app_fn_location (LENGTH args - 1)) s.code =
      SOME (LENGTH args + 1, generate_generic_app max_app (LENGTH args - 1),md1)) ∧
    LENGTH args - 1 ≥ n ∧
    LENGTH args ≤ max_app ∧ max_app ≤ max_app_limit ∧
    LENGTH args ≠ 0
    ⇒
    evaluate ([mk_cl_call (Var (LENGTH args)) (GENLIST Var (LENGTH args))],args ++ [Block tag (CodePtr p::Number (&n)::xs)] ++ env,s) =
     if n = LENGTH args - 1 then
       if s.clock < LENGTH args
       then (Rerr(Rabort Rtimeout_error),s with clock := 0)
       else evaluate ([exp],
                   args ++ [Block tag (CodePtr p::Number (&(LENGTH args − 1))::xs)],
                   dec_clock (LENGTH args) s)
     else
         if s.clock < n + 2
         then (Rerr(Rabort Rtimeout_error),s with clock := 0)
         else
         case evaluate ([exp],
                     DROP (LENGTH args − (n + 1)) args ++ [Block tag (CodePtr p::Number (&n)::xs)],
                     dec_clock (n + 2) s)
           of
            | (Rval [v],st') =>
                (case evaluate ([mk_cl_call (Var 0) (GENLIST (λn. Var (n + 1)) (LENGTH args − (n + 1)))],
                              v::(args ++ [Block tag (CodePtr p::Number (&n)::xs)]),
                              st') of
                    | (Rval v,s2) => (Rval [HD v],s2)
                    | x => x)
            | x => x -/
theorem evaluate_mk_cl_call_spec {κ φ : Type} (max_app : Nat) (md : metadata) :
    ∀ (s : bvlSem.state κ φ) env tag p n args exp xs,
      sptree.lookup p s.code = some (n + 2, exp, md) ∧
      (∃ md1, sptree.lookup (generic_app_fn_location (LENGTH args - 1)) s.code =
        some (LENGTH args + 1, generate_generic_app max_app (LENGTH args - 1), md1)) ∧
      LENGTH args - 1 ≥ n ∧
      LENGTH args ≤ max_app ∧ max_app ≤ max_app_limit ∧
      LENGTH args ≠ 0 →
      bvlSem.evaluate ([mk_cl_call (bvl.Var (LENGTH args)) (GENLIST bvl.Var (LENGTH args))], args ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)] ++ env, s) =
       if n = LENGTH args - 1 then
         if s.clock < LENGTH args
         then (.Rerr (.Rabort .Rtimeout_error), { s with clock := 0 })
         else bvlSem.evaluate ([exp],
                     args ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat (LENGTH args - 1)) :: xs)],
                     bvlSem.dec_clock (LENGTH args) s)
       else
           if s.clock < n + 2
           then (.Rerr (.Rabort .Rtimeout_error), { s with clock := 0 })
           else
           match bvlSem.evaluate ([exp],
                       DROP (LENGTH args - (n + 1)) args ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)],
                       bvlSem.dec_clock (n + 2) s)
             with
              | (.Rval [v], st') =>
                  (match bvlSem.evaluate ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n + 1)) (LENGTH args - (n + 1)))],
                                v :: (args ++ [bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)]),
                                st') with
                      | (.Rval v, s2) => (.Rval [HD v], s2)
                      | x => x)
              | x => x := by
  rintro s env tag p n args e xs ⟨h1,h2,h3,h4,h5,h6⟩
  let cl := bvlSem.Block tag (bvlSem.CodePtr p :: bvlSem.Number (Int.ofNat n) :: xs)
  have hl : LENGTH (GENLIST bvl.Var (LENGTH args)) = LENGTH args := by simp [gen,LENGTH]
  have ha := evaluate_simple_genlist_vars args (cl::env) s (by omega)
  have hc := evalTailVar args cl env s
  have h := evaluate_mk_cl_call max_app md _ _ s tag p n _ _ e () xs
    ⟨hc,ha,h1,h2,h3,h4,h5,by rw [hl]; exact h6⟩
  rw [hl] at h
  simpa only [List.append_assoc,List.singleton_append,LENGTH,cl] using h

/- HOL4: cl_rel max_app f1 refs code (env,fvs) func (Block tag (CodePtr p::n::ys))
   ⇒
   num_stubs max_app ≤ p ∧
   get_loc func = SOME (p-(num_stubs max_app)) -/
theorem cl_rel_get_loc {α : Type} (max_app tag p : Nat) (f1 : set Nat) (refs : Refs) (code : Code α)
    (env : List C) (fvs ys : List B) (func : C) (n : B) :
    cl_rel max_app f1 refs code (env, fvs) func (bvlSem.Block tag (bvlSem.CodePtr p :: n :: ys)) →
      num_stubs max_app ≤ p ∧
      get_loc func = some (p - (num_stubs max_app)) := by
  intro h
  obtain ⟨_,q,k,ys',e,_,_,hp,hl⟩ := clShape h
  simp at e
  obtain ⟨_,rfl,_⟩ := e
  exact ⟨hp,hl⟩

/- HOL4: dest_closure max_app l f a = SOME x ⇒ dest_closure' l f a = SOME x -/
theorem dest_cl_imp_dest_cl' (max_app : Nat) (l : Option Nat) (f : C) (a : List C)
    (x : closSem.app_kind) :
    closSem.dest_closure max_app l f a = some x → dest_closure' l f a = some x := by
  cases f <;> cases l <;>
    simp [closSem.dest_closure,closSem.check_loc,dest_closure',check_loc',LENGTH,
      _root_.Aux.OPTION_MAP_eq, REVERSE, TAKE, DROP] <;> grind

/- HOL4: num_args ≤ LENGTH args'
   ⇒
   evaluate (GENLIST Var num_args, DROP (LENGTH args' - num_args) args' ++ stuff, t1) =
   (Rval (DROP (LENGTH args' - num_args) args'), t1) -/
theorem cl_rel_run_lemma1 {κ φ : Type} (num_args : Nat) (args' stuff : List B)
    (t1 : bvlSem.state κ φ) :
    num_args ≤ LENGTH args' →
      bvlSem.evaluate (GENLIST bvl.Var num_args, DROP (LENGTH args' - num_args) args' ++ stuff, t1) =
      (.Rval (DROP (LENGTH args' - num_args) args'), t1) := by
  intro h
  have e : LENGTH (DROP (LENGTH args' - num_args) args') = num_args := by
    simp [LENGTH,DROP]; unfold LENGTH at h; omega
  generalize he : DROP _ args' = l at *
  subst num_args
  simpa [LENGTH,TAKE,DROP] using bvlProps.evaluate_genlist_vars 0 (l ++ stuff) l.length t1 (by simp)

/- HOL4: LIST_REL R args args' ⇒
   LIST_REL R (DROP (LENGTH args' − n) args) (DROP (LENGTH args' − n) args') -/
theorem cl_rel_run_lemma3 {α β : Type} (R : α → β → Prop) (args : List α) (args' : List β) (n : Nat) :
    LIST_REL R args args' →
      LIST_REL R (DROP (LENGTH args' - n) args) (DROP (LENGTH args' - n) args') := by
  generalize LENGTH args' - n = k
  induction k generalizing args args' with
  | zero => simp [DROP]
  | succ k ih =>
    intro h
    cases args <;> cases args' <;> simp [DROP, LIST_REL] at *
    exact ih _ _ h.2

/- HOL4: !skip st r xs args p n env ys.
    FLOOKUP st.refs r = SOME (ValueArray (ys++xs)) ∧
    skip = LENGTH ys
    ⇒
    bvlSem$evaluate (GENLIST (λi. mk_elem_at (Var 0) (i+skip)) (LENGTH xs),
           RefPtr T r:: (args ++ Block closure_tag [CodePtr p; Number (&n); RefPtr T r]::env),
           st)
    =
    (Rval xs, st) -/
theorem genlist_el {κ φ : Type} :
    ∀ skip (st : bvlSem.state κ φ) r xs args p n env ys,
      FLOOKUP st.refs r = some (bvlSem.ValueArray (ys ++ xs)) ∧
      skip = LENGTH ys →
      bvlSem.evaluate (GENLIST (fun i => bvl.mk_elem_at (bvl.Var 0) (i + skip)) (LENGTH xs),
             bvlSem.RefPtr True r :: (args ++ bvlSem.Block closure_tag [bvlSem.CodePtr p, bvlSem.Number (Int.ofNat n), bvlSem.RefPtr True r] :: env),
             st)
      =
      (.Rval xs, st) := by
  rintro skip st r xs args p n env ys ⟨h,rfl⟩
  apply (evalGen _ _ xs _ ?_).1
  intro i hi
  have lt : i + ys.length < (ys ++ xs).length := by simp; omega
  have eq : EL (i+ys.length) (ys++xs) = xs[i] := by
    rw [el _ _ lt,List.getElem_append_right (by omega)]
    simp
  unfold bvl.mk_elem_at
  rw [bvlSem.evaluate,bvlSem.evaluate,if_pos (by simp [LENGTH])]
  simp only [LENGTH,EL,HD,bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
  simp only [bvlSem.do_app,h,lt,if_true,eq]

/- HOL4: !st r xs args c p n env.
    FLOOKUP st.refs r = SOME (ValueArray xs)
    ⇒
    evaluate ([SND (code_for_recc_case (LENGTH xs) (LENGTH args) c)],
              args ++ Block closure_tag [CodePtr p;Number &n;RefPtr T r]::env,
              st) =
    evaluate ([c],
              args ++ xs ++ [RefPtr T r] ++ args ++ Block closure_tag [CodePtr p; Number (&n); RefPtr T r]::env,
              st) -/
theorem evaluate_code_for_recc_case {κ φ : Type} :
    ∀ (st : bvlSem.state κ φ) r xs args c p n env,
      FLOOKUP st.refs r = some (bvlSem.ValueArray xs) →
      bvlSem.evaluate ([Prod.snd (code_for_recc_case (LENGTH xs) (LENGTH args) c)],
                args ++ bvlSem.Block closure_tag [bvlSem.CodePtr p, bvlSem.Number (Int.ofNat n), bvlSem.RefPtr True r] :: env,
                st) =
      bvlSem.evaluate ([c],
                args ++ xs ++ [bvlSem.RefPtr True r] ++ args ++ bvlSem.Block closure_tag [bvlSem.CodePtr p, bvlSem.Number (Int.ofNat n), bvlSem.RefPtr True r] :: env,
                st) := by
  intro st r xs args c p n env h
  let b := bvlSem.Block closure_tag [bvlSem.CodePtr p,bvlSem.Number (Int.ofNat n),bvlSem.RefPtr True r]
  let l := args ++ b :: env
  have he : bvlSem.evaluate ([bvl.mk_elem_at (bvl.Var args.length) 2],l,st) =
      (.Rval [bvlSem.RefPtr True r],st) := by
    simpa [l,b] using evalGet [bvlSem.CodePtr p,bvlSem.Number (Int.ofNat n)] args closure_tag env
      [bvlSem.RefPtr True r] st 0 (by simp)
  have hv : bvlSem.evaluate (GENLIST (fun i => bvl.Var (i+1)) args.length,bvlSem.RefPtr True r :: l,st) =
      (.Rval args,st) := by
    rw [bvlProps.evaluate_genlist_vars _ _ _ _ (by simp [l])]
    simp [l,DROP,TAKE]
  have hg := genlist_el 0 st r xs args p n env [] ⟨h,rfl⟩
  simp only [Nat.add_zero] at hg
  simp only [code_for_recc_case,LENGTH]
  rw [bvlSem.evaluate,he]
  simp only [bvlSem.fix_clock,Nat.min_self,List.cons_append,List.nil_append]
  rw [bvlSem.evaluate,bvlProps.evaluate_APPEND,hv]
  simp only [LENGTH] at hg
  simp only
  rw [hg]
  simp only [bvlSem.fix_clock,Nat.min_self,List.append_assoc,List.cons_append,List.nil_append]

/- HOL4: !loc f1 refs code args args' env env' ptr body new_env func func' rest n fvs.
    func' = Block closure_tag (CodePtr ptr::Number (&n)::env') ∧
    dest_closure' loc func args = SOME (Full_app body new_env rest) ∧
    v_rel max_app f1 refs code func func' ∧
    cl_rel max_app (FRANGE f1) refs code (env,fvs) func func' ∧
    LIST_REL (v_rel max_app f1 refs code) env fvs ∧
    LIST_REL (v_rel max_app f1 refs code) args args'
    ⇒
    ∃body' aux1 aux2 new_env' exp'.
      (?md. lookup ptr code = SOME (n + 2,exp',md)) ∧
      compile_exps max_app [body] aux1 = ([body'],aux2) ∧ code_installed aux2 code ∧
      env_rel max_app f1 refs code new_env new_env' ∧
      !t1. evaluate ([exp'], DROP (LENGTH args' - (n + 1)) args'++[func'], t1 with <| refs := refs; code := code |>) =
           evaluate ([body'], new_env', t1 with <| refs := refs; code := code |>) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem indexedRel {α β : Type} {R : α → β → Prop} {xs ys}
    (len : List.length xs = List.length ys)
    (h : ∀ i (hi : i < xs.length) (hj : i < ys.length), R xs[i] ys[i]) :
    LIST_REL R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact ⟨h 0 (by simp) (by simp),ih (by simpa using len)
        (fun i hi hj => h (i+1) (by simpa) (by simpa))⟩

theorem runFree {κ φ : Type} (s : bvlSem.state κ φ) (args ys : List B) (p n : Nat)
    (body : bvl.exp) (extra : List B) (k : Nat)
    (he : extra = [] ∧ k = args.length ∨
      extra = [bvlSem.Block closure_tag (.CodePtr p::.Number (Int.ofNat n)::ys)] ∧ k = args.length+1) :
    let l := args ++ [bvlSem.Block closure_tag (.CodePtr p::.Number (Int.ofNat n)::ys)]
    bvlSem.evaluate ([bvl.Let (GENLIST bvl.Var k ++ free_let (bvl.Var args.length) ys.length) body],l,s) =
      bvlSem.evaluate ([body],args ++ extra ++ ys ++ l,s) := by
  intro l
  have ha : bvlSem.evaluate (GENLIST bvl.Var k,l,s) = (.Rval (args ++ extra),s) := by
    have hv := bvlProps.evaluate_genlist_vars 0 l k s (by rcases he with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [l,LENGTH])
    simp only [Nat.add_zero] at hv
    rw [hv]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [l,DROP,TAKE]
    exact List.take_of_length_le (by simp)
  have hb : bvlSem.evaluate (free_let (bvl.Var args.length) ys.length,l,s) = (.Rval ys,s) :=
    (evalGen l s ys _ (fun i hi =>
      evalGet [.CodePtr p,.Number (Int.ofNat n)] args closure_tag [] ys s i hi)).1
  rw [bvlSem.evaluate_def.2.2.2.2.1,evalAppend ha hb]

theorem runArgs {α : Type} {R : C → α → Prop} {xs ys} (h : LIST_REL R xs ys)
    (n : Nat) (hn : n ≤ xs.length) :
    LIST_REL R (xs.reverse.take n).reverse (DROP (LENGTH ys - n) ys) ∧
      (DROP (LENGTH ys - n) ys).length = n := by
  have hl := listLen h
  constructor
  · simpa only [List.take_reverse,List.reverse_reverse,hl,DROP,LENGTH] using cl_rel_run_lemma3 R xs ys n h
  · simp [DROP,LENGTH]; omega
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem cl_rel_run {κ φ : Type} (max_app : Nat) :
    ∀ loc f1 refs code args args' env env' ptr body new_env func func' rest n fvs,
      func' = bvlSem.Block closure_tag (bvlSem.CodePtr ptr :: bvlSem.Number (Int.ofNat n) :: env') ∧
      dest_closure' loc func args = some (closSem.Full_app body new_env rest) ∧
      v_rel max_app f1 refs code func func' ∧
      cl_rel max_app (FRANGE f1) refs code (env, fvs) func func' ∧
      LIST_REL (v_rel max_app f1 refs code) env fvs ∧
      LIST_REL (v_rel max_app f1 refs code) args args' →
      ∃ body' aux1 aux2 new_env' exp',
        (∃ md, sptree.lookup ptr code = some (n + 2, exp', md)) ∧
        compile_exps max_app [body] aux1 = ([body'], aux2) ∧ code_installed aux2 code ∧
        env_rel max_app f1 refs code new_env new_env' ∧
        ∀ (t1 : bvlSem.state κ φ), bvlSem.evaluate ([exp'], DROP (LENGTH args' - (n + 1)) args' ++ [func'], { t1 with refs := refs, code := code }) =
             bvlSem.evaluate ([body'], new_env', { t1 with refs := refs, code := code }) := by
  rintro loc f r code args args' env tail ptr body new func func' rest n ys ⟨he,hd,hv,hc,hys,ha⟩
  have len := listLen hys
  cases hc with
  | @closure k x a c b p _ _ _ hn _ _ hcomp hi hl =>
    cases he
    simp only [dest_closure',EL,HD,List.length_nil,Nat.add_zero,Nat.sub_zero,
      List.append_nil] at hd
    split at hd <;> try contradiction
    split at hd
    case isFalse => cases hd
    rename_i hk
    cases hd
    have eq : k-1+1 = k := by omega
    rw [show k-1+2 = k+1 by omega,eq]
    obtain ⟨harg,hsize⟩ := runArgs ha k (by omega)
    let d := DROP (LENGTH args' - k) args'
    let y := bvlSem.Block closure_tag (.CodePtr (p+num_stubs max_app)::.Number (Int.ofNat (k-1))::tail)
    refine ⟨c,a,b,d ++ [] ++ tail ++ (d ++ [y]),_,hl,hcomp,hi,?_,?_⟩
    · simp only [List.append_assoc,List.singleton_append,List.nil_append]
      apply env_rel_APPEND _ _ _ _ _ _ _ _ ⟨harg,?_⟩
      exact list_rel_IMP_env_rel _ _ _ _ _ _ _ hys
    · intro t
      have hrun := runFree {t with refs := r, code := code} d tail (p+num_stubs max_app) (k-1) c [] k
        (.inl ⟨rfl,by simp only [d,hsize]⟩)
      rw [len]
      simpa only [d,hsize] using hrun
  | @single k x a c b p _ _ _ hn _ _ hcomp hi hl =>
    cases he
    simp only [dest_closure',EL,HD,List.length_nil,Nat.add_zero,Nat.sub_zero,
      List.append_nil,GENLIST,snoc,List.length_singleton,List.nil_append,List.singleton_append] at hd
    split at hd <;> try contradiction
    split at hd
    case isFalse => cases hd
    rename_i hk
    cases hd
    have eq : k-1+1 = k := by omega
    rw [show k-1+2 = k+1 by omega,eq]
    obtain ⟨harg,hsize⟩ := runArgs ha k (by omega)
    let d := DROP (LENGTH args' - k) args'
    let y := bvlSem.Block closure_tag (.CodePtr (p+num_stubs max_app)::.Number (Int.ofNat (k-1))::tail)
    refine ⟨c,a,b,d ++ [y] ++ tail ++ (d ++ [y]),_,hl,hcomp,hi,?_,?_⟩
    · simp only [List.append_assoc,List.singleton_append,List.nil_append]
      apply env_rel_APPEND _ _ _ _ _ _ _ _ ⟨harg,?_⟩
      exact ⟨hv,list_rel_IMP_env_rel _ _ _ _ _ _ _ hys⟩
    · intro t
      have hrun := runFree {t with refs := r, code := code} d tail (p+num_stubs max_app) (k-1) c [y] (k+1)
        (.inr ⟨rfl,by simp only [d,hsize]⟩)
      rw [len]
      simpa only [d,hsize] using hrun
  | group ps l q i _ _ xs bs ex ep eb hq hr hlen hk hf hg hi =>
    have lb : bs.length = xs.length := by simp [eb,ex]
    have ip : i < ps.length := by simpa [ex] using hk
    generalize hpx : ps[i] = z
    obtain ⟨⟨k,x⟩,p⟩ := z
    obtain ⟨_,hn,a,c,b,hcomp,hl,hinst⟩ := (_root_.Aux.EVERY_iff ..).mp hi ((k,x),p)
      (by rw [← hpx]; exact List.getElem_mem _)
    have hx : EL i xs = (k,x) := by
      rw [ex,el _ _ (by simpa),List.getElem_map,hpx]
    have hy : EL i bs = bvlSem.Block closure_tag [.CodePtr p,.Number (Int.ofNat (k-1)),.RefPtr True q] := by
      rw [eb,el _ _ (by simpa),List.getElem_map,hpx]
    rw [hy] at he
    cases he
    simp only [dest_closure',hx,List.length_nil,Nat.add_zero,Nat.sub_zero,List.append_nil] at hd
    split at hd <;> try contradiction
    split at hd
    case isFalse => cases hd
    rename_i hge
    cases hd
    have eq : k-1+1 = k := by omega
    rw [show k-1+2 = k+1 by omega,eq]
    obtain ⟨harg,hsize⟩ := runArgs ha k (by omega)
    let d := DROP (LENGTH args' - k) args'
    let y := bvlSem.Block closure_tag [.CodePtr ptr,.Number (Int.ofNat (k-1)),.RefPtr True q]
    have hrec : LIST_REL (v_rel max_app f r code)
        (GENLIST (closSem.Recclosure (some l) [] env xs) xs.length) bs := by
      apply indexedRel (by simp [gen,lb])
      intro j hj hj'
      have hcl := cl_rel.group (fs := FRANGE f) ps l q j env ys xs bs ex ep eb hq hr hlen
        (by omega) hf hg hi
      rw [el _ _ hj'] at hcl
      obtain ⟨_,_,_,_,heq,_⟩ := clShape hcl
      simp only [gen,List.getElem_map,List.getElem_range,heq]
      rw [heq] at hcl
      exact .closure (vsIff.mpr hys) hcl
    refine ⟨c,a,b,d ++ (bs ++ ys) ++ [bvlSem.RefPtr True q] ++ d ++ [y],_,hl,hcomp,hinst,?_,?_⟩
    · simp only [List.append_assoc]
      exact env_rel_APPEND _ _ _ _ _ _ _ _ ⟨harg,env_rel_APPEND _ _ _ _ _ _ _ _
        ⟨hrec,list_rel_IMP_env_rel _ _ _ _ _ _ _ hys⟩⟩
    · intro t
      have heval := evaluate_code_for_recc_case {t with refs := r, code := code} q (bs++ys) d c ptr (k-1) [] hr
      have elen : LENGTH (bs++ys) = env.length + ps.length := by simp [LENGTH,eb,len,Nat.add_comm]
      simpa only [hy,elen,show LENGTH d = k from hsize] using heval

/- HOL4: !f refs code cl cl' fvs fvs'.
    cl_rel max_app f refs code (fvs,fvs') cl cl'
    ⇒
    get_old_args cl = SOME [] ∧
    ?l num_args fvs.
      cl' = Block closure_tag (CodePtr l::Number (&num_args)::fvs) -/
theorem cl_rel_dest {α : Type} (max_app : Nat) :
    ∀ f refs (code : Code α) cl cl' fvs fvs',
      cl_rel max_app f refs code (fvs, fvs') cl cl' →
      get_old_args cl = some [] ∧
      ∃ l num_args fvs,
        cl' = bvlSem.Block closure_tag (bvlSem.CodePtr l :: bvlSem.Number (Int.ofNat num_args) :: fvs) := by
  intro f r c x y e vs h
  obtain ⟨ho,p,n,ys,he,_⟩ := clShape h
  exact ⟨ho,p,n-1,ys,he⟩

/- HOL4: dest_closure max_app loc func args = SOME (Full_app body newenv rest) ∧
   LENGTH arg_env ≠ 0 ∧
   add_args cl arg_env = SOME func ∧
   get_num_args cl = SOME num_args ∧
   LENGTH arg_env < num_args
   ⇒
   dest_closure' loc cl (args++arg_env) = SOME (Full_app body newenv rest) -/
theorem dest_closure_full_of_part (max_app num_args : Nat) (loc : Option Nat) (func cl : C)
    (args newenv rest arg_env : List C) (body : exp) :
    closSem.dest_closure max_app loc func args = some (closSem.Full_app body newenv rest) ∧
      LENGTH arg_env ≠ 0 ∧
      add_args cl arg_env = some func ∧
      get_num_args cl = some num_args ∧
      LENGTH arg_env < num_args →
      dest_closure' loc cl (args ++ arg_env) = some (closSem.Full_app body newenv rest) := by
  rintro ⟨hd,hne,ha,hk,lt⟩
  have hh := dest_cl_imp_dest_cl' _ _ _ _ _ hd
  clear hd
  have takeEq (k : Nat) (h : arg_env.length ≤ k) :
      ((args ++ arg_env).reverse.take k).reverse =
        (args.reverse.take (k-arg_env.length)).reverse ++ arg_env := by
    rw [List.reverse_append,List.take_append]
    simp [List.take_of_length_le, h]
  have dropEq (k : Nat) (h : arg_env.length ≤ k) :
      (args ++ arg_env).reverse.drop k = args.reverse.drop (k-arg_env.length) := by
    rw [List.reverse_append,List.drop_append]
    simp [List.drop_eq_nil_of_le h,h]
  unfold LENGTH at *
  cases cl <;> simp only [add_args,Option.some.injEq,reduceCtorEq] at ha
  all_goals
    subst func
    simp only [dest_closure',List.length_append,check_loc'] at hh ⊢
    split at hh <;> try contradiction
    split at hh <;> try contradiction
    all_goals simp only [Option.some.injEq,reduceCtorEq,List.append_assoc] at hh
    all_goals
      simp (disch := omega) only [takeEq,dropEq,List.append_assoc,Nat.sub_sub]
      grind

/- HOL4: !R args args' l0 c l func rem_args.
    dest_closure max_app NONE func args = SOME (Full_app c l l0) ∧
    num_remaining_args func = SOME rem_args ∧
    LIST_REL R args args'
    ⇒
    LIST_REL R l0 (TAKE (LENGTH args' − rem_args) args') -/
theorem list_rel_app {α : Type} (max_app : Nat) :
    ∀ (R : C → α → Prop) args args' l0 c l func rem_args,
      closSem.dest_closure max_app none func args = some (closSem.Full_app c l l0) ∧
      num_remaining_args func = some rem_args ∧
      LIST_REL R args args' →
      LIST_REL R l0 (TAKE (LENGTH args' - rem_args) args') := by
  rintro R a b l c env f n ⟨h,hn,hr⟩
  have hl := listLen hr
  have he : l = a.take (b.length-n) := by
    cases f <;> simp [closSem.dest_closure,num_remaining_args,REVERSE,DROP,LENGTH,TAKE,
      List.drop_reverse] at h hn <;> grind
  rw [he]
  generalize b.length - n = k
  unfold TAKE
  clear h he hl hn
  induction k generalizing a b with
  | zero => simp [LIST_REL]
  | succ k ih =>
    cases a <;> cases b <;> simp [LIST_REL] at *
    exact ⟨hr.1,ih _ _ hr.2⟩

/- HOL4: ∀n args stuff stuff' v (t:('c,'ffi) bvlSem$state).
    n ≤ LENGTH args ∧ LENGTH stuff' ≠ 0 ⇒
    evaluate ([mk_cl_call (Var n) (GENLIST Var n)], TAKE n args ++ [v] ++ stuff, t) =
    evaluate ([mk_cl_call (Var 0) (GENLIST (λn. Var (n + 1)) n)],
              v::(args ++ stuff'), t) -/
theorem mk_call_simp2 {κ φ : Type} :
    ∀ n args stuff stuff' v (t : bvlSem.state κ φ),
      n ≤ LENGTH args ∧ LENGTH stuff' ≠ 0 →
      bvlSem.evaluate ([mk_cl_call (bvl.Var n) (GENLIST bvl.Var n)], TAKE n args ++ [v] ++ stuff, t) =
      bvlSem.evaluate ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n + 1)) n)],
                v :: (args ++ stuff'), t) := by
  rintro n args stuff stuff' v t ⟨h,_⟩
  change n ≤ args.length at h
  unfold TAKE
  apply callShift
  · intro s
    have hl : (args.take n).length = n := by simp [h]
    rw [bvlSem.evaluate,if_pos (by simp [LENGTH,hl])]
    conv => rhs; rw [bvlSem.evaluate]
    rw [el _ _ (by simp [hl]),List.getElem_append_left (by simp [hl]),
      List.getElem_append_right (by omega)]
    simp [LENGTH,hl,EL,HD]
  · intro i hi s
    have hl : (args.take n).length = n := by simp [h]
    rw [bvlSem.evaluate,if_pos (by simp [LENGTH,hl]; omega)]
    conv => rhs; rw [bvlSem.evaluate]
    rw [if_pos (by simp [LENGTH]; omega),el _ _ (by simp [hl]; omega),el _ _ (by simp; omega)]
    rw [List.getElem_append_left (by simp [hl]; omega),List.getElem_append_left (by omega),
      List.getElem_take,List.getElem_cons_succ,List.getElem_append_left (by omega)]

/- HOL4: num_remaining_args func = SOME x ∧
   get_num_args func = SOME x ∧
   x ≠ 0 ∧
   add_args cl arg_env = SOME func
   ⇒
   arg_env = [] -/
theorem no_partial_args (func cl : C) (x : Nat) (arg_env : List C) :
    num_remaining_args func = some x ∧
      get_num_args func = some x ∧
      x ≠ 0 ∧
      add_args cl arg_env = some func →
      arg_env = [] := by
  rintro ⟨h,g,hx,e⟩
  cases cl <;> simp [add_args] at e <;> subst func <;>
    simp [num_remaining_args,get_num_args] at h g <;>
    apply List.eq_nil_of_length_eq_zero <;> omega

/- HOL4: code_installed aux code1 /\ subspt code1 code2 ==> code_installed aux code2 -/
theorem code_installed_subspt {α β γ : Type} (aux : List (Nat × α × β))
    (code1 code2 : spt (α × β × γ)) :
    code_installed aux code1 ∧ sptree.subspt code1 code2 → code_installed aux code2 := by
  rintro ⟨h,hs⟩
  rw [code_installed, _root_.Aux.EVERY_iff] at *
  intro x hx
  obtain ⟨md,e⟩ := h x hx
  exact ⟨md,_root_.Aux.M3PartA.lookup_subspt _ _ hs _ _ e⟩

/- HOL4: closure_code_installed a code1 b c /\ subspt code1 code2 ==> closure_code_installed a code2 b c -/
theorem closure_code_installed_subspt {α : Type} (a : Nat) (code1 code2 : Code α) (b : Ps)
    (c : List C) :
    closure_code_installed a code1 b c ∧ sptree.subspt code1 code2 → closure_code_installed a code2 b c := by
  rintro ⟨h,hs⟩
  rw [closure_code_installed, _root_.Aux.EVERY_iff] at *
  intro x hx
  obtain ⟨l,n,a,d,b,e,⟨md,hm⟩,hi⟩ := h x hx
  exact ⟨l,n,a,d,b,e,⟨md,_root_.Aux.M3PartA.lookup_subspt _ _ hs _ _ hm⟩,
    code_installed_subspt _ _ _ ⟨hi,hs⟩⟩

/- HOL4: ∀a b c.
     cl_rel x y z code1 a b c ⇒ subspt code1 code2 ⇒ cl_rel x y z code2 a b c -/
theorem cl_rel_subspt {α : Type} (x : Nat) (y : set Nat) (z : Refs) (code1 code2 : Code α) :
    ∀ a b c,
      cl_rel x y z code1 a b c → sptree.subspt code1 code2 → cl_rel x y z code2 a b c := by
  intro a b c h hs
  cases h with
  | closure p e ys h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨md,he⟩ := h7
    exact .closure p e ys h1 h2 h3 h4 h5 (code_installed_subspt _ _ _ ⟨h6,hs⟩)
      ⟨md,_root_.Aux.M3PartA.lookup_subspt _ _ hs _ _ he⟩
  | single p e ys h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨md,he⟩ := h7
    exact .single p e ys h1 h2 h3 h4 h5 (code_installed_subspt _ _ _ ⟨h6,hs⟩)
      ⟨md,_root_.Aux.M3PartA.lookup_subspt _ _ hs _ _ he⟩
  | group ps l p k e ys xs bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .group ps l p k e ys xs bs h1 h2 h3 h4 h5 h6 h7 h8 h9
      (closure_code_installed_subspt _ _ _ _ _ ⟨h10,hs⟩)

/- HOL4: v_rel max_app f refs code1 x y ∧ subspt code1 code2 ⇒ v_rel max_app f refs code2 x y -/
theorem v_rel_subspt {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code1 code2 : Code α) (x : C) (y : B) :
    v_rel max_app f refs code1 x y ∧ sptree.subspt code1 code2 → v_rel max_app f refs code2 x y := by
  rintro ⟨h,hs⟩
  exact transfer (_root_.Aux.M3PartA.lookup_subspt _ _ hs) (fun _ _ _ e => e)
    (fun a b c hc => cl_rel_subspt _ _ _ _ _ a b c hc hs) h

/- HOL4: ∀x y z code e1 e2.
    env_rel x y z code e1 e2 ⇒
     ∀code'. subspt code code' ⇒ env_rel x y z code' e1 e2 -/
theorem env_rel_subspt {α : Type} :
    ∀ x y z (code : Code α) e1 e2,
      env_rel x y z (code : Code α) e1 e2 →
       ∀ code', sptree.subspt code code' → env_rel x y z code' e1 e2 := by
  intro x y z c xs
  induction xs with
  | nil => simp [env_rel]
  | cons a xs ih =>
    intro ys h d hd
    cases ys with
    | nil => contradiction
    | cons => exact ⟨v_rel_subspt _ _ _ _ _ _ _ ⟨h.1,hd⟩,ih _ h.2 _ hd⟩

/- HOL4: (clos_tag_shift tag = nil_tag <=> tag = nil_tag) /\
    (clos_tag_shift tag = cons_tag <=> tag = cons_tag) -/
theorem clos_tag_shift_eq_nil_tag (tag : Nat) :
    (clos_tag_shift tag = nil_tag ↔ tag = nil_tag) ∧
      (clos_tag_shift tag = cons_tag ↔ tag = cons_tag) := by
  unfold clos_tag_shift nil_tag cons_tag; split <;> omega

/- HOL4: !x y.
      v_rel max_app f refs code x y ==>
      !ns. (v_to_list x = SOME (MAP Word64 ns)) <=>
           (v_to_list y = SOME (MAP Word64 ns)) -/
theorem v_rel_IMP_v_to_words_lemma {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) :
    ∀ x y,
      v_rel max_app f refs code x y →
      ∀ ns, (closSem.v_to_list x = some (MAP closSem.Word64 ns)) ↔
           (bvlSem.v_to_list y = some (MAP bvlSem.Word64 ns)) := by
  intro x y h ns
  have hv := viewList h
  cases hx : closSem.v_to_list x <;> cases hy : bvlSem.v_to_list y <;>
    simp [hx,hy,OPTREL] at hv ⊢
  rename_i l r
  clear hx hy h
  induction l generalizing r ns with
  | nil => cases r <;> cases ns <;> simp_all [LIST_REL,MAP]
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      cases ns with
      | nil => simp [MAP]
      | cons n ns =>
        simp only [MAP,List.map_cons,List.cons.injEq]
        have he : a = closSem.Word64 n ↔ b = bvlSem.Word64 n := by
          have hr := hv.1
          constructor
          · rintro rfl
            cases hr with
            | word => rfl
            | closure _ hc => cases hc
            | part _ _ _ _ _ ha => cases ‹C› <;> simp [add_args] at ha
          · rintro rfl; cases hr; rfl
        exact and_congr he (ih ns r hv.2)

/- HOL4: v_rel max_app f refs code x y ==> v_to_words y = v_to_words x -/
theorem v_rel_IMP_v_to_words {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) (x : C) (y : B) :
    v_rel max_app f refs code x y → bvlSem.v_to_words y = closSem.v_to_words x := by
  intro h
  unfold bvlSem.v_to_words closSem.v_to_words
  congr 1
  funext ns
  exact propext (v_rel_IMP_v_to_words_lemma _ _ _ _ _ _ h ns).symm

/- HOL4: v_rel max_app f refs code x y /\ closSem$v_to_mlstring x = SOME ss ==>
    bvlSem$v_to_mlstring refs y = SOME ss -/
theorem v_rel_IMP_v_to_mlstring {α : Type} (max_app : Nat) (f : fmap Nat Nat) (refs : Refs)
    (code : Code α) (x : C) (y : B) (ss : mlstring.mlstring) :
    v_rel max_app f refs code x y ∧ closSem.v_to_mlstring x = some ss →
      bvlSem.v_to_mlstring refs y = some ss := by
  rintro ⟨h,e⟩
  cases h with
  | bytes h _ => simpa [closSem.v_to_mlstring,bvlSem.v_to_mlstring, h] using e
  | closure _ hc => generalize bvlSem.Block _ _ = z at hc; cases hc <;> simp [closSem.v_to_mlstring] at e
  | part _ _ _ _ _ ha =>
    revert e
    cases ‹C› <;> simp [add_args] at ha <;> subst x <;> simp [closSem.v_to_mlstring]
  | _ => simp [closSem.v_to_mlstring] at e

/- HOL4: ~(n IN domain x) <=> lookup n x = NONE -/
theorem not_domain_lookup {α : Type} (n : Nat) (x : spt α) :
    ¬(n ∈ sptree.domain x) ↔ sptree.lookup n x = none := by
  rw [_root_.Aux.mem_domain]; cases sptree.lookup n x <;> simp

/- HOL4: !a x y.
      cl_rel max_app f2 refs code a x y ==>
      cl_rel max_app f2 refs (union code c2) a x y -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem subUnion {α : Type} (a b : spt α) : sptree.subspt a (sptree.union a b) := by
  have refl (t : spt α) : sptree.subspt t t := by
    induction t <;> simp_all [sptree.subspt,sptree.spt_left,sptree.spt_right,sptree.spt_center]
  induction a generalizing b <;> cases b <;>
    simp_all [sptree.union,sptree.subspt,sptree.spt_left,sptree.spt_right,sptree.spt_center]

theorem chainCons (i : Nat) (a b : exp) (l : List exp) :
    MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps i (a::b::l)) =
    Let .None [a] (Call .None 0 (i+1) []) ::
      MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps (i+1) (b::l)) := rfl

theorem chainNE (i : Nat) (a : exp) (l : List exp) :
    MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps i (a::l)) ≠ [] := by
  cases l <;> simp [chain_exps,MAP]

theorem alookEq {α β : Type} {xs ys : List (α × β)} (h : xs.Perm ys)
    (d : ALL_DISTINCT (MAP Prod.fst xs)) (k : α) : ALOOKUP xs k = ALOOKUP ys k := by
  have d' := (_root_.Aux.ALL_DISTINCT_iff ..).mpr
    ((h.map Prod.fst).nodup_iff.mp ((_root_.Aux.ALL_DISTINCT_iff ..).mp d))
  cases e : ALOOKUP xs k with
  | some y => exact (lookupMem d' (h.mem_iff.mp (_root_.Aux.ALOOKUP_some_mem _ _ _ e))).symm
  | none =>
    symm
    rw [_root_.Aux.ALOOKUP_none_iff] at *
    exact fun hm => e ((h.map Prod.fst).mem_iff.mpr hm)
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem cl_rel_union {α : Type} (max_app : Nat) (f2 : set Nat) (refs : Refs) (code c2 : Code α) :
    ∀ a x y,
      cl_rel max_app f2 refs code a x y →
      cl_rel max_app f2 refs (sptree.union code c2) a x y := by
  intro a x y h
  exact cl_rel_subspt _ _ _ _ _ a x y h (subUnion ..)

/- HOL4: !c2 x y.
      v_rel max_app f2 refs code x y ==>
      v_rel max_app f2 refs (union code c2) x y -/
theorem v_rel_union {α : Type} (max_app : Nat) (f2 : fmap Nat Nat) (refs : Refs) (code : Code α) :
    ∀ c2 x y,
      v_rel max_app f2 refs code x y →
      v_rel max_app f2 refs (sptree.union code c2) x y := by
  intro c2 x y h
  exact v_rel_subspt _ _ _ _ _ _ _ ⟨h,subUnion ..⟩

/- HOL4: !progs x p. FEVERY p x /\ EVERY p progs ==> FEVERY p (x |++ progs) -/
theorem FEVERY_FUPDATE_LIST_SUFF {α β : Type} [Nonempty β] :
    ∀ progs (x : fmap α β) p, FEVERY p x ∧ EVERY p progs → FEVERY p (FUPDATE_LIST x progs) := by
  intro l
  induction l with
  | nil => exact fun _ _ h => h.1
  | cons a l ih =>
    rintro f p ⟨hf,h⟩
    apply ih (FUPDATE f a) p
    refine ⟨?_,h.2⟩
    intro x hx
    by_cases e : x = a.1
    · subst x
      simpa [FAPPLY,FUPDATE] using (show p a from h.1)
    · simpa [FAPPLY,FUPDATE,e] using hf x (by simpa [FDOM,FUPDATE,e] using hx)

/- HOL4: code_installed aux y /\ DISJOINT (set (MAP FST aux)) (domain x) ==>
    code_installed aux (union x y) -/
theorem code_installed_union {α β γ : Type} (aux : List (Nat × α × β)) (x y : spt (α × β × γ)) :
    code_installed aux y ∧ DISJOINT (LIST_TO_SET (MAP Prod.fst aux)) (sptree.domain x) →
      code_installed aux (sptree.union x y) := by
  rintro ⟨h,d⟩
  unfold code_installed at *
  rw [_root_.Aux.EVERY_iff] at *
  intro z hz
  obtain ⟨md,he⟩ := h z hz
  have hn : z.1 ∉ sptree.domain x := fun hm => (_root_.Aux.DISJOINT_iff ..).mp d _ ⟨List.mem_map.mpr ⟨z,hz,rfl⟩,hm⟩
  exact ⟨md,by rw [_root_.Aux.lookup_union,(not_domain_lookup ..).mp hn]; exact he⟩

/- HOL4: code_installed aux t1 ⇒ code_installed aux (union t1 t2) -/
theorem code_installed_union1 {α β γ : Type} (aux : List (Nat × α × β)) (t1 t2 : spt (α × β × γ)) :
    code_installed aux t1 → code_installed aux (sptree.union t1 t2) := by
  unfold code_installed
  rw [_root_.Aux.EVERY_iff,_root_.Aux.EVERY_iff]
  intro h z hz
  obtain ⟨md,he⟩ := h z hz
  exact ⟨md,by rw [_root_.Aux.lookup_union,he]⟩

/- HOL4: code_installed aux t /\ ~(MEM x (MAP FST aux)) ==>
    code_installed aux (insert x y t) -/
theorem code_installed_insert {α β γ : Type} (aux : List (Nat × α × β)) (t : spt (α × β × γ))
    (x : Nat) (y : α × β × γ) :
    code_installed aux t ∧ ¬(MEM x (MAP Prod.fst aux)) →
      code_installed aux (sptree.insert x y t) := by
  rintro ⟨h,d⟩
  unfold code_installed at *
  rw [_root_.Aux.EVERY_iff] at *
  intro z hz
  obtain ⟨md,he⟩ := h z hz
  have hn : z.1 ≠ x := fun e => d (List.mem_map.mpr ⟨z,hz,e⟩)
  exact ⟨md,by rw [_root_.Aux.lookup_insert_ne _ _ _ _ hn]; exact he⟩

/- HOL4: ALL_DISTINCT (MAP FST ls) ∧ IS_SUBLIST (MAP (I ## I ## FST) ls) aux ==>
    code_installed aux (fromAList ls) -/
theorem code_installed_fromAList {α β γ : Type} (aux : List (Nat × α × β))
    (ls : List (Nat × α × β × γ)) :
    ALL_DISTINCT (MAP Prod.fst ls) ∧ IS_SUBLIST (MAP (Prod.map HOL.I (Prod.map HOL.I Prod.fst)) ls) aux →
      code_installed aux (sptree.fromAList ls) := by
  rintro ⟨hd,h⟩
  rw [code_installed,_root_.Aux.EVERY_iff]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (IS_SUBLIST_MEM _ _ _ ⟨hx,h⟩)
  exact ⟨z.2.2.2,by rw [_root_.Aux.lookup_fromAList]; exact lookupMem hd hz⟩

/- HOL4: ?k1 k2 other. chain_exps n real_es = (k1,0,k2)::other -/
theorem chain_exps_cons (n : Nat) (real_es : List exp) :
    ∃ k1 k2 other, chain_exps n real_es = (k1, 0, k2) :: other := by
  cases real_es with
  | nil => simp [chain_exps]
  | cons x xs => cases xs <;> simp [chain_exps]

/- HOL4: !max_app xs ys aux.
      compile_exps max_app (xs ++ ys) aux =
      (let (c1,aux1) = compile_exps max_app xs aux in
       let (c2,aux2) = compile_exps max_app ys aux1 in
         (c1 ++ c2,aux2)) -/
theorem compile_exps_APPEND :
    ∀ max_app xs ys aux,
      compile_exps max_app (xs ++ ys) aux =
      (let (c1, aux1) := compile_exps max_app xs aux
       let (c2, aux2) := compile_exps max_app ys aux1
       (c1 ++ c2, aux2)) := by
  intro m xs
  induction xs with
  | nil => intro ys a; rw [List.nil_append,compile_exps]; rfl
  | cons x xs ih =>
    intro ys a
    have cons (x : exp) (l : List exp) (a : clos_to_bvl.Aux.Code) :
        compile_exps m (x::l) a =
          let p := compile_exp_sing m x a
          let q := compile_exps m l p.2
          (p.1::q.1,q.2) := by cases l <;> simp [compile_exps]
    rw [List.cons_append,cons,cons x xs]
    simp only [ih, List.cons_append]

/- HOL4: !n h t a new_exps aux x6 x7.
      compile_exps max_app (MAP (FST o SND o SND) (chain_exps n (h::t))) a =
       (new_exps,aux) /\ compile_exps max_app (h::t) a = (x6,x7) ⇒
      x7 = aux -/
theorem compile_exps_chain_exps_cons (max_app : Nat) :
    ∀ n h t a new_exps aux x6 x7,
      compile_exps max_app (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n (h :: t))) a =
       (new_exps, aux) ∧ compile_exps max_app (h :: t) a = (x6, x7) →
      x7 = aux := by
  intro n h t
  induction t generalizing h n with
  | nil => intro a l b c d he; exact (Prod.mk.inj (he.2.symm.trans he.1)).2
  | cons y ys ih =>
    rintro a l b c d ⟨h1,h2⟩
    rw [chainCons,compileList,compile_exp_list] at h1
    rw [compileList,compile_exp_list] at h2
    simp only [compile_exp_sing,compile_exp_list,Prod.mk.injEq] at h1 h2
    specialize ih (n+1) y (compile_exp_sing max_app h a).2
    simp only [compileList,compile_exp_list] at ih
    exact ih _ _ _ _ ⟨by rw [← h1.2],by rw [← h2.2]⟩

/- HOL4: compile_exps max_app
      (MAP (FST o SND o SND) (chain_exps n real_es)) [] = (new_exps,aux) /\
    extract_name progs0 = (n,real_es) /\
    compile_exps max_app progs0 [] = (x6,x7) ==> x7 = aux -/
theorem compile_exps_same_aux (n max_app : Nat) (real_es progs0 : List exp)
    (new_exps x6 : List bvl.exp) (aux x7 : List (Nat × Nat × bvl.exp)) :
    compile_exps max_app
        (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n real_es)) [] = (new_exps, aux) ∧
      extract_name progs0 = (n, real_es) ∧
      compile_exps max_app progs0 [] = (x6, x7) → x7 = aux := by
  rintro ⟨hc,he,h⟩
  rcases extractCases _ _ _ he with rfl|⟨t,rfl,hn⟩
  · cases progs0 with
    | nil =>
      simp [compile_exps,chain_exps,compile_exp_sing,compile_exp_list,MAP] at h hc
      exact h.2.trans hc.2.symm
    | cons => exact compile_exps_chain_exps_cons _ _ _ _ _ _ _ _ _ ⟨hc,h⟩
  · cases real_es with
    | nil => contradiction
    | cons x xs =>
      rw [compile_exps] at h
      simp only [compile_exp_sing,compile_exp_list,Prod.mk.injEq] at h
      refine compile_exps_chain_exps_cons max_app n x xs [] _ _ (compile_exps max_app (x::xs) []).1 _ ⟨hc,?_⟩
      rw [← h.2]

/- HOL4: extract_name progs0 = (n,real_es) /\
    compile_exps max_app
      (MAP (FST o SND o SND) (chain_exps n real_es) ++ progs1) [] = (new_exps,aux) /\
    compile_exps max_app progs0 [] = (x6,x7) ==>
    IS_SUBLIST aux x7 -/
theorem compile_exps_twice_IS_SUBLIST (n max_app : Nat) (real_es progs0 : List exp)
    (new_exps x6 : List bvl.exp) (aux x7 : List (Nat × Nat × bvl.exp)) (progs1 : List exp) :
    extract_name progs0 = (n, real_es) ∧
      compile_exps max_app
        (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n real_es) ++ progs1) [] = (new_exps, aux) ∧
      compile_exps max_app progs0 [] = (x6, x7) →
      IS_SUBLIST aux x7 := by
  rintro ⟨he,h,hc⟩
  rw [compile_exps_APPEND] at h
  generalize eq : compile_exps max_app (MAP _ (chain_exps n real_es)) [] = p at h
  rcases p with ⟨ys,b⟩
  have e := compile_exps_same_aux _ _ _ _ _ _ _ _ ⟨eq,he,hc⟩
  subst b
  simp only at h
  generalize eq2 : compile_exps max_app progs1 x7 = q at h
  rcases q with ⟨zs,d⟩
  cases h
  have hs := compSuffix max_app progs1 x7
  rw [eq2] at hs
  exact (sub _ _).mpr ⟨_,[],by simpa using hs⟩

/- HOL4: code_installed (x::xs) c ==> code_installed xs c -/
theorem code_installed_cons {α β γ : Type} (x : Nat × α × β) (xs : List (Nat × α × β))
    (c : spt (α × β × γ)) :
    code_installed (x :: xs) c → code_installed xs c := by
  exact fun h => h.2

/- HOL4: !index all x6 t res t1 progs k1 d1 new_exps rest acc x7 max_app aux.
      evaluate (x6,[],t) = (res,t1) /\ HD progs = (k1,0,d1) /\
      Abbrev (progs =
              [HOL4 proof text removed]
                (chain_exps index all) new_exps ++ rest) /\
      compile_exps max_app all acc = (x6,x7) /\
      compile_exps max_app (MAP (FST o SND o SND) (chain_exps index all)) acc =
         (new_exps,aux) /\ code_installed progs t.code /\ x6 <> [] ==>
      ∃ck8 res8.
         [HOL4 proof text removed]
         case res of
           [HOL4 proof text removed]
         | Rerr v3 => res8 = Rerr v3 -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
def links (i : Nat) : List bvl.exp → clos_to_bvl.Aux.Code
  | [] => []
  | [x] => [(i,0,x)]
  | x::y::xs => (i,0,bvl.Let [x] (bvl.Call 0 (some (i+1)) [])) :: links (i+1) (y::xs)

theorem linkHead (i : Nat) (x : bvl.exp) (xs : List bvl.exp) :
    links i (x::xs) = (i,0,if xs = [] then x else bvl.Let [x] (bvl.Call 0 (some (i+1)) [])) ::
      links (i+1) xs := by cases xs <;> simp [links]

theorem compiledLinks (m i : Nat) (x : exp) (xs : List exp) (a : clos_to_bvl.Aux.Code) :
    MAP2 (fun (loc,args,_) e => (loc+num_stubs m,args,e)) (chain_exps i (x::xs))
      (compile_exps m (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps i (x::xs))) a).1 =
    links (i+num_stubs m) (compile_exps m (x::xs) a).1 := by
  induction xs generalizing x i a with
  | nil => simp [chain_exps,MAP,compile_exps,MAP2,links]
  | cons y ys ih =>
    rw [chainCons,compileList,compile_exp_list,compileList,compile_exp_list]
    simp only [compile_exp_sing,compile_exp_list]
    rw [chain_exps,MAP2,links,show i+1+num_stubs m = i+num_stubs m+1 by omega]
    specialize ih (i+1) y (compile_exp_sing m x a).2
    simp only [compileList,compile_exp_list,show i+1+num_stubs m = i+num_stubs m+1 by omega] at ih
    rw [ih]

theorem lastCons (x y : B) (l : List B) : LAST (x::y::l) = LAST (y::l) := rfl

theorem runLinks {κ φ : Type} (i : Nat) (x : bvl.exp) (xs : List bvl.exp)
    (s t : bvlSem.state κ φ) (r : semanticPrimitives.result (List B) B)
    (hi : code_installed (links i (x::xs)) s.code)
    (he : bvlSem.evaluate (x::xs,[],s) = (r,t)) :
    ∃ k q, bvlSem.evaluate ([(HD (links i (x::xs))).2.2],[],{s with clock := k+s.clock}) = (q,t) ∧
      match r with | .Rval vs => q = .Rval [LAST vs] | .Rerr e => q = .Rerr e := by
  induction xs generalizing i x s r with
  | nil =>
    refine ⟨0,r,by simpa [links,HD] using he,?_⟩
    cases r with
    | Rerr => rfl
    | Rval vs =>
      obtain ⟨v,rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ he
      rfl
  | cons y ys ih =>
    rw [links] at hi ⊢
    rw [bvlSem.evaluate_def.2.1] at he
    cases hx : bvlSem.evaluate ([x],[],s) with
    | mk q u =>
      rw [hx] at he
      cases q with
      | Rerr e =>
        cases he
        refine ⟨0,_,?_,rfl⟩
        simp only [HD,Nat.zero_add]
        change bvlSem.evaluate ([bvl.Let _ _],[],s) = _
        rw [bvlSem.evaluate_def.2.2.2.2.1,hx]
      | Rval v =>
        have ht := code_installed_subspt _ _ _ ⟨code_installed_cons _ _ _ hi,bvlProps.evaluate_mono _ _ _ _ _ hx⟩
        have lookup : ∃ md, sptree.lookup (i+1) u.code = some (0,(HD (links (i+1) (y::ys))).2.2,md) := by
          rw [linkHead] at ht ⊢
          exact ht.1
        obtain ⟨md,hl⟩ := lookup
        cases ht' : bvlSem.evaluate (y::ys,[],u) with
        | mk r' t' =>
          have ev : t' = t := by
            simp only [ht'] at he
            cases r' <;> exact (Prod.mk.inj he).2
          subst t'
          obtain ⟨k,q,hq,hr⟩ := ih (i+1) y u r' ht ht'
          refine ⟨k+1,q,?_,?_⟩
          · have h := bvlProps.evaluate_add_clock _ _ _ _ _ ⟨hx,by simp⟩ (k+1)
            unfold bvlProps.inc_clock at h
            simp only [HD,show k+1+s.clock = s.clock+(k+1) by omega]
            rw [bvlSem.evaluate_def.2.2.2.2.1,h]
            simp only [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,bvlSem.evaluate_def.1,
              bvlSem.find_code,hl,List.length_nil,if_true,bvlSem.dec_clock]
            rw [if_neg (by omega)]
            simpa [Nat.add_comm] using hq
          · simp only [ht'] at he
            cases r' with
            | Rerr => cases he; exact hr
            | Rval vals =>
              have ll := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ ht'
              cases vals with
              | nil => simp at ll
              | cons => cases he; exact hr
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem chained_lemma {κ φ : Type} :
    ∀ index all x6 (t : bvlSem.state κ φ) res t1 progs k1 d1 new_exps rest acc x7 max_app aux,
      bvlSem.evaluate (x6, [], t) = (res, t1) ∧ HD progs = (k1, 0, d1) ∧
      Abbrev (progs =
              MAP2 (fun (loc, args, _) exp => (loc + num_stubs max_app, args, exp))
                (chain_exps index all) new_exps ++ rest) ∧
      compile_exps max_app all acc = (x6, x7) ∧
      compile_exps max_app (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps index all)) acc =
         (new_exps, aux) ∧ code_installed progs t.code ∧ x6 ≠ [] →
      ∃ ck8 res8,
         bvlSem.evaluate ([d1], [], { t with clock := ck8 + t.clock }) = (res8, t1) ∧
         match res with | .Rval vs => res8 = .Rval [LAST vs] | .Rerr v3 => res8 = .Rerr v3 := by
  rintro i es xs s r t progs k e ys rest a b m c ⟨he,hd,hp,hx,hy,hi,hne⟩
  unfold Abbrev at hp
  cases es with
  | nil => simp [compile_exps] at hx; exact False.elim (hne hx.1)
  | cons z zs =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have h := compiledLinks m i z zs a
      rw [hx,hy] at h
      rw [hp,h] at hd hi
      have ht : code_installed (links (i+num_stubs m) (x::xs)) s.code := by
        rw [code_installed,_root_.Aux.EVERY_iff] at hi ⊢
        exact fun u hu => hi _ (List.mem_append_left _ hu)
      have eq : (HD (links (i+num_stubs m) (x::xs))).2.2 = e := by
        rw [linkHead] at hd ⊢
        exact congrArg (fun v => v.2.2) hd
      rw [← eq]
      obtain ⟨j,q,eq',hr⟩ := runLinks _ _ _ _ _ _ ht he
      exact ⟨j,q,eq',by cases r <;> exact hr⟩

/- HOL4: bvlSem$evaluate (x6,[],t:('c,'ffi) bvlSem$state) = (res,t1) /\
    progs ⧺ aux = (k1,0,d1)::rest /\
    Abbrev (progs =
            [HOL4 proof text removed]
              (chain_exps n real_es ⧺ progs1) new_exps) /\
    compile_exps max_app progs0 [] = (x6,x7) /\
    compile_exps max_app
           (MAP (FST o SND o SND) (chain_exps n real_es) ⧺ MAP (FST o SND o SND) progs1)
           [] = (new_exps,aux) /\
    extract_name progs0 = (n,real_es) /\
    code_installed progs t.code /\ x6 <> [] ==>
    ?ck8 res8.
      bvlSem$evaluate ([d1],[],t with clock := t.clock + ck8) = (res8,t1) /\
      case res of Rval vs => res8 = Rval [LAST vs]
                | err => res8 = err -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem pairAppend {α β γ : Type} (f : α → β → γ) (a b : List α) (x y : List β)
    (h : x.length = a.length) : MAP2 f (a++b) (x++y) = MAP2 f a x ++ MAP2 f b y := by
  induction a generalizing x with
  | nil => cases x <;> simp_all [MAP2]
  | cons => cases x <;> simp_all [MAP2]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem evaluate_IMP_evaluate_chained {κ φ : Type} (n max_app : Nat) (real_es progs0 : List exp)
    (new_exps x6 : List bvl.exp) (aux x7 : List (Nat × Nat × bvl.exp)) (t t1 : bvlSem.state κ φ)
    (res : semanticPrimitives.result (List B) B) (progs rest : List (Nat × Nat × bvl.exp))
    (k1 : Nat) (d1 : bvl.exp) (progs1 : List (Nat × Nat × exp × metadata)) :
    bvlSem.evaluate (x6, [], t) = (res, t1) ∧
      progs ++ aux = (k1, 0, d1) :: rest ∧
      Abbrev (progs =
              MAP2 (fun (loc, args, _) exp => (loc + num_stubs max_app, args, exp))
                (chain_exps n real_es ++ progs1) new_exps) ∧
      compile_exps max_app progs0 [] = (x6, x7) ∧
      compile_exps max_app
             (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n real_es) ++ MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) progs1)
             [] = (new_exps, aux) ∧
      extract_name progs0 = (n, real_es) ∧
      code_installed progs t.code ∧ x6 ≠ [] →
      ∃ ck8 res8,
        bvlSem.evaluate ([d1], [], { t with clock := t.clock + ck8 }) = (res8, t1) ∧
        match res with | .Rval vs => res8 = .Rval [LAST vs] | err => res8 = err := by
  rintro ⟨he,hhead,hprog,hx,hy,hex,hi,hne⟩
  let ys := MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n real_es)
  let zs := MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) progs1
  let r := compile_exps max_app ys []
  let q := compile_exps max_app zs r.2
  have eq : new_exps = r.1 ++ q.1 := by
    rw [compile_exps_APPEND] at hy
    exact (Prod.mk.inj hy).1.symm
  let f := fun (p : Nat × Nat × exp × metadata) (e : bvl.exp) => (p.1+num_stubs max_app,p.2.1,e)
  have hl : r.1.length = (chain_exps n real_es).length := by
    rw [show r.1.length = ys.length from compLength _ _ _]; simp [ys,MAP]
  have split : progs = MAP2 f (chain_exps n real_es) r.1 ++ MAP2 f progs1 q.1 := by
    unfold Abbrev at hprog
    rw [hprog,eq]
    exact pairAppend _ _ _ _ _ hl
  have hd : HD progs = (k1,0,d1) := by
    cases progs with
    | nil =>
      obtain ⟨k,x,rest,h⟩ := chain_exps_cons n real_es
      rw [h] at hl split
      cases a : r.1 <;> simp [a,MAP2] at hl split
    | cons => exact (List.cons.inj hhead).1
  have run (l : List bvl.exp) (a : clos_to_bvl.Aux.Code) (z : semanticPrimitives.result (List B) B)
      (h : compile_exps max_app real_es [] = (l,a)) (ne : l ≠ [])
      (ev : bvlSem.evaluate (l,[],t) = (z,t1)) :
      ∃ k v, bvlSem.evaluate ([d1],[],{t with clock := t.clock+k}) = (v,t1) ∧
        match z with | .Rval ws => v = .Rval [LAST ws] | err => v = err := by
    obtain ⟨k,v,hv,hr⟩ := chained_lemma n real_es l t z t1 progs k1 d1 r.1 (MAP2 f progs1 q.1)
      [] a max_app r.2 ⟨ev,hd,split,h,rfl,hi,ne⟩
    refine ⟨k,v,by rw [Nat.add_comm]; exact hv,?_⟩
    cases z <;> exact hr
  rcases extractCases _ _ _ hex with rfl | ⟨tr,rfl,ne⟩
  · obtain ⟨k,v,hv,hr⟩ := run _ _ _ hx hne he
    exact ⟨k,v,hv,by cases res <;> exact hr⟩
  let out := compile_exps max_app real_es []
  have hc : x6 = mk_const n :: out.1 := by
    rw [compileList,compile_exp_list] at hx
    simp only [compile_exp_sing,compile_exp_list,reduceCtorEq,if_false,compile_op,Prod.mk.injEq] at hx
    unfold out
    rw [compileList]
    exact hx.1.symm
  have ne' : out.1 ≠ [] := by
    intro h
    have len := compLength max_app real_es []
    change out.1.length = _ at len
    rw [h] at len
    exact ne (List.length_eq_zero_iff.mp len.symm)
  rw [hc] at he
  have ha := bvlProps.evaluate_APPEND [mk_const n] [] t out.1
  simp only [evalConst,List.singleton_append] at ha
  rw [ha] at he
  cases ev : bvlSem.evaluate (out.1,[],t) with
  | mk z t' =>
    rw [ev] at he
    cases z with
    | Rerr err => cases he; exact run _ _ _ (show compile_exps max_app real_es [] = (out.1,out.2) from rfl) ne' ev
    | Rval vals =>
      cases he
      have len := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ ev
      cases vals with
      | nil => exact False.elim (ne' (List.length_eq_zero_iff.mp len))
      | cons => exact run _ _ _ (show compile_exps max_app real_es [] = (out.1,out.2) from rfl) ne' ev

/- HOL4: (t2 with refs := t2.refs) = (t2:('a,'b) bvlSem$state) -/
theorem refs_lemma {κ φ : Type} (t2 : bvlSem.state κ φ) :
    { t2 with refs := t2.refs } = t2 := by
  rfl

/- HOL4: do_build_const (MAP clos_constantProof$update_tag parts) t2.refs = (v,rs) ∧
  state_rel f2 p1 t2 ∧ f1 ⊑ f2 ∧
  FDIFF t1.refs (FRANGE f1) ⊑ FDIFF t2.refs (FRANGE f2) ⇒
  ∃f2'.
    v_rel p1.max_app f2' rs t2.code
      (clos_constantProof$build_const' parts) v ∧
    state_rel f2' p1 (t2 with refs := rs) ∧ f1 ⊑ f2' ∧
    FDIFF t1.refs (FRANGE f1) ⊑ FDIFF rs (FRANGE f2') -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem freshKey (r : Refs) : LEAST (fun n => n ∉ FDOM r) ∉ FDOM r := by
  apply (_root_.Aux.LEAST_spec (fun n => n ∉ FDOM r) ?_).1
  obtain ⟨l,hl⟩ := r.finite
  have hb : ∃ n, ∀ k ∈ l, k < n := by
    clear hl
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨n+a+1,?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · omega
      · specialize h k hk; omega
  obtain ⟨n,h⟩ := hb
  exact ⟨n,fun he => Nat.lt_irrefl _ (h n (hl n he))⟩

theorem extendDiff (a r : Refs) (s : set Nat) (p : Nat) (v : bvlSem.ref B)
    (hp : p ∉ FDOM r) (h : SUBMAP a (FDIFF r s)) :
    SUBMAP a (FDIFF (FUPDATE r (p,v)) s) := by
  apply (_root_.Aux.SUBMAP_iff ..).mpr
  intro k x hx
  have hv := (_root_.Aux.SUBMAP_iff ..).mp h k x hx
  have hk : k ≠ p := by
    rintro rfl
    simp [FDIFF,DRESTRICT,FLOOKUP,COMPL] at hv
    exact hp ((_root_.Aux.FDOM_iff ..).mpr ⟨x,hv.2⟩)
  simpa [FDIFF,DRESTRICT,FLOOKUP,FUPDATE,hk] using hv

open clos_constantProof in
theorem buildPartRel {κ φ : Type} (f : fmap Nat Nat) (s : closSem.state κ φ)
    (t : bvlSem.state κ φ) (a : Refs) (x : Nat → C) (y : Nat → B) (p : const_part)
    (h : state_rel f s t) (ha : SUBMAP a (FDIFF t.refs (FRANGE f)))
    (hm : ∀ i, v_rel s.max_app f t.refs t.code (x i) (y i)) :
    let z := bvlSem.do_part y (update_tag p) t.refs
    state_rel f s {t with refs := z.2} ∧ SUBMAP a (FDIFF z.2 (FRANGE f)) ∧
      (∀ i, v_rel s.max_app f z.2 t.code (x i) (y i)) ∧
      v_rel s.max_app f z.2 t.code (build_part' x p) z.1 := by
  cases p with
  | Int n => exact ⟨h,ha,hm,.num n⟩
  | W64 n => exact ⟨h,ha,hm,.word n⟩
  | Con n ns =>
    refine ⟨h,ha,hm,.block n (vsIff.mpr ?_)⟩
    apply indexedRel (by simp)
    intro i hi hj
    simp only [List.getElem_map]
    exact hm _
  | Str str =>
    let k := LEAST (fun n => n ∉ FDOM t.refs)
    have hk : k ∉ FDOM t.refs := freshKey _
    have nr : k ∉ FRANGE f := fun he => hk (h.2.2.2.2.2.2.1 k he)
    simp only [update_tag,bvlSem.do_part,build_part']
    exact ⟨state_rel_NEW_REF f s t k _ ⟨h,hk⟩,extendDiff _ _ _ _ _ hk ha,
      fun i => vUpd _ (.inl hk) (hm i),.bytes (by simp [FLOOKUP,FUPDATE]) nr⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem do_build_const_thm {κ φ γ δ : Type} (parts : List const_part) (t2 : bvlSem.state κ φ)
    (v : B) (rs : Refs) (f1 f2 : fmap Nat Nat) (p1 : closSem.state κ φ) (t1 : bvlSem.state γ δ) :
    bvlSem.do_build_const (MAP clos_constantProof.update_tag parts) t2.refs = (v, rs) ∧
      state_rel f2 p1 t2 ∧ SUBMAP f1 f2 ∧
      SUBMAP (FDIFF t1.refs (FRANGE f1)) (FDIFF t2.refs (FRANGE f2)) →
      ∃ f2',
        v_rel p1.max_app f2' rs t2.code
          (clos_constantProof.build_const' parts) v ∧
        state_rel f2' p1 { t2 with refs := rs } ∧ SUBMAP f1 f2' ∧
        SUBMAP (FDIFF t1.refs (FRANGE f1)) (FDIFF rs (FRANGE f2')) := by
  rintro ⟨hb,hs,hsub,hd⟩
  let a := FDIFF t1.refs (FRANGE f1)
  suffices ∀ (xs : List const_part) (t : bvlSem.state κ φ) (i : Nat) (x : Nat → C) (y : Nat → B),
      state_rel f2 p1 t → SUBMAP a (FDIFF t.refs (FRANGE f2)) →
      (∀ j, v_rel p1.max_app f2 t.refs t.code (x j) (y j)) →
      bvlSem.do_build y i (xs.map clos_constantProof.update_tag) t.refs = (v,rs) →
      v_rel p1.max_app f2 rs t.code (clos_constantProof.build' x i xs) v ∧
      state_rel f2 p1 {t with refs := rs} ∧ SUBMAP a (FDIFF rs (FRANGE f2)) by
    obtain ⟨hv,ht,h⟩ := this parts t2 0 (fun _ => .Number 0) (fun _ => .Number 0) hs hd
      (fun _ => .num 0) hb
    exact ⟨f2,hv,ht,hsub,h⟩
  intro xs
  induction xs with
  | nil =>
    intro t i x y h ha hm he
    simp only [List.map_nil,bvlSem.do_build,Prod.mk.injEq] at he
    rw [← he.1,← he.2]
    exact ⟨hm _,h,ha⟩
  | cons p xs ih =>
    intro t i x y h ha hm he
    let z := bvlSem.do_part y (clos_constantProof.update_tag p) t.refs
    obtain ⟨ht,hd',hmem,hpart⟩ := buildPartRel f2 p1 t a x y p h ha hm
    refine ih {t with refs := z.2} (i+1) (UPDATE i (clos_constantProof.build_part' x p) x)
      (UPDATE i z.1 y) ht hd' ?_ ?_
    · intro j
      by_cases e : i = j
      · simp only [UPDATE,e,if_true]; exact hpart
      · simp only [UPDATE,e,if_false]; exact hmem j
    · simpa only [List.map_cons,bvlSem.do_build,z] using he

/- HOL4: state_rel f s t ∧
  v_rel s.max_app f t.refs t.code h y ∧
  dest_thunk [h] s.refs = IsThunk m r1 ⇒
  ∃r2.
    dest_thunk y t.refs = IsThunk m r2 ∧
    v_rel s.max_app f t.refs t.code r1 r2 -/
theorem rel_dest_thunk {κ φ : Type} (f : fmap Nat Nat) (s : closSem.state κ φ)
    (t : bvlSem.state κ φ) (h r1 : C) (y : B) (m : ast.thunk_mode) :
    state_rel f s t ∧
      v_rel s.max_app f t.refs t.code h y ∧
      closSem.dest_thunk [h] s.refs = .IsThunk m r1 →
      ∃ r2,
        bvlSem.dest_thunk y t.refs = .IsThunk m r2 ∧
        v_rel s.max_app f t.refs t.code r1 r2 := by
  rintro ⟨hs,hr,hd⟩
  cases hr with
  | ptr b hf =>
    rename_i i j
    cases e : FLOOKUP s.refs i with
    | none => simp [closSem.dest_thunk,e] at hd
    | some a =>
      obtain ⟨z,he,hz⟩ := state_rel_refs_lookup f s t i j a ⟨hs,e,hf⟩
      cases a <;> cases z <;> simp [ref_rel,closSem.dest_thunk,bvlSem.dest_thunk,e,he] at hz hd ⊢
      cases ‹ast.thunk_mode› <;> grind
  | closure _ hc =>
    generalize bvlSem.Block _ _ = z at hc
    cases hc <;> simp [closSem.dest_thunk] at hd
  | part _ _ _ _ _ ha =>
    cases ‹C› <;> simp [add_args] at ha <;> cases ha <;> simp [closSem.dest_thunk] at hd
  | _ => simp [closSem.dest_thunk] at hd

/- HOL4: state_rel f s t ∧
  v_rel s.max_app f t.refs t.code h y ∧
  dest_thunk [h] s.refs = NotThunk ⇒
    dest_thunk y t.refs = NotThunk -/
theorem rel_dest_thunk_NotThunk {κ φ : Type} (f : fmap Nat Nat) (s : closSem.state κ φ)
    (t : bvlSem.state κ φ) (h : C) (y : B) :
    state_rel f s t ∧
      v_rel s.max_app f t.refs t.code h y ∧
      closSem.dest_thunk [h] s.refs = .NotThunk →
        bvlSem.dest_thunk y t.refs = .NotThunk := by
  rintro ⟨hs,hr,hd⟩
  cases hr with
  | ptr b hf =>
    rename_i i j
    cases e : FLOOKUP s.refs i with
    | none => simp [closSem.dest_thunk,e] at hd
    | some a =>
      obtain ⟨z,he,hz⟩ := state_rel_refs_lookup f s t i j a ⟨hs,e,hf⟩
      cases a <;> cases z <;> simp [ref_rel,closSem.dest_thunk,bvlSem.dest_thunk,e,he] at hz hd ⊢
      rename_i m _ _ _
      cases m <;> grind
  | bytes h _ => simp [bvlSem.dest_thunk,h]
  | _ => simp [bvlSem.dest_thunk]

end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
set_option maxHeartbeats 4000000

theorem cxRefl {α : Type} (t : spt α) : sptree.subspt t t := by
  induction t <;> simp_all [sptree.subspt,sptree.spt_left,sptree.spt_right,sptree.spt_center]

theorem cxTrans {α : Type} {a b c : spt α} (h : sptree.subspt a b) (k : sptree.subspt b c) :
    sptree.subspt a c := by
  have cen {a b : spt α} (h : sptree.subspt a b) (x : α) (e : sptree.spt_center a = some x) :
      sptree.spt_center b = some x := by
    cases a <;> simp_all [sptree.subspt,sptree.spt_center]
  have chl {a b : spt α} (h : sptree.subspt a b) :
      sptree.subspt (sptree.spt_left a) (sptree.spt_left b) ∧
      sptree.subspt (sptree.spt_right a) (sptree.spt_right b) := by
    cases a <;> simp_all [sptree.subspt,sptree.spt_left,sptree.spt_right]
  induction a generalizing b c with
  | LN => trivial
  | LS x => exact cen k x h
  | BN l r il ir => exact ⟨il h.1 (chl k).1,ir h.2 (chl k).2⟩
  | BS l x r il ir => exact ⟨cen k x h.1,il h.2.1 (chl k).1,ir h.2.2 (chl k).2⟩

theorem cxDiff {α : Type} (r : fmap Nat α) (s : set Nat) (p : Nat) (v : α) :
    (FDIFF r s).look p = some v ↔ p ∉ s ∧ r.look p = some v := by
  rw [FDIFF,_root_.Aux.look_DRESTRICT]
  by_cases h : s p
  · rw [if_neg (show ¬ COMPL s p from fun k => k h)]
    exact iff_of_false (by simp) (fun k => k.1 h)
  · rw [if_pos (show COMPL s p from h)]
    exact ⟨fun k => ⟨h,k⟩,fun k => k.2⟩

/-- The target heap, code and address map only grow, away from the addresses of source references. -/
structure cxStep {α : Type} (f : fmap Nat Nat) (r : Refs) (c : Code α)
    (f' : fmap Nat Nat) (r' : Refs) (c' : Code α) : Prop where
  map : ∀ i j, FLOOKUP f i = some j → FLOOKUP f' i = some j
  keep : ∀ p v, p ∉ FRANGE f → FLOOKUP r p = some v → p ∉ FRANGE f' ∧ FLOOKUP r' p = some v
  code : sptree.subspt c c'

section
variable {α : Type} {m : Nat} {f f' g : fmap Nat Nat} {r r' q : Refs} {c c' d : Code α}

theorem cxStep.refl (f : fmap Nat Nat) (r : Refs) (c : Code α) : cxStep f r c f r c :=
  ⟨fun _ _ h => h,fun _ _ h k => ⟨h,k⟩,cxRefl c⟩

theorem cxStep.trans (h : cxStep f r c f' r' c') (k : cxStep f' r' c' g q d) : cxStep f r c g q d :=
  ⟨fun i j e => k.map i j (h.map i j e),
    fun p v hp e => k.keep p v (h.keep p v hp e).1 (h.keep p v hp e).2,cxTrans h.code k.code⟩

theorem cxStep.maps (h : cxStep f r c f' r' c') :
    SUBMAP f f' ∧ SUBMAP (FDIFF r (FRANGE f)) (FDIFF r' (FRANGE f')) := by
  refine ⟨(_root_.Aux.SUBMAP_iff ..).mpr h.map,(_root_.Aux.SUBMAP_iff ..).mpr ?_⟩
  intro p v e
  obtain ⟨hp,e⟩ := (cxDiff ..).mp e
  exact (cxDiff ..).mpr (h.keep p v hp e)

theorem cxStep.of (h : SUBMAP f f') (k : SUBMAP (FDIFF r (FRANGE f)) (FDIFF r' (FRANGE f')))
    (hc : sptree.subspt c c') : cxStep f r c f' r' c' := by
  refine ⟨(_root_.Aux.SUBMAP_iff ..).mp h,?_,hc⟩
  intro p v hp e
  exact (cxDiff ..).mp ((_root_.Aux.SUBMAP_iff ..).mp k p v ((cxDiff ..).mpr ⟨hp,e⟩))

theorem cxStep.v (h : cxStep f r c f' r' c') {x y} (e : v_rel m f r c x y) : v_rel m f' r' c' x y := by
  have hc (a u w) (k : cl_rel m (FRANGE f) r c a u w) : cl_rel m (FRANGE f') r' c' a u w :=
    cl_rel_subspt _ _ _ _ _ _ _ _ (clChange h.keep k) h.code
  induction e using v_rel.rec (motive_2 := fun xs ys _ => clos_to_bvlProof.Aux.vs m f' r' c' xs ys) with
  | num => exact .num _
  | word => exact .word _
  | block t _ ih => exact .block t ih
  | bytes hv hp => exact .bytes (h.keep _ _ hp hv).2 (h.keep _ _ hp hv).1
  | ptr b hv => exact .ptr b (h.map _ _ hv)
  | closure _ hcl ih => exact .closure ih (hc _ _ _ hcl)
  | part _ _ hn hl he ha hg hcl ih1 ih2 =>
    obtain ⟨md,e⟩ := he
    exact .part ih1 ih2 hn hl ⟨md,_root_.Aux.M3PartA.lookup_subspt _ _ h.code _ _ e⟩ ha hg (hc _ _ _ hcl)
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

theorem cxStep.vs (h : cxStep f r c f' r' c') {xs ys} (e : LIST_REL (v_rel m f r c) xs ys) :
    LIST_REL (v_rel m f' r' c') xs ys := liftList (fun _ _ => h.v) e

theorem cxStep.env (h : cxStep f r c f' r' c') {xs ys} (e : env_rel m f r c xs ys) :
    env_rel m f' r' c' xs ys := by
  induction xs generalizing ys with
  | nil => simp [env_rel]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons => exact ⟨h.v e.1,ih e.2⟩

theorem cxStep.ref (h : cxStep f r c f' r' c') {x y} (e : clos_to_bvlProof.ref_rel (v_rel m f r c) x y) :
    clos_to_bvlProof.ref_rel (v_rel m f' r' c') x y := by
  cases x <;> cases y <;> simp only [clos_to_bvlProof.ref_rel] at * <;> try contradiction
  all_goals first | exact e | exact ⟨e.1,h.v e.2⟩ | exact h.vs e

theorem cxStep.inst {aux : clos_to_bvl.Aux.Code} (h : cxStep f r c f' r' c') (e : code_installed aux c) :
    code_installed aux c' := code_installed_subspt _ _ _ ⟨e,h.code⟩
end

section
variable {κ φ : Type}

/-- Every function of the source code table is annotated. -/
def cxOk (s : closSem.state κ φ) : Prop :=
  FEVERY (fun p => every_Fn_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s.code ∧
  FEVERY (fun p => every_Fn_vs_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s.code

abbrev cxRes := semanticPrimitives.result (List C) C
abbrev cxRes' := semanticPrimitives.result (List B) B

/-- What holds of the results of related runs. -/
structure cxRel (m : Nat) (f : fmap Nat Nat) (t : bvlSem.state κ φ) (res : cxRes)
    (s2 : closSem.state κ φ) (res' : cxRes') (t2 : bvlSem.state κ φ) (f2 : fmap Nat Nat) : Prop where
  res : semanticPrimitivesProps.result_rel (LIST_REL (v_rel m f2 t2.refs t2.code))
    (v_rel m f2 t2.refs t2.code) res res'
  st : state_rel f2 s2 t2
  step : cxStep f t.refs t.code f2 t2.refs t2.code
  ok : cxOk s2
  clock : s2.clock = t2.clock
  max : s2.max_app = m

theorem cxRel.pre {m f f1 res s2 res' t2 f2} {t t1 : bvlSem.state κ φ}
    (h : cxStep f t.refs t.code f1 t1.refs t1.code)
    (k : cxRel m f1 t1 res s2 res' t2 f2) : cxRel (κ := κ) (φ := φ) m f t res s2 res' t2 f2 :=
  ⟨k.res,k.st,h.trans k.step,k.ok,k.clock,k.max⟩

/-- The target code runs like the source, given some extra clock. -/
def cxRuns (m : Nat) (f : fmap Nat Nat) (t : bvlSem.state κ φ) (c : Nat) (code : List bvl.exp)
    (env : List B) (res : cxRes) (s2 : closSem.state κ φ) : Prop :=
  ∃ ck res' t2 f2, bvlSem.evaluate (code,env,{t with clock := c+ck}) = (res',t2) ∧
    cxRel m f t res s2 res' t2 f2

theorem cxRel.val {m f vs s2 res' t2 f2} {t : bvlSem.state κ φ}
    (h : cxRel (κ := κ) (φ := φ) m f t (.Rval vs) s2 res' t2 f2) :
    ∃ ws, res' = .Rval ws ∧ LIST_REL (v_rel m f2 t2.refs t2.code) vs ws := by
  have := h.res
  cases res' with
  | Rval ws => exact ⟨ws,rfl,this⟩
  | Rerr => contradiction

theorem cxRel.err {m f e s2 res' t2 f2} {t : bvlSem.state κ φ}
    (h : cxRel (κ := κ) (φ := φ) m f t (.Rerr e) s2 res' t2 f2) :
    ∃ e', res' = .Rerr e' ∧ semanticPrimitivesProps.exc_rel (v_rel m f2 t2.refs t2.code) e e' := by
  have := h.res
  cases res' with
  | Rval ws => contradiction
  | Rerr e' => exact ⟨e',rfl,this⟩

/-- Extra clock passes through a run that does not time out. -/
theorem cxMore {code env} {t t2 : bvlSem.state κ φ} {r c}
    (h : bvlSem.evaluate (code,env,{t with clock := c}) = (r,t2))
    (ne : r ≠ .Rerr (.Rabort .Rtimeout_error)) (k : Nat) :
    bvlSem.evaluate (code,env,{t with clock := c+k}) = (r,{t2 with clock := t2.clock+k}) :=
  bvlProps.evaluate_add_clock _ _ _ _ _ ⟨h,ne⟩ k

/-- A run with a value, prepared for a continuation that needs `k` more ticks. -/
theorem cxRuns.val {m f c code env vs s2} {t : bvlSem.state κ φ}
    (h : cxRuns (κ := κ) (φ := φ) m f t c code env (.Rval vs) s2) :
    ∃ ck ws t2 f2, (∀ k, bvlSem.evaluate (code,env,{t with clock := c+(ck+k)}) =
        (.Rval ws,{t2 with clock := s2.clock+k})) ∧
      LIST_REL (v_rel m f2 t2.refs t2.code) vs ws ∧ state_rel f2 s2 t2 ∧
      cxStep f t.refs t.code f2 t2.refs t2.code ∧ cxOk s2 ∧ s2.max_app = m := by
  obtain ⟨ck,r,t2,f2,he,hr⟩ := h
  obtain ⟨ws,rfl,hv⟩ := hr.val
  refine ⟨ck,ws,t2,f2,?_,hv,hr.st,hr.step,hr.ok,hr.max⟩
  intro k
  rw [← Nat.add_assoc,hr.clock]
  exact cxMore he (by simp) k

theorem cxSing {x : bvl.exp} {env : List B} {t t2 : bvlSem.state κ φ} {ws}
    (h : bvlSem.evaluate ([x],env,t) = (.Rval ws,t2)) : ∃ w, ws = [w] :=
  bvlProps.evaluate_SING _ _ _ _ _ h

theorem cxCompSing (m : Nat) (x : exp) (a : clos_to_bvl.Aux.Code) :
    compile_exps m [x] a = ([(compile_exp_sing m x a).1],(compile_exp_sing m x a).2) := by
  rw [compile_exps]

theorem cxCompOld {α : Type} {m xs a} {c : Code α} (h : code_installed (compile_exps m xs a).2 c) :
    code_installed a c := compile_exps_IMP_code_installed _ _ _ _ _ _ ⟨rfl,h⟩

theorem cxClosClock {s : closSem.state κ φ} {t f} (x : Nat) (h : state_rel f s t) :
    state_rel f {s with clock := x} t := h

theorem cxBvlClock {s : closSem.state κ φ} {t f} (x : Nat) (h : state_rel f s t) :
    state_rel f s {t with clock := x} := h
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ}

theorem cxRange (f : fmap Nat Nat) (j : Nat) : j ∈ FRANGE f ↔ ∃ i, FLOOKUP f i = some j := by
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨v,hv⟩ := (_root_.Aux.FDOM_iff ..).mp hi
    rw [_root_.Aux.FAPPLY_of_look _ _ _ hv] at e
    exact ⟨i,by rw [← e]; exact hv⟩
  · rintro ⟨i,h⟩; exact inRange h

theorem cxLook {α : Type} (g : fmap Nat α) (p : Nat) (v : α) (i : Nat) :
    FLOOKUP (FUPDATE g (p,v)) i = if i = p then some v else FLOOKUP g i := by
  by_cases h : i = p <;> simp [FLOOKUP,FUPDATE,h]

theorem cxGrow (h : state_rel f s t) (p q : Nat) (y : bvlSem.ref B)
    (hp : p ∉ FDOM s.refs) (hq : q ∉ FDOM t.refs) :
    cxStep f t.refs t.code (FUPDATE f (p,q)) (FUPDATE t.refs (q,y)) t.code := by
  have hd := h.2.2.2.2.2.1
  refine ⟨?_,?_,cxRefl _⟩
  · intro i j e
    have ne : i ≠ p := by
      rintro rfl
      exact hp (by rw [← hd]; exact (_root_.Aux.FDOM_iff ..).mpr ⟨j,e⟩)
    rw [cxLook,if_neg ne]; exact e
  · intro a v ha e
    have ne : a ≠ q := by rintro rfl; exact hq ((_root_.Aux.FDOM_iff ..).mpr ⟨v,e⟩)
    constructor
    · rw [cxRange] at ha ⊢
      rintro ⟨i,hi⟩
      rw [cxLook] at hi
      split at hi
      · cases hi; exact ne rfl
      · exact ha ⟨i,hi⟩
    · rw [cxLook,if_neg ne]; exact e

theorem cxAlloc (h : state_rel f s t) (p q : Nat) (x : closSem.ref C) (y : bvlSem.ref B)
    (hp : p ∉ FDOM s.refs) (hq : q ∉ FDOM t.refs)
    (hr : clos_to_bvlProof.ref_rel (v_rel s.max_app f t.refs t.code) x y)
    (hb : ∀ bs, y ≠ .ByteArray True bs) :
    state_rel (FUPDATE f (p,q)) {s with refs := FUPDATE s.refs (p,x)}
      {t with refs := FUPDATE t.refs (q,y)} := by
  have hs := cxGrow h p q y hp hq
  obtain ⟨ff,gl,gt,inj,byts,dom,ran,look,rest⟩ := h
  have old {i j} (e : FLOOKUP f i = some j) : j ≠ q := by
    rintro rfl; exact hq (ran _ (inRange e))
  have one {i j k} (e : FLOOKUP f i = some k) (e' : FLOOKUP f j = some k) : i = j :=
    inj.2 i j ((_root_.Aux.FDOM_iff ..).mpr ⟨_,e⟩) ((_root_.Aux.FDOM_iff ..).mpr ⟨_,e'⟩)
      ((_root_.Aux.FAPPLY_of_look _ _ _ e).trans (_root_.Aux.FAPPLY_of_look _ _ _ e').symm)
  refine ⟨ff,liftList (fun a b e => ?_) gl,gt,⟨fun i hi => ⟨i,hi,rfl⟩,?_⟩,?_,?_,?_,?_,rest⟩
  · cases a <;> cases b <;> simp only [OPTREL] at * <;> try contradiction
    exact hs.v e
  · intro i j hi hj e
    obtain ⟨a,ha⟩ := (_root_.Aux.FDOM_iff ..).mp hi
    obtain ⟨b,hb⟩ := (_root_.Aux.FDOM_iff ..).mp hj
    rw [_root_.Aux.FAPPLY_of_look _ _ _ ha,_root_.Aux.FAPPLY_of_look _ _ _ hb] at e
    subst b
    change FLOOKUP _ _ = _ at ha hb
    rw [cxLook] at ha hb
    split at ha <;> split at hb
    · simp_all
    · cases ha; exact False.elim (old hb rfl)
    · cases hb; exact False.elim (old ha rfl)
    · exact one ha hb
  · intro i j bs e
    rw [cxLook] at e
    change FLOOKUP (FUPDATE t.refs (q,y)) j ≠ _
    split at e
    · cases e
      rw [cxLook,if_pos rfl]
      simpa using hb bs
    · rw [cxLook,if_neg (old e)]
      exact byts _ _ _ e
  · apply _root_.Aux.set_ext
    intro i
    have := congrFun dom i
    by_cases e : i = p <;> simp_all [FDOM,FUPDATE]
  · intro j hj
    obtain ⟨i,e⟩ := (cxRange ..).mp hj
    rw [cxLook] at e
    split at e
    · cases e; exact (_root_.Aux.FDOM_iff ..).mpr ⟨y,by change FLOOKUP _ _ = _; rw [cxLook,if_pos rfl]⟩
    · exact domUpd _ _ _ _ (ran _ (inRange e))
  · intro i a e
    change FLOOKUP (FUPDATE s.refs (p,x)) i = _ at e
    change ∃ b j, FLOOKUP (FUPDATE f (p,q)) i = some j ∧ FLOOKUP (FUPDATE t.refs (q,y)) j = some b ∧
      clos_to_bvlProof.ref_rel _ a b
    rw [cxLook] at e
    split at e
    · rename_i ei
      cases e
      exact ⟨y,q,by rw [cxLook,if_pos ei],by rw [cxLook,if_pos rfl],hs.ref hr⟩
    · rename_i ne
      obtain ⟨b,j,hj,hb',hrel⟩ := look i a e
      exact ⟨b,j,by rw [cxLook,if_neg ne]; exact hj,by rw [cxLook,if_neg (old hj)]; exact hb',hs.ref hrel⟩

/-- Outcome of a target operation that matches the source result. -/
def cxOut (f : fmap Nat Nat) (s : closSem.state κ φ) (t : bvlSem.state κ φ)
    (r : semanticPrimitives.result (B × bvlSem.state κ φ) B) (v : C) (s' : closSem.state κ φ) : Prop :=
  ∃ w t' f', r = .Rval (w,t') ∧ v_rel s.max_app f' t'.refs t'.code v w ∧ state_rel f' s' t' ∧
    cxStep f t.refs t.code f' t'.refs t'.code

theorem cxWrite (h : state_rel f s t) {p q : Nat} {v0 v : closSem.ref C} {v' : bvlSem.ref B}
    (hf : FLOOKUP f p = some q) (h0 : FLOOKUP s.refs p = some v0)
    (hr : clos_to_bvlProof.ref_rel (v_rel s.max_app f t.refs t.code) v v')
    (hb : ∀ bs, v' ≠ .ByteArray True bs) :
    cxOut f s t (.Rval (bvlSem.Unit,{t with refs := FUPDATE t.refs (q,v')})) closSem.Unit
      {s with refs := FUPDATE s.refs (p,v)} :=
  ⟨_,_,f,rfl,relUnit,state_rel_UPDATE_REF _ _ _ _ _ _ _ _ ⟨h,hf,h0,hr,hb⟩,
    fun _ _ e => e,fun a b ha e => upd _ (.inr (inRange hf)) a b ha e,cxRefl _⟩

theorem cxNew (h : state_rel f s t) (b : Prop) {x : closSem.ref C} {y : bvlSem.ref B}
    (hr : clos_to_bvlProof.ref_rel (v_rel s.max_app f t.refs t.code) x y)
    (hb : ∀ bs, y ≠ .ByteArray True bs) (p q : Nat) (hp : p ∉ FDOM s.refs) (hq : q ∉ FDOM t.refs) :
    cxOut f s t (.Rval (bvlSem.RefPtr b q,{t with refs := FUPDATE t.refs (q,y)})) (closSem.RefPtr b p)
      {s with refs := FUPDATE s.refs (p,x)} :=
  ⟨_,_,FUPDATE f (p,q),rfl,.ptr _ (by rw [cxLook,if_pos rfl]),cxAlloc h p q x y hp hq hr hb,
    cxGrow h p q y hp hq⟩

theorem cxFreshC (r : fmap Nat (closSem.ref C)) : LEAST (fun n => ¬ n ∈ FDOM r) ∉ FDOM r := by
  apply (_root_.Aux.LEAST_spec (fun n => ¬ n ∈ FDOM r) ?_).1
  obtain ⟨l,hl⟩ := r.finite
  have hb : ∀ k ∈ l, k ≤ l.sum := by
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k hk
      rw [List.sum_cons]
      rcases List.mem_cons.mp hk with rfl|hk
      · omega
      · have := ih k hk; omega
  exact ⟨l.sum+1,fun he => Nat.not_succ_le_self _ (hb _ (hl _ he))⟩

theorem cxBytes (h : state_rel f s t) (bs : List word8) (q : Nat) (hq : q ∉ FDOM t.refs) :
    cxOut f s t (.Rval (bvlSem.RefPtr True q,{t with refs := FUPDATE t.refs (q,.ByteArray True bs)}))
      (closSem.ByteVector bs) s :=
  ⟨_,_,f,rfl,.bytes (by rw [cxLook,if_pos rfl]) (fun he => hq (h.2.2.2.2.2.2.1 q he)),
    state_rel_NEW_REF _ _ _ _ _ ⟨h,hq⟩,fun _ _ e => e,fun a b ha e => upd _ (.inl hq) a b ha e,cxRefl _⟩

theorem cxChoice {α : Type} {P : α → Prop} {x : α} (h : P x) (u : ∀ y, P y → y = x) :
    option_some P = some x := by
  have : ∃ z, P z := ⟨x,h⟩
  rw [option_some,dif_pos this]
  exact congrArg some (u _ (Classical.epsilon_spec this))

theorem cxNums {m f r} {c : bvlSem.Code} {ns : List Nat} {ys}
    (h : LIST_REL (v_rel m f r c) (MAP (fun n : Nat => closSem.Number (n : Int)) ns) ys) :
    ys = MAP (fun n : Nat => bvlSem.Number (n : Int)) ns := by
  induction ns generalizing ys with
  | nil => exact nilR h
  | cons n ns ih =>
    obtain ⟨y,zs,rfl,hy,hz⟩ := unconsR h
    rw [relNum hy,ih hz]; rfl

theorem cxVecs {m f r} {c : bvlSem.Code} {ws : List (List word8)} {ys}
    (h : LIST_REL (v_rel m f r c) (MAP closSem.ByteVector ws) ys) :
    ∃ ps : List Nat, ys = ps.map (bvlSem.RefPtr True) ∧
      ps.map (FLOOKUP r) = ws.map (some ∘ bvlSem.ByteArray True) := by
  induction ws generalizing ys with
  | nil => exact ⟨[],nilR h,rfl⟩
  | cons n ns ih =>
    obtain ⟨y,zs,rfl,hy,hz⟩ := unconsR h
    obtain ⟨p,rfl,hp⟩ := relBytes hy
    obtain ⟨ps,rfl,hps⟩ := ih hz
    exact ⟨p::ps,rfl,by simp [hp,hps]⟩

theorem cxView {m f r} {c : bvlSem.Code} {x y xs} (h : v_rel m f r c x y)
    (e : closSem.v_to_list x = some xs) :
    ∃ ys, bvlSem.v_to_list y = some ys ∧ LIST_REL (v_rel m f r c) xs ys := by
  have := viewList h
  rw [e] at this
  cases hy : bvlSem.v_to_list y <;> simp only [hy,OPTREL] at this
  exact ⟨_,rfl,this⟩

theorem cxDrop {α β : Type} {R : α → β → Prop} {xs ys} (h : LIST_REL R xs ys) (k : Nat) :
    LIST_REL R (DROP k xs) (DROP k ys) := by
  have := sliceR h xs.length k
  have e1 : TAKE xs.length (DROP k xs) = DROP k xs := List.take_of_length_le (by simp [DROP])
  have e2 : TAKE xs.length (DROP k ys) = DROP k ys :=
    List.take_of_length_le (by simp [DROP,listLen h])
  rwa [e1,e2] at this

theorem cxCopyNew {α β : Type} {R : α → β → Prop} {xs ys zs} {o n : Int} (h : LIST_REL R xs ys)
    (e : semanticPrimitives.copy_array (xs,o) n none = some zs) :
    ∃ ws, semanticPrimitives.copy_array (ys,o) n none = some ws ∧ LIST_REL R zs ws := by
  simp only [semanticPrimitives.copy_array,LENGTH,listLen h] at e ⊢
  split at e <;> try contradiction
  rename_i hh
  cases e
  rw [if_neg hh]
  exact ⟨_,rfl,sliceR h _ _⟩

theorem cxCopyOld {α β : Type} {R : α → β → Prop} {xs ys us vs zs} {o n d : Int} (h : LIST_REL R xs ys)
    (k : LIST_REL R us vs)
    (e : semanticPrimitives.copy_array (xs,o) n (some (us,d)) = some zs) :
    ∃ ws, semanticPrimitives.copy_array (ys,o) n (some (vs,d)) = some ws ∧ LIST_REL R zs ws := by
  simp only [semanticPrimitives.copy_array,LENGTH,listLen h,listLen k] at e ⊢
  split at e <;> try contradiction
  rename_i hh
  split at e <;> try contradiction
  rename_i hk
  cases e
  rw [if_neg hh,if_neg hk]
  exact ⟨_,rfl,appendR (appendR (sliceR k _ 0) (sliceR h _ _)) (cxDrop k _)⟩
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ}

theorem cxEq {r r' v s'} (e : r = r') (h : cxOut f s t r' v s') : cxOut f s t r v s' := e ▸ h

theorem cxRep {α β : Type} {R : α → β → Prop} {x y} (h : R x y) (n : Nat) :
    LIST_REL R (REPLICATE n x) (REPLICATE n y) := by
  rw [_root_.Aux.REPLICATE_eq,_root_.Aux.REPLICATE_eq]
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨h,ih⟩

theorem cxOld {op : closLang.op} {ys v s'} (_ : state_rel f s t)
    (h : appMatch f s t op ys v s') :
    cxOut f s t (bvlSem.do_app (compile_op op) ys t) v s' := by
  obtain ⟨w,t',e,hv,hs',hr,hc⟩ := h
  refine ⟨w,t',f,e,?_,hs',?_⟩
  · rw [← hr,← hc]; exact hv
  · rw [← hr,← hc]; exact cxStep.refl ..

theorem cxBoolEq {m f r} {c : bvlSem.Code} {x y} (h : v_rel m f r c x y) (b : Prop) :
    (y = bvlSem.Boolv b) = (x = closSem.Boolv b) :=
  propext ⟨fun e => (v_rel_Boolv m f r c b x y).2.mp (e ▸ h),
    fun e => (v_rel_Boolv m f r c b x y).1.mp (e ▸ h)⟩

theorem cxNumInj {ns ms : List Nat}
    (h : MAP (fun n : Nat => bvlSem.Number (n : Int)) ns = MAP (fun n : Nat => bvlSem.Number (n : Int)) ms) :
    ns = ms := by
  induction ns generalizing ms with
  | nil => cases ms <;> simp_all [MAP]
  | cons n ns ih =>
    cases ms with
    | nil => simp [MAP] at h
    | cons m ms =>
      simp only [MAP,List.map_cons,List.cons.injEq] at h
      have e : n = m := by have := h.1; injection this with this; exact Int.ofNat.inj this
      rw [e,ih h.2]

theorem cxVecInj {ws us : List (List word8)}
    (h : ws.map (some ∘ bvlSem.ByteArray (α := B) True) = us.map (some ∘ bvlSem.ByteArray True)) : ws = us := by
  induction ws generalizing us with
  | nil => cases us <;> simp_all
  | cons n ns ih =>
    cases us with
    | nil => simp at h
    | cons m ms =>
      simp only [List.map_cons,List.cons.injEq,Function.comp] at h
      have e : n = m := by have := h.1; injection this with this; injection this
      rw [e,ih h.2]

theorem cxPtrInj {ns ms : List Nat} (h : ns.map (bvlSem.RefPtr True) = ms.map (bvlSem.RefPtr True)) :
    ns = ms := by
  induction ns generalizing ms with
  | nil => cases ms <;> simp_all
  | cons n ns ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      simp only [List.map_cons,List.cons.injEq] at h
      have e : n = m := by have := h.1; injection this
      rw [e,ih h.2]

theorem cxSomeSpec {α : Type} {P : α → Prop} {x : α} (h : option_some P = some x) : P x := by
  unfold option_some at h
  split at h
  · rename_i hp; cases h; exact Classical.epsilon_spec hp
  · contradiction

theorem cxRefOp {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .Ref) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .Ref) ys t) v s' := by
  simp only [closSem.do_app] at he
  cases he
  exact cxNew hs True (x := .ValueArray xs) (y := .ValueArray ys) h (by simp) _ _ (cxFreshC _) (freshKey _)

theorem cxRefArray {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .RefArray) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .RefArray) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  simp only [consNum] at h
  obtain ⟨_,rfl,h⟩ := h
  obtain ⟨y,_,rfl,hy,hz⟩ := unconsR h
  rw [nilR hz]
  split at he <;> try contradiction
  rename_i hn
  cases he
  refine cxEq (by simp only [bvlSem.do_app]; exact if_pos hn)
    (cxNew hs True (x := .ValueArray _) (y := .ValueArray (REPLICATE _ y)) (cxRep hy _) (by simp) _ _ (cxFreshC _) (freshKey _))

theorem cxRefByte {b xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp (.RefByte b)) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp (.RefByte b)) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  simp only [consNum,relNilEq] at h
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  split at he <;> try contradiction
  rename_i hb
  split at he <;> try contradiction
  rename_i hn
  cases he
  refine cxEq (by simp only [bvlSem.do_app]; exact (if_neg hb).trans (if_pos hn))
    (cxNew hs True (x := .ByteArray _) (y := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp) _ _ (cxFreshC _) (freshKey _))

theorem cxUpdate {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .Update) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .Update) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
  obtain ⟨q,rfl,hq⟩ := relPtr hp
  simp only [consNum] at h
  obtain ⟨_,rfl,h⟩ := h
  obtain ⟨y,_,rfl,hy,hz⟩ := unconsR h
  rw [nilR hz]
  split at he <;> try contradiction
  rename_i vs hv
  obtain ⟨l,ht,hr⟩ := arrayLookup hs hq hv
  split at he <;> try contradiction
  rename_i hn
  cases he
  refine cxEq (by simp only [bvlSem.do_app,ht,LENGTH,← listLen hr]; exact if_pos hn)
    (cxWrite hs hq hv (v' := .ValueArray (LUPDATE y _ l)) (updateR hr hy _) (by simp))

theorem cxUpdateByte {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .UpdateByte) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .UpdateByte) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
  obtain ⟨q,rfl,hq⟩ := relPtr hp
  simp only [consNum,relNilEq] at h
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  split at he <;> try contradiction
  rename_i vs hv
  have ht := bytesLookup hs hq hv
  split at he <;> try contradiction
  rename_i hn
  cases he
  refine cxEq (by simp only [bvlSem.do_app,ht]; exact if_pos hn)
    (cxWrite hs hq hv (v' := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp))

theorem cxUpdateBit {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .UpdateBit) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .UpdateBit) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
  obtain ⟨q,rfl,hq⟩ := relPtr hp
  simp only [consNum] at h
  obtain ⟨_,rfl,h⟩ := h
  obtain ⟨y,_,rfl,hy,hz⟩ := unconsR h
  rw [nilR hz]
  split at he <;> try contradiction
  rename_i vs hv
  have ht := bytesLookup hs hq hv
  split at he <;> try contradiction
  rename_i hn
  cases he
  refine cxEq (by simp only [bvlSem.do_app,ht,cxBoolEq hy]; exact if_pos hn)
    (cxWrite hs hq hv (v' := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp))

theorem cxXorByte {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .XorByte) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .XorByte) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
  obtain ⟨q,rfl,hq⟩ := relPtr hp
  obtain ⟨_,_,rfl,hy,hz⟩ := unconsR h
  obtain ⟨p,rfl,hp⟩ := relBytes hy
  rw [nilR hz]
  split at he <;> try contradiction
  rename_i vs hv
  have ht := bytesLookup hs hq hv
  split at he <;> try contradiction
  rename_i hn
  cases he
  refine cxEq (by simp only [bvlSem.do_app,ht,hp,hn])
    (cxWrite hs hq hv (v' := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp))

theorem cxFlat {α : Type} (ws : List (List α)) : FLAT ws = ws.flatten := by
  induction ws with
  | nil => rfl
  | cons a l ih => rw [FLAT,ih]; rfl

theorem cxConcat {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .ConcatByteVec) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .ConcatByteVec) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  obtain ⟨y,_,rfl,hy,hz⟩ := unconsR h
  rw [nilR hz]
  split at he <;> try contradiction
  rename_i ws hw
  cases he
  have hs1 := cxSomeSpec (P := fun wss => closSem.v_to_list _ = some (MAP closSem.ByteVector wss)) hw
  obtain ⟨zs,hv,hr⟩ := cxView hy hs1
  obtain ⟨ps,rfl,hps⟩ := cxVecs hr
  have ho : option_some (fun wss : List (List word8) => ∃ ps : List Nat,
      bvlSem.v_to_list y = some (ps.map (bvlSem.RefPtr True)) ∧
      ps.map (FLOOKUP t.refs) = wss.map (some ∘ bvlSem.ByteArray True)) = some ws := by
    apply cxChoice ⟨ps,hv,hps⟩
    rintro us ⟨qs,hq,hu⟩
    rw [hv] at hq
    rw [← cxPtrInj (Option.some.inj hq),hps] at hu
    exact (cxVecInj hu).symm
  refine cxEq (by simp only [bvlSem.do_app]; rw [ho,cxFlat]) (cxBytes hs _ _ (freshKey _))

theorem cxFromList {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp .FromListByte) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp .FromListByte) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh; cases hh
  obtain ⟨y,_,rfl,hy,hz⟩ := unconsR h
  rw [nilR hz]
  split at he <;> try contradiction
  rename_i ws hw
  cases he
  have hs1 := cxSomeSpec hw
  obtain ⟨zs,hv,hr⟩ := cxView hy hs1.1
  have := cxNums hr
  subst this
  have ho : option_some (fun ns : List Nat =>
      bvlSem.v_to_list y = some (MAP (fun n : Nat => bvlSem.Number (n : Int)) ns) ∧ EVERY (fun n => n < 256) ns)
      = some ws := by
    apply cxChoice ⟨hv,hs1.2⟩
    rintro us ⟨hu,_⟩
    rw [hv] at hu
    exact (cxNumInj (Option.some.inj hu)).symm
  refine cxEq (by simp only [bvlSem.do_app]; rw [ho]) (cxBytes hs _ _ (freshKey _))

theorem cxCopyByte {b xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp (.CopyByte b)) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp (.CopyByte b)) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨q,rfl,hq⟩ := relBytes hp
    simp only [consNum] at h
    obtain ⟨_,rfl,_,rfl,h⟩ := h
    obtain ⟨_,_,rfl,hd,h2⟩ := unconsR h; clear h; have h := h2
    obtain ⟨p,rfl,hp⟩ := relPtr hd
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i vs hv
    have ht := bytesLookup hs hp hv
    split at he <;> try contradiction
    rename_i hn
    cases he
    refine cxEq (by simp only [bvlSem.do_app,ht,hq,hn]; exact if_neg hb)
      (cxWrite hs hp hv (v' := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp))
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨q,rfl,hq⟩ := relPtr hp
    simp only [consNum] at h
    obtain ⟨_,rfl,_,rfl,h⟩ := h
    obtain ⟨_,_,rfl,hd,h2⟩ := unconsR h; clear h; have h := h2
    obtain ⟨p,rfl,hp⟩ := relPtr hd
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hu hv
    have ht := bytesLookup hs hp hv
    have hq := bytesLookup hs hq hu
    split at he <;> try contradiction
    rename_i hn
    cases he
    refine cxEq (by simp only [bvlSem.do_app,ht,hq,hn]; exact if_neg hb)
      (cxWrite hs hp hv (v' := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp))
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨q,rfl,hq⟩ := relBytes hp
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hn
    cases he
    refine cxEq (by simp only [bvlSem.do_app,hq,hn]; exact if_pos hb) (cxBytes hs _ _ (freshKey _))
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨q,rfl,hq⟩ := relPtr hp
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hu
    have hq := bytesLookup hs hq hu
    split at he <;> try contradiction
    rename_i hn
    cases he
    refine cxEq (by simp only [bvlSem.do_app,hq,hn]; exact if_pos hb) (cxBytes hs _ _ (freshKey _))

theorem cxCopyWord {b xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.MemOp (.CopyWord b)) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.MemOp (.CopyWord b)) ys t) v s' := by
  have zero {xs ys} (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys) :
      cxOut f s t (.Rval (bvlSem.Block 0 ys,t)) (closSem.Block 0 xs) s :=
    ⟨_,_,f,rfl,(blockIff ..).mpr ⟨ys,rfl,h⟩,hs,cxStep.refl ..⟩
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨l,rfl,hl⟩ := (blockIff ..).mp hp
    simp only [consNum] at h
    obtain ⟨_,rfl,_,rfl,h⟩ := h
    obtain ⟨_,_,rfl,hd,h2⟩ := unconsR h; clear h; have h := h2
    obtain ⟨p,rfl,hp⟩ := relPtr hd
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i vs hv
    obtain ⟨k,ht,hk⟩ := arrayLookup hs hp hv
    split at he <;> try contradiction
    rename_i hn
    cases he
    obtain ⟨ws,hn,hw⟩ := cxCopyOld hl hk hn
    refine cxEq (by simp only [bvlSem.do_app,ht,hn]; exact if_neg hb)
      (cxWrite hs hp hv (v' := .ValueArray _) hw (by simp))
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨q,rfl,hq⟩ := relPtr hp
    simp only [consNum] at h
    obtain ⟨_,rfl,_,rfl,h⟩ := h
    obtain ⟨_,_,rfl,hd,h2⟩ := unconsR h; clear h; have h := h2
    obtain ⟨p,rfl,hp⟩ := relPtr hd
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hu hv
    obtain ⟨k,ht,hk⟩ := arrayLookup hs hp hv
    obtain ⟨l,hq,hl⟩ := arrayLookup hs hq hu
    split at he <;> try contradiction
    rename_i hn
    cases he
    obtain ⟨ws,hn,hw⟩ := cxCopyOld hl hk hn
    refine cxEq (by simp only [bvlSem.do_app,ht,hq,hn]; exact if_neg hb)
      (cxWrite hs hp hv (v' := .ValueArray _) hw (by simp))
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨l,rfl,hl⟩ := (blockIff ..).mp hp
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hn
    cases he
    obtain ⟨ws,hn,hw⟩ := cxCopyNew hl hn
    refine cxEq (by simp only [bvlSem.do_app,hn]; exact if_pos hb) (zero hw)
  · rename_i hh; cases hh
    obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
    obtain ⟨q,rfl,hq⟩ := relPtr hp
    simp only [consNum,relNilEq] at h
    obtain ⟨_,rfl,_,rfl,rfl⟩ := h
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hu
    obtain ⟨l,hq,hl⟩ := arrayLookup hs hq hu
    split at he <;> try contradiction
    rename_i hn
    cases he
    obtain ⟨ws,hn,hw⟩ := cxCopyNew hl hn
    refine cxEq (by simp only [bvlSem.do_app,hq,hn]; exact if_pos hb) (zero hw)

theorem cxFFI {n xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.FFI n) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.FFI n) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  obtain ⟨_,_,rfl,hp,h1⟩ := unconsR h; clear h; have h := h1
  obtain ⟨q,rfl,hq⟩ := relBytes hp
  obtain ⟨_,_,rfl,hd,h2⟩ := unconsR h; clear h; have h := h2
  obtain ⟨p,rfl,hp⟩ := relPtr hd
  rw [nilR h]
  split at he <;> try contradiction
  rename_i vs hv
  have ht := bytesLookup hs hp hv
  split at he <;> try contradiction
  rename_i fi ws' hn
  cases he
  have hf : t.ffi = s.ffi := hs.1.symm
  obtain ⟨w,t',f',e,hw,hs',st⟩ := cxWrite hs hp hv (v := .ByteArray _) (v' := .ByteArray False _) ⟨fun h => h,rfl⟩ (by simp)
  cases e
  refine ⟨_,{t with refs := FUPDATE t.refs (p,.ByteArray False ws'), ffi := fi},f',?_,hw,⟨rfl,hs'.2⟩,st⟩
  simp only [bvlSem.do_app,ht,hq,hf,hn]
  exact if_neg (by simp)

theorem cxThunkOp {o xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.ThunkOp o) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (.ThunkOp o) ys t) v s' := by
  have bad {m x y} (h : v_rel s.max_app f t.refs t.code x y) (hb : ¬ closSem.bad_thunk_update m x s.refs) :
      ¬ bvlSem.bad_thunk_update m y t.refs := by
    rintro ⟨hm,hd⟩
    apply hd
    apply rel_dest_thunk_NotThunk f s t x y ⟨hs,h,?_⟩
    exact Classical.byContradiction fun hc => hb ⟨hm,hc⟩
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  · obtain ⟨y,_,rfl,hy,h3⟩ := unconsR h; clear h; have h := h3
    rw [nilR h]
    split at he <;> try contradiction
    rename_i hn
    cases he
    refine cxEq (by simp only [bvlSem.do_app]; exact if_neg (bad hy hn))
      (cxNew hs False (x := .Thunk _ _) (y := .Thunk _ y) ⟨rfl,hy⟩ (by simp) _ _ (cxFreshC _) (freshKey _))
  · obtain ⟨_,_,rfl,hd,h2⟩ := unconsR h; clear h; have h := h2
    obtain ⟨p,rfl,hp⟩ := relPtr hd
    obtain ⟨y,_,rfl,hy,h3⟩ := unconsR h; clear h; have h := h3
    rw [nilR h]
    split at he <;> try contradiction
    rename_i hb
    split at he <;> try contradiction
    rename_i hn
    split at he <;> try contradiction
    rename_i hv
    cases he
    obtain ⟨a,ha,hr⟩ := state_rel_refs_lookup _ _ _ _ _ _ ⟨hs,hv,hp⟩
    cases a <;> simp only [clos_to_bvlProof.ref_rel] at hr <;> try contradiction
    obtain ⟨hm,_⟩ := hr
    subst hm
    refine cxEq (by simp only [bvlSem.do_app,ha]; exact (if_neg hb).trans (if_neg (bad hy hn)))
      (cxWrite hs hp hv (v' := .Thunk _ y) ⟨rfl,hy⟩ (by simp))

theorem cxConst {c xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app (.BlockOp (.Constant c)) xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (compile_const c) ys t) v s' := by
  simp only [closSem.do_app] at he
  split at he <;> try contradiction
  rename_i hh
  cases he
  cases hh
  rw [nilR h]
  by_cases h1 : ∃ i, c = .ConstInt i
  · obtain ⟨i,rfl⟩ := h1
    exact ⟨_,_,f,rfl,by simpa only [closSem.make_const] using .num i,hs,cxStep.refl ..⟩
  by_cases h2 : ∃ i, c = .ConstCons i []
  · obtain ⟨i,rfl⟩ := h2
    exact ⟨_,_,f,rfl,by simpa only [closSem.make_const] using (.block i .nil),hs,cxStep.refl ..⟩
  rw [clos_constantProof.compile_const_thm c ⟨fun i e => h1 ⟨i,e⟩,fun i e => h2 ⟨i,e⟩⟩,
    clos_constantProof.make_const_thm]
  obtain ⟨f2,hv,hst,hm,hd⟩ := do_build_const_thm (clos_constantProof.to_parts c) t _ _ f f s t
    ⟨(rfl : bvlSem.do_build_const (MAP clos_constantProof.update_tag (clos_constantProof.to_parts c)) t.refs = (_,_)),
      hs,(cxStep.refl f t.refs t.code).maps.1,(cxStep.refl f t.refs t.code).maps.2⟩
  exact ⟨_,_,f2,rfl,hv,hst,cxStep.of hm hd (cxRefl _)⟩

/-- Every operation other than installation is simulated by its compiled form. -/
theorem cxOp {op : closLang.op} {xs ys v s'} (hs : state_rel f s t)
    (h : LIST_REL (v_rel s.max_app f t.refs t.code) xs ys)
    (he : closSem.do_app op xs s = .Rval (v,s')) :
    cxOut f s t (bvlSem.do_app (compile_op op) ys t) v s' := by
  cases op with
  | Label | Install => simp [closSem.do_app] at he
  | FFI => exact cxFFI hs h he
  | ThunkOp => exact cxThunkOp hs h he
  | GlobOp => exact cxOld hs (globBody hs h he)
  | BlockOp o =>
    by_cases hc : ∃ c, o = .Constant c
    · obtain ⟨c,rfl⟩ := hc
      exact cxConst hs h he
    · exact cxOld hs (blockBody hs h (fun k e => hc ⟨k,e⟩) he)
  | WordOp | IntOp =>
    exact cxOld hs (do_app _ _ _ _ _ _ _ _ ⟨he,hs,h,by simp,by simp,by simp,by simp,by simp,by simp,
      by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩)
  | MemOp o =>
    cases o
    case Ref => exact cxRefOp hs h he
    case Update => exact cxUpdate hs h he
    case XorByte => exact cxXorByte hs h he
    case RefArray => exact cxRefArray hs h he
    case RefByte => exact cxRefByte hs h he
    case UpdateByte => exact cxUpdateByte hs h he
    case UpdateBit => exact cxUpdateBit hs h he
    case FromListByte => exact cxFromList hs h he
    case ConcatByteVec => exact cxConcat hs h he
    case CopyByte => exact cxCopyByte hs h he
    case CopyWord => exact cxCopyWord hs h he
    all_goals exact cxOld hs (memBody hs h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) he)
end

section
variable {α : Type} {m : Nat} {f : fmap Nat Nat} {r : Refs} {c : Code α}

theorem cxCl {fs : set Nat} {a : Env} {x : C} {y : B} (h : cl_rel m fs r c a x y) :
    ∃ k, get_num_args x = some k ∧ num_remaining_args x = some k ∧ k ≤ m ∧ k ≠ 0 ∧ add_args x [] = some x ∧
      ∀ args z, add_args x args = some z → num_remaining_args z = some (k - args.length) := by
  cases h with
  | closure p e ys hm hn =>
    refine ⟨_,rfl,rfl,hm,hn,rfl,?_⟩
    intro args z e; cases e; simp [num_remaining_args]
  | @single n x _ _ _ p e ys hm hn =>
    refine ⟨n,rfl,rfl,hm,hn,rfl,?_⟩
    intro args z e; cases e; simp [num_remaining_args,EL,HD]
  | group ps l r k env ys xs bs ex ep eb _ _ _ hk _ _ hi =>
    subst xs bs
    simp only [List.length_map] at hk
    have hn := (_root_.Aux.EVERY_iff ..).mp hi ps[k] (List.getElem_mem _)
    have he : EL k (ps.map Prod.fst) = ps[k].1 := by rw [el _ _ (by simpa),List.getElem_map]
    refine ⟨ps[k].1.1,by rw [get_num_args,he],by rw [num_remaining_args,he]; rfl,hn.1,hn.2.1,rfl,?_⟩
    intro args z e; cases e; simp [num_remaining_args,he]

theorem cxBody {fs : set Nat} {a : Env} {x : C} {y : B} {loc args b e rest}
    (h : cl_rel m fs r c a x y) (hd : dest_closure' loc x args = some (closSem.Full_app b e rest)) :
    every_Fn_SOME [b] ∧ every_Fn_vs_SOME [b] := by
  cases h with
  | closure p e ys _ _ h3 h4 =>
    simp only [dest_closure'] at hd
    split at hd <;> try contradiction
    split at hd <;> cases hd
    exact ⟨h3,h4⟩
  | single p e ys _ _ h3 h4 =>
    simp only [dest_closure',EL,HD] at hd
    split at hd <;> try contradiction
    split at hd <;> cases hd
    exact ⟨h3,h4⟩
  | group ps l r k env ys xs bs ex ep eb _ _ _ hk h3 h4 hi =>
    generalize hx : EL k xs = z at *
    obtain ⟨n,q⟩ := z
    simp only [dest_closure',hx] at hd
    split at hd <;> try contradiction
    split at hd <;> cases hd
    have mem : b ∈ xs.map Prod.snd := by
      rw [el _ _ hk] at hx
      exact List.mem_map.mpr ⟨_,List.getElem_mem hk,by rw [hx]⟩
    exact ⟨(_root_.Aux.EVERY_iff ..).mp ((every_Fn_SOME_EVERY _).mp h3) _ mem,
      (_root_.Aux.EVERY_iff ..).mp ((every_Fn_vs_SOME_EVERY _).mp h4) _ mem⟩

theorem cxDecomp {x : C} {y : B} {n : Nat} (h : v_rel m f r c x y) (hn : num_remaining_args x = some n) :
    ∃ cl cl' k args ys env vs, LIST_REL (v_rel m f r c) args ys ∧ LIST_REL (v_rel m f r c) env vs ∧
      cl_rel m (FRANGE f) r c (env,vs) cl cl' ∧ v_rel m f r c cl cl' ∧ get_num_args cl = some k ∧
      add_args cl args = some x ∧ args.length < k ∧ n = k - args.length ∧ k ≤ m ∧
      unpack_closure y (ys,k-1,cl') ∧
      ((args = [] ∧ x = cl ∧ y = cl') ∨ (args ≠ [] ∧
        y = bvlSem.Block partial_app_tag (.CodePtr (partial_app_fn_location m (k-1) (ys.length-1)) ::
          .Number (Int.ofNat (k-1-args.length)) :: cl' :: ys) ∧
        ∃ md, sptree.lookup (partial_app_fn_location m (k-1) (ys.length-1)) c =
          some (k-args.length+1,generate_partial_app_closure_fn (k-1) (ys.length-1),md))) := by
  have vcl {env vs cl cl'} (he : LIST_REL (v_rel m f r c) env vs)
      (hc : cl_rel m (FRANGE f) r c (env,vs) cl cl') : v_rel m f r c cl cl' := by
    obtain ⟨_,p,k,ys,rfl,_⟩ := clShape hc
    exact .closure (vsIff.mpr he) hc
  cases h with
  | @closure env vs _ p i ys hv hc =>
    obtain ⟨k,h1,h2,h3,h4,h5,h6⟩ := cxCl hc
    obtain ⟨_,p',k',ys',he,h1',_⟩ := clShape hc
    rw [h1] at h1'; cases h1'
    rw [hn] at h2; cases h2
    have hu : unpack_closure (bvlSem.Block closure_tag (.CodePtr p'::.Number (Int.ofNat (n-1))::ys'))
        ([],n-1,bvlSem.Block closure_tag (.CodePtr p'::.Number (Int.ofNat (n-1))::ys')) := by
      have := unpack_closure.full p' ys' (n := Int.ofNat (n-1)) (Int.ofNat_nonneg _)
      rwa [numNat] at this
    refine ⟨x,_,n,[],[],env,vs,True.intro,vsIff.mp hv,hc,vcl (vsIff.mp hv) hc,h1,h5,by simp; omega,by simp,h3,?_,
      .inl ⟨rfl,rfl,rfl⟩⟩
    rw [he]; exact hu
  | @part env vs cl cl' _ k args ys hv ha hne hlt hl hadd hg hc =>
    obtain ⟨k',h1,h2,h3,h4,h5,h6⟩ := cxCl hc
    rw [hg] at h1; cases h1
    have hr := h6 _ _ hadd
    rw [hn] at hr; cases hr
    have len := listLen (vsIff.mp ha)
    have hu : unpack_closure (bvlSem.Block partial_app_tag
        (.CodePtr (partial_app_fn_location m (k-1) (ys.length-1)) :: .Number (Int.ofNat (k-1-args.length)) :: cl' :: ys))
          (ys,k-1,cl') := by
      have hy : ys ≠ [] := by rintro rfl; exact hne (List.eq_nil_of_length_eq_zero len)
      have := unpack_closure.part (partial_app_fn_location m (k-1) (ys.length-1)) cl' hy
        (n := Int.ofNat (k-1-args.length)) (Int.ofNat_nonneg _)
      rwa [numNat,show k-1-args.length+ys.length = k-1 by omega] at this
    exact ⟨cl,cl',k,args,ys,env,vs,vsIff.mp ha,vsIff.mp hv,hc,vcl (vsIff.mp hv) hc,hg,hadd,hlt,rfl,h3,hu,
      .inr ⟨hne,rfl,hl⟩⟩
  | _ => simp [num_remaining_args] at hn
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ}

theorem cxClock (s : bvlSem.state κ φ) : {s with clock := s.clock} = s := rfl

/-- A call with too few arguments enters the generic application code. -/
theorem cxUnder {m N n p tag : Nat} {args xs env : List B} {md} (s : bvlSem.state κ φ)
    (hN : N = args.length) (h0 : N ≠ 0) (hn : N ≤ n)
    (hg : sptree.lookup (generic_app_fn_location (N-1)) s.code = some (N+1,generate_generic_app m (N-1),md)) :
    let v := bvlSem.Block tag (.CodePtr p :: .Number (Int.ofNat n) :: xs)
    bvlSem.evaluate ([mk_cl_call (bvl.Var N) (GENLIST bvl.Var N)],args ++ [v] ++ env,s) =
      if s.clock < 1 then (.Rerr (.Rabort .Rtimeout_error),{s with clock := 0})
      else bvlSem.evaluate ([generate_generic_app m (N-1)],args++[v],bvlSem.dec_clock 1 s) := by
  intro v
  subst hN
  have ha := evaluate_simple_genlist_vars args (v::env) s (by simp only [LENGTH]; omega)
  have hc := evalTailVar args v env s
  have eenv : args ++ [v] ++ env = args ++ v::env := by simp
  rw [eenv]
  have he := evalElem hc (i := 1) (v := .Number (Int.ofNat n)) (by simp) rfl
  have hl : (GENLIST bvl.Var args.length).length = args.length := by simp [gen]
  have test : bvlSem.evaluate ([bvl.Op (.BlockOp (.EqualConst (.Int (Int.ofNat (args.length-1)))))
      [bvl.mk_elem_at (bvl.Var args.length) 1]],args ++ v::env,s) = (.Rval [bvlSem.Boolv False],s) := by
    apply evalOp he
    have : ¬ ((args.length-1 : Nat) : Int) = (n : Int) := by omega
    simp [bvlSem.do_app,this]
  simp only [mk_cl_call,hl]
  rw [evalIf test,if_neg (fun h => h)]
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,evalAppend ha hc]
  have find : bvlSem.find_code (some (generic_app_fn_location (args.length-1))) (args++[v]) s.code =
      some (args++[v],generate_generic_app m (args.length-1)) := by
    simp [bvlSem.find_code,hg]
  simp only [find]

theorem cxGeneric {n : Nat} (h : state_rel f s t) (hn : n < s.max_app) :
    ∃ md, sptree.lookup (generic_app_fn_location n) t.code = some (n+2,generate_generic_app s.max_app n,md) :=
  h.2.2.2.2.2.2.2.2.1.2.1 n hn

theorem cxPartial {i p : Nat} (h : state_rel f s t) (hn : i < s.max_app) (hp : p < i) :
    ∃ md, sptree.lookup (partial_app_fn_location s.max_app i p) t.code =
      some (i+1-p,generate_partial_app_closure_fn i p,md) :=
  h.2.2.2.2.2.2.2.2.1.2.2.1 i p ⟨hn,hp⟩

/-- Partial applications. -/
theorem cxPartApp {x z : C} {y : B} {args : List C} {ys : List B} {n : Nat} (hs : state_rel f s t)
    (hx : v_rel s.max_app f t.refs t.code x y) (ha : LIST_REL (v_rel s.max_app f t.refs t.code) args ys)
    (hn : num_remaining_args x = some n) (h0 : ys.length ≠ 0) (hlt : ys.length < n)
    (hz : add_args x args = some z) :
    ∃ w, v_rel s.max_app f t.refs t.code z w ∧ ∀ (env : List B) (k : Nat),
      bvlSem.evaluate ([mk_cl_call (bvl.Var ys.length) (GENLIST bvl.Var ys.length)],ys ++ [y] ++ env,
        {t with clock := k}) =
      if k < ys.length then (.Rerr (.Rabort .Rtimeout_error),{t with clock := 0})
      else (.Rval [w],{t with clock := k-ys.length}) := by
  obtain ⟨tag,ptr,rest,_,hy,hn0,_⟩ := v_rel_num_rem_args _ _ _ _ _ _ _ ⟨hx,hn⟩
  have hsub : Int.ofNat n - 1 = Int.ofNat (n-1) := (Int.ofNat_sub (by omega : 1 ≤ n)).symm
  rw [hsub] at hy
  obtain ⟨cl,cl',k,a0,y0,env0,vs0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩ := cxDecomp hx hn
  have l1 := listLen h1
  have l2 := listLen ha
  obtain ⟨md,hg⟩ := cxGeneric (n := ys.length-1) hs (by omega)
  obtain ⟨md',hp⟩ := cxPartial (i := k-1) (p := y0.length+(ys.length-1)) hs (by omega) (by omega)
  have hlim : s.max_app ≤ max_app_limit := hs.2.2.2.2.2.2.2.2.1.1
  have hglob := hs.2.2.1
  refine ⟨bvlSem.Block partial_app_tag (.CodePtr (partial_app_fn_location s.max_app (k-1) (y0.length+(ys.length-1))) ::
    .Number (Int.ofNat (k-1-(y0.length+ys.length))) :: cl' :: ys ++ y0),?_,?_⟩
  · have e1 : y0.length+(ys.length-1) = (ys++y0).length-1 := by simp; omega
    have e2 : k-1-(y0.length+ys.length) = k-1-(args++a0).length := by simp; omega
    rw [e1] at hp ⊢
    rw [e2]
    refine .part (vsIff.mpr h2) (vsIff.mpr (appendR ha h1)) ?_ ?_ ⟨md',?_⟩ ?_ h5 h3
    · intro e; have := congrArg List.length e
      simp only [List.length_append,List.length_nil] at this; omega
    · simp; omega
    · have e3 : k-1+1-((ys++y0).length-1) = k-(args++a0).length+1 := by
        clear e1 e2 hp
        simp only [List.length_append]; omega
      rw [hp,e3]
    · rw [add_args_append _ _ _ _ h6]; exact hz
  · intro env q
    have hu := cxUnder (m := s.max_app) (N := ys.length) (n := n-1) (p := ptr) (tag := tag) (args := ys)
      (xs := rest) (env := env) (md := md) {t with clock := q} rfl h0 (by omega)
      (by simpa [show ys.length-1+2 = ys.length+1 by omega] using hg)
    simp only [← hy] at hu
    rw [hu]
    have hgen := evaluate_generic_app_partial s.max_app (k-1) y0 (bvlSem.dec_clock 1 {t with clock := q}) ys y cl'
      ⟨(_root_.Aux.mem_domain ..).mpr ⟨_,hp⟩,by omega,hlim,by simp only [LENGTH]; omega,h0,hglob,h10⟩
    simp only [LENGTH] at hgen
    rw [hgen]
    simp only [bvlSem.dec_clock,Nat.sub_sub]
    by_cases ht : q < ys.length
    · rw [if_pos ht]
      split
      · rfl
      · rw [if_pos (by omega)]
    · rw [if_neg ht,if_neg (by omega),if_neg (by omega),show 1+(ys.length-1) = ys.length by omega]
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ}

/-- The code entered by a full application runs the compiled body. -/
theorem cxFull {x : C} {y : B} {args : List C} {ys : List B} {loc body ne rest} (_ : state_rel f s t)
    (hx : v_rel s.max_app f t.refs t.code x y) (ha : LIST_REL (v_rel s.max_app f t.refs t.code) args ys)
    (hd : closSem.dest_closure s.max_app loc x args = some (closSem.Full_app body ne rest)) :
    ∃ n p tag xs md exp' body' a b ne' j,
      y = bvlSem.Block tag (.CodePtr p :: .Number (Int.ofNat (n-1)) :: xs) ∧
      n ≠ 0 ∧ n ≤ ys.length ∧ rest.length = ys.length - n ∧
      (loc = none → ys.length ≤ s.max_app ∧
        LIST_REL (v_rel s.max_app f t.refs t.code) rest (ys.take (ys.length-n))) ∧
      (∀ l, loc = some l → n = ys.length ∧ p = l + num_stubs s.max_app) ∧
      sptree.lookup p t.code = some (n+1,exp',md) ∧
      compile_exps s.max_app [body] a = ([body'],b) ∧ code_installed b t.code ∧
      env_rel s.max_app f t.refs t.code ne ne' ∧ every_Fn_SOME [body] ∧ every_Fn_vs_SOME [body] ∧
      ∀ k, bvlSem.evaluate ([exp'],DROP (ys.length-n) ys ++ [y],{t with clock := k}) =
        if k < j then (.Rerr (.Rabort .Rtimeout_error),{t with clock := 0})
        else bvlSem.evaluate ([body'],ne',{t with clock := k-j}) := by
  obtain ⟨n,loc',k0,old,cle,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10⟩ :=
    dest_closure_full_app s.max_app loc x args () () () body ne rest hd
  obtain ⟨cl,cl',k,a0,y0,env0,vs0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_,h11⟩ := cxDecomp hx g2
  have l1 := listLen h1
  have l2 := listLen ha
  simp only [LENGTH] at g6 g8 g9
  have hn0 : n ≠ 0 := by omega
  have hnone : loc = none → ys.length ≤ s.max_app ∧
      LIST_REL (v_rel s.max_app f t.refs t.code) rest (ys.take (ys.length-n)) := by
    rintro rfl
    exact ⟨by simpa [closSem.check_loc,l2] using g10,list_rel_app s.max_app _ _ _ _ _ _ _ _ ⟨hd,g2,ha⟩⟩
  have hsome : ∀ l, loc = some l → n = ys.length ∧ k0 = n ∧ loc' = some l := by
    rintro l rfl
    simp only [closSem.check_loc,LENGTH] at g10
    obtain ⟨q1,q2,q3⟩ := g10
    exact ⟨by omega,by omega,q3.symm⟩
  obtain ⟨_,p,k',xs,he,hk',_,hp,hl⟩ := clShape h3
  rw [h5] at hk'; cases hk'
  rcases h11 with ⟨rfl,rfl,rfl⟩|⟨hne,hy,md,hlook⟩
  · simp only [List.length_nil,Nat.sub_zero] at h8
    subst h8
    obtain ⟨body',a,b,ne',exp',⟨md,hlook⟩,hc,hi,henv,hrun⟩ :=
      cl_rel_run (κ := κ) (φ := φ) s.max_app loc f t.refs t.code args ys env0 xs p body ne x y rest (n-1) vs0
        ⟨he,dest_cl_imp_dest_cl' _ _ _ _ _ hd,hx,h3,h2,ha⟩
    obtain ⟨b1,b2⟩ := cxBody h3 (dest_cl_imp_dest_cl' _ _ _ _ _ hd)
    refine ⟨n,p,closure_tag,xs,md,exp',body',a,b,ne',0,he,hn0,by omega,by omega,hnone,?_,?_,hc,hi,henv,b1,b2,?_⟩
    · intro l e
      obtain ⟨e1,_,e3⟩ := hsome l e
      rw [← g1,hl] at e3
      injection e3 with e3
      exact ⟨e1,by omega⟩
    · rw [hlook]; congr 2; omega
    · intro q
      have := hrun {t with clock := q}
      simp only [LENGTH,show n-1+1 = n by omega] at this
      rw [if_neg (by omega)]
      exact this
  · have ne0 : a0.length ≠ 0 := fun e => hne (List.eq_nil_of_length_eq_zero e)
    have hd' := dest_closure_full_of_part s.max_app k loc x cl args ne rest a0 body ⟨hd,ne0,h6,h5,h7⟩
    obtain ⟨body',a,b,ne',exp',⟨md',hlook'⟩,hc,hi,henv,hrun⟩ :=
      cl_rel_run (κ := κ) (φ := φ) s.max_app loc f t.refs t.code (args++a0) (ys++y0) env0 xs p body ne cl cl' rest (k-1) vs0
        ⟨he,hd',h4,h3,h2,appendR ha h1⟩
    obtain ⟨b1,b2⟩ := cxBody h3 hd'
    refine ⟨n,partial_app_fn_location s.max_app (k-1) (y0.length-1),partial_app_tag,cl'::y0,md,
      generate_partial_app_closure_fn (k-1) (y0.length-1),body',a,b,ne',1,?_,hn0,by omega,by omega,hnone,?_,?_,hc,hi,henv,b1,b2,?_⟩
    · rw [hy,show k-1-a0.length = n-1 by omega]
    · intro l e
      obtain ⟨_,e2,_⟩ := hsome l e
      rw [e2] at g3
      exact False.elim (hne (no_partial_args x cl n a0 ⟨g2,g3,hn0,h6⟩))
    · rw [hlook,h8]
    · intro q
      have hdl : (DROP (ys.length-n) ys).length = n := by simp [DROP]; omega
      have h := evaluate_partial_app_fn (κ := κ) (φ := φ) k (DROP (ys.length-n) ys) (.Number (Int.ofNat (k-1))) y0 partial_app_tag
        (.Number (Int.ofNat (k-1-a0.length))) closure_tag p
        (.CodePtr (partial_app_fn_location s.max_app (k-1) (y0.length-1))) xs exp' md' t.code
        ⟨by rw [hlook']; simp only [LENGTH,hdl]; congr 2; omega,by simp only [LENGTH]; omega,
          by simp only [LENGTH]; omega,by simp only [LENGTH,hdl]; omega⟩ {t with clock := q}
      have hr := hrun {t with clock := q-1}
      have drop : DROP (LENGTH (ys++y0) - (k-1+1)) (ys++y0) = DROP (ys.length-n) ys ++ y0 := by
        have : LENGTH (ys++y0) - (k-1+1) = ys.length-n := by simp only [LENGTH,List.length_append]; omega
        rw [this]
        exact List.drop_append_of_le_length (by omega)
      rw [drop] at hr
      simp only [LENGTH,hdl,show n+y0.length-k = 0 by omega,← he,← hy] at h
      change bvlSem.evaluate (_,DROP 0 _ ++ _,{t with clock := q}) = _ at h
      simp only [DROP,List.drop_zero] at h hr ⊢
      rw [h]
      by_cases hq : q = 0
      · subst hq
        rw [if_pos rfl,if_pos (by omega)]
      · rw [if_neg hq,if_neg (by omega)]
        exact hr

/-- The target run that corresponds to `evaluate_app`. -/
noncomputable def cxAppRun (m : Nat) (loc : Option Nat) (ys : List B) (y : B) (env : List B) (t : bvlSem.state κ φ) :
    cxRes' × bvlSem.state κ φ :=
  match loc with
  | none => bvlSem.evaluate ([mk_cl_call (bvl.Var ys.length) (GENLIST bvl.Var ys.length)],ys ++ [y] ++ env,t)
  | some l => match bvlSem.find_code (some (l+num_stubs m)) (ys++[y]) t.code with
    | none => (.Rerr (.Rabort .Rtype_error),t)
    | some (a,e) => if t.clock < ys.length then (.Rerr (.Rabort .Rtimeout_error),{t with clock := 0})
      else bvlSem.evaluate ([e],a,{t with clock := t.clock - ys.length})

def cxApp (m : Nat) (f : fmap Nat Nat) (t : bvlSem.state κ φ) (c : Nat) (loc : Option Nat) (ys : List B) (y : B)
    (env : List B) (res : cxRes) (s2 : closSem.state κ φ) : Prop :=
  ∃ ck res' t2 f2, cxAppRun m loc ys y env {t with clock := c+ck} = (res',t2) ∧
    cxRel m f t res s2 res' t2 f2

/-- The induction hypothesis for expressions. -/
def cxP0 (p : List exp × List C × closSem.state κ φ) : Prop :=
  ∀ res s2 a (t : bvlSem.state κ φ) env' f, closSem.evaluate p = (res,s2) → res ≠ .Rerr (.Rabort .Rtype_error) →
    every_Fn_SOME p.1 → every_Fn_vs_SOME p.1 → cxOk p.2.2 →
    code_installed (compile_exps p.2.2.max_app p.1 a).2 t.code →
    env_rel p.2.2.max_app f t.refs t.code p.2.1 env' → state_rel f p.2.2 t →
    cxRuns p.2.2.max_app f t p.2.2.clock (compile_exps p.2.2.max_app p.1 a).1 env' res s2

/-- The induction hypothesis for applications. -/
def cxP1 (loc : Option Nat) (x : C) (args : List C) (s : closSem.state κ φ) : Prop :=
  ∀ res s2 (t : bvlSem.state κ φ) env ys y f, closSem.evaluate_app loc x args s = (res,s2) →
    res ≠ .Rerr (.Rabort .Rtype_error) → cxOk s → v_rel s.max_app f t.refs t.code x y →
    LIST_REL (v_rel s.max_app f t.refs t.code) args ys → state_rel f s t → ys.length ≠ 0 →
    cxApp s.max_app f t s.clock loc ys y env res s2

/-- A run that times out at once. -/
theorem cxTimeout {m} (h : state_rel f s t) (hm : s.max_app = m) (ok : cxOk s) :
    cxRel m f t (.Rerr (.Rabort .Rtimeout_error)) {s with clock := 0} (.Rerr (.Rabort .Rtimeout_error))
      {t with clock := 0} f :=
  ⟨rfl,h,cxStep.refl ..,ok,rfl,hm⟩

theorem cxAppCase {loc : Option Nat} {x v69 : C} {v70 : List C} {s : closSem.state κ φ}
    (ih1 : ∀ v1 exp env rest_args v3 s1 v7 w v12,
      closSem.dest_closure s.max_app loc x (v69::v70) = some v1 ∧ v1 = closSem.Full_app exp env rest_args ∧
        ¬ (s.clock < LENGTH (v69::v70) - LENGTH rest_args) ∧
        closSem.evaluate ([exp],env,closSem.dec_clock (LENGTH (v69::v70) - LENGTH rest_args) s) = (v3,s1) ∧
        v3 = .Rval v7 ∧ v7 = w::v12 ∧ v12 = [] → cxP1 loc w rest_args s1)
    (ih0 : ∀ v1 exp env rest_args,
      closSem.dest_closure s.max_app loc x (v69::v70) = some v1 ∧ v1 = closSem.Full_app exp env rest_args ∧
        ¬ (s.clock < LENGTH (v69::v70) - LENGTH rest_args) →
        cxP0 ([exp],env,closSem.dec_clock (LENGTH (v69::v70) - LENGTH rest_args) s)) :
    cxP1 (κ := κ) (φ := φ) loc x (v69::v70) s := by
  intro res s2 t env ys y f he hres ok hx ha hs h0
  have l2 := listLen ha
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at he
  split at he
  · cases he; exact False.elim (hres rfl)
  · rename_i z hd
    obtain ⟨rfl,hz,n,hn,hlt,_⟩ := dest_closure_part_app s.max_app loc x _ z () ()
      ⟨by simp [LENGTH],hd⟩
    simp only [LENGTH] at hlt
    obtain ⟨w,hw,hrun⟩ := cxPartApp hs hx ha hn h0 (by omega) hz.symm
    simp only [LENGTH,l2] at he
    split at he
    · rename_i ht
      cases he
      refine ⟨0,_,_,f,(hrun env _).trans (if_pos (by omega)),cxTimeout hs rfl ok⟩
    · rename_i ht
      cases he
      refine ⟨0,_,_,f,(hrun env _).trans (if_neg (by omega)),?_⟩
      exact ⟨⟨hw,True.intro⟩,hs,cxStep.refl ..,ok,rfl,rfl⟩
  · rename_i body ne rest hd
    obtain ⟨n,p,tag,xs,md,exp',body',a,b,ne',j,hy,hn0,hnl,hrest,hnone,hsome,hlook,hc,hi,henv,b1,b2,hrun⟩ :=
      cxFull hs hx ha hd
    have hsub : LENGTH (v69::v70) - LENGTH rest = n := by simp only [LENGTH,l2,hrest]; omega
    simp only [hsub] at he
    -- an application with exactly the expected arguments enters the code directly
    have direct (hN : n = ys.length) (k : Nat) :
        cxAppRun s.max_app loc ys y env {t with clock := k} =
          if k < n then (.Rerr (.Rabort .Rtimeout_error),{t with clock := 0})
          else bvlSem.evaluate ([exp'],ys++[y],{t with clock := k-n}) := by
      cases loc with
      | none =>
        obtain ⟨hmax,_⟩ := hnone rfl
        obtain ⟨md1,hg⟩ := cxGeneric (n := ys.length-1) hs (by omega)
        have h := evaluate_mk_cl_call_spec (κ := κ) (φ := φ) s.max_app md {t with clock := k} env tag p (n-1) ys exp' xs
          ⟨by rw [show n-1+2 = n+1 by omega]; exact hlook,
            ⟨md1,by simpa [LENGTH,show ys.length-1+2 = ys.length+1 by omega] using hg⟩,
            by simp only [LENGTH]; omega,hmax,hs.2.2.2.2.2.2.2.2.1.1,h0⟩
        rw [← hy] at h
        change bvlSem.evaluate _ = _
        rw [h,if_pos (by simp only [LENGTH]; omega)]
        simp only [LENGTH,← hN]
        rw [← hy]; rfl
      | some l =>
        obtain ⟨_,hp⟩ := hsome l rfl
        have hfind : bvlSem.find_code (some (l+num_stubs s.max_app)) (ys++[y]) t.code = some (ys++[y],exp') := by
          simp [bvlSem.find_code,← hp,hlook,hN]
        simp only [cxAppRun,hfind,← hN]
    have over (hN : n ≠ ys.length) : loc = none := by
      cases loc with
      | none => rfl
      | some l => exact False.elim (hN (hsome l rfl).1)
    -- an application with too many arguments
    have more (hN : n ≠ ys.length) (k : Nat) :
        cxAppRun s.max_app loc ys y env {t with clock := k} =
          if k < n+1 then (.Rerr (.Rabort .Rtimeout_error),{t with clock := 0})
          else match bvlSem.evaluate ([exp'],DROP (ys.length-n) ys++[y],{t with clock := k-(n+1)}) with
            | (.Rval [v],t') =>
              (match bvlSem.evaluate ([mk_cl_call (bvl.Var 0) (GENLIST (fun n => bvl.Var (n+1)) (ys.length-n))],
                  v::(ys++[y]),t') with
              | (.Rval v,t'') => (.Rval [HD v],t'')
              | x => x)
            | x => x := by
      have := over hN
      subst this
      obtain ⟨hmax,_⟩ := hnone rfl
      obtain ⟨md1,hg⟩ := cxGeneric (n := ys.length-1) hs (by omega)
      have h := evaluate_mk_cl_call_spec (κ := κ) (φ := φ) s.max_app md {t with clock := k} env tag p (n-1) ys exp' xs
        ⟨by rw [show n-1+2 = n+1 by omega]; exact hlook,
          ⟨md1,by simpa [LENGTH,show ys.length-1+2 = ys.length+1 by omega] using hg⟩,
          by simp only [LENGTH]; omega,hmax,hs.2.2.2.2.2.2.2.2.1.1,h0⟩
      rw [← hy] at h
      change bvlSem.evaluate _ = _
      rw [h,if_neg (by simp only [LENGTH]; omega)]
      simp only [LENGTH,show n-1+1 = n by omega,show n-1+2 = n+1 by omega]
      rfl
    split at he
    · rename_i ht
      cases he
      by_cases hN : n = ys.length
      · exact ⟨0,_,_,f,(direct hN _).trans (if_pos (by omega)),cxTimeout hs rfl ok⟩
      · exact ⟨0,_,_,f,(more hN _).trans (if_pos (by omega)),cxTimeout hs rfl ok⟩
    · rename_i ht
      have hP0 := ih0 _ body ne rest ⟨hd,rfl,by rw [hsub]; exact ht⟩
      rw [hsub] at hP0
      generalize hev : closSem.evaluate ([body],ne,closSem.dec_clock n s) = out at he
      obtain ⟨v3,s1⟩ := out
      have hv3 : v3 ≠ .Rerr (.Rabort .Rtype_error) := by
        rintro rfl; cases he; exact hres rfl
      have hR := hP0 v3 s1 a t ne' f hev hv3 b1 b2 ok (by change code_installed (compile_exps s.max_app [body] a).2 _; rw [hc]; exact hi) henv hs
      change cxRuns s.max_app f t (s.clock-n) (compile_exps s.max_app [body] a).1 ne' v3 s1 at hR
      rw [hc] at hR
      by_cases hN : n = ys.length
      · have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr0
        have hfin : (v3,s1) = (res,s2) := by
          rcases v3 with (_|⟨w,_|⟨_,_⟩⟩)|e <;>
            first | exact he | (simp only [closSem.evaluate_app_NIL] at he; exact he)
        cases hfin
        obtain ⟨ck,r,t2,f2,hrun',hrel⟩ := hR
        refine ⟨ck+j,r,t2,f2,?_,hrel⟩
        rw [direct hN,if_neg (by omega)]
        have h := hrun (s.clock+(ck+j)-n)
        have hd0 : DROP (ys.length-n) ys = ys := by rw [hN]; simp [DROP]
        rw [hd0] at h
        rw [h,if_neg (by omega),show s.clock+(ck+j)-n-j = s.clock-n+ck by omega]
        exact hrun'
      · cases v3 with
        | Rerr e =>
          cases he
          obtain ⟨ck,r,t2,f2,hrun',hrel⟩ := hR
          obtain ⟨e',rfl,_⟩ := hrel.err
          refine ⟨ck+j+1,_,t2,f2,?_,hrel⟩
          rw [more hN,if_neg (by omega),hrun,if_neg (by omega),
            show s.clock+(ck+j+1)-(n+1)-j = s.clock-n+ck by omega,hrun']
        | Rval vs =>
          obtain ⟨ck,ws,t2,f2,hrun',hvs,hst,hstep,hok,hmax⟩ := hR.val
          obtain ⟨w',rfl⟩ := cxSing (hrun' 0)
          obtain ⟨w,rfl⟩ : ∃ w, vs = [w] := by
            have := listLen hvs
            match vs, this with
            | [w], _ => exact ⟨w,rfl⟩
          have hl := over hN
          subst hl
          obtain ⟨_,hrel⟩ := hnone rfl
          have hP1 := ih1 _ body ne rest _ s1 _ w [] ⟨hd,rfl,by rw [hsub]; exact ht,by rw [hsub]; exact hev,rfl,rfl,rfl⟩
          have htk : (ys.take (ys.length-n)).length = ys.length-n := by simp
          obtain ⟨ck2,r3,t3,f3,hrun3,hrel3⟩ := hP1 res s2 t2 [] (ys.take (ys.length-n)) w' f2 he hres hok
            (by rw [hmax]; exact hvs.1) (by rw [hmax]; exact hstep.vs hrel) hst (by omega)
          simp only [cxAppRun,htk] at hrun3
          have hshift := mk_call_simp2 (ys.length-n) ys [] [y] w' {t2 with clock := s1.clock+ck2} ⟨by simp [LENGTH],by simp [LENGTH]⟩
          simp only [TAKE] at hshift
          rw [hshift] at hrun3
          rw [hmax] at hrel3
          refine ⟨ck+j+1+ck2,r3,t3,f3,?_,hrel3.pre hstep⟩
          rw [more hN,if_neg (by omega),hrun,if_neg (by omega),
            show s.clock+(ck+j+1+ck2)-(n+1)-j = s.clock-n+(ck+ck2) by omega,hrun' ck2]
          simp only [hrun3]
          cases r3 with
          | Rerr => rfl
          | Rval u =>
            obtain ⟨u,rfl⟩ := cxSing hrun3
            rfl
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ} {m c : Nat}

abbrev cxTE {α β : Type} : semanticPrimitives.result α β := .Rerr (.Rabort .Rtype_error)
abbrev cxTO {α β : Type} : semanticPrimitives.result α β := .Rerr (.Rabort .Rtimeout_error)

/-- `cxRuns` for an arbitrary target computation. -/
def cxG (m : Nat) (f : fmap Nat Nat) (t : bvlSem.state κ φ) (c : Nat)
    (run : bvlSem.state κ φ → cxRes' × bvlSem.state κ φ) (res : cxRes) (s2 : closSem.state κ φ) : Prop :=
  ∃ ck res' t2 f2, run {t with clock := c+ck} = (res',t2) ∧ cxRel m f t res s2 res' t2 f2

noncomputable abbrev cxE (code : List bvl.exp) (env : List B) : bvlSem.state κ φ → cxRes' × bvlSem.state κ φ :=
  fun st => bvlSem.evaluate (code,env,st)

theorem cxSeq {code env vs s1 res s2} {run3 : bvlSem.state κ φ → cxRes' × bvlSem.state κ φ}
    {run2 : List B → bvlSem.state κ φ → cxRes' × bvlSem.state κ φ}
    (h : cxG m f t c (cxE code env) (.Rval vs) s1)
    (e : ∀ ws st st', LENGTH vs = LENGTH ws → bvlSem.evaluate (code,env,st) = (.Rval ws,st') → run3 st = run2 ws st')
    (k : ∀ ws t2 f2, LIST_REL (v_rel m f2 t2.refs t2.code) vs ws → state_rel f2 s1 t2 →
      cxStep f t.refs t.code f2 t2.refs t2.code → cxOk s1 → s1.max_app = m →
      cxG m f2 t2 s1.clock (run2 ws) res s2) :
    cxG m f t c run3 res s2 := by
  obtain ⟨ck,ws,t2,f2,hr,hv,hs,hstep,hok,hm⟩ := cxRuns.val h
  obtain ⟨ck2,r,t3,f3,hr2,hrel⟩ := k ws t2 f2 hv hs hstep hok hm
  exact ⟨ck+ck2,r,t3,f3,(e _ _ _ (listLen hv) (hr ck2)).trans hr2,hrel.pre hstep⟩

theorem cxErr {code env x s1} {run3 : bvlSem.state κ φ → cxRes' × bvlSem.state κ φ}
    (h : cxG m f t c (cxE code env) (.Rerr x) s1)
    (e : ∀ st st' x', bvlSem.evaluate (code,env,st) = (.Rerr x',st') → run3 st = (.Rerr x',st')) :
    cxG m f t c run3 (.Rerr x) s1 := by
  obtain ⟨ck,r,t2,f2,hr,hrel⟩ := h
  obtain ⟨x',rfl,_⟩ := hrel.err
  exact ⟨ck,_,t2,f2,e _ _ _ hr,hrel⟩

/-- A computation that uses up some ticks first. -/
theorem cxTicks {n res s2} {run2 run3 : bvlSem.state κ φ → cxRes' × bvlSem.state κ φ} (hn : n ≤ c)
    (h : cxG m f t (c-n) run2 res s2)
    (e : ∀ k, ¬ k < n → run3 {t with clock := k} = run2 {t with clock := k-n}) :
    cxG m f t c run3 res s2 := by
  obtain ⟨ck,r,t2,f2,hr,hrel⟩ := h
  refine ⟨ck,r,t2,f2,?_,hrel⟩
  rw [e _ (by omega),show c+ck-n = c-n+ck by omega]
  exact hr

theorem cxStop {res s2 res' t2 f2} {run3 : bvlSem.state κ φ → cxRes' × bvlSem.state κ φ}
    (e : run3 {t with clock := c} = (res',t2)) (h : cxRel m f t res s2 res' t2 f2) :
    cxG m f t c run3 res s2 := ⟨0,res',t2,f2,e,h⟩

theorem cxSame {res res'} (hs : state_rel f s t) (ok : cxOk s) (hm : s.max_app = m)
    (h : semanticPrimitivesProps.result_rel (LIST_REL (v_rel m f t.refs t.code)) (v_rel m f t.refs t.code) res res') :
    cxRel m f t res s res' {t with clock := s.clock} f :=
  ⟨h,hs,cxStep.refl ..,ok,rfl,hm⟩

theorem cxP0.go {xs : List exp} {env : List C} {s : closSem.state κ φ} (h : cxP0 (xs,env,s)) {res s2}
    (he : closSem.evaluate (xs,env,s) = (res,s2)) (hres : res ≠ cxTE)
    (h1 : every_Fn_SOME xs) (h2 : every_Fn_vs_SOME xs) (ok : cxOk s) (hm : s.max_app = m) {a env'}
    (hi : code_installed (compile_exp_list m xs a).2 t.code)
    (henv : env_rel m f t.refs t.code env env') (hs : state_rel f s t) :
    cxG m f t s.clock (cxE (compile_exp_list m xs a).1 env') res s2 := by
  subst hm
  rw [← compileList] at hi ⊢
  exact h res s2 a t env' f he hres h1 h2 ok hi henv hs

theorem cxP0.one {x : exp} {env : List C} {s : closSem.state κ φ} (h : cxP0 ([x],env,s)) {res s2}
    (he : closSem.evaluate ([x],env,s) = (res,s2)) (hres : res ≠ cxTE)
    (h1 : every_Fn_SOME [x]) (h2 : every_Fn_vs_SOME [x]) (ok : cxOk s) (hm : s.max_app = m) {a env'}
    (hi : code_installed (compile_exp_sing m x a).2 t.code)
    (henv : env_rel m f t.refs t.code env env') (hs : state_rel f s t) :
    cxG m f t s.clock (cxE [(compile_exp_sing m x a).1] env') res s2 := by
  subst hm
  have := h res s2 a t env' f he hres h1 h2 ok (by rw [cxCompSing]; exact hi) henv hs
  simp only [cxCompSing] at this
  exact this

theorem cxOldS {α : Type} {x a} {code : Code α} (h : code_installed (compile_exp_sing m x a).2 code) :
    code_installed a code := cxCompOld (m := m) (xs := [x]) (by rw [cxCompSing]; exact h)

theorem cxOldL {α : Type} {x a} {code : Code α} (h : code_installed (compile_exp_list m x a).2 code) :
    code_installed a code := cxCompOld (m := m) (xs := x) (by rw [compileList]; exact h)

/-- To prove the hypothesis for a single expression. -/
theorem cxP0.mk {x : exp} {env : List C} {s : closSem.state κ φ}
    (h : ∀ res s2 a (t : bvlSem.state κ φ) env' f, closSem.evaluate ([x],env,s) = (res,s2) → res ≠ cxTE →
      every_Fn_SOME [x] → every_Fn_vs_SOME [x] → cxOk s →
      code_installed (compile_exp_sing s.max_app x a).2 t.code →
      env_rel s.max_app f t.refs t.code env env' → state_rel f s t →
      cxG s.max_app f t s.clock (cxE [(compile_exp_sing s.max_app x a).1] env') res s2) :
    cxP0 ([x],env,s) := by
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [cxCompSing] at hi ⊢
  exact h res s2 a t env' f he hres h1 h2 ok hi henv hs

theorem cxOne {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : LIST_REL R xs ys)
    (hl : ys.length = 1) : ∃ x y, xs = [x] ∧ ys = [y] ∧ R x y := by
  have hx := listLen h
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (hx.trans hl)
  exact ⟨x,y,rfl,rfl,h.1⟩

theorem cxNilCase (env : List C) (s : closSem.state κ φ) : cxP0 ([],env,s) := by
  intro res s2 a t env' f he hres _ _ ok _ _ hs
  rw [closSem.evaluate_def.1] at he
  cases he
  refine cxStop (run3 := cxE _ env') ?_ (cxSame (res' := .Rval []) hs ok rfl True.intro)
  simp [compile_exps,cxE,bvlSem.evaluate_def.1]

theorem cxConsCase {x y : exp} {xs : List exp} {env : List C} {s : closSem.state κ φ}
    (ih2 : ∀ v4 s1 v1, closSem.evaluate ([x],env,s) = (v4,s1) ∧ v4 = .Rval v1 → cxP0 (y::xs,env,s1))
    (ih1 : cxP0 ([x],env,s)) : cxP0 (x::y::xs,env,s) := by
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.1] at he
  simp only [compileList] at hi ⊢
  rw [compile_exp_list] at hi ⊢
  simp only at hi ⊢
  change cxG s.max_app f t s.clock (cxE _ env') res s2
  generalize he1 : closSem.evaluate ([x],env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr (ih1.one he1 hres h1.1 h2.1 ok rfl (cxOldL hi) henv hs) ?_
    intro st st' x' h
    simp only [cxE]; rw [bvlProps.evaluate_CONS,h]
  | Rval v1 =>
    simp only at he
    generalize he2 : closSem.evaluate (y::xs,env,s1) = p at he
    obtain ⟨r2,s3⟩ := p
    refine cxSeq (ih1.one he1 (by simp) h1.1 h2.1 ok rfl (cxOldL hi) henv hs)
      (run2 := fun ws st => match bvlSem.evaluate ((compile_exp_list s.max_app (y::xs) (compile_exp_sing s.max_app x a).2).1,env',st) with
        | (.Rval vs,s1) => (.Rval (HD ws::vs),s1)
        | (.Rerr v8,s1) => (.Rerr v8,s1)) ?_ ?_
    · intro ws st st' _ h
      simp only [cxE]; rw [bvlProps.evaluate_CONS,h]; rfl
    · intro ws t2 f2 hv hst hstep hok hm
      have hr2 : r2 ≠ cxTE := by rintro rfl; cases he; exact hres rfl
      have h := (ih2 _ s1 v1 ⟨he1,rfl⟩).go he2 hr2 h1.2 h2.2 hok hm (hstep.inst hi) (hstep.env henv) hst
      cases r2 with
      | Rerr e =>
        cases he
        refine cxErr h ?_
        intro st st' x' h; simp only [h]
      | Rval v2 =>
        cases he
        obtain ⟨ck,ws2,t3,f3,hr,hv2,hst3,hstep3,hok3,hm3⟩ := cxRuns.val h
        have h0 : bvlSem.evaluate ((compile_exp_list s.max_app (y::xs) (compile_exp_sing s.max_app x a).2).1,env',
            {t2 with clock := s1.clock+ck}) = (.Rval ws2,{t3 with clock := s2.clock}) := hr 0
        refine ⟨ck,.Rval (HD ws::ws2),{t3 with clock := s2.clock},f3,by simp only [h0],⟨?_,hst3,hstep3,hok3,rfl,hm3⟩⟩
        have hv' := hstep3.vs hv
        have : v1.length = 1 := by
          have := listLen hv
          obtain ⟨ck,ws',t2,f2,hr,hv2,_⟩ := cxRuns.val (ih1.one he1 (by simp) h1.1 h2.1 ok rfl (cxOldL hi) henv hs)
          obtain ⟨w,rfl⟩ := cxSing (hr 0)
          exact listLen hv2
        obtain ⟨v,w,rfl,rfl,hvw⟩ := cxOne hv' (by rw [← listLen hv']; exact this)
        exact ⟨hvw,hv2⟩

theorem cxVarCase (tr : backend_common.tra) (n : Nat) (env : List C) (s : closSem.state κ φ) :
    cxP0 ([closLang.Var tr n],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres _ _ ok _ henv hs
  rw [closSem.evaluate_def.2.2.1] at he
  split at he
  · rename_i hn
    cases he
    obtain ⟨hn',hv⟩ := LESS_LENGTH_env_rel_IMP _ _ _ _ env env' n ⟨hn,henv⟩
    refine cxStop ?_ (cxSame (res' := .Rval [EL n env']) hs ok rfl ⟨hv,True.intro⟩)
    simp only [cxE,compile_exp_sing]
    rw [bvlSem.evaluate_def.2.2.1,if_pos hn']
  · cases he; exact False.elim (hres rfl)

/-- The value of a source expression that corresponds to a single target expression. -/
theorem cxSingle {x env' vs s1} (h : cxG (κ := κ) (φ := φ) m f t c (cxE [x] env') (.Rval vs) s1) :
    ∃ v, vs = [v] := by
  obtain ⟨ck,ws,t2,f2,hr,hv,_⟩ := cxRuns.val h
  obtain ⟨w,rfl⟩ := cxSing (hr 0)
  obtain ⟨v,_,rfl,_⟩ := cxOne hv rfl
  exact ⟨v,rfl⟩

theorem cxIfCase {tr : backend_common.tra} {x1 x2 x3 : exp} {env : List C} {s : closSem.state κ φ}
    (ih3 : ∀ v s1 vs, closSem.evaluate ([x1],env,s) = (v,s1) ∧ v = .Rval vs ∧ closSem.Boolv True ≠ HD vs ∧
      closSem.Boolv False = HD vs → cxP0 ([x3],env,s1))
    (ih2 : ∀ v s1 vs, closSem.evaluate ([x1],env,s) = (v,s1) ∧ v = .Rval vs ∧ closSem.Boolv True = HD vs →
      cxP0 ([x2],env,s1))
    (ih1 : cxP0 ([x1],env,s)) : cxP0 ([closLang.If tr x1 x2 x3],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  have i2 := cxOldS hi
  have i1 := cxOldS i2
  generalize he1 : closSem.evaluate ([x1],env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr (ih1.one he1 hres h1.1 h2.1 ok rfl i1 henv hs) ?_
    intro st st' x' h
    simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.1,h]
  | Rval vs =>
    simp only at he
    have hx := ih1.one he1 (by simp) h1.1 h2.1 ok rfl i1 henv hs
    obtain ⟨v,rfl⟩ := cxSingle hx
    simp only [HD] at he ih2 ih3
    have step (b : Prop) (y : exp) (a' : clos_to_bvl.Aux.Code) (hy : cxP0 ([y],env,s1))
        (hey : closSem.evaluate ([y],env,s1) = (res,s2)) (e1 : every_Fn_SOME [y]) (e2 : every_Fn_vs_SOME [y])
        (hi' : code_installed (compile_exp_sing s.max_app y a').2 t.code) (hb : v = closSem.Boolv b)
        (code : bvl.exp) (hcode : ∀ st st' : bvlSem.state κ φ,
          bvlSem.evaluate ([(compile_exp_sing s.max_app x1 a).1],env',st) = (.Rval [bvlSem.Boolv b],st') →
          bvlSem.evaluate ([code],env',st) = bvlSem.evaluate ([(compile_exp_sing s.max_app y a').1],env',st')) :
        cxG s.max_app f t s.clock (cxE [code] env') res s2 := by
      obtain ⟨ck,ws,t2,f2,hr,hv,hst,hstep,hok,hm⟩ := cxRuns.val hx
      have hws : ws = [bvlSem.Boolv b] := by
        obtain ⟨w,_,rfl,hw,hn⟩ := unconsR hv
        rw [nilR hn]
        rw [hb] at hw
        rw [(v_rel_Boolv _ _ _ _ b closSem.Unit w).1.mp hw]
      subst hws
      obtain ⟨ck2,r,t3,f3,hr2,hrel⟩ := hy.one hey hres e1 e2 hok hm (hstep.inst hi') (hstep.env henv) hst
      exact ⟨ck+ck2,r,t3,f3,(hcode _ _ (hr ck2)).trans hr2,hrel.pre hstep⟩
    have ne : bvlSem.Boolv True ≠ bvlSem.Boolv False := by
      simp [bvlSem.Boolv,bool_to_tag,true_tag,false_tag]
    split at he
    · rename_i hb
      refine step True x2 _ (ih2 _ s1 [v] ⟨he1,rfl,hb⟩) he h1.2.1 h2.2.1 i2 hb.symm _ ?_
      intro st st' h
      rw [bvlSem.evaluate_def.2.2.2.1,h]
      simp only [HD,if_true]
    · rename_i hb
      split at he
      · rename_i hb'
        refine step False x3 _ (ih3 _ s1 [v] ⟨he1,rfl,hb,hb'⟩) he h1.2.2 h2.2.2 hi hb'.symm _ ?_
        intro st st' h
        rw [bvlSem.evaluate_def.2.2.2.1,h]
        simp only [HD,ne,if_true,if_false]
      · cases he; exact False.elim (hres rfl)

theorem cxLetCase {tr : backend_common.tra} {xs : List exp} {x2 : exp} {env : List C} {s : closSem.state κ φ}
    (ih2 : ∀ v s1 vs, closSem.evaluate (xs,env,s) = (v,s1) ∧ v = .Rval vs → cxP0 ([x2],vs++env,s1))
    (ih1 : cxP0 (xs,env,s)) : cxP0 ([closLang.Let tr xs x2],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  have i1 := cxOldS hi
  generalize he1 : closSem.evaluate (xs,env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr (ih1.go he1 hres h1.2 h2.2 ok rfl i1 henv hs) ?_
    intro st st' x' h
    simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.1,h]
  | Rval vs =>
    simp only at he
    refine cxSeq (ih1.go he1 (by simp) h1.2 h2.2 ok rfl i1 henv hs)
      (run2 := fun ws => cxE [(compile_exp_sing s.max_app x2 (compile_exp_list s.max_app xs a).2).1] (ws++env')) ?_ ?_
    · intro ws st st' _ h
      simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.1,h]
    · intro ws t2 f2 hv hst hstep hok hm
      exact (ih2 _ s1 vs ⟨he1,rfl⟩).one he hres h1.1 h2.1 hok hm (hstep.inst hi)
        (env_rel_APPEND _ _ _ _ _ _ _ _ ⟨hv,hstep.env henv⟩) hst

theorem cxRaiseCase {tr : backend_common.tra} {x1 : exp} {env : List C} {s : closSem.state κ φ}
    (ih1 : cxP0 ([x1],env,s)) : cxP0 ([closLang.Raise tr x1],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  generalize he1 : closSem.evaluate ([x1],env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr (ih1.one he1 hres h1 h2 ok rfl hi henv hs) ?_
    intro st st' x' h
    simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.2.1,h]
  | Rval vs =>
    cases he
    have hx := ih1.one he1 (by simp) h1 h2 ok rfl hi henv hs
    obtain ⟨v,rfl⟩ := cxSingle hx
    refine cxSeq hx (run2 := fun ws st => (.Rerr (.Rraise (HD ws)),st)) ?_ ?_
    · intro ws st st' _ h
      simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.2.1,h]
    · intro ws t2 f2 hv hst hstep hok hm
      refine cxStop rfl (cxSame hst hok hm ?_)
      obtain ⟨w,_,rfl,hw,_⟩ := unconsR hv
      exact hw

theorem cxHandleCase {tr : backend_common.tra} {x1 x2 : exp} {env : List C} {s : closSem.state κ φ}
    (ih2 : ∀ v s1 e w, closSem.evaluate ([x1],env,s) = (v,s1) ∧ v = .Rerr e ∧ e = .Rraise w → cxP0 ([x2],w::env,s1))
    (ih1 : cxP0 ([x1],env,s)) : cxP0 ([closLang.Handle tr x1 x2],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  have i1 := cxOldS hi
  generalize he1 : closSem.evaluate ([x1],env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rval vs =>
    cases he
    obtain ⟨ck,r,t2,f2,hr,hrel⟩ := ih1.one he1 (by simp) h1.1 h2.1 ok rfl i1 henv hs
    obtain ⟨ws,rfl,_⟩ := hrel.val
    refine ⟨ck,_,t2,f2,?_,hrel⟩
    simp only [cxE] at hr ⊢
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.1,hr]
  | Rerr e =>
    cases e with
    | Rabort v =>
      cases he
      obtain ⟨ck,r,t2,f2,hr,hrel⟩ := ih1.one he1 hres h1.1 h2.1 ok rfl i1 henv hs
      obtain ⟨e',rfl,hx⟩ := hrel.err
      refine ⟨ck,_,t2,f2,?_,hrel⟩
      simp only [cxE] at hr ⊢
      rw [bvlSem.evaluate_def.2.2.2.2.2.2.1,hr]
      cases e' with
      | Rabort => rfl
      | Rraise => contradiction
    | Rraise v =>
      simp only at he
      obtain ⟨ck,r,t2,f2,hr,hrel⟩ := ih1.one he1 (by simp) h1.1 h2.1 ok rfl i1 henv hs
      obtain ⟨e',rfl,hx⟩ := hrel.err
      cases e' with
      | Rabort => contradiction
      | Rraise w =>
        obtain ⟨ck2,r,t3,f3,hr2,hrel2⟩ := (ih2 _ s1 _ v ⟨he1,rfl,rfl⟩).one he hres h1.2 h2.2 hrel.ok hrel.max
          (hrel.step.inst hi) (env' := w::env') ⟨hx,hrel.step.env henv⟩ hrel.st
        refine ⟨ck+ck2,r,t3,f3,?_,hrel2.pre hrel.step⟩
        have := cxMore hr (by simp) ck2
        simp only [cxE] at hr2 ⊢
        rw [bvlSem.evaluate_def.2.2.2.2.2.2.1,← Nat.add_assoc,this]
        simp only
        rw [← hrel.clock]; exact hr2

theorem cxTickCase {tr : backend_common.tra} {x : exp} {env : List C} {s : closSem.state κ φ}
    (ih : s.clock ≠ 0 → cxP0 ([x],env,closSem.dec_clock 1 s)) : cxP0 ([closLang.Tick tr x],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  split at he
  · rename_i h0
    cases he
    refine cxStop ?_ (cxSame (res' := cxTO) hs ok rfl rfl)
    simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1,if_pos h0]
  · rename_i h0
    refine cxTicks (n := 1) (by omega) ((ih h0).one he hres h1 h2 ok rfl hi henv hs) ?_
    intro k hk
    simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1,if_neg (by simp only; omega)]; rfl

theorem cxFind {dest : Nat} {args vs : List C} {e : exp} (hs : state_rel f s t) (ok : cxOk s)
    (h : closSem.find_code dest vs s.code = some (args,e)) :
    args = vs ∧ every_Fn_SOME [e] ∧ every_Fn_vs_SOME [e] ∧
      ∃ a y b, compile_exps s.max_app [e] a = ([y],b) ∧ code_installed b t.code ∧
        ∃ md, sptree.lookup (dest+num_stubs s.max_app) t.code = some (vs.length,y,md) := by
  unfold closSem.find_code at h
  split at h <;> try contradiction
  rename_i arity e' md hl
  split at h <;> try contradiction
  rename_i ha
  cases h
  obtain ⟨a,y,b,md',hc,hl',hi⟩ := hs.2.2.2.2.2.2.2.2.1.2.2.2 _ _ _ _ hl
  have hd := (_root_.Aux.FDOM_iff ..).mpr ⟨_,hl⟩
  have o1 := ok.1 dest hd
  have o2 := ok.2 dest hd
  rw [_root_.Aux.FAPPLY_of_look _ _ _ hl] at o1 o2
  refine ⟨rfl,o1,o2,a,y,b,hc,hi,md',?_⟩
  rw [hl']; congr 2; exact ha.symm

theorem cxCallCase {tr : backend_common.tra} {ticks dest : Nat} {xs : List exp} {env : List C} {s : closSem.state κ φ}
    (ih2 : ∀ v3 s1 vs w args e, closSem.evaluate (xs,env,s) = (v3,s1) ∧ v3 = .Rval vs ∧
      closSem.find_code dest vs s1.code = some w ∧ w = (args,e) ∧ ¬ (s1.clock < ticks+1) →
      cxP0 ([e],args,closSem.dec_clock (ticks+1) s1))
    (ih1 : cxP0 (xs,env,s)) : cxP0 ([closLang.Call tr ticks dest xs],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  generalize he1 : closSem.evaluate (xs,env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr (ih1.go he1 hres h1 h2 ok rfl hi henv hs) ?_
    intro st st' x' h
    simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,h]
  | Rval vs =>
    simp only at he
    refine cxSeq (ih1.go he1 (by simp) h1 h2 ok rfl hi henv hs)
      (run2 := fun ws st => match bvlSem.find_code (some (dest+num_stubs s.max_app)) ws st.code with
          | none => (cxTE,st)
          | some (args,x) =>
            if st.clock < ticks+1 then (cxTO,{st with clock := 0})
            else bvlSem.evaluate ([x],args,bvlSem.dec_clock (ticks+1) st)) ?_ ?_
    · intro ws st st' _ h
      simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,h]; rfl
    · intro ws t2 f2 hv hst hstep hok hm
      split at he
      · cases he; exact False.elim (hres rfl)
      · rename_i args e hf
        obtain ⟨rfl,e1,e2,a',y,b,hc,hinst,md,hl⟩ := cxFind hst hok hf
        rw [hm] at hl hc
        have hfind : bvlSem.find_code (some (dest+num_stubs s.max_app)) ws t2.code = some (ws,y) := by
          simp [bvlSem.find_code,hl,listLen hv]
        split at he
        · rename_i hk
          cases he
          refine cxStop ?_ (cxTimeout hst hm hok)
          simp only [hfind,if_pos hk]
        · rename_i hk
          have h := (ih2 _ s1 args _ args e ⟨he1,rfl,hf,rfl,hk⟩) res s2 a' t2 ws f2 he hres e1 e2 hok
            (by change code_installed (compile_exps s1.max_app [e] a').2 _; rw [hm,hc]; exact hinst)
            (by change env_rel s1.max_app _ _ _ _ _; rw [hm]; simpa using list_rel_IMP_env_rel _ _ _ _ [] _ _ hv) hst
          change cxG s1.max_app f2 t2 (s1.clock-(ticks+1)) (cxE (compile_exps s1.max_app [e] a').1 ws) res s2 at h
          rw [hm,hc] at h
          refine cxTicks (n := ticks+1) (by omega) h ?_
          intro k hk
          simp only [hfind,if_neg hk]; rfl

def cxAppCode (m : Nat) (loc : Option Nat) (c1 : bvl.exp) (c2 : List bvl.exp) : bvl.exp :=
  match loc with
  | none => bvl.Let (c2++[c1]) (mk_cl_call (bvl.Var c2.length) (GENLIST bvl.Var c2.length))
  | some l => bvl.Call (c2.length-1) (some (l+num_stubs m)) (c2++[c1])

theorem cxAppExp {tr : backend_common.tra} {loc : Option Nat} {x1 : exp} {args : List exp} {env : List C} {s : closSem.state κ φ}
    (ih3 : ∀ v3 s1 y2 v2 s2 y1, LENGTH args > 0 ∧ closSem.evaluate (args,env,s) = (v3,s1) ∧ v3 = .Rval y2 ∧
      closSem.evaluate ([x1],env,s1) = (v2,s2) ∧ v2 = .Rval y1 → cxP1 loc (HD y1) y2 s2)
    (ih2 : ∀ v3 s1 y2, LENGTH args > 0 ∧ closSem.evaluate (args,env,s) = (v3,s1) ∧ v3 = .Rval y2 → cxP0 ([x1],env,s1))
    (ih1 : LENGTH args > 0 → cxP0 (args,env,s)) : cxP0 ([closLang.App tr loc x1 args],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1] at he
  split at he
  case isFalse => cases he; exact False.elim (hres rfl)
  rename_i hpos
  let c1 := (compile_exp_sing s.max_app x1 a).1
  let c2 := (compile_exp_list s.max_app args (compile_exp_sing s.max_app x1 a).2).1
  let code : bvl.exp := cxAppCode s.max_app loc c1 c2
  have hi2 : code_installed (compile_exp_list s.max_app args (compile_exp_sing s.max_app x1 a).2).2 t.code := by
    rw [compile_exp_sing] at hi; cases loc <;> exact hi
  have hcode : (compile_exp_sing s.max_app (closLang.App tr loc x1 args) a).1 = code := by
    rw [compile_exp_sing]; cases loc <;> rfl
  rw [hcode]
  have i1 := cxOldL hi2
  have len : c2.length = args.length := by
    have := compLength s.max_app args (compile_exp_sing s.max_app x1 a).2
    rwa [compileList] at this
  generalize he1 : closSem.evaluate (args,env,s) = p at he
  obtain ⟨r1,s1⟩ := p
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr ((ih1 hpos).go he1 hres h1.2 h2.2 ok rfl hi2 henv hs) ?_
    intro st st' x' h
    exact evaluate_app_helper _ c2 c1 env' loc s.max_app st st' ⟨by simp,h⟩
  | Rval vs =>
    simp only at he
    refine cxSeq ((ih1 hpos).go he1 (by simp) h1.2 h2.2 ok rfl hi2 henv hs)
      (run2 := fun ws st => match bvlSem.evaluate ([c1],env',st) with
        | (.Rval w,st') => cxAppRun s.max_app loc ws (HD w) env' st'
        | (.Rerr e,st') => (.Rerr e,st')) ?_ ?_
    · intro ws st st' _ h
      have hws : c2.length = ws.length := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ h
      have happ := bvlProps.evaluate_APPEND c2 env' st [c1]
      rw [show bvlSem.evaluate (c2,env',st) = (.Rval ws,st') from h] at happ
      simp only at happ
      dsimp only
      generalize hc : bvlSem.evaluate ([c1],env',st') = p at happ ⊢
      obtain ⟨r,st2⟩ := p
      cases r with
      | Rerr e =>
        simp only
        exact evaluate_app_helper2 _ c2 c1 env' loc s.max_app st st' st2 ws ⟨by simp,h,hc⟩
      | Rval w =>
        obtain ⟨w,rfl⟩ := cxSing hc
        simp only [HD]
        simp only at happ
        simp only [cxE,code,cxAppCode]
        cases loc with
        | none =>
          simp only [cxAppRun]
          rw [bvlSem.evaluate_def.2.2.2.2.1,happ,hws]
        | some l =>
          simp only [cxAppRun]
          rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,happ,hws]
          simp only [show ws.length-1+1 = ws.length by simp only [LENGTH] at hpos; omega]
          rfl
    · intro ws t2 f2 hv hst hstep hok hm
      generalize he2 : closSem.evaluate ([x1],env,s1) = p at he
      obtain ⟨r2,s3⟩ := p
      cases r2 with
      | Rerr e =>
        cases he
        refine cxErr ((ih2 _ s1 vs ⟨hpos,he1,rfl⟩).one he2 hres h1.1 h2.1 hok hm (hstep.inst i1) (hstep.env henv) hst) ?_
        intro st st' x' h
        simp only [show bvlSem.evaluate ([c1],env',st) = _ from h]
      | Rval y1 =>
        simp only at he
        have hx := (ih2 _ s1 vs ⟨hpos,he1,rfl⟩).one he2 (by simp) h1.1 h2.1 hok hm (hstep.inst i1) (hstep.env henv) hst
        refine cxSeq hx (run2 := fun w => cxAppRun s.max_app loc ws (HD w) env') ?_ ?_
        · intro w st st' _ h
          simp only [show bvlSem.evaluate ([c1],env',st) = _ from h]
        · intro w t3 f3 hv3 hst3 hstep3 hok3 hm3
          obtain ⟨v,rfl⟩ := cxSingle hx
          obtain ⟨u,_,rfl,hu,_⟩ := unconsR hv3
          have hl := listLen hv
          have h := ih3 _ s1 vs _ s3 _ ⟨hpos,he1,rfl,he2,rfl⟩ res s2 t3 env' ws u f3 he hres hok3
            (by rw [hm3]; exact hu) (by rw [hm3]; exact hstep3.vs hv) hst3 (by
              obtain ⟨ck,ws',_,_,hr,hv',_⟩ := cxRuns.val ((ih1 hpos).go he1 (by simp) h1.2 h2.2 ok rfl hi2 henv hs)
              have e1 := listLen hv'
              have e2 : c2.length = ws'.length := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ (hr 0)
              simp only [LENGTH] at hpos; omega)
          rw [hm3] at h
          exact h
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ} {m c : Nat}

theorem cxRev {α β : Type} {R : α → β → Prop} {xs ys} (h : LIST_REL R xs ys) :
    LIST_REL R xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => rw [nilR h]; exact True.intro
  | cons x xs ih =>
    obtain ⟨y,l,rfl,hy,hl⟩ := unconsR h
    rw [List.reverse_cons,List.reverse_cons]
    exact appendR (ih hl) ⟨hy,True.intro⟩

theorem cxLabel {l : Nat} {env : List B} (h : l ∈ sptree.domain t.code) :
    bvlSem.evaluate ([mk_label l],env,t) = (.Rval [.CodePtr l],t) := by
  unfold mk_label
  apply evalOp (vs := []) (by rw [bvlSem.evaluate_def.1])
  simp [bvlSem.do_app,h]

theorem cxMkClos {l n : Nat} {vs : List Nat} {ys env : List B} (h : l ∈ sptree.domain t.code)
    (hv : bvlSem.evaluate (vs.map bvl.Var,env,t) = (.Rval ys,t)) :
    bvlSem.evaluate ([bvl.Op (.BlockOp (.Cons closure_tag)) (mk_label l::mk_const (n-1)::vs.map bvl.Var).reverse],env,t) =
      (.Rval [bvlSem.Block closure_tag (.CodePtr l::.Number (Int.ofNat (n-1))::ys)],t) := by
  rw [List.reverse_cons,List.reverse_cons]
  apply evalOp (evalAppend (evalAppend (bvlProps.evaluate_var_reverse _ _ _ _ hv) (evalConst _ _ _)) (cxLabel h))
  simp [bvlSem.do_app]

theorem cxFnCase {name : mlstring.mlstring} {loc : Option Nat} {w : Option (List Nat)} {n : Nat} {x : exp}
    {env : List C} {s : closSem.state κ φ} : cxP0 ([closLang.Fn name loc w n x],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.2.1] at he
  cases loc with
  | none => exact False.elim h1.1
  | some l =>
  cases w with
  | none => exact False.elim h2.1
  | some vs =>
  split at he
  case isFalse => cases he; exact False.elim (hres rfl)
  rename_i hn
  simp only at he
  cases hl : misc.lookup_vars vs env with
  | none => rw [hl] at he; cases he; exact False.elim (hres rfl)
  | some env2 =>
    rw [hl] at he; cases he
    obtain ⟨ys,hev,hr,hlen⟩ := lookup_vars_IMP2 (κ := κ) (φ := φ) _ _ _ _ vs env env2 env' ⟨hl,henv⟩
    simp only [LENGTH] at hlen
    rw [compile_exp_sing] at hi ⊢
    simp only [Option.getD_some] at hi ⊢
    obtain ⟨⟨md,hlook⟩,hinst⟩ := hi
    refine cxStop (cxMkClos (t := {t with clock := s.clock}) ((_root_.Aux.mem_domain ..).mpr ⟨_,hlook⟩) (hev _)) (cxSame (res' := .Rval [_]) hs ok rfl ⟨?_,True.intro⟩)
    refine .closure (vsIff.mpr hr) (cl_rel.closure l env2 ys hn.1 hn.2 h1.2 h2.2 (cxCompSing _ x a) hinst ⟨md,?_⟩)
    rw [← hlen]; exact hlook

theorem cxFnsList (m : Nat) (fs : List (Nat × exp)) (a : clos_to_bvl.Aux.Code) :
    clos_to_bvl.Aux.compileFns m fs a = compile_exps m (MAP Prod.snd fs) a := by
  rw [compileList]
  induction fs generalizing a with
  | nil => simp [clos_to_bvl.Aux.compileFns,compile_exp_list]
  | cons x xs ih =>
    obtain ⟨n,x⟩ := x
    simp only [clos_to_bvl.Aux.compileFns,MAP,List.map_cons,compile_exp_list,ih]

theorem cxSlotsLen (base r : Nat) (ns : List Nat) : (slots base r ns).length = ns.length := by
  induction ns using snocInd with
  | nil => rfl
  | append_singleton ns a ih => rw [slotsLast]; simp [ih]

theorem cxSlotsGet (base r : Nat) (ns : List Nat) (i : Nat) (h : i < ns.length) :
    (slots base r ns)[i]'(by rw [cxSlotsLen]; exact h) = slot base r i ns[i] := by
  induction ns using snocInd with
  | nil => simp at h
  | append_singleton ns a ih =>
    simp only [slotsLast,List.getElem_append,cxSlotsLen]
    split
    · rename_i h'; rw [ih h']
    · rename_i h'
      have : i = ns.length := by simp at h; omega
      subst this; simp

/-- The last closure of a group, written into the fresh array. -/
theorem cxRecc0 (s : bvlSem.state κ φ) (r base a : Nat) (env pre post : List B)
    (h : base+2*pre.length ∈ sptree.domain s.code) :
    bvlSem.evaluate ([recc_Let0 (base+2*pre.length) a pre.length],.RefPtr True r::env,
        {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ .Number 0 :: post))}) =
      (.Rval [slot base r pre.length a],
        {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ slot base r pre.length a::post))}) := by
  let v := slot base r pre.length a
  let t := {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ bvlSem.Number 0::post))}
  let u := {s with refs := FUPDATE s.refs (r,.ValueArray (pre ++ v::post))}
  let ptr := bvlSem.RefPtr True r
  let vs := ptr::env
  have hl : bvlSem.evaluate ([mk_label (base+2*pre.length)],vs,t) = (.Rval [.CodePtr (base+2*pre.length)],t) :=
    cxLabel h
  have hc : bvlSem.evaluate ([bvl.Op (.BlockOp (.Cons closure_tag))
      [bvl.Var 0,mk_const (a-1),mk_label (base+2*pre.length)]],vs,t) = (.Rval [v],t) := by
    apply evalOp (evalCons (evalVar (i := 0) (v := ptr) (by simp [vs]) rfl) (evalCons (evalConst _ _ _) hl))
    simp [bvlSem.do_app,v,slot,ptr]
  have hu : bvlSem.evaluate ([bvl.Op (.MemOp .Update) [bvl.Var 0,mk_const pre.length,bvl.Var 1]],v::vs,t) =
      (.Rval [bvlSem.Unit],u) := by
    have args := evalCons (evalVar (env := v::vs) (i := 0) (v := v) (by simp) rfl)
      (evalCons (evalConst _ t pre.length) (evalVar (i := 1) (v := ptr) (by simp [vs]) rfl))
    have hr : FLOOKUP t.refs r = some (.ValueArray (pre ++ .Number 0::post)) := by
      simp [t,FLOOKUP,FUPDATE]
    have eq : FUPDATE t.refs (r,.ValueArray (pre ++ v::post)) = u.refs := by
      apply _root_.Aux.fmap_ext
      intro k
      by_cases hkr : k = r <;> simp [t,u,FUPDATE,hkr]
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.1,args]
    simp only [REVERSE,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,ptr,bvlSem.do_app,hr,numNat,writeIndex,eq]
    rw [if_pos (by simp [LENGTH]; omega)]
  unfold recc_Let0
  rw [evalLet hc,bvlSem.evaluate_def.2.2.2.2.1,hu]
  simp only [List.singleton_append]
  exact evalVar (by simp) rfl

/-- The code that builds a group of mutually recursive closures. -/
theorem cxBuild (t : bvlSem.state κ φ) (base a : Nat) (ns vs : List Nat) (env ys : List B) (e : bvl.exp)
    (hv : bvlSem.evaluate (vs.map bvl.Var,env,t) = (.Rval ys,t))
    (h : ∀ i < ns.length+1, base+2*i ∈ sptree.domain t.code) :
    let r := LEAST (fun n => n ∉ FDOM t.refs)
    bvlSem.evaluate ([build_recc_lets (ns++[a]) vs base (ns.length+1) e],env,t) =
      bvlSem.evaluate ([e],slots base r (ns++[a]) ++ env,
        {t with refs := FUPDATE t.refs (r,.ValueArray (slots base r (ns++[a]) ++ ys))}) := by
  intro r
  have zeros (k : List Nat) : bvlSem.evaluate ((k.map (fun _ => mk_const 0)).reverse,env,t) =
      (.Rval (k.map (HOL.K (bvlSem.Number 0))).reverse,t) := by
    induction k with
    | nil => simp [bvlSem.evaluate_def.1]
    | cons x k ih =>
      rw [List.map_cons,List.reverse_cons,List.map_cons,List.reverse_cons]
      exact evalAppend ih (evalConst _ _ 0)
  let z := (ns.map (HOL.K (bvlSem.Number 0)))
  let t1 : bvlSem.state κ φ := {t with refs := FUPDATE t.refs (r,.ValueArray (z ++ .Number 0 :: ys))}
  have hargs := evalAppend (bvlProps.evaluate_var_reverse _ _ _ _ hv) (zeros (ns++[a]))
  have href : bvlSem.evaluate ([bvl.Op (.MemOp .Ref) ((ns++[a]).map (fun _ => mk_const 0) ++ vs.map bvl.Var).reverse],env,t) =
      (.Rval [bvlSem.RefPtr True r],t1) := by
    rw [List.reverse_append,bvlSem.evaluate_def.2.2.2.2.2.2.2.1,hargs]
    simp only [bvlSem.do_app,REVERSE]
    have : ((ys.reverse ++ ((ns++[a]).map (HOL.K (bvlSem.Number 0))).reverse).reverse) = z ++ bvlSem.Number 0 :: ys := by
      simp [z,HOL.K]
    rw [this]
  unfold build_recc_lets
  have hlen : z.length = ns.length := by simp [z]
  have step := cxRecc0 t r base a env z ys (by rw [hlen]; exact h _ (by omega))
  rw [hlen] at step
  simp only [Nat.add_sub_cancel,List.reverse_append,List.reverse_singleton,List.singleton_append,HD,TL] at href ⊢
  rw [bvlSem.evaluate_def.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.1,href]
  simp only [List.singleton_append]
  rw [show bvlSem.evaluate ([recc_Let0 (base+2*ns.length) a ns.length],bvlSem.RefPtr True r::env,t1) = _ from step]
  have run := reccRun t r base ns env (slot base r ns.length a::ys) (base+2*ns.length) (a-1) e
    (fun i hi => h i (by omega))
  simp only [List.singleton_append]
  rw [slotsLast]
  simp only [List.append_assoc,List.singleton_append]
  exact run

theorem cxSnocForm {α : Type} (xs : List α) (h : xs ≠ []) : ∃ l a, xs = l ++ [a] :=
  ⟨xs.dropLast,xs.getLast h,(List.dropLast_concat_getLast h).symm⟩

/-- The closures of a group are related to the closures built by the target code. -/
theorem cxGroup {α : Type} {code : Code α} {r : Refs} {q l : Nat} {fns : List (Nat × exp)} {env : List C} {ys : List B} {a b : clos_to_bvl.Aux.Code} {cs : List bvl.exp} {k n : Nat}
    (hk : k = fns.length+env.length)
    (hc : compile_exps m (MAP Prod.snd fns) a = (cs,b)) {b'}
    (hb : build_aux (l+num_stubs m) (MAP2 (code_for_recc_case k) (MAP Prod.fst fns) cs) b = (n,b'))
    (hi : code_installed b' code) (hf : EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) fns)
    (h1 : every_Fn_SOME (MAP Prod.snd fns)) (h2 : every_Fn_vs_SOME (MAP Prod.snd fns)) (hl : 1 < fns.length)
    (hq : q ∉ FRANGE f) (hr : FLOOKUP r q = some (.ValueArray (slots (l+num_stubs m) q (MAP Prod.fst fns) ++ ys)))
    (hys : LIST_REL (v_rel m f r code) env ys) :
    (∀ i < fns.length, l+num_stubs m+2*i ∈ sptree.domain code) ∧
    LIST_REL (v_rel m f r code) (GENLIST (closSem.Recclosure (some l) [] env fns) fns.length)
      (slots (l+num_stubs m) q (MAP Prod.fst fns)) := by
  let ptrs := (List.range fns.length).map (fun i => l+num_stubs m+2*i)
  let ps : Ps := fns.zip ptrs
  have pl : ptrs.length = fns.length := by simp [ptrs]
  have psl : ps.length = fns.length := by simp [ps,pl]
  have inst : ∀ i (h : i < fns.length), ∃ aux c aux1, compile_exps m [fns[i].2] aux = ([c],aux1) ∧
      (∃ md, sptree.lookup (l+num_stubs m+2*i) code = some (fns[i].1+1,(code_for_recc_case k fns[i].1 c).2,md)) ∧
      code_installed aux1 code := by
    obtain ⟨ht,hl'⟩ := buildInstalled hb hi
    clear hb hi hr hf h1 h2 hl hk
    clear ps psl ptrs pl
    generalize l+num_stubs m = p at *
    induction fns generalizing a cs p with
    | nil => simp
    | cons x xs ih =>
      simp only [MAP,List.map_cons,compileList,compile_exp_list,Prod.mk.injEq] at hc
      obtain ⟨rfl,hcb⟩ := hc
      simp only [MAP,List.map_cons,MAP2,List.length_cons] at hl'
      intro i hi
      have hrest : compile_exps m (xs.map Prod.snd) (compile_exp_sing m x.2 a).2 =
          ((compile_exp_list m (xs.map Prod.snd) (compile_exp_sing m x.2 a).2).1,b) := by
        rw [compileList]; exact Prod.ext rfl hcb
      cases i with
      | zero =>
        exact ⟨a,_,_,cxCompSing _ _ _,hl' 0 (by omega),compile_exps_IMP_code_installed _ _ _ _ _ _ ⟨hrest,ht⟩⟩
      | succ i =>
        have := ih hrest (p+2) (fun j hj => by
          rw [show p+2+2*j = p+2*(j+1) by omega]
          exact hl' (j+1) (Nat.succ_lt_succ hj)) i (Nat.lt_of_succ_lt_succ hi)
        rw [show p+2+2*i = p+2*(i+1) by omega] at this
        exact this
  refine ⟨fun i h => ?_,?_⟩
  · obtain ⟨_,_,_,_,⟨md,h⟩,_⟩ := inst i h
    exact (_root_.Aux.mem_domain ..).mpr ⟨_,h⟩
  have e1 : fns = ps.map Prod.fst := (List.map_fst_zip (by omega)).symm
  have e2 : ps.map Prod.snd = GENLIST (fun n => l+num_stubs m+2*n) ps.length := by
    rw [show ps.map Prod.snd = ptrs from List.map_snd_zip (by omega),gen,psl]
  have e3 : slots (l+num_stubs m) q (MAP Prod.fst fns) =
      ps.map (fun ((n,_),p) => bvlSem.Block closure_tag [.CodePtr p,.Number (Int.ofNat (n-1)),.RefPtr True q]) := by
    apply List.ext_getElem
    · rw [cxSlotsLen]; simp [psl]
    · intro i h _
      rw [cxSlotsLen] at h
      rw [cxSlotsGet _ _ _ _ h]
      simp [ps,ptrs,slot]
  have hinst : closure_code_installed m code ps env := by
    rw [closure_code_installed,_root_.Aux.EVERY_iff]
    intro z hz
    obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp hz
    have hi'' : i < fns.length := by omega
    have e : ps[i] = (fns[i],l+num_stubs m+2*i) := by simp [ps,ptrs]
    rw [e]
    have hfi := (_root_.Aux.EVERY_iff ..).mp hf _ (List.getElem_mem hi'')
    obtain ⟨x1,x2,x3,x4,x5,x6⟩ := inst i hi''
    rw [show k = env.length+ps.length by omega] at x5
    exact ⟨hfi.1,hfi.2,x1,x2,x3,x4,x5,x6⟩
  apply indexedRel (by rw [cxSlotsLen]; simp [gen])
  intro j hj hj'
  have hj2 : j < fns.length := by simpa [gen] using hj
  have hcl := cl_rel.group (fs := FRANGE f) ps l q j env ys fns _ e1 e2 e3 hq hr hl hj2 h1 h2 hinst
  rw [el _ _ hj'] at hcl
  obtain ⟨_,_,_,_,heq,_⟩ := clShape hcl
  simp only [gen,List.getElem_map,List.getElem_range]
  rw [heq] at hcl ⊢
  exact .closure (vsIff.mpr hys) hcl

theorem cxLetrecCase {names : List mlstring.mlstring} {loc : Option Nat} {w : Option (List Nat)}
    {fns : List (Nat × exp)} {x : exp} {env : List C} {s : closSem.state κ φ}
    (ih : ∀ (rc : List C → List C) (d : Option (List C)) (ed : List C),
      EVERY (fun p : Nat × closLang.exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fns ∧
        rc = (fun e => GENLIST (closSem.Recclosure loc [] e fns) (LENGTH fns)) ∧
        d = (match w with
          | none => some (rc env)
          | some names => OPTION_MAP rc (misc.lookup_vars names env)) ∧ d = some ed → cxP0 ([x],ed++env,s)) :
    cxP0 ([closLang.Letrec names loc w fns x],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.2.2.1] at he
  cases loc with
  | none => exact False.elim h1.1
  | some l =>
  cases w with
  | none => exact False.elim h2.1
  | some vs =>
  split at he
  case isFalse => cases he; exact False.elim (hres rfl)
  rename_i hf
  simp only at he
  cases hl : misc.lookup_vars vs env with
  | none => rw [hl] at he; cases he; exact False.elim (hres rfl)
  | some env2 =>
    rw [hl] at he
    simp only [OPTION_MAP] at he
    have hx := ih _ _ _ ⟨hf,rfl,rfl,by simp only [hl,OPTION_MAP]; rfl⟩
    obtain ⟨ys,hev,hr,hlen⟩ := lookup_vars_IMP2 (κ := κ) (φ := φ) _ _ _ _ vs env env2 env' ⟨hl,henv⟩
    simp only [LENGTH] at hlen
    match fns, hf, hi, h1, h2, he, hx with
    | [], hf, hi, h1, h2, he, hx =>
      rw [compile_exp_sing] at hi ⊢
      exact hx.one he hres h1.2.2 h2.2.2 ok rfl hi henv hs
    | [(n,y)], hf, hi, h1, h2, he, hx =>
      rw [compile_exp_sing] at hi ⊢
      simp only [Option.getD_some] at hi ⊢
      obtain ⟨⟨md,hlook⟩,hinst⟩ := cxOldS hi
      have hrel : v_rel s.max_app f t.refs t.code (closSem.Recclosure (some l) [] env2 [(n,y)] 0)
          (bvlSem.Block closure_tag (.CodePtr (l+num_stubs s.max_app)::.Number (Int.ofNat (n-1))::ys)) := by
        refine .closure (vsIff.mpr hr) (cl_rel.single l env2 ys hf.1.1 hf.1.2 h1.2.1 h2.2.1 (cxCompSing _ y a) hinst ⟨md,?_⟩)
        rw [← hlen,GENLIST,snoc]; exact hlook
      obtain ⟨ck,r,t2,f2,hrun,hrl⟩ := hx.one he hres h1.2.2 h2.2.2 ok rfl hi (env' := _::env') ⟨hrel,henv⟩ hs
      refine ⟨ck,r,t2,f2,?_,hrl⟩
      simp only [cxE] at hrun ⊢
      rw [evalLet (cxMkClos (t := {t with clock := s.clock+ck}) ((_root_.Aux.mem_domain ..).mpr ⟨_,hlook⟩) (hev _))]
      exact hrun
    | p1::p2::rest, hf, hi, h1, h2, he, hx =>
      rw [compile_exp_sing] at hi ⊢
      simp only [Option.getD_some,cxFnsList] at hi ⊢
      generalize hfn : p1::p2::rest = fns at *
      have hl2 : 1 < fns.length := by rw [← hfn]; simp
      generalize hcm : compile_exps s.max_app (MAP Prod.snd fns) a = cmp at hi ⊢
      obtain ⟨cs,b⟩ := cmp
      simp only at hi ⊢
      generalize hbm : build_aux (l+num_stubs s.max_app)
        (MAP2 (code_for_recc_case (fns.length+vs.length)) (List.map Prod.fst fns) cs) b = bm at hi ⊢
      obtain ⟨nn,b'⟩ := bm
      simp only at hi ⊢
      have hinst := cxOldS hi
      let q := LEAST (fun n => n ∉ FDOM t.refs)
      have hq : q ∉ FDOM t.refs := freshKey _
      let sl := slots (l+num_stubs s.max_app) q (MAP Prod.fst fns)
      let t1 : bvlSem.state κ φ := {t with refs := FUPDATE t.refs (q,.ValueArray (sl++ys))}
      have hqf : q ∉ FRANGE f := fun h => hq (hs.2.2.2.2.2.2.1 q h)
      have hs1 : state_rel f s t1 := state_rel_NEW_REF _ _ _ _ _ ⟨hs,hq⟩
      have hstep : cxStep f t.refs t.code f t1.refs t1.code :=
        ⟨fun _ _ e => e,fun i v ha e => upd _ (.inl hq) i v ha e,cxRefl _⟩
      obtain ⟨hdom,hgrp⟩ := cxGroup (m := s.max_app) (f := f) (code := t.code) (r := t1.refs) (q := q) (l := l) (env := env2) (ys := ys)
        (k := fns.length+vs.length) (by omega) hcm hbm hinst hf h1.2.1 h2.2.1 hl2 hqf (by simp [t1,cxLook,sl]) (hstep.vs hr)
      obtain ⟨ck,r,t2,f2,hrun,hrl⟩ := hx.one he hres h1.2.2 h2.2.2 ok rfl (t := t1) hi (env' := sl++env')
        (env_rel_APPEND _ _ _ _ _ _ _ _ ⟨hgrp,hstep.env henv⟩) hs1
      refine ⟨ck,r,t2,f2,?_,hrl.pre hstep⟩
      obtain ⟨ns,z,hns⟩ := cxSnocForm (MAP Prod.fst fns) (by rw [← hfn]; simp)
      have hnl : ns.length+1 = fns.length := by have := congrArg List.length hns; simp at this; omega
      have hbuild := cxBuild {t with clock := s.clock+ck} (l+num_stubs s.max_app) z ns vs env' ys
        (compile_exp_sing s.max_app x b').1 (hev _) (fun i hi => hdom i (by omega))
      rw [← hns,hnl] at hbuild
      exact hbuild.trans hrun
end

section
variable {κ φ : Type} {f : fmap Nat Nat} {s : closSem.state κ φ} {t : bvlSem.state κ φ} {m c : Nat}

theorem cxPairC {x y : bvl.exp} {xs ys : List bvl.exp} {u w : List B}
    (hx : ∀ t : bvlSem.state κ φ, bvlSem.evaluate ([x],u,t) = bvlSem.evaluate ([y],w,t))
    (ht : ∀ t : bvlSem.state κ φ, bvlSem.evaluate (xs,u,t) = bvlSem.evaluate (ys,w,t)) (t : bvlSem.state κ φ) :
    bvlSem.evaluate (x::xs,u,t) = bvlSem.evaluate (y::ys,w,t) := by
  rw [bvlProps.evaluate_CONS,bvlProps.evaluate_CONS y,hx]
  simp only [ht]

/-- The stub that forces thunks calls its function like the compiled code of a unit application. -/
theorem cxForceCode (g w : B) (st : bvlSem.state κ φ) :
    bvlSem.evaluate ([force_thunk_code],[w,g],st) =
      match bvlSem.evaluate ([mk_cl_call (bvl.Var 1) (GENLIST bvl.Var 1)],[bvlSem.Block 0 [],g,g],st) with
      | (.Rval vs,st') => bvlSem.evaluate ([bvl.Let [bvl.Op (.ThunkOp (.UpdateThunk .Evaluated)) [bvl.Var 0,bvl.Var 1]] (bvl.Var 1)],
          vs++[w,g],st')
      | (.Rerr e,st') => (.Rerr e,st') := by
  let u := [w,g]
  let v := [bvlSem.Block 0 [],g,g]
  have h1 (t : bvlSem.state κ φ) : bvlSem.evaluate ([bvl.Var 1],u,t) = bvlSem.evaluate ([bvl.Var 1],v,t) := by
    rw [evalVar (v := g) (by simp [u]) rfl,evalVar (v := g) (by simp [v]) rfl]
  have h0 (t : bvlSem.state κ φ) : bvlSem.evaluate ([bvl.mk_unit],u,t) = bvlSem.evaluate ([bvl.Var 0],v,t) := by
    rw [evalVar (env := v) (v := bvlSem.Block 0 []) (by simp [v]) rfl]
    exact evalOp (vs := []) (by rw [bvlSem.evaluate_def.1]) (by simp [bvlSem.do_app])
  have hop (op : closLang.op) {x y : bvl.exp}
      (h : ∀ t : bvlSem.state κ φ, bvlSem.evaluate ([x],u,t) = bvlSem.evaluate ([y],v,t)) (t : bvlSem.state κ φ) :
      bvlSem.evaluate ([bvl.Op op [x]],u,t) = bvlSem.evaluate ([bvl.Op op [y]],v,t) := by
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.2.2.2.1,h]
  have hcall (k : Nat) (p : Option Nat) {xs ys : List bvl.exp}
      (h : ∀ t : bvlSem.state κ φ, bvlSem.evaluate (xs,u,t) = bvlSem.evaluate (ys,v,t)) (t : bvlSem.state κ φ) :
      bvlSem.evaluate ([bvl.Call k p xs],u,t) = bvlSem.evaluate ([bvl.Call k p ys],v,t) := by
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,h]
  have hel (i : Nat) := hop (.BlockOp (.ElemAt i)) h1
  have test := hop (.BlockOp (.EqualConst (.Int 0))) (hel 1) st
  have c1 := hcall 0 none (cxPairC h0 (cxPairC h1 (hel 0)))
  have c2 := hcall 0 (some 0) (cxPairC h0 h1)
  have hcl : mk_cl_call (bvl.Var 1) (GENLIST bvl.Var 1) =
      bvl.If (bvl.Op (.BlockOp (.EqualConst (.Int 0))) [bvl.mk_elem_at (bvl.Var 1) 1])
        (bvl.Call 0 none [bvl.Var 0,bvl.Var 1,bvl.mk_elem_at (bvl.Var 1) 0])
        (bvl.Call 0 (some 0) [bvl.Var 0,bvl.Var 1]) := rfl
  rw [hcl]
  unfold force_thunk_code
  simp only
  rw [bvlSem.evaluate_def.2.2.2.1,bvlSem.evaluate_def.2.2.2.1]
  rw [show bvlSem.evaluate ([bvl.Op (.BlockOp (.EqualConst (.Int 0))) [bvl.mk_elem_at (bvl.Var 1) 1]],[w,g],st) = _ from test]
  generalize bvlSem.evaluate ([bvl.Op _ _],v,st) = p
  obtain ⟨r,st1⟩ := p
  cases r with
  | Rerr => rfl
  | Rval vs =>
    simp only
    by_cases hT : bvlSem.Boolv True = HD vs
    · rw [if_pos hT,if_pos hT,bvlSem.evaluate_def.2.2.2.2.1]
      rw [show bvlSem.evaluate ([bvl.Call 0 none [bvl.mk_unit,bvl.Var 1,bvl.mk_elem_at (bvl.Var 1) 0]],[w,g],st1) = _ from c1 st1]
      generalize bvlSem.evaluate ([bvl.Call _ _ _],v,st1) = p
      obtain ⟨r,st2⟩ := p
      cases r <;> rfl
    · rw [if_neg hT,if_neg hT]
      by_cases hF : bvlSem.Boolv False = HD vs
      · rw [if_pos hF,if_pos hF,bvlSem.evaluate_def.2.2.2.2.1]
        rw [show bvlSem.evaluate ([bvl.Call 0 (some 0) [bvl.mk_unit,bvl.Var 1]],[w,g],st1) = _ from c2 st1]
        generalize bvlSem.evaluate ([bvl.Call _ _ _],v,st1) = p
        obtain ⟨r,st2⟩ := p
        cases r <;> rfl
      · rw [if_neg hF,if_neg hF]

theorem cxAppUnit (m : Nat) (g : B) :
    (compile_exp_sing m (closSem.AppUnit (closLang.Var .None 0)) []).2 = [] ∧
    ∀ st : bvlSem.state κ φ, bvlSem.evaluate ([(compile_exp_sing m (closSem.AppUnit (closLang.Var .None 0)) []).1],[g],st) =
      bvlSem.evaluate ([mk_cl_call (bvl.Var 1) (GENLIST bvl.Var 1)],[bvlSem.Block 0 [],g,g],st) := by
  have e : compile_exp_sing m (closSem.AppUnit (closLang.Var .None 0)) [] =
      (bvl.Let [bvl.mk_unit,bvl.Var 0] (mk_cl_call (bvl.Var 1) (GENLIST bvl.Var 1)),[]) := by
    simp [closSem.AppUnit,compile_exp_sing,compile_exp_list,compile_op,clos_tag_shift]
  rw [e]
  refine ⟨rfl,fun st => ?_⟩
  have h : bvlSem.evaluate ([bvl.mk_unit,bvl.Var 0],[g],st) = (.Rval [bvlSem.Block 0 [],g],st) :=
    evalCons (evalOp (vs := []) (by rw [bvlSem.evaluate_def.1]) (by simp [bvlSem.do_app]))
      (evalVar (by simp) rfl)
  rw [bvlSem.evaluate_def.2.2.2.2.1,h]
  rfl

theorem cxForce {vs ws env res s2} (hv : LIST_REL (v_rel m f t.refs t.code) vs ws) (hs : state_rel f s t)
    (ok : cxOk s) (hm : s.max_app = m)
    (ih : ∀ w, closSem.dest_thunk vs s.refs = .IsThunk .NotEvaluated w →
      cxP0 ([closSem.AppUnit (closLang.Var .None 0)],[w],s))
    (he : (match closSem.dest_thunk vs s.refs with
            | .BadRef => (.Rerr (.Rabort .Rtype_error), s)
            | .NotThunk => (.Rerr (.Rabort .Rtype_error), s)
            | .IsThunk .Evaluated w => (.Rval [w], s)
            | .IsThunk .NotEvaluated w =>
              match closSem.evaluate ([closSem.AppUnit (closLang.Var .None 0)], [w], s) with
              | (.Rval vs2, s'') =>
                match closSem.update_thunk vs s''.refs vs2 with
                | none => (.Rerr (.Rabort .Rtype_error), s'')
                | some refs => (.Rval vs2, { s'' with refs := refs })
              | (.Rerr e, s'') => (.Rerr e, s'')) = (res,s2)) (hres : res ≠ cxTE) :
    cxG (κ := κ) (φ := φ) m f t s.clock (cxE [bvl.Force (num_stubs m-2) 0] (ws++env)) res s2 := by
  subst hm
  generalize hd : closSem.dest_thunk vs s.refs = d at he ih
  cases d with
  | BadRef => cases he; exact False.elim (hres rfl)
  | NotThunk => cases he; exact False.elim (hres rfl)
  | IsThunk md w =>
    obtain ⟨b,p,rfl⟩ : ∃ b p, vs = [closSem.RefPtr b p] := by
      unfold closSem.dest_thunk at hd
      split at hd
      · exact ⟨_,_,rfl⟩
      · cases hd
    obtain ⟨w0,_,rfl,hw,hz⟩ := unconsR hv
    rw [nilR hz]
    obtain ⟨g,hd',hg⟩ := rel_dest_thunk f s t _ w w0 md ⟨hs,hw,hd⟩
    have force (st : bvlSem.state κ φ) := bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.1 st 0 (num_stubs s.max_app-2) ([w0]++env)
    cases md with
    | Evaluated =>
      cases he
      refine cxStop ?_ (cxSame (res' := .Rval [g]) hs ok rfl ⟨hg,True.intro⟩)
      simp only [cxE]
      rw [force,if_neg (by simp)]
      simp only [List.singleton_append,EL,HD]
      rw [show bvlSem.dest_thunk w0 t.refs = _ from hd']
    | NotEvaluated =>
      simp only at he
      obtain ⟨md',hstub⟩ := hs.2.2.2.2.2.2.2.2.2.1
      have run (k : Nat) (hk : k ≠ 0) : cxE [bvl.Force (num_stubs s.max_app-2) 0] ([w0]++env) {t with clock := k} =
          bvlSem.evaluate ([force_thunk_code],[w0,g],{t with clock := k-1}) := by
        simp only [cxE]
        rw [force,if_neg (by simp)]
        simp only [List.singleton_append,EL,HD]
        rw [show bvlSem.dest_thunk w0 t.refs = _ from hd']
        have hf : bvlSem.find_code (some (num_stubs s.max_app-2)) [w0,g] t.code = some ([w0,g],force_thunk_code) := by
          simp [bvlSem.find_code,hstub]
        simp only [hf]
        rw [if_neg hk]; rfl
      generalize he1 : closSem.evaluate ([closSem.AppUnit (closLang.Var .None 0)],[w],s) = q at he
      obtain ⟨r1,s1⟩ := q
      have hr1 : r1 ≠ cxTE := by rintro rfl; cases he; exact hres rfl
      obtain ⟨hnil,happ⟩ := cxAppUnit (κ := κ) (φ := φ) s.max_app g
      obtain ⟨ck,r,t2,f2,hr,hrel⟩ := (ih w rfl).one (m := s.max_app) (a := []) (t := t) (env' := [g]) he1 hr1
        (by simp [closSem.AppUnit,every_Fn_SOME]) (by simp [closSem.AppUnit,every_Fn_vs_SOME]) ok rfl
        (by rw [hnil]; exact True.intro) ⟨hg,True.intro⟩ hs
      simp only [cxE] at hr
      rw [happ] at hr
      cases r1 with
      | Rerr e =>
        cases he
        obtain ⟨e',rfl,_⟩ := hrel.err
        refine ⟨ck+1,_,t2,f2,?_,hrel⟩
        rw [run _ (by omega),cxForceCode,show s.clock+(ck+1)-1 = s.clock+ck by omega,hr]
      | Rval vs2 =>
        obtain ⟨ws2,rfl,hv2⟩ := hrel.val
        obtain ⟨u,rfl⟩ := cxSing hr
        obtain ⟨v,_,rfl,h,hvu⟩ := cxOne hv2 rfl
        cases h
        simp only at he
        cases hup : closSem.update_thunk [closSem.RefPtr b p] s1.refs [v] with
        | none => rw [hup] at he; cases he; exact False.elim (hres rfl)
        | some refs =>
          rw [hup] at he; cases he
          have hdo : closSem.do_app (.ThunkOp (.UpdateThunk .Evaluated)) [closSem.RefPtr b p,v] s1 =
              .Rval (closSem.Unit,{s1 with refs := refs}) := by
            simp only [closSem.update_thunk] at hup
            split at hup <;> try contradiction
            rename_i hb
            split at hup <;> try contradiction
            rename_i hnt
            unfold closSem.store_thunk at hup
            split at hup <;> try contradiction
            rename_i hlk
            cases hup
            have hbad : ¬ closSem.bad_thunk_update .Evaluated v s1.refs := fun h => h.2 hnt
            simp only [closSem.do_app,if_neg hb,if_neg hbad,hlk]
          have hargs : LIST_REL (v_rel s1.max_app f2 t2.refs t2.code) [closSem.RefPtr b p,v] [w0,u] := by
            rw [hrel.max]; exact ⟨hrel.step.v hw,hvu,True.intro⟩
          obtain ⟨z,t3,f3,hdo',_,hst3,hstep3⟩ := cxThunkOp hrel.st hargs hdo
          have hck := (bvlSem.do_app_const _ _ _ _ _ hdo').1
          refine ⟨ck+1,.Rval [u],t3,f3,?_,⟨⟨hstep3.v hvu,True.intro⟩,hst3,hrel.step.trans hstep3,hrel.ok,
            hrel.clock.trans hck.symm,hrel.max⟩⟩
          rw [run _ (by omega),cxForceCode,show s.clock+(ck+1)-1 = s.clock+ck by omega,hr]
          simp only [List.singleton_append]
          have hvars : bvlSem.evaluate ([bvl.Var 0,bvl.Var 1],[u,w0,g],t2) = (.Rval [u,w0],t2) :=
            evalCons (evalVar (by simp) rfl) (evalVar (by simp) rfl)
          rw [bvlSem.evaluate_def.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.2.2.2.1,hvars]
          simp only [REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,hdo']
          exact evalVar (by simp) rfl

theorem cxMap2Mem {α β γ : Type} (g : α → β → γ) (p : List α) (q : List β) (i : Nat) (h : i < p.length)
    (h' : i < q.length) : g p[i] q[i] ∈ MAP2 g p q := by
  induction p generalizing q i with
  | nil => simp at h
  | cons a p ih =>
    cases q with
    | nil => simp at h'
    | cons b q =>
      cases i with
      | zero => simp [MAP2]
      | succ i => simp only [MAP2]; exact List.mem_cons_of_mem _ (ih q i (by simpa using h) (by simpa using h'))

abbrev cxSel : Nat × Nat × exp × metadata → exp := Prod.fst ∘ Prod.snd ∘ Prod.snd
abbrev cxErase : Nat × Nat × bvl.exp × metadata → Nat × Nat × bvl.exp :=
  Prod.map HOL.I (Prod.map HOL.I Prod.fst)
abbrev cxProgs (m : Nat) (p : List (Nat × Nat × exp × metadata)) (ys : List bvl.exp) : clos_to_bvl.Aux.Code :=
  MAP2 (fun (loc,args,_) e => (loc+num_stubs m,args,e)) p ys

theorem cxInc (m : Nat) (p : List (Nat × Nat × exp × metadata)) :
    MAP cxErase (compile_prog m p) = cxProgs m p (compile_exps m (MAP cxSel p) []).1 ++ (compile_exps m (MAP cxSel p) []).2 := by
  unfold compile_prog
  simp only [MAP]
  rw [List.map_append]
  have e : (p.map fun z => z.2.2.1) = p.map cxSel := rfl
  rw [e]
  congr 1
  · generalize (compile_exps m (p.map cxSel) []).1 = ys
    generalize get_src_names _ _ = nm
    induction p generalizing ys with
    | nil => cases ys <;> rfl
    | cons a p ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        obtain ⟨l,n,x,⟨nm',an⟩⟩ := a
        simp only [MAP2,List.map_cons,cxProgs]
        exact congrArg (List.cons (l+num_stubs m,n,y)) (ih rfl ys)
  · exact MAP_erase_metadata (fun (n : Nat) (_ : Nat) (_ : bvl.exp) =>
      Metadata (misc.lookup_any (n-num_stubs m) (get_src_names (p.map cxSel) LN) (mlstring.mlit "unknown_clos_fun")) []) _

theorem cxInstall {vs ws : _} (hs : state_rel f s t) (ok : cxOk s)
    (hv : LIST_REL (v_rel s.max_app f t.refs t.code) vs ws) {r sB}
    (he : closSem.do_install vs s = (r,sB)) (hr : r ≠ .Rerr (.Rabort .Rtype_error)) :
    ∃ k d md es, ∃ tB : bvlSem.state κ φ, (∀ c, bvlSem.do_install (α := B) ws {t with clock := c} =
        .Rval (bvlSem.CodePtr k,{tB with clock := c})) ∧
      sptree.lookup k tB.code = some (0,d,md) ∧ state_rel f sB tB ∧
      cxStep f t.refs t.code f tB.refs tB.code ∧ cxOk sB ∧ sB.max_app = s.max_app ∧ sB.clock = s.clock-1 ∧
      r = (if s.clock = 0 then .Rerr (.Rabort .Rtimeout_error) else .Rval es) ∧
      every_Fn_SOME es ∧ every_Fn_vs_SOME es ∧ code_installed (compile_exps s.max_app es []).2 tB.code ∧
      ∀ c res t1, bvlSem.evaluate ((compile_exps s.max_app es []).1,[],{tB with clock := c}) = (res,t1) →
        ∃ ck8 res8, bvlSem.evaluate ([d],[],{tB with clock := c+ck8}) = (res8,t1) ∧
          match res with | .Rval vs => res8 = .Rval [LAST vs] | err => res8 = err := by
  obtain ⟨i1,i2,i3,i4,i5⟩ := hs.2.2.2.2.2.2.2.2.2.2.1
  unfold closSem.do_install at he
  split at he
  case h_2 => cases he; exact False.elim (hr rfl)
  rename_i v1 v2
  split at he
  case h_2 => cases he; exact False.elim (hr rfl)
  rename_i bytes data hb hd
  obtain ⟨y1,_,rfl,hy1,hv'⟩ := unconsR hv
  obtain ⟨y2,_,rfl,hy2,hn⟩ := unconsR hv'
  rw [nilR hn]
  have hvb := v_rel_IMP_v_to_mlstring _ _ _ _ _ _ _ ⟨hy1,hb⟩
  have hvd := (v_rel_IMP_v_to_words _ _ _ _ _ _ hy2).trans hd
  generalize hco : s.compile_oracle 0 = co0 at he
  obtain ⟨cfg,es,aux⟩ := co0
  simp only at he
  split at he
  case isFalse => cases he; exact False.elim (hr rfl)
  split at he
  case h_2 => cases he; exact False.elim (hr rfl)
  rename_i bs ds cf hcomp
  split at he
  case isFalse => cases he; exact False.elim (hr rfl)
  rename_i hcond
  obtain ⟨rfl,rfl,hcf,hne⟩ := hcond
  let m := s.max_app
  let P := compile_inc m (es,aux)
  have hco' : t.compile_oracle 0 = (cfg,P) := by
    rw [i2]; simp only [Function.comp,hco]; rfl
  have hcomp' : t.compile cfg P = some (bytes,data,cf) := by
    rw [i1] at hcomp; exact hcomp
  generalize hex : extract_name es = ex
  obtain ⟨n,real⟩ := ex
  let p := chain_exps n real ++ aux
  let Y := compile_exps m (MAP cxSel p) []
  have hP : P = compile_prog m p := by simp only [P,compile_inc,hex]; rfl
  have hers : MAP cxErase P = cxProgs m p Y.1 ++ Y.2 := by rw [hP]; exact cxInc m p
  have hYl : Y.1.length = p.length := by
    have := compLength m (MAP cxSel p) []
    simpa [MAP] using this
  -- the first entry of the new code
  obtain ⟨k,d,rest,hhead⟩ : ∃ k d rest, cxProgs m p Y.1 ++ Y.2 = (k,0,d)::rest := by
    obtain ⟨k1,k2,other,hch⟩ := chain_exps_cons n real
    have hp : p = (k1,0,k2)::(other++aux) := by simp only [p,hch]; rfl
    cases hY : Y.1 with
    | nil => rw [hY,hp] at hYl; simp at hYl
    | cons y ys => rw [hp]; exact ⟨_,_,_,rfl⟩
  obtain ⟨md,rest',hPc⟩ : ∃ md rest', P = (k,0,d,md)::rest' := by
    rw [hhead] at hers
    cases hPP : P with
    | nil => rw [hPP] at hers; cases hers
    | cons a l =>
      rw [hPP] at hers
      obtain ⟨a1,a2,a3,a4⟩ := a
      simp only [MAP,List.map_cons,cxErase,Prod.map,HOL.I,List.cons.injEq,Prod.mk.injEq] at hers
      obtain ⟨⟨rfl,rfl,rfl⟩,_⟩ := hers
      exact ⟨_,_,rfl⟩
  have hdist : ALL_DISTINCT (MAP Prod.fst P) := i3 0 cfg P hco'
  have hdisj : DISJOINT (sptree.domain t.code) (LIST_TO_SET (MAP Prod.fst P)) := by
    have h := i4 0
    rw [hco'] at h
    rw [_root_.Aux.DISJOINT_iff] at h ⊢
    rintro z ⟨hz,hz'⟩
    refine h z ⟨?_,hz'⟩
    obtain ⟨v,hv⟩ := (_root_.Aux.domain_iff ..).mp hz
    exact (_root_.Aux.domain_iff ..).mpr ⟨v,by rw [_root_.Aux.lookup_union,hv]⟩
  let code' := sptree.union t.code (sptree.fromAList P)
  have hall : code_installed (cxProgs m p Y.1 ++ Y.2) code' := by
    apply code_installed_union
    refine ⟨code_installed_fromAList _ _ ⟨hdist,(sub _ _).mpr ⟨[],[],?_⟩⟩,?_⟩
    · rw [← hers]; simp
    · have e : MAP Prod.fst (cxProgs m p Y.1 ++ Y.2) = MAP Prod.fst P := by
        rw [← hers]
        change (P.map cxErase).map Prod.fst = P.map Prod.fst
        rw [List.map_map]; rfl
      rw [e]
      rw [_root_.Aux.DISJOINT_iff] at hdisj ⊢
      exact fun z hz => hdisj z ⟨hz.2,hz.1⟩
  have hmem {l : List (Nat × Nat × bvl.exp)} (h : ∀ x ∈ l, x ∈ cxProgs m p Y.1 ++ Y.2) : code_installed l code' := by
    rw [code_installed,_root_.Aux.EVERY_iff] at hall ⊢
    exact fun x hx => hall x (h x hx)
  let x6 := (compile_exps m es []).1
  let x7 := (compile_exps m es []).2
  have hYsplit : compile_exps m (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n real) ++
      MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) aux) [] = (Y.1,Y.2) := by
    rw [show MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n real) ++ MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) aux = MAP cxSel p by
      simp [p,MAP]]
  have hx7 : code_installed x7 code' := by
    have hsl := compile_exps_twice_IS_SUBLIST n m real es Y.1 x6 Y.2 x7 _ ⟨hex,hYsplit,rfl⟩
    exact hmem (fun x hx => List.mem_append_right _ (IS_SUBLIST_MEM _ _ _ ⟨hx,hsl⟩))
  have hx6 : x6 ≠ [] := by
    intro e
    have := compLength m es []
    rw [show (compile_exps m es []).1 = [] from e] at this
    exact hne (List.eq_nil_of_length_eq_zero this.symm)
  obtain ⟨o1,o2,o3,o4⟩ := i5 0 cfg es aux hco
  let tB : bvlSem.state κ φ := {t with
    code := code', compile_oracle := misc.shift_seq 1 t.compile_oracle, ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle}
  have hsub : sptree.subspt t.code code' := subUnion _ _
  have look1 {k v} (h : sptree.lookup k t.code = some v) : sptree.lookup k code' = some v :=
    _root_.Aux.M3PartA.lookup_subspt _ _ hsub _ _ h
  have hstep : cxStep f t.refs t.code f tB.refs tB.code := ⟨fun _ _ e => e,fun _ _ h e => ⟨h,e⟩,hsub⟩
  have hinst (c : Nat) : bvlSem.do_install (α := B) [y1,y2] {t with clock := c} =
      .Rval (bvlSem.CodePtr k,{tB with clock := c}) := by
    simp only [bvlSem.do_install,hvb,hvd,hco']
    rw [if_pos ⟨hdisj,hdist⟩,hcomp']
    have hcf' : (misc.shift_seq 1 t.compile_oracle 0).1 = cf := by rw [← hcf,i2]; rfl
    have key : ∀ Q : bvlSem.Prog, Q = (k,0,d,md)::rest' → (match some (bytes,data,cf),Q with
        | some (bs,ds,cc),(k,_)::_ =>
          if bytes = bs ∧ data = ds ∧ (misc.shift_seq 1 t.compile_oracle 0).1 = cc then
            semanticPrimitives.Rval (bvlSem.CodePtr k,{tB with clock := c})
          else (.Rerr (.Rabort .Rtype_error) : semanticPrimitives.result (B × bvlSem.state κ φ) B)
        | _,_ => .Rerr (.Rabort .Rtype_error)) = .Rval (bvlSem.CodePtr k,{tB with clock := c}) := by
      rintro _ rfl
      exact if_pos ⟨rfl,rfl,hcf'⟩
    exact key P hPc
  have hlookk : sptree.lookup k code' = some (0,d,md) := by
    obtain ⟨md',h⟩ : ∃ md', sptree.lookup k code' = some (0,d,md') := by
      rw [hhead] at hall; exact hall.1
    have hk : sptree.lookup k t.code = none := by
      apply (not_domain_lookup ..).mp
      intro hd'
      refine (_root_.Aux.DISJOINT_iff ..).mp hdisj k ⟨hd',?_⟩
      rw [hPc]; exact List.mem_cons_self
    rw [_root_.Aux.lookup_union,hk]
    simp only
    rw [_root_.Aux.lookup_fromAList,hPc]
    simp [ALOOKUP]
  have hstate (ck : Nat) : state_rel f {s with
      code := FUPDATE_LIST s.code aux, compile_oracle := misc.shift_seq 1 s.compile_oracle,
      ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle, clock := ck} tB := by
    obtain ⟨ff,gl,gt,inj,byts,dom,ran,look,⟨lim,g1,g2,g3⟩,⟨mdf,hforce⟩,_,hptr⟩ := hs
    refine ⟨ff,liftList (fun a b e => ?_) gl,gt,inj,byts,dom,ran,?_,⟨lim,?_,?_,?_⟩,⟨mdf,look1 hforce⟩,?_,?_⟩
    · cases a <;> cases b <;> simp only [OPTREL] at * <;> try contradiction
      exact hstep.v e
    · intro i x hx
      obtain ⟨y,j,hj,hy,hrel⟩ := look i x hx
      exact ⟨y,j,hj,hy,hstep.ref hrel⟩
    · intro i hi
      obtain ⟨md,h⟩ := g1 i hi; exact ⟨md,look1 h⟩
    · intro i j hi
      obtain ⟨md,h⟩ := g2 i j hi; exact ⟨md,look1 h⟩
    · intro l q x mdx hl
      change (FUPDATE_LIST s.code aux).look l = _ at hl
      rw [_root_.Aux.look_FUPDATE_LIST] at hl
      cases ha : ALOOKUP aux.reverse l with
      | none =>
        rw [ha] at hl
        obtain ⟨a,y,b,md',h1,h2,h3⟩ := g3 l q x mdx hl
        exact ⟨a,y,b,md',h1,look1 h2,hstep.inst h3⟩
      | some v =>
        rw [ha] at hl
        cases hl
        have hma : (l,q,x,mdx) ∈ p :=
          List.mem_append_right _ (List.mem_reverse.mp (_root_.Aux.ALOOKUP_some_mem _ _ _ ha))
        obtain ⟨i,hi,hpi⟩ := List.mem_iff_getElem.mp hma
        obtain ⟨auxn,aux2n,hc,hsl⟩ := compile_exps_EL m (MAP cxSel p) [] Y.1 Y.2 i ⟨rfl,by simpa [LENGTH,MAP] using hi⟩
        have hx : EL i (MAP cxSel p) = x := by
          rw [el _ _ (by simpa [MAP] using hi)]
          simp only [MAP,List.getElem_map,hpi]; rfl
        rw [hx] at hc
        have hi' : i < Y.1.length := by omega
        have hin : (l+num_stubs m,q,EL i Y.1) ∈ cxProgs m p Y.1 := by
          have := cxMap2Mem (fun (z : Nat × Nat × exp × metadata) (e : bvl.exp) => (z.1+num_stubs m,z.2.1,e)) p Y.1 i hi hi'
          rw [hpi] at this
          rw [el _ _ hi']
          exact this
        have hone := hmem (l := [(l+num_stubs m,q,EL i Y.1)]) (by
          intro z hz
          rw [List.mem_singleton.mp hz]
          exact List.mem_append_left _ hin)
        obtain ⟨md',hlk⟩ := hone.1
        exact ⟨auxn,_,aux2n,md',hc,hlk,
          hmem (fun z hz => List.mem_append_right _ (IS_SUBLIST_MEM _ _ _ ⟨hz,hsl⟩))⟩
    · refine ⟨i1,?_,fun n => i3 (n+1),?_,fun n => i5 (n+1)⟩
      · change misc.shift_seq 1 t.compile_oracle = _
        rw [i2]; rfl
      · intro n
        have h := i4 (n+1)
        rw [_root_.Aux.DISJOINT_iff] at h ⊢
        rintro z ⟨hz,hz'⟩
        refine h z ⟨?_,hz'⟩
        obtain ⟨v,hv⟩ := (_root_.Aux.domain_iff ..).mp hz
        apply (_root_.Aux.domain_iff ..).mpr
        rw [nth_code,hco',_root_.Aux.lookup_union,_root_.Aux.lookup_union]
        change sptree.lookup z (sptree.union (sptree.union t.code (sptree.fromAList P)) _) = _ at hv
        rw [_root_.Aux.lookup_union,_root_.Aux.lookup_union] at hv
        cases e1 : sptree.lookup z t.code <;> simp only [e1] at hv ⊢
        · exact ⟨v,hv⟩
        · exact ⟨_,rfl⟩
    · change misc.shift_seq 1 t.ptr_eq_oracle = _
      rw [hptr]
  have hok (ck : Nat) : cxOk (κ := κ) (φ := φ) {s with
      code := FUPDATE_LIST s.code aux, compile_oracle := misc.shift_seq 1 s.compile_oracle,
      ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle, clock := ck} :=
    ⟨FEVERY_FUPDATE_LIST_SUFF _ _ _ ⟨ok.1,o3⟩,FEVERY_FUPDATE_LIST_SUFF _ _ _ ⟨ok.2,o4⟩⟩
  have hres : sB = {s with
      code := FUPDATE_LIST s.code aux, compile_oracle := misc.shift_seq 1 s.compile_oracle,
      ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle, clock := s.clock-1} ∧
      r = (if s.clock = 0 then .Rerr (.Rabort .Rtimeout_error) else .Rval es) := by
    split at he
    · rename_i h0; cases he; exact ⟨rfl,(if_pos h0).symm⟩
    · rename_i h0; cases he; exact ⟨rfl,(if_neg h0).symm⟩
  obtain ⟨rfl,hr'⟩ := hres
  refine ⟨k,d,md,es,tB,hinst,hlookk,hstate _,hstep,hok _,rfl,rfl,hr',o1,o2,hx7,?_⟩
  intro c res t1 hev
  have h := evaluate_IMP_evaluate_chained n m real es Y.1 x6 Y.2 x7 {tB with clock := c} t1 res (cxProgs m p Y.1) rest k d aux
    ⟨hev,hhead,rfl,rfl,hYsplit,hex,hmem (fun x hx => List.mem_append_left _ hx),hx6⟩
  exact h

theorem cxOpCase {tr : backend_common.tra} {op : closLang.op} {xs : List exp} {env : List C} {s : closSem.state κ φ}
    (ih3 : ∀ v8 s1 vs w s2 es, closSem.evaluate (xs,env,s) = (v8,s1) ∧ v8 = .Rval vs ∧ op = .Install ∧
      closSem.do_install (REVERSE vs) s1 = (w,s2) ∧ w = .Rval es → cxP0 (es,[],s2))
    (ih2 : ∀ v8 s1 vs v1 w, closSem.evaluate (xs,env,s) = (v8,s1) ∧ v8 = .Rval vs ∧ op ≠ .Install ∧
      op = .ThunkOp ast.ForceThunk ∧ closSem.dest_thunk vs s1.refs = .IsThunk v1 w ∧ v1 = .NotEvaluated →
      cxP0 ([closSem.AppUnit (closLang.Var .None 0)],[w],s1))
    (ih1 : cxP0 (xs,env,s)) : cxP0 ([closLang.Op tr op xs],env,s) := by
  apply cxP0.mk
  intro res s2 a t env' f he hres h1 h2 ok hi henv hs
  simp only [every_Fn_SOME,every_Fn_vs_SOME] at h1 h2
  rw [closSem.evaluate_def.2.2.2.2.2.2.2.1] at he
  rw [compile_exp_sing] at hi ⊢
  simp only at hi ⊢
  let c1 := (compile_exp_list s.max_app xs a).1
  have opEval (o : closLang.op) (st : bvlSem.state κ φ) := bvlSem.evaluate_def.2.2.2.2.2.2.2.1 c1 st o env'
  have callEval (st : bvlSem.state κ φ) := bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2 [bvl.Op .Install c1] 0 st env' none
  generalize he1 : closSem.evaluate (xs,env,s) = q at he
  obtain ⟨r1,s1⟩ := q
  cases r1 with
  | Rerr e =>
    cases he
    refine cxErr (ih1.go he1 hres h1 h2 ok rfl hi henv hs) ?_
    intro st st' x' h
    simp only [cxE]
    split
    · rw [callEval,opEval,h]
    · split
      · rw [bvlSem.evaluate_def.2.2.2.2.1,h]
      · rw [opEval,h]
  | Rval vs =>
    simp only at he
    have hx := ih1.go he1 (by simp) h1 h2 ok rfl hi henv hs
    by_cases hin : op = .Install
    · subst hin
      simp only [if_true] at he ⊢
      refine cxSeq hx (run2 := fun ws st =>
        match (match bvlSem.do_app .Install (REVERSE ws) st with
          | .Rerr err => (.Rerr err,st)
          | .Rval (x,s) => (.Rval [x],s) : cxRes' × bvlSem.state κ φ) with
        | (.Rval vs,s) =>
          match bvlSem.find_code none vs s.code with
          | none => (.Rerr (.Rabort .Rtype_error),s)
          | some (args,x) =>
            if s.clock < 0+1 then (.Rerr (.Rabort .Rtimeout_error),{s with clock := 0})
            else bvlSem.evaluate ([x],args,bvlSem.dec_clock (0+1) s)
        | (.Rerr e,s) => (.Rerr e,s)) ?_ ?_
      · intro ws st st' _ h
        simp only [cxE]
        rw [callEval,opEval,h]
        simp only
        cases bvlSem.do_app .Install (REVERSE ws) st' <;> rfl
      · intro ws t2 f2 hv hst hstep hok hm
        generalize hdo : closSem.do_install (REVERSE vs) s1 = q at he
        obtain ⟨r2,sB⟩ := q
        have hr2 : r2 ≠ .Rerr (.Rabort .Rtype_error) := by rintro rfl; cases he; exact hres rfl
        obtain ⟨k,d,md,es,tB,hinst,hlook,hstB,hstepB,hokB,hmB,hckB,hr,o1,o2,hi7,hchain⟩ :=
          cxInstall hst hok (by rw [hm]; exact cxRev hv) hdo hr2
        rw [hm] at hi7 hchain hmB
        -- the same installation with another clock
        have hinst' (c : Nat) : bvlSem.do_app .Install (REVERSE ws) {t2 with clock := c} =
            .Rval (bvlSem.CodePtr k,{tB with clock := c}) := by
          simp only [bvlSem.do_app]
          exact hinst c
        have hfind : bvlSem.find_code none [bvlSem.CodePtr k] tB.code = some ([],d) := by
          simp [bvlSem.find_code,LAST,FRONT,hlook]
        by_cases h0 : s1.clock = 0
        · rw [if_pos h0] at hr
          subst hr
          cases he
          refine ⟨0,cxTO,{tB with clock := 0},f2,?_,⟨rfl,hstB,hstepB,hokB,by rw [hckB,h0],hmB⟩⟩
          simp only [hinst',hfind]
          rw [if_pos (by omega)]
        · rw [if_neg h0] at hr
          subst hr
          simp only at he
          generalize he3 : closSem.evaluate (es,[],sB) = q at he
          obtain ⟨r3,sC⟩ := q
          have hr3 : r3 ≠ cxTE := by rintro rfl; cases he; exact hres rfl
          have hP := (ih3 _ s1 vs _ sB es ⟨he1,rfl,rfl,hdo,rfl⟩).go he3 hr3 o1 o2 hokB hmB (a := []) (t := tB) (env' := [])
            (by rw [← compileList]; exact hi7) True.intro hstB
          rw [← compileList] at hP
          obtain ⟨ck,r,tC,fC,hrun,hrel⟩ := hP
          obtain ⟨ck8,res8,hrun8,hres8⟩ := hchain _ _ _ hrun
          refine ⟨ck+ck8,res8,tC,fC,?_,?_⟩
          · simp only [hinst',hfind]
            rw [if_neg (by omega)]
            simp only [bvlSem.dec_clock]
            rw [show s1.clock+(ck+ck8)-(0+1) = sB.clock+ck+ck8 by omega]
            exact hrun8
          · cases r3 with
            | Rerr e =>
              cases he
              obtain ⟨e',rfl,_⟩ := hrel.err
              simp only at hres8
              subst hres8
              exact hrel.pre hstepB
            | Rval us =>
              cases he
              obtain ⟨zs,rfl,hz⟩ := hrel.val
              simp only at hres8
              subst hres8
              refine ⟨⟨?_,True.intro⟩,hrel.st,hstepB.trans hrel.step,hrel.ok,hrel.clock,hrel.max⟩
              have hlen := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ hrun
              have hz0 : zs ≠ [] := by
                rintro rfl
                have h8 := compLength s.max_app es []
                simp only [List.length_nil] at hlen
                have hes : es = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hes
                simp only [closSem.do_install] at hdo
                repeat' split at hdo
                all_goals simp_all
              have hu0 : us ≠ [] := by
                rintro rfl; exact hz0 (nilR hz)
              rw [_root_.Aux.LAST_eq _ hu0,_root_.Aux.LAST_eq _ hz0]
              obtain ⟨u,a1,rfl⟩ := cxSnocForm us hu0
              obtain ⟨z,a2,rfl⟩ := cxSnocForm zs hz0
              have := cxRev hz
              simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at this
              simpa using this.1
    · simp only [if_neg hin] at he ⊢
      by_cases hfo : op = .ThunkOp ast.ForceThunk
      · subst hfo
        simp only [if_true] at he ⊢
        refine cxSeq hx (run2 := fun ws => cxE [bvl.Force (num_stubs s.max_app-2) 0] (ws++env')) ?_ ?_
        · intro ws st st' _ h
          simp only [cxE]; rw [bvlSem.evaluate_def.2.2.2.2.1,h]
        · intro ws t2 f2 hv hst hstep hok hm
          exact cxForce hv hst hok hm (fun w hd => ih2 _ s1 vs _ w ⟨he1,rfl,hin,rfl,hd,rfl⟩) he hres
      · simp only [if_neg hfo] at he ⊢
        refine cxSeq hx (run2 := fun ws st =>
          match bvlSem.do_app (compile_op op) (REVERSE ws) st with
          | .Rerr err => (.Rerr err,st)
          | .Rval (x,s) => (.Rval [x],s)) ?_ ?_
        · intro ws st st' _ h
          simp only [cxE]; rw [opEval,h]; rfl
        · intro ws t2 f2 hv hst hstep hok hm
          have hargs : LIST_REL (v_rel s1.max_app f2 t2.refs t2.code) vs.reverse ws.reverse := by
            rw [hm]; exact cxRev hv
          cases hdo : closSem.do_app op (REVERSE vs) s1 with
          | Rerr err =>
            rw [hdo] at he
            have herr : err ≠ .Rabort .Rtype_error := by rintro rfl; cases he; exact hres rfl
            obtain ⟨e,hb,hrel⟩ := clos_to_bvlProof.do_app_err op vs.reverse s1 {t2 with clock := s1.clock} f2 ws.reverse err
              ⟨hdo,herr,hst,hargs⟩
            cases he
            refine cxStop ?_ (cxSame (res' := .Rerr e) hst hok hm (by rw [hm] at hrel; exact hrel))
            simp only [show bvlSem.do_app (compile_op op) (REVERSE ws) {t2 with clock := s2.clock} = _ from hb]
          | Rval p =>
            obtain ⟨v,s3⟩ := p
            rw [hdo] at he; cases he
            obtain ⟨w,t3,f3,hb,hw,hst3,hstep3⟩ := cxOp (t := {t2 with clock := s1.clock}) hst hargs hdo
            obtain ⟨k1,k2,k3,_,_⟩ := closSem.do_app_const hdo
            have k4 := (bvlSem.do_app_const _ _ _ _ _ hb).1
            refine cxStop (res' := .Rval [w]) (t2 := t3) ?_ ⟨⟨by rw [← hm]; exact hw,True.intro⟩,hst3,hstep3,?_,by rw [k1,k4],k2.trans hm⟩
            · simp only [show bvlSem.do_app (compile_op op) (REVERSE ws) {t2 with clock := s1.clock} = _ from hb]
            · unfold cxOk; rw [k3]; exact hok

theorem cxAll : (∀ p : List exp × List C × closSem.state κ φ, cxP0 p) ∧ ∀ l x args (s : closSem.state κ φ), cxP1 l x args s := by
  apply closSem.evaluate_ind
  refine ⟨cxNilCase,?_,cxVarCase,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro x y xs env s ⟨h2,h1⟩; exact cxConsCase h2 h1
  · rintro tr x1 x2 x3 env s ⟨h3,h2,h1⟩; exact cxIfCase h3 h2 h1
  · rintro tr xs x env s ⟨h2,h1⟩; exact cxLetCase h2 h1
  · rintro tr x env s h1; exact cxRaiseCase h1
  · rintro tr x y env s ⟨h2,h1⟩; exact cxHandleCase h2 h1
  · rintro tr op xs env s ⟨h3,h2,h1⟩; exact cxOpCase h3 h2 h1
  · intros; exact cxFnCase
  · rintro n l w fns x env s h; exact cxLetrecCase h
  · rintro tr l x args env s ⟨h3,h2,h1⟩; exact cxAppExp h3 h2 h1
  · rintro tr x env s h; exact cxTickCase h
  · rintro tr k d xs env s ⟨h2,h1⟩; exact cxCallCase h2 h1
  · intro l x s res s2 t env ys y f _ _ _ _ ha _ h0
    exact False.elim (h0 (listLen ha).symm)
  · rintro l x v vs s ⟨h1,h0⟩; exact cxAppCase h1 h0
end
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
/- HOL4: (!tmp xs env ^s1 aux1 (t1:('c,'ffi) bvlSem$state) env' f1 res s2 ys aux2.
    (tmp = (xs,env,s1)) ∧
    (evaluate (xs,env,s1) = (res,s2)) /\ res <> Rerr(Rabort Rtype_error) /\
    (compile_exps s1.max_app xs aux1 = (ys,aux2)) /\
    every_Fn_SOME xs ∧ FEVERY (λp. every_Fn_SOME [FST (SND (SND p))]) s1.code ∧
    every_Fn_vs_SOME xs ∧ FEVERY (λp. every_Fn_vs_SOME [FST (SND (SND p))]) s1.code ∧
    code_installed aux2 t1.code /\
    env_rel s1.max_app f1 t1.refs t1.code env env' /\
    state_rel f1 s1 t1 ==>
    ?ck res' t2 f2.
       (evaluate (ys,env',t1 with clock := s1.clock + ck) = (res',t2)) /\
       result_rel (LIST_REL (v_rel s1.max_app f2 t2.refs t2.code)) (v_rel s1.max_app f2 t2.refs t2.code) res res' /\
       state_rel f2 s2 t2 /\
       f1 SUBMAP f2 /\
       (FDIFF t1.refs (FRANGE f1)) SUBMAP (FDIFF t2.refs (FRANGE f2)) ∧
       FEVERY (λp. every_Fn_SOME [FST (SND (SND p))]) s2.code ∧
       FEVERY (λp. every_Fn_vs_SOME [FST (SND (SND p))]) s2.code ∧
       s2.clock = t2.clock) ∧
  (!loc_opt func args ^s1 res s2 env (t1:('c,'ffi) bvlSem$state) args' func' f1.
    evaluate_app loc_opt func args s1 = (res,s2) ∧
    res ≠ Rerr(Rabort Rtype_error) ∧
    FEVERY (λp. every_Fn_SOME [FST (SND (SND p))]) s1.code ∧
    FEVERY (λp. every_Fn_vs_SOME [FST (SND (SND p))]) s1.code ∧
    v_rel s1.max_app f1 t1.refs t1.code func func' ∧
    LIST_REL (v_rel s1.max_app f1 t1.refs t1.code) args args' ∧
    state_rel f1 s1 t1
    ⇒
    ?ck res' t2 f2.
      (LENGTH args' ≠ 0 ⇒
        case loc_opt of
         | NONE =>
             evaluate
                   ([mk_cl_call (Var (LENGTH args')) (GENLIST Var (LENGTH args'))],
                     args' ++ [func'] ++ env,
                     t1 with clock := s1.clock + ck) =
               (res',t2)
          | SOME loc =>
              (case find_code (SOME (loc + num_stubs s1.max_app)) (args' ++ [func']) t1.code of
                    NONE => (Rerr(Rabort Rtype_error),t2)
                  | SOME (args,exp) =>
                      if s1.clock + ck < (LENGTH args') then (Rerr(Rabort Rtimeout_error),t1 with clock := 0)
                      else evaluate ([exp],args,t1 with clock := s1.clock + ck - LENGTH args')) =
                (res',t2)) ∧
      result_rel (LIST_REL (v_rel s1.max_app f2 t2.refs t2.code)) (v_rel s1.max_app f2 t2.refs t2.code) res res' ∧
      state_rel f2 s2 t2 ∧
      f1 ⊑ f2 ∧
      FDIFF t1.refs (FRANGE f1) ⊑ FDIFF t2.refs (FRANGE f2) ∧
      FEVERY (λp. every_Fn_SOME [FST (SND (SND p))]) s2.code ∧
      FEVERY (λp. every_Fn_vs_SOME [FST (SND (SND p))]) s2.code ∧
      s2.clock = t2.clock) -/
theorem compile_exps_correct {κ φ : Type} :
    (∀ tmp xs env (s1 : closSem.state κ φ) aux1 (t1 : bvlSem.state κ φ) env' f1 res s2 ys aux2,
        (tmp = (xs, env, s1)) ∧
        (closSem.evaluate (xs, env, s1) = (res, s2)) ∧ res ≠ .Rerr (.Rabort .Rtype_error) ∧
        (compile_exps s1.max_app xs aux1 = (ys, aux2)) ∧
        every_Fn_SOME xs ∧ FEVERY (fun p => every_Fn_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
        every_Fn_vs_SOME xs ∧ FEVERY (fun p => every_Fn_vs_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
        code_installed aux2 t1.code ∧
        env_rel s1.max_app f1 t1.refs t1.code env env' ∧
        state_rel f1 s1 t1 →
        ∃ ck res' t2 f2,
           (bvlSem.evaluate (ys, env', { t1 with clock := s1.clock + ck }) = (res', t2)) ∧
           semanticPrimitivesProps.result_rel (LIST_REL (v_rel s1.max_app f2 t2.refs t2.code)) (v_rel s1.max_app f2 t2.refs t2.code) res res' ∧
           state_rel f2 s2 t2 ∧
           SUBMAP f1 f2 ∧
           SUBMAP (FDIFF t1.refs (FRANGE f1)) (FDIFF t2.refs (FRANGE f2)) ∧
           FEVERY (fun p => every_Fn_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s2.code ∧
           FEVERY (fun p => every_Fn_vs_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s2.code ∧
           s2.clock = t2.clock) ∧
      (∀ loc_opt func args (s1 : closSem.state κ φ) res s2 env (t1 : bvlSem.state κ φ) args' func' f1,
        closSem.evaluate_app loc_opt func args s1 = (res, s2) ∧
        res ≠ .Rerr (.Rabort .Rtype_error) ∧
        FEVERY (fun p => every_Fn_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
        FEVERY (fun p => every_Fn_vs_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
        v_rel s1.max_app f1 t1.refs t1.code func func' ∧
        LIST_REL (v_rel s1.max_app f1 t1.refs t1.code) args args' ∧
        state_rel f1 s1 t1 →
        ∃ ck res' t2 f2,
          (LENGTH args' ≠ 0 →
            match loc_opt with
             | none =>
                 bvlSem.evaluate
                       ([mk_cl_call (bvl.Var (LENGTH args')) (GENLIST bvl.Var (LENGTH args'))],
                         args' ++ [func'] ++ env,
                         { t1 with clock := s1.clock + ck }) =
                   (res', t2)
             | some loc =>
                  (match bvlSem.find_code (some (loc + num_stubs s1.max_app)) (args' ++ [func']) t1.code with
                      | none => (.Rerr (.Rabort .Rtype_error), t2)
                      | some (args, exp) =>
                          if s1.clock + ck < (LENGTH args') then (.Rerr (.Rabort .Rtimeout_error), { t1 with clock := 0 })
                          else bvlSem.evaluate ([exp], args, { t1 with clock := s1.clock + ck - LENGTH args' })) =
                    (res', t2)) ∧
          semanticPrimitivesProps.result_rel (LIST_REL (v_rel s1.max_app f2 t2.refs t2.code)) (v_rel s1.max_app f2 t2.refs t2.code) res res' ∧
          state_rel f2 s2 t2 ∧
          SUBMAP f1 f2 ∧
          SUBMAP (FDIFF t1.refs (FRANGE f1)) (FDIFF t2.refs (FRANGE f2)) ∧
          FEVERY (fun p => every_Fn_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s2.code ∧
          FEVERY (fun p => every_Fn_vs_SOME [Prod.fst (Prod.snd (Prod.snd p))]) s2.code ∧
          s2.clock = t2.clock) := by
  obtain ⟨hP,hQ⟩ := cxAll (κ := κ) (φ := φ)
  constructor
  · rintro _ xs env s1 aux1 t1 env' f1 res s2 ys aux2 ⟨rfl,he,hres,hc,h1,h2,h3,h4,hi,henv,hs⟩
    obtain ⟨ck,res',t2,f2,hrun,hrel⟩ := hP (xs,env,s1) res s2 aux1 t1 env' f1 he hres h1 h3 ⟨h2,h4⟩
      (by simp only [hc]; exact hi) henv hs
    simp only [hc] at hrun hrel
    exact ⟨ck,res',t2,f2,hrun,hrel.res,hrel.st,hrel.step.maps.1,hrel.step.maps.2,hrel.ok.1,hrel.ok.2,hrel.clock⟩
  · rintro loc x args s1 res s2 env t1 ys y f1 ⟨he,hres,h2,h4,hx,ha,hs⟩
    by_cases h0 : ys.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      obtain rfl : args = [] := List.eq_nil_of_length_eq_zero (listLen ha)
      rw [closSem.evaluate_app_NIL] at he
      cases he
      exact ⟨0,.Rval [y],{t1 with clock := s1.clock},f1,fun h => False.elim (h rfl),⟨hx,True.intro⟩,hs,
        (cxStep.refl f1 t1.refs t1.code).maps.1,(cxStep.refl f1 t1.refs t1.code).maps.2,h2,h4,rfl⟩
    · obtain ⟨ck,res',t2,f2,hrun,hrel⟩ := hQ loc x args s1 res s2 t1 env ys y f1 he hres ⟨h2,h4⟩ hx ha hs h0
      refine ⟨ck,res',t2,f2,fun _ => ?_,hrel.res,hrel.st,hrel.step.maps.1,hrel.step.maps.2,hrel.ok.1,hrel.ok.2,hrel.clock⟩
      cases loc with
      | none => exact hrun
      | some l =>
        simp only [cxAppRun] at hrun
        simp only [LENGTH]
        cases hf : bvlSem.find_code (some (l+num_stubs s1.max_app)) (ys++[y]) t1.code with
        | none => rw [hf] at hrun; cases hrun; rfl
        | some p => rw [hf] at hrun; exact hrun

/- HOL4: ∀c n aux n7 aux7.
    build_aux n c aux = (n7,aux7++aux) ⇒
    (MAP FST aux7) = (REVERSE (GENLIST ($+ n o $* 2) (LENGTH c))) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem auxTail (n a : Nat) (k : List (Nat × bvl.exp)) (aux b : List (Nat × Nat × bvl.exp)) :
    build_aux n k aux = (a, b) → ∃ z, b = z ++ aux := by
  induction k generalizing n aux with
  | nil => intro h; cases h; exact ⟨[],rfl⟩
  | cons x xs ih =>
    intro h
    rw [build_aux] at h
    obtain ⟨l,rfl⟩ := ih _ _ h
    exact ⟨l ++ [(n,x)],by simp⟩

theorem domainInit (max_app : Nat) :
    sptree.domain (clos_to_bvl.init_code max_app) = count (max_app + max_app * (max_app - 1) / 2) := by
  apply _root_.Aux.set_ext
  intro x
  rw [_root_.Aux.domain_iff,clos_to_bvl.init_code,_root_.Aux.lookup_fromList]
  have h := triangle_table_size max_app (fun t p => (t-p+1, generate_partial_app_closure_fn t p))
  rw [flat,LENGTH] at h
  have he {α : Type} (l : List α) : (∃ v, l[x]? = some v) ↔ x < l.length := by
    by_cases hx : x < l.length
    · exact iff_of_true ⟨_, List.getElem?_eq_getElem hx⟩ hx
    · simp [List.getElem?_eq_none (by omega : l.length ≤ x), hx]
  rw [he,List.length_append,h,_root_.Aux.length_GENLIST]
  rfl
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem build_aux_thm :
    ∀ c n aux n7 aux7,
      build_aux n c aux = (n7, aux7 ++ aux) →
      (MAP Prod.fst aux7) = (REVERSE (GENLIST (fun i => n + 2 * i) (LENGTH c))) := by
  intro c
  induction c with
  | nil =>
    intro n a k b h
    simp [build_aux] at h
    have : b = [] := List.append_cancel_right (show b ++ a = [] ++ a by simp [← h.2])
    simp [this,GENLIST,LENGTH,MAP,REVERSE]
  | cons x xs ih =>
    intro n a k b h
    rw [build_aux] at h
    obtain ⟨z,hz⟩ := auxTail _ _ _ _ _ h
    have e : b = z ++ [(n,x)] := List.append_cancel_right (by simpa using hz : b ++ a = (z ++ [(n,x)]) ++ a)
    rw [hz] at h
    specialize ih _ _ _ _ h
    rw [e,LENGTH,List.length_cons,genCons]
    simp only [MAP,REVERSE] at *
    simp [ih,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/- HOL4: ∀n ls acc m aux x.
    build_aux n ls acc = (m,aux) ∧ MEM x aux ⇒
     MEM (SND x) ls ∨ MEM x acc -/
theorem MEM_build_aux_imp_SND_MEM :
    ∀ n ls acc m aux x,
      build_aux n ls acc = (m, aux) ∧ MEM x aux →
       MEM (Prod.snd x) ls ∨ MEM x acc := by
  intro n ls
  induction ls generalizing n with
  | nil => simp [build_aux,MEM]; grind
  | cons a l ih =>
    rintro acc m aux x ⟨h,hx⟩
    rw [build_aux] at h
    have := ih _ _ _ _ _ ⟨h,hx⟩
    simp [MEM] at *
    grind

/- HOL4: compile_exps max_app xs aux = (c,aux1) ⇒
  LENGTH c = LENGTH xs ∧ ∃ys. aux1 = ys ++ aux -/
theorem lemma (max_app : Nat) (xs : List exp) (aux aux1 : List (Nat × Nat × bvl.exp))
    (c : List bvl.exp) :
    compile_exps max_app xs aux = (c, aux1) →
      LENGTH c = LENGTH xs ∧ ∃ ys, aux1 = ys ++ aux := by
  intro h
  have l := compLength max_app xs aux
  have s := compSuffix max_app xs aux
  rw [h] at l s
  exact ⟨l,_,s⟩

/- HOL4: build_aux n k aux = (a,b) ⇒
  ∃z. b = z ++ aux -/
theorem lemma2 (n a : Nat) (k : List (Nat × bvl.exp)) (aux b : List (Nat × Nat × bvl.exp)) :
    build_aux n k aux = (a, b) →
      ∃ z, b = z ++ aux := by
  exact auxTail n a k aux b

/- HOL4: ∀max_app xs aux ys aux2.
    compile_exps max_app xs aux = (ys,aux2++aux) ⇒
    MAP FST aux2 = MAP ((+) (num_stubs max_app)) (REVERSE(code_locs xs)) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem locCons (x : exp) (l : List exp) :
    code_locs (x::l) = code_locs [x] ++ code_locs l := by
  cases l <;> simp [code_locs]

theorem fnsLength (m : Nat) (xs : List (Nat × exp)) (a : clos_to_bvl.Aux.Code) :
    (clos_to_bvl.Aux.compileFns m xs a).1.length = xs.length := by
  induction xs generalizing a with
  | nil => simp [clos_to_bvl.Aux.compileFns]
  | cons x xs ih => rcases x with ⟨n,x⟩; simp [clos_to_bvl.Aux.compileFns,ih]

theorem len2 {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β)
    (h : ys.length = xs.length) : (MAP2 f xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [MAP2]
  | cons a xs ih => cases ys <;> simp_all [MAP2]

theorem buildKeys (xs : List (Nat × bvl.exp)) (n : Nat) (a : clos_to_bvl.Aux.Code) :
    (build_aux n xs a).2.map Prod.fst =
      (GENLIST (fun i => n+2*i) xs.length).reverse ++ a.map Prod.fst := by
  obtain ⟨z,hz⟩ := auxTail n _ xs a _ rfl
  have h := build_aux_thm xs n a (build_aux n xs a).1 z (by rw [← hz])
  rw [hz,List.map_append]
  exact congrArg (· ++ _) h

theorem compiledKeys (m : Nat) (l : List exp) (a : clos_to_bvl.Aux.Code) :
    (compile_exp_list m l a).2.map Prod.fst =
    (code_locs l).reverse.map (Nat.add (num_stubs m)) ++ a.map Prod.fst := by
  induction l, a using compile_exp_list.induct m
    (motive_1 := fun x a => (compile_exp_sing m x a).2.map Prod.fst =
      (code_locs [x]).reverse.map (Nat.add (num_stubs m)) ++ a.map Prod.fst)
    (motive_2 := fun xs a => (clos_to_bvl.Aux.compileFns m xs a).2.map Prod.fst =
      (code_locs (xs.map Prod.snd)).reverse.map (Nat.add (num_stubs m)) ++ a.map Prod.fst)
  all_goals
    first | rw [compile_exp_sing] | rw [compile_exp_list] | rw [clos_to_bvl.Aux.compileFns]
  case' case16 => rw [locCons]
  case' case18 => rw [List.map_cons,locCons]
  case' case12 t p w x a l vs f g rest ys a' hf u a'' z d hx ns hb ih1 ih2 =>
    have hl := fnsLength m (f::g::rest) a
    rw [hf] at hl
    have h := buildKeys (MAP2 (code_for_recc_case ((f::g::rest).length + vs.length)) ns ys) l a'
    rw [hb,len2 _ _ _ (by simpa [ns] using hl)] at h
  all_goals try cases ‹Option Nat›
  all_goals simp_all +zetaDelta only [code_locs, List.reverse_append, List.map_append,
    List.append_assoc, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil,
    List.map_cons, List.reverse_cons, List.cons_append, MAP, LENGTH, GENLIST, SNOC]
  all_goals simp [gen,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Function.comp_def]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_exps_code_locs :
    ∀ max_app xs aux ys aux2,
      compile_exps max_app xs aux = (ys, aux2 ++ aux) →
      MAP Prod.fst aux2 = MAP (Nat.add (num_stubs max_app)) (REVERSE (code_locs xs)) := by
  intro m xs a ys b he
  have h := compiledKeys m xs a
  rw [← compileList,he] at h
  simp only [List.map_append] at h
  exact List.append_cancel_right h

/- HOL4: 0 < max_app ⇒
   (!n.
      n < max_app ⇒ lookup (generic_app_fn_location n) (init_code max_app) = SOME (n + 2, generate_generic_app max_app n)) ∧
   (!tot n.
      tot < max_app ∧ n < tot ⇒
        lookup (partial_app_fn_location max_app tot n) (init_code max_app) =
          SOME (tot - n + 1, generate_partial_app_closure_fn tot n)) -/
theorem init_code_ok (max_app : Nat) :
    0 < max_app →
      (∀ n,
         n < max_app → sptree.lookup (generic_app_fn_location n) (clos_to_bvl.init_code max_app) = some (n + 2, generate_generic_app max_app n)) ∧
      (∀ tot n,
         tot < max_app ∧ n < tot →
           sptree.lookup (partial_app_fn_location max_app tot n) (clos_to_bvl.init_code max_app) =
             some (tot - n + 1, generate_partial_app_closure_fn tot n)) := by
  intro _
  constructor
  · intro n hn
    rw [clos_to_bvl.init_code,_root_.Aux.lookup_fromList,generic_app_fn_location,
      List.getElem?_append_left (by simpa [gen]),List.getElem?_eq_getElem (by simpa [gen])]
    simp [gen]
  · rintro t n ⟨ht,hn⟩
    rw [clos_to_bvl.init_code,_root_.Aux.lookup_fromList,partial_app_fn_location,
      List.getElem?_append_right (by rw [_root_.Aux.length_GENLIST]; omega),
      _root_.Aux.length_GENLIST,show max_app + t*(t-1)/2+n-max_app = n+t*(t-1)/2 by omega,← flat]
    have h := triangle_el_no_suff n t max_app
      (fun t p => (t-p+1,generate_partial_app_closure_fn t p)) () ⟨hn,ht⟩
    have he := triangle_div_lemma _ _ _ ⟨ht,hn⟩
    rw [el _ _ (by rw [show List.length _ = _ from triangle_table_size _ _]; exact he)] at h
    rw [List.getElem?_eq_getElem (by rw [show List.length _ = _ from triangle_table_size _ _]; exact he),h]

/- HOL4: ∀max_app x. x ∈ domain (init_code max_app) ⇒ x < (num_stubs max_app) -/
theorem domain_init_code_lt_num_stubs :
    ∀ max_app x, x ∈ sptree.domain (clos_to_bvl.init_code max_app) → x < (num_stubs max_app) := by
  intro m x hx
  rw [domainInit m] at hx
  change x < m + m * (m-1) / 2 at hx
  unfold num_stubs
  omega

/- HOL4: 0 < max_app ⇒ domain (init_code max_app) = count (max_app + max_app * (max_app - 1) DIV 2) -/
theorem domain_init_code (max_app : Nat) :
    0 < max_app → sptree.domain (clos_to_bvl.init_code max_app) = count (max_app + max_app * (max_app - 1) / 2) := by
  exact fun _ => domainInit _

/- HOL4: MAP FST (add_metadata md xs) = MAP FST xs /\
  MAP (FST o SND o SND) (add_metadata md xs) = MAP (SND o SND) xs -/
theorem add_metadata_projections {α β γ δ : Type} (md : δ) (xs : List (α × β × γ)) :
    MAP Prod.fst (add_metadata md xs) = MAP Prod.fst xs ∧
      MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (add_metadata md xs) = MAP (Prod.snd ∘ Prod.snd) xs := by
  simp [add_metadata,MAP,Function.comp_def]

/- HOL4: ∀ls.
  MAP FST (compile_prog max_app ls) =
  MAP ((+)(num_stubs max_app) o FST) ls ++
  MAP ((+)(num_stubs max_app)) (REVERSE (code_locs (MAP (FST o SND o SND) ls))) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem firstMap2 {α β γ δ : Type} (f : α → β → γ × δ) (g : α → γ)
    (h : ∀ a b, (f a b).1 = g a) (xs : List α) (ys : List β)
    (hl : ys.length = xs.length) : (MAP2 f xs ys).map Prod.fst = xs.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [MAP2]
  | cons x xs ih => cases ys <;> simp_all [MAP2]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_prog_code_locs (max_app : Nat) :
    ∀ ls,
      MAP Prod.fst (compile_prog max_app ls) =
      MAP (Nat.add (num_stubs max_app) ∘ Prod.fst) ls ++
      MAP (Nat.add (num_stubs max_app)) (REVERSE (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) ls))) := by
  intro l
  have h := compiledKeys max_app (l.map (fun z => z.2.2.1)) []
  rw [← compileList,List.map_nil,List.append_nil] at h
  simp only [compile_prog,MAP,List.map_append,REVERSE]
  congr 1
  · apply firstMap2
    · rintro ⟨n,k,e,md⟩ b; cases md; exact Nat.add_comm _ _
    · rw [compLength,List.length_map]
  · simpa [Function.comp_def] using h

/- HOL4: !xs ys zs. PERM (xs ++ ys) zs ==> PERM (code_merge xs ys) zs -/
theorem IMP_PERM_code_merge {α : Type} :
    ∀ (xs ys zs : List (Nat × α)), PERM (xs ++ ys) zs → PERM (code_merge xs ys) zs := by
  intro xs ys zs h
  rw [_root_.Aux.PERM_iff] at *
  apply List.Perm.trans _ h
  clear h
  fun_induction code_merge xs ys <;> simp_all
  all_goals first
    | exact List.Perm.cons _ (by assumption)
    | rename_i x xs y ys _ ih
      exact (List.Perm.cons y ih).trans (List.perm_middle (l₁ := x::xs)).symm

/- HOL4: !xs1 xs2 xs3 ts1 ts2.
      code_split xs1 xs2 xs3 = (ts1,ts2) ==>
      PERM (ts1 ++ ts2) (xs2 ++ xs3 ++ xs1) -/
theorem code_split_IMP_PERM {α : Type} :
    ∀ (xs1 xs2 xs3 ts1 ts2 : List α),
      code_split xs1 xs2 xs3 = (ts1, ts2) →
      PERM (ts1 ++ ts2) (xs2 ++ xs3 ++ xs1) := by
  intro xs
  induction xs with
  | nil => intro l r a b h; cases h; simp [_root_.Aux.PERM_iff]
  | cons x xs ih =>
    intro l r a b h
    have hp := (_root_.Aux.PERM_iff ..).mp (ih (x::r) l _ _ h)
    rw [_root_.Aux.PERM_iff]
    apply hp.trans
    simp only [List.cons_append]
    exact (List.Perm.cons x (List.perm_append_comm.append_right xs)).trans List.perm_middle.symm

/- HOL4: !xs. PERM (code_sort xs) xs -/
theorem PERM_code_sort {α : Type} :
    ∀ (xs : List (Nat × α)), PERM (code_sort xs) xs := by
  intro xs
  fun_induction code_sort xs with
  | case1 => exact fun _ => rfl
  | case2 => exact fun _ => rfl
  | case3 x y xs p ih1 ih2 =>
    apply IMP_PERM_code_merge
    rw [_root_.Aux.PERM_iff] at *
    exact (ih1.append ih2).trans ((_root_.Aux.PERM_iff ..).mp
      (code_split_IMP_PERM xs [x] [y] p.1 p.2 rfl))

/- HOL4: LIST_TO_SET (MAP f (code_sort x)) = set (MAP f x) -/
theorem set_MAP_code_sort {α β : Type} (f : (Nat × α) → β) (x : List (Nat × α)) :
    LIST_TO_SET (MAP f (code_sort x)) = LIST_TO_SET (MAP f x) := by
  apply _root_.Aux.set_ext
  intro x'
  exact (((_root_.Aux.PERM_iff ..).mp (PERM_code_sort x)).map f).mem_iff

/- HOL4: ALL_DISTINCT (MAP FST (code_sort xs)) <=> ALL_DISTINCT (MAP FST xs) -/
theorem ALL_DISTINCT_code_sort {α : Type} (xs : List (Nat × α)) :
    ALL_DISTINCT (MAP Prod.fst (code_sort xs)) ↔ ALL_DISTINCT (MAP Prod.fst xs) := by
  rw [_root_.Aux.ALL_DISTINCT_iff,_root_.Aux.ALL_DISTINCT_iff]
  exact (((_root_.Aux.PERM_iff ..).mp (PERM_code_sort xs)).map Prod.fst).nodup_iff

/- HOL4: !xs ys.
      PERM xs ys ==> ALL_DISTINCT (MAP FST xs) ==>
      fromAList xs = fromAList ys -/
theorem PERM_IMP_fromAList_EQ_fromAList {α : Type} :
    ∀ (xs ys : List (Nat × α)),
      PERM xs ys → ALL_DISTINCT (MAP Prod.fst xs) →
      sptree.fromAList xs = sptree.fromAList ys := by
  intro xs ys hp hd
  have wf (l : List (Nat × α)) : sptree.wf (sptree.fromAList l) := by
    induction l with
    | nil => simp [sptree.fromAList,sptree.wf]
    | cons x xs ih =>
      rcases x with ⟨k,v⟩
      rw [sptree.fromAList]
      exact _root_.Aux.M3PartA.wf_insert _ _ _ ih
  apply _root_.Aux.M3PartA.tree_eq_of_lookup (wf xs) (wf ys)
  intro k
  rw [_root_.Aux.lookup_fromAList,_root_.Aux.lookup_fromAList]
  exact alookEq ((_root_.Aux.PERM_iff ..).mp hp) hd _

/- HOL4: ALL_DISTINCT (MAP FST xs) ==>
    fromAList (code_sort xs) = fromAList xs -/
theorem fromAList_code_sort {α : Type} (xs : List (Nat × α)) :
    ALL_DISTINCT (MAP Prod.fst xs) →
      sptree.fromAList (code_sort xs) = sptree.fromAList xs := by
  intro h
  exact PERM_IMP_fromAList_EQ_fromAList _ _ (PERM_code_sort xs) ((ALL_DISTINCT_code_sort xs).mpr h)

/- HOL4: ∀i ls. ls <> [] ==> (MAP FST (chain_exps i ls) = MAP ((+)i) (COUNT_LIST (LENGTH ls))) -/
theorem MAP_FST_chain_exps :
    ∀ i ls, ls ≠ [] → (MAP Prod.fst (chain_exps i ls) = MAP (Nat.add i) (COUNT_LIST (LENGTH ls))) := by
  intro i ls
  induction ls generalizing i with
  | nil => simp
  | cons a ls ih =>
    intro _
    cases ls with
    | nil => rfl
    | cons b l =>
      rw [chain_exps, MAP, List.map_cons]
      specialize ih (i+1) (by simp)
      simp only [MAP] at ih
      rw [ih]
      simp only [LENGTH,List.length_cons,COUNT_LIST,MAP,List.map_cons,List.map_map]
      congr 2
      apply List.map_congr_left
      intro x _
      simp [Function.comp_def,Nat.add_assoc,Nat.add_comm]

/- HOL4: ∀i ls. (MAP FST (chain_exps i ls) = MAP ((+)i) (COUNT_LIST (MAX 1 (LENGTH ls)))) -/
theorem MAP_FST_chain_exps_any :
    ∀ i ls, (MAP Prod.fst (chain_exps i ls) = MAP (Nat.add i) (COUNT_LIST (max 1 (LENGTH ls)))) := by
  intro i ls
  by_cases h : ls = []
  · subst ls; rfl
  · rw [MAP_FST_chain_exps i ls h, Nat.max_eq_right (show 1 ≤ LENGTH ls by cases ls <;> simp_all [LENGTH])]

/- HOL4: ∀n es. code_locs (MAP (FST o SND o SND) (chain_exps n es)) = code_locs es -/
theorem chain_exps_code_locs :
    ∀ n es, code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n es)) = code_locs es := by
  intro i es
  induction es generalizing i with
  | nil => simp [chain_exps,MAP,code_locs]
  | cons a es ih =>
    cases es with
    | nil => rfl
    | cons b l =>
      rw [chainCons]
      have hn := chainNE (i+1) b l
      specialize ih (i+1)
      generalize MAP _ (chain_exps (i+1) (b::l)) = q at *
      cases q with
      | nil => contradiction
      | cons z zs =>
        rw [code_locs, ih]
        simp [code_locs]

/- HOL4: ALL_DISTINCT (MAP FST (chain_exps i ls)) -/
theorem chain_exps_ALL_DISTINCT (i : Nat) (ls : List exp) :
    ALL_DISTINCT (MAP Prod.fst (chain_exps i ls)) := by
  rw [MAP_FST_chain_exps_any,_root_.Aux.COUNT_LIST_eq,_root_.Aux.ALL_DISTINCT_iff]
  exact _root_.Aux.nodup_map_inj _ (fun _ _ h => Nat.add_left_cancel h) List.nodup_range

/- HOL4: !n xs. EVERY ($<= n) (MAP FST (chain_exps n xs)) -/
theorem chain_exps_LE :
    ∀ n xs, EVERY (fun x => n ≤ x) (MAP Prod.fst (chain_exps n xs)) := by
  intro n xs
  rw [MAP_FST_chain_exps_any,_root_.Aux.EVERY_iff]
  intro x h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_add_right _ _

/- HOL4: !n xs. xs <> [] ==> EVERY ($> (n + LENGTH xs)) (MAP FST (chain_exps n xs)) -/
theorem chain_exps_GT :
    ∀ n xs, xs ≠ [] → EVERY (fun x => n + LENGTH xs > x) (MAP Prod.fst (chain_exps n xs)) := by
  intro n xs hn
  rw [MAP_FST_chain_exps _ _ hn,_root_.Aux.EVERY_iff,_root_.Aux.COUNT_LIST_eq]
  intro x h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact Nat.add_lt_add_left (List.mem_range.mp hi) _

/- HOL4: compile_common c e = (c', p) ==>
  ALL_DISTINCT (MAP FST p ++ code_locs (MAP (FST o SND o SND) p)) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem bagMem {α : Type} (l : List α) (x : α) : x ∈ l ↔ 0 < LIST_TO_BAG l x := by
  induction l with
  | nil => simp [LIST_TO_BAG,EMPTY_BAG]
  | cons a l ih =>
    simp [LIST_TO_BAG,BAG_INSERT,ih]
    split <;> grind

theorem bagDistinct {α : Type} (l : List α) :
    ALL_DISTINCT l ↔ ∀ x, LIST_TO_BAG l x ≤ 1 := by
  induction l with
  | nil => simp [ALL_DISTINCT,LIST_TO_BAG,EMPTY_BAG]
  | cons a l ih =>
    rw [ALL_DISTINCT,ih,bagMem,LIST_TO_BAG]
    unfold BAG_INSERT
    constructor
    · intro h x
      have := h.2 x
      split <;> grind
    · intro h
      constructor
      · specialize h a; simp at h; omega
      · intro x; specialize h x; split at h <;> grind

theorem bagThin {α : Type} {a b : List α}
    (h : SUB_BAG (LIST_TO_BAG a) (LIST_TO_BAG b)) :
    (∀ x ∈ a, x ∈ b) ∧ (ALL_DISTINCT b → ALL_DISTINCT a) := by
  have he (x : α) : LIST_TO_BAG a x ≤ LIST_TO_BAG b x := h x _ (Nat.le_refl _)
  simp only [bagMem,bagDistinct]
  exact ⟨fun x hx => Nat.lt_of_lt_of_le hx (he x),fun hb x => Nat.le_trans (he x) (hb x)⟩

def thin {α : Type} (a b : List α) :=
  SUBSET (LIST_TO_SET a) (LIST_TO_SET b) ∧ (ALL_DISTINCT b → ALL_DISTINCT a)

theorem thinRefl {α : Type} (a : List α) : thin a a := ⟨fun _ h => h,id⟩

theorem thinAppend {α : Type} {a b c d : List α} (h : thin a b) (k : thin c d) :
    thin (a++c) (b++d) := by
  constructor
  · intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp (h.1 x) (k.1 x))
  · simp only [_root_.Aux.ALL_DISTINCT_iff,List.nodup_append]
    rintro ⟨l,r,e⟩
    exact ⟨(_root_.Aux.ALL_DISTINCT_iff ..).mp (h.2 ((_root_.Aux.ALL_DISTINCT_iff ..).mpr l)),
      (_root_.Aux.ALL_DISTINCT_iff ..).mp (k.2 ((_root_.Aux.ALL_DISTINCT_iff ..).mpr r)),
      fun x hx y hy => e x (h.1 _ hx) y (k.1 _ hy)⟩

theorem annOne (n : Nat) (e : exp) :
    [HD (clos_annotate.annotate n [e])] = clos_annotate.annotate n [e] := by
  simp [clos_annotate.annotate,clos_annotate.alt_free,clos_annotate.shift,HD]

theorem thinNil {α : Type} (a : List α) : thin [] a :=
  ⟨fun _ h => False.elim (List.not_mem_nil h),fun _ => True.intro⟩

theorem thinMap {a b : List Nat} (h : thin a b) : thin (a.map Nat.succ) (b.map Nat.succ) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨y,h.1 y hy,rfl⟩
  · rw [_root_.Aux.ALL_DISTINCT_iff,_root_.Aux.ALL_DISTINCT_iff]
    intro hb
    exact _root_.Aux.nodup_map_inj _ (fun _ _ e => Nat.succ.inj e)
      ((_root_.Aux.ALL_DISTINCT_iff ..).mp (h.2 ((_root_.Aux.ALL_DISTINCT_iff ..).mpr (hb.of_map _ (fun _ _ h e => h (congrArg Nat.succ e))))))

theorem swapEnd {α : Type} {a b c d : List α} (h : thin (a++c++b) d) :
    thin (a++b++c) d := by
  have hp : (a++b++c).Perm (a++c++b) := by
    rw [List.append_assoc,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  exact ⟨fun x hx => h.1 x (hp.mem_iff.mp hx),fun hd =>
    (_root_.Aux.ALL_DISTINCT_iff ..).mpr (hp.nodup_iff.mpr ((_root_.Aux.ALL_DISTINCT_iff ..).mp (h.2 hd)))⟩

theorem callsThin (xs ys : List exp) (g g' : num_set) (aux : List (Nat × Nat × exp))
    (h : clos_call.calls xs (g,[]) = (ys,g',aux)) :
    thin (code_locs ys ++ code_locs (aux.map (Prod.snd ∘ Prod.snd))) (code_locs xs) ∧
    thin (aux.map Prod.fst) ((code_locs xs).map Nat.succ) := by
  constructor
  · constructor
    · intro x hx
      simpa [code_locs,MEM] using clos_callProof.calls_code_locs_MEM _ _ _ _ h x (List.mem_append.mp hx)
    · intro d
      exact clos_callProof.calls_code_locs_ALL_DISTINCT _ _ _ _ h (by simpa [code_locs])
  · constructor
    · intro x hx
      obtain ⟨y,e,hy⟩ := (clos_callProof.calls_add_SUC_code_locs _ _ _ _ h x hx).resolve_left (by simp [LIST_TO_SET])
      exact List.mem_map.mpr ⟨y,hy,e.symm⟩
    · intro d
      exact clos_callProof.calls_ALL_DISTINCT _ _ _ _ ⟨h,by simp [ALL_DISTINCT],
        (_root_.Aux.ALL_DISTINCT_iff ..).mpr (((_root_.Aux.ALL_DISTINCT_iff ..).mp d).of_map _ (fun _ _ h e => h (congrArg Nat.succ e))),
        by simp [_root_.Aux.DISJOINT_iff,LIST_TO_SET]⟩

theorem earlyAnn (xs : List (Nat × Nat × exp × metadata)) :
    thin (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (clos_annotate.compile xs)))
      (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs)) := by
  induction xs with
  | nil => exact thinRefl _
  | cons p xs ih =>
    rcases p with ⟨a,n,e,b⟩
    simp only [clos_annotate.compile,MAP,List.map_cons,Function.comp_apply] at *
    rw [locCons,locCons e,annOne]
    exact thinAppend (clos_annotateProof.annotate_code_locs _ _) ih
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem commonRange (c d : config) (es : List exp) (p : List (Nat × Nat × exp × metadata))
    (hc : compile_common c es = (d,p)) :
    let l := MAP Prod.fst p ++ code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) p)
    ALL_DISTINCT l ∧ ∀ x ∈ l, x < d.next_loc := by
  let xs := clos_mti.compile c.do_mti c.max_app es
  let u := c.next_loc + max 1 xs.length
  let k := if u%2 = 0 then u else u+1
  let r := clos_number.renumber_code_locs_list k xs
  let w := clos_known.compile c.known_conf r.2
  let q := clos_call.compile c.do_call w.2
  let ys := q.1
  let a := q.2.2
  let b := chain_exps c.next_loc ys
  let zs := b ++ add_metadata empty_metadata a
  have hd : d.next_loc = r.1 := by rw [← (Prod.mk.inj hc).1]
  have hp : p = clos_annotate.compile zs := (Prod.mk.inj hc).2.symm
  have len : LENGTH ys = xs.length :=
    (clos_call.compile_LENGTH c.do_call w.2 _ _ rfl).symm.trans
      ((clos_knownProof.compile_LENGTH c.known_conf r.2 _ _ rfl).trans
        (clos_numberProof.renumber_code_locs_list_IMP_LENGTH k xs _ _ rfl))
  let ls := code_locs r.2
  have hk : EVEN k := by rw [_root_.Aux.EVEN_iff]; unfold k; split <;> omega
  have ev := clos_numberProof.renumber_code_locs_EVEN.1 k xs hk
  have nd := clos_numberProof.renumber_code_locs_list_distinct k xs
  have lt : k ≤ r.1 := clos_numberProof.renumber_code_locs_inc.1 _ _
  have bounds (x : Nat) (h : x ∈ ls) : k ≤ x ∧ x+1 < r.1 ∧ x%2 = 0 := by
    have e := (_root_.Aux.EVEN_iff ..).mp ((_root_.Aux.EVERY_iff ..).mp ev.2 x h)
    have e' : r.1 % 2 = 0 := (_root_.Aux.EVEN_iff ..).mp ev.1
    have l : x < r.1 := (_root_.Aux.EVERY_iff ..).mp nd.2.2 x h
    exact ⟨(_root_.Aux.EVERY_iff ..).mp nd.2.1 _ h,by omega,e⟩
  have small (x : Nat) (hx : x ∈ MAP Prod.fst b) : x < k := by
    unfold b at hx
    rw [MAP_FST_chain_exps_any,len,_root_.Aux.COUNT_LIST_eq] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    change c.next_loc + i < k
    unfold k u; split <;> omega
  have kl : thin (code_locs w.2) ls :=
    bagThin (clos_knownProof.compile_code_locs_bag c.known_conf r.2 _ _ rfl)
  have cl : thin (code_locs ys ++ code_locs (MAP (Prod.snd ∘ Prod.snd) a)) (code_locs w.2) ∧
      thin (MAP Prod.fst a) ((code_locs w.2).map Nat.succ) := by
    unfold ys a q clos_call.compile
    split
    · exact callsThin _ _ _ _ _ rfl
    · simp only [MAP,List.map_nil,code_locs,List.append_nil]
      exact ⟨thinRefl _,thinNil _⟩
  have th := thinAppend (thinRefl (MAP Prod.fst b)) (thinAppend cl.2 cl.1)
  have th' := thinAppend (thinRefl (MAP Prod.fst b)) (thinAppend (thinMap kl) kl)
  have ann := thinAppend (thinRefl (MAP Prod.fst zs)) (earlyAnn zs)
  have keys : MAP Prod.fst zs = MAP Prod.fst b ++ MAP Prod.fst a := by
    unfold zs MAP
    rw [List.map_append]
    exact congrArg _ (add_metadata_projections _ _).1
  have loc : code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) zs) =
      code_locs ys ++ code_locs (MAP (Prod.snd ∘ Prod.snd) a) := by
    unfold zs MAP
    rw [List.map_append,locAppend]
    exact congr (congrArg List.append (chain_exps_code_locs _ _)) (congrArg code_locs (add_metadata_projections _ _).2)
  rw [keys,loc,List.append_assoc,List.append_assoc] at ann
  have hls : ls.Nodup := (_root_.Aux.ALL_DISTINCT_iff ..).mp nd.1
  have distinct : ALL_DISTINCT (MAP Prod.fst b ++ (ls.map Nat.succ ++ ls)) := by
    rw [_root_.Aux.ALL_DISTINCT_iff,List.nodup_append,List.nodup_append]
    refine ⟨(_root_.Aux.ALL_DISTINCT_iff ..).mp (chain_exps_ALL_DISTINCT _ _),
      ⟨_root_.Aux.nodup_map_inj _ (fun _ _ e => Nat.succ.inj e) hls,hls,?_⟩,?_⟩
    · rintro i hi j hj rfl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      have := bounds x hx
      have := bounds _ hj
      omega
    · rintro i hi j hj rfl
      have := small i hi
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        have := bounds x hx; omega
      · have := bounds i h; omega
  rw [hp,clos_annotateProof.MAP_FST_compile,hd,keys,List.append_assoc]
  refine ⟨ann.2 (th.2 (th'.2 distinct)),?_⟩
  intro x hx
  rcases List.mem_append.mp (th'.1 x (th.1 x (ann.1 x hx))) with h | h
  · exact Nat.lt_of_lt_of_le (small _ h) lt
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact (bounds i hi).2.1
  · have := bounds _ h; omega
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_common_distinct_locs (c c' : config) (e : List exp)
    (p : List (Nat × Nat × exp × metadata)) :
    compile_common c e = (c', p) →
      ALL_DISTINCT (MAP Prod.fst p ++ code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) p)) := by
  intro h
  exact (commonRange _ _ _ _ h).1

/- HOL4: clos_to_bvl$compile c e = (c',p) ⇒ ALL_DISTINCT (MAP FST p) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem progDistinct (m : Nat) (p : clos_to_bvl.Aux.Prog)
    (h : ALL_DISTINCT (MAP Prod.fst p ++ code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) p))) :
    ALL_DISTINCT (MAP Prod.fst (compile_prog m p)) ∧
      ∀ i ∈ MAP Prod.fst (compile_prog m p), num_stubs m ≤ i := by
  have key : MAP Prod.fst (compile_prog m p) =
      MAP (Nat.add (num_stubs m)) (MAP Prod.fst p ++ REVERSE (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) p))) := by
    rw [compile_prog_code_locs]; simp [MAP]
  rw [key]
  constructor
  · rw [_root_.Aux.ALL_DISTINCT_iff]
    apply _root_.Aux.nodup_map_inj _ (fun _ _ e => Nat.add_left_cancel e)
    exact (List.Perm.append_left _ (List.reverse_perm _)).nodup_iff.mpr ((_root_.Aux.ALL_DISTINCT_iff ..).mp h)
  · intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.le_add_right _ _

open sptree in
theorem foldKeys {α : Type} (t : spt α) (i : Nat) (acc : List (Nat × α))
    (pos : 0 < lrnext i) (hd : (acc.map Prod.fst).Nodup)
    (fresh : ∀ k, i + lrnext i * k ∉ acc.map Prod.fst) :
    ((foldi (fun k v a => (k,v)::a) i acc t).map Prod.fst).Nodup := by
  induction t generalizing i acc with
  | LN => exact hd
  | LS => exact List.nodup_cons.mpr ⟨by simpa using fresh 0,hd⟩
  | BN l r ih jr | BS l _ r ih jr =>
    have left (k : Nat) : i + 2*lrnext i + lrnext (i+2*lrnext i)*k = i + lrnext i * (2*k+2) := by
      rw [(_root_.Aux.lrnext_add i).2,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (lrnext i) 2]; omega
    have right (k : Nat) : i + lrnext i + lrnext (i+lrnext i)*k = i + lrnext i * (2*k+1) := by
      rw [(_root_.Aux.lrnext_add i).1,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (lrnext i) 2,Nat.mul_one]; omega
    have h := ih (i+2*lrnext i) acc (by rw [(_root_.Aux.lrnext_add i).2]; omega) hd
      (fun k => by rw [left]; exact fresh _)
    have dis (k : Nat) : i + lrnext i * (2*k+1) ∉
        (foldi (fun k v a => (k,v)::a) (i+2*lrnext i) acc l).map Prod.fst := by
      rw [_root_.Aux.mem_foldi]
      rintro (⟨j,_,he⟩ | he)
      · rw [left] at he
        have := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel he)
        omega
      · exact fresh _ he
    simp only [foldi]
    apply jr _ _ (by rw [(_root_.Aux.lrnext_add i).1]; omega)
    · first
      | exact h
      | rw [List.map_cons,List.nodup_cons,_root_.Aux.mem_foldi]
        refine ⟨?_,h⟩
        rintro (⟨j,_,he⟩ | he)
        · omega
        · exact (show i ∉ acc.map Prod.fst by simpa using fresh 0) he
    · intro k
      first
      | rw [right]; exact dis k
      | rw [List.map_cons,List.mem_cons]
        exact fun he => he.elim (by omega) (by rw [right]; exact dis k)
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_all_distinct_locs (c c' : config) (e : List exp) (p : bvlSem.Prog) :
    clos_to_bvl.compile c e = (c', p) → ALL_DISTINCT (MAP Prod.fst p) := by
  intro h
  unfold clos_to_bvl.compile at h
  cases hc : compile_common c e with
  | mk d prog =>
    simp only [hc,Prod.mk.injEq] at h
    rw [← h.2,ALL_DISTINCT_code_sort]
    let s := sptree.toAList (clos_to_bvl.init_code d.max_app)
    have hd : (s.map Prod.fst).Nodup :=
      foldKeys _ 0 [] (by rw [_root_.Aux.lrnext_zero]; omega) (by simp) (by simp)
    have small (x : Nat) (hx : x ∈ s.map Prod.fst) : x < num_stubs d.max_app - 2 := by
      have hm := (misc.toAList_domain (clos_to_bvl.init_code d.max_app) x).mp hx
      rw [domainInit] at hm
      simpa [num_stubs] using (show x < d.max_app + d.max_app*(d.max_app-1)/2 from hm)
    obtain ⟨hp,large⟩ := progDistinct d.max_app prog (compile_common_distinct_locs _ _ _ _ hc)
    have two : 2 ≤ num_stubs d.max_app := by unfold num_stubs; omega
    rw [_root_.Aux.ALL_DISTINCT_iff] at hp ⊢
    simp only [MAP,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
      List.append_assoc,List.cons_append,List.nil_append,List.nodup_append]
    refine ⟨hd,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,hp⟩⟩,?_⟩
    · intro hx
      rcases List.mem_cons.mp hx with he | he
      · omega
      · have := large _ he; omega
    · intro hx; have := large _ hx; omega
    · rintro i hi j hj rfl
      have := small i hi
      rcases List.mem_cons.mp hj with h | h
      · omega
      rcases List.mem_cons.mp h with h | h
      · omega
      · have := large _ h; omega

/- HOL4: clos_init max_app (s with clock := k) ⇔ clos_init max_app s -/
theorem clos_init_with_clock {κ φ : Type} (max_app k : Nat) (s : closSem.state κ φ) :
    clos_init max_app { s with clock := k } ↔ clos_init max_app s := by
  rfl

/- HOL4: ∀ls ls'.
  ALL_DISTINCT(MAP FST ls) ∧
  IS_SUBLIST (MAP (I ## I ## FST) ls) ls' ⇒
  code_installed ls' (fromAList ls) -/
theorem code_installed_fromAList_strong {α β γ : Type} :
    ∀ (ls : List (Nat × α × β × γ)) ls',
      ALL_DISTINCT (MAP Prod.fst ls) ∧
      IS_SUBLIST (MAP (Prod.map HOL.I (Prod.map HOL.I Prod.fst)) ls) ls' →
      code_installed ls' (sptree.fromAList ls) := by
  exact fun ls ls' => code_installed_fromAList ls' ls

/- HOL4: ∀mapp2 mapp1 tot st.
  (∀n. n < mapp2 ⇒
  partial_app_fn_location mapp1 tot n ∈ domain st.code) ⇒
  bvlSem$evaluate (REVERSE
  (GENLIST (λprev. Op (Label (partial_app_fn_location mapp1 tot prev))[]) mapp2) ,[Unit],st) =
  (Rval (REVERSE
  (GENLIST (λprev. CodePtr (partial_app_fn_location mapp1 tot prev)) mapp2)),st) -/
theorem evaluate_init1 {κ φ : Type} :
    ∀ mapp2 mapp1 tot (st : bvlSem.state κ φ),
      (∀ n, n < mapp2 →
      partial_app_fn_location mapp1 tot n ∈ sptree.domain st.code) →
      bvlSem.evaluate (REVERSE
      (GENLIST (fun prev => bvl.Op (Label (partial_app_fn_location mapp1 tot prev)) []) mapp2) , [bvlSem.Unit], st) =
      (.Rval (REVERSE
      (GENLIST (fun prev => bvlSem.CodePtr (partial_app_fn_location mapp1 tot prev)) mapp2)), st) := by
  intro m a t st h
  have he (i : Nat) (hi : i < m) :
      bvlSem.evaluate ([bvl.Op (Label (partial_app_fn_location a t i)) []],[bvlSem.Unit],st) =
        (.Rval [bvlSem.CodePtr (partial_app_fn_location a t i)],st) := by
    rw [bvlSem.evaluate,bvlSem.evaluate]
    simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_nil]
    simp [bvlSem.do_app,h i hi]
  let f := fun i => bvlSem.CodePtr (partial_app_fn_location a t i)
  have e := (evalGen [bvlSem.Unit] st (GENLIST f m)
    (fun i => bvl.Op (Label (partial_app_fn_location a t i)) []) (by
      intro i hi
      rw [_root_.Aux.length_GENLIST] at hi
      simpa [gen,f] using he i hi)).2
  rwa [_root_.Aux.length_GENLIST] at e

/- HOL4: ∀mapp2 mapp1 st.
  (∀m n. m < mapp2 ∧ n < m ⇒
  partial_app_fn_location mapp1 m n ∈ domain st.code) ⇒
  bvlSem$evaluate (REVERSE
  (GENLIST (λtot. Op (BlockOp (Cons tuple_tag)) (REVERSE (GENLIST
  (λprev. Op (Label (partial_app_fn_location mapp1 tot prev))[]) tot))) mapp2),
  [Unit],st) =
    (Rval (REVERSE
    (GENLIST (λtot. Block tuple_tag (GENLIST
    (λprev. CodePtr (partial_app_fn_location mapp1 tot prev)) tot)) mapp2)),st) -/
theorem evaluate_init {κ φ : Type} :
    ∀ mapp2 mapp1 (st : bvlSem.state κ φ),
      (∀ m n, m < mapp2 ∧ n < m →
      partial_app_fn_location mapp1 m n ∈ sptree.domain st.code) →
      bvlSem.evaluate (REVERSE
      (GENLIST (fun tot => bvl.Op (BlockOp (Cons tuple_tag)) (REVERSE (GENLIST
      (fun prev => bvl.Op (Label (partial_app_fn_location mapp1 tot prev)) []) tot))) mapp2),
      [bvlSem.Unit], st) =
        (.Rval (REVERSE
        (GENLIST (fun tot => bvlSem.Block tuple_tag (GENLIST
        (fun prev => bvlSem.CodePtr (partial_app_fn_location mapp1 tot prev)) tot)) mapp2)), st) := by
  intro m a st h
  let f := fun t => bvlSem.Block tuple_tag (GENLIST (fun p => bvlSem.CodePtr (partial_app_fn_location a t p)) t)
  let g := fun t => bvl.Op (BlockOp (Cons tuple_tag))
      (REVERSE (GENLIST (fun p => bvl.Op (Label (partial_app_fn_location a t p)) []) t))
  have e := (evalGen [bvlSem.Unit] st (GENLIST f m) g (by
    intro t ht
    have lt : t < m := by simpa [gen] using ht
    have he := evaluate_init1 t a t st (fun p hp => h t p ⟨lt,hp⟩)
    unfold g
    rw [bvlSem.evaluate,he]
    simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_reverse]
    simp [bvlSem.do_app,gen,f])).2
  rwa [_root_.Aux.length_GENLIST] at e

/- HOL4: FST x = y <=> ?y1. x = (y,y1) -/
theorem FST_EQ_LEMMA {α β : Type} (x : α × β) (y : α) :
    Prod.fst x = y ↔ ∃ y1, x = (y, y1) := by
  cases x; simp

/- HOL4: (initial_state ffi ma code co cc pe k with clock :=
      (initial_state ffi ma code co cc pe k).clock + ck) =
    initial_state ffi ma code co cc pe (k + ck) -/
theorem initial_state_with_clock {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : clos_cc κ) (ma k ck : Nat) (code : SCode metadata) (co : closSem.clos_co κ) :
    { closSem.initial_state ffi ma code co cc pe k with clock :=
        (closSem.initial_state ffi ma code co cc pe k).clock + ck } =
      closSem.initial_state ffi ma code co cc pe (k + ck) := by
  rfl

/- HOL4: (initial_state ffi code co cc pe k with clock :=
      (initial_state ffi code co cc pe k).clock + ck) =
    initial_state ffi code co cc pe (k + ck) /\
    (bvlProps$inc_clock ck (initial_state ffi code co cc pe k) =
    initial_state ffi code co cc pe (k + ck)) -/
theorem initial_state_with_clock_bvl {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : bvlSem.CC κ) (co : bvlSem.CO κ) (code : bvlSem.Code) (k ck : Nat) :
    { bvlSem.initial_state ffi code co cc pe k with clock :=
        (bvlSem.initial_state ffi code co cc pe k).clock + ck } =
      bvlSem.initial_state ffi code co cc pe (k + ck) ∧
      (bvlProps.inc_clock ck (bvlSem.initial_state ffi code co cc pe k) =
      bvlSem.initial_state ffi code co cc pe (k + ck)) := by
  constructor <;> rfl

/- HOL4: eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 start rel /\
   closSem$semantics (ffi:'ffi ffi_state) max_app code1 co1 cc1 pe es1 <> Fail ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 start ==>
   bvlSem$semantics ffi code2 co2 cc2 pe start =
   closSem$semantics ffi max_app code1 co1 cc1 pe es1 -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
open semanticPrimitives (result Rerr Rabort Rtype_error Rtimeout_error)
open ffi ffi.behaviour ffi.outcome Aux.M9PartB
variable {κ δ φ : Type}
def liftResult : result (List B) B → result (List C) C
  | .Rval _ => .Rval []
  | .Rerr (.Rraise _) => .Rerr (.Rraise (.Number 0))
  | .Rerr (.Rabort a) => .Rerr (.Rabort a)

theorem liftAbort (r : result (List B) B) (a : semanticPrimitives.abort) :
    liftResult r = Rerr (Rabort a) ↔ r = Rerr (Rabort a) := by
  rcases r with _ | (_ | _) <;> simp [liftResult]

theorem liftRel (r : result (List C) C) (q : result (List B) B) :
    semanticPrimitivesProps.result_rel (fun _ _ => True) (fun _ _ => True) r q →
    semanticPrimitivesProps.result_rel (fun _ _ => True) (fun _ _ => True) r (liftResult q) := by
  rcases r with _ | (_ | _) <;> rcases q with _ | (_ | _) <;> exact id

def bDone (r : result (List B) B) (oc : outcome) : Prop :=
  match r with
  | .Rerr (.Rabort .Rtimeout_error) => False
  | .Rerr (.Rabort (.Rffi_error e)) => oc = FFI_outcome e
  | _ => oc = Success

def bTerminal (g : Nat → result (List B) B × bvlSem.state δ φ) (b : behaviour) :=
  ∃ k r s oc, g k = (r,s) ∧ bDone r oc ∧ b = Terminate oc s.ffi.io_events

def bObserve (g : Nat → result (List B) B × bvlSem.state δ φ) : behaviour :=
  if ∃ k, (g k).1 = Rerr (Rabort Rtype_error) then Fail
  else match option_some (bTerminal g) with
    | some b => b
    | none => Diverge (build_lprefix_lub
        (IMAGE (fun k => llist.fromList (g k).2.ffi.io_events) UNIV))

theorem liftObserve (s : closSem.state κ φ) (g : Nat → result (List B) B × bvlSem.state δ φ) :
    bObserve g = observe (fun k => (liftResult (g k).1,{s with ffi := (g k).2.ffi})) := by
  have done (r : result (List B) B) (oc : outcome) : bDone r oc ↔ finishes (liftResult r) oc := by
    rcases r with _ | (_ | a)
    · rfl
    · rfl
    · cases a <;> rfl
  have h : bTerminal g = terminal (fun k => (liftResult (g k).1,{s with ffi := (g k).2.ffi})) := by
    funext b
    apply propext
    constructor
    · rintro ⟨k,r,t,oc,he,hf,rfl⟩
      refine ⟨k,_,_,oc,rfl,?_,?_⟩
      · rw [he]; exact (done _ _).mp hf
      · rw [he]
    · rintro ⟨k,_,_,oc,he,hf,rfl⟩
      cases he
      exact ⟨k,_,_,oc,rfl,(done _ _).mpr hf,rfl⟩
  simp only [bObserve,observe,liftAbort,h]
  split
  · rfl
  · generalize option_some _ = z
    cases z <;> rfl
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem IMP_semantics_eq {κ δ φ : Type} (ffi : ffi.ffi_state φ) (max_app start : Nat)
    (pe : Nat → Nat → Prop) (code1 : SCode metadata) (co1 : closSem.clos_co κ) (cc1 : clos_cc κ)
    (es1 : List exp) (code2 : bvlSem.Code) (co2 : bvlSem.CO δ) (cc2 : bvlSem.CC δ)
    (rel : SCode metadata → closSem.clos_co κ → clos_cc κ → List exp →
      bvlSem.Code → bvlSem.CO δ → bvlSem.CC δ → Nat → Prop) :
    eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 start rel ∧
      closSem.semantics ffi max_app code1 co1 cc1 pe es1 ≠ .Fail →
      rel code1 co1 cc1 es1 code2 co2 cc2 start →
      bvlSem.semantics ffi code2 co2 cc2 pe start =
      closSem.semantics ffi max_app code1 co1 cc1 pe es1 := by
  rintro ⟨hs,hn⟩ hr
  let f := fun k => closSem.evaluate (es1,[],closSem.initial_state ffi max_app code1 co1 cc1 pe k)
  let es := [bvl.Call 0 (some start) []]
  let initial := bvlSem.initial_state ffi code2 co2 cc2 pe
  let g := fun k => bvlSem.evaluate (es,[],initial k)
  change bObserve g = _root_.Aux.M9PartB.observe f
  rw [liftObserve (f 0).2]
  apply _root_.Aux.M9PartB.obsEq _ _ hn
  · intro k h
    obtain ⟨d,q,t,he,hq,hf⟩ := hs k (f k).1 (f k).2 ⟨rfl,h,hr⟩
    refine ⟨d,?_⟩
    change g (k+d) = _ at he
    rw [he]
    exact ⟨liftRel _ _ hq,hf⟩
  · intro k d h
    have e : g (k+d) = ((g k).1,{(g k).2 with clock := (g k).2.clock + d}) :=
      bvlProps.evaluate_add_clock_initial_state es [] ffi code2 co2 cc2 pe k _ _
        ⟨rfl,fun e => h ((liftAbort _ _).mpr e)⟩ d
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro k d
    exact bvlProps.evaluate_add_to_clock_io_events_mono es [] (initial k) d

/- HOL4: chain_installed start (e::es) code ⇔
   find_code start ([]:closSem$v list) code = SOME ([], if es = [] then e else Let None [e] (Call None 0 (start+1) [])) ∧
   chain_installed (start+1) es code -/
theorem chain_installed_cons {α : Type} (start : Nat) (e : exp) (es : List exp) (code : SCode α) :
    chain_installed start (e :: es) code ↔
      closSem.find_code start ([] : List C) code = some ([], if es = [] then e else Let .None [e] (Call .None 0 (start + 1) [])) ∧
      chain_installed (start + 1) es code := by
  unfold chain_installed
  constructor
  · intro h
    constructor
    · cases es <;> simpa [EL,HD] using h 0 (by simp)
    · intro i hi
      simpa [EL,TL,show i + 2 < es.length + 1 ↔ i + 1 < es.length by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (Nat.succ_lt_succ hi)
  · rintro ⟨h,hs⟩ (_|i) hi
    · cases es <;> simpa [EL,HD] using h
    · simpa [EL,TL,show i + 2 < es.length + 1 ↔ i + 1 < es.length by omega,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs i (Nat.lt_of_succ_lt_succ hi)

/- HOL4: ∀start es code code'.
   chain_installed start es code ∧ code ⊑ code' ⇒
   chain_installed start es code' -/
theorem chain_installed_SUBMAP {α : Type} [Nonempty α] :
    ∀ start es (code code' : SCode α),
      chain_installed start es code ∧ SUBMAP code code' →
      chain_installed start es code' := by
  rintro i es a b ⟨h,hs⟩ j hj
  specialize h j hj
  unfold closSem.find_code FLOOKUP at *
  cases e : a.look (i+j) with
  | none => simp [e] at h
  | some v => rw [(_root_.Aux.SUBMAP_iff ..).mp hs _ _ e]; rwa [e] at h

/- HOL4: ∀es start. ∃e. ∀st code res st'.
   chain_installed start es st.code ∧
   closSem$evaluate (es,[],st) = (res,st') ∧
   0 < LENGTH es
   ⇒
   ∃k res1 st1.
   find_code start ([]:closSem$v list) st.code = SOME ([],e) ∧
   closSem$evaluate ([e],[],st with <| clock := st.clock + k |>) = (res1,st1) ∧
   result_rel (λx y. T) (λx y. T) res1 res ∧ st'.ffi = st1.ffi -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem chainCode {κ φ : Type} {s t : closSem.state κ φ} {xs env r}
    (h : closSem.evaluate (xs,env,s) = (r,t)) : SUBMAP s.code t.code := by
  obtain ⟨n,_,e,_,hd⟩ := closProps.evaluate_code h
  rw [e]
  intro x hx
  have ne := fun h => (_root_.Aux.DISJOINT_iff ..).mp hd x ⟨hx,h⟩
  have he : ALOOKUP (FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST s.compile_oracle n))).reverse x = none :=
    (_root_.Aux.ALOOKUP_none_iff ..).mpr (by simpa [List.map_reverse,MAP,LIST_TO_SET] using ne)
  have eq : (FUPDATE_LIST s.code (FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST s.compile_oracle n)))).look x =
      s.code.look x := by rw [_root_.Aux.look_FUPDATE_LIST,he]; rfl
  simpa only [FDOM,FAPPLY,eq,and_true] using hx

theorem jump {κ φ : Type} {s : closSem.state κ φ} {start e} (args : List C) (k : Nat)
    (h : closSem.find_code start ([] : List C) s.code = some ([],e)) :
    closSem.evaluate ([Call .None 0 start []],args,{s with clock := s.clock+(k+1)}) =
    closSem.evaluate ([e],[],{s with clock := s.clock+k}) := by
  rw [closSem.evaluate,closSem.fix_clock_evaluate,closSem.evaluate]
  simp [h,closSem.dec_clock,← Nat.add_assoc]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem chain_installed_thm {κ φ α : Type} :
    ∀ es start, ∃ e, ∀ (st : closSem.state κ φ) (code : α) res st',
      chain_installed start es st.code ∧
      closSem.evaluate (es, [], st) = (res, st') ∧
      0 < LENGTH es →
      ∃ k res1 st1,
      closSem.find_code start ([] : List C) st.code = some ([], e) ∧
      closSem.evaluate ([e], [], { st with clock := st.clock + k }) = (res1, st1) ∧
      semanticPrimitivesProps.result_rel (fun x y => True) (fun x y => True) res1 res ∧ st'.ffi = st1.ffi := by
  intro es
  have refl (r : semanticPrimitives.result (List C) C) :
      semanticPrimitivesProps.result_rel (fun _ _ => True) (fun _ _ => True) r r := by
    rcases r with _ | (_ | _) <;> simp [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]
  induction es with
  | nil => intro i; exact ⟨Var .None 0,by simp [LENGTH]⟩
  | cons x xs ih =>
    intro i
    refine ⟨if xs = [] then x else Let .None [x] (Call .None 0 (i+1) []),?_⟩
    rintro s code res t ⟨h,he,_⟩
    obtain ⟨hh,ht⟩ := (chain_installed_cons ..).mp h
    cases xs with
    | nil => exact ⟨0,res,t,hh,he,refl _,rfl⟩
    | cons y ys =>
      rw [closSem.evaluate,closSem.fix_clock_evaluate] at he
      cases e : closSem.evaluate ([x],[],s) with
      | mk r u =>
        rw [e] at he
        cases r with
        | Rerr err =>
          cases he
          refine ⟨0,_,_,hh,?_,refl _,rfl⟩
          rw [if_neg (by simp),Nat.add_zero]
          change closSem.evaluate ([Let .None [x] (Call .None 0 (i+1) [])],[],s) = _
          rw [closSem.evaluate,closSem.fix_clock_evaluate,e]
        | Rval vs =>
          obtain ⟨a,ha⟩ := ih (i+1)
          have ht' := chain_installed_SUBMAP _ _ _ _ ⟨ht,chainCode e⟩
          cases e' : closSem.evaluate (y::ys,[],u) with
          | mk r' u' =>
            obtain ⟨k,q,v,hf,hv,hr,hffi⟩ := ha u code _ _ ⟨ht',e',by simp [LENGTH]⟩
            have hx := closProps.evaluate_add_clock _ _ _ _ _ ⟨e,by simp⟩ (k+1)
            have hj := jump vs (s := u) k hf
            rw [hv] at hj
            refine ⟨k+1,q,v,hh,?_,?_⟩
            · rw [if_neg (by simp),closSem.evaluate,closSem.fix_clock_evaluate,hx]
              simpa using hj
            · simp only [e'] at he
              cases r' <;> cases he
              · rcases q with _ | _ <;> exact ⟨hr,hffi⟩
              · exact ⟨hr,hffi⟩

/- HOL4: ∀start es. chain_installed start es (alist_to_fmap (chain_exps start es)) -/
theorem chain_installed_chain_exps :
    ∀ start es, chain_installed start es (alist_to_fmap (chain_exps start es)) := by
  intro i es
  induction es generalizing i with
  | nil => simp [chain_installed]
  | cons x es ih =>
    rw [chain_installed_cons]
    cases es with
    | nil =>
      simp [chain_exps,closSem.find_code,FLOOKUP,_root_.Aux.look_alist_to_fmap,ALOOKUP,LENGTH,chain_installed]
    | cons y ys =>
      constructor
      · simp [chain_exps,closSem.find_code,FLOOKUP,_root_.Aux.look_alist_to_fmap,ALOOKUP,LENGTH]
      · intro j hj
        have h := ih (i+1) j hj
        simp only [closSem.find_code,FLOOKUP,_root_.Aux.look_alist_to_fmap] at *
        rw [chain_exps,ALOOKUP,if_neg (by omega)]
        exact h

/- HOL4: semantics ffi max_app code co cc pe es ≠ Fail ∧
   DISJOINT (IMAGE ((+)start) (count (LENGTH es))) (FDOM code) ∧
   oracle_monotonic (set ∘ MAP FST ∘ SND ∘ SND) $<
        (IMAGE ((+)start) (count (LENGTH es)) ∪ FDOM code) co
  ⇒
   ∃e.
   semantics ffi max_app (alist_to_fmap (chain_exps start es) ⊌ code) co cc pe [e] =
   semantics ffi max_app code co cc pe es ∧
   ∃md. ALOOKUP (chain_exps start es) start = SOME (0,e,md) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem reflObs (r : semanticPrimitives.result (List C) C) :
    semanticPrimitivesProps.result_rel (fun _ _ => True) (fun _ _ => True) r r := by
  rcases r with _ | (_ | _) <;> simp [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]

theorem codeLookup {l : List (Nat × Nat × exp × metadata)} {i e}
    (h : closSem.find_code i ([] : List C) (alist_to_fmap l) = some ([],e)) :
    ∃ md, ALOOKUP l i = some (0,e,md) := by
  simp only [closSem.find_code,FLOOKUP,_root_.Aux.look_alist_to_fmap,LENGTH,List.length_nil] at h
  cases a : ALOOKUP l i with
  | none => simp [a] at h
  | some p =>
    rcases p with ⟨n,x,md⟩
    simp [a] at h
    exact ⟨md,by grind⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem chain_exps_semantics {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : clos_cc κ) (max_app start : Nat) (code : SCode metadata) (co : closSem.clos_co κ)
    (es : List exp) :
    closSem.semantics ffi max_app code co cc pe es ≠ .Fail ∧
      DISJOINT (IMAGE (Nat.add start) (count (LENGTH es))) (FDOM code) ∧
      oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ Prod.snd) (· < ·)
           (UNION (IMAGE (Nat.add start) (count (LENGTH es))) (FDOM code)) co →
      ∃ e,
      closSem.semantics ffi max_app (FUNION (alist_to_fmap (chain_exps start es)) code) co cc pe [e] =
      closSem.semantics ffi max_app code co cc pe es ∧
      ∃ md, ALOOKUP (chain_exps start es) start = some (0, e, md) := by
  rintro ⟨nf,dis,om⟩
  let l := chain_exps start es
  let b := alist_to_fmap l
  let d := FUNION b code
  let init := closSem.initial_state ffi max_app d co cc pe
  let rel := fun (_ : SCode metadata) (_ : closSem.clos_co κ) (_ : clos_cc κ) (_ : List exp)
      (_ : SCode metadata) (_ : closSem.clos_co κ) (_ : clos_cc κ) (_ : List exp) => True
  by_cases ne : es = []
  · subst es
    refine ⟨Op .None (.IntOp (.Const 0)) [],?_,Metadata (mlstring.mlit "dec") [],by simp [chain_exps,ALOOKUP]⟩
    refine closProps.IMP_semantics_eq (rel := rel) ⟨?_,nf⟩ trivial
    rintro k r s ⟨he,_,_⟩
    rw [closSem.evaluate] at he
    cases he
    refine ⟨0,.Rval [.Number 0],init k,?_,True.intro,rfl⟩
    exact closProps.evaluate_MAP_Op_Const (t := .None) (fun _ : Nat => 0) [] (init k) [0]
  have pos : 0 < LENGTH es := by cases es <;> simp [LENGTH] at ne ⊢
  have hinst : chain_installed start es b := chain_installed_chain_exps _ _
  obtain ⟨e,h⟩ := chain_installed_thm (κ := κ) (φ := φ) (α := Unit) es start
  let st := closSem.initial_state ffi max_app b co cc pe 0
  obtain ⟨_,_,_,hl,_⟩ := h st () _ _ ⟨hinst,rfl,pos⟩
  refine ⟨e,?_,codeLookup hl⟩
  have dom (i : Nat) : FDOM b i ↔ IMAGE (Nat.add start) (count (LENGTH es)) i := by
    have he : FDOM b i ↔ i ∈ MAP Prod.fst l := by
      rw [_root_.Aux.FDOM_iff]
      simp only [b,_root_.Aux.look_alist_to_fmap]
      have eq := _root_.Aux.ALOOKUP_none_iff l i
      cases a : ALOOKUP l i with
      | none => simp [MAP,(eq.mp a)]
      | some v => exact ⟨fun _ => Classical.byContradiction (fun n => by have := eq.mpr n; grind),fun _ => ⟨v,rfl⟩⟩
    unfold l at he
    rw [he,MAP_FST_chain_exps _ _ ne,_root_.Aux.COUNT_LIST_eq]
    simp [MAP,IMAGE,count,List.mem_range,eq_comm,and_comm]
  have hd : chain_installed start es d := by
    refine chain_installed_SUBMAP _ _ _ _ ⟨hinst,(_root_.Aux.SUBMAP_iff ..).mpr ?_⟩
    intro i v hi
    rw [show d = FUNION b code from rfl,_root_.Aux.look_FUNION,hi]; rfl
  have sub : SUBMAP code d := by
    apply (_root_.Aux.SUBMAP_iff ..).mpr
    intro i v hi
    have hb : b.look i = none := by
      cases he : b.look i with
      | none => rfl
      | some a => exact False.elim ((_root_.Aux.DISJOINT_iff ..).mp dis i
          ⟨(dom i).mp ((_root_.Aux.FDOM_iff ..).mpr ⟨_,he⟩),(_root_.Aux.FDOM_iff ..).mpr ⟨_,hi⟩⟩)
    rw [show d = FUNION b code from rfl,_root_.Aux.look_FUNION,hb,hi]; rfl
  have de : FDOM d = UNION (IMAGE (Nat.add start) (count (LENGTH es))) (FDOM code) := by
    apply _root_.Aux.set_ext
    intro i
    change FDOM d i ↔ _ ∨ _
    rw [← dom]
    simp only [FDOM,d,_root_.Aux.look_FUNION]
    cases b.look i <;> simp
  refine closProps.IMP_semantics_eq (rel := rel) ⟨?_,nf⟩ trivial
  rintro k r s ⟨hr,hn,_⟩
  have hrel : SUBMAP_rel (closSem.initial_state ffi max_app code co cc pe k) (init k) :=
    ⟨rfl,sub,show oracle_monotonic _ _ (FDOM d) co by rw [de]; exact om⟩
  obtain ⟨u,hu,hu'⟩ := (closProps.evaluate_code_SUBMAP (β := Unit)).1 _ _ _ _ _ _ () _ ⟨rfl,hr,hn.resolve_left id,hrel⟩
  obtain ⟨ck,q,t,_,ht,hs,hf⟩ := h (init k) () _ _ ⟨hd,hu,pos⟩
  refine ⟨ck,q,t,ht,?_,?_⟩
  · rcases q with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
      simp_all only [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel] <;> grind
  · rw [← hf,hu'.1]

/- HOL4: semantics ffi max_app code co cc pe es ≠ Fail ∧
   DISJOINT (IMAGE ((+)start) (count (LENGTH es))) (FDOM code) ∧
   oracle_monotonic (set ∘ MAP FST ∘ SND ∘ SND) $<
        (IMAGE ((+)start) (count (LENGTH es)) ∪ FDOM code) co
  ⇒
   semantics ffi max_app (alist_to_fmap (chain_exps start es) ⊌ code) co cc pe ([Call None 0 start []]) =
   semantics ffi max_app code co cc pe es -/
theorem chain_exps_semantics_call {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : clos_cc κ) (max_app start : Nat) (code : SCode metadata) (co : closSem.clos_co κ)
    (es : List exp) :
    closSem.semantics ffi max_app code co cc pe es ≠ .Fail ∧
      DISJOINT (IMAGE (Nat.add start) (count (LENGTH es))) (FDOM code) ∧
      oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ Prod.snd) (· < ·)
           (UNION (IMAGE (Nat.add start) (count (LENGTH es))) (FDOM code)) co →
      closSem.semantics ffi max_app (FUNION (alist_to_fmap (chain_exps start es)) code) co cc pe ([Call .None 0 start []]) =
      closSem.semantics ffi max_app code co cc pe es := by
  intro h
  obtain ⟨e,he,md,hl⟩ := chain_exps_semantics _ _ _ _ _ _ _ _ h
  let rel := fun (_ : SCode metadata) (_ : closSem.clos_co κ) (_ : clos_cc κ) (_ : List exp)
      (_ : SCode metadata) (_ : closSem.clos_co κ) (_ : clos_cc κ) (_ : List exp) => True
  rw [← he]
  refine closProps.IMP_semantics_eq (rel := rel) ⟨?_,by rw [he]; exact h.1⟩ trivial
  rintro k r s ⟨hr,_,_⟩
  let st := closSem.initial_state ffi max_app (FUNION (alist_to_fmap (chain_exps start es)) code) co cc pe k
  have hf : closSem.find_code start ([] : List C) st.code = some ([],e) := by
    simp [st,closSem.initial_state,closSem.find_code,FLOOKUP,_root_.Aux.look_FUNION,
      _root_.Aux.look_alist_to_fmap,hl,LENGTH]
  exact ⟨1,r,s,(jump [] (s := st) 0 hf).trans hr,reflObs _,rfl⟩

/- HOL4: clos_known$compile kc es = (x,y) ==>
  clos_callProof$syntax_ok es ==>
   clos_callProof$syntax_ok y -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof

end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem kcompile_csyntax_ok (kc x : Option clos_known.config) (es y : List exp) :
    clos_known.compile kc es = (x, y) →
      clos_callProof.syntax_ok es →
       clos_callProof.syntax_ok y := by
  intro h hs
  have hd := (bagThin (clos_knownProof.compile_code_locs_bag _ _ _ _ h)).2 hs.2.2
  cases kc with
  | none => cases h; exact hs
  | some c =>
    simp only [clos_known.compile,Prod.mk.injEq] at h
    rw [← h.2] at hd ⊢
    refine ⟨?_,?_,hd⟩
    · rw [clos_letopProof.let_op_every_Fn_SOME,clos_ticksProof.remove_ticks_every_Fn_SOME]
      exact (clos_knownProof.known_every_Fn_SOME c _ [] LN
        ⟨(clos_fvsProof.remove_fvs_every_Fn_SOME ..).mpr hs.1,True.intro,
          by intro i a; simp [sptree.lookup]⟩).1
    · rw [clos_letopProof.let_op_every_Fn_vs_NONE,clos_ticksProof.remove_ticks_every_Fn_vs_NONE]
      exact (clos_knownProof.known_every_Fn_vs_NONE c _ [] LN
        ⟨(clos_fvsProof.remove_fvs_every_Fn_vs_NONE ..).mpr hs.2.1,True.intro,
          by intro i a; simp [sptree.lookup]⟩).1

/- HOL4: (∀n es v. LIST_REL (λe1 e2. ∀v. fv1 v e1 ⇔ fv1 v e2) (SND (renumber_code_locs_list n es)) es) ∧
   (∀n e v. fv1 v (SND (renumber_code_locs n e)) ⇔ fv1 v (e)) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
open clos_number
theorem sameFree {xs ys : List exp}
    (h : LIST_REL (fun x y => ∀ v, fv1 v x ↔ fv1 v y) xs ys) :
    xs.length = ys.length ∧ ∀ v, fv v xs ↔ fv v ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have t := ih h.2
      refine ⟨by simp [t.1],fun v => ?_⟩
      exact (fv_append (l2 := xs) v [x]).trans
        ((or_congr (h.1 v) (t.2 v)).trans (fv_append (l2 := ys) v [y]).symm)

theorem zipFree {xs : List (Nat × exp)} {ys : List exp}
    (h : LIST_REL (fun x y => ∀ v, fv1 v x ↔ fv1 v y) ys (xs.map Prod.snd)) :
    let zs := ZIP (xs.map Prod.fst,ys)
    zs.length = xs.length ∧ ∀ v, (∃ p ∈ zs, fv (v+p.1) [p.2]) ↔ (∃ p ∈ xs, fv (v+p.1) [p.2]) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL,ZIP]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have t := ih h.2
      simp only [List.map_cons,ZIP,List.length_cons,t.1,true_and]
      intro v
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,t.2]
      exact or_congr (h.1 _) Iff.rfl

theorem renumFree (n : Nat) (xs : List exp) :
    LIST_REL (fun x y => ∀ v, fv1 v x ↔ fv1 v y) (renumber_code_locs_list n xs).2 xs := by
  induction n, xs using renumber_code_locs_list.induct
    (motive_3 := fun n xs => LIST_REL (fun x y => ∀ v, fv1 v x ↔ fv1 v y) (clos_number.Aux.fs n xs).2 (xs.map Prod.snd))
    (motive_2 := fun n x => ∀ v, fv1 v (renumber_code_locs n x).2 ↔ fv1 v x)
  all_goals
    first | rw [renumber_code_locs_list] | rw [clos_number.Aux.fs] | rw [renumber_code_locs]
    try simp_all +zetaDelta only [List.map_cons,List.map_nil,LIST_REL,fv1,fv,LENGTH]
  all_goals
    rename_i ih1
    try have h := sameFree ih1
    try have h := zipFree ih1
    try simp_all +zetaDelta
  case case3 =>
    rename_i h
    have hl := sameFree h
    rw [hl.1,hl.2]
  case case9 =>
    rename_i fs x n ys e n2 x2 e2 v h
    have hl := zipFree h
    rw [hl.1]
    apply or_congr _ Iff.rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl.2 (v + fs.length)
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem renumber_code_locs_fv1 {α : Type} :
    (∀ n es (v : α), LIST_REL (fun e1 e2 => ∀ v, fv1 v e1 ↔ fv1 v e2) (Prod.snd (clos_number.renumber_code_locs_list n es)) es) ∧
      (∀ n e v, fv1 v (Prod.snd (clos_number.renumber_code_locs n e)) ↔ fv1 v (e)) := by
  refine ⟨fun n es _ => renumFree n es,?_⟩
  intro n e
  have h := renumFree n [e]
  rw [clos_number.renumber_code_locs_list] at h
  exact h.1

/- HOL4: renumber_code_locs_list n es = (k,es') ⇒ fv x es' = fv x es -/
theorem renumber_code_locs_list_fv (n k x : Nat) (es es' : List exp) :
    clos_number.renumber_code_locs_list n es = (k, es') → (fv x es' ↔ fv x es) := by
  intro h
  have hr := renumber_code_locs_fv1.1 n es ()
  rw [h] at hr
  suffices ∀ a b, LIST_REL (fun e1 e2 => ∀ v, fv1 v e1 ↔ fv1 v e2) a b → (fv x a ↔ fv x b) from this _ _ hr
  intro a
  induction a with
  | nil => intro b; cases b <;> simp [LIST_REL]
  | cons y a ih =>
    intro b e
    cases b with
    | nil => contradiction
    | cons z b =>
      have ha := fv_append (l2 := a) x [y]
      have hb := fv_append (l2 := b) x [z]
      exact ha.trans ((or_congr (e.1 x) (ih _ e.2)).trans hb.symm)

/- HOL4: set_globals (SND (renumber_code_locs x y)) = set_globals y -/
theorem set_globals_SND_renumber_code_locs (x : Nat) (y : exp) :
    set_globals (Prod.snd (clos_number.renumber_code_locs x y)) = set_globals y := by
  exact clos_numberProof.renumber_code_locs_elist_globals.2 x y _ _ rfl

/- HOL4: elist_globals (FLAT ls) = FOLDR BAG_UNION {||} (MAP elist_globals ls) -/
theorem elist_globals_FLAT (ls : List (List exp)) :
    elist_globals (FLAT ls) = FOLDR BAG_UNION EMPTY_BAG (MAP elist_globals ls) := by
  rw [clos_knownProof.elist_globals_FLAT_FOLDR]
  funext n; simp [elist_globals,BAG_UNION,EMPTY_BAG]

/- HOL4: elist_globals (SND (renumber_code_locs_list x y)) = elist_globals y -/
theorem elist_globals_SND_renumber_code_locs_list (x : Nat) (y : List exp) :
    elist_globals (Prod.snd (clos_number.renumber_code_locs_list x y)) = elist_globals y := by
  exact clos_numberProof.renumber_code_locs_elist_globals.1 x y _ _ rfl

/- HOL4: elist_globals (SND (clos_number$compile_inc x y)) = elist_globals y -/
theorem elist_globals_SND_ncompile_inc (x : Nat) (y : List exp) :
    elist_globals (Prod.snd (clos_number.compile_inc x y)) = elist_globals y := by
  funext n
  simp [clos_number.compile_inc,elist_globals,elist_globals_SND_renumber_code_locs_list,
    set_globals,op_gbag,BAG_UNION,EMPTY_BAG]

/- HOL4: ∀x y z v. fv v (FST (collect_apps x y z)) ∨ fv1 v (SND (collect_apps x y z)) ⇔ fv v y ∨ fv1 v z -/
theorem collect_apps_fv1 :
    ∀ x y z v, fv v (Prod.fst (clos_mti.collect_apps x y z)) ∨ fv1 v (Prod.snd (clos_mti.collect_apps x y z)) ↔ fv v y ∨ fv1 v z := by
  intro m xs e v
  fun_induction clos_mti.collect_apps m xs e <;> simp_all [fv1,fv_append,fv] <;> grind

/- HOL4: ∀m n e n' e' v.
      (collect_args m n e = (n',e')) ⇒
        (fv1 (n'+v) e' ⇔ fv1 (n+v) e) -/
theorem collect_args_fv1 :
    ∀ m n e n' e' v,
      (clos_mti.collect_args m n e = (n', e')) →
        (fv1 (n' + v) e' ↔ fv1 (n + v) e) := by
  intro m n e k x v h
  fun_induction clos_mti.collect_args m n e <;>
    simp_all [fv1,fv,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> grind

/- HOL4: ∀max_app es. LIST_REL (λe1 e2. ∀v. fv1 v e1 ⇔ fv1 v e2) (intro_multi max_app es) es -/
theorem intro_multi_fv1 :
    ∀ max_app es, LIST_REL (fun e1 e2 => ∀ v, fv1 v e1 ↔ fv1 v e2) (clos_mti.intro_multi max_app es) es := by
  intro m es
  have list (xs : List exp) (h : ∀ z ∈ xs, ∀ v, fv v [clos_mti.Aux.multi m z] ↔ fv v [z]) :
      LIST_REL (fun x y => ∀ v, fv1 v x ↔ fv1 v y) (xs.map (clos_mti.Aux.multi m)) xs := by
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨h x (by simp),ih (fun z hz => h z (by simp [hz]))⟩
  have many (xs : List exp) (h : ∀ z ∈ xs, ∀ v, fv v [clos_mti.Aux.multi m z] ↔ fv v [z]) (v : Nat) :
      fv v (xs.map (clos_mti.Aux.multi m)) ↔ fv v xs := (sameFree (list xs h)).2 v
  apply list
  intro e he
  clear he
  fun_induction clos_mti.Aux.multi m e
  all_goals simp_all +zetaDelta [fv,LENGTH,List.map_subtype,List.unattach_attach]
  all_goals try simp (disch := assumption) only [many]
  case case8 =>
    rename_i t x xs p _ _
    intro v
    simpa only [fv1,or_comm] using collect_apps_fv1 m xs x v
  case case10 =>
    rename_i t n x p _
    intro v
    simpa only [fv1,Nat.add_comm] using collect_args_fv1 m n x _ _ v rfl
  case case12 =>
    rename_i t fs x ih _
    intro v
    have hh (a : Nat) (b : exp) (h : (a,b) ∈ fs) :
        fv (v + (clos_mti.collect_args m a b).1 + fs.length)
          [clos_mti.Aux.multi m (clos_mti.collect_args m a b).2] ↔ fv (v+a+fs.length) [b] := by
      rw [ih a b h]
      simpa [fv1,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        collect_args_fv1 m a b _ _ (v+fs.length) rfl
    apply or_congr _ Iff.rfl
    constructor
    · rintro ⟨_,_,⟨a,b,h,rfl,rfl⟩,hf⟩
      exact ⟨a,b,h,(hh a b h).mp hf⟩
    · rintro ⟨a,b,h,hf⟩
      exact ⟨_,_,⟨a,b,h,rfl,rfl⟩,(hh a b h).mpr hf⟩

/- HOL4: elist_globals (clos_mti$compile do_mti max_app es) = elist_globals es -/
theorem compile_elist_globals (do_mti : Prop) (max_app : Nat) (es : List exp) :
    elist_globals (clos_mti.compile do_mti max_app es) = elist_globals es := by
  exact clos_mtiProof.compile_preserves_elist_globals _ _ _

/- HOL4: clos_mti$compile_inc max_app p = ((intro_multi max_app (FST p)),[]) -/
theorem mcompile_inc_uncurry {α β : Type} (max_app : Nat) (p : List exp × α) :
    clos_mti.compile_inc (β := β) max_app p = ((clos_mti.intro_multi max_app (Prod.fst p)), []) := by
  rfl

/- HOL4: clos_known$compile_inc c g p =
     (SND (known (reset_inline_factor c) (FST p) [] g),
      MAP FST (FST (known (reset_inline_factor c) (FST p) [] g)),
      SND p) -/
theorem kcompile_inc_uncurry {α : Type} (c : clos_known.config) (g : spt clos_known.val_approx)
    (p : List exp × α) :
    clos_known.compile_inc c g p =
      (Prod.snd (clos_known.known (clos_known.reset_inline_factor c) (Prod.fst p) [] g),
       MAP Prod.fst (Prod.fst (clos_known.known (clos_known.reset_inline_factor c) (Prod.fst p) [] g)),
       Prod.snd p) := by
  rfl

/- HOL4: clos_annotate$compile_inc p =
   ((annotate 0 (FST p)), clos_annotate$compile (SND p)) -/
theorem acompile_inc_uncurry {α β : Type} (p : List exp × List (α × Nat × exp × β)) :
    clos_annotate.compile_inc p =
      ((clos_annotate.annotate 0 (Prod.fst p)), clos_annotate.compile (Prod.snd p)) := by
  rfl

/- HOL4: clos_call$compile_inc g p =
     (FST(SND (calls (FST p) (g,[]))),
      (FST (calls (FST p) (g,[]))),
      add_metadata empty_metadata (SND(SND (calls (FST p) (g,[]))))) -/
theorem ccompile_inc_uncurry {α : Type} (g : num_set) (p : List exp × α) :
    clos_call.compile_inc g p =
      (Prod.fst (Prod.snd (clos_call.calls (Prod.fst p) (g, []))),
       (Prod.fst (clos_call.calls (Prod.fst p) (g, []))),
       add_metadata empty_metadata (Prod.snd (Prod.snd (clos_call.calls (Prod.fst p) (g, []))))) := by
  rfl

/- HOL4: compile_inc max_app p =
   compile_prog max_app ((chain_exps (FST (extract_name (FST p))) (SND (extract_name (FST p)))) ++ SND p) -/
theorem compile_inc_uncurry (max_app : Nat) (p : clos_prog) :
    compile_inc max_app p =
      compile_prog max_app ((chain_exps (Prod.fst (extract_name (Prod.fst p))) (Prod.snd (extract_name (Prod.fst p)))) ++ Prod.snd p) := by
  rfl

/- HOL4: clos_fvs$compile_inc p = (compile (FST p), []) -/
theorem fcompile_inc_uncurry {α β : Type} (p : List exp × α) :
    clos_fvs.compile_inc (β := β) p = (clos_fvs.compile (Prod.fst p), []) := by
  rfl

/- HOL4: elist_globals [x] = set_globals x -/
theorem elist_globals_sing (x : exp) :
    elist_globals [x] = set_globals x := by
  funext n; simp [elist_globals,BAG_UNION,EMPTY_BAG]

/- HOL4: set_globals (HD (intro_multi x [y])) = set_globals y -/
theorem set_globals_HD_intro_multi (x : Nat) (y : exp) :
    set_globals (HD (clos_mti.intro_multi x [y])) = set_globals y := by
  have h := clos_mtiProof.intro_multi_preserves_elist_globals x [y]
  simp only [clos_mti.intro_multi,List.map_cons,List.map_nil,elist_globals_sing,HD] at *
  exact h

/- HOL4: renumber_code_locs_list n es = (k,es') ∧
   every_Fn_vs_NONE es
   ⇒
   clos_callProof$syntax_ok es' -/
theorem renumber_code_locs_list_csyntax_ok (n k : Nat) (es es' : List exp) :
    clos_number.renumber_code_locs_list n es = (k, es') ∧
      every_Fn_vs_NONE es →
      clos_callProof.syntax_ok es' := by
  rintro ⟨h,he⟩
  rw [show es' = (clos_number.renumber_code_locs_list n es).2 by rw [h]]
  exact ⟨clos_numberProof.renumber_code_locs_every_Fn_SOME.1 _ _,
    (clos_numberProof.renumber_code_locs_every_Fn_vs_NONE.1 _ _).mpr he,
    (clos_numberProof.renumber_code_locs_list_distinct _ _).1⟩

/- HOL4: every_Fn_vs_NONE (clos_mti$compile do_mti max_app es) ⇔
   every_Fn_vs_NONE es -/
theorem compile_every_Fn_vs_NONE (do_mti : Prop) (max_app : Nat) (es : List exp) :
    every_Fn_vs_NONE (clos_mti.compile do_mti max_app es) ↔
      every_Fn_vs_NONE es := by
  unfold clos_mti.compile
  split
  · exact clos_mtiProof.every_Fn_vs_NONE_intro_multi _ _
  · rfl

/- HOL4: clos_call$compile do_call es = (xs,g,aux) ∧
   ALL_DISTINCT (code_locs es)
  ⇒
   ALL_DISTINCT (code_locs xs ++ code_locs (MAP (SND o SND) aux)) -/
theorem compile_code_locs_ALL_DISTINCT (do_call : Prop) (es xs : List exp) (g : num_set)
    (aux : List (Nat × Nat × exp)) :
    clos_call.compile do_call es = (xs, g, aux) ∧
      ALL_DISTINCT (code_locs es) →
      ALL_DISTINCT (code_locs xs ++ code_locs (MAP (Prod.snd ∘ Prod.snd) aux)) := by
  unfold clos_call.compile
  split
  · rintro ⟨h,d⟩
    exact clos_callProof.calls_code_locs_ALL_DISTINCT _ _ _ _ h (by simpa [code_locs])
  · rintro ⟨h,d⟩; cases h; simpa [code_locs]

/- HOL4: !n xs.
     every_Fn_vs_NONE (MAP (FST o SND o SND) (chain_exps n xs))
     <=>
     every_Fn_vs_NONE xs -/
theorem chain_exps_every_Fn_vs_NONE :
    ∀ n xs,
      every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps n xs))
      ↔
      every_Fn_vs_NONE xs := by
  intro i es
  induction es generalizing i with
  | nil =>
    simp only [chain_exps,MAP,List.map_cons,List.map_nil,Function.comp_apply]
    rw [every_Fn_vs_NONE,every_Fn_vs_NONE,every_Fn_vs_NONE]
  | cons a es ih =>
    cases es with
    | nil => rfl
    | cons b l =>
      rw [chainCons]
      have hn := chainNE (i+1) b l
      specialize ih (i+1)
      generalize MAP _ (chain_exps (i+1) (b::l)) = q at *
      cases q with
      | nil => contradiction
      | cons z zs =>
        rw [every_Fn_vs_NONE, ih]
        simp [every_Fn_vs_NONE]

/- HOL4: clos_call$compile p xs = (ys, g, aux) ==>
  clos_callProof$syntax_ok xs ==>
  every_Fn_vs_NONE ys /\
  every_Fn_vs_NONE (MAP (SND o SND) aux) -/
theorem calls_compile_csyntax_ok (p : Prop) (xs ys : List exp) (g : num_set)
    (aux : List (Nat × Nat × exp)) :
    clos_call.compile p xs = (ys, g, aux) →
      clos_callProof.syntax_ok xs →
      every_Fn_vs_NONE ys ∧
      every_Fn_vs_NONE (MAP (Prod.snd ∘ Prod.snd) aux) := by
  unfold clos_call.compile
  split
  · intro h d
    exact clos_callProof.calls_preserves_every_Fn_vs_NONE _ _ _ _ h ⟨d.2.1,by simp [every_Fn_vs_NONE]⟩
  · intro h d; cases h; exact ⟨d.2.1,by simp [every_Fn_vs_NONE]⟩

/- HOL4: [HD (FST (calls [x] y))] = FST (calls [x] y) -/
theorem HD_FST_calls (x : exp) (y : num_set × List (Nat × Nat × exp)) :
    [HD (Prod.fst (clos_call.calls [x] y))] = Prod.fst (clos_call.calls [x] y) := by
  simp [clos_call.calls, HD]

/- HOL4: ∀max_app es e es' e'.
    collect_apps max_app es e = (es',e') ⇒
      (every_Fn_SOME es' ∧ every_Fn_SOME [e'] ⇔
       every_Fn_SOME es ∧ every_Fn_SOME [e]) -/
theorem every_Fn_SOME_collect_apps :
    ∀ max_app es e es' e',
      clos_mti.collect_apps max_app es e = (es', e') →
        (every_Fn_SOME es' ∧ every_Fn_SOME [e'] ↔
         every_Fn_SOME es ∧ every_Fn_SOME [e]) := by
  intro m xs e ys z h
  fun_induction clos_mti.collect_apps m xs e <;>
    simp_all [every_Fn_SOME_APPEND,every_Fn_SOME] <;> grind

/- HOL4: ∀max_app es. every_Fn_SOME (intro_multi max_app es) ⇔ every_Fn_SOME es -/
theorem every_Fn_SOME_intro_multi :
    ∀ max_app es, every_Fn_SOME (clos_mti.intro_multi max_app es) ↔ every_Fn_SOME es := by
  intro m es
  have list (xs : List exp)
      (ih : ∀ z ∈ xs, every_Fn_SOME [clos_mti.Aux.multi m z] ↔ every_Fn_SOME [z]) :
      every_Fn_SOME (xs.map (clos_mti.Aux.multi m)) ↔ every_Fn_SOME xs := by
    rw [every_Fn_SOME_EVERY,every_Fn_SOME_EVERY xs,_root_.Aux.EVERY_iff,_root_.Aux.EVERY_iff]
    simp only [List.forall_mem_map]
    exact forall_congr' fun x => forall_congr' fun h => ih x h
  apply list
  intro e he
  clear he
  change every_Fn_SOME [clos_mti.Aux.multi m e] ↔ every_Fn_SOME [e]
  fun_induction clos_mti.Aux.multi m e
  all_goals simp_all +zetaDelta [every_Fn_SOME,IS_SOME,List.map_subtype,List.unattach_attach]
  all_goals try simp (disch := assumption) only [list]
  all_goals
    rename_i t x xs p ih1 ih2
    have h := every_Fn_SOME_collect_apps m xs x _ _ rfl
    grind

/- HOL4: ∀max_app es e es' e'.
    collect_apps max_app es e = (es',e') ⇒
      (set (code_locs [e']) ∪ set (code_locs es') =
       set (code_locs [e]) ∪ set (code_locs es)) -/
theorem set_code_locs_collect_apps :
    ∀ max_app es e es' e',
      clos_mti.collect_apps max_app es e = (es', e') →
        (UNION (LIST_TO_SET (code_locs [e'])) (LIST_TO_SET (code_locs es')) =
         UNION (LIST_TO_SET (code_locs [e])) (LIST_TO_SET (code_locs es))) := by
  intro m xs e ys z h
  fun_induction clos_mti.collect_apps m xs e <;>
    simp_all [locAppend,code_locs]
  all_goals
    apply _root_.Aux.set_ext
    intro n
    simp [UNION,LIST_TO_SET]
    grind

/- HOL4: every_Fn_SOME (SND (clos_number$compile_inc x y)) -/
theorem every_Fn_SOME_ncompile_inc (x : Nat) (y : List exp) :
    every_Fn_SOME (Prod.snd (clos_number.compile_inc x y)) := by
  simp [clos_number.compile_inc]
  generalize misc.make_even _ = k
  have h := clos_numberProof.renumber_code_locs_every_Fn_SOME.1 k y
  generalize (clos_number.renumber_code_locs_list k y).2 = l at *
  cases l with
  | nil => rw [every_Fn_SOME, every_Fn_SOME]; trivial
  | cons => rw [every_Fn_SOME]; exact ⟨by rw [every_Fn_SOME, every_Fn_SOME]; trivial,h⟩

/- HOL4: every_Fn_vs_NONE (SND (clos_number$compile_inc x y)) ⇔ every_Fn_vs_NONE y -/
theorem every_Fn_vs_NONE_ncompile_inc (x : Nat) (y : List exp) :
    every_Fn_vs_NONE (Prod.snd (clos_number.compile_inc x y)) ↔ every_Fn_vs_NONE y := by
  simp [clos_number.compile_inc]
  generalize misc.make_even _ = k
  rw [← clos_numberProof.renumber_code_locs_every_Fn_vs_NONE.1 k y]
  cases (clos_number.renumber_code_locs_list k y).2 <;> simp [every_Fn_vs_NONE]

/- HOL4: ALL_DISTINCT (code_locs (SND (clos_number$compile_inc x y))) -/
theorem ncompile_inc_code_locs_distinct (x : Nat) (y : List exp) :
    ALL_DISTINCT (code_locs (Prod.snd (clos_number.compile_inc x y))) := by
  simp [clos_number.compile_inc]
  generalize misc.make_even _ = k
  have h := (clos_numberProof.renumber_code_locs_list_distinct k y).1
  generalize (clos_number.renumber_code_locs_list k y).2 = l at *
  cases l <;> simp_all [code_locs,ALL_DISTINCT]

/- HOL4: code_locs (FST (clos_letop$compile_inc x)) = code_locs (FST x) -/
theorem code_locs_FST_letop_compile_inc {α β : Type} (x : List exp × α) :
    code_locs (Prod.fst (clos_letop.compile_inc (β := β) x)) = code_locs (Prod.fst x) := by
  exact clos_letopProof.code_locs_let_op _

/- HOL4: code_locs (FST (clos_ticks$compile_inc x)) = code_locs (FST x) -/
theorem code_locs_FST_ticks_compile_inc {α β : Type} (x : List exp × α) :
    code_locs (Prod.fst (clos_ticks.compile_inc (β := β) x)) = code_locs (Prod.fst x) := by
  exact clos_ticksProof.code_locs_remove_ticks _

/- HOL4: LIST_TO_BAG (code_locs (FST (SND (clos_known$compile_inc x y z)))) ≤
   LIST_TO_BAG (code_locs (FST z)) -/
theorem code_locs_FST_SND_kcompile_inc {α : Type} (x : clos_known.config)
    (y : spt clos_known.val_approx) (z : List exp × α) :
    SUB_BAG (LIST_TO_BAG (code_locs (clos_known.compile_inc x y z).2.1))
      (LIST_TO_BAG (code_locs z.1)) := by
  exact clos_knownProof.known_code_locs_bag _ _ _ _ _ _ rfl

/- HOL4: (every_Fn_vs_NONE (FST y)
    ==> every_Fn_vs_NONE (FST (SND (cond_call_compile_inc do_it x y)))) /\
  (every_Fn_vs_NONE (FST y) /\ every_Fn_vs_NONE (MAP (FST o SND o SND) (SND y))
    ==> every_Fn_vs_NONE (MAP (FST o SND o SND) (SND (SND (cond_call_compile_inc do_it x y))))) -/
theorem every_Fn_vs_NONE_cond_call_compile_inc (do_it : Prop) (x : num_set) (y : clos_prog) :
    (every_Fn_vs_NONE (Prod.fst y)
        → every_Fn_vs_NONE (Prod.fst (Prod.snd (clos_call.cond_call_compile_inc do_it x y)))) ∧
      (every_Fn_vs_NONE (Prod.fst y) ∧ every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd y))
        → every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (clos_call.cond_call_compile_inc do_it x y))))) := by
  unfold clos_call.cond_call_compile_inc
  split
  · rw [ccompile_inc_uncurry]
    simp only [(add_metadata_projections _ _).2]
    have h := fun he : every_Fn_vs_NONE y.1 =>
      clos_callProof.calls_preserves_every_Fn_vs_NONE y.1 (x,[]) _ _ rfl ⟨he,by simp [every_Fn_vs_NONE]⟩
    exact ⟨fun he => (h he).1, fun he => (h he.1).2⟩
  · exact ⟨id,fun h => h.2⟩

/- HOL4: (every_Fn_SOME (FST y)
    ==> every_Fn_SOME (FST (SND (cond_call_compile_inc do_it x y)))) /\
  (every_Fn_SOME (FST y) /\ every_Fn_SOME (MAP (FST o SND o SND) (SND y))
    ==> every_Fn_SOME (MAP (FST o SND o SND) (SND (SND (cond_call_compile_inc do_it x y))))) -/
theorem every_Fn_SOME_cond_call_compile_inc (do_it : Prop) (x : num_set) (y : clos_prog) :
    (every_Fn_SOME (Prod.fst y)
        → every_Fn_SOME (Prod.fst (Prod.snd (clos_call.cond_call_compile_inc do_it x y)))) ∧
      (every_Fn_SOME (Prod.fst y) ∧ every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd y))
        → every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (clos_call.cond_call_compile_inc do_it x y))))) := by
  unfold clos_call.cond_call_compile_inc
  split
  · rw [ccompile_inc_uncurry]
    simp only [(add_metadata_projections _ _).2]
    have h := fun he : every_Fn_SOME y.1 =>
      clos_callProof.calls_preserves_every_Fn_SOME y.1 (x,[]) _ _ rfl ⟨he,by simp [every_Fn_SOME]⟩
    exact ⟨fun he => (h he).1, fun he => (h he.1).2⟩
  · exact ⟨id,fun h => h.2⟩

/- HOL4: semantics ffi max_app FEMPTY co
        (clos_state_cc (cond_call_compile_inc do_call) cc) pe es ≠ Fail /\
    clos_call$compile do_call es = (es', g, aux) /\
    code = alist_to_fmap (add_metadata empty_metadata aux) /\
    (do_call ==> clos_callProof$syntax_ok es /\
          is_state_oracle clos_call$compile_inc co /\
          g = FST (FST (co 0)) /\
          oracle_monotonic (set o code_locs o FST o SND) (<)
              (set (code_locs es)) co /\
          (!k. let (cfg, exp, aux) = co k in
              clos_callProof$syntax_ok exp ∧ aux = []))
    ==>
    semantics ffi max_app code
        (state_co (cond_call_compile_inc do_call) co) cc pe es' =
    semantics ffi max_app FEMPTY co
        (clos_state_cc (cond_call_compile_inc do_call) cc) pe es -/
theorem semantics_cond_call_compile_inc {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : clos_cc κ) (max_app : Nat) (co : closSem.clos_co (num_set × κ)) (do_call : Prop)
    (es es' : List exp) (g : num_set) (aux : List (Nat × Nat × exp)) (code : SCode metadata) :
    closSem.semantics ffi max_app FEMPTY co
          (clos_state_cc (clos_call.cond_call_compile_inc do_call) cc) pe es ≠ .Fail ∧
      clos_call.compile do_call es = (es', g, aux) ∧
      code = alist_to_fmap (add_metadata empty_metadata aux) ∧
      (do_call → clos_callProof.syntax_ok es ∧
            is_state_oracle clos_call.compile_inc co ∧
            g = Prod.fst (Prod.fst (co 0)) ∧
            oracle_monotonic (LIST_TO_SET ∘ code_locs ∘ Prod.fst ∘ Prod.snd) (· < ·)
                (LIST_TO_SET (code_locs es)) co ∧
            (∀ k, let (_, exp, aux) := co k;
                clos_callProof.syntax_ok exp ∧ aux = [])) →
      closSem.semantics ffi max_app code
          (state_co (clos_call.cond_call_compile_inc do_call) co) cc pe es' =
      closSem.semantics ffi max_app FEMPTY co
          (clos_state_cc (clos_call.cond_call_compile_inc do_call) cc) pe es := by
  rintro ⟨hf,hc,rfl,hs⟩
  have hd : ALL_DISTINCT (MAP Prod.fst aux) := by
    by_cases h : do_call
    · exact clos_callProof.compile_ALL_DISTINCT _ _ _ _ _ ⟨hc,(hs h).1.2.2⟩
    · simp [clos_call.compile,h] at hc
      simp [hc.2.2,MAP,ALL_DISTINCT]
  have eq {α β : Type} (xs : List (α × β)) (h : ALL_DISTINCT (MAP Prod.fst xs)) :
      alist_to_fmap xs = FUPDATE_LIST FEMPTY xs := by
    apply _root_.Aux.fmap_ext
    intro k
    rw [_root_.Aux.look_alist_to_fmap,_root_.Aux.look_FUPDATE_LIST,alookEq (List.reverse_perm xs).symm h]
    cases ALOOKUP xs.reverse k <;> rfl
  have he := eq (add_metadata empty_metadata aux)
    (by rw [(add_metadata_projections ..).1]; exact hd)
  rw [he]
  apply clos_callProof.semantics_compile _ _ _ _ _ _ do_call _ g _ _ _
  refine ⟨hf,hc,?_⟩
  split
  · rename_i h
    obtain ⟨ok,_,hg,mon,syn⟩ := hs h
    have ec : clos_call.cond_call_compile_inc do_call =
        (clos_call.compile_inc : num_set → clos_prog → _) := by
      funext x p; simp [clos_call.cond_call_compile_inc,h]
    rw [ec]
    refine ⟨ok,hg,rfl,rfl,rfl,⟨g,aux,?_,hg.symm,?_,he.symm,fun h => by cases h⟩,syn⟩
    · apply clos_callProof.calls_wfg es (LN,[]) es'
      exact ⟨by simpa [clos_call.compile,h] using hc,ok.2.2,
        by simp [_root_.Aux.DISJOINT_iff,LIST_TO_SET],ok.1,by
          simp [clos_callProof.wfg,ALL_DISTINCT,sptree.domain]
          apply _root_.Aux.set_ext
          simp [IMAGE,EMPTY,LIST_TO_SET]⟩
    · have sub := clos_callProof.calls_domain_locs es (LN,[]) es' (g,aux)
        (by simpa [clos_call.compile,h] using hc)
      refine ⟨mon.1,fun i x y hxy => mon.2 i x y ⟨?_,hxy.2⟩⟩
      rcases hxy.1 with hx|hx
      · exact (sub x hx).resolve_left (by simp [sptree.domain,EMPTY])
      · exact hx
  · rename_i h
    have ec : clos_call.cond_call_compile_inc do_call =
        (fun (x : num_set) (p : clos_prog) => (x,p)) := by
      funext x p; simp [clos_call.cond_call_compile_inc,h]
    rw [ec]
    exact ⟨rfl,rfl⟩

/- HOL4: semantics ffi max_app FEMPTY co
        (pure_cc (cond_mti_compile_inc do_mti max_app) cc) pe xs ≠ Fail ∧
    (do_mti ⇒
         (∀n. SND (SND (co n)) = [] ∧
             EVERY no_mti (FST (SND (co n)))) ∧
             1 <= max_app ∧ EVERY no_mti xs) ⇒
     semantics ffi max_app FEMPTY
         (pure_co (cond_mti_compile_inc do_mti max_app) o co) cc pe
         (compile do_mti max_app xs) =
     semantics ffi max_app FEMPTY co
         (pure_cc (cond_mti_compile_inc do_mti max_app) cc) pe xs -/
theorem semantics_cond_mti_compile_inc {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : clos_cc κ) (max_app : Nat) (co : closSem.clos_co κ) (do_mti : Prop) (xs : List exp) :
    closSem.semantics ffi max_app FEMPTY co
          (pure_cc (clos_mti.cond_mti_compile_inc do_mti max_app) cc) pe xs ≠ .Fail ∧
      (do_mti →
           (∀ n, Prod.snd (Prod.snd (co n)) = [] ∧
               EVERY no_mti (Prod.fst (Prod.snd (co n)))) ∧
               1 ≤ max_app ∧ EVERY no_mti xs) →
       closSem.semantics ffi max_app FEMPTY
           (pure_co (clos_mti.cond_mti_compile_inc do_mti max_app) ∘ co) cc pe
           (clos_mti.compile do_mti max_app xs) =
       closSem.semantics ffi max_app FEMPTY co
           (pure_cc (clos_mti.cond_mti_compile_inc do_mti max_app) cc) pe xs := by
  rintro ⟨hf,hs⟩
  by_cases h : do_mti
  · have he : (clos_mti.cond_mti_compile_inc do_mti max_app : clos_prog → clos_prog) =
        clos_mti.compile_inc max_app := by funext p; simp [clos_mti.cond_mti_compile_inc,h]
    rw [he] at hf ⊢
    rw [clos_mti.compile,if_pos h]
    exact clos_mtiProof.semantics_intro_multi _ _ _ _ _ _ hf (hs h)
  · have he : (clos_mti.cond_mti_compile_inc do_mti max_app : clos_prog → clos_prog) =
        id := by funext p; simp [clos_mti.cond_mti_compile_inc,h]
    rw [he,clos_mti.compile,if_neg h]
    rfl

/- HOL4: (every_Fn_vs_NONE (FST (SND (f n)))
    /\ clos_knownProof$globals_approx_every_Fn_vs_NONE (FST (FST (f n))) ==>
      every_Fn_vs_NONE (FST (SND (clos_knownProof$known_co conf f n)))) /\
  (every_Fn_vs_NONE (MAP (FST o SND o SND) (SND (SND (f n)))) ==>
      every_Fn_vs_NONE (MAP (FST o SND o SND)
          (SND (SND (clos_knownProof$known_co conf f n))))) -/
theorem every_Fn_vs_NONE_known_co {κ : Type} (f : closSem.clos_co (spt clos_known.val_approx × κ))
    (n : Nat) (conf : Option clos_known.config) :
    (every_Fn_vs_NONE (Prod.fst (Prod.snd (f n)))
        ∧ clos_knownProof.globals_approx_every_Fn_vs_NONE (Prod.fst (Prod.fst (f n))) →
          every_Fn_vs_NONE (Prod.fst (Prod.snd (clos_knownProof.known_co conf f n)))) ∧
      (every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (f n)))) →
          every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd)
              (Prod.snd (Prod.snd (clos_knownProof.known_co conf f n))))) := by
  cases conf with
  | none => exact ⟨fun h => h.1,id⟩
  | some c =>
    constructor
    · rintro ⟨he,hg⟩
      simp only [clos_knownProof.known_co,Function.comp_apply,SND_pure_co,SND_state_co,
        clos_letop.compile_inc,clos_ticks.compile_inc,clos_fvs.compile_inc,kcompile_inc_uncurry]
      rw [clos_letopProof.let_op_every_Fn_vs_NONE,clos_ticksProof.remove_ticks_every_Fn_vs_NONE]
      exact (clos_knownProof.known_every_Fn_vs_NONE (clos_known.reset_inline_factor c) _ [] _
        ⟨(clos_fvsProof.remove_fvs_every_Fn_vs_NONE ..).mpr he,True.intro,hg⟩).1
    · intro _
      change every_Fn_vs_NONE (MAP _ [])
      simp [MAP,every_Fn_vs_NONE]

/- HOL4: (every_Fn_SOME (FST (SND (f n)))
    /\ clos_knownProof$globals_approx_every_Fn_SOME (FST (FST (f n))) ==>
      every_Fn_SOME (FST (SND (clos_knownProof$known_co conf f n)))) /\
  (every_Fn_SOME (MAP (FST o SND o SND) (SND (SND (f n)))) ==>
      every_Fn_SOME (MAP (FST o SND o SND)
          (SND (SND (clos_knownProof$known_co conf f n))))) -/
theorem every_Fn_SOME_known_co {κ : Type} (f : closSem.clos_co (spt clos_known.val_approx × κ))
    (n : Nat) (conf : Option clos_known.config) :
    (every_Fn_SOME (Prod.fst (Prod.snd (f n)))
        ∧ clos_knownProof.globals_approx_every_Fn_SOME (Prod.fst (Prod.fst (f n))) →
          every_Fn_SOME (Prod.fst (Prod.snd (clos_knownProof.known_co conf f n)))) ∧
      (every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (f n)))) →
          every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd)
              (Prod.snd (Prod.snd (clos_knownProof.known_co conf f n))))) := by
  cases conf with
  | none => exact ⟨fun h => h.1,id⟩
  | some c =>
    constructor
    · rintro ⟨he,hg⟩
      simp only [clos_knownProof.known_co,Function.comp_apply,SND_pure_co,SND_state_co,
        clos_letop.compile_inc,clos_ticks.compile_inc,clos_fvs.compile_inc,kcompile_inc_uncurry]
      rw [clos_letopProof.let_op_every_Fn_SOME,clos_ticksProof.remove_ticks_every_Fn_SOME]
      exact (clos_knownProof.known_every_Fn_SOME (clos_known.reset_inline_factor c) _ [] _
        ⟨(clos_fvsProof.remove_fvs_every_Fn_SOME ..).mpr he,True.intro,hg⟩).1
    · intro _
      change every_Fn_SOME (MAP _ [])
      simp [MAP,every_Fn_SOME]

/- HOL4: ALL_DISTINCT (MAP FST xs) ==> alist_to_fmap xs = FEMPTY |++ xs -/
theorem alist_to_fmap_FEMPTY {α β : Type} (xs : List (α × β)) :
    ALL_DISTINCT (MAP Prod.fst xs) → alist_to_fmap xs = FUPDATE_LIST FEMPTY xs := by
  intro h
  apply _root_.Aux.fmap_ext
  intro k
  rw [_root_.Aux.look_alist_to_fmap,_root_.Aux.look_FUPDATE_LIST,
    alookEq (List.reverse_perm xs).symm h]
  cases ALOOKUP xs.reverse k <;> rfl

/- HOL4: ((a : num) = b + a) = (b = 0) -/
theorem obvious_arith_comm (a b : Nat) :
    (a = b + a) ↔ (b = 0) := by
  omega

/- HOL4: SND (SND (clos_known$compile_inc conf app es)) = SND es -/
theorem SND_SND_known_compile_inc {α : Type} (conf : clos_known.config)
    (app : spt clos_known.val_approx) (es : List exp × α) :
    Prod.snd (Prod.snd (clos_known.compile_inc conf app es)) = Prod.snd es := by
  rfl

/- HOL4: is_state_oracle (clos_known$compile_inc cfg')
        (pure_co ^fvs_inc ∘ co) /\
    FST (FST (co 0)) = spt /\
    known cfg exps [] LN = (k_exps, spt) /\
    every_Fn_vs_NONE exps /\ every_Fn_SOME exps /\
    (!k. every_Fn_vs_NONE (FST (SND (co k))) /\
        every_Fn_SOME (FST (SND (co k)))) ==>
    !k. clos_knownProof$globals_approx_every_Fn_vs_NONE (FST (FST (co k))) /\
        clos_knownProof$globals_approx_every_Fn_SOME (FST (FST (co k))) -/
theorem known_state_oracle_globals_approx {κ : Type} (cfg' cfg : clos_known.config)
    (co : closSem.clos_co (spt clos_known.val_approx × κ)) (spt : spt clos_known.val_approx)
    (exps : List exp) (k_exps : List (exp × clos_known.val_approx)) :
    is_state_oracle (clos_known.compile_inc cfg')
          (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ co) ∧
      Prod.fst (Prod.fst (co 0)) = spt ∧
      clos_known.known cfg exps [] LN = (k_exps, spt) ∧
      every_Fn_vs_NONE exps ∧ every_Fn_SOME exps ∧
      (∀ k, every_Fn_vs_NONE (Prod.fst (Prod.snd (co k))) ∧
          every_Fn_SOME (Prod.fst (Prod.snd (co k)))) →
      ∀ k, clos_knownProof.globals_approx_every_Fn_vs_NONE (Prod.fst (Prod.fst (co k))) ∧
          clos_knownProof.globals_approx_every_Fn_SOME (Prod.fst (Prod.fst (co k))) := by
  rintro ⟨hs,h0,hk,h1,h2,he⟩ k
  induction k with
  | zero =>
    rw [h0]
    have a := (clos_knownProof.known_every_Fn_vs_NONE cfg exps [] LN
      ⟨h1,True.intro,by intro i a; simp [sptree.lookup]⟩).2.2
    have b := (clos_knownProof.known_every_Fn_SOME cfg exps [] LN
      ⟨h2,True.intro,by intro i a; simp [sptree.lookup]⟩).2.2
    rw [hk] at a b
    exact ⟨a,b⟩
  | succ k ih =>
    specialize hs k
    simp only [Function.comp_apply,FST_pure_co] at hs
    rw [hs]
    exact ⟨(clos_knownProof.known_every_Fn_vs_NONE (clos_known.reset_inline_factor cfg') _ [] _
      ⟨(clos_fvsProof.remove_fvs_every_Fn_vs_NONE 0 _).mpr (he k).1,True.intro,ih.1⟩).2.2,
      (clos_knownProof.known_every_Fn_SOME (clos_known.reset_inline_factor cfg') _ [] _
      ⟨(clos_fvsProof.remove_fvs_every_Fn_SOME 0 _).mpr (he k).2,True.intro,ih.2⟩).2.2⟩

/- HOL4: let co2 = clos_knownProof$known_co kc co in
    compile kc exps = (kc',exps') ==>
    (IS_SOME kc ==>
        is_state_oracle (clos_known$compile_inc (THE kc))
            (pure_co ^fvs_inc ∘ co) /\
        FST (FST (co 0)) = (THE kc').val_approx_spt /\
        every_Fn_vs_NONE exps /\ every_Fn_SOME exps /\
        (!k. every_Fn_vs_NONE (FST (SND (co k))) /\
            every_Fn_SOME (FST (SND (co k))))) ==>
    (oracle_monotonic (set ∘ code_locs ∘ FST ∘ SND) $<
            (set (code_locs exps)) co ==>
        oracle_monotonic (set ∘ code_locs ∘ FST ∘ SND) $<
            (set (code_locs exps')) co2) /\
    (∀k. clos_callProof$syntax_ok (FST (SND (co k))) ==>
        clos_callProof$syntax_ok (FST (SND (co2 k)))) /\
    (∀k. SND (SND (co k)) = [] ==> SND (SND (co2 k)) = []) /\
    (∀k. (∀k. every_Fn_SOME (FST (SND (co k))) /\ SND (SND (co k)) = []) ==>
        (every_Fn_SOME (FST (SND (co2 k))) /\
            every_Fn_SOME (MAP (FST o SND o SND) (SND (SND (co2 k)))))) -/
theorem known_co_facts {κ : Type} (kc kc' : Option clos_known.config)
    (co : closSem.clos_co (spt clos_known.val_approx × κ)) (exps exps' : List exp) :
    let co2 := clos_knownProof.known_co kc co;
      clos_known.compile kc exps = (kc', exps') →
      (IS_SOME kc →
          is_state_oracle (clos_known.compile_inc (THE kc))
              (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘ co) ∧
          Prod.fst (Prod.fst (co 0)) = (THE kc').val_approx_spt ∧
          every_Fn_vs_NONE exps ∧ every_Fn_SOME exps ∧
          (∀ k, every_Fn_vs_NONE (Prod.fst (Prod.snd (co k))) ∧
              every_Fn_SOME (Prod.fst (Prod.snd (co k))))) →
      (oracle_monotonic (LIST_TO_SET ∘ code_locs ∘ Prod.fst ∘ Prod.snd) (· < ·)
              (LIST_TO_SET (code_locs exps)) co →
          oracle_monotonic (LIST_TO_SET ∘ code_locs ∘ Prod.fst ∘ Prod.snd) (· < ·)
              (LIST_TO_SET (code_locs exps')) co2) ∧
      (∀ k, clos_callProof.syntax_ok (Prod.fst (Prod.snd (co k))) →
          clos_callProof.syntax_ok (Prod.fst (Prod.snd (co2 k)))) ∧
      (∀ k, Prod.snd (Prod.snd (co k)) = [] → Prod.snd (Prod.snd (co2 k)) = []) ∧
      (∀ k, (∀ k, every_Fn_SOME (Prod.fst (Prod.snd (co k))) ∧ Prod.snd (Prod.snd (co k)) = []) →
          (every_Fn_SOME (Prod.fst (Prod.snd (co2 k))) ∧
              every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (co2 k)))))) := by
  intro co2 hc ho
  have hmain := (bagThin (clos_knownProof.compile_code_locs_bag _ _ _ _ hc)).1
  cases kc with
  | none =>
    cases hc
    exact ⟨id,fun _ => id,fun _ => id,fun k h => ⟨(h k).1,by
      change every_Fn_SOME (MAP _ (co k).2.2)
      rw [(h k).2]; simp [MAP,every_Fn_SOME]⟩⟩
  | some c =>
    obtain ⟨hs,h0,hn,he,ha⟩ := ho (by simp [IS_SOME])
    simp only [clos_known.compile,Prod.mk.injEq] at hc
    rw [← hc.1] at h0
    have hg := known_state_oracle_globals_approx c c co _ (clos_fvs.compile exps) _
      ⟨hs,h0,rfl,(clos_fvsProof.remove_fvs_every_Fn_vs_NONE ..).mpr hn,
        (clos_fvsProof.remove_fvs_every_Fn_SOME ..).mpr he,ha⟩
    have hl (k : Nat) : (∀ x ∈ code_locs (co2 k).2.1, x ∈ code_locs (co k).2.1) ∧
        (ALL_DISTINCT (code_locs (co k).2.1) → ALL_DISTINCT (code_locs (co2 k).2.1)) := by
      have h := bagThin (clos_knownProof.known_code_locs_bag (clos_known.reset_inline_factor c)
        (clos_fvs.compile (co k).2.1) [] (co k).1.1 _ _ rfl)
      rw [clos_fvs.compile,clos_fvsProof.code_locs_remove_fvs] at h
      simp only [co2,clos_knownProof.known_co,Function.comp_apply,SND_pure_co,SND_state_co,
        clos_letop.compile_inc,clos_ticks.compile_inc,clos_fvs.compile_inc,kcompile_inc_uncurry,
        clos_letopProof.code_locs_let_op,clos_ticksProof.code_locs_remove_ticks]
      exact h
    refine ⟨fun h => ⟨fun i j x y e => h.1 i j x y ⟨e.1,(hl i).1 x e.2.1,(hl j).1 y e.2.2⟩,
      fun i x y e => h.2 i x y ⟨hmain x e.1,(hl i).1 y e.2⟩⟩,?_,fun _ _ => rfl,?_⟩
    · intro k h
      exact ⟨(every_Fn_SOME_known_co co k _).1 ⟨h.1,(hg k).2⟩,
        (every_Fn_vs_NONE_known_co co k _).1 ⟨h.2.1,(hg k).1⟩,(hl k).2 h.2.2⟩
    · intro k h
      refine ⟨(every_Fn_SOME_known_co co k _).1 ⟨(h k).1,(hg k).2⟩,?_⟩
      change every_Fn_SOME (MAP _ [])
      simp [MAP,every_Fn_SOME]

/- HOL4: MEM x (code_locs (SND (clos_number$compile_inc n exps))) ==>
    n < x /\ x < FST (clos_number$compile_inc n exps) -/
theorem MEM_number_compile_inc_locs (x n : Nat) (exps : List exp) :
    MEM x (code_locs (Prod.snd (clos_number.compile_inc n exps))) →
      n < x ∧ x < Prod.fst (clos_number.compile_inc n exps) := by
  intro h
  unfold clos_number.compile_inc at *
  generalize he : misc.make_even (n + max exps.length 1) = k at *
  have hh : n < k := by rw [← he]; unfold misc.make_even; split <;> omega
  have p := (clos_numberProof.renumber_code_locs_list_distinct k exps).2
  simp only at h
  rw [locCons,code_locs,code_locs,List.nil_append] at h
  exact ⟨Nat.lt_of_lt_of_le hh ((_root_.Aux.EVERY_iff ..).mp p.1 x h),
    (_root_.Aux.EVERY_iff ..).mp p.2 x h⟩

/- HOL4: is_state_oracle (ignore_table clos_number$compile_inc) co ==>
  FST (clos_number$compile_inc (FST (FST (co j))) (FST (SND (co j)))) =
    FST (FST (co (j + 1))) -/
theorem number_oracle_FST_inc {α β : Type} (co : Nat → (Nat × α) × List exp × β) (j : Nat) :
    is_state_oracle (clos_number.ignore_table clos_number.compile_inc) co →
      Prod.fst (clos_number.compile_inc (Prod.fst (Prod.fst (co j))) (Prod.fst (Prod.snd (co j)))) =
        Prod.fst (Prod.fst (co (j + 1))) := by
  exact fun h => (h j).symm

/- HOL4: is_state_oracle (ignore_table clos_number$compile_inc) co ==>
    !j i. i < j ==> FST (FST (co i)) < FST (FST (co j)) -/
theorem number_oracle_FST_strict_mono {α β : Type} (co : Nat → (Nat × α) × List exp × β) :
    is_state_oracle (clos_number.ignore_table clos_number.compile_inc) co →
      ∀ j i, i < j → Prod.fst (Prod.fst (co i)) < Prod.fst (Prod.fst (co j)) := by
  intro h j i hij
  induction j with
  | zero => omega
  | succ j ih =>
    rw [← number_oracle_FST_inc co j h]
    have hle : (co i).1.1 ≤ (co j).1.1 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e|l
      · simp [e]
      · exact Nat.le_of_lt (ih l)
    simp only [clos_number.compile_inc]
    apply Nat.lt_of_lt_of_le _ (clos_numberProof.renumber_code_locs_inc.1 _ _)
    unfold misc.make_even
    split <;> omega

/- HOL4: is_state_oracle (ignore_table clos_number$compile_inc) co ==>
    !j i. i <= j ==> FST (FST (co i)) <= FST (FST (co j)) -/
theorem number_oracle_FST_mono {α β : Type} (co : Nat → (Nat × α) × List exp × β) :
    is_state_oracle (clos_number.ignore_table clos_number.compile_inc) co →
      ∀ j i, i ≤ j → Prod.fst (Prod.fst (co i)) ≤ Prod.fst (Prod.fst (co j)) := by
  intro h j i hi
  rcases Nat.eq_or_lt_of_le hi with e|l
  · simp [e]
  · exact Nat.le_of_lt (number_oracle_FST_strict_mono co h j i l)

/- HOL4: SND (SND (ignore_table f st p)) = SND p -/
theorem SND_SND_ignore_table {α β γ δ ε : Type} (f : α → β → γ × δ) (st : α) (p : β × ε) :
    Prod.snd (Prod.snd (clos_number.ignore_table f st p)) = Prod.snd p := by
  rfl

/- HOL4: FST (SND (ignore_table f st p)) = SND (f st (FST p)) -/
theorem FST_SND_ignore_table {α β γ δ ε : Type} (f : α → β → γ × δ) (st : α) (p : β × ε) :
    Prod.fst (Prod.snd (clos_number.ignore_table f st p)) = Prod.snd (f st (Prod.fst p)) := by
  rfl

/- HOL4: is_state_oracle (ignore_table clos_number$compile_inc) co /\
    FST (FST (co 0)) >= FST (renumber_code_locs_list n exps) ==>
    oracle_monotonic (set ∘ code_locs ∘ FST ∘ SND) $<
        (set (code_locs (SND (renumber_code_locs_list n exps))))
        (state_co (ignore_table clos_number$compile_inc) co) -/
theorem renumber_code_locs_monotonic {α β : Type} (co : Nat → (Nat × α) × List exp × β) (n : Nat)
    (exps : List exp) :
    is_state_oracle (clos_number.ignore_table clos_number.compile_inc) co ∧
      Prod.fst (Prod.fst (co 0)) ≥ Prod.fst (clos_number.renumber_code_locs_list n exps) →
      oracle_monotonic (LIST_TO_SET ∘ code_locs ∘ Prod.fst ∘ Prod.snd) (· < ·)
          (LIST_TO_SET (code_locs (Prod.snd (clos_number.renumber_code_locs_list n exps))))
          (state_co (clos_number.ignore_table clos_number.compile_inc) co) := by
  rintro ⟨h,h0⟩
  constructor
  · rintro i j x y ⟨lt,hx,hy⟩
    have a := (MEM_number_compile_inc_locs x (co i).1.1 (co i).2.1 hx).2
    rw [number_oracle_FST_inc co i h] at a
    exact Nat.lt_trans (Nat.lt_of_lt_of_le a (number_oracle_FST_mono co h j _ lt))
      (MEM_number_compile_inc_locs y (co j).1.1 (co j).2.1 hy).1
  · rintro i x y ⟨hx,hy⟩
    have a := (_root_.Aux.EVERY_iff ..).mp (clos_numberProof.renumber_code_locs_list_distinct n exps).2.2 x hx
    have b := number_oracle_FST_mono co h i 0 (Nat.zero_le _)
    have c := (MEM_number_compile_inc_locs y (co i).1.1 (co i).2.1 hy).1
    omega

/- HOL4: SND (cond_mti_compile_inc do_it ma v)
    = (if do_it then [] else SND v) -/
theorem SND_cond_mti_compile_inc {α : Type} (do_it : Prop) (ma : Nat) (v : List exp × List α) :
    Prod.snd (clos_mti.cond_mti_compile_inc do_it ma v)
      = (if do_it then [] else Prod.snd v) := by
  unfold clos_mti.cond_mti_compile_inc; split <;> rfl

/- HOL4: compile c.do_call exps = (exps', g, aux) ==>
  set (MAP FST aux) ⊆ IMAGE SUC (set (code_locs exps)) -/
theorem ccompile_aux_subset (c : config) (exps exps' : List exp) (g : num_set)
    (aux : List (Nat × Nat × exp)) :
    clos_call.compile c.do_call exps = (exps', g, aux) →
      SUBSET (LIST_TO_SET (MAP Prod.fst aux)) (IMAGE Nat.succ (LIST_TO_SET (code_locs exps))) := by
  unfold clos_call.compile
  split
  · intro h x hx
    exact (clos_callProof.calls_add_SUC_code_locs _ _ _ _ h x hx).resolve_left (by simp [LIST_TO_SET])
  · intro h; cases h; intro x hx; contradiction

/- HOL4: compile c.do_call exps = (exps', g, aux) ==>
  set (code_locs (exps' ++ MAP (SND ∘ SND) aux)) ⊆ (set (code_locs exps)) -/
theorem ccompile_locs_subset (c : config) (exps exps' : List exp) (g : num_set)
    (aux : List (Nat × Nat × exp)) :
    clos_call.compile c.do_call exps = (exps', g, aux) →
      SUBSET (LIST_TO_SET (code_locs (exps' ++ MAP (Prod.snd ∘ Prod.snd) aux))) ((LIST_TO_SET (code_locs exps))) := by
  unfold clos_call.compile
  split
  · intro h
    rw [locAppend]
    intro x hx
    have a := clos_callProof.calls_code_locs_MEM _ _ _ _ h x (List.mem_append.mp hx)
    simpa [MAP,code_locs,MEM] using a
  · intro h; cases h; simp [MAP]; exact fun _ h => h

/- HOL4: EVERY esgc_free y ==>
  EVERY esgc_free (SND (clos_number$compile_inc x y)) -/
theorem number_compile_inc_esgc_free (x : Nat) (y : List exp) :
    EVERY esgc_free y →
      EVERY esgc_free (Prod.snd (clos_number.compile_inc x y)) := by
  intro h
  simp only [clos_number.compile_inc, EVERY]
  exact ⟨by simp [esgc_free],clos_numberProof.renumber_code_locs_esgc_free.1 _ y _ _ ⟨rfl,h⟩⟩

/- HOL4: oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ FST ∘ SND) $< St co ==>
  oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ FST ∘ SND) $< St
       (state_co (ignore_table clos_number$compile_inc) co) -/
theorem number_monotonic_elist_globals {α β : Type} (co : Nat → (Nat × α) × List exp × β)
    (St : set Nat) :
    oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·) St co →
      oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·) St
           (state_co (clos_number.ignore_table clos_number.compile_inc) co) := by
  simp only [oracle_monotonic,Function.comp_apply,SND_state_co,FST_SND_ignore_table,
    elist_globals_SND_ncompile_inc]
  exact id

/- HOL4: oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ FST ∘ SND) $<
       (SET_OF_BAG (elist_globals exps)) co ==>
  oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ FST ∘ SND) $<
       (SET_OF_BAG (elist_globals (compile do_it ma exps)))
       (pure_co (cond_mti_compile_inc do_it ma) ∘ co) -/
theorem cond_mti_monotonic_elist_globals {α β : Type} (co : Nat → α × List exp × List β)
    (exps : List exp) (do_it : Prop) (ma : Nat) :
    oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·)
           (SET_OF_BAG (elist_globals exps)) co →
      oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·)
           (SET_OF_BAG (elist_globals (clos_mti.compile do_it ma exps)))
           (pure_co (clos_mti.cond_mti_compile_inc do_it ma) ∘ co) := by
  by_cases h : do_it <;>
    simp [oracle_monotonic,clos_mti.cond_mti_compile_inc,clos_mti.compile_inc,SND_pure_co,h,
      clos_mti.compile,clos_mtiProof.intro_multi_preserves_elist_globals]

/- HOL4: (!x. x IN A ==> x <= (n : num)) /\ (!x. x IN B ==> n < x) ==>
  DISJOINT A B -/
theorem DISJOINT_LE_GT (A B : set Nat) (n : Nat) :
    (∀ x, x ∈ A → x ≤ n) ∧ (∀ x, x ∈ B → n < x) →
      DISJOINT A B := by
  rintro ⟨ha,hb⟩
  apply (_root_.Aux.DISJOINT_iff ..).mpr
  rintro x ⟨hx,hy⟩
  exact Nat.not_lt_of_ge (ha x hx) (hb x hy)

/- HOL4: oracle_monotonic f R St co /\ St' ⊆ St ==>
  oracle_monotonic f R St' co -/
theorem oracle_monotonic_init_subset {α β : Type} (f : α → set β) (R : β → β → Prop)
    (St St' : set β) (co : Nat → α) :
    oracle_monotonic f R St co ∧ SUBSET St' St →
      oracle_monotonic f R St' co := by
  rintro ⟨h,s⟩
  exact ⟨h.1, fun i x y e => h.2 i x y ⟨s _ e.1,e.2⟩⟩

/- HOL4: FST (clos_knownProof$known_co kc co n) = SND (FST (co n)) -/
theorem FST_known_co {κ : Type} (kc : Option clos_known.config)
    (co : closSem.clos_co (spt clos_known.val_approx × κ)) (n : Nat) :
    Prod.fst (clos_knownProof.known_co kc co n) = Prod.snd (Prod.fst (co n)) := by
  cases kc <;> rfl

/- HOL4: closSem$semantics (ffi:'ffi ffi_state) c.max_app FEMPTY co1
    (compile_common_inc c cc) pe es1 ≠ Fail ∧
   compile_common c es1 = (c', code2) ∧
   (∀n. SND (SND (co1 n)) = []) ∧
   (c.do_mti ⇒ 1 ≤ c.max_app ∧ EVERY no_mti es1 ∧
     (∀n. EVERY no_mti (FST(SND(co1 n))))) ∧
   (c.do_call ⇒ every_Fn_vs_NONE es1 /\
       is_state_oracle clos_call$compile_inc
           (clos_knownProof$known_co c.known_conf
               (state_co (ignore_table clos_number$compile_inc)
                   (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co1)))
           /\
       FST (SND (SND (FST (co1 0)))) = FST (SND (compile c.do_call (SND
           (compile_inc_post_kcompile c es1))))) ∧
   (IS_SOME c.known_conf ⇒
       1 ≤ c.max_app ∧
       oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ FST ∘ SND) $<
           (SET_OF_BAG (elist_globals es1)) co1 ∧
       is_state_oracle (clos_known$compile_inc (THE c.known_conf))
           (pure_co ^fvs_inc ∘
               state_co (ignore_table clos_number$compile_inc)
                   (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co1)) /\
       FST (SND (FST (co1 0))) =
           (THE (FST (compile_inc_post_kcompile c es1))).val_approx_spt ∧
       (∀n'. BAG_ALL_DISTINCT (elist_globals (FST (SND (co1 n')))) ∧
               EVERY esgc_free (FST (SND (co1 n'))))) ∧
   ¬contains_App_SOME c.max_app es1 ∧ clos_knownProof$syntax_ok es1 ∧
   (∀n. ¬contains_App_SOME c.max_app (FST(SND(co1 n))) ∧
           every_Fn_vs_NONE (FST (SND (co1 n)))) ∧
   is_state_oracle (ignore_table clos_number$compile_inc)
       (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co1) ∧
   FST (FST (co1 0)) >= FST (renumber_code_locs_list (make_even
       (c.next_loc + MAX 1 (LENGTH es1))) (compile c.do_mti c.max_app es1)) ∧
   oracle_monotonic (set ∘ MAP FST ∘ SND ∘ SND) $< (count (FST (FST (co1 0))))
      (state_co (cond_call_compile_inc c.do_call)
         (clos_knownProof$known_co c.known_conf
            (state_co (ignore_table clos_number$compile_inc)
               (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co1))))
   ⇒
   closSem$semantics ffi c.max_app (alist_to_fmap code2)
     (pure_co clos_annotate$compile_inc o
       state_co (cond_call_compile_inc c.do_call)
       (clos_knownProof$known_co c.known_conf
           (state_co (ignore_table clos_number$compile_inc)
             (pure_co (cond_mti_compile_inc c.do_mti c.max_app) o co1))))
     cc pe ([Call None 0 c'.start []]) =
   closSem$semantics ffi c.max_app FEMPTY co1 (compile_common_inc c cc) pe es1 -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem joinTables {α β : Type} (l r : List (α × β)) :
    alist_to_fmap (l++r) = FUNION (alist_to_fmap l) (alist_to_fmap r) := by
  apply _root_.Aux.fmap_ext
  intro i
  rw [_root_.Aux.look_FUNION,_root_.Aux.look_alist_to_fmap,_root_.Aux.look_alist_to_fmap,
    _root_.Aux.look_alist_to_fmap,_root_.Aux.ALOOKUP_append]

theorem chainSpace (c d : config) (es ys : List exp) (a : List (Nat × Nat × exp × metadata))
    (hc : compile_common c es = (d,clos_annotate.compile (chain_exps c.next_loc ys ++ a))) :
    let s := IMAGE (Nat.add c.next_loc) (count (LENGTH ys))
    DISJOINT s (FDOM (alist_to_fmap a)) ∧
    SUBSET (UNION s (FDOM (alist_to_fmap a))) (count d.next_loc) := by
  intro s
  obtain ⟨hd,hb⟩ := commonRange _ _ _ _ hc
  rw [clos_annotateProof.MAP_FST_compile,_root_.Aux.ALL_DISTINCT_iff,List.nodup_append] at hd
  rw [clos_annotateProof.MAP_FST_compile] at hb
  have l (i : Nat) (h : s i) : i ∈ MAP Prod.fst (chain_exps c.next_loc ys) := by
    obtain ⟨k,rfl,hk⟩ := h
    rw [MAP_FST_chain_exps_any,_root_.Aux.COUNT_LIST_eq]
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)),rfl⟩
  have r (i : Nat) (h : FDOM (alist_to_fmap a) i) : i ∈ MAP Prod.fst a := by
    obtain ⟨x,hx⟩ := (_root_.Aux.FDOM_iff ..).mp h
    rw [_root_.Aux.look_alist_to_fmap] at hx
    exact List.mem_map.mpr ⟨(i,x),_root_.Aux.ALOOKUP_some_mem _ _ _ hx,rfl⟩
  have nd := hd.1
  rw [MAP,List.map_append,List.nodup_append] at nd
  refine ⟨(_root_.Aux.DISJOINT_iff ..).mpr (fun i hi => nd.2.2 i (l i hi.1) i (r i hi.2) rfl),?_⟩
  intro i hi
  apply hb i
  apply List.mem_append_left
  rw [MAP,List.map_append]
  exact List.mem_append.mpr (hi.imp (l i) (r i))

theorem mtiFirst {α : Type} (b : Prop) (m : Nat) (p : List exp × List α) :
    (clos_mti.cond_mti_compile_inc b m p).1 = clos_mti.compile b m p.1 := by
  by_cases h : b <;> simp [clos_mti.cond_mti_compile_inc,clos_mti.compile,clos_mti.compile_inc,h]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_common_semantics {κ φ : Type} (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop)
    (cc : clos_cc κ) (c c' : config) (co1 : closSem.clos_co (Conf κ)) (es1 : List exp)
    (code2 : List (Nat × Nat × exp × metadata)) :
    closSem.semantics ffi c.max_app FEMPTY co1
       (compile_common_inc c cc) pe es1 ≠ .Fail ∧
      compile_common c es1 = (c', code2) ∧
      (∀ n, Prod.snd (Prod.snd (co1 n)) = []) ∧
      (c.do_mti → 1 ≤ c.max_app ∧ EVERY no_mti es1 ∧
        (∀ n, EVERY no_mti (Prod.fst (Prod.snd (co1 n))))) ∧
      (c.do_call → every_Fn_vs_NONE es1 ∧
          is_state_oracle clos_call.compile_inc
              (clos_knownProof.known_co c.known_conf
                  (state_co (clos_number.ignore_table clos_number.compile_inc)
                      (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co1))) ∧
          Prod.fst (Prod.snd (Prod.snd (Prod.fst (co1 0)))) = Prod.fst (Prod.snd (clos_call.compile c.do_call (Prod.snd
              (compile_inc_post_kcompile c es1))))) ∧
      (IS_SOME c.known_conf →
          1 ≤ c.max_app ∧
          oracle_monotonic (SET_OF_BAG ∘ elist_globals ∘ Prod.fst ∘ Prod.snd) (· < ·)
              (SET_OF_BAG (elist_globals es1)) co1 ∧
          is_state_oracle (clos_known.compile_inc (THE c.known_conf))
              (pure_co (clos_fvs.compile_inc : clos_prog → clos_prog) ∘
                  state_co (clos_number.ignore_table clos_number.compile_inc)
                      (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co1)) ∧
          Prod.fst (Prod.snd (Prod.fst (co1 0))) =
              (THE (Prod.fst (compile_inc_post_kcompile c es1))).val_approx_spt ∧
          (∀ n', BAG_ALL_DISTINCT (elist_globals (Prod.fst (Prod.snd (co1 n')))) ∧
                  EVERY esgc_free (Prod.fst (Prod.snd (co1 n'))))) ∧
      ¬contains_App_SOME c.max_app es1 ∧ clos_knownProof.syntax_ok es1 ∧
      (∀ n, ¬contains_App_SOME c.max_app (Prod.fst (Prod.snd (co1 n))) ∧
              every_Fn_vs_NONE (Prod.fst (Prod.snd (co1 n)))) ∧
      is_state_oracle (clos_number.ignore_table clos_number.compile_inc)
          (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co1) ∧
      Prod.fst (Prod.fst (co1 0)) ≥ Prod.fst (clos_number.renumber_code_locs_list (misc.make_even
          (c.next_loc + max 1 (LENGTH es1))) (clos_mti.compile c.do_mti c.max_app es1)) ∧
      oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ Prod.snd) (· < ·) (count (Prod.fst (Prod.fst (co1 0))))
         (state_co (clos_call.cond_call_compile_inc c.do_call)
            (clos_knownProof.known_co c.known_conf
               (state_co (clos_number.ignore_table clos_number.compile_inc)
                  (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co1)))) →
      closSem.semantics ffi c.max_app (alist_to_fmap code2)
        (pure_co clos_annotate.compile_inc ∘
          state_co (clos_call.cond_call_compile_inc c.do_call)
          (clos_knownProof.known_co c.known_conf
              (state_co (clos_number.ignore_table clos_number.compile_inc)
                (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co1))))
        cc pe ([Call .None 0 c'.start []]) =
      closSem.semantics ffi c.max_app FEMPTY co1 (compile_common_inc c cc) pe es1 := by
  rintro ⟨hn,hc,hem,hmt,hcall,hknown,happ,hsy,hfn,hnum,hle,hmono⟩
  let m := c.max_app
  let k := misc.make_even (c.next_loc + max 1 es1.length)
  let xs := clos_mti.compile c.do_mti m es1
  let r := clos_number.renumber_code_locs_list k xs
  let w := clos_known.compile c.known_conf r.2
  let z := clos_call.compile c.do_call w.2
  let a := add_metadata empty_metadata z.2.2
  let prog := chain_exps c.next_loc z.1 ++ a
  let co2 := pure_co (clos_mti.cond_mti_compile_inc c.do_mti m) ∘ co1
  let co3 := state_co (clos_number.ignore_table clos_number.compile_inc) co2
  let co4 := clos_knownProof.known_co c.known_conf co3
  let co5 := state_co (clos_call.cond_call_compile_inc c.do_call) co4
  let cc5 := pure_cc clos_annotate.compile_inc cc
  let cc4 := clos_state_cc (clos_call.cond_call_compile_inc c.do_call) cc5
  let cc3 := clos_knownProof.known_cc c.known_conf cc4
  let cc2 := state_cc (clos_number.ignore_table clos_number.compile_inc) cc3
  have defn := hc
  have le : xs.length = es1.length := clos_mtiProof.compile_length _ _ _
  have even (n : Nat) : (if n%2 = 0 then n else n+1) = misc.make_even n := by
    simp [misc.make_even,_root_.Aux.EVEN_iff]
  unfold compile_common at defn
  unfold xs m at le
  simp only [le,even] at defn
  have hp : code2 = clos_annotate.compile prog := congrArg Prod.snd defn.symm
  have hstart : c'.start = c.next_loc := congrArg (fun p => p.1.start) defn.symm
  have hend : c'.next_loc = r.1 := congrArg (fun p => p.1.next_loc) defn.symm
  have em (i : Nat) : (co2 i).2.2 = [] := by
    simp [co2,SND_pure_co,SND_cond_mti_compile_inc,hem]
  have first (i : Nat) : (co2 i).2.1 = clos_mti.compile c.do_mti m (co1 i).2.1 :=
    mtiFirst _ _ _
  have none2 (i : Nat) : every_Fn_vs_NONE (co2 i).2.1 := by
    rw [first,compile_every_Fn_vs_NONE]
    exact (hfn i).2
  have syn3 (i : Nat) : clos_callProof.syntax_ok (co3 i).2.1 :=
    ⟨every_Fn_SOME_ncompile_inc _ _,(every_Fn_vs_NONE_ncompile_inc _ _).mpr (none2 i),
      ncompile_inc_code_locs_distinct _ _⟩
  have synr : clos_callProof.syntax_ok r.2 := renumber_code_locs_list_csyntax_ok k r.1 xs r.2
    ⟨rfl,(compile_every_Fn_vs_NONE ..).mpr hsy.1⟩
  have synw : clos_callProof.syntax_ok w.2 := kcompile_csyntax_ok _ _ _ _ (show
    clos_known.compile c.known_conf r.2 = (w.1,w.2) from rfl) synr
  have facts := known_co_facts c.known_conf w.1 co3 r.2 w.2 rfl (by
    intro hs
    have h := hknown hs
    exact ⟨h.2.2.1,h.2.2.2.1,synr.2.1,synr.1,fun i => ⟨(syn3 i).2.1,(syn3 i).1⟩⟩)
  have e2 := semantics_cond_mti_compile_inc ffi pe cc2 m co1 c.do_mti es1
    ⟨hn,fun h => ⟨fun i => ⟨hem i,(hmt h).2.2 i⟩,(hmt h).1,(hmt h).2.1⟩⟩
  have e3 := clos_numberProof.semantics_number ffi m co2 cc3 pe xs k
    (fun h => hn (e2.symm.trans h) : closSem.semantics ffi m FEMPTY co2 cc2 pe xs ≠ .Fail) (by
      refine ⟨fun h => happ ((clos_mtiProof.contains_App_SOME_compile ..).mp h),?_⟩
      intro i
      rw [first]
      exact ⟨em i,fun h => (hfn i).1 ((clos_mtiProof.contains_App_SOME_compile ..).mp h)⟩)
  have e4 := clos_knownProof.semantics_compile ffi m co3 cc3 pe r.2 c.known_conf cc4 co4 w.1 w.2
    (by
      refine ⟨?_,rfl,rfl,rfl,?_⟩
      · exact fun h => hn (e2.symm.trans (e3.symm.trans h))
      intro hs
      obtain ⟨pos,mono,hstate,heq,hfree⟩ := hknown hs
      refine ⟨⟨⟨synr.2.1,?_,?_⟩,hstate,heq.symm,?_,?_⟩,pos⟩
      · unfold r xs
        rw [elist_globals_SND_renumber_code_locs_list,compile_elist_globals]
        exact hsy.2.1
      · exact clos_numberProof.renumber_code_locs_esgc_free.1 k xs r.1 _ ⟨rfl,
          clos_mtiProof.compile_preserves_esgc_free _ _ _ hsy.2.2⟩
      · unfold r
        rw [elist_globals_SND_renumber_code_locs_list]
        exact number_monotonic_elist_globals co2 _ (cond_mti_monotonic_elist_globals co1 es1 _ _ mono)
      · intro i
        refine ⟨⟨(syn3 i).2.1,?_,?_⟩,em i⟩
        · change BAG_ALL_DISTINCT (elist_globals (clos_number.compile_inc (co2 i).1.1 (co2 i).2.1).2)
          rw [elist_globals_SND_ncompile_inc,first,compile_elist_globals]
          exact (hfree i).1
        · apply number_compile_inc_esgc_free (co2 i).1.1 (co2 i).2.1
          rw [first]
          exact clos_mtiProof.compile_preserves_esgc_free _ _ _ (hfree i).2)
  have e5 := semantics_cond_call_compile_inc ffi pe cc5 m co4 c.do_call w.2 z.1 z.2.1 z.2.2
    (alist_to_fmap a) (by
      refine ⟨fun h => hn (e2.symm.trans (e3.symm.trans (e4.symm.trans h))),rfl,rfl,?_⟩
      intro h
      refine ⟨synw,(hcall h).2.1,?_,facts.1 (renumber_code_locs_monotonic co2 k xs ⟨hnum,hle⟩),
        fun i => ⟨facts.2.1 i (syn3 i),facts.2.2.1 i (em i)⟩⟩
      unfold co4
      rw [FST_known_co]
      exact (hcall h).2.2.symm)
  have space := chainSpace c c' es1 z.1 a (by rw [← hp]; exact hc)
  have e6 := chain_exps_semantics_call ffi pe cc5 m c.next_loc (alist_to_fmap a) co5 z.1
    ⟨fun h => hn (e2.symm.trans (e3.symm.trans (e4.symm.trans (e5.symm.trans h)))),space.1,
      oracle_monotonic_init_subset _ _ _ _ _ ⟨hmono,fun i hi => Nat.lt_of_lt_of_le (space.2 i hi)
        (by rw [hend]; exact hle)⟩⟩
  rw [← joinTables] at e6
  have e7 := clos_annotateProof.semantics_annotate ffi m prog co5 cc pe [Call .None 0 c.next_loc []]
    (fun h => hn (e2.symm.trans (e3.symm.trans (e4.symm.trans (e5.symm.trans (e6.symm.trans h)))))) (by
      refine ⟨?_,?_,?_⟩
      · rw [every_Fn_vs_NONE,every_Fn_vs_NONE]; trivial
      · have syn := calls_compile_csyntax_ok c.do_call w.2 z.1 z.2.1 z.2.2 rfl synw
        unfold prog
        rw [MAP,List.map_append,every_Fn_vs_NONE_APPEND]
        exact ⟨(chain_exps_every_Fn_vs_NONE ..).mpr syn.1,by
          simpa [a,MAP,add_metadata,Function.comp_def] using syn.2⟩
      · intro i
        have h := every_Fn_vs_NONE_cond_call_compile_inc c.do_call (co4 i).1.1 (co4 i).2
        have h' := (facts.2.1 i (syn3 i)).2.1
        refine ⟨h.1 h',h.2 ⟨h',?_⟩⟩
        have he : (co4 i).2.2 = [] := facts.2.2.1 i (em i)
        rw [he,MAP,List.map_nil,every_Fn_vs_NONE]; trivial)
  rw [hp,hstart]
  exact e7.trans (e6.trans (e5.trans (e4.trans (e3.trans e2))))

/- HOL4: REPLICATE 1 x = [x] -/
theorem REPLICATE_1 {α : Type} (x : α) :
    REPLICATE 1 x = [x] := by
  rfl

/- HOL4: semantics (ffi:'ffi ffi_state) max_app code1 co1 cc1 pe [Call None 0 start []] ≠ Fail ∧
   (∀name arity c md.
     FLOOKUP code1 name = SOME (arity,c,md) ⇒
     ∃aux1 c2 aux2 md2.
       compile_exps max_app [c] aux1 = ([c2],aux2) ∧
       lookup (name + num_stubs max_app) code2 = SOME (arity,c2,md2) ∧
       code_installed aux2 code2) ∧
   clos_to_bvl$compile_prog max_app prog1 = prog2 ∧
   init_code code1 code2 max_app ∧
   FEVERY (λp. every_Fn_SOME [FST (SND (SND p))]) code1 ∧
   FEVERY (λp. every_Fn_vs_SOME [FST (SND (SND p))]) code1 ∧
   (∃md. lookup nsm1 code2 = SOME (0, init_globals max_app (num_stubs max_app + start),md)) /\
   (∃md. lookup (num_stubs max_app - 2) code2 = SOME (2,force_thunk_code,md)) ∧
   compile_oracle_inv max_app code1 cc1 co1 code2 cc2 co2 ∧
   code_installed (MAP (I ## I ## FST) prog2) code2
   ⇒
   bvlSem$semantics ffi code2 (co2 : num -> 'c # (num # num # bvl$exp # metadata) list) cc2 pe nsm1 =
   closSem$semantics ffi max_app code1 (co1 : 'c clos_co) cc1 pe [Call None 0 start []] -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem initRun {κ φ : Type} (s : bvlSem.state κ φ) (m start : Nat) (hs : s.globals = [])
    (hd : ∀ t p, t < m ∧ p < t → partial_app_fn_location m t p ∈ sptree.domain s.code) :
    bvlSem.evaluate ([init_globals m start],[],s) =
      bvlSem.evaluate ([bvl.Call 0 (some start) []],[],{s with globals := [some (global_table m)]}) := by
  let u := {s with globals := [none]}
  have a : bvlSem.evaluate ([bvl.Op (.GlobOp .AllocGlobal) [mk_const 1]],[],s) =
      (.Rval [bvlSem.Unit],u) := by
    rw [bvlSem.evaluate,evalConst]
    simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
    simp only [bvlSem.do_app,numNat,hs,List.nil_append]
    rfl
  have h := evaluate_init m m u hd
  let el := fun t => bvl.Op (.BlockOp (.Cons tuple_tag)) (REVERSE
    (GENLIST (fun p => bvl.Op (.Label (partial_app_fn_location m t p)) []) t))
  have b : bvlSem.evaluate ([bvl.Op (.BlockOp (.Cons tuple_tag)) (REVERSE (GENLIST el m))],
      [bvlSem.Unit],u) = (.Rval [global_table m],u) := by
    apply evalOp h
    simp [REVERSE,bvlSem.do_app,global_table]
  have d : bvlSem.evaluate ([bvl.Op (.GlobOp (.SetGlobal partial_app_label_table_loc))
      [bvl.Op (.BlockOp (.Cons tuple_tag)) (REVERSE (GENLIST el m))]],[bvlSem.Unit],u) =
      (.Rval [bvlSem.Unit],{s with globals := [some (global_table m)]}) := by
    rw [bvlSem.evaluate,b]
    simp only [bvlSem.fix_clock,Nat.min_self,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
    simp [bvlSem.do_app,u,partial_app_label_table_loc,closSem.get_global,LENGTH,LUPDATE,EL,HD]
  unfold init_globals
  rw [bvlSem.evaluate_def.2.2.2.2.1,a]
  simp only [List.singleton_append]
  rw [bvlSem.evaluate_def.2.2.2.2.1]
  unfold el REVERSE at d
  unfold mk_label
  rw [d]
  simp only [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,bvlSem.evaluate_def.1]

theorem launch {κ φ : Type} (s : bvlSem.state κ φ) (n : Nat) (e : bvl.exp) (md : metadata)
    (h : sptree.lookup n s.code = some (0,e,md)) :
    bvlSem.evaluate ([bvl.Call 0 (some n) []],[],{s with clock := s.clock+1}) =
    bvlSem.evaluate ([e],[],s) := by
  rw [bvlSem.evaluate,bvlSem.evaluate]
  simp [bvlSem.fix_clock,bvlSem.find_code,h,bvlSem.dec_clock]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_prog_semantics {κ φ : Type} (ffi : ffi.ffi_state φ) (max_app start nsm1 : Nat)
    (code1 : SCode metadata) (code2 : bvlSem.Code) (co1 : closSem.clos_co κ) (cc1 : clos_cc κ)
    (co2 : bvlSem.CO κ) (cc2 : bvlSem.CC κ) (pe : Nat → Nat → Prop)
    (prog1 : List (Nat × Nat × exp × metadata)) (prog2 : bvlSem.Prog) :
    closSem.semantics ffi max_app code1 co1 cc1 pe [Call .None 0 start []] ≠ .Fail ∧
      (∀ name arity c md,
        FLOOKUP code1 name = some (arity, c, md) →
        ∃ aux1 c2 aux2 md2,
          compile_exps max_app [c] aux1 = ([c2], aux2) ∧
          sptree.lookup (name + num_stubs max_app) code2 = some (arity, c2, md2) ∧
          code_installed aux2 code2) ∧
      clos_to_bvl.compile_prog max_app prog1 = prog2 ∧
      init_code code1 code2 max_app ∧
      FEVERY (fun p => every_Fn_SOME [Prod.fst (Prod.snd (Prod.snd p))]) code1 ∧
      FEVERY (fun p => every_Fn_vs_SOME [Prod.fst (Prod.snd (Prod.snd p))]) code1 ∧
      (∃ md, sptree.lookup nsm1 code2 = some (0, init_globals max_app (num_stubs max_app + start), md)) ∧
      (∃ md, sptree.lookup (num_stubs max_app - 2) code2 = some (2, force_thunk_code, md)) ∧
      compile_oracle_inv max_app code1 cc1 co1 code2 cc2 co2 ∧
      code_installed (MAP (Prod.map HOL.I (Prod.map HOL.I Prod.fst)) prog2) code2 →
      bvlSem.semantics ffi code2 co2 cc2 pe nsm1 =
      closSem.semantics ffi max_app code1 co1 cc1 pe [Call .None 0 start []] := by
  rintro ⟨hn,_,_,hi,h1,h2,⟨md,hmd⟩,hf,ho,_⟩
  let rel := fun (_ : SCode metadata) (_ : closSem.clos_co κ) (_ : clos_cc κ) (_ : List exp)
      (_ : bvlSem.Code) (_ : bvlSem.CO κ) (_ : bvlSem.CC κ) (_ : Nat) => True
  refine IMP_semantics_eq _ _ _ _ _ _ _ _ _ _ _ rel ⟨?_,hn⟩ trivial
  rintro k r s ⟨he,hr,_⟩
  let st := closSem.initial_state ffi max_app code1 co1 cc1 pe k
  let init := bvlSem.initial_state ffi code2 co2 cc2 pe
  let t := {init k with globals := [some (global_table max_app)]}
  have hs : state_rel FEMPTY st t := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,hi,hf,ho,rfl⟩
    all_goals simp [st,t,init,closSem.initial_state,bvlSem.initial_state,num_added_globals,
      LIST_REL,closSem.get_global,LENGTH,EL,HD,INJ,FDOM,FRANGE,FEMPTY,FLOOKUP,SUBSET]
    rfl
  have comp : compile_exps st.max_app [Call .None 0 start []] [] =
      ([bvl.Call 0 (some (num_stubs max_app + start)) []],[]) := by
    simp [compile_exps,compile_exp_sing,compile_exp_list,st,closSem.initial_state,Nat.add_comm]
  obtain ⟨ck,q,u,f,hq,hrel,hu,_⟩ := compile_exps_correct.1 _ _ _ st [] t [] FEMPTY _ _ _ _
    ⟨rfl,he,hr,comp,by rw [every_Fn_SOME,every_Fn_SOME]; trivial,h1,by rw [every_Fn_vs_SOME,every_Fn_vs_SOME]; trivial,h2,
      True.intro,True.intro,hs⟩
  refine ⟨ck+1,q,u,?_,?_,hu.1⟩
  · rw [← Nat.add_assoc]
    apply (launch (init (k+ck)) _ _ _ hmd).trans
    rw [initRun _ _ _ rfl]
    · exact hq
    · intro a b h
      obtain ⟨v,hv⟩ := hi.2.2.1 a b h
      exact (_root_.Aux.domain_iff ..).mpr ⟨_,hv⟩
  · rcases r with _ | (_ | _) <;> rcases q with _ | (_ | _) <;>
      simp only [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel] at hrel ⊢ <;>
      first | assumption | trivial

/- HOL4: compile_exps max_app xs aux = (c,aux1) ==>
  LENGTH c = LENGTH xs ∧ ∃ys. aux1 = ys ++ aux -/
theorem compile_exps_IMP_acc (max_app : Nat) (xs : List exp) (aux aux1 : List (Nat × Nat × bvl.exp))
    (c : List bvl.exp) :
    compile_exps max_app xs aux = (c, aux1) →
      LENGTH c = LENGTH xs ∧ ∃ ys, aux1 = ys ++ aux := by
  exact lemma _ _ _ _ _

/- HOL4: !xs n aux aux_extra. build_aux n xs (aux ++ aux_extra) =
    ((\(ys, aux2). (ys, aux2 ++ aux_extra)) (build_aux n xs aux)) -/
theorem build_aux_append_aux :
    ∀ xs n aux aux_extra, build_aux n xs (aux ++ aux_extra) =
      ((fun (ys, aux2) => (ys, aux2 ++ aux_extra)) (build_aux n xs aux)) := by
  intro xs n
  induction xs generalizing n with
  | nil => simp [build_aux]
  | cons x xs ih => intro a; exact ih (n+2) ((n,x)::a)

/- HOL4: !max_app xs aux. compile_exps max_app xs (aux ++ aux_extra) =
    ((\(ys, aux2). (ys, aux2 ++ aux_extra)) (compile_exps max_app xs aux)) -/
theorem compile_exps_append_aux (aux_extra : List (Nat × Nat × bvl.exp)) :
    ∀ max_app xs aux, compile_exps max_app xs (aux ++ aux_extra) =
      ((fun (ys, aux2) => (ys, aux2 ++ aux_extra)) (compile_exps max_app xs aux)) := by
  exact fun m xs a => compAppend m xs a aux_extra

/- HOL4: compile_exps max_app xs aux =
    ((\(ys, aux2). (ys, aux2 ++ aux)) (I compile_exps max_app xs [])) -/
theorem compile_exps_eq_append (max_app : Nat) (xs : List exp) (aux : List (Nat × Nat × bvl.exp)) :
    compile_exps max_app xs aux =
      ((fun (ys, aux2) => (ys, aux2 ++ aux)) (I compile_exps max_app xs [])) := by
  simpa [HOL.I] using compile_exps_append_aux aux max_app xs []

/- HOL4: extract_name exps = (n, real_es) ==>
  code_locs real_es = code_locs exps -/
theorem extract_name_code_locs (exps real_es : List exp) (n : Nat) :
    extract_name exps = (n, real_es) →
      code_locs real_es = code_locs exps := by
  intro h
  rcases extractCases _ _ _ h with rfl|⟨t,rfl,_⟩
  · rfl
  · rw [locCons,code_locs,code_locs,List.nil_append]

/- HOL4: extract_name exps = (n, real_es) ==>
  MAP FST (chain_exps n real_es) = extracted_addrs exps -/
theorem extract_name_MAP_FST_addrs (exps real_es : List exp) (n : Nat) :
    extract_name exps = (n, real_es) →
      MAP Prod.fst (chain_exps n real_es) = extracted_addrs exps := by
  intro h
  rw [MAP_FST_chain_exps_any]
  by_cases e : exps = []
  · subst exps; cases h; rfl
  · simp [extracted_addrs,e,h,LENGTH,MAP,Nat.add]

/- HOL4: (ALL_DISTINCT (req_compile_inc_addrs [] prog) ==>
    ALL_DISTINCT (MAP FST (compile_inc max_app prog))) /\
  (set (MAP FST (compile_inc max_app prog)) ⊆
    set (MAP ($+ (num_stubs max_app)) (req_compile_inc_addrs [] prog))) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem keysProg (m : Nat) (prog : clos_prog) :
    (MAP Prod.fst (compile_inc m prog)).Perm
    (MAP (Nat.add (num_stubs m)) (req_compile_inc_addrs [] prog)) := by
  have mapProg (ls : List (Nat × Nat × exp × metadata)) :
      MAP Prod.fst (compile_prog m ls) = MAP (Nat.add (num_stubs m))
        (MAP Prod.fst ls ++ REVERSE (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) ls))) := by
    rw [compile_prog_code_locs]; simp [MAP]
  rw [compile_inc_uncurry,mapProg]
  cases he : extract_name prog.1 with
  | mk n es =>
    have a := extract_name_MAP_FST_addrs _ _ _ he
    have e := extract_name_code_locs _ _ _ he
    simp only [MAP] at *
    apply List.Perm.map
    rw [List.map_append,a,List.map_append,locAppend]
    have ch := chain_exps_code_locs n es
    unfold MAP at ch
    rw [ch,e]
    simp only [req_compile_inc_addrs,List.map_nil,List.flatten_nil,List.append_nil,REVERSE]
    apply List.Perm.trans (List.Perm.append_left _ (List.reverse_perm _))
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _


end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_inc_req_addrs (max_app : Nat) (prog : clos_prog) :
    (ALL_DISTINCT (req_compile_inc_addrs [] prog) →
        ALL_DISTINCT (MAP Prod.fst (compile_inc max_app prog))) ∧
      SUBSET (LIST_TO_SET (MAP Prod.fst (compile_inc max_app prog)))
        (LIST_TO_SET (MAP (Nat.add (num_stubs max_app)) (req_compile_inc_addrs [] prog))) := by
  have h := keysProg max_app prog
  constructor
  · intro d
    rw [_root_.Aux.ALL_DISTINCT_iff]
    exact h.nodup_iff.mpr (_root_.Aux.nodup_map_inj _ (fun _ _ e => Nat.add_left_cancel e)
      ((_root_.Aux.ALL_DISTINCT_iff ..).mp d))
  · exact fun _ => h.mem_iff.mp

/- HOL4: oracle_monotonic (set ∘ MAP ($+ (num_stubs max_app))
        ∘ req_compile_inc_addrs [] ∘ SND) $< St co ==>
  oracle_monotonic (set ∘ MAP FST ∘ SND) $< St
    (pure_co (compile_inc max_app) ∘ co) -/
theorem compile_inc_monotonic {κ : Type} (max_app : Nat) (St : set Nat) (co : closSem.clos_co κ) :
    oracle_monotonic (LIST_TO_SET ∘ MAP (Nat.add (num_stubs max_app))
            ∘ req_compile_inc_addrs [] ∘ Prod.snd) (· < ·) St co →
      oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd) (· < ·) St
        (pure_co (compile_inc max_app) ∘ co) := by
  intro h
  exact ⟨fun i j x y e => h.1 i j x y ⟨e.1,(compile_inc_req_addrs _ (co i).2).2 _ e.2.1,
      (compile_inc_req_addrs _ (co j).2).2 _ e.2.2⟩,
    fun i x y e => h.2 i x y ⟨e.1,(compile_inc_req_addrs _ (co i).2).2 _ e.2⟩⟩

/- HOL4: ∀c b a xs. code_locs (Op a b c::xs) = code_locs c ++ code_locs xs -/
theorem code_locs_Op_cons :
    ∀ c b a xs, code_locs (Op a b c :: xs) = code_locs c ++ code_locs xs := by
  intro c b a xs; cases xs <;> simp [code_locs]

/- HOL4: (?x xs. ys = x :: xs) = (~ NULL ys) -/
theorem EXISTS_CONS_NOT_NULL {α : Type} (ys : List α) :
    (∃ x xs, ys = x :: xs) ↔ (¬ HOL.NULL ys) := by
  cases ys <;> simp [HOL.NULL]

/- HOL4: can_extract exps ==> (?t n. exps = [Op t (IntOp (Const (& n))) []])
    \/ (?t n exp exps'. exps = Op t (IntOp (Const (& n))) [] :: exp :: exps') -/
theorem can_extract_to_case (exps : List exp) :
    can_extract exps → (∃ t n, exps = [Op t (IntOp (Const (Int.ofNat n))) []])
      ∨ (∃ t n exp exps', exps = Op t (IntOp (Const (Int.ofNat n))) [] :: exp :: exps') := by
  rintro ⟨t,n,_ | ⟨e,l⟩,rfl⟩ <;> simp <;> exact ⟨n,rfl⟩

/- HOL4: (!x. x IN s ==> x IN t) ==> s SUBSET t -/
theorem show_SUBSET {α : Type} (s t : set α) :
    (∀ x, x ∈ s → x ∈ t) → SUBSET s t := by
  exact id

/- HOL4: COUNT_LIST 1 = [0] /\ MAX 1 (SUC x) = SUC x /\
  LENGTH (if xs = [] then [v] else xs) = MAX 1 (LENGTH xs) -/
theorem trivia_1 {α : Type} (x : Nat) (xs : List α) (v : α) :
    COUNT_LIST 1 = [0] ∧ max 1 (Nat.succ x) = Nat.succ x ∧
      LENGTH (if xs = [] then [v] else xs) = max 1 (LENGTH xs) := by
  cases xs <;> simp [COUNT_LIST,LENGTH] <;> omega

/- HOL4: !orac1 orac2 xs1. (!n. set (req_compile_inc_addrs xs2 (SND (orac2 n)))
        ⊆ set (req_compile_inc_addrs xs1 (SND (orac1 n)))) /\
  oracle_monotonic (set ∘ MAP f ∘ req_compile_inc_addrs xs1 ∘ SND) R St orac1
    ==>
  oracle_monotonic (set ∘ MAP f ∘ req_compile_inc_addrs xs2 ∘ SND) R St orac2 -/
theorem subset_req_orac_to_oracle {α β γ δ ε ζ η : Type} (xs2 : List (Nat → Nat)) (f : Nat → η)
    (R : η → η → Prop) (St : set η) :
    ∀ (orac1 : Nat → γ × List exp × List (Nat × α × exp × β))
          (orac2 : Nat → ζ × List exp × List (Nat × δ × exp × ε)) xs1,
        (∀ n, SUBSET (LIST_TO_SET (req_compile_inc_addrs xs2 (Prod.snd (orac2 n))))
            (LIST_TO_SET (req_compile_inc_addrs xs1 (Prod.snd (orac1 n))))) ∧
      oracle_monotonic (LIST_TO_SET ∘ MAP f ∘ req_compile_inc_addrs xs1 ∘ Prod.snd) R St orac1 →
      oracle_monotonic (LIST_TO_SET ∘ MAP f ∘ req_compile_inc_addrs xs2 ∘ Prod.snd) R St orac2 := by
  rintro co1 co2 xs1 ⟨hs,h⟩
  have sub (n : Nat) (y : η) (hy : y ∈ MAP f (req_compile_inc_addrs xs2 (co2 n).2)) :
      y ∈ MAP f (req_compile_inc_addrs xs1 (co1 n).2) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨x,hs n _ hx,rfl⟩
  exact ⟨fun i j x y e => h.1 i j x y ⟨e.1,sub i _ e.2.1,sub j _ e.2.2⟩,
    fun i x y e => h.2 i x y ⟨e.1,sub i _ e.2⟩⟩

/- HOL4: set (code_locs (MAP (FST o SND o SND) (clos_annotate$compile xs))) SUBSET
    set (code_locs (MAP (FST o SND o SND) xs)) /\
  (ALL_DISTINCT (code_locs (MAP (FST o SND o SND) xs)) ==>
    ALL_DISTINCT (code_locs (MAP (FST o SND o SND) (clos_annotate$compile xs)))) -/
theorem annotate_compile_code_locs {α β : Type} (xs : List (α × Nat × exp × β)) :
    SUBSET (LIST_TO_SET (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (clos_annotate.compile xs))))
        (LIST_TO_SET (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs))) ∧
      (ALL_DISTINCT (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs)) →
        ALL_DISTINCT (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (clos_annotate.compile xs)))) := by
  induction xs with
  | nil => exact thinRefl _
  | cons p xs ih =>
    rcases p with ⟨a,n,e,b⟩
    simp only [clos_annotate.compile,MAP,List.map_cons,Function.comp_apply] at *
    rw [locCons,locCons e,annOne]
    exact thinAppend (clos_annotateProof.annotate_code_locs _ _) ih

/- HOL4: LENGTH (annotate i xs) = LENGTH xs -/
theorem LENGTH_annotate (i : Nat) (xs : List exp) :
    LENGTH (clos_annotate.annotate i xs) = LENGTH xs := by
  rw [clos_annotate.annotate,clos_annotate.shift_LENGTH_LEMMA,clos_annotate.LENGTH_FST_alt_free]

/- HOL4: annotate m ((Op t (IntOp (Const n)) [])::ls) = Op t (IntOp (Const n)) [] :: annotate m ls -/
theorem annotate_Op_Const (m : Nat) (t : tra) (n : Int) (ls : List exp) :
    clos_annotate.annotate m ((Op t (IntOp (Const n)) []) :: ls) = Op t (IntOp (Const n)) [] :: clos_annotate.annotate m ls := by
  cases ls <;> simp [clos_annotate.annotate,clos_annotate.alt_free,clos_annotate.alt_free_sing,
    clos_annotate.shift,clos_annotate.shift_sing,clos_annotate.shift_list,clos_annotate.alt_free_list]
  generalize (clos_annotate.alt_free _).1 = l
  cases l <;> simp [clos_annotate.shift,clos_annotate.shift_sing,clos_annotate.shift_list]

/- HOL4: can_extract (FST prog) ==>
  (ALL_DISTINCT (req_compile_inc_addrs [] prog) ==>
    ALL_DISTINCT (req_compile_inc_addrs []
        (clos_annotate$compile_inc prog)))
    /\
  can_extract (FST (clos_annotate$compile_inc prog)) /\
  set (req_compile_inc_addrs [] (clos_annotate$compile_inc prog)) ⊆
    set (req_compile_inc_addrs [] prog) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem extractHead (t : tra) (n : Nat) (xs : List exp) :
    extracted_addrs (Op t (IntOp (Const (Int.ofNat n))) [] :: xs) =
      (List.range (max 1 xs.length)).map (Nat.add n) := by
  have he : option_some (fun k => ∃ t', Op t (IntOp (Const (Int.ofNat n))) [] =
      Op t' (IntOp (Const (Int.ofNat k))) []) = some n := by
    unfold option_some
    split
    · rename_i h
      obtain ⟨u,e⟩ := Classical.epsilon_spec (α := Nat) h
      apply congrArg some
      simp at e ⊢
      exact Int.ofNat_inj.mp e.2.symm
    · rename_i h; exact False.elim (h ⟨n,t,rfl⟩)
  simp only [extracted_addrs,List.cons_ne_nil,if_false,extract_name,he,_root_.Aux.COUNT_LIST_eq]
  cases xs <;> simp [Nat.add]

theorem numberReq {α β : Type} (n : Nat) (p : List exp × List (Nat × α × exp × β))
    (h : p.2 = []) :
    let d := max p.1.length 1
    let l := code_locs (clos_number.renumber_code_locs_list (misc.make_even (n+d)) p.1).2
    req_compile_inc_addrs [Nat.succ] (clos_number.ignore_table clos_number.compile_inc n p).2 =
      (List.range d).map (Nat.add n) ++ l ++ l.map Nat.succ := by
  have hl := clos_numberProof.renumber_code_locs_list_length p.1 (misc.make_even (n+max p.1.length 1)) _ _ rfl
  unfold LENGTH at hl
  simp only [req_compile_inc_addrs,clos_number.ignore_table,clos_number.compile_inc,h,extractHead,
    hl,code_locs_Op_cons,code_locs,List.nil_append,List.map_nil,List.append_nil,
    List.map_cons,List.flatten_cons,List.flatten_nil,Nat.max_comm 1]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem annotate_compile_inc_req {α : Type} (prog : List exp × List (Nat × Nat × exp × α)) :
    can_extract (Prod.fst prog) →
      (ALL_DISTINCT (req_compile_inc_addrs [] prog) →
        ALL_DISTINCT (req_compile_inc_addrs []
            (clos_annotate.compile_inc prog))) ∧
      can_extract (Prod.fst (clos_annotate.compile_inc prog)) ∧
      SUBSET (LIST_TO_SET (req_compile_inc_addrs [] (clos_annotate.compile_inc prog)))
        (LIST_TO_SET (req_compile_inc_addrs [] prog)) := by
  intro h
  have ha : can_extract (clos_annotate.annotate 0 prog.1) ∧
      extracted_addrs (clos_annotate.annotate 0 prog.1) = extracted_addrs prog.1 := by
    obtain ⟨t,n,xs,hx⟩ := h
    rw [hx,annotate_Op_Const,extractHead,extractHead]
    exact ⟨⟨_,_,_,rfl⟩,by rw [show (clos_annotate.annotate 0 xs).length = xs.length from LENGTH_annotate ..]⟩
  have hf : (clos_annotate.compile prog.2).map Prod.fst = prog.2.map Prod.fst := by
    simp [clos_annotate.compile,Function.comp_def]
  simp only [req_compile_inc_addrs,acompile_inc_uncurry,List.map_nil,List.flatten_nil,
    List.append_nil,ha.2,hf]
  have ht := thinAppend (thinAppend (thinAppend (thinRefl (extracted_addrs prog.1))
    (clos_annotateProof.annotate_code_locs 0 prog.1)) (thinRefl (prog.2.map Prod.fst)))
    (annotate_compile_code_locs prog.2)
  exact ⟨ht.2,ha.1,ht.1⟩

/- HOL4: every_Fn_vs_SOME (MAP (FST o SND o SND) (clos_annotate$compile es)) -/
theorem annotate_compile_every_Fn_vs_SOME {α β : Type} (es : List (α × Nat × exp × β)) :
    every_Fn_vs_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (clos_annotate.compile es)) := by
  rw [every_Fn_vs_SOME_EVERY,_root_.Aux.EVERY_iff]
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨a,n,e,b⟩,_,rfl⟩ := List.mem_map.mp hp
  simp only [Function.comp_apply,annOne]
  exact clos_annotateProof.every_Fn_vs_SOME_annotate _ _

/- HOL4: can_extract (FST prog) ==>
  (ALL_DISTINCT (req_compile_inc_addrs [SUC] prog) ==>
    ALL_DISTINCT (req_compile_inc_addrs []
        (SND (cond_call_compile_inc dc cfg prog))))
    /\
  can_extract (FST (SND (cond_call_compile_inc dc cfg prog))) /\
  set (req_compile_inc_addrs [] (SND (cond_call_compile_inc dc cfg prog))) ⊆
    set (req_compile_inc_addrs [SUC] prog) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof


theorem knownLoc (c : clos_known.config) (g : spt clos_known.val_approx) (xs : List exp) :
    thin (code_locs (clos_letop.let_op (clos_ticks.remove_ticks
      ((clos_known.known c (clos_fvs.compile xs) [] g).1.map Prod.fst)))) (code_locs xs) := by
  rw [clos_letopProof.code_locs_let_op,clos_ticksProof.code_locs_remove_ticks]
  have h := bagThin (clos_knownProof.known_code_locs_bag c (clos_fvs.compile xs) [] g _ _ rfl)
  rw [clos_fvs.compile,clos_fvsProof.code_locs_remove_fvs] at h
  exact h
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem cond_call_compile_inc_req (prog : clos_prog) (dc : Prop) (cfg : num_set) :
    can_extract (Prod.fst prog) →
      (ALL_DISTINCT (req_compile_inc_addrs [Nat.succ] prog) →
        ALL_DISTINCT (req_compile_inc_addrs []
            (Prod.snd (clos_call.cond_call_compile_inc dc cfg prog)))) ∧
      can_extract (Prod.fst (Prod.snd (clos_call.cond_call_compile_inc dc cfg prog))) ∧
      SUBSET (LIST_TO_SET (req_compile_inc_addrs [] (Prod.snd (clos_call.cond_call_compile_inc dc cfg prog))))
        (LIST_TO_SET (req_compile_inc_addrs [Nat.succ] prog)) := by
  intro h
  unfold clos_call.cond_call_compile_inc
  split
  · have hd : can_extract (clos_call.calls prog.1 (cfg,[])).1 ∧
        extracted_addrs (clos_call.calls prog.1 (cfg,[])).1 = extracted_addrs prog.1 := by
      obtain ⟨t,n,xs,hx⟩ := h
      rw [hx]
      have he : (clos_call.calls (Op t (IntOp (Const (Int.ofNat n))) [] :: xs) (cfg,[])).1 =
          Op t (IntOp (Const (Int.ofNat n))) [] :: (clos_call.calls xs (cfg,[])).1 := by
        cases xs <;> simp [clos_call.calls,clos_call.calls_sing,clos_call.calls_sing_list]
      rw [he,extractHead,extractHead]
      exact ⟨⟨_,_,_,rfl⟩,by rw [show (clos_call.calls xs (cfg,[])).1.length = xs.length from clos_call.calls_length xs (cfg,[]) _ _ rfl]⟩
    rw [ccompile_inc_uncurry]
    simp only [req_compile_inc_addrs,hd.2,List.map_nil,List.map_cons,List.flatten_nil,
      List.flatten_cons,List.append_nil]
    have p := callsThin prog.1 _ cfg _ _ rfl
    have pp := thinAppend (thinRefl (extracted_addrs prog.1)) p.1
    rw [← List.append_assoc] at pp
    have hh := thinAppend (thinAppend pp (thinNil (prog.2.map Prod.fst)))
      (thinNil (code_locs (prog.2.map (fun z => z.2.2.1))))
    rw [List.append_nil,List.append_nil] at hh
    have ht := swapEnd (thinAppend hh p.2)
    have h1 := add_metadata_projections empty_metadata (clos_call.calls prog.1 (cfg,[])).2.2
    simp only [MAP,Function.comp_def] at h1 ht
    rw [h1.1,h1.2]
    exact ⟨ht.2,hd.1,ht.1⟩
  · have ht := thinAppend (thinRefl (req_compile_inc_addrs [] prog)) (thinNil ((code_locs prog.1).map Nat.succ))
    simp [req_compile_inc_addrs] at ht ⊢
    exact ⟨ht.2,h,ht.1⟩

/- HOL4: known a ((Op tv (IntOp (Const (&n))) [])::b) c d =
  ((CONS (Op tv (IntOp (Const (&n))) [], Int (&n))) ## I) (known a b c d) -/
theorem known_Op_Const (a : clos_known.config) (b : List exp) (c : List clos_known.val_approx)
    (d : spt clos_known.val_approx) (tv : tra) (n : Nat) :
    clos_known.known a ((Op tv (IntOp (Const (Int.ofNat n))) []) :: b) c d =
      (Prod.map (List.cons (Op tv (IntOp (Const (Int.ofNat n))) [], clos_known.val_approx.Int (Int.ofNat n))) HOL.I) (clos_known.known a b c d) := by
  conv => lhs; rw [clos_known.known]
  conv => rhs; arg 3; rw [clos_known.known]
  rw [clos_known.Aux.many,clos_known.Aux.one]
  simp [clos_known.Aux.many,clos_known.known_op,clos_known.isGlobal,clos_op.SmartOp,clos_op.SmartOp',HOL.I]
  rfl

/- HOL4: x <= y /\ FINITE_BAG x /\ FINITE_BAG y ==>
    BAG_IMAGE f x <= BAG_IMAGE f y -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
variable {α : Type}
theorem filteredFinite (p : α → Prop) (x : bag α) (h : FINITE_BAG x) :
    FINITE_BAG (BAG_FILTER p x) := by
  intro P hp
  apply h (fun a => P (BAG_FILTER p a))
  constructor
  · have he : BAG_FILTER p EMPTY_BAG = EMPTY_BAG := by funext i; simp [BAG_FILTER,EMPTY_BAG]
    rw [he]; exact hp.1
  · intro a ha e
    by_cases pe : p e
    · have he : BAG_FILTER p (BAG_INSERT e a) = BAG_INSERT e (BAG_FILTER p a) := by
        funext i; by_cases hi : i = e <;> simp [BAG_FILTER,BAG_INSERT,hi,pe]
      rw [he]; exact hp.2 _ ha e
    · have he : BAG_FILTER p (BAG_INSERT e a) = BAG_FILTER p a := by
        funext i; by_cases hi : i = e <;> simp [BAG_FILTER,BAG_INSERT,hi,pe]
      rw [he]; exact ha

theorem cardSpec (x : bag α) (h : FINITE_BAG x) : BAG_CARD_RELn x (BAG_CARD x) := by
  rw [BAG_CARD,if_pos h]
  apply Classical.epsilon_spec
  apply h (fun a => ∃ n, BAG_CARD_RELn a n)
  refine ⟨⟨0,fun _ hp => hp.1⟩,?_⟩
  rintro a ⟨n,hn⟩ e
  exact ⟨n+1,fun P hp => hp.2 _ _ (hn P hp) e⟩

theorem cardRemove (x : bag α) (n : Nat) (hx : BAG_CARD_RELn x n) (e : α) :
    0 < x e → ∃ a k, x = BAG_INSERT e a ∧ n = k+1 ∧ BAG_CARD_RELn a k := by
  have h : BAG_CARD_RELn x n ∧ (0 < x e → ∃ a k, x = BAG_INSERT e a ∧ n = k+1 ∧ BAG_CARD_RELn a k) := by
    apply hx (fun b j => BAG_CARD_RELn b j ∧ (0 < b e → ∃ a k, b = BAG_INSERT e a ∧ j = k+1 ∧ BAG_CARD_RELn a k))
    refine ⟨⟨fun _ hp => hp.1,by simp [EMPTY_BAG]⟩,?_⟩
    rintro b j ⟨hb,ih⟩ z
    refine ⟨fun P hp => hp.2 _ _ (hb P hp) z,?_⟩
    intro hz
    by_cases he : e = z
    · subst z; exact ⟨_,_,rfl,rfl,hb⟩
    obtain ⟨a,k,rfl,rfl,hk⟩ := ih (by simpa [BAG_INSERT,he] using hz)
    refine ⟨BAG_INSERT z a,k+1,?_,rfl,fun P hp => hp.2 _ _ (hk P hp) z⟩
    funext i
    simp only [BAG_INSERT]
    grind
  exact h.2

theorem cardMono (x y : bag α) (hx : FINITE_BAG x) (hy : FINITE_BAG y) (hs : ∀ e, x e ≤ y e) :
    BAG_CARD x ≤ BAG_CARD y := by
  suffices ∀ b k, BAG_CARD_RELn b k → (∀ e, x e ≤ b e) → BAG_CARD x ≤ k from
    this _ _ (cardSpec _ hy) hs
  apply cardSpec x hx (fun a n => ∀ b k, BAG_CARD_RELn b k → (∀ e, a e ≤ b e) → n ≤ k)
  refine ⟨by simp,?_⟩
  intro a n ih e b k hb he
  obtain ⟨c,j,rfl,rfl,hj⟩ := cardRemove _ _ hb e (Nat.lt_of_lt_of_le (by simp [BAG_INSERT]) (he e))
  refine Nat.succ_le_succ (ih _ _ hj ?_)
  intro i
  by_cases hi : i = e <;> simpa [BAG_INSERT,hi] using he i
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem BAG_IMAGE_SUB_BAG {α β : Type} (x y : bag α) (f : α → β) :
    SUB_BAG x y ∧ FINITE_BAG x ∧ FINITE_BAG y → SUB_BAG (BAG_IMAGE f x) (BAG_IMAGE f y) := by
  rintro ⟨hs,hx,hy⟩ e n hn
  let p := fun a => f a = e
  have h1 := filteredFinite p x hx
  have h2 := filteredFinite p y hy
  have hm := cardMono _ _ h1 h2 (by
    intro i
    have hi : x i ≤ y i := hs i _ (Nat.le_refl _)
    unfold BAG_FILTER
    split <;> omega)
  unfold p at h1 h2
  simp only [BAG_INN,BAG_IMAGE,if_pos h1,if_pos h2] at hn ⊢
  exact Nat.le_trans hn hm

/- HOL4: a <= b /\ c <= d ==> a ⊎ c <= b ⊎ d -/
theorem BAG_UNION_MONO {α : Type} (a b c d : bag α) :
    SUB_BAG a b ∧ SUB_BAG c d → SUB_BAG (BAG_UNION a c) (BAG_UNION b d) := by
  rintro ⟨h,g⟩ x n hn
  exact Nat.le_trans hn (Nat.add_le_add (h x _ (Nat.le_refl _)) (g x _ (Nat.le_refl _)))

/- HOL4: remove_ticks ((Op t (IntOp (Const (&n))) [])::ls) =
  (Op t (IntOp (Const (&n))) [])::(remove_ticks ls) -/
theorem remove_ticks_Op_Const (t : tra) (n : Nat) (ls : List exp) :
    clos_ticks.remove_ticks ((Op t (IntOp (Const (Int.ofNat n))) []) :: ls) =
      (Op t (IntOp (Const (Int.ofNat n))) []) :: (clos_ticks.remove_ticks ls) := by
  cases ls <;> simp [clos_ticks.remove_ticks,clos_ticks.remove_ticks_sing,clos_ticks.remove_ticks_list]

/- HOL4: let_op ((Op t (IntOp (Const (&n))) [])::ls) = (Op t (IntOp (Const (&n))) [])::(let_op ls) -/
theorem let_op_Op_Const (t : tra) (n : Nat) (ls : List exp) :
    clos_letop.let_op ((Op t (IntOp (Const (Int.ofNat n))) []) :: ls) = (Op t (IntOp (Const (Int.ofNat n))) []) :: (clos_letop.let_op ls) := by
  cases ls <;> simp [clos_letop.let_op,clos_letop.let_op_sing,clos_letop.let_op_list]

/- HOL4: can_extract (FST (SND (orac n))) ==>
  (ALL_DISTINCT (req_compile_inc_addrs [SUC] (SND (orac n))) ==>
    ALL_DISTINCT (req_compile_inc_addrs [SUC]
        (SND (clos_knownProof$known_co kc orac n)))) /\
  can_extract (FST (SND (clos_knownProof$known_co kc orac n))) /\
  set (req_compile_inc_addrs [SUC] (SND (clos_knownProof$known_co kc orac n))) ⊆
    set (req_compile_inc_addrs [SUC] (SND (orac n))) -/
theorem known_co_req {κ : Type} (orac : closSem.clos_co (spt clos_known.val_approx × κ))
    (kc : Option clos_known.config) (n : Nat) :
    can_extract (Prod.fst (Prod.snd (orac n))) →
      (ALL_DISTINCT (req_compile_inc_addrs [Nat.succ] (Prod.snd (orac n))) →
        ALL_DISTINCT (req_compile_inc_addrs [Nat.succ]
            (Prod.snd (clos_knownProof.known_co kc orac n)))) ∧
      can_extract (Prod.fst (Prod.snd (clos_knownProof.known_co kc orac n))) ∧
      SUBSET (LIST_TO_SET (req_compile_inc_addrs [Nat.succ] (Prod.snd (clos_knownProof.known_co kc orac n))))
        (LIST_TO_SET (req_compile_inc_addrs [Nat.succ] (Prod.snd (orac n)))) := by
  intro h
  cases kc with
  | none => exact ⟨id,h,fun _ e => e⟩
  | some c =>
    let g := (orac n).1.1
    let f := fun xs => clos_letop.let_op (clos_ticks.remove_ticks
      ((clos_known.known (clos_known.reset_inline_factor c) (clos_fvs.compile xs) [] g).1.map Prod.fst))
    have len (xs : List exp) : (f xs).length = xs.length := by
      unfold f
      rw [clos_letop.LENGTH_let_op,clos_ticks.LENGTH_remove_ticks,List.length_map]
      have he := clos_knownProof.known_IMP_LENGTH (clos_known.reset_inline_factor c) (clos_fvs.compile xs) [] g _ _ rfl
      simpa [LENGTH,clos_fvs.compile,clos_fvs.LENGTH_remove_fvs] using he
    have he : can_extract (f (orac n).2.1) ∧ extracted_addrs (f (orac n).2.1) = extracted_addrs (orac n).2.1 := by
      obtain ⟨t,k,xs,hx⟩ := h
      have eq : f (Op t (IntOp (Const (Int.ofNat k))) [] :: xs) =
          Op t (IntOp (Const (Int.ofNat k))) [] :: f xs := by
        have hf : clos_fvs.compile (Op t (IntOp (Const (Int.ofNat k))) [] :: xs) =
            Op t (IntOp (Const (Int.ofNat k))) [] :: clos_fvs.compile xs := by
          cases xs <;> simp [clos_fvs.compile,clos_fvs.remove_fvs,clos_fvs.remove_fvs_sing,clos_fvs.remove_fvs_list]
        unfold f
        rw [hf,known_Op_Const]
        simp only [Prod.map,List.map_cons,remove_ticks_Op_Const,let_op_Op_Const]
      rw [hx,eq,extractHead,extractHead,len]
      exact ⟨⟨_,_,_,rfl⟩,rfl⟩
    have hl := knownLoc (clos_known.reset_inline_factor c) g (orac n).2.1
    have ht := thinAppend (thinAppend (thinAppend (thinAppend
        (thinRefl (extracted_addrs (orac n).2.1)) hl) (thinNil ((orac n).2.2.map Prod.fst)))
        (thinNil (code_locs ((orac n).2.2.map (fun z => z.2.2.1))))) (thinMap hl)
    have eq : (clos_knownProof.known_co (some c) orac n).2 = (f (orac n).2.1,[]) := rfl
    rw [eq]
    simp only [req_compile_inc_addrs,he.2,List.map_nil,code_locs,List.map_cons,List.flatten_cons,
      List.flatten_nil,List.append_nil] at ht ⊢
    exact ⟨ht.2,he.1,ht.1⟩

/- HOL4: let nprog = SND (ignore_table clos_number$compile_inc n prog) in
  SND prog = [] ==>
  ALL_DISTINCT (req_compile_inc_addrs [SUC] nprog) /\
  SND nprog = [] /\ can_extract (FST nprog) -/
theorem number_compile_inc_req {α β : Type} (n : Nat) (prog : List exp × List (Nat × α × exp × β)) :
    let nprog := Prod.snd (clos_number.ignore_table clos_number.compile_inc n prog);
      Prod.snd prog = [] →
      ALL_DISTINCT (req_compile_inc_addrs [Nat.succ] nprog) ∧
      Prod.snd nprog = [] ∧ can_extract (Prod.fst nprog) := by
  intro p h
  refine ⟨?_,h,⟨.None,n,_,rfl⟩⟩
  rw [numberReq n prog h]
  let d := max prog.1.length 1
  let k := misc.make_even (n+d)
  have hd : n + d ≤ k := by unfold k misc.make_even; split <;> omega
  have hk : EVEN k := by
    unfold k misc.make_even
    rw [_root_.Aux.EVEN_iff]
    split <;> simp_all [_root_.Aux.EVEN_iff] <;> omega
  let l := code_locs (clos_number.renumber_code_locs_list k prog.1).2
  have e : EVERY EVEN l := (clos_numberProof.renumber_code_locs_EVEN.1 k prog.1 hk).2
  have a := clos_numberProof.renumber_code_locs_list_distinct k prog.1
  have b : l.Nodup := (_root_.Aux.ALL_DISTINCT_iff ..).mp a.1
  have bounds (x : Nat) (hx : x ∈ l) : k ≤ x ∧ x%2 = 0 :=
    ⟨(_root_.Aux.EVERY_iff ..).mp a.2.1 _ hx,(_root_.Aux.EVEN_iff ..).mp ((_root_.Aux.EVERY_iff ..).mp e _ hx)⟩
  change ALL_DISTINCT ((List.range d).map (Nat.add n) ++ l ++ l.map Nat.succ)
  rw [_root_.Aux.ALL_DISTINCT_iff,List.nodup_append,List.nodup_append]
  refine ⟨⟨_root_.Aux.nodup_map_inj _ (fun _ _ e => Nat.add_left_cancel e) List.nodup_range,b,?_⟩,
    _root_.Aux.nodup_map_inj _ (fun _ _ e => Nat.succ.inj e) b,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    have := bounds y hy
    change n+i ≠ y; omega
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have := bounds z hz
    rcases List.mem_append.mp hx with hi|hi
    · obtain ⟨i,hr,rfl⟩ := List.mem_map.mp hi
      have := List.mem_range.mp hr
      change n+i ≠ z.succ; omega
    · have := bounds x hi; omega

/- HOL4: MEM x (req_compile_inc_addrs [SUC]
    (SND (ignore_table clos_number$compile_inc n prog))) /\
  SND prog = [] ==>
  n <= x /\ x < FST (clos_number$compile_inc n (FST prog)) -/
theorem MEM_number_req {α β : Type} (x n : Nat) (prog : List exp × List (Nat × α × exp × β)) :
    MEM x (req_compile_inc_addrs [Nat.succ]
        (Prod.snd (clos_number.ignore_table clos_number.compile_inc n prog))) ∧
      Prod.snd prog = [] →
      n ≤ x ∧ x < Prod.fst (clos_number.compile_inc n (Prod.fst prog)) := by
  rintro ⟨h,hp⟩
  rw [numberReq n prog hp] at h
  let d := max prog.1.length 1
  let k := misc.make_even (n+d)
  have hd : n + d ≤ k := by unfold k misc.make_even; split <;> omega
  have hk : EVEN k := by
    unfold k misc.make_even
    rw [_root_.Aux.EVEN_iff]
    split <;> simp_all [_root_.Aux.EVEN_iff] <;> omega
  let q := clos_number.renumber_code_locs_list k prog.1
  have he := clos_numberProof.renumber_code_locs_EVEN.1 k prog.1 hk
  have ha := clos_numberProof.renumber_code_locs_list_distinct k prog.1
  have hq : k ≤ q.1 := clos_numberProof.renumber_code_locs_inc.1 _ _
  have hq' : q.1 % 2 = 0 := (_root_.Aux.EVEN_iff _).mp he.1
  have bounds (y : Nat) (hy : y ∈ code_locs q.2) : k ≤ y ∧ y+1 < q.1 := by
    have a : y < q.1 := (_root_.Aux.EVERY_iff ..).mp ha.2.2 _ hy
    have b := (_root_.Aux.EVEN_iff y).mp ((_root_.Aux.EVERY_iff ..).mp he.2 _ hy)
    exact ⟨(_root_.Aux.EVERY_iff ..).mp ha.2.1 _ hy,by omega⟩
  change n ≤ x ∧ x < q.1
  rcases List.mem_append.mp h with hx|hx
  · rcases List.mem_append.mp hx with hy|hy
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      have : i < d := List.mem_range.mp hi
      change n ≤ n+i ∧ n+i < q.1
      omega
    · have := bounds x hy; omega
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := bounds y hy; omega

/- HOL4: is_state_oracle (ignore_table clos_number$compile_inc) co /\
    (!x. x ∈ St ==> FST (FST (co 0)) + offs > x) /\
    (!n. SND (SND (co n)) = []) ==>
    oracle_monotonic (set ∘ MAP ($+ offs) ∘ req_compile_inc_addrs [SUC] ∘ SND)
        $< St (state_co (ignore_table clos_number$compile_inc) co) -/
theorem renumber_code_locs_monotonic_req {α β κ : Type}
    (co : Nat → (Nat × κ) × List exp × List (Nat × α × exp × β)) (St : set Nat) (offs : Nat) :
    is_state_oracle (clos_number.ignore_table clos_number.compile_inc) co ∧
      (∀ x, x ∈ St → Prod.fst (Prod.fst (co 0)) + offs > x) ∧
      (∀ n, Prod.snd (Prod.snd (co n)) = []) →
      oracle_monotonic (LIST_TO_SET ∘ MAP (Nat.add offs) ∘ req_compile_inc_addrs [Nat.succ] ∘ Prod.snd)
          (· < ·) St (state_co (clos_number.ignore_table clos_number.compile_inc) co) := by
  rintro ⟨h,h0,hn⟩
  have lim (i x : Nat) (hx : x ∈ MAP (Nat.add offs) (req_compile_inc_addrs [Nat.succ]
      (state_co (clos_number.ignore_table clos_number.compile_inc) co i).2)) :
      offs + (co i).1.1 ≤ x ∧ x < offs + (co (i+1)).1.1 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have e := MEM_number_req y (co i).1.1 (co i).2 ⟨hy,hn i⟩
    rw [number_oracle_FST_inc co i h] at e
    exact ⟨Nat.add_le_add_left e.1 _,Nat.add_lt_add_left e.2 _⟩
  constructor
  · rintro i j x y ⟨l,hx,hy⟩
    have := number_oracle_FST_mono co h j (i+1) l
    have := (lim i x hx).2
    have := (lim j y hy).1
    omega
  · rintro i x y ⟨hx,hy⟩
    have := h0 x hx
    have := (lim i y hy).1
    have := number_oracle_FST_mono co h i 0 (by omega)
    omega

/- HOL4: !n orac. domain (nth_code orac n) = BIGUNION
    (set (MAP (set o MAP FST o SND o orac) (COUNT_LIST n))) -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem domUnion {α : Type} (s t : spt α) (k : Nat) :
    sptree.domain (sptree.union s t) k ↔ sptree.domain s k ∨ sptree.domain t k := by
  rw [_root_.Aux.domain_iff,_root_.Aux.domain_iff,_root_.Aux.domain_iff,_root_.Aux.lookup_union]
  cases sptree.lookup k s <;> simp

theorem domFrom {α : Type} (xs : List (Nat × α)) (k : Nat) :
    sptree.domain (sptree.fromAList xs) k ↔ k ∈ xs.map Prod.fst := by
  rw [_root_.Aux.domain_iff,_root_.Aux.lookup_fromAList]
  have e := _root_.Aux.ALOOKUP_none_iff xs k
  cases h : ALOOKUP xs k <;> simp_all

theorem domNth {α β : Type} (n : Nat) (orac : Nat → α × List (Nat × β)) (k : Nat) :
    sptree.domain (nth_code orac n) k ↔ ∃ i, i < n ∧ k ∈ (orac i).2.map Prod.fst := by
  induction n generalizing orac with
  | zero => simp [nth_code,sptree.domain,EMPTY]
  | succ n ih =>
    rw [nth_code,domUnion,domFrom,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨i+1,by omega,h⟩
    · rintro ⟨_|i,hi,h⟩
      · exact .inl h
      · exact .inr ⟨i,by omega,h⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem domain_nth_code {α β : Type} :
    ∀ n (orac : Nat → α × List (Nat × β)), sptree.domain (nth_code orac n) = BIGUNION
      (LIST_TO_SET (MAP (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ orac) (COUNT_LIST n))) := by
  intro n co
  apply _root_.Aux.set_ext
  intro k
  rw [domNth]
  simp only [BIGUNION,LIST_TO_SET,MAP,_root_.Aux.COUNT_LIST_eq,List.mem_map,List.mem_range,Function.comp_apply]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨_,⟨i,hi,rfl⟩,List.mem_map.mpr he⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,hk⟩
    exact ⟨i,hi,List.mem_map.mp hk⟩

/- HOL4: oracle_monotonic (set o MAP FST o SND) (<) (domain init) orac /\
    v = SND (orac n) ==>
  DISJOINT (domain (union init (nth_code orac n))) (set (MAP FST v)) -/
theorem DISJOINT_nth_code_monotonic {α β : Type} (orac : Nat → α × List (Nat × β)) (init : spt β)
    (v : List (Nat × β)) (n : Nat) :
    oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd) (· < ·) (sptree.domain init) orac ∧
        v = Prod.snd (orac n) →
      DISJOINT (sptree.domain (sptree.union init (nth_code orac n))) (LIST_TO_SET (MAP Prod.fst v)) := by
  rintro ⟨h,rfl⟩
  apply (_root_.Aux.DISJOINT_iff ..).mpr
  rintro x ⟨hx,hy⟩
  rcases (domUnion ..).mp hx with h1|h1
  · exact Nat.lt_irrefl x (h.2 n x x ⟨h1,hy⟩)
  · obtain ⟨i,hi,he⟩ := (domNth ..).mp h1
    exact Nat.lt_irrefl x (h.1 i n x x ⟨hi,he,hy⟩)

/- HOL4: UNCURRY f = (\x. f (FST x) (SND x)) -/
theorem UNCURRY_EQ {α β γ : Type} (f : α → β → γ) :
    UNCURRY f = (fun x => f (Prod.fst x) (Prod.snd x)) := by
  rfl

/- HOL4: LENGTH (FST (cond_mti_compile_inc do_it ma prog)) = LENGTH (FST prog) -/
theorem LENGTH_FST_cond_mti_compile_inc {α : Type} (do_it : Prop) (ma : Nat)
    (prog : List exp × List α) :
    LENGTH (Prod.fst (clos_mti.cond_mti_compile_inc do_it ma prog)) = LENGTH (Prod.fst prog) := by
  by_cases h : do_it <;> simpa [clos_mti.cond_mti_compile_inc,clos_mti.compile_inc,
    clos_mti.compile,h] using clos_mtiProof.compile_length ma do_it prog.1

/- HOL4: every_Fn_vs_NONE (FST (cond_mti_compile_inc do_it ma prog)) =
    every_Fn_vs_NONE (FST prog) -/
theorem every_Fn_vs_NONE_cond_mti_compile_inc {α : Type} (do_it : Prop) (ma : Nat)
    (prog : List exp × List α) :
    every_Fn_vs_NONE (Prod.fst (clos_mti.cond_mti_compile_inc do_it ma prog)) ↔
      every_Fn_vs_NONE (Prod.fst prog) := by
  by_cases h : do_it <;> simp [clos_mti.cond_mti_compile_inc,clos_mti.compile_inc,
    h,clos_mtiProof.every_Fn_vs_NONE_intro_multi]

/- HOL4: MAP FST (compile_prog max_app ls) =
   MAP (((+)(num_stubs max_app)))
     (MAP FST ls ++ REVERSE (code_locs (MAP (FST o SND o SND) ls))) -/
theorem MAP_FST_compile_prog (max_app : Nat) (ls : List (Nat × Nat × exp × metadata)) :
    MAP Prod.fst (compile_prog max_app ls) =
      MAP ((Nat.add (num_stubs max_app)))
        (MAP Prod.fst ls ++ REVERSE (code_locs (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) ls))) := by
  rw [compile_prog_code_locs]; simp [MAP]

/- HOL4: A ⊆ count (n - m) ==> IMAGE ($+ m) A ⊆ count n -/
theorem IMAGE_ADD_SUBSET_count (A : set Nat) (n m : Nat) :
    SUBSET A (count (n - m)) → SUBSET (IMAGE (Nat.add m) A) (count n) := by
  rintro h _ ⟨x,rfl,hx⟩
  have he : x < n-m := h x hx
  change m+x < n
  omega

/- HOL4: compile_common c es = (c', p) ==>
  set (MAP FST (compile_prog c.max_app p)) ⊆
    count (c'.next_loc + num_stubs c.max_app) -/
theorem compile_common_MAP_FST_compile_prog (c c' : config) (es : List exp)
    (p : List (Nat × Nat × exp × metadata)) :
    compile_common c es = (c', p) →
      SUBSET (LIST_TO_SET (MAP Prod.fst (compile_prog c.max_app p)))
        (count (c'.next_loc + num_stubs c.max_app)) := by
  intro h
  rw [MAP_FST_compile_prog]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have h' := (commonRange _ _ _ _ h).2 i (by simpa [REVERSE] using hi)
  change num_stubs c.max_app + i < c'.next_loc + num_stubs c.max_app
  omega

/- HOL4: ∀cc es co c c'. syntax_oracle_ok c c' es co /\
    compile_common c es = (c', prog') ==>
  let co' = pure_co clos_annotate$compile_inc ∘
        state_co (cond_call_compile_inc c.do_call)
          (clos_knownProof$known_co c.known_conf
             (state_co (ignore_table clos_number$compile_inc)
                (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co))) in
  compile_oracle_inv c.max_app (alist_to_fmap prog')
    (pure_cc (compile_inc c.max_app) cc) co'
    (fromAList
       (add_metadata (Metadata «bvl_stub» [Stub]) (toAList (init_code c.max_app)) ++
        [(num_stubs c.max_app − 2,2,force_thunk_code,Metadata «bvl_force» [Stub]);
         (num_stubs c.max_app - 1,0,
          init_globals c.max_app (c''.start + num_stubs c.max_app),Metadata «bvl_init» [Stub])]  ++
        compile_prog c.max_app prog')) cc
    (pure_co (compile_inc c.max_app) ∘ co') -/
theorem syntax_oracle_ok_to_oracle_inv {α β κ : Type} (prog' : List (Nat × Nat × exp × metadata))
    (c'' : config) :
    ∀ (cc : α → bvlSem.Prog → β) es (co : closSem.clos_co (Conf κ)) c c', syntax_oracle_ok c c' es co ∧
        compile_common c es = (c', prog') →
      let co' : closSem.clos_co κ := pure_co clos_annotate.compile_inc ∘
            state_co (clos_call.cond_call_compile_inc c.do_call)
              (clos_knownProof.known_co c.known_conf
                 (state_co (clos_number.ignore_table clos_number.compile_inc)
                    (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co)))
      compile_oracle_inv c.max_app (alist_to_fmap prog')
        (pure_cc (compile_inc c.max_app) cc) co'
        (sptree.fromAList
           (add_metadata (Metadata (mlstring.mlit "bvl_stub") [.Stub]) (sptree.toAList (clos_to_bvl.init_code c.max_app)) ++
            [(num_stubs c.max_app - 2, 2, force_thunk_code, Metadata (mlstring.mlit "bvl_force") [.Stub]),
             (num_stubs c.max_app - 1, 0,
              init_globals c.max_app (c''.start + num_stubs c.max_app), Metadata (mlstring.mlit "bvl_init") [.Stub])]  ++
            compile_prog c.max_app prog')) cc
        (pure_co (compile_inc c.max_app) ∘ co') := by
  rintro cc es co c d ⟨hs,hc⟩ final
  let first := pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co
  let second := state_co (clos_number.ignore_table clos_number.compile_inc) first
  let third := clos_knownProof.known_co c.known_conf second
  let fourth := state_co (clos_call.cond_call_compile_inc c.do_call) third
  let out := pure_co (compile_inc c.max_app) ∘ final
  have hn (i : Nat) : (first i).2.2 = [] := by
    simp [first,SND_pure_co,SND_cond_mti_compile_inc,hs.2.1]
  have h0 := hs.2.2.2.2.2.2.2.2.2
  obtain ⟨v,hv⟩ := hs.2.2.2.1
  have hm := renumber_code_locs_monotonic_req first (count ((co 0).1.1 + num_stubs c.max_app))
    (num_stubs c.max_app) ⟨h0,fun x hx => hx,hn⟩
  have mono : oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd) (· < ·)
      (count ((co 0).1.1 + num_stubs c.max_app)) out := by
    apply compile_inc_monotonic
    refine subset_req_orac_to_oracle _ _ _ _ second _ [Nat.succ] ⟨?_,hm⟩
    intro i
    have a := number_compile_inc_req (first i).1.1 (first i).2 (hn i)
    have b := known_co_req second c.known_conf i a.2.2
    have g := cond_call_compile_inc_req (third i).2 c.do_call (third i).1.1 b.2.1
    have e := annotate_compile_inc_req _ g.2.1
    exact fun x hx => b.2.2 x (g.2.2 x (e.2.2 x hx))
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · rintro i cfg ps e
    rw [← (Prod.mk.inj e).2]
    have a := number_compile_inc_req (first i).1.1 (first i).2 (hn i)
    have b := known_co_req second c.known_conf i a.2.2
    have g := cond_call_compile_inc_req (third i).2 c.do_call (third i).1.1 b.2.1
    have l := annotate_compile_inc_req _ g.2.1
    exact (compile_inc_req_addrs _ _).1 (l.1 (g.1 (b.1 a.1)))
  · intro i
    apply DISJOINT_nth_code_monotonic out _ _ i
    refine ⟨oracle_monotonic_init_subset _ _ _ _ _ ⟨mono,?_⟩,rfl⟩
    intro x hx
    have mem := (domFrom _ _).mp hx
    rw [List.map_append,List.map_append] at mem
    change x < (co 0).1.1 + num_stubs c.max_app
    rw [hv]
    rcases List.mem_append.mp mem with h|h
    · rcases List.mem_append.mp h with h|h
      · have h1 := (add_metadata_projections (Metadata (mlstring.mlit "bvl_stub") [.Stub])
          (sptree.toAList (clos_to_bvl.init_code c.max_app))).1
        unfold MAP at h1
        rw [h1] at h
        have := domain_init_code_lt_num_stubs c.max_app x ((misc.toAList_domain _ _).mp h)
        omega
      · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
        unfold num_stubs at *; omega
    · exact compile_common_MAP_FST_compile_prog _ _ _ _ hc x h
  · rintro i cfg e ps he
    let xs := clos_mti.compile c.do_mti c.max_app es
    let u := c.next_loc + max 1 xs.length
    let k := if u%2 = 0 then u else u+1
    let r := (clos_number.renumber_code_locs_list k xs).2
    let w := clos_known.compile c.known_conf r
    have hk : d.known_conf = w.1 := congrArg (fun p => p.1.known_conf) hc.symm
    have hsome (j : Nat) : every_Fn_SOME (second j).2.1 ∧ (second j).2.2 = [] :=
      ⟨every_Fn_SOME_ncompile_inc _ _,hn j⟩
    have ok := known_co_facts c.known_conf d.known_conf second r w.2 (by rw [hk]) (by
      intro hc'
      have ho := hs.2.2.2.2.2.1 hc'
      refine ⟨ho.2.2.2.1,?_,?_,clos_numberProof.renumber_code_locs_every_Fn_SOME.1 _ _,?_⟩
      · change (co 0).1.2.1 = _
        rw [hv]
        have hs' : IS_SOME d.known_conf := by
          rw [hk]
          unfold w
          cases g : c.known_conf <;> simp [g,IS_SOME,clos_known.compile] at hc' ⊢
        cases g : d.known_conf <;> simp [g,clos_known.option_val_approx_spt,THE,IS_SOME] at hs' ⊢
      · exact (clos_numberProof.renumber_code_locs_every_Fn_vs_NONE.1 k xs).mpr
          ((compile_every_Fn_vs_NONE _ _ _).mpr ho.2.1)
      · intro j
        exact ⟨(every_Fn_vs_NONE_ncompile_inc (first j).1.1 (first j).2.1).mpr
          ((every_Fn_vs_NONE_cond_mti_compile_inc _ _ (co j).2).mpr (hs.2.2.2.2.2.2.2.2.1 j).2),
          (hsome j).1⟩)
    have call := every_Fn_SOME_cond_call_compile_inc c.do_call (third i).1.1 (third i).2
    have h := ok.2.2.2 i hsome
    have eq : (clos_annotate.annotate 0 (fourth i).2.1,clos_annotate.compile (fourth i).2.2) = (e,ps) :=
      (Prod.mk.inj he).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have hp := clos_annotateProof.every_Fn_SOME_ann _ (call.2 h)
    have hq := annotate_compile_every_Fn_vs_SOME (fourth i).2.2
    refine ⟨clos_annotateProof.every_Fn_SOME_annotate _ _ (call.1 h.1),
      clos_annotateProof.every_Fn_vs_SOME_annotate _ _,?_,?_⟩
    · rw [every_Fn_SOME_EVERY,_root_.Aux.EVERY_iff] at hp
      exact (_root_.Aux.EVERY_iff ..).mpr fun p h => hp _ (List.mem_map_of_mem h)
    · rw [every_Fn_vs_SOME_EVERY,_root_.Aux.EVERY_iff] at hq
      exact (_root_.Aux.EVERY_iff ..).mpr fun p h => hq _ (List.mem_map_of_mem h)

/- HOL4: every_Fn_SOME (MAP (FST o SND o SND) es) ⇒
   every_Fn_SOME (MAP (FST o SND o SND) (clos_annotate$compile es)) -/
theorem compile_every_Fn_SOME {α β : Type} (es : List (α × Nat × exp × β)) :
    every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) es) →
      every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (clos_annotate.compile es)) := by
  exact clos_annotateProof.every_Fn_SOME_ann _

/- HOL4: compile_common c es = (c',es') ⇒ c'.max_app = c.max_app -/
theorem compile_common_max_app (c c' : config) (es : List exp)
    (es' : List (Nat × Nat × exp × metadata)) :
    compile_common c es = (c', es') → c'.max_app = c.max_app := by
  intro h
  exact congrArg (fun p => p.1.max_app) h.symm

/- HOL4: ∀x y. every_Fn_SOME (MAP (FST o SND o SND) (chain_exps x y)) ⇔ every_Fn_SOME y -/
theorem chain_exps_every_Fn_SOME :
    ∀ x y, every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps x y)) ↔ every_Fn_SOME y := by
  intro i es
  induction es generalizing i with
  | nil =>
    simp only [chain_exps,MAP,List.map_cons,List.map_nil,Function.comp_apply]
    rw [every_Fn_SOME,every_Fn_SOME,every_Fn_SOME]
  | cons a es ih =>
    cases es with
    | nil => rfl
    | cons b l =>
      rw [chainCons]
      have hn := chainNE (i+1) b l
      specialize ih (i+1)
      generalize MAP _ (chain_exps (i+1) (b::l)) = q at *
      cases q with
      | nil => contradiction
      | cons z zs =>
        rw [every_Fn_SOME, ih]
        simp [every_Fn_SOME]

/- HOL4: ∀x y. every_Fn_vs_SOME (MAP (FST o SND o SND) (chain_exps x y)) ⇔ every_Fn_vs_SOME y -/
theorem chain_exps_every_Fn_vs_SOME :
    ∀ x y, every_Fn_vs_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps x y)) ↔ every_Fn_vs_SOME y := by
  intro i es
  induction es generalizing i with
  | nil =>
    simp only [chain_exps,MAP,List.map_cons,List.map_nil,Function.comp_apply]
    rw [every_Fn_vs_SOME,every_Fn_vs_SOME,every_Fn_vs_SOME]
  | cons a es ih =>
    cases es with
    | nil => rfl
    | cons b l =>
      rw [chainCons]
      have hn := chainNE (i+1) b l
      specialize ih (i+1)
      generalize MAP _ (chain_exps (i+1) (b::l)) = q at *
      cases q with
      | nil => contradiction
      | cons z zs =>
        rw [every_Fn_vs_SOME, ih]
        simp [every_Fn_vs_SOME]

/- HOL4: every_Fn_SOME es ∧
   clos_call$compile do_call es = (es',g,aux)
   ⇒
   every_Fn_SOME es' ∧
   every_Fn_SOME (MAP (SND o SND) aux) -/
theorem ccompile_every_Fn_SOME (es es' : List exp) (do_call : Prop) (g : num_set)
    (aux : List (Nat × Nat × exp)) :
    every_Fn_SOME es ∧
      clos_call.compile do_call es = (es', g, aux) →
      every_Fn_SOME es' ∧
      every_Fn_SOME (MAP (Prod.snd ∘ Prod.snd) aux) := by
  unfold clos_call.compile
  split
  · rintro ⟨d,h⟩
    exact clos_callProof.calls_preserves_every_Fn_SOME _ _ _ _ h ⟨d,by simp [every_Fn_SOME]⟩
  · rintro ⟨d,h⟩; cases h; exact ⟨d,by simp [every_Fn_SOME]⟩

/- HOL4: ∀l1 l2 n k v.
    (EL n l1 = (k,v)) ∧
    ALL_DISTINCT (MAP FST l1) ∧
    n < LENGTH l1 ∧ LENGTH l2 = LENGTH l1
    ⇒
  ALOOKUP (MAP2 (λ(loc,args,_,md) exp. (loc + (m:num),args,exp,(f loc md : metadata))) l1 l2) (k + m) = SOME (FST v, EL n l2, f k (SND (SND v))) -/
theorem ALOOKUP_lemma {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (m : Nat)
    (f : Nat → γ → metadata) :
    ∀ (l1 : List (Nat × α × β × γ)) (l2 : List δ) n k v,
        (EL n l1 = (k, v)) ∧
        ALL_DISTINCT (MAP Prod.fst l1) ∧
        n < LENGTH l1 ∧ LENGTH l2 = LENGTH l1 →
      ALOOKUP (MAP2 (fun (loc, args, _, md) exp => (loc + (m : Nat), args, exp, (f loc md : metadata))) l1 l2) (k + m) = some (Prod.fst v, EL n l2, f k (Prod.snd (Prod.snd v))) := by
  rintro xs ys n k v ⟨e,hd,hn,hl⟩
  apply lookupMem
  · rw [_root_.Aux.ALL_DISTINCT_iff,MAP,firstMap2 _ (fun p => p.1 + m) (by intros; rfl) _ _ hl]
    have h := (_root_.Aux.ALL_DISTINCT_iff ..).mp hd
    simpa [MAP,Function.comp_def] using _root_.Aux.nodup_map_inj (fun x => x+m) (fun _ _ e => Nat.add_right_cancel e) h
  · have h := el_map2 n (fun (loc, args, _, md) exp => (loc + m, args, exp, f loc md)) xs ys ⟨hl.symm,hn⟩
    rw [e,el _ _ (by rw [len2 _ _ _ hl]; exact hn)] at h
    simp only at h
    rw [← h]
    exact List.getElem_mem _

/- HOL4: compile_common c es = (c', prog) ∧
   ALOOKUP prog name = SOME (arity, exp, md) ⇒
   ∃aux1 exp2 aux2 md2.
     compile_exps c.max_app [exp] aux1 = ([exp2], aux2) ∧
     ALOOKUP (compile_prog c.max_app prog) (name + num_stubs c.max_app) =
       SOME (arity, exp2, md2) ∧
     code_installed aux2 (fromAList (compile_prog c.max_app prog)) -/
theorem ALOOKUP_compile_common (c c' : config) (es : List exp)
    (prog : List (Nat × Nat × exp × metadata)) (name arity : Nat) (exp : exp) (md : metadata) :
    compile_common c es = (c', prog) ∧
      ALOOKUP prog name = some (arity, exp, md) →
      ∃ aux1 exp2 aux2 md2,
        compile_exps c.max_app [exp] aux1 = ([exp2], aux2) ∧
        ALOOKUP (compile_prog c.max_app prog) (name + num_stubs c.max_app) =
          some (arity, exp2, md2) ∧
        code_installed aux2 (sptree.fromAList (compile_prog c.max_app prog)) := by
  rintro ⟨hc,h⟩
  have hd := (progDistinct c.max_app prog (compile_common_distinct_locs _ _ _ _ hc)).1
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem (_root_.Aux.ALOOKUP_some_mem _ _ _ h)
  let xs := prog.map (fun p => p.2.2.1)
  let r := compile_exps c.max_app xs []
  have hl : r.1.length = prog.length := by rw [show r.1.length = xs.length from compLength _ _ _]; simp [xs]
  obtain ⟨a,b,hc',hs⟩ := compile_exps_EL c.max_app xs [] r.1 r.2 i ⟨rfl,by simpa [LENGTH,xs]⟩
  have hx : EL i xs = exp := by
    rw [el _ _ (by simp [xs,hi])]
    simp [xs,he]
  rw [hx] at hc'
  let names := get_src_names xs LN
  let nm := fun n => misc.lookup_any n names (mlstring.mlit "unknown_clos_fun")
  let md' := match md with
    | .Metadata s ann => Metadata (if s = mlstring.mlit "" then nm name else s) ann
  refine ⟨a,EL i r.1,b,md',hc',?_,?_⟩
  · apply lookupMem hd
    unfold compile_prog
    apply List.mem_append_left
    apply List.mem_iff_getElem.mpr
    refine ⟨i,by rw [len2 _ _ _ hl]; exact hi,?_⟩
    rw [← el,el_map2 _ _ _ _ ⟨hl.symm,hi⟩,el prog i hi,he]
  · rw [code_installed,_root_.Aux.EVERY_iff]
    rintro ⟨n,k,e⟩ hm
    have hm' := IS_SUBLIST_MEM _ _ _ ⟨hm,hs⟩
    refine ⟨Metadata (nm (n-num_stubs c.max_app)) [],?_⟩
    rw [_root_.Aux.lookup_fromAList]
    apply lookupMem hd
    unfold compile_prog
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hm',rfl⟩)

/- HOL4: ∀x y. set (code_locs (FST (calls x y))) ⊆
         set (code_locs x) ∪ set (code_locs (MAP (SND o SND) (SND y))) -/
theorem set_code_locs_FST_calls_SUBSET :
    ∀ x y, SUBSET (LIST_TO_SET (code_locs (clos_call.calls x y).1))
      (UNION (LIST_TO_SET (code_locs x))
        (LIST_TO_SET (code_locs (MAP (Prod.snd ∘ Prod.snd) y.2)))) := by
  intro xs y k h
  exact clos_callProof.calls_code_locs_MEM _ _ _ _ (show clos_call.calls xs y = _ from rfl) k (.inl h)

/- HOL4: (∀n es n' es'.
      LENGTH es = 1 ⇒
      (renumber_code_locs_list n es = (n',es') ⇔
       LENGTH es' = 1 ∧
       renumber_code_locs n (HD es) = (n', HD es'))) ∧
   (∀n e n' e'.
     renumber_code_locs n e = (n',e') ⇔
     renumber_code_locs_list n [e] = (n',[e'])) -/
theorem renumber_code_locs_sing :
    (∀ n es n' es',
         LENGTH es = 1 →
         (clos_number.renumber_code_locs_list n es = (n', es') ↔
          LENGTH es' = 1 ∧
          clos_number.renumber_code_locs n (HD es) = (n', HD es'))) ∧
      (∀ n e n' e',
        clos_number.renumber_code_locs n e = (n', e') ↔
        clos_number.renumber_code_locs_list n [e] = (n', [e'])) := by
  have h (n : Nat) (e : exp) (n' : Nat) (e' : exp) :
      clos_number.renumber_code_locs n e = (n',e') ↔
      clos_number.renumber_code_locs_list n [e] = (n',[e']) := by
    rw [clos_number.renumber_code_locs_list]
    cases clos_number.renumber_code_locs n e
    simp [clos_number.renumber_code_locs_list]
  refine ⟨?_,h⟩
  intro n es k xs he
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp he
  constructor
  · intro hs
    have l := clos_numberProof.renumber_code_locs_list_length _ _ _ _ hs
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
    exact ⟨rfl,(h ..).mpr hs⟩
  · rintro ⟨l,hs⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
    exact (h ..).mp hs

/- HOL4: MAP FST (compile_inc max_app p) =
   MAP ((+)(num_stubs max_app))
     (MAP ((+)(FST(extract_name (FST p))))
       (COUNT_LIST (MAX 1 (LENGTH (SND (extract_name (FST p))))))
     ++ (MAP FST (SND p))
     ++ (REVERSE
         (code_locs
           (MAP (FST o SND o SND)
             (chain_exps (FST (extract_name (FST p)))
               (SND (extract_name (FST p))) ++ SND p))))) -/
theorem MAP_FST_compile_inc (max_app : Nat) (p : clos_prog) :
    MAP Prod.fst (compile_inc max_app p) =
      MAP (Nat.add (num_stubs max_app))
        (MAP (Nat.add (Prod.fst (extract_name (Prod.fst p))))
          (COUNT_LIST (max 1 (LENGTH (Prod.snd (extract_name (Prod.fst p))))))
        ++ (MAP Prod.fst (Prod.snd p))
        ++ (REVERSE
            (code_locs
              (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd)
                (chain_exps (Prod.fst (extract_name (Prod.fst p)))
                  (Prod.snd (extract_name (Prod.fst p))) ++ Prod.snd p))))) := by
  rw [compile_inc_uncurry,MAP_FST_compile_prog]
  simp only [MAP,List.map_append]
  have h := MAP_FST_chain_exps_any (extract_name p.1).1 (extract_name p.1).2
  unfold MAP at h
  rw [h]

/- HOL4: (FST p = [] ⇒ (clos_mti$compile_inc max_app p = ([],[]))) ∧
   (FST p ≠ [] ⇒ FST (clos_mti$compile_inc max_app p) ≠ []) -/
theorem mcompile_inc_nil {α β γ : Type} (p : List exp × α) (max_app : Nat) :
    (Prod.fst p = [] → (clos_mti.compile_inc (β := β) max_app p = ([], []))) ∧
      (Prod.fst p ≠ [] → Prod.fst (clos_mti.compile_inc (β := γ) max_app p) ≠ []) := by
  simp [clos_mti.compile_inc,clos_mtiProof.intro_multi_EQ_NIL]

/- HOL4: ((xs = []) ⇒ (SND (renumber_code_locs_list n xs) = [])) ∧
   ((xs ≠ []) ⇒ (SND (renumber_code_locs_list n xs) ≠ [])) -/
theorem renumber_code_locs_list_nil (xs : List exp) (n : Nat) :
    ((xs = []) → (Prod.snd (clos_number.renumber_code_locs_list n xs) = [])) ∧
      ((xs ≠ []) → (Prod.snd (clos_number.renumber_code_locs_list n xs) ≠ [])) := by
  have h := clos_numberProof.renumber_code_locs_list_length xs n _ _ rfl
  simp only [LENGTH] at h
  simp only [← List.length_eq_zero_iff,h,ne_eq] <;> simp

/- HOL4: ((xs = []) ⇒ ((calls xs p) = ([],p))) ∧
   ((xs ≠ []) ⇒ (FST (calls xs p) ≠ [])) -/
theorem calls_nil (xs : List exp) (p : num_set × List (Nat × Nat × exp)) :
    ((xs = []) → ((clos_call.calls xs p) = ([], p))) ∧
      ((xs ≠ []) → (Prod.fst (clos_call.calls xs p) ≠ [])) := by
  cases xs with
  | nil => simp [clos_call.calls]
  | cons x xs => cases xs <;> simp [clos_call.calls]

/- HOL4: ((xs = []) ⇒ (annotate n xs = [])) ∧
   ((xs ≠ []) ⇒ (annotate n xs ≠ [])) -/
theorem annotate_nil (xs : List exp) (n : Nat) :
    ((xs = []) → (clos_annotate.annotate n xs = [])) ∧
      ((xs ≠ []) → (clos_annotate.annotate n xs ≠ [])) := by
  have h := LENGTH_annotate n xs
  unfold LENGTH at h
  simp only [ne_eq,← List.length_eq_zero_iff,h]; simp

/- HOL4: ((xs = []) ⇒ (let_op xs = [])) ∧
   ((xs ≠ []) ⇒ (let_op xs ≠ [])) -/
theorem let_op_nil (xs : List exp) :
    ((xs = []) → (clos_letop.let_op xs = [])) ∧
      ((xs ≠ []) → (clos_letop.let_op xs ≠ [])) := by
  cases xs with
  | nil => simp [clos_letop.let_op]
  | cons x xs => cases xs <;> simp [clos_letop.let_op]

/- HOL4: ((xs = []) ⇒ (remove_ticks xs = [])) ∧
   ((xs ≠ []) ⇒ (remove_ticks xs ≠ [])) -/
theorem remove_ticks_nil (xs : List exp) :
    ((xs = []) → (clos_ticks.remove_ticks xs = [])) ∧
      ((xs ≠ []) → (clos_ticks.remove_ticks xs ≠ [])) := by
  cases xs with
  | nil => simp [clos_ticks.remove_ticks]
  | cons x xs => cases xs <;> simp [clos_ticks.remove_ticks]

/- HOL4: ((b = []) ⇒ (FST (known a b c d) = [])) ∧
   ((b ≠ []) ⇒ (FST (known a b c d) ≠ [])) -/
theorem known_nil (a : clos_known.config) (b : List exp) (c : List clos_known.val_approx)
    (d : spt clos_known.val_approx) :
    ((b = []) → (Prod.fst (clos_known.known a b c d) = [])) ∧
      ((b ≠ []) → (Prod.fst (clos_known.known a b c d) ≠ [])) := by
  have h := clos_knownProof.known_IMP_LENGTH a b c d _ _ rfl
  simp only [LENGTH] at h
  simp only [ne_eq,← List.length_eq_zero_iff,h]; simp

/- HOL4: ignore_table f st p = (FST(f st (FST p)), (SND(f st (FST p))), SND p) -/
theorem ignore_table_uncurry {α β γ δ ε : Type} (f : α → β → γ × δ) (st : α) (p : β × ε) :
    clos_number.ignore_table f st p = (Prod.fst (f st (Prod.fst p)), (Prod.snd (f st (Prod.fst p))), Prod.snd p) := by
  rfl

/- HOL4: LENGTH (FST (calls xs g0)) = LENGTH xs -/
theorem LENGTH_FST_calls (xs : List exp) (g0 : num_set × List (Nat × Nat × exp)) :
    LENGTH (Prod.fst (clos_call.calls xs g0)) = LENGTH xs := by
  exact clos_call.calls_length xs g0 _ _ rfl

/- HOL4: syntax_oracle_ok c c' es co /\
  compile_common c es = (c',prog') ==>
  oracle_monotonic (set ∘ MAP FST ∘ SND ∘ SND) $< (count (FST (FST (co 0))))
     (state_co (cond_call_compile_inc c.do_call)
        (clos_knownProof$known_co c.known_conf
           (state_co (ignore_table clos_number$compile_inc)
              (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co)))) -/
theorem syntax_oracle_ok_call_FST_monotonic {κ : Type} (c c' : config) (es : List exp)
    (co : closSem.clos_co (Conf κ)) (prog' : List (Nat × Nat × exp × metadata)) :
    syntax_oracle_ok c c' es co ∧
      compile_common c es = (c', prog') →
      oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ Prod.snd) (· < ·) (count (Prod.fst (Prod.fst (co 0))))
         (state_co (clos_call.cond_call_compile_inc c.do_call)
            (clos_knownProof.known_co c.known_conf
               (state_co (clos_number.ignore_table clos_number.compile_inc)
                  (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co)))) := by
  rintro ⟨hs,_⟩
  let first := pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co
  let second := state_co (clos_number.ignore_table clos_number.compile_inc) first
  let third := clos_knownProof.known_co c.known_conf second
  let last := state_co (clos_call.cond_call_compile_inc c.do_call) third
  have hn (i : Nat) : (first i).2.2 = [] := by
    simp [first,SND_pure_co,SND_cond_mti_compile_inc,hs.2.1]
  have hm := renumber_code_locs_monotonic_req first (count (co 0).1.1) 0
    ⟨hs.2.2.2.2.2.2.2.2.2,fun x hx => hx,hn⟩
  have sub (i x : Nat) (hx : x ∈ MAP Prod.fst (last i).2.2) :
      x ∈ MAP (Nat.add 0) (req_compile_inc_addrs [Nat.succ] (second i).2) := by
    have a := number_compile_inc_req (first i).1.1 (first i).2 (hn i)
    have b := known_co_req second c.known_conf i a.2.2
    have d := cond_call_compile_inc_req (third i).2 c.do_call (third i).1.1 b.2.1
    apply List.mem_map.mpr
    refine ⟨x,b.2.2 x (d.2.2 x ?_),Nat.zero_add _⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  exact ⟨fun i j x y e => hm.1 i j x y ⟨e.1,sub i x e.2.1,sub j y e.2.2⟩,
    fun i x y e => hm.2 i x y ⟨e.1,sub i y e.2⟩⟩

/- HOL4: syntax_oracle_ok c (c' with start updated_by f) es co =
  syntax_oracle_ok c c' es co -/
theorem syntax_oracle_ok_start {κ : Type} (c c' : config) (es : List exp)
    (co : closSem.clos_co (Conf κ)) (f : Nat → Nat) :
    syntax_oracle_ok c { c' with start := f c'.start } es co ↔
      syntax_oracle_ok c c' es co := by
  rfl

/- HOL4: ALOOKUP (add_metadata md xs) name =
  OPTION_MAP (\(arity,body). (arity,body,md)) (ALOOKUP xs name) -/
theorem ALOOKUP_add_metadata {α β γ δ : Type} (md : δ) (xs : List (α × β × γ)) (name : α) :
    ALOOKUP (add_metadata md xs) name =
      OPTION_MAP (fun (arity, body) => (arity, body, md)) (ALOOKUP xs name) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a,b,c⟩
    simp [add_metadata,ALOOKUP] at *
    split <;> simp_all [OPTION_MAP]

/- HOL4: semantics (ffi:'ffi ffi_state) c.max_app FEMPTY co
     (compile_common_inc c (pure_cc (compile_inc c.max_app) cc)) pe es ≠ Fail ∧
   compile c es = (c', prog) ∧
   syntax_oracle_ok c c' es co
   ⇒
   semantics ffi (fromAList prog)
     (pure_co (compile_inc c.max_app) o
      pure_co clos_annotate$compile_inc o
      state_co (cond_call_compile_inc c.do_call)
        (clos_knownProof$known_co c.known_conf
          (state_co (ignore_table clos_number$compile_inc)
            (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co))))
       cc pe c'.start =
   semantics ffi c.max_app FEMPTY co
     (compile_common_inc c (pure_cc (compile_inc c.max_app) cc)) pe es -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
open sptree in
theorem pairFold {α : Type} (t : spt α) (k : Nat) (v : α) (i : Nat) (acc : List (Nat × α))
    (h : lookup k t = some v) :
    (i + lrnext i * k,v) ∈ foldi (fun k v a => (k,v)::a) i acc t := by
  have keep (u : spt α) (x : Nat × α) (j : Nat) (a : List (Nat × α)) (hx : x ∈ a) :
      x ∈ foldi (fun k v a => (k,v)::a) j a u := by
    induction u generalizing a j with
    | LN => exact hx
    | LS => exact List.mem_cons_of_mem _ hx
    | BN _ _ ih jh => exact jh _ _ (ih _ _ hx)
    | BS _ _ _ ih jh => exact jh _ _ (List.mem_cons_of_mem _ (ih _ _ hx))
  induction t generalizing i k acc with
  | LN => rw [_root_.Aux.lookup_LN] at h; contradiction
  | LS a =>
    rcases _root_.Aux.key_cases k with rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [_root_.Aux.lookup_LS_zero] at h; cases h; simp [foldi]
    · rw [_root_.Aux.lookup_LS_odd] at h; contradiction
    · rw [_root_.Aux.lookup_LS_even] at h; contradiction
  | BN l r ih jh | BS l _ r ih jh =>
    simp only [foldi]
    rcases _root_.Aux.key_cases k with rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · first
      | rw [_root_.Aux.lookup_BN_zero] at h; contradiction
      | rw [_root_.Aux.lookup_BS_zero] at h; cases h; apply keep; simp
    · first | rw [_root_.Aux.lookup_BN_odd] at h | rw [_root_.Aux.lookup_BS_odd] at h
      rw [show i + lrnext i * (2*j+1) = i + lrnext i + lrnext (i+lrnext i)*j by
        rw [(_root_.Aux.lrnext_add i).1,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (lrnext i) 2,Nat.mul_one]; omega]
      exact jh j _ _ h
    · first | rw [_root_.Aux.lookup_BN_even] at h | rw [_root_.Aux.lookup_BS_even] at h
      rw [show i + lrnext i * (2*j+2) = i + 2*lrnext i + lrnext (i+2*lrnext i)*j by
        rw [(_root_.Aux.lrnext_add i).2,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (lrnext i) 2]; omega]
      apply keep
      first | exact ih j _ _ h | exact List.mem_cons_of_mem _ (ih j _ _ h)

theorem pairTree {α : Type} {t : spt α} {k : Nat} {v : α} (h : sptree.lookup k t = some v) :
    (k,v) ∈ sptree.toAList t := by
  simpa only [_root_.Aux.lrnext_zero,Nat.one_mul,Nat.zero_add] using pairFold t k v 0 [] h

theorem commonFns (c d : config) (es : List exp) (p : List (Nat × Nat × exp × metadata))
    (hc : compile_common c es = (d,p)) :
    every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) p) ∧
    every_Fn_vs_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) p) := by
  let xs := clos_mti.compile c.do_mti c.max_app es
  let n := c.next_loc + max 1 xs.length
  let r := (clos_number.renumber_code_locs_list (if n%2 = 0 then n else n+1) xs).2
  let k := (clos_known.compile c.known_conf r).2
  let z := clos_call.compile c.do_call k
  have hr : every_Fn_SOME r := clos_numberProof.renumber_code_locs_every_Fn_SOME.1 _ _
  have hk : every_Fn_SOME k := by
    unfold k
    cases c.known_conf with
    | none => exact hr
    | some cfg =>
      simp only [clos_known.compile,clos_letopProof.let_op_every_Fn_SOME,clos_ticksProof.remove_ticks_every_Fn_SOME]
      exact (clos_knownProof.known_every_Fn_SOME cfg _ [] LN
        ⟨(clos_fvsProof.remove_fvs_every_Fn_SOME ..).mpr hr,True.intro,
          by intro i a; simp [sptree.lookup]⟩).1
  have hz := ccompile_every_Fn_SOME k z.1 c.do_call z.2.1 z.2.2 ⟨hk,rfl⟩
  have he : p = clos_annotate.compile (chain_exps c.next_loc z.1 ++ add_metadata empty_metadata z.2.2) :=
    congrArg Prod.snd hc.symm
  rw [he]
  refine ⟨compile_every_Fn_SOME _ ?_,annotate_compile_every_Fn_vs_SOME _⟩
  rw [MAP,List.map_append,every_Fn_SOME_APPEND]
  exact ⟨(chain_exps_every_Fn_SOME ..).mpr hz.1,by simpa [add_metadata,MAP,Function.comp_def] using hz.2⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
def startProg (m start : Nat) (p : bvlSem.Prog) : bvlSem.Prog :=
  add_metadata (Metadata (mlstring.mlit "bvl_stub") [.Stub]) (sptree.toAList (clos_to_bvl.init_code m)) ++
    [(num_stubs m - 2,2,force_thunk_code,Metadata (mlstring.mlit "bvl_force") [.Stub]),
     (num_stubs m - 1,0,init_globals m (num_stubs m+start),Metadata (mlstring.mlit "bvl_init") [.Stub])] ++ p

theorem preparedCode (c d : config) (es : List exp) (p : List (Nat × Nat × exp × metadata))
    (hc : compile_common c es = (d,p)) (hm : c.max_app ≤ max_app_limit)
    (hd : ALL_DISTINCT (MAP Prod.fst (startProg c.max_app d.start (compile_prog c.max_app p)))) :
    let m := c.max_app
    let code := sptree.fromAList (startProg m d.start (compile_prog m p))
    clos_to_bvlProof.init_code (alist_to_fmap p) code m ∧
    (∃ md, sptree.lookup (num_stubs m-1) code = some (0,init_globals m (num_stubs m+d.start),md)) ∧
    (∃ md, sptree.lookup (num_stubs m-2) code = some (2,force_thunk_code,md)) ∧
    code_installed (MAP (Prod.map HOL.I (Prod.map HOL.I Prod.fst)) (compile_prog m p)) code := by
  intro m code
  have look {k v} (h : (k,v) ∈ startProg m d.start (compile_prog m p)) :
      sptree.lookup k code = some v := by
    unfold code
    rw [_root_.Aux.lookup_fromAList]
    exact lookupMem hd h
  have entry {k v} (h : ALOOKUP (compile_prog m p) k = some v) :
      sptree.lookup k code = some v :=
    look (List.mem_append_right _ (_root_.Aux.ALOOKUP_some_mem _ _ _ h))
  have stub {k n x} (h : sptree.lookup k (clos_to_bvl.init_code m) = some (n,x)) :
      ∃ md, sptree.lookup k code = some (n,x,md) := by
    refine ⟨Metadata (mlstring.mlit "bvl_stub") [.Stub],look (List.mem_append_left _ (List.mem_append_left _ ?_))⟩
    exact List.mem_map.mpr ⟨(k,n,x),pairTree h,rfl⟩
  refine ⟨⟨hm,?_,?_,?_⟩,⟨Metadata (mlstring.mlit "bvl_init") [.Stub],look ?_⟩,
    ⟨Metadata (mlstring.mlit "bvl_force") [.Stub],look ?_⟩,?_⟩
  · intro i hi
    exact stub ((init_code_ok m (by omega)).1 i hi)
  · rintro t i ⟨ht,hi⟩
    rw [show t+1-i = t-i+1 by omega]
    exact stub ((init_code_ok m (by omega)).2 t i ⟨ht,hi⟩)
  · intro k n x md hx
    rw [FLOOKUP,_root_.Aux.look_alist_to_fmap] at hx
    obtain ⟨a,y,b,e,hc',he,hi⟩ := ALOOKUP_compile_common c d es p k n x md ⟨hc,hx⟩
    refine ⟨a,y,b,e,hc',entry he,?_⟩
    rw [code_installed,_root_.Aux.EVERY_iff] at hi ⊢
    intro z hz
    obtain ⟨md,hm⟩ := hi z hz
    rw [_root_.Aux.lookup_fromAList] at hm
    exact ⟨md,entry hm⟩
  · simp [startProg]
  · simp [startProg]
  · rw [code_installed,_root_.Aux.EVERY_iff]
    intro z hz
    obtain ⟨⟨k,n,x,md⟩,h,rfl⟩ := List.mem_map.mp hz
    exact ⟨md,look (List.mem_append_right _ h)⟩

theorem programFns (c d : config) (es : List exp) (p : List (Nat × Nat × exp × metadata))
    (hc : compile_common c es = (d,p)) :
    FEVERY (fun z => every_Fn_SOME [z.2.2.1]) (alist_to_fmap p) ∧
    FEVERY (fun z => every_Fn_vs_SOME [z.2.2.1]) (alist_to_fmap p) := by
  obtain ⟨h1,h2⟩ := commonFns c d es p hc
  rw [every_Fn_SOME_EVERY,_root_.Aux.EVERY_iff] at h1
  rw [every_Fn_vs_SOME_EVERY,_root_.Aux.EVERY_iff] at h2
  have mem (i : Nat) (hi : FDOM (alist_to_fmap p) i) : (i,FAPPLY (alist_to_fmap p) i) ∈ p := by
    obtain ⟨x,hx⟩ := (_root_.Aux.FDOM_iff ..).mp hi
    rw [_root_.Aux.FAPPLY_of_look _ _ _ hx]
    rw [_root_.Aux.look_alist_to_fmap] at hx
    exact _root_.Aux.ALOOKUP_some_mem _ _ _ hx
  exact ⟨fun i hi => h1 _ (List.mem_map_of_mem (mem i hi)),
    fun i hi => h2 _ (List.mem_map_of_mem (mem i hi))⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_semantics {κ φ : Type} (c c' : config) (es : List exp)
    (co : closSem.clos_co (Conf κ)) (ffi : ffi.ffi_state φ) (cc : bvlSem.CC κ)
    (pe : Nat → Nat → Prop) (prog : bvlSem.Prog) :
    closSem.semantics ffi c.max_app FEMPTY co
        (compile_common_inc c (pure_cc (compile_inc c.max_app) cc)) pe es ≠ .Fail ∧
      compile c es = (c', prog) ∧
      syntax_oracle_ok c c' es co →
      bvlSem.semantics ffi (sptree.fromAList prog)
        (pure_co (compile_inc c.max_app) ∘
         pure_co clos_annotate.compile_inc ∘
         state_co (clos_call.cond_call_compile_inc c.do_call)
           (clos_knownProof.known_co c.known_conf
             (state_co (clos_number.ignore_table clos_number.compile_inc)
               (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co))))
          cc pe c'.start =
      closSem.semantics ffi c.max_app FEMPTY co
        (compile_common_inc c (pure_cc (compile_inc c.max_app) cc)) pe es := by
  rintro ⟨hn,hc,hs⟩
  have hd := compile_all_distinct_locs c c' es prog hc
  generalize he : compile_common c es = q
  obtain ⟨d,p⟩ := q
  have hm := compile_common_max_app c d es p he
  let raw := startProg c.max_app d.start (compile_prog c.max_app p)
  have eq : ({d with start := num_stubs c.max_app-1},code_sort raw) = (c',prog) := by
    unfold clos_to_bvl.compile at hc
    simp only [he,hm] at hc
    simp only [hm]
    exact hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  change syntax_oracle_ok c d es co at hs
  have hd' := (ALL_DISTINCT_code_sort raw).mp hd
  have ho := syntax_oracle_ok_to_oracle_inv p d cc es co c d ⟨hs,he⟩
  rw [Nat.add_comm d.start] at ho
  have ha := syntax_oracle_ok_call_FST_monotonic c d es co p ⟨hs,he⟩
  obtain ⟨hinit,hg,hf,hi⟩ := preparedCode c d es p he hs.1 hd'
  obtain ⟨h1,h2⟩ := programFns c d es p he
  have hsem := compile_common_semantics ffi pe (pure_cc (compile_inc c.max_app) cc) c d co es p
  have eqsem := hsem (by
    obtain ⟨_,hem,hmt,⟨v,hv⟩,hcl,hk,happ,hsy,hfn,hnum⟩ := hs
    have le : (clos_mti.compile c.do_mti c.max_app es).length = es.length :=
      clos_mtiProof.compile_length _ _ _
    have hdef := he
    unfold compile_common at hdef
    have even (n : Nat) : (if n%2 = 0 then n else n+1) = misc.make_even n := by
      simp [misc.make_even,_root_.Aux.EVEN_iff]
    simp only [le,even] at hdef
    have heq : d.known_conf = (compile_inc_post_kcompile c es).1 :=
      congrArg (fun x => x.1.known_conf) hdef.symm
    refine ⟨hn,he,hem,hmt,?_,?_,happ,hsy,hfn,hnum,?_,ha⟩
    · intro hc
      rw [hv]
      exact ⟨(hcl hc).1,(hcl hc).2,congrArg (fun x => x.1.call_state.1) hdef.symm⟩
    · intro hsome
      obtain ⟨hpos,_,hmono,hstate,hfree⟩ := hk hsome
      refine ⟨hpos,hmono,hstate,?_,hfree⟩
      rw [hv,heq]
      have hh : IS_SOME (compile_inc_post_kcompile c es).1 := by
        unfold compile_inc_post_kcompile
        cases g : c.known_conf <;> simp [g,IS_SOME,clos_known.compile] at hsome ⊢
      cases g : (compile_inc_post_kcompile c es).1 <;>
        simp [g,clos_known.option_val_approx_spt,THE,IS_SOME] at hh ⊢
    · rw [hv]
      exact Nat.le_of_eq (congrArg (fun x => x.1.next_loc) hdef))
  rw [fromAList_code_sort _ hd',← eqsem]
  exact compile_prog_semantics ffi c.max_app d.start _ (alist_to_fmap p) _ _ _ _ cc pe p _
    ⟨by rwa [eqsem],hinit.2.2.2,rfl,hinit,h1,h2,hg,hf,ho,hi⟩

/- HOL4: SND (SND (orac i)) = [] ==>
  ALL_DISTINCT (MAP FST (clos_to_bvl$compile_inc max_app
    (clos_annotate$compile_inc
      (SND (clos_call$cond_call_compile_inc dc c_st
        (SND (clos_knownProof$known_co kc
          (state_co (ignore_table clos_number$compile_inc) orac)
            i))))))) -/
theorem compile_inc_phases_all_distinct {κ : Type}
    (orac : closSem.clos_co (Nat × spt clos_known.val_approx × κ)) (i max_app : Nat) (dc : Prop)
    (c_st : num_set) (kc : Option clos_known.config) :
    Prod.snd (Prod.snd (orac i)) = [] →
      ALL_DISTINCT (MAP Prod.fst (clos_to_bvl.compile_inc max_app
        (clos_annotate.compile_inc
          (Prod.snd (clos_call.cond_call_compile_inc dc c_st
            (Prod.snd (clos_knownProof.known_co kc
              (state_co (clos_number.ignore_table clos_number.compile_inc) orac)
                i))))))) := by
  intro h
  have a := number_compile_inc_req (orac i).1.1 (orac i).2 h
  have b := known_co_req (state_co (clos_number.ignore_table clos_number.compile_inc) orac) kc i a.2.2
  have d := cond_call_compile_inc_req _ dc c_st b.2.1
  have e := annotate_compile_inc_req _ d.2.1
  exact (compile_inc_req_addrs _ _).1 (e.1 (d.1 (b.1 a.1)))

/- HOL4: syntax_oracle_ok c c' es co /\
  compile c es = (c',prog') ==>
  oracle_monotonic (set ∘ MAP FST ∘ SND) $<
     (count (FST (FST (co 0)) + num_stubs c.max_app))
     (pure_co (compile_inc c.max_app) o
      pure_co clos_annotate$compile_inc o
      (state_co (cond_call_compile_inc c.do_call)
        (clos_knownProof$known_co c.known_conf
           (state_co (ignore_table clos_number$compile_inc)
              (pure_co (cond_mti_compile_inc c.do_mti c.max_app) ∘ co))))) -/
theorem syntax_oracle_ok_bvl_FST_monotonic {κ : Type} (c c' : config) (es : List exp)
    (co : closSem.clos_co (Conf κ)) (prog' : bvlSem.Prog) :
    syntax_oracle_ok c c' es co ∧
      compile c es = (c', prog') →
      oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd) (· < ·)
         (count (Prod.fst (Prod.fst (co 0)) + num_stubs c.max_app))
         (pure_co (compile_inc c.max_app) ∘
          pure_co clos_annotate.compile_inc ∘
          (state_co (clos_call.cond_call_compile_inc c.do_call)
            (clos_knownProof.known_co c.known_conf
               (state_co (clos_number.ignore_table clos_number.compile_inc)
                  (pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co))))) := by
  rintro ⟨hs,_⟩
  let first := pure_co (clos_mti.cond_mti_compile_inc c.do_mti c.max_app) ∘ co
  let second := state_co (clos_number.ignore_table clos_number.compile_inc) first
  have hn (i : Nat) : (first i).2.2 = [] := by
    simp [first,SND_pure_co,SND_cond_mti_compile_inc,hs.2.1]
  have h0 := hs.2.2.2.2.2.2.2.2.2
  have hm := renumber_code_locs_monotonic_req first (count ((co 0).1.1 + num_stubs c.max_app))
    (num_stubs c.max_app) ⟨h0,fun x hx => hx,hn⟩
  apply compile_inc_monotonic
  refine subset_req_orac_to_oracle _ _ _ _ second _ [Nat.succ] ⟨?_,hm⟩
  intro i
  have a := number_compile_inc_req (first i).1.1 (first i).2 (hn i)
  have b := known_co_req second c.known_conf i a.2.2
  have d := cond_call_compile_inc_req _ c.do_call ((clos_knownProof.known_co c.known_conf second i).1.1) b.2.1
  have e := annotate_compile_inc_req _ d.2.1
  exact fun x hx => b.2.2 x (d.2.2 x (e.2.2 x hx))

/- HOL4: closLang$assign_get_code_label (compile_op op) = case some n. op = Label n of SOME n => {n} | _ => {} -/
theorem assign_get_code_label_compile_op (op : closLang.op) :
    closLang.assign_get_code_label (compile_op op) =
      match option_some (fun n => op = Label n) with
      | some n => INSERT n EMPTY
      | none => EMPTY := by
  have h (f : Nat → Prop) (e : ¬ ∃ x, f x) : option_some f = none := by simp [option_some,e]
  cases op with
  | Label n =>
    have e : option_some (fun x => Label n = Label x) = some n := by
      unfold option_some
      split
      · rename_i he; exact congrArg some (closLang.op.Label.inj (Classical.epsilon_spec he)).symm
      · simp_all
    rw [e]; rfl
  | BlockOp o =>
    rw [h _ (by simp)]
    cases o <;> try rfl
    rename_i c
    cases c <;> try rfl
    rename_i xs
    cases xs <;> rfl
  | MemOp o => rw [h _ (by simp)]; cases o <;> rfl
  | GlobOp o => rw [h _ (by simp)]; cases o <;> rfl
  | _ => rw [h _ (by simp)]; rfl

/- HOL4: ∀n nargs k rest. get_code_labels (recc_Lets n nargs k rest) =
   IMAGE (λj. n + 2 * j) (count k) ∪ get_code_labels rest -/
theorem recc_Lets_code_labels :
    ∀ n nargs k rest, bvlProps.get_code_labels (recc_Lets n nargs k rest) =
      UNION (IMAGE (fun j => n + 2 * j) (count k)) (bvlProps.get_code_labels rest) := by
  intro n ns k
  induction k generalizing ns with
  | zero =>
    intro r
    apply _root_.Aux.set_ext
    intro x
    simp [recc_Lets,UNION,IMAGE,count]
  | succ k ih =>
    intro r
    rw [recc_Lets,bvlProps.get_code_labels,ih]
    apply _root_.Aux.set_ext
    intro x
    simp [bvlProps.Aux.labels,bvlProps.get_code_labels,recc_Let,recc_Let0,bvl.mk_elem_at,
      mk_const,mk_label,assign_get_code_label,UNION,IMAGE,count,EMPTY,INSERT]
    constructor
    · rintro (rfl | h | h)
      · exact .inl ⟨k,rfl,by omega⟩
      · obtain ⟨j,e,l⟩ := h; exact .inl ⟨j,e,by omega⟩
      · exact .inr h
    · rintro (⟨j,e,l⟩|h)
      · by_cases hj : j = k
        · subst j; exact .inl e
        · exact .inr (.inl ⟨j,e,by omega⟩)
      · exact .inr (.inr h)

/- HOL4: !app es1 aux1 es2 aux2.
     compile_exps app es1 aux1 = (es2, aux2) ∧
     EVERY no_Labels es1 ∧ 0 < app ∧ EVERY (obeys_max_app app) es1 ∧ every_Fn_SOME es1
     ==>
     BIGUNION (set (MAP get_code_labels es2)) ∪
     BIGUNION (set (MAP (get_code_labels o SND o SND) aux2))
     ⊆
     IMAGE (((+) (num_stubs app))) (BIGUNION (set (MAP get_code_labels es1))) ∪
     BIGUNION (set (MAP (get_code_labels o SND o SND) aux1)) ∪
     domain (init_code app) ∪ {num_stubs app − 2} -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
def avoid (i : Nat) (e : bvl.exp) := ¬ bvlProps.get_code_labels e i
def validAux (i : Nat) (a : clos_to_bvl.Aux.Code) := ∀ z ∈ a, avoid i z.2.2
def validList (i : Nat) (l : List bvl.exp) := ¬ bvlProps.Aux.labels l i

theorem validCons (i : Nat) (e : bvl.exp) (l : List bvl.exp) :
    validList i (e::l) ↔ avoid i e ∧ validList i l := by
  simp [validList,bvlProps.Aux.labels,UNION,avoid]

theorem validAll (i : Nat) (l : List bvl.exp) : validList i l ↔ ∀ e ∈ l, avoid i e := by
  induction l with
  | nil => simp [validList,bvlProps.Aux.labels,EMPTY]
  | cons => simp_all [validCons]

theorem validAppend (i : Nat) (l r : List bvl.exp) :
    validList i (l++r) ↔ validList i l ∧ validList i r := by
  simp [validAll,or_imp,forall_and]

theorem validRev (i : Nat) (l : List bvl.exp) : validList i l.reverse ↔ validList i l := by
  simp [validAll]

theorem validMap (i : Nat) {α : Type} (f : α → bvl.exp) (xs : List α) :
    validList i (xs.map f) ↔ ∀ x ∈ xs, avoid i (f x) := by
  simp [validAll]

theorem avoidLet (i : Nat) (l : List bvl.exp) (x : bvl.exp) :
    avoid i (.Let l x) ↔ validList i l ∧ avoid i x := by
  simp [avoid,validList,bvlProps.get_code_labels,UNION]

theorem avoidOp (i : Nat) (o : closLang.op) (xs : List bvl.exp) :
    avoid i (.Op o xs) ↔ ¬assign_get_code_label o i ∧ validList i xs := by
  simp [avoid,validList,bvlProps.get_code_labels,UNION]

theorem avoidCall (i : Nat) (k : Nat) (d : Option Nat) (xs : List bvl.exp) :
    avoid i (.Call k d xs) ↔ d ≠ some i ∧ validList i xs := by
  cases d <;> simp [avoid,validList,bvlProps.get_code_labels,UNION,INSERT,EMPTY,eq_comm]

theorem avoidVar (i k : Nat) : avoid i (.Var k) := by
  simp [avoid,bvlProps.get_code_labels,EMPTY]

theorem validNil (i : Nat) : validList i [] := (validAll ..).mpr (by simp)

theorem avoidIf (i : Nat) (x y z : bvl.exp) :
    avoid i (.If x y z) ↔ (avoid i x ∧ avoid i y) ∧ avoid i z := by
  simp [avoid,bvlProps.get_code_labels,UNION]

theorem validAdd (i : Nat) (z : Nat × Nat × bvl.exp) (a : clos_to_bvl.Aux.Code) :
    validAux i (z::a) ↔ avoid i z.2.2 ∧ validAux i a := by simp [validAux]

theorem validBuild (i n l : Nat) (ns : List Nat) (ys : List bvl.exp) (a : clos_to_bvl.Aux.Code)
    (h : validList i ys) (ha : validAux i a) :
    validAux i (build_aux l (MAP2 (code_for_recc_case n) ns ys) a).2 := by
  induction ns generalizing ys a l with
  | nil => simpa [MAP2,build_aux]
  | cons k ns ih =>
    cases ys with
    | nil => simpa [MAP2,build_aux]
    | cons y ys =>
      rw [validCons] at h
      rw [MAP2,build_aux]
      apply ih _ _ _ h.2
      simp [validAdd,ha,code_for_recc_case,avoidLet,validAppend,validCons,validNil,
        bvl.mk_elem_at,avoidOp,assign_get_code_label,EMPTY,avoidVar,h.1,gen,validMap]

theorem avoidRecc (i l n : Nat) (ns vs : List Nat) (x : bvl.exp)
    (hn : 0 < n) (h : ∀ j < n, i ≠ l+2*j) (hx : avoid i x) :
    avoid i (build_recc_lets ns vs l n x) := by
  have hlast := h (n-1) (by omega)
  have hr (ys : List Nat) : avoid i (recc_Lets l ys (n-1) x) := by
    rw [avoid,recc_Lets_code_labels]
    rintro (⟨j,eq,hj⟩|he)
    · exact h j (Nat.lt_of_lt_of_le hj (Nat.sub_le ..)) eq
    · exact hx he
  simp [build_recc_lets,hr,avoidLet,validCons,validNil,avoidOp,recc_Let0,
    mk_const,mk_label,validRev,validAppend,validMap,avoidVar,assign_get_code_label,EMPTY,INSERT,hlast]

theorem avoidGeneric (m i n : Nat) (hm : 0 < m) (hn : n ≤ m)
    (hi : i ∉ sptree.domain (clos_to_bvl.init_code m)) :
    avoid i (mk_cl_call (bvl.Var n) (GENLIST bvl.Var n)) := by
  rw [domainInit] at hi
  have h : n-1 ≠ i := by change ¬i < _ at hi; omega
  simp [mk_cl_call,gen,avoidIf,avoidOp,avoidCall,validCons,validNil,
    validAppend,validMap,avoidVar,bvl.mk_elem_at,assign_get_code_label,EMPTY,generic_app_fn_location,h]

def permitted (m i : Nat) (s : set Nat) := ∀ j, s j → i ≠ j + num_stubs m
def sourceOk (m i : Nat) (x : exp) :=
  no_Labels x ∧ obeys_max_app m x ∧ every_Fn_SOME [x] ∧ permitted m i (get_code_labels x)

theorem permUnion (m i : Nat) (s t : set Nat) :
    permitted m i (UNION s t) ↔ permitted m i s ∧ permitted m i t := by
  simp [permitted,UNION,or_imp,forall_and]

theorem permOne (m i n : Nat) : permitted m i (INSERT n EMPTY) ↔ i ≠ n + num_stubs m := by
  simp [permitted,INSERT,EMPTY]

theorem permMany {α : Type} (m i : Nat) (f : α → set Nat) (xs : List α) :
    permitted m i (BIGUNION (LIST_TO_SET (xs.map f))) ↔ ∀ x ∈ xs, permitted m i (f x) := by
  constructor
  · intro h x hx j hj
    exact h j ⟨_,List.mem_map_of_mem hx,hj⟩
  · rintro h j ⟨s,hs,hj⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    exact h x hx j hj

theorem sourceList (m i : Nat) (xs : List exp) :
    (∀ x ∈ xs, sourceOk m i x) ↔
      (∀ x ∈ xs, no_Labels x) ∧ (∀ x ∈ xs, obeys_max_app m x) ∧
      every_Fn_SOME xs ∧ permitted m i (BIGUNION (LIST_TO_SET (xs.map get_code_labels))) := by
  rw [every_Fn_SOME_EVERY,_root_.Aux.EVERY_iff,permMany]
  simp only [sourceOk,forall_and]

theorem labelInd (m i : Nat) (hm : 0 < m) (hi : i ∉ sptree.domain (clos_to_bvl.init_code m))
    (hn : i ≠ num_stubs m - 2) (l : List exp) (a : clos_to_bvl.Aux.Code) :
    (∀ x ∈ l, sourceOk m i x) → validAux i a →
    validList i (compile_exp_list m l a).1 ∧ validAux i (compile_exp_list m l a).2 := by
  induction l, a using compile_exp_list.induct m
    (motive_1 := fun x a => sourceOk m i x → validAux i a →
      avoid i (compile_exp_sing m x a).1 ∧ validAux i (compile_exp_sing m x a).2)
    (motive_2 := fun xs a => (∀ p ∈ xs, sourceOk m i p.2) → validAux i a →
      validList i (clos_to_bvl.Aux.compileFns m xs a).1 ∧ validAux i (clos_to_bvl.Aux.compileFns m xs a).2)
  all_goals
    first | rw [compile_exp_sing] | rw [compile_exp_list] | rw [clos_to_bvl.Aux.compileFns]
    first | intro h ha | rename_i h ha
    try simp only [sourceOk,no_Labels,obeys_max_app,every_Fn_SOME,get_code_labels] at h
    try simp only [permUnion,permOne,permMany] at h
  case case1 => exact ⟨avoidVar _ _,ha⟩
  case case2 ex _ _ ey _ _ ez ix iy iz =>
    obtain ⟨h1,h2,h3,⟨h4,h5⟩,h6⟩ := h
    have u := ix ⟨h1.1,h2.1,h3.1,h4⟩ ha
    rw [ex] at u
    have v := iy ⟨h1.2.1,h2.2.1,h3.2.1,h5⟩ u.2
    rw [ey] at v
    have w := iz ⟨h1.2.2,h2.2.2,h3.2.2,h6⟩ v.2
    rw [ez] at w
    simp only [ex,ey,ez]
    exact ⟨(avoidIf ..).mpr ⟨⟨u.1,v.1⟩,w.1⟩,w.2⟩
  case case3 ex _ _ ey ix iy =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    have u := ix ((sourceList ..).mpr ⟨h1.1,h2.1,h3.2,(permMany ..).mpr h4⟩) ha
    rw [ex] at u
    have v := iy ⟨h1.2,h2.2,h3.1,h5⟩ u.2
    rw [ey] at v
    simp only [ex,ey]
    exact ⟨(avoidLet ..).mpr ⟨u.1,v.1⟩,v.2⟩
  case case4 ex ix | case5 ex ix =>
    have u := ix h ha
    rw [ex] at u
    simpa only [ex,avoid,bvlProps.get_code_labels] using u
  case case6 o xs a ys b ex ix =>
    obtain ⟨h1,h2,h3,h4,_⟩ := h
    have u := ix ((sourceList ..).mpr ⟨h1.2,h2,h3,(permMany ..).mpr h4⟩) ha
    rw [ex] at u
    simp only [ex]
    refine ⟨?_,u.2⟩
    split
    · exact (avoidCall ..).mpr ⟨by simp,(validCons ..).mpr
        ⟨(avoidOp ..).mpr ⟨by simp [assign_get_code_label,EMPTY],u.1⟩,validNil _⟩⟩
    split
    · exact (avoidLet ..).mpr ⟨u.1,by simp [avoid,bvlProps.get_code_labels,INSERT,EMPTY,hn]⟩
    refine (avoidOp ..).mpr ⟨?_,u.1⟩
    have no : ¬∃ k, o = Label k := fun ⟨k,e⟩ => h1.1 k e
    simp [assign_get_code_label_compile_op,option_some,no,EMPTY]
  case case7 x xs a y b ex ys d ey ix iy =>
    obtain ⟨h1,h2,h3,⟨hl,h4⟩,h5⟩ := h
    have u := ix ⟨h1.1,h2.2.1,h3.1,h4⟩ ha
    rw [ex] at u
    have v := iy ((sourceList ..).mpr ⟨h1.2,h2.2.2,h3.2,(permMany ..).mpr h5⟩) u.2
    rw [ey] at v
    have vl : validList i (ys++[y]) := (validAppend ..).mpr ⟨v.1,(validCons ..).mpr ⟨u.1,validNil _⟩⟩
    simp only [ex,ey]
    have len := compLength m xs b
    rw [compileList,ey] at len
    exact ⟨(avoidLet ..).mpr ⟨vl,avoidGeneric m i _ hm (by rw [show ys.length = xs.length from len]; exact h2.1) hi⟩,v.2⟩
  case case8 x xs a y b ex ys d ey k ix iy =>
    obtain ⟨h1,h2,h3,⟨hl,h4⟩,h5⟩ := h
    have u := ix ⟨h1.1,h2.2.1,h3.1,h4⟩ ha
    rw [ex] at u
    have v := iy ((sourceList ..).mpr ⟨h1.2,h2.2.2,h3.2,(permMany ..).mpr h5⟩) u.2
    rw [ey] at v
    have vl : validList i (ys++[y]) := (validAppend ..).mpr ⟨v.1,(validCons ..).mpr ⟨u.1,validNil _⟩⟩
    simp only [ex,ey]
    exact ⟨(avoidCall ..).mpr ⟨by simpa [eq_comm] using hl,vl⟩,v.2⟩
  case case9 p w n x a y b ex ix =>
    rcases p with _|p
    · simp [IS_SOME] at h
    simp only [get_code_labels,permUnion,permMany] at h
    obtain ⟨h1,h2,⟨hs,h3⟩,hl,h4⟩ := h
    have u := ix ⟨h1,h2,h3,h4⟩ ha
    rw [ex] at u
    have ne : i ≠ p + num_stubs m := (permOne ..).mp hl
    simp [ex,validAdd,avoidOp,assign_get_code_label,validRev,validCons,mk_label,mk_const,EMPTY,
        INSERT,ne,validMap,avoidVar,validNil,avoidLet,validAppend,free_let,bvl.mk_elem_at,gen]
    exact u
  case case10 p w x a ix =>
    rcases p with _|p
    · simp [IS_SOME] at h
    simp only [get_code_labels,permUnion,permMany] at h
    exact ix ⟨h.1.2,h.2.1.2,h.2.2.1.2.2,h.2.2.2.1.2⟩ ha
  case case11 p w x a l vs n y z b ey body t d ex iy ix =>
    rcases p with _|p
    · simp [IS_SOME] at h
    simp only [get_code_labels,permUnion,permMany] at h
    obtain ⟨h1,h2,⟨hs,h3,h4⟩,⟨hl,h5⟩,h6⟩ := h
    have u := iy ⟨h1.1 (n,y) (by simp),h2.1 (n,y) (by simp),h3,h6 (n,y) (by simp)⟩ ha
    rw [ey] at u
    have ab : validAux i ((l,n+1,body)::b) := by
      simp [validAdd,body,avoidLet,validAppend,validCons,validNil,avoidVar,gen,validMap,
        free_let,bvl.mk_elem_at,avoidOp,assign_get_code_label,EMPTY]
      exact u
    have v := ix ⟨h1.2,h2.2,h4,h5⟩ ab
    rw [ex] at v
    have ne : i ≠ p + num_stubs m := hl p ⟨0,by simp,by simp [count,LENGTH]⟩
    simp +zetaDelta only [ey,ex]
    refine ⟨(avoidLet ..).mpr ⟨?_,v.1⟩,v.2⟩
    simp [avoidOp,assign_get_code_label,validRev,validCons,mk_label,mk_const,EMPTY,
      INSERT,ne,validMap,avoidVar,validNil,validAppend]
  case case12 t p w x a l vs f g rest ys b hf q d y e hx ns hb ih1 ih2 =>
    rcases p with _|p
    · simp [IS_SOME] at h
    simp only [get_code_labels,permUnion,permMany] at h
    obtain ⟨h1,h2,⟨hs,h3,h4⟩,⟨hl,h5⟩,h6⟩ := h
    rw [every_Fn_SOME_EVERY,_root_.Aux.EVERY_iff] at h3
    have u := ih1 (fun z hz => ⟨h1.1 z hz,h2.1 z hz,h3 _ (List.mem_map_of_mem hz),h6 z hz⟩) ha
    rw [hf] at u
    have ab := validBuild i ((f::g::rest).length+vs.length) l ns ys b u.1 u.2
    rw [hb] at ab
    have v := ih2 ⟨h1.2,h2.2,h4,h5⟩ ab
    rw [hx] at v
    simp +zetaDelta only [hf,hb,hx]
    refine ⟨avoidRecc _ _ _ _ _ _ (by simp) ?_ v.1,v.2⟩
    intro j hj
    have el := hl (p+2*j) ⟨j,rfl,hj⟩
    simp; omega
  case case13 ex _ _ ey ix iy =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    have u := ix ⟨h1.1,h2.1,h3.1,h4⟩ ha
    rw [ex] at u
    have v := iy ⟨h1.2,h2.2,h3.2,h5⟩ u.2
    rw [ey] at v
    simp only [ex,ey]
    exact ⟨by rw [avoid,bvlProps.get_code_labels]; exact fun h => Or.elim h u.1 v.1,v.2⟩
  case case14 ex ix =>
    obtain ⟨h1,h2,h3,hl,h4⟩ := h
    have u := ix ((sourceList ..).mpr ⟨h1,h2,h3,(permMany ..).mpr h4⟩) ha
    rw [ex] at u
    simp only [ex]
    exact ⟨(avoidCall ..).mpr ⟨by simpa [eq_comm] using hl,u.1⟩,u.2⟩
  case case15 | case17 => exact ⟨validNil _,ha⟩
  case case16 ex _ _ ey ix iy | case18 ex _ _ ey ix iy =>
    have u := ix (h _ List.mem_cons_self) ha
    rw [ex] at u
    have v := iy (fun z hz => h _ (List.mem_cons_of_mem _ hz)) u.2
    rw [ey] at v
    simp only [ex,ey]
    exact ⟨(validCons ..).mpr ⟨u.1,v.1⟩,v.2⟩
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_exps_code_labels :
    ∀ app es1 aux1 es2 aux2,
      compile_exps app es1 aux1 = (es2, aux2) ∧ EVERY no_Labels es1 ∧
      0 < app ∧ EVERY (obeys_max_app app) es1 ∧ every_Fn_SOME es1 →
      SUBSET
        (UNION (BIGUNION (LIST_TO_SET (MAP bvlProps.get_code_labels es2)))
          (BIGUNION (LIST_TO_SET (MAP (bvlProps.get_code_labels ∘ Prod.snd ∘ Prod.snd) aux2))))
        (UNION (UNION (UNION
          (IMAGE (Nat.add (num_stubs app)) (BIGUNION (LIST_TO_SET (MAP closProps.get_code_labels es1))))
          (BIGUNION (LIST_TO_SET (MAP (bvlProps.get_code_labels ∘ Prod.snd ∘ Prod.snd) aux1))))
          (sptree.domain (clos_to_bvl.init_code app))) (INSERT (num_stubs app - 2) EMPTY)) := by
  rintro m xs a ys b ⟨hc,hno,hm,ho,hf⟩ i h
  apply Classical.byContradiction
  intro bad
  have hi : i ∉ sptree.domain (clos_to_bvl.init_code m) := fun hi => bad (.inl (.inr hi))
  have hn : i ≠ num_stubs m-2 := fun he => bad (.inr (.inl he))
  have hv : validAux i a := fun z hz he => bad (.inl (.inl (.inr ⟨_,List.mem_map_of_mem hz,he⟩)))
  have hp : permitted m i (BIGUNION (LIST_TO_SET (xs.map get_code_labels))) := by
    intro j hj e
    exact bad (.inl (.inl (.inl ⟨j,by rw [e]; exact Nat.add_comm ..,hj⟩)))
  have ok := labelInd m i hm hi hn xs a ((sourceList ..).mpr
    ⟨(_root_.Aux.EVERY_iff ..).mp hno,(_root_.Aux.EVERY_iff ..).mp ho,hf,hp⟩) hv
  rw [compileList] at hc
  rw [hc] at ok
  rcases h with ⟨s,hs,e⟩|⟨s,hs,e⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact (validAll ..).mp ok.1 _ hz e
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact ok.2 _ hz e

/- HOL4: 0 < max_app ∧
   EVERY no_Labels (MAP (FST o SND o SND) prog) ∧
   EVERY (obeys_max_app max_app) (MAP (FST o SND o SND) prog) ∧
   every_Fn_SOME (MAP (FST o SND o SND) prog)
   ⇒
   BIGUNION (set (MAP (get_code_labels o FST o SND o SND)
                   (compile_prog max_app prog))) SUBSET
   IMAGE (((+) (clos_to_bvl$num_stubs max_app)))
     (BIGUNION (set (MAP get_code_labels (MAP (FST o SND o SND) prog)))) ∪
   domain (init_code max_app) ∪ {num_stubs max_app − 2} -/
end clos_to_bvlProof

namespace Aux.M10PartA
open HOL closLang closProps backend_common backendProps clos_to_bvl clos_to_bvlProof
theorem bodyMap {α β γ : Type} (f : α → β → γ) (g : γ → β)
    (h : ∀ a b, g (f a b) = b) (xs : List α) (ys : List β) (hl : ys.length = xs.length) :
    (MAP2 f xs ys).map g = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [MAP2]
  | cons x xs ih => cases ys <;> simp_all [MAP2]
end Aux.M10PartA

namespace clos_to_bvlProof
open HOL closLang closProps backend_common backendProps clos_to_bvl Aux.M10PartA
set_option maxHeartbeats 4000000
theorem compile_prog_code_labels (max_app : Nat) (prog : List (Nat × Nat × exp × metadata)) :
    0 < max_app ∧
      EVERY no_Labels (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog) ∧
      EVERY (obeys_max_app max_app) (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog) ∧
      every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog) →
      SUBSET
        (BIGUNION (LIST_TO_SET (MAP (bvlProps.get_code_labels ∘ Prod.fst ∘ Prod.snd ∘ Prod.snd)
          (compile_prog max_app prog))))
        (UNION (UNION
          (IMAGE (Nat.add (num_stubs max_app))
            (BIGUNION (LIST_TO_SET (MAP closProps.get_code_labels (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog)))))
          (sptree.domain (clos_to_bvl.init_code max_app))) (INSERT (num_stubs max_app - 2) EMPTY)) := by
  rintro ⟨hp,hn,ho,he⟩
  let xs := MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog
  let r := compile_exps max_app xs []
  have hh := compile_exps_code_labels max_app xs [] r.1 r.2 ⟨rfl,hn,hp,ho,he⟩
  have bodies : (compile_prog max_app prog).map (Prod.fst ∘ Prod.snd ∘ Prod.snd) =
      r.1 ++ r.2.map (Prod.snd ∘ Prod.snd) := by
    unfold compile_prog
    rw [List.map_append]
    congr 1
    · apply bodyMap
      · rintro ⟨_,_,_,md⟩ _; cases md; rfl
      · rw [compLength,List.length_map]
    · simp [Function.comp_def,r,xs,MAP]
  intro i hi
  obtain ⟨s,hs,hi⟩ := hi
  have hs' : s ∈ (r.1 ++ r.2.map (Prod.snd ∘ Prod.snd)).map bvlProps.get_code_labels := by
    rw [← bodies,List.map_map]
    exact hs
  rw [List.map_append,List.map_map] at hs'
  have h := hh i ((List.mem_append.mp hs').imp (fun h => ⟨s,h,hi⟩) (fun h => ⟨s,h,hi⟩))
  rcases h with ((h | ⟨s,hs,_⟩) | h) | h
  · exact .inl (.inl h)
  · exact False.elim (List.not_mem_nil hs)
  · exact .inl (.inr h)
  · exact .inr h

/- HOL4: !es l. EVERY no_Labels es ==>
           EVERY no_Labels (MAP (FST o SND o SND) (chain_exps l es)) -/
theorem chain_exps_no_Labels :
    ∀ es l, EVERY no_Labels es →
      EVERY no_Labels (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps l es)) := by
  intro es
  induction es with
  | nil => simp [chain_exps,MAP,EVERY,no_Labels]
  | cons x xs ih =>
    intro i h
    cases xs with
    | nil => exact h
    | cons y ys =>
      rw [chainCons,EVERY]
      exact ⟨by simpa [no_Labels] using h.1,ih _ h.2⟩

/- HOL4: !es l. EVERY (obeys_max_app k) es ==>
           EVERY (obeys_max_app k) (MAP (FST o SND o SND) (chain_exps l es)) -/
theorem chain_exps_obeys_max_app (k : Nat) :
    ∀ es l, EVERY (obeys_max_app k) es →
      EVERY (obeys_max_app k) (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps l es)) := by
  intro es
  induction es with
  | nil => simp [chain_exps,MAP,EVERY,obeys_max_app]
  | cons x xs ih =>
    intro i h
    cases xs with
    | nil => exact h
    | cons y ys =>
      rw [chainCons,EVERY]
      exact ⟨by simpa [obeys_max_app] using h.1,ih _ h.2⟩

/- HOL4: !es l. every_Fn_SOME es ==>
           every_Fn_SOME (MAP (FST o SND o SND) (chain_exps l es)) -/
theorem chain_exps_every_Fn_SOME_second :
    ∀ es l, every_Fn_SOME es →
      every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (chain_exps l es)) := by
  exact fun es l => (chain_exps_every_Fn_SOME l es).mpr

end clos_to_bvlProof
