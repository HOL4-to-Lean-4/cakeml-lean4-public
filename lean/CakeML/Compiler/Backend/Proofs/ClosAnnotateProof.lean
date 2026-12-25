import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Aux.M10PartD.FiniteMap
import CakeML.Aux.M10PartD.Thunk
import CakeML.Aux.PartA.Spt
import CakeML.Aux.M10PartD.Letop
import CakeML.Aux.M10PartF.Sim
import CakeML.Compiler.Backend.ClosAnnotate
import CakeML.Compiler.Backend.Semantics.BackendProps

open Classical
noncomputable section
namespace clos_annotateProof
open HOL closLang closSem closProps backend_common backendProps clos_annotate
set_option maxHeartbeats 4000000

/- HOL4: Definition alt_fv_def:
  alt_fv n xs = has_var n (SND (alt_free xs)) -/
def alt_fv (n : Nat) (xs : List exp) := db_vars.has_var n (alt_free xs).2
/- HOL4: Overload alt_fv_set = λx y. alt_fv y x -/
abbrev alt_fv_set (xs : List exp) (n : Nat) := alt_fv n xs
/- HOL4: Definition alt_fv1_def:
  alt_fv1 v e = alt_fv v [e] -/
def alt_fv1 (n : Nat) (e : exp) := alt_fv n [e]

mutual
/- HOL4: Inductive v_rel:
  (v_rel (Number j) (Number j))
  /\
  (v_rel (Word64 w) (Word64 w))
  /\
  (EVERY2 v_rel (xs:closSem$v list) (ys:closSem$v list) ==>
   v_rel (Block t xs) (Block t ys))
  /\
  (v_rel (ByteVector ws) (ByteVector ws))
  /\
  (v_rel (RefPtr b r1) (RefPtr b r1))
  /\
  ((shift (FST (alt_free [c])) m num_args i = [c']) /\
   (!n. alt_fv_set [c] n /\ num_args <= n ==>
        env_ok m 0 i env env' (n - num_args)) /\
   every_Fn_vs_NONE [c] ∧
   (LENGTH env = m) /\ EVERY2 v_rel vals vals' ==>
   v_rel (Closure p vals env num_args c) (Closure p vals' env' num_args c'))
  /\
  (EVERY2 ( \ (num_args,c1) (num_args',c1').
     ?m i.
       (num_args' = num_args) /\
       (shift (FST (alt_free [c1])) m (LENGTH cs + num_args) i = [c1']) /\
       (!n. alt_fv_set [c1] n /\ num_args + LENGTH cs <= n ==>
          env_ok m 0 i env env' (n - (num_args + LENGTH cs))) /\
       every_Fn_vs_NONE [c1] ∧
       (LENGTH env = m)) cs cs' /\
   EVERY2 v_rel vals vals' /\ index < LENGTH cs ==>
   v_rel (Recclosure p vals env cs index) (Recclosure p vals' env' cs' index))
  /\
  (l + m <= n ==>
   env_ok m l i (env2:closSem$v list) (env2':closSem$v list) n)
  /\
  (n < l /\ v_rel (EL n env2) (EL n env2') /\
   n < LENGTH env2 /\ n < LENGTH env2' ==>
   env_ok m l i env2 env2' n)
  /\
  (l <= n /\ n < l + m /\
   n < l + m /\ (lookup (n - l) i = SOME v) /\
   n < LENGTH env2 /\
   l + v < LENGTH env2' /\
   v_rel (EL n env2) (EL (l + v) env2') ==>
   env_ok m l i env2 env2' n) -/
inductive v_rel  : v → v → Prop where
  | num (i) : v_rel (.Number i) (.Number i)
  | word (w) : v_rel (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs xs ys → v_rel (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel (.RefPtr b n) (.RefPtr b n)
  | closure {m i env env' vals vals' n c c'} (p) :
      clos_annotate.shift (alt_free [c]).1 m n i = [c'] →
      (∀ k, alt_fv k [c] ∧ n ≤ k → env_ok m 0 i env env' (k-n)) →
      every_Fn_vs_NONE [c] → List.length env = m → Aux.vs vals vals' →
      v_rel (.Closure p vals env n c) (.Closure p vals' env' n c')
  | recclosure {cs cs' env env' vals vals' k} (p) :
      Aux.fs cs.length env env' cs cs' → Aux.vs vals vals' → k < cs.length →
      v_rel (.Recclosure p vals env cs k) (.Recclosure p vals' env' cs' k)
/- HOL4: LIST_REL (v_rel) -/
inductive Aux.vs  : List v → List v → Prop where
  | nil : Aux.vs [] []
  | cons {x y xs ys} : v_rel x y → Aux.vs xs ys → Aux.vs (x::xs) (y::ys)
/- HOL4: Inductive v_rel:
  (v_rel (Number j) (Number j))
  /\
  (v_rel (Word64 w) (Word64 w))
  /\
  (EVERY2 v_rel (xs:closSem$v list) (ys:closSem$v list) ==>
   v_rel (Block t xs) (Block t ys))
  /\
  (v_rel (ByteVector ws) (ByteVector ws))
  /\
  (v_rel (RefPtr b r1) (RefPtr b r1))
  /\
  ((shift (FST (alt_free [c])) m num_args i = [c']) /\
   (!n. alt_fv_set [c] n /\ num_args <= n ==>
        env_ok m 0 i env env' (n - num_args)) /\
   every_Fn_vs_NONE [c] ∧
   (LENGTH env = m) /\ EVERY2 v_rel vals vals' ==>
   v_rel (Closure p vals env num_args c) (Closure p vals' env' num_args c'))
  /\
  (EVERY2 ( \ (num_args,c1) (num_args',c1').
     ?m i.
       (num_args' = num_args) /\
       (shift (FST (alt_free [c1])) m (LENGTH cs + num_args) i = [c1']) /\
       (!n. alt_fv_set [c1] n /\ num_args + LENGTH cs <= n ==>
          env_ok m 0 i env env' (n - (num_args + LENGTH cs))) /\
       every_Fn_vs_NONE [c1] ∧
       (LENGTH env = m)) cs cs' /\
   EVERY2 v_rel vals vals' /\ index < LENGTH cs ==>
   v_rel (Recclosure p vals env cs index) (Recclosure p vals' env' cs' index))
  /\
  (l + m <= n ==>
   env_ok m l i (env2:closSem$v list) (env2':closSem$v list) n)
  /\
  (n < l /\ v_rel (EL n env2) (EL n env2') /\
   n < LENGTH env2 /\ n < LENGTH env2' ==>
   env_ok m l i env2 env2' n)
  /\
  (l <= n /\ n < l + m /\
   n < l + m /\ (lookup (n - l) i = SOME v) /\
   n < LENGTH env2 /\
   l + v < LENGTH env2' /\
   v_rel (EL n env2) (EL (l + v) env2') ==>
   env_ok m l i env2 env2' n) -/
inductive env_ok : Nat → Nat → spt Nat → List v → List v → Nat → Prop where
  | outside {m l n} (i x y) : l+m ≤ n → env_ok m l i x y n
  | localVar {l n x y} (m i) : n < l → v_rel (EL n x) (EL n y) →
      n < x.length → n < y.length → env_ok m l i x y n
  | freeVar {l m n i x y j} : l ≤ n → n < l+m → sptree.lookup (n-l) i = some j →
      n < List.length x → l+j < List.length y → v_rel (EL n x) (EL (l+j) y) → env_ok m l i x y n
/- HOL4: EVERY2 (λ(num_args,c1) (num_args',c1'). …) cs cs' -/
inductive Aux.fs : Nat → List v → List v → List (Nat × exp) → List (Nat × exp) → Prop where
  | nil (l x y) : Aux.fs l x y [] []
  | cons {m i l x y n c d cs ds} :
      clos_annotate.shift (alt_free [c]).1 m (l+n) i = [d] →
      (∀ k, alt_fv k [c] ∧ n+l ≤ k → env_ok m 0 i x y (k-(n+l))) →
      every_Fn_vs_NONE [c] → List.length x = m → Aux.fs l x y cs ds →
      Aux.fs l x y ((n,c)::cs) ((n,d)::ds)
end
end clos_annotateProof

namespace Aux.M10PartD
open HOL closLang closSem clos_annotateProof

theorem annotate_simple_val_rel : closProps.simple_val_rel v_rel := by
  have vsiff (xs ys : List v) : clos_annotateProof.Aux.vs xs ys ↔ LIST_REL v_rel xs ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => trivial, fun _ => clos_annotateProof.Aux.vs.nil⟩
      | cons y ys => constructor <;> intro h <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => constructor <;> intro h <;> cases h
      | cons y ys =>
        constructor
        · intro h; cases h with | cons hx hs => exact ⟨hx, (ih _).mp hs⟩
        · rintro ⟨hx, hs⟩; exact clos_annotateProof.Aux.vs.cons hx ((ih _).mpr hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  · intro x p n
    constructor
    · intro h; cases h with | block _ h => exact ⟨_, rfl, (vsiff _ _).mp h⟩
    · rintro ⟨xs, rfl, h⟩; exact v_rel.block _ ((vsiff _ _).mpr h)
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · intro x p b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · intro x5 x4 x3 x2 x1 x h
    cases h <;> trivial
  · intro y5 y4 y3 y2 y1 x h
    cases h <;> trivial


end Aux.M10PartD

namespace clos_annotateProof
open HOL closLang closSem closProps backend_common backendProps clos_annotate
set_option maxHeartbeats 4000000

/- HOL4: Definition state_rel_def:
  state_rel (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (s.clock = t.clock) /\
    (s.ffi = t.ffi) /\
    (s.max_app = t.max_app) /\
    (t.compile_oracle = (I ## (annotate 0) ## compile) o s.compile_oracle) /\
    (s.compile = (λcfg (es,aux). t.compile cfg (annotate 0 es, compile aux))) /\
    EVERY2 (OPTREL v_rel) s.globals t.globals /\
    (FDOM s.refs = FDOM t.refs) /\
    (!n r1.
      (FLOOKUP s.refs n = SOME r1) ==>
      ?r2. (FLOOKUP t.refs n = SOME r2) /\ ref_rel v_rel r1 r2) /\
    (FDOM s.code = FDOM t.code) /\
    (!name arity c md.
      (FLOOKUP s.code name = SOME (arity,c,md)) ==>
      ?c2.
        (shift (FST (alt_free [c])) 0 arity LN = [c2]) /\
        (FLOOKUP t.code name = SOME (arity,c2,md))) ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s t : state κ φ) :=
  s.clock = t.clock ∧ s.ffi = t.ffi ∧ s.max_app = t.max_app ∧
  t.compile_oracle = pure_co clos_annotate.compile_inc ∘ s.compile_oracle ∧
  s.compile = pure_cc clos_annotate.compile_inc t.compile ∧
  LIST_REL (OPTREL v_rel) s.globals t.globals ∧ FDOM s.refs = FDOM t.refs ∧
  (∀ n r, FLOOKUP s.refs n = some r → ∃ q, FLOOKUP t.refs n = some q ∧ ref_rel v_rel r q) ∧
  FDOM s.code = FDOM t.code ∧
  (∀ l a c md, FLOOKUP s.code l = some (a,c,md) →
    ∃ d, clos_annotate.shift (alt_free [c]).1 0 a LN = [d] ∧ FLOOKUP t.code l = some (a,d,md)) ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle

end clos_annotateProof

namespace Aux.M10PartD
open HOL closLang closSem closProps clos_annotateProof

theorem annotate_simple_state_rel {κ φ : Type} :
    closProps.simple_state_rel v_rel (state_rel : state κ φ → state κ φ → Prop) := by
  have lookup (s t : state κ φ) (h : state_rel s t) (p : Nat) :=
    fmap_lookup_optrel (ref_rel v_rel) s.refs t.refs
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 p
  have upd (s t : state κ φ) (p : Nat) (x y : ref v) (h : state_rel s t)
      (hr : ref_rel v_rel x y) :
      FDOM (FUPDATE s.refs (p,x)) = FDOM (FUPDATE t.refs (p,y)) ∧
      ∀ k z, FLOOKUP (FUPDATE s.refs (p,x)) k = some z →
        ∃ w, FLOOKUP (FUPDATE t.refs (p,y)) k = some w ∧ ref_rel v_rel z w := by
    constructor
    · funext k
      by_cases hk : k = p
      · simp [FDOM, FUPDATE, hk]
      · simpa [FDOM, FUPDATE, hk] using congrFun h.2.2.2.2.2.2.1 k
    · intro k z hz
      by_cases hk : k = p
      · simp [FLOOKUP, FUPDATE, hk] at hz
        subst z
        exact ⟨y, by simp [FLOOKUP, FUPDATE, hk], hr⟩
      · simp [FLOOKUP, FUPDATE, hk] at hz ⊢
        exact h.2.2.2.2.2.2.2.1 k z hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t p ⟨hp,h⟩
    have hh := lookup s t h p
    cases he : FLOOKUP s.refs p <;> simp_all [OPTREL]
  · rintro w t s p ⟨hp,h⟩
    have hh := lookup s t h p
    cases he : FLOOKUP s.refs p with
    | none => simp_all [OPTREL]
    | some z => cases z <;> simp_all [OPTREL, ref_rel]
  · rintro w t s p ⟨hp,h⟩
    have hh := lookup s t h p
    cases he : FLOOKUP s.refs p with
    | none => simp_all [OPTREL]
    | some z => cases z <;> simp_all [OPTREL, ref_rel]
  · rintro m x t s p ⟨hp,h⟩
    have hh := lookup s t h p
    cases he : FLOOKUP s.refs p with
    | none => simp_all [OPTREL]
    | some z => cases z <;> simp_all [OPTREL, ref_rel]
  · intro s t h
    exact ⟨h.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · intro f s t h
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,rfl,c,d,e,f,g,h,i,j,k⟩
  · intro bs s t p h
    have hu := upd s t p _ _ h (show ref_rel v_rel (.ByteArray bs) (.ByteArray bs) from rfl)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,hu.1,hu.2,i,j,k⟩
  · rintro s t p xs ys ⟨h,hh⟩
    have hu := upd s t p _ _ h (show ref_rel v_rel (.ValueArray xs) (.ValueArray ys) from hh)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,hu.1,hu.2,i,j,k⟩
  · rintro s t p m x y ⟨h,hh⟩
    have hu := upd s t p _ _ h (show ref_rel v_rel (.Thunk m x) (.Thunk m y) from ⟨rfl,hh⟩)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,hu.1,hu.2,i,j,k⟩
  · rintro s t xs ys ⟨h,hh⟩
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,hh,g,h,i,j,k⟩
  · intro s t h
    exact h.2.2.2.2.2.2.2.2.2.2.symm
  · intro s t pe h
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,rfl⟩

end Aux.M10PartD

namespace clos_annotateProof
open HOL closLang closSem closProps backend_common backendProps clos_annotate

/- HOL4: !xs.
     let (ys,l) = alt_free xs in
       !n. (alt_fv n xs = has_var n l) -/
theorem alt_free_thm :
    ∀ xs, let (_,l) := alt_free xs
          ∀ n, alt_fv_set xs n ↔ db_vars.has_var n l := by
  intro xs
  unfold alt_fv_set alt_fv
  cases alt_free xs
  exact fun _ => Iff.rfl

/- HOL4: (∀n. alt_fv n [] ⇔ F) ∧
    (∀y xs x n. alt_fv n (x::y::xs) ⇔ alt_fv n [x] ∨ alt_fv n (y::xs)) ∧
    (∀v0 v n. alt_fv n [Var v0 v] ⇔ n = v) ∧
    (∀x3 x2 x1 v1 n.
      alt_fv n [If v1 x1 x2 x3] ⇔ alt_fv n [x1] ∨ alt_fv n [x2] ∨ alt_fv n [x3]) ∧
    (∀xs x2 v2 n.
      alt_fv n [Let v2 xs x2] ⇔
        if clos_annotate$no_overlap (LENGTH xs) (SND (alt_free [x2])) /\ EVERY pure xs then
          alt_fv (n + LENGTH xs) [x2]
        else
          alt_fv n xs ∨ alt_fv (n + LENGTH xs) [x2]) ∧
    (∀x1 v3 n. alt_fv n [Raise v3 x1] ⇔ alt_fv n [x1]) ∧
    (∀x1 v4 n. alt_fv n [Tick v4 x1] ⇔ alt_fv n [x1]) ∧
    (∀xs v5 op n. alt_fv n [Op v5 op xs] ⇔ alt_fv n xs) ∧
    (∀x2 x1 v6 n loc_opt.
       alt_fv n [App v6 loc_opt x1 x2] ⇔ alt_fv n [x1] ∨ alt_fv n x2) ∧
    (∀x1 vs v7 num_args n loc.
       alt_fv n [Fn v7 loc vs num_args x1] ⇔ alt_fv (n + num_args) [x1]) ∧
    (∀x1 vs v8 n loc fns.
       alt_fv n [Letrec v8 loc vs fns x1] ⇔
         EXISTS (λ(num_args,x). alt_fv (n + num_args + LENGTH fns) [x]) fns ∨
         alt_fv (n + LENGTH fns) [x1]) ∧
    (∀x2 x1 v9 n. alt_fv n [Handle v9 x1 x2] ⇔ alt_fv n [x1] ∨ alt_fv (n + 1) [x2]) ∧
    ∀xs v10 ticks n dest. alt_fv n [Call v10 ticks dest xs] ⇔ alt_fv n xs -/
theorem alt_fv_thm :
    (∀n, alt_fv_set [] n ↔ False) ∧ (∀y xs x n, alt_fv_set (x::y::xs) n ↔ alt_fv_set [x] n ∨ alt_fv_set (y::xs) n) ∧
      (∀v0 v n, alt_fv_set [Var v0 v] n ↔ n = v) ∧
      (∀x3 x2 x1 v1 n, alt_fv_set [If v1 x1 x2 x3] n ↔ alt_fv_set [x1] n ∨ alt_fv_set [x2] n ∨ alt_fv_set [x3] n) ∧
      (∀xs x2 v2 n,
         alt_fv_set [Let v2 xs x2] n ↔
         if clos_annotate.no_overlap (LENGTH xs) (Prod.snd (alt_free [x2])) ∧ EVERY closLang.pure xs then alt_fv_set [x2] (n + LENGTH xs)
         else alt_fv_set xs n ∨ alt_fv_set [x2] (n + LENGTH xs)) ∧
      (∀x1 v3 n, alt_fv_set [Raise v3 x1] n ↔ alt_fv_set [x1] n) ∧
      (∀x1 v4 n, alt_fv_set [Tick v4 x1] n ↔ alt_fv_set [x1] n) ∧
      (∀xs v5 op n, alt_fv_set [Op v5 op xs] n ↔ alt_fv_set xs n) ∧
      (∀x2 x1 v6 n loc_opt, alt_fv_set [App v6 loc_opt x1 x2] n ↔ alt_fv_set [x1] n ∨ alt_fv_set x2 n) ∧
      (∀x1 vs v7 num_args n loc, alt_fv_set [Fn v7 loc vs num_args x1] n ↔ alt_fv_set [x1] (n + num_args)) ∧
      (∀x1 vs v8 n loc fns,
         alt_fv_set [Letrec v8 loc vs fns x1] n ↔
         EXISTS (fun (num_args,x) => alt_fv_set [x] (n + num_args + LENGTH fns)) fns ∨ alt_fv_set [x1] (n + LENGTH fns)) ∧
      (∀x2 x1 v9 n, alt_fv_set [Handle v9 x1 x2] n ↔ alt_fv_set [x1] n ∨ alt_fv_set [x2] (n + 1)) ∧
      ∀xs v10 ticks n dest, alt_fv_set [Call v10 ticks dest xs] n ↔ alt_fv_set xs n := by
  have fs : ∀m fns n, db_vars.has_var n
      (db_vars.list_mk_Union ((alt_free_letrec m fns).map Prod.snd)) ↔
      EXISTS (fun (a,x) => db_vars.has_var (n+a+m) (alt_free_sing x).2) fns := by
    intro m fns
    induction fns with
    | nil => intros; rfl
    | cons p ps ih =>
      rcases p with ⟨a,x⟩
      intro n
      simp [alt_free_letrec, db_vars.list_mk_Union, db_vars.has_var_mk_Union,
        db_vars.has_var, ih, EXISTS, Nat.add_assoc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intros
  all_goals simp only [alt_fv_set, alt_fv, alt_free_sing_eq.2.1]
  all_goals simp [alt_free_list, alt_free_sing, db_vars.mk_Union_Empty,
    db_vars.has_var_mk_Union, db_vars.has_var, fs, Nat.add_assoc]
  split <;> simp_all [db_vars.has_var, db_vars.has_var_mk_Union]

/- HOL4: alt_fv v [] ⇔ F -/
theorem alt_fv_nil (v : Nat) :
    alt_fv_set [] v ↔ False := by rfl

/- HOL4: ∀v e. alt_fv_set [e] v ⇔ alt_fv1 v e -/
theorem alt_fv1_intro :
    ∀v e, alt_fv_set [e] v ↔ alt_fv1 v e := by intros; rfl

/- HOL4: (∀y xs x n. alt_fv_set (x::y::xs) n ⇔ alt_fv1 n x ∨ alt_fv_set (y::xs) n) ∧ (∀v0 v n. alt_fv1 n (Var v0 v) ⇔ n = v) ∧
  (∀x3 x2 x1 v1 n. alt_fv1 n (If v1 x1 x2 x3) ⇔ alt_fv1 n x1 ∨ alt_fv1 n x2 ∨ alt_fv1 n x3) ∧
  (∀xs x2 v2 n.
     alt_fv1 n (Let v2 xs x2) ⇔
     if no_overlap (LENGTH xs) (SND (alt_free [x2])) ∧ EVERY pure xs then alt_fv1 (n + LENGTH xs) x2
     else alt_fv_set xs n ∨ alt_fv1 (n + LENGTH xs) x2) ∧ (∀x1 v3 n. alt_fv1 n (Raise v3 x1) ⇔ alt_fv1 n x1) ∧
  (∀x1 v4 n. alt_fv1 n (Tick v4 x1) ⇔ alt_fv1 n x1) ∧ (∀xs v5 op n. alt_fv1 n (Op v5 op xs) ⇔ alt_fv_set xs n) ∧
  (∀x2 x1 v6 n loc_opt. alt_fv1 n (App v6 loc_opt x1 x2) ⇔ alt_fv1 n x1 ∨ alt_fv_set x2 n) ∧
  (∀x1 vs v7 num_args n loc. alt_fv1 n (Fn v7 loc vs num_args x1) ⇔ alt_fv1 (n + num_args) x1) ∧
  (∀x1 vs v8 n loc fns.
     alt_fv1 n (Letrec v8 loc vs fns x1) ⇔
     EXISTS (λ(num_args,x). alt_fv1 (n + num_args + LENGTH fns) x) fns ∨ alt_fv1 (n + LENGTH fns) x1) ∧
  (∀x2 x1 v9 n. alt_fv1 n (Handle v9 x1 x2) ⇔ alt_fv1 n x1 ∨ alt_fv1 (n + 1) x2) ∧
  ∀xs v10 ticks n dest. alt_fv1 n (Call v10 ticks dest xs) ⇔ alt_fv_set xs n -/
theorem alt_fv1_thm :
    (∀y xs x n, alt_fv_set (x::y::xs) n ↔ alt_fv1 n x ∨ alt_fv_set (y::xs) n) ∧ (∀v0 v n, alt_fv1 n (Var v0 v) ↔ n = v) ∧
      (∀x3 x2 x1 v1 n, alt_fv1 n (If v1 x1 x2 x3) ↔ alt_fv1 n x1 ∨ alt_fv1 n x2 ∨ alt_fv1 n x3) ∧
      (∀xs x2 v2 n,
         alt_fv1 n (Let v2 xs x2) ↔
         if clos_annotate.no_overlap (LENGTH xs) (Prod.snd (alt_free [x2])) ∧ EVERY closLang.pure xs then alt_fv1 (n + LENGTH xs) x2
         else alt_fv_set xs n ∨ alt_fv1 (n + LENGTH xs) x2) ∧ (∀x1 v3 n, alt_fv1 n (Raise v3 x1) ↔ alt_fv1 n x1) ∧
      (∀x1 v4 n, alt_fv1 n (Tick v4 x1) ↔ alt_fv1 n x1) ∧ (∀xs v5 op n, alt_fv1 n (Op v5 op xs) ↔ alt_fv_set xs n) ∧
      (∀x2 x1 v6 n loc_opt, alt_fv1 n (App v6 loc_opt x1 x2) ↔ alt_fv1 n x1 ∨ alt_fv_set x2 n) ∧
      (∀x1 vs v7 num_args n loc, alt_fv1 n (Fn v7 loc vs num_args x1) ↔ alt_fv1 (n + num_args) x1) ∧
      (∀x1 vs v8 n loc fns,
         alt_fv1 n (Letrec v8 loc vs fns x1) ↔
         EXISTS (fun (num_args,x) => alt_fv1 (n + num_args + LENGTH fns) x) fns ∨ alt_fv1 (n + LENGTH fns) x1) ∧
      (∀x2 x1 v9 n, alt_fv1 n (Handle v9 x1 x2) ↔ alt_fv1 n x1 ∨ alt_fv1 (n + 1) x2) ∧
      ∀xs v10 ticks n dest, alt_fv1 n (Call v10 ticks dest xs) ↔ alt_fv_set xs n := by
  exact alt_fv_thm.2

/- HOL4: alt_fv v (x::xs) ⇔ alt_fv1 v x ∨ alt_fv v xs -/
theorem alt_fv_cons (x : exp) (xs : List exp) (v : Nat) :
    alt_fv_set (x::xs) v ↔ alt_fv1 v x ∨ alt_fv_set xs v := by
  cases xs <;> simp [alt_fv, alt_fv1, alt_free, db_vars.has_var, db_vars.has_var_mk_Union]

/- HOL4: alt_fv n (REPLICATE m e) ⇔ 0 < m ∧ alt_fv1 n e -/
theorem alt_fv_REPLICATE (m : Nat) (e : exp) (n : Nat) :
    alt_fv_set (REPLICATE m e) n ↔ 0 < m ∧ alt_fv1 n e := by
  induction m with
  | zero => simp [REPLICATE, alt_fv_nil]
  | succ m ih =>
    simp [REPLICATE, alt_fv_cons, ih, or_and_left]
    exact fun h => Or.inl h

/- HOL4: (v_rel (Number x) y ⇔ y = Number x) ∧ (v_rel (Word64 n) y ⇔ y = Word64 n) ∧
  (v_rel (Block n l) y ⇔ ∃ys. y = Block n ys ∧ LIST_REL v_rel l ys) ∧ (v_rel (ByteVector ws) y ⇔ y = ByteVector ws) ∧
  (v_rel (RefPtr b x) y ⇔ y = RefPtr b x) ∧
  (v_rel (Closure n l v x w) y ⇔
   ∃c' env' i vals'.
     y = Closure n vals' env' x c' ∧ shift (FST (alt_free [w])) (LENGTH v) x i = [c'] ∧
     (∀n. alt_fv1 n w ∧ x ≤ n ⇒ env_ok (LENGTH v) 0 i v env' (n − x)) ∧ every_Fn_vs_NONE [w] ∧ LIST_REL v_rel l vals') ∧
  (v_rel (Recclosure x1 x2 x3 x4 x5) y ⇔
   ∃cs' env' vals'.
     y = Recclosure x1 vals' env' cs' x5 ∧
     LIST_REL
       (λ(num_args,c1) (num_args',c1').
          ∃i. num_args' = num_args ∧ shift (FST (alt_free [c1])) (LENGTH x3) (LENGTH x4 + num_args) i = [c1'] ∧
              (∀n. alt_fv1 n c1 ∧ num_args + LENGTH x4 ≤ n ⇒ env_ok (LENGTH x3) 0 i x3 env' (n − (num_args + LENGTH x4))) ∧
              every_Fn_vs_NONE [c1]) x4 cs' ∧ LIST_REL v_rel x2 vals' ∧ x5 < LENGTH x4) ∧
  (v_rel y (Number x) ⇔ y = Number x) ∧ (v_rel y (Block n l) ⇔ ∃xs. y = Block n xs ∧ LIST_REL v_rel xs l) ∧
  (v_rel y (ByteVector ws) ⇔ y = ByteVector ws) ∧ (v_rel y (RefPtr b x) ⇔ y = RefPtr b x) ∧
  (v_rel y (Closure n l v x w) ⇔
   ∃c env i vals.
     y = Closure n vals env x c ∧ shift (FST (alt_free [c])) (LENGTH env) x i = [w] ∧
     (∀n. alt_fv1 n c ∧ x ≤ n ⇒ env_ok (LENGTH env) 0 i env v (n − x)) ∧ every_Fn_vs_NONE [c] ∧ LIST_REL v_rel vals l) ∧
  (v_rel y (Word64 n) ⇔ y = Word64 n) ∧
  (v_rel y (Recclosure x1 x2 x3 x4 x5) ⇔
   ∃cs env vals.
     y = Recclosure x1 vals env cs x5 ∧
     LIST_REL
       (λ(num_args,c1) (num_args',c1').
          ∃i. num_args' = num_args ∧ shift (FST (alt_free [c1])) (LENGTH env) (LENGTH cs + num_args) i = [c1'] ∧
              (∀n. alt_fv1 n c1 ∧ num_args + LENGTH cs ≤ n ⇒ env_ok (LENGTH env) 0 i env x3 (n − (num_args + LENGTH cs))) ∧
              every_Fn_vs_NONE [c1]) cs x4 ∧ LIST_REL v_rel vals x2 ∧ x5 < LENGTH cs) -/
theorem v_rel_simp (num : Int) (y : v) (word : word64) (n : Nat) (l : List v) (ws : List word8)
    (b : Prop) (x : Nat) (loc : Option Nat) (env0 : List v) (w : exp)
    (x1 : Option Nat) (x2 x3 : List v) (x4 : List (Nat × exp)) (x5 : Nat) :
    (v_rel (Number num) y ↔ y = Number num) ∧ (v_rel (Word64 word) y ↔ y = Word64 word) ∧
      (v_rel (Block n l) y ↔ ∃ys, y = Block n ys ∧ LIST_REL v_rel l ys) ∧ (v_rel (ByteVector ws) y ↔ y = ByteVector ws) ∧
      (v_rel (RefPtr b x) y ↔ y = RefPtr b x) ∧
      (v_rel (Closure loc l env0 x w) y ↔
       ∃c' env' i vals',
         y = Closure loc vals' env' x c' ∧ clos_annotate.shift (Prod.fst (alt_free [w])) (LENGTH env0) x i = [c'] ∧
         (∀n, alt_fv1 n w ∧ x ≤ n → env_ok (LENGTH env0) 0 i env0 env' (n - x)) ∧ every_Fn_vs_NONE [w] ∧ LIST_REL v_rel l vals') ∧
      (v_rel (Recclosure x1 x2 x3 x4 x5) y ↔
       ∃cs' env' vals',
         y = Recclosure x1 vals' env' cs' x5 ∧
         LIST_REL
           (fun (num_args,c1) (num_args',c1') =>
              ∃i, num_args' = num_args ∧ clos_annotate.shift (Prod.fst (alt_free [c1])) (LENGTH x3) (LENGTH x4 + num_args) i = [c1'] ∧
                  (∀n, alt_fv1 n c1 ∧ num_args + LENGTH x4 ≤ n → env_ok (LENGTH x3) 0 i x3 env' (n - (num_args + LENGTH x4))) ∧
                  every_Fn_vs_NONE [c1]) x4 cs' ∧ LIST_REL v_rel x2 vals' ∧ x5 < LENGTH x4) ∧
      (v_rel y (Number num) ↔ y = Number num) ∧ (v_rel y (Block n l) ↔ ∃xs, y = Block n xs ∧ LIST_REL v_rel xs l) ∧
      (v_rel y (ByteVector ws) ↔ y = ByteVector ws) ∧ (v_rel y (RefPtr b x) ↔ y = RefPtr b x) ∧
      (v_rel y (Closure loc l env0 x w) ↔
       ∃c env i vals,
         y = Closure loc vals env x c ∧ clos_annotate.shift (Prod.fst (alt_free [c])) (LENGTH env) x i = [w] ∧
         (∀n, alt_fv1 n c ∧ x ≤ n → env_ok (LENGTH env) 0 i env env0 (n - x)) ∧ every_Fn_vs_NONE [c] ∧ LIST_REL v_rel vals l) ∧
      (v_rel y (Word64 word) ↔ y = Word64 word) ∧
      (v_rel y (Recclosure x1 x2 x3 x4 x5) ↔
       ∃cs env vals,
         y = Recclosure x1 vals env cs x5 ∧
         LIST_REL
           (fun (num_args,c1) (num_args',c1') =>
              ∃i, num_args' = num_args ∧ clos_annotate.shift (Prod.fst (alt_free [c1])) (LENGTH env) (LENGTH cs + num_args) i = [c1'] ∧
                  (∀n, alt_fv1 n c1 ∧ num_args + LENGTH cs ≤ n → env_ok (LENGTH env) 0 i env x3 (n - (num_args + LENGTH cs))) ∧
                  every_Fn_vs_NONE [c1]) cs x4 ∧ LIST_REL v_rel vals x2 ∧ x5 < LENGTH cs) := by
  have vsiff (xs ys : List v) : Aux.vs xs ys ↔ LIST_REL v_rel xs ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => trivial, fun _ => Aux.vs.nil⟩
      | cons y ys => constructor <;> intro h <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => constructor <;> intro h <;> cases h
      | cons y ys =>
        constructor
        · intro h; cases h with | cons hx hs => exact ⟨hx,(ih _).mp hs⟩
        · rintro ⟨hx,hs⟩; exact Aux.vs.cons hx ((ih _).mpr hs)
  have fsiff (l : Nat) (env env' : List v) (cs ds : List (Nat × exp)) :
      Aux.fs l env env' cs ds ↔ LIST_REL
        (fun (n,c) (n',d) => ∃ i, n' = n ∧
          clos_annotate.shift (alt_free [c]).1 env.length (l+n) i = [d] ∧
          (∀ k, alt_fv1 k c ∧ n+l ≤ k → env_ok env.length 0 i env env' (k-(n+l))) ∧
          every_Fn_vs_NONE [c]) cs ds := by
    induction cs generalizing ds with
    | nil =>
      cases ds with
      | nil => exact ⟨fun _ => trivial, fun _ => Aux.fs.nil _ _ _⟩
      | cons p ds => constructor <;> intro h <;> cases h
    | cons p cs ih =>
      rcases p with ⟨n,c⟩
      cases ds with
      | nil => constructor <;> intro h <;> cases h
      | cons p ds =>
        rcases p with ⟨n',d⟩
        constructor
        · intro h
          cases h with
          | cons hs he hf hm ht =>
            exact ⟨⟨_,rfl,by simpa [← hm] using hs,
              by simpa [alt_fv1,← hm] using he,hf⟩,(ih _).mp ht⟩
        · rintro ⟨⟨i,rfl,hs,he,hf⟩,ht⟩
          exact Aux.fs.cons hs (by simpa [alt_fv1] using he) hf rfl ((ih _).mpr ht)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · constructor
    · intro h; cases h with | block _ h => exact ⟨_,rfl,(vsiff _ _).mp h⟩
    · rintro ⟨ys,rfl,h⟩; exact v_rel.block _ ((vsiff _ _).mpr h)
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · constructor
    · intro h
      cases h with
      | closure p hs he hf hm hv =>
        exact ⟨_,_,_,_,rfl,by simpa [← hm] using hs,
          by simpa [alt_fv1,← hm] using he,hf,(vsiff _ _).mp hv⟩
    · rintro ⟨c,env,i,vals,rfl,hs,he,hf,hv⟩
      exact v_rel.closure _ hs (by simpa [alt_fv1] using he) hf rfl ((vsiff _ _).mpr hv)
  · constructor
    · intro h
      cases h with
      | recclosure p hf hv hi =>
        exact ⟨_,_,_,rfl,(fsiff _ _ _ _ _).mp hf,(vsiff _ _).mp hv,hi⟩
    · rintro ⟨cs,env,vals,rfl,hf,hv,hi⟩
      exact v_rel.recclosure _ ((fsiff _ _ _ _ _).mpr hf) ((vsiff _ _).mpr hv) hi
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  · constructor
    · intro h; cases h with | block _ h => exact ⟨_,rfl,(vsiff _ _).mp h⟩
    · rintro ⟨xs,rfl,h⟩; exact v_rel.block _ ((vsiff _ _).mpr h)
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · constructor
    · intro h
      cases h with
      | closure p hs he hf hm hv =>
        exact ⟨_,_,_,_,rfl,by simpa [← hm] using hs,
          by simpa [alt_fv1,← hm] using he,hf,(vsiff _ _).mp hv⟩
    · rintro ⟨c,env,i,vals,rfl,hs,he,hf,hv⟩
      exact v_rel.closure _ hs (by simpa [alt_fv1] using he) hf rfl ((vsiff _ _).mpr hv)
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · constructor
    · intro h
      cases h with
      | recclosure p hf hv hi =>
        exact ⟨_,_,_,rfl,(fsiff _ _ _ _ _).mp hf,(vsiff _ _).mp hv,hi⟩
    · rintro ⟨cs,env,vals,rfl,hf,hv,hi⟩
      exact v_rel.recclosure _ ((fsiff _ _ _ _ _).mpr hf) ((vsiff _ _).mpr hv) hi

/- HOL4: (v_rel x (Boolv b) ⇔ (x = Boolv b)) ∧
    (v_rel (Boolv b) x ⇔ (x = Boolv b)) -/
theorem v_rel_Boolv (x : v) (b : Prop) :
    (v_rel x (Boolv b) ↔ x = Boolv b) ∧ (v_rel (Boolv b) x ↔ x = Boolv b) := by
  constructor
  · constructor
    · intro h
      cases h with
      | block t h => cases h; rfl
    · rintro rfl
      exact v_rel.block _ Aux.vs.nil
  · constructor
    · intro h
      cases h with
      | block t h => cases h; rfl
    · rintro rfl
      exact v_rel.block _ Aux.vs.nil

/- HOL4: (v_rel x Unit ⇔ (x = Unit)) ∧
    (v_rel Unit x ⇔ (x = Unit)) -/
theorem v_rel_Unit (x : v) :
    (v_rel x closSem.Unit ↔ x = closSem.Unit) ∧ (v_rel closSem.Unit x ↔ x = closSem.Unit) := by
  constructor
  · constructor
    · intro h
      cases h with
      | block t h => cases h; rfl
    · rintro rfl
      exact v_rel.block _ Aux.vs.nil
  · constructor
    · intro h
      cases h with
      | block t h => cases h; rfl
    · rintro rfl
      exact v_rel.block _ Aux.vs.nil

/- HOL4: EVERY2 v_rel env1 env2 /\ (l1 = LENGTH env1) /\
    (l1 <= n ==> env_ok m l i env1' env2' (n - l1)) ==>
    env_ok m (l + l1) i (env1 ++ env1') (env2 ++ env2') n -/
end clos_annotateProof

namespace Aux.M10PartD
open HOL closLang closSem clos_annotateProof

theorem EL_append_length {α : Type} [Nonempty α] (xs ys : List α) (n : Nat) :
    EL (xs.length + n) (xs ++ ys) = EL n ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [EL, TL, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem env_ok_append_tail (xs ys as bs : List v) (m l k : Nat) (i : spt Nat)
    (hl : xs.length = ys.length) (h : env_ok m l i as bs k) :
    env_ok m (l + xs.length) i (xs ++ as) (ys ++ bs) (xs.length + k) := by
  cases h with
  | outside _ _ _ ho => apply env_ok.outside; omega
  | localVar _ _ hk hv ha hb =>
    apply env_ok.localVar
    · omega
    · rw [EL_append_length, hl, EL_append_length]
      exact hv
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
  | @freeVar l m k i as bs j h1 h2 he ha hb hv =>
    apply env_ok.freeVar (j := j)
    · omega
    · omega
    · have hh : xs.length + k - (l + xs.length) = k-l := by omega
      simpa only [hh] using he
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · have hh : l + xs.length + j = ys.length + (l+j) := by omega
      rw [hh, EL_append_length, EL_append_length]
      exact hv

end Aux.M10PartD

namespace clos_annotateProof
open HOL closLang closSem closProps backend_common backendProps clos_annotate

theorem env_ok_EXTEND (env1 env2 env1' env2' : List v) (l1 n m l : Nat) (i : spt Nat) :
    LIST_REL v_rel env1 env2 ∧ (l1 = LENGTH env1) ∧
        (l1 ≤ n → env_ok m l i env1' env2' (n - l1)) →
        env_ok m (l + l1) i (env1 ++ env1') (env2 ++ env2') n := by
  have len (xs ys : List v) (h : LIST_REL v_rel xs ys) : xs.length = ys.length := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LIST_REL]
    | cons x xs ih =>
      cases ys with
      | nil => exact h.elim
      | cons y ys => exact congrArg Nat.succ (ih ys h.2)
  have el (xs ys zs ws : List v) (h : LIST_REL v_rel xs ys) (n : Nat) (hn : n < xs.length) :
      v_rel (EL n (xs ++ zs)) (EL n (ys ++ ws)) := by
    induction xs generalizing ys n with
    | nil => simp at hn
    | cons x xs ih =>
      cases ys with
      | nil => exact h.elim
      | cons y ys =>
        cases n with
        | zero => exact h.1
        | succ n => exact ih ys h.2 n (by simpa using hn)
  rintro ⟨hr, rfl, hh⟩
  have hl := len env1 env2 hr
  by_cases hn : env1.length ≤ n
  · have he := _root_.Aux.M10PartD.env_ok_append_tail env1 env2 env1' env2' m l
      (n-env1.length) i hl (hh hn)
    simpa only [Nat.add_sub_of_le hn] using he
  · apply env_ok.localVar
    · simp only [LENGTH]; omega
    · exact el env1 env2 env1' env2' hr n (by omega)
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega

/- HOL4: (LENGTH env2 = LENGTH env1) /\ LENGTH env1 <= n /\ l1 = LENGTH env1 /\
   env_ok m l i env1' env2' (n - l1) ==>
   env_ok m (l + l1) i (env1 ++ env1') (env2 ++ env2') n -/
theorem env_ok_EXTEND_IGNORE (env1 env2 env1' env2' : List v) (l1 n m l : Nat) (i : spt Nat) :
    (LENGTH env2 = LENGTH env1) ∧ LENGTH env1 ≤ n ∧ l1 = LENGTH env1 ∧
       env_ok m l i env1' env2' (n - l1) →
       env_ok m (l + l1) i (env1 ++ env1') (env2 ++ env2') n := by
  rintro ⟨hl, hn, rfl, hh⟩
  have he := _root_.Aux.M10PartD.env_ok_append_tail env1 env2 env1' env2' m l
    (n - env1.length) i hl.symm hh
  simpa only [LENGTH, Nat.add_sub_of_le hn] using he

/- HOL4: state_rel s t ⇒ s.max_app = t.max_app -/
theorem state_rel_max_app {κ φ : Type} (s t : state κ φ) :
    state_rel s t → s.max_app = t.max_app := by
  intro h
  exact h.2.2.1

/- HOL4: MAP FST (clos_annotate$compile p) = MAP FST p -/
theorem MAP_FST_compile {α β : Type} (p : List (α × Nat × exp × β)) :
    MAP Prod.fst (compile p) = MAP Prod.fst p := by
  simp [compile, List.map_map]

/- HOL4: REVERSE (clos_annotate$compile ls) = compile (REVERSE ls) -/
theorem REVERSE_compile {α β : Type} (ls : List (α × Nat × exp × β)) :
    REVERSE (compile ls) = compile (REVERSE ls) := by
  simp [compile, REVERSE, List.map_reverse]

/- HOL4: clos_annotate$compile ls =
    MAP (λ(n,y). (n,(λ(args,e,md). (args, HD (annotate args [e]), md)) y)) ls -/
theorem compile_eta {α β : Type} (ls : List (α × Nat × exp × β)) :
    compile ls = MAP (fun (n,y) => (n,(fun (args,e,md) => (args,HD (annotate args [e]),md)) y)) ls := by
  rfl

/- HOL4: ALOOKUP (clos_annotate$compile ls) =
    OPTION_MAP (λ(args,e,md). (args, HD (annotate args [e]), md))
      o (ALOOKUP ls) -/
theorem ALOOKUP_compile {α β : Type} (ls : List (α × Nat × exp × β)) :
    ALOOKUP (compile ls) = OPTION_MAP (fun (args,e,md) => (args,HD (annotate args [e]),md)) ∘ ALOOKUP ls := by
  funext n
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨l,a,e,md⟩
    by_cases h : l = n <;> simp [compile, ALOOKUP, h, Function.comp_apply, OPTION_MAP] at ih ⊢
    exact ih

/- HOL4: ALOOKUP (REVERSE (clos_annotate$compile ls)) =
    OPTION_MAP (λ(args,e,md). (args, HD (annotate args [e]), md))
      o (ALOOKUP (REVERSE ls)) -/
theorem ALOOKUP_REVERSE_compile {α β : Type} (ls : List (α × Nat × exp × β)) :
    ALOOKUP (REVERSE (compile ls)) = OPTION_MAP (fun (args,e,md) => (args,HD (annotate args [e]),md)) ∘ ALOOKUP (REVERSE ls) := by
  rw [REVERSE_compile, ALOOKUP_compile]

/- HOL4: clos_annotate$compile (p1 ++ p2) = compile p1 ++ compile p2 -/
theorem compile_append {α β : Type} (p1 p2 : List (α × Nat × exp × β)) :
    compile (p1 ++ p2) = compile p1 ++ compile p2 := by
  exact List.map_append

/- HOL4: !xs ys.  LIST_REL v_rel xs ys ==> v_rel (list_to_v xs) (list_to_v ys) -/
theorem list_to_v_v_rel :
    ∀xs ys, LIST_REL v_rel xs ys → v_rel (list_to_v xs) (list_to_v ys) := by
  intro xs ys hr
  have hv := _root_.Aux.M10PartD.annotate_simple_val_rel
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [list_to_v]
      exact (hv.2.1 _ _ _).mpr ⟨[], rfl, trivial⟩
    | cons y ys => cases hr
  | cons x xs ih =>
    cases ys with
    | nil => cases hr
    | cons y ys =>
      simp only [list_to_v]
      exact (hv.2.1 _ _ _).mpr ⟨_, rfl, hr.1, ih _ hr.2, trivial⟩

/- HOL4: !h h'.
      v_rel h h' ==>
      (v_to_list h = NONE /\
       v_to_list h' = NONE) \/
      ?x x'. (v_to_list h = SOME x) /\
             (v_to_list h' = SOME x') /\
             EVERY2 v_rel x x' -/
theorem v_to_list :
    ∀h h',
          v_rel h h' →
          (closSem.v_to_list h = none ∧
           closSem.v_to_list h' = none) ∨
          ∃x x', (closSem.v_to_list h = some x) ∧
                 (closSem.v_to_list h' = some x') ∧
                 LIST_REL v_rel x x' := by
  intro x y hr
  have hv := _root_.Aux.M10PartD.annotate_simple_val_rel
  cases hy : closSem.v_to_list y with
  | none => exact Or.inl ⟨closProps.v_to_list_NONE hv y x ⟨hr, hy⟩, rfl⟩
  | some ys =>
    obtain ⟨xs, rel, hx⟩ := closProps.v_to_list_SOME hv y ys x ⟨hr, hy⟩
    exact Or.inr ⟨xs, ys, hx, rfl, rel⟩

/- HOL4: state_rel s t ∧ LIST_REL v_rel xs ys ⇒
    case do_app opp xs s of
      Rval (x,s1) =>
        ∃y t1. v_rel x y ∧ state_rel s1 t1 ∧ do_app opp ys t = Rval (y,t1)
    | Rerr err1 =>
        ∃err2. do_app opp ys t = Rerr err2 ∧ exc_rel v_rel err1 err2 -/
theorem do_app_lemma {κ φ : Type} (s t : state κ φ) (xs ys : List v) (opp : op) :
    state_rel s t ∧ LIST_REL v_rel xs ys →
        match do_app opp xs s with
        | semanticPrimitives.Rval (x,s1) =>
            ∃y t1, v_rel x y ∧ state_rel s1 t1 ∧ do_app opp ys t = semanticPrimitives.Rval (y,t1)
        | semanticPrimitives.Rerr err1 =>
            ∃err2, do_app opp ys t = semanticPrimitives.Rerr err2 ∧ semanticPrimitivesProps.exc_rel v_rel err1 err2 := by
  intro h
  have hh := closProps.simple_val_rel_do_app (opp := opp)
    ⟨_root_.Aux.M10PartD.annotate_simple_val_rel, _root_.Aux.M10PartD.annotate_simple_state_rel⟩ h
  rcases he : do_app opp xs s with ⟨⟨x,u⟩⟩ | err <;> simpa [he] using hh

/- HOL4: state_rel s1 t1 /\ EVERY2 v_rel xs ys /\
   (do_app op xs s1 = Rval (v,s2)) ==>
   ?w t2. (do_app op ys t1 = Rval (w,t2)) /\
          v_rel v w /\ state_rel s2 t2 -/
theorem do_app_thm {κ φ : Type} (s1 t1 s2 : state κ φ) (xs ys : List v) (op : op) (v : v) :
    state_rel s1 t1 ∧ LIST_REL v_rel xs ys ∧
       (do_app op xs s1 = semanticPrimitives.Rval (v,s2)) →
       ∃w t2, (do_app op ys t1 = semanticPrimitives.Rval (w,t2)) ∧
              v_rel v w ∧ state_rel s2 t2 := by
  rintro ⟨hs, hv, he⟩
  have hh := do_app_lemma s1 t1 xs ys op ⟨hs, hv⟩
  rw [he] at hh
  rcases hh with ⟨w, t2, hr, ht, he'⟩
  exact ⟨w, t2, he', hr, ht⟩

/- HOL4: (v_rel x (Number i) <=> (x = Number i)) /\
    (v_rel (Number i) x <=> (x = Number i)) /\
    (v_rel (ByteVector ws) x <=> (x = ByteVector ws)) /\
    (v_rel x (Word64 w) <=> (x = Word64 w)) /\
    (v_rel (Word64 w) x <=> (x = Word64 w)) -/
theorem v_rel_Number (x : v) (i : Int) (ws : List word8) (w : word64) :
    (v_rel x (Number i) ↔ (x = Number i)) ∧
        (v_rel (Number i) x ↔ (x = Number i)) ∧
        (v_rel (ByteVector ws) x ↔ (x = ByteVector ws)) ∧
        (v_rel x (Word64 w) ↔ (x = Word64 w)) ∧
        (v_rel (Word64 w) x ↔ (x = Word64 w)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals constructor
  all_goals first
    | (intro h; cases h; rfl)
    | (rintro rfl; constructor)

/- HOL4: state_rel s1 t1 /\ EVERY2 v_rel xs ys /\
   do_app op xs s1 = Rerr err /\ (err <> Rabort Rtype_error) ==>
     ?w. do_app op ys t1 = Rerr w /\
          exc_rel v_rel err w -/
theorem do_app_err_thm {κ φ : Type} (s1 t1 : state κ φ) (xs ys : List v) (op : op) (err : semanticPrimitives.error_result v) :
    state_rel s1 t1 ∧ LIST_REL v_rel xs ys ∧
       do_app op xs s1 = semanticPrimitives.Rerr err ∧ (err ≠ semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
         ∃w, do_app op ys t1 = semanticPrimitives.Rerr w ∧
              semanticPrimitivesProps.exc_rel v_rel err w := by
  rintro ⟨hs, hv, he, _⟩
  have hh := do_app_lemma s1 t1 xs ys op ⟨hs, hv⟩
  rwa [he] at hh

/- HOL4: v_rel x y ==> (v_to_mlstring x) = (v_to_mlstring y) -/
theorem v_to_mlstring (x y : v) :
    v_rel x y → closSem.v_to_mlstring x = closSem.v_to_mlstring y := by
  intro h
  cases h <;> rfl

/- HOL4: v_rel x y ==> (v_to_words x) = (v_to_words y) -/
theorem v_to_words (x y : v) :
    v_rel x y → closSem.v_to_words x = closSem.v_to_words y := by
  intro h
  exact closProps.simple_val_rel_v_to_words x y ⟨_root_.Aux.M10PartD.annotate_simple_val_rel, h⟩

/- HOL4: state_rel s1 t1 /\ LIST_REL v_rel xs ys /\
  do_install xs s1 = (res1,s2) /\
  do_install ys t1 = (res2,t2)
  ==>
  result_rel (λe1 e2. e2 = (annotate 0 e1)) (=) res1 res2 /\
  state_rel s2 t2 -/
theorem do_install_thm {κ φ : Type} (s1 t1 s2 t2 : state κ φ) (xs ys : List v) (res1 res2 : semanticPrimitives.result (List exp) v) :
    state_rel s1 t1 ∧ LIST_REL v_rel xs ys ∧ do_install xs s1 = (res1,s2) ∧ do_install ys t1 = (res2,t2) →
      semanticPrimitivesProps.result_rel (fun e1 e2 => e2 = annotate 0 e1) Eq res1 res2 ∧ state_rel s2 t2 := by
  rintro ⟨hs,hl,h1,h2⟩
  let trans : Nat × exp × metadata → Nat × exp × metadata :=
    fun (a,c,md) => (a,HD (annotate a [c]),md)
  have lookup (q : Nat) : FLOOKUP t1.code q = (FLOOKUP s1.code q).map trans := by
    cases he : FLOOKUP s1.code q with
    | none =>
      have hd := congrFun hs.2.2.2.2.2.2.2.2.1 q
      cases ht : FLOOKUP t1.code q <;> simp_all [FDOM,FLOOKUP]
    | some p =>
      rcases p with ⟨a,c,md⟩
      obtain ⟨d,hd,ht⟩ := hs.2.2.2.2.2.2.2.2.2.1 q a c md he
      have hd' : d = HD (annotate a [c]) := by rw [annotate,hd]; rfl
      simp [ht,hd',trans]
  have updated (aux : List (Nat × Nat × exp × metadata)) : state_rel
      { s1 with
        code := FUPDATE_LIST s1.code aux
        compile_oracle := misc.shift_seq 1 s1.compile_oracle
        ptr_eq_oracle := misc.shift_seq 1 s1.ptr_eq_oracle
        clock := s1.clock - 1 }
      { t1 with
        code := FUPDATE_LIST t1.code (compile aux)
        compile_oracle := misc.shift_seq 1 t1.compile_oracle
        ptr_eq_oracle := misc.shift_seq 1 t1.ptr_eq_oracle
        clock := t1.clock - 1 } := by
    have hm := _root_.Aux.M10PartD.fupdate_list_map_lookup trans aux s1.code t1.code lookup
    change ∀q, FLOOKUP (FUPDATE_LIST t1.code (compile aux)) q =
      (FLOOKUP (FUPDATE_LIST s1.code aux) q).map trans at hm
    rcases hs with ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    refine ⟨congrArg (fun n => n-1) a,b,c,?_,e,f,g,h,?_,?_,?_⟩
    · rw [d]; rfl
    · exact _root_.Aux.M10PartD.fdom_of_lookup_map trans _ _ hm
    · intro q ar c md he
      refine ⟨HD (annotate ar [c]),rfl,?_⟩
      simp [hm q,he,trans]
    · rw [k]
  have ne (es : List exp) : annotate 0 es = [] ↔ es = [] := by
    have hlen : (annotate 0 es).length = es.length := by
      rw [(annotate_sing_eq 0 (closLang.Var .None 0) es).2]
      induction es with
      | nil => rfl
      | cons e es ih => exact congrArg Nat.succ ih
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hlen]
  rcases xs with _|⟨x,_|⟨z,_|⟨_,_⟩⟩⟩ <;>
    rcases ys with _|⟨y,_|⟨w,_|⟨_,_⟩⟩⟩ <;>
    simp only [LIST_REL] at hl <;> try (simp at hl; done)
  all_goals try { simp only [do_install] at h1 h2; cases h1; cases h2; exact ⟨rfl,hs⟩ }
  have hv1 := closProps.simple_val_rel_v_to_mlstring
    ⟨_root_.Aux.M10PartD.annotate_simple_val_rel,hl.1⟩
  have hv2 := closProps.simple_val_rel_v_to_words _ _
    ⟨_root_.Aux.M10PartD.annotate_simple_val_rel,hl.2.1⟩
  have hco := hs.2.2.2.1
  have hcc := hs.2.2.2.2.1
  have hdom := hs.2.2.2.2.2.2.2.2.1
  have hclock := hs.1
  simp only [do_install,hv1,hv2,hco,hcc,Function.comp_apply,pure_co,PAIR_MAP,I,
    compile_inc,pure_cc,MAP_FST_compile,← hdom,← hclock,misc.shift_seq] at h1 h2
  cases hb : closSem.v_to_mlstring y <;> cases hw : closSem.v_to_words w <;>
    simp only [hb,hw] at h1 h2 <;>
    try { simp only [Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl,rfl⟩
          rcases h2 with ⟨rfl,rfl⟩
          exact ⟨rfl,hs⟩ }
  rename_i bytesIn dataIn
  try dsimp only at h1 h2
  try simp only [ne] at h2
  split at h1 <;> rename_i htest
  · rw [if_pos htest] at h2
    cases he : t1.compile (s1.compile_oracle 0).1
        (annotate 0 (s1.compile_oracle 0).2.1,compile (s1.compile_oracle 0).2.2) with
    | none =>
      simp only [he,Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl,rfl⟩
      rcases h2 with ⟨rfl,rfl⟩
      exact ⟨rfl,hs⟩
    | some p =>
      rcases p with ⟨bytes,data,cfg⟩
      simp only [he] at h1 h2
      split at h1 <;> rename_i htest'
      · have ht := htest'
        have hn : annotate 0 (s1.compile_oracle 0).2.1 ≠ [] :=
          fun h => ht.2.2.2 ((ne _).mp h)
        rw [if_pos ⟨ht.1,ht.2.1,ht.2.2.1,hn⟩] at h2
        split at h1 <;> rename_i hz
        · rw [if_pos hz] at h2
          cases h1; cases h2
          refine ⟨rfl,?_⟩
          simpa only [hcc,hco,pure_co,← hclock] using updated (s1.compile_oracle 0).2.2
        · rw [if_neg hz] at h2
          cases h1; cases h2
          refine ⟨rfl,?_⟩
          simpa only [hcc,hco,pure_co,← hclock] using updated (s1.compile_oracle 0).2.2
      · have hn : ¬ (bytesIn = bytes ∧ dataIn = data ∧
            (s1.compile_oracle (0+1)).1 = cfg ∧ annotate 0 (s1.compile_oracle 0).2.1 ≠ []) := by
          intro ht
          exact htest' ⟨ht.1,ht.2.1,ht.2.2.1,fun h => ht.2.2.2 ((ne _).mpr h)⟩
        rw [if_neg hn] at h2
        cases h1; cases h2
        exact ⟨rfl,hs⟩
  · rw [if_neg htest] at h2
    cases h1; cases h2
    exact ⟨rfl,hs⟩

/- HOL4: !y n k. n < LENGTH y /\ ALL_DISTINCT y ==>
            (lookup (EL n y) (shifted_env k y) = SOME (k + n)) -/
theorem lookup_EL_shifted_env :
    ∀y n k, n < LENGTH y ∧ ALL_DISTINCT y →
                (sptree.lookup (EL n y) (shifted_env k y) = some (k + n)) := by
  have mem (xs : List Nat) (n : Nat) (h : n < LENGTH xs) : EL n xs ∈ xs := by
    induction xs generalizing n with
    | nil => simp [LENGTH] at h
    | cons x xs ih =>
      cases n with
      | zero => exact List.mem_cons_self
      | succ n => exact List.mem_cons_of_mem x (ih n (by simpa [LENGTH] using h))
  intro ys
  induction ys with
  | nil => simp [LENGTH]
  | cons y ys ih =>
    intro n k ⟨hn, hd⟩
    cases n with
    | zero => simp [EL, HD, shifted_env, _root_.Aux.lookup_insert]
    | succ n =>
      have hn' : n < LENGTH ys := by simpa [LENGTH] using hn
      have hne : EL n ys ≠ y := by
        intro he
        exact hd.1 (he ▸ mem ys n hn')
      simpa [EL, TL, shifted_env, _root_.Aux.lookup_insert, hne, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih n (k+1) ⟨hn', hd.2⟩

/- HOL4: env_ok m l i env env2 k /\ MEM k live /\ ALL_DISTINCT live /\
    (lookup_vars (MAP (get_var m l i) (FILTER (\n. n < m + l) live)) env2 =
      SOME x) ==>
    env_ok (m + l) 0 (shifted_env 0 (FILTER (\n. n < m + l) live)) env x k -/
theorem env_ok_shifted_env (m l : Nat) (i : spt Nat) (env env2 : List v) (k : Nat) (live : List Nat) (x : List v) :
    env_ok m l i env env2 k ∧ MEM k live ∧ ALL_DISTINCT live ∧
        (misc.lookup_vars (MAP (get_var m l i) (FILTER (fun n => n < m + l) live)) env2 =
          some x) →
        env_ok (m + l) 0 (shifted_env 0 (FILTER (fun n => n < m + l) live)) env x k := by
  rintro ⟨hr,hm,hd,he⟩
  by_cases hk : k < m+l
  · have filt (p : Nat → Prop) (xs : List Nat) (k : Nat) :
        MEM k (FILTER p xs) ↔ MEM k xs ∧ p k := by
      induction xs with
      | nil => simp [FILTER,MEM]
      | cons a xs ih => by_cases h : p a <;> simp [FILTER,h,MEM,ih,and_or_left,or_and_right] <;> grind
    have dist (p : Nat → Prop) (xs : List Nat) :
        ALL_DISTINCT xs → ALL_DISTINCT (FILTER p xs) := by
      induction xs with
      | nil => simp [FILTER,ALL_DISTINCT]
      | cons a xs ih =>
        rintro ⟨hn,hd⟩
        by_cases h : p a
        · simp only [FILTER,if_pos h,ALL_DISTINCT]
          exact ⟨fun hm => hn ((filt p xs a).mp hm).1,ih hd⟩
        · simpa only [FILTER,if_neg h] using ih hd
    have mem := (filt (fun n => n < m+l) live k).mpr ⟨hm,hk⟩
    obtain ⟨j,_,hj,hjv⟩ := misc.find_index_MEM _ k 0 mem
    have hjmap : EL j (MAP (get_var m l i) (FILTER (fun n => n < m+l) live)) = get_var m l i k := by
      have mapel : ∀ (xs : List Nat) (j : Nat), j < LENGTH xs →
          EL j (MAP (get_var m l i) xs) = get_var m l i (EL j xs) := by
        intro xs
        induction xs with
        | nil => simp [LENGTH]
        | cons a xs ih =>
          intro j hj
          cases j with
          | zero => rfl
          | succ j => exact ih j (by simpa [LENGTH] using hj)
      rw [mapel _ _ hj,hjv]
    have hjmapbound : j < LENGTH (MAP (get_var m l i) (FILTER (fun n => n < m+l) live)) := by
      simpa [MAP,LENGTH] using hj
    have hlook := closProps.lookup_vars_MEM ⟨he,hjmapbound⟩
    rw [hjmap] at hlook
    have hxlen := closProps.lookup_vars_SOME _ _ _ he
    have hjx : j < x.length := by simpa [LENGTH,← hxlen] using hjmapbound
    have hkey := lookup_EL_shifted_env _ j 0 ⟨hj,dist _ _ hd⟩
    rw [hjv] at hkey
    have hrel : k < env.length ∧ v_rel (EL k env) (EL (get_var m l i k) env2) := by
      cases hr with
      | outside _ _ _ hn => omega
      | localVar _ _ hkl hv hlen _ =>
        exact ⟨hlen,by simpa [get_var,hkl] using hv⟩
      | freeVar hlo hhi hkey hlen hlen' hv =>
        exact ⟨hlen,by simpa [get_var,Nat.not_lt.mpr hlo,misc.zlookup,hkey] using hv⟩
    apply env_ok.freeVar (j := j) (Nat.zero_le _) (by omega)
    · simpa using hkey
    · exact hrel.1
    · simpa using hjx
    · simpa only [Nat.zero_add,hlook.2] using hrel.2
  · exact env_ok.outside _ _ _ (by omega)

/- HOL4: !fns index.
     index < LENGTH fns ==>
     ([EL index (shift (FST (alt_free fns)) l m i)] =
      (shift (FST (alt_free [EL index fns])) l m i)) -/
theorem EL_shift_alt_free (l m : Nat) (i : spt Nat) :
    ∀fns index,
         index < LENGTH fns →
         ([EL index (clos_annotate.shift (Prod.fst (alt_free fns)) l m i)] =
          (clos_annotate.shift (Prod.fst (alt_free [EL index fns])) l m i)) := by
  have ha (es : List exp) : (alt_free es).1 = es.map (fun e => (alt_free_sing e).1) := by
    rw [alt_free_sing_eq.2.1]
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases he : alt_free_sing e
      simp_all [alt_free_list]
  have hs (es : List exp) : clos_annotate.shift es l m i = es.map (fun e => shift_sing e l m i) := by
    rw [shift_sing_eq.2.1]
    induction es <;> simp_all [shift_list]
  have he (es : List exp) (f : exp → exp) (n : Nat) (hn : n < LENGTH es) :
      EL n (es.map f) = f (EL n es) := by
    induction es generalizing n with
    | nil => simp [LENGTH] at hn
    | cons e es ih =>
      cases n with
      | zero => rfl
      | succ n => exact ih n (by simpa [LENGTH] using hn)
  intro es n hn
  rw [ha, hs, ha, hs]
  simp only [List.map_map, List.map_cons, List.map_nil]
  rw [he es _ n hn]
  rfl

/- HOL4: !ys aux l.
      FOLDR (λ(x,l) (ts,alt_frees). (x::ts,mk_Union l alt_frees)) (aux,l) ys =
      (MAP FST ys ++ aux, FOLDR mk_Union l (MAP SND ys)) -/
theorem FOLDR_mk_Union {α : Type} :
    ∀ (ys : List (α × db_vars.db_var_set)) aux l,
          FOLDR (fun (x,l) (ts,alt_frees) => (x::ts,db_vars.mk_Union l alt_frees)) (aux,l) ys =
          (MAP Prod.fst ys ++ aux, FOLDR db_vars.mk_Union l (MAP Prod.snd ys)) := by
  intro ys
  induction ys with
  | nil => intros; rfl
  | cons p ps ih =>
    rcases p with ⟨x,d⟩
    intro aux l
    simp [FOLDR, ih]

/- HOL4: evaluate (shift (REPLICATE n (clos_annotate$const_0 v8)) m l i,env,t1) =
      (Rval (REPLICATE n (Number 0)),t1) -/
theorem evaluate_shift_REPLICATE_const_0 {κ φ : Type} (t1 : state κ φ) (n : Nat) (v8 : tra) (m l : Nat) (i : spt Nat) (env : List v) :
    evaluate (clos_annotate.shift (REPLICATE n (const_0 v8)) m l i,env,t1) = (semanticPrimitives.Rval (REPLICATE n (Number 0)),t1) := by
  have hs : ∀ n, clos_annotate.shift (REPLICATE n (const_0 v8)) m l i =
      REPLICATE n (const_0 v8) := by
    intro n
    rw [shift_sing_eq.2.1]
    induction n <;> simp_all [REPLICATE,shift_list,shift_sing,const_0]
  rw [hs]
  have h0 : evaluate ([const_0 v8],env,t1) = (semanticPrimitives.Rval [Number 0],t1) := by
    simp [const_0,closSem.evaluate_def,do_app,do_int_app,REVERSE]
  induction n with
  | zero => simp [REPLICATE,closSem.evaluate_def]
  | succ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      simp only [REPLICATE,closSem.evaluate_def.2.1,h0]
      simp only [REPLICATE] at ih
      rw [ih]
      rfl

/- HOL4: !n l2 x. clos_annotate$no_overlap n l2 /\ has_var x l2 ==> n <= x -/
theorem no_overlap_has_var_IMP :
    ∀n l2 x, clos_annotate.no_overlap n l2 ∧ db_vars.has_var x l2 → n ≤ x := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rintro l x ⟨hn,hx⟩
    simp only [no_overlap] at hn
    split at hn
    · contradiction
    · have hh := ih l x ⟨hn,hx⟩
      have : x ≠ n := by intro h; subst x; contradiction
      omega

/- HOL4: evaluate (xs,env,(s:('c,'ffi)closSem$state)) = (q,r) /\ EVERY pure xs /\
    q <> Rerr (Rabort Rtype_error) ==>
    ?vs. q = Rval vs /\ r = s /\ LENGTH vs = LENGTH xs -/
theorem evaluate_pure_IMP {κ φ : Type} (s r : state κ φ) (xs : List exp) (env : List v) (q : semanticPrimitives.result (List v) v) :
    evaluate (xs,env,s) = (q,r) ∧ EVERY closLang.pure xs ∧
        q ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
        ∃vs, q = semanticPrimitives.Rval vs ∧ r = s ∧ LENGTH vs = LENGTH xs := by
  rintro ⟨he,hp,hn⟩
  have hh := closProps.EVERY_pure_correct_second xs env s hp
  rw [he] at hh
  cases q with
  | Rval vs => exact ⟨vs,rfl,hh⟩
  | Rerr e =>
    cases e with
    | Rraise v => exact False.elim hh
    | Rabort a => exact False.elim (hn (congrArg (fun a => semanticPrimitives.Rerr (.Rabort a)) hh))

/- HOL4: (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧ OPTREL (ref_rel v_rel) r1 r2) ∧
  (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧ OPTREL (ref_rel v_rel) r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} (s1 s2 : state κ φ) (n : Nat) (r1 r2 : Option (ref v)) :
    (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 →
         ∃r2, FLOOKUP s2.refs n = r2 ∧ OPTREL (ref_rel v_rel) r1 r2) ∧
      (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 →
         ∃r1, FLOOKUP s1.refs n = r1 ∧ OPTREL (ref_rel v_rel) r1 r2) := by
  have rel (h : state_rel s1 s2) :=
    _root_.Aux.M10PartD.fmap_lookup_optrel (ref_rel v_rel) s1.refs s2.refs
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 n
  constructor
  · rintro ⟨h, he⟩
    exact ⟨_, rfl, he ▸ rel h⟩
  · rintro ⟨h, he⟩
    exact ⟨_, rfl, he ▸ rel h⟩

/- HOL4: state_rel s t ⇒ s.clock = t.clock -/
theorem state_rel_clocks_eqs {κ φ : Type} (s t : state κ φ) :
    state_rel s t → s.clock = t.clock := by
  intro h
  exact h.1

/- HOL4: state_rel s1 s2 ∧
  LIST_REL v_rel vs ys ⇒
    (update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
       ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} (s1 s2 : state κ φ) (vs ys : List v) (v : Prop) (ptr : Nat) (refs1 : fmap Nat (ref closSem.v)) :
    state_rel s1 s2 ∧
      LIST_REL v_rel vs ys →
        (update_thunk [RefPtr v ptr] s1.refs vs = some refs1 →
           ∃refs2, update_thunk [RefPtr v ptr] s2.refs ys = some refs2 ∧
                   state_rel {s1 with refs := refs1} {s2 with refs := refs2}) := by
  rintro ⟨hs,hl⟩ he
  have h := _root_.Aux.M10PartD.update_thunk_rel
    _root_.Aux.M10PartD.annotate_simple_val_rel _root_.Aux.M10PartD.annotate_simple_state_rel hs hl v ptr
  rw [he] at h
  cases hb : update_thunk [RefPtr v ptr] s2.refs ys <;> simp_all

end clos_annotateProof

namespace Aux.M10PartF
open HOL closLang closSem closProps clos_annotate clos_annotateProof db_vars
open semanticPrimitives (result Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)

/-! ### Transformation equations -/

abbrev Sh (x : exp) (m l : Nat) (i : num_map Nat) : exp := shift_sing (alt_free_sing x).1 m l i
abbrev Shl (xs : List exp) (m l : Nat) (i : num_map Nat) : List exp := shift_list (alt_free_list xs).1 m l i
abbrev FV1 (k : Nat) (x : exp) : Prop := has_var k (alt_free_sing x).2
abbrev FV (k : Nat) (xs : List exp) : Prop := has_var k (alt_free_list xs).2

theorem shl_cons (x : exp) (xs : List exp) (m l i) : Shl (x::xs) m l i = Sh x m l i :: Shl xs m l i := by
  simp [Shl,Sh,alt_free_list,shift_list]

theorem shl_nil (m l i) : Shl [] m l i = [] := by simp [Shl,alt_free_list,shift_list]

theorem shl_one (x : exp) (m l i) : Shl [x] m l i = [Sh x m l i] := by rw [shl_cons,shl_nil]

theorem afl_length (xs : List exp) : (alt_free_list xs).1.length = xs.length := by
  induction xs <;> simp_all [alt_free_list]

theorem shift_list_length (xs : List exp) (m l i) : (shift_list xs m l i).length = xs.length := by
  induction xs <;> simp_all [shift_list]

theorem fv_cons (k : Nat) (x : exp) (xs : List exp) : FV k (x::xs) ↔ FV1 k x ∨ FV k xs := by
  simp [FV,FV1,alt_free_list,has_var_mk_Union]

theorem fv_nil (k : Nat) : FV k [] ↔ False := by simp [FV,alt_free_list,has_var]

theorem fv_one (k : Nat) (x : exp) : FV k [x] ↔ FV1 k x := by rw [fv_cons,fv_nil,or_false]

theorem alt_fv_FV (k : Nat) (xs : List exp) : alt_fv k xs ↔ FV k xs := by
  unfold alt_fv; rw [alt_free_sing_eq.2.1]

theorem shift_Shl (xs : List exp) (m l i) : clos_annotate.shift (alt_free xs).1 m l i = Shl xs m l i := by
  rw [shift_sing_eq.2.1,alt_free_sing_eq.2.1]

theorem fv_genlet (k : Nat) (t : backend_common.tra) (xs : List exp) (y : exp) :
    FV1 k (.Let t xs y) ↔
      if no_overlap xs.length (alt_free_sing y).2 ∧ EVERY closLang.pure xs then FV1 (k+xs.length) y
      else FV k xs ∨ FV1 (k+xs.length) y := by
  simp only [FV1,FV,alt_free_sing]
  split <;> simp [has_var,has_var_mk_Union]

theorem sh_let (t : backend_common.tra) (xs : List exp) (y : exp) (m l i) :
    Sh (.Let t xs y) m l i =
      if no_overlap xs.length (alt_free_sing y).2 ∧ EVERY closLang.pure xs then
        .Let t (clos_annotate.shift (REPLICATE xs.length (const_0 t)) m l i) (Sh y m (l+xs.length) i)
      else .Let t (Shl xs m l i) (Sh y m (l+xs.length) i) := by
  simp only [Sh,Shl,alt_free_sing]
  split
  · simp only [shift_sing,shift_sing_eq.2.1,List.length_replicate]
    have : ∀ n (a : exp), REPLICATE n a = List.replicate n a := by
      intro n a; induction n <;> simp_all [REPLICATE,List.replicate_succ]
    rw [this]
  · simp only [shift_sing,afl_length]

theorem letrec_fv (len : Nat) (fs : List (Nat × exp)) (n : Nat) (c : exp) (h : (n,c) ∈ fs) (k : Nat)
    (hk : FV1 (k+(n+len)) c) : has_var k (list_mk_Union ((alt_free_letrec len fs).map Prod.snd)) := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    rcases f with ⟨a,x⟩
    simp only [alt_free_letrec,List.map_cons,list_mk_Union,has_var_mk_Union,has_var]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact Or.inl hk
    · exact Or.inr (ih h)

theorem letrec_length (len : Nat) (fs : List (Nat × exp)) : (alt_free_letrec len fs).length = fs.length := by
  induction fs with
  | nil => simp [alt_free_letrec]
  | cons f fs ih => rcases f with ⟨a,x⟩; simp [alt_free_letrec,ih]

theorem shift_letrec_length (len k : Nat) (i) (fs : List (Nat × exp)) : (shift_letrec len k i fs).length = fs.length := by
  induction fs with
  | nil => simp [shift_letrec]
  | cons f fs ih => rcases f with ⟨a,x⟩; simp [shift_letrec,ih]

theorem letrec_every (m len len' k : Nat) (i) (fs : List (Nat × exp)) :
    EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) (shift_letrec len' k i ((alt_free_letrec len fs).map Prod.fst)) ↔
    EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) fs := by
  induction fs with
  | nil => simp [alt_free_letrec,shift_letrec]
  | cons f fs ih => rcases f with ⟨a,x⟩; simp [alt_free_letrec,shift_letrec,EVERY,ih]

/-! ### Relations -/

theorem annot_vs {xs ys : List v} (h : LIST_REL v_rel xs ys) : clos_annotateProof.Aux.vs xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact clos_annotateProof.Aux.vs.nil
    | cons y ys => exact h.elim
  | cons x xs ih => cases ys with
    | nil => exact h.elim
    | cons y ys => exact clos_annotateProof.Aux.vs.cons h.1 (ih h.2)

theorem annot_vs' {xs ys : List v} (h : clos_annotateProof.Aux.vs xs ys) : LIST_REL v_rel xs ys := by
  induction xs generalizing ys with
  | nil => cases h; trivial
  | cons x xs ih => cases h with
    | cons hx hs => exact ⟨hx,ih hs⟩

theorem genlist_length {α : Type} (f : Nat → α) (n : Nat) : (GENLIST f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST,_root_.Aux.SNOC_eq]; simp [ih]

theorem env_ok_get {m l n : Nat} {i : num_map Nat} {env env' : List v} (h : env_ok m l i env env' n)
    (hl : env.length = m+l) (hn : n < env.length) :
    get_var m l i n < env'.length ∧ v_rel (EL n env) (EL (get_var m l i n) env') := by
  cases h with
  | outside _ _ _ h => omega
  | localVar _ _ hk hv _ hlen => simp only [get_var,if_pos hk]; exact ⟨hlen,hv⟩
  | freeVar h1 _ hk _ hlen hv =>
    simp only [get_var,if_neg (Nat.not_lt.mpr h1),misc.zlookup,hk]; exact ⟨hlen,hv⟩

theorem env_ext {m l n : Nat} {i : num_map Nat} {e1 e2 env env' : List v} (hr : LIST_REL v_rel e1 e2)
    (h : e1.length ≤ n → env_ok m l i env env' (n-e1.length)) :
    env_ok m (l+e1.length) i (e1++env) (e2++env') n :=
  env_ok_EXTEND e1 e2 env env' e1.length n m l i ⟨hr,rfl,h⟩

theorem filter_mem {α : Type} (P : α → Prop) (xs : List α) (k : α) : k ∈ FILTER P xs ↔ k ∈ xs ∧ P k := by
  induction xs with
  | nil => simp [FILTER]
  | cons a xs ih =>
    by_cases h : P a
    · simp only [FILTER,if_pos h,List.mem_cons,ih]
      constructor
      · rintro (rfl | h')
        · exact ⟨Or.inl rfl,h⟩
        · exact ⟨Or.inr h'.1,h'.2⟩
      · rintro ⟨rfl | h',h''⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h',h''⟩
    · simp only [FILTER,if_neg h,List.mem_cons,ih]
      constructor
      · rintro h'; exact ⟨Or.inr h'.1,h'.2⟩
      · rintro ⟨rfl | h',h''⟩
        · exact absurd h'' h
        · exact ⟨h',h''⟩

theorem lookup_vars_ok (ys : List Nat) (env : List v) (h : ∀ y ∈ ys, y < env.length) :
    ∃ x, misc.lookup_vars ys env = some x := by
  induction ys with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨x,hx⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨_,by rw [misc.lookup_vars,if_pos (h y (by simp)),hx]⟩

/-- The captured environment of a transformed closure exists and is related to the full one. -/
theorem live_ok {m l : Nat} {i : num_map Nat} {env env' : List v} (d : db_var_set)
    (hl : env.length = m+l) (h : ∀ k, has_var k d → env_ok m l i env env' k) :
    ∃ x, misc.lookup_vars ((FILTER (fun a => a < m+l) (vars_to_list d)).map (get_var m l i)) env' = some x ∧
      ∀ k, has_var k d → env_ok (m+l) 0 (shifted_env 0 (FILTER (fun a => a < m+l) (vars_to_list d))) env x k := by
  obtain ⟨x,hx⟩ := lookup_vars_ok ((FILTER (fun a => a < m+l) (vars_to_list d)).map (get_var m l i)) env' (by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1,h2⟩ := (filter_mem _ _ _).mp hk
    exact (env_ok_get (h k ((MEM_vars_to_list k d).mp h1)) hl (by omega)).1)
  refine ⟨x,hx,fun k hk => ?_⟩
  exact env_ok_shifted_env m l i env env' k (vars_to_list d) x
    ⟨h k hk,(MEM_vars_to_list k d).mpr hk,ALL_DISTINCT_vars_to_list d,hx⟩

/-- The syntactic invariant on code that may be run later. -/
def Inv {κ φ : Type} (s : state κ φ) : Prop :=
  (∀ k a c md, FLOOKUP s.code k = some (a,c,md) → every_Fn_vs_NONE [c]) ∧
  ∀ n, every_Fn_vs_NONE (s.compile_oracle n).2.1 ∧
    every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (s.compile_oracle n).2.2)

def ASR {κ φ : Type} (s t : state κ φ) : Prop := Inv s ∧ state_rel s t

theorem annot_good {κ φ : Type} : Good v_rel (ASR : state κ φ → state κ φ → Prop) where
  val := _root_.Aux.M10PartD.annotate_simple_val_rel
  st := by
    obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := _root_.Aux.M10PartD.annotate_simple_state_rel (κ := κ) (φ := φ)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun s t p h => a s t p ⟨h.1,h.2.2⟩
    · exact fun w t s p h => b w t s p ⟨h.1,h.2.2⟩
    · exact fun w t s p h => c w t s p ⟨h.1,h.2.2⟩
    · exact fun m x t s p h => d m x t s p ⟨h.1,h.2.2⟩
    · exact fun s t h => e s t h.2
    · exact fun x s t h => ⟨h.1,f x s t h.2⟩
    · exact fun x s t p h => ⟨h.1,g x s t p h.2⟩
    · exact fun s t p xs ys q => ⟨q.1.1,h s t p xs ys ⟨q.1.2,q.2⟩⟩
    · exact fun s t p m x w h => ⟨h.1.1,i s t p m x w ⟨h.1.2,h.2⟩⟩
    · exact fun s t xs ys h => ⟨h.1.1,j s t xs ys ⟨h.1.2,h.2⟩⟩
    · exact fun s t h => k s t h.2
    · exact fun s t p h => ⟨h.1,l s t p h.2⟩
  clock := fun s t h => h.2.1
  setClock := by
    rintro s t n ⟨hi,a,b,c,d,e,f,g,h,i,j,k⟩
    exact ⟨hi,rfl,b,c,d,e,f,g,h,i,j,k⟩

theorem fupdate_mem {α β : Type} (xs : List (α × β)) (f : fmap α β) (k : α) (b : β)
    (h : FLOOKUP (FUPDATE_LIST f xs) k = some b) : (k,b) ∈ xs ∨ FLOOKUP f k = some b := by
  induction xs generalizing f with
  | nil => exact Or.inr h
  | cons p xs ih =>
    rcases ih (FUPDATE f p) h with h | h
    · exact Or.inl (by simp [h])
    · by_cases hk : k = p.1
      · simp [FLOOKUP,FUPDATE,hk] at h
        left; rw [hk,← h]; simp
      · simp [FLOOKUP,FUPDATE,hk] at h
        exact Or.inr h

theorem install_spec {κ φ : Type} {vs : List v} {s s' : state κ φ} {r : result (List exp) v}
    (h : do_install vs s = (r,s')) :
    r = TyErr ∨ (s'.code = FUPDATE_LIST s.code (s.compile_oracle 0).2.2 ∧
      s'.compile_oracle = misc.shift_seq 1 s.compile_oracle ∧
      (r = Rerr (Rabort Rtimeout_error) ∨ r = Rval (s.compile_oracle 0).2.1 ∧ (s.compile_oracle 0).2.1 ≠ [])) := by
  unfold do_install at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (left; exact (Prod.mk.inj h).1.symm)
    | skip
  all_goals
    right
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    subst h2
    refine ⟨rfl,rfl,?_⟩
  · exact Or.inl h1.symm
  · rename_i hh _
    exact Or.inr ⟨h1.symm,hh.2.2.2⟩

theorem inv_install {κ φ : Type} {s s' : state κ φ} (h : Inv s)
    (h1 : s'.code = FUPDATE_LIST s.code (s.compile_oracle 0).2.2)
    (h2 : s'.compile_oracle = misc.shift_seq 1 s.compile_oracle) : Inv s' := by
  constructor
  · intro k a c md hk
    rw [h1] at hk
    rcases fupdate_mem _ _ _ _ hk with hk | hk
    · have hh := (h.2 0).2
      rw [every_Fn_vs_NONE_EVERY,_root_.Aux.M10PartD.every_iff] at hh
      exact hh c (List.mem_map.mpr ⟨_,hk,rfl⟩)
    · exact h.1 k a c md hk
  · intro n
    rw [h2]
    exact h.2 (n+1)

theorem annot_fs_length {l : Nat} {x y : List v} {cs ds : List (Nat × exp)}
    (h : clos_annotateProof.Aux.fs l x y cs ds) : cs.length = ds.length := by
  induction cs generalizing ds with
  | nil => cases h; rfl
  | cons c cs ih => cases h with
    | cons _ _ _ _ ht => simp [ih ht]

theorem annot_fs_el {l : Nat} {x y : List v} {cs ds : List (Nat × exp)}
    (h : clos_annotateProof.Aux.fs l x y cs ds) (n : Nat) (hn : n < cs.length) :
    ∃ i, (EL n ds).1 = (EL n cs).1 ∧ clos_annotate.shift (alt_free [(EL n cs).2]).1 x.length (l+(EL n cs).1) i = [(EL n ds).2] ∧
      (∀ k, alt_fv k [(EL n cs).2] ∧ (EL n cs).1 + l ≤ k → env_ok x.length 0 i x y (k-((EL n cs).1+l))) ∧
      every_Fn_vs_NONE [(EL n cs).2] := by
  induction cs generalizing ds n with
  | nil => simp at hn
  | cons c cs ih => cases h with
    | cons h1 h2 h3 h4 ht =>
      subst h4
      cases n with
      | zero => exact ⟨_,rfl,h1,h2,h3⟩
      | succ n => exact ih ht n (by simpa using hn)

/-- Related closures and arguments give related applications. -/
theorem annot_dest {f g : v} {as bs : List v} (mx : Nat) (loc : Option Nat) (hf : v_rel f g) (hl : LIST_REL v_rel as bs) :
    (dest_closure mx loc f as = none ∧ dest_closure mx loc g bs = none) ∨
    (∃ a b, dest_closure mx loc f as = some (.Partial_app a) ∧ dest_closure mx loc g bs = some (.Partial_app b) ∧ v_rel a b) ∨
    ∃ e env rest e' env' rest', dest_closure mx loc f as = some (.Full_app e env rest) ∧
      dest_closure mx loc g bs = some (.Full_app e' env' rest') ∧ LIST_REL v_rel rest rest' ∧
      ∃ m l i, env.length = m+l ∧ [e'] = Shl [e] m l i ∧ (∀ k, FV k [e] → env_ok m l i env env' k) ∧ every_Fn_vs_NONE [e] := by
  have hlen := _root_.Aux.M10PartD.list_rel_length hl
  have hr := _root_.Aux.M10PartD.list_rel_reverse hl
  cases hf with
  | @closure m i env env' vals vals' n c c' p hs he hev hm hv =>
    have hv' := annot_vs' hv
    have hxl := _root_.Aux.M10PartD.list_rel_length hv'
    simp only [dest_closure,LENGTH]
    rw [← hlen,← hxl]
    split
    · rename_i hc
      split
      · rename_i hz
        right; right
        have hpre := _root_.Aux.M10PartD.list_rel_append
          (_root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_take hr (n - vals.length))) hv'
        have hpl : ((as.reverse.take (n - vals.length)).reverse ++ vals).length = n := by
          simp only [List.length_append,List.length_reverse,List.length_take]; omega
        refine ⟨_,_,_,_,_,_,rfl,rfl,
          _root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_drop hr _),m,n,i,?_,?_,?_,hev⟩
        · rw [List.length_append,hpl,hm]; omega
        · rw [← hs,shift_Shl]
        · intro k hk
          have := env_ext (m := m) (l := 0) (n := k) (i := i) (env := env) (env' := env') hpre (by
            rw [hpl]
            exact fun hh => he k ⟨(alt_fv_FV _ _).mpr hk,hh⟩)
          rwa [hpl,Nat.zero_add] at this
      · right; left
        exact ⟨_,_,rfl,rfl,v_rel.closure _ hs he hev hm (annot_vs (_root_.Aux.M10PartD.list_rel_append hl hv'))⟩
    · left; exact ⟨rfl,rfl⟩
  | @recclosure cs cs' env env' vals vals' idx p hfs hv hi =>
    have hv' := annot_vs' hv
    have hxl := _root_.Aux.M10PartD.list_rel_length hv'
    have hfl := annot_fs_length hfs
    obtain ⟨i,h1,h2,h3,h4⟩ := annot_fs_el hfs idx hi
    simp only [dest_closure,LENGTH]
    rw [← hlen,← hxl,← hfl,h1]
    split
    · left; exact ⟨rfl,rfl⟩
    · rename_i hc
      simp only [not_or,Nat.not_le,Classical.not_not] at hc
      split
      · rename_i hz
        right; right
        have hrs : LIST_REL v_rel (GENLIST (Recclosure p [] env cs) cs.length) (GENLIST (Recclosure p [] env' cs') cs.length) :=
          _root_.Aux.M10PartD.list_rel_genlist _ _ _ fun j hj => v_rel.recclosure p hfs clos_annotateProof.Aux.vs.nil hj
        have hpre := _root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append
          (_root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_take hr ((EL idx cs).1 - vals.length))) hv') hrs
        have hpl : ((as.reverse.take ((EL idx cs).1 - vals.length)).reverse ++ vals ++
            GENLIST (Recclosure p [] env cs) cs.length).length = cs.length + (EL idx cs).1 := by
          simp only [List.length_append,List.length_reverse,List.length_take,genlist_length]; omega
        refine ⟨_,_,_,_,_,_,rfl,rfl,
          _root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_drop hr _),env.length,cs.length+(EL idx cs).1,i,?_,?_,?_,h4⟩
        · rw [List.length_append,hpl]; omega
        · rw [← h2,shift_Shl]
        · intro k hk
          have := env_ext (m := env.length) (l := 0) (n := k) (i := i) (env := env) (env' := env') hpre (by
            rw [hpl,Nat.add_comm cs.length]
            exact fun hh => h3 k ⟨(alt_fv_FV _ _).mpr hk,hh⟩)
          rwa [hpl,Nat.zero_add] at this
      · right; left
        exact ⟨_,_,rfl,rfl,v_rel.recclosure _ hfs (annot_vs (_root_.Aux.M10PartD.list_rel_append hl hv')) hi⟩
  | _ => left; exact ⟨rfl,rfl⟩

theorem annot_fns {len m : Nat} {i : num_map Nat} {env x : List v} (hm : env.length = m) (fs : List (Nat × exp))
    (h : ∀ n c, (n,c) ∈ fs → (∀ k, FV1 k c → n+len ≤ k → env_ok m 0 i env x (k-(n+len))) ∧ every_Fn_vs_NONE [c]) :
    clos_annotateProof.Aux.fs len env x fs (shift_letrec len m i ((alt_free_letrec len fs).map Prod.fst)) := by
  induction fs with
  | nil => simp only [alt_free_letrec,List.map_nil,shift_letrec]; exact clos_annotateProof.Aux.fs.nil _ _ _
  | cons f fs ih =>
    rcases f with ⟨n,c⟩
    simp only [alt_free_letrec,List.map_cons,shift_letrec]
    obtain ⟨h1,h2⟩ := h n c (by simp)
    refine clos_annotateProof.Aux.fs.cons (m := m) (i := i) ?_ ?_ h2 hm (ih fun n c hc => h n c (by simp [hc]))
    · rw [shift_Shl,shl_one,Nat.add_comm len n]
    · rintro k ⟨hk,hn⟩
      exact h1 k ((fv_one _ _).mp ((alt_fv_FV _ _).mp hk)) hn

abbrev ASim {κ φ : Type} (p q : result (List v) v × state κ φ) := Sim True v_rel ASR p q

def AP {κ φ : Type} (x : List exp × List v × state κ φ) : Prop :=
  ∀ env' t m l i, x.2.1.length = m+l → (∀ k, FV k x.1 → env_ok m l i x.2.1 env' k) → every_Fn_vs_NONE x.1 →
    ASR x.2.2 t → ASim (evaluate x) (evaluate (Shl x.1 m l i,env',t))

theorem AP.one {κ φ : Type} {x : exp} {env : List v} {s : state κ φ} (h : AP ([x],env,s)) :
    ∀ env' t m l i, env.length = m+l → (∀ k, FV1 k x → env_ok m l i env env' k) → every_Fn_vs_NONE [x] →
    ASR s t → ASim (evaluate ([x],env,s)) (evaluate ([Sh x m l i],env',t)) := by
  intro env' t m l i h1 h2 h3 h4
  have hh := h env' t m l i h1 (fun k hk => h2 k ((fv_one _ _).mp hk)) h3 h4
  rwa [shl_one] at hh

theorem AP.mk1 {κ φ : Type} {x : exp} {env : List v} {s : state κ φ}
    (h : ∀ env' t m l i, env.length = m+l → (∀ k, FV1 k x → env_ok m l i env env' k) → every_Fn_vs_NONE [x] →
    ASR s t → ASim (evaluate ([x],env,s)) (evaluate ([Sh x m l i],env',t))) : AP ([x],env,s) := by
  intro env' t m l i h1 h2 h3 h4
  dsimp only at *
  rw [shl_one]
  exact h env' t m l i h1 (fun k hk => h2 k ((fv_one _ _).mpr hk)) h3 h4

theorem is_none_iff {α : Type} (o : Option α) : IS_NONE o ↔ o = none := by cases o <;> simp [IS_NONE]

theorem annot_sim {κ φ : Type} :
    (∀ x : List exp × List v × state κ φ, AP x) ∧
    ∀ l f as (s : state κ φ), ∀ g bs t, v_rel f g → LIST_REL v_rel as bs → ASR s t →
      ASim (evaluate_app l f as s) (evaluate_app l g bs t) := by
  have G := annot_good (κ := κ) (φ := φ)
  apply evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s env' t m l i _ _ _ hs
    dsimp only
    rw [shl_nil]
    exact sim_nil hs
  · rintro x y xs env s ⟨ih2,ih1⟩ env' t m l i hlen hfv hev hs
    dsimp only at *
    rw [shl_cons]
    rw [every_Fn_vs_NONE] at hev
    exact sim_cons (ih1.one env' t m l i hlen (fun k hk => hfv k ((fv_cons _ _ _).mpr (Or.inl hk))) hev.1 hs)
      fun a b s' t' e1 _ hs' => ih2 _ _ _ ⟨e1,rfl⟩ env' t' m l i hlen (fun k hk => hfv k ((fv_cons _ _ _).mpr (Or.inr hk))) hev.2 hs'
  · intro k n env s
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    have he := hfv n (by simp [FV1,alt_free_sing,has_var])
    rw [show Sh (.Var k n) m l i = .Var k (get_var m l i n) by simp [Sh,alt_free_sing,shift_sing],
      evaluate_def.2.2.1,evaluate_def.2.2.1]
    split
    · rename_i hn
      obtain ⟨h1,h2⟩ := env_ok_get he hlen hn
      rw [if_pos h1]
      exact Sim.val1 h2 hs
    · exact Sim.tyerr trivial
  · rintro k x y z env s ⟨ih3,ih2,ih1⟩
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    have hf : ∀ j, (FV1 j x ∨ FV1 j y ∨ FV1 j z) → env_ok m l i env env' j := fun j hj => hfv j (by
      simpa [FV1,alt_free_sing,has_var_mk_Union] using hj)
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.If k x y z) m l i = .If k (Sh x m l i) (Sh y m l i) (Sh z m l i) by simp [Sh,alt_free_sing,shift_sing]]
    exact sim_if G (ih1.one env' t m l i hlen (fun j hj => hf j (Or.inl hj)) hev.1 hs)
      (fun a b s' t' e1 _ hs' h _ => (ih2 _ _ _ ⟨e1,rfl,h⟩).one env' t' m l i hlen (fun j hj => hf j (Or.inr (Or.inl hj))) hev.2.1 hs')
      (fun a b s' t' e1 _ hs' h _ h' _ => (ih3 _ _ _ ⟨e1,rfl,h,h'⟩).one env' t' m l i hlen (fun j hj => hf j (Or.inr (Or.inr hj))) hev.2.2 hs')
  · rintro k xs y env s ⟨ih2,ih1⟩
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    simp only [fv_genlet] at hfv
    rw [every_Fn_vs_NONE] at hev
    rw [sh_let]
    split
    · rename_i hc
      simp only [if_pos hc] at hfv
      rw [evaluate_def.2.2.2.2.1,evaluate_def.2.2.2.2.1,evaluate_shift_REPLICATE_const_0]
      rcases e : evaluate (xs,env,s) with ⟨r,s1⟩
      by_cases hr : r = TyErr
      · rw [hr]; exact Sim.tyerr trivial
      · obtain ⟨vs,rfl,rfl,hvs⟩ := evaluate_pure_IMP s s1 xs env r ⟨e,hc.2,hr⟩
        dsimp only
        have hrep : (REPLICATE xs.length (Number 0)).length = xs.length := by
          have : ∀ n (a : v), (REPLICATE n a).length = n := by intro n a; induction n <;> simp_all [REPLICATE]
          exact this _ _
        refine (ih2 _ _ _ ⟨e,rfl⟩).one _ t m (l+xs.length) i (by simp only [List.length_append,LENGTH] at *; omega) ?_ hev.1 hs
        intro j hj
        have hjn := no_overlap_has_var_IMP _ _ j ⟨hc.1,hj⟩
        refine env_ok_EXTEND_IGNORE vs _ env env' xs.length j m l i ⟨hrep.trans hvs.symm,by rw [hvs]; exact hjn,hvs.symm,?_⟩
        exact hfv _ (by rw [Nat.sub_add_cancel hjn]; exact hj)
    · rename_i hc
      simp only [if_neg hc] at hfv
      refine sim_let (ih1 env' t m l i hlen (fun j hj => hfv j (Or.inl hj)) hev.2 hs) fun vs ws s' t' e1 _ hv hs' => ?_
      have hvs : xs.length = vs.length := evaluate_IMP_LENGTH e1
      rw [hvs]
      refine (ih2 _ _ _ ⟨e1,rfl⟩).one _ t' m (l+vs.length) i (by simp only [List.length_append]; omega) ?_ hev.1 hs'
      intro j hj
      refine env_ext hv fun hjn => hfv _ (Or.inr ?_)
      rw [hvs,Nat.sub_add_cancel hjn]; exact hj
  · rintro k x env s ih
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.Raise k x) m l i = .Raise k (Sh x m l i) by simp [Sh,alt_free_sing,shift_sing]]
    exact sim_raise (ih.one env' t m l i hlen (fun j hj => hfv j (by simpa [FV1,alt_free_sing] using hj)) hev hs)
  · rintro k x y env s ⟨ih2,ih1⟩
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    have hf : ∀ j, (FV1 j x ∨ FV1 (j+1) y) → env_ok m l i env env' j := fun j hj => hfv j (by
      simpa [FV1,alt_free_sing,has_var_mk_Union,has_var] using hj)
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.Handle k x y) m l i = .Handle k (Sh x m l i) (Sh y m (l+1) i) by simp [Sh,alt_free_sing,shift_sing]]
    refine sim_handle (ih1.one env' t m l i hlen (fun j hj => hf j (Or.inl hj)) hev.1 hs) fun a b s' t' e1 _ hv hs' => ?_
    refine (ih2 _ _ _ _ ⟨e1,rfl,rfl⟩).one _ t' m (l+1) i (by simp only [List.length_cons]; omega) ?_ hev.2 hs'
    intro j hj
    refine env_ext (e1 := [a]) (e2 := [b]) ⟨hv,trivial⟩ fun hjn => hf _ (Or.inr ?_)
    simp only [List.length_cons,List.length_nil,Nat.zero_add] at hjn ⊢
    rw [Nat.sub_add_cancel hjn]; exact hj
  · rintro k o xs env s ⟨ihI,ihT,ih1⟩
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.Op k o xs) m l i = .Op k o (Shl xs m l i) by simp [Sh,Shl,alt_free_sing,shift_sing]]
    refine sim_op G (ih1 env' t m l i hlen (fun j hj => hfv j (by simpa [FV1,alt_free_sing] using hj)) hev hs) ?_ ?_
    · intro vs ws s' t' e1 _ hv hs' ho
      rcases d1 : do_install (REVERSE vs) s' with ⟨r1,u⟩
      rcases d2 : do_install (REVERSE ws) t' with ⟨r2,w⟩
      obtain ⟨hr,hu⟩ := do_install_thm s' t' u w _ _ r1 r2 ⟨hs'.2,_root_.Aux.M10PartD.list_rel_reverse hv,d1,d2⟩
      rcases install_spec d1 with rfl | ⟨hc,hor,hh⟩
      · exact Or.inl ⟨trivial,_,rfl⟩
      · have hi := inv_install hs'.1 hc hor
        rcases hh with rfl | ⟨rfl,hne⟩
        · cases r2 with
          | Rval fs => exact hr.elim
          | Rerr f => exact Or.inr (Or.inl ⟨_,_,_,_,rfl,rfl,by cases f <;> simp_all [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel],hi,hu⟩)
        · cases r2 with
          | Rerr f => exact hr.elim
          | Rval fs =>
            refine Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,hne,?_⟩)
            have hfs : fs = Shl (s'.compile_oracle 0).2.1 0 0 LN := by
              rw [show fs = annotate 0 (s'.compile_oracle 0).2.1 from hr,annotate,shift_Shl]
            rw [hfs]
            exact ihI _ _ _ _ _ _ ⟨e1,rfl,ho,d1,rfl⟩ [] w 0 0 LN rfl (fun j _ => env_ok.outside _ _ _ (Nat.zero_le _)) (hs'.1.2 0).1 ⟨hi,hu⟩
    · intro vs ws s' t' a b e1 _ hv hs' ho d1 _ hab
      have hh := ihT _ _ _ _ _ ⟨e1,rfl,by rw [ho]; simp,ho,d1,rfl⟩ [b] t' 0 1 LN rfl (fun j _ => ?_)
        (by simp [AppUnit,every_Fn_vs_NONE]) hs'
      · have he : Shl [AppUnit (.Var .None 0)] 0 1 LN = [AppUnit (.Var .None 0)] := by
          simp [Shl,AppUnit,alt_free_list,alt_free_sing,shift_list,shift_sing,get_var]
        rw [he] at hh
        exact hh
      · by_cases hj : j < 1
        · have : j = 0 := by omega
          subst this
          exact env_ok.localVar _ _ hj hab (by simp) (by simp)
        · exact env_ok.outside _ _ _ (by omega)
  · intro nm loc ns n e env s
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    rw [every_Fn_vs_NONE,is_none_iff] at hev
    obtain ⟨rfl,hev⟩ := hev
    have hf : ∀ j, has_var j (.Shift n (alt_free_sing e).2) → env_ok m l i env env' j := fun j hj => hfv j (by
      simpa [FV1,alt_free_sing] using hj)
    obtain ⟨x,hx,hok⟩ := live_ok _ hlen hf
    rw [show Sh (.Fn nm loc none n e) m l i =
      .Fn nm loc (some ((FILTER (fun a => a < m+l) (vars_to_list (.Shift n (alt_free_sing e).2))).map (get_var m l i))) n
        (Sh e (m+l) n (shifted_env 0 (FILTER (fun a => a < m+l) (vars_to_list (.Shift n (alt_free_sing e).2)))))
      by simp [Sh,alt_free_sing,shift_sing]]
    rw [evaluate_def.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.1]
    have hm : s.max_app = t.max_app := hs.2.2.2.1
    rw [← hm]
    split
    · dsimp only
      rw [hx]
      refine Sim.val1 (v_rel.closure (m := m+l) loc ((shift_Shl _ _ _ _).trans (shl_one _ _ _ _)) ?_ hev hlen clos_annotateProof.Aux.vs.nil) hs
      rintro k ⟨hk,hn⟩
      apply hok
      have := (fv_one _ _).mp ((alt_fv_FV _ _).mp hk)
      simp only [has_var]
      rw [Nat.sub_add_cancel hn]; exact this
    · exact Sim.tyerr trivial
  · intro nm loc ns fs e env s ih
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    rw [every_Fn_vs_NONE,is_none_iff] at hev
    obtain ⟨rfl,hevf,hev⟩ := hev
    let d := list_mk_Union ((alt_free_letrec fs.length fs).map Prod.snd)
    have hf : ∀ j, (has_var j d ∨ FV1 (j+fs.length) e) → env_ok m l i env env' j := fun j hj => hfv j (by
      simpa [FV1,alt_free_sing,has_var_mk_Union,has_var] using hj)
    obtain ⟨x,hx,hok⟩ := live_ok d hlen (fun j hj => hf j (Or.inl hj))
    let live := FILTER (fun a => a < m+l) (vars_to_list d)
    let fs' := shift_letrec fs.length (m+l) (shifted_env 0 live) ((alt_free_letrec fs.length fs).map Prod.fst)
    rw [show Sh (.Letrec nm loc none fs e) m l i =
      .Letrec nm loc (some (live.map (get_var m l i))) fs' (Sh e m (l+fs.length) i)
      by simp [Sh,alt_free_sing,shift_sing,letrec_length,live,fs',d]]
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.1]
    have hm : s.max_app = t.max_app := hs.2.2.2.1
    rw [← hm]
    have hevery : EVERY (fun p : Nat × exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fs' ↔
      EVERY (fun p : Nat × exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fs := letrec_every _ _ _ _ _ _
    have hfl : fs'.length = fs.length := by simp [fs',shift_letrec_length,letrec_length]
    simp only [hevery]
    split
    · rename_i hcond
      have hlk : misc.lookup_vars (live.map (get_var m l i)) env' = some x := hx
      simp only [hlk,OPTION_MAP,LENGTH,hfl]
      have hfs : clos_annotateProof.Aux.fs fs.length env x fs fs' := by
        refine annot_fns hlen fs fun n c hc => ⟨fun k hk hn => ?_,?_⟩
        · apply hok
          exact letrec_fv _ _ n c hc _ (by rw [Nat.sub_add_cancel hn]; exact hk)
        · rw [every_Fn_vs_NONE_EVERY,_root_.Aux.M10PartD.every_iff] at hevf
          exact hevf c (List.mem_map.mpr ⟨_,hc,rfl⟩)
      have hrs : LIST_REL v_rel (GENLIST (Recclosure loc [] env fs) fs.length) (GENLIST (Recclosure loc [] x fs') fs.length) :=
        _root_.Aux.M10PartD.list_rel_genlist _ _ _ fun j hj => v_rel.recclosure loc hfs clos_annotateProof.Aux.vs.nil hj
      refine (ih _ _ _ ⟨hcond,rfl,rfl,rfl⟩).one _ t m (l+fs.length) i ?_ ?_ hev hs
      · simp only [List.length_append,genlist_length,LENGTH]; omega
      · intro j hj
        have := env_ext (m := m) (l := l) (n := j) (i := i) (env := env) (env' := env') hrs (by
          rw [genlist_length]
          intro hn
          exact hf _ (Or.inr (by rw [Nat.sub_add_cancel hn]; exact hj)))
        rwa [genlist_length] at this
    · exact Sim.tyerr trivial
  · rintro k loc x xs env s ⟨ih3,ih2,ih1⟩
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    have hf : ∀ j, (FV1 j x ∨ FV j xs) → env_ok m l i env env' j := fun j hj => hfv j (by
      simpa [FV1,FV,alt_free_sing,has_var_mk_Union] using hj)
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.App k loc x xs) m l i = .App k loc (Sh x m l i) (Shl xs m l i) by simp [Sh,Shl,alt_free_sing,shift_sing]]
    exact sim_app hs (by rw [shift_list_length,afl_length])
      (fun hp => ih1 hp env' t m l i hlen (fun j hj => hf j (Or.inr hj)) hev.2 hs)
      (fun vs ws s' t' hp e1 _ hs' => (ih2 _ _ _ ⟨hp,e1,rfl⟩).one env' t' m l i hlen (fun j hj => hf j (Or.inl hj)) hev.1 hs')
      (fun vs ws s' t' a b s'' t'' hp e1 _ e2 _ hv hab hs' => ih3 _ _ _ _ _ _ ⟨hp,e1,rfl,e2,rfl⟩ _ _ _ hab hv hs')
  · rintro k x env s ih
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.Tick k x) m l i = .Tick k (Sh x m l i) by simp [Sh,alt_free_sing,shift_sing]]
    exact sim_tick G hs fun hz _ => (ih hz).one env' _ m l i hlen (fun j hj => hfv j (by simpa [FV1,alt_free_sing] using hj)) hev (G.dec hs 1)
  · rintro k n d xs env s ⟨ih2,ih1⟩
    refine AP.mk1 fun env' t m l i hlen hfv hev hs => ?_
    rw [every_Fn_vs_NONE] at hev
    rw [show Sh (.Call k n d xs) m l i = .Call k n d (Shl xs m l i) by simp [Sh,Shl,alt_free_sing,shift_sing]]
    refine sim_call G (ih1 env' t m l i hlen (fun j hj => hfv j (by simpa [FV1,alt_free_sing] using hj)) hev hs) ?_
    intro vs ws s' t' e1 _ hv hs'
    cases hfc : find_code d vs s'.code with
    | none => exact Or.inl ⟨rfl,Or.inl trivial⟩
    | some p =>
      right
      have hfc' := hfc
      unfold find_code at hfc
      split at hfc
      · cases hfc
      · rename_i ar e md hlk
        split at hfc
        · rename_i hal
          cases hfc
          obtain ⟨c2,hc2,hlk2⟩ := hs'.2.2.2.2.2.2.2.2.2.2.1 d ar e md hlk
          rw [shift_Shl] at hc2
          have hwl := _root_.Aux.M10PartD.list_rel_length hv
          refine ⟨vs,ws,e,c2,rfl,?_,fun hz => ?_⟩
          · unfold find_code
            rw [hlk2]
            dsimp only
            rw [if_pos (hwl.symm.trans hal)]
          · rw [← hc2]
            refine ih2 _ _ _ _ _ _ ⟨e1,rfl,hfc',rfl,hz⟩ ws _ 0 ar LN (by simpa using hal) ?_ (hs'.1.1 d ar e md hlk) (G.dec hs' _)
            intro j _
            by_cases hj : j < ar
            · have hj' : j < vs.length := by rw [show vs.length = ar from hal]; exact hj
              exact env_ok.localVar _ _ hj (_root_.Aux.M10PartD.list_rel_el hv j hj') hj' (hwl ▸ hj')
            · exact env_ok.outside _ _ _ (by omega)
        · cases hfc
  · intro l f s g bs t hf hl hs
    cases bs with
    | nil => exact sim_evapp_nil hf hs
    | cons b bs => exact hl.elim
  · rintro l f a as s ⟨ih2,ih1⟩ g bs t hf hl hs
    refine sim_evapp G hs hl (by simp) ?_
    have hm : s.max_app = t.max_app := hs.2.2.2.1
    rw [← hm]
    rcases annot_dest s.max_app l hf hl with ⟨d1,d2⟩ | h | ⟨e,env,rest,e',env',rest',d1,d2,hr,m,k,i,h1,h2,h3,h4⟩
    · exact Or.inl ⟨d1,Or.inr d2⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨e,env,rest,e',env',rest',d1,d2,hr,fun hz => ⟨?_,?_⟩⟩)
      · rw [h2]
        exact ih1 _ _ _ _ ⟨d1,rfl,hz⟩ env' _ m k i h1 h3 h4 (G.dec hs _)
      · intro a b s' t' e1 _ hab hs'
        exact ih2 _ _ _ _ _ _ _ _ _ ⟨d1,rfl,hz,e1,rfl,rfl,rfl⟩ _ _ _ hab hr hs'

theorem inv_of {κ φ : Type} {s : state κ φ}
    (h1 : FEVERY (fun p => every_Fn_vs_NONE [Prod.fst (Prod.snd (Prod.snd p))]) s.code)
    (h2 : ∀n, every_Fn_vs_NONE (Prod.fst (Prod.snd (s.compile_oracle n))) ∧
      every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (s.compile_oracle n))))) : Inv s := by
  refine ⟨fun k a c md hk => ?_,h2⟩
  have hk' : s.code.look k = some (a,c,md) := hk
  have := h1 k (by simp [FDOM,hk'])
  simpa [FAPPLY,hk'] using this

end Aux.M10PartF

namespace clos_annotateProof
open HOL closLang closSem closProps backend_common backendProps clos_annotate

/- HOL4: (!xs env (s1:('c,'ffi) closSem$state) env' t1 res s2 m l i.
     (evaluate (xs,env,s1) = (res,s2)) /\ res <> Rerr (Rabort Rtype_error) /\
     (LENGTH env = m + l) /\
     alt_fv_set xs SUBSET env_ok m l i env env' /\
     every_Fn_vs_NONE xs ∧ FEVERY (λp. every_Fn_vs_NONE [FST (SND (SND p))]) s1.code ∧
     (∀n. every_Fn_vs_NONE (FST(SND(s1.compile_oracle n))) ∧
          every_Fn_vs_NONE (MAP (FST o SND o SND) (SND(SND(s1.compile_oracle n))))) ∧
     state_rel s1 t1 ==>
     ?res' t2.
        (evaluate (shift (FST (alt_free xs)) m l i,env',t1) = (res',t2)) /\
        result_rel (LIST_REL v_rel) v_rel res res' /\
        state_rel s2 t2) /\
   (!loc_opt f args (s1:('c,'ffi) closSem$state) res s2 f' args' s1'.
     (evaluate_app loc_opt f args s1 = (res,s2)) /\
     v_rel f f' /\ EVERY2 v_rel args args' /\
     FEVERY (λp. every_Fn_vs_NONE [FST (SND (SND p))]) s1.code ∧
     (∀n. every_Fn_vs_NONE (FST(SND(s1.compile_oracle n))) ∧
          every_Fn_vs_NONE (MAP (FST o SND o SND) (SND(SND(s1.compile_oracle n))))) ∧
     state_rel s1 s1' /\ res <> Rerr (Rabort Rtype_error) ==>
     ?res' s2'.
       (evaluate_app loc_opt f' args' s1' = (res',s2')) /\
       result_rel (LIST_REL v_rel) v_rel res res' /\
       state_rel s2 s2') -/
theorem shift_correct {κ φ : Type} :
    (∀ xs env (s1 : state κ φ) env' t1 res s2 m l i,
         (evaluate (xs,env,s1) = (res,s2)) ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) ∧
         (LENGTH env = m + l) ∧
         SUBSET (alt_fv_set xs) (env_ok m l i env env') ∧
         every_Fn_vs_NONE xs ∧ FEVERY (fun p => every_Fn_vs_NONE [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
         (∀n, every_Fn_vs_NONE (Prod.fst (Prod.snd (s1.compile_oracle n))) ∧
              every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (s1.compile_oracle n))))) ∧
         state_rel s1 t1 →
         ∃res' t2,
            (evaluate (clos_annotate.shift (Prod.fst (alt_free xs)) m l i,env',t1) = (res',t2)) ∧
            semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res res' ∧
            state_rel s2 t2) ∧
       (∀ loc_opt f args (s1 : state κ φ) res s2 f' args' s1',
         (evaluate_app loc_opt f args s1 = (res,s2)) ∧
         v_rel f f' ∧ LIST_REL v_rel args args' ∧
         FEVERY (fun p => every_Fn_vs_NONE [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
         (∀n, every_Fn_vs_NONE (Prod.fst (Prod.snd (s1.compile_oracle n))) ∧
              every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (s1.compile_oracle n))))) ∧
         state_rel s1 s1' ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
         ∃res' s2',
           (evaluate_app loc_opt f' args' s1' = (res',s2')) ∧
           semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res res' ∧
           state_rel s2 s2') := by
  constructor
  · rintro xs env s1 env' t1 res s2 m l i ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    have h := _root_.Aux.M10PartF.annot_sim.1 (xs,env,s1) env' t1 m l i h3
      (fun k hk => h4 k ((_root_.Aux.M10PartF.alt_fv_FV k xs).mpr hk)) h5 ⟨_root_.Aux.M10PartF.inv_of h6 h7,h8⟩
    rw [_root_.Aux.M10PartF.shift_Shl]
    obtain ⟨r',t',h9,h10,h11⟩ := h.out h1 (fun _ => h2)
    exact ⟨r',t',h9,h10,h11.2⟩
  · rintro l f args s1 res s2 f' args' s1' ⟨h1,h2,h3,h4,h5,h6,h7⟩
    have h := _root_.Aux.M10PartF.annot_sim.2 l f args s1 f' args' s1' h2 h3 ⟨_root_.Aux.M10PartF.inv_of h4 h5,h6⟩
    rw [h1] at h
    rcases h with ⟨_,h⟩ | ⟨h,h'⟩
    · exact absurd h h7
    · exact ⟨_,_,rfl,h,h'.2⟩

/- HOL4: x SUBSET env_ok 0 0 LN [] env' -/
theorem env_set_default (x : set Nat) (env' : List v) :
    SUBSET x (env_ok 0 0 LN [] env') := by
  intro n _
  exact env_ok.outside _ _ _ (Nat.zero_le n)

/- HOL4: evaluate (xs,[],s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) ∧ every_Fn_vs_NONE xs ∧
  FEVERY (λp. every_Fn_vs_NONE [FST (SND (SND p))]) s1.code ∧
  (∀n. every_Fn_vs_NONE (FST (SND (s1.compile_oracle n))) ∧
       every_Fn_vs_NONE (MAP (FST ∘ SND ∘ SND) (SND (SND (s1.compile_oracle n))))) ∧ state_rel s1 t1 ⇒
  ∃res' t2. evaluate (annotate 0 xs,env',t1) = (res',t2) ∧ result_rel (LIST_REL v_rel) v_rel res res' ∧ state_rel s2 t2 -/
theorem annotate_correct {κ φ : Type} (s1 s2 t1 : state κ φ) (xs : List exp) (env' : List v) (res : semanticPrimitives.result (List v) v) :
    evaluate (xs,[],s1) = (res,s2) ∧ res ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) ∧ every_Fn_vs_NONE xs ∧
      FEVERY (fun p => every_Fn_vs_NONE [Prod.fst (Prod.snd (Prod.snd p))]) s1.code ∧
      (∀n, every_Fn_vs_NONE (Prod.fst (Prod.snd (s1.compile_oracle n))) ∧
           every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (s1.compile_oracle n))))) ∧ state_rel s1 t1 →
      ∃res' t2, evaluate (annotate 0 xs,env',t1) = (res',t2) ∧ semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel res res' ∧ state_rel s2 t2 := by
  rintro ⟨he,hn,hf,hc,ho,hs⟩
  exact shift_correct.1 xs [] s1 env' t1 res s2 0 0 LN
    ⟨he,hn,rfl,env_set_default _ _,hf,hc,ho,hs⟩

/- HOL4: ∀a b c d. every_Fn_vs_SOME (shift a b c d) -/
theorem every_Fn_vs_SOME_shift :
    ∀a b c d, every_Fn_vs_SOME (clos_annotate.shift a b c d) := by
  have hc (e : exp) (es : List exp) :
      every_Fn_vs_SOME (e::es) ↔ every_Fn_vs_SOME [e] ∧ every_Fn_vs_SOME es := by
    cases es <;> simp [every_Fn_vs_SOME]
  have h := shift_sing.mutual_induct
    (motive_1 := fun e m l i => every_Fn_vs_SOME [shift_sing e m l i])
    (motive_2 := fun n m i fs => every_Fn_vs_SOME (MAP Prod.snd (shift_letrec n m i fs)))
    (motive_3 := fun es m l i => every_Fn_vs_SOME (shift_list es m l i))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i
    rw [shift_sing_eq.2.1]
    exact h.2.2 es m l i
  all_goals try { solve | (intros; clear hc; simp_all [shift_sing, shift_list,
    shift_letrec, every_Fn_vs_SOME, IS_SOME]) }
  · intro t p vs n e m l i
    dsimp only
    intro he
    simpa [shift_sing, every_Fn_vs_SOME, IS_SOME] using he
  · intro t p vs fs e m l i
    dsimp only
    intro hf he
    simpa [shift_sing, every_Fn_vs_SOME, IS_SOME] using And.intro hf he
  · intro e es m l i he hs
    rw [shift_list, hc]
    exact ⟨he, hs⟩
  · intro n m i a e es he hs
    simp only [shift_letrec, MAP, List.map_cons]
    rw [hc]
    exact ⟨he, hs⟩

/- HOL4: every_Fn_vs_SOME (annotate n es) -/
theorem every_Fn_vs_SOME_annotate (n : Nat) (es : List exp) :
    every_Fn_vs_SOME (annotate n es) := by
  exact every_Fn_vs_SOME_shift _ _ _ _

/- HOL4: ∀a b c d. every_Fn_SOME (shift a b c d) ⇔ every_Fn_SOME a -/
theorem every_Fn_SOME_shift :
    ∀a b c d, every_Fn_SOME (clos_annotate.shift a b c d) ↔ every_Fn_SOME a := by
  have hc (e : exp) (es : List exp) :
      every_Fn_SOME (e::es) ↔ every_Fn_SOME [e] ∧ every_Fn_SOME es := by
    cases es <;> simp [every_Fn_SOME]
  have h := shift_sing.mutual_induct
    (motive_1 := fun e m l i => every_Fn_SOME [shift_sing e m l i] ↔ every_Fn_SOME [e])
    (motive_2 := fun n m i fs => every_Fn_SOME (MAP Prod.snd (shift_letrec n m i fs)) ↔
      every_Fn_SOME (MAP Prod.snd fs))
    (motive_3 := fun es m l i => every_Fn_SOME (shift_list es m l i) ↔ every_Fn_SOME es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i
    rw [shift_sing_eq.2.1]
    exact h.2.2 es m l i
  all_goals try { solve | (intros; clear hc; simp_all [shift_sing, shift_list,
    shift_letrec, every_Fn_SOME]) }
  · intro t p vs n e m l i
    dsimp only
    intro he
    simp only [shift_sing, every_Fn_SOME]
    rw [he]
  · intro t p vs fs e m l i
    dsimp only
    intro hf he
    simp only [shift_sing, every_Fn_SOME]
    rw [hf, he]
  · intro e es m l i he hs
    rw [shift_list, hc, hc e, he, hs]
  · intro n m i a e es he hs
    simp only [shift_letrec, MAP, List.map_cons]
    rw [hc, hc e, he, hs]

/- HOL4: every_Fn_SOME [clos_annotate$const_0 t] -/
theorem every_Fn_SOME_const_0 (t : tra) :
    every_Fn_SOME [const_0 t] := by
  rw [const_0, every_Fn_SOME, every_Fn_SOME]
  trivial

/- HOL4: ∀es. every_Fn_SOME es ⇒ every_Fn_SOME (FST (alt_free es)) -/
theorem every_Fn_SOME_alt_free :
    ∀es, every_Fn_SOME es → every_Fn_SOME (Prod.fst (alt_free es)) := by
  have hc (e : exp) (es : List exp) :
      every_Fn_SOME (e::es) ↔ every_Fn_SOME [e] ∧ every_Fn_SOME es := by
    cases es <;> simp [every_Fn_SOME]
  have h := alt_free_sing.mutual_induct
    (motive_1 := fun e => every_Fn_SOME [e] → every_Fn_SOME [(alt_free_sing e).1])
    (motive_2 := fun n fs => every_Fn_SOME (MAP Prod.snd fs) →
      every_Fn_SOME (MAP (Prod.snd ∘ Prod.fst) (alt_free_letrec n fs)))
    (motive_3 := fun es => every_Fn_SOME es → every_Fn_SOME (alt_free_list es).1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es hs
    rw [alt_free_sing_eq.2.1]
    exact h.2.2 es hs
  all_goals try { solve | (intros; clear hc; simp_all [alt_free_sing, alt_free_list,
    alt_free_letrec, every_Fn_SOME, MAP, Function.comp_def]) }
  · intro t xs y c k hd
    dsimp only
    intro ht hi hh
    rw [every_Fn_SOME] at hh
    have hy : every_Fn_SOME [c] := by simpa only [hd] using hi hh.1
    simp only [alt_free_sing, hd]
    rw [if_pos ht]
    change every_Fn_SOME [.Let t (List.replicate xs.length (const_0 t)) c]
    rw [every_Fn_SOME]
    refine ⟨hy, (every_Fn_SOME_EVERY _).mpr ?_⟩
    clear hc
    induction xs.length <;> simp_all [List.replicate_succ, EVERY, const_0, every_Fn_SOME]
  · intro t xs y c k hd
    dsimp only
    intro ht a i ha hy hs hh
    rw [every_Fn_SOME] at hh
    have hy' : every_Fn_SOME [c] := by simpa only [hd] using hy hh.1
    have hs' : every_Fn_SOME a := by simpa only [ha] using hs hh.2
    simp only [alt_free_sing, hd]
    rw [if_neg ht, ha]
    change every_Fn_SOME [.Let t a c]
    rw [every_Fn_SOME]
    exact ⟨hy', hs'⟩
  · intro x xs c k hd a i ha hx hs hh
    rw [hc] at hh
    have hx' : every_Fn_SOME [c] := by simpa only [hd] using hx hh.1
    have hs' : every_Fn_SOME a := by simpa only [ha] using hs hh.2
    simp only [alt_free_list, hd, ha]
    rw [hc]
    exact ⟨hx', hs'⟩
  · intro m n x xs c k hd hx hs hh
    simp only [MAP, List.map_cons] at hh
    rw [hc] at hh
    have hx' : every_Fn_SOME [c] := by simpa only [hd] using hx hh.1
    simp only [alt_free_letrec, hd, MAP, List.map_cons, Function.comp_apply]
    rw [hc]
    exact ⟨hx', hs hh.2⟩

/- HOL4: every_Fn_SOME es ⇒ every_Fn_SOME (annotate n es) -/
theorem every_Fn_SOME_annotate (n : Nat) (es : List exp) :
    every_Fn_SOME es → every_Fn_SOME (annotate n es) := by
  intro h
  exact (every_Fn_SOME_shift _ _ _ _).mpr (every_Fn_SOME_alt_free es h)

/- HOL4: !xs env s1 env'. code_locs (shift xs env s1 env') = code_locs xs -/
theorem shift_code_locs :
    ∀xs env s1 env', code_locs (clos_annotate.shift xs env s1 env') = code_locs xs := by
  have hl (len k : Nat) (i : num_map Nat) (fs : List (Nat × exp)) :
      LENGTH (shift_letrec len k i fs) = LENGTH fs := by
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f; simp_all [shift_letrec, LENGTH]
  have h := shift_sing.mutual_induct
    (motive_1 := fun e m l i => code_locs [shift_sing e m l i] = code_locs [e])
    (motive_2 := fun n m i fs => code_locs (MAP Prod.snd (shift_letrec n m i fs)) =
      code_locs (MAP Prod.snd fs))
    (motive_3 := fun es m l i => code_locs (shift_list es m l i) = code_locs es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i
    rw [shift_sing_eq.2.1]
    exact h.2.2 es m l i
  all_goals try { solve | (intros; simp_all [shift_sing, shift_list, shift_letrec, code_locs]) }
  · intro t p vs n e m l i
    dsimp only
    intro he
    cases p <;> simp only [shift_sing, code_locs, he]
  · intro t p vs fs e m l i
    dsimp only
    intro hf he
    cases p <;> simp only [shift_sing, code_locs, hf, he, hl]
  · intro e es m l i he hs
    rw [shift_list, code_locs_cons, code_locs_cons e, he, hs]
  · intro len k i n e es he hs
    simp only [shift_letrec, MAP, List.map_cons]
    rw [code_locs_cons, code_locs_cons e, he, hs]

/- HOL4: code_locs [clos_annotate$const_0 t] = [] -/
theorem code_locs_const_0 (t : tra) :
    code_locs [const_0 t] = [] := by simp [code_locs, const_0]

/- HOL4: !xs. set (code_locs (FST (alt_free xs))) ⊆ set (code_locs xs) -/
end clos_annotateProof

namespace Aux.M10PartD
open HOL closLang closProps backend_common clos_annotate

theorem alt_free_code_locs_sublist (xs : List exp) :
    (code_locs (alt_free xs).1).Sublist (code_locs xs) := by
  have hl (m : Nat) (fs : List (Nat × exp)) :
      LENGTH (MAP Prod.fst (alt_free_letrec m fs)) = LENGTH fs := by
    induction fs with
    | nil => rfl
    | cons f fs ih => cases f; simp_all [alt_free_letrec, LENGTH]
  have h := alt_free_sing.mutual_induct
    (motive_1 := fun e => (code_locs [(alt_free_sing e).1]).Sublist (code_locs [e]))
    (motive_2 := fun n fs =>
      (code_locs (MAP (Prod.snd ∘ Prod.fst) (alt_free_letrec n fs))).Sublist (code_locs (MAP Prod.snd fs)))
    (motive_3 := fun es => (code_locs (alt_free_list es).1).Sublist (code_locs es))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [alt_free_sing_eq.2.1]
    exact h.2.2 xs
  all_goals try { solve | (intros; simp_all [alt_free_sing, alt_free_list, alt_free_letrec, code_locs]
    <;> (repeat' first | assumption | apply List.Sublist.append | exact List.Sublist.refl _)) }
  · intro t es y c k hd
    dsimp only
    intro ht ih
    have hz (n : Nat) : code_locs (List.replicate n (const_0 t)) = [] := by
      induction n with
      | zero => simp [code_locs]
      | succ n ih => rw [List.replicate_succ, code_locs_cons, clos_annotateProof.code_locs_const_0, ih]; rfl
    simp only [hd, Prod.fst] at ih
    simp only [alt_free_sing, hd]
    rw [if_pos ht]
    simp only [Prod.fst, code_locs, hz, List.nil_append]
    exact (List.Sublist.append (List.nil_sublist (code_locs es)) ih)
  · intro t es y c k hd
    dsimp only
    intro ht a i ha ih hs
    simp only [hd, Prod.fst] at ih
    simp only [ha, Prod.fst] at hs
    simp only [alt_free_sing, hd]
    rw [if_neg ht, ha]
    simp only [Prod.fst, code_locs]
    exact hs.append ih
  · intro t l a n x c k hd ih
    simp only [hd, Prod.fst] at ih
    cases l <;> simp only [alt_free_sing, hd, Prod.fst, code_locs]
    all_goals exact ih.append (List.Sublist.refl _)
  · intro t l a fs x c k hd ih hs
    simp only [hd, Prod.fst] at ih
    have hh := hl fs.length fs
    simp only [LENGTH, MAP, List.length_map] at hh
    cases l <;> simp only [alt_free_sing, hd, Prod.fst, code_locs, MAP, List.map_map,
      LENGTH, List.length_map, hh]
    all_goals exact (hs.append (List.Sublist.refl _)).append ih
  · intro x es c k hd a i ha ih hs
    simp only [hd, Prod.fst] at ih
    simp only [ha, Prod.fst] at hs
    simp only [alt_free_list, hd, ha, Prod.fst]
    rw [code_locs_cons c a, code_locs_cons x es]
    exact ih.append hs
  · intro m n x es c k hd ih hs
    simp only [hd, Prod.fst] at ih
    simp only [alt_free_letrec, hd, MAP, List.map_cons, Function.comp_apply, Prod.fst, Prod.snd]
    rw [code_locs_cons c, code_locs_cons x]
    exact ih.append hs

end Aux.M10PartD

namespace clos_annotateProof
open HOL closLang closSem closProps backend_common backendProps clos_annotate

theorem alt_free_code_locs :
    ∀xs, SUBSET (LIST_TO_SET (code_locs (Prod.fst (alt_free xs)))) (LIST_TO_SET (code_locs xs)) := by
  intro xs n hn
  exact (_root_.Aux.M10PartD.alt_free_code_locs_sublist xs).subset hn

/- HOL4: ∀xs. ALL_DISTINCT (code_locs xs) ⇒ ALL_DISTINCT (code_locs (FST (alt_free xs))) -/
theorem alt_free_code_locs_distinct :
    ∀xs, ALL_DISTINCT (code_locs xs) → ALL_DISTINCT (code_locs (Prod.fst (alt_free xs))) := by
  have hd (xs : List Nat) : ALL_DISTINCT xs ↔ xs.Nodup := by
    induction xs <;> simp_all [ALL_DISTINCT, List.nodup_cons]
  intro xs hh
  exact (hd _).mpr ((_root_.Aux.M10PartD.alt_free_code_locs_sublist xs).nodup ((hd _).mp hh))

/- HOL4: !n ls. set (code_locs (annotate n ls)) ⊆ set (code_locs ls) ∧
          (ALL_DISTINCT (code_locs ls) ⇒ ALL_DISTINCT (code_locs (annotate n ls))) -/
theorem annotate_code_locs :
    ∀n ls,
        SUBSET (LIST_TO_SET (code_locs (annotate n ls))) (LIST_TO_SET (code_locs ls)) ∧
        (ALL_DISTINCT (code_locs ls) → ALL_DISTINCT (code_locs (annotate n ls))) := by
  intro n ls
  simpa only [annotate, shift_code_locs] using
    And.intro (alt_free_code_locs ls) (alt_free_code_locs_distinct ls)

/- HOL4: EVERY f (shift [y] x1 x2 x3) <=> f (HD (shift [y] x1 x2 x3)) -/
theorem EVERY_shift_sing (f : exp → Prop) (y : exp) (x1 x2 : Nat) (x3 : spt Nat) :
    EVERY f (clos_annotate.shift [y] x1 x2 x3) ↔ f (HD (clos_annotate.shift [y] x1 x2 x3)) := by
  simp [clos_annotate.shift, EVERY, HD]

/- HOL4: !xs m l i.
      EVERY (obeys_max_app n) xs ==>
      EVERY (obeys_max_app n) (shift xs m l i) -/
theorem shift_obeys_max_app (n : Nat) :
    ∀xs m l i, EVERY (obeys_max_app n) xs → EVERY (obeys_max_app n) (clos_annotate.shift xs m l i) := by
  have he {α : Type} (P : α → Prop) (es : List α) : EVERY P es ↔ ∀ e ∈ es, P e := by
    induction es <;> simp_all [EVERY]
  have hl (es : List exp) (m l : Nat) (i : num_map Nat) :
      LENGTH (shift_list es m l i) = LENGTH es := by
    rw [← shift_sing_eq.2.1]
    exact shift_LENGTH_LEMMA es m l i
  have h := shift_sing.mutual_induct
    (motive_1 := fun e m l i => obeys_max_app n e → obeys_max_app n (shift_sing e m l i))
    (motive_2 := fun a m i fs =>
      (∀ f ∈ fs, obeys_max_app n f.2) → ∀ f ∈ shift_letrec a m i fs, obeys_max_app n f.2)
    (motive_3 := fun es m l i =>
      (∀ e ∈ es, obeys_max_app n e) → ∀ e ∈ shift_list es m l i, obeys_max_app n e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i hs
    rw [shift_sing_eq.2.1, he]
    exact h.2.2 es m l i ((he _ _).mp hs)
  all_goals try { solve | (intros; simp_all [shift_sing, shift_list, shift_letrec, obeys_max_app, hl]) }
  · intro t p vs a e m l i
    dsimp only
    intro hi
    simpa only [shift_sing, obeys_max_app] using hi
  · intro t p vs fs e m l i
    dsimp only
    intro hf hi
    simpa only [shift_sing, obeys_max_app] using And.imp hf hi
  · intro len k i a x xs hx hs hv f hf
    simp only [shift_letrec, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hx (hv (a,x) (by simp))
    · exact hs (fun f hf => hv f (by simp [hf])) f hf

/- HOL4: !xs m l i.
      EVERY (obeys_max_app n) xs ==>
      EVERY (obeys_max_app n) (FST (alt_free xs)) -/
theorem alt_free_obeys_max_app {α β γ : Type} (n : Nat) :
    ∀ xs (m : α) (l : β) (i : γ), EVERY (obeys_max_app n) xs → EVERY (obeys_max_app n) (Prod.fst (alt_free xs)) := by
  have he {δ : Type} (P : δ → Prop) (es : List δ) : EVERY P es ↔ ∀ e ∈ es, P e := by
    induction es <;> simp_all [EVERY]
  have hl (es : List exp) : LENGTH (alt_free_list es).1 = LENGTH es := by
    rw [← alt_free_sing_eq.2.1]
    exact (LENGTH_FST_alt_free es)
  have h := alt_free_sing.mutual_induct
    (motive_1 := fun e => (obeys_max_app n) e → (obeys_max_app n) (alt_free_sing e).1)
    (motive_2 := fun a fs =>
      (∀ f ∈ fs, obeys_max_app n f.2) → ∀ f ∈ alt_free_letrec a fs, obeys_max_app n f.1.2)
    (motive_3 := fun es =>
      (∀ e ∈ es, obeys_max_app n e) → ∀ e ∈ (alt_free_list es).1, obeys_max_app n e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i hs
    rw [alt_free_sing_eq.2.1, he]
    exact h.2.2 es ((he _ _).mp hs)
  all_goals try { solve | (intros; simp_all [alt_free_sing, alt_free_list,
    alt_free_letrec, obeys_max_app, const_0, hl]) }
  · intro t xs y c k hd
    dsimp only
    intro ht hi hh
    rw [obeys_max_app] at hh
    have hy : (obeys_max_app n) c := by simpa only [hd] using hi hh.2
    simp only [alt_free_sing, hd]
    rw [if_pos ht]
    change (obeys_max_app n) (.Let t (List.replicate xs.length (const_0 t)) c)
    rw [obeys_max_app]
    refine ⟨?_, hy⟩
    intro e he
    have ee := (List.mem_replicate.mp he).2
    subst e
    simp [const_0, obeys_max_app]
  · intro t xs y c k hd
    dsimp only
    intro ht a i ha hy hs hh
    rw [obeys_max_app] at hh
    have hy' : (obeys_max_app n) c := by simpa only [hd] using hy hh.2
    have hs' : ∀ e ∈ a, obeys_max_app n e := by simpa only [ha] using hs hh.1
    simp only [alt_free_sing, hd]
    rw [if_neg ht, ha]
    change (obeys_max_app n) (.Let t a c)
    rw [obeys_max_app]
    exact ⟨hs', hy'⟩
  · intro t l x xs c k hd a i ha hx hs hh
    rw [obeys_max_app] at hh
    have hlen : LENGTH a = LENGTH xs := by simpa only [ha] using hl xs
    have hx' : obeys_max_app n c := by simpa only [hd] using hx hh.2.1
    have hs' : ∀ e ∈ a, obeys_max_app n e := by simpa only [ha] using hs hh.2.2
    simp only [alt_free_sing, hd, ha, Prod.fst, obeys_max_app]
    exact ⟨hlen ▸ hh.1, hx', hs'⟩
  · intro t l a fs x c k hd hy hf hh
    rw [obeys_max_app] at hh
    have hy' : (obeys_max_app n) c := by simpa only [hd] using hy hh.2
    have hf' := hf hh.1
    simp only [alt_free_sing, hd, Prod.fst, obeys_max_app]
    refine ⟨?_, hy'⟩
    intro f hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hf' p hp
  · intro m a x xs c k hd hx hs hv f hf
    have hx' : (obeys_max_app n) c := by simpa only [hd] using hx (hv (a,x) (by simp))
    simp only [alt_free_letrec, hd, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hx'
    · exact hs (fun f hf => hv f (by simp [hf])) f hf


/- HOL4: !n xs. EVERY (obeys_max_app m) xs ==>
           EVERY (obeys_max_app m) (annotate n xs) -/
theorem annotate_obeys_max_app (m : Nat) :
    ∀n xs, EVERY (obeys_max_app m) xs → EVERY (obeys_max_app m) (annotate n xs) := by
  intro n xs h
  exact shift_obeys_max_app m _ _ _ _ (alt_free_obeys_max_app m xs () () () h)

/- HOL4: !xs m l i.
      EVERY no_Labels xs ==>
      EVERY no_Labels (shift xs m l i) -/
theorem shift_no_Labels :
    ∀xs m l i, EVERY no_Labels xs → EVERY no_Labels (clos_annotate.shift xs m l i) := by
  have he {α : Type} (P : α → Prop) (es : List α) : EVERY P es ↔ ∀ e ∈ es, P e := by
    induction es <;> simp_all [EVERY]
  have h := shift_sing.mutual_induct
    (motive_1 := fun e m l i => no_Labels e → no_Labels (shift_sing e m l i))
    (motive_2 := fun n m i fs =>
      (∀ f ∈ fs, no_Labels f.2) → ∀ f ∈ shift_letrec n m i fs, no_Labels f.2)
    (motive_3 := fun es m l i =>
      (∀ e ∈ es, no_Labels e) → ∀ e ∈ shift_list es m l i, no_Labels e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i hs
    rw [shift_sing_eq.2.1, he]
    exact h.2.2 es m l i ((he _ _).mp hs)
  all_goals try { solve | (intros; simp_all [shift_sing, shift_list, shift_letrec, no_Labels]) }
  · intro t p vs n e m l i
    dsimp only
    intro hi
    simpa only [shift_sing, no_Labels] using hi
  · intro t p vs fs e m l i
    dsimp only
    intro hf hi
    simpa only [shift_sing, no_Labels] using And.imp hf hi
  · intro len k i n x xs hx hs hv f hf
    simp only [shift_letrec, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hx (hv (n,x) (by simp))
    · exact hs (fun f hf => hv f (by simp [hf])) f hf

/- HOL4: !xs m l i.
      EVERY no_Labels xs ==>
      EVERY no_Labels (FST (alt_free xs)) -/
theorem alt_free_no_Labels {α β γ : Type} :
    ∀ xs (m : α) (l : β) (i : γ), EVERY no_Labels xs → EVERY no_Labels (Prod.fst (alt_free xs)) := by
  have he {δ : Type} (P : δ → Prop) (es : List δ) : EVERY P es ↔ ∀ e ∈ es, P e := by
    induction es <;> simp_all [EVERY]
  have h := alt_free_sing.mutual_induct
    (motive_1 := fun e => no_Labels e → no_Labels (alt_free_sing e).1)
    (motive_2 := fun n fs =>
      (∀ f ∈ fs, no_Labels f.2) → ∀ f ∈ alt_free_letrec n fs, no_Labels f.1.2)
    (motive_3 := fun es =>
      (∀ e ∈ es, no_Labels e) → ∀ e ∈ (alt_free_list es).1, no_Labels e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i hs
    rw [alt_free_sing_eq.2.1, he]
    exact h.2.2 es ((he _ _).mp hs)
  all_goals try { solve | (intros; simp_all [alt_free_sing, alt_free_list,
    alt_free_letrec, no_Labels, const_0]) }
  · intro t xs y c k hd
    dsimp only
    intro ht hi hh
    rw [no_Labels] at hh
    have hy : no_Labels c := by simpa only [hd] using hi hh.2
    simp only [alt_free_sing, hd]
    rw [if_pos ht]
    change no_Labels (.Let t (List.replicate xs.length (const_0 t)) c)
    rw [no_Labels]
    refine ⟨?_, hy⟩
    intro e he
    have ee := (List.mem_replicate.mp he).2
    subst e
    simp [const_0, no_Labels]
  · intro t xs y c k hd
    dsimp only
    intro ht a i ha hy hs hh
    rw [no_Labels] at hh
    have hy' : no_Labels c := by simpa only [hd] using hy hh.2
    have hs' : ∀ e ∈ a, no_Labels e := by simpa only [ha] using hs hh.1
    simp only [alt_free_sing, hd]
    rw [if_neg ht, ha]
    change no_Labels (.Let t a c)
    rw [no_Labels]
    exact ⟨hs', hy'⟩
  · intro t l a fs x c k hd hy hf hh
    rw [no_Labels] at hh
    have hy' : no_Labels c := by simpa only [hd] using hy hh.2
    have hf' := hf hh.1
    simp only [alt_free_sing, hd, Prod.fst, no_Labels]
    refine ⟨?_, hy'⟩
    intro f hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hf' p hp
  · intro m n x xs c k hd hx hs hv f hf
    have hx' : no_Labels c := by simpa only [hd] using hx (hv (n,x) (by simp))
    simp only [alt_free_letrec, hd, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hx'
    · exact hs (fun f hf => hv f (by simp [hf])) f hf

/- HOL4: !n xs. EVERY no_Labels xs ==>
           EVERY no_Labels (annotate n xs) -/
theorem annotate_no_Labels :
    ∀n xs, EVERY no_Labels xs → EVERY no_Labels (annotate n xs) := by
  intro n xs h
  exact shift_no_Labels _ _ _ _ (alt_free_no_Labels xs () () () h)

/- HOL4: code_locs (REPLICATE n (const_0 t)) = [] -/
theorem code_locs_REP_const_0 (n : Nat) (t : tra) :
    code_locs (REPLICATE n (const_0 t)) = [] := by
  induction n with
  | zero => simp [REPLICATE, code_locs]
  | succ n ih =>
    cases n with
    | zero => simp [REPLICATE, code_locs, const_0]
    | succ n => simpa [REPLICATE, code_locs, const_0] using ih

/- HOL4: !xs r1 r2. alt_free xs = (r1,r2) ==> set (code_locs r1) ⊆ set (code_locs xs) -/
theorem code_locs_alt_free :
    ∀xs r1 r2, alt_free xs = (r1,r2) → SUBSET (LIST_TO_SET (code_locs r1)) (LIST_TO_SET (code_locs xs)) := by
  intro xs r1 r2 h
  have hh := alt_free_code_locs xs
  rw [h] at hh
  exact hh

/- HOL4: !xs k1 k2 k3. code_locs (shift xs k1 k2 k3) = code_locs xs -/
theorem code_locs_shift :
    ∀xs k1 k2 k3, code_locs (clos_annotate.shift xs k1 k2 k3) = code_locs xs := by
  exact shift_code_locs

/- HOL4: !n xs. set (code_locs (annotate n xs)) ⊆ set (code_locs xs) -/
theorem code_locs_annotate :
    ∀n xs, SUBSET (LIST_TO_SET (code_locs (annotate n xs))) (LIST_TO_SET (code_locs xs)) := by
  intro n xs
  exact (annotate_code_locs n xs).1

/- HOL4: semantics (ffi:'ffi ffi_state) max_app (alist_to_fmap prog) co
     (pure_cc compile_inc cc) pe xs <> Fail ==>
   every_Fn_vs_NONE xs /\
   every_Fn_vs_NONE (MAP (FST o SND o SND) prog) /\
   (∀n. every_Fn_vs_NONE (FST (SND (co n))) ∧
        every_Fn_vs_NONE (MAP (FST ∘ SND ∘ SND) (SND (SND (co n))))) ==>
   semantics (ffi:'ffi ffi_state) max_app (alist_to_fmap (compile prog))
     (pure_co compile_inc ∘ co) cc pe (annotate 0 xs) =
   semantics (ffi:'ffi ffi_state) max_app (alist_to_fmap prog)
     co (pure_cc compile_inc cc) pe xs -/
theorem semantics_annotate {κ φ : Type} (io : ffi.ffi_state φ) (max_app : Nat)
    (prog : List (Nat × Nat × exp × metadata)) (co : clos_co κ) (cc : clos_cc κ)
    (pe : Nat → Nat → Prop) (xs : List exp) :
    semantics io max_app (alist_to_fmap prog) co (pure_cc compile_inc cc) pe xs ≠ ffi.Fail →
      every_Fn_vs_NONE xs ∧ every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog) ∧
      (∀n, every_Fn_vs_NONE (Prod.fst (Prod.snd (co n))) ∧ every_Fn_vs_NONE (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (Prod.snd (Prod.snd (co n))))) →
      semantics io max_app (alist_to_fmap (compile prog)) (pure_co compile_inc ∘ co) cc pe (annotate 0 xs) =
      semantics io max_app (alist_to_fmap prog) co (pure_cc compile_inc cc) pe xs := by
  rintro hn ⟨hx,hp,ho⟩
  let trans : Nat × exp × metadata → Nat × exp × metadata :=
    fun (a,c,md) => (a,HD (annotate a [c]),md)
  have lookup (k : Nat) : FLOOKUP (alist_to_fmap (compile prog)) k =
      (FLOOKUP (alist_to_fmap prog) k).map trans := by
    exact _root_.Aux.M10PartD.lookup_alist_map trans prog k
  have hi (k : Nat) : state_rel
      (initial_state io max_app (alist_to_fmap prog) co (pure_cc compile_inc cc) pe k)
      (initial_state io max_app (alist_to_fmap (compile prog)) (pure_co compile_inc ∘ co) cc pe k) := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,?_,?_,?_,rfl⟩
    · trivial
    · intros n r h; simp [initial_state,FLOOKUP,FEMPTY] at h
    · funext q
      have hh := lookup q
      change _ = _ at hh
      simpa [initial_state,FDOM,FLOOKUP] using congrArg Option.isSome hh.symm
    · intro q a c md h
      refine ⟨HD (annotate a [c]),?_,?_⟩
      · rfl
      · change FLOOKUP (alist_to_fmap (compile prog)) q = _
        rw [lookup]
        change FLOOKUP (alist_to_fmap prog) q = _ at h
        simp [h,trans]
  have hc : FEVERY (fun p => every_Fn_vs_NONE [p.2.2.1]) (alist_to_fmap prog) := by
    intro q hq
    cases hlook : FLOOKUP (alist_to_fmap prog) q with
    | none => simp [FDOM,FLOOKUP] at hq hlook; simp_all
    | some p =>
      have hm := _root_.Aux.M10PartD.lookup_alist_mem hlook
      have hall : ∀ c ∈ MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) prog,
          every_Fn_vs_NONE [c] := by
        have ev (es : List exp) (h : EVERY (fun x => every_Fn_vs_NONE [x]) es) :
            ∀ c ∈ es, every_Fn_vs_NONE [c] := by
          induction es with
          | nil => simp
          | cons c cs ih =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact h.1
            · exact ih h.2 x hx
        exact ev _ ((every_Fn_vs_NONE_EVERY _).mp hp)
      have hf := hall p.2.1 (List.mem_map_of_mem (f := Prod.fst ∘ Prod.snd ∘ Prod.snd) hm)
      simpa only [FAPPLY, show (alist_to_fmap prog).look q = some p from hlook] using hf
  apply closProps.IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_,hn⟩ trivial
  rintro k res s ⟨he,hnr,_⟩
  obtain ⟨res',t,ht,hr,hs⟩ := annotate_correct _ s _ xs [] res
    ⟨he,hnr.resolve_left id,hx,hc,ho,hi k⟩
  refine ⟨0,res',t,by simpa using ht,?_,hs.2.1⟩
  cases res with
  | Rval vs => cases res' <;> simp_all [semanticPrimitivesProps.result_rel]
  | Rerr err =>
    cases res' with
    | Rval vs => simp [semanticPrimitivesProps.result_rel] at hr
    | Rerr err' =>
      cases err <;> cases err' <;> simp_all [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]

/- HOL4: ∀a b c d. app_call_dests opt (shift a b c d) = app_call_dests opt a -/
theorem call_dests_shift (opt : Option Prop) :
    ∀a b c d, app_call_dests opt (clos_annotate.shift a b c d) = app_call_dests opt a := by
  have h := shift_sing.mutual_induct
    (motive_1 := fun e m l i => app_call_dests opt [shift_sing e m l i] = app_call_dests opt [e])
    (motive_2 := fun n m i fs => app_call_dests opt (MAP Prod.snd (shift_letrec n m i fs)) =
      app_call_dests opt (MAP Prod.snd fs))
    (motive_3 := fun es m l i => app_call_dests opt (shift_list es m l i) = app_call_dests opt es)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es m l i
    rw [shift_sing_eq.2.1]
    exact h.2.2 es m l i
  all_goals try { solve | (intros; simp_all [shift_sing, shift_list, shift_letrec, app_call_dests]) }
  · intro t p e es m l i he hs
    cases p <;> by_cases ho : opt = some True <;> simp_all [shift_sing, app_call_dests]
  · intro t p vs n e m l i
    dsimp only
    intro he
    simp only [shift_sing, app_call_dests, he]
  · intro t p vs fs e m l i
    dsimp only
    intro hf he
    simp only [shift_sing, app_call_dests, hf, he]
  · intro t k d es m l i hs
    by_cases ho : opt = some False <;> simp_all [shift_sing, app_call_dests]
  · intro e es m l i he hs
    rw [shift_list, app_call_dests_cons, app_call_dests_cons es e, he, hs]
  · intro len k i n e es he hs
    simp only [shift_letrec, MAP, List.map_cons]
    rw [app_call_dests_cons, app_call_dests_cons (List.map Prod.snd es) e, he, hs]

/- HOL4: !xs.
      EVERY no_Labels (MAP (FST o SND o SND) xs) ==>
      EVERY no_Labels (MAP (FST ∘ SND ∘ SND) (clos_annotate$compile xs)) -/
theorem no_Labels_ann {α β : Type} :
    ∀ xs : List (α × Nat × exp × β), EVERY no_Labels (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs) → EVERY no_Labels (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (compile xs)) := by
  intro xs
  induction xs with
  | nil => simp [compile, MAP, EVERY]
  | cons p ps ih =>
    rcases p with ⟨n, a, e, md⟩
    rintro ⟨he, hs⟩
    have hh := annotate_no_Labels a [e] ⟨he, trivial⟩
    exact ⟨hh.1, ih hs⟩

/- HOL4: !xs.
      EVERY (obeys_max_app m) (MAP (FST o SND o SND) xs) ==>
      EVERY (obeys_max_app m) (MAP (FST ∘ SND ∘ SND) (clos_annotate$compile xs)) -/
theorem obeys_max_app_ann {α β : Type} (m : Nat) :
    ∀ xs : List (α × Nat × exp × β), EVERY (obeys_max_app m) (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs) → EVERY (obeys_max_app m) (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (compile xs)) := by
  intro xs
  induction xs with
  | nil => simp [compile, MAP, EVERY]
  | cons p ps ih =>
    rcases p with ⟨n, a, e, md⟩
    rintro ⟨he, hs⟩
    have hh := annotate_obeys_max_app m a [e] ⟨he, trivial⟩
    exact ⟨hh.1, ih hs⟩

/- HOL4: [HD (annotate x [y])] = annotate x [y] -/
theorem HD_annotate_SING (x : Nat) (y : exp) :
    [HD (annotate x [y])] = annotate x [y] := by rfl

/- HOL4: !xs.
      every_Fn_SOME (MAP (FST o SND o SND) xs) ==>
      every_Fn_SOME (MAP (FST ∘ SND ∘ SND) (clos_annotate$compile xs)) -/
theorem every_Fn_SOME_ann {α β : Type} :
    ∀ xs : List (α × Nat × exp × β), every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs) → every_Fn_SOME (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (compile xs)) := by
  intro xs
  have hmap : EVERY (fun e => every_Fn_SOME [e]) (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) xs) →
      EVERY (fun e => every_Fn_SOME [e]) (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) (compile xs)) := by
    induction xs with
    | nil => simp [compile, MAP, EVERY]
    | cons p ps ih =>
      rcases p with ⟨n, a, e, md⟩
      rintro ⟨he, hs⟩
      have hh := every_Fn_SOME_annotate a [e] he
      rw [← HD_annotate_SING] at hh
      exact ⟨hh, ih hs⟩
  intro h
  exact (every_Fn_SOME_EVERY _).mpr (hmap ((every_Fn_SOME_EVERY _).mp h))

end clos_annotateProof
