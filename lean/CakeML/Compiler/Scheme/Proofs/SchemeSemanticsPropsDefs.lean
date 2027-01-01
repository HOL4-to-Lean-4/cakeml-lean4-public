import CakeML.Prelude.M21LibraryB
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Compiler.Scheme.SchemeSemantics

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_semanticsProps
open HOL
open mlstring (mlstring)
open scheme_ast (cont exp prim static_scope val)
open scheme_semantics (e_or_v store_entry)

/- HOL4: ∀env store. FEVERY (λ(x,l). ∃v. l < LENGTH store ∧ store❲l❳ = Mut v) env ⇒ can_lookup env store -/
inductive can_lookup : {α : Type} → fmap α Nat → List store_entry → Prop where
  | rule1 : ∀ (env : fmap α Nat) (store : List store_entry),
        FEVERY (fun (_, l) => ∃ v, l < LENGTH store ∧ EL l store = store_entry.Mut v) env → can_lookup env store

/- HOL4: ∀store.
    (∀n. valid_val store (SNum n)) ∧ (∀b. valid_val store (SBool b)) ∧ (∀p. valid_val store (Prim p)) ∧
    (∀w. valid_val store (Wrong w)) ∧
    (∀e env xs. static_scope (FDOM env ∪ set xs) e ∧ can_lookup env store ⇒ valid_val store (Proc env xs NONE e)) ∧
    (∀e env x xs.
       static_scope (FDOM env ∪ set (x::xs)) e ∧ can_lookup env store ⇒ valid_val store (Proc env xs (SOME x) e)) ∧
    (∀ks. valid_cont store ks ⇒ valid_val store (Throw ks)) ∧
    (∀l v1 v2. l < LENGTH store ∧ store❲l❳ = Pair (v1,v2) ⇒ valid_val store (PairP l)) ∧ valid_val store Null ∧
    valid_cont store [] ∧
    (∀env f ks t.
       static_scope (FDOM env) t ∧ static_scope (FDOM env) f ∧ valid_cont store ks ∧ can_lookup env store ⇒
       valid_cont store ((env,CondK t f)::ks)) ∧
    (∀env es ks.
       EVERY (static_scope (FDOM env)) es ∧ valid_cont store ks ∧ can_lookup env store ⇒
       valid_cont store ((env,ApplyK NONE es)::ks)) ∧
    (∀env es fn ks vs.
       valid_val store fn ∧ EVERY (valid_val store) vs ∧ EVERY (static_scope (FDOM env)) es ∧ valid_cont store ks ∧
       can_lookup env store ⇒
       valid_cont store ((env,ApplyK (SOME (fn,vs)) es)::ks)) ∧
    (∀e env es ks.
       EVERY (static_scope (FDOM env)) es ∧ static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store ⇒
       valid_cont store ((env,BeginK es e)::ks)) ∧
    (∀env ks x. FDOM env x ∧ valid_cont store ks ∧ can_lookup env store ⇒ valid_cont store ((env,SetK x)::ks)) ∧
    ∀bs e env ks x xvs.
      EVERY (FDOM env) (MAP FST xvs) ∧ EVERY (valid_val store) (MAP SND xvs) ∧ FDOM env x ∧
      EVERY (FDOM env) (MAP FST bs) ∧ EVERY (static_scope (FDOM env)) (MAP SND bs) ∧ static_scope (FDOM env) e ∧
      valid_cont store ks ∧ can_lookup env store ⇒
      valid_cont store ((env,LetinitK xvs x bs e)::ks) -/
mutual
inductive valid_val : List store_entry → val → Prop where
  | rule1 : ∀ (store : List store_entry) (n : Int), valid_val store (val.SNum n)
  | rule2 : ∀ (store : List store_entry) (b : Prop), valid_val store (val.SBool b)
  | rule3 : ∀ (store : List store_entry) (p : prim), valid_val store (val.Prim p)
  | rule4 : ∀ (store : List store_entry) (w : List char), valid_val store (val.Wrong w)
  | rule5 : ∀ (store : List store_entry) (e : exp) (env : fmap mlstring Nat) (xs : List mlstring),
        static_scope (UNION (FDOM env) (LIST_TO_SET xs)) e ∧ can_lookup env store → valid_val store (val.Proc env xs none e)
  | rule6 : ∀ (store : List store_entry) (e : exp) (env : fmap mlstring Nat) (x : mlstring) (xs : List mlstring),
        static_scope (UNION (FDOM env) (LIST_TO_SET (x :: xs))) e ∧ can_lookup env store →
          valid_val store (val.Proc env xs (some x) e)
  | rule7 : ∀ (store : List store_entry) (ks : List (fmap mlstring Nat × cont)),
        valid_cont store ks → valid_val store (val.Throw ks)
  | rule8 : ∀ (store : List store_entry) (l : Nat) (v1 v2 : val),
        l < LENGTH store ∧ EL l store = store_entry.Pair (v1, v2) → valid_val store (val.PairP l)
  | rule9 : ∀ (store : List store_entry), valid_val store val.Null
inductive valid_cont : List store_entry → List (fmap mlstring Nat × cont) → Prop where
  | rule10 : ∀ (store : List store_entry), valid_cont store []
  | rule11 : ∀ (store : List store_entry) (env : fmap mlstring Nat) (f : exp) (ks : List (fmap mlstring Nat × cont)) (t : exp),
        static_scope (FDOM env) t →
          static_scope (FDOM env) f →
            valid_cont store ks → can_lookup env store → valid_cont store ((env, cont.CondK t f) :: ks)
  | rule12 : ∀ (store : List store_entry) (env : fmap mlstring Nat) (es : List exp) (ks : List (fmap mlstring Nat × cont)),
        EVERY (static_scope (FDOM env)) es →
          valid_cont store ks → can_lookup env store → valid_cont store ((env, cont.ApplyK none es) :: ks)
  | rule13 : ∀ (store : List store_entry) (env : fmap mlstring Nat) (es : List exp) (fn : val)
        (ks : List (fmap mlstring Nat × cont)) (vs : List val),
        valid_val store fn →
          (∀ (x : val), x ∈ vs → valid_val store x) →
            EVERY (static_scope (FDOM env)) es →
              valid_cont store ks → can_lookup env store → valid_cont store ((env, cont.ApplyK (some (fn, vs)) es) :: ks)
  | rule14 : ∀ (store : List store_entry) (e : exp) (env : fmap mlstring Nat) (es : List exp)
        (ks : List (fmap mlstring Nat × cont)),
        EVERY (static_scope (FDOM env)) es →
          static_scope (FDOM env) e →
            valid_cont store ks → can_lookup env store → valid_cont store ((env, cont.BeginK es e) :: ks)
  | rule15 : ∀ (store : List store_entry) (env : fmap mlstring Nat) (ks : List (fmap mlstring Nat × cont)) (x : mlstring),
        FDOM env x → valid_cont store ks → can_lookup env store → valid_cont store ((env, cont.SetK x) :: ks)
  | rule16 : ∀ (store : List store_entry) (bs : List (mlstring × exp)) (e : exp) (env : fmap mlstring Nat)
        (ks : List (fmap mlstring Nat × cont)) (x : mlstring) (xvs : List (mlstring × val)),
        EVERY (FDOM env) (MAP Prod.fst xvs) →
          (∀ (x : val), x ∈ (MAP Prod.snd xvs : List val) → valid_val store x) →
            FDOM env x →
              EVERY (FDOM env) (MAP Prod.fst bs) →
                EVERY (static_scope (FDOM env)) (MAP Prod.snd bs) →
                  static_scope (FDOM env) e →
                    valid_cont store ks → can_lookup env store → valid_cont store ((env, cont.LetinitK xvs x bs e) :: ks)
end

/- HOL4: ∀store.
    valid_store_entry store (Mut NONE) ∧ (∀v. valid_val store v ⇒ valid_store_entry store (Mut (SOME v))) ∧
    ∀v1 v2. valid_val store v1 ∧ valid_val store v2 ⇒ valid_store_entry store (Pair (v1,v2)) -/
inductive valid_store_entry : List store_entry → store_entry → Prop where
  | rule1 : ∀ (store : List store_entry), valid_store_entry store (store_entry.Mut none)
  | rule2 : ∀ (store : List store_entry) (v : val), valid_val store v → valid_store_entry store (store_entry.Mut (some v))
  | rule3 : ∀ (store : List store_entry) (v1 v2 : val),
        valid_val store v1 ∧ valid_val store v2 → valid_store_entry store (store_entry.Pair (v1, v2))

/- HOL4: ∀env xs l. letrec_preinit_env env xs l = env |++ MAP (λp. (FST p,l + SND p)) (ZIP (xs,GENLIST I (LENGTH xs))) -/
def letrec_preinit_env {α : Type} (env : fmap α Nat) (xs : List α) (l : Nat) : fmap α Nat :=
  FUPDATE_LIST env (MAP (fun p => (Prod.fst p, l + Prod.snd p)) (ZIP (xs, GENLIST I (LENGTH xs))))

/- HOL4: ∀store ks.
    (∀v. valid_val store v ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store ⇒ valid_state store ks (Val v)) ∧
    (∀e env.
       static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store ∧ EVERY (valid_store_entry store) store ⇒
       valid_state store ks (Exp env e)) ∧ ∀s. valid_state store ks (Exception s) -/
inductive valid_state : List store_entry → List (fmap mlstring Nat × cont) → e_or_v → Prop where
  | rule1 : ∀ (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (v : val),
        valid_val store v ∧ valid_cont store ks ∧ EVERY (valid_store_entry store) store →
          valid_state store ks (e_or_v.Val v)
  | rule2 : ∀ (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (e : exp) (env : fmap mlstring Nat),
        static_scope (FDOM env) e ∧ valid_cont store ks ∧ can_lookup env store ∧ EVERY (valid_store_entry store) store →
          valid_state store ks (e_or_v.Exp env e)
  | rule3 : ∀ (store : List store_entry) (ks : List (fmap mlstring Nat × cont)) (s : mlstring),
        valid_state store ks (e_or_v.Exception s)

end scheme_semanticsProps
