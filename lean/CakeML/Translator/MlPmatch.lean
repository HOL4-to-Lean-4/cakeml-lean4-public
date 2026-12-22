import CakeML.Translator.MlTranslator
import CakeML.Prelude.PatternMatches

noncomputable section
open Classical
namespace ml_pmatch
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog
open ml_translator hiding Eq And


variable {α β γ : Type}
/- HOL4: Definition EvalPatRel_def:
  EvalPatRel env a p pat ⇔
    ∀x av. a x av ⇒ ∀refs po.
      evaluate_match (build_state refs po) env av
        [(p,Con NONE [])] ARB =
        (build_state refs po,
         if ∃vars. pat vars = x
         then Rval([Conv NONE []]) else Rerr(Rraise ARB)) -/
def EvalPatRel (e : sem_env v) (a : α → v → Prop) (p : pat) (f : β → α) :=
  ∀ x u, a x u → ∀ rs po, evaluate_match (build_state rs po) e u [(p,Con none [])] ARB =
    (build_state rs po, if ∃ y, f y = x then Rval [Conv none []] else Rerr (Rraise ARB))
/- HOL4: Definition Pmatch_def:
  (Pmatch env refs [] [] = SOME env) ∧
  (Pmatch env refs (p1::p2::ps) (v1::v2::vs) =
     case Pmatch env refs [p1] [v1] of | NONE => NONE
     | SOME env' => Pmatch env' refs (p2::ps) (v2::vs)) ∧
  (Pmatch env refs [Pany] [v] = SOME env) ∧
  (Pmatch env refs [Pvar x] [v] = SOME (write x v env)) ∧
  (Pmatch env refs [Pas p x] [v] =
     Pmatch (write x v env) refs [p] [v]) ∧
  (Pmatch env refs [Plit l] [Litv l'] =
     if l = l' then SOME env else NONE) ∧
  (Pmatch env refs [Pcon (SOME n) ps] [Conv (SOME (t')) vs] =
     case nsLookup env.c n of
     | NONE => NONE
     | SOME (l,t) =>
       if LENGTH ps = l ∧ LENGTH vs = l ∧
          same_ctor t t' ∧
          same_type t t'
       then Pmatch env refs ps vs
       else NONE) ∧
  (Pmatch env refs [Pcon NONE ps] [Conv NONE vs] =
     if LENGTH ps = LENGTH vs then
       Pmatch env refs ps vs
     else NONE) ∧
  (Pmatch env refs [Pref p] [Loc b lnum] =
   case store_lookup lnum refs of
   | SOME (Refv v) => Pmatch env refs [p] [v]
   | _ => NONE) ∧
  (Pmatch env refs [Ptannot p t] [v] = Pmatch env refs [p] [v]) ∧
  (Pmatch env refs _ _ = NONE) -/
def Pmatch (e : sem_env v) (rs : store v) : List pat → List v → Option (sem_env v)
  | [], [] => some e
  | p::q::ps, x::y::ys => (Pmatch e rs [p] [x]).bind fun t => Pmatch t rs (q::ps) (y::ys)
  | [.Pany], [_] => some e
  | [.Pvar n], [x] => some (write n x e)
  | [.Pas p n], [x] => Pmatch (write n x e) rs [p] [x]
  | [.Plit l], [.Litv k] => if l = k then some e else none
  | [.Pcon (some n) ps], [.Conv (some t) xs] => do
    let (l,s) ← nsLookup e.c n
    if ps.length = l ∧ xs.length = l ∧ same_ctor s t ∧ same_type s t then Pmatch e rs ps xs else none
  | [.Pcon none ps], [.Conv none xs] => if ps.length = xs.length then Pmatch e rs ps xs else none
  | [.Pref p], [.Loc _ n] =>
    match store_lookup n rs with
    | some (.Refv x) => Pmatch e rs [p] [x]
    | _ => none
  | [.Ptannot p _], [x] => Pmatch e rs [p] [x]
  | _, _ => none
termination_by ps _ => sizeOf ps
decreasing_by all_goals simp_wf <;> first | omega | (cases q <;> simp <;> omega)

/- HOL4: Definition EvalPatBind_def:
  EvalPatBind env a p pat vars env2 ⇔
    ∃x av refs.
      a x av ∧
      (Pmatch env refs [p] [av] = SOME env2) ∧
      (pat vars = x) -/
def EvalPatBind (e : sem_env v) (a : α → v → Prop) (p : pat) (f : β → α) (y : β) (t : sem_env v) :=
  ∃ x u rs, a x u ∧ Pmatch e rs [p] [u] = some t ∧ f y = x
/- HOL4: Definition pmatch_no_type_error_def:
  pmatch_no_type_error envC a p <=>
    ALL_DISTINCT (pat_bindings p) /\
    !x v refs.
       a x v ==> pmatch envC refs p v [] <> Match_type_error -/
def pmatch_no_type_error (c : env_ctor) (a : α → v → Prop) (p : pat) :=
  ALL_DISTINCT (pat_bindings p) ∧ ∀ x u rs, a x u → pmatch c rs p u [] ≠ Match_type_error
/- HOL4: Definition pmatch_all_no_type_error_def:
  pmatch_all_no_type_error envC a [] = T /\
  pmatch_all_no_type_error envC a ((p,e)::rows) =
    (pmatch_no_type_error envC a p /\
     pmatch_all_no_type_error envC a rows) -/
def pmatch_all_no_type_error (c : env_ctor) (a : α → v → Prop) (rs : List (pat × γ)) :=
  EVERY (fun r => pmatch_no_type_error c a r.1) rs

/- HOL4: ∀ps vs.
      Pmatch env refs (p::ps) (v::vs) =
      case Pmatch env refs [p] [v] of | NONE => NONE
      | SOME env' => Pmatch env' refs ps vs -/
theorem Pmatch_cons (env : sem_env v) (refs : store v) (p : pat) (x : v) :
    ∀ ps vs, Pmatch env refs (p :: ps) (x :: vs) =
      (match Pmatch env refs [p] [x] with
       | none => none
       | some env' => Pmatch env' refs ps vs) := by
  intro ps vs
  rcases ps with _ | ⟨q,qs⟩ <;> rcases vs with _ | ⟨y,ys⟩
  · cases Pmatch env refs [p] [x] <;> simp [Pmatch]
  · rw [Pmatch] <;> try simp
    all_goals cases Pmatch env refs [p] [x] <;> simp [Pmatch]
  · rw [Pmatch] <;> try simp
    all_goals cases Pmatch env refs [p] [x] <;> simp [Pmatch]
  · rw [Pmatch] <;> try simp
    all_goals cases Pmatch env refs [p] [x] <;> simp [Pmatch]

/- HOL4: (∀envC s p v env aenv.
      envC = aenv.c ⇒
      case pmatch envC s p v env of
      | Match env' =>
        ∃ext. env' = ext ++ env ∧
        Pmatch aenv s [p] [v] = SOME (aenv with v := nsAppend (alist_to_ns ext) aenv.v)
      | No_match => Pmatch aenv s [p] [v] = NONE
      | _ => T) ∧
    (∀envC s ps vs env aenv.
      envC = aenv.c ⇒
      case pmatch_list envC s ps vs env of
      | Match env' =>
        ∃ext. env' = ext ++ env ∧
        Pmatch aenv s ps vs = SOME (aenv with v := nsAppend (alist_to_ns ext) aenv.v)
      | No_match => Pmatch aenv s ps vs = NONE
      | _ => T) -/
end ml_pmatch

namespace Aux.M5PartB
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_pmatch namespaceProps

theorem extendBindings (env : sem_env v) (l k : List (varN × v)) :
    nsAppend (alist_to_ns l) (nsAppend (alist_to_ns k) env.v) =
      nsAppend (alist_to_ns (l ++ k)) env.v := by
  rw [nsAppend_assoc]
  rfl

theorem patterns (n : Nat) :
    (∀ s (p : pat) x env (aenv : sem_env v), sizeOf p = n →
      match pmatch aenv.c s p x env with
      | Match env' =>
        ∃ ext, env' = ext ++ env ∧
          Pmatch aenv s [p] [x] = some { aenv with v := nsAppend (alist_to_ns ext) aenv.v }
      | No_match => Pmatch aenv s [p] [x] = none
      | Match_type_error => True) ∧
    (∀ s ps vs env (aenv : sem_env v), sizeOf (ps : List pat) = n →
      match pmatch_list aenv.c s ps vs env with
      | Match env' =>
        ∃ ext, env' = ext ++ env ∧
          Pmatch aenv s ps vs = some { aenv with v := nsAppend (alist_to_ns ext) aenv.v }
      | No_match => Pmatch aenv s ps vs = none
      | Match_type_error => True) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · rintro s p x l e rfl
      cases p with
      | Pany =>
        simp only [pmatch,Pmatch]
        exact ⟨[],rfl,by rw [show alist_to_ns [] = (nsEmpty : env_val) from rfl,(nsAppend_nsEmpty _).2]⟩
      | Pvar i =>
        simp only [pmatch,Pmatch]
        exact ⟨[(i,x)],rfl,by cases e with | mk a b => cases a; rfl⟩
      | Pas p i =>
        rw [pmatch,Pmatch]
        have h := (ih (sizeOf p) (by simp; omega)).1 s p x ((i,x)::l) (write i x e) rfl
        simp only [write] at h
        cases he : pmatch e.c s p x ((i,x)::l) <;> rw [he] at h
        · exact h
        · trivial
        · obtain ⟨k,rfl,hk⟩ := h
          refine ⟨k ++ [(i,x)],by simp,?_⟩
          rw [← extendBindings]
          have eq : nsAppend (alist_to_ns [(i,x)]) e.v = nsBind i x e.v := by cases e.v; rfl
          rw [eq]; exact hk
      | Ptannot p ty =>
        rw [pmatch,Pmatch]
        exact (ih _ (by simp; omega)).1 s p x l e rfl
      | Pref p =>
        cases x <;> simp only [pmatch,reduceCtorEq] <;> try trivial
        rename_i _ addr
        cases hl : store_lookup addr s with
        | none => simp [hl]
        | some z =>
          cases z <;> try simp [hl]
          rename_i x
          simpa [hl,Pmatch] using (ih (sizeOf p) (by simp)).1 s p x l e rfl
      | Plit lit =>
        cases x <;> simp only [pmatch,reduceCtorEq] <;> try trivial
        rename_i k
        by_cases eq : lit = k
        · simp only [Pmatch,pmatch,eq,if_true]
          exact ⟨[],rfl,by rw [show alist_to_ns [] = (nsEmpty : env_val) from rfl,(nsAppend_nsEmpty _).2]⟩
        · by_cases ht : lit_same_type lit k <;> simp [eq,ht,Pmatch,pmatch]
      | Pcon cn ps =>
        have recList := (ih (sizeOf ps) (by simp; omega)).2
        cases cn <;> cases x <;> try (simp [pmatch]; done)
        all_goals rename_i tag xs; cases tag <;> try (simp [pmatch]; done)
        · by_cases h : ps.length = xs.length
          · simpa [pmatch,Pmatch,LENGTH,h] using recList s ps xs l e rfl
          · simp [pmatch,LENGTH,h]
        · rename_i n st
          cases hl : nsLookup e.c n with
          | none => simp [pmatch,hl]
          | some t =>
            rcases t with ⟨len,ty⟩
            by_cases ht : same_type ty st ∧ ps.length = len
            · by_cases hc : same_ctor ty st
              · by_cases hv : xs.length = len
                · simpa [pmatch,Pmatch,hl,LENGTH,ht.1,ht.2,hc,hv] using recList s ps xs l e rfl
                · simp [pmatch,hl,LENGTH,ht,hc,hv]
              · simp [pmatch,Pmatch,hl,LENGTH,ht,hc]
            · simp [pmatch,hl,LENGTH,ht]
    · rintro s ps xs l e rfl
      cases ps with
      | nil =>
        cases xs <;> simp only [pmatch_list,reduceCtorEq]
        · exact ⟨[],rfl,by rw [Pmatch,show alist_to_ns [] = (nsEmpty : env_val) from rfl,(nsAppend_nsEmpty _).2]⟩
      | cons p ps =>
        cases xs with
        | nil => simp [pmatch_list]
        | cons x xs =>
          rw [pmatch_list,Pmatch_cons]
          have h := (ih (sizeOf p) (by simp; omega)).1 s p x l e rfl
          cases he : pmatch e.c s p x l <;> rw [he] at h
          · simp only [show Pmatch e s [p] [x] = none from h]
            cases pmatch_list e.c s ps xs l <;> trivial
          · trivial
          · obtain ⟨k,rfl,hk⟩ := h
            rw [hk]
            have t := (ih (sizeOf ps) (by simp; omega)).2 s ps xs (k ++ l)
              { e with v := nsAppend (alist_to_ns k) e.v } rfl
            dsimp only at t ⊢
            cases ht : pmatch_list e.c s ps xs (k ++ l) <;> rw [ht] at t
            · exact t
            · trivial
            · obtain ⟨j,rfl,hj⟩ := t
              exact ⟨j ++ k,by simp,by rw [← extendBindings]; exact hj⟩

end Aux.M5PartB

namespace ml_pmatch
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog
open ml_translator hiding Eq And
variable {α β γ : Type}

theorem pmatch_imp_Pmatch :
    (∀ s p x env (aenv : sem_env v),
      match pmatch aenv.c s p x env with
      | Match env' =>
        ∃ ext, env' = ext ++ env ∧
          Pmatch aenv s [p] [x] = some { aenv with v := nsAppend (alist_to_ns ext) aenv.v }
      | No_match => Pmatch aenv s [p] [x] = none
      | Match_type_error => True) ∧
    (∀ s ps vs env (aenv : sem_env v),
      match pmatch_list aenv.c s ps vs env with
      | Match env' =>
        ∃ ext, env' = ext ++ env ∧
          Pmatch aenv s ps vs = some { aenv with v := nsAppend (alist_to_ns ext) aenv.v }
      | No_match => Pmatch aenv s ps vs = none
      | Match_type_error => True) := by
  exact ⟨fun s p x l e => (Aux.M5PartB.patterns _).1 s p x l e rfl,
    fun s ps xs l e => (Aux.M5PartB.patterns _).2 s ps xs l e rfl⟩

/- HOL4: ∀env refs ps vs env'.
      Pmatch env refs ps vs = SOME env' ⇒
      env'.c = env.c -/
theorem Pmatch_SOME_const :
    ∀ env refs ps vs env', Pmatch env refs ps vs = some env' → env'.c = env.c := by
  intro env refs ps vs
  induction env, ps, vs using Pmatch.induct refs <;>
    intro t h <;> rw [Pmatch] at h <;>
    try simp only [Option.bind_eq_some_iff] at h
  all_goals
    try split at h
    all_goals
      try contradiction
      try (injection h; subst t; rfl)
      try (obtain ⟨a,ha,hb⟩ := h; first | solve_by_elim [Eq.trans] | skip)
      try solve_by_elim
  all_goals
    first
    | (rename_i e n ps st xs ih
       cases he : nsLookup e.c n with
       | none => simp [he] at h
       | some a =>
         simp [he] at h
         exact ih 0 _ h.2)
    | grind

/- HOL4: EvalPatRel env a p pat ∧
    (∀vars. ¬PMATCH_ROW_COND pat (K T) xv vars) ∧
    a xv res ⇒
    pmatch env.c refs p res [] = No_match -/
theorem pmatch_PMATCH_ROW_COND_No_match (env : sem_env v) (a : α → v → Prop) (p : pat)
    (pat : β → α) (xv : α) (res : v) (refs : store v) :
    EvalPatRel env a p pat ∧ (∀ vars, ¬PMATCH_ROW_COND pat (K True) xv vars) ∧ a xv res →
      pmatch env.c refs p res [] = No_match := by
  rintro ⟨h,hp,hu⟩
  have he := h xv res hu refs (fun _ _ => False)
  rw [if_neg (show ¬∃ y, pat y = xv from by rintro ⟨y,e⟩; exact hp y ⟨e,trivial⟩)] at he
  have hpm : (build_state refs (fun _ _ => False)).refs = refs := rfl
  simp only [evaluate_match,hpm] at he
  cases e : pmatch env.c refs p res [] <;>
    simp [e,evaluate,REVERSE,build_conv,do_con_check] at he ⊢ <;> split at he <;> simp_all

/- HOL4: EvalPatRel env a p pat ∧
    PMATCH_ROW_COND pat (K T) xv vars ∧
    a xv res
    ⇒ ∃env2. pmatch env.c refs p res [] = Match env2 -/
theorem pmatch_PMATCH_ROW_COND_Match (env : sem_env v) (a : α → v → Prop) (p : pat)
    (pat : β → α) (xv : α) (vars : β) (res : v) (refs : store v) :
    EvalPatRel env a p pat ∧ PMATCH_ROW_COND pat (K True) xv vars ∧ a xv res →
      ∃ env2, pmatch env.c refs p res [] = Match env2 := by
  rintro ⟨h,hp,hu⟩
  have he := h xv res hu refs (fun _ _ => False)
  rw [if_pos (show ∃ y, pat y = xv from ⟨vars,hp.1⟩)] at he
  have hpm : (build_state refs (fun _ _ => False)).refs = refs := rfl
  simp only [evaluate_match,hpm] at he
  cases e : pmatch env.c refs p res [] <;>
    simp [e,evaluate,REVERSE,build_conv,do_con_check] at he ⊢ <;> split at he <;> simp_all

/- HOL4: !b x xv a.
      Eval env x (a xv) ==>
      pmatch_all_no_type_error env.c a ([]:(pat # exp) list) /\
      (CONTAINER F ==>
       Eval env (Mat x []) (b (PMATCH xv []))) -/
theorem Eval_PMATCH_NIL [Nonempty β] (env : sem_env v) :
    ∀ (b : β → v → Prop) x (xv : α) (a : α → v → Prop),
      Eval env x (a xv) →
      pmatch_all_no_type_error env.c a ([] : List (pat × exp)) ∧
      (CONTAINER False → Eval env (Mat x []) (b (PMATCH xv []))) := by
  intro b x xv a h
  exact ⟨trivial,fun hf => False.elim hf⟩

/- HOL4: pmatch_all_no_type_error env.c a ys /\ a x v ==>
  can_pmatch_all env.c refs (MAP FST ys) v -/
theorem pmatch_all_no_type_error_IMP_can_pmatch_all (env : sem_env γ)
    (a : α → v → Prop) (ys : List (pat × β)) (x : α) (u : v) (refs : store v) :
    pmatch_all_no_type_error env.c a ys ∧ a x u →
      can_pmatch_all env.c refs (MAP Prod.fst ys) u := by
  rintro ⟨h,hu⟩
  unfold pmatch_all_no_type_error at h
  induction ys with
  | nil => exact trivial
  | cons y ys ih =>
    rw [EVERY] at h
    simp [MAP,can_pmatch_all,h.1.2 x u refs hu,ih h.2]

/- HOL4: !b a x xv.
      ALL_DISTINCT (pat_bindings p) ⇒
      (∀v1 v2. pat v1 = pat v2 ⇒ v1 = v2) ⇒
      Eval env x (a xv) ⇒
      (p1 xv ⇒ Eval env (Mat x ys) (b (PMATCH xv yrs))) ⇒
      EvalPatRel env a p pat ⇒
      (∀env2 vars.
        EvalPatBind env a p pat vars env2 ∧ p2 vars ⇒
        Eval env2 e (b (res vars))) ⇒
      pmatch_all_no_type_error env.c a ys ⇒
      pmatch_all_no_type_error env.c a ((p,e)::ys) /\
      ((∀vars. CONTAINER (PMATCH_ROW_COND pat (K T) xv vars) ⇒ p2 vars) ∧
       ((∀vars. ¬CONTAINER (PMATCH_ROW_COND pat (K T) xv vars)) ⇒ p1 xv) ⇒
       Eval env (Mat x ((p,e)::ys)) (b (PMATCH xv ((PMATCH_ROW pat (K T) res)::yrs)))) -/
theorem Eval_PMATCH [Nonempty β] (p : pat) (pat : γ → α) (env : sem_env v)
    (p1 : α → Prop) (ys : List (ast.pat × exp)) (yrs : List (α → Option β))
    (p2 : γ → Prop) (e : exp) (res : γ → β) :
    ∀ (b : β → v → Prop) (a : α → v → Prop) x xv,
      ALL_DISTINCT (pat_bindings p) →
      (∀ v1 v2, pat v1 = pat v2 → v1 = v2) →
      Eval env x (a xv) →
      (p1 xv → Eval env (Mat x ys) (b (PMATCH xv yrs))) →
      EvalPatRel env a p pat →
      (∀ env2 vars, EvalPatBind env a p pat vars env2 ∧ p2 vars → Eval env2 e (b (res vars))) →
      pmatch_all_no_type_error env.c a ys →
      pmatch_all_no_type_error env.c a ((p, e) :: ys) ∧
      ((∀ vars, CONTAINER (PMATCH_ROW_COND pat (K True) xv vars) → p2 vars) ∧
       ((∀ vars, ¬CONTAINER (PMATCH_ROW_COND pat (K True) xv vars)) → p1 xv) →
       Eval env (Mat x ((p, e) :: ys)) (b (PMATCH xv (PMATCH_ROW pat (K True) res :: yrs)))) := by
  intro b a x xv hd inj hx hy rel branch rest
  have safe : pmatch_no_type_error env.c a p := by
    refine ⟨hd,?_⟩
    intro y u rs hu
    by_cases h : ∃ z, PMATCH_ROW_COND pat (K True) y z
    · obtain ⟨z,hz⟩ := h
      obtain ⟨l,hl⟩ := pmatch_PMATCH_ROW_COND_Match env a p pat y z u rs ⟨rel,hz,hu⟩
      rw [hl]; simp
    · have hn : ∀ z, ¬PMATCH_ROW_COND pat (K True) y z := fun z hz => h ⟨z,hz⟩
      rw [pmatch_PMATCH_ROW_COND_No_match env a p pat y u rs ⟨rel,hn,hu⟩]
      simp
  have allSafe : pmatch_all_no_type_error env.c a ((p,e)::ys) := by
    rw [pmatch_all_no_type_error,EVERY]
    exact ⟨safe,rest⟩
  refine ⟨allSafe,?_⟩
  rintro ⟨yes,no⟩ rs po
  obtain ⟨u,more,po',⟨_,k,j,he⟩,hu⟩ := hx rs po
  have can := pmatch_all_no_type_error_IMP_can_pmatch_all env a _ xv u (rs ++ more) ⟨allSafe,hu⟩
  rw [PMATCH, PMATCH_ROW, option_some]
  split
  · rename_i h
    let z := @Classical.epsilon γ ⟨h.choose⟩ (PMATCH_ROW_COND pat (K True) xv)
    have hz : PMATCH_ROW_COND pat (K True) xv z := by
      letI : Nonempty γ := ⟨h.choose⟩
      exact Classical.epsilon_spec h
    obtain ⟨l,hl⟩ := pmatch_PMATCH_ROW_COND_Match env a p pat xv z u (rs ++ more) ⟨rel,hz,hu⟩
    have hbind := pmatch_imp_Pmatch.1 (rs ++ more) p u [] env
    rw [hl] at hbind
    obtain ⟨ext,eq,pm⟩ := hbind
    rw [List.append_nil] at eq
    subst ext
    obtain ⟨w,plus,q,⟨_,m,n,hb⟩,hw⟩ := branch {env with v := nsAppend (alist_to_ns l) env.v}
      z ⟨⟨xv,u,rs ++ more,hu,pm,hz.1⟩,yes z hz⟩ (rs ++ more) po'
    obtain ⟨fuel,hx'⟩ := evaluate_set_clock _ _ _ _ _ ⟨he,by simp⟩ m
    refine ⟨w,more ++ plus,q,⟨rfl,fuel,n,?_⟩,hw⟩
    rw [evaluate,Aux.fix_clock_eval,hx']
    simp only [HD,show ∀ r o, (build_state r o).refs = r from fun _ _ => rfl,can,if_true]
    rw [evaluate_match,if_pos hd]
    simp only [show ∀ r o, (build_state r o).refs = r from fun _ _ => rfl,hl]
    rwa [← List.append_assoc]
  · rename_i h
    have hn : ∀ z, ¬PMATCH_ROW_COND pat (K True) xv z := fun z hz => h ⟨z,hz⟩
    have hl := pmatch_PMATCH_ROW_COND_No_match env a p pat xv u (rs ++ more) ⟨rel,hn,hu⟩
    obtain ⟨w,plus,q,⟨_,m,n,hb⟩,hw⟩ := hy (no hn) rs po
    have hm := evaluate_add_to_clock _ _ _ _ _ k ⟨hb,by simp⟩
    have hu' := evaluate_add_to_clock _ _ _ _ _ m ⟨he,by simp⟩
    have cy := pmatch_all_no_type_error_IMP_can_pmatch_all env a _ xv u (rs ++ more) ⟨rest,hu⟩
    refine ⟨w,plus,q,⟨rfl,k+m,n+k,?_⟩,hw⟩
    dsimp only at hm hu'
    rw [Nat.add_comm m k] at hm
    rw [evaluate,Aux.fix_clock_eval,hu'] at hm ⊢
    simp only [HD,show ∀ r o, (build_state r o).refs = r from fun _ _ => rfl,can,cy,if_true] at hm ⊢
    rw [evaluate_match,if_pos hd]
    simpa only [show ∀ r o, (build_state r o).refs = r from fun _ _ => rfl,hl] using hm

/- HOL4: ((case x of NONE => NONE
      | SOME (y1,y2) => P y1 y2) = SOME env2) <=>
    ?y1 y2. (x = SOME (y1,y2)) /\ (P y1 y2 = SOME env2) -/
theorem PMATCH_option_case_rwt (x : Option (α × β)) (P : α → β → Option γ) (env2 : γ) :
    (match x with
     | none => none
     | some (y1, y2) => P y1 y2) = some env2 ↔
    ∃ y1 y2, x = some (y1, y2) ∧ P y1 y2 = some env2 := by
  rcases x with _ | ⟨x,y⟩ <;> simp <;> grind

/- HOL4: ((∀vars. ¬CONTAINER (vars = x)) = F) /\
    ((∀vars. ¬CONTAINER (x = vars)) = F) /\
    ((∀vars. ¬(vars = x)) = F) /\
    ((∀vars. ¬(x = vars)) = F) -/
theorem PMATCH_SIMP (x : α) :
    ((∀ vars, ¬CONTAINER (vars = x)) ↔ False) ∧
    ((∀ vars, ¬CONTAINER (x = vars)) ↔ False) ∧
    ((∀ vars, vars ≠ x) ↔ False) ∧
    ((∀ vars, x ≠ vars) ↔ False) := by
  simp [CONTAINER]

end ml_pmatch
