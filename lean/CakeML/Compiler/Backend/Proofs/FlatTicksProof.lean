import CakeML.Misc.Misc
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatTicks
import CakeML.Compiler.Backend.Semantics.FlatSem
import CakeML.Compiler.Backend.Semantics.FlatProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

open Classical
noncomputable section
namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: (∀v1 v2.
     simple_basic_val_rel v1 v2 ∧
     LIST_REL v_rel (v_container_xs v1) (v_container_xs v2) ⇒
     v_rel v1 v2) ∧
  (∀env1 env2 n e.
     env_rel env1 env2 ⇒
     v_rel (Closure env1 n (remove_ticks_exp e)) (Closure env2 n e)) ∧
  (∀env1 env2 fs n.
     env_rel env1 env2 ⇒
     v_rel (Recclosure env1 (remove_ticks_funs fs) n) (Recclosure env2 fs n)) ∧
  (∀env1 env2.
     LIST_REL (λ(n1,v1) (n2,v2). n1 = n2 ∧ v_rel v1 v2) env1.v env2.v ⇒
     env_rel env1 env2) -/
mutual
inductive v_rel : v → v → Prop where
  | basic {x y} : simple_basic_val_rel x y →
      LENGTH (v_container_xs x) = LENGTH (v_container_xs y) →
      (∀ i, i < LENGTH (v_container_xs x) →
        v_rel (EL i (v_container_xs x)) (EL i (v_container_xs y))) → v_rel x y
  | closure {a b n e} : env_rel a b →
      v_rel (Closure a n (remove_ticks_exp e)) (Closure b n e)
  | recclosure {a b fs n} : env_rel a b →
      v_rel (Recclosure a (remove_ticks_funs fs) n) (Recclosure b fs n)

/- HOL4: (∀env1 env2.
     LIST_REL (λ(n1,v1) (n2,v2). n1 = n2 ∧ v_rel v1 v2) env1.v env2.v ⇒
     env_rel env1 env2) -/
inductive env_rel : environment v → environment v → Prop where
  | intro {a b : environment v} : LENGTH a.v = LENGTH b.v →
      (∀ i, i < LENGTH a.v → (EL i a.v).1 = (EL i b.v).1) →
      (∀ i, i < LENGTH a.v → v_rel (EL i a.v).2 (EL i b.v).2) → env_rel a b
end

/- HOL4: install_conf_rel ic1 ic2 ⇔
    (ic2.compile_oracle = pure_co remove_ticks_decs o ic1.compile_oracle) ∧
    (ic1.compile = pure_cc remove_ticks_decs ic2.compile) -/
def install_conf_rel {κ : Type} (ic1 ic2 : install_config κ) : Prop :=
  ic2.compile_oracle = pure_co remove_ticks_decs ∘ ic1.compile_oracle ∧
  ic1.compile = pure_cc remove_ticks_decs ic2.compile

/- HOL4: state_rel (t:('c,'ffi) flatSem$state) (s:('c,'ffi) flatSem$state) ⇔
    t.clock = s.clock ∧
    LIST_REL (sv_rel v_rel) t.refs s.refs ∧
    t.ffi = s.ffi ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle ∧
    LIST_REL (OPTREL v_rel) t.globals s.globals ∧
    install_conf_rel s.eval_config t.eval_config -/
def state_rel {κ φ : Type} (t s : state κ φ) : Prop :=
  t.clock = s.clock ∧ LIST_REL (sv_rel v_rel) t.refs s.refs ∧ t.ffi = s.ffi ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧ LIST_REL (OPTREL v_rel) t.globals s.globals ∧
  install_conf_rel s.eval_config t.eval_config

/- HOL4: mk_Ticks [] e = e ∧
  mk_Ticks (t::ts) e = Tick t (mk_Ticks ts e) -/
def mk_Ticks : List backend_common.tra → exp → exp
  | [], e => e
  | t :: ts, e => Tick t (mk_Ticks ts e)

/- HOL4: Overload nv_rel = “LIST_REL (λ(n1:varN,v1) (n2,v2). n1 = n2 ∧ v_rel v1 v2)” -/
abbrev nv_rel : List (varN × v) → List (varN × v) → Prop :=
  LIST_REL (fun x y => x.1 = y.1 ∧ v_rel x.2 y.2)

/- HOL4: match_rel r1 r2 ⇔
    case (r1, r2) of
    | (Match env1, Match env2) => nv_rel env1 env2
    | (No_match, No_match) => T
    | (Match_type_error, Match_type_error) => T
    | _ => F -/
def match_rel : match_result (List (varN × v)) → match_result (List (varN × v)) → Prop
  | Match a, Match b => nv_rel a b
  | No_match, No_match | Match_type_error, Match_type_error => True
  | _, _ => False

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

theorem indexed {α β : Type} [Nonempty α] [Nonempty β] {R : α → β → Prop}
    {xs : List α} {ys : List β} :
    LIST_REL R xs ys ↔ LENGTH xs = LENGTH ys ∧
      ∀ i, i < LENGTH xs → R (EL i xs) (EL i ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL, LENGTH]
  | cons a xs ih =>
    cases ys with
    | nil => simp [LIST_REL, LENGTH]
    | cons b ys =>
      rw [LIST_REL, ih]
      simp only [LENGTH, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨h, l, r⟩
        refine ⟨l, ?_⟩
        rintro (_ | i) hi
        · exact h
        · exact r i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨l, r⟩
        exact ⟨r 0 (Nat.zero_lt_succ _), l, fun i hi => r (i+1) (Nat.succ_lt_succ hi)⟩

theorem basic {x y : v} (h : simple_basic_val_rel x y)
    (r : LIST_REL v_rel (v_container_xs x) (v_container_xs y)) : v_rel x y :=
  .basic h (indexed.mp r).1 (indexed.mp r).2

theorem noncl (x y : v) (hx : ¬ isClosure x) :
    v_rel x y ↔ simple_basic_val_rel x y ∧ LIST_REL v_rel (v_container_xs x) (v_container_xs y) := by
  constructor
  · intro h
    cases h with
    | basic h l r => exact ⟨h, indexed.mpr ⟨l, r⟩⟩
    | closure | recclosure => simp [isClosure] at hx
  · exact fun h => basic h.1 h.2

theorem shapes {x y : v} (h : v_rel x y) : isClosure x = isClosure y := by
  cases h with
  | basic h _ _ =>
    cases x <;> cases y <;> simp_all [simple_basic_val_rel, isClosure]
  | closure | recclosure => simp [isClosure]

theorem basic_symm (x y : v) : simple_basic_val_rel x y ↔ simple_basic_val_rel y x := by
  cases x <;> cases y <;> simp [simple_basic_val_rel, eq_comm]

theorem right_basic (x y : v) (hy : ¬isClosure y) :
    v_rel x y ↔ simple_basic_val_rel x y ∧ LIST_REL v_rel (v_container_xs x) (v_container_xs y) := by
  constructor
  · intro h
    exact (noncl _ _ (by rw [shapes h]; exact hy)).mp h
  · exact fun h => basic h.1 h.2

theorem nullary {x y : v} (h : v_rel x y) (c : Option (ctor_id × type_id)) :
    x = Conv c [] ↔ y = Conv c [] := by
  constructor
  · rintro rfl
    obtain ⟨⟨zs, rfl⟩, hr⟩ := (noncl _ _ (by simp [isClosure])).mp h
    cases zs <;> first | rfl | contradiction
  · rintro rfl
    obtain ⟨hs, hr⟩ := (right_basic _ _ (by simp [isClosure])).mp h
    obtain ⟨zs, rfl⟩ := (basic_symm _ _).mp hs
    cases zs <;> first | rfl | contradiction

theorem relatedCases {motive : v → v → Prop} {x y : v} (h : v_rel x y)
    (lit : ∀ l, motive (Litv l) (Litv l))
    (con : ∀ c xs ys, LIST_REL v_rel xs ys → motive (Conv c xs) (Conv c ys))
    (cl : ∀ a b n e, env_rel a b → motive (Closure a n (remove_ticks_exp e)) (Closure b n e))
    (reccl : ∀ a b fs n, env_rel a b → motive (Recclosure a (remove_ticks_funs fs) n) (Recclosure b fs n))
    (loc : ∀ b n, motive (Loc b n) (Loc b n))
    (vec : ∀ xs ys, LIST_REL v_rel xs ys → motive (Vectorv xs) (Vectorv ys)) :
    motive x y := by
  cases h with
  | closure h => exact cl _ _ _ _ h
  | recclosure h => exact reccl _ _ _ _ h
  | basic h l r =>
    have rel := indexed.mpr ⟨l, r⟩
    cases x <;> simp only [simple_basic_val_rel] at h
    · subst y; exact lit _
    · obtain ⟨_, rfl⟩ := h; exact con _ _ _ rel
    · subst y; exact loc _ _
    · obtain ⟨_, rfl⟩ := h; exact vec _ _ rel

theorem reorder {A B C D : Prop} (h : A ∧ B ∧ C ∧ D) : A ∧ C ∧ D ∧ B :=
  ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: (v_rel (Litv l) v2 ⇔ v2 = Litv l ∧ v_container_xs v2 = []) ∧
  (v_rel (Conv o' l) v2 ⇔ (∃vs2. v2 = Conv o' vs2) ∧ LIST_REL v_rel l (v_container_xs v2)) ∧
  (v_rel (Closure e m e0) v2 ⇔ ∃env2 e'. e0 = remove_ticks_exp e' ∧ v2 = Closure env2 m e' ∧ env_rel e env2) ∧
  (v_rel (Recclosure e l m) v2 ⇔ ∃env2 fs. l = remove_ticks_funs fs ∧ v2 = Recclosure env2 fs m ∧ env_rel e env2) ∧
  (v_rel (Loc b n) v2 ⇔ v2 = Loc b n ∧ v_container_xs v2 = []) ∧
  (v_rel (Vectorv l) v2 ⇔ (∃vs2. v2 = Vectorv vs2) ∧ LIST_REL v_rel l (v_container_xs v2)) -/
theorem v_rel_l_cases (v2 : v) (l : ast.lit) (o' : Option (ctor_id × type_id))
    (vs : List v) (e : environment v) (m : varN) (e0 : exp)
    (funs : List (varN × varN × exp)) (b : Prop) (n : Nat) :
    (v_rel (Litv l) v2 ↔ v2 = Litv l ∧ v_container_xs v2 = []) ∧
    (v_rel (Conv o' vs) v2 ↔ (∃ vs2, v2 = Conv o' vs2) ∧ LIST_REL v_rel vs (v_container_xs v2)) ∧
    (v_rel (Closure e m e0) v2 ↔
      ∃ env2 e', e0 = remove_ticks_exp e' ∧ v2 = Closure env2 m e' ∧ env_rel e env2) ∧
    (v_rel (Recclosure e funs m) v2 ↔
      ∃ env2 fs, funs = remove_ticks_funs fs ∧ v2 = Recclosure env2 fs m ∧ env_rel e env2) ∧
    (v_rel (Loc b n) v2 ↔ v2 = Loc b n ∧ v_container_xs v2 = []) ∧
    (v_rel (Vectorv vs) v2 ↔ (∃ vs2, v2 = Vectorv vs2) ∧ LIST_REL v_rel vs (v_container_xs v2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [noncl _ _ (by simp [isClosure])]
    cases v2 <;> simp [simple_basic_val_rel, v_container_xs, LIST_REL]
  · exact noncl _ _ (by simp [isClosure])
  · constructor
    · intro h
      cases h with
      | basic h => contradiction
      | closure h => exact ⟨_, _, rfl, rfl, h⟩
    · rintro ⟨_, _, rfl, rfl, h⟩
      exact .closure h
  · constructor
    · intro h
      cases h with
      | basic h => contradiction
      | recclosure h => exact ⟨_, _, rfl, rfl, h⟩
    · rintro ⟨_, _, rfl, rfl, h⟩
      exact .recclosure h
  · rw [noncl _ _ (by simp [isClosure])]
    cases v2 <;> simp [simple_basic_val_rel, v_container_xs, LIST_REL]
  · exact noncl _ _ (by simp [isClosure])

/- HOL4: env_rel env1 env2 ⇔ nv_rel env1.v env2.v -/
theorem env_rel_def (env1 env2 : environment v) :
    env_rel env1 env2 ↔ nv_rel env1.v env2.v := by
  unfold nv_rel
  rw [indexed]
  constructor
  · rintro ⟨l, a, b⟩
    exact ⟨l, fun i hi => ⟨a i hi, b i hi⟩⟩
  · rintro ⟨l, r⟩
    exact ⟨l, fun i hi => (r i hi).1, fun i hi => (r i hi).2⟩

/- HOL4: simple_val_rel v_rel -/
theorem simple_val_rel : flatProps.simple_val_rel v_rel := by
  exact ⟨fun _ _ => shapes, noncl⟩

/- HOL4: simple_state_rel v_rel state_rel -/
theorem simple_state_rel {κ φ : Type} :
    flatProps.simple_state_rel v_rel (@state_rel κ φ) := by
  exact ⟨fun _ _ h => h.2.1,
    fun _ _ _ _ ⟨h,r⟩ => ⟨h.1,r,h.2.2⟩,
    fun _ _ h => h.2.2.2.2.1,
    fun _ _ _ _ ⟨h,r⟩ => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,r,h.2.2.2.2.2⟩,
    fun _ _ h => h.2.2.1,
    fun _ _ _ _ ⟨h,r⟩ => ⟨h.1,h.2.1,r,h.2.2.2⟩,
    fun _ _ h => h.2.2.2.1,
    fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.1,rfl,h.2.2.2.2⟩⟩

/- HOL4: ∀s1 vs1 t1 r1 s2 vs2.
    do_app s1 op vs1 = SOME (t1,r1) ⇒
    state_rel s1 s2 ∧ LIST_REL v_rel vs1 vs2 ⇒
    ∃t2 r2. result_rel v_rel v_rel r1 r2 ∧ state_rel t1 t2 ∧ do_app s2 op vs2 = SOME (t2,r2) -/
theorem do_app_thm {κ φ : Type} (op : flatLang.op) :
    ∀ (s1 : state κ φ) vs1 t1 r1 s2 vs2,
      do_app s1 op vs1 = some (t1, r1) →
      state_rel s1 s2 ∧ LIST_REL v_rel vs1 vs2 →
      ∃ t2 r2, semanticPrimitivesProps.result_rel v_rel v_rel r1 r2 ∧
        state_rel t1 t2 ∧ do_app s2 op vs2 = some (t2, r2) := by
  exact simple_do_app_thm v_rel state_rel op ⟨flat_ticksProof.simple_val_rel, flat_ticksProof.simple_state_rel⟩

/- HOL4: state_rel t s ⇒ state_rel (dec_clock t) (dec_clock s) -/
theorem state_rel_dec_clock {κ φ : Type} (t s : state κ φ) :
    state_rel t s → state_rel (dec_clock t) (dec_clock s) := by
  intro h
  exact ⟨congrArg (· - 1) h.1, h.2⟩

/- HOL4: ∀xs ys n.
    LIST_REL (λ(n1,v1) (n2,v2). n1 = n2 ∧ v_rel v1 v2) xs ys ⇒
    OPTREL v_rel (ALOOKUP xs n) (ALOOKUP ys n) -/
theorem env_rel_ALOOKUP {α : Type} :
    ∀ (xs ys : List (α × v)) (n : α),
      LIST_REL (fun (x y : α × v) => x.1 = y.1 ∧ v_rel x.2 y.2) xs ys →
      OPTREL v_rel (ALOOKUP xs n) (ALOOKUP ys n) := by
  intro xs
  induction xs with
  | nil => intro ys n; cases ys <;> simp [LIST_REL, ALOOKUP, OPTREL]
  | cons x xs ih =>
    rintro (_ | ⟨y,ys⟩) n h
    · contradiction
    obtain ⟨a,b⟩ := x
    obtain ⟨c,d⟩ := y
    simp only [LIST_REL] at h
    obtain ⟨⟨rfl, hr⟩, ht⟩ := h
    simp only [ALOOKUP]
    split
    · exact hr
    · exact ih ys n ht

/- HOL4: ∀x. ∃ts y. x = mk_Ticks ts y ∧ (∀t e. y ≠ Tick t e) ∧
             remove_ticks_exp x = remove_ticks_exp y -/
theorem remove_ticks_exp_cases :
    ∀ x, ∃ ts y, x = mk_Ticks ts y ∧ (∀ t e, y ≠ Tick t e) ∧
      remove_ticks_exp x = remove_ticks_exp y := by
  intro x
  induction x using remove_ticks_exp.induct (motive_2 := fun _ => True)
      (motive_3 := fun _ => True) (motive_4 := fun _ => True) with
  | case1 t e ih =>
    obtain ⟨ts, y, rfl, hy, he⟩ := ih
    exact ⟨t :: ts, y, rfl, hy, by rw [remove_ticks_exp, he]⟩
  | _ => first | trivial | exact ⟨[], _, rfl, by simp, rfl⟩

/- HOL4: ∀ts env s e.
    evaluate env s [mk_Ticks ts e] =
      case evaluate env s [e] of
      | (s1, Rval vs) =>
          if s1.clock < LENGTH ts
          then (s1 with clock := 0, Rerr (Rabort Rtimeout_error))
          else (s1 with clock := s1.clock - LENGTH ts, Rval vs)
      | res => res -/
theorem evaluate_mk_Ticks {κ φ : Type} :
    ∀ ts env (s : state κ φ) e,
      evaluate env s [mk_Ticks ts e] =
        match evaluate env s [e] with
        | (s1, .Rval vs) =>
          if s1.clock < LENGTH ts then ({ s1 with clock := 0 }, .Rerr (.Rabort .Rtimeout_error))
          else ({ s1 with clock := s1.clock - LENGTH ts }, .Rval vs)
        | res => res := by
  intro ts env s e
  induction ts with
  | nil =>
    simp only [mk_Ticks]
    cases evaluate env s [e] with
    | mk u r => cases r <;> simp [LENGTH]
  | cons t ts ih =>
    rw [mk_Ticks, evaluate.eq_14, ih]
    obtain ⟨u, r⟩ := evaluate env s [e]
    cases r with
    | Rerr => rfl
    | Rval vs =>
      simp only [LENGTH, List.length_cons, dec_clock]
      by_cases h : u.clock < ts.length
      · simp [h, Nat.lt_succ_of_lt h]
      · rw [if_neg h]
        by_cases g : u.clock = ts.length
        · simp [g]
        · simp [show u.clock - ts.length ≠ 0 by omega, show ¬u.clock < ts.length+1 by omega, Nat.sub_sub]

/- HOL4: (∃ck s2 r1. evaluate env (s with clock := s.clock + ck) [y] = (s2,r1) ∧
              result_rel (LIST_REL v_rel) v_rel r2 r1 ∧ state_rel t2 s2) ⇒
  (∃ck s2 r1. evaluate env (s with clock := s.clock + ck) [mk_Ticks ts y] =
              (s2,r1) ∧ result_rel (LIST_REL v_rel) v_rel r2 r1 ∧
              state_rel t2 s2) -/
theorem mk_Ticks_suff {κ φ : Type} (env : environment v) (s : state κ φ) (y : exp)
    (r2 : semanticPrimitives.result (List v) v) (t2 : state κ φ) (ts : List backend_common.tra) :
    (∃ ck s2 r1, evaluate env { s with clock := s.clock + ck } [y] = (s2, r1) ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel r2 r1 ∧ state_rel t2 s2) →
    (∃ ck s2 r1, evaluate env { s with clock := s.clock + ck } [mk_Ticks ts y] = (s2, r1) ∧
      semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel r2 r1 ∧ state_rel t2 s2) := by
  rintro ⟨k, u, r, h, hr, hs⟩
  cases r with
  | Rerr err =>
    exact ⟨k, u, _, by rw [evaluate_mk_Ticks, h], hr, hs⟩
  | Rval vs =>
    have a := (evaluate_add_to_clock (LENGTH ts)).1 env
      {s with clock := s.clock + k} [y] u (.Rval vs) ⟨h, by simp⟩
    refine ⟨k + LENGTH ts, u, .Rval vs, ?_, hr, hs⟩
    rw [evaluate_mk_Ticks, ← Nat.add_assoc, a]
    simp

/- HOL4: state_rel t s ⇒
  OPTREL (sv_rel v_rel) (store_lookup n t.refs) (store_lookup n s.refs) -/
theorem state_rel_store_lookup {κ φ : Type} (t s : state κ φ) (n : Nat) :
    state_rel t s →
    OPTREL (sv_rel v_rel) (semanticPrimitives.store_lookup n t.refs)
      (semanticPrimitives.store_lookup n s.refs) := by
  intro h
  obtain ⟨l, r⟩ := indexed.mp h.2.1
  unfold semanticPrimitives.store_lookup
  rw [← l]
  split
  · exact r n ‹_›
  · exact True.intro

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

variable {κ φ : Type}

def PatSim (t s : state κ φ) (p : pat) : Prop :=
  ∀ x y a b, v_rel x y → nv_rel a b → match_rel (pmatch t p x a) (pmatch s p y b)

def PatsSim (t s : state κ φ) (ps : List pat) : Prop :=
  ∀ xs ys a b, LIST_REL v_rel xs ys → nv_rel a b →
    match_rel (pmatch_list t ps xs a) (pmatch_list s ps ys b)

theorem pats {t s : state κ φ} (_hs : state_rel t s) (ps : List pat)
    (ih : ∀ p ∈ ps, PatSim t s p) : PatsSim t s ps := by
  induction ps with
  | nil =>
    intro xs ys a b h ha
    cases xs <;> cases ys <;> first | contradiction | exact ha | trivial
  | cons p ps tail =>
    intro xs ys a b h ha
    cases xs <;> cases ys <;> first | contradiction | trivial | skip
    rename_i x xs y ys
    have hp := ih p (by simp) x y a b h.1 ha
    specialize tail (fun q hq => ih q (by simp [hq])) xs ys
    rw [pmatch_list, pmatch_list]
    generalize pmatch t p x a = u at hp ⊢
    generalize pmatch s p y b = w at hp ⊢
    cases u <;> cases w <;> simp only [match_rel] at hp <;> try contradiction
    all_goals first | exact tail _ _ h.2 hp | trivial | skip
    have q := tail a b h.2 ha
    generalize pmatch_list t ps xs a = u at q ⊢
    generalize pmatch_list s ps ys b = w at q ⊢
    cases u <;> cases w <;> simp [match_rel] at *

theorem patSim {t s : state κ φ} (hs : state_rel t s) (p : pat) : PatSim t s p := by
  intro x y a b h ha
  cases p with
  | Pany => exact ha
  | Pvar n => exact ⟨⟨rfl,h⟩,ha⟩
  | Plit l =>
    apply relatedCases h <;> intros <;> try trivial
    rw [pmatch, pmatch]
    (repeat' split) <;> first | exact ha | trivial
  | Pcon c ps =>
    apply relatedCases h <;> intros <;> try trivial
    rename_i d xs ys hr
    rw [pmatch, pmatch, (indexed.mp hr).1]
    (repeat' split) <;> try trivial
    exact pats hs ps (fun q hq => patSim hs q) xs ys a b hr ha
  | Pas p i =>
    rw [pmatch, pmatch]
    exact patSim hs p x y _ _ h ⟨⟨rfl,h⟩,ha⟩
  | Pref p =>
    apply relatedCases h <;> intros <;> try trivial
    rename_i c n
    have r := state_rel_store_lookup t s n hs
    rw [pmatch, pmatch]
    generalize semanticPrimitives.store_lookup n t.refs = u at r ⊢
    generalize semanticPrimitives.store_lookup n s.refs = w at r ⊢
    cases u <;> cases w <;> simp only [OPTREL] at r <;> first | contradiction | trivial | skip
    rename_i u w
    cases u <;> cases w <;> simp only [sv_rel] at r <;> first | contradiction | trivial | skip
    exact patSim hs p _ _ a b r ha
termination_by sizeOf p
decreasing_by all_goals hol_decr

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: (∀(t:('c,'ffi) flatSem$state) p v1 bs1 s v2 bs2.
     state_rel t s ∧ v_rel v1 v2 ∧ nv_rel bs1 bs2 ⇒
     match_rel (pmatch t p v1 bs1) (pmatch s p v2 bs2)) ∧
  (∀(t:('c,'ffi) flatSem$state) ps vs1 bs1 s vs2 bs2.
     state_rel t s ∧ LIST_REL v_rel vs1 vs2 ∧ nv_rel bs1 bs2 ⇒
     match_rel (pmatch_list t ps vs1 bs1) (pmatch_list s ps vs2 bs2)) -/
theorem pmatch_thm {κ φ : Type} :
    (∀ (t : state κ φ) p v1 bs1 s v2 bs2,
      state_rel t s ∧ v_rel v1 v2 ∧ nv_rel bs1 bs2 →
      match_rel (pmatch t p v1 bs1) (pmatch s p v2 bs2)) ∧
    (∀ (t : state κ φ) ps vs1 bs1 s vs2 bs2,
      state_rel t s ∧ LIST_REL v_rel vs1 vs2 ∧ nv_rel bs1 bs2 →
      match_rel (pmatch_list t ps vs1 bs1) (pmatch_list s ps vs2 bs2)) := by
  exact ⟨fun _ p x a _ y b ⟨hs,h,r⟩ => patSim hs p x y a b h r,
    fun _ ps xs a _ ys b ⟨hs,h,r⟩ => pats hs ps (fun p _ => patSim hs p) xs ys a b h r⟩

/- HOL4: ∀pes (t:('c,'ffi) flatSem$state) s v1 v2.
    state_rel t s ∧ v_rel v1 v2 ⇒
    case pmatch_rows (remove_ticks_pes pes) t v1 of
    | Match (env1, p, e1) =>
        ∃env2 e2. pmatch_rows pes s v2 = Match (env2, p, e2) ∧
                  nv_rel env1 env2 ∧ e1 = remove_ticks_exp e2
    | No_match => pmatch_rows pes s v2 = No_match
    | Match_type_error => pmatch_rows pes s v2 = Match_type_error -/
theorem pmatch_rows_thm {κ φ : Type} :
    ∀ pes (t : state κ φ) s v1 v2,
      state_rel t s ∧ v_rel v1 v2 →
      match pmatch_rows (remove_ticks_pes pes) t v1 with
      | Match (env1, p, e1) =>
        ∃ env2 e2, pmatch_rows pes s v2 = Match (env2, p, e2) ∧
          nv_rel env1 env2 ∧ e1 = remove_ticks_exp e2
      | No_match => pmatch_rows pes s v2 = No_match
      | Match_type_error => pmatch_rows pes s v2 = Match_type_error := by
  intro pes t s x y h
  induction pes with
  | nil => rfl
  | cons pe ps ih =>
    obtain ⟨p,e⟩ := pe
    have r := pmatch_thm.1 t p x [] s y [] ⟨h.1,h.2,True.intro⟩
    rw [remove_ticks_pes, pmatch_rows, pmatch_rows]
    generalize pmatch t p x [] = u at r ⊢
    generalize pmatch s p y [] = w at r ⊢
    cases u <;> cases w <;> simp only [match_rel] at r <;> try contradiction
    all_goals first | rfl | exact ih | skip
    generalize pmatch_rows (remove_ticks_pes ps) t x = z at ih ⊢
    cases z with
    | No_match => rw [ih]; exact ⟨_,e,rfl,r,rfl⟩
    | Match_type_error => rw [ih]
    | Match a =>
      obtain ⟨bs,q,f⟩ := a
      obtain ⟨_,_,eq,_,_⟩ := ih
      rw [eq]
      exact ⟨_,e,rfl,r,rfl⟩

/- HOL4: ∀fs. find_recfun n (remove_ticks_funs fs) =
       OPTION_MAP (λ(x,e). (x, remove_ticks_exp e)) (find_recfun n fs) -/
theorem find_recfun_remove_ticks_funs (n : varN) :
    ∀ fs, semanticPrimitives.find_recfun n (remove_ticks_funs fs) =
      OPTION_MAP (fun (x, e) => (x, remove_ticks_exp e)) (semanticPrimitives.find_recfun n fs) := by
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a,b,c⟩ := f
    simp only [remove_ticks_funs, semanticPrimitives.find_recfun, ih]
    split <;> rfl

/- HOL4: ∀fs. MAP FST (remove_ticks_funs fs) = MAP FST fs -/
theorem MAP_FST_remove_ticks_funs :
    ∀ fs, MAP Prod.fst (remove_ticks_funs fs) = MAP Prod.fst fs := by
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a,b,c⟩ := f
    simp [remove_ticks_funs, MAP] at * 
    exact ih

/- HOL4: env_rel env1 env2 ∧ nv_rel xs ys ⇒
  nv_rel (build_rec_env (remove_ticks_funs fs) env1 xs)
         (build_rec_env fs env2 ys) -/
theorem build_rec_env_rel (env1 env2 : environment v) (xs ys : List (varN × v))
    (fs : List (varN × varN × exp)) :
    env_rel env1 env2 ∧ nv_rel xs ys →
    nv_rel (build_rec_env (remove_ticks_funs fs) env1 xs) (build_rec_env fs env2 ys) := by
  rintro ⟨h, r⟩
  unfold build_rec_env FOLDR
  have aux (ls : List (varN × varN × exp)) :
      nv_rel ((remove_ticks_funs ls).foldr (fun p z => (p.1, Recclosure env1 (remove_ticks_funs fs) p.1) :: z) xs)
        (ls.foldr (fun p z => (p.1, Recclosure env2 fs p.1) :: z) ys) := by
    induction ls with
    | nil => exact r
    | cons f ls ih =>
      obtain ⟨a,b,c⟩ := f
      rw [remove_ticks_funs]
      exact ⟨⟨rfl, .recclosure h⟩, ih⟩
  exact aux fs

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

theorem twoArgs {P : List v → List v → Prop} {xs ys : List v}
    (h : LIST_REL v_rel xs ys)
    (nil : P [] [])
    (one : ∀ x y, P [x] [y])
    (two : ∀ x y a b, v_rel x y → v_rel a b → P [x,a] [y,b])
    (many : ∀ x y a b c d as' bs', P (x::a::c::as') (y::b::d::bs')) : P xs ys := by
  match xs, ys with
  | [], [] => exact nil
  | [x], [y] => exact one x y
  | [x,a], [y,b] => exact two x y a b h.1 h.2.1
  | x::a::c::as', y::b::d::bs' => exact many x y a b c d as' bs'
  | [], _::_ | _::_, [] => contradiction
  | [_], _::_::_ | _::_::_, [_] => exact False.elim h.2
  | [_,_], _::_::_::_ | _::_::_::_, [_,_] => exact False.elim h.2.2

theorem opappRel {xs ys : List v} (h : LIST_REL v_rel xs ys) :
    OPTREL (fun p q => env_rel p.1 q.1 ∧ p.2 = remove_ticks_exp q.2)
      (do_opapp xs) (do_opapp ys) := by
  apply twoArgs h
  · trivial
  · intro x y; cases x <;> cases y <;> trivial
  · intro x y a b hr ha
    apply relatedCases hr
    · intros; trivial
    · intros; trivial
    · intro u w n e he
      exact ⟨(env_rel_def _ _).mpr ⟨⟨rfl, ha⟩, (env_rel_def _ _).mp he⟩, rfl⟩
    · intro u w fs n he
      rw [do_opapp, do_opapp, MAP_FST_remove_ticks_funs, find_recfun_remove_ticks_funs]
      split
      · cases semanticPrimitives.find_recfun n fs with
        | none => trivial
        | some p =>
          obtain ⟨m,e⟩ := p
          exact ⟨(env_rel_def _ _).mpr ⟨⟨rfl, ha⟩,
            build_rec_env_rel _ _ _ _ fs ⟨he, (env_rel_def _ _).mp he⟩⟩, rfl⟩
      · trivial
    · intros; trivial
    · intros; trivial
  · intro x y a b c d xs ys; cases x <;> cases y <;> trivial

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: do_opapp vs1 = SOME (env1, e1) ∧ LIST_REL v_rel vs1 vs2 ⇒
  ∃env2 e2. do_opapp vs2 = SOME (env2, e2) ∧ env_rel env1 env2 ∧
            e1 = remove_ticks_exp e2 -/
theorem do_opapp_thm (vs1 : List v) (env1 : environment v) (e1 : exp) (vs2 : List v) :
    do_opapp vs1 = some (env1, e1) ∧ LIST_REL v_rel vs1 vs2 →
    ∃ env2 e2, do_opapp vs2 = some (env2, e2) ∧ env_rel env1 env2 ∧
      e1 = remove_ticks_exp e2 := by
  rintro ⟨e,h⟩
  have r := opappRel h
  rw [e] at r
  generalize do_opapp vs2 = z at r ⊢
  cases z with
  | none => contradiction
  | some p => exact ⟨p.1, p.2, rfl, r⟩

/- HOL4: env_rel env1 env2 ∧ v_rel v1 v2 ⇒
  env_rel (env1 with v updated_by opt_bind n v1)
          (env2 with v updated_by opt_bind n v2) -/
theorem env_rel_opt_bind (env1 env2 : environment v) (v1 v2 : v) (n : Option varN) :
    env_rel env1 env2 ∧ v_rel v1 v2 →
    env_rel { env1 with v := opt_bind n v1 env1.v }
            { env2 with v := opt_bind n v2 env2.v } := by
  rintro ⟨h,r⟩
  apply (env_rel_def _ _).mpr
  cases n with
  | none => exact (env_rel_def _ _).mp h
  | some n => exact ⟨⟨rfl, r⟩, (env_rel_def _ _).mp h⟩

/- HOL4: v_rel x y ⇒ (x = Unitv ⇔ y = Unitv) -/
theorem v_rel_Unitv (x y : v) : v_rel x y → (x = Unitv ↔ y = Unitv) := by
  intro h
  exact nullary h none

/- HOL4: ∀v1 v2 e2 e3.
  v_rel v1 v2 ⇒
  do_if v1 (remove_ticks_exp e2) (remove_ticks_exp e3) =
  OPTION_MAP remove_ticks_exp (do_if v2 e2 e3) -/
theorem do_if_thm :
    ∀ v1 v2 e2 e3, v_rel v1 v2 →
      do_if v1 (remove_ticks_exp e2) (remove_ticks_exp e3) =
      OPTION_MAP remove_ticks_exp (do_if v2 e2 e3) := by
  intro x y a b h
  unfold do_if Boolv
  rw [nullary h, nullary h]
  (repeat' split) <;> rfl

/- HOL4: remove_ticks_decs ds = [] ⇔ ds = [] -/
theorem remove_ticks_decs_NIL (ds : List exp) :
    remove_ticks_decs ds = [] ↔ ds = [] := by
  cases ds <;> simp [remove_ticks_decs, remove_ticks_exps]

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

theorem reverseSimple : flatProps.simple_val_rel (fun x y => v_rel y x) := by
  refine ⟨fun _ _ h => (shapes h).symm, ?_⟩
  intro x y hx
  change v_rel y x ↔ _
  rw [right_basic _ _ hx, basic_symm, indexed, indexed]
  constructor
  · rintro ⟨a,l,r⟩
    exact ⟨a,l.symm,fun i hi => r i (l.symm ▸ hi)⟩
  · rintro ⟨a,l,r⟩
    exact ⟨a,l.symm,fun i hi => r i (l.symm ▸ hi)⟩

theorem wordsCons {x y : v} {xs ys : Option (List v)} {ns : List word64}
    (h : v_rel x y)
    (ih : ∀ n tail, ns = n :: tail →
      (xs = some (MAP (Litv ∘ ast.Word64) tail) ↔ ys = some (MAP (Litv ∘ ast.Word64) tail))) :
    OPTION_MAP (List.cons x) xs = some (MAP (Litv ∘ ast.Word64) ns) ↔
      OPTION_MAP (List.cons y) ys = some (MAP (Litv ∘ ast.Word64) ns) := by
  cases ns with
  | nil => cases xs <;> cases ys <;> simp [OPTION_MAP,MAP]
  | cons n ns =>
    have eq : x = Litv (.Word64 n) ↔ y = Litv (.Word64 n) := by
      apply relatedCases h <;> intros <;> simp
    specialize ih n ns rfl
    cases xs <;> cases ys <;> simp [OPTION_MAP,MAP,eq] at * <;> grind

theorem wordList {x y : v} (h : v_rel x y) (ns : List word64) :
    v_to_list x = some (MAP (Litv ∘ ast.Word64) ns) ↔
    v_to_list y = some (MAP (Litv ∘ ast.Word64) ns) := by
  induction ns generalizing x y with
  | nil | cons =>
    apply relatedCases h <;> intros <;> try rfl
    rename_i c xs ys hr
    rcases c with _ | ⟨c,t⟩
    · rfl
    apply twoArgs hr
    · rfl
    · intros; rfl
    · intro a b x y ha hx
      rw [v_to_list, v_to_list]
      split
      · apply wordsCons ha
        intro n tail eq
        first | contradiction | injection eq; subst_vars; apply_assumption; exact hx
      · rfl
    · intros; rfl

theorem wordConversion {x y : v} (h : v_rel x y) : v_to_words x = v_to_words y := by
  unfold v_to_words
  exact congrArg option_some (funext fun ns => propext (wordList h ns))

theorem evalRel {κ : Type} {xs ys : List v} {ic jc : install_config κ}
    (h : LIST_REL v_rel xs ys) (r : install_conf_rel jc ic) :
    OPTREL (fun p q => p.1 = remove_ticks_decs q.1 ∧ v_rel p.2.2 q.2.2 ∧
      install_conf_rel q.2.1 p.2.1) (do_eval xs ic) (do_eval ys jc) := by
  apply twoArgs h
  · trivial
  · intros; trivial
  · intro x y a b hr ha
    have hm : v_to_mlstring x = v_to_mlstring y := by
      apply relatedCases hr <;> intros <;> rfl
    have hw := wordConversion ha
    obtain ⟨co,cc⟩ := r
    simp only [do_eval, hm, hw, co, cc, Function.comp_apply, pure_co, PAIR_MAP, I,
      pure_cc, shift_seq]
    cases v_to_mlstring y <;> cases v_to_words b <;> try trivial
    simp only [ne_eq, remove_ticks_decs_NIL]
    generalize ic.compile (jc.compile_oracle 0).1 (remove_ticks_decs (jc.compile_oracle 0).2) = res
    rcases res with _ | ⟨bytes, data, st⟩
    · trivial
    simp only
    split <;> try trivial
    exact ⟨rfl, basic ⟨[], rfl⟩ True.intro, rfl, rfl⟩
  · intros; trivial

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: do_eval vs1 t.eval_config = SOME (decs1, ec1, rv1) ∧
  state_rel t s ∧ LIST_REL v_rel vs1 vs2 ⇒
  ∃decs2 ec2 rv2.
    do_eval vs2 s.eval_config = SOME (decs2, ec2, rv2) ∧
    decs1 = remove_ticks_decs decs2 ∧ v_rel rv1 rv2 ∧
    state_rel (t with eval_config := ec1) (s with eval_config := ec2) -/
theorem do_eval_thm {κ φ : Type} (vs1 : List v) (t : state κ φ) (decs1 : List exp)
    (ec1 : install_config κ) (rv1 : v) (s : state κ φ) (vs2 : List v) :
    do_eval vs1 t.eval_config = some (decs1, ec1, rv1) ∧
    state_rel t s ∧ LIST_REL v_rel vs1 vs2 →
    ∃ decs2 ec2 rv2,
      do_eval vs2 s.eval_config = some (decs2, ec2, rv2) ∧
      decs1 = remove_ticks_decs decs2 ∧ v_rel rv1 rv2 ∧
      state_rel { t with eval_config := ec1 } { s with eval_config := ec2 } := by
  rintro ⟨e,hs,h⟩
  have a := evalRel h hs.2.2.2.2.2
  rw [e] at a
  generalize do_eval vs2 s.eval_config = z at a ⊢
  cases z with
  | none => contradiction
  | some p =>
    obtain ⟨ds,ec,x⟩ := p
    change _ ∧ _ ∧ install_conf_rel ec ec1 at a
    exact ⟨ds,ec,x,rfl,a.1,a.2.1,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,a.2.2⟩

/- HOL4: (v_rel v1 (Litv l) ⇔ simple_basic_val_rel v1 (Litv l) ∧ v_container_xs v1 = []) ∧
  (v_rel v1 (Conv o' l) ⇔ simple_basic_val_rel v1 (Conv o' l) ∧ LIST_REL v_rel (v_container_xs v1) l) ∧
  (v_rel v1 (Closure e m e0) ⇔
   simple_basic_val_rel v1 (Closure e m e0) ∧ v_container_xs v1 = [] ∨
   ∃env1. v1 = Closure env1 m (remove_ticks_exp e0) ∧ env_rel env1 e) ∧
  (v_rel v1 (Recclosure e l m) ⇔
   simple_basic_val_rel v1 (Recclosure e l m) ∧ v_container_xs v1 = [] ∨
   ∃env1. v1 = Recclosure env1 (remove_ticks_funs l) m ∧ env_rel env1 e) ∧
  (v_rel v1 (Loc b n) ⇔ simple_basic_val_rel v1 (Loc b n) ∧ v_container_xs v1 = []) ∧
  (v_rel v1 (Vectorv l) ⇔ simple_basic_val_rel v1 (Vectorv l) ∧ LIST_REL v_rel (v_container_xs v1) l) -/
theorem v_rel_r_cases (v1 : v) (l : ast.lit) (o' : Option (ctor_id × type_id))
    (vs : List v) (e : environment v) (m : varN) (e0 : exp)
    (funs : List (varN × varN × exp)) (b : Prop) (n : Nat) :
    (v_rel v1 (Litv l) ↔ simple_basic_val_rel v1 (Litv l) ∧ v_container_xs v1 = []) ∧
    (v_rel v1 (Conv o' vs) ↔
      simple_basic_val_rel v1 (Conv o' vs) ∧ LIST_REL v_rel (v_container_xs v1) vs) ∧
    (v_rel v1 (Closure e m e0) ↔
      simple_basic_val_rel v1 (Closure e m e0) ∧ v_container_xs v1 = [] ∨
      ∃ env1, v1 = Closure env1 m (remove_ticks_exp e0) ∧ env_rel env1 e) ∧
    (v_rel v1 (Recclosure e funs m) ↔
      simple_basic_val_rel v1 (Recclosure e funs m) ∧ v_container_xs v1 = [] ∨
      ∃ env1, v1 = Recclosure env1 (remove_ticks_funs funs) m ∧ env_rel env1 e) ∧
    (v_rel v1 (Loc b n) ↔ simple_basic_val_rel v1 (Loc b n) ∧ v_container_xs v1 = []) ∧
    (v_rel v1 (Vectorv vs) ↔
      simple_basic_val_rel v1 (Vectorv vs) ∧ LIST_REL v_rel (v_container_xs v1) vs) := by
  have empty (zs : List v) : LIST_REL v_rel zs [] ↔ zs = [] := by cases zs <;> simp [LIST_REL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [right_basic _ _ (by simp [isClosure])]
    exact and_congr_right fun _ => empty _
  · exact right_basic _ _ (by simp [isClosure])
  · constructor
    · intro h
      cases h with
      | basic h l r => exact .inl ⟨h, (empty _).mp (indexed.mpr ⟨l, r⟩)⟩
      | closure h => exact .inr ⟨_, rfl, h⟩
    · rintro (⟨h, r⟩ | ⟨_, rfl, h⟩)
      · exact basic h ((empty _).mpr r)
      · exact .closure h
  · constructor
    · intro h
      cases h with
      | basic h l r => exact .inl ⟨h, (empty _).mp (indexed.mpr ⟨l, r⟩)⟩
      | recclosure h => exact .inr ⟨_, rfl, h⟩
    · rintro (⟨h, r⟩ | ⟨_, rfl, h⟩)
      · exact basic h ((empty _).mpr r)
      · exact .recclosure h
  · rw [right_basic _ _ (by simp [isClosure])]
    exact and_congr_right fun _ => empty _
  · exact right_basic _ _ (by simp [isClosure])

/- HOL4: ∀xs ys. LIST_REL (λx y. R y x) xs ys ⇔ LIST_REL R ys xs -/
theorem LIST_REL_flip {α β : Type} (R : α → β → Prop) :
    ∀ xs ys, LIST_REL (fun x y => R y x) xs ys ↔ LIST_REL R ys xs := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL]
  | cons a xs ih => intro ys; cases ys <;> simp [LIST_REL, ih]

/- HOL4: OPTREL (λx y. R y x) = (λa b. OPTREL R b a) -/
theorem OPTREL_flip {α β : Type} (R : α → β → Prop) :
    OPTREL (fun x y => R y x) = (fun a b => OPTREL R b a) := by
  funext a b
  cases a <;> cases b <;> rfl

/- HOL4: simple_val_rel (λx y. v_rel y x) -/
theorem simple_val_rel_flip :
    flatProps.simple_val_rel (fun x y => v_rel y x) := by
  exact reverseSimple

/- HOL4: sv_rel (λx y. R y x) = (λa b. sv_rel R b a) -/
theorem sv_rel_flip {α β : Type} (R : α → β → Prop) :
    sv_rel (fun x y => R y x) = (fun a b => sv_rel R b a) := by
  funext a b
  cases a <;> cases b <;> simp [sv_rel, LIST_REL_flip, eq_comm]

/- HOL4: (sv_rel (λx y. v_rel y x) = (λa b. sv_rel v_rel b a)) ∧
  (OPTREL (λx y. v_rel y x) = (λa b. OPTREL v_rel b a)) ∧
  (∀xs ys. LIST_REL (λx y. v_rel y x) xs ys ⇔ LIST_REL v_rel ys xs) ∧
  (∀xs ys. LIST_REL (λx y. sv_rel v_rel y x) xs ys ⇔ LIST_REL (sv_rel v_rel) ys xs) ∧
  (∀xs ys. LIST_REL (λx y. OPTREL v_rel y x) xs ys ⇔ LIST_REL (OPTREL v_rel) ys xs) -/
theorem flip_v_rel_simps :
    (sv_rel (fun x y => v_rel y x) = (fun a b => sv_rel v_rel b a)) ∧
    (OPTREL (fun x y => v_rel y x) = (fun a b => OPTREL v_rel b a)) ∧
    (∀ xs ys, LIST_REL (fun x y => v_rel y x) xs ys ↔ LIST_REL v_rel ys xs) ∧
    (∀ xs ys, LIST_REL (fun x y => sv_rel v_rel y x) xs ys ↔ LIST_REL (sv_rel v_rel) ys xs) ∧
    (∀ xs ys, LIST_REL (fun x y => OPTREL v_rel y x) xs ys ↔ LIST_REL (OPTREL v_rel) ys xs) := by
  exact ⟨sv_rel_flip _, OPTREL_flip _, LIST_REL_flip _, LIST_REL_flip _, LIST_REL_flip _⟩

/- HOL4: simple_state_rel (λx y. v_rel y x) (λs t. state_rel t s) -/
theorem simple_state_rel_flip {κ φ : Type} :
    flatProps.simple_state_rel (fun x y => v_rel y x) (fun (s t : state κ φ) => state_rel t s) := by
  unfold flatProps.simple_state_rel
  simp only [sv_rel_flip, OPTREL_flip, LIST_REL_flip]
  exact ⟨fun _ _ h => h.2.1,
    fun _ _ _ _ ⟨h,r⟩ => ⟨h.1,r,h.2.2⟩,
    fun _ _ h => h.2.2.2.2.1,
    fun _ _ _ _ ⟨h,r⟩ => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,r,h.2.2.2.2.2⟩,
    fun _ _ h => h.2.2.1.symm,
    fun _ _ _ _ ⟨h,r⟩ => ⟨h.1,h.2.1,r.symm,h.2.2.2⟩,
    fun _ _ h => h.2.2.2.1.symm,
    fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.1,rfl,h.2.2.2.2⟩⟩

/- HOL4: ∀s1 vs1 t1 r1 s2 vs2.
    do_app s1 op vs1 = SOME (t1,r1) ⇒
    state_rel s2 s1 ∧ LIST_REL (λx y. v_rel y x) vs1 vs2 ⇒
    ∃t2 r2. result_rel (λx y. v_rel y x) (λx y. v_rel y x) r1 r2 ∧ state_rel t2 t1 ∧ do_app s2 op vs2 = SOME (t2,r2) -/
theorem do_app_flip_thm {κ φ : Type} (op : flatLang.op) :
    ∀ (s1 : state κ φ) vs1 t1 r1 s2 vs2,
      do_app s1 op vs1 = some (t1, r1) →
      state_rel s2 s1 ∧ LIST_REL (fun x y => v_rel y x) vs1 vs2 →
      ∃ t2 r2, semanticPrimitivesProps.result_rel (fun x y => v_rel y x)
        (fun x y => v_rel y x) r1 r2 ∧ state_rel t2 t1 ∧ do_app s2 op vs2 = some (t2, r2) := by
  exact simple_do_app_thm _ (fun (s t : state κ φ) => state_rel t s) op
    ⟨simple_val_rel_flip, simple_state_rel_flip⟩

/- HOL4: LIST_REL v_rel vs1 vs2 ∧ do_opapp vs1 = NONE ⇒ do_opapp vs2 = NONE -/
theorem do_opapp_NONE (vs1 vs2 : List v) :
    LIST_REL v_rel vs1 vs2 ∧ do_opapp vs1 = none → do_opapp vs2 = none := by
  rintro ⟨h,e⟩
  have r := opappRel h
  rw [e] at r
  generalize do_opapp vs2 = z at r ⊢
  cases z <;> first | rfl | contradiction

/- HOL4: state_rel t s ∧ LIST_REL v_rel vs1 vs2 ∧
  do_eval vs1 t.eval_config = NONE ⇒ do_eval vs2 s.eval_config = NONE -/
theorem do_eval_NONE {κ φ : Type} (t s : state κ φ) (vs1 vs2 : List v) :
    state_rel t s ∧ LIST_REL v_rel vs1 vs2 ∧
    do_eval vs1 t.eval_config = none → do_eval vs2 s.eval_config = none := by
  rintro ⟨hs,h,e⟩
  have a := evalRel h hs.2.2.2.2.2
  rw [e] at a
  generalize do_eval vs2 s.eval_config = z at a ⊢
  cases z <;> first | rfl | contradiction

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

theorem oneArg {P : List v → List v → Prop} {xs ys : List v} (h : LIST_REL v_rel xs ys)
    (nil : P [] []) (one : ∀ x y, v_rel x y → P [x] [y])
    (many : ∀ x y a b as' bs', P (x::a::as') (y::b::bs')) : P xs ys := by
  match xs, ys with
  | [], [] => exact nil
  | [x], [y] => exact one x y h.1
  | x::a::as', y::b::bs' => exact many x y a b as' bs'
  | [], _::_ | _::_, [] => contradiction
  | [_], _::_::_ | _::_::_, [_] => exact False.elim h.2

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: ∀t s vs1 vs2.
  state_rel t s ∧ LIST_REL v_rel vs1 vs2 ⇒
  case dest_thunk vs1 t.refs of
  | BadRef => dest_thunk vs2 s.refs = BadRef
  | NotThunk => dest_thunk vs2 s.refs = NotThunk
  | IsThunk m v => ∃w. dest_thunk vs2 s.refs = IsThunk m w ∧ v_rel v w -/
theorem dest_thunk_thm {κ φ : Type} :
    ∀ (t : state κ φ) s vs1 vs2,
      state_rel t s ∧ LIST_REL v_rel vs1 vs2 →
      match dest_thunk vs1 t.refs with
      | BadRef => dest_thunk vs2 s.refs = BadRef
      | NotThunk => dest_thunk vs2 s.refs = NotThunk
      | IsThunk m x => ∃ w, dest_thunk vs2 s.refs = IsThunk m w ∧ v_rel x w := by
  rintro t s xs ys ⟨hs, h⟩
  apply oneArg h
  · rfl
  · intro x y hr
    apply relatedCases hr <;> intros <;> try rfl
    rename_i b n
    have r := state_rel_store_lookup t s n hs
    rw [dest_thunk, dest_thunk]
    generalize semanticPrimitives.store_lookup n t.refs = u at r ⊢
    generalize semanticPrimitives.store_lookup n s.refs = w at r ⊢
    cases u <;> cases w <;> simp only [OPTREL] at r <;>
      try contradiction
    · rfl
    rename_i a c
    cases a <;> cases c <;> simp only [sv_rel] at r <;> try contradiction
    all_goals try rfl
    obtain ⟨rfl, hxy⟩ := r
    rename_i m _ _
    cases m <;> by_cases hb : b <;> simp only [hb, if_true, if_false] <;> first | rfl | exact ⟨_, rfl, hxy⟩
  · intro x y a b xs ys; cases x <;> cases y <;> rfl

/- HOL4: ∀t s vs1 vs2 ws1 ws2.
  state_rel t s ∧ LIST_REL v_rel vs1 vs2 ∧ LIST_REL v_rel ws1 ws2 ⇒
  case update_thunk vs1 t.refs ws1 of
  | NONE => update_thunk vs2 s.refs ws2 = NONE
  | SOME r1 => ∃r2. update_thunk vs2 s.refs ws2 = SOME r2 ∧
                    state_rel (t with refs := r1) (s with refs := r2) -/
theorem update_thunk_thm {κ φ : Type} :
    ∀ (t : state κ φ) s vs1 vs2 ws1 ws2,
      state_rel t s ∧ LIST_REL v_rel vs1 vs2 ∧ LIST_REL v_rel ws1 ws2 →
      match update_thunk vs1 t.refs ws1 with
      | none => update_thunk vs2 s.refs ws2 = none
      | some r1 => ∃ r2, update_thunk vs2 s.refs ws2 = some r2 ∧
          state_rel { t with refs := r1 } { s with refs := r2 } := by
  rintro t s xs ys ws zs ⟨hs,h,r⟩
  apply oneArg h
  · rfl
  · intro x y hr
    apply relatedCases hr <;> intros <;> try rfl
    rename_i b n
    apply oneArg r
    · rfl
    · intro a c ha
      rw [update_thunk, update_thunk]
      by_cases hb : b
      · simp [hb]
      rw [if_neg hb, if_neg hb]
      have d := dest_thunk_thm t s [a] [c] ⟨hs, ha, True.intro⟩
      generalize dest_thunk [a] t.refs = z at d ⊢
      cases z with
      | BadRef => rw [d]
      | IsThunk m z =>
        obtain ⟨_, e, _⟩ := d
        rw [e]
      | NotThunk =>
        rw [d]
        have e := semanticPrimitivesProps.store_assign_OPTREL_sv_rel v_rel t.refs s.refs
          (.Thunk .Evaluated a) (.Thunk .Evaluated c) n ⟨hs.2.1, rfl, ha⟩
        simp only
        generalize semanticPrimitives.store_assign n (.Thunk .Evaluated a) t.refs = l at e ⊢
        generalize semanticPrimitives.store_assign n (.Thunk .Evaluated c) s.refs = m at e ⊢
        cases l <;> cases m <;>
          try contradiction
        · rfl
        · exact ⟨_, rfl, flat_ticksProof.simple_state_rel.2.1 _ _ _ _ ⟨hs, e⟩⟩
    · intros; rfl
  · intro x y a b xs ys; cases x <;> cases y <;> rfl

/- HOL4: evaluate_dec (s with clock := ck + s.clock) d = (s2, r) ∧
  r ≠ SOME (Rabort Rtimeout_error) ⇒
  evaluate_dec (s with clock := ck + ck' + s.clock) d =
    (s2 with clock := ck' + s2.clock, r) -/
theorem evaluate_dec_more_clock {κ φ : Type} (s : state κ φ) (ck : Nat) (d : exp)
    (s2 : state κ φ) (r : Option (semanticPrimitives.error_result v)) (ck' : Nat) :
    evaluate_dec { s with clock := ck + s.clock } d = (s2, r) ∧
    r ≠ some (.Rabort .Rtimeout_error) →
    evaluate_dec { s with clock := ck + ck' + s.clock } d =
      ({ s2 with clock := ck' + s2.clock }, r) := by
  intro h
  have a := (evaluate_add_to_clock ck').2.1 {s with clock := ck + s.clock} d s2 r h
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using a

/- HOL4: evaluate env (s with clock := ck + s.clock) xs = (s2, r) ∧
  r ≠ Rerr (Rabort Rtimeout_error) ⇒
  evaluate env (s with clock := ck + ck' + s.clock) xs =
    (s2 with clock := ck' + s2.clock, r) -/
theorem evaluate_more_clock {κ φ : Type} (env : environment v) (s : state κ φ) (ck : Nat)
    (xs : List exp) (s2 : state κ φ) (r : semanticPrimitives.result (List v) v) (ck' : Nat) :
    evaluate env { s with clock := ck + s.clock } xs = (s2, r) ∧
    r ≠ .Rerr (.Rabort .Rtimeout_error) →
    evaluate env { s with clock := ck + ck' + s.clock } xs =
      ({ s2 with clock := ck' + s2.clock }, r) := by
  intro h
  have a := (evaluate_add_to_clock ck').1 env {s with clock := ck + s.clock} xs s2 r h
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using a

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
variable {κ φ : Type}

abbrev plus (s : state κ φ) (k : Nat) := {s with clock := s.clock + k}

abbrev Out := semanticPrimitives.result (List v) v
abbrev Err := Option (semanticPrimitives.error_result v)
abbrev RR := result_rel (LIST_REL v_rel) v_rel
abbrev ER := OPTREL (exc_rel v_rel)

def Sim {α : Type} (rel : α → α → Prop) (a : state κ φ × α)
    (f : Nat → state κ φ × α) : Prop :=
  ∃ k u r, f k = (u,r) ∧ rel a.2 r ∧ state_rel a.1 u

def E (env : environment v) (t : state κ φ) (ys : List exp) : Prop :=
  ∀ (b : environment v) s xs, ys = MAP remove_ticks_exp xs → env_rel env b → state_rel t s →
    Sim RR (evaluate env t ys) (fun k => evaluate b (plus s k) xs)

def D (t : state κ φ) (y : exp) : Prop :=
  ∀ s x, y = remove_ticks_exp x → state_rel t s →
    Sim ER (evaluate_dec t y) (fun k => evaluate_dec (plus s k) x)

def Ds (t : state κ φ) (ys : List exp) : Prop :=
  ∀ s xs, ys = MAP remove_ticks_exp xs → state_rel t s →
    Sim ER (evaluate_decs t ys) (fun k => evaluate_decs (plus s k) xs)

theorem single {env : environment v} {t : state κ φ} {y : exp}
    (h : ∀ b s x, (∀ tr e, x ≠ Tick tr e) → y = remove_ticks_exp x →
      env_rel env b → state_rel t s →
      Sim RR (evaluate env t [y]) (fun k => evaluate b (plus s k) [x])) : E env t [y] := by
  intro b s xs eq he hs
  rcases xs with _ | ⟨x, _ | ⟨_,_⟩⟩ <;> simp [MAP] at eq
  obtain ⟨ts,z,rfl,hz,ez⟩ := remove_ticks_exp_cases x
  exact mk_Ticks_suff b s z _ _ ts (h b s z hz (eq.trans ez) he hs)

theorem valStep {env b : environment v} {t s t' : state κ φ} {ys xs : List exp} {vs : List v}
    (ih : E env t ys) (eq : ys = MAP remove_ticks_exp xs)
    (he : env_rel env b) (hs : state_rel t s) (ev : evaluate env t ys = (t', Rval vs)) :
    ∃ k u ws, (∀ d, evaluate b (plus s (k+d)) xs = (plus u d, Rval ws)) ∧
      LIST_REL v_rel vs ws ∧ state_rel t' u := by
  have h := ih b s xs eq he hs
  rw [ev] at h
  obtain ⟨k,u,q,a,r,st⟩ := h
  cases q with
  | Rerr => contradiction
  | Rval ws =>
    refine ⟨k,u,ws,?_,r,st⟩
    intro d
    simpa only [plus, Nat.add_assoc] using
      (evaluate_add_to_clock d).1 b (plus s k) xs u (Rval ws) ⟨a, by simp⟩

theorem errStep {env b : environment v} {t s t' : state κ φ} {ys xs : List exp}
    {err : semanticPrimitives.error_result v}
    (ih : E env t ys) (eq : ys = MAP remove_ticks_exp xs)
    (he : env_rel env b) (hs : state_rel t s) (ev : evaluate env t ys = (t', Rerr err)) :
    ∃ k u e, evaluate b (plus s k) xs = (u,Rerr e) ∧ exc_rel v_rel err e ∧ state_rel t' u := by
  have h := ih b s xs eq he hs
  rw [ev] at h
  obtain ⟨k,u,q,a,r,st⟩ := h
  cases q with
  | Rval => contradiction
  | Rerr e => exact ⟨k,u,e,a,r,st⟩

theorem heads {env : environment v} {t u : state κ φ} {x : exp} {vs ws : List v}
    (ev : evaluate env t [x] = (u,Rval vs)) (h : LIST_REL v_rel vs ws) :
    v_rel (HD vs) (HD ws) := by
  obtain ⟨_,rfl⟩ := evaluate_sing _ _ _ _ _ ev
  cases ws with
  | nil => contradiction
  | cons => exact h.1

theorem appendRel {α β : Type} {R : α → β → Prop} {xs ys zs ws}
    (h : LIST_REL R xs ys) (r : LIST_REL R zs ws) : LIST_REL R (xs ++ zs) (ys ++ ws) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | exact r | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons => exact ⟨h.1, ih h.2⟩

theorem revRel {xs ys} (h : LIST_REL v_rel xs ys) : LIST_REL v_rel (REVERSE xs) (REVERSE ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [REVERSE, List.reverse_cons]
      exact appendRel (ih h.2) (show LIST_REL v_rel [x] [y] from ⟨h.1,True.intro⟩)

theorem revMap (xs : List exp) : REVERSE (remove_ticks_exps xs) = MAP remove_ticks_exp (REVERSE xs) := by
  simp [remove_ticks_exps_MAP.1, MAP, REVERSE]

open ast (Opapp Eval ThunkOp ForceThunk NotEvaluated Evaluated)
open mlstring (mlit)

theorem decPlus (w : state κ φ) (h : w.clock ≠ 0) (d : Nat) :
    dec_clock (plus w d) = plus (dec_clock w) d := by
  simp only [dec_clock, plus]
  rw [show w.clock + d - 1 = w.clock - 1 + d by omega]

theorem plusNonzero (w : state κ φ) (h : w.clock ≠ 0) (d : Nat) :
    (plus w d).clock ≠ 0 := by
  change w.clock + d ≠ 0
  omega

theorem plusZero (w : state κ φ) : plus w 0 = w := rfl

theorem appResult {a b : semanticPrimitives.result v v} (h : result_rel v_rel v_rel a b) :
    RR (evaluate.list_result a) (evaluate.list_result b) := by
  cases a <;> cases b <;> first | contradiction | exact h | exact ⟨h,True.intro⟩

theorem simNil :
    ∀ env (s : state κ φ), E env s [] := by
  intro env t b s xs eq he hs
  cases xs <;> simp [MAP] at eq
  rw [evaluate_def.1]
  exact ⟨0,s,Rval [],evaluate_def.1 _ _,True.intro,hs⟩

theorem simCons :
    ∀ env (s : state κ φ) e1 e2 es,
      (∀ s' v5 x, evaluate env s [e1] = (s', v5) ∧ v5 = Rval x → E env s' (e2 :: es)) ∧
      E env s [e1] → E env s (e1 :: e2 :: es) := by
  rintro env t e f es ⟨next,ih⟩ b s xs eq he hs
  rcases xs with _ | ⟨x, _ | ⟨y,ys⟩⟩ <;>
    simp only [MAP,List.map_cons,List.map_nil,List.cons.injEq,reduceCtorEq,and_false] at eq
  obtain ⟨ex,fy,es'⟩ := eq
  subst e f es
  simp only [evaluate_def.2.1]
  generalize ev : evaluate env t [remove_ticks_exp x] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [x]) rfl he hs ev
    dsimp only
    have a := next u _ vs ⟨ev,rfl⟩ b w (y::ys) rfl he st
    generalize evaluate env u (remove_ticks_exp y :: List.map remove_ticks_exp ys) = z at a ⊢
    obtain ⟨l,ts | err⟩ := z
    · obtain ⟨d,z,ys' | _,g,rr,ss⟩ := a
      · exact ⟨k+d,z,Rval (HD ws :: ys'),by simp only [h d,g],⟨heads ev r,rr⟩,ss⟩
      · contradiction
    · obtain ⟨d,z,_ | q,g,rr,ss⟩ := a
      · contradiction
      · exact ⟨k+d,z,Rerr q,by simp only [h d,g],rr,ss⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (xs := [x]) rfl he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simLit :
    ∀ env (s : state κ φ) v0 l, E env s [Lit v0 l] := by
  intro env t tr l
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  simp only [evaluate_def.2.2.1]
  exact ⟨0,s,_,rfl,⟨basic rfl True.intro,True.intro⟩,hs⟩

theorem simRaise :
    ∀ env (s : state κ φ) v1 e, E env s [e] → E env s [Raise v1 e] := by
  intro env t tr e ih
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr e
  simp only [evaluate_def.2.2.2.1]
  generalize ev : evaluate env t [remove_ticks_exp e] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [e]) rfl he hs ev
    exact ⟨k+0,w,Rerr (Rraise (HD ws)),by dsimp only; rw [h 0]; rfl,heads ev r,st⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (xs := [e]) rfl he hs ev
    exact ⟨k,w,Rerr q,by dsimp only; rw [h],r,st⟩

theorem simHandle :
    ∀ env (s : state κ φ) v2 e pes,
      (∀ s' v6 v10 x v1 env' v3 p' e',
        evaluate env s [e] = (s', v6) ∧ v6 = Rerr v10 ∧ v10 = Rraise x ∧
        pmatch_rows pes s' x = Match v1 ∧ v1 = (env', v3) ∧ v3 = (p', e') ∧
        ALL_DISTINCT (pat_bindings p') →
        E { env with v := env' ++ env.v } s' [e']) ∧ E env s [e] →
      E env s [Handle v2 e pes] := by
  rintro env t tr e ps ⟨next,ih⟩
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr e ps
  simp only [evaluate_def.2.2.2.2.1]
  generalize ev : evaluate env t [remove_ticks_exp e] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [e]) rfl he hs ev
    exact ⟨k+0,w,Rval ws,by simp only [h 0]; rfl,r,st⟩
  · obtain ⟨k,w,q,eq,r,st⟩ := errStep ih (xs := [e]) rfl he hs ev
    cases err <;> cases q <;> simp only [exc_rel] at r <;> try contradiction
    case Rabort.Rabort =>
      subst_vars
      rename_i e'
      exact ⟨k,w,Rerr (Rabort e'),by simp only [eq],rfl,st⟩
    rename_i x y
    have h (d : Nat) : evaluate b (plus s (k+d)) [e] = (plus w d, Rerr (Rraise y)) := by
      simpa only [plus,Nat.add_assoc] using
        (evaluate_add_to_clock d).1 b (plus s k) [e] w (Rerr (Rraise y)) ⟨eq,by simp⟩
    have pm := pmatch_rows_thm ps u w _ _ ⟨st,r⟩
    dsimp only
    generalize hp : pmatch_rows (remove_ticks_pes ps) u x = z at pm ⊢
    cases z with
    | Match_type_error =>
      exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plus,pmatch_rows_ignore_clock,pm]; rfl,rfl,st⟩
    | No_match =>
      exact ⟨k+0,w,Rerr (Rraise y),by simp only [h 0,plus,pmatch_rows_ignore_clock,pm]; rfl,
        r,st⟩
    | Match p =>
      obtain ⟨bs,p,z⟩ := p
      obtain ⟨cs,f,hp',rb,rfl⟩ := pm
      by_cases hd : ALL_DISTINCT (pat_bindings p)
      · have rel : env_rel ⟨bs ++ env.v⟩ ⟨cs ++ b.v⟩ :=
          (env_rel_def _ _).mpr (appendRel rb ((env_rel_def _ _).mp he))
        obtain ⟨d,l,q,g,rq,sl⟩ := next u _ _ x _ bs _ p (remove_ticks_exp f)
          ⟨ev,rfl,rfl,hp,rfl,rfl,hd⟩ _ w [f] rfl rel st
        simp only [if_pos hd]
        exact ⟨k+d,l,q,by simp only [h d,plus,pmatch_rows_ignore_clock,hp',if_pos hd]; exact g,rq,sl⟩
      · simp only [if_neg hd]
        exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plus,pmatch_rows_ignore_clock,hp',if_neg hd]; rfl,rfl,st⟩

theorem simConNone :
    ∀ env (s : state κ φ) v3 es, E env s (REVERSE es) → E env s [Con v3 none es] := by
  intro env t tr es ih
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr es
  subst_vars
  simp only [evaluate_def.2.2.2.2.2.1]
  generalize ev : evaluate env t (REVERSE (remove_ticks_exps es)) = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (revMap es) he hs ev
    exact ⟨k+0,w,Rval [Conv none (REVERSE ws)],by simp only [h 0]; rfl,
      ⟨basic ⟨_,rfl⟩ (revRel r),True.intro⟩,st⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (revMap es) he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simConSome :
    ∀ env (s : state κ φ) v4 cn es, E env s (REVERSE es) → E env s [Con v4 (some cn) es] := by
  intro env t tr cn es ih
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr es
  simp only [evaluate_def.2.2.2.2.2.2.1]
  generalize ev : evaluate env t (REVERSE (remove_ticks_exps es)) = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (revMap es) he hs ev
    exact ⟨k+0,w,Rval [Conv (some cn) (REVERSE ws)],by simp only [h 0]; rfl,
      ⟨basic ⟨_,rfl⟩ (revRel r),True.intro⟩,st⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (revMap es) he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simVar :
    ∀ env (s : state κ φ) v5 n, E env s [Var_local v5 n] := by
  intro env t tr n
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr n
  simp only [evaluate_def.2.2.2.2.2.2.2.1]
  have r := env_rel_ALOOKUP _ _ n ((env_rel_def _ _).mp he)
  generalize ALOOKUP env.v n = p at r ⊢
  generalize ALOOKUP b.v n = q at r ⊢
  cases p <;> cases q <;> try contradiction
  · exact ⟨0,s,_,rfl,rfl,hs⟩
  · exact ⟨0,s,_,rfl,⟨r,True.intro⟩,hs⟩

theorem simFun :
    ∀ env (s : state κ φ) v6 n e, E env s [Fun v6 n e] := by
  intro env t tr n e
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  simp only [evaluate_def.2.2.2.2.2.2.2.2.1]
  exact ⟨0,s,_,rfl,⟨v_rel.closure he,True.intro⟩,hs⟩

theorem simApp :
    ∀ env (s : state κ φ) v7 o es,
      (∀ s' v7' vs x env' e,
        evaluate env s (REVERSE es) = (s', v7') ∧ v7' = Rval vs ∧ o = Src Opapp ∧
        do_opapp (REVERSE vs) = some x ∧ x = (env', e) ∧ s'.clock ≠ 0 →
        E env' (dec_clock s') [e]) ∧
      (∀ s' v7' vs x decs v3 ec retv s'',
        evaluate env s (REVERSE es) = (s', v7') ∧ v7' = Rval vs ∧ o ≠ Src Opapp ∧
        o = Src Eval ∧ do_eval (REVERSE vs) s'.eval_config = some x ∧ x = (decs, v3) ∧
        v3 = (ec, retv) ∧
        s'' = { s' with eval_config := ec, ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle } ∧
        s''.clock ≠ 0 → Ds (dec_clock s'') decs) ∧
      (∀ s' v7' vs v2 x,
        evaluate env s (REVERSE es) = (s', v7') ∧ v7' = Rval vs ∧ o ≠ Src Opapp ∧
        o ≠ Src Eval ∧ o = Src (ThunkOp ForceThunk) ∧ dest_thunk vs s'.refs = IsThunk v2 x ∧
        v2 = NotEvaluated →
        E ⟨[(mlit "f", x)]⟩ s' [AppUnit (Var_local .None (mlit "f"))]) ∧
      E env s (REVERSE es) → E env s [App v7 o es] := by
  rintro env t tr o es ⟨call,install,force,ih⟩
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr o es
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.1]
  generalize ev : evaluate env t (REVERSE (remove_ticks_exps es)) = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (revMap es) he hs ev
    have rr := revRel r
    dsimp only
    by_cases ho : o = Src Opapp
    · simp only [if_pos ho]
      cases ha : do_opapp (REVERSE vs) with
      | none =>
        have g := do_opapp_NONE _ _ ⟨rr,ha⟩
        exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plusZero,g],rfl,st⟩
      | some p =>
        obtain ⟨c,z⟩ := p
        obtain ⟨c',z',g,rel,eq⟩ := do_opapp_thm _ _ _ _ ⟨ha,rr⟩
        by_cases hu : u.clock = 0
        · have hw := st.1.symm.trans hu
          simp only [if_pos hu]
          exact ⟨k+0,w,Rerr (Rabort Rtimeout_error),by simp only [h 0,plusZero,g,if_pos hw],rfl,st⟩
        have hw : w.clock ≠ 0 := by rw [← st.1]; exact hu
        obtain ⟨d,l,q,ge,rq,sl⟩ := call u _ vs _ c z ⟨ev,rfl,ho,ha,rfl,hu⟩
          c' (dec_clock w) [z'] (by rw [eq]; rfl) rel (state_rel_dec_clock _ _ st)
        simp only [if_neg hu]
        exact ⟨k+d,l,q,by simp only [h d,g,if_neg (plusNonzero w hw d),decPlus w hw]; exact ge,rq,sl⟩
    simp only [if_neg ho]
    by_cases hi : o = Src Eval
    · simp only [if_pos hi]
      cases ha : do_eval (REVERSE vs) u.eval_config with
      | none =>
        have g := do_eval_NONE _ _ _ _ ⟨st,rr,ha⟩
        exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plusZero,g],rfl,st⟩
      | some p =>
        obtain ⟨ds,ec,x⟩ := p
        obtain ⟨ds',ec',y,g,eq,rv,st'⟩ := do_eval_thm _ _ _ _ _ _ _ ⟨ha,st,rr⟩
        let u' := {u with eval_config := ec, ptr_eq_oracle := shift_seq 1 u.ptr_eq_oracle}
        let w' := {w with eval_config := ec', ptr_eq_oracle := shift_seq 1 w.ptr_eq_oracle}
        have rel : state_rel u' w' :=
          ⟨st.1,st.2.1,st.2.2.1,congrArg (shift_seq 1) st.2.2.2.1,st'.2.2.2.2⟩
        dsimp only
        by_cases hu : u.clock = 0
        · have hw := st.1.symm.trans hu
          simp only [if_pos hu]
          exact ⟨k+0,w',Rerr (Rabort Rtimeout_error),by simp only [h 0,plusZero,g,if_pos hw]; rfl,rfl,rel⟩
        have hw : w.clock ≠ 0 := by rw [← st.1]; exact hu
        have z := install u _ vs _ ds _ ec x u' ⟨ev,rfl,ho,hi,ha,rfl,rfl,rfl,hu⟩
          (dec_clock w') ds' (eq.trans (remove_ticks_exps_MAP.1 _)) (state_rel_dec_clock _ _ rel)
        simp only [if_neg hu]
        generalize evaluate_decs (dec_clock u') ds = out at z ⊢
        obtain ⟨l,_ | er⟩ := out
        · obtain ⟨d,a,_ | er',ge,rq,sl⟩ := z
          · refine ⟨k+d,a,Rval [y],?_,⟨rv,True.intro⟩,sl⟩
            simp only [h d,plus,g,if_neg (show w.clock + d ≠ 0 by omega)]
            dsimp only at ge
            rw [← decPlus w' hw] at ge
            exact congrArg (fun res => match res with
              | (r,none) => (r,Rval [y])
              | (r,some e) => (r,Rerr e)) ge
          · contradiction
        · obtain ⟨d,a,_ | er',ge,rq,sl⟩ := z
          · contradiction
          · refine ⟨k+d,a,Rerr er',?_,rq,sl⟩
            simp only [h d,plus,g,if_neg (show w.clock + d ≠ 0 by omega)]
            dsimp only at ge
            rw [← decPlus w' hw] at ge
            exact congrArg (fun res => match res with
              | (r,none) => (r,Rval [y])
              | (r,some e) => (r,Rerr e)) ge
    simp only [if_neg hi]
    by_cases hf : o = Src (ThunkOp ForceThunk)
    · simp only [if_pos hf]
      have dest := dest_thunk_thm u w vs ws ⟨st,r⟩
      generalize hd : dest_thunk vs u.refs = ret at dest ⊢
      cases ret with
      | BadRef | NotThunk =>
        exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plusZero,dest],rfl,st⟩
      | IsThunk m x =>
        obtain ⟨y,gd,rv⟩ := dest
        cases m with
        | Evaluated =>
          exact ⟨k+0,w,Rval [y],by simp only [h 0,plusZero,gd],⟨rv,True.intro⟩,st⟩
        | NotEvaluated =>
          let f := AppUnit (Var_local .None (mlit "f"))
          have a := force u _ vs _ x ⟨ev,rfl,ho,hi,hf,hd,rfl⟩ ⟨[(mlit "f",y)]⟩ w [f]
            (by simp [f,AppUnit,MAP,remove_ticks_exp,remove_ticks_exps])
            ((env_rel_def _ _).mpr ⟨⟨rfl,rv⟩,True.intro⟩) st
          dsimp only
          generalize evaluate ⟨[(mlit "f",x)]⟩ u [AppUnit (Var_local .None (mlit "f"))] = out at a ⊢
          obtain ⟨l,ts | err⟩ := out
          · obtain ⟨d,z,ys | _,ge,ry,sz⟩ := a
            · dsimp only
              have upd := update_thunk_thm l z vs ws ts ys ⟨sz,r,ry⟩
              generalize update_thunk vs l.refs ts = opt at upd ⊢
              simp only [f,plus] at ge
              cases opt with
              | none =>
                exact ⟨k+d,z,Rerr (Rabort Rtype_error),by simp only [h d,plus,gd,ge,upd],rfl,sz⟩
              | some refs =>
                obtain ⟨refs',gu,su⟩ := upd
                exact ⟨k+d,_,Rval ys,by simp only [h d,plus,gd,ge,gu],ry,su⟩
            · contradiction
          · obtain ⟨d,z,_ | er,ge,ry,sz⟩ := a
            · contradiction
            · simp only [f,plus] at ge
              exact ⟨k+d,z,Rerr er,by simp only [h d,plus,gd,ge],ry,sz⟩
    simp only [if_neg hf]
    cases ha : do_app u o (REVERSE vs) with
    | none =>
      have no : do_app w o (REVERSE ws) = none := by
        cases hb : do_app w o (REVERSE ws) with
        | none => rfl
        | some p =>
          obtain ⟨a,q⟩ := p
          obtain ⟨_,_,_,_,bad⟩ := do_app_flip_thm o w _ a q u _ hb
            ⟨st,(flat_ticksProof.LIST_REL_flip v_rel _ _).mpr rr⟩
          rw [ha] at bad
          contradiction
      exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plusZero,no],rfl,st⟩
    | some p =>
      obtain ⟨a,q⟩ := p
      obtain ⟨l,z,rz,sl,g⟩ := do_app_thm o u _ a q w _ ha ⟨st,rr⟩
      exact ⟨k+0,l,evaluate.list_result z,by simp only [h 0,plusZero,g],appResult rz,sl⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (revMap es) he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simIf :
    ∀ env (s : state κ φ) v8 e1 e2 e3,
      (∀ s' v3 vs e,
        evaluate env s [e1] = (s', v3) ∧ v3 = Rval vs ∧ do_if (HD vs) e2 e3 = some e →
        E env s' [e]) ∧ E env s [e1] → E env s [If v8 e1 e2 e3] := by
  rintro env t tr e f g ⟨next,ih⟩
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr e f g
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
  generalize ev : evaluate env t [remove_ticks_exp e] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [e]) rfl he hs ev
    have hr := do_if_thm _ _ f g (heads ev r)
    dsimp only
    rw [hr]
    cases hd : do_if (HD ws) f g with
    | none =>
      exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,hd]; rfl,rfl,st⟩
    | some z =>
      obtain ⟨d,l,a,hz,rz,sz⟩ := next u _ vs (remove_ticks_exp z)
        ⟨ev,rfl,by rw [hr,hd]; rfl⟩ b w [z] rfl he st
      exact ⟨k+d,l,a,by simp only [h d,hd]; exact hz,rz,sz⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (xs := [e]) rfl he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simMat :
    ∀ env (s : state κ φ) v9 e pes,
      (∀ s' v5 x x' env' v2 p' e',
        evaluate env s [e] = (s', v5) ∧ v5 = Rval x ∧ pmatch_rows pes s' (HD x) = Match x' ∧
        x' = (env', v2) ∧ v2 = (p', e') ∧ ALL_DISTINCT (pat_bindings p') →
        E { env with v := env' ++ env.v } s' [e']) ∧ E env s [e] →
      E env s [Mat v9 e pes] := by
  rintro env t tr e ps ⟨next,ih⟩
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr e ps
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1]
  generalize ev : evaluate env t [remove_ticks_exp e] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [e]) rfl he hs ev
    have pm := pmatch_rows_thm ps u w _ _ ⟨st,heads ev r⟩
    dsimp only
    generalize hp : pmatch_rows (remove_ticks_pes ps) u (HD vs) = z at pm ⊢
    cases z with
    | Match_type_error =>
      exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plus,pmatch_rows_ignore_clock,pm]; rfl,rfl,st⟩
    | No_match =>
      exact ⟨k+0,w,Rerr (Rraise bind_exn_v),by simp only [h 0,plus,pmatch_rows_ignore_clock,pm]; rfl,
        basic ⟨[],rfl⟩ True.intro,st⟩
    | Match p =>
      obtain ⟨bs,p,z⟩ := p
      obtain ⟨cs,f,hp',rb,rfl⟩ := pm
      by_cases hd : ALL_DISTINCT (pat_bindings p)
      · have rel : env_rel ⟨bs ++ env.v⟩ ⟨cs ++ b.v⟩ :=
          (env_rel_def _ _).mpr (appendRel rb ((env_rel_def _ _).mp he))
        obtain ⟨d,l,q,g,rq,sl⟩ := next u _ vs _ bs _ p (remove_ticks_exp f)
          ⟨ev,rfl,hp,rfl,rfl,hd⟩ _ w [f] rfl rel st
        simp only [if_pos hd]
        exact ⟨k+d,l,q,by simp only [h d,plus,pmatch_rows_ignore_clock,hp',if_pos hd]; exact g,rq,sl⟩
      · simp only [if_neg hd]
        exact ⟨k+0,w,Rerr (Rabort Rtype_error),by simp only [h 0,plus,pmatch_rows_ignore_clock,hp',if_neg hd]; rfl,rfl,st⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (xs := [e]) rfl he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simLet :
    ∀ env (s : state κ φ) v10 n e1 e2,
      (∀ s' v3 vs, evaluate env s [e1] = (s', v3) ∧ v3 = Rval vs →
        E { env with v := opt_bind n (HD vs) env.v } s' [e2]) ∧ E env s [e1] →
      E env s [Let v10 n e1 e2] := by
  rintro env t tr n e f ⟨next,ih⟩
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr n e f
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1]
  generalize ev : evaluate env t [remove_ticks_exp e] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [e]) rfl he hs ev
    have he' := env_rel_opt_bind env b _ _ n ⟨he,heads ev r⟩
    obtain ⟨d,z,a,eq,ra,sz⟩ := next u _ vs ⟨ev,rfl⟩ _ w [f] rfl he' st
    exact ⟨k+d,z,a,by simp only [h d]; exact eq,ra,sz⟩
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (xs := [e]) rfl he hs ev
    exact ⟨k,w,Rerr q,by simp only [h],r,st⟩

theorem simLetrec :
    ∀ env (s : state κ φ) v11 funs e,
      (ALL_DISTINCT (MAP Prod.fst funs) → E { env with v := build_rec_env funs env env.v } s [e]) →
      E env s [Letrec v11 funs e] := by
  intro env t tr fs e ih
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars
  rename_i tr fs e
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1, MAP_FST_remove_ticks_funs]
  by_cases hd : ALL_DISTINCT (MAP Prod.fst fs)
  · simp only [if_pos hd]
    have he' := (env_rel_def _ _).mpr (build_rec_env_rel env b _ _ fs ⟨he,(env_rel_def _ _).mp he⟩)
    apply ih (by rw [MAP_FST_remove_ticks_funs]; exact hd) _ s [e] rfl _ hs
    exact he'
  · simp only [if_neg hd]
    exact ⟨0,s,_,rfl,rfl,hs⟩

theorem simTick :
    ∀ env (s : state κ φ) v12 e, E env s [e] → E env s [Tick v12 e] := by
  intro env t tr e ih
  apply single
  intro b s x hn eq he hs
  cases x <;> try exact False.elim (hn _ _ rfl)
  all_goals rw [remove_ticks_exp] at eq
  all_goals injection eq
  all_goals subst_vars

theorem simDec :
    ∀ (s : state κ φ) e, E ⟨[]⟩ s [e] → D s e := by
  intro t e ih s x eq hs
  subst e
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have he : env_rel ⟨[]⟩ ⟨[]⟩ := (env_rel_def _ _).mpr True.intro
  generalize ev : evaluate ⟨[]⟩ t [remove_ticks_exp x] = p
  obtain ⟨u,vs | err⟩ := p
  · obtain ⟨k,w,ws,h,r,st⟩ := valStep ih (xs := [x]) rfl he hs ev
    obtain ⟨v,rfl⟩ := evaluate_sing _ _ _ _ _ ev
    have l := (indexed.mp r).1
    rcases ws with _ | ⟨y, _ | ⟨_,_⟩⟩ <;> simp [LENGTH] at l
    have h0 := h 0
    simp only [plus, Nat.add_zero] at h0
    have hy := v_rel_Unitv v y r.1
    by_cases hv : v = Unitv
    · refine ⟨k,w,none,?_,?_,?_⟩ <;> simp [h0,hv,hy.mp hv,ER,OPTREL,st,plus]
    · have hn := mt hy.mpr hv
      refine ⟨k,w,some (Rabort Rtype_error),?_,?_,?_⟩ <;> simp [h0,hv,hn,ER,OPTREL,exc_rel,st,plus]
  · obtain ⟨k,w,q,h,r,st⟩ := errStep ih (xs := [x]) rfl he hs ev
    exact ⟨k,w,some q,by simp only [h],r,st⟩

theorem simNilDec :
    ∀ (s : state κ φ), Ds s [] := by
  intro t s xs eq hs
  cases xs <;> simp [MAP] at eq
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact ⟨0,s,none,rfl,True.intro,hs⟩

theorem simConsDec :
    ∀ (s : state κ φ) d ds, (∀ s' v1, evaluate_dec s d = (s', v1) ∧ v1 = none → Ds s' ds) ∧
      D s d → Ds s (d :: ds) := by
  rintro t d ds ⟨next,ih⟩ s xs eq hs
  rcases xs with _ | ⟨x,xs⟩ <;> simp only [MAP,List.map_cons,List.map_nil,reduceCtorEq,List.cons.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have h := ih s x rfl hs
  generalize ev : evaluate_dec t (remove_ticks_exp x) = p at h ⊢
  obtain ⟨u,_ | err⟩ := p
  · obtain ⟨k,w,_ | q,a,r,st⟩ := h
    · obtain ⟨l,z,b,g,rr,ss⟩ := next u _ ⟨ev,rfl⟩ w xs rfl st
      have ae := (evaluate_add_to_clock l).2.1 (plus s k) x w none ⟨a,by simp⟩
      have ae' : evaluate_dec (plus s (k+l)) x = (plus w l,none) := by simpa only [plus,Nat.add_assoc] using ae
      exact ⟨k+l,z,b,by simp only [ae']; exact g,rr,ss⟩
    · contradiction
  · obtain ⟨k,w,_ | q,a,r,st⟩ := h
    · contradiction
    · exact ⟨k,w,some q,by simp only [a],r,st⟩

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: (∀env1 (t1:('c,'ffi) flatSem$state) ys t2 r2.
     evaluate env1 t1 ys = (t2, r2) ⇒
     ∀env2 s1 xs.
       ys = MAP remove_ticks_exp xs ∧ env_rel env1 env2 ∧ state_rel t1 s1 ⇒
       ∃ck s2 r1.
         evaluate env2 (s1 with clock := s1.clock + ck) xs = (s2, r1) ∧
         result_rel (LIST_REL v_rel) v_rel r2 r1 ∧ state_rel t2 s2) ∧
  (∀(t1:('c,'ffi) flatSem$state) d t2 r2.
     evaluate_dec t1 d = (t2, r2) ⇒
     ∀s1 x.
       d = remove_ticks_exp x ∧ state_rel t1 s1 ⇒
       ∃ck s2 r1.
         evaluate_dec (s1 with clock := s1.clock + ck) x = (s2, r1) ∧
         OPTREL (exc_rel v_rel) r2 r1 ∧ state_rel t2 s2) ∧
  (∀(t1:('c,'ffi) flatSem$state) ds t2 r2.
     evaluate_decs t1 ds = (t2, r2) ⇒
     ∀s1 xs.
       ds = MAP remove_ticks_exp xs ∧ state_rel t1 s1 ⇒
       ∃ck s2 r1.
         evaluate_decs (s1 with clock := s1.clock + ck) xs = (s2, r1) ∧
         OPTREL (exc_rel v_rel) r2 r1 ∧ state_rel t2 s2) -/
theorem evaluate_remove_ticks {κ φ : Type} :
    (∀ env1 (t1 : state κ φ) ys t2 r2,
      evaluate env1 t1 ys = (t2, r2) →
      ∀ env2 s1 xs,
        ys = MAP remove_ticks_exp xs ∧ env_rel env1 env2 ∧ state_rel t1 s1 →
        ∃ ck s2 r1,
          evaluate env2 { s1 with clock := s1.clock + ck } xs = (s2, r1) ∧
          semanticPrimitivesProps.result_rel (LIST_REL v_rel) v_rel r2 r1 ∧ state_rel t2 s2) ∧
    (∀ (t1 : state κ φ) d t2 r2,
      evaluate_dec t1 d = (t2, r2) →
      ∀ s1 x,
        d = remove_ticks_exp x ∧ state_rel t1 s1 →
        ∃ ck s2 r1,
          evaluate_dec { s1 with clock := s1.clock + ck } x = (s2, r1) ∧
          OPTREL (semanticPrimitivesProps.exc_rel v_rel) r2 r1 ∧ state_rel t2 s2) ∧
    (∀ (t1 : state κ φ) ds t2 r2,
      evaluate_decs t1 ds = (t2, r2) →
      ∀ s1 xs,
        ds = MAP remove_ticks_exp xs ∧ state_rel t1 s1 →
        ∃ ck s2 r1,
          evaluate_decs { s1 with clock := s1.clock + ck } xs = (s2, r1) ∧
          OPTREL (semanticPrimitivesProps.exc_rel v_rel) r2 r1 ∧ state_rel t2 s2) := by
  have sim := flatSem.evaluate_ind (κ := κ) (φ := φ) E D Ds
    ⟨simNil, simCons, simLit, simRaise, simHandle, simConNone, simConSome, simVar, simFun,
     simApp, simIf, simMat, simLet, simLetrec, simTick, simDec, simNilDec, simConsDec⟩
  refine ⟨?_,?_,?_⟩
  · rintro env t ys u r ev b s xs ⟨eq,he,hs⟩
    have h := sim.1 env t ys b s xs eq he hs
    rw [ev] at h
    exact h
  · rintro t y u r ev s x ⟨eq,hs⟩
    have h := sim.2.1 t y s x eq hs
    rw [ev] at h
    exact h
  · rintro t ys u r ev s xs ⟨eq,hs⟩
    have h := sim.2.2 t ys s xs eq hs
    rw [ev] at h
    exact h

/- HOL4: install_conf_rel ic1 ic2 ⇒
  eval_sim ffi pe (remove_ticks_decs ds) ds ic2 ic1 (λds1 ds2. ds1 = remove_ticks_decs ds2) T -/
theorem remove_ticks_decs_eval_sim {κ φ : Type} (ic1 ic2 : install_config κ)
    (io : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (ds : List exp) :
    install_conf_rel ic1 ic2 →
    eval_sim io pe (remove_ticks_decs ds) ds ic2 ic1
      (fun ds1 ds2 => ds1 = remove_ticks_decs ds2) True := by
  intro h k r t ⟨ev, _, _⟩
  have hs : state_rel (initial_state io k ic2 pe) (initial_state io k ic1 pe) :=
    ⟨rfl, True.intro, rfl, rfl, True.intro, h⟩
  obtain ⟨ck, u, q, eq, hr, st⟩ := evaluate_remove_ticks.2.2 _ _ _ _ ev _ ds
    ⟨remove_ticks_exps_MAP.1 _, hs⟩
  refine ⟨ck, q, u, eq, st.2.2.1, ?_, ?_, ?_⟩
  · rintro rfl; cases q <;> first | rfl | contradiction
  · rintro x rfl
    cases q with
    | none => contradiction
    | some e => cases e <;> first | exact ⟨_, rfl⟩ | contradiction
  · rintro a rfl
    cases q with
    | none => contradiction
    | some e =>
      cases e with
      | Rraise => contradiction
      | Rabort b => exact congrArg (fun z => some (semanticPrimitives.Rabort z)) (Eq.symm hr)

/- HOL4: install_conf_rel ic1 ic2 ⇒
  semantics ic2 ffi pe (remove_ticks_decs ds) = semantics ic1 ffi pe ds -/
theorem remove_ticks_decs_semantics {κ φ : Type} (ic1 ic2 : install_config κ)
    (io : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (ds : List exp) :
    install_conf_rel ic1 ic2 →
    flatSem.semantics ic2 io pe (remove_ticks_decs ds) = flatSem.semantics ic1 io pe ds := by
  intro h
  exact IMP_semantics_eq_no_fail io pe _ _ ic2 ic1 _ ⟨remove_ticks_decs_eval_sim _ _ io pe ds h, rfl⟩

/- HOL4: (∀e. set_globals (remove_ticks_exp e) = set_globals e) ∧
  (∀es. elist_globals (remove_ticks_exps es) = elist_globals es) ∧
  (∀pes. elist_globals (MAP SND (remove_ticks_pes pes)) =
         elist_globals (MAP SND pes)) ∧
  (∀fs. elist_globals (MAP (SND o SND) (remove_ticks_funs fs)) =
        elist_globals (MAP (SND o SND) fs)) -/
theorem remove_ticks_set_globals :
    (∀ e, set_globals (remove_ticks_exp e) = set_globals e) ∧
    (∀ es, elist_globals (remove_ticks_exps es) = elist_globals es) ∧
    (∀ pes, elist_globals (MAP Prod.snd (remove_ticks_pes pes)) =
      elist_globals (MAP Prod.snd pes)) ∧
    (∀ fs, elist_globals (MAP (Prod.snd ∘ Prod.snd) (remove_ticks_funs fs)) =
      elist_globals (MAP (Prod.snd ∘ Prod.snd) fs)) := by
  apply Aux.M4PartC.reorder
  apply remove_ticks_exp.mutual_induct
  all_goals intros
  all_goals simp_all only [remove_ticks_exp, remove_ticks_exps, remove_ticks_pes,
    remove_ticks_funs, set_globals, elist_globals, MAP, List.map_cons, List.map_nil,
    Function.comp_apply]

end flat_ticksProof

namespace Aux.M4PartC
open flat_ticksProof HOL misc flatLang flat_ticks flatSem flatProps backendProps
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

theorem everyAll {α : Type} (p : α → Prop) (xs : List α) :
    EVERY p xs ↔ ∀ x ∈ xs, p x := by
  induction xs <;> simp_all [EVERY]

end Aux.M4PartC

namespace flat_ticksProof
open HOL misc flatLang flat_ticks flatSem flatProps backendProps Aux.M4PartC
open ast (varN)
open semanticPrimitives (match_result Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

/- HOL4: (∀e. esgc_free (remove_ticks_exp e) ⇔ esgc_free e) ∧
  (∀es. EVERY esgc_free (remove_ticks_exps es) ⇔ EVERY esgc_free es) ∧
  (∀pes. EVERY esgc_free (MAP SND (remove_ticks_pes pes)) ⇔
         EVERY esgc_free (MAP SND pes)) ∧
  (∀fs:(varN # varN # exp) list. T) -/
theorem remove_ticks_esgc_free :
    (∀ e, esgc_free (remove_ticks_exp e) ↔ esgc_free e) ∧
    (∀ es, EVERY esgc_free (remove_ticks_exps es) ↔ EVERY esgc_free es) ∧
    (∀ pes, EVERY esgc_free (MAP Prod.snd (remove_ticks_pes pes)) ↔
      EVERY esgc_free (MAP Prod.snd pes)) ∧
    (∀ _fs : List (varN × varN × exp), True) := by
  apply Aux.M4PartC.reorder
  apply remove_ticks_exp.mutual_induct
  all_goals intros
  all_goals first | trivial | simp_all only [remove_ticks_exp, remove_ticks_exps,
    remove_ticks_pes, esgc_free, remove_ticks_set_globals.1,
    remove_ticks_set_globals.2.2.2, EVERY, MAP, List.map_cons]
  all_goals simp only [everyAll] at *
  all_goals simp_all <;> grind

/- HOL4: EVERY esgc_free (remove_ticks_decs ds) ⇔ EVERY esgc_free ds -/
theorem remove_ticks_decs_esgc_free (ds : List exp) :
    EVERY esgc_free (remove_ticks_decs ds) ↔ EVERY esgc_free ds := by
  exact remove_ticks_esgc_free.2.1 ds

/- HOL4: elist_globals (remove_ticks_decs ds) = elist_globals ds -/
theorem remove_ticks_decs_elist_globals (ds : List exp) :
    elist_globals (remove_ticks_decs ds) = elist_globals ds := by
  exact remove_ticks_set_globals.2.1 ds

end flat_ticksProof
