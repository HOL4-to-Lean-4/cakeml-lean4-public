import CakeML.Compiler.Backend.BviLet
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Aux.M11PartC.BviEval
import CakeML.Aux.M11PartC.BviLabels
open Classical
noncomputable section
namespace bvi_letProof
open HOL misc bvi bvi_let bviSem bviProps bvlSem
local notation "evaluate" => bviSem.evaluate
/- HOL4: v_rel a x y xs ys <=> LLOOKUP ys a = SOME x -/
def v_rel {α β γ : Type} (a : Nat) (x : α) (_ : β) (_ : γ) (ys : List α) : Prop := LLOOKUP ys a = some x
/- HOL4: (env_rel [] d e1 e2 = (e1 = DROP d e2)) /\
  (env_rel (a::rest) d (x::e1) (y::e2) <=>
    v_rel a x y (x::e1) (y::e2) /\ env_rel rest d e1 e2) /\ (env_rel _ _ _ _ = F) -/
def env_rel {α : Type} : List Nat → Nat → List α → List α → Prop
  | [], d, e1, e2 => e1 = e2.drop d
  | a::rest, d, x::e1, y::e2 => v_rel a x y (x::e1) (y::e2) ∧ env_rel rest d e1 e2
  | _, _, _, _ => False

/- HOL4: !ax env env2. env_rel ax d env env2 ==> LENGTH env <= LENGTH env2 -/
theorem env_rel_length {α : Type} : ∀ (ax : List Nat) (env env2 : List α) (d : Nat), env_rel ax d env env2 → env.length ≤ env2.length := by
  intro ax
  induction ax with
  | nil =>
    intro env env2 d h
    simp [env_rel] at h
    subst h
    simpa [List.length_drop] using Nat.sub_le env2.length d
  | cons a rest ih =>
    intro env env2 d h
    cases env with
    | nil => simp [env_rel] at h
    | cons x env =>
      cases env2 with
      | nil => simp [env_rel] at h
      | cons y env2 =>
        simp only [env_rel] at h
        exact Nat.succ_le_succ (ih env env2 d h.2)

end bvi_letProof

namespace Aux.M11PartC.BviLet
open HOL misc bvi bvi_let bviSem bvi_letProof
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open BviEv
local notation "evaluate" => bviSem.evaluate

theorem env_rel_get {α : Type} : ∀ (ax : List Nat) (e1 e2 : List α) (d n : Nat) (v : α),
    env_rel ax d e1 e2 → e1[n]? = some v → e2[n + (ax[n]?).getD d]? = some v := by
  intro ax
  induction ax with
  | nil =>
    intro e1 e2 d n v h hv
    simp only [env_rel] at h
    subst h
    rw [List.getElem?_drop] at hv
    simpa [Nat.add_comm] using hv
  | cons a rest ih =>
    intro e1 e2 d n v h hv
    cases e1 with
    | nil => simp at hv
    | cons x e1 =>
      cases e2 with
      | nil => simp [env_rel] at h
      | cons y e2 =>
        simp only [env_rel, v_rel, LLOOKUP, _root_.Aux.oEL_eq] at h
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          simpa using h.1
        | succ n =>
          simp only [List.getElem?_cons_succ] at hv ⊢
          rw [Nat.succ_add, List.getElem?_cons_succ]
          exact ih e1 e2 d n v h.2 hv

theorem ax_length {α : Type} : ∀ (ax : List Nat) (e1 e2 : List α) (d : Nat),
    env_rel ax d e1 e2 → ax.length ≤ e1.length := by
  intro ax
  induction ax with
  | nil => intros; simp
  | cons a rest ih =>
    intro e1 e2 d h
    cases e1 with
    | nil => simp [env_rel] at h
    | cons x e1 =>
      cases e2 with
      | nil => simp [env_rel] at h
      | cons y e2 =>
        simp only [env_rel] at h
        simpa using ih _ _ _ h.2

end Aux.M11PartC.BviLet

namespace bvi_letProof
open HOL misc bvi bvi_let bviSem bviProps bvlSem
local notation "evaluate" => bviSem.evaluate

/- HOL4: !ax env env2 n d. env_rel ax d env env2 /\ LLOOKUP ax n = NONE /\ n < LENGTH env ==> n+d < LENGTH env2 /\ EL (n+d) env2 = EL n env -/
theorem env_rel_LLOOKUP_NONE {α : Type} [Nonempty α] : ∀ (ax : List Nat) (env env2 : List α) (n d : Nat),
    env_rel ax d env env2 ∧ LLOOKUP ax n = none ∧ n < env.length →
      n + d < env2.length ∧ EL (n+d) env2 = EL n env := by
  rintro ax env env2 n d ⟨h, hl, hn⟩
  simp only [LLOOKUP, _root_.Aux.oEL_eq] at hl
  have := Aux.M11PartC.BviLet.env_rel_get ax env env2 d n _ h (List.getElem?_eq_getElem hn)
  rw [hl] at this
  simp only [Option.getD_none] at this
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 this
  exact ⟨h1, by rw [_root_.Aux.EL_eq _ _ h1, _root_.Aux.EL_eq _ _ hn, h2]⟩

/- HOL4: !env env2 ax x n d. env_rel ax d env env2 /\ LLOOKUP ax n = SOME x ==> v_rel x (EL n env) (EL n env2) (DROP n env) (DROP n env2) -/
theorem env_rel_LOOKUP_SOME {α : Type} [Nonempty α] : ∀ (env env2 : List α) (ax : List Nat) (x n d : Nat),
    env_rel ax d env env2 ∧ LLOOKUP ax n = some x →
      v_rel x (EL n env) (EL n env2) (DROP n env) (DROP n env2) := by
  rintro env env2 ax x n d ⟨h, hl⟩
  simp only [LLOOKUP, _root_.Aux.oEL_eq] at hl
  have hn : n < env.length :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hl).1 (Aux.M11PartC.BviLet.ax_length _ _ _ _ h)
  have := Aux.M11PartC.BviLet.env_rel_get ax env env2 d n _ h (List.getElem?_eq_getElem hn)
  rw [hl] at this
  simp only [Option.getD_some] at this
  simp only [v_rel, LLOOKUP, _root_.Aux.oEL_eq, _root_.Aux.EL_eq _ _ hn]
  change (List.drop n env2)[x]? = _
  rw [List.getElem?_drop, this]

/- HOL4: !x s r e env2. evaluate ([x],env2,s) = (Rerr e,r) /\ e <> Rabort Rtype_error ==> evaluate ([delete_var x],env2,s) = (Rerr e,r) -/
theorem evaluate_delete_var_Rerr_SING {κ φ : Type} : ∀ x (s : bviSem.state κ φ) r e env2,
    evaluate ([x], env2, s) = (.Rerr e, r) ∧ e ≠ .Rabort .Rtype_error →
      evaluate ([delete_var x], env2, s) = (.Rerr e, r) := by
  rintro x s r e env2 ⟨h, he⟩
  cases x with
  | Var n =>
    rw [Aux.M11PartC.BviEv.ev_Var] at h
    split at h
    · cases h
    · cases h; exact absurd rfl he
  | _ => exact h

/- HOL4: !xs s r e env2. evaluate (xs,env2,s) = (Rerr e,r) /\ e <> Rabort Rtype_error ==> evaluate (MAP delete_var xs,env2,s) = (Rerr e,r) -/
theorem evaluate_delete_var_Rerr {κ φ : Type} : ∀ xs (s : bviSem.state κ φ) r e env2,
    evaluate (xs, env2, s) = (.Rerr e, r) ∧ e ≠ .Rabort .Rtype_error →
      evaluate (xs.map delete_var, env2, s) = (.Rerr e, r) := by
  intro xs
  induction xs with
  | nil => rintro s r e env2 ⟨h, _⟩; rw [Aux.M11PartC.BviEv.ev_nil] at h; cases h
  | cons x xs ih =>
    rintro s r e env2 ⟨h, he⟩
    rw [Aux.M11PartC.BviEv.ev_cons] at h
    rw [List.map_cons, Aux.M11PartC.BviEv.ev_cons]
    rcases hx : evaluate ([x],env2,s) with ⟨v|e1,s1⟩ <;> rw [hx] at h <;> simp only at h
    · rcases hxs : evaluate (xs,env2,s1) with ⟨vs|e2,s2⟩ <;> rw [hxs] at h <;> simp only at h
      · cases h
      · cases h
        have h1 := ih _ _ _ _ ⟨hxs, he⟩
        have : ∃ b, evaluate ([delete_var x],env2,s) = (semanticPrimitives.Rval b,s1) := by
          cases x with
          | Var n =>
            rw [Aux.M11PartC.BviEv.ev_Var] at hx
            split at hx
            · cases hx
              exact ⟨_, Aux.M11PartC.BviEv.ev_Const 0 (by simp [backend_common.small_enough_int]) _ _⟩
            · cases hx
          | _ => exact ⟨_, hx⟩
        obtain ⟨b, hb⟩ := this
        rw [hb]; simp only; rw [h1]
    · cases h
      rw [evaluate_delete_var_Rerr_SING _ _ _ _ _ ⟨hx, he⟩]

/- HOL4: !xs env2 s a r ax env d. evaluate (xs,env2,s) = (Rval a,r) /\ env_rel ax d env env2 ==> ?b. evaluate (MAP delete_var xs,env2,s) = (Rval b,r) /\ env_rel (extract_list xs ++ ax) d (a ++ env) (b ++ env2) -/
theorem evaluate_delete_var_Rval {κ φ : Type} : ∀ xs env2 (s : bviSem.state κ φ) a r ax env d,
    evaluate (xs, env2, s) = (.Rval a, r) ∧ env_rel ax d env env2 →
      ∃ b, evaluate (xs.map delete_var, env2, s) = (.Rval b, r) ∧
        env_rel (extract_list xs ++ ax) d (a ++ env) (b ++ env2) := by
  intro xs
  induction xs with
  | nil =>
    rintro env2 s a r ax env d ⟨h, hr⟩
    rw [Aux.M11PartC.BviEv.ev_nil] at h; cases h
    exact ⟨[], Aux.M11PartC.BviEv.ev_nil _ _, hr⟩
  | cons x xs ih =>
    rintro env2 s a r ax env d ⟨h, hr⟩
    rw [Aux.M11PartC.BviEv.ev_cons] at h
    rcases hx : evaluate ([x],env2,s) with ⟨v|e1,s1⟩ <;> rw [hx] at h <;> simp only at h
    · rcases hxs : evaluate (xs,env2,s1) with ⟨vs|e2,s2⟩ <;> rw [hxs] at h <;> simp only at h
      · cases h
        obtain ⟨b, hb, hrel⟩ := ih _ _ _ _ _ _ _ ⟨hxs, hr⟩
        have hlen := Aux.M11PartC.BviEv.ev_len hb
        obtain ⟨w, rfl⟩ := Aux.M11PartC.BviEv.ev_one hx
        have : ∃ c, evaluate ([delete_var x],env2,s) = (semanticPrimitives.Rval [c],s1) ∧
            (c :: (b ++ env2))[extract x xs]? = some w := by
          cases x with
          | Var n =>
            rw [Aux.M11PartC.BviEv.ev_Var] at hx
            split at hx
            · rename_i u hu
              cases hx
              refine ⟨_, Aux.M11PartC.BviEv.ev_Const 0 (by simp [backend_common.small_enough_int]) _ _, ?_⟩
              simp only [extract, List.getElem?_cons_succ]
              rw [List.length_map] at hlen
              rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel, hu]
            · cases hx
          | _ => exact ⟨w, hx, rfl⟩
        obtain ⟨c, hc, hw⟩ := this
        refine ⟨c :: b, ?_, ?_⟩
        · rw [List.map_cons, Aux.M11PartC.BviEv.ev_cons, hc]; simp only; rw [hb]; rfl
        · simp only [extract_list, List.cons_append, env_rel, HD, v_rel, LLOOKUP, _root_.Aux.oEL_eq]
          exact ⟨hw, hrel⟩
      · cases h
    · cases h

/- HOL4: evaluate (SNOC x y,env,s) = (Rval a,r) ==> ?a1 a2 r1. a = SNOC a1 a2 /\ LENGTH y = LENGTH a2 /\ evaluate (y,env,s) = (Rval a2,r1) /\ evaluate ([x],env,r1) = (Rval [a1],r) -/
theorem evaluate_SNOC_Rval {κ φ : Type} (s : bviSem.state κ φ) (r : bviSem.state κ φ) :
    evaluate (SNOC x y, env, s) = (semanticPrimitives.Rval a, r) →
      ∃ a1 a2 r1, a = SNOC a1 a2 ∧ y.length = a2.length ∧
        evaluate (y, env, s) = (semanticPrimitives.Rval a2, r1) ∧
        evaluate ([x], env, r1) = (semanticPrimitives.Rval (β := bviSem.exn_or_ret) [a1], r) := by
  intro h
  rw [_root_.Aux.SNOC_eq, Aux.M11PartC.BviEv.ev_append] at h
  rcases hy : evaluate (y,env,s) with ⟨v|e1,s1⟩ <;> rw [hy] at h <;> simp only at h
  · rcases hx : evaluate ([x],env,s1) with ⟨vs|e2,s2⟩ <;> rw [hx] at h <;> simp only at h
    · cases h
      obtain ⟨w, rfl⟩ := Aux.M11PartC.BviEv.ev_one hx
      exact ⟨w, v, s1, by rw [_root_.Aux.SNOC_eq], (Aux.M11PartC.BviEv.ev_len hy).symm, rfl, hx⟩
    · cases h
  · cases h

/- HOL4: compile ax d (x::xs) = compile ax d [x] ++ compile ax d xs -/
theorem compile_CONS : compile ax d (x :: xs) = compile ax d [x] ++ compile ax d xs := by
  simp [compile, compile_list]

/- HOL4: !xs ys ax d. compile ax d (xs ++ ys) = compile ax d xs ++ compile ax d ys -/
theorem compile_APPEND : ∀ xs ys ax d, compile ax d (xs ++ ys) = compile ax d xs ++ compile ax d ys := by
  intro xs
  change ∀ ys ax d, compile_list ax d (xs ++ ys) = compile_list ax d xs ++ compile_list ax d ys
  induction xs with
  | nil => intro ys ax d; simp [compile_list]
  | cons x xs ih =>
    intro ys ax d
    simp only [List.cons_append, compile_list]
    rw [ih]

/- HOL4: (b1 ==> b2 ==> b3) <=> (b2 ==> b1 ==> b3) -/
theorem IMP_COMM : (b1 → b2 → b3) ↔ (b2 → b1 → b3) := by
  constructor <;> intro h a b <;> exact h b a

/- HOL4: !ax env1 env2 d a. env_rel ax d env1 env2 ==> env_rel (MAP ($+ (LENGTH a)) ax) (d + LENGTH a) env1 (a ++ env2) -/
theorem env_rel_MAP {α : Type} : ∀ (ax : List Nat) (env1 env2 a : List α) (d : Nat),
    env_rel ax d env1 env2 → env_rel (ax.map (fun n => n + a.length)) (d + a.length) env1 (a ++ env2) := by
  intro ax
  induction ax with
  | nil =>
    intro env1 env2 a d h
    simp only [env_rel, List.map_nil] at h ⊢
    have h0 : List.drop (d + a.length) a = [] := List.drop_eq_nil_of_le (by omega)
    rw [h, List.drop_append, h0, Nat.add_sub_cancel, List.nil_append]
  | cons k ax ih =>
    intro env1 env2 a d h
    cases env1 with
    | nil => simp [env_rel] at h
    | cons x e1 =>
      cases env2 with
      | nil => simp [env_rel] at h
      | cons y e2 =>
        simp only [env_rel, v_rel, LLOOKUP, _root_.Aux.oEL_eq] at h
        cases a with
        | nil => simpa [env_rel, v_rel, LLOOKUP, _root_.Aux.oEL_eq] using h
        | cons b a =>
          have := ih e1 e2 (a ++ [y]) d h.2
          simp only [List.map_cons, List.cons_append, env_rel, v_rel, LLOOKUP, _root_.Aux.oEL_eq]
          constructor
          · rw [← List.cons_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
            exact h.1
          · simpa [List.append_assoc] using this

/- HOL4: !vs ax d env1 env2. env_rel ax d env1 env2 ==> env_rel (REPLICATE (LENGTH vs) 0 ++ ax) d (vs ++ env1) (vs ++ env2) -/
theorem env_rel_REPLICATE_0 {α : Type} : ∀ (vs : List α) (ax : List Nat) (d : Nat) (env1 env2 : List α),
    env_rel ax d env1 env2 → env_rel (List.replicate vs.length 0 ++ ax) d (vs ++ env1) (vs ++ env2) := by
  intro vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
    intro ax d env1 env2 h
    simp only [List.length_cons, List.replicate_succ, List.cons_append, env_rel, v_rel]
    constructor
    · simp [LLOOKUP, Aux.oEL_eq]
    · apply ih ax d env1 env2 h

end bvi_letProof

namespace Aux.M11PartC.BviLet
open HOL misc bvi bvi_let bviSem bviProps bvi_letProof
open bvlSem (Boolv)
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open BviEv
local notation "evaluate" => bviSem.evaluate

theorem compile_list_eq (ax : List Nat) (d : Nat) (xs : List bvi.exp) :
    compile_list ax d xs = xs.map (compile_sing ax d) := by
  induction xs with
  | nil => rw [compile_list]; rfl
  | cons x xs ih => rw [compile_list, ih]; rfl

theorem front_snoc {α : Type} (ys : List α) (z : α) : HOL.FRONT (ys ++ [z]) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons w ws =>
      change y :: HOL.FRONT ((w :: ws) ++ [z]) = _
      rw [ih]

theorem last_snoc {α : Type} [Nonempty α] (ys : List α) (z : α) : HOL.LAST (ys ++ [z]) = z := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons w ws => exact ih

theorem cs_LetNil (ax : List Nat) (d : Nat) (x : bvi.exp) :
    compile_sing ax d (.Let [] x) = compile_sing ax d x := by
  rw [compile_sing]; simp

theorem cs_LetSnoc (ax : List Nat) (d : Nat) (ys : List bvi.exp) (z : bvi.exp) :
    compile_sing ax d (.Let (ys ++ [z]) (.Var ys.length)) =
      .Let (ys.map (compile_sing ax d)) (compile_sing (ax.map (fun n => n + ys.length)) (d + ys.length) z) := by
  rw [compile_sing]
  simp [compile_list_eq, front_snoc, last_snoc]

theorem cs_Let (ax : List Nat) (d : Nat) (xs : List bvi.exp) (x : bvi.exp) (h1 : xs ≠ [])
    (h2 : x ≠ .Var (xs.length - 1)) :
    compile_sing ax d (.Let xs x) =
      .Let ((xs.map (compile_sing ax d)).map delete_var)
        (compile_sing (extract_list (xs.map (compile_sing ax d)) ++ ax) d x) := by
  rw [compile_sing]
  have : xs.length ≠ 0 := by simpa using h1
  simp only [this, h2, if_false, compile_list_eq]

theorem cs_Call (ax : List Nat) (d t : Nat) (dest : Option Nat) (xs : List bvi.exp) (h : Option bvi.exp) :
    compile_sing ax d (.Call t dest xs h) =
      .Call t dest (xs.map (compile_sing ax d)) (h.map (compile_sing (0::ax) d)) := by
  cases h <;> simp [compile_sing, compile_list_eq]

theorem let_cases (xs : List bvi.exp) (x : bvi.exp) :
    xs = [] ∨ (∃ ys z, xs = ys ++ [z] ∧ x = .Var ys.length) ∨ (xs ≠ [] ∧ x ≠ .Var (xs.length - 1)) := by
  rcases _root_.Aux.eq_nil_or_snoc xs with h | ⟨ys, z, h⟩
  · exact Or.inl h
  · right
    by_cases hx : x = .Var (xs.length - 1)
    · left; exact ⟨ys, z, h, by rw [hx, h]; simp⟩
    · right; exact ⟨by rw [h]; simp, hx⟩

def EvP (κ φ : Type) (x : bvi.exp) : Prop :=
  ∀ (env1 env2 : List bvlSem.v) (s s2 : bviSem.state κ φ) ax res d,
    evaluate ([x],env1,s) = (res,s2) → env_rel ax d env1 env2 → res ≠ Rerr (Rabort Rtype_error) →
      evaluate ([compile_sing ax d x],env2,s) = (res,s2)

theorem evP_list {κ φ : Type} (xs : List bvi.exp) (h : ∀ x ∈ xs, EvP κ φ x) :
    ∀ (env1 env2 : List bvlSem.v) (s s2 : bviSem.state κ φ) ax res d,
      evaluate (xs,env1,s) = (res,s2) → env_rel ax d env1 env2 → res ≠ Rerr (Rabort Rtype_error) →
        evaluate (xs.map (compile_sing ax d),env2,s) = (res,s2) := by
  induction xs with
  | nil => intro env1 env2 s s2 ax res d he _ _; rw [ev_nil] at he; rw [List.map_nil, ev_nil, he]
  | cons x xs ih =>
    intro env1 env2 s s2 ax res d he hr hn
    rw [ev_cons] at he
    rw [List.map_cons, ev_cons]
    rcases hx : evaluate ([x],env1,s) with ⟨v|e1,s1⟩ <;> rw [hx] at he <;> simp only at he
    · rw [h x (by simp) _ _ _ _ _ _ _ hx hr (by simp)]
      simp only
      rcases hxs : evaluate (xs,env1,s1) with ⟨vs|e2,s2⟩ <;> rw [hxs] at he <;> simp only at he
      · cases he
        rw [ih (fun y hy => h y (by simp [hy])) _ _ _ _ _ _ _ hxs hr (by simp)]
      · cases he
        rw [ih (fun y hy => h y (by simp [hy])) _ _ _ _ _ _ _ hxs hr hn]
    · cases he
      rw [h x (by simp) _ _ _ _ _ _ _ hx hr hn]

theorem evP_all (κ φ : Type) : (∀ x, EvP κ φ x) ∧ (∀ xs : List bvi.exp, ∀ x ∈ xs, EvP κ φ x) := by
  apply bvi_ind _ _ (fun h => ∀ x, h = some x → EvP κ φ x)
  · intro n env1 env2 s s2 ax res d he hr hn
    rw [ev_Var] at he
    rw [compile_sing]
    split at he
    · rename_i v hv
      have := env_rel_get _ _ _ _ _ _ hr hv
      cases he
      simp only [LLOOKUP, _root_.Aux.oEL_eq]
      split <;> rename_i hl <;> rw [hl] at this <;> simp only [Option.getD_some, Option.getD_none] at this <;>
        rw [ev_Var, this]
    · cases he; exact absurd rfl hn
  · intro a b c ha hb hc env1 env2 s s2 ax res d he hr hn
    rw [ev_If] at he
    rw [compile_sing, ev_If]
    rcases hx : evaluate ([a],env1,s) with ⟨v|e1,s1⟩ <;> rw [hx] at he <;> simp only at he
    · rw [ha _ _ _ _ _ _ _ hx hr (by simp)]
      simp only
      split at he
      · rename_i h1; rw [if_pos h1]; exact hb _ _ _ _ _ _ _ he hr hn
      · rename_i h1
        rw [if_neg h1]
        split at he
        · rename_i h2; rw [if_pos h2]; exact hc _ _ _ _ _ _ _ he hr hn
        · cases he; exact absurd rfl hn
    · cases he; rw [ha _ _ _ _ _ _ _ hx hr hn]
  · intro xs x hxs hx env1 env2 s s2 ax res d he hr hn
    rw [ev_Let] at he
    rcases let_cases xs x with rfl | ⟨ys, z, rfl, rfl⟩ | ⟨h1, h2⟩
    · rw [ev_nil] at he
      rw [cs_LetNil]
      exact hx _ _ _ _ _ _ _ he hr hn
    · rw [cs_LetSnoc, ev_Let]
      rw [ev_append] at he
      rcases hy : evaluate (ys,env1,s) with ⟨v|e1,s1⟩ <;> rw [hy] at he <;> simp only at he
      · rw [evP_list ys (fun y h => hxs y (by simp [h])) _ _ _ _ _ _ _ hy hr (by simp)]
        simp only
        have hl := ev_len hy
        have hr2 := env_rel_MAP ax env1 env2 v d hr
        rw [hl] at hr2
        rcases hz : evaluate ([z],env1,s1) with ⟨w|e1,s2⟩ <;> rw [hz] at he <;> simp only at he
        · obtain ⟨u, rfl⟩ := ev_one hz
          rw [hxs z (by simp) _ _ _ _ _ _ _ hz hr2 (by simp)]
          rw [ev_Var, List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.sub_self] at he
          simpa using he
        · cases he
          rw [hxs z (by simp) _ _ _ _ _ _ _ hz hr2 hn]
      · cases he
        rw [evP_list ys (fun y h => hxs y (by simp [h])) _ _ _ _ _ _ _ hy hr hn]
    · rw [cs_Let _ _ _ _ h1 h2, ev_Let]
      rcases hy : evaluate (xs,env1,s) with ⟨v|e1,s1⟩ <;> rw [hy] at he <;> simp only at he
      · have h3 := evP_list xs hxs _ _ _ _ _ _ _ hy hr (by simp)
        obtain ⟨b, hb, hr2⟩ := evaluate_delete_var_Rval _ _ _ _ _ _ _ _ ⟨h3, hr⟩
        rw [hb]
        exact hx _ _ _ _ _ _ _ he hr2 hn
      · cases he
        have h3 := evP_list xs hxs _ _ _ _ _ _ _ hy hr hn
        rw [evaluate_delete_var_Rerr _ _ _ _ _ ⟨h3, by intro h; exact hn (by rw [h])⟩]
  · intro x hx env1 env2 s s2 ax res d he hr hn
    rw [ev_Raise] at he
    rw [compile_sing, ev_Raise]
    rcases h1 : evaluate ([x],env1,s) with ⟨v|e1,s1⟩ <;> rw [h1] at he <;> simp only at he
    · rw [hx _ _ _ _ _ _ _ h1 hr (by simp)]; exact he
    · cases he; rw [hx _ _ _ _ _ _ _ h1 hr hn]
  · intro x hx env1 env2 s s2 ax res d he hr hn
    rw [ev_Tick] at he
    rw [compile_sing, ev_Tick]
    split at he
    · rename_i h1; rw [if_pos h1, he]
    · rename_i h1; rw [if_neg h1]; exact hx _ _ _ _ _ _ _ he hr hn
  · intro t dest xs h hxs hh env1 env2 s s2 ax res d he hr hn
    rw [ev_Call] at he
    rw [cs_Call, ev_Call]
    split at he
    · cases he; exact absurd rfl hn
    rename_i hc
    rw [if_neg (by cases h <;> simpa using hc)]
    rcases h1 : evaluate (xs,env1,s) with ⟨v|e1,s1⟩ <;> rw [h1] at he <;> simp only at he
    · rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr (by simp)]
      simp only
      rcases h2 : bodyRes t dest v s1 with ⟨w|⟨⟨w|w⟩|w⟩,s3⟩ <;> rw [h2] at he <;> simp only [callRes] at he ⊢ <;>
        try exact he
      cases h with
      | none => exact he
      | some y =>
        simp only [handRes, Option.map_some] at he ⊢
        rcases h3 : evaluate ([y],w::env1,s3) with ⟨r,s4⟩
        rw [h3] at he
        have hr2 : env_rel (0::ax) d (w::env1) (w::env2) := by
          simp only [env_rel, v_rel, LLOOKUP, _root_.Aux.oEL_eq]
          exact ⟨rfl, hr⟩
        rw [hh y rfl _ _ _ _ _ _ _ h3 hr2 (by rintro rfl; cases he; exact hn rfl), he]
    · cases he; rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr hn]
  · intro loc n env1 env2 s s2 ax res d he hr hn
    rw [ev_Force] at he
    rw [compile_sing]
    split at he
    · rename_i v hv
      have := env_rel_get _ _ _ _ _ _ hr hv
      simp only [LLOOKUP, _root_.Aux.oEL_eq]
      split <;> rename_i hl <;> rw [hl] at this <;> simp only [Option.getD_some, Option.getD_none] at this <;>
        rw [ev_Force, this, ← he]
    · cases he; exact absurd rfl hn
  · intro o xs hxs env1 env2 s s2 ax res d he hr hn
    rw [ev_Op] at he
    rw [compile_sing, ev_Op, compile_list_eq]
    rcases h1 : evaluate (xs,env1,s) with ⟨v|e1,s1⟩ <;> rw [h1] at he <;> simp only at he
    · rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr (by simp)]; exact he
    · cases he; rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr hn]
  · intro rets t dest xs y hxs hy env1 env2 s s2 ax res d he hr hn
    rw [ev_LetCall] at he
    rw [compile_sing, ev_LetCall, compile_list_eq]
    rcases h1 : evaluate (xs,env1,s) with ⟨v|e1,s1⟩ <;> rw [h1] at he <;> simp only at he
    · rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr (by simp)]
      simp only
      rcases h2 : bodyRes t (some dest) v s1 with ⟨w|⟨⟨w|w⟩|w⟩,s3⟩ <;> rw [h2] at he <;>
        simp only [letRes] at he ⊢ <;> try exact he
      split at he
      · rename_i hl
        rw [if_pos hl]
        subst hl
        exact hy _ _ _ _ _ _ _ he (env_rel_REPLICATE_0 w ax d env1 env2 hr) hn
      · cases he; exact absurd rfl hn
    · cases he; rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr hn]
  · intro xs hxs env1 env2 s s2 ax res d he hr hn
    rw [ev_Return] at he
    rw [compile_sing, ev_Return, compile_list_eq]
    rcases h1 : evaluate (xs,env1,s) with ⟨v|e1,s1⟩ <;> rw [h1] at he <;> simp only at he
    · rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr (by simp)]; exact he
    · cases he; rw [evP_list xs hxs _ _ _ _ _ _ _ h1 hr hn]
  · simp
  · intro x xs hx hxs y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hxs y hy
  · intro x h; cases h
  · intro x hx y hy; cases hy; exact hx

end Aux.M11PartC.BviLet

namespace bvi_letProof
open HOL misc bvi bvi_let bviSem bviProps bvlSem
local notation "evaluate" => bviSem.evaluate

/- HOL4: !xs env1 (s1:('c,'ffi) bviSem$state) ax env2 res s2 ys d. evaluate (xs,env1,s1) = (res,s2) /\ env_rel ax d env1 env2 /\ res <> Rerr (Rabort Rtype_error) ==> evaluate (compile ax d xs,env2,s1) = (res,s2) -/
theorem evaluate_env_rel {κ φ α : Type} : ∀ xs (env1 env2 : List bvlSem.v) (s1 s2 : bviSem.state κ φ) ax res (ys : α) d,
    evaluate (xs, env1, s1) = (res, s2) ∧ env_rel ax d env1 env2 ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
      evaluate (compile ax d xs, env2, s1) = (res, s2) := by
  rintro xs env1 env2 s1 s2 ax res ys d ⟨h1, h2, h3⟩
  rw [compile, Aux.M11PartC.BviLet.compile_list_eq]
  exact Aux.M11PartC.BviLet.evP_list xs ((Aux.M11PartC.BviLet.evP_all κ φ).2 xs) _ _ _ _ _ _ _ h1 h2 h3

/- HOL4: !xs s2 s1 res env. evaluate (xs,env,s1) = (res,s2) /\ res <> Rerr (Rabort Rtype_error) ==> evaluate (compile [] 0 xs,env,s1) = (res,s2) -/
theorem compile_thm {κ φ : Type} : ∀ xs (s2 s1 : bviSem.state κ φ) res (env : List bvlSem.v),
    evaluate (xs, env, s1) = (res, s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
      evaluate (compile [] 0 xs, env, s1) = (res, s2) := by
  rintro xs s2 s1 res env ⟨h1, h2⟩
  exact evaluate_env_rel xs env env s1 s2 [] res () 0 ⟨h1, by simp [env_rel], h2⟩

/- HOL4: evaluate ([d],env,s) = (r,t) /\ r <> Rerr (Rabort Rtype_error) ==> evaluate ([compile_exp d],env,s) = (r,t) -/
theorem evaluate_compile_exp :
    evaluate ([d], env, s) = (r, t) ∧ r ≠ .Rerr (.Rabort .Rtype_error) →
      evaluate ([compile_exp d], env, s) = (r, t) := by
  intro h
  have := compile_thm [d] t s r env h
  simpa [compile_exp, compile, Aux.M11PartC.BviLet.compile_list_eq] using this

/- HOL4: !x. get_code_labels (delete_var x) = get_code_labels x -/
theorem dest_var_code_labels : ∀ x, get_code_labels (delete_var x) = get_code_labels x := by
  intro x
  cases x <;> simp [delete_var, get_code_labels, get_code_labels_list, closLang.assign_get_code_label]
  all_goals funext n <;> simp [HOL.UNION, HOL.EMPTY]

end bvi_letProof

namespace Aux.M11PartC.BviLet
open HOL misc bvi bvi_let bviSem bviProps bvi_letProof BviLab

def LabP (x : bvi.exp) : Prop := ∀ ax d n, get_code_labels (compile_sing ax d x) n ↔ get_code_labels x n

theorem labP_list (xs : List bvi.exp) (h : ∀ x ∈ xs, LabP x) (ax : List Nat) (d n : Nat) :
    (∃ x ∈ xs.map (compile_sing ax d), get_code_labels x n) ↔ ∃ x ∈ xs, get_code_labels x n := by
  constructor
  · rintro ⟨y, hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, (h x hx _ _ _).1 hn⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨_, List.mem_map_of_mem hx, (h x hx _ _ _).2 hn⟩

theorem lab_delete (xs : List bvi.exp) (n : Nat) :
    (∃ x ∈ xs.map delete_var, get_code_labels x n) ↔ ∃ x ∈ xs, get_code_labels x n := by
  constructor
  · rintro ⟨y, hy, hn⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, by rwa [dest_var_code_labels] at hn⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨_, List.mem_map_of_mem hx, by rwa [dest_var_code_labels]⟩

theorem labP_all : (∀ x, LabP x) ∧ (∀ xs : List bvi.exp, ∀ x ∈ xs, LabP x) := by
  apply bvi_ind _ _ (fun h => ∀ x, h = some x → LabP x)
  · intro n ax d k
    rw [compile_sing]
    split <;> simp only [lab_Var]
  · intro a b c ha hb hc ax d n
    rw [compile_sing, lab_If, lab_If, ha, hb, hc]
  · intro xs x hxs hx ax d n
    rcases let_cases xs x with rfl | ⟨ys, z, rfl, rfl⟩ | ⟨h1, h2⟩
    · rw [cs_LetNil, hx, lab_Let]; simp
    · rw [cs_LetSnoc, lab_Let, lab_Let, labP_list ys (fun y h => hxs y (by simp [h])), hxs z (by simp),
        lab_Var]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨x, h, hn⟩ | h)
        · exact Or.inl ⟨x, Or.inl h, hn⟩
        · exact Or.inl ⟨z, Or.inr rfl, h⟩
      · rintro (⟨x, h | rfl, hn⟩ | h)
        · exact Or.inl ⟨x, h, hn⟩
        · exact Or.inr hn
        · exact h.elim
    · rw [cs_Let _ _ _ _ h1 h2, lab_Let, lab_Let, lab_delete, labP_list xs hxs, hx]
  · intro x hx ax d n
    rw [compile_sing, lab_Raise, lab_Raise, hx]
  · intro x hx ax d n
    rw [compile_sing, lab_Tick, lab_Tick, hx]
  · intro t dest xs h hxs hh ax d n
    rw [cs_Call, lab_Call, lab_Call, labP_list xs hxs]
    cases h with
    | none => simp
    | some y => simp [hh y rfl (0::ax) d n]
  · intro l v ax d n
    rw [compile_sing]
    split <;> simp only [lab_Force]
  · intro o xs hxs ax d n
    rw [compile_sing, compile_list_eq, lab_Op, lab_Op, labP_list xs hxs]
  · intro r t dest xs y hxs hy ax d n
    rw [compile_sing, compile_list_eq, lab_LetCall, lab_LetCall, labP_list xs hxs, hy]
  · intro xs hxs ax d n
    rw [compile_sing, compile_list_eq, lab_Return, lab_Return, labP_list xs hxs]
  · simp
  · intro x xs hx hxs y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hxs y hy
  · intro x h; cases h
  · intro x hx y hy; cases hy; exact hx

end Aux.M11PartC.BviLet

namespace bvi_letProof
open HOL misc bvi bvi_let bviSem bviProps bvlSem
local notation "evaluate" => bviSem.evaluate

/- HOL4: !x y z. BIGUNION (set (MAP get_code_labels (compile x y z))) = BIGUNION (set (MAP get_code_labels z)) -/
theorem compile_code_labels : ∀ x y z,
    BIGUNION (HOL.LIST_TO_SET ((compile x y z).map get_code_labels)) =
      BIGUNION (HOL.LIST_TO_SET (z.map get_code_labels)) := by
  intro x y z
  funext n
  apply propext
  rw [compile, Aux.M11PartC.BviLet.compile_list_eq, Aux.M11PartC.BviLab.bigunion_iff,
    Aux.M11PartC.BviLab.bigunion_iff]
  exact Aux.M11PartC.BviLet.labP_list z (Aux.M11PartC.BviLet.labP_all.2 z) x y n

/- HOL4: !x. get_code_labels (compile_exp x) = get_code_labels x -/
theorem compile_exp_code_labels : ∀ x, get_code_labels (compile_exp x) = get_code_labels x := by
  intro x
  funext n
  apply propext
  have : compile_exp x = compile_sing [] 0 x := by
    simp [compile_exp, compile, Aux.M11PartC.BviLet.compile_list_eq]
  rw [this]
  exact Aux.M11PartC.BviLet.labP_all.1 x [] 0 n
end bvi_letProof
