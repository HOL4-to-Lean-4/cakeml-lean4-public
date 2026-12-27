import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.Arm8.Arm8Target

noncomputable section
namespace Aux.M16PartW
open Classical HOL mlstring semanticPrimitives «namespace» evaluate ml_translator
open ast (exp pat)
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000


abbrev Env := sem_env v
abbrev Ctx := env_ctor
abbrev Label := Nat × stamp
abbrev Spec := Env → v → Prop

def Run (ρ : Env) (e : exp) (u : v) : Prop :=
  ∀ st : state Unit, evaluate st ρ [e] = (st, Rval [u])

def Solvable (c : Ctx) (P : Spec) : Prop :=
  ∃ e, ∀ ρ, ρ.c = c → ∀ u, P ρ u → Run ρ e u

def Input {α : Type} (R : α → v → Prop) (e : exp) (P : α → Spec) : Spec :=
  fun ρ u => ∃ x y, R x y ∧ Run ρ e y ∧ P x ρ u

def Has (c : Ctx) (d : Label) : Prop := ∃ n, nsLookup c (Short n) = some d

def sym (c : Ctx) (d : Label) := Classical.epsilon (fun n => nsLookup c (Short n) = some d)

theorem named {c d} (h : Has c d) : nsLookup c (Short (sym c d)) = some d :=
  Classical.epsilon_spec h

theorem makeCtx (ds : List Label) : ∃ c : Ctx, ∀ d ∈ ds, Has c d := by
  suffices ∃ a : List (mlstring × Label), ∀ d ∈ ds, ∃ n, ALOOKUP a n = some d by
    obtain ⟨a,ha⟩ := this
    exact ⟨Bind a [],ha⟩
  induction ds with
  | nil => exact ⟨[],by simp⟩
  | cons d ds ih =>
    obtain ⟨a,h⟩ := ih
    let b := a.map (fun p => strlen p.1)
    let n := implode (List.replicate (b.sum + 1) (CHR 0))
    refine ⟨(n,d)::a,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n,by simp [ALOOKUP]⟩
    obtain ⟨k,hk⟩ := h x hx
    have mem : (k,x) ∈ a := by
      clear h
      induction a with
      | nil => simp [ALOOKUP] at hk
      | cons p a ih =>
        cases p
        rw [ALOOKUP] at hk
        split at hk
        · cases hk; subst_vars; simp
        · exact List.mem_cons_of_mem _ (ih hk)
    have ne : n ≠ k := by
      have hb : strlen k ∈ b := List.mem_map_of_mem mem
      have le : strlen k ≤ b.sum := by
        generalize b = l at hb ⊢
        induction l with
        | nil => simp at hb
        | cons i l ih =>
          rw [List.sum_cons]
          rcases List.mem_cons.mp hb with h | h
          · omega
          · have := ih h; omega
      intro e
      rw [← e] at le
      simp [n, strlen, LENGTH] at le
      omega
    exact ⟨k,by simp [ALOOKUP, ne, hk]⟩

variable {ρ : Env} {e e₁ e₂ : exp} {u u₁ u₂ : v}

theorem literal (ρ : Env) (l : ast.lit) : Run ρ (.Lit l) (Litv l) := by
  intro st
  rw [evaluate]

theorem ident {n : mlstring} (h : nsLookup ρ.v (Short n) = some u) :
    Run ρ (.Ident (Short n)) u := by
  intro st
  rw [evaluate, h]

theorem fixRun (h : Run ρ e u) (st : state Unit) :
    fix_clock st (evaluate st ρ [e]) = (st, Rval [u]) := by
  rw [h st, fix_clock]
  simp

theorem runIf {b : Prop} (h : Run ρ e (Boolv b))
    (ht : b → Run ρ e₁ u) (hf : ¬b → Run ρ e₂ u) :
    Run ρ (.If e e₁ e₂) u := by
  intro st
  rw [evaluate, fixRun h st]
  dsimp only [HD]
  by_cases hb : b
  · have hi : do_if (Boolv b) e₁ e₂ = some e₁ := by simp [do_if, hb]
    rw [hi]
    exact ht hb st
  · have ne : Boolv False ≠ Boolv True := by
      simp [Boolv]
    have hi : do_if (Boolv b) e₁ e₂ = some e₂ := by simp [do_if, hb, ne]
    rw [hi]
    exact hf hb st

theorem runPair (h₁ : Run ρ e₁ u₁) (h₂ : Run ρ e₂ u₂) (st : state Unit) :
    evaluate st ρ [e₁,e₂] = (st, Rval [u₁,u₂]) := by
  rw [evaluate, fixRun h₁ st]
  simp [h₂ st,HD]

theorem runApp (o : ast.op) (h₁ : Run ρ e₁ u₁) (h₂ : Run ρ e₂ u₂)
    (hop : o ≠ .Opapp ∧ o ≠ .Eval ∧ o ≠ .PtrEq ∧ o ≠ .ThunkOp .ForceThunk)
    (ha : ∀ st : state Unit, do_app (st.refs,st.ffi) o [u₁,u₂] =
      some ((st.refs,st.ffi),Rval u)) : Run ρ (.App o [e₁,e₂]) u := by
  intro st
  rw [evaluate]
  have hp : fix_clock st (evaluate st ρ (REVERSE [e₁,e₂])) = (st,Rval [u₂,u₁]) := by
    rw [show REVERSE [e₁,e₂] = [e₂,e₁] from rfl, runPair h₂ h₁, fix_clock]
    simp
  rw [hp]
  simp only [hop.1, hop.2.1, hop.2.2.1, hop.2.2.2, ↓reduceIte,
    show REVERSE [u₂,u₁] = [u₁,u₂] from rfl, ha st]
  rfl

theorem runLt {i j : Int} (hi : Run ρ e₁ (INT_v i)) (hj : Run ρ e₂ (INT_v j)) :
    Run ρ (.App (.Test (.Compare .Lt) .IntT) [e₁,e₂]) (Boolv (i < j)) := by
  apply runApp _ hi hj (by simp)
  intro st
  rw [Aux.M5PartA.testApp]
  rfl

theorem runMod {i j : Int} (hi : Run ρ e₁ (INT_v i)) (hj : Run ρ e₂ (INT_v j)) (h : 0 < j) :
    Run ρ (.App (.Arith (.Mod .RoundDown) .IntT) [e₁,e₂]) (INT_v (i % j)) := by
  apply runApp _ hi hj (by simp)
  intro st
  rw [Aux.M5PartA.arithApp]
  have ne : j ≠ 0 := by omega
  simp [EVERY, check_type, do_arith, MAP, INT_v, the_Litv_IntLit, int_mod, ne,
    Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt h)]

def pick (c : Ctx) (e : exp) (d : Label) (ps : List pat) (a b : exp) :=
  exp.Mat e [(.Pcon (some (Short (sym c d))) ps,a),(.Pany,b)]

def branch (c : Ctx) (e : exp) (d : Label) (a b : exp) :=
  pick c e d (List.replicate d.1 .Pany) a b

def field (c : Ctx) (e : exp) (d : Label) (i : Nat) :=
  pick c e d (List.replicate i .Pany ++ [.Pvar (mlit "")] ++ List.replicate (d.1 - i - 1) .Pany)
    (.Ident (Short (mlit ""))) e

theorem matchHit {c d ps a b bs} (hc : ρ.c = c) (he : Run ρ e u)
    (hp : ALL_DISTINCT (ast.pats_bindings ps))
    (hm : ∀ s, pmatch c s (.Pcon (some (Short (sym c d))) ps) u [] = Match bs)
    (ha : Run {ρ with v := nsAppend (alist_to_ns bs) ρ.v} a u₁) :
    Run ρ (pick c e d ps a b) u₁ := by
  intro st
  unfold pick
  rw [evaluate, fixRun he st]
  dsimp only [HD]
  simp only [hc, MAP, List.map_cons, List.map_nil, can_pmatch_all, hm, pmatch, reduceCtorEq,
    ↓reduceIte, evaluate_match, ast.pat_bindings, hp]
  rw [← hc]
  exact ha st

theorem matchMiss {c d ps a b} (hc : ρ.c = c) (he : Run ρ e u)
    (hp : ALL_DISTINCT (ast.pats_bindings ps))
    (hm : ∀ s, pmatch c s (.Pcon (some (Short (sym c d))) ps) u [] = No_match)
    (hb : Run ρ b u₁) : Run ρ (pick c e d ps a b) u₁ := by
  intro st
  unfold pick
  rw [evaluate, fixRun he st]
  dsimp only [HD]
  simp only [hc, MAP, List.map_cons, List.map_nil, can_pmatch_all, hm, pmatch, reduceCtorEq,
    ↓reduceIte, evaluate_match, ast.pat_bindings, hp, ALL_DISTINCT]
  have h : nsAppend (alist_to_ns []) ρ.v = ρ.v := by cases ρ.v; rfl
  rw [h]
  rw [← hc]
  exact hb st

theorem anyBinds (n : Nat) : ast.pats_bindings (List.replicate n .Pany) = [] := by
  induction n <;> simp_all [List.replicate_succ, ast.pats_bindings, ast.pat_bindings]

theorem anyMatch (c : Ctx) (s) (vs : List v) :
    pmatch_list c s (List.replicate vs.length .Pany) vs [] = Match [] := by
  induction vs <;> simp_all [List.replicate_succ, pmatch_list, pmatch]

theorem hit {c st vs a b} (hc : ρ.c = c) (he : Run ρ e (Conv (some st) vs))
    (hd : Has c (vs.length, st)) (ha : Run ρ a u₁) :
    Run ρ (branch c e (vs.length, st) a b) u₁ := by
  refine matchHit (bs := []) hc he (by rw [anyBinds]; trivial) ?_ ?_
  · intro s
    have ht : same_type st st := by cases st <;> simp [same_type]
    rw [pmatch, named hd]
    simp [ht, LENGTH, same_ctor, anyMatch]
  · have h : nsAppend (alist_to_ns []) ρ.v = ρ.v := by cases ρ.v; rfl
    rw [h]
    exact ha

theorem miss {c nm nm' ty k j n vs a b} (hc : ρ.c = c)
    (he : Run ρ e (Conv (some (TypeStamp nm ty k)) vs))
    (hd : Has c (n,TypeStamp nm' ty j)) (hne : j ≠ k) (hb : Run ρ b u₁) :
    Run ρ (branch c e (n, TypeStamp nm' ty j) a b) u₁ := by
  refine matchMiss hc he (by rw [anyBinds]; trivial) ?_ hb
  intro s
  rw [pmatch, named hd]
  simp [same_type, same_ctor, hne, LENGTH]

theorem getField {c st vs} (hc : ρ.c = c) (he : Run ρ e (Conv (some st) vs))
    (hd : Has c (vs.length, st)) (i : Nat)
    (hp : ALL_DISTINCT (ast.pats_bindings (List.replicate i .Pany ++ [.Pvar (mlit "")] ++
        List.replicate (vs.length - i - 1) .Pany)))
    (hm : ∀ s, pmatch_list c s (List.replicate i .Pany ++ [.Pvar (mlit "")] ++
        List.replicate (vs.length - i - 1) .Pany) vs [] = Match [(mlit "",u)]) (hi : i < vs.length) :
    Run ρ (field c e (vs.length,st) i) u := by
  refine matchHit (bs := [(mlit "",u)]) hc he hp ?_ ?_
  · intro s
    have ht : same_type st st := by cases st <;> simp [same_type]
    rw [pmatch, named hd]
    have hl : i + 1 + (vs.length - i - 1) = vs.length := by omega
    simp only [ht, LENGTH, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, hl, same_ctor, and_self, ↓reduceIte, hm]
  · apply ident
    cases ρ.v
    simp [nsAppend, alist_to_ns, nsLookup, ALOOKUP]

end Aux.M16PartW
