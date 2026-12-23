/-
  Auxiliary (part D): the operations on the state of `FloydWarshallProg` and its exceptions.
-/
import CakeML.Aux.MCUPartD.MonadRules
import CakeML.Translator.Monadic.Examples.FloydWarshallProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase
open ml_monad_translatorBase ml_monad_translator ml_prog
open ml_translator hiding Eq And write_list
open Aux.M7PartE
open floyd_warshallProg
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {α φ : Type} {ro : Prop} {env : sem_env v} {st : graph} {cn : «namespace».id modN conN}
  {H : (graph → hprop) × ffi_proj φ} {a : α → v → Prop} {e e1 e2 : exp}

theorem starTrue (A : hprop) : STAR A (set_sep.cond True) = A := by
  funext s
  rw [Aux.M6PartA.comm]
  exact propext ((Aux.M6PartA.pureStar A True s).trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)

theorem flo_get_dim (p : ffi_proj φ) (h : nsLookup env.v (Short (mlit "dim")) = some dim) :
    EvalM ro env st (App Opderef [Var (Short (mlit "dim"))]) (MONAD NUM STATE_EXN_TYPE get_dim) (GRAPH, p) :=
  EvalM_read_heap ro env st p (mlit "dim") dim NUM STATE_EXN_TYPE
    (fun s => RARRAY_REL (floyd_warshallProg.OPTION_TYPE NUM) rarray_init_adj_mat_ref s.adj_mat) graph.dim h

theorem flo_set_dim (p : ffi_proj φ) {x : Nat} (h : nsLookup env.v (Short (mlit "dim")) = some dim)
    (hx : ml_translator.Eval env e (NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "dim")), e]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_dim x))
      (GRAPH, p) := by
  have g : GRAPH = fun s => STAR (STAR (REF_REL NUM dim s.dim)
      (RARRAY_REL (floyd_warshallProg.OPTION_TYPE NUM) rarray_init_adj_mat_ref s.adj_mat))
      (set_sep.cond ((fun _ : graph => True) s)) := funext fun s => (starTrue _).symm
  rw [g]
  exact EvalM_write_heap ro st p (mlit "dim") dim NUM (fun _ => True) STATE_EXN_TYPE
    (fun s => RARRAY_REL (floyd_warshallProg.OPTION_TYPE NUM) rarray_init_adj_mat_ref s.adj_mat) graph.dim
    (fun x s => { s with dim := x }) x e env (fun _ _ => rfl) (fun _ _ => rfl) h (fun _ => trivial) hx

theorem graph_comm : GRAPH = fun s => STAR
    (RARRAY_REL (floyd_warshallProg.OPTION_TYPE NUM) rarray_init_adj_mat_ref s.adj_mat) (REF_REL NUM dim s.dim) :=
  funext fun _ => Aux.M6PartA.comm _ _

theorem flo_length (p : ffi_proj φ) (h : nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref) :
    EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "adj_mat"))]])
      (MONAD NUM STATE_EXN_TYPE adj_mat_length) (GRAPH, p) := by
  rw [graph_comm]
  exact EvalM_R_Marray_length ro st p (mlit "adj_mat") rarray_init_adj_mat_ref (floyd_warshallProg.OPTION_TYPE NUM)
    STATE_EXN_TYPE (fun s => REF_REL NUM dim s.dim) graph.adj_mat () env h

theorem flo_sub (p : ffi_proj φ) {n : Nat} (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (h : nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref)
    (hn : ml_translator.Eval env e (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "adj_mat"))], e])
      (MONAD (floyd_warshallProg.OPTION_TYPE NUM) STATE_EXN_TYPE (adj_mat_sub n)) (GRAPH, p) := by
  rw [graph_comm]
  exact EvalM_R_Marray_sub_subscript ro st p (mlit "adj_mat") rarray_init_adj_mat_ref
    (floyd_warshallProg.OPTION_TYPE NUM) STATE_EXN_TYPE (fun s => REF_REL NUM dim s.dim) graph.adj_mat Subscript env n e
    (rfl : _ = _) h hc hn

theorem flo_update (p : ffi_proj φ) {n : Nat} {x : Option Nat}
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, ExnStamp 3))
    (h : nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref)
    (hn : ml_translator.Eval env e1 (NUM n)) (hx : ml_translator.Eval env e2 (floyd_warshallProg.OPTION_TYPE NUM x)) :
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "adj_mat"))], e1, e2])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_adj_mat n x)) (GRAPH, p) := by
  rw [graph_comm]
  exact EvalM_R_Marray_update_subscript ro st p (mlit "adj_mat") rarray_init_adj_mat_ref
    (floyd_warshallProg.OPTION_TYPE NUM) STATE_EXN_TYPE (fun s => REF_REL NUM dim s.dim) graph.adj_mat
    (fun x s => { s with adj_mat := x }) Subscript env n x e2 e1 h hc (rfl : _ = _) (fun _ _ => rfl) (fun _ _ => rfl)
    hn hx

theorem flo_alloc (p : ffi_proj φ) {n : Nat} {x : Option Nat}
    (h : nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref)
    (hn : ml_translator.Eval env e1 (NUM n)) (hx : ml_translator.Eval env e2 (floyd_warshallProg.OPTION_TYPE NUM x)) :
    EvalM ro env st (App Opassign [Var (Short (mlit "adj_mat")), App Aalloc [e1, e2]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_adj_mat n x)) (GRAPH, p) := by
  rw [graph_comm]
  exact EvalM_R_Marray_alloc ro st p (mlit "adj_mat") rarray_init_adj_mat_ref
    (floyd_warshallProg.OPTION_TYPE NUM) STATE_EXN_TYPE (fun s => REF_REL NUM dim s.dim) graph.adj_mat
    (fun x s => { s with adj_mat := x }) n x env e1 e2 h (fun _ _ => rfl) (fun _ _ => rfl) hn hx

/-! exceptions -/

theorem flo_raise_Subscript (hc : lookup_cons cn env = some (0, ExnStamp 3)) :
    EvalM ro env st (Raise (Con (some cn) [])) (MONAD a STATE_EXN_TYPE raise_Subscript) H :=
  raise0 hc (E := Subscript) (rfl : _ = _) rfl

theorem flo_raise_Fail {s : HOL.string} (hc : lookup_cons cn env = some (1, ExnStamp 4))
    (h : ml_translator.Eval env e (LIST_TYPE CHAR s)) :
    EvalM ro env st (Raise (Con (some cn) [e])) (MONAD a STATE_EXN_TYPE (raise_Fail s)) H :=
  raise1 hc h (E := Fail s) (fun w hw => ⟨w, rfl, hw⟩) rfl

theorem flo_handle_Subscript {a1 : Prop} {a2 : graph → Prop} {x1 x2 : M graph α state_exn}
    (hc : lookup_cons cn env = some (0, ExnStamp 3))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st', a2 st' → EvalM ro (write_list [] [] env) st' e2 (MONAD a STATE_EXN_TYPE x2) H)
    (h3 : ∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript, st')) → a2 st')) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) [], e2)]) (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H := by
  refine handleK (ι := Unit) (fun _ => Subscript) (fun _ vs => vs = []) (fun x f => handle_Subscript x (f ()))
    (x2 := fun _ => x2) (a2 := fun st' _ => a2 st') (names := []) ?_ ?_ ?_ ?_ ?_ (nodup_ok _ rfl) rfl hc h1 ?_
    (fun st' _ => h3 st')
  · intro x f s i s1 h
    simp only [handle_Subscript, h]
  · intro x f s h
    dsimp only [handle_Subscript]
    split
    · exact absurd (by assumption) (h () _)
    · rfl
  · rintro s ev hw
    exact ⟨[], hw, rfl, rfl⟩
  · intro E ev hE hn
    cases E with
    | Fail s => obtain ⟨w, rfl, _⟩ := hE; exact ⟨_, _, rfl, by decide⟩
    | Subscript => exact absurd rfl (hn ())
  · rintro _ _ _; rfl
  · rintro st' s _ rfl ha
    exact h2 st' ha

theorem flo_handle_Fail {a1 : Prop} {a2 : graph → HOL.string → Prop} {x1 : M graph α state_exn}
    {x2 : HOL.string → M graph α state_exn} {names : List mlstring}
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 1) (hc : lookup_cons cn env = some (1, ExnStamp 4))
    (h1 : a1 → EvalM ro env st e1 (MONAD a STATE_EXN_TYPE x1) H)
    (h2 : ∀ st' s w, LIST_TYPE CHAR s w → a2 st' s →
      EvalM ro (write_list names [w] env) st' e2 (MONAD a STATE_EXN_TYPE (x2 s)) H)
    (h3 : ∀ st' s, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail s), st')) → a2 st' s)) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) (MAP (fun x => Pvar x) names), e2)])
      (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H := by
  refine handleK Fail (fun s vs => ∃ w, vs = [w] ∧ LIST_TYPE CHAR s w) handle_Fail ?_ ?_ ?_ ?_ ?_ hd hl hc h1 ?_ h3
  · intro x f s i s1 h
    simp only [handle_Fail, h]
  · intro x f s h
    unfold handle_Fail
    split
    · exact absurd (by assumption) (h _ _)
    · rfl
  · rintro s _ ⟨w, rfl, hw⟩
    exact ⟨_, rfl, ⟨w, rfl, hw⟩, rfl⟩
  · intro E ev hE hn
    cases E with
    | Fail s => exact absurd rfl (hn s)
    | Subscript => exact ⟨_, _, hE, by decide⟩
  · rintro _ _ ⟨⟩; rfl
  · rintro st' s _ ⟨w, rfl, hw⟩ ha
    exact h2 st' s w hw ha

end Aux.MCUPartD
