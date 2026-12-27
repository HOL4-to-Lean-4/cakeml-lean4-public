import CakeML.Compiler.Backend.Semantics.DataSem

namespace Aux.M17PartP
open HOL dataSem dataLang
open semanticPrimitives (Rerr Rabort Rtype_error)
open Classical

variable {α β : Type} (s : state α β) (l : spt v)

theorem call_same (args : List v) (ss : Option Nat) (env : spt v) (b : Prop) :
    call_env args ss (push_env env b (dec_clock {s with locals := l})) =
      call_env args ss (push_env env b (dec_clock s)) := by
  unfold push_env
  split <;> rfl

theorem tail_same (args : List v) (ss : Option Nat) :
    call_env args ss (dec_clock {s with locals := l}) =
      call_env args ss (dec_clock s) := by rfl

theorem jump_same (u : state α β) (h : jump_exc s = some u) :
    jump_exc {s with locals := l} = some u := by
  unfold jump_exc at h ⊢
  dsimp only
  split at h <;> try contradiction
  rw [if_pos (by assumption)]
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

variable (cut : ∀ names env, cut_env names s.locals = some env → cut_env names l = some env)

include cut in
theorem call_eq (ret : Option (List Nat × num_set)) (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × prog))
    (get : ∀ xs, get_vars args s.locals = some xs → get_vars args l = some xs)
    (h : (evaluate (Call ret dest args handler,s)).1 ≠ some (Rerr (Rabort Rtype_error))) :
    evaluate (Call ret dest args handler,{s with locals := l}) =
      evaluate (Call ret dest args handler,s) := by
  rw [evaluate] at h
  rw [evaluate, evaluate]
  dsimp only
  cases hx : get_vars args s.locals with
  | none => simp [hx] at h
  | some xs =>
    simp only [get xs hx] 
    simp only [hx] at h
    cases hf : find_code dest xs s.code s.stack_frame_sizes with
    | none => simp [hf] at h
    | some triple =>
      obtain ⟨ys,p,ss⟩ := triple
      simp only [hf] at h
      rcases ret with _ | ⟨ns,names⟩
      · by_cases hh : handler = none
        · simp only [if_pos hh, tail_same, flush_state, ↓reduceIte]
        · simp [hh] at h
      · by_cases hd : ¬ ALL_DISTINCT ns
        · simp [hd] at h
        · simp only [if_neg hd] at h ⊢
          cases he : cut_env names s.locals with
          | none => simp [he] at h
          | some env => simp only [cut _ _ he, call_same]; split <;> first
                | rfl
                | (split <;> rename_i hx' <;> simp only [call_same] at hx' <;> rw [hx'])

include cut in
theorem force_eq (ret : Option (Nat × num_set)) (loc src : Nat)
    (get : ∀ x, get_var src s.locals = some x → get_var src l = some x)
    (h : (evaluate (Force ret loc src,s)).1 ≠ some (Rerr (Rabort Rtype_error))) :
    evaluate (Force ret loc src,{s with locals := l}) =
      evaluate (Force ret loc src,s) := by
  rw [evaluate] at h
  rw [evaluate, evaluate]
  dsimp only
  cases hx : get_var src s.locals with
  | none => simp [hx] at h
  | some x =>
    simp only [get x hx]
    simp only [hx] at h
    cases hd : dest_thunk x s.refs with
    | IsThunk mode y =>
      rw [hd] at h
      cases mode with
      | Evaluated =>
        rcases ret with _ | ⟨dest,names⟩
        · simp [flush_state]
        · dsimp only
          cases he : cut_env names s.locals with
          | some env => rw [cut _ _ he]
          | none => simp [he] at h
      | NotEvaluated =>
        dsimp only
        cases hf : find_code (some loc) [x,y] s.code s.stack_frame_sizes with
        | none => simp [hf] at h
        | some triple =>
          obtain ⟨ys,p,ss⟩ := triple
          simp only [hf] at h
          rcases ret with _ | ⟨dest,names⟩
          · simp only [tail_same]
          · dsimp only
            cases he : cut_env names s.locals with
            | some env => simp only [cut _ _ he, call_same]; split <;> first
                | rfl
                | (split <;> rename_i hx' <;> simp only [call_same] at hx' <;> rw [hx'])
            | none => simp [he] at h
    | _ => simp [hd] at h

end Aux.M17PartP
