import CakeML.Semantics.Evaluate

namespace Aux.M16PartK
open HOL semanticPrimitives
open «namespace» (Short nsLookup nsBind nsAppend alist_to_ns)
open mlstring (mlstring)
open ast (exp pat Mat Ident Pvar)
open evaluate (evaluate evaluate_match fix_clock)

theorem lookupBind (k : mlstring) (w : v) (env : env_val) :
    nsLookup (nsBind k w env) (Short k) = some w := by
  cases env
  simp [nsBind, nsLookup, ALOOKUP]

theorem fixSelf {α γ : Type} (s : state α) (r : γ) :
    fix_clock s (s, r) = (s, r) := by
  simp [fix_clock]

theorem matchIdent {α : Type} (s : state α) (env : sem_env v) (k : mlstring)
    (p : pat) (e : exp) (s' : state α) (res : result (List v) v) (w : v)
    (he : evaluate s env [Mat (Ident (Short k)) [(p, e)]] = (s', res))
    (hw : nsLookup env.v (Short k) = some w) :
    (∃ n, s' = { s with clock := n } ∧
      (res = Rerr (Rabort Rtype_error) ∨ res = Rerr (Rraise bind_exn_v) ∨
       res = Rerr (Rabort Rtimeout_error))) ∨
    ∃ bs, pmatch env.c s.refs p w [] = Match bs ∧
      evaluate s { env with v := nsAppend (alist_to_ns bs) env.v } [e] = (s', res) := by
  have hvar : evaluate s env [Ident (Short k)] = (s, Rval [w]) := by
    rw [evaluate, hw]
  rw [evaluate, hvar, fixSelf] at he
  simp only [HD] at he
  split at he
  · rw [evaluate_match] at he
    split at he
    · cases hm : pmatch env.c s.refs p w [] with
      | No_match =>
        rw [hm] at he
        simp only [evaluate_match, Prod.mk.injEq] at he
        exact .inl ⟨s.clock, he.1.symm, .inr (.inl he.2.symm)⟩
      | Match_type_error =>
        rw [hm] at he
        simp only [Prod.mk.injEq] at he
        exact .inl ⟨s.clock, he.1.symm, .inl he.2.symm⟩
      | Match bs =>
        rw [hm] at he
        exact .inr ⟨bs, rfl, he⟩
    · exact .inl ⟨s.clock, (congrArg Prod.fst he).symm, .inl (congrArg Prod.snd he).symm⟩
  · exact .inl ⟨s.clock, (congrArg Prod.fst he).symm, .inl (congrArg Prod.snd he).symm⟩

theorem matchVars {c : env_ctor} {refs : List (store_v v)} {a b : mlstring}
    {vs : List v} {bs : List (mlstring × v)}
    (hm : pmatch_list c refs [Pvar a, Pvar b] vs [] = Match bs) :
    ∃ x y, vs = [x, y] ∧ bs = [(b, y), (a, x)] := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [pmatch_list, pmatch] at hm
  exact ⟨x, y, rfl, hm.symm⟩

theorem appendVars (env : env_val) (a b : mlstring) (x y : v) :
    nsAppend (alist_to_ns [(b, y), (a, x)]) env = nsBind b y (nsBind a x env) := by
  cases env
  rfl

end Aux.M16PartK
