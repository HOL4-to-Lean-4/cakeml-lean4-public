import CakeML.Semantics.AltSemantics.BigStep
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Proofs.EvaluateProps

namespace bigStepProps

open HOL semanticPrimitives bigStep evaluateProps

/- HOL4: (∀ck env ^st e r.
     evaluate ck env st e r ⇒
     st.next_type_stamp = (FST r).next_type_stamp ∧
     st.next_exn_stamp = (FST r).next_exn_stamp ∧
     st.eval_state = (FST r).eval_state ∧
     st.eval_oracle = (FST r).eval_oracle) ∧
  (∀ck env ^st es r.
     evaluate_list ck env st es r ⇒
     st.next_type_stamp = (FST r).next_type_stamp ∧
     st.next_exn_stamp = (FST r).next_exn_stamp ∧
     st.eval_state = (FST r).eval_state ∧
     st.eval_oracle = (FST r).eval_oracle) ∧
  (∀ck env ^st v pes err_v r.
     evaluate_match ck env st v pes err_v r ⇒
     st.next_type_stamp = (FST r).next_type_stamp ∧
     st.next_exn_stamp = (FST r).next_exn_stamp ∧
     st.eval_state = (FST r).eval_state ∧
     st.eval_oracle = (FST r).eval_oracle) -/
theorem evaluate_no_new_types_exns {φ : Type} :
    (∀ ck env (st : state φ) e r,
         evaluate ck env st e r →
         st.next_type_stamp = (Prod.fst r).next_type_stamp ∧
         st.next_exn_stamp = (Prod.fst r).next_exn_stamp ∧
         st.eval_state = (Prod.fst r).eval_state ∧
         st.eval_oracle = (Prod.fst r).eval_oracle) ∧
      (∀ ck env (st : state φ) es r,
         evaluate_list ck env st es r →
         st.next_type_stamp = (Prod.fst r).next_type_stamp ∧
         st.next_exn_stamp = (Prod.fst r).next_exn_stamp ∧
         st.eval_state = (Prod.fst r).eval_state ∧
         st.eval_oracle = (Prod.fst r).eval_oracle) ∧
      (∀ ck env (st : state φ) v pes err_v r,
         evaluate_match ck env st v pes err_v r →
         st.next_type_stamp = (Prod.fst r).next_type_stamp ∧
         st.next_exn_stamp = (Prod.fst r).next_exn_stamp ∧
         st.eval_state = (Prod.fst r).eval_state ∧
         st.eval_oracle = (Prod.fst r).eval_oracle) := by 
  let inv (s s' : state φ) : Prop := s.next_type_stamp = s'.next_type_stamp ∧ s.next_exn_stamp = s'.next_exn_stamp ∧ s.eval_state = s'.eval_state ∧ s.eval_oracle = s'.eval_oracle
  refine ⟨?_,?_,?_⟩
  · intro ck env st arg r h
    apply evaluate.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1)
      (motive_3 := fun _ s _ _ _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact ⟨rfl,rfl,rfl,rfl⟩ | (try split at * <;> simp_all only [↓reduceIte]) <;> grind only)
  · intro ck env st arg r h
    apply evaluate_list.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1)
      (motive_3 := fun _ s _ _ _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact ⟨rfl,rfl,rfl,rfl⟩ | (try split at * <;> simp_all only [↓reduceIte]) <;> grind only)
  · intro ck env st v ps err r h
    apply evaluate_match.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1)
      (motive_3 := fun _ s _ _ _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact ⟨rfl,rfl,rfl,rfl⟩ | (try split at * <;> simp_all only [↓reduceIte]) <;> grind only)

/- HOL4: (∀ck env ^st e r.
     evaluate ck env st e r ⇒
     ∀x y z.
      evaluate ck env
        (st with <| next_type_stamp := x; next_exn_stamp := y; eval_state := z |>) e
        ((FST r) with <| next_type_stamp := x; next_exn_stamp := y; eval_state := z|>,
          SND r)) ∧
  (∀ck env ^st es r.
     evaluate_list ck env st es r ⇒
     ∀x y z. evaluate_list ck env
        (st with <| next_type_stamp := x; next_exn_stamp := y; eval_state := z |>) es
        ((FST r) with <| next_type_stamp := x; next_exn_stamp := y; eval_state := z|>,
          SND r)) ∧
  (∀ck env ^st v pes err_v r.
     evaluate_match ck env st v pes err_v r ⇒
     ∀x y z. evaluate_match ck env
        (st with <| next_type_stamp := x; next_exn_stamp := y; eval_state := z |>)
        v pes err_v
        ((FST r) with <| next_type_stamp := x; next_exn_stamp := y; eval_state := z|>,
          SND r)) -/
theorem evaluate_ignores_types_exns_eval {φ : Type} :
    (∀ ck env (st : state φ) e r,
         evaluate ck env st e r →
         ∀ x y z,
          evaluate ck env
            { st with next_type_stamp := x, next_exn_stamp := y, eval_state := z } e
            ({ (Prod.fst r) with next_type_stamp := x, next_exn_stamp := y, eval_state := z },
              Prod.snd r)) ∧
      (∀ ck env (st : state φ) es r,
         evaluate_list ck env st es r →
         ∀ x y z, evaluate_list ck env
            { st with next_type_stamp := x, next_exn_stamp := y, eval_state := z } es
            ({ (Prod.fst r) with next_type_stamp := x, next_exn_stamp := y, eval_state := z },
              Prod.snd r)) ∧
      (∀ ck env (st : state φ) v pes err_v r,
         evaluate_match ck env st v pes err_v r →
         ∀ x y z, evaluate_match ck env
            { st with next_type_stamp := x, next_exn_stamp := y, eval_state := z }
            v pes err_v
            ({ (Prod.fst r) with next_type_stamp := x, next_exn_stamp := y, eval_state := z },
              Prod.snd r)) := by 
  classical
  let upd (s : state φ) x y z := {s with next_type_stamp := x, next_exn_stamp := y, eval_state := z}
  let E := fun ck env (s : state φ) e (r : state φ × result v v) =>
    ∀ x y z, evaluate ck env (upd s x y z) e (upd r.1 x y z, r.2)
  let L := fun ck env (s : state φ) es (r : state φ × result (List v) v) =>
    ∀ x y z, evaluate_list ck env (upd s x y z) es (upd r.1 x y z, r.2)
  let M := fun ck env (s : state φ) v ps err (r : state φ × result semanticPrimitives.v semanticPrimitives.v) =>
    ∀ x y z, evaluate_match ck env (upd s x y z) v ps err (upd r.1 x y z, r.2)
  refine ⟨?_,?_,?_⟩
  all_goals
    intros ck env s
    first
    | intro v ps err r h; apply evaluate_match.rec (motive_1 := fun a b c d _ => E ck a b c d)
        (motive_2 := fun a b c d _ => L ck a b c d) (motive_3 := fun a b c d e f _ => M ck a b c d e f) (t := h)
    | intro es r h; apply evaluate_list.rec (motive_1 := fun a b c d _ => E ck a b c d)
        (motive_2 := fun a b c d _ => L ck a b c d) (motive_3 := fun a b c d e f _ => M ck a b c d e f) (t := h)
    | intro e r h; apply evaluate.rec (motive_1 := fun a b c d _ => E ck a b c d)
        (motive_2 := fun a b c d _ => L ck a b c d) (motive_3 := fun a b c d e f _ => M ck a b c d e f) (t := h)
  all_goals
    dsimp only [M,L,E] at *
    intros
    first
    | case lit => solve_by_elim [evaluate.lit]
    | case raiseVal => solve_by_elim [evaluate.raiseVal]
    | case raiseErr => solve_by_elim [evaluate.raiseErr]
    | case handleVal => solve_by_elim [evaluate.handleVal]
    | case handleRaise => solve_by_elim [evaluate.handleRaise]
    | case handleAbort => solve_by_elim [evaluate.handleAbort]
    | case handleBadMatch => solve_by_elim [evaluate.handleBadMatch]
    | case conVal => solve_by_elim [evaluate.conVal]
    | case conBad => solve_by_elim [evaluate.conBad]
    | case conErr => solve_by_elim [evaluate.conErr]
    | case varFound => solve_by_elim [evaluate.varFound]
    | case varMissing => solve_by_elim [evaluate.varMissing]
    | case fn => solve_by_elim [evaluate.fn]
    | case appCall =>
      rename_i he hop hc heq hb il ih x y z
      exact evaluate.appCall (il x y z) hop hc heq (by by_cases c : ck <;> simpa [c] using ih x y z)
    | case appTimeout => apply evaluate.appTimeout <;> first | assumption | solve_by_elim
    | case appBadCall => solve_by_elim [evaluate.appBadCall]
    | case appPrimitive =>
      rename_i he hd h1 h2 h3 h4 il x y z
      exact evaluate.appPrimitive (il x y z) hd h1 h2 h3 h4
    | case forceBadRef => solve_by_elim [evaluate.forceBadRef]
    | case forceNotThunk => solve_by_elim [evaluate.forceNotThunk]
    | case forceBadFunction => solve_by_elim [evaluate.forceBadFunction]
    | case forceEvaluated => solve_by_elim [evaluate.forceEvaluated]
    | case forceTimeout => apply evaluate.forceTimeout <;> first | assumption | solve_by_elim
    | case forceErr =>
      rename_i he ho ht ha hc hb il ih x y z
      exact evaluate.forceErr (il x y z) ho ht ha hc (by by_cases c : ck <;> simpa [c] using ih x y z)
    | case forceBadUpdate =>
      rename_i he ho ht ha hc hb hu il ih x y z
      exact evaluate.forceBadUpdate (il x y z) ho ht ha hc (by by_cases c : ck <;> simpa [c] using ih x y z) hu
    | case forceValue =>
      rename_i s3 vs2 refs he ho ht ha hc hb hu il ih x y z
      exact evaluate.forceValue (s3 := upd s3 x y z) (il x y z) ho ht ha hc (by by_cases c : ck <;> simpa [c] using ih x y z) hu
    | case appFailure => apply evaluate.appFailure <;> first | assumption | solve_by_elim
    | case ptrEq =>
      rename_i he ho hvs hd il x y z
      exact evaluate.ptrEq (il x y z) ho hvs hd
    | case ptrEqBad => solve_by_elim [evaluate.ptrEqBad]
    | case ptrEqArity => solve_by_elim [evaluate.ptrEqArity]
    | case appArgErr => solve_by_elim [evaluate.appArgErr]
    | case logExp => solve_by_elim [evaluate.logExp]
    | case logVal => solve_by_elim [evaluate.logVal]
    | case logBad => solve_by_elim [evaluate.logBad]
    | case logErr => solve_by_elim [evaluate.logErr]
    | case ifVal => solve_by_elim [evaluate.ifVal]
    | case ifBad => solve_by_elim [evaluate.ifBad]
    | case ifErr => solve_by_elim [evaluate.ifErr]
    | case matVal => solve_by_elim [evaluate.matVal]
    | case matErr => solve_by_elim [evaluate.matErr]
    | case matBad => solve_by_elim [evaluate.matBad]
    | case letVal => solve_by_elim [evaluate.letVal]
    | case letErr => solve_by_elim [evaluate.letErr]
    | case letrec => solve_by_elim [evaluate.letrec]
    | case letrecBad => solve_by_elim [evaluate.letrecBad]
    | case tannot => solve_by_elim [evaluate.tannot]
    | case lannot => solve_by_elim [evaluate.lannot]
    | case opened => solve_by_elim [evaluate.opened]
    | case openBad => solve_by_elim [evaluate.openBad]
    | case assertVal => solve_by_elim [evaluate.assertVal]
    | case assertBad => solve_by_elim [evaluate.assertBad]
    | case assertErr => solve_by_elim [evaluate.assertErr]
    | case nil => solve_by_elim [evaluate_list.nil]
    | case cons => solve_by_elim [evaluate_list.cons]
    | case headError => solve_by_elim [evaluate_list.headError]
    | case tailError => solve_by_elim [evaluate_list.tailError]
    | case nil => solve_by_elim [evaluate_match.nil]
    | case matched => solve_by_elim [evaluate_match.matched]
    | case noMatch => solve_by_elim [evaluate_match.noMatch]
    | case matchError => solve_by_elim [evaluate_match.matchError]
    | case duplicate => solve_by_elim [evaluate_match.duplicate]
    | fail "unmatched evaluation rule"

/- HOL4: (∀ck env ^st d r.
     evaluate_dec ck env st d r ⇒ (st.eval_state = NONE ⇔ (FST r).eval_state = NONE)) ∧
  (∀ck env ^st ds r.
     evaluate_decs ck env st ds r ⇒ (st.eval_state = NONE ⇔ (FST r).eval_state = NONE)) -/
theorem evaluate_dec_eval_state {φ : Type} :
    (∀ ck env (st : state φ) d r,
         evaluate_dec ck env st d r → (st.eval_state = none ↔ (Prod.fst r).eval_state = none)) ∧
      (∀ ck env (st : state φ) ds r,
         evaluate_decs ck env st ds r → (st.eval_state = none ↔ (Prod.fst r).eval_state = none)) := by 
  let inv (s s' : state φ) : Prop := s.eval_state = none ↔ s'.eval_state = none
  constructor
  · intro ck env st arg r h
    apply evaluate_dec.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | rfl | solve_by_elim [Iff.trans] | (have he := (evaluate_no_new_types_exns.1 _ _ _ _ _ (by assumption)).2.2.1; simp_all only) | (rename_i hh; unfold declare_env at hh; split at hh <;> (try contradiction); split at hh <;> grind only))
  · intro ck env st arg r h
    apply evaluate_decs.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | rfl | solve_by_elim [Iff.trans] | (have he := (evaluate_no_new_types_exns.1 _ _ _ _ _ (by assumption)).2.2.1; simp_all only) | (rename_i hh; unfold declare_env at hh; split at hh <;> (try contradiction); split at hh <;> grind only))

/- HOL4: (∀ck env ^st e r.
    evaluate ck env st e r ⇒
    io_events_mono (st.ffi) (FST r).ffi) ∧
  (∀ck env ^st es r.
    evaluate_list ck env st es r ⇒
    io_events_mono (st.ffi) (FST r).ffi) ∧
  (∀ck env ^st v pes err_v r.
    evaluate_match ck env st v pes err_v r ⇒
    io_events_mono (st.ffi) (FST r).ffi) -/
theorem big_evaluate_io_events_mono {φ : Type} :
    (∀ ck env (st : state φ) e r,
        evaluate ck env st e r →
        io_events_mono (st.ffi) (Prod.fst r).ffi) ∧
      (∀ ck env (st : state φ) es r,
        evaluate_list ck env st es r →
        io_events_mono (st.ffi) (Prod.fst r).ffi) ∧
      (∀ ck env (st : state φ) v pes err_v r,
        evaluate_match ck env st v pes err_v r →
        io_events_mono (st.ffi) (Prod.fst r).ffi) := by 
  let inv (s s' : state φ) : Prop := io_events_mono s.ffi s'.ffi
  refine ⟨?_,?_,?_⟩
  · intro ck env st arg r h
    apply evaluate.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1)
      (motive_3 := fun _ s _ _ _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact io_events_mono_refl _ | (try split at * <;> simp_all only [↓reduceIte]) <;> solve_by_elim [io_events_mono_trans, And.intro, do_app_io_events_mono])
  · intro ck env st arg r h
    apply evaluate_list.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1)
      (motive_3 := fun _ s _ _ _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact io_events_mono_refl _ | (try split at * <;> simp_all only [↓reduceIte]) <;> solve_by_elim [io_events_mono_trans, And.intro, do_app_io_events_mono])
  · intro ck env st v ps err r h
    apply evaluate_match.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1)
      (motive_3 := fun _ s _ _ _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact io_events_mono_refl _ | (try split at * <;> simp_all only [↓reduceIte]) <;> solve_by_elim [io_events_mono_trans, And.intro, do_app_io_events_mono])

/- HOL4: (∀ck env ^st d r.
    evaluate_dec ck env st d r ⇒
    io_events_mono (st.ffi) (FST r).ffi) ∧
  (∀ck env ^st ds r.
    evaluate_decs ck env st ds r ⇒
    io_events_mono (st.ffi) (FST r).ffi) -/
theorem evaluate_dec_io_events_mono {φ : Type} :
    (∀ ck env (st : state φ) d r,
        evaluate_dec ck env st d r →
        io_events_mono (st.ffi) (Prod.fst r).ffi) ∧
      (∀ ck env (st : state φ) ds r,
        evaluate_decs ck env st ds r →
        io_events_mono (st.ffi) (Prod.fst r).ffi) := by 
  let inv (s s' : state φ) : Prop := io_events_mono s.ffi s'.ffi
  constructor
  · intro ck env st arg r h
    apply evaluate_dec.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact io_events_mono_refl _ | (let he := big_evaluate_io_events_mono.1 _ _ _ _ _ (by assumption); exact he) | solve_by_elim [io_events_mono_trans, And.intro])
  · intro ck env st arg r h
    apply evaluate_decs.rec
      (motive_1 := fun _ s _ r _ => inv s r.1)
      (motive_2 := fun _ s _ r _ => inv s r.1) (t := h) <;>
      intros <;> dsimp only [inv] at * <;>
      (first | assumption | exact io_events_mono_refl _ | (let he := big_evaluate_io_events_mono.1 _ _ _ _ _ (by assumption); exact he) | solve_by_elim [io_events_mono_trans, And.intro])

end bigStepProps
