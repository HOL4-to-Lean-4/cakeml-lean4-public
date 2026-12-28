import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Gc.CopyingGcDefs
import CakeML.Compiler.Backend.Gc.GenGcPartialDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace gc_combined
open HOL
open copying_gc (full_gc)
open data_to_word (Generational None Simple gc_kind)
open gc_shared (gc_state heap_address heap_element heap_expand)
open gen_gc (gen_gc gen_gc_conf)
open gen_gc_partial (gen_gc_partial_conf partial_gc)

inductive gen_state where
  | GenState (_ : Nat) (_ : List Nat)
  deriving Inhabited

/- HOL4: ∀conf v0 gen_starts rs.
    make_partial_conf conf (GenState v0 gen_starts) rs =
    <|limit := conf.limit; isRef := conf.isRef; gen_start := HD gen_starts; refs_start := rs|> -/
def make_partial_conf {α : Type} : gen_gc_conf α → gen_state → Nat → gen_gc_partial_conf α
  | conf, gen_state.GenState v0 gen_starts, rs =>
    { limit := gen_gc_conf.limit conf, isRef := gen_gc_conf.isRef conf, gen_start := HD gen_starts, refs_start := rs :
      gen_gc_partial_conf α }

/- HOL4: gc_combined conf None (roots,heap,gs,v0,v1) = (roots,heap,0,0,gs,T) ∧
  gc_combined conf Simple (roots,heap,gs,v2,v3) =
  (let
     (roots,heap,a,c) = full_gc (roots,heap,conf.limit)
   in
     (roots,heap ++ heap_expand (conf.limit − a),a,conf.limit − a,gs,c)) ∧
  gc_combined conf (Generational limits) (roots,heap,gs,rs,do_partial) =
  if do_partial then
    (let
       partial_conf = make_partial_conf conf gs rs;
       (roots,state) = partial_gc partial_conf (roots,heap)
     in
       (roots,state.old ++ state.h1 ++ heap_expand state.n ++ state.r1,state.a,state.n,
        GenState 0 (MAP (K state.a) limits),state.ok))
  else
    (let
       (roots,state) = gen_gc conf (roots,heap)
     in
       (roots,state.h1 ++ heap_expand state.n ++ state.r1,state.a,state.n,GenState 0 (MAP (K state.a) limits),state.ok)) -/
def gc_combined {α β : Type} [Nonempty α] : gen_gc_conf β → gc_kind → List (heap_address α) × List (heap_element α β) × gen_state × Nat × Prop → List (heap_address α) × List (heap_element α β) × Nat × Nat × gen_state × Prop
  | conf, None, (roots, heap, gs, v0, v1) => (roots, heap, 0, 0, gs, True)
  | conf, Simple, (roots, heap, gs, v2, v3) =>
    let (roots, (heap, (a, c))) := full_gc (roots, heap, gen_gc_conf.limit conf);
    (roots, APPEND heap (heap_expand (gen_gc_conf.limit conf - a)), a, gen_gc_conf.limit conf - a, gs, c)
  | conf, Generational limits, (roots, heap, gs, rs, do_partial) =>
    if do_partial then
      let partial_conf := make_partial_conf conf gs rs;
      let (roots, state) := partial_gc partial_conf (roots, heap);
      (roots,
        APPEND (APPEND (APPEND (gc_state.old state) (gc_state.h1 state)) (heap_expand (gc_state.n state)))
          (gc_state.r1 state),
        gc_state.a state, gc_state.n state, gen_state.GenState 0 (MAP (K (gc_state.a state)) limits), gc_state.ok state)
    else
      let (roots, state) := gen_gc conf (roots, heap);
      (roots, APPEND (APPEND (gc_state.h1 state) (heap_expand (gc_state.n state))) (gc_state.r1 state), gc_state.a state,
        gc_state.n state, gen_state.GenState 0 (MAP (K (gc_state.a state)) limits), gc_state.ok state)

end gc_combined
