import CakeML.Aux.M4PartA.Effects

open Classical HOL flatLang flatSem
open semanticPrimitives (result Rval Rerr Rabort Rtimeout_error)
namespace Aux.M4PartA
variable {κ φ : Type}

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem io_mono (s0 : state κ φ) :
    (∀ env (s : state κ φ) es, isPREFIX s0.ffi.io_events s.ffi.io_events →
      isPREFIX s0.ffi.io_events (evaluate env s es).1.ffi.io_events) ∧
    (∀ (s : state κ φ) d, isPREFIX s0.ffi.io_events s.ffi.io_events →
      isPREFIX s0.ffi.io_events (evaluate_dec s d).1.ffi.io_events) ∧
    (∀ (s : state κ φ) ds, isPREFIX s0.ffi.io_events s.ffi.io_events →
      isPREFIX s0.ffi.io_events (evaluate_decs s ds).1.ffi.io_events) := by
  apply flatSem.evaluate_ind
  have app (s : state κ φ) (o : op) (vs : List v) (t : state κ φ) (r : result v v)
      (h : do_app s o vs = some (t,r)) (hs : isPREFIX s0.ffi.io_events s.ffi.io_events) :
      isPREFIX s0.ffi.io_events t.ffi.io_events :=
    evaluateProps.Aux.isPREFIX_trans hs ((effects s o vs 0).2 _ _ h).2.2
  rcases (flatSem.evaluate_def (κ := κ) (φ := φ)) with
    ⟨eq1, eq2, eq3, eq4, eq5, eq6, eq7, eq8, eq9, eq10, eq11, eq12, eq13, eq14, eq15, eq16, eq17, eq18⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rw [eq1]; grind [dec_clock]
  · intros; rw [eq2]; grind [dec_clock]
  · intros; rw [eq3]; grind [dec_clock]
  · intros; rw [eq4]; grind [dec_clock]
  · intros; rw [eq5]; grind [dec_clock]
  · intros; rw [eq6]; grind [dec_clock]
  · intros; rw [eq7]; grind [dec_clock]
  · intros; rw [eq8]; grind [dec_clock]
  · intros; rw [eq9]; grind [dec_clock]
  · intros; rw [eq10]; grind [dec_clock]
  · intros; rw [eq11]; grind [dec_clock]
  · intros; rw [eq12]; grind [dec_clock]
  · intros; rw [eq13]; grind [dec_clock]
  · intros; rw [eq14]; grind [dec_clock]
  · intros; rw [eq15]; grind [dec_clock]
  · intros; rw [eq16]; grind [dec_clock]
  · intros; rw [eq17]; grind [dec_clock]
  · intros; rw [eq18]; grind [dec_clock]

end Aux.M4PartA
