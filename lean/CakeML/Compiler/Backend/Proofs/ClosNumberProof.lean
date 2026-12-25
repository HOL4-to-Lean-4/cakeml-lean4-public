import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.ClosNumber
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Aux.M10PartB.ListRelations
import CakeML.Aux.M10PartB.EvalSteps

open Classical
noncomputable section
namespace clos_numberProof
open HOL closLang closSem closProps backend_common backendProps clos_number
set_option maxHeartbeats 4000000

mutual
/- HOL4: Inductive v_rel:
  (v_rel max_app (Number j) (Number j))
  /\
  (v_rel max_app (Word64 w) (Word64 w))
  /\
  (EVERY2 (v_rel max_app) (xs:closSem$v list) (ys:closSem$v list) ==>
   v_rel max_app (Block t xs) (Block t ys))
  /\
  (v_rel max_app (ByteVector ws) (ByteVector ws))
  /\
  (v_rel max_app (RefPtr b r1) (RefPtr b r1))
  /\
  (LIST_REL (v_rel max_app) env env' ∧
   LIST_REL (v_rel max_app) argenv argenv' ∧
   ¬contains_App_SOME max_app [c] ∧
   c' = SND (renumber_code_locs n c) ==>
   v_rel max_app (Closure p argenv env num_args c) (Closure p' argenv' env' num_args c'))
  /\
  (LIST_REL (v_rel max_app) env env' ∧
   LIST_REL (v_rel max_app) argenv argenv' ∧
   ¬contains_App_SOME max_app (MAP SND es) ∧
   es' = ZIP (MAP FST es, SND (renumber_code_locs_list n (MAP SND es)))
   ⇒
   v_rel max_app (Recclosure p argenv env es k) (Recclosure p' argenv' env' es' k)) -/
inductive v_rel (m : Nat) : v → v → Prop where
  | num (i) : v_rel m (.Number i) (.Number i)
  | word (w) : v_rel m (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs m xs ys → v_rel m (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel m (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel m (.RefPtr b n) (.RefPtr b n)
  | closure {es fs xs ys c} (p q n a) :
      Aux.vs m es fs → Aux.vs m xs ys → ¬contains_App_SOME m [c] →
      v_rel m (.Closure p xs es a c) (.Closure q ys fs a (renumber_code_locs n c).2)
  | recclosure {es fs xs ys} (u : List (Nat × exp)) (p q n i) :
      Aux.vs m es fs → Aux.vs m xs ys → ¬contains_App_SOME m (u.map Prod.snd) →
      v_rel m (.Recclosure p xs es u i) (.Recclosure q ys fs
        (ZIP (u.map Prod.fst,(renumber_code_locs_list n (u.map Prod.snd)).2)) i)
/- HOL4: LIST_REL (v_rel m) -/
inductive Aux.vs (m : Nat) : List v → List v → Prop where
  | nil : Aux.vs m [] []
  | cons {x y xs ys} : v_rel m x y → Aux.vs m xs ys → Aux.vs m (x::xs) (y::ys)
end
/- HOL4: Definition state_rel_def:
  state_rel (s:(num#'c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (s.clock = t.clock) /\ (s.ffi = t.ffi) /\ (t.max_app = s.max_app) /\
    s.compile = state_cc (ignore_table compile_inc) t.compile /\
    t.compile_oracle = state_co (ignore_table compile_inc) s.compile_oracle /\
    fmap_rel (ref_rel (v_rel s.max_app)) s.refs t.refs ∧
    EVERY2 (OPTREL (v_rel s.max_app)) s.globals t.globals /\
    (∀n. SND (SND (s.compile_oracle n )) = [] ∧
         ¬contains_App_SOME s.max_app (FST(SND(s.compile_oracle n)))) /\
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s : state (Nat × κ) φ) (t : state κ φ) :=
  s.clock = t.clock ∧ s.ffi = t.ffi ∧ t.max_app = s.max_app ∧
  s.compile = state_cc (ignore_table compile_inc) t.compile ∧
  t.compile_oracle = state_co (ignore_table compile_inc) s.compile_oracle ∧
  fmap_rel (ref_rel (v_rel s.max_app)) s.refs t.refs ∧
  LIST_REL (OPTREL (v_rel s.max_app)) s.globals t.globals ∧
  (∀ n, (s.compile_oracle n).2.2 = [] ∧ ¬contains_App_SOME s.max_app (s.compile_oracle n).2.1) ∧
  s.code = FEMPTY ∧ t.code = FEMPTY ∧ t.ptr_eq_oracle = s.ptr_eq_oracle

open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

end clos_numberProof

namespace Aux.M10PartB
open HOL closSem clos_numberProof

theorem number_vs_iff (m : Nat) (xs ys : List v) :
    clos_numberProof.Aux.vs m xs ys ↔ LIST_REL (clos_numberProof.v_rel m) xs ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil => cases h; trivial
    | cons x xs ih =>
      cases h with
      | cons h hs => exact ⟨h, ih _ hs⟩
  · intro h
    induction xs generalizing ys with
    | nil => cases ys <;> simp [LIST_REL] at h; exact .nil
    | cons x xs ih =>
      cases ys with
      | nil => simp [LIST_REL] at h
      | cons y ys => exact .cons h.1 (ih ys h.2)

open closLang clos_number closProps

mutual
theorem number_many_inc (xs : List exp) (n : Nat) :
    n ≤ (renumber_code_locs_list n xs).1 := by
  cases xs with
  | nil => exact Nat.le_refl n
  | cons x xs =>
    simp only [renumber_code_locs_list]
    exact Nat.le_trans (number_one_inc x n) (number_many_inc xs _)
termination_by sizeOf xs

theorem number_funs_inc (fs : List (Nat × exp)) (n : Nat) :
    n ≤ (clos_number.Aux.fs n fs).1 := by
  cases fs with
  | nil => exact Nat.le_refl n
  | cons f fs =>
    cases f with
    | mk a x =>
      simp only [clos_number.Aux.fs]
      exact Nat.le_trans (number_one_inc x n) (number_funs_inc fs _)
termination_by sizeOf fs

theorem number_one_inc (e : exp) (n : Nat) :
    n ≤ (renumber_code_locs n e).1 := by
  cases e with
  | Var t v => exact Nat.le_refl n
  | If t x y z =>
    simp only [renumber_code_locs]
    exact Nat.le_trans (number_one_inc x n)
      (Nat.le_trans (number_one_inc y _) (number_one_inc z _))
  | Let t xs x =>
    simp only [renumber_code_locs]
    exact Nat.le_trans (number_many_inc xs n) (number_one_inc x _)
  | Raise t x => simpa only [renumber_code_locs] using number_one_inc x n
  | Tick t x => simpa only [renumber_code_locs] using number_one_inc x n
  | Handle t x y =>
    simp only [renumber_code_locs]
    exact Nat.le_trans (number_one_inc x n) (number_one_inc y _)
  | Op t o xs => simpa only [renumber_code_locs] using number_many_inc xs n
  | Call t k l xs => simpa only [renumber_code_locs] using number_many_inc xs n
  | App t l x xs =>
    simp only [renumber_code_locs]
    exact Nat.le_trans (number_one_inc x n) (number_many_inc xs _)
  | Fn t l w a x =>
    simp only [renumber_code_locs]
    exact Nat.le_trans (number_one_inc x n) (Nat.le_add_right _ _)
  | Letrec t l w fs x =>
    simp only [renumber_code_locs]
    exact Nat.le_trans (number_funs_inc fs n)
      (Nat.le_trans (Nat.le_add_right _ _) (number_one_inc x _))
termination_by sizeOf e
end


theorem number_fs_list (fs : List (Nat × exp)) (n : Nat) :
    clos_number.Aux.fs n fs = renumber_code_locs_list n (fs.map Prod.snd) := by
  induction fs generalizing n with
  | nil => rfl
  | cons f fs ih => cases f; simp only [clos_number.Aux.fs, List.map_cons,
      Prod.snd, renumber_code_locs_list, ih]

theorem number_length (es : List exp) (n : Nat) :
    (renumber_code_locs_list n es).2.length = es.length := by
  induction es generalizing n with
  | nil => rfl
  | cons x xs ih => simp [renumber_code_locs_list, ih]

theorem number_funs_relation (fs : List (Nat × exp)) (n : Nat) :
    LIST_REL (fun p q => p.1 = q.1 ∧ ∃ k, q.2 = (renumber_code_locs k p.2).2)
      fs (ZIP (MAP Prod.fst fs, (renumber_code_locs_list n (MAP Prod.snd fs)).2)) := by
  induction fs generalizing n with
  | nil => simp [MAP, ZIP, renumber_code_locs_list, LIST_REL]
  | cons f fs ih =>
    cases f with
    | mk a x =>
      simp only [MAP, List.map_cons, renumber_code_locs_list, ZIP]
      exact ⟨⟨rfl, n, rfl⟩, ih _⟩

theorem zip_second {α β : Type} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : (ZIP (xs,ys)).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [ZIP]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp_all [ZIP]

theorem number_funs_second (fs : List (Nat × exp)) (n : Nat) :
    MAP Prod.snd (ZIP (fs.map Prod.fst,(clos_number.Aux.fs n fs).2)) =
      (renumber_code_locs_list n (fs.map Prod.snd)).2 := by
  rw [number_fs_list]
  apply zip_second
  simp [number_length]

theorem number_map_size (fs : List (Nat × exp)) :
    sizeOf (fs.map Prod.snd) ≤ sizeOf fs := by
  induction fs with
  | nil => simp
  | cons f fs ih => cases f; simp_all; omega


mutual
theorem number_some_one (e : exp) (n : Nat) :
    every_Fn_SOME [(renumber_code_locs n e).2] := by
  cases e with
  | Var t v => simp only [renumber_code_locs, every_Fn_SOME, IS_SOME, true_and]
  | If t x y z => simp only [renumber_code_locs, every_Fn_SOME, number_some_one x, number_some_one y, number_some_one z, IS_SOME, true_and]
  | Let t xs x => simp only [renumber_code_locs, every_Fn_SOME, number_some_list xs, number_some_one x, IS_SOME, true_and]
  | Raise t x => simp only [renumber_code_locs, every_Fn_SOME, number_some_one x, IS_SOME, true_and]
  | Tick t x => simp only [renumber_code_locs, every_Fn_SOME, number_some_one x, IS_SOME, true_and]
  | Handle t x y => simp only [renumber_code_locs, every_Fn_SOME, number_some_one x, number_some_one y, IS_SOME, true_and]
  | Op t o xs => simp only [renumber_code_locs, every_Fn_SOME, number_some_list xs, IS_SOME, true_and]
  | Call t k l xs => simp only [renumber_code_locs, every_Fn_SOME, number_some_list xs, IS_SOME, true_and]
  | App t l x xs => simp only [renumber_code_locs, every_Fn_SOME, number_some_one x, number_some_list xs, IS_SOME, true_and]
  | Fn t l w a x => simp only [renumber_code_locs, every_Fn_SOME, number_some_one x, IS_SOME, true_and]
  | Letrec t l w fs x => simp only [renumber_code_locs, every_Fn_SOME, number_funs_second, number_some_list (fs.map Prod.snd), number_some_one x, IS_SOME, true_and]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_some_list (es : List exp) (n : Nat) :
    every_Fn_SOME (renumber_code_locs_list n es).2 := by
  cases es with
  | nil => simp [renumber_code_locs_list, every_Fn_SOME]
  | cons x xs =>
    rw [every_Fn_SOME_EVERY]
    simp only [renumber_code_locs_list, EVERY, number_some_one x, true_and]
    rw [← every_Fn_SOME_EVERY]
    exact number_some_list xs _
termination_by sizeOf es
end

mutual
theorem number_none_one (e : exp) (n : Nat) :
    every_Fn_vs_NONE [(renumber_code_locs n e).2] ↔ every_Fn_vs_NONE [e] := by
  cases e with
  | Var t v => simp only [renumber_code_locs, every_Fn_vs_NONE]
  | If t x y z => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_one x, number_none_one y, number_none_one z]
  | Let t xs x => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_list xs, number_none_one x]
  | Raise t x => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_one x]
  | Tick t x => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_one x]
  | Handle t x y => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_one x, number_none_one y]
  | Op t o xs => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_list xs]
  | Call t k l xs => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_list xs]
  | App t l x xs => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_one x, number_none_list xs]
  | Fn t l w a x => simp only [renumber_code_locs, every_Fn_vs_NONE, number_none_one x]
  | Letrec t l w fs x => simp only [renumber_code_locs, every_Fn_vs_NONE, number_funs_second, number_none_list (fs.map Prod.snd), number_none_one x]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_none_list (es : List exp) (n : Nat) :
    every_Fn_vs_NONE (renumber_code_locs_list n es).2 ↔ every_Fn_vs_NONE es := by
  cases es with
  | nil => simp [renumber_code_locs_list, every_Fn_vs_NONE]
  | cons x xs =>
    rw [every_Fn_vs_NONE_EVERY]
    simp only [renumber_code_locs_list, EVERY, number_none_one x]
    rw [← every_Fn_vs_NONE_EVERY, number_none_list xs]
    cases xs <;> simp [every_Fn_vs_NONE]
termination_by sizeOf es
end

mutual
theorem number_globals_one (e : exp) (n : Nat) :
    set_globals (renumber_code_locs n e).2 = set_globals e := by
  cases e with
  | Var t v => simp only [renumber_code_locs, set_globals]
  | If t x y z => simp only [renumber_code_locs, set_globals, number_globals_one x, number_globals_one y, number_globals_one z]
  | Let t xs x => simp only [renumber_code_locs, set_globals, number_globals_list xs, number_globals_one x]
  | Raise t x => simp only [renumber_code_locs, set_globals, number_globals_one x]
  | Tick t x => simp only [renumber_code_locs, set_globals, number_globals_one x]
  | Handle t x y => simp only [renumber_code_locs, set_globals, number_globals_one x, number_globals_one y]
  | Op t o xs => simp only [renumber_code_locs, set_globals, number_globals_list xs]
  | Call t k l xs =>
    simp only [renumber_code_locs, set_globals, number_globals_list xs]
    funext i
    simp [op_gbag, BAG_UNION, EMPTY_BAG]
  | App t l x xs => simp only [renumber_code_locs, set_globals, number_globals_one x, number_globals_list xs]
  | Fn t l w a x => simp only [renumber_code_locs, set_globals, number_globals_one x]
  | Letrec t l w fs x => simp only [renumber_code_locs, set_globals, number_funs_second, number_globals_list (fs.map Prod.snd), number_globals_one x]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_globals_list (es : List exp) (n : Nat) :
    elist_globals (renumber_code_locs_list n es).2 = elist_globals es := by
  cases es with
  | nil => rfl
  | cons x xs => simp only [renumber_code_locs_list, elist_globals,
      number_globals_one x, number_globals_list xs]
termination_by sizeOf es
end


theorem forall_second (P : exp → Prop) (fs : List (Nat × exp)) :
    (∀ p ∈ fs, P p.2) ↔ ∀ e ∈ MAP Prod.snd fs, P e := by
  simp [MAP]
  exact forall_comm

theorem number_every_mem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

mutual
theorem number_labels_one (e : exp) (n : Nat) :
    no_Labels (renumber_code_locs n e).2 ↔ no_Labels e := by
  cases e with
  | Var t v => simp only [renumber_code_locs, no_Labels]
  | If t x y z => simp only [renumber_code_locs, no_Labels, number_labels_one x, number_labels_one y, number_labels_one z]
  | Let t xs x => simp only [renumber_code_locs, no_Labels, number_labels_list xs, number_labels_one x]
  | Raise t x => simp only [renumber_code_locs, no_Labels, number_labels_one x]
  | Tick t x => simp only [renumber_code_locs, no_Labels, number_labels_one x]
  | Handle t x y => simp only [renumber_code_locs, no_Labels, number_labels_one x, number_labels_one y]
  | Op t o xs => simp only [renumber_code_locs, no_Labels, number_labels_list xs]
  | Call t k l xs => simp [renumber_code_locs, no_Labels, number_labels_list xs]
  | App t l x xs => simp only [renumber_code_locs, no_Labels, number_labels_one x, number_labels_list xs]
  | Fn t l w a x => simp only [renumber_code_locs, no_Labels, number_labels_one x]
  | Letrec t l w fs x => simp only [renumber_code_locs, no_Labels, forall_second, number_funs_second, number_labels_list (fs.map Prod.snd), number_labels_one x]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_labels_list (es : List exp) (n : Nat) :
    (∀ e ∈ (renumber_code_locs_list n es).2, no_Labels e) ↔ ∀ e ∈ es, no_Labels e := by
  cases es with
  | nil => simp [renumber_code_locs_list]
  | cons x xs => simp only [renumber_code_locs_list, List.forall_mem_cons,
      number_labels_one x, number_labels_list xs]
termination_by sizeOf es
end

mutual
theorem number_maxapp_one (e : exp) (n : Nat) (k : Nat) :
    obeys_max_app k (renumber_code_locs n e).2 ↔ obeys_max_app k e := by
  cases e with
  | Var t v => simp only [renumber_code_locs, obeys_max_app, LENGTH, number_length]
  | If t x y z => simp only [renumber_code_locs, obeys_max_app, number_maxapp_one x, number_maxapp_one y, number_maxapp_one z, LENGTH, number_length]
  | Let t xs x => simp only [renumber_code_locs, obeys_max_app, number_maxapp_list xs, number_maxapp_one x, LENGTH, number_length]
  | Raise t x => simp only [renumber_code_locs, obeys_max_app, number_maxapp_one x, LENGTH, number_length]
  | Tick t x => simp only [renumber_code_locs, obeys_max_app, number_maxapp_one x, LENGTH, number_length]
  | Handle t x y => simp only [renumber_code_locs, obeys_max_app, number_maxapp_one x, number_maxapp_one y, LENGTH, number_length]
  | Op t o xs => simp only [renumber_code_locs, obeys_max_app, number_maxapp_list xs, LENGTH, number_length]
  | Call t k l xs => simp only [renumber_code_locs, obeys_max_app, number_maxapp_list xs, LENGTH, number_length]
  | App t l x xs => simp only [renumber_code_locs, obeys_max_app, number_maxapp_one x, number_maxapp_list xs, LENGTH, number_length]
  | Fn t l w a x => simp only [renumber_code_locs, obeys_max_app, number_maxapp_one x, LENGTH, number_length]
  | Letrec t l w fs x => simp only [renumber_code_locs, obeys_max_app, forall_second, number_funs_second, number_maxapp_list (fs.map Prod.snd), number_maxapp_one x, LENGTH, number_length]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_maxapp_list (es : List exp) (n : Nat) (k : Nat) :
    (∀ e ∈ (renumber_code_locs_list n es).2, obeys_max_app k e) ↔ ∀ e ∈ es, obeys_max_app k e := by
  cases es with
  | nil => simp [renumber_code_locs_list]
  | cons x xs => simp only [renumber_code_locs_list, List.forall_mem_cons,
      number_maxapp_one x, number_maxapp_list xs]
termination_by sizeOf es
end

mutual
theorem number_esgc_one (e : exp) (n : Nat) :
    esgc_free (renumber_code_locs n e).2 ↔ esgc_free e := by
  cases e with
  | Var t v => simp only [renumber_code_locs, esgc_free, number_globals_one, number_globals_list]
  | If t x y z => simp only [renumber_code_locs, esgc_free, number_esgc_one x, number_esgc_one y, number_esgc_one z, number_globals_one, number_globals_list]
  | Let t xs x => simp only [renumber_code_locs, esgc_free, number_esgc_list xs, number_esgc_one x, number_globals_one, number_globals_list]
  | Raise t x => simp only [renumber_code_locs, esgc_free, number_esgc_one x, number_globals_one, number_globals_list]
  | Tick t x => simp only [renumber_code_locs, esgc_free, number_esgc_one x, number_globals_one, number_globals_list]
  | Handle t x y => simp only [renumber_code_locs, esgc_free, number_esgc_one x, number_esgc_one y, number_globals_one, number_globals_list]
  | Op t o xs => simp only [renumber_code_locs, esgc_free, number_esgc_list xs, number_globals_one, number_globals_list]
  | Call t k l xs => simp only [renumber_code_locs, esgc_free, number_esgc_list xs, number_globals_one, number_globals_list]
  | App t l x xs => simp only [renumber_code_locs, esgc_free, number_esgc_one x, number_esgc_list xs, number_globals_one, number_globals_list]
  | Fn t l w a x => simp only [renumber_code_locs, esgc_free, number_globals_one x]
  | Letrec t l w fs x => simp only [renumber_code_locs, esgc_free, forall_second, number_funs_second, number_esgc_one x, number_globals_list (fs.map Prod.snd)]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_esgc_list (es : List exp) (n : Nat) :
    (∀ e ∈ (renumber_code_locs_list n es).2, esgc_free e) ↔ ∀ e ∈ es, esgc_free e := by
  cases es with
  | nil => simp [renumber_code_locs_list]
  | cons x xs => simp only [renumber_code_locs_list, List.forall_mem_cons,
      number_esgc_one x, number_esgc_list xs]
termination_by sizeOf es
end



theorem number_empty_union : UNION (EMPTY : set Nat) EMPTY = EMPTY := by
  funext i
  simp [UNION, EMPTY]

mutual
theorem number_dests_one (e : exp) (n : Nat) :
    any_dests [(renumber_code_locs n e).2] = EMPTY := by
  cases e with
  | Var t v => simp only [renumber_code_locs, any_dests, app_call_dests]
  | If t x y z => simp only [renumber_code_locs, any_dests, app_call_dests,
      number_dests_one x, number_dests_one y, number_dests_one z, number_empty_union]
  | Let t xs x => simp only [renumber_code_locs, any_dests, app_call_dests,
      number_dests_list xs, number_dests_one x, number_empty_union]
  | Raise t x => simpa only [renumber_code_locs, any_dests, app_call_dests] using number_dests_one x n
  | Tick t x => simpa only [renumber_code_locs, any_dests, app_call_dests] using number_dests_one x n
  | Handle t x y => simp only [renumber_code_locs, any_dests, app_call_dests,
      number_dests_one x, number_dests_one y, number_empty_union]
  | Op t o xs => simpa only [renumber_code_locs, any_dests, app_call_dests] using number_dests_list xs n
  | Call t k l xs => simpa only [renumber_code_locs, any_dests, app_call_dests] using number_dests_list xs n
  | App t l x xs => simp [renumber_code_locs, any_dests, app_call_dests,
      number_dests_one x, number_dests_list xs, number_empty_union]
  | Fn t l w a x => simpa only [renumber_code_locs, any_dests, app_call_dests] using number_dests_one x n
  | Letrec t l w fs x => simp only [renumber_code_locs, any_dests, app_call_dests,
      number_funs_second, number_dests_list (fs.map Prod.snd), number_dests_one x, number_empty_union]
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_dests_list (es : List exp) (n : Nat) :
    any_dests (renumber_code_locs_list n es).2 = EMPTY := by
  cases es with
  | nil => simp only [renumber_code_locs_list, any_dests, app_call_dests]
  | cons x xs =>
    simp only [renumber_code_locs_list, any_dest_cons,
      number_dests_one x, number_dests_list xs]
    funext i
    simp [UNION, EMPTY]
termination_by sizeOf es
end

theorem number_even_add (n k : Nat) : EVEN (n+2*k) ↔ EVEN n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : n + 2 * (k+1) = (n+2*k)+1+1 := by omega
    rw [he]
    simpa only [EVEN, not_not] using ih

mutual
theorem number_even_one (e : exp) (n : Nat) (h : EVEN n) :
    EVEN (renumber_code_locs n e).1 := by
  cases e with
  | Var t v => exact h
  | If t x y z =>
    exact number_even_one z _ (number_even_one y _ (number_even_one x n h))
  | Let t xs x => exact number_even_one x _ (number_even_list xs n h)
  | Raise t x => exact number_even_one x n h
  | Tick t x => exact number_even_one x n h
  | Handle t x y => exact number_even_one y _ (number_even_one x n h)
  | Op t o xs => exact number_even_list xs n h
  | Call t a l xs => exact number_even_list xs n h
  | App t l x xs => exact number_even_list xs _ (number_even_one x n h)
  | Fn t l w a x =>
    exact (number_even_add _ 1).mpr (number_even_one x n h)
  | Letrec t l w fs x =>
    apply number_even_one x
    apply (number_even_add _ _).mpr
    rw [number_fs_list]
    exact number_even_list (fs.map Prod.snd) n h
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_even_list (es : List exp) (n : Nat) (h : EVEN n) :
    EVEN (renumber_code_locs_list n es).1 := by
  cases es with
  | nil => exact h
  | cons x xs => exact number_even_list xs _ (number_even_one x n h)
termination_by sizeOf es
end

def number_interval (lo hi : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ x ∧ x < hi

theorem number_interval_append (lo mid hi : Nat) (xs ys : List Nat)
    (hl : lo ≤ mid) (hh : mid ≤ hi)
    (hx : number_interval lo mid xs) (hy : number_interval mid hi ys) :
    number_interval lo hi (xs ++ ys) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨hx.1, hy.1, ?_⟩
    intro x hxm y hym
    have hxb := hx.2 x hxm
    have hyb := hy.2 y hym
    omega
  · intro x hm
    rcases List.mem_append.mp hm with hm | hm
    · have hb := hx.2 x hm
      exact ⟨hb.1, by omega⟩
    · have hb := hy.2 x hm
      exact ⟨by omega, hb.2⟩

theorem number_interval_gen (n k : Nat) :
    number_interval n (n+2*k) (GENLIST (fun i => n+2*i) k) := by
  induction k generalizing n with
  | zero => simp [number_interval, GENLIST]
  | succ k ih =>
    have he : GENLIST (fun i => n+2*i) (k+1) = n :: GENLIST (fun i => (n+2)+2*i) k := by
      simp only [_root_.Aux.GENLIST_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [Function.comp_def]
      omega
    rw [he]
    have ht := ih (n+2)
    constructor
    · rw [List.pairwise_cons]
      refine ⟨?_, ht.1⟩
      intro x hx
      have hb := ht.2 x hx
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have hb := ht.2 x hx
        constructor <;> omega

mutual
theorem number_interval_one (e : exp) (n : Nat) :
    number_interval n (renumber_code_locs n e).1 (code_locs [(renumber_code_locs n e).2]) := by
  cases e with
  | Var t v => simp [renumber_code_locs, code_locs, number_interval]
  | If t x y z =>
    simp only [renumber_code_locs, code_locs]
    apply number_interval_append
    · exact Nat.le_trans (number_one_inc x _) (number_one_inc y _)
    · exact number_one_inc z _
    · exact number_interval_append _ _ _ _ _ (number_one_inc x _) (number_one_inc y _)
        (number_interval_one x _) (number_interval_one y _)
    · exact number_interval_one z _
  | Let t xs x =>
    simp only [renumber_code_locs, code_locs]
    exact number_interval_append _ _ _ _ _ (number_many_inc xs _) (number_one_inc x _)
      (number_interval_list xs _) (number_interval_one x _)
  | Raise t x => simpa only [renumber_code_locs, code_locs] using number_interval_one x n
  | Tick t x => simpa only [renumber_code_locs, code_locs] using number_interval_one x n
  | Handle t x y =>
    simp only [renumber_code_locs, code_locs]
    exact number_interval_append _ _ _ _ _ (number_one_inc x _) (number_one_inc y _)
      (number_interval_one x _) (number_interval_one y _)
  | Op t o xs => simpa only [renumber_code_locs, code_locs] using number_interval_list xs n
  | Call t a l xs => simpa only [renumber_code_locs, code_locs] using number_interval_list xs n
  | App t l x xs =>
    simp only [renumber_code_locs, code_locs]
    exact number_interval_append _ _ _ _ _ (number_one_inc x _) (number_many_inc xs _)
      (number_interval_one x _) (number_interval_list xs _)
  | Fn t l w a x =>
    simp only [renumber_code_locs, code_locs]
    apply number_interval_append _ _ _ _ _ (number_one_inc x _) (by omega) (number_interval_one x _)
    simp [number_interval]
  | Letrec t l w fs x =>
    have hsecond := number_funs_second fs n
    rw [number_fs_list] at hsecond
    simp only [renumber_code_locs, code_locs, number_fs_list, hsecond]
    have hlen : LENGTH (ZIP (fs.map Prod.fst, (renumber_code_locs_list n (fs.map Prod.snd)).2)) =
        (renumber_code_locs_list n (fs.map Prod.snd)).2.length := by
      simp [_root_.Aux.ZIP_eq, number_length]
    rw [hlen]
    apply number_interval_append n
      ((renumber_code_locs_list n (fs.map Prod.snd)).1 +
        2 * (renumber_code_locs_list n (fs.map Prod.snd)).2.length)
    · exact Nat.le_trans (number_many_inc (fs.map Prod.snd) _) (Nat.le_add_right _ _)
    · exact number_one_inc x _
    · exact number_interval_append _ _ _ _ _ (number_many_inc (fs.map Prod.snd) _)
        (Nat.le_add_right _ _) (number_interval_list (fs.map Prod.snd) _) (number_interval_gen _ _)
    · exact number_interval_one x _
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_interval_list (es : List exp) (n : Nat) :
    number_interval n (renumber_code_locs_list n es).1 (code_locs (renumber_code_locs_list n es).2) := by
  cases es with
  | nil => simp [renumber_code_locs_list, code_locs, number_interval]
  | cons x xs =>
    simp only [renumber_code_locs_list]
    rw [code_locs_cons]
    exact number_interval_append _ _ _ _ _ (number_one_inc x _) (number_many_inc xs _)
      (number_interval_one x _) (number_interval_list xs _)
termination_by sizeOf es
end

theorem number_every_append {α : Type} (P : α → Prop) (xs ys : List α) :
    EVERY P (xs ++ ys) ↔ EVERY P xs ∧ EVERY P ys := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih => simp [EVERY, ih, and_assoc]

theorem number_even_gen (n k : Nat) (h : EVEN n) : EVERY EVEN (GENLIST (fun i => n+2*i) k) := by
  rw [_root_.Aux.EVERY_iff, _root_.Aux.GENLIST_eq]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact (number_even_add n i).mpr h

mutual
theorem number_locs_even_one (e : exp) (n : Nat) (h : EVEN n) :
    EVERY EVEN (code_locs [(renumber_code_locs n e).2]) := by
  cases e with
  | Var t v => simp [renumber_code_locs, code_locs, EVERY]
  | If t x y z =>
    simp only [renumber_code_locs, code_locs, number_every_append]
    exact ⟨⟨number_locs_even_one x n h, number_locs_even_one y _ (number_even_one x n h)⟩,
      number_locs_even_one z _ (number_even_one y _ (number_even_one x n h))⟩
  | Let t xs x =>
    simp only [renumber_code_locs, code_locs, number_every_append]
    exact ⟨number_locs_even_list xs n h, number_locs_even_one x _ (number_even_list xs n h)⟩
  | Raise t x => simpa only [renumber_code_locs, code_locs] using number_locs_even_one x n h
  | Tick t x => simpa only [renumber_code_locs, code_locs] using number_locs_even_one x n h
  | Handle t x y =>
    simp only [renumber_code_locs, code_locs, number_every_append]
    exact ⟨number_locs_even_one x n h, number_locs_even_one y _ (number_even_one x n h)⟩
  | Op t o xs => simpa only [renumber_code_locs, code_locs] using number_locs_even_list xs n h
  | Call t a l xs => simpa only [renumber_code_locs, code_locs] using number_locs_even_list xs n h
  | App t l x xs =>
    simp only [renumber_code_locs, code_locs, number_every_append]
    exact ⟨number_locs_even_one x n h, number_locs_even_list xs _ (number_even_one x n h)⟩
  | Fn t l w a x =>
    simp only [renumber_code_locs, code_locs, number_every_append, EVERY, and_true]
    exact ⟨number_locs_even_one x n h, number_even_one x n h⟩
  | Letrec t l w fs x =>
    have hsecond := number_funs_second fs n
    rw [number_fs_list] at hsecond
    have hm := number_even_list (fs.map Prod.snd) n h
    simp only [renumber_code_locs, code_locs, number_fs_list, hsecond, number_every_append]
    exact ⟨⟨number_locs_even_list (fs.map Prod.snd) n h, number_even_gen _ _ hm⟩,
      number_locs_even_one x _ ((number_even_add _ _).mpr hm)⟩
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem number_locs_even_list (es : List exp) (n : Nat) (h : EVEN n) :
    EVERY EVEN (code_locs (renumber_code_locs_list n es).2) := by
  cases es with
  | nil => simp [renumber_code_locs_list, code_locs, EVERY]
  | cons x xs =>
    simp only [renumber_code_locs_list]
    rw [code_locs_cons, number_every_append]
    exact ⟨number_locs_even_one x n h, number_locs_even_list xs _ (number_even_one x n h)⟩
termination_by sizeOf es
end

theorem number_pairwise_sorted (xs : List Nat) (h : xs.Pairwise (· < ·)) : SORTED (· < ·) xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      have hh := List.pairwise_cons.mp h
      exact ⟨hh.1 y (List.mem_cons_self), number_pairwise_sorted _ hh.2⟩

theorem number_pairwise_distinct (xs : List Nat) (h : xs.Pairwise (· < ·)) : ALL_DISTINCT xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    have hh := List.pairwise_cons.mp h
    exact ⟨fun hx => Nat.lt_irrefl x (hh.1 x hx), number_pairwise_distinct xs hh.2⟩

end Aux.M10PartB

namespace clos_numberProof
open HOL closLang closSem closProps backend_common backendProps clos_number
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: renumber_code_locs_list loc es = (l1,es2) ==> LENGTH es2 = LENGTH es -/
theorem renumber_code_locs_list_IMP_LENGTH :
    ∀ loc es l1 es2, renumber_code_locs_list loc es = (l1, es2) → LENGTH es2 = LENGTH es := by
  have hl : ∀ es loc, LENGTH (renumber_code_locs_list loc es).2 = LENGTH es := by
    intro es
    induction es with
    | nil => intro loc; rfl
    | cons e es ih => intro loc; simp [renumber_code_locs_list, ih]
  intro loc es l1 es2 h
  simpa [h] using hl es loc

/- HOL4: (∀n es. n ≤ FST (renumber_code_locs_list n es)) ∧
    (∀n e. n ≤ FST (renumber_code_locs n e)) -/
theorem renumber_code_locs_inc :
    (∀ n es, n ≤ Prod.fst (renumber_code_locs_list n es)) ∧
      (∀ n e, n ≤ Prod.fst (renumber_code_locs n e)) := by
  exact ⟨fun n es => _root_.Aux.M10PartB.number_many_inc es n,
    fun n e => _root_.Aux.M10PartB.number_one_inc e n⟩

/- HOL4: (renumber_code_locs_list n es = (m,vs) ⇒ n ≤ m) ∧
    (renumber_code_locs n e = (z,v) ⇒ n ≤ z) -/
theorem renumber_code_locs_imp_inc :
    ∀ n es m vs e z v,
    (renumber_code_locs_list n es = (m, vs) → n ≤ m) ∧
      (renumber_code_locs n e = (z, v) → n ≤ z) := by
  intro n es m vs e z v
  constructor
  · intro h
    simpa [h] using renumber_code_locs_inc.1 n es
  · intro h
    simpa [h] using renumber_code_locs_inc.2 n e

/- HOL4: ∀ls n x y. renumber_code_locs_list n ls = (x,y) ⇒ LENGTH y = LENGTH ls -/
theorem renumber_code_locs_list_length :
    ∀ ls n x y, renumber_code_locs_list n ls = (x, y) → LENGTH y = LENGTH ls := by
  intro ls n x y
  exact renumber_code_locs_list_IMP_LENGTH n ls x y

/- HOL4: (∀n es. SORTED $< (code_locs (SND (renumber_code_locs_list n es))) ∧
            EVERY ($<= n) (code_locs (SND (renumber_code_locs_list n es))) ∧
            EVERY ($> (FST (renumber_code_locs_list n es))) (code_locs (SND (renumber_code_locs_list n es)))) ∧
    (∀n e. SORTED $< (code_locs [SND (renumber_code_locs n e)]) ∧
            EVERY ($<= n) (code_locs [SND (renumber_code_locs n e)]) ∧
            EVERY ($> (FST (renumber_code_locs n e))) (code_locs [SND (renumber_code_locs n e)])) -/
theorem renumber_code_locs_distinct_lemma :
    (∀ n es, SORTED (· < ·) (code_locs (Prod.snd (renumber_code_locs_list n es))) ∧
              EVERY (n ≤ ·) (code_locs (Prod.snd (renumber_code_locs_list n es))) ∧
              EVERY (fun x => x < (Prod.fst (renumber_code_locs_list n es))) (code_locs (Prod.snd (renumber_code_locs_list n es)))) ∧
      (∀ n e, SORTED (· < ·) (code_locs [Prod.snd (renumber_code_locs n e)]) ∧
              EVERY (n ≤ ·) (code_locs [Prod.snd (renumber_code_locs n e)]) ∧
              EVERY (fun x => x < (Prod.fst (renumber_code_locs n e))) (code_locs [Prod.snd (renumber_code_locs n e)])) := by
  constructor
  · intro n es
    have h := _root_.Aux.M10PartB.number_interval_list es n
    refine ⟨_root_.Aux.M10PartB.number_pairwise_sorted _ h.1, ?_, ?_⟩
    · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).1)
    · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).2)
  · intro n e
    have h := _root_.Aux.M10PartB.number_interval_one e n
    refine ⟨_root_.Aux.M10PartB.number_pairwise_sorted _ h.1, ?_, ?_⟩
    · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).1)
    · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).2)

/- HOL4: ∀n e. ALL_DISTINCT (code_locs [SND (renumber_code_locs n e)]) ∧
          EVERY ($<= n) (code_locs [SND (renumber_code_locs n e)]) ∧
          EVERY ($> (FST (renumber_code_locs n e))) (code_locs [SND (renumber_code_locs n e)]) -/
theorem renumber_code_locs_distinct :
    ∀ n e, ALL_DISTINCT (code_locs [Prod.snd (renumber_code_locs n e)]) ∧
            EVERY (n ≤ ·) (code_locs [Prod.snd (renumber_code_locs n e)]) ∧
            EVERY (fun x => x < (Prod.fst (renumber_code_locs n e))) (code_locs [Prod.snd (renumber_code_locs n e)]) := by
  intro n e
  have h := _root_.Aux.M10PartB.number_interval_one e n
  refine ⟨_root_.Aux.M10PartB.number_pairwise_distinct _ h.1, ?_, ?_⟩
  · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).1)
  · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).2)

/- HOL4: !n es.
     ALL_DISTINCT (code_locs (SND (renumber_code_locs_list n es))) /\
     EVERY ($<= n) (code_locs (SND (renumber_code_locs_list n es))) /\
     EVERY ($> (FST (renumber_code_locs_list n es)))
           (code_locs (SND (renumber_code_locs_list n es))) -/
theorem renumber_code_locs_list_distinct :
    ∀ n es,
       ALL_DISTINCT (code_locs (Prod.snd (renumber_code_locs_list n es))) ∧
       EVERY (n ≤ ·) (code_locs (Prod.snd (renumber_code_locs_list n es))) ∧
       EVERY (fun x => x < (Prod.fst (renumber_code_locs_list n es)))
             (code_locs (Prod.snd (renumber_code_locs_list n es))) := by
  intro n es
  have h := _root_.Aux.M10PartB.number_interval_list es n
  refine ⟨_root_.Aux.M10PartB.number_pairwise_distinct _ h.1, ?_, ?_⟩
  · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).1)
  · exact (_root_.Aux.EVERY_iff _ _).mpr (fun x hx => (h.2 x hx).2)

/- HOL4: ∀ls ls' n n'. renumber_code_locs_list n ls = (n',ls') ⇒
      ∀x. x < LENGTH ls ⇒
        ∃m. EL x ls' = SND (renumber_code_locs m (EL x ls)) -/
theorem renumber_code_locs_list_els :
    ∀ ls ls' n n', renumber_code_locs_list n ls = (n', ls') →
        ∀ x, x < LENGTH ls →
          ∃ m, EL x ls' = Prod.snd (renumber_code_locs m (EL x ls)) := by
  intro ls
  induction ls with
  | nil => intro ls' n n' h x hx; simp [LENGTH] at hx
  | cons a xs ih =>
    intro ls' n n' h x hx
    cases ha : renumber_code_locs n a with
    | mk na a' =>
      cases hs : renumber_code_locs_list na xs with
      | mk nb xs' =>
        simp only [renumber_code_locs_list, ha, hs, Prod.mk.injEq] at h
        rw [← h.2]
        cases x with
        | zero => exact ⟨n, by simp [EL, HD, ha]⟩
        | succ x =>
          have hx' : x < LENGTH xs := by simpa [LENGTH] using hx
          simpa [EL, TL] using ih xs' na nb hs x hx'

/- HOL4: !s t. state_rel s t ⇒ s.max_app = t.max_app -/
theorem state_rel_max_app {κ φ : Type} :
    ∀ (s : state (Nat × κ) φ) t, state_rel s t → s.max_app = t.max_app := by
  intro s t h
  rcases h with ⟨_, _, h, _⟩
  exact h.symm

/- HOL4: !s t. state_rel s t ⇒ state_rel (s with clock := x) (t with clock := x) -/
theorem state_rel_with_clock {κ φ : Type} :
    ∀ x (s : state (Nat × κ) φ) t, state_rel s t → state_rel { s with clock := x } { t with clock := x } := by
  intro x s t h
  rcases h with ⟨_, hffi, hmax, hcomp, horacle, hrefs, hglob, hfree, hscode, htcode, hptr⟩
  simp [state_rel, hffi, hmax, hcomp, horacle, hrefs, hglob, hfree, hscode, htcode, hptr]

/- HOL4: state_rel s t ⇒ s.clock = t.clock -/
theorem state_rel_clock {κ φ : Type} :
    ∀ (s : state (Nat × κ) φ) t, state_rel s t → s.clock = t.clock := by
  intro s t h
  exact h.1

/- HOL4: state_rel s t ⇒
    LIST_REL (OPTREL (v_rel s.max_app)) s.globals t.globals -/
theorem state_rel_globals {κ φ : Type} :
    ∀ (s : state (Nat × κ) φ) t,
    state_rel s t →
      LIST_REL (OPTREL (v_rel s.max_app)) s.globals t.globals := by
  intro s t h
  rcases h with ⟨_, _, _, _, _, _, h, _⟩
  exact h

/- HOL4: state_rel s t ⇒
    fmap_rel (ref_rel (v_rel t.max_app)) s.refs t.refs -/
theorem state_rel_refs {κ φ : Type} :
    ∀ (s : state (Nat × κ) φ) t,
    state_rel s t →
    fmap_rel (ref_rel (v_rel t.max_app)) s.refs t.refs := by
  intro s t h
  rcases h with ⟨_, _, hmax, _, _, h, _⟩
  simpa [hmax.symm] using h

/- HOL4: state_rel s t ⇒ s.code = FEMPTY ∧ t.code = FEMPTY -/
theorem state_rel_code {κ φ : Type} :
    ∀ (s : state (Nat × κ) φ) t, state_rel s t → s.code = FEMPTY ∧ t.code = FEMPTY := by
  intro s t h
  rcases h with ⟨_, _, _, _, _, _, _, _, h1, h2, _⟩
  exact ⟨h1, h2⟩

/- HOL4: (v_rel max_app (Number x) y ⇔ y = Number x) ∧ (v_rel max_app (Word64 n) y ⇔ y = Word64 n) ∧
  (v_rel max_app (Block n l) y ⇔ ∃ys. y = Block n ys ∧ LIST_REL (v_rel max_app) l ys) ∧
  (v_rel max_app (ByteVector ws) y ⇔ y = ByteVector ws) ∧ (v_rel max_app (RefPtr b x) y ⇔ y = RefPtr b x) ∧
  (v_rel max_app (Closure n a l narg x) y ⇔
   ∃argenv' env' n' p'.
     y = Closure p' argenv' env' narg (SND (renumber_code_locs n' x)) ∧ LIST_REL (v_rel max_app) l env' ∧
     LIST_REL (v_rel max_app) a argenv' ∧ ¬contains_App_SOME max_app [x]) ∧
  (v_rel max_app (Recclosure x1 x2 x3 x4 x5) y ⇔
   ∃argenv' env' n p'.
     y = Recclosure p' argenv' env' (ZIP (MAP FST x4,SND (renumber_code_locs_list n (MAP SND x4)))) x5 ∧
     LIST_REL (v_rel max_app) x3 env' ∧ LIST_REL (v_rel max_app) x2 argenv' ∧ ¬contains_App_SOME max_app (MAP SND x4)) ∧
  (v_rel max_app y (Number x) ⇔ y = Number x) ∧ (v_rel max_app y (Word64 n) ⇔ y = Word64 n) ∧
  (v_rel max_app y (Block n l) ⇔ ∃xs. y = Block n xs ∧ LIST_REL (v_rel max_app) xs l) ∧
  (v_rel max_app y (ByteVector ws) ⇔ y = ByteVector ws) ∧ (v_rel max_app y (RefPtr b x) ⇔ y = RefPtr b x) ∧
  (v_rel max_app y (Closure n a l narg x) ⇔
   ∃argenv c env n' p.
     y = Closure p argenv env narg c ∧ x = SND (renumber_code_locs n' c) ∧ LIST_REL (v_rel max_app) env l ∧
     LIST_REL (v_rel max_app) argenv a ∧ ¬contains_App_SOME max_app [c]) ∧
  (v_rel max_app y (Recclosure x1 x2 x3 x4 x5) ⇔
   ∃argenv env es n p.
     y = Recclosure p argenv env es x5 ∧ x4 = ZIP (MAP FST es,SND (renumber_code_locs_list n (MAP SND es))) ∧
     LIST_REL (v_rel max_app) env x3 ∧ LIST_REL (v_rel max_app) argenv x2 ∧ ¬contains_App_SOME max_app (MAP SND es)) -/
theorem v_rel_simp :
    ∀ max_app i y w n l ws b r loc a narg x x1 x2 x3 x4 x5,
    (v_rel max_app (Number i) y ↔ y = Number i) ∧ (v_rel max_app (Word64 w) y ↔ y = Word64 w) ∧
    (v_rel max_app (Block n l) y ↔ ∃ ys, y = Block n ys ∧ LIST_REL (v_rel max_app) l ys) ∧
    (v_rel max_app (ByteVector ws) y ↔ y = ByteVector ws) ∧ (v_rel max_app (RefPtr b r) y ↔ y = RefPtr b r) ∧
    (v_rel max_app (Closure loc a l narg x) y ↔
     ∃ argenv' env' n' p',
       y = Closure p' argenv' env' narg (Prod.snd (renumber_code_locs n' x)) ∧ LIST_REL (v_rel max_app) l env' ∧
       LIST_REL (v_rel max_app) a argenv' ∧ ¬contains_App_SOME max_app [x]) ∧
    (v_rel max_app (Recclosure x1 x2 x3 x4 x5) y ↔
     ∃ argenv' env' n p',
       y = Recclosure p' argenv' env' (ZIP (MAP Prod.fst x4, Prod.snd (renumber_code_locs_list n (MAP Prod.snd x4)))) x5 ∧
       LIST_REL (v_rel max_app) x3 env' ∧ LIST_REL (v_rel max_app) x2 argenv' ∧ ¬contains_App_SOME max_app (MAP Prod.snd x4)) ∧
    (v_rel max_app y (Number i) ↔ y = Number i) ∧ (v_rel max_app y (Word64 w) ↔ y = Word64 w) ∧
    (v_rel max_app y (Block n l) ↔ ∃ xs, y = Block n xs ∧ LIST_REL (v_rel max_app) xs l) ∧
    (v_rel max_app y (ByteVector ws) ↔ y = ByteVector ws) ∧ (v_rel max_app y (RefPtr b r) ↔ y = RefPtr b r) ∧
    (v_rel max_app y (Closure loc a l narg x) ↔
     ∃ argenv c env n' p,
       y = Closure p argenv env narg c ∧ x = Prod.snd (renumber_code_locs n' c) ∧ LIST_REL (v_rel max_app) env l ∧
       LIST_REL (v_rel max_app) argenv a ∧ ¬contains_App_SOME max_app [c]) ∧
    (v_rel max_app y (Recclosure x1 x2 x3 x4 x5) ↔
     ∃ argenv env es n p,
       y = Recclosure p argenv env es x5 ∧ x4 = ZIP (MAP Prod.fst es, Prod.snd (renumber_code_locs_list n (MAP Prod.snd es))) ∧
       LIST_REL (v_rel max_app) env x3 ∧ LIST_REL (v_rel max_app) argenv x2 ∧ ¬contains_App_SOME max_app (MAP Prod.snd es)) := by
  intro max_app i y w n l ws b r loc a narg x x1 x2 x3 x4 x5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num i
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word w
  · constructor
    · intro h
      cases h with
      | block _ hs => exact ⟨_, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hs⟩
    · rintro ⟨ys, rfl, hs⟩
      exact .block n ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr hs)
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes ws
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .ptr b r
  · constructor
    · intro h
      cases h with
      | @closure es fs xs ys c p q k ar he ha hn =>
        exact ⟨ys, fs, k, q, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp he,
          (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp ha, hn⟩
    · rintro ⟨args, env, k, q, rfl, he, ha, hn⟩
      exact .closure loc q k narg ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr he)
        ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr ha) hn
  · constructor
    · intro h
      cases h with
      | @recclosure es fs xs ys u p q k j he ha hn =>
        exact ⟨ys, fs, k, q, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp he,
          (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp ha, hn⟩
    · rintro ⟨args, env, k, q, rfl, he, ha, hn⟩
      exact .recclosure x4 x1 q k x5 ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr he)
        ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr ha) hn
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num i
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word w
  · constructor
    · intro h
      cases h with
      | block _ hs => exact ⟨_, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hs⟩
    · rintro ⟨xs, rfl, hs⟩
      exact .block n ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr hs)
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes ws
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .ptr b r
  · constructor
    · intro h
      cases h with
      | @closure es fs xs ys c p q k ar he ha hn =>
        exact ⟨xs, c, es, k, p, rfl, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp he,
          (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp ha, hn⟩
    · rintro ⟨args, c, env, k, p, rfl, hx, he, ha, hn⟩
      subst x
      exact .closure p loc k narg ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr he)
        ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr ha) hn
  · constructor
    · intro h
      cases h with
      | @recclosure es fs xs ys u p q k j he ha hn =>
        exact ⟨xs, es, u, k, p, rfl, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp he,
          (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp ha, hn⟩
    · rintro ⟨args, env, es, k, p, rfl, hx, he, ha, hn⟩
      subst x4
      exact .recclosure es p x1 k x5 ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr he)
        ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr ha) hn

/- HOL4: (v_rel max_app x (Boolv b) ⇔ (x = Boolv b)) ∧
    (v_rel max_app (Boolv b) x ⇔ (x = Boolv b)) -/
theorem v_rel_Boolv :
    ∀ max_app x b,
    (v_rel max_app x (Boolv b) ↔ (x = Boolv b)) ∧
      (v_rel max_app (Boolv b) x ↔ (x = Boolv b)) := by
  intro max_app x b
  constructor
  · constructor
    · intro h
      cases h
      rename_i xs hs
      cases hs
      rfl
    · intro h
      subst x
      exact v_rel.block _ Aux.vs.nil
  · constructor
    · intro h
      cases h
      rename_i ys hs
      cases hs
      rfl
    · intro h
      subst x
      exact v_rel.block _ Aux.vs.nil

/- HOL4: (v_rel max_app x Unit ⇔ (x = Unit)) ∧
    (v_rel max_app Unit x ⇔ (x = Unit)) -/
theorem v_rel_Unit :
    ∀ max_app x,
    (v_rel max_app x closSem.Unit ↔ (x = closSem.Unit)) ∧
      (v_rel max_app closSem.Unit x ↔ (x = closSem.Unit)) := by
  intro max_app x
  constructor
  · constructor
    · intro h
      cases h
      rename_i xs hs
      cases hs
      rfl
    · intro h
      subst x
      exact v_rel.block _ Aux.vs.nil
  · constructor
    · intro h
      cases h
      rename_i ys hs
      cases hs
      rfl
    · intro h
      subst x
      exact v_rel.block _ Aux.vs.nil

/- HOL4: !f args f' args'.
    v_rel max_app f f' ∧
    LIST_REL (v_rel max_app) args args' ∧
    dest_closure max_app NONE f args = NONE
    ⇒
    dest_closure max_app NONE f' args' = NONE -/
theorem dest_closure_v_rel_none :
    ∀ max_app,
    ∀ f args f' args',
      v_rel max_app f f' ∧
      LIST_REL (v_rel max_app) args args' ∧
      dest_closure max_app none f args = none
      →
      dest_closure max_app none f' args' = none := by
  intro m f args f' args' ⟨hf, ha, hd⟩
  have hargs := (_root_.Aux.M10PartB.related_list_index _ _ _ ha).1
  cases hf with
  | num i => simpa only [dest_closure] using hd
  | word w => simpa only [dest_closure] using hd
  | block t hs => simpa only [dest_closure] using hd
  | bytes ws => simpa only [dest_closure] using hd
  | ptr b r => simpa only [dest_closure] using hd
  | @closure es fs xs ys c p q n a he hx hn =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)).1
    simp only [dest_closure, check_loc, LENGTH, ← hargs, ← hxs] at hd ⊢
    split at hd
    · split at hd <;> contradiction
    · rename_i hbad
      exact if_neg hbad
  | @recclosure es fs xs ys u p q n i he hx hn =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)).1
    obtain ⟨hlen, hi⟩ := _root_.Aux.M10PartB.related_list_index _ _ _
      (_root_.Aux.M10PartB.number_funs_relation u n)
    simp only [dest_closure, check_loc, LENGTH, ← hargs, ← hxs, ← hlen] at hd ⊢
    by_cases hb : u.length ≤ i
    · simp only [hb, true_or, if_true]
    · have ha := (hi i (by omega)).1
      rw [← ha]
      split at hd
      · rename_i hbad
        exact if_pos hbad
      · split at hd <;> contradiction

/- HOL4: !c f args f' args'.
    v_rel max_app f f' ∧
    LIST_REL (v_rel max_app) args args' ∧
    dest_closure max_app NONE f args = SOME (Partial_app c)
    ⇒
    ?c'.
      dest_closure max_app NONE f' args' = SOME (Partial_app c') ∧
      v_rel max_app c c' -/
theorem dest_closure_v_rel_partial :
    ∀ max_app,
    ∀ c f args f' args',
      v_rel max_app f f' ∧
      LIST_REL (v_rel max_app) args args' ∧
      dest_closure max_app none f args = some (Partial_app c)
      →
      ∃ c',
        dest_closure max_app none f' args' = some (Partial_app c') ∧
        v_rel max_app c c' := by
  intro m c f args f' args' ⟨hf, ha, hd⟩
  have hargs := (_root_.Aux.M10PartB.related_list_index _ _ _ ha).1
  cases hf with
  | num i => simp [dest_closure] at hd
  | word w => simp [dest_closure] at hd
  | block t hs => simp [dest_closure] at hd
  | bytes ws => simp [dest_closure] at hd
  | ptr b r => simp [dest_closure] at hd
  | @closure es fs xs ys body p q n ar he hx hn =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)).1
    simp only [dest_closure, check_loc, LENGTH, ← hargs, ← hxs] at hd ⊢
    split at hd <;> try (simp at hd; done)
    rename_i hgood
    split at hd <;> try (simp at hd; done)
    rename_i hpart
    simp only [Option.some.injEq, app_kind.Partial_app.injEq] at hd
    subst c
    refine ⟨Closure q (args' ++ ys) fs ar (renumber_code_locs n body).2, ?_,
      .closure p q n ar he ?_ hn⟩
    · rw [if_pos hgood, if_neg hpart]
    · apply (_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr
      exact _root_.Aux.M9PartB.lrCat ha ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)
  | @recclosure es fs xs ys u p q n i he hx hn =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)).1
    obtain ⟨hlen, hi⟩ := _root_.Aux.M10PartB.related_list_index _ _ _
      (_root_.Aux.M10PartB.number_funs_relation u n)
    simp only [dest_closure, check_loc, LENGTH, ← hargs, ← hxs, ← hlen] at hd ⊢
    by_cases hb : u.length ≤ i
    · simp [hb] at hd
    · have har := (hi i (by omega)).1
      rw [← har]
      split at hd <;> try (simp at hd; done)
      rename_i hgood
      split at hd <;> try (simp at hd; done)
      rename_i hpart
      simp only [Option.some.injEq, app_kind.Partial_app.injEq] at hd
      subst c
      refine ⟨Recclosure q (args' ++ ys) fs
        (ZIP (u.map Prod.fst, (renumber_code_locs_list n (u.map Prod.snd)).2)) i,
        ?_, .recclosure u p q n i he ?_ hn⟩
      · rw [if_neg hgood, if_neg hpart]
      · apply (_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr
        exact _root_.Aux.M9PartB.lrCat ha ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)

/- HOL4: !c f args f' args' args1 args2.
    v_rel max_app f f' ∧
    LIST_REL (v_rel max_app) args args' ∧
    dest_closure max_app NONE f args = SOME (Full_app exp args1 args2)
    ⇒
    ?args1' args2' n.
      dest_closure max_app NONE f' args' = SOME (Full_app (SND (renumber_code_locs n exp)) args1' args2') ∧
      LIST_REL (v_rel max_app) args1 args1' ∧
      LIST_REL (v_rel max_app) args2 args2' ∧
      ~contains_App_SOME max_app [exp] -/
theorem dest_closure_v_rel_full {α : Type} :
    ∀ max_app exp,
    ∀ (_c : α) f args f' args' args1 args2,
      v_rel max_app f f' ∧
      LIST_REL (v_rel max_app) args args' ∧
      dest_closure max_app none f args = some (Full_app exp args1 args2)
      →
      ∃ args1' args2' n,
        dest_closure max_app none f' args' = some (Full_app (Prod.snd (renumber_code_locs n exp)) args1' args2') ∧
        LIST_REL (v_rel max_app) args1 args1' ∧
        LIST_REL (v_rel max_app) args2 args2' ∧
        ¬contains_App_SOME max_app [exp] := by
  intro m body _ f args f' args' args1 args2 ⟨hf, ha, hd⟩
  have hargs := (_root_.Aux.M10PartB.related_list_index _ _ _ ha).1
  have hr := _root_.Aux.M10PartB.related_reverse ha
  cases hf with
  | num i => simp [dest_closure] at hd
  | word w => simp [dest_closure] at hd
  | block t hs => simp [dest_closure] at hd
  | bytes ws => simp [dest_closure] at hd
  | ptr b r => simp [dest_closure] at hd
  | @closure es fs xs ys c p q n ar he hx hn =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)).1
    simp only [dest_closure, check_loc, LENGTH, ← hargs, ← hxs] at hd ⊢
    split at hd <;> try (simp at hd; done)
    rename_i hgood
    split at hd <;> try (simp at hd; done)
    rename_i hfull
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    refine ⟨REVERSE (TAKE (ar-xs.length) (REVERSE args')) ++ ys ++ fs,
      REVERSE (DROP (ar-xs.length) (REVERSE args')), n, ?_, ?_, ?_, hn⟩
    · rw [if_pos hgood, if_pos hfull]
    · exact _root_.Aux.M9PartB.lrCat
        (_root_.Aux.M9PartB.lrCat (_root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrTake _ hr))
          ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx))
        ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp he)
    · exact _root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrDrop _ hr)
  | @recclosure es fs xs ys u p q n i he hx hn =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)).1
    obtain ⟨hlen, hi⟩ := _root_.Aux.M10PartB.related_list_index _ _ _
      (_root_.Aux.M10PartB.number_funs_relation u n)
    simp only [dest_closure, check_loc, LENGTH, ← hargs, ← hxs, ← hlen] at hd ⊢
    by_cases hb : u.length ≤ i
    · simp [hb] at hd
    have hidx : i < u.length := by omega
    obtain ⟨har, k, hk⟩ := hi i hidx
    rw [← har, hk]
    split at hd <;> try (simp at hd; done)
    rename_i hgood
    split at hd <;> try (simp at hd; done)
    rename_i hfull
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    refine ⟨REVERSE (TAKE ((EL i u).1-xs.length) (REVERSE args')) ++ ys ++
        GENLIST (Recclosure q [] fs
          (ZIP (u.map Prod.fst, (renumber_code_locs_list n (u.map Prod.snd)).2))) u.length ++ fs,
      REVERSE (DROP ((EL i u).1-xs.length) (REVERSE args')), k, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hgood, if_pos hfull]
    · apply _root_.Aux.M9PartB.lrCat
      · apply _root_.Aux.M9PartB.lrCat
        · exact _root_.Aux.M9PartB.lrCat
            (_root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrTake _ hr))
            ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mp hx)
        · apply _root_.Aux.M10PartB.related_genlist
          intro j hj
          exact .recclosure u p q n j he .nil hn
      · exact (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp he
    · exact _root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrDrop _ hr)
    · intro hbad
      apply hn
      rw [contains_App_SOME_EXISTS]
      apply (_root_.Aux.EXISTS_iff _ _).mpr
      exact ⟨(EL i u).2, List.mem_map.mpr ⟨EL i u,
        by rw [_root_.Aux.EL_eq _ _ hidx]; exact List.getElem_mem hidx, rfl⟩, hbad⟩

/- HOL4: SND ((λ(n',x'). (n',[x'])) x) = [SND x] -/
theorem helper {α β : Type} :
    ∀ (x : α × β), Prod.snd ((fun (n',x') => (n',[x'])) x) = [Prod.snd x] := by
  intro x
  rfl

/- HOL4: (x ⇔ y) ⇒ (v_rel max_app (Boolv x) (Boolv y)) -/
theorem v_rel_Boolv_mono :
    ∀ x y max_app, (x ↔ y) → (v_rel max_app (Boolv x) (Boolv y)) := by
  intro x y max_app h
  have hp : x = y := propext h
  subst y
  unfold Boolv
  exact v_rel.block _ Aux.vs.nil

/- HOL4: ∀x y. v_rel max_app x y ⇒
          OPTREL (LIST_REL (v_rel max_app)) (v_to_list x) (v_to_list y) -/
theorem v_to_list :
    ∀ max_app,
    ∀ x y, v_rel max_app x y →
            OPTREL (LIST_REL (v_rel max_app)) (closSem.v_to_list x) (closSem.v_to_list y) := by
  intro m x y h
  have hv : closProps.simple_val_rel (v_rel m) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z n
      constructor
      · intro r; cases r; rfl
      · rintro rfl; exact .num n
    · intro z p n
      constructor
      · intro r; cases r; exact ⟨_, rfl, (_root_.Aux.M10PartB.number_vs_iff _ _ _).mp ‹_›⟩
      · rintro ⟨zs, rfl, r⟩; exact .block n ((_root_.Aux.M10PartB.number_vs_iff _ _ _).mpr r)
    · intro z p
      constructor
      · intro r; cases r; rfl
      · rintro rfl; exact .word p
    · intro z p
      constructor
      · intro r; cases r; rfl
      · rintro rfl; exact .bytes p
    · intro z p b
      constructor
      · intro r; cases r; rfl
      · rintro rfl; exact .ptr b p
    · intros; cases ‹v_rel _ _ _›; trivial
    · intros; cases ‹v_rel _ _ _›; trivial
  exact _root_.Aux.M9PartB.listRel hv x y h

/- HOL4: simple_val_rel (v_rel max_app_n) -/
theorem simple_val_rel :
    ∀ max_app_n, closProps.simple_val_rel (v_rel max_app_n) := by
  intro m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    constructor
    · intro h; cases h; rfl
    · intro h; subst x; exact .num n
  · intro x p n
    constructor
    · intro h
      cases h
      rename_i xs hs
      exact ⟨xs, rfl, (_root_.Aux.M10PartB.number_vs_iff m xs p).mp hs⟩
    · rintro ⟨xs, rfl, hs⟩
      exact .block n ((_root_.Aux.M10PartB.number_vs_iff m xs p).mpr hs)
  · intro x p
    constructor
    · intro h; cases h; rfl
    · intro h; subst x; exact .word p
  · intro x p
    constructor
    · intro h; cases h; rfl
    · intro h; subst x; exact .bytes p
  · intro x p b
    constructor
    · intro h; cases h; rfl
    · intro h; subst x; exact .ptr b p
  · intro x5 x4 x3 x2 x1 x h
    cases h
    trivial
  · intro y5 y4 y3 y2 y1 x h
    cases h
    trivial

/- HOL4: simple_state_rel (v_rel max_app_n)
     (\s t. s.max_app = max_app_n ∧ state_rel s t) -/
theorem simple_state_rel {κ φ : Type} :
    ∀ max_app_n,
    closProps.simple_state_rel (v_rel max_app_n)
       (fun (s : state (Nat × κ) φ) t => s.max_app = max_app_n ∧ state_rel s t) := by
  intro m
  apply _root_.Aux.M10PartB.simple_state_from_fields
  · intro s t ⟨hm, h⟩
    rcases h with ⟨hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
    simpa only [hm] using hr
  · intro s t ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
    exact hf
  · intro s t ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
    simpa only [hm] using hg
  · intro f s t ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
    exact ⟨hm, hc, rfl, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
  · intro s t rs rt ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩ hn
    exact ⟨hm, hc, hf, hma, hco, ho, by simpa only [hm] using hn,
      hg, ha, hs, ht, hp⟩
  · intro s t xs ys ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩ hn
    exact ⟨hm, hc, hf, hma, hco, ho, hr, by simpa only [hm] using hn,
      ha, hs, ht, hp⟩
  · intro s t ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
    exact hp.symm
  · intro s t pe ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, hp⟩
    exact ⟨hm, hc, hf, hma, hco, ho, hr, hg, ha, hs, ht, rfl⟩

/- HOL4: state_rel s t ∧ LIST_REL (v_rel s.max_app) xs ys ⇒
    case do_app opp xs s of
      Rval (x,s1) =>
        ∃y t1.
          v_rel s.max_app x y ∧
          (s1.max_app = s.max_app ∧ state_rel s1 t1) ∧
          do_app opp ys t = Rval (y,t1)
    | Rerr err1 =>
        ∃err2.
          do_app opp ys t = Rerr err2 ∧
          exc_rel (v_rel s.max_app) err1 err2 -/
theorem do_app_lemma {κ φ : Type} :
    ∀ (s : state (Nat × κ) φ) t xs ys opp,
    state_rel s t ∧ LIST_REL (v_rel s.max_app) xs ys →
      match do_app opp xs s with
      | Rval (x, s1) =>
          ∃ y t1,
            v_rel s.max_app x y ∧
            (s1.max_app = s.max_app ∧ state_rel s1 t1) ∧
            do_app opp ys t = Rval (y, t1)
      | Rerr err1 =>
          ∃ err2,
            do_app opp ys t = Rerr err2 ∧
            exc_rel (v_rel s.max_app) err1 err2 := by
  intro s t xs ys opp ⟨h, hl⟩
  have hh := closProps.simple_val_rel_do_app (opp := opp)
    ⟨simple_val_rel _, simple_state_rel _⟩ ⟨⟨rfl, h⟩, hl⟩
  cases hx : closSem.do_app opp xs s <;> simpa only [hx] using hh

/- HOL4: !xs ys.
     LIST_REL (v_rel ap) xs ys ==> v_rel ap (list_to_v xs) (list_to_v ys) -/
theorem list_to_v_v_rel :
    ∀ ap,
    ∀ xs ys,
       LIST_REL (v_rel ap) xs ys → v_rel ap (list_to_v xs) (list_to_v ys) := by
  intro ap xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => exact .block _ .nil
    | cons y ys => simp [LIST_REL] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [LIST_REL] at h
    | cons y ys => exact .block _ (.cons h.1 (.cons (ih ys h.2) .nil))

/- HOL4: state_rel s1 s2 ∧
    LIST_REL (v_rel s1.max_app) x1 x2 ⇒
    (∀err.
      do_app op x1 s1 = (Rerr err) ⇒
      do_app op x2 s2 = (Rerr err)) ∧
    (∀v1 w1. do_app op x1 s1 = Rval(v1,w1) ⇒
             ∃v2 w2. do_app op x2 s2 = Rval(v2,w2) ∧
                     v_rel s1.max_app v1 v2 ∧ state_rel w1 w2) -/
theorem do_app {κ φ : Type} :
    ∀ (s1 : state (Nat × κ) φ) s2 x1 x2 op,
    state_rel s1 s2 ∧
      LIST_REL (v_rel s1.max_app) x1 x2 →
      (∀ err,
        closSem.do_app op x1 s1 = (Rerr err) →
        closSem.do_app op x2 s2 = (Rerr err)) ∧
      (∀ v1 w1, closSem.do_app op x1 s1 = Rval (v1, w1) →
               ∃ v2 w2, closSem.do_app op x2 s2 = Rval (v2, w2) ∧
                       v_rel s1.max_app v1 v2 ∧ state_rel w1 w2) := by
  intro s1 s2 x1 x2 op h
  have hh := do_app_lemma s1 s2 x1 x2 op h
  constructor
  · intro err he
    have hr := hh
    rw [he] at hr
    obtain ⟨err2, he2, hr⟩ := hr
    have hf := _root_.Aux.M9PartB.appFacts op x1 s1
    rw [he] at hf
    have herr : err2 = err := by
      rcases hf with rfl | ⟨f, i, rfl, ho⟩
      all_goals cases err2 <;> simp_all [exc_rel]
    simpa only [herr] using he2
  · intro v1 w1 he
    rw [he] at hh
    obtain ⟨v2, w2, hv, hw, he2⟩ := hh
    exact ⟨v2, w2, he2, hv, hw.2⟩

/- HOL4: v_rel m v w ⇒ v_to_mlstring v = v_to_mlstring w -/
theorem v_to_mlstring :
    ∀ m v w, v_rel m v w → closSem.v_to_mlstring v = closSem.v_to_mlstring w := by
  intro m v w h
  exact closProps.simple_val_rel_v_to_mlstring ⟨simple_val_rel m, h⟩

/- HOL4: v_rel m v w ⇒ v_to_words v = v_to_words w -/
theorem v_to_words :
    ∀ m v w, v_rel m v w → closSem.v_to_words v = closSem.v_to_words w := by
  intro m v w h
  exact closProps.simple_val_rel_v_to_words v w ⟨simple_val_rel m, h⟩

/- HOL4: ignore_table f st p = (st',p') ⇒ SND p' = SND p -/
theorem ignore_table_imp {α β γ δ ε : Type} :
    ∀ (f : α → β → γ × δ) st (p : β × ε) st' p', ignore_table f st p = (st', p') → Prod.snd p' = Prod.snd p := by
  intro f st p st' p' h
  exact congrArg (fun q => q.2.2) h |>.symm

/- HOL4: state_rel s1 s2 ∧
   LIST_REL (v_rel s1.max_app) x1 x2 ⇒
   (∀err t. do_install x1 s1 = (Rerr (Rabort Rtimeout_error),t) ⇒
            ?t'. do_install x2 s2 = (Rerr (Rabort Rtimeout_error),t') /\
                 state_rel t t') ∧
   (∀e1 t1. do_install x1 s1 = (Rval e1,t1) ⇒
     ∃e2 t2. do_install x2 s2 = (Rval e2,t2) ∧
             ¬contains_App_SOME t1.max_app (e1) ∧ t1.max_app = s1.max_app ∧
             e2 = SND (compile_inc (FST(FST(s1.compile_oracle 0))) e1) ∧
             state_rel t1 t2) -/
theorem do_install {α κ φ : Type} :
    ∀ (s1 : state (Nat × κ) φ) s2 x1 x2,
    state_rel s1 s2 ∧
     LIST_REL (v_rel s1.max_app) x1 x2 →
     (∀ (_err : α) t, closSem.do_install x1 s1 = (Rerr (Rabort Rtimeout_error), t) →
              ∃ t', closSem.do_install x2 s2 = (Rerr (Rabort Rtimeout_error), t') ∧
                   state_rel t t') ∧
     (∀ e1 t1, closSem.do_install x1 s1 = (Rval e1, t1) →
       ∃ e2 t2, closSem.do_install x2 s2 = (Rval e2, t2) ∧
               ¬contains_App_SOME t1.max_app (e1) ∧ t1.max_app = s1.max_app ∧
               e2 = Prod.snd (compile_inc (Prod.fst (Prod.fst (s1.compile_oracle 0))) e1) ∧
               state_rel t1 t2) := by
  intro s1 s2 x1 x2 ⟨hs, hx⟩
  obtain ⟨hc, hf, hm, hcc, hco, hr, hg, ho, hsCode, htCode, hp⟩ := hs
  have hpost : state_rel
      { s1 with
        clock := s1.clock - 1
        compile_oracle := shift_seq 1 s1.compile_oracle
        ptr_eq_oracle := shift_seq 1 s1.ptr_eq_oracle }
      { s2 with
        clock := s2.clock - 1
        compile_oracle := shift_seq 1 s2.compile_oracle
        ptr_eq_oracle := shift_seq 1 s2.ptr_eq_oracle } := by
    refine ⟨congrArg (fun n => n-1) hc, hf, hm, hcc, ?_, hr, hg,
      (fun n => ho (n+1)), hsCode, htCode, congrArg (shift_seq 1) hp⟩
    funext n
    exact congrFun hco (n+1)
  constructor
  all_goals
    intro q t he
    unfold closSem.do_install at he
    split at he <;> try (simp at he; done)
    rename_i unused a b
    cases x2 with
    | nil => simp [LIST_REL] at hx
    | cons a' xs =>
      cases xs with
      | nil => simp [LIST_REL] at hx
      | cons b' xs =>
        cases xs with
        | cons z zs => simp [LIST_REL] at hx
        | nil =>
          have ha := v_to_mlstring _ _ _ hx.1
          have hb := v_to_words _ _ _ hx.2.1
          cases hbytes : closSem.v_to_mlstring a <;>
            cases hwords : closSem.v_to_words b <;>
            simp only [hbytes, hwords] at he <;> try (simp at he; done)
          rename_i bytes data
          have hbytes' := ha.symm.trans hbytes
          have hwords' := hb.symm.trans hwords
          have hn := (ho 0).1
          have hd (c : fmap Nat (Nat × exp × metadata)) :
              DISJOINT (FDOM c) (LIST_TO_SET []) := by
            apply (_root_.Aux.DISJOINT_iff _ _).mpr
            simp [LIST_TO_SET]
          cases hcomp : s2.compile (s1.compile_oracle 0).1.2
              ((compile_inc (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2.1).2, []) with
          | none =>
            have hcomp1 : s1.compile (s1.compile_oracle 0).1 (s1.compile_oracle 0).2 = none := by
              simp only [hcc, state_cc, ignore_table, hn, hcomp]
            simp [hn, MAP, ALL_DISTINCT, hd, hcomp1] at he
          | some p =>
            rcases p with ⟨bytes', data', cfg'⟩
            have hcomp1 : s1.compile (s1.compile_oracle 0).1 (s1.compile_oracle 0).2 =
                some (bytes', data',
                  (compile_inc (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2.1).1, cfg') := by
              simp only [hcc, state_cc, ignore_table, hn, hcomp]
            simp only [hn, MAP, List.map_nil, ALL_DISTINCT, hd, and_self, if_true,
              hcomp1, FUPDATE_LIST, List.foldl_nil] at he
            by_cases hgood : bytes = bytes' ∧ data = data' ∧
                (shift_seq 1 s1.compile_oracle 0).1 =
                  ((compile_inc (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2.1).1, cfg') ∧
                (s1.compile_oracle 0).2.1 ≠ []
            · simp only [if_pos hgood] at he
              have hnxt : (s1.compile_oracle 1).1.2 = cfg' := by
                simpa only [shift_seq, Nat.zero_add] using congrArg Prod.snd hgood.2.2.1
              have hne : (compile_inc (s1.compile_oracle 0).1.1 (s1.compile_oracle 0).2.1).2 ≠ [] := by
                simp [compile_inc]
              by_cases hz : s1.clock = 0
              · simp only [if_pos hz, Prod.mk.injEq, reduceCtorEq, true_and, false_and] at he
                all_goals first
                | contradiction
                | subst t
                  refine ⟨_, ?_, hpost⟩
                  simp [closSem.do_install, hbytes', hwords', hco, state_co, ignore_table,
                    hn, MAP, ALL_DISTINCT, hd, hcomp, hnxt, hne, hgood.1, hgood.2.1,
                    ← hc, hz, shift_seq, FUPDATE_LIST]
              · simp only [if_neg hz, Prod.mk.injEq, semanticPrimitives.result.Rval.injEq,
                  reduceCtorEq, false_and] at he
                all_goals first
                | contradiction
                | rcases he with ⟨rfl, rfl⟩
                  refine ⟨_, _, ?_, (ho 0).2, rfl, rfl, hpost⟩
                  simp [closSem.do_install, hbytes', hwords', hco, state_co, ignore_table,
                    hn, MAP, ALL_DISTINCT, hd, hcomp, hnxt, hne, hgood.1, hgood.2.1,
                    ← hc, hz, shift_seq, FUPDATE_LIST]
            · simp only [if_neg hgood] at he
              simp at he

/- HOL4: LIST_REL (v_rel max_app) e1 e2 ⇒
   (lookup_vars vs e1 = NONE ⇔ lookup_vars vs e2 = NONE) -/
theorem lookup_vars_NONE_related_env :
    ∀ max_app e1 e2 vs,
    LIST_REL (v_rel max_app) e1 e2 →
     (lookup_vars vs e1 = none ↔ lookup_vars vs e2 = none) := by
  intro m e1 e2 vs h
  have hr := _root_.Aux.M10PartB.related_lookup_vars (v_rel m) e1 e2 vs h
  cases hx : lookup_vars vs e1 <;> cases hy : lookup_vars vs e2 <;> simp_all [OPTREL]

/- HOL4: LIST_REL (v_rel max_app) e1 e2 ∧ lookup_vars vs e1 = SOME e1' ∧
   lookup_vars vs e2 = SOME e2' ⇒ LIST_REL (v_rel max_app) e1' e2' -/
theorem lookup_vars_SOME_related_env :
    ∀ max_app e1 e2 vs e1' e2',
    LIST_REL (v_rel max_app) e1 e2 ∧ lookup_vars vs e1 = some e1' ∧
     lookup_vars vs e2 = some e2' → LIST_REL (v_rel max_app) e1' e2' := by
  intro m e1 e2 vs e1' e2' ⟨h, hx, hy⟩
  have hr := _root_.Aux.M10PartB.related_lookup_vars (v_rel m) e1 e2 vs h
  simpa [hx, hy, OPTREL] using hr

/- HOL4: state_rel s1 s2 ∧
  LIST_REL (v_rel s1.max_app) vs ys ∧
  update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
    ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
            state_rel (s1 with refs := refs1) (s2 with refs := refs2) -/
theorem rel_update_thunk {κ φ : Type} :
    ∀ (s1 : state (Nat × κ) φ) s2 vs ys v ptr refs1,
    state_rel s1 s2 ∧
    LIST_REL (v_rel s1.max_app) vs ys ∧
    update_thunk [RefPtr v ptr] s1.refs vs = some refs1 →
      ∃ refs2, update_thunk [RefPtr v ptr] s2.refs ys = some refs2 ∧
              state_rel { s1 with refs := refs1 } { s2 with refs := refs2 } := by
  intro s1 s2 vs ys b p rs ⟨hr, hl, he⟩
  obtain ⟨rt, ht, hu⟩ := _root_.Aux.M10PartB.related_update_thunk
    (simple_val_rel s1.max_app) (simple_state_rel s1.max_app)
    s1 s2 vs ys b p rs ⟨rfl, hr⟩ hl he
  exact ⟨rt, ht, hu.2⟩

end clos_numberProof

namespace Aux.M10PartB
section numberSim
open HOL closLang closSem closProps backend_common clos_number
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
set_option maxHeartbeats 4000000

abbrev numS {κ φ : Type} (m : Nat) (s : state (Nat × κ) φ) (t : state κ φ) : Prop :=
  s.max_app = m ∧ clos_numberProof.state_rel s t

theorem num_single (n : Nat) (x : exp) :
    (renumber_code_locs_list n [x]).2 = [(renumber_code_locs n x).2] := by
  simp only [renumber_code_locs_list]

theorem num_unit : (renumber_code_locs_list 0 [AppUnit (closLang.Var .None 0)]).2 =
    [AppUnit (closLang.Var .None 0)] := by
  simp only [AppUnit, renumber_code_locs_list, renumber_code_locs]

theorem no_app_op {m : Nat} {t : tra} {o : closLang.op} {xs : List exp}
    (h : ¬contains_App_SOME m [Op t o xs]) :
    ¬contains_App_SOME m xs ∧ (o = ThunkOp ast.ForceThunk → 1 ≤ m) := by
  by_cases ho : o = ThunkOp ast.ForceThunk
  · subst ho
    simp only [contains_App_SOME, not_or] at h
    exact ⟨h.2, fun _ => by omega⟩
  · refine ⟨?_, fun h => False.elim (ho h)⟩
    simpa [contains_App_SOME, ho] using h

theorem num_zip_every (P : Nat → Prop) (fs : List (Nat × exp)) (ys : List exp) (h : ys.length = fs.length) :
    EVERY (fun p : Nat × exp => P p.1) (ZIP (fs.map Prod.fst, ys)) ↔ EVERY (fun p : Nat × exp => P p.1) fs := by
  induction fs generalizing ys with
  | nil => simp [ZIP]
  | cons f fs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, ZIP, EVERY]
      exact and_congr Iff.rfl (ih ys (by simpa using h))

theorem num_zip_length (fs : List (Nat × exp)) (ys : List exp) (h : ys.length = fs.length) :
    (ZIP (fs.map Prod.fst, ys)).length = fs.length := by
  induction fs generalizing ys with
  | nil => simp [ZIP]
  | cons f fs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp [ZIP, ih ys (by simpa using h)]

theorem num_sim {κ φ : Type} (m : Nat) :
    (∀ (xs : List exp) (env : List v) (s : state (Nat × κ) φ), ∀ n env2 (t : state κ φ),
      ¬contains_App_SOME m xs → LIST_REL (clos_numberProof.v_rel m) env env2 → numS m s t →
      okR True (clos_numberProof.v_rel m) (numS m) (evaluate (xs, env, s))
        (evaluate ((renumber_code_locs_list n xs).2, env2, t))) ∧
    (∀ (l : Option Nat) (f : v) (args : List v) (s : state (Nat × κ) φ), ∀ f2 args2 (t : state κ φ),
      l = none → clos_numberProof.v_rel m f f2 →
      LIST_REL (clos_numberProof.v_rel m) args args2 → numS m s t →
      okR True (clos_numberProof.v_rel m) (numS m) (evaluate_app l f args s)
        (evaluate_app l f2 args2 t)) := by
  have hlen {xs ys : List v} (h : LIST_REL (clos_numberProof.v_rel m) xs ys) := (related_list_index _ _ _ h).1
  have hsv := clos_numberProof.simple_val_rel m
  have hss := clos_numberProof.simple_state_rel (κ := κ) (φ := φ) m
  have hbool (b : Prop) {x y : v} (h : clos_numberProof.v_rel m x y) := bool_rel hsv b h
  apply ev_ind
  case nil =>
    intro env s n env2 t hc hv hs; simp only [renumber_code_locs_list, ev_nil]; exact okR_val True.intro hs
  case cons =>
    intro x y xs env s ih1 ih2 n env2 t hc hv hs
    simp only [contains_App_SOME, not_or] at hc
    have h1 := ih1 n env2 t hc.1 hv hs
    simp only [renumber_code_locs_list] at h1 ⊢
    rw [ev_cons, ev_cons]
    apply okR_bind h1
    intro vs ws s1 t1 he1 _ hl hr
    have h2 := ih2 vs s1 he1 (renumber_code_locs n x).1 env2 t1 hc.2 hv hr
    simp only [renumber_code_locs_list] at h2
    apply okR_bind h2
    intro vs2 ws2 s2 t2 _ _ hl2 hr2
    exact okR_val ⟨okR_head hl he1, hl2⟩ hr2
  case var =>
    intro t k env s n env2 u hc hv hs
    simp only [num_single, renumber_code_locs, ev_var, LENGTH, ← hlen hv]
    split
    · rename_i hn
      exact okR_val ⟨(related_list_index _ _ _ hv).2 k hn, True.intro⟩ hs
    · exact okR_fail hs
  case ite =>
    intro t x y z env s ih1 ih2 ih3 n env2 u hc hv hs
    simp only [contains_App_SOME, not_or] at hc
    simp only [num_single] at ih1 ih2 ih3
    simp only [num_single, renumber_code_locs, ev_if]
    apply okR_bind (ih1 _ env2 u hc.1 hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    have hh := okR_head hl he1
    simp only [← hbool _ hh]
    by_cases h1 : Boolv True = HD vs
    · simp only [if_pos h1]; exact ih2 vs s1 he1 h1 _ env2 t1 hc.2.1 hv hr
    · by_cases h2 : Boolv False = HD vs
      · simp only [if_neg h1, if_pos h2]; exact ih3 vs s1 he1 h1 h2 _ env2 t1 hc.2.2 hv hr
      · simp only [if_neg h1, if_neg h2]; exact okR_fail hr
  case lets =>
    intro t xs x env s ih1 ih2 n env2 u hc hv hs
    simp only [contains_App_SOME, not_or] at hc
    simp only [num_single] at ih2
    simp only [num_single, renumber_code_locs, ev_let]
    apply okR_bind (ih1 _ env2 u hc.2 hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    exact ih2 vs s1 he1 _ (ws ++ env2) t1 hc.1 (_root_.Aux.M9PartB.lrCat hl hv) hr
  case raise =>
    intro t x env s ih1 n env2 u hc hv hs
    simp only [contains_App_SOME] at hc
    simp only [num_single] at ih1
    simp only [num_single, renumber_code_locs, ev_raise]
    apply okR_bind (ih1 _ env2 u hc hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    exact okR_raise (okR_head hl he1) hr
  case handle =>
    intro t x y env s ih1 ih2 n env2 u hc hv hs
    simp only [contains_App_SOME, not_or] at hc
    simp only [num_single] at ih1 ih2
    simp only [num_single, renumber_code_locs, ev_handle]
    apply okR_bindE (ih1 _ env2 u hc.1 hv hs)
    intro a b s1 t1 he1 _ hl hr
    exact ih2 a s1 he1 _ (b::env2) t1 hc.2 ⟨hl, hv⟩ hr
  case op =>
    intro t o xs env s ih1 ih2 ih3 n env2 u hc hv hs
    have hc := no_app_op hc
    simp only [num_single, renumber_code_locs, ev_op]
    apply okR_bind (ih1 _ env2 u hc.1 hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    unfold opStep
    split
    · rename_i ho
      have hi := clos_numberProof.do_install (α := Unit) s1 t1 _ _
        ⟨hr.2, by rw [hr.1]; exact related_reverse hl⟩
      unfold installStep
      cases hx : do_install (REVERSE vs) s1 with
      | mk r s2 =>
        cases r with
        | Rerr e =>
          rcases install_err hx with rfl | rfl
          · exact Or.inl ⟨True.intro, rfl⟩
          · obtain ⟨t2, h1, h2⟩ := hi.1 () s2 hx
            rw [h1]
            exact okR_abort _ ⟨(install_max_app hx).trans hr.1, h2⟩
        | Rval es =>
          obtain ⟨es2, t2, h1, h2, h3, h4, h5⟩ := hi.2 es s2 hx
          have hm : s2.max_app = m := h3.trans hr.1
          rw [h1]
          dsimp only
          have hne := install_ne hx
          cases es with
          | nil => exact False.elim (hne rfl)
          | cons e es =>
            have h6 := ih2 vs s1 (e::es) s2 he1 ho hx
              (misc.make_even ((s1.compile_oracle 0).1.1 + max (e::es).length 1)) [] t2
              (by rw [← hm]; exact h2) True.intro ⟨hm, h5⟩
            subst h4
            simp only [compile_inc]
            simp only [renumber_code_locs_list] at h6 ⊢
            rw [ev_cons]
            have h7 : evaluate ([Op .None (IntOp (Const (Int.ofNat (s1.compile_oracle 0).1.1))) []], [], t2) =
                (Rval [Number (Int.ofNat (s1.compile_oracle 0).1.1)], t2) := by
              rw [ev_op, ev_nil]
              simp only [bindR, opStep, reduceCtorEq, if_false]
              rfl
            rw [h7]
            simp only [bindR_assoc]
            change okR True _ _ _ (bindR _ _)
            apply okR_bind h6
            intro vs3 ws3 s3 t3 he3 _ hl3 hr3
            have hvl := evaluate_IMP_LENGTH he3
            cases ws3 with
            | nil => rw [LENGTH, LENGTH, hlen hl3] at hvl; simp at hvl
            | cons w ws3 =>
              refine okR_val ⟨?_, True.intro⟩ hr3
              change clos_numberProof.v_rel m (LAST vs3) (LAST (w::ws3))
              refine LIST_REL_LAST _ ⟨hl3, ?_⟩
              rintro rfl
              exact hl3
    · split
      · rename_i _ ho
        apply okR_force hsv hss hl hr
        intro a b hd hab
        have hm := hc.2 ho
        have h := ih3 vs s1 a he1 ho hd 0 [b] t1 (by
          simp [AppUnit, contains_App_SOME, LENGTH, IS_SOME]; omega) ⟨hab, True.intro⟩ hr
        simpa only [num_unit] using h
      · exact okR_appStep hsv hss o hl hr
  case fn =>
    intro t l w a x env s n env2 u hc hv hs
    simp only [contains_App_SOME] at hc
    simp only [num_single, renumber_code_locs, ev_fn, hs.2.2.2.1]
    split
    · have h := related_closEnv _ w hv
      cases h1 : closEnv w env with
      | none =>
        cases h2 : closEnv w env2 with
        | none => exact okR_fail hs
        | some b => rw [h1, h2] at h; exact False.elim h
      | some e1 =>
        cases h2 : closEnv w env2 with
        | none => rw [h1, h2] at h; exact False.elim h
        | some b =>
          rw [h1, h2] at h
          exact okR_val ⟨.closure _ _ _ _ ((number_vs_iff _ _ _).mpr h) .nil hc, True.intro⟩ hs
    · exact okR_fail hs
  case letrec =>
    intro t l w fs x env s ih n env2 u hc hv hs
    simp only [contains_App_SOME, not_or] at hc
    simp only [num_single] at ih
    simp only [num_single, renumber_code_locs, ev_letrec, hs.2.2.2.1, number_fs_list]
    have hyl : (renumber_code_locs_list n (fs.map Prod.snd)).2.length = fs.length := by
      rw [number_length, List.length_map]
    rw [num_zip_every (fun a => a ≤ s.max_app ∧ a ≠ 0) fs _ hyl]
    split
    · rename_i hok
      have h := related_closEnv _ w hv
      cases h1 : closEnv w env with
      | none =>
        cases h2 : closEnv w env2 with
        | none => exact okR_fail hs
        | some b => rw [h1, h2] at h; exact False.elim h
      | some a =>
        cases h2 : closEnv w env2 with
        | none => rw [h1, h2] at h; exact False.elim h
        | some b =>
          rw [h1, h2] at h
          simp only [LENGTH, num_zip_length fs _ hyl]
          apply ih a hok h1 _ _ u hc.2 (_root_.Aux.M9PartB.lrCat ?_ hv) hs
          apply related_genlist
          intro i _
          exact .recclosure _ _ _ _ _ ((number_vs_iff _ _ _).mpr h) .nil hc.1
    · exact okR_fail hs
  case app =>
    intro t l x xs env s ih1 ih2 ih3 n env2 u hc hv hs
    simp only [contains_App_SOME, not_or] at hc
    have hnl : l = none := by
      cases l with
      | none => rfl
      | some _ => exact False.elim (hc.1 (by simp [IS_SOME]))
    subst hnl
    simp only [num_single] at ih2
    simp only [num_single, renumber_code_locs, ev_app, LENGTH, number_length]
    split
    · rename_i hl0
      apply okR_bind (ih1 hl0 _ env2 u hc.2.2.2 hv hs)
      intro vs ws s1 t1 he1 _ hl hr
      apply okR_bind (ih2 vs s1 hl0 he1 _ env2 t1 hc.2.2.1 hv hr)
      intro vs2 ws2 s2 t2 he2 _ hl2 hr2
      exact ih3 vs s1 vs2 s2 hl0 he1 he2 _ _ t2 rfl (okR_head hl2 he2) hl hr2
    · exact okR_fail hs
  case tick =>
    intro t x env s ih n env2 u hc hv hs
    simp only [contains_App_SOME] at hc
    simp only [num_single] at ih
    simp only [num_single, renumber_code_locs, ev_tick, ← hs.2.1]
    split
    · exact okR_abort _ hs
    · rename_i hz
      refine ih hz _ env2 _ hc hv ⟨hs.1, ?_⟩
      unfold dec_clock
      rw [← hs.2.1]
      exact clos_numberProof.state_rel_with_clock _ s u hs.2
  case call =>
    intro t k d xs env s ih1 ih2 n env2 u hc hv hs
    simp only [contains_App_SOME] at hc
    simp only [num_single, renumber_code_locs, ev_op, ev_call]
    apply okR_bind (ih1 _ env2 u hc hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    have hf : find_code d vs s1.code = none := by
      rw [(clos_numberProof.state_rel_code s1 t1 hr.2).1]
      rfl
    rw [hf]
    exact Or.inl ⟨True.intro, rfl⟩
  case app_nil =>
    intro l f s f2 args2 t hl hf ha hs
    cases args2 with
    | nil => simp only [ev_app_nil]; exact okR_val ⟨hf, True.intro⟩ hs
    | cons _ _ => exact False.elim ha
  case app_cons =>
    intro l f a as s ih1 ih2 f2 args2 t hl hf ha hs
    subst hl
    have hdec (k : Nat) : numS m (dec_clock k s) (dec_clock k t) := by
      refine ⟨hs.1, ?_⟩
      unfold dec_clock
      rw [← hs.2.1]
      exact clos_numberProof.state_rel_with_clock _ s t hs.2
    have hzero : numS m { s with clock := 0, max_app := m } { t with clock := 0, max_app := m } := by
      rw [← hs.1]
      have e : { t with clock := 0, max_app := s.max_app } = { t with clock := 0 } := by
        rw [← hs.2.2.2.1]
      rw [e]
      exact ⟨rfl, clos_numberProof.state_rel_with_clock 0 s t hs.2⟩
    cases args2 with
    | nil => exact False.elim ha
    | cons b bs =>
      have hal := hlen ha
      have htm : t.max_app = m := hs.2.2.2.1.trans hs.1
      rw [ev_app_cons, ev_app_cons, htm, hs.1]
      rw [hs.1] at ih1 ih2
      simp only [LENGTH, ← hal, ← hs.2.1]
      cases h1 : dest_closure m none f (a::as) with
      | none =>
        rw [clos_numberProof.dest_closure_v_rel_none m _ _ _ _ ⟨hf, ha, h1⟩]
        exact okR_fail hs
      | some k =>
        cases k with
        | Partial_app c =>
          obtain ⟨c', h2, hc⟩ := clos_numberProof.dest_closure_v_rel_partial m _ _ _ _ _ ⟨hf, ha, h1⟩
          rw [h2]
          dsimp only
          split
          · exact okR_abort _ hzero
          · exact okR_val ⟨hc, True.intro⟩ (hdec _)
        | Full_app e env rest =>
          obtain ⟨env', rest', n, h2, he, hr, hc⟩ := clos_numberProof.dest_closure_v_rel_full
            m e () f _ f2 _ env rest ⟨hf, ha, h1⟩
          rw [h2]
          dsimp only
          rw [← hlen hr]
          split
          · exact okR_abort _ hzero
          · rename_i hclk
            have hh := ih1 e env rest h1 hclk n env' _ hc he (hdec _)
            rw [num_single] at hh
            apply okR_bind hh
            intro vs ws s1 t1 he1 _ hl hr1
            exact ih2 e env rest vs s1 h1 hclk he1 _ _ t1 rfl (okR_head hl he1) hr hr1

/-! ### Labels of renumbered code -/

/-- `S` is the set of the numbers `n, n+2, …` below `n'`. -/
def numRange (n n' : Nat) (S : set Nat) : Prop :=
  ∃ j, n' = n + 2*j ∧ ∀ i, S i ↔ ∃ k, k < j ∧ i = n + 2*k

theorem numRange_empty (n : Nat) : numRange n n EMPTY := ⟨0, rfl, by simp [EMPTY]⟩

theorem numRange_union {a b c : Nat} {S T : set Nat} (h1 : numRange a b S) (h2 : numRange b c T) :
    numRange a c (UNION S T) := by
  obtain ⟨j, rfl, h1⟩ := h1
  obtain ⟨k, rfl, h2⟩ := h2
  refine ⟨j+k, by omega, ?_⟩
  intro i
  simp only [UNION, h1, h2]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, by omega, rfl⟩
    · exact ⟨j+x, by omega, by omega⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases h : x < j
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x-j, by omega, by omega⟩

theorem numRange_congr {a b : Nat} {S T : set Nat} (h : ∀ i, T i ↔ S i) (h1 : numRange a b S) :
    numRange a b T := by
  obtain ⟨j, hj, h1⟩ := h1
  exact ⟨j, hj, fun i => (h i).trans (h1 i)⟩

def labUnion (es : List exp) : set Nat := BIGUNION (LIST_TO_SET (es.map fun x => get_code_labels x))

theorem labUnion_cons (x : exp) (xs : List exp) :
    labUnion (x::xs) = UNION (get_code_labels x) (labUnion xs) := by
  funext i
  simp [labUnion, BIGUNION, LIST_TO_SET, UNION]

theorem labUnion_nil : labUnion [] = EMPTY := by
  funext i
  simp [labUnion, BIGUNION, LIST_TO_SET, EMPTY]

theorem union_empty_iff (S T : set Nat) : UNION S T = EMPTY ↔ S = EMPTY ∧ T = EMPTY := by
  constructor
  · intro h
    constructor
    · funext i; have := congrFun h i; simp_all [UNION, EMPTY]
    · funext i; have := congrFun h i; simp_all [UNION, EMPTY]
  · rintro ⟨rfl, rfl⟩; funext i; simp [UNION, EMPTY]

theorem insert_ne_empty (x : Nat) (S : set Nat) : INSERT x S ≠ EMPTY := by
  intro h
  have := congrFun h x
  simp [INSERT, EMPTY] at this

theorem labUnion_funs (fs : List (Nat × exp)) :
    BIGUNION (LIST_TO_SET (fs.map fun p => get_code_labels p.2)) = labUnion (fs.map Prod.snd) := by
  simp only [labUnion, List.map_map, Function.comp_def]

mutual
theorem num_labels_one (e : exp) (n : Nat) (h : get_code_labels e = EMPTY) :
    numRange n (renumber_code_locs n e).1 (get_code_labels (renumber_code_locs n e).2) := by
  cases e with
  | Var t v => simp only [renumber_code_locs, get_code_labels]; exact numRange_empty n
  | If t x y z =>
    simp only [get_code_labels, union_empty_iff] at h
    simp only [renumber_code_locs, get_code_labels]
    exact numRange_union (numRange_union (num_labels_one x _ h.1.1) (num_labels_one y _ h.1.2))
      (num_labels_one z _ h.2)
  | Let t xs x =>
    simp only [get_code_labels, union_empty_iff] at h
    simp only [renumber_code_locs, get_code_labels]
    exact numRange_union (num_labels_list xs _ h.1) (num_labels_one x _ h.2)
  | Raise t x =>
    simp only [get_code_labels] at h
    simp only [renumber_code_locs, get_code_labels]
    exact num_labels_one x _ h
  | Tick t x =>
    simp only [get_code_labels] at h
    simp only [renumber_code_locs, get_code_labels]
    exact num_labels_one x _ h
  | Handle t x y =>
    simp only [get_code_labels, union_empty_iff] at h
    simp only [renumber_code_locs, get_code_labels]
    exact numRange_union (num_labels_one x _ h.1) (num_labels_one y _ h.2)
  | Op t o xs =>
    simp only [get_code_labels, union_empty_iff] at h
    simp only [renumber_code_locs, get_code_labels, h.2]
    exact numRange_congr (fun i => by simp [UNION, EMPTY, labUnion]) (num_labels_list xs _ h.1)
  | Call t k l xs =>
    simp only [get_code_labels, union_empty_iff] at h
    exact False.elim (insert_ne_empty _ _ h.1)
  | App t l x xs =>
    have h : (UNION (match l with | none => EMPTY | some n => INSERT n EMPTY) (get_code_labels x) = EMPTY) ∧
        labUnion xs = EMPTY := by
      cases l <;> simpa only [get_code_labels, union_empty_iff] using h
    rw [union_empty_iff] at h
    simp only [renumber_code_locs, get_code_labels]
    exact numRange_union (numRange_congr (fun i => by simp [UNION, EMPTY]) (num_labels_one x _ h.1.2))
      (num_labels_list xs _ h.2)
  | Fn t l w a x =>
    have h : get_code_labels x = EMPTY := by
      cases l <;> simp only [get_code_labels, union_empty_iff] at h <;> exact h.2
    simp only [renumber_code_locs, get_code_labels]
    refine numRange_congr (fun i => ?_) (numRange_union (num_labels_one x n h)
      (⟨1, rfl, fun i => Iff.rfl⟩ : numRange (renumber_code_locs n x).1 _ _))
    simp only [UNION, INSERT, EMPTY, or_false]
    constructor
    · rintro (rfl | h)
      · exact Or.inr ⟨0, by omega, rfl⟩
      · exact Or.inl h
    · rintro (h | ⟨k, hk, rfl⟩)
      · exact Or.inr h
      · exact Or.inl (by omega)
  | Letrec t l w fs x =>
    have h : get_code_labels x = EMPTY ∧ labUnion (fs.map Prod.snd) = EMPTY := by
      cases l <;> simp only [get_code_labels, union_empty_iff, labUnion_funs] at h <;> exact ⟨h.1.2, h.2⟩
    have hsecond := number_funs_second fs n
    rw [number_fs_list] at hsecond
    simp only [renumber_code_locs, get_code_labels, number_fs_list, labUnion_funs]
    rw [show (ZIP (fs.map Prod.fst, (renumber_code_locs_list n (fs.map Prod.snd)).2)).map Prod.snd =
      (renumber_code_locs_list n (fs.map Prod.snd)).2 from hsecond]
    have hyl : (renumber_code_locs_list n (fs.map Prod.snd)).2.length = fs.length := by
      rw [number_length, List.length_map]
    rw [LENGTH, num_zip_length fs _ hyl, hyl]
    refine numRange_congr (fun i => ?_) (numRange_union
      (numRange_union (num_labels_list (fs.map Prod.snd) n h.2)
        (⟨fs.length, rfl, fun i => Iff.rfl⟩ :
          numRange (renumber_code_locs_list n (fs.map Prod.snd)).1 _ _))
      (num_labels_one x _ h.1))
    simp only [UNION, IMAGE, count]
    constructor
    · rintro ((⟨k, rfl, hk⟩ | h) | h)
      · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    · rintro ((h | ⟨k, hk, rfl⟩) | h)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨k, rfl, hk⟩)
      · exact Or.inl (Or.inr h)
termination_by sizeOf e
decreasing_by
  all_goals simp_all
  all_goals try omega
  all_goals
    have hs := number_map_size fs
    omega

theorem num_labels_list (es : List exp) (n : Nat) (h : labUnion es = EMPTY) :
    numRange n (renumber_code_locs_list n es).1 (labUnion (renumber_code_locs_list n es).2) := by
  cases es with
  | nil => simp only [renumber_code_locs_list, labUnion_nil]; exact numRange_empty n
  | cons x xs =>
    rw [labUnion_cons, union_empty_iff] at h
    simp only [renumber_code_locs_list, labUnion_cons]
    exact numRange_union (num_labels_one x _ h.1) (num_labels_list xs _ h.2)
termination_by sizeOf es
end

theorem numRange_eq {n n' : Nat} {S : set Nat} (h : numRange n n' S) :
    S = fun m => ∃ k, n + 2 * k = m ∧ n + 2 * k < n' := by
  obtain ⟨j, rfl, h⟩ := h
  funext i
  apply propext
  rw [h]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, rfl, by omega⟩
  · rintro ⟨k, rfl, hk⟩; exact ⟨k, by omega, rfl⟩

end numberSim
end Aux.M10PartB

namespace clos_numberProof
open HOL closLang closSem closProps backend_common backendProps clos_number
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)
set_option maxHeartbeats 4000000

/- HOL4: (!tmp xs env (s1:(num#'c,'ffi) closSem$state) env' t1 res s2 n.
     tmp = (xs,env,s1) ∧
     (evaluate (xs,env,s1) = (res,s2)) /\ res <> Rerr (Rabort Rtype_error) ⇒
     ¬contains_App_SOME s1.max_app xs ∧
     LIST_REL (v_rel s1.max_app) env env' ∧
     state_rel s1 t1 ==>
     ?res' t2.
        (evaluate (SND(renumber_code_locs_list n xs),env',t1) = (res',t2)) /\
        result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res res' /\
        state_rel s2 t2) ∧
   (!loc f args (s:(num#'c,'ffi) closSem$state) res s2 f' args' t1.
       evaluate_app loc f args s = (res,s2) /\ res <> Rerr (Rabort Rtype_error) ⇒
       v_rel s.max_app f f' ∧
       loc = NONE ∧
       LIST_REL (v_rel s.max_app) args args' ∧
       state_rel s t1
       ⇒
       ?res' t2.
          (evaluate_app loc f' args' t1 = (res',t2)) /\
          result_rel (LIST_REL (v_rel s.max_app)) (v_rel s.max_app) res res' /\
          state_rel s2 t2) -/
theorem renumber_code_locs_correct {κ φ : Type} :
    (∀ tmp xs env (s1: state (Nat × κ) φ) env' t1 res s2 n,
       tmp = (xs, env, s1) ∧
       (evaluate (xs, env, s1) = (res, s2)) ∧ res ≠ Rerr (Rabort Rtype_error) →
       ¬contains_App_SOME s1.max_app xs ∧
       LIST_REL (v_rel s1.max_app) env env' ∧
       state_rel s1 t1 →
       ∃ res' t2,
          (evaluate (Prod.snd (renumber_code_locs_list n xs), env', t1) = (res', t2)) ∧
          result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res res' ∧
          state_rel s2 t2) ∧
     (∀ loc f args (s: state (Nat × κ) φ) res s2 f' args' t1,
         evaluate_app loc f args s = (res, s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
         v_rel s.max_app f f' ∧
         loc = none ∧
         LIST_REL (v_rel s.max_app) args args' ∧
         state_rel s t1
         →
         ∃ res' t2,
            (evaluate_app loc f' args' t1 = (res', t2)) ∧
            result_rel (LIST_REL (v_rel s.max_app)) (v_rel s.max_app) res res' ∧
            state_rel s2 t2) := by
  constructor
  · rintro tmp xs env s1 env' t1 res s2 n ⟨_, he, hne⟩ ⟨hc, hv, hs⟩
    have h := (_root_.Aux.M10PartB.num_sim s1.max_app).1 xs env s1 n env' t1 hc hv ⟨rfl, hs⟩
    rw [he] at h
    have hh := _root_.Aux.M10PartB.okR_result h hne
    exact ⟨_, _, rfl, hh.1, hh.2.2⟩
  · rintro l f args s res s2 f' args' t1 ⟨he, hne⟩ ⟨hf, hl, hv, hs⟩
    have h := (_root_.Aux.M10PartB.num_sim s.max_app).2 l f args s f' args' t1 hl hf hv ⟨rfl, hs⟩
    rw [he] at h
    have hh := _root_.Aux.M10PartB.okR_result h hne
    exact ⟨_, _, rfl, hh.1, hh.2.2⟩

/- HOL4: (∀n es. every_Fn_SOME (SND (renumber_code_locs_list n es))) ∧
   (∀n e. every_Fn_SOME [SND (renumber_code_locs n e)]) -/
theorem renumber_code_locs_every_Fn_SOME :
    (∀ n es, every_Fn_SOME (Prod.snd (renumber_code_locs_list n es))) ∧
     (∀ n e, every_Fn_SOME [Prod.snd (renumber_code_locs n e)]) := by
  exact ⟨fun n es => _root_.Aux.M10PartB.number_some_list es n,
    fun n e => _root_.Aux.M10PartB.number_some_one e n⟩

/- HOL4: (∀n es. every_Fn_vs_NONE (SND (renumber_code_locs_list n es)) ⇔
           every_Fn_vs_NONE es) ∧
   (∀n e. every_Fn_vs_NONE [SND (renumber_code_locs n e)] ⇔
          every_Fn_vs_NONE [e]) -/
theorem renumber_code_locs_every_Fn_vs_NONE :
    (∀ n es, every_Fn_vs_NONE (Prod.snd (renumber_code_locs_list n es)) ↔
             every_Fn_vs_NONE es) ∧
     (∀ n e, every_Fn_vs_NONE [Prod.snd (renumber_code_locs n e)] ↔
            every_Fn_vs_NONE [e]) := by
  exact ⟨fun n es => _root_.Aux.M10PartB.number_none_list es n,
    fun n e => _root_.Aux.M10PartB.number_none_one e n⟩

/- HOL4: (∀n es. EVEN n ⇒ EVEN (FST (renumber_code_locs_list n es)) ∧ EVERY EVEN (code_locs (SND (renumber_code_locs_list n es)))) ∧
   (∀n e. EVEN n ⇒ EVEN (FST (renumber_code_locs n e)) ∧ EVERY EVEN (code_locs [SND (renumber_code_locs n e)])) -/
theorem renumber_code_locs_EVEN :
    (∀ n es, EVEN n → EVEN (Prod.fst (renumber_code_locs_list n es)) ∧ EVERY EVEN (code_locs (Prod.snd (renumber_code_locs_list n es)))) ∧
     (∀ n e, EVEN n → EVEN (Prod.fst (renumber_code_locs n e)) ∧ EVERY EVEN (code_locs [Prod.snd (renumber_code_locs n e)])) := by
  constructor
  · intro n es h
    exact ⟨_root_.Aux.M10PartB.number_even_list es n h, _root_.Aux.M10PartB.number_locs_even_list es n h⟩
  · intro n e h
    exact ⟨_root_.Aux.M10PartB.number_even_one e n h, _root_.Aux.M10PartB.number_locs_even_one e n h⟩

/- HOL4: (∀loc es n es'.
      renumber_code_locs_list loc es = (n,es') ⇒
      elist_globals es' = elist_globals es) ∧
   (∀loc e n e'.
      renumber_code_locs loc e = (n, e') ⇒
      set_globals e' = set_globals e) -/
theorem renumber_code_locs_elist_globals :
    (∀ loc es n es',
        renumber_code_locs_list loc es = (n, es') →
        elist_globals es' = elist_globals es) ∧
     (∀ loc e n e',
        renumber_code_locs loc e = (n, e') →
        set_globals e' = set_globals e) := by
  constructor
  · intro loc es n es' h
    simpa only [h] using _root_.Aux.M10PartB.number_globals_list es loc
  · intro loc e n e' h
    simpa only [h] using _root_.Aux.M10PartB.number_globals_one e loc

/- HOL4: (∀loc es n es'.
      renumber_code_locs_list loc es = (n,es') ∧ EVERY esgc_free es ⇒
      EVERY esgc_free es') ∧
   (∀loc e n e'.
      renumber_code_locs loc e = (n,e') ∧ esgc_free e ⇒ esgc_free e') -/
theorem renumber_code_locs_esgc_free :
    (∀ loc es n es',
        renumber_code_locs_list loc es = (n, es') ∧ EVERY esgc_free es →
        EVERY esgc_free es') ∧
     (∀ loc e n e',
        renumber_code_locs loc e = (n, e') ∧ esgc_free e → esgc_free e') := by
  constructor
  · intro loc es n es' ⟨h, he⟩
    have hh := (_root_.Aux.M10PartB.number_esgc_list es loc).mpr
      (by simpa only [_root_.Aux.M10PartB.number_every_mem] using he)
    simpa only [h, ← _root_.Aux.M10PartB.number_every_mem] using hh
  · intro loc e n e' ⟨h, he⟩
    simpa only [h] using (_root_.Aux.M10PartB.number_esgc_one e loc).mpr he

/- HOL4: (∀loc es n es'.
      renumber_code_locs_list loc es = (n,es') ∧ EVERY (obeys_max_app m) es ⇒
      EVERY (obeys_max_app m) es') ∧
   (∀loc e n e'.
      renumber_code_locs loc e = (n,e') ∧ obeys_max_app m e ⇒ obeys_max_app m e') -/
theorem renumber_code_locs_obeys_max_app :
    ∀ m,
    (∀ loc es n es',
        renumber_code_locs_list loc es = (n, es') ∧ EVERY (obeys_max_app m) es →
        EVERY (obeys_max_app m) es') ∧
     (∀ loc e n e',
        renumber_code_locs loc e = (n, e') ∧ obeys_max_app m e → obeys_max_app m e') := by
  intro m
  constructor
  · intro loc es n es' ⟨h, he⟩
    have hh := (_root_.Aux.M10PartB.number_maxapp_list es loc m).mpr
      (by simpa only [_root_.Aux.M10PartB.number_every_mem] using he)
    simpa only [h, ← _root_.Aux.M10PartB.number_every_mem] using hh
  · intro loc e n e' ⟨h, he⟩
    simpa only [h] using (_root_.Aux.M10PartB.number_maxapp_one e loc m).mpr he

/- HOL4: (∀loc es n es'.
      renumber_code_locs_list loc es = (n,es') ∧ EVERY no_Labels es ⇒
      EVERY no_Labels es') ∧
   (∀loc e n e'.
      renumber_code_locs loc e = (n,e') ∧ no_Labels e ⇒ no_Labels e') -/
theorem renumber_code_locs_no_Labels :
    (∀ loc es n es',
        renumber_code_locs_list loc es = (n, es') ∧ EVERY no_Labels es →
        EVERY no_Labels es') ∧
     (∀ loc e n e',
        renumber_code_locs loc e = (n, e') ∧ no_Labels e → no_Labels e') := by
  constructor
  · intro loc es n es' ⟨h, he⟩
    have hh := (_root_.Aux.M10PartB.number_labels_list es loc).mpr
      (by simpa only [_root_.Aux.M10PartB.number_every_mem] using he)
    simpa only [h, ← _root_.Aux.M10PartB.number_every_mem] using hh
  · intro loc e n e' ⟨h, he⟩
    simpa only [h] using (_root_.Aux.M10PartB.number_labels_one e loc).mpr he

/- HOL4: (renumber_code_locs_list n es = (n',es') ∧ EVEN n ⇒ EVEN n') ∧
   (renumber_code_locs n e = (n',e') ∧ EVEN n ⇒ EVEN n') -/
theorem renumber_code_locs_imp_EVEN :
    ∀ n es n' es' e e',
    (renumber_code_locs_list n es = (n', es') ∧ EVEN n → EVEN n') ∧
     (renumber_code_locs n e = (n', e') ∧ EVEN n → EVEN n') := by
  intro n es n' es' e e'
  constructor
  · rintro ⟨h, he⟩
    simpa only [h] using _root_.Aux.M10PartB.number_even_list es n he
  · rintro ⟨h, he⟩
    simpa only [h] using _root_.Aux.M10PartB.number_even_one e n he

/- HOL4: (∀n es n' es'. renumber_code_locs_list n es = (n',es') ∧ EVERY ((=){}) (MAP get_code_labels es) ∧ EVEN n ⇒
      BIGUNION (set (MAP get_code_labels es')) = { n + 2 * k | k | n + 2 * k < n' }) ∧
   (∀n e n' e'. renumber_code_locs n e = (n',e') ∧ get_code_labels e = {} ∧ EVEN n ⇒
     get_code_labels e' = { n + 2 * k | k | n + 2 * k < n' }) -/
theorem renumber_code_locs_get_code_labels :
    (∀ n es n' es', renumber_code_locs_list n es = (n', es') ∧ EVERY (fun s => EMPTY = s) (MAP get_code_labels es) ∧ EVEN n →
        BIGUNION (LIST_TO_SET (MAP get_code_labels es')) = (fun m => ∃ k, n + 2 * k = m ∧ n + 2 * k < n')) ∧
     (∀ n e n' e', renumber_code_locs n e = (n', e') ∧ get_code_labels e = EMPTY ∧ EVEN n →
       get_code_labels e' = (fun m => ∃ k, n + 2 * k = m ∧ n + 2 * k < n')) := by
  constructor
  · rintro n es n' es' ⟨h, he, _⟩
    have hh := _root_.Aux.M10PartB.num_labels_list es n (by
      clear h
      induction es with
      | nil => exact _root_.Aux.M10PartB.labUnion_nil
      | cons x xs ih =>
        rw [_root_.Aux.M10PartB.labUnion_cons, _root_.Aux.M10PartB.union_empty_iff]
        exact ⟨he.1.symm, ih he.2⟩)
    rw [h] at hh
    exact _root_.Aux.M10PartB.numRange_eq hh
  · rintro n e n' e' ⟨h, he, _⟩
    have hh := _root_.Aux.M10PartB.num_labels_one e n he
    rw [h] at hh
    exact _root_.Aux.M10PartB.numRange_eq hh

/- HOL4: (!k xs n ys. renumber_code_locs_list k xs = (n,ys) ==> any_dests ys = ∅) /\
    (!k x n y. renumber_code_locs k x = (n,y) ==> any_dests [y] = ∅) -/
theorem renumber_code_locs_any_dests :
    (∀ k xs n ys, renumber_code_locs_list k xs = (n, ys) → any_dests ys = EMPTY) ∧
      (∀ k x n y, renumber_code_locs k x = (n, y) → any_dests [y] = EMPTY) := by
  constructor
  · intro k xs n ys h
    simpa only [h] using _root_.Aux.M10PartB.number_dests_list xs k
  · intro k x n y h
    simpa only [h] using _root_.Aux.M10PartB.number_dests_one x k

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY co
     (state_cc (ignore_table compile_inc) cc) pe xs <> Fail ==>
   ¬contains_App_SOME max_app xs /\
   (∀n.
      SND (SND (co n)) = [] ∧
      ¬contains_App_SOME max_app (FST (SND (co n)))) ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (state_co (ignore_table compile_inc) co) cc pe
        (SND (renumber_code_locs_list n xs)) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (state_cc (ignore_table compile_inc) cc) pe xs -/
theorem semantics_number {κ φ : Type} :
    ∀ (io : ffi_state φ) max_app (co : clos_co (Nat × κ)) cc pe xs n,
    semantics io max_app FEMPTY co
       (state_cc (ignore_table compile_inc) cc) pe xs ≠ Fail →
     ¬contains_App_SOME max_app xs ∧
     (∀ n,
        Prod.snd (Prod.snd (co n)) = [] ∧
        ¬contains_App_SOME max_app (Prod.fst (Prod.snd (co n)))) →
     semantics io max_app FEMPTY
       (state_co (ignore_table compile_inc) co) cc pe
          (Prod.snd (renumber_code_locs_list n xs)) =
     semantics io max_app FEMPTY
       co (state_cc (ignore_table compile_inc) cc) pe xs := by
  intro io max_app co cc pe xs n hn ⟨hx, hc⟩
  apply IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_, hn⟩ True.intro
  intro k res1 s2 ⟨he, hne, _⟩
  obtain ⟨res2, t2, h1, h2, h3⟩ := renumber_code_locs_correct.1 _ xs [] _ []
    (initial_state io max_app FEMPTY (state_co (ignore_table compile_inc) co) cc pe k) res1 s2 n
    ⟨rfl, he, hne.resolve_left id⟩ ⟨hx, True.intro, ⟨rfl, rfl, rfl, rfl, rfl,
      _root_.Aux.M10PartB.fmap_rel_empty _, True.intro, hc, rfl, rfl, rfl⟩⟩
  exact ⟨0, res2, t2, h1, _root_.Aux.M10PartB.result_rel_weaken (fun _ _ _ => True.intro)
    (fun _ _ _ => True.intro) h2, h3.2.1⟩

end clos_numberProof
