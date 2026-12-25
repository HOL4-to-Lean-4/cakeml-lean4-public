import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosFvs
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Aux.M10PartB.ListRelations
import CakeML.Aux.M10PartB.EvalSteps

open Classical
noncomputable section
namespace clos_fvsProof
open HOL closLang closSem closProps backend_common backendProps
set_option maxHeartbeats 4000000

/- HOL4: Definition code_rel_def:
  code_rel fvs e1 e2 <=>
    e2 = remove_fvs fvs e1 -/
def code_rel (k : Nat) (x y : List exp) := y = clos_fvs.remove_fvs k x
/- HOL4: Definition f_rel_def:
  f_rel fvs (a1, e1) (a2, e2) <=>
     a1 = a2 /\ code_rel (a1+fvs) [e1] [e2] -/
def f_rel (k : Nat) (x y : Nat × exp) :=
  x.1 = y.1 ∧ code_rel (x.1+k) [x.2] [y.2]
mutual
/- HOL4: Inductive v_rel:
  (!i. v_rel (Number i) (Number i)) /\
  (!w. v_rel (Word64 w) (Word64 w)) /\
  (!w. v_rel (ByteVector w) (ByteVector w)) /\
  (!n b. v_rel (RefPtr b n) (RefPtr b n)) /\
  (!tag xs ys.
     LIST_REL v_rel xs ys ==>
       v_rel (Block tag xs) (Block tag ys)) /\
  (!loc args1 args2 env1 env2 num_args e1 e2.
     LIST_REL v_rel env1 env2 /\
     LIST_REL v_rel args1 args2 /\
     code_rel (LENGTH env1 + num_args) [e1] [e2] ==>
       v_rel (Closure loc args1 env1 num_args e1) (Closure loc args2 env2 num_args e2)) /\
  (!loc args1 args2 env1 env2 k.
     LIST_REL v_rel env1 env2 /\
     LIST_REL v_rel args1 args2 /\
     LIST_REL (f_rel (LENGTH env1 + LENGTH funs1)) funs1 funs2 ==>
       v_rel (Recclosure loc args1 env1 funs1 k) (Recclosure loc args2 env2 funs2 k)) -/
inductive v_rel  : v → v → Prop where
  | num (i) : v_rel (.Number i) (.Number i)
  | word (w) : v_rel (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs xs ys → v_rel (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel (.RefPtr b n) (.RefPtr b n)
  | closure {xs ys es fs x y} (p n) :
      Aux.vs es fs → Aux.vs xs ys → code_rel (es.length+n) [x] [y] →
      v_rel (.Closure p xs es n x) (.Closure p ys fs n y)
  | recclosure {xs ys es fs} {u w : List (Nat × exp)} (p i) :
      Aux.vs es fs → Aux.vs xs ys → LIST_REL (f_rel (es.length+u.length)) u w →
      v_rel (.Recclosure p xs es u i) (.Recclosure p ys fs w i)
/- HOL4: LIST_REL (v_rel) -/
inductive Aux.vs  : List v → List v → Prop where
  | nil : Aux.vs [] []
  | cons {x y xs ys} : v_rel x y → Aux.vs xs ys → Aux.vs (x::xs) (y::ys)
end
/- HOL4: Inductive ref_rel:
  (!bs. ref_rel (ByteArray bs) (ByteArray bs)) /\
  (!xs ys.
    LIST_REL v_rel xs ys ==>
    ref_rel (ValueArray xs) (ValueArray ys)) /\
  (!m v w.
    v_rel v w ==>
    ref_rel (Thunk m v) (Thunk m w)) -/
inductive ref_rel  : ref v → ref v → Prop where
  | bytes (bs) : ref_rel (.ByteArray bs) (.ByteArray bs)
  | array {xs ys} : LIST_REL (v_rel) xs ys → ref_rel (.ValueArray xs) (.ValueArray ys)
  | thunk {x y} (m) : v_rel x y → ref_rel (.Thunk m x) (.Thunk m y)
/- HOL4: Definition state_rel_def:
  state_rel (s:('c, 'ffi) closSem$state) (t:('c, 'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) /\
    s.code = FEMPTY /\ t.code = FEMPTY /\
    t.max_app = s.max_app /\ 1 <= s.max_app /\
    t.clock = s.clock /\
    t.ffi = s.ffi /\
    LIST_REL (OPTREL v_rel) s.globals t.globals /\
    fmap_rel ref_rel s.refs t.refs /\
    s.compile = pure_cc compile_inc t.compile /\
    t.compile_oracle = pure_co compile_inc o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s t : state κ φ) :=
  (∀ n, (s.compile_oracle n).2.2 = []) ∧ s.code = FEMPTY ∧ t.code = FEMPTY ∧
  t.max_app = s.max_app ∧ 1 ≤ s.max_app ∧ t.clock = s.clock ∧ t.ffi = s.ffi ∧
  LIST_REL (OPTREL v_rel) s.globals t.globals ∧ fmap_rel ref_rel s.refs t.refs ∧
  s.compile = pure_cc clos_fvs.compile_inc t.compile ∧
  t.compile_oracle = pure_co clos_fvs.compile_inc ∘ s.compile_oracle ∧ t.ptr_eq_oracle = s.ptr_eq_oracle

open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)
open clos_fvs

end clos_fvsProof

namespace Aux.M10PartB
open HOL closLang closProps clos_fvs

theorem fvs_vs_iff (xs ys : List closSem.v) :
    clos_fvsProof.Aux.vs xs ys ↔ LIST_REL clos_fvsProof.v_rel xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; trivial
    · cases ys <;> simp [LIST_REL]
      exact .nil
  | cons x xs ih =>
    constructor
    · intro h; cases h
      rename_i h ht
      exact ⟨h, (ih _).mp ht⟩
    · cases ys with
      | nil => simp [LIST_REL]
      | cons y ys =>
        intro h
        exact .cons h.1 ((ih _).mpr h.2)

theorem fvs_simple_val_rel : simple_val_rel clos_fvsProof.v_rel := by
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
      exact ⟨xs, rfl, (fvs_vs_iff xs p).mp hs⟩
    · rintro ⟨xs, rfl, hs⟩
      exact .block n ((fvs_vs_iff xs p).mpr hs)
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

theorem fvs_funs_length (fs : List (Nat × exp)) (m n : Nat) :
    (remove_fvs_let m n fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f; simp [remove_fvs_let, ih]

mutual
theorem fvs_globals_one (e : exp) (n : Nat) :
    set_globals (remove_fvs_sing n e) = set_globals e := by
  cases e with
  | Var t v =>
    simp only [remove_fvs_sing]
    split
    · rfl
    · simp only [set_globals, elist_globals, op_gbag]
      rfl
  | If t x y z => simp only [remove_fvs_sing, set_globals, fvs_globals_one x, fvs_globals_one y, fvs_globals_one z]
  | Let t xs x => simp only [remove_fvs_sing, set_globals, fvs_globals_one x, fvs_globals_list xs]
  | Raise t x => simp only [remove_fvs_sing, set_globals, fvs_globals_one x]
  | Tick t x => simp only [remove_fvs_sing, set_globals, fvs_globals_one x]
  | Handle t x y => simp only [remove_fvs_sing, set_globals, fvs_globals_one x, fvs_globals_one y]
  | Op t o xs => simp only [remove_fvs_sing, set_globals, fvs_globals_list xs]
  | Call t k l xs => simp only [remove_fvs_sing, set_globals, fvs_globals_list xs]
  | App t l x xs => simp only [remove_fvs_sing, set_globals, fvs_globals_one x, fvs_globals_list xs]
  | Fn t l w a x => simp only [remove_fvs_sing, set_globals, fvs_globals_one x]
  | Letrec t l w fs x => simp only [remove_fvs_sing, set_globals, fvs_globals_one x, fvs_globals_funs fs]
termination_by sizeOf e

theorem fvs_globals_list (es : List exp) (n : Nat) :
    elist_globals (remove_fvs_list n es) = elist_globals es := by
  cases es with
  | nil => rfl
  | cons x xs => simp only [remove_fvs_list, elist_globals, fvs_globals_one x, fvs_globals_list xs]
termination_by sizeOf es

theorem fvs_globals_funs (fs : List (Nat × exp)) (m n : Nat) :
    elist_globals (MAP Prod.snd (remove_fvs_let m n fs)) = elist_globals (MAP Prod.snd fs) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | mk a x => simp only [remove_fvs_let, MAP, List.map_cons, Prod.snd, elist_globals, fvs_globals_one x, fvs_globals_funs fs]
termination_by sizeOf fs
end

mutual
theorem fvs_esgc_one (e : exp) (n : Nat) :
    esgc_free (remove_fvs_sing n e) ↔ esgc_free e := by
  cases e with
  | Var t v => simp only [remove_fvs_sing]; split <;> simp [esgc_free]
  | If t x y z => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x, fvs_esgc_one y, fvs_esgc_one z]
  | Let t xs x => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x, fvs_esgc_list xs]
  | Raise t x => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x]
  | Tick t x => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x]
  | Handle t x y => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x, fvs_esgc_one y]
  | Op t o xs => simp only [remove_fvs_sing, esgc_free, fvs_esgc_list xs]
  | Call t k l xs => simp only [remove_fvs_sing, esgc_free, fvs_esgc_list xs]
  | App t l x xs => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x, fvs_esgc_list xs]
  | Fn t l w a x => simp only [remove_fvs_sing, esgc_free, fvs_globals_one x]
  | Letrec t l w fs x => simp only [remove_fvs_sing, esgc_free, fvs_esgc_one x, fvs_globals_funs fs]
termination_by sizeOf e

theorem fvs_esgc_list (es : List exp) (n : Nat) :
    (∀ x ∈ remove_fvs_list n es, esgc_free x) ↔ ∀ x ∈ es, esgc_free x := by
  cases es with
  | nil => simp [remove_fvs_list]
  | cons x xs => simp only [remove_fvs_list, List.forall_mem_cons, fvs_esgc_one x, fvs_esgc_list xs]
termination_by sizeOf es
end

theorem fvs_remove_list (n : Nat) (xs : List exp) :
    remove_fvs n xs = remove_fvs_list n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases xs <;> simp_all [remove_fvs, remove_fvs_list]

theorem fvs_list_length (xs : List exp) (n : Nat) :
    (remove_fvs_list n xs).length = xs.length := by
  induction xs <;> simp_all [remove_fvs_list]

mutual
theorem fvs_bound_one (e : exp) (n : Nat) (h : every_Fn_vs_NONE [e]) :
    ∀ i, fv i [remove_fvs_sing n e] → i < n := by
  cases e <;> simp only [remove_fvs_sing, fv, every_Fn_vs_NONE] at h ⊢
  case Var t v =>
    split
    · intro i hi; simp only [fv] at hi; omega
    · simp only [fv, false_implies, implies_true]
  case If t x y z =>
    intro i hi
    rcases hi with hx | hy | hz
    · exact fvs_bound_one x n h.1 i hx
    · exact fvs_bound_one y n h.2.1 i hy
    · exact fvs_bound_one z n h.2.2 i hz
  case Let t xs x =>
    intro i hi
    rcases hi with hs | hx
    · exact fvs_bound_list xs n h.2 i hs
    · have hh := fvs_bound_one x (n+(remove_fvs_list n xs).length) h.1 _ hx
      simp only [LENGTH] at hh
      omega
  case Raise t x => exact fvs_bound_one x n h
  case Tick t x => exact fvs_bound_one x n h
  case Handle t x y =>
    intro i hi
    rcases hi with hx | hy
    · exact fvs_bound_one x n h.1 i hx
    · have hh := fvs_bound_one y (n+1) h.2 _ hy
      omega
  case Op t o xs => exact fvs_bound_list xs n h
  case Call t k l xs => exact fvs_bound_list xs n h
  case App t l x xs =>
    intro i hi
    rcases hi with hx | hs
    · exact fvs_bound_one x n h.1 i hx
    · exact fvs_bound_list xs n h.2 i hs
  case Fn t l w a x =>
    cases w with
    | some vs => simp [every_Fn_vs_NONE, IS_NONE] at h
    | none =>
      intro i hi
      have hh := fvs_bound_one x (a+n) h.2 (i+a) hi
      omega
  case Letrec t l w fs x =>
    cases w with
    | some vs => simp [every_Fn_vs_NONE, IS_NONE] at h
    | none =>
      intro i hi
      simp only [remove_fvs_sing, fv, LENGTH, fvs_funs_length, Option.map_none, Option.getD_none] at hi
      rcases hi with ⟨p, hp, hv⟩ | hx
      · have hh := fvs_bound_funs fs fs.length n h.2.1 p hp _ hv
        omega
      · have hh := fvs_bound_one x (fs.length+n) h.2.2 _ hx
        omega
termination_by sizeOf e
decreasing_by all_goals subst_vars; hol_decr

theorem fvs_bound_list (es : List exp) (n : Nat) (h : every_Fn_vs_NONE es) :
    ∀ i, fv i (remove_fvs_list n es) → i < n := by
  cases es with
  | nil => simp [remove_fvs_list, fv]
  | cons x xs =>
    cases xs with
    | nil => exact fvs_bound_one x n h
    | cons y ys =>
      simp only [remove_fvs_list, fv, every_Fn_vs_NONE] at h ⊢
      intro i hi
      rcases hi with hx | hs
      · exact fvs_bound_one x n h.1 i hx
      · exact fvs_bound_list (y::ys) n h.2 i hs
termination_by sizeOf es
decreasing_by all_goals subst_vars; hol_decr

theorem fvs_bound_funs (fs : List (Nat × exp)) (m n : Nat)
    (h : every_Fn_vs_NONE (MAP Prod.snd fs)) :
    ∀ p ∈ remove_fvs_let m n fs, ∀ i, fv i [p.2] → i < p.1+m+n := by
  match fs with
  | [] => simp [remove_fvs_let]
  | (a, x)::fs =>
    have hc : every_Fn_vs_NONE [x] ∧ every_Fn_vs_NONE (MAP Prod.snd fs) := by
      cases fs <;> simpa [every_Fn_vs_NONE] using h
    intro p hp i hi
    simp only [remove_fvs_let, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact fvs_bound_one x (a+m+n) hc.1 i hi
    · exact fvs_bound_funs fs m n hc.2 p hp i hi
termination_by sizeOf fs
decreasing_by all_goals subst_vars; hol_decr
end

mutual
theorem fvs_labels_one (e : exp) (n : Nat) :
    no_Labels (remove_fvs_sing n e) ↔ no_Labels e := by
  cases e with
  | Var t v => simp only [remove_fvs_sing]; split <;> simp [no_Labels]
  | If t x y z => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x, fvs_labels_one y, fvs_labels_one z]
  | Let t xs x => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x, fvs_labels_list xs]
  | Raise t x => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x]
  | Tick t x => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x]
  | Handle t x y => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x, fvs_labels_one y]
  | Op t o xs => simp only [remove_fvs_sing, no_Labels, fvs_labels_list xs]
  | Call t a l xs => simp only [remove_fvs_sing, no_Labels, fvs_labels_list xs]
  | App t l x xs => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x, fvs_labels_list xs, LENGTH, fvs_list_length]
  | Fn t l w a x => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x]
  | Letrec t l w fs x => simp only [remove_fvs_sing, no_Labels, fvs_labels_one x, fvs_labels_funs fs]
termination_by sizeOf e

theorem fvs_labels_list (es : List exp) (n : Nat) :
    (∀ x ∈ remove_fvs_list n es, no_Labels x) ↔ ∀ x ∈ es, no_Labels x := by
  cases es with
  | nil => simp [remove_fvs_list]
  | cons x xs => simp only [remove_fvs_list, List.forall_mem_cons, fvs_labels_one x, fvs_labels_list xs]
termination_by sizeOf es

theorem fvs_labels_funs (fs : List (Nat × exp)) (m n : Nat) :
    (∀ f ∈ remove_fvs_let m n fs, no_Labels f.2) ↔ ∀ f ∈ fs, no_Labels f.2 := by
  cases fs with
  | nil => simp [remove_fvs_let]
  | cons f fs =>
    cases f with
    | mk a x => simp only [remove_fvs_let, List.forall_mem_cons, Prod.snd, fvs_labels_one x, fvs_labels_funs fs]
termination_by sizeOf fs
end

mutual
theorem fvs_maxapp_one (e : exp) (n : Nat) (k : Nat) :
    obeys_max_app k (remove_fvs_sing n e) ↔ obeys_max_app k e := by
  cases e with
  | Var t v => simp only [remove_fvs_sing]; split <;> simp [obeys_max_app]
  | If t x y z => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x, fvs_maxapp_one y, fvs_maxapp_one z]
  | Let t xs x => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x, fvs_maxapp_list xs]
  | Raise t x => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x]
  | Tick t x => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x]
  | Handle t x y => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x, fvs_maxapp_one y]
  | Op t o xs => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_list xs]
  | Call t a l xs => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_list xs]
  | App t l x xs => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x, fvs_maxapp_list xs, LENGTH, fvs_list_length]
  | Fn t l w a x => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x]
  | Letrec t l w fs x => simp only [remove_fvs_sing, obeys_max_app, fvs_maxapp_one x, fvs_maxapp_funs fs]
termination_by sizeOf e

theorem fvs_maxapp_list (es : List exp) (n : Nat) (k : Nat) :
    (∀ x ∈ remove_fvs_list n es, obeys_max_app k x) ↔ ∀ x ∈ es, obeys_max_app k x := by
  cases es with
  | nil => simp [remove_fvs_list]
  | cons x xs => simp only [remove_fvs_list, List.forall_mem_cons, fvs_maxapp_one x, fvs_maxapp_list xs]
termination_by sizeOf es

theorem fvs_maxapp_funs (fs : List (Nat × exp)) (m n : Nat) (k : Nat) :
    (∀ f ∈ remove_fvs_let m n fs, obeys_max_app k f.2) ↔ ∀ f ∈ fs, obeys_max_app k f.2 := by
  cases fs with
  | nil => simp [remove_fvs_let]
  | cons f fs =>
    cases f with
    | mk a x => simp only [remove_fvs_let, List.forall_mem_cons, Prod.snd, fvs_maxapp_one x, fvs_maxapp_funs fs]
termination_by sizeOf fs
end
mutual
theorem fvs_some_one (e : exp) (n : Nat) :
    every_Fn_SOME [remove_fvs_sing n e] ↔ every_Fn_SOME [e] := by
  cases e with
  | Var t v => simp only [remove_fvs_sing]; split <;> simp [every_Fn_SOME]
  | If t x y z => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x, fvs_some_one y, fvs_some_one z]
  | Let t xs x => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x, fvs_some_list xs]
  | Raise t x => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x]
  | Tick t x => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x]
  | Handle t x y => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x, fvs_some_one y]
  | Op t o xs => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_list xs]
  | Call t a l xs => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_list xs]
  | App t l x xs => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x, fvs_some_list xs]
  | Fn t l w a x => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x]
  | Letrec t l w fs x => simp only [remove_fvs_sing, every_Fn_SOME, fvs_some_one x, fvs_some_funs fs]
termination_by sizeOf e

theorem fvs_some_list (es : List exp) (n : Nat) :
    every_Fn_SOME (remove_fvs_list n es) ↔ every_Fn_SOME es := by
  cases es with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => exact fvs_some_one x n
    | cons y ys =>
      simp only [remove_fvs_list]
      rw [every_Fn_SOME, every_Fn_SOME]
      exact and_congr (fvs_some_one x n) (fvs_some_list (y::ys) n)
termination_by sizeOf es

theorem fvs_some_funs (fs : List (Nat × exp)) (m n : Nat) :
    every_Fn_SOME (MAP Prod.snd (remove_fvs_let m n fs)) ↔ every_Fn_SOME (MAP Prod.snd fs) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | mk a x =>
      have ih := fvs_some_funs fs m n
      rw [every_Fn_SOME_EVERY, every_Fn_SOME_EVERY] at ih ⊢
      simpa only [remove_fvs_let, MAP, List.map_cons, Prod.snd, EVERY, fvs_some_one x] using and_congr Iff.rfl ih
termination_by sizeOf fs
end

mutual
theorem fvs_none_one (e : exp) (n : Nat) :
    every_Fn_vs_NONE [remove_fvs_sing n e] ↔ every_Fn_vs_NONE [e] := by
  cases e with
  | Var t v => simp only [remove_fvs_sing]; split <;> simp [every_Fn_vs_NONE]
  | If t x y z => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x, fvs_none_one y, fvs_none_one z]
  | Let t xs x => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x, fvs_none_list xs]
  | Raise t x => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x]
  | Tick t x => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x]
  | Handle t x y => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x, fvs_none_one y]
  | Op t o xs => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_list xs]
  | Call t a l xs => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_list xs]
  | App t l x xs => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x, fvs_none_list xs]
  | Fn t l w a x => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x]
  | Letrec t l w fs x => simp only [remove_fvs_sing, every_Fn_vs_NONE, fvs_none_one x, fvs_none_funs fs]
termination_by sizeOf e

theorem fvs_none_list (es : List exp) (n : Nat) :
    every_Fn_vs_NONE (remove_fvs_list n es) ↔ every_Fn_vs_NONE es := by
  cases es with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => exact fvs_none_one x n
    | cons y ys =>
      simp only [remove_fvs_list]
      rw [every_Fn_vs_NONE, every_Fn_vs_NONE]
      exact and_congr (fvs_none_one x n) (fvs_none_list (y::ys) n)
termination_by sizeOf es

theorem fvs_none_funs (fs : List (Nat × exp)) (m n : Nat) :
    every_Fn_vs_NONE (MAP Prod.snd (remove_fvs_let m n fs)) ↔ every_Fn_vs_NONE (MAP Prod.snd fs) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | mk a x =>
      have ih := fvs_none_funs fs m n
      rw [every_Fn_vs_NONE_EVERY, every_Fn_vs_NONE_EVERY] at ih ⊢
      simpa only [remove_fvs_let, MAP, List.map_cons, Prod.snd, EVERY, fvs_none_one x] using and_congr Iff.rfl ih
termination_by sizeOf fs
end
mutual
theorem fvs_getlabels_one (e : exp) (n : Nat) :
    get_code_labels (remove_fvs_sing n e) = get_code_labels e := by
  cases e with
  | Var t v =>
    simp only [remove_fvs_sing]
    split
    · rfl
    · simp only [get_code_labels, assign_get_code_label]
      funext i
      simp [HOL.UNION, HOL.BIGUNION, HOL.LIST_TO_SET, HOL.EMPTY]
  | If t x y z => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x, fvs_getlabels_one y, fvs_getlabels_one z]
  | Let t xs x => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x, fvs_getlabels_list xs]
  | Raise t x => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x]
  | Tick t x => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x]
  | Handle t x y => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x, fvs_getlabels_one y]
  | Op t o xs => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_list xs]
  | Call t a l xs => simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_list xs]
  | App t l x xs => cases l <;> simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x, fvs_getlabels_list xs]
  | Fn t l w a x => cases l <;> simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x]
  | Letrec t l w fs x =>
    cases l <;> simp only [remove_fvs_sing, get_code_labels, fvs_getlabels_one x, fvs_getlabels_funs fs, LENGTH, fvs_funs_length]
termination_by sizeOf e

theorem fvs_getlabels_list (es : List exp) (n : Nat) :
    (remove_fvs_list n es).map get_code_labels = es.map get_code_labels := by
  cases es with
  | nil => rfl
  | cons x xs => simp only [remove_fvs_list, List.map_cons, fvs_getlabels_one x, fvs_getlabels_list xs]
termination_by sizeOf es

theorem fvs_getlabels_funs (fs : List (Nat × exp)) (m n : Nat) :
    (remove_fvs_let m n fs).map (fun p => get_code_labels p.2) = fs.map (fun p => get_code_labels p.2) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | mk a x => simp only [remove_fvs_let, List.map_cons, Prod.snd, fvs_getlabels_one x, fvs_getlabels_funs fs]
termination_by sizeOf fs
end
mutual
theorem fvs_code_one (e : exp) (n : Nat) :
    code_locs [remove_fvs_sing n e] = code_locs [e] := by
  cases e with
  | Var t v => simp only [remove_fvs_sing]; split <;> simp [code_locs]
  | If t x y z => simp only [remove_fvs_sing, code_locs, fvs_code_one x, fvs_code_one y, fvs_code_one z]
  | Let t xs x => simp only [remove_fvs_sing, code_locs, fvs_code_list xs, fvs_code_one x]
  | Raise t x => simp only [remove_fvs_sing, code_locs, fvs_code_one x]
  | Tick t x => simp only [remove_fvs_sing, code_locs, fvs_code_one x]
  | Handle t x y => simp only [remove_fvs_sing, code_locs, fvs_code_one x, fvs_code_one y]
  | Op t o xs => simp only [remove_fvs_sing, code_locs, fvs_code_list xs]
  | Call t k l xs => simp only [remove_fvs_sing, code_locs, fvs_code_list xs]
  | App t l x xs => simp only [remove_fvs_sing, code_locs, fvs_code_one x, fvs_code_list xs]
  | Fn t l w a x => cases l <;> simp only [remove_fvs_sing, code_locs, fvs_code_one x]
  | Letrec t l w fs x =>
    cases l <;> simp only [remove_fvs_sing, code_locs, fvs_code_funs fs, fvs_code_one x,
      LENGTH, fvs_funs_length]
termination_by sizeOf e

theorem fvs_code_list (es : List exp) (n : Nat) :
    code_locs (remove_fvs_list n es) = code_locs es := by
  cases es with
  | nil => rfl
  | cons x xs =>
    rw [remove_fvs_list, code_locs_cons]
    conv => rhs; rw [code_locs_cons]
    rw [fvs_code_one x, fvs_code_list xs]
termination_by sizeOf es

theorem fvs_code_funs (fs : List (Nat × exp)) (m n : Nat) :
    code_locs (MAP Prod.snd (remove_fvs_let m n fs)) = code_locs (MAP Prod.snd fs) := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases f with
    | mk a x =>
      simp only [remove_fvs_let, MAP, List.map_cons, Prod.snd]
      rw [code_locs_cons]
      conv => rhs; rw [code_locs_cons]
      rw [fvs_code_one x, fvs_code_funs fs]
termination_by sizeOf fs
end

theorem fvs_ref_eq : clos_fvsProof.ref_rel = closProps.ref_rel clos_fvsProof.v_rel := by
  funext x y
  apply propext
  constructor
  · intro h
    cases h with
    | bytes bs => rfl
    | array h => exact h
    | thunk m h => exact ⟨rfl, h⟩
  · cases x <;> cases y <;> simp only [closProps.ref_rel]
    all_goals intro h
    all_goals first
      | contradiction
      | (subst_vars; exact .bytes _)
      | exact .array h
      | (rcases h with ⟨rfl, h⟩; exact .thunk _ h)

end Aux.M10PartB

namespace clos_fvsProof
open HOL closLang closSem closProps backend_common backendProps clos_fvs
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)

/- HOL4: !fvs xs. LENGTH (remove_fvs fvs xs) = LENGTH xs -/
theorem LENGTH_remove_fvs :
    ∀ fvs xs, LENGTH (remove_fvs fvs xs) = LENGTH xs := by
  intro fvs xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [remove_fvs] using congrArg Nat.succ ih

/- HOL4: !x. ?y. remove_fvs fvs [x] = [y] -/
theorem remove_fvs_SING :
    ∀ fvs, ∀ x, ∃ y, remove_fvs fvs [x] = [y] := by
  intro fvs x
  exact ⟨remove_fvs_sing fvs x, rfl⟩

/- HOL4: !x. [HD (remove_fvs fvs [x])] = remove_fvs fvs [x] -/
theorem HD_remove_fvs_SING :
    ∀ fvs, ∀ x, [HD (remove_fvs fvs [x])] = remove_fvs fvs [x] := by
  intro fvs x
  change [remove_fvs_sing fvs x] = [remove_fvs_sing fvs x]
  rfl

/- HOL4: EVERY P (remove_fvs fvs [x]) ⇔ P (HD (remove_fvs fvs [x])) -/
theorem EVERY_remove_fvs_SING :
    ∀ P fvs x, EVERY P (remove_fvs fvs [x]) ↔ P (HD (remove_fvs fvs [x])) := by
  intro P fvs x
  obtain ⟨y, hy⟩ := remove_fvs_SING fvs x
  rw [hy]
  simp [EVERY, HD]

/- HOL4: !xs ys. code_rel fvs xs ys ==> LENGTH xs = LENGTH ys -/
theorem code_rel_IMP_LENGTH :
    ∀ fvs, ∀ xs ys, code_rel fvs xs ys → LENGTH xs = LENGTH ys := by
  intro fvs xs ys h
  unfold code_rel at h
  subst ys
  exact (LENGTH_remove_fvs fvs xs).symm

/- HOL4: code_rel fvs (x1::x2::xs) (y1::y2::ys) ==>
      code_rel fvs [x1] [y1] /\ code_rel fvs (x2::xs) (y2::ys) -/
theorem code_rel_CONS_CONS :
    ∀ fvs x1 x2 xs y1 y2 ys,
    code_rel fvs (x1::x2::xs) (y1::y2::ys) →
        code_rel fvs [x1] [y1] ∧ code_rel fvs (x2::xs) (y2::ys) := by
  intro fvs x1 x2 xs y1 y2 ys h
  unfold code_rel at h ⊢
  simp [remove_fvs] at h
  rcases h with ⟨h1, h2⟩
  constructor
  · subst y1
    rfl
  · subst y1
    exact h2

/- HOL4: (v_rel (Number n) x ⇔ x = Number n) ∧ (v_rel (Block n p) x ⇔ ∃ys. x = Block n ys ∧ LIST_REL v_rel p ys) ∧
  (v_rel (Word64 p) x ⇔ x = Word64 p) ∧ (v_rel (ByteVector p) x ⇔ x = ByteVector p) ∧
  (v_rel (RefPtr b p) x ⇔ x = RefPtr b p) ∧
  (v_rel (Closure x1 x2 x3 x4 x5) x ⇔
   ∃args2 env2 e2.
     x = Closure x1 args2 env2 x4 e2 ∧ LIST_REL v_rel x3 env2 ∧ LIST_REL v_rel x2 args2 ∧
     code_rel (LENGTH x3 + x4) [x5] [e2]) ∧
  (v_rel (Recclosure y1 y2 y3 y4 y5) x ⇔
   ∃funs2 args2 env2.
     x = Recclosure y1 args2 env2 funs2 y5 ∧ LIST_REL v_rel y3 env2 ∧ LIST_REL v_rel y2 args2 ∧
     LIST_REL (f_rel (LENGTH y3 + LENGTH y4)) y4 funs2) ∧ (v_rel (Boolv b) x ⇔ x = Boolv b) ∧ (v_rel Unit x ⇔ x = Unit) -/
theorem v_rel_simps :
    ∀ n x tag vs w bs b r x1 x2 x3 x4 x5 y1 y2 y3 y4 y5,
    (v_rel (Number n) x ↔ x = Number n) ∧ (v_rel (Block tag vs) x ↔ ∃ ys, x = Block tag ys ∧ LIST_REL v_rel vs ys) ∧
    (v_rel (Word64 w) x ↔ x = Word64 w) ∧ (v_rel (ByteVector bs) x ↔ x = ByteVector bs) ∧
    (v_rel (RefPtr b r) x ↔ x = RefPtr b r) ∧
    (v_rel (Closure x1 x2 x3 x4 x5) x ↔
     ∃ args2 env2 e2,
       x = Closure x1 args2 env2 x4 e2 ∧ LIST_REL v_rel x3 env2 ∧ LIST_REL v_rel x2 args2 ∧
       code_rel (LENGTH x3 + x4) [x5] [e2]) ∧
    (v_rel (Recclosure y1 y2 y3 y4 y5) x ↔
     ∃ funs2 args2 env2,
       x = Recclosure y1 args2 env2 funs2 y5 ∧ LIST_REL v_rel y3 env2 ∧ LIST_REL v_rel y2 args2 ∧
       LIST_REL (f_rel (LENGTH y3 + LENGTH y4)) y4 funs2) ∧ (v_rel (Boolv b) x ↔ x = Boolv b) ∧ (v_rel closSem.Unit x ↔ x = closSem.Unit) := by
  intro n x tag vs w bs b r x1 x2 x3 x4 x5 y1 y2 y3 y4 y5
  have empty (t : Nat) : v_rel (Block t []) x ↔ x = Block t [] := by
    constructor
    · intro h
      cases h
      rename_i ys hs
      cases hs
      rfl
    · rintro rfl
      exact .block t .nil
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .num n
  · constructor
    · intro h
      cases h
      rename_i ys hs
      exact ⟨ys, rfl, (_root_.Aux.M10PartB.fvs_vs_iff vs ys).mp hs⟩
    · rintro ⟨ys, rfl, hs⟩
      exact .block tag ((_root_.Aux.M10PartB.fvs_vs_iff vs ys).mpr hs)
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .word w
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .bytes bs
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .ptr b r
  · constructor
    · intro h
      cases h
      rename_i args env body ha he hc
      exact ⟨args, env, body, rfl, (_root_.Aux.M10PartB.fvs_vs_iff _ _).mp he,
        (_root_.Aux.M10PartB.fvs_vs_iff _ _).mp ha, hc⟩
    · rintro ⟨args, env, body, rfl, he, ha, hc⟩
      exact .closure x1 x4 ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mpr he)
        ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mpr ha) hc
  · constructor
    · intro h
      cases h
      rename_i args env funs ha he hf
      exact ⟨funs, args, env, rfl, (_root_.Aux.M10PartB.fvs_vs_iff _ _).mp he,
        (_root_.Aux.M10PartB.fvs_vs_iff _ _).mp ha, hf⟩
    · rintro ⟨funs, args, env, rfl, he, ha, hf⟩
      exact .recclosure y1 y5 ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mpr he)
        ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mpr ha) hf
  · unfold Boolv
    split <;> exact empty _
  · exact empty _

/- HOL4: v_rel x y ==> v_to_mlstring y = v_to_mlstring x -/
theorem v_rel_IMP_v_to_mlstring :
    ∀ x y, v_rel x y → v_to_mlstring y = v_to_mlstring x := by
  intro x y h
  cases h <;> rfl

/- HOL4: !x y.
      v_rel x y ==>
      !ns. (v_to_list x = SOME (MAP Word64 ns)) <=>
           (v_to_list y = SOME (MAP Word64 ns)) -/
theorem v_rel_IMP_v_to_words_lemma :
    ∀ x y,
        v_rel x y →
        ∀ ns, (v_to_list x = some (MAP Word64 ns)) ↔
             (v_to_list y = some (MAP Word64 ns)) := by
  intro x y h ns
  apply _root_.Aux.M9PartB.mapLiteral _root_.Aux.M10PartB.fvs_simple_val_rel Word64
    (fun z w => _root_.Aux.M10PartB.fvs_simple_val_rel.2.2.1 z w) ?_ x y h ns
  intro z w
  constructor
  · intro hw
    cases hw
    rfl
  · rintro rfl
    exact .word w

/- HOL4: v_rel x y ==> v_to_words y = v_to_words x -/
theorem v_rel_IMP_v_to_words :
    ∀ x y, v_rel x y → v_to_words y = v_to_words x := by
  intro x y h
  exact (closProps.simple_val_rel_v_to_words x y ⟨_root_.Aux.M10PartB.fvs_simple_val_rel, h⟩).symm

/- HOL4: !vs env1 env2. LIST_REL v_rel env1 env2 ==>
    case lookup_vars vs env1 of
      | NONE => lookup_vars vs env2 = NONE
      | SOME l1 => ?l2. LIST_REL v_rel l1 l2 /\ lookup_vars vs env2 = SOME l2 -/
theorem lookup_vars_lemma :
    ∀ vs env1 env2, LIST_REL v_rel env1 env2 →
      match lookup_vars vs env1 with
        | none => lookup_vars vs env2 = none
        | some l1 => ∃ l2, LIST_REL v_rel l1 l2 ∧ lookup_vars vs env2 = some l2 := by
  intro vs env1 env2 h
  have hr := _root_.Aux.M10PartB.related_lookup_vars v_rel env1 env2 vs h
  cases hx : lookup_vars vs env1 <;> cases hy : lookup_vars vs env2 <;> simp_all [OPTREL]

/- HOL4: !s t p args. state_rel s t ==>
      find_code p args s.code = NONE /\
      find_code p args t.code = NONE -/
theorem find_code_lemma {κ φ α : Type} :
    ∀ (s : state κ φ) t p (args : List α), state_rel s t →
        find_code p args s.code = none ∧
        find_code p args t.code = none := by
  intro s t p args h
  simp [h.2.1, h.2.2.1, find_code, FLOOKUP, FEMPTY]

/- HOL4: dest_closure max_app loc_opt f2 xs = SOME x ==>
    (?loc arg_env clo_env num_args e. f2 = Closure loc arg_env clo_env num_args e) \/
    (?loc arg_env clo_env fns i. f2 = Recclosure loc arg_env clo_env fns i) -/
theorem dest_closure_SOME_IMP :
    ∀ max_app loc_opt f2 xs x,
    dest_closure max_app loc_opt f2 xs = some x →
      (∃ loc arg_env clo_env num_args e, f2 = Closure loc arg_env clo_env num_args e) ∨
      (∃ loc arg_env clo_env fns i, f2 = Recclosure loc arg_env clo_env fns i) := by
  intro max_app loc_opt f2 xs x h
  cases f2 <;> simp_all [dest_closure]

/- HOL4: v_rel f1 f2 /\ v_rel a1 a2 /\ LIST_REL v_rel args1 args2 /\
    dest_closure max_app loc_opt f1 (a1::args1) = SOME (Full_app exp1 env1 rest_args1) ==>
      ?exp2 env2 rest_args2.
      code_rel (LENGTH env1) [exp1] [exp2] /\
      LIST_REL v_rel env1 env2 /\
      LIST_REL v_rel rest_args1 rest_args2 /\
      dest_closure max_app loc_opt f2 (a2::args2) = SOME (Full_app exp2 env2 rest_args2) -/
theorem dest_closure_SOME_Full_app :
    ∀ f1 f2 a1 a2 args1 args2 max_app loc_opt exp1 env1 rest_args1,
    v_rel f1 f2 ∧ v_rel a1 a2 ∧ LIST_REL v_rel args1 args2 ∧
      dest_closure max_app loc_opt f1 (a1::args1) = some (Full_app exp1 env1 rest_args1) →
        ∃ exp2 env2 rest_args2,
        code_rel (LENGTH env1) [exp1] [exp2] ∧
        LIST_REL v_rel env1 env2 ∧
        LIST_REL v_rel rest_args1 rest_args2 ∧
        dest_closure max_app loc_opt f2 (a2::args2) = some (Full_app exp2 env2 rest_args2) := by
  intro f1 f2 a1 a2 args1 args2 m loc body env rest ⟨hf, ha, ht, hd⟩
  have hargs := (_root_.Aux.M10PartB.related_list_index _ _ _ ht).1
  have hargrel : LIST_REL v_rel (a1::args1) (a2::args2) := ⟨ha, ht⟩
  have hr := _root_.Aux.M10PartB.related_reverse hargrel
  cases hf with
  | num i => simp [dest_closure] at hd
  | word w => simp [dest_closure] at hd
  | block t hs => simp [dest_closure] at hd
  | bytes ws => simp [dest_closure] at hd
  | ptr b r => simp [dest_closure] at hd
  | @closure xs ys es fs x y p ar he hx hc =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mp hx)).1
    simp only [dest_closure, LENGTH, List.length_cons, ← hargs, ← hxs] at hd ⊢
    split at hd <;> try (simp at hd; done)
    rename_i hgood
    split at hd <;> try (simp at hd; done)
    rename_i hfull
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    refine ⟨y, REVERSE (TAKE (ar-xs.length) (REVERSE (a2::args2))) ++ ys ++ fs,
      REVERSE (DROP (ar-xs.length) (REVERSE (a2::args2))), ?_, ?_, ?_, ?_⟩
    · have hb : ar-xs.length ≤ (a1::args1).length := by
        simp only [List.length_cons]
        omega
      have hlen : LENGTH (REVERSE (TAKE (ar-xs.length) (REVERSE (a1::args1))) ++ xs ++ es) = es.length+ar := by
        simp only [LENGTH, REVERSE, TAKE, List.length_append, List.length_reverse,
          List.length_take, Nat.min_eq_left hb]
        omega
      simpa only [hlen] using hc
    · exact _root_.Aux.M9PartB.lrCat
        (_root_.Aux.M9PartB.lrCat (_root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrTake _ hr))
          ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mp hx))
        ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mp he)
    · exact _root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrDrop _ hr)
    · rw [if_pos hgood, if_pos hfull]
  | @recclosure xs ys es fs u w p i he hx hfuns =>
    have hxs := (_root_.Aux.M10PartB.related_list_index _ _ _
      ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mp hx)).1
    obtain ⟨hlen, hi⟩ := _root_.Aux.M10PartB.related_list_index _ _ _ hfuns
    simp only [dest_closure, LENGTH, List.length_cons, ← hargs, ← hxs, ← hlen] at hd ⊢
    by_cases hb : u.length ≤ i
    · simp [hb] at hd
    have hidx : i < u.length := by omega
    obtain ⟨har, hc⟩ := hi i hidx
    rw [← har]
    split at hd <;> try (simp at hd; done)
    rename_i hgood
    split at hd <;> try (simp at hd; done)
    rename_i hfull
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩
    refine ⟨(EL i w).2,
      REVERSE (TAKE ((EL i u).1-xs.length) (REVERSE (a2::args2))) ++ ys ++
        GENLIST (Recclosure p [] fs w) u.length ++ fs,
      REVERSE (DROP ((EL i u).1-xs.length) (REVERSE (a2::args2))), ?_, ?_, ?_, ?_⟩
    · have hb : (EL i u).1-xs.length ≤ (a1::args1).length := by
        simp only [List.length_cons]
        omega
      have ha : xs.length < (EL i u).1 := by
        simp only [not_or, not_not] at hgood
        exact hgood.2.2
      have heq : LENGTH (REVERSE (TAKE ((EL i u).1-xs.length) (REVERSE (a1::args1))) ++ xs ++
          GENLIST (Recclosure p [] es u) u.length ++ es) = (EL i u).1 + (es.length+u.length) := by
        simp only [LENGTH, REVERSE, TAKE, List.length_append, List.length_reverse,
          List.length_take, Nat.min_eq_left hb, _root_.Aux.GENLIST_eq, List.length_map, List.length_range]
        omega
      simpa only [heq] using hc
    · apply _root_.Aux.M9PartB.lrCat
      · apply _root_.Aux.M9PartB.lrCat
        · exact _root_.Aux.M9PartB.lrCat
            (_root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrTake _ hr))
            ((_root_.Aux.M10PartB.fvs_vs_iff _ _).mp hx)
        · apply _root_.Aux.M10PartB.related_genlist
          intro j hj
          exact .recclosure p j he .nil hfuns
      · exact (_root_.Aux.M10PartB.fvs_vs_iff _ _).mp he
    · exact _root_.Aux.M10PartB.related_reverse (_root_.Aux.M9PartB.lrDrop _ hr)
    · rw [if_neg hgood, if_pos hfull]

/- HOL4: simple_state_rel v_rel state_rel -/
theorem simple_state_rel {κ φ : Type} :
    closProps.simple_state_rel v_rel (@state_rel κ φ) := by
  apply _root_.Aux.M10PartB.simple_state_from_fields
  · intro s t ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
    simpa only [_root_.Aux.M10PartB.fvs_ref_eq] using hr
  · intro s t ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
    exact hf.symm
  · intro s t ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
    exact hg
  · intro f s t ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
    exact ⟨ho, hs, ht, hm, ha, hc, rfl, hg, hr, hco, hto, hp⟩
  · intro s t rs rt ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩ hn
    exact ⟨ho, hs, ht, hm, ha, hc, hf, hg,
      by simpa only [_root_.Aux.M10PartB.fvs_ref_eq] using hn, hco, hto, hp⟩
  · intro s t xs ys ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩ hn
    exact ⟨ho, hs, ht, hm, ha, hc, hf, hn, hr, hco, hto, hp⟩
  · intro s t ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
    exact hp.symm
  · intro s t pe ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
    exact ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, rfl⟩

/- HOL4: state_rel s t /\ LIST_REL v_rel xs ys ==>
    case do_app opp xs s of
      | Rerr err1 => ?err2. do_app opp ys t = Rerr err2 /\
                            exc_rel v_rel err1 err2
      | Rval (x, s1) => ?y t1. v_rel x y /\ state_rel s1 t1 /\
                               do_app opp ys t = Rval (y, t1) -/
theorem do_app_lemma {κ φ : Type} :
    ∀ (s : state κ φ) t xs ys opp,
    state_rel s t ∧ LIST_REL v_rel xs ys →
      match do_app opp xs s with
        | Rerr err1 => ∃ err2, do_app opp ys t = Rerr err2 ∧
                              exc_rel v_rel err1 err2
        | Rval (x, s1) => ∃ y t1, v_rel x y ∧ state_rel s1 t1 ∧
                                 do_app opp ys t = Rval (y, t1) := by
  intro s t xs ys opp h
  exact closProps.simple_val_rel_do_app (opp := opp)
    ⟨_root_.Aux.M10PartB.fvs_simple_val_rel, simple_state_rel⟩ h

/- HOL4: state_rel s t /\ LIST_REL v_rel xs ys ==>
    case do_install xs s of
      | (Rerr err1, s1) => ?err2 t1. do_install ys t = (Rerr err2, t1) /\
                            exc_rel v_rel err1 err2 /\ state_rel s1 t1
      | (Rval exps1, s1) => ?exps2 t1. state_rel s1 t1 /\ (~ (exps1 = [])) /\
                               code_rel 0 exps1 exps2 /\
                               do_install ys t = (Rval exps2, t1) -/
theorem do_install_lemma {κ φ : Type} :
    ∀ (s : state κ φ) t xs ys,
    state_rel s t ∧ LIST_REL v_rel xs ys →
      match do_install xs s with
        | (Rerr err1, s1) => ∃ err2 t1, do_install ys t = (Rerr err2, t1) ∧
                              exc_rel v_rel err1 err2 ∧ state_rel s1 t1
        | (Rval exps1, s1) => ∃ exps2 t1, state_rel s1 t1 ∧ (¬ (exps1 = [])) ∧
                                 code_rel 0 exps1 exps2 ∧
                                 do_install ys t = (Rval exps2, t1) := by
  intro s t xs ys h
  apply closProps.simple_val_rel_do_install clos_fvs.compile_inc
    ⟨_root_.Aux.M10PartB.fvs_simple_val_rel, simple_state_rel, ?_⟩ h
  intro s t ⟨ho, hs, ht, hm, ha, hc, hf, hg, hr, hco, hto, hp⟩
  refine ⟨hc, hco, hto, ?_, ho, ?_⟩
  · intro n exps res p aux he hout
    have hempty : aux = [] := by simpa only [he] using ho n
    subst aux
    simp only [clos_fvs.compile_inc, Prod.mk.injEq] at hout
    rcases hout with ⟨rfl, rfl⟩
    exact ⟨rfl, LENGTH_remove_fvs 0 p, rfl⟩
  · intro n
    refine ⟨(fun k => ho (k+1)), hs, ht, hm, ha, rfl, hf, hg, hr, hco, ?_, hp⟩
    funext k
    exact congrFun hto (k+1)

/- HOL4: (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧ OPTREL ref_rel r1 r2) ∧
  (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧ OPTREL ref_rel r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} :
    ∀ (s1 : state κ φ) s2 n r1 r2,
    (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 →
       ∃ r2, FLOOKUP s2.refs n = r2 ∧ OPTREL ref_rel r1 r2) ∧
    (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 →
       ∃ r1, FLOOKUP s1.refs n = r1 ∧ OPTREL ref_rel r1 r2) := by
  intro s1 s2 n r1 r2
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, rfl, _root_.Aux.M10PartB.related_fmap_lookup _ _ _
      h.2.2.2.2.2.2.2.2.1 n⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, rfl, _root_.Aux.M10PartB.related_fmap_lookup _ _ _
      h.2.2.2.2.2.2.2.2.1 n⟩

/- HOL4: state_rel s1 s2 ⇒ s1.clock = s2.clock -/
theorem state_rel_clocks_eqs {κ φ : Type} :
    ∀ (s1 : state κ φ) s2, state_rel s1 s2 → s1.clock = s2.clock := by
  intro s1 s2 h
  exact h.2.2.2.2.2.1.symm

/- HOL4: state_rel s1 s2 ⇒ state_rel (dec_clock 1 s1) (dec_clock 1 s2) -/
theorem state_rel_dec_clock {κ φ : Type} :
    ∀ (s1 : state κ φ) s2, state_rel s1 s2 → state_rel (dec_clock 1 s1) (dec_clock 1 s2) := by
  intro s1 s2 h
  simpa [state_rel, dec_clock, h.2.2.2.2.2.1] using h

/- HOL4: state_rel s1 s2 ∧
  LIST_REL v_rel vs ys ⇒
    (update_thunk [RefPtr v ptr] s1.refs vs = NONE ⇒
       update_thunk [RefPtr v ptr] s2.refs ys = NONE) ∧
    (update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
       ∃refs2. update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} :
    ∀ (s1 : state κ φ) s2 vs ys v ptr refs1,
    state_rel s1 s2 ∧
    LIST_REL v_rel vs ys →
      (update_thunk [RefPtr v ptr] s1.refs vs = none →
         update_thunk [RefPtr v ptr] s2.refs ys = none) ∧
      (update_thunk [RefPtr v ptr] s1.refs vs = some refs1 →
         ∃ refs2, update_thunk [RefPtr v ptr] s2.refs ys = some refs2 ∧
                 state_rel { s1 with refs := refs1 } { s2 with refs := refs2 }) := by
  intro s1 s2 vs ys b p rs ⟨hr, hl⟩
  constructor
  · intro hn
    cases ht : update_thunk [RefPtr b p] s2.refs ys with
    | none => rfl
    | some rt =>
      obtain ⟨rs, he, hu⟩ := _root_.Aux.M10PartB.related_update_thunk
        (_root_.Aux.M9PartB.flipSimple _root_.Aux.M10PartB.fvs_simple_val_rel)
        (_root_.Aux.M9PartB.flipState simple_state_rel) s2 s1 ys vs b p rt hr
        (by simpa only [_root_.Aux.M9PartB.lrFlip] using hl) ht
      rw [hn] at he
      contradiction
  · intro he
    exact _root_.Aux.M10PartB.related_update_thunk
      _root_.Aux.M10PartB.fvs_simple_val_rel simple_state_rel s1 s2 vs ys b p rs hr hl he

end clos_fvsProof

namespace Aux.M10PartB
section fvsSim
open HOL closLang closSem closProps backend_common clos_fvs
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
set_option maxHeartbeats 4000000

theorem fvs_dest_other (m : Nat) (l : Option Nat) (f1 f2 : v) (args1 args2 : List v)
    (hf : clos_fvsProof.v_rel f1 f2) (ha : LIST_REL clos_fvsProof.v_rel args1 args2) :
    (dest_closure m l f1 args1 = none → dest_closure m l f2 args2 = none) ∧
    (∀ c, dest_closure m l f1 args1 = some (Partial_app c) →
      ∃ c', dest_closure m l f2 args2 = some (Partial_app c') ∧ clos_fvsProof.v_rel c c') := by
  have hargs := (related_list_index _ _ _ ha).1
  cases hf with
  | num i => simp [dest_closure]
  | word w => simp [dest_closure]
  | block t hs => simp [dest_closure]
  | bytes ws => simp [dest_closure]
  | ptr b r => simp [dest_closure]
  | @closure xs ys es fs x y p ar he hx hc =>
    have hxs := (related_list_index _ _ _ ((fvs_vs_iff _ _).mp hx)).1
    simp only [dest_closure, LENGTH, ← hargs, ← hxs]
    split
    · split
      · simp
      · refine ⟨by simp, ?_⟩
        intro c h
        simp only [Option.some.injEq, app_kind.Partial_app.injEq] at h
        subst h
        exact ⟨_, rfl, .closure p ar he ((fvs_vs_iff _ _).mpr
          (_root_.Aux.M9PartB.lrCat ha ((fvs_vs_iff _ _).mp hx))) hc⟩
    · simp
  | @recclosure xs ys es fs u w p i he hx hfuns =>
    have hxs := (related_list_index _ _ _ ((fvs_vs_iff _ _).mp hx)).1
    obtain ⟨hlen, hi⟩ := related_list_index _ _ _ hfuns
    simp only [dest_closure, LENGTH, ← hargs, ← hxs, ← hlen]
    by_cases hb : u.length ≤ i
    · simp [hb]
    rw [← (hi i (by omega)).1]
    split
    · simp
    · split
      · simp
      · refine ⟨by simp, ?_⟩
        intro c h
        simp only [Option.some.injEq, app_kind.Partial_app.injEq] at h
        subst h
        exact ⟨_, rfl, .recclosure p i he ((fvs_vs_iff _ _).mpr
          (_root_.Aux.M9PartB.lrCat ha ((fvs_vs_iff _ _).mp hx))) hfuns⟩

theorem fvs_let_rel (fs : List (Nat × exp)) (m n : Nat) :
    LIST_REL (clos_fvsProof.f_rel (n+m)) fs (remove_fvs_let m n fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    rcases f with ⟨a, x⟩
    refine ⟨⟨rfl, ?_⟩, ih⟩
    change [remove_fvs_sing (a+m+n) x] = [remove_fvs_sing (a+(n+m)) x]
    rw [show a+m+n = a+(n+m) by omega]

theorem fvs_let_every (fs : List (Nat × exp)) (m n : Nat) (P : Nat → Prop) :
    EVERY (fun p : Nat × exp => P p.1) (remove_fvs_let m n fs) ↔ EVERY (fun p : Nat × exp => P p.1) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rcases f with ⟨a, x⟩; exact and_congr Iff.rfl ih

theorem fvs_unit : remove_fvs_list 1 [AppUnit (closLang.Var .None 0)] = [AppUnit (closLang.Var .None 0)] := by
  simp [AppUnit, remove_fvs_list, remove_fvs_sing]

theorem fvs_list_cons (n : Nat) (x y : exp) (xs : List exp) :
    remove_fvs_list n (x::y::xs) = remove_fvs_sing n x :: remove_fvs_sing n y :: remove_fvs_list n xs := by
  simp only [remove_fvs_list]

theorem fvs_sim {κ φ : Type} :
    (∀ (xs : List exp) (env : List v) (s : state κ φ), ∀ env2 t, LIST_REL clos_fvsProof.v_rel env env2 →
      clos_fvsProof.state_rel s t →
      okR False clos_fvsProof.v_rel clos_fvsProof.state_rel (evaluate (xs, env, s))
        (evaluate (remove_fvs_list env.length xs, env2, t))) ∧
    (∀ (l : Option Nat) (f : v) (args : List v) (s : state κ φ), ∀ f2 args2 t, clos_fvsProof.v_rel f f2 →
      LIST_REL clos_fvsProof.v_rel args args2 → clos_fvsProof.state_rel s t →
      okR False clos_fvsProof.v_rel clos_fvsProof.state_rel (evaluate_app l f args s)
        (evaluate_app l f2 args2 t)) := by
  have hlen {xs ys : List v} (h : LIST_REL clos_fvsProof.v_rel xs ys) := (related_list_index _ _ _ h).1
  have hbool (b : Prop) {x y : v} (h : clos_fvsProof.v_rel x y) := bool_rel fvs_simple_val_rel b h
  apply ev_ind
  case nil => intro env s env2 t hv hs; simp only [remove_fvs_list, ev_nil]; exact okR_val True.intro hs
  case cons =>
    intro x y xs env s ih1 ih2 env2 t hv hs
    simp only [fvs_list_cons, ev_cons]
    apply okR_bind (ih1 env2 t hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    apply okR_bind (ih2 vs s1 he1 env2 t1 hv hr)
    intro vs2 ws2 s2 t2 _ _ hl2 hr2
    exact okR_val ⟨okR_head hl he1, hl2⟩ hr2
  case var =>
    intro t n env s env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_var, LENGTH]
    by_cases hn : n < env.length
    · rw [if_pos hn, if_pos hn, ev_var, if_pos (by rw [LENGTH, ← hlen hv]; exact hn)]
      exact okR_val ⟨(related_list_index _ _ _ hv).2 n hn, True.intro⟩ hs
    · rw [if_neg hn, if_neg hn, ev_op, ev_nil]
      have he : bindR ((Rval [], u) : Out κ φ) (opStep (MemOp .El)) = failR u := by
        simp only [bindR, opStep, reduceCtorEq, if_false]
        rfl
      rw [he]
      exact okR_fail hs
  case ite =>
    intro t x y z env s ih1 ih2 ih3 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_if]
    apply okR_bind (ih1 env2 u hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    have hh := okR_head hl he1
    simp only [← hbool _ hh]
    by_cases h1 : Boolv True = HD vs
    · simp only [if_pos h1]; exact ih2 vs s1 he1 h1 env2 t1 hv hr
    · by_cases h2 : Boolv False = HD vs
      · simp only [if_neg h1, if_pos h2]; exact ih3 vs s1 he1 h1 h2 env2 t1 hv hr
      · simp only [if_neg h1, if_neg h2]; exact okR_fail hr
  case lets =>
    intro t xs x env s ih1 ih2 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_let]
    apply okR_bind (ih1 env2 u hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    have h := ih2 vs s1 he1 (ws ++ env2) t1 (_root_.Aux.M9PartB.lrCat hl hv) hr
    have hvl : vs.length = xs.length := (evaluate_IMP_LENGTH he1).symm
    simpa only [remove_fvs_list, List.length_append, hvl, fvs_list_length, Nat.add_comm] using h
  case raise =>
    intro t x env s ih1 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_raise]
    apply okR_bind (ih1 env2 u hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    exact okR_raise (okR_head hl he1) hr
  case handle =>
    intro t x y env s ih1 ih2 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_handle]
    apply okR_bindE (ih1 env2 u hv hs)
    intro a b s1 t1 he1 _ hl hr
    exact ih2 a s1 he1 (b::env2) t1 ⟨hl, hv⟩ hr
  case op =>
    intro t o xs env s ih1 ih2 ih3 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_op]
    apply okR_bind (ih1 env2 u hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    unfold opStep
    split
    · rename_i ho
      have hi := clos_fvsProof.do_install_lemma s1 t1 _ _ ⟨hr, related_reverse hl⟩
      unfold installStep
      cases hx : do_install (REVERSE vs) s1 with
      | mk r s2 =>
        rw [hx] at hi
        cases r with
        | Rerr e =>
          obtain ⟨e2, t2, h1, h2, h3⟩ := hi
          rw [h1]; exact okR_err h2 h3
        | Rval es =>
          obtain ⟨es2, t2, h1, h2, h3, h4⟩ := hi
          rw [h4]
          have h5 : es2 = remove_fvs_list 0 es := by rw [← fvs_remove_list]; exact h3
          subst h5
          apply okR_bind (ih2 vs s1 es s2 he1 ho hx [] t2 True.intro h1)
          intro vs3 ws3 s3 t3 he3 _ hl3 hr3
          refine okR_val ⟨LIST_REL_LAST _ ⟨hl3, ?_⟩, True.intro⟩ hr3
          rintro rfl
          exact h2 (List.length_eq_zero_iff.mp (evaluate_IMP_LENGTH he3))
    · split
      · rename_i _ ho
        apply okR_force fvs_simple_val_rel clos_fvsProof.simple_state_rel hl hr
        intro a b hd hab
        have h := ih3 vs s1 a he1 ho hd [b] t1 ⟨hab, True.intro⟩ hr
        simpa only [List.length_singleton, fvs_unit] using h
      · exact okR_appStep fvs_simple_val_rel clos_fvsProof.simple_state_rel o hl hr
  case fn =>
    intro t l w n x env s env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_fn, hs.2.2.2.1]
    split
    · have h := related_closEnv _ w hv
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
          refine okR_val ⟨.closure l n ((fvs_vs_iff _ _).mpr h) .nil ?_, True.intro⟩ hs
          rw [closEnv_length w env a h1, Nat.add_comm]
          rfl
    · exact okR_fail hs
  case letrec =>
    intro t l w fs x env s ih env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_letrec, hs.2.2.2.1]
    rw [fvs_let_every fs _ _ (fun a => a ≤ s.max_app ∧ a ≠ 0)]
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
          simp only [LENGTH, fvs_funs_length]
          have hrec : LIST_REL clos_fvsProof.v_rel
              (GENLIST (Recclosure l [] a fs) fs.length)
              (GENLIST (Recclosure l [] b (remove_fvs_let fs.length ((w.map List.length).getD env.length) fs)) fs.length) := by
            apply related_genlist
            intro i _
            refine .recclosure l i ((fvs_vs_iff _ _).mpr h) .nil ?_
            rw [closEnv_length w env a h1]
            exact fvs_let_rel fs _ _
          have hh := ih a hok h1 _ u (_root_.Aux.M9PartB.lrCat hrec hv) hs
          simpa only [remove_fvs_list, LENGTH, List.length_append, _root_.Aux.GENLIST_eq, List.length_map,
            List.length_range] using hh
    · exact okR_fail hs
  case app =>
    intro t l x xs env s ih1 ih2 ih3 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_app, LENGTH, fvs_list_length]
    split
    · rename_i hl0
      apply okR_bind (ih1 hl0 env2 u hv hs)
      intro vs ws s1 t1 he1 _ hl hr
      apply okR_bind (ih2 vs s1 hl0 he1 env2 t1 hv hr)
      intro vs2 ws2 s2 t2 he2 _ hl2 hr2
      exact ih3 vs s1 vs2 s2 hl0 he1 he2 _ _ t2 (okR_head hl2 he2) hl hr2
    · exact okR_fail hs
  case tick =>
    intro t x env s ih env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_tick, hs.2.2.2.2.2.1]
    split
    · exact okR_abort _ hs
    · rename_i hc
      exact ih hc env2 _ hv (clos_fvsProof.state_rel_dec_clock _ _ hs)
  case call =>
    intro t k d xs env s ih1 ih2 env2 u hv hs
    simp only [remove_fvs_list, remove_fvs_sing, ev_call]
    apply okR_bind (ih1 env2 u hv hs)
    intro vs ws s1 t1 he1 _ hl hr
    rw [(clos_fvsProof.find_code_lemma s1 t1 d vs hr).1, (clos_fvsProof.find_code_lemma s1 t1 d ws hr).2]
    exact okR_fail hr
  case app_nil =>
    intro l f s f2 args2 t hf ha hs
    cases args2 with
    | nil => simp only [ev_app_nil]; exact okR_val ⟨hf, True.intro⟩ hs
    | cons _ _ => exact False.elim ha
  case app_cons =>
    intro l f a as s ih1 ih2 f2 args2 t hf ha hs
    have hdec (n : Nat) : clos_fvsProof.state_rel (dec_clock n s) (dec_clock n t) := by
      simpa [clos_fvsProof.state_rel, dec_clock, hs.2.2.2.2.2.1] using hs
    have hzero : clos_fvsProof.state_rel { s with clock := 0 } { t with clock := 0, max_app := s.max_app } := by
      obtain ⟨h0, h1, h2, h3, h4, h5, hr⟩ := hs
      exact ⟨h0, h1, h2, rfl, h4, rfl, hr⟩
    cases args2 with
    | nil => exact False.elim ha
    | cons b bs =>
      have hal := hlen ha
      have hd := fvs_dest_other s.max_app l f f2 _ _ hf ha
      simp only [ev_app_cons, hs.2.2.2.1, LENGTH, ← hal, hs.2.2.2.2.2.1]
      cases h1 : dest_closure s.max_app l f (a::as) with
      | none => rw [hd.1 h1]; exact okR_fail hs
      | some k =>
        cases k with
        | Partial_app c =>
          obtain ⟨c', h2, hc⟩ := hd.2 c h1
          rw [h2]
          dsimp only
          split
          · exact okR_abort _ hzero
          · exact okR_val ⟨hc, True.intro⟩ (hdec _)
        | Full_app e env rest =>
          obtain ⟨e', env', rest', hc, he, hr, h2⟩ := clos_fvsProof.dest_closure_SOME_Full_app
            f f2 a b as bs _ _ e env rest ⟨hf, ha.1, ha.2, h1⟩
          rw [h2]
          dsimp only
          rw [← hlen hr]
          split
          · exact okR_abort _ hzero
          · rename_i hclk
            have hh := ih1 e env rest h1 hclk env' _ he (hdec _)
            have hc' : [e'] = remove_fvs_list env.length [e] := by rw [← fvs_remove_list]; exact hc
            rw [← hc'] at hh
            apply okR_bind hh
            intro vs ws s1 t1 he1 _ hl hr1
            exact ih2 e env rest vs s1 h1 hclk he1 _ _ t1 (okR_head hl he1) hr hr1

end fvsSim
end Aux.M10PartB

namespace clos_fvsProof
open HOL closLang closSem closProps backend_common backendProps clos_fvs
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
open ffi (Fail ffi_state)
set_option maxHeartbeats 4000000

/- HOL4: (!xs env1 (s1:('c,'ffi) closSem$state) res1 s2 ys env2 t1.
      evaluate (xs, env1, s1) = (res1, s2) /\
      LIST_REL v_rel env1 env2 /\ state_rel s1 t1 /\
      code_rel (LENGTH env1) xs ys ==>
      ?res2 t2.
        evaluate (ys, env2, t1) = (res2, t2) /\
        result_rel (LIST_REL v_rel) v_rel res1 res2 /\
        state_rel s2 t2) /\
   (!loc_opt f1 args1 (s1:('c,'ffi) closSem$state) res1 s2 f2 args2 t1.
      evaluate_app loc_opt f1 args1 s1 = (res1, s2) /\
      v_rel f1 f2 /\ LIST_REL v_rel args1 args2 /\
      state_rel s1 t1 ==>
      ?res2 t2.
        evaluate_app loc_opt f2 args2 t1 = (res2, t2) /\
        result_rel (LIST_REL v_rel) v_rel res1 res2 /\
        state_rel s2 t2) -/
theorem evaluate_remove_fvs {κ φ : Type} :
    (∀ xs env1 (s1:state κ φ) res1 s2 ys env2 t1,
        evaluate (xs, env1, s1) = (res1, s2) ∧
        LIST_REL v_rel env1 env2 ∧ state_rel s1 t1 ∧
        code_rel (LENGTH env1) xs ys →
        ∃ res2 t2,
          evaluate (ys, env2, t1) = (res2, t2) ∧
          result_rel (LIST_REL v_rel) v_rel res1 res2 ∧
          state_rel s2 t2) ∧
     (∀ loc_opt f1 args1 (s1:state κ φ) res1 s2 f2 args2 t1,
        evaluate_app loc_opt f1 args1 s1 = (res1, s2) ∧
        v_rel f1 f2 ∧ LIST_REL v_rel args1 args2 ∧
        state_rel s1 t1 →
        ∃ res2 t2,
          evaluate_app loc_opt f2 args2 t1 = (res2, t2) ∧
          result_rel (LIST_REL v_rel) v_rel res1 res2 ∧
          state_rel s2 t2) := by
  constructor
  · intro xs env1 s1 res1 s2 ys env2 t1 ⟨he, hv, hs, hc⟩
    have h := (_root_.Aux.M10PartB.fvs_sim.1 xs env1 s1 env2 t1 hv hs).resolve_left (fun h => h.1)
    have hc' : ys = clos_fvs.remove_fvs_list env1.length xs := by
      rw [← _root_.Aux.M10PartB.fvs_remove_list]; exact hc
    rw [he] at h
    subst hc'
    exact ⟨_, _, rfl, h⟩
  · intro l f1 args1 s1 res1 s2 f2 args2 t1 ⟨he, hf, hv, hs⟩
    have h := (_root_.Aux.M10PartB.fvs_sim.2 l f1 args1 s1 f2 args2 t1 hf hv hs).resolve_left (fun h => h.1)
    rw [he] at h
    exact ⟨_, _, rfl, h⟩

/- HOL4: !xs env1 (s1:('c,'ffi) closSem$state) res1 s2 env2 t1.
       evaluate (xs, env1, s1) = (res1, s2) /\
       LIST_REL v_rel env1 env2 /\ state_rel s1 t1 ==>
       ?res2 t2.
         evaluate (remove_fvs (LENGTH env1) xs, env2, t1) = (res2, t2) /\
         result_rel (LIST_REL v_rel) v_rel res1 res2 /\
         state_rel s2 t2 -/
theorem remove_fvs_correct {κ φ : Type} :
    ∀ xs env1 (s1:state κ φ) res1 s2 env2 t1,
         evaluate (xs, env1, s1) = (res1, s2) ∧
         LIST_REL v_rel env1 env2 ∧ state_rel s1 t1 →
         ∃ res2 t2,
           evaluate (remove_fvs (LENGTH env1) xs, env2, t1) = (res2, t2) ∧
           result_rel (LIST_REL v_rel) v_rel res1 res2 ∧
           state_rel s2 t2 := by
  intro xs env1 s1 res1 s2 env2 t1 ⟨he, hv, hs⟩
  exact evaluate_remove_fvs.1 xs env1 s1 res1 s2 _ env2 t1 ⟨he, hv, hs, rfl⟩

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc compile_inc cc) pe xs <> Fail ==>
   (!n. SND (SND (co n)) = []) /\ 1 <= max_app ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (pure_co compile_inc o co) cc pe (clos_fvs$compile xs) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc compile_inc cc) pe xs -/
theorem semantics_compile {κ φ : Type} :
    ∀ (io : ffi_state φ) max_app (co : clos_co κ) cc pe xs,
    semantics io max_app FEMPTY
       co (pure_cc (compile_inc : clos_prog → clos_prog) cc) pe xs ≠ Fail →
     (∀ n, Prod.snd (Prod.snd (co n)) = []) ∧ 1 ≤ max_app →
     semantics io max_app FEMPTY
       (pure_co (compile_inc : clos_prog → clos_prog) ∘ co) cc pe (clos_fvs.compile xs) =
     semantics io max_app FEMPTY
       co (pure_cc (compile_inc : clos_prog → clos_prog) cc) pe xs := by
  intro io max_app co cc pe xs hn ⟨hc, hm⟩
  apply IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_, hn⟩ True.intro
  intro k res1 s2 ⟨he, _, _⟩
  obtain ⟨res2, t2, h1, h2, h3⟩ := evaluate_remove_fvs.1 xs [] _ res1 s2 (clos_fvs.compile xs) []
    (initial_state io max_app FEMPTY (pure_co (compile_inc : clos_prog → clos_prog) ∘ co) cc pe k)
    ⟨he, True.intro, ⟨hc, rfl, rfl, rfl, hm, rfl, rfl, True.intro,
      _root_.Aux.M10PartB.fmap_rel_empty _, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨0, res2, t2, h1, _root_.Aux.M10PartB.result_rel_weaken (fun _ _ _ => True.intro)
    (fun _ _ _ => True.intro) h2, h3.2.2.2.2.2.2.1.symm⟩

/- HOL4: !fvs xs. code_locs (remove_fvs fvs xs) = code_locs xs -/
theorem code_locs_remove_fvs :
    ∀ fvs xs, code_locs (remove_fvs fvs xs) = code_locs xs := by
  intro n es
  induction es with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact _root_.Aux.M10PartB.fvs_code_one x n
    | cons y ys =>
      rw [remove_fvs, code_locs_cons]
      conv => rhs; rw [code_locs_cons]
      rw [_root_.Aux.M10PartB.fvs_code_one x]
      exact congrArg (fun l => code_locs [x] ++ l) ih

/- HOL4: ∀fvs xs.
    every_Fn_vs_NONE xs ⇒
    (∀v. fv v (remove_fvs fvs xs) ⇒ v < fvs) -/
theorem fv_max_remove_fvs :
    ∀ fvs xs,
      every_Fn_vs_NONE xs →
      (∀ v, fv v (remove_fvs fvs xs) → v < fvs) := by
  intro n xs h
  rw [_root_.Aux.M10PartB.fvs_remove_list]
  exact _root_.Aux.M10PartB.fvs_bound_list xs n h

/- HOL4: ∀fvs es. every_Fn_SOME (remove_fvs fvs es) ⇔ every_Fn_SOME es -/
theorem remove_fvs_every_Fn_SOME :
    ∀ fvs es, every_Fn_SOME (remove_fvs fvs es) ↔ every_Fn_SOME es := by
  intro n es
  rw [_root_.Aux.M10PartB.fvs_remove_list]
  exact _root_.Aux.M10PartB.fvs_some_list es n

/- HOL4: ∀fvs es. every_Fn_vs_NONE (remove_fvs fvs es) ⇔ every_Fn_vs_NONE es -/
theorem remove_fvs_every_Fn_vs_NONE :
    ∀ fvs es, every_Fn_vs_NONE (remove_fvs fvs es) ↔ every_Fn_vs_NONE es := by
  intro n es
  rw [_root_.Aux.M10PartB.fvs_remove_list]
  exact _root_.Aux.M10PartB.fvs_none_list es n

/- HOL4: ∀fvs x. MAP set_globals (remove_fvs fvs x) = MAP set_globals x -/
theorem remove_fvs_set_globals :
    ∀ fvs x, MAP set_globals (remove_fvs fvs x) = MAP set_globals x := by
  intro n xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [remove_fvs, MAP, _root_.Aux.M10PartB.fvs_globals_one]
    | cons y ys => simpa only [remove_fvs, MAP, List.map_cons, _root_.Aux.M10PartB.fvs_globals_one] using congrArg (fun l => set_globals x :: l) ih

/- HOL4: set_globals (HD (remove_fvs fvs [x])) = set_globals x -/
theorem set_globals_HD_remove_fvs_SING :
    ∀ fvs x, set_globals (HD (remove_fvs fvs [x])) = set_globals x := by
  intro n x
  exact _root_.Aux.M10PartB.fvs_globals_one x n

/- HOL4: ∀fvs x. EVERY (esgc_free) (remove_fvs fvs x) ⇔ EVERY esgc_free x -/
theorem remove_fvs_esgc_free :
    ∀ fvs x, EVERY (esgc_free) (remove_fvs fvs x) ↔ EVERY esgc_free x := by
  intro n xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [remove_fvs, EVERY, _root_.Aux.M10PartB.fvs_esgc_one]
    | cons y ys => simpa only [remove_fvs, EVERY, _root_.Aux.M10PartB.fvs_esgc_one] using and_congr Iff.rfl ih

/- HOL4: elist_globals (remove_fvs fvs xs) = elist_globals xs -/
theorem remove_fvs_elist_globals :
    ∀ fvs xs, elist_globals (remove_fvs fvs xs) = elist_globals xs := by
  intro n xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [remove_fvs, elist_globals, _root_.Aux.M10PartB.fvs_globals_one]
    | cons y ys => simpa only [remove_fvs, elist_globals, _root_.Aux.M10PartB.fvs_globals_one] using congrArg (BAG_UNION (set_globals x)) ih

/- HOL4: EVERY f (remove_fvs n [y]) <=> f (HD (remove_fvs n [y])) -/
theorem EVERY_remove_fvs_sing :
    ∀ f n y, EVERY f (remove_fvs n [y]) ↔ f (HD (remove_fvs n [y])) := by
  intro f n y
  simp [remove_fvs, EVERY, HD]

/- HOL4: !n xs. EVERY no_Labels (remove_fvs n xs) = EVERY no_Labels xs -/
theorem remove_fvs_no_Labels :
    ∀ n xs, EVERY no_Labels (remove_fvs n xs) = EVERY no_Labels xs := by
  intro n xs
  apply propext
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [remove_fvs, EVERY, _root_.Aux.M10PartB.fvs_labels_one]
    | cons y ys => simpa only [remove_fvs, EVERY, _root_.Aux.M10PartB.fvs_labels_one] using and_congr Iff.rfl ih

/- HOL4: !n xs. EVERY (obeys_max_app k) (remove_fvs n xs) = EVERY (obeys_max_app k) xs -/
theorem remove_fvs_obeys_max_app :
    ∀ k,
    ∀ n xs, EVERY (obeys_max_app k) (remove_fvs n xs) = EVERY (obeys_max_app k) xs := by
  intro k n xs
  apply propext
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [remove_fvs, EVERY, _root_.Aux.M10PartB.fvs_maxapp_one]
    | cons y ys => simpa only [remove_fvs, EVERY, _root_.Aux.M10PartB.fvs_maxapp_one] using and_congr Iff.rfl ih

/- HOL4: ∀n es. MAP get_code_labels (remove_fvs n es) = MAP get_code_labels es -/
theorem get_code_labels_remove_fvs :
    ∀ n es, MAP get_code_labels (remove_fvs n es) = MAP get_code_labels es := by
  intro n es
  rw [_root_.Aux.M10PartB.fvs_remove_list]
  exact _root_.Aux.M10PartB.fvs_getlabels_list es n

end clos_fvsProof
