import CakeML.Compiler.Inference.InferCv
import CakeML.Aux.M8PartC.Encoding

/-! The conversions of type inference's result into `cv` are injective, so an equality of encodings is an equality of results. -/
namespace CvNative.ReplRun
open HOL basis_cv source_cv unify_cv infer_cv infer

theorem mlstring_inj : Function.Injective from_mlstring_mlstring_mlstring :=
  Function.LeftInverse.injective (g := to_mlstring_mlstring) Aux.M8PartC.stringInverse

theorem pair_inj {α β : Type} {f : α → cv} {g : β → cv} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (from_pair f g) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [from_pair, cv.Pair.injEq] at h
  rw [hf h.1, hg h.2]

theorem list_inj {α : Type} {f : α → cv} (hf : Function.Injective f) : Function.Injective (from_list f) := by
  intro x
  induction x with
  | nil => intro y h; cases y <;> simp [from_list] at h ⊢
  | cons a x ih =>
    intro y h
    cases y with
    | nil => simp [from_list] at h
    | cons b y => simp only [from_list, cv.Pair.injEq] at h; rw [hf h.1, ih h.2]

mutual
theorem infer_t_inj : ∀ a b, from_infer_t_infer_t_infer_t a = from_infer_t_infer_t_infer_t b → a = b
  | .Infer_Tvar_db n, b, h => by cases b <;> simp_all [from_infer_t_infer_t_infer_t]
  | .Infer_Tuvar n, b, h => by cases b <;> simp_all [from_infer_t_infer_t_infer_t]
  | .Infer_Tapp ts n, b, h => by
    cases b <;> simp [from_infer_t_infer_t_infer_t] at h
    rw [infer_ts_inj ts _ h.1, h.2]
theorem infer_ts_inj : ∀ a b, from_infer_t_infer_t_infer_t___1 a = from_infer_t_infer_t_infer_t___1 b → a = b
  | [], b, h => by cases b <;> simp_all [from_infer_t_infer_t_infer_t___1]
  | t :: ts, b, h => by
    cases b <;> simp [from_infer_t_infer_t_infer_t___1] at h
    rw [infer_t_inj t _ h.1, infer_ts_inj ts _ h.2]
end

mutual
theorem t_inj : ∀ a b, from_typeSystem_typeSystem_t a = from_typeSystem_typeSystem_t b → a = b
  | .Tvar x, b, h => by
    cases b <;> simp [from_typeSystem_typeSystem_t] at h
    rw [mlstring_inj h]
  | .Tvar_db n, b, h => by cases b <;> simp_all [from_typeSystem_typeSystem_t]
  | .Tapp ts n, b, h => by
    cases b <;> simp [from_typeSystem_typeSystem_t] at h
    rw [ts_inj ts _ h.1, h.2]
theorem ts_inj : ∀ a b, from_typeSystem_typeSystem_t___1 a = from_typeSystem_typeSystem_t___1 b → a = b
  | [], b, h => by cases b <;> simp_all [from_typeSystem_typeSystem_t___1]
  | t :: ts, b, h => by
    cases b <;> simp [from_typeSystem_typeSystem_t___1] at h
    rw [t_inj t _ h.1, ts_inj ts _ h.2]
end

section
variable {μ ν υ : Type} {f0 : μ → cv} {f1 : ν → cv} {f2 : υ → cv} (h0 : Function.Injective f0) (h1 : Function.Injective f1) (h2 : Function.Injective f2)
include h0 h1 h2
mutual
theorem ns_inj : ∀ a b, from_namespace_namespace_namespace f0 f1 f2 a = from_namespace_namespace_namespace f0 f1 f2 b → a = b
  | .Bind v m, .Bind w k, h => by
    simp only [from_namespace_namespace_namespace, cv.Pair.injEq] at h
    rw [list_inj (pair_inj h1 h2) h.1, mods_inj m k h.2]
theorem mods_inj : ∀ a b, from_namespace_namespace_namespace___1 f0 f1 f2 a = from_namespace_namespace_namespace___1 f0 f1 f2 b → a = b
  | [], b, h => by cases b <;> simp_all [from_namespace_namespace_namespace___1]
  | (m, n) :: l, b, h => by
    cases b with
    | nil => simp [from_namespace_namespace_namespace___1] at h
    | cons p k =>
      obtain ⟨m', n'⟩ := p
      simp only [from_namespace_namespace_namespace___1, from_namespace_namespace_namespace___2, cv.Pair.injEq] at h
      rw [h0 h.1.1, ns_inj n n' h.1.2, mods_inj l k h.2]
end
end

theorem env_inj : Function.Injective from_infer_infer_inf_env := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
  simp only [from_infer_infer_inf_env, cv.Pair.injEq] at h
  have num : Function.Injective cv.Num := fun _ _ h => cv.Num.inj h
  have s := mlstring_inj
  rw [ns_inj s s (pair_inj num infer_t_inj) _ _ h.1,
    ns_inj s s (pair_inj (list_inj s) (pair_inj (list_inj t_inj) num)) _ _ h.2.1,
    ns_inj s s (pair_inj (list_inj s) t_inj) _ _ h.2.2]

theorem success_inj {α β : Type} {f : α → cv} {g : β → cv} (hf : Function.Injective f) {r : ml_monadBase.exc α β} {a : α}
    (h : from_ml_monadBase_ml_monadBase_exc f g r = .Pair (.Num 0) (f a)) : r = .M_success a := by
  cases r with
  | M_success x => simp only [from_ml_monadBase_ml_monadBase_exc, cv.Pair.injEq, true_and] at h; rw [hf h]
  | M_failure y => simp [from_ml_monadBase_ml_monadBase_exc] at h

end CvNative.ReplRun
