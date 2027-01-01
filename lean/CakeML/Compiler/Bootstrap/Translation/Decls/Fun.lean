import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
/-! the relations of the types of `repl_init_types` relate a HOL value to one CakeML value only -/
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_translator

namespace M22U
def U {α : Type} (a : α → v → Prop) (x : α) : Prop := ∀ u w, a x u → a x w → u = w

theorem str (x : mlstring) : U STRING_TYPE x := by
  intro u w h k; unfold STRING_TYPE at h k; rw [h, k]
theorem num (x : Nat) : U NUM x := by
  intro u w h k; simp only [ml_translator.NUM, ml_translator.INT] at h k; rw [h, k]
theorem list {α : Type} {a : α → v → Prop} : ∀ (l : List α), (∀ x ∈ l, U a x) → U (LIST_TYPE a) l
  | [], _ => by intro u w h k; simp only [LIST_TYPE] at h k; rw [h, k]
  | x :: xs, H => by
    intro u w h k; simp only [LIST_TYPE] at h k
    obtain ⟨u1, u2, rfl, h1, h2⟩ := h
    obtain ⟨w1, w2, rfl, k1, k2⟩ := k
    rw [H x (List.mem_cons_self ..) _ _ h1 k1,
      list xs (fun y hy => H y (List.mem_cons_of_mem _ hy)) _ _ h2 k2]
theorem pair {α β : Type} {a : α → v → Prop} {b : β → v → Prop} (p : α × β) (ha : U a p.1) (hb : U b p.2) : U (PAIR_TYPE a b) p := by
  intro u w h k; unfold PAIR_TYPE at h k
  obtain ⟨u1, u2, rfl, h1, h2⟩ := h
  obtain ⟨w1, w2, rfl, k1, k2⟩ := k
  rw [ha _ _ h1 k1, hb _ _ h2 k2]
theorem opt {α : Type} {a : α → v → Prop} (ha : ∀ x, U a x) : ∀ o, U (std_prelude.OPTION_TYPE a) o := by
  intro o u w h k
  cases o with
  | none => simp only [std_prelude.OPTION_TYPE] at h k; rw [h, k]
  | some x =>
    simp only [std_prelude.OPTION_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [ha x _ _ h1 k1]
theorem id_ : ∀ i : «namespace».id mlstring mlstring, U (AstProg.ID_TYPE STRING_TYPE STRING_TYPE) i := by
  intro i
  induction i with
  | Short x =>
    intro u w h k; simp only [AstProg.ID_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [str _ _ _ h1 k1]
  | Long x y ih =>
    intro u w h k; simp only [AstProg.ID_TYPE] at h k
    obtain ⟨u1, u2, rfl, h1, h2⟩ := h
    obtain ⟨w1, w2, rfl, k1, k2⟩ := k
    rw [str _ _ _ h1 k1, ih _ _ h2 k2]
theorem spt {α : Type} {a : α → v → Prop} (ha : ∀ x, U a x) : ∀ s, U (hol_baseProg.SPTREE_SPT_TYPE a) s := by
  intro s
  induction s with
  | LN => intro u w h k; simp only [hol_baseProg.SPTREE_SPT_TYPE] at h k; rw [h, k]
  | LS x =>
    intro u w h k; simp only [hol_baseProg.SPTREE_SPT_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [ha x _ _ h1 k1]
  | BN l r il ir =>
    intro u w h k; simp only [hol_baseProg.SPTREE_SPT_TYPE] at h k
    obtain ⟨u1, u2, rfl, h1, h2⟩ := h
    obtain ⟨w1, w2, rfl, k1, k2⟩ := k
    rw [il _ _ h1 k1, ir _ _ h2 k2]
  | BS l x r il ir =>
    intro u w h k; simp only [hol_baseProg.SPTREE_SPT_TYPE] at h k
    obtain ⟨u1, u2, u3, rfl, h1, h2, h3⟩ := h
    obtain ⟨w1, w2, w3, rfl, k1, k2, k3⟩ := k
    rw [il _ _ h1 k1, ha x _ _ h2 k2, ir _ _ h3 k3]
theorem ns {γ : Type} {c : γ → v → Prop} (hc : ∀ x, U c x) :
    ∀ n : «namespace».namespace mlstring mlstring γ, U (from_labProg.NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE c) n
  | .Bind vs ms => by
    intro u w h k; simp only [from_labProg.NAMESPACE_NAMESPACE_TYPE] at h k
    obtain ⟨u1, u2, rfl, h1, h2⟩ := h
    obtain ⟨w1, w2, rfl, k1, k2⟩ := k
    have a := list (a := PAIR_TYPE STRING_TYPE c) vs (fun p _ => pair p (str _) (hc _)) _ _ h1 k1
    have b := list (a := PAIR_TYPE STRING_TYPE (from_labProg.NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE c)) ms
      (fun p hp => pair p (str _) (ns hc p.2)) _ _ h2 k2
    rw [a, b]
termination_by n => sizeOf n
decreasing_by
  have h := List.sizeOf_lt_of_mem hp
  obtain ⟨x, y⟩ := p
  simp_wf; simp at h; omega
theorem it : ∀ t : infer_t.infer_t, U inferProg.INFER_T_INFER_T_TYPE t
  | .Infer_Tvar_db n => by
    intro u w h k; simp only [inferProg.INFER_T_INFER_T_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [num _ _ _ h1 k1]
  | .Infer_Tapp l n => by
    intro u w h k; simp only [inferProg.INFER_T_INFER_T_TYPE] at h k
    obtain ⟨u1, u2, rfl, h1, h2⟩ := h
    obtain ⟨w1, w2, rfl, k1, k2⟩ := k
    rw [list l (fun x _ => it x) _ _ h1 k1, num _ _ _ h2 k2]
  | .Infer_Tuvar n => by
    intro u w h k; simp only [inferProg.INFER_T_INFER_T_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [num _ _ _ h1 k1]
theorem ty : ∀ t : typeSystem.t, U inferProg.TYPESYSTEM_T_TYPE t
  | .Tvar n => by
    intro u w h k; simp only [inferProg.TYPESYSTEM_T_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [str _ _ _ h1 k1]
  | .Tvar_db n => by
    intro u w h k; simp only [inferProg.TYPESYSTEM_T_TYPE] at h k
    obtain ⟨u1, rfl, h1⟩ := h
    obtain ⟨w1, rfl, k1⟩ := k
    rw [num _ _ _ h1 k1]
  | .Tapp l n => by
    intro u w h k; simp only [inferProg.TYPESYSTEM_T_TYPE] at h k
    obtain ⟨u1, u2, rfl, h1, h2⟩ := h
    obtain ⟨w1, w2, rfl, k1, k2⟩ := k
    rw [list l (fun x _ => ty x) _ _ h1 k1, num _ _ _ h2 k2]
theorem names : ∀ x, U printingProg.ADDPRINTVALS_TYPE_NAMES_TYPE x := by
  rintro ⟨a, b⟩ u w h k; simp only [printingProg.ADDPRINTVALS_TYPE_NAMES_TYPE] at h k
  obtain ⟨u1, u2, rfl, h1, h2⟩ := h
  obtain ⟨w1, w2, rfl, k1, k2⟩ := k
  rw [spt (fun l => list l (fun i _ => id_ i)) a _ _ h1 k1, ns (opt id_) b _ _ h2 k2]
theorem env : ∀ x, U inferProg.INFER_INF_ENV_TYPE x := by
  rintro ⟨a, b, c⟩ u w h k; simp only [inferProg.INFER_INF_ENV_TYPE] at h k
  obtain ⟨u1, u2, u3, rfl, h1, h2, h3⟩ := h
  obtain ⟨w1, w2, w3, rfl, k1, k2, k3⟩ := k
  rw [ns (fun p => pair p (num _) (it _)) a _ _ h1 k1,
    ns (fun p => pair p (list _ (fun _ _ => str _)) (pair p.2 (list _ (fun _ _ => ty _)) (num _))) b _ _ h2 k2,
    ns (fun p => pair p (list _ (fun _ _ => str _)) (ty _)) c _ _ h3 k3]
theorem top (x) : U (PAIR_TYPE printingProg.ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE inferProg.INFER_INF_ENV_TYPE NUM)) x :=
  pair x (names _) (pair x.2 (env _) (num _))
end M22U
