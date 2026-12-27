import CakeML.Aux.M16PartZ.MipsCode

noncomputable section
namespace Aux.M16PartZ
open Classical HOL semanticPrimitives mlstring ml_prog «namespace» ast
open ml_translator hiding Eq And
open Aux.M5PartA
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

open mips_target ag32Prog

def ListNames (c : env_ctor) :=
  nsLookup c (.Short (mlit "[]")) = some (0, TypeStamp (mlit "[]") 1 0) ∧
  nsLookup c (.Short (mlit "::")) = some (2, TypeStamp (mlit "::") 1 1)

def Produces (P : v → Prop) :=
  ∃ ks : List Key, ∀ c, Supports c ks → ListNames c →
    ∃ e, ∀ env : sem_env v, env.c = c → Eval env e P

theorem produced {P : v → Prop} (h : Produces P) : ∃ u, P u := by
  obtain ⟨ks, h⟩ := h
  let c : env_ctor := .Bind
    [(mlit "[]", 0, TypeStamp (mlit "[]") 1 0), (mlit "::", 2, TypeStamp (mlit "::") 1 1)]
    [(mlit "", dict ks)]
  have hc : Supports c ks := by
    intro k hk
    obtain ⟨n, hn⟩ := dictSupports ks k hk
    exact ⟨.Long (mlit "") n, by simp [c, nsLookup, ALOOKUP, hn]⟩
  have hl : ListNames c := by
    have ne : mlit "[]" ≠ mlit "::" := by
      intro e
      exact (show HOL.lit "[]" ≠ HOL.lit "::" by decide) (mlstring.implode.inj e)
    simp [ListNames, c, nsLookup, ALOOKUP, ne]
  obtain ⟨e,he⟩ := h c hc hl
  obtain ⟨u,_,_,_,hu⟩ := he ⟨.Bind [] [],c⟩ rfl [] (fun _ _ => False)
  exact ⟨u,hu⟩

theorem byteList (xs : List word8) : Produces (LIST_TYPE WORD xs) := by
  refine ⟨[], fun c _ hl => ?_⟩
  induction xs with
  | nil =>
    exact ⟨Con (some (.Short (mlit "[]"))) [], fun env hc =>
      listNil WORD (by unfold lookup_cons; rw [hc]; exact hl.1)⟩
  | cons x xs ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨Con (some (.Short (mlit "::"))) [Lit (.Word8 x), e], fun env hc => ?_⟩
    apply listCons (by unfold lookup_cons; rw [hc]; exact hl.2) _ (he env hc)
    exact litEval (by simp [WORD, WORD_v, _root_.Aux.dimindex_8, w2w, n2w, w2n])

theorem boolean (p : Prop) : Produces (BOOL p) := by
  refine ⟨[], fun _ _ _ => ?_⟩
  by_cases h : p
  · exact ⟨yesNo 0, fun env _ => by simpa [h] using yesEval env⟩
  · exact ⟨yesNo 1, fun env _ => by simpa [h] using noEval env⟩

variable {α β : Type} {R : α → v → Prop} {S : β → v → Prop} {f : α → β} {norm : α → α}

/-- Compile a finite set of input classes into a chain of CakeML conditionals. -/
theorem branches (test : ∀ x, Detect R norm x) (out : ∀ x, Produces (S (f x)))
    (eq : ∀ x, f (norm x) = f x) (xs : List α) :
    ∃ ks : List Key, ∀ c, Supports c ks → ListNames c →
    ∃ e, ∀ (env : sem_env v) x u, env.c = c → nsLookup env.v (.Short (mlit "")) = some u →
      R x u → norm x ∈ xs → Eval env e (S (f x)) := by
  induction xs with
  | nil => exact ⟨[], fun _ _ _ => ⟨yesNo 0, by simp⟩⟩
  | cons y ys ih =>
    obtain ⟨ks,ih⟩ := ih
    by_cases h : ∃ z, norm z = y
    · obtain ⟨z,rfl⟩ := h
      obtain ⟨ts,ht⟩ := test z
      obtain ⟨os,ho⟩ := out z
      refine ⟨ts ++ (os ++ ks), fun c hc hl => ?_⟩
      obtain ⟨t,ht⟩ := ht c hc.left
      obtain ⟨a,ha⟩ := ho c hc.right.left hl
      obtain ⟨b,hb⟩ := ih c hc.right.right hl
      refine ⟨If t a b, fun env x u he hv hr hm => ?_⟩
      apply ifBool (ht x u hr env he hv)
      · intro h
        rw [← eq x, ← h, eq z]
        exact ha env he
      · intro h
        exact hb env x u he hv hr ((List.mem_cons.mp hm).resolve_left (Ne.symm h))
    · refine ⟨ks, fun c hc hl => ?_⟩
      obtain ⟨e,he⟩ := ih c hc hl
      exact ⟨e, fun env x u hec hv hr hm =>
        he env x u hec hv hr ((List.mem_cons.mp hm).resolve_left (fun e => h ⟨x,e⟩))⟩

theorem finiteArrow (cover : Covers norm) (test : ∀ x, Detect R norm x)
    (out : ∀ x, Produces (S (f x))) (eq : ∀ x, f (norm x) = f x) :
    Produces (Arrow R S f) := by
  obtain ⟨xs,hx⟩ := cover
  obtain ⟨ks,h⟩ := branches test out eq xs
  refine ⟨ks, fun c hc hl => ?_⟩
  obtain ⟨e,he⟩ := h c hc hl
  refine ⟨Fun (mlit "") e, fun env hec => ?_⟩
  apply Eval_Fun
  intro u x hu
  refine he (write (mlit "") u env) x u hec ?_ hu (hx x)
  cases env with | mk a b => cases a <;> simp [write, nsBind, nsLookup, ALOOKUP]

theorem encClosure :
    ∃ u, Arrow ASM_ASM_TYPE (LIST_TYPE WORD) mips_enc u :=
  produced (finiteArrow coverAsm detectAsm (fun x => byteList (mips_enc x)) encCap)

theorem immClosure :
    ∃ u, Arrow (std_prelude.SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE)
      (Arrow INT BOOL) mips_config.valid_imm u := by
  apply produced
  apply finiteArrow coverSum detectSum
  · intro b
    exact finiteArrow coverInt detectInt (fun i => boolean (mips_config.valid_imm b i)) (immClip b)
  · intro b; rw [normSumEq]

end Aux.M16PartZ
