import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Characteristic.CfApp
namespace Aux.M6PartA
open HOL mlstring ast «namespace» semanticPrimitives ml_prog cfHeapsBase cfStore cfApp set_sep evaluate ml_monad_translatorBase
open ml_translator hiding Eq And
open Classical
set_option maxHeartbeats 1000000
variable {φ : Type}

variable {α : Type}

theorem comm (A B : HOL.set (HOL.set α)) : STAR A B = STAR B A := by
  funext s
  apply propext
  constructor <;> rintro ⟨a,b,h,ha,hb⟩ <;> exact ⟨b,a,(SPLIT_SYM _ _ _).mp h,hb,ha⟩

theorem assoc (A B C : HOL.set (HOL.set α)) : STAR (STAR A B) C = STAR A (STAR B C) := by
  have step (P Q R : HOL.set (HOL.set α)) (s) : STAR (STAR P Q) R s → STAR P (STAR Q R) s := by
    rintro ⟨x,c,h,⟨a,b,h',ha,hb⟩,hc⟩
    have ht := SPLIT2_SPLIT3 _ _ _ _ _ ⟨h,h'⟩
    exact ⟨a,_,SPLIT_of_SPLIT3_2u3 _ _ _ _ ht,ha,b,c,⟨rfl,ht.2.2.1⟩,hb,hc⟩
  funext s
  apply propext
  refine ⟨step _ _ _ _,?_⟩
  rw [comm A, comm B C, comm (STAR A B), comm A B]
  exact step _ _ _ _

theorem zero (A : HOL.set (HOL.set α)) : STAR emp A = A := by
  funext s
  apply propext
  constructor
  · rintro ⟨_,b,h,rfl,hb⟩
    rwa [← (SPLIT_emp1 _ _).mp h]
  · exact fun h => ⟨EMPTY,s,(SPLIT_emp1 _ _).mpr rfl,rfl,h⟩

theorem pureStar (A : HOL.set (HOL.set α)) (p : Prop) (s) :
    STAR (set_sep.cond p) A s ↔ p ∧ A s := by
  constructor
  · rintro ⟨_,b,h,⟨rfl,hp⟩,hb⟩
    rwa [← (SPLIT_emp1 _ _).mp h, and_iff_right hp]
  · exact fun h => ⟨EMPTY,s,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,h.1⟩,h.2⟩

theorem bytes (A : List word8 → hprop) (bs : List Prop) (H : hprop) (h : heap) :
    STAR (SEP_EXISTS fun ws => STAR (A ws) (set_sep.cond (BITS_BYTES bs ws))) H h ↔
      ∃ ws, STAR (A ws) H h ∧ bs = bytes_to_bits ws := by
  constructor
  · rintro ⟨x,y,hxy,⟨ws,hx⟩,hy⟩
    rw [comm,pureStar] at hx
    exact ⟨ws,⟨x,y,hxy,hx.2,hy⟩,hx.1⟩
  · rintro ⟨ws,⟨x,y,hxy,hx,hy⟩,he⟩
    exact ⟨x,y,hxy,⟨ws,by dsimp only; rw [comm,pureStar]; exact ⟨he,hx⟩⟩,hy⟩

theorem wcell (l : Nat) (ws : List word8) : W8ARRAY (Loc True l) ws = cell l (W8array ws) := by
  funext s
  apply propext
  simp [W8ARRAY, SEP_EXISTS, pureStar]

theorem wlookup (l : Nat) (ws : List word8) (p : ffi_proj φ) (s : state φ) (H : hprop)
    (h : STAR (W8ARRAY (Loc True l) ws) H (st2heap p s)) :
    l < LENGTH s.refs ∧ ∀ junk, store_lookup l (s.refs ++ junk) = some (W8array ws) := by
  rw [wcell] at h
  have hl := store2heap_IN_LENGTH _ _ _ (st2heap_CELL_MEM _ _ _ _ _ h)
  refine ⟨hl, fun junk => ?_⟩
  change l < s.refs.length at hl
  rw [store_lookup, if_pos (by simp [LENGTH]; omega), STATE_EXTRACT_FROM_HPROP _ _ _ _ _ h junk]


theorem fresh {σ : Type} {p : ffi_proj φ} {s : state φ} {H K : σ → hprop} {st : σ}
    {j cells : store v} {po : Nat → Nat → Prop} {t : state φ} {u : σ}
    (h : K st (store2heap_aux (LENGTH (s.refs ++ j)) cells))
    (hf : REFS_PRED_FRAME True ((fun x => STAR (K x) (H x)),p)
      (st,{s with refs := s.refs ++ j ++ cells,ptr_eq_oracle := po}) (u,t)) :
    REFS_PRED_FRAME True (H,p) (st,s) (u,t) := by
  obtain ⟨rs,o,ht⟩ := hf.1 trivial
  refine ⟨fun _ => ⟨rs,o,ht⟩,hf.2.1,hf.2.2.1,?_⟩
  intro F hF
  have hj := STATE_APPEND_JUNK _ p s s.refs j hF
  have ha := hf.2.2.2 (STAR F GC)
  dsimp only at ha
  rw [assoc,← assoc (H st)] at ha
  specialize ha ⟨_,_,(SPLIT_SYM _ _ _).mp (st2heap_SPLIT p {s with refs := s.refs ++ j} cells),h,hj⟩
  rw [assoc (K u),← assoc (H u),comm (K u)] at ha
  exact GC_ABSORB_L _ _ _ (GC_ABSORB_L _ _ _ ha)

theorem freshPred {σ : Type} {p : ffi_proj φ} {s : state φ} {H K : σ → hprop} {st : σ}
    {j cells : store v} {po : Nat → Nat → Prop}
    (h : K st (store2heap_aux (LENGTH (s.refs ++ j)) cells)) (hs : REFS_PRED (H,p) st s) :
    REFS_PRED ((fun x => STAR (K x) (H x)),p) st
      {s with refs := s.refs ++ j ++ cells,ptr_eq_oracle := po} := by
  unfold REFS_PRED
  dsimp only
  rw [assoc]
  exact ⟨_,_,(SPLIT_SYM _ _ _).mp (st2heap_SPLIT p {s with refs := s.refs ++ j} cells),h,
    REFS_PRED_append j _ _ _ hs⟩
theorem rotate (A B C : HOL.set (HOL.set α)) : STAR A (STAR B C) = STAR B (STAR A C) := by
  rw [← assoc,comm A B,assoc]
end Aux.M6PartA
