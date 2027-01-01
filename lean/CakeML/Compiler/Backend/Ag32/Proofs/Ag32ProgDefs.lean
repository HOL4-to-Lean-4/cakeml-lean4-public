import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Backend.Ag32.Ag32MemoryDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_prog
open HOL
open ag32 (Next ag32_state)
open set_sep (SEP_EQ SEP_EXISTS STAR)

inductive ag32_el where
  | aState (_ : ag32_state)
  | aMem (_ : word (Fin 32)) (_ : word (Fin 8))
  | aPc (_ : word (Fin 32))
  deriving Inhabited

/- HOL4: ∀a w.
    ag32_instr (a,w) =
    {aMem (a + 3w) ((31 >< 24) w); aMem (a + 2w) ((23 >< 16) w); aMem (a + 1w) ((15 >< 8) w);
     aMem (a + 0w) ((7 >< 0) w)} -/
def ag32_instr : word (Fin 32) × word (Fin 32) → ag32_el → Prop
  | (a, w) =>
    INSERT (ag32_el.aMem (word_add a (n2w 3)) (word_extract 31 24 w))
      (INSERT (ag32_el.aMem (word_add a (n2w 2)) (word_extract 23 16 w))
        (INSERT (ag32_el.aMem (word_add a (n2w 1)) (word_extract 15 8 w))
          (INSERT (ag32_el.aMem (word_add a (n2w 0)) (word_extract 7 0 w)) EMPTY)))

/- HOL4: ∀fs ms pc s.
    ag32_proj' (fs,ms,pc) s =
    (if fs then {aState s} else ∅) ∪ IMAGE (λa. aMem a (s.MEM a)) ms ∪ if pc then {aPc s.PC} else ∅ -/
def ag32_proj' : Prop × (word (Fin 32) → Prop) × Prop → ag32_state → ag32_el → Prop
  | (fs, ms, pc), s =>
    UNION
      (UNION (if fs then INSERT (ag32_el.aState s) EMPTY else EMPTY)
        (IMAGE (fun a => ag32_el.aMem a (ag32_state.MEM s a)) ms))
      (if pc then INSERT (ag32_el.aPc (ag32_state.PC s)) EMPTY else EMPTY)

/- HOL4: ∀s. ag32_proj s = ag32_proj' (T,𝕌(:word32),T) s -/
def ag32_proj (s : ag32_state) : ag32_el → Prop := ag32_proj' (True, UNIV, True) s

/- HOL4: ∀x s. ag32_proj'' x s = ag32_proj s DIFF ag32_proj' x s -/
def ag32_proj'' (x : Prop × (word (Fin 32) → Prop) × Prop) (s : ag32_state) : ag32_el → Prop :=
  DIFF (ag32_proj s) (ag32_proj' x s)

/- HOL4: AG32_MODEL = (ag32_proj,(λx y. y = Next x),ag32_instr,$=,K F) -/
def AG32_MODEL : (ag32_state → ag32_el → Prop) ×
  (ag32_state → ag32_state → Prop) ×
    (word (Fin 32) × word (Fin 32) → ag32_el → Prop) × (ag32_state → ag32_state → Prop) × (ag32_state → Prop) :=
  (ag32_proj, fun x y => y = Next x, ag32_instr, Eq, K False)

/- HOL4: ∀x. aP x = SEP_EQ {aPc x} -/
def aP (x : word (Fin 32)) : (ag32_el → Prop) → Prop := SEP_EQ (INSERT (ag32_el.aPc x) EMPTY)

/- HOL4: ∀a x. aM a x = SEP_EQ {aMem a x} -/
def aM (a : word (Fin 32)) (x : word (Fin 8)) : (ag32_el → Prop) → Prop :=
  SEP_EQ (INSERT (ag32_el.aMem a x) EMPTY)

/- HOL4: ∀x. aS x = SEP_EQ {aState x} -/
def aS (x : ag32_state) : (ag32_el → Prop) → Prop := SEP_EQ (INSERT (ag32_el.aState x) EMPTY)

/- HOL4: ∀md m. aB md m = SEP_EQ {aMem a (m a) | a ∈ md} -/
def aB (md : word (Fin 32) → Prop) (m : word (Fin 32) → word (Fin 8)) : (ag32_el → Prop) → Prop :=
  SEP_EQ (GSPEC fun a => (ag32_el.aMem a (m a), IN a md))

/- HOL4: ∀md. aD md = SEP_EXISTS m. aB md m -/
def aD (md : word (Fin 32) → Prop) : (ag32_el → Prop) → Prop := SEP_EXISTS fun m => aB md m

/- HOL4: ∀x. aPC x = aP x * &aligned 2 x -/
def aPC (x : word (Fin 32)) : (ag32_el → Prop) → Prop := STAR (aP x) (set_sep.cond (aligned 2 x))

/- HOL4: ∀md m1 m2. mem_unchanged md m1 m2 ⇔ ∀a. a ∉ md ⇒ m1 a = m2 a -/
def mem_unchanged {α β : Type} (md : α → Prop) (m1 : α → β) (m2 : α → β) : Prop :=
  ∀ (a : α), ¬IN a md → m1 a = m2 a

/- HOL4: (∀a. code_set a [] = ∅) ∧ ∀a i is. code_set a (i::is) = (a,i) INSERT code_set (a + 4w) is -/
def code_set {α : Type} : word (Fin 32) → List α → word (Fin 32) × α → Prop
  | a, [] => EMPTY
  | a, i :: is => INSERT (a, i) (code_set (word_add a (n2w 4)) is)

end ag32_prog
