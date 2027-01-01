import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32ProgDefs
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Backend.Ag32.Ag32Memory
import CakeML.Replay.EncoderProofs2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_prog
set_option autoImplicit false
open HOL
open ag32 (Decode Encode Next Run ag32_state instruction)
open ag32_memory (get_mem_word)
open prog (CODE_POOL SPEC rel_sequence)
open set_sep (SPLIT STAR)

/- HOL4: v2w [F] = 0w ∧ v2w [T] = 1w -/
theorem v2w_F_T {α β : Type} [Nonempty α] [Nonempty β] :
    (v2w [False] : word α) = n2w 0 ∧ (v2w [True] : word β) = n2w 1 := by replayed

/- HOL4: ∀y s. ag32_proj' y s ⊆ ag32_proj s -/
theorem ag32_proj'_SUBSET_ag32_proj (y : Prop × (word (Fin 32) → Prop) × Prop) (s : ag32_state) :
    SUBSET (ag32_proj' y s) (ag32_proj s) := by replayed

/- HOL4: ∀x s. SPLIT (ag32_proj s) (ag32_proj' x s,ag32_proj'' x s) -/
theorem SPLIT_ag32_proj (x : Prop × (word (Fin 32) → Prop) × Prop) (s : ag32_state) :
    SPLIT (ag32_proj s) (ag32_proj' x s, ag32_proj'' x s) := by replayed

/- HOL4: ∀u s. u ⊆ ag32_proj s ⇔ ∃y. u = ag32_proj' y s -/
theorem SUBSET_ag32_proj (u : ag32_el → Prop) (s : ag32_state) :
    SUBSET u (ag32_proj s) = ∃ y, u = ag32_proj' y s := by replayed

/- HOL4: ∀s u v. SPLIT (ag32_proj s) (u,v) ⇔ ∃y. u = ag32_proj' y s ∧ v = ag32_proj'' y s -/
theorem SPLIT_ag32_proj_EXISTS (s : ag32_state) (u : ag32_el → Prop) (v : ag32_el → Prop) :
    SPLIT (ag32_proj s) (u, v) = ∃ y, u = ag32_proj' y s ∧ v = ag32_proj'' y s := by replayed

/- HOL4: (∀x s. aPc x ∈ ag32_proj s ⇔ x = s.PC) ∧ (∀x s. aPc x ∈ ag32_proj' (fs,ms,pc) s ⇔ x = s.PC ∧ pc) ∧ (∀x s. aPc x ∈ ag32_proj'' (fs,ms,pc) s ⇔ x = s.PC ∧ ¬pc) ∧
  (∀x s. aState x ∈ ag32_proj s ⇔ x = s) ∧ (∀x s. aState x ∈ ag32_proj' (fs,ms,pc) s ⇔ x = s ∧ fs) ∧ (∀x s. aState x ∈ ag32_proj'' (fs,ms,pc) s ⇔ x = s ∧ ¬fs) ∧
  (∀p x s. aMem p x ∈ ag32_proj s ⇔ x = s.MEM p) ∧ (∀p x s. aMem p x ∈ ag32_proj' (fs,ms,pc) s ⇔ x = s.MEM p ∧ p ∈ ms) ∧
  ∀p x s. aMem p x ∈ ag32_proj'' (fs,ms,pc) s ⇔ x = s.MEM p ∧ p ∉ ms -/
theorem IN_ag32_proj (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) :
    (∀ (x : word (Fin 32)) (s : ag32_state), IN (ag32_el.aPc x) (ag32_proj s) = (x = ag32_state.PC s)) ∧
      (∀ (x : word (Fin 32)) (s : ag32_state),
          IN (ag32_el.aPc x) (ag32_proj' (fs, ms, pc) s) = (x = ag32_state.PC s ∧ pc)) ∧
        (∀ (x : word (Fin 32)) (s : ag32_state),
            IN (ag32_el.aPc x) (ag32_proj'' (fs, ms, pc) s) = (x = ag32_state.PC s ∧ ¬pc)) ∧
          (∀ (x s : ag32_state), IN (ag32_el.aState x) (ag32_proj s) = (x = s)) ∧
            (∀ (x s : ag32_state), IN (ag32_el.aState x) (ag32_proj' (fs, ms, pc) s) = (x = s ∧ fs)) ∧
              (∀ (x s : ag32_state), IN (ag32_el.aState x) (ag32_proj'' (fs, ms, pc) s) = (x = s ∧ ¬fs)) ∧
                (∀ (p : word (Fin 32)) (x : word (Fin 8)) (s : ag32_state),
                    IN (ag32_el.aMem p x) (ag32_proj s) = (x = ag32_state.MEM s p)) ∧
                  (∀ (p : word (Fin 32)) (x : word (Fin 8)) (s : ag32_state),
                      IN (ag32_el.aMem p x) (ag32_proj' (fs, ms, pc) s) = (x = ag32_state.MEM s p ∧ IN p ms)) ∧
                    ∀ (p : word (Fin 32)) (x : word (Fin 8)) (s : ag32_state),
                      IN (ag32_el.aMem p x) (ag32_proj'' (fs, ms, pc) s) = (x = ag32_state.MEM s p ∧ ¬IN p ms) := by replayed

/- HOL4: ∀y y' s s'. ag32_proj'' y' s' = ag32_proj'' y s ⇒ y = y' -/
theorem ag32_proj''_11 (y : Prop × (word (Fin 32) → Prop) × Prop) (y' : Prop × (word (Fin 32) → Prop) × Prop) (s : ag32_state) (s' : ag32_state) :
    ag32_proj'' y' s' = ag32_proj'' y s → y = y' := by replayed

/- HOL4: (∀s. ag32_proj' (fs,ms,pc) s DELETE aState s = ag32_proj' (F,ms,pc) s) ∧
  (∀b s. ag32_proj' (fs,ms,pc) s DELETE aMem b (s.MEM b) = ag32_proj' (fs,ms DELETE b,pc) s) ∧
  ∀s. ag32_proj' (fs,ms,pc) s DELETE aPc s.PC = ag32_proj' (fs,ms,F) s -/
theorem DELETE_ag32_proj (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) :
    (∀ (s : ag32_state), DELETE (ag32_proj' (fs, ms, pc) s) (ag32_el.aState s) = ag32_proj' (False, ms, pc) s) ∧
      (∀ (b : word (Fin 32)) (s : ag32_state),
          DELETE (ag32_proj' (fs, ms, pc) s) (ag32_el.aMem b (ag32_state.MEM s b)) = ag32_proj' (fs, DELETE ms b, pc) s) ∧
        ∀ (s : ag32_state),
          DELETE (ag32_proj' (fs, ms, pc) s) (ag32_el.aPc (ag32_state.PC s)) = ag32_proj' (fs, ms, False) s := by replayed

/- HOL4: ag32_proj' (fs,ms,pc) s = ∅ ⇔ ¬fs ∧ ms = ∅ ∧ ¬pc -/
theorem EMPTY_ag32_proj (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) (s : ag32_state) :
    (ag32_proj' (fs, ms, pc) s = EMPTY) = (¬fs ∧ ms = EMPTY ∧ ¬pc) := by replayed

/- HOL4: SPEC AG32_MODEL p ∅ q ⇔
  ∀y s seq.
    p (ag32_proj' y s) ∧ rel_sequence (λx y. y = Next x) seq s ⇒
    ∃k. q (ag32_proj' y (seq k)) ∧ ag32_proj'' y s = ag32_proj'' y (seq k) -/
theorem AG32_SPEC_SEMANTICS (p : (ag32_el → Prop) → Prop) (q : (ag32_el → Prop) → Prop) :
    SPEC AG32_MODEL p EMPTY q =
      ∀ (y : Prop × (word (Fin 32) → Prop) × Prop) (s : ag32_state) (seq : Nat → ag32_state),
        p (ag32_proj' y s) ∧ rel_sequence (fun x y => y = Next x) seq s →
          ∃ k, q (ag32_proj' y (seq k)) ∧ ag32_proj'' y s = ag32_proj'' y (seq k) := by replayed

/- HOL4: (aD md * p) (ag32_proj' (fs,ms,pc) s) ⇔ md ⊆ ms ∧ p (ag32_proj' (fs,ms DIFF md,pc) s) -/
theorem aD_STAR_ag32_proj (md : word (Fin 32) → Prop) (p : (ag32_el → Prop) → Prop) (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) (s : ag32_state) :
    STAR (aD md) p (ag32_proj' (fs, ms, pc) s) = (SUBSET md ms ∧ p (ag32_proj' (fs, DIFF ms md, pc) s)) := by replayed

/- HOL4: ((aS t * p) (ag32_proj' (fs,ms,pc) s) ⇔ t = s ∧ fs ∧ p (ag32_proj' (F,ms,pc) s)) ∧
  ((aM b y * p) (ag32_proj' (fs,ms,pc) s) ⇔ y = s.MEM b ∧ b ∈ ms ∧ p (ag32_proj' (fs,ms DELETE b,pc) s)) ∧
  ((aD md * p) (ag32_proj' (fs,ms,pc) s) ⇔ md ⊆ ms ∧ p (ag32_proj' (fs,ms DIFF md,pc) s)) ∧
  ((aP q * p) (ag32_proj' (fs,ms,pc) s) ⇔ q = s.PC ∧ pc ∧ p (ag32_proj' (fs,ms,F) s)) ∧
  ((&g * p) (ag32_proj' (fs,ms,pc) s) ⇔ g ∧ p (ag32_proj' (fs,ms,pc) s)) -/
theorem STAR_ag32_proj (t : ag32_state) (p : (ag32_el → Prop) → Prop) (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) (s : ag32_state) (b : word (Fin 32)) (y : word (Fin 8)) (md : word (Fin 32) → Prop) (q : word (Fin 32)) (g : Prop) :
    STAR (aS t) p (ag32_proj' (fs, ms, pc) s) = (t = s ∧ fs ∧ p (ag32_proj' (False, ms, pc) s)) ∧
      STAR (aM b y) p (ag32_proj' (fs, ms, pc) s) =
          (y = ag32_state.MEM s b ∧ IN b ms ∧ p (ag32_proj' (fs, DELETE ms b, pc) s)) ∧
        STAR (aD md) p (ag32_proj' (fs, ms, pc) s) = (SUBSET md ms ∧ p (ag32_proj' (fs, DIFF ms md, pc) s)) ∧
          STAR (aP q) p (ag32_proj' (fs, ms, pc) s) = (q = ag32_state.PC s ∧ pc ∧ p (ag32_proj' (fs, ms, False) s)) ∧
            STAR (set_sep.cond g) p (ag32_proj' (fs, ms, pc) s) = (g ∧ p (ag32_proj' (fs, ms, pc) s)) := by replayed

/- HOL4: ∀x y z. x = z INSERT y ⇔ z INSERT y ⊆ x ∧ x DIFF (z INSERT y) = ∅ -/
theorem CODE_POOL_ag32_proj_LEMMA {α : Type} [Nonempty α] (x : α → Prop) (y : α → Prop) (z : α) :
    (x = INSERT z y) = (SUBSET (INSERT z y) x ∧ DIFF x (INSERT z y) = EMPTY) := by replayed

/- HOL4: CODE_POOL ag32_instr {(p,c)} (ag32_proj' (fs,ms,pc) s) ⇔
  {p + 3w; p + 2w; p + 1w; p} = ms ∧ ¬fs ∧ ¬pc ∧ s.MEM (p + 0w) = (7 >< 0) c ∧ s.MEM (p + 1w) = (15 >< 8) c ∧ s.MEM (p + 2w) = (23 >< 16) c ∧
  s.MEM (p + 3w) = (31 >< 24) c -/
theorem CODE_POOL_ag32_proj (p : word (Fin 32)) (c : word (Fin 32)) (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) (s : ag32_state) :
    CODE_POOL ag32_instr (INSERT (p, c) EMPTY) (ag32_proj' (fs, ms, pc) s) =
      (INSERT (word_add p (n2w 3)) (INSERT (word_add p (n2w 2)) (INSERT (word_add p (n2w 1)) (INSERT p EMPTY))) = ms ∧
        ¬fs ∧
          ¬pc ∧
            ag32_state.MEM s (word_add p (n2w 0)) = word_extract 7 0 c ∧
              ag32_state.MEM s (word_add p (n2w 1)) = word_extract 15 8 c ∧
                ag32_state.MEM s (word_add p (n2w 2)) = word_extract 23 16 c ∧
                  ag32_state.MEM s (word_add p (n2w 3)) = word_extract 31 24 c) := by replayed

/- HOL4: ∀p q.
    (∀fs ms pc s. ∃s'. p (ag32_proj' (fs,ms,pc) s) ⇒ Next s = s' ∧ q (ag32_proj' (fs,ms,pc) s') ∧ ag32_proj'' (fs,ms,pc) s = ag32_proj'' (fs,ms,pc) s') ⇒
    SPEC AG32_MODEL p ∅ q -/
theorem IMP_AG32_SPEC_LEMMA (p : (ag32_el → Prop) → Prop) (q : (ag32_el → Prop) → Prop) :
    (∀ (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) (s : ag32_state),
        ∃ s',
          p (ag32_proj' (fs, ms, pc) s) →
            Next s = s' ∧ q (ag32_proj' (fs, ms, pc) s') ∧ ag32_proj'' (fs, ms, pc) s = ag32_proj'' (fs, ms, pc) s') →
      SPEC AG32_MODEL p EMPTY q := by replayed

/- HOL4: ∀w. (31 >< 24) w @@ (23 >< 16) w @@ (15 >< 8) w @@ (7 >< 0) w = w -/
theorem BYTES_TO_WORD_LEMMA (w : word (Fin 32)) :
    word_concat (word_extract 31 24 w : word (Fin 8))
        (word_concat (word_extract 23 16 w : word (Fin 8))
            (word_concat (word_extract 15 8 w : word (Fin 8)) (word_extract 7 0 w : word (Fin 8)) : word (Fin 16)) :
          word (Fin 24)) =
      w := by replayed

/- HOL4: (∀fs ms pc s. ∃s'.
     (p' * CODE_POOL ag32_instr c) (ag32_proj' (fs,ms,pc) s) ⇒
     Next s = s' ∧ (q' * CODE_POOL ag32_instr c) (ag32_proj' (fs,ms,pc) s') ∧
     ag32_proj'' (fs,ms,pc) s = ag32_proj'' (fs,ms,pc) s') ⇒
  SPEC AG32_MODEL p' c q' -/
theorem IMP_AG32_SPEC (p' : (ag32_el → Prop) → Prop) (c : word (Fin 32) × word (Fin 32) → Prop) (q' : (ag32_el → Prop) → Prop) :
    (∀ (fs : Prop) (ms : word (Fin 32) → Prop) (pc : Prop) (s : ag32_state),
        ∃ s',
          STAR p' (CODE_POOL ag32_instr c) (ag32_proj' (fs, ms, pc) s) →
            Next s = s' ∧
              STAR q' (CODE_POOL ag32_instr c) (ag32_proj' (fs, ms, pc) s') ∧
                ag32_proj'' (fs, ms, pc) s = ag32_proj'' (fs, ms, pc) s') →
      SPEC AG32_MODEL p' c q' := by replayed

/- HOL4: mem_unchanged md m m -/
theorem mem_unchanged_same {α β : Type} [Nonempty α] [Nonempty β] (md : α → Prop) (m : α → β) :
    mem_unchanged md m m := by replayed

/- HOL4: ∀w ast.
    ast = Decode w ⇒
    mem_unchanged md (Run ast s).MEM s.MEM ⇒
    SPEC AG32_MODEL (aS s * aD md * aPC p) {(p,w)} (aS (Run ast s) * aD md * aP (Run ast s).PC) -/
theorem ANY_AG32_SPEC_LEMMA (md : word (Fin 32) → Prop) (s : ag32_state) (p : word (Fin 32)) (w : word (Fin 32)) (ast : instruction) :
    ast = Decode w →
      mem_unchanged md (ag32_state.MEM (Run ast s)) (ag32_state.MEM s) →
        SPEC AG32_MODEL (STAR (STAR (aS s) (aD md)) (aPC p)) (INSERT (p, w) EMPTY)
          (STAR (STAR (aS (Run ast s)) (aD md)) (aP (ag32_state.PC (Run ast s)))) := by replayed

/- HOL4: ∀w ast.
    ast = Decode w ⇒
    (aligned 2 s.PC ⇒ aligned 2 (Run ast s).PC) ∧ mem_unchanged md (Run ast s).MEM s.MEM ⇒
    SPEC AG32_MODEL (aS s * aD md * aPC p) {(p,w)} (aS (Run ast s) * aD md * aPC (Run ast s).PC) -/
theorem ANY_AG32_SPEC (s : ag32_state) (md : word (Fin 32) → Prop) (p : word (Fin 32)) (w : word (Fin 32)) (ast : instruction) :
    ast = Decode w →
      (aligned 2 (ag32_state.PC s) → aligned 2 (ag32_state.PC (Run ast s))) ∧
          mem_unchanged md (ag32_state.MEM (Run ast s)) (ag32_state.MEM s) →
        SPEC AG32_MODEL (STAR (STAR (aS s) (aD md)) (aPC p)) (INSERT (p, w) EMPTY)
          (STAR (STAR (aS (Run ast s)) (aD md)) (aPC (ag32_state.PC (Run ast s)))) := by replayed

/- HOL4: SPEC AG32_MODEL (aS s * aD md * aPC p) c (post s.PC) ⇒ SPEC AG32_MODEL (aS s * aD md * aPC p) c (post p) -/
theorem SPEC_AG32_FIX_POST_PC (s : ag32_state) (md : word (Fin 32) → Prop) (p : word (Fin 32)) (c : word (Fin 32) × word (Fin 32) → Prop) (post : word (Fin 32) → (ag32_el → Prop) → Prop) :
    SPEC AG32_MODEL (STAR (STAR (aS s) (aD md)) (aPC p)) c (post (ag32_state.PC s)) →
      SPEC AG32_MODEL (STAR (STAR (aS s) (aD md)) (aPC p)) c (post p) := by replayed

/- HOL4: ∀a xs p x. LENGTH xs < 2 ** 30 ⇒ ((p,x) ∈ code_set a xs ⇔ ∃i. p = a + n2w (4 * i) ∧ x = xs❲i❳ ∧ i < LENGTH xs) -/
theorem IN_code_set {α : Type} [Nonempty α] (a : word (Fin 32)) (xs : List α) (p : word (Fin 32)) (x : α) :
    LENGTH xs < 2 ^ 30 → IN (p, x) (code_set a xs) = ∃ i, p = word_add a (n2w (4 * i)) ∧ x = EL i xs ∧ i < LENGTH xs := by replayed

/- HOL4: SPEC AG32_MODEL (aS s * aD md * aPC s.PC) (code_set a (MAP Encode instr_list)) (aS s1 * aD md1 * other) ⇒
  LENGTH instr_list < 2 ** 30 ⇒
  (∀k. k < LENGTH instr_list ⇒ get_mem_word s.MEM (a + n2w (4 * k)) = Encode instr_list❲k❳) ∧ byte_aligned s.PC ∧
  DISJOINT md {a + n2w k | k DIV 4 < LENGTH instr_list} ⇒
  ∃k. FUNPOW Next k s = s1 -/
theorem SPEC_IMP_FUNPOW_Next (s : ag32_state) (md : word (Fin 32) → Prop) (a : word (Fin 32)) (instr_list : List instruction) (s1 : ag32_state) (md1 : word (Fin 32) → Prop) (other : (ag32_el → Prop) → Prop) :
    SPEC AG32_MODEL (STAR (STAR (aS s) (aD md)) (aPC (ag32_state.PC s))) (code_set a (MAP Encode instr_list))
        (STAR (STAR (aS s1) (aD md1)) other) →
      LENGTH instr_list < 2 ^ 30 →
        (∀ (k : Nat),
              k < LENGTH instr_list →
                get_mem_word (ag32_state.MEM s) (word_add a (n2w (4 * k))) = Encode (EL k instr_list)) ∧
            byte_aligned (ag32_state.PC s) ∧
              DISJOINT md (GSPEC fun k => (word_add a (n2w k), k / 4 < LENGTH instr_list)) →
          ∃ k, FUNPOW Next k s = s1 := by replayed

end ag32_prog
