import CakeML.Characteristic.Cf

noncomputable section
open Classical
namespace cfTactics
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfStore cfNormalise cfApp



/- HOL4: !H Q R.
    H ==>> Q v * GC /\ R Q ==>
    local (\H' Q'. H' ==>> Q' v /\ R Q') H Q -/
theorem xret_lemma (v : res) : ∀ H (Q : res → hprop) (R : (res → hprop) → Prop),
    SEP_IMP H (STAR (Q v) GC) ∧ R Q →
    cfHeaps.local (fun H' Q' => SEP_IMP H' (Q' v) ∧ R Q') H Q := by
  intro H Q R hpre h hh
  obtain ⟨u, w, hsplit, hq, hgc⟩ := hpre.1 h hh
  refine ⟨Q v, GC, Q, ⟨u, w, hsplit, hq, hgc⟩, ?_, ?_⟩
  · exact ⟨fun _ hu => hu, hpre.2⟩
  · intro r h' hh'
    exact hh'

/- HOL4: ∀H Q. H ==>> Q v * GC ⇒ local (λH' Q'. H' ==>> Q' v) H Q -/
theorem xret_lemma1 (v : res) : ∀ H (Q : res → hprop), SEP_IMP H (STAR (Q v) GC) →
    cfHeaps.local (fun H' Q' => SEP_IMP H' (Q' v)) H Q := by
  intro H Q hpre h hh
  obtain ⟨u, w, hsplit, hq, hgc⟩ := hpre h hh
  refine ⟨Q v, GC, Q, ⟨u, w, hsplit, hq, hgc⟩, ?_, ?_⟩
  · exact fun _ hu => hu
  · intro r h' hh'
    exact hh'

/- HOL4: !v H. local (\H' Q'. H' ==>> Q' v) H (\x. cond (x = v) * H) -/
theorem xret_lemma_unify : ∀ v H, cfHeaps.local (fun H' Q' => SEP_IMP H' (Q' v)) H
    (fun x => STAR (set_sep.cond (x = v)) H) := by
  intro v H h hh
  refine ⟨H, GC, (fun x => STAR (set_sep.cond (x = v)) H), ?_, ?_, ?_⟩
  · refine ⟨h, EMPTY, ?_, hh, ?_⟩
    · change UNION h EMPTY = h ∧ DISJOINT h EMPTY
      constructor
      · funext x
        simp [UNION, EMPTY]
      · unfold DISJOINT INTER EMPTY
        funext x
        apply propext
        simp [INTER, EMPTY]
    · change ∃ K : hprop, K EMPTY
      exact ⟨fun _ => True, trivial⟩
  · intro h' hh'
    refine ⟨EMPTY, h', ?_, ?_, hh'⟩
    · change UNION EMPTY h' = h' ∧ DISJOINT EMPTY h'
      constructor
      · funext x
        simp [UNION, EMPTY]
      · unfold DISJOINT INTER EMPTY
        funext x
        apply propext
        simp [INTER, EMPTY]
    · simp [set_sep.cond]
  · intro r h' hh'
    exact hh'

/- HOL4: !v H Q R.
      H ==>> Q v /\ R Q ==>
      local (\H' Q'. H' ==>> Q' v /\ R Q') H Q -/
theorem xret_no_gc_lemma : ∀ v H (Q : res → hprop) (R : (res → hprop) → Prop),
    SEP_IMP H (Q v) ∧ R Q →
    cfHeaps.local (fun H' Q' => SEP_IMP H' (Q' v) ∧ R Q') H Q := by
  intro v H Q R hpre h hh
  refine ⟨H, GC, Q, ?_, ?_, ?_⟩
  · refine ⟨h, EMPTY, ?_, hh, ?_⟩
    · change UNION h EMPTY = h ∧ DISJOINT h EMPTY
      constructor
      · funext x
        simp [UNION, EMPTY]
      · unfold DISJOINT INTER EMPTY
        funext x
        apply propext
        simp [INTER, EMPTY]
    · change ∃ K : hprop, K EMPTY
      exact ⟨fun _ => True, trivial⟩
  · exact hpre
  · intro r h' hh'
    exact hh'

/- HOL4: INT i (Litv (IntLit k)) = (i = k) -/
theorem INT_Litv (i k : Int) : ml_translator.INT i (Litv (IntLit k)) ↔ i = k := by
  simp [ml_translator.INT, ml_translator.INT_v, eq_comm]

/- HOL4: NUM n (Litv (IntLit k)) = (k = &n) -/
theorem NUM_Litv (n : Nat) (k : Int) : ml_translator.NUM n (Litv (IntLit k)) ↔ k = (n : Int) := by
  simp [ml_translator.NUM, ml_translator.NUM_v]

/- HOL4: CHAR c (Litv (Char c')) = (c = c') -/
theorem CHAR_Litv (c c' : char) : ml_translator.CHAR c (Litv (.Char c')) ↔ c = c' := by
  simp [ml_translator.CHAR, ml_translator.CHAR_v, eq_comm]

/- HOL4: STRING_TYPE s (Litv (StrLit s')) = (s = s') -/
theorem STRING_Litv (s s' : mlstring) : ml_translator.STRING_TYPE s (Litv (StrLit s')) ↔ s = s' := by
  simp [ml_translator.STRING_TYPE, ml_translator.STRING_v, eq_comm]

/- HOL4: WORD w (Litv (Word8 w')) = (w = w') -/
theorem WORD8_Litv (w w' : word8) : @ml_translator.WORD (Fin 8) w (Litv (Word8 w')) ↔ w = w' := by
  simp [ml_translator.WORD, ml_translator.WORD_v, Aux.dimindex_8, w2w, eq_comm]

/- HOL4: WORD w (Litv (Word64 w')) = (w = w') -/
theorem WORD64_Litv (w w' : word64) : @ml_translator.WORD (Fin 64) w (Litv (Word64 w')) ↔ w = w' := by
  simp [ml_translator.WORD, ml_translator.WORD_v, Aux.dimindex_64, w2w, eq_comm]

/- HOL4: UNIT_TYPE () (Conv NONE []) = T -/
theorem UNIT_Conv : ml_translator.UNIT_TYPE () (Conv none []) ↔ True := by
  simp [ml_translator.UNIT_TYPE, ml_translator.UNIT_v]

/- HOL4: BOOL T (Conv (SOME (TypeStamp «True» bool_type_num 1)) []) = T -/
theorem BOOL_T_Conv : ml_translator.BOOL True
    (Conv (some (TypeStamp (mlit "True") bool_type_num 1)) []) ↔ True := by
  simp [ml_translator.BOOL, ml_translator.BOOL_v, Boolv]

/- HOL4: BOOL F (Conv (SOME (TypeStamp «False» bool_type_num 0)) []) = T -/
theorem BOOL_F_Conv : ml_translator.BOOL False
    (Conv (some (TypeStamp (mlit "False") bool_type_num 0)) []) ↔ True := by
  simp [ml_translator.BOOL, ml_translator.BOOL_v, Boolv]

/- HOL4: BOOL b (Boolv bv) = (b = bv) -/
theorem BOOL_Boolv (b bv : Prop) : ml_translator.BOOL b (Boolv bv) ↔ (b ↔ bv) := by
  by_cases hb : b <;> by_cases hv : bv <;> simp [ml_translator.BOOL, ml_translator.BOOL_v, Boolv, hb, hv]

/- HOL4: !envC pat insts v.
     (?insts wildcards. v_of_pat_norest envC pat insts wildcards = SOME v) <=>
     (?insts wildcards. LENGTH insts = LENGTH (pat_bindings pat) /\
                        LENGTH wildcards = pat_wildcards pat /\
                        v_of_pat_norest envC pat insts wildcards = SOME v) -/
theorem exists_v_of_pat_norest_length {α : Type} : ∀ envC pat (_insts : α) v,
    (∃ insts wildcards, v_of_pat_norest envC pat insts wildcards = some v) ↔
    ∃ insts wildcards, LENGTH insts = LENGTH (pat_bindings pat) ∧
      LENGTH wildcards = pat_wildcards pat ∧ v_of_pat_norest envC pat insts wildcards = some v := by
  intro envC pat insts v
  constructor
  · rintro ⟨is, ws, hm⟩
    exact ⟨is, ws, v_of_pat_norest_insts_length _ _ _ _ _ hm,
      v_of_pat_norest_wildcards_count _ _ _ _ _ hm, hm⟩
  · rintro ⟨is, ws, _, _, hm⟩
    exact ⟨is, ws, hm⟩

/- HOL4: !envC pat insts v P.
     (!insts wildcards. v_of_pat_norest envC pat insts wildcards = SOME v ==> P insts) <=>
     (!insts wildcards. LENGTH insts = LENGTH (pat_bindings pat) ==>
                        LENGTH wildcards = pat_wildcards pat ==>
                        v_of_pat_norest envC pat insts wildcards = SOME v ==>
                        P insts) -/
theorem forall_v_of_pat_norest_length {α : Type} : ∀ envC pat (_insts : α) x (P : List v → Prop),
    (∀ insts wildcards, v_of_pat_norest envC pat insts wildcards = some x → P insts) ↔
    ∀ insts wildcards, LENGTH insts = LENGTH (pat_bindings pat) →
      LENGTH wildcards = pat_wildcards pat →
      v_of_pat_norest envC pat insts wildcards = some x → P insts := by
  intro envC pat insts x P
  constructor
  · intro h is ws _ _ hm
    exact h is ws hm
  · intro h is ws hm
    exact h is ws (v_of_pat_norest_insts_length _ _ _ _ _ hm)
      (v_of_pat_norest_wildcards_count _ _ _ _ _ hm) hm

/- HOL4: BOOL T (Conv (SOME (TypeStamp «True» 0 1)) []) ⇔ T -/
theorem BOOL_T : ml_translator.BOOL True (Conv (some (TypeStamp (mlit "True") 0 1)) []) ↔ True := by
  simp [ml_translator.BOOL, ml_translator.BOOL_v, Boolv, bool_type_num]

/- HOL4: BOOL F (Conv (SOME (TypeStamp «False» 0 0)) []) ⇔ T -/
theorem BOOL_F : ml_translator.BOOL False (Conv (some (TypeStamp (mlit "False") 0 0)) []) ↔ True := by
  simp [ml_translator.BOOL, ml_translator.BOOL_v, Boolv, bool_type_num]

end cfTactics
