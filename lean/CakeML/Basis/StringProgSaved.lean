import CakeML.Basis.StringProg
import CakeML.Aux.MCUPartA.StringCerts

namespace StringProg
open HOL mlstring semanticPrimitives
open ml_translator hiding Eq And
open std_prelude (OPTION_TYPE ORDERING_TYPE)
open Aux.M7PartE Aux.MCUPartA

/- HOL4: ⊢ ((CHAR --> CHAR) --> STRING_TYPE --> STRING_TYPE) translate translate_v -/
theorem translate_v_thm :
    Arrow (Arrow CHAR CHAR) (Arrow STRING_TYPE STRING_TYPE) mlstring.translate translate_v := by
  refine clA fun f u1 h1 => funA fun s u2 h2 => ?_
  exact implodeE (apE (apE (apE (apE (varE rfl (translate_aux_cert CHAR f s (strlen s) 0 (Or.inr (by omega))))
    (varE rfl h1)) (varE rfl h2)) (litNum 0 (by decide))) (strlenE (varE rfl h2)))

/- HOL4: PRECONDITION (translate_aux_side v1 v4 v2 v3)
⊢ (Eq (CHAR --> a) v1 --> Eq STRING_TYPE v4 --> Eq NUM v2 --> Eq NUM v3 --> LIST_TYPE a) translate_aux translate_aux_v -/
theorem translate_aux_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) (v1 : char → α)
    (v4 : mlstring) (v2 : Nat) (v3 : Nat) :
    PRECONDITION (translate_aux_side v1 v4 v2 v3) →
    Arrow (ml_translator.Eq (Arrow CHAR a) v1)
      (Arrow (ml_translator.Eq STRING_TYPE v4)
        (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v3) (LIST_TYPE a))))
      mlstring.translate_aux translate_aux_v := by
  intro h
  exact eqStep (translate_aux_cert a v1 v4 v3 v2 h) fun _ h => eqStep h fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: ⊢ ((CHAR --> BOOL) --> STRING_TYPE --> LIST_TYPE STRING_TYPE) tokens tokens_v -/
theorem tokens_v_thm :
    Arrow (Arrow CHAR BOOL) (Arrow STRING_TYPE (LIST_TYPE STRING_TYPE)) mlstring.tokens tokens_v := by
  refine clA fun f u1 h1 => funA fun s u2 h2 => ?_
  rw [tokens_alt]
  exact apE (apE (apE (apE (apE (varE rfl (tokens_aux_cert f s (strlen s) _ 0 0 rfl
    (tokens_side_ok f s _ 0 0 rfl (Nat.le_refl _) (Nat.zero_le _)))) (varE rfl h1)) (varE rfl h2))
    (litNum 0 (by decide))) (litNum 0 (by decide))) (strlenE (varE rfl h2))

/- HOL4: PRECONDITION (tokens_alt_aux_side v1 v5 v2 v3 v4)
⊢ (Eq (CHAR --> BOOL) v1 --> Eq STRING_TYPE v5 --> Eq NUM v2 --> Eq NUM v3 --> Eq NUM v4 --> LIST_TYPE STRING_TYPE)
  tokens_alt_aux tokens_alt_aux_v -/
theorem tokens_alt_aux_v_thm (v1 : char → Prop) (v5 : mlstring) (v2 : Nat) (v3 : Nat) (v4 : Nat) :
    PRECONDITION (tokens_alt_aux_side v1 v5 v2 v3 v4) →
    Arrow (ml_translator.Eq (Arrow CHAR BOOL) v1)
      (Arrow (ml_translator.Eq STRING_TYPE v5)
        (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v3)
          (Arrow (ml_translator.Eq NUM v4) (LIST_TYPE STRING_TYPE)))))
      mlstring.tokens_alt_aux tokens_alt_aux_v := by
  intro h
  exact eqStep (tokens_aux_cert v1 v5 v4 _ v2 v3 rfl h) fun _ h => eqStep h fun _ h => eqStep h fun _ h =>
    eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (v2 + v3 ≤ strlen v1)
⊢ (Eq STRING_TYPE v1 --> Eq NUM v2 --> Eq NUM v3 --> STRING_TYPE) substring string_substring_v -/
theorem string_substring_v_thm (v1 : mlstring) (v2 : Nat) (v3 : Nat) :
    PRECONDITION (v2 + v3 ≤ strlen v1) →
    Arrow (ml_translator.Eq STRING_TYPE v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v3) STRING_TYPE))
      mlstring.substring string_substring_v := by
  intro hp
  refine clA fun s u1 h1 => funA fun i u2 h2 => funA fun n u3 h3 => ?_
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  obtain ⟨rfl, h3⟩ := h3
  exact substrE (varE rfl h1) (varE rfl h2) (varE rfl h3) hp

/- HOL4: PRECONDITION (v2 < strlen v1)
⊢ (Eq STRING_TYPE v1 --> Eq NUM v2 --> CHAR) strsub string_sub_v -/
theorem string_sub_v_thm (v1 : mlstring) (v2 : Nat) :
    PRECONDITION (v2 < strlen v1) →
    Arrow (ml_translator.Eq STRING_TYPE v1) (Arrow (ml_translator.Eq NUM v2) CHAR)
      mlstring.strsub string_sub_v := by
  intro hp
  refine clA fun s u1 h1 => funA fun i u2 h2 => ?_
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  exact strsubE (varE rfl h1) (varE rfl h2) hp

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) strcat string_strcat_v -/
theorem string_strcat_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat string_strcat_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact apE (apE (varE rfl (arr2 scat_cert)) (varE rfl h)) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> NUM) strlen string_size_v -/
theorem string_size_v_thm :
    Arrow STRING_TYPE NUM mlstring.strlen string_size_v := by
  refine clA fun x u h => ?_
  exact strlenE (varE rfl h)

/- HOL4: PRECONDITION (v1 ≤ strlen v4 ∧ v2 ≤ strlen v4)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq CHAR v3 --> Eq STRING_TYPE v4 --> NUM) scan_neq string_scanneq_v -/
theorem string_scanneq_v_thm (v1 : Nat) (v2 : Nat) (v3 : char) (v4 : mlstring) :
    PRECONDITION (v1 ≤ strlen v4 ∧ v2 ≤ strlen v4) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq CHAR v3)
        (Arrow (ml_translator.Eq STRING_TYPE v4) NUM)))
      mlstring.scan_neq string_scanneq_v := by
  intro hp
  refine clA fun x1 u1 h1 => funA fun x2 u2 h2 => funA fun x3 u3 h3 => funA fun x4 u4 h4 => ?_
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  obtain ⟨rfl, h3⟩ := h3
  obtain ⟨rfl, h4⟩ := h4
  exact Eval_scan_neq _ _ _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) (varE rfl h4) hp

/- HOL4: PRECONDITION (v1 ≤ strlen v4 ∧ v2 ≤ strlen v4)
⊢ (Eq NUM v1 --> Eq NUM v2 --> Eq CHAR v3 --> Eq STRING_TYPE v4 --> NUM) scan_eq string_scaneq_v -/
theorem string_scaneq_v_thm (v1 : Nat) (v2 : Nat) (v3 : char) (v4 : mlstring) :
    PRECONDITION (v1 ≤ strlen v4 ∧ v2 ≤ strlen v4) →
    Arrow (ml_translator.Eq NUM v1)
      (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq CHAR v3)
        (Arrow (ml_translator.Eq STRING_TYPE v4) NUM)))
      mlstring.scan_eq string_scaneq_v := by
  intro hp
  refine clA fun x1 u1 h1 => funA fun x2 u2 h2 => funA fun x3 u3 h3 => funA fun x4 u4 h4 => ?_
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  obtain ⟨rfl, h3⟩ := h3
  obtain ⟨rfl, h4⟩ := h4
  exact Eval_scan_eq _ _ _ _ _ _ _ _ _ (varE rfl h1) (varE rfl h2) (varE rfl h3) (varE rfl h4) hp

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) mlstring_lt string_lt_v -/
theorem string_lt_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.mlstring_lt string_lt_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_mlstring_lt _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) mlstring_le string_le_v -/
theorem string_le_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.mlstring_le string_le_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_mlstring_le _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (LIST_TYPE CHAR --> STRING_TYPE) implode string_implode_v -/
theorem string_implode_v_thm :
    Arrow (LIST_TYPE CHAR) STRING_TYPE mlstring.implode string_implode_v := by
  refine clA fun x u h => ?_
  exact implodeE (varE rfl h)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) mlstring_gt string_gt_v -/
theorem string_gt_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.mlstring_gt string_gt_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_mlstring_gt _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) mlstring_ge string_ge_v -/
theorem string_ge_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.mlstring_ge string_ge_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_mlstring_ge _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) fast_lt string_fast_lt_v -/
theorem string_fast_lt_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.fast_lt string_fast_lt_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_fast_lt _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) fast_le string_fast_le_v -/
theorem string_fast_le_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.fast_le string_fast_le_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_fast_le _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) fast_gt string_fast_gt_v -/
theorem string_fast_gt_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.fast_gt string_fast_gt_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_fast_gt _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) fast_ge string_fast_ge_v -/
theorem string_fast_ge_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.fast_ge string_fast_ge_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact Eval_fast_ge _ _ _ _ _ (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (STRING_TYPE --> LIST_TYPE CHAR) explode string_explode_v -/
theorem string_explode_v_thm :
    Arrow STRING_TYPE (LIST_TYPE CHAR) mlstring.explode string_explode_v := by
  refine clA fun x u h => ?_
  exact explodeE (varE rfl h)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) $= string_eq_v -/
theorem string_eq_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) Eq string_eq_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact strEq (varE rfl h) (varE rfl g)

/- HOL4: ⊢ (LIST_TYPE STRING_TYPE --> STRING_TYPE) concat string_concat_v -/
theorem string_concat_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE mlstring.concat string_concat_v := by
  refine clA fun x u h => ?_
  exact concatE (varE rfl h)

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> STRING_TYPE) strcat strcat_v -/
theorem strcat_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat strcat_v := scat_cert

/- HOL4: ⊢ ((CHAR --> BOOL) --> NUM --> STRING_TYPE --> OPTION_TYPE NUM) str_findi str_findi_v -/
theorem str_findi_v_thm :
    Arrow (Arrow CHAR BOOL) (Arrow NUM (Arrow STRING_TYPE (OPTION_TYPE NUM)))
      mlstring.str_findi str_findi_v :=
  fun p => Aux.MCUPartA.toArr2 fun i s => findi_cert p s _ i rfl

/- HOL4: ⊢ ((CHAR --> BOOL) --> STRING_TYPE --> PAIR_TYPE STRING_TYPE STRING_TYPE) splitl splitl_v -/
theorem splitl_v_thm :
    Arrow (Arrow CHAR BOOL) (Arrow STRING_TYPE (PAIR_TYPE STRING_TYPE STRING_TYPE))
      mlstring.splitl splitl_v := by
  refine clA fun p u h => funA fun s w g => ?_
  exact apE (apE (apE (varE rfl (splitl_aux_cert p s _ 0 rfl)) (varE rfl h)) (varE rfl g)) (litNum 0 (by decide))

/- HOL4: ⊢ ((CHAR --> BOOL) --> STRING_TYPE --> NUM --> PAIR_TYPE STRING_TYPE STRING_TYPE) splitl_aux splitl_aux_v -/
theorem splitl_aux_v_thm :
    Arrow (Arrow CHAR BOOL) (Arrow STRING_TYPE (Arrow NUM (PAIR_TYPE STRING_TYPE STRING_TYPE)))
      mlstring.splitl_aux splitl_aux_v :=
  fun p => Aux.MCUPartA.toArr2 fun s i => splitl_aux_cert p s _ i rfl

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) isSuffix issuffix_v -/
theorem issuffix_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.isSuffix issuffix_v := by
  refine clA fun x u h => funA fun y w g => ?_
  refine ifD (numLe (strlenE (varE rfl h)) (strlenE (varE rfl g))) (fun hl => ?_) (fun _ => falseE)
  exact apE (apE (apE (apE (apE (varE rfl (there_cert x y (strlen x) 0 (strlen y - strlen x)
    (there_side_ok _ _ _ _ _ (by omega) (by omega)))) (varE rfl h)) (varE rfl g)) (litNum 0 (by decide)))
    (numSub hl (strlenE (varE rfl g)) (strlenE (varE rfl h)))) (strlenE (varE rfl h))

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) isSubstring issubstring_v -/
theorem issubstring_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.isSubstring issubstring_v := by
  refine clA fun x u h => funA fun y w g => ?_
  refine ifD (numLe (strlenE (varE rfl h)) (strlenE (varE rfl g))) (fun hl => ?_) (fun _ => falseE)
  exact apE (apE (apE (apE (apE (varE rfl (substring_aux_cert x y (strlen x) (strlen y - strlen x + 1) 0
    (substring_side_ok _ _ _ _ (by omega)))) (varE rfl h)) (varE rfl g)) (strlenE (varE rfl h)))
    (litNum 0 (by decide))) (numAdd (numSub hl (strlenE (varE rfl g)) (strlenE (varE rfl h))) (litNum 1 (by decide)))

/- HOL4: PRECONDITION (issubstring_aux_side v4 v5 v1 v2 v3)
⊢ (Eq STRING_TYPE v4 --> Eq STRING_TYPE v5 --> Eq NUM v1 --> Eq NUM v2 --> Eq NUM v3 --> BOOL) isSubstring_aux
  issubstring_aux_v -/
theorem issubstring_aux_v_thm (v4 : mlstring) (v5 : mlstring) (v1 : Nat) (v2 : Nat) (v3 : Nat) :
    PRECONDITION (issubstring_aux_side v4 v5 v1 v2 v3) →
    Arrow (ml_translator.Eq STRING_TYPE v4)
      (Arrow (ml_translator.Eq STRING_TYPE v5)
        (Arrow (ml_translator.Eq NUM v1) (Arrow (ml_translator.Eq NUM v2)
          (Arrow (ml_translator.Eq NUM v3) BOOL))))
      mlstring.isSubstring_aux issubstring_aux_v := by
  intro h
  exact eqStep (substring_aux_cert v4 v5 v1 v3 v2 h) fun _ h => eqStep h fun _ h => eqStep h fun _ h =>
    eqStep h fun _ h => eqArr1 h

/- HOL4: PRECONDITION (isstringthere_aux_side v2 v4 v3 v5 v1)
⊢ (Eq STRING_TYPE v2 --> Eq STRING_TYPE v4 --> Eq NUM v3 --> Eq NUM v5 --> Eq NUM v1 --> BOOL) isStringThere_aux
  isstringthere_aux_v -/
theorem isstringthere_aux_v_thm (v2 : mlstring) (v4 : mlstring) (v3 : Nat) (v5 : Nat) (v1 : Nat) :
    PRECONDITION (isstringthere_aux_side v2 v4 v3 v5 v1) →
    Arrow (ml_translator.Eq STRING_TYPE v2)
      (Arrow (ml_translator.Eq STRING_TYPE v4)
        (Arrow (ml_translator.Eq NUM v3) (Arrow (ml_translator.Eq NUM v5)
          (Arrow (ml_translator.Eq NUM v1) BOOL))))
      mlstring.isStringThere_aux isstringthere_aux_v := by
  intro h
  exact eqStep (there_cert v2 v4 v1 v3 v5 h) fun _ h => eqStep h fun _ h => eqStep h fun _ h =>
    eqStep h fun _ h => eqArr1 h

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> BOOL) isPrefix isprefix_v -/
theorem isprefix_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE BOOL) mlstring.isPrefix isprefix_v := by
  refine clA fun x u h => funA fun y w g => ?_
  refine ifD (numLe (strlenE (varE rfl h)) (strlenE (varE rfl g))) (fun hl => ?_) (fun _ => falseE)
  exact apE (apE (apE (apE (apE (varE rfl (there_cert x y (strlen x) 0 0
    (there_side_ok _ _ _ _ _ (by omega) (by omega)))) (varE rfl h)) (varE rfl g)) (litNum 0 (by decide)))
    (litNum 0 (by decide))) (strlenE (varE rfl h))

/- HOL4: ⊢ ((CHAR --> BOOL) --> STRING_TYPE --> LIST_TYPE STRING_TYPE) fields fields_v -/
theorem fields_v_thm :
    Arrow (Arrow CHAR BOOL) (Arrow STRING_TYPE (LIST_TYPE STRING_TYPE)) mlstring.fields fields_v := by
  refine clA fun f u1 h1 => funA fun s u2 h2 => ?_
  rw [fields_alt]
  exact apE (apE (apE (apE (apE (varE rfl (fields_aux_cert f s (strlen s) _ 0 0 rfl
    (fields_side_ok f s _ 0 0 rfl (Nat.le_refl _) (Nat.zero_le _)))) (varE rfl h1)) (varE rfl h2))
    (litNum 0 (by decide))) (litNum 0 (by decide))) (strlenE (varE rfl h2))

/- HOL4: PRECONDITION (fields_alt_aux_side v1 v5 v2 v3 v4)
⊢ (Eq (CHAR --> BOOL) v1 --> Eq STRING_TYPE v5 --> Eq NUM v2 --> Eq NUM v3 --> Eq NUM v4 --> LIST_TYPE STRING_TYPE)
  fields_alt_aux fields_alt_aux_v -/
theorem fields_alt_aux_v_thm (v1 : char → Prop) (v5 : mlstring) (v2 : Nat) (v3 : Nat) (v4 : Nat) :
    PRECONDITION (fields_alt_aux_side v1 v5 v2 v3 v4) →
    Arrow (ml_translator.Eq (Arrow CHAR BOOL) v1)
      (Arrow (ml_translator.Eq STRING_TYPE v5)
        (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v3)
          (Arrow (ml_translator.Eq NUM v4) (LIST_TYPE STRING_TYPE)))))
      mlstring.fields_alt_aux fields_alt_aux_v := by
  intro h
  exact eqStep (fields_aux_cert v1 v5 v4 _ v2 v3 rfl h) fun _ h => eqStep h fun _ h => eqStep h fun _ h =>
    eqStep h fun _ h => eqArr1 h

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> ORDERING_TYPE) fast_compare fast_compare_v -/
theorem fast_compare_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE ORDERING_TYPE) mlstring.fast_compare fast_compare_v := by
  refine clA fun x u h => funA fun y w g => ?_
  refine ifD (Eval_fast_lt _ _ _ _ _ (varE rfl h) (varE rfl g)) (fun _ => lessE rfl) (fun _ => ?_)
  exact ifD (Eval_fast_le _ _ _ _ _ (varE rfl h) (varE rfl g)) (fun _ => equalE rfl) (fun _ => greaterE rfl)

/- HOL4: ⊢ (STRING_TYPE --> NUM --> OPTION_TYPE NUM --> STRING_TYPE) extract extract_v -/
theorem extract_v_thm :
    Arrow STRING_TYPE (Arrow NUM (Arrow (OPTION_TYPE NUM) STRING_TYPE)) mlstring.extract extract_v := extract_cert

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE) escape_str escape_str_v -/
theorem escape_str_v_thm :
    Arrow STRING_TYPE STRING_TYPE mlstring.escape_str escape_str_v := by
  refine clA fun x u h => ?_
  exact implodeE (appendE (appendE (consE rfl (charE _) (nilE rfl))
    (apE (varE rfl (lflat_cert CHAR _)) (apE (apE (varE rfl (lmap_cert CHAR (LIST_TYPE CHAR) char_escaped _))
      (varE rfl escaped_cert)) (explodeE (varE rfl h))))) (consE rfl (charE _) (nilE rfl)))

/- HOL4: ⊢ (CHAR --> STRING_TYPE) escape_char escape_char_v -/
theorem escape_char_v_thm :
    Arrow CHAR STRING_TYPE mlstring.escape_char escape_char_v := by
  refine clA fun x u h => ?_
  exact implodeE (appendE (appendE (consE rfl (charE _) (consE rfl (charE _) (nilE rfl)))
    (apE (varE rfl (arr1 escaped_cert)) (varE rfl h))) (consE rfl (charE _) (nilE rfl)))

/- HOL4: ⊢ (STRING_TYPE --> LIST_TYPE STRING_TYPE --> STRING_TYPE) concatWith concatwith_v -/
theorem concatwith_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE STRING_TYPE) STRING_TYPE) mlstring.concatWith concatwith_v := by
  refine clA fun x u h => funA fun y w g => ?_
  exact concatE (apE (apE (varE rfl (intersperse_cert STRING_TYPE x y)) (varE rfl h)) (varE rfl g))

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> ORDERING_TYPE) compare compare_1_v -/
theorem compare_1_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE ORDERING_TYPE) mlstring.compare compare_1_v := by
  refine clA fun x u h => funA fun y w g => ?_
  rw [compare_thm]
  refine ifD (Eval_mlstring_lt _ _ _ _ _ (varE rfl h) (varE rfl g)) (fun _ => lessE rfl) (fun _ => ?_)
  exact ifD (Eval_mlstring_le _ _ _ _ _ (varE rfl h) (varE rfl g)) (fun _ => equalE rfl) (fun _ => greaterE rfl)

/- HOL4: PRECONDITION (collate_aux_side v1 v5 v6 v3 v2 v4)
⊢ (Eq (CHAR --> CHAR --> ORDERING_TYPE) v1 --> Eq STRING_TYPE v5 --> Eq STRING_TYPE v6 --> Eq ORDERING_TYPE v3 -->
 Eq NUM v2 --> Eq NUM v4 --> ORDERING_TYPE) collate_aux collate_aux_v -/
theorem collate_aux_v_thm (v1 : char → char → ordering) (v5 : mlstring) (v6 : mlstring)
    (v3 : ordering) (v2 : Nat) (v4 : Nat) :
    PRECONDITION (collate_aux_side v1 v5 v6 v3 v2 v4) →
    Arrow (ml_translator.Eq (Arrow CHAR
      (Arrow CHAR ORDERING_TYPE)) v1) (Arrow (ml_translator.Eq STRING_TYPE v5)
        (Arrow (ml_translator.Eq STRING_TYPE v6)
          (Arrow (ml_translator.Eq ORDERING_TYPE v3)
            (Arrow (ml_translator.Eq NUM v2) (Arrow (ml_translator.Eq NUM v4) ORDERING_TYPE)))))
      mlstring.collate_aux collate_aux_v := by
  intro h
  exact eqStep (collate_aux_cert v1 v5 v6 v3 v4 v2 h) fun _ h => eqStep h fun _ h => eqStep h fun _ h =>
    eqStep h fun _ h => eqStep h fun _ h => eqArr1 h

/- HOL4: ⊢ ((CHAR --> CHAR --> ORDERING_TYPE) --> STRING_TYPE --> STRING_TYPE --> ORDERING_TYPE) collate collate_1_v -/
theorem collate_1_v_thm :
    Arrow (Arrow CHAR (Arrow CHAR ORDERING_TYPE)) (Arrow STRING_TYPE (Arrow STRING_TYPE ORDERING_TYPE))
      mlstring.collate collate_1_v := by
  refine clA fun f u1 h1 => funA fun x u2 h2 => funA fun y u3 h3 => ?_
  refine ifD (numLt (strlenE (varE rfl h2)) (strlenE (varE rfl h3))) (fun e => ?_) (fun e => ?_)
  · exact apE (apE (apE (apE (apE (apE (varE rfl (collate_aux_cert f x y _ _ _
      (collate_side_ok _ _ _ _ _ _ (by omega) (by omega)))) (varE rfl h1)) (varE rfl h2)) (varE rfl h3)) (lessE rfl))
      (litNum 0 (by decide))) (strlenE (varE rfl h2))
  refine ifD (numLt (strlenE (varE rfl h3)) (strlenE (varE rfl h2))) (fun e => ?_) (fun e => ?_)
  · exact apE (apE (apE (apE (apE (apE (varE rfl (collate_aux_cert f x y _ _ _
      (collate_side_ok _ _ _ _ _ _ (by omega) (by omega)))) (varE rfl h1)) (varE rfl h2)) (varE rfl h3)) (greaterE rfl))
      (litNum 0 (by decide))) (strlenE (varE rfl h3))
  · exact apE (apE (apE (apE (apE (apE (varE rfl (collate_aux_cert f x y _ _ _
      (collate_side_ok _ _ _ _ _ _ (by omega) (by omega)))) (varE rfl h1)) (varE rfl h2)) (varE rfl h3)) (equalE rfl))
      (litNum 0 (by decide))) (strlenE (varE rfl h3))

/- HOL4: ⊢ (CHAR --> STRING_TYPE) toString chr_to_str_v -/
theorem chr_to_str_v_thm :
    Arrow CHAR STRING_TYPE mlstring.chr_to_str chr_to_str_v := by
  refine clA fun x u h => ?_
  exact implodeE (consE rfl (varE rfl h) (nilE rfl))

/- HOL4: ⊢ (CHAR --> LIST_TYPE CHAR) char_escaped char_escaped_v -/
theorem char_escaped_v_thm :
    Arrow CHAR (LIST_TYPE CHAR) mlstring.char_escaped char_escaped_v := escaped_cert

/- HOL4: ⊢ (CHAR --> OPTION_TYPE STRING_TYPE) char_escape_seq char_escape_seq_v -/
theorem char_escape_seq_v_thm :
    Arrow CHAR (OPTION_TYPE STRING_TYPE) mlstring.char_escape_seq char_escape_seq_v := escape_seq_cert

end StringProg
