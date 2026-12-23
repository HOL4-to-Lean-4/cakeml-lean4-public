import CakeML.Basis.ListProg
import CakeML.Aux.MCUPartC.Saved
import CakeML.Aux.MCUPartC.ListCerts

noncomputable section
open Classical

namespace HOL

/- HOL4: (splitAtPki P k [] = k [] []) ∧
  (splitAtPki P k (h::t) =
     if P 0 h then k [] (h::t)
     else splitAtPki (P ∘ SUC) (λp s. k (h::p) s) t) -/
def splitAtPki {α β : Type} (P : Nat → β → Prop) (k : List β → List β → α) : List β → α
  | [] => k [] []
  | h :: t => if P 0 h then k [] (h :: t)
              else splitAtPki (P ∘ Nat.succ) (fun p s => k (h :: p) s) t

/- HOL4: PAD_RIGHT c n s = s ++ (GENLIST (K c) (n - LENGTH s)) -/
def PAD_RIGHT {α : Type} (c : α) (n : Nat) (s : List α) :=
  s ++ GENLIST (K c) (n - LENGTH s)

/- HOL4: PAD_LEFT c n s = (GENLIST (K c) (n - LENGTH s)) ++ s -/
def PAD_LEFT {α : Type} (c : α) (n : Nat) (s : List α) :=
  GENLIST (K c) (n - LENGTH s) ++ s

/- HOL4: (GENLIST_AUX f 0 l = l) ∧
  (GENLIST_AUX f (SUC n) l = GENLIST_AUX f n ((f n)::l)) -/
def GENLIST_AUX {α : Type} (f : Nat → α) : Nat → List α → List α
  | 0, l => l
  | n + 1, l => GENLIST_AUX f n (f n :: l)

end HOL

namespace ListProg
open HOL semanticPrimitives
open ml_translator hiding Eq And
open std_prelude

variable {α β γ : Type}

/- HOL4: (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b) --> LIST_TYPE (PAIR_TYPE a b)) ZIP zip_v -/
theorem zip_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) (LIST_TYPE (PAIR_TYPE a b)) HOL.ZIP zip_v := by mc_saved

/- HOL4: (LIST_TYPE (PAIR_TYPE a b) --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) UNZIP unzip_v -/
theorem unzip_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) HOL.UNZIP unzip_v := by mc_saved

/- HOL4: (LIST_TYPE a --> LIST_TYPE a) TL tl_v -/
theorem tl_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) HOL.TL tl_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) takeUntil takeuntil_v -/
theorem takeuntil_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.takeUntil takeuntil_v := by mc_saved

/- HOL4: (LIST_TYPE a --> NUM --> LIST_TYPE a) take take_v -/
theorem take_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM (LIST_TYPE a)) mllist.take take_v := by mc_saved

/- HOL4: (NUM --> NUM --> (NUM --> a) --> LIST_TYPE a --> LIST_TYPE a) tabulate_aux tabulate_aux_v -/
theorem tabulate_aux_v_thm (a : α → v → Prop) :
    Arrow NUM (Arrow NUM (Arrow (Arrow NUM a) (Arrow (LIST_TYPE a) (LIST_TYPE a))))
      mllist.tabulate_aux tabulate_aux_v := by mc_saved

/- HOL4: (NUM --> (NUM --> a) --> LIST_TYPE a) tabulate tabulate_1_v -/
theorem tabulate_1_v_thm (a : α → v → Prop) :
    Arrow NUM (Arrow (Arrow NUM a) (LIST_TYPE a)) mllist.tabulate tabulate_1_v := by mc_saved

/- HOL4: (LIST_TYPE NUM --> NUM) SUM sum_v -/
theorem sum_v_thm :
    Arrow (LIST_TYPE NUM) NUM HOL.SUM sum_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) SPLITP splitp_v -/
theorem splitp_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))
      HOL.SPLITP splitp_v := by mc_saved

/- HOL4: ((NUM --> b --> BOOL) --> (LIST_TYPE b --> LIST_TYPE b --> a) --> LIST_TYPE b --> a) splitAtPki splitatpki_v -/
theorem splitatpki_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b BOOL)) (Arrow (Arrow (LIST_TYPE b) (Arrow (LIST_TYPE b) a)) (Arrow (LIST_TYPE b) a))
      HOL.splitAtPki splitatpki_v := by
  have e : @HOL.splitAtPki α β = @_root_.Aux.MCUPartC.splitPki α β := by
    funext P k l
    induction l generalizing P k with
    | nil => rfl
    | cons h t ih => simp only [HOL.splitAtPki, _root_.Aux.MCUPartC.splitPki, ih]
  rw [e]; mc_saved

/- HOL4: ((a --> a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) sort sort_v -/
theorem sort_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.sort sort_v := by mc_saved

/- HOL4: (BOOL --> (a --> a --> BOOL) --> a --> a --> a --> LIST_TYPE a) sort3_tail sort3_tail_v -/
theorem sort3_tail_v_thm (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow a (Arrow a (LIST_TYPE a)))))
      HOL.sort3_tail sort3_tail_v := by mc_saved

/- HOL4: (BOOL --> (a --> a --> BOOL) --> a --> a --> LIST_TYPE a) sort2_tail sort2_tail_v -/
theorem sort2_tail_v_thm (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow a (LIST_TYPE a))))
      HOL.sort2_tail sort2_tail_v := by mc_saved

/- HOL4: (a --> LIST_TYPE a --> LIST_TYPE a) SNOC snoc_v -/
theorem snoc_v_thm (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.SNOC snoc_v := by mc_saved

/- HOL4: (LIST_TYPE a --> LIST_TYPE a) REVERSE reverse_v -/
theorem reverse_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) HOL.REVERSE reverse_v := by mc_saved

/- HOL4: (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) REV rev_v -/
theorem rev_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.REV rev_v := by mc_saved

/- HOL4: (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) REV rev_1_v -/
theorem rev_1_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.REV rev_1_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) partition partition_v -/
theorem partition_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))
      mllist.partition partition_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a --> PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)) partition_aux
  partition_aux_v -/
theorem partition_aux_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a)
      (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))))
      mllist.partition_aux partition_aux_v := by mc_saved

/- HOL4: (a --> NUM --> LIST_TYPE a --> LIST_TYPE a) PAD_RIGHT pad_right_v -/
theorem pad_right_v_thm (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))) HOL.PAD_RIGHT pad_right_v := by mc_saved

/- HOL4: (a --> NUM --> LIST_TYPE a --> LIST_TYPE a) PAD_LEFT pad_left_v -/
theorem pad_left_v_thm (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))) HOL.PAD_LEFT pad_left_v := by mc_saved

/- HOL4: (LIST_TYPE a --> BOOL) NULL null_v -/
theorem null_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) BOOL HOL.NULL null_v := by mc_saved

/- HOL4: PRECONDITION (v2 < LENGTH v1) ⇒ (Eq (LIST_TYPE a) v1 --> Eq NUM v2 --> a) nth nth_v -/
theorem nth_v_thm [Nonempty α] (a : α → v → Prop) (v1 : List α) (v2 : Nat) :
    PRECONDITION (v2 < LENGTH v1) →
    Arrow (ml_translator.Eq (LIST_TYPE a) v1) (Arrow (ml_translator.Eq NUM v2) a) mllist.nth nth_v := by mc_saved

/- HOL4: (BOOL --> (a --> a --> BOOL) --> NUM --> LIST_TYPE a --> LIST_TYPE a) mergesortN_tail mergesortn_tail_v -/
theorem mergesortn_tail_v_thm (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))))
      HOL.mergesortN_tail mergesortn_tail_v := by mc_saved

/- HOL4: ((a --> a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) mergesort_tail mergesort_tail_v -/
theorem mergesort_tail_v_thm (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (LIST_TYPE a))
      HOL.mergesort_tail mergesort_tail_v := by mc_saved

/- HOL4: (BOOL --> (a --> a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) merge_tail merge_tail_v -/
theorem merge_tail_v_thm (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a)
      (Arrow (LIST_TYPE a) (LIST_TYPE a)))))
      HOL.merge_tail merge_tail_v := by mc_saved

/- HOL4: EqualityType a ⊢ (a --> LIST_TYPE a --> BOOL) MEMBER member_v -/
theorem member_v_thm (a : α → v → Prop) (h : EqualityType a) :
    Arrow a (Arrow (LIST_TYPE a) BOOL) MEMBER member_v := by mc_saved

/- HOL4: ((b --> OPTION_TYPE a) --> LIST_TYPE b --> LIST_TYPE a) mapPartial mappartial_v -/
theorem mappartial_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (OPTION_TYPE a)) (Arrow (LIST_TYPE b) (LIST_TYPE a)) HOL.mapPartial mappartial_v := by mc_saved

/- HOL4: ((NUM --> b --> a) --> NUM --> LIST_TYPE b --> LIST_TYPE a) mapi mapi_v -/
theorem mapi_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b a)) (Arrow NUM (Arrow (LIST_TYPE b) (LIST_TYPE a))) mllist.mapi mapi_v := by mc_saved

/- HOL4: ((NUM --> a --> b) --> LIST_TYPE a --> LIST_TYPE b) MAPi mapi_1_v -/
theorem mapi_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow a b)) (Arrow (LIST_TYPE a) (LIST_TYPE b)) HOL.MAPi mapi_1_v := by mc_saved

/- HOL4: ((b --> a) --> LIST_TYPE b --> LIST_TYPE a) map_rev map_rev_v -/
theorem map_rev_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (LIST_TYPE a)) mllist.map_rev map_rev_v := by mc_saved

/- HOL4: ((b --> a) --> LIST_TYPE b --> LIST_TYPE a --> LIST_TYPE a) map_rev' map_rev'_v -/
theorem map_rev'_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (Arrow (LIST_TYPE a) (LIST_TYPE a)))
      mllist.map_rev' map_rev'_v := by mc_saved

/- HOL4: ((b --> a) --> LIST_TYPE b --> LIST_TYPE a) MAP map_1_v -/
theorem map_1_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (LIST_TYPE a)) HOL.MAP map_1_v := by mc_saved

/- HOL4: (a --> NUM --> LIST_TYPE a --> LIST_TYPE a) LUPDATE lupdate_v -/
theorem lupdate_v_thm (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))) HOL.LUPDATE lupdate_v := by mc_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> LIST_TYPE a --> LIST_TYPE b --> ORDERING_TYPE) list_cmp list_compare_v_0 -/
theorem list_compare_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) ORDERING_TYPE))
      HOL.list_cmp list_compare_v_0 := by mc_saved

/- HOL4: (LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) $++ list_append_v -/
theorem list_append_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.APPEND list_append_v := by mc_saved

/- HOL4: (LIST_TYPE a --> NUM) LENGTH length_v -/
theorem length_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) NUM HOL.LENGTH length_v := by mc_saved

/- HOL4: (LIST_TYPE a --> NUM --> NUM) LENGTH_AUX length_aux_v -/
theorem length_aux_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM NUM) mllist.LENGTH_AUX length_aux_v := by mc_saved

/- HOL4: PRECONDITION (v ≠ []) ∧ EqualityType a ⇒ (Eq (LIST_TYPE a) v --> a) LAST last_v -/
theorem last_v_thm [Nonempty α] (a : α → v → Prop) (v : List α) :
    PRECONDITION (v ≠ []) ∧ EqualityType a →
    Arrow (ml_translator.Eq (LIST_TYPE a) v) a HOL.LAST last_v := by mc_saved

/- HOL4: EqualityType a ⊢ (LIST_TYPE a --> LIST_TYPE a --> BOOL) isPREFIX isprefix_v -/
theorem isprefix_v_thm (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) BOOL) HOL.isPREFIX isprefix_v := by mc_saved

/- HOL4: (a --> LIST_TYPE a --> LIST_TYPE a) intersperse intersperse_v -/
theorem intersperse_v_thm (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.intersperse intersperse_v := by mc_saved

/- HOL4: PRECONDITION (v ≠ []) ⇒ (Eq (LIST_TYPE a) v --> a) HD hd_v -/
theorem hd_v_thm [Nonempty α] (a : α → v → Prop) (v : List α) :
    PRECONDITION (v ≠ []) →
    Arrow (ml_translator.Eq (LIST_TYPE a) v) a HOL.HD hd_v := by mc_saved

/- HOL4: (LIST_TYPE a --> OPTION_TYPE (PAIR_TYPE a (LIST_TYPE a))) getItem getitem_v -/
theorem getitem_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (OPTION_TYPE (PAIR_TYPE a (LIST_TYPE a))) mllist.getItem getitem_v := by mc_saved

/- HOL4: ((NUM --> a) --> NUM --> LIST_TYPE a) GENLIST genlist_v -/
theorem genlist_v_thm (a : α → v → Prop) :
    Arrow (Arrow NUM a) (Arrow NUM (LIST_TYPE a)) HOL.GENLIST genlist_v := by mc_saved

/- HOL4: ((NUM --> a) --> NUM --> LIST_TYPE a --> LIST_TYPE a) GENLIST_AUX genlist_aux_v -/
theorem genlist_aux_v_thm (a : α → v → Prop) :
    Arrow (Arrow NUM a) (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))) HOL.GENLIST_AUX genlist_aux_v := by
  have e : @HOL.GENLIST_AUX α = @_root_.Aux.MCUPartC.genAux α := by
    funext f n l
    induction n generalizing l with
    | zero => rfl
    | succ n ih => simp only [HOL.GENLIST_AUX, _root_.Aux.MCUPartC.genAux, ih]
  rw [e]; mc_saved

/- HOL4: EqualityType a ⊢ (LIST_TYPE a --> LIST_TYPE a) FRONT front_v -/
theorem front_v_thm (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) HOL.FRONT front_v := by mc_saved

/- HOL4: ((NUM --> b --> a --> a) --> a --> LIST_TYPE b --> a) FOLDRi foldri_v -/
theorem foldri_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow a (Arrow (LIST_TYPE b) a)) HOL.FOLDRi foldri_v := by mc_saved

/- HOL4: ((a --> b --> b) --> b --> LIST_TYPE a --> b) FOLDR foldr_v -/
theorem foldr_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b b)) (Arrow b (Arrow (LIST_TYPE a) b)) HOL.FOLDR foldr_v := by mc_saved

/- HOL4: ((NUM --> b --> a --> a) --> a --> LIST_TYPE b --> a) foldli foldli_v -/
theorem foldli_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow a (Arrow (LIST_TYPE b) a)) mllist.foldli foldli_v := by mc_saved

/- HOL4: ((NUM --> b --> a --> a) --> a --> NUM --> LIST_TYPE b --> a) foldli_aux foldli_aux_v -/
theorem foldli_aux_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow a (Arrow NUM (Arrow (LIST_TYPE b) a)))
      mllist.foldli_aux foldli_aux_v := by mc_saved

/- HOL4: ((b --> a --> a) --> a --> LIST_TYPE b --> a) foldl foldl_v -/
theorem foldl_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow a a)) (Arrow a (Arrow (LIST_TYPE b) a)) mllist.foldl foldl_v := by mc_saved

/- HOL4: (LIST_TYPE (LIST_TYPE a) --> LIST_TYPE a) FLAT flat_v -/
theorem flat_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE a) HOL.FLAT flat_v := by mc_saved

/- HOL4: (LIST_TYPE (LIST_TYPE a) --> LIST_TYPE a) flat_rev flat_rev_v -/
theorem flat_rev_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE a) mllist.flat_rev flat_rev_v := by mc_saved

/- HOL4: (LIST_TYPE (LIST_TYPE a) --> LIST_TYPE a --> LIST_TYPE a) flat_rev' flat_rev'_v -/
theorem flat_rev'_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.flat_rev' flat_rev'_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> OPTION_TYPE a) FIND find_v -/
theorem find_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (OPTION_TYPE a)) HOL.FIND find_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) filter_rev filter_rev_v -/
theorem filter_rev_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.filter_rev filter_rev_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a --> LIST_TYPE a) filter_rev' filter_rev'_v -/
theorem filter_rev'_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)))
      mllist.filter_rev' filter_rev'_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) FILTER filter_1_v -/
theorem filter_1_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.FILTER filter_1_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> BOOL) EXISTS exists_v -/
theorem exists_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) BOOL) HOL.EXISTS exists_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> BOOL) EVERY every_v -/
theorem every_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) BOOL) HOL.EVERY every_v := by mc_saved

/- HOL4: ((a --> BOOL) --> LIST_TYPE a --> LIST_TYPE a) dropUntil dropuntil_v -/
theorem dropuntil_v_thm (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.dropUntil dropuntil_v := by mc_saved

/- HOL4: (LIST_TYPE a --> NUM --> LIST_TYPE a) drop drop_v -/
theorem drop_v_thm (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM (LIST_TYPE a)) mllist.drop drop_v := by mc_saved

/- HOL4: (NUM --> LIST_TYPE a --> LIST_TYPE a) DROP drop_1_v -/
theorem drop_1_v_thm (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)) HOL.DROP drop_1_v := by mc_saved

/- HOL4: (NUM --> NUM) DIV2 div2_v -/
theorem div2_v_thm :
    Arrow NUM NUM HOL.DIV2 div2_v := by mc_saved

/- HOL4: ((a --> b --> ORDERING_TYPE) --> LIST_TYPE a --> LIST_TYPE b --> ORDERING_TYPE) collate collate_v -/
theorem collate_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) ORDERING_TYPE))
      mllist.collate collate_v := by mc_saved

/- HOL4: (LIST_TYPE (PAIR_TYPE a b) --> PAIR_TYPE a b --> LIST_TYPE (PAIR_TYPE a b)) AUPDATE aupdate_v -/
theorem aupdate_v_thm (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow (PAIR_TYPE a b) (LIST_TYPE (PAIR_TYPE a b)))
      AUPDATE aupdate_v := by mc_saved

/- HOL4: ((b --> c) --> LIST_TYPE (PAIR_TYPE a b) --> LIST_TYPE (PAIR_TYPE a c)) AMAP amap_v -/
theorem amap_v_thm (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b c) (Arrow (LIST_TYPE (PAIR_TYPE a b)) (LIST_TYPE (PAIR_TYPE a c))) AMAP amap_v := by mc_saved

/- HOL4: EqualityType b ⊢ (LIST_TYPE (PAIR_TYPE b a) --> b --> OPTION_TYPE a) ALOOKUP alookup_v -/
theorem alookup_v_thm (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType b) :
    Arrow (LIST_TYPE (PAIR_TYPE b a)) (Arrow b (OPTION_TYPE a)) HOL.ALOOKUP alookup_v := by mc_saved

/- HOL4: EqualityType a ⊢ (LIST_TYPE a --> BOOL) ALL_DISTINCT all_distinct_v -/
theorem all_distinct_v_thm (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) BOOL HOL.ALL_DISTINCT all_distinct_v := by mc_saved

/- HOL4: EqualityType a ⊢ ((PAIR_TYPE a b --> BOOL) --> LIST_TYPE (PAIR_TYPE a b) --> BOOL) AEVERY aevery_v -/
theorem aevery_v_thm (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    Arrow (Arrow (PAIR_TYPE a b) BOOL) (Arrow (LIST_TYPE (PAIR_TYPE a b)) BOOL) AEVERY aevery_v := by mc_saved

/- HOL4: EqualityType a ⊢ (LIST_TYPE a --> (PAIR_TYPE a b --> BOOL) --> LIST_TYPE (PAIR_TYPE a b) --> BOOL) AEVERY_AUX aevery_aux_v -/
theorem aevery_aux_v_thm (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (Arrow (PAIR_TYPE a b) BOOL) (Arrow (LIST_TYPE (PAIR_TYPE a b)) BOOL))
      AEVERY_AUX aevery_aux_v := by mc_saved

/- HOL4: EqualityType a ⊢ (LIST_TYPE (PAIR_TYPE a b) --> a --> LIST_TYPE (PAIR_TYPE a b)) ADEL adel_v -/
theorem adel_v_thm (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a (LIST_TYPE (PAIR_TYPE a b))) ADEL adel_v := by mc_saved

end ListProg
