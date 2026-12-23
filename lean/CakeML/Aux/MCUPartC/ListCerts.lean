/-
  Auxiliary (part C of the saved certificates): certificates of the functions of `ListProg`,
  in the order of the program.
-/
import CakeML.Basis.ListProg
import CakeML.Aux.MCUPartC.Tactic

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude
open _root_.Aux.M7PartE (Ap)

variable {α β γ : Type}

theorem c_std_prelude_fst_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) a Prod.fst fst_v := by mc []

theorem c_std_prelude_snd_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE a b) b Prod.snd snd_v := by mc []

theorem c_std_prelude_o_1_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow c b) (Arrow (Arrow a c) (Arrow a b)) Function.comp o_1_v := by mc []

theorem c_std_prelude_k_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b a) K k_v := by mc []

theorem c_ListProg_null_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) BOOL NULL ListProg.null_v := by mc []

theorem c_ListProg_length_aux_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM NUM) mllist.LENGTH_AUX ListProg.length_aux_v := by
  unfold ListProg.length_aux_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_length_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) NUM LENGTH ListProg.length_v := by
  mc []
  exact (mllist.LENGTH_AUX_THM _).symm

theorem c_ListProg_rev_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) REV ListProg.rev_v := by
  unfold ListProg.rev_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_map_rev'_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (Arrow (LIST_TYPE a) (LIST_TYPE a)))
      mllist.map_rev' ListProg.map_rev'_v := by
  unfold ListProg.map_rev'_v
  refine recA3 (fun _ xs _ => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_filter_rev'_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)))
      mllist.filter_rev' ListProg.filter_rev'_v := by
  unfold ListProg.filter_rev'_v
  refine recA3 (fun _ xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.filter_rev', *]

theorem c_ListProg_flat_rev'_v (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.flat_rev' ListProg.flat_rev'_v := by
  unfold ListProg.flat_rev'_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_reverse_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) REVERSE ListProg.reverse_v := by
  mc []
  simp [_root_.Aux.PartB_REV_eq]

theorem c_ListProg_map_rev_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (LIST_TYPE a)) mllist.map_rev ListProg.map_rev_v := by mc []

theorem c_ListProg_filter_rev_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.filter_rev ListProg.filter_rev_v := by mc []

theorem c_ListProg_flat_rev_v (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE a) mllist.flat_rev ListProg.flat_rev_v := by mc []

theorem c_ListProg_list_append_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) APPEND ListProg.list_append_v := by mc []

theorem c_ListProg_hd_v [Nonempty α] (a : α → v → Prop) (l : List α) (h : l ≠ []) :
    Ap (LIST_TYPE a l) (a (HD l)) ListProg.hd_v := by mc []

theorem c_ListProg_tl_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) TL ListProg.tl_v := by mc []

theorem c_ListProg_last_v [Nonempty α] (a : α → v → Prop) (ha : EqualityType a) :
    ∀ l : List α, l ≠ [] → Ap (LIST_TYPE a l) (a (LAST l)) ListProg.last_v := by
  unfold ListProg.last_v
  refine rec1 (fun xs => xs.length) (fun l => l ≠ []) rfl rfl ?_
  mc []
  · simp [LAST, *]
  · next x xs _ h => cases xs <;> simp_all [LAST]

theorem c_ListProg_getitem_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (OPTION_TYPE (PAIR_TYPE a (LIST_TYPE a))) mllist.getItem ListProg.getitem_v := by mc []

theorem c_ListProg_nth_v [Nonempty α] (a : α → v → Prop) :
    ∀ (l : List α) (n : Nat), n < l.length → Ap (LIST_TYPE a l) (Ap (NUM n) (a (mllist.nth l n))) ListProg.nth_v := by
  unfold ListProg.nth_v
  refine recP2 (fun _ n => n) (fun (l : List α) n => n < l.length) rfl rfl ?_
  mc []
  · intro h; simp_all
  · simp_all [mllist.nth, EL]
  · next l n hn h => cases l <;> simp_all [TL]; omega
  · next l n hn h => cases n <;> simp_all [mllist.nth, EL]

theorem take_cons' (x : α) (xs : List α) (n : Nat) :
    (x :: xs).take n = if n = 0 then [] else x :: xs.take (n - 1) := by cases n <;> simp
theorem drop_cons' (x : α) (xs : List α) (n : Nat) :
    (x :: xs).drop n = if n = 0 then x :: xs else xs.drop (n - 1) := by cases n <;> simp

theorem c_ListProg_take_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM (LIST_TYPE a)) mllist.take ListProg.take_v := by
  unfold ListProg.take_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.take, take_cons', *]

theorem c_ListProg_drop_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow NUM (LIST_TYPE a)) mllist.drop ListProg.drop_v := by
  unfold ListProg.drop_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.drop, drop_cons', *]

theorem c_ListProg_takeuntil_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.takeUntil ListProg.takeuntil_v := by
  unfold ListProg.takeuntil_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.takeUntil, *]

theorem c_ListProg_dropuntil_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.dropUntil ListProg.dropuntil_v := by
  unfold ListProg.dropuntil_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.dropUntil, *]

theorem c_ListProg_flat_v (a : α → v → Prop) :
    Arrow (LIST_TYPE (LIST_TYPE a)) (LIST_TYPE a) FLAT ListProg.flat_v := by
  unfold ListProg.flat_v
  refine recA1 (fun xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_intersperse_v (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.intersperse ListProg.intersperse_v := by
  unfold ListProg.intersperse_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_map_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b a) (Arrow (LIST_TYPE b) (LIST_TYPE a)) MAP ListProg.map_1_v := by
  unfold ListProg.map_1_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_mapi_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b a)) (Arrow NUM (Arrow (LIST_TYPE b) (LIST_TYPE a))) mllist.mapi ListProg.mapi_v := by
  unfold ListProg.mapi_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_mapi_1_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow a b)) (Arrow (LIST_TYPE a) (LIST_TYPE b)) MAPi ListProg.mapi_1_v := by
  mc []
  exact (mllist.MAPI_thm _ _).symm

theorem c_ListProg_mappartial_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (OPTION_TYPE a)) (Arrow (LIST_TYPE b) (LIST_TYPE a)) mapPartial ListProg.mappartial_v := by
  unfold ListProg.mappartial_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [mapPartial, *]

theorem c_ListProg_find_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (OPTION_TYPE a)) FIND ListProg.find_v := by
  unfold ListProg.find_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.FIND_thm, *]

theorem c_ListProg_filter_1_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (LIST_TYPE a)) FILTER ListProg.filter_1_v := by
  unfold ListProg.filter_1_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [FILTER, *]

theorem c_ListProg_partition_aux_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a)
      (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))))
      mllist.partition_aux ListProg.partition_aux_v := by
  unfold ListProg.partition_aux_v
  refine recA4 (fun _ xs _ _ => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.partition_aux, *]

theorem c_ListProg_partition_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a)))
      mllist.partition ListProg.partition_v := by mc []

theorem c_ListProg_foldl_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow b (Arrow a a)) (Arrow a (Arrow (LIST_TYPE b) a)) mllist.foldl ListProg.foldl_v := by
  unfold ListProg.foldl_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_foldli_aux_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow a (Arrow NUM (Arrow (LIST_TYPE b) a)))
      mllist.foldli_aux ListProg.foldli_aux_v := by
  unfold ListProg.foldli_aux_v
  refine recA4 (fun _ _ _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_foldli_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow a (Arrow (LIST_TYPE b) a)) mllist.foldli ListProg.foldli_v := by mc []

theorem c_ListProg_foldr_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b b)) (Arrow b (Arrow (LIST_TYPE a) b)) FOLDR ListProg.foldr_v := by
  unfold ListProg.foldr_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_foldri_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b (Arrow a a))) (Arrow a (Arrow (LIST_TYPE b) a)) FOLDRi ListProg.foldri_v := by
  unfold ListProg.foldri_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_exists_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) BOOL) EXISTS ListProg.exists_v := by
  unfold ListProg.exists_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_every_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) BOOL) EVERY ListProg.every_v := by
  unfold ListProg.every_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_snoc_v (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE a) (LIST_TYPE a)) SNOC ListProg.snoc_v := by
  unfold ListProg.snoc_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc []

/-- the function `GENLIST_AUX` of the saved theory -/
def genAux (f : Nat → α) : Nat → List α → List α
  | 0, l => l
  | n + 1, l => genAux f n (f n :: l)

theorem genAux_eq (f : Nat → α) : ∀ n l, genAux f n l = GENLIST f n ++ l
  | 0, l => rfl
  | n + 1, l => by simp [genAux, genAux_eq f n, GENLIST, _root_.Aux.PartB_SNOC_eq]

theorem genAux_ne (f : Nat → α) (n : Nat) (l : List α) (h : ¬n = 0) :
    genAux f (n - 1) (f (n - 1) :: l) = genAux f n l := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => rfl

theorem LUPDATE_ne (x y : α) (l : List α) (n : Nat) (h : ¬n = 0) :
    y :: LUPDATE x (n - 1) l = LUPDATE x n (y :: l) := by
  cases n with
  | zero => exact absurd rfl h
  | succ n => rfl

theorem mergesortN_tail_ne (b : Prop) (R : α → α → Prop) (n : Nat) (l : List α)
    (h0 : ¬n = 0) (h1 : ¬n = 1) (h2 : ¬n = 2) (h3 : ¬n = 3) :
    merge_tail (¬b) R (mergesortN_tail (¬b) R (DIV2 n) l)
      (mergesortN_tail (¬b) R (n - DIV2 n) (DROP (DIV2 n) l)) [] = mergesortN_tail b R n l := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  conv => rhs; rw [mergesortN_tail]

theorem c_ListProg_genlist_aux_v(a : α → v → Prop) :
    Arrow (Arrow NUM a) (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))) genAux ListProg.genlist_aux_v := by
  unfold ListProg.genlist_aux_v
  refine recA3 (fun _ n _ => n) rfl rfl ?_
  mc []
  · simp [genAux, *]
  · exact genAux_ne _ _ _ ‹_›

theorem c_ListProg_genlist_v (a : α → v → Prop) :
    Arrow (Arrow NUM a) (Arrow NUM (LIST_TYPE a)) GENLIST ListProg.genlist_v := by
  mc []
  simp [genAux_eq]

theorem c_ListProg_tabulate_aux_v (a : α → v → Prop) :
    Arrow NUM (Arrow NUM (Arrow (Arrow NUM a) (Arrow (LIST_TYPE a) (LIST_TYPE a))))
      mllist.tabulate_aux ListProg.tabulate_aux_v := by
  unfold ListProg.tabulate_aux_v
  refine recA4 (fun n m _ _ => m - n) rfl rfl ?_
  mc [] <;> (conv => rhs; rw [mllist.tabulate_aux]) <;> simp [*]

theorem c_ListProg_tabulate_1_v (a : α → v → Prop) :
    Arrow NUM (Arrow (Arrow NUM a) (LIST_TYPE a)) mllist.tabulate ListProg.tabulate_1_v := by mc []

theorem c_ListProg_collate_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) ORDERING_TYPE))
      mllist.collate ListProg.collate_v := by
  unfold ListProg.collate_v
  refine recA3 (fun _ xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [mllist.collate, *]

theorem c_ListProg_zip_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) (LIST_TYPE (PAIR_TYPE a b)) ZIP ListProg.zip_v := by
  unfold ListProg.zip_v
  refine recA1 (fun xs => xs.1.length) rfl rfl ?_
  mc [] <;> simp [ZIP]

theorem c_ListProg_member_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow a (Arrow (LIST_TYPE a) BOOL) MEMBER ListProg.member_v := by
  unfold ListProg.member_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [MEMBER]

theorem c_ListProg_sum_v : Arrow (LIST_TYPE NUM) NUM SUM ListProg.sum_v := by
  unfold ListProg.sum_v
  refine recA1 (fun xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_unzip_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE b)) UNZIP ListProg.unzip_v := by
  unfold ListProg.unzip_v
  refine recA1 (fun xs => xs.length) rfl rfl ?_
  mc [] <;> simp [UNZIP, *]

theorem c_ListProg_pad_right_v (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)))
      (fun c n s => s ++ GENLIST (K c) (n - LENGTH s)) ListProg.pad_right_v := by mc []

theorem c_ListProg_pad_left_v (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)))
      (fun c n s => GENLIST (K c) (n - LENGTH s) ++ s) ListProg.pad_left_v := by mc []

theorem c_ListProg_all_distinct_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) BOOL ALL_DISTINCT ListProg.all_distinct_v := by
  unfold ListProg.all_distinct_v
  refine recA1 (fun xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_isprefix_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) BOOL) isPREFIX ListProg.isprefix_v := by
  unfold ListProg.isprefix_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_front_v (a : α → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (LIST_TYPE a) FRONT ListProg.front_v := by
  unfold ListProg.front_v
  refine recA1 (fun xs => xs.length) rfl rfl ?_
  mc []
  · simp [FRONT, *]
  · next x xs h => cases xs <;> simp_all [FRONT]

/-- the function `splitAtPki` of the saved theory -/
def splitPki (P : Nat → β → Prop) (k : List β → List β → α) : List β → α
  | [] => k [] []
  | h :: t => if P 0 h then k [] (h :: t) else splitPki (P ∘ Nat.succ) (fun p s => k (h :: p) s) t

theorem c_ListProg_splitatpki_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow NUM (Arrow b BOOL)) (Arrow (Arrow (LIST_TYPE b) (Arrow (LIST_TYPE b) a)) (Arrow (LIST_TYPE b) a))
      splitPki ListProg.splitatpki_v := by
  unfold ListProg.splitatpki_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [splitPki, *]

theorem c_ListProg_splitp_v (a : α → v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (LIST_TYPE a) (PAIR_TYPE (LIST_TYPE a) (LIST_TYPE a))) SPLITP ListProg.splitp_v := by
  unfold ListProg.splitp_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [SPLITP, *]

theorem c_ListProg_lupdate_v (a : α → v → Prop) :
    Arrow a (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))) LUPDATE ListProg.lupdate_v := by
  unfold ListProg.lupdate_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc []
  all_goals first
    | (simp_all [LUPDATE]; done)
    | exact LUPDATE_ne _ _ _ _ ‹_›

theorem c_ListProg_list_compare_v_0 (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (Arrow a (Arrow b ORDERING_TYPE)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE b) ORDERING_TYPE))
      list_cmp ListProg.list_compare_v_0 := by
  unfold ListProg.list_compare_v_0
  refine recA3 (fun _ xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [list_cmp, list_compare, *]

theorem c_ListProg_sort2_tail_v (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow a (LIST_TYPE a)))) sort2_tail ListProg.sort2_tail_v := by
  mc [] <;> simp [sort2_tail, *]

theorem c_ListProg_sort3_tail_v (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow a (Arrow a (Arrow a (LIST_TYPE a)))))
      sort3_tail ListProg.sort3_tail_v := by
  mc [] <;> simp [sort3_tail, *]

theorem c_ListProg_rev_1_v (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a) (LIST_TYPE a)) REV ListProg.rev_1_v := by
  unfold ListProg.rev_1_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_merge_tail_v (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (Arrow (LIST_TYPE a)
      (Arrow (LIST_TYPE a) (LIST_TYPE a))))) merge_tail ListProg.merge_tail_v := by
  unfold ListProg.merge_tail_v
  refine recA5 (fun _ _ xs ys _ => xs.length + ys.length) rfl rfl ?_
  mc [] <;> simp [merge_tail, *]

theorem c_ListProg_div2_v : Arrow NUM NUM DIV2 ListProg.div2_v := by mc []

theorem c_ListProg_drop_1_v (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a)) DROP ListProg.drop_1_v := by
  unfold ListProg.drop_1_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp [drop_cons', *]

theorem c_ListProg_mergesortn_tail_v (a : α → v → Prop) :
    Arrow BOOL (Arrow (Arrow a (Arrow a BOOL)) (Arrow NUM (Arrow (LIST_TYPE a) (LIST_TYPE a))))
      mergesortN_tail ListProg.mergesortn_tail_v := by
  unfold ListProg.mergesortn_tail_v
  refine recA4 (fun _ _ n _ => n) rfl rfl ?_
  mc []
  all_goals first
    | (simp_all [mergesortN_tail]; done)
    | (simp only [DIV2]; omega)
    | exact mergesortN_tail_ne _ _ _ _ ‹_› ‹_› ‹_› ‹_›

theorem c_ListProg_mergesort_tail_v (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mergesort_tail ListProg.mergesort_tail_v := by
  mc []

theorem c_ListProg_sort_v (a : α → v → Prop) :
    Arrow (Arrow a (Arrow a BOOL)) (Arrow (LIST_TYPE a) (LIST_TYPE a)) mllist.sort ListProg.sort_v := by mc []

theorem c_ListProg_alookup_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType b) :
    Arrow (LIST_TYPE (PAIR_TYPE b a)) (Arrow b (OPTION_TYPE a)) ALOOKUP ListProg.alookup_v := by
  unfold ListProg.alookup_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [ALOOKUP, *]

theorem c_ListProg_aupdate_v (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow (PAIR_TYPE a b) (LIST_TYPE (PAIR_TYPE a b)))
      ListProg.AUPDATE ListProg.aupdate_v := by mc []

theorem c_ListProg_aevery_aux_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE a) (Arrow (Arrow (PAIR_TYPE a b) BOOL) (Arrow (LIST_TYPE (PAIR_TYPE a b)) BOOL))
      ListProg.AEVERY_AUX ListProg.aevery_aux_v := by
  unfold ListProg.aevery_aux_v
  refine recA3 (fun _ _ xs => xs.length) rfl rfl ?_
  mc [] <;> simp_all [ListProg.AEVERY_AUX, MEMBER]

theorem c_ListProg_aevery_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    Arrow (Arrow (PAIR_TYPE a b) BOOL) (Arrow (LIST_TYPE (PAIR_TYPE a b)) BOOL)
      ListProg.AEVERY ListProg.aevery_v := by mc []

theorem c_ListProg_amap_v (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    Arrow (Arrow b c) (Arrow (LIST_TYPE (PAIR_TYPE a b)) (LIST_TYPE (PAIR_TYPE a c)))
      ListProg.AMAP ListProg.amap_v := by
  unfold ListProg.amap_v
  refine recA2 (fun _ xs => xs.length) rfl rfl ?_
  mc []

theorem c_ListProg_adel_v (a : α → v → Prop) (b : β → v → Prop) (h : EqualityType a) :
    Arrow (LIST_TYPE (PAIR_TYPE a b)) (Arrow a (LIST_TYPE (PAIR_TYPE a b))) ListProg.ADEL ListProg.adel_v := by
  unfold ListProg.adel_v
  refine recA2 (fun xs _ => xs.length) rfl rfl ?_
  mc [] <;> simp [ListProg.ADEL, *]

end Aux.MCUPartC
