import CakeML.Aux.M12PartJ.SsaInst

/-! The SSA translation of the constructs without cut-sets, and of sequences and conditionals. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3

theorem alist_notin {β : Type} (ds : List Nat) (xs : List β) (l : HOL.num_map β) (x : Nat) (h : x ∉ ds) :
    sptree.lookup x (sptree.alist_insert ds xs l) = sptree.lookup x l := by
  induction ds generalizing xs with
  | nil => simp [sptree.alist_insert]
  | cons d ds ih =>
    cases xs with
    | nil => simp [sptree.alist_insert]
    | cons v xs =>
      simp only [List.mem_cons,not_or] at h
      simp only [sptree.alist_insert,Aux.lookup_insert,if_neg h.1]
      exact ih xs h.2

theorem alist_zip {β : Type} (ds : List Nat) (xs : List β) (l : HOL.num_map β) (hd : ds.Nodup) (x : Nat) (v : β)
    (h : (x,v) ∈ ds.zip xs) : sptree.lookup x (sptree.alist_insert ds xs l) = some v := by
  induction ds generalizing xs with
  | nil => simp at h
  | cons d ds ih =>
    cases xs with
    | nil => simp at h
    | cons w xs =>
      simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at h
      simp only [List.nodup_cons] at hd
      simp only [sptree.alist_insert,Aux.lookup_insert]
      rcases h with ⟨rfl,rfl⟩ | h
      · rw [if_pos rfl]
      · rw [if_neg (show x ≠ d from fun e => hd.1 (e ▸ (List.of_mem_zip h).1))]
        exact ih xs hd.2 h

theorem get_vars_congr {α C F : Type} (ls : List Nat) (s t : state α C F)
    (h : ∀ x ∈ ls, sptree.lookup x s.locals = sptree.lookup x t.locals) : get_vars ls s = get_vars ls t := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [get_vars,get_var,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem get_alist {α C F : Type} (ds : List Nat) (xs : List (word_loc α)) (l : HOL.num_map (word_loc α))
    (s : state α C F) (hd : ds.Nodup) (hl : ds.length = xs.length) :
    get_vars ds {s with locals := sptree.alist_insert ds xs l} = some xs := by
  induction ds generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons d ds ih =>
    cases xs with
    | nil => simp at hl
    | cons w xs =>
      simp only [List.nodup_cons] at hd
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      simp only [get_vars,get_var,sptree.alist_insert,Aux.lookup_insert_same]
      rw [get_vars_congr ds _ {s with locals := sptree.alist_insert ds xs l} ?_,ih xs hd.2 hl]
      intro x hx
      exact Aux.lookup_insert_ne _ _ _ _ (fun e => hd.1 (e ▸ hx))

/-- The argument registers `2k, 2k+2, …`. -/
theorem conv_nodup {β : Type} (k : Nat) (ls : List β) : (ls.mapIdx fun i _ => 2*(i+k)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_mapIdx]
  omega

theorem conv_even {β : Type} (k : Nat) (ls : List β) (x : Nat) (h : x ∈ ls.mapIdx fun i _ => 2*(i+k)) :
    x % 2 = 0 ∧ 2*k ≤ x := by
  rw [List.mem_mapIdx] at h
  obtain ⟨i,_,h⟩ := h
  omega

theorem slr_phys {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t)
    (hm : smo na ssa) (ds : List Nat) (xs : List β) (hd : ∀ x ∈ ds, x % 2 = 0) :
    slr na ssa s (sptree.alist_insert ds xs t) :=
  slr_tgt h hm (fun y hy _ => alist_notin ds xs t y (fun hh => hy (hd y hh)))

/-! ### Results that ignore the renaming -/

theorem post_res {β : Type} {lt : loops} {r : result β} {ssa ssa' : HOL.num_map Nat} {na na' : Nat}
    {s t : HOL.num_map (word_loc β)} (h : post lt (some r) ssa na s t) : post lt (some r) ssa' na' s t := by
  cases r <;> exact h

/-- A program that stops with the same state. -/
theorem ssim_stop {α C F : Type} {lt : loops} {p p' : wordLang.prog} {ssa ssa' : HOL.num_map Nat} {na na' : Nat}
    (h : ∀ (st : state α C F) (l : HOL.num_map (word_loc α)), slr na ssa st.locals l →
      ∀ r rst, evaluate (p,st) = (r,rst) → r ≠ some .Error →
        evaluate (p',{st with locals := l}) = (r,rst) ∧
          ((∃ a b, r = some (.Result a b)) ∨ (∃ a b, r = some (.Exception a b)) ∨ r = some .TimeOut ∨
            r = some .NotEnoughSpace ∨ ∃ a, r = some (.FinalFFI a))) :
    SSim α C F lt p p' ssa na ssa' na' := by
  apply ssim_det
  intro st l hl r rst h1 he
  obtain ⟨h2,h3⟩ := h st l hl r rst h1 he
  refine ⟨rst.locals,h2,?_⟩
  rcases h3 with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ | rfl | rfl | ⟨a,rfl⟩ <;> exact rfl

/-! ### Moves -/

theorem vars_zip {α C F : Type} (rhs ys : List Nat) (s : state α C F) (xs : List (word_loc α))
    (h : get_vars rhs s = some xs) (x y : Nat) (hm : (x,y) ∈ rhs.zip ys) :
    ∃ v, sptree.lookup x s.locals = some v ∧ (y,v) ∈ ys.zip xs := by
  induction rhs generalizing ys xs with
  | nil => simp at hm
  | cons a rhs ih =>
    cases ys with
    | nil => simp at hm
    | cons b ys =>
      cases xs with
      | nil => have := get_vars_len _ _ _ h; simp at this
      | cons v xs =>
        rw [get_vars_cons] at h
        simp only [List.zip_cons_cons,List.mem_cons,Prod.mk.injEq] at hm ⊢
        rcases hm with ⟨rfl,rfl⟩ | hm
        · exact ⟨v,h.1,Or.inl ⟨rfl,rfl⟩⟩
        · obtain ⟨w,h1,h2⟩ := ih ys xs h.2 hm
          exact ⟨w,h1,Or.inr h2⟩

theorem ssim_move {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (ha : na % 4 = 1) (pri : Nat) (ls : List (Nat × Nat))
    (hv : every_var bits (fun x => x < na) (.Move pri ls)) :
    SSim α C F lt (.Move pri ls) (ssa_cc_trans bits (.Move pri ls) ssa na lt).1 ssa na
      (ssa_cc_trans bits (.Move pri ls) ssa na lt).2.1 (ssa_cc_trans bits (.Move pri ls) ssa na lt).2.2 := by
  apply ssim_none
  intro st l hl
  rw [evaluate]
  by_cases hd : HOL.ALL_DISTINCT (ls.map Prod.fst)
  case neg => exact Or.inl (by rw [if_neg hd])
  rw [if_pos hd]
  cases hg : get_vars (ls.map Prod.snd) st with
  | none => exact Or.inl rfl
  | some xs =>
    refine Or.inr ?_
    simp only [ssa_cc_trans]
    generalize hr : list_next_var_rename (ls.map Prod.fst) ssa na = r
    obtain ⟨ys,ssa',na'⟩ := r
    obtain ⟨h1,h2,_⟩ := K.list1 _ _ _ _ _ _ hr
    have hylen : ys.length = ls.length := by rw [h2]; simp
    have hxlen := get_vars_len _ _ _ hg
    rw [Aux.ALL_DISTINCT_iff] at h1
    have hs := K.list _ ssa na st.locals l ys ssa' na' xs
      ⟨hr,hl,hm,by simp [hxlen],hv.1,hd,by unfold is_phy_var; omega⟩
    refine ⟨_,sptree.alist_insert ys xs l,rfl,?_,?_⟩
    · apply move_eq pri ys _ {st with locals := l} xs h1 (by simp [hylen])
      exact slr_vars st {st with locals := l} (fun x v hx => slr_get hl hx) _ _ hg
    · apply K.force
      refine ⟨hs,?_,?_⟩
      · rw [Aux.EVERY_iff]
        rintro ⟨x,y⟩ hxy
        rw [List.mem_filter] at hxy
        obtain ⟨v,hx,hy⟩ := vars_zip _ ys st xs hg x y hxy.1
        have hn : x ∉ ls.map Prod.fst := by simpa using hxy.2
        change sptree.lookup x (sptree.alist_insert _ _ _) = sptree.lookup y (sptree.alist_insert _ _ _)
        rw [alist_notin _ _ _ _ hn,hx,alist_zip ys xs l h1 y v hy]
      · intro y hy
        change y ∈ _ at hy
        rw [List.mem_map] at hy
        obtain ⟨⟨x,z⟩,hxy,rfl⟩ := hy
        rw [List.mem_filter] at hxy
        obtain ⟨v,hx,hy⟩ := vars_zip _ ys st xs hg x z hxy.1
        exact (Aux.domain_iff _ _).mpr ⟨v,alist_zip ys xs l h1 z v hy⟩

/-! ### Constructs that are translated to one instruction -/

section one
variable {α C F : Type} (K : Facts α C F) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
  (hm : smo na ssa) (ha : na % 4 = 1)
include hm

theorem ssim_get (n : Nat) (s : stackLang.store_name) (hn : n < na) :
    SSim α C F lt (.Get n s) (.Get na s) ssa na (sptree.insert n na ssa) (na+4) := by
  apply ssim_none
  intro st l hl
  rw [evaluate,evaluate]
  have h1 : get_store s {st with locals := l} = get_store s st := rfl
  rw [h1]
  cases get_store s st with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨_,_,rfl,rfl,slr_set w hl hm hn⟩

theorem ssim_locvalue (n v : Nat) (hn : n < na) :
    SSim α C F lt (.LocValue n v) (.LocValue na v) ssa na (sptree.insert n na ssa) (na+4) := by
  apply ssim_none
  intro st l hl
  rw [evaluate,evaluate]
  dsimp only
  split
  next => exact Or.inr ⟨_,_,rfl,rfl,slr_set _ hl hm hn⟩
  next => exact Or.inl rfl

theorem ssim_ptreq (n a b tw fw) (hn : n < na) :
    SSim α C F lt (.PtrEq n a b tw fw) (.PtrEq na (option_lookup ssa a) (option_lookup ssa b) tw fw) ssa na
      (sptree.insert n na ssa) (na+4) := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i w1 w2 h1 h2
  rw [evaluate,show get_var (option_lookup ssa a) {st with locals := l} = _ from slr_get hl h1,
    show get_var (option_lookup ssa b) {st with locals := l} = _ from slr_get hl h2]
  dsimp only
  split at h
  next ho => cases h; exact ⟨_,rfl,slr_set _ hl hm hn⟩
  next po ho => cases h; exact ⟨_,rfl,slr_set _ hl hm hn⟩

include K
theorem ssim_assign (n : Nat) (e : wordLang.exp) (hn : n < na) :
    SSim α C F lt (.Assign n e) (.Assign na (ssa_cc_trans_exp ssa e)) ssa na (sptree.insert n na ssa) (na+4) := by
  apply sim_assign K hm hn (e := e)
  · intro s; rw [evaluate]; rfl
  · intro s; rw [evaluate]; rfl

theorem ssim_heap (b : asm.binop) (n v : Nat) (hn : n < na) :
    SSim α C F lt (.OpCurrHeap b n v) (.OpCurrHeap b na (option_lookup ssa v)) ssa na (sptree.insert n na ssa) (na+4) := by
  apply sim_assign K hm hn (e := .Op b [.Var v,.Lookup .CurrHeap])
  · intro s; rw [evaluate]; rfl
  · intro s; rw [evaluate]; simp only [ssa_cc_trans_exp,List.map_cons,List.map_nil]; rfl

omit hm
theorem ssim_set (n : stackLang.store_name) (e : wordLang.exp) :
    SSim α C F lt (.Set n e) (.Set n (ssa_cc_trans_exp ssa e)) ssa na ssa na := by
  apply ssim_none
  intro st l hl
  rw [evaluate,evaluate]
  split
  next => exact Or.inl rfl
  next =>
    cases hw : word_exp st e with
    | none => exact Or.inl rfl
    | some w => rw [facts_exp K hl hw]; exact Or.inr ⟨_,l,rfl,rfl,hl⟩

theorem ssim_store (n : Nat) (e : wordLang.exp) :
    SSim α C F lt (.Store e n) (.Store (ssa_cc_trans_exp ssa e) (option_lookup ssa n)) ssa na ssa na := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i a w hw hx
  rw [evaluate,facts_exp K hl hw,show get_var (option_lookup ssa n) {st with locals := l} = _ from slr_get hl hx]
  simp only [mem_store] at h ⊢
  by_cases hd : st.mdomain a
  · rw [if_pos hd] at h ⊢; cases h; exact ⟨l,rfl,hl⟩
  · rw [if_neg hd] at h; cases h; exact absurd rfl he

end one

theorem ssim_skip (α C F : Type) (lt : loops) (ssa : HOL.num_map Nat) (na : Nat) :
    SSim α C F lt .Skip .Skip ssa na ssa na := by
  apply ssim_none
  intro st l hl
  exact Or.inr ⟨st,l,by rw [evaluate],by rw [evaluate],hl⟩

theorem ssim_tick (α C F : Type) (lt : loops) (ssa : HOL.num_map Nat) (na : Nat) :
    SSim α C F lt .Tick .Tick ssa na ssa na := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  rw [evaluate]
  dsimp only
  split at h
  next hc =>
    cases h
    rw [if_pos hc]
    refine ⟨HOL.LN,?_,?_⟩
    · simp [flush_state]
    · simp [post,flush_state]
  next hc => cases h; rw [if_neg hc]; exact ⟨l,rfl,hl⟩

theorem ssim_dbw {α C F : Type} {lt : loops} {ssa : HOL.num_map Nat} {na : Nat} (a b : Nat) :
    SSim α C F lt (.DataBufferWrite a b) (.DataBufferWrite (option_lookup ssa a) (option_lookup ssa b)) ssa na ssa na := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i w1 w2 h1 h2
  rw [evaluate,show get_var (option_lookup ssa a) {st with locals := l} = _ from slr_get hl h1,
    show get_var (option_lookup ssa b) {st with locals := l} = _ from slr_get hl h2]
  dsimp only
  cases hb : buffer_write st.data_buffer w1 w2 with
  | none => rw [hb] at h; cases h; exact absurd rfl he
  | some db => rw [hb] at h; cases h; exact ⟨l,rfl,hl⟩

theorem ssim_consts {α C F : Type} {lt : loops} {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1)
    (a b c d ws) (hc : c < na) (hd : d < na) :
    SSim α C F lt (.StoreConsts a b c d ws)
      (.Seq (.Move 1 [(4,option_lookup ssa c),(6,option_lookup ssa d)])
        (.Seq (.StoreConsts 0 2 4 6 ws) (.Move 1 [(na+4,4),(na,6)]))) ssa na
      (sptree.insert c (na+4) (sptree.insert d na ssa)) (na+4+4) := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i x y hx hy
  split at h
  case isTrue => cases h; exact absurd rfl he
  rename_i hcd
  cases h
  have tx := slr_get hl hx
  have ty := slr_get hl hy
  let l1 := sptree.insert 4 (.Word x) (sptree.insert 6 (.Word y) l)
  let l2 := sptree.insert 4 (.Word (x + HOL.bytes_in_word * HOL.n2w ws.length)) (sptree.insert 6 (.Word y)
    (sptree.delete 0 (sptree.delete 2 l1)))
  let mem := const_writes x y (ws.map (fun (b,i) => (b,HOL.i2w i))) st.memory
  have e1 := move2_eq 1 4 (option_lookup ssa c) 6 (option_lookup ssa d) {st with locals := l} (.Word x) (.Word y)
    (by decide) tx ty
  have e2 : evaluate (.StoreConsts 0 2 4 6 ws,{st with locals := l1}) = (none,{st with memory := mem, locals := l2}) := by
    have g1 : get_var 4 {st with locals := l1} = some (.Word x) := Aux.lookup_insert_same _ _ _
    have g2 : get_var 6 {st with locals := l1} = some (.Word y) :=
      (Aux.lookup_insert_ne _ _ _ _ (by decide)).trans (Aux.lookup_insert_same _ _ _)
    rw [evaluate,g1,g2]
    simp only [if_neg hcd]
    rfl
  have e3 := move2_eq 1 (na+4) 4 na 6 {st with memory := mem, locals := l2} (.Word (x + HOL.bytes_in_word * HOL.n2w ws.length)) (.Word y)
    (by omega) (Aux.lookup_insert_same _ _ _) ((Aux.lookup_insert_ne _ _ _ _ (by decide)).trans (Aux.lookup_insert_same _ _ _))
  refine ⟨sptree.insert (na+4) (.Word (x + HOL.bytes_in_word * HOL.n2w ws.length)) (sptree.insert na (.Word y) l2),?_,?_⟩
  · rw [seq_none_loc _ e1,seq_none _ e2 rfl rfl,e3]
    rfl
  · have hs : slr na ssa (sptree.delete a (sptree.delete b st.locals)) l := by
      apply slr_src hl
      intro z v hz
      rw [Aux.lookup_delete,Aux.lookup_delete] at hz
      split at hz
      next => cases hz
      next => split at hz; cases hz; exact hz
    refine slr_set2 _ _ hs hm ha hd hc ?_
    intro y hy
    simp only [l2,l1,Aux.lookup_insert,Aux.lookup_delete,show y ≠ 0 by omega,show y ≠ 2 by omega,show y ≠ 4 by omega,
      show y ≠ 6 by omega,if_false]

/-! ### Shared memory -/

theorem ssim_share {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (op : asm.memop) (v : Nat) (e : wordLang.exp) (hv : v < na) :
    SSim α C F lt (.ShareInst op v e) (ssa_cc_trans bits (.ShareInst op v e) ssa na lt).1 ssa na
      (ssa_cc_trans bits (.ShareInst op v e) ssa na lt).2.1 (ssa_cc_trans bits (.ShareInst op v e) ssa na lt).2.2 := by
  have key1 : ∀ (st : state α C F) l r rst (o : Option (ffi.ffi_result F)), slr na ssa st.locals l →
      sh_mem_set_var o v st = (r,rst) → r ≠ some .Error →
      ∃ l', sh_mem_set_var o na {st with locals := l} = (r,{rst with locals := l'}) ∧
        post lt r (sptree.insert v na ssa) (na+4) rst.locals l' := by
    intro st l r rst o hl ho he
    cases o with
    | none => cases ho; exact absurd rfl he
    | some o =>
      cases o with
      | FFI_final o => cases ho; exact ⟨HOL.LN,by simp [sh_mem_set_var,flush_state],by simp [post,flush_state]⟩
      | FFI_return nf b => cases ho; exact ⟨_,rfl,slr_set _ hl hm hv⟩
  have key2 : ∀ (st : state α C F) l r rst (c : Prop) (d : ffi.ffi_result F), slr na ssa st.locals l →
      (if c then
        match d with
        | ffi.ffi_result.FFI_final outcome => (some (result.FinalFFI outcome), flush_state True st)
        | ffi.ffi_result.FFI_return new_ffi _ => (none, {st with ffi := new_ffi})
      else (some .Error, st)) = (r,rst) → r ≠ some .Error → ∃ l',
      (if c then
        match d with
        | ffi.ffi_result.FFI_final outcome => (some (result.FinalFFI outcome), flush_state True {st with locals := l})
        | ffi.ffi_result.FFI_return new_ffi _ => (none, {{st with locals := l} with ffi := new_ffi})
      else (some .Error, {st with locals := l})) = (r,{rst with locals := l'}) ∧ post lt r ssa na rst.locals l' := by
    intro st l r rst c d hl ho he
    split at ho
    case isFalse => cases ho; exact absurd rfl he
    rename_i hc
    rw [if_pos hc]
    cases d with
    | FFI_final o => cases ho; exact ⟨HOL.LN,by simp [flush_state],by simp [post,flush_state]⟩
    | FFI_return nf b => cases ho; exact ⟨l,rfl,hl⟩
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i a hw
  have hw' := facts_exp K hl hw
  have hc : ∀ w, get_var v st = some w → get_var (option_lookup ssa v) {st with locals := l} = some w :=
    fun w h => slr_get hl h
  cases op
  case Load => simp only [ssa_cc_trans,next_var_rename]; rw [if_neg (by simp)]; dsimp only;rw [evaluate,hw']; exact key1 _ _ _ _ _ hl h he
  case Load8 => simp only [ssa_cc_trans,next_var_rename]; rw [if_neg (by simp)]; dsimp only;rw [evaluate,hw']; exact key1 _ _ _ _ _ hl h he
  case Load16 => simp only [ssa_cc_trans,next_var_rename]; rw [if_neg (by simp)]; dsimp only;rw [evaluate,hw']; exact key1 _ _ _ _ _ hl h he
  case Load32 => simp only [ssa_cc_trans,next_var_rename]; rw [if_neg (by simp)]; dsimp only;rw [evaluate,hw']; exact key1 _ _ _ _ _ hl h he
  all_goals
    simp only [ssa_cc_trans]
    rw [if_pos (by simp)]
    dsimp only
    rw [evaluate,hw']
    simp only [share_inst] at h ⊢
    split at h
    case h_2 => cases h; exact absurd rfl he
    rename_i w hx
    rw [hc _ hx]
    exact key2 _ _ _ _ _ _ hl h he

/-! ### Leaving -/

theorem ssim_raise {α C F : Type} {lt : loops} {ssa : HOL.num_map Nat} {na : Nat} (n : Nat) :
    SSim α C F lt (.Raise n) (.Seq (.Move 1 [(2,option_lookup ssa n)]) (.Raise 2)) ssa na ssa na := by
  apply ssim_stop
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_1 => cases h; exact absurd rfl he
  rename_i w hw
  have h2 : get_var 2 {st with locals := sptree.insert 2 w l} = some w := Aux.lookup_insert_same _ _ _
  have hj : jump_exc {st with locals := sptree.insert 2 w l} = jump_exc st := rfl
  rw [seq_none_loc _ (move1_eq 1 2 _ {st with locals := l} w (slr_get hl hw))]
  dsimp only
  rw [evaluate,h2]
  dsimp only
  rw [hj]
  split at h
  case h_2 => cases h; exact absurd rfl he
  cases h
  exact ⟨rfl,Or.inr (Or.inl ⟨_,_,rfl⟩)⟩

theorem ssim_return {α C F : Type} (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa) (n : Nat) (ns : List Nat) :
    SSim α C F lt (.Return n ns) (ssa_cc_trans bits (.Return n ns) ssa na lt).1 ssa na ssa na := by
  apply ssim_stop
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i l1 l2 ys hw hy
  cases h
  simp only [ssa_cc_trans]
  have hlen := get_vars_len _ _ _ hy
  have hg := slr_vars st {st with locals := l} (fun x v hx => slr_get hl hx) _ _ hy
  let l1' := sptree.alist_insert ((ns.map (option_lookup ssa)).mapIdx fun i _ => 2*(i+1)) ys l
  have h1 : get_var (option_lookup ssa n) {st with locals := l1'} = some (.Loc l1 l2) := by
    refine (alist_notin _ _ _ _ (fun hh => ?_)).trans (slr_get hl hw)
    exact (slr_opt hl hm hw).1 (conv_even 1 _ _ hh).1
  have h2 := get_alist ((ns.map (option_lookup ssa)).mapIdx fun i _ => 2*(i+1)) ys l st (conv_nodup 1 _) (by simp [hlen])
  rw [seq_none_loc _ (move_eq 0 _ _ {st with locals := l} ys (conv_nodup 1 _) (by simp) hg)]
  dsimp only [l1'] at h1 ⊢
  rw [evaluate,h1,h2]
  exact ⟨rfl,Or.inl ⟨_,_,rfl⟩⟩

/-! ### Break and Continue -/

theorem oEL_mem {β : Type} (n : Nat) (ls : List β) (x : β) (h : oEL n ls = some x) : x ∈ ls := by
  induction ls generalizing n with
  | nil => simp [oEL] at h
  | cons a ls ih =>
    cases n with
    | zero => simp [oEL] at h; simp [h]
    | succ n => simp only [oEL] at h; exact List.mem_cons_of_mem _ (ih n (by simpa using h))

theorem reconcile_run {α C F : Type} (K : Facts α C F) {ssa tgt : HOL.num_map Nat} {na : Nat} {ns : HOL.num_map Unit}
    (q : wordLang.prog) (st : state α C F) (l : HOL.num_map (word_loc α)) (hl : slr na ssa st.locals l)
    (hi : ∀ x y, sptree.domain ns x → sptree.domain ns y → option_lookup tgt x = option_lookup tgt y → x = y) :
    ∃ l', evaluate (if ssa_reconcile ssa tgt ns = .Skip then q else .Seq (ssa_reconcile ssa tgt ns) q,{st with locals := l}) =
        evaluate (q,{st with locals := l'}) ∧ strel (option_lookup tgt) (sptree.domain ns) st.locals l' := by
  obtain ⟨cst',h1,h2,h3⟩ := K.recon na ssa tgt st.locals ns {st with locals := l} ⟨hl,fun _ _ => trivial,hi⟩
  split
  next h =>
    rw [h,evaluate] at h1
    cases h1
    exact ⟨l,rfl,h3⟩
  next h =>
    have hw := wrel_eq h2
    have hp : cst'.permute = st.permute := by
      have hh : (evaluate (ssa_reconcile ssa tgt ns,{st with locals := l})).2.permute = st.permute := by
        unfold ssa_reconcile
        dsimp only
        split
        next => rw [evaluate]
        next =>
          rw [evaluate]
          split
          next => split <;> rfl
          next => rfl
      rw [h1] at hh
      exact hh
    have he : cst' = {st with locals := cst'.locals} := by rw [hw,hp]
    refine ⟨cst'.locals,?_,h3⟩
    rw [he] at h1
    exact seq_none_loc (s := {st with locals := l}) q h1

theorem ssim_break {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hlt : lto lt) (n : Nat) :
    SSim α C F lt (.Break n) (ssa_cc_trans bits (.Break n) ssa na lt).1 ssa na ssa na := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  cases h
  simp only [ssa_cc_trans,post]
  cases ho : oEL n lt with
  | none => exact ⟨l,by rw [evaluate],trivial⟩
  | some p =>
    obtain ⟨tgt,ns,es⟩ := p
    obtain ⟨l',h1,h2⟩ := reconcile_run K (.Break n) st l hl (hlt _ _ _ (oEL_mem _ _ _ ho)).2
    exact ⟨l',by dsimp only at h1 ⊢; rw [h1,evaluate],h2⟩

theorem ssim_continue {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hlt : lto lt) (n : Nat) :
    SSim α C F lt (.Continue n) (ssa_cc_trans bits (.Continue n) ssa na lt).1 ssa na ssa na := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  cases h
  simp only [ssa_cc_trans,post]
  cases ho : oEL n lt with
  | none => exact ⟨l,by rw [evaluate],trivial⟩
  | some p =>
    obtain ⟨tgt,ns,es⟩ := p
    obtain ⟨l',h1,h2⟩ := reconcile_run K (.Continue n) st l hl (hlt _ _ _ (oEL_mem _ _ _ ho)).1
    exact ⟨l',by dsimp only at h1 ⊢; rw [h1,evaluate],h2⟩

/-! ### Sequences, conditionals, `MustTerminate` -/

theorem seq_ev {α C F : Type} (p q : wordLang.prog) (s : state α C F) :
    evaluate (.Seq p q,s) = if (evaluate (p,s)).1 = none then evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate,fix_clock_evaluate]

theorem perm_swap {α C F : Type} (p : wordLang.prog) (st : state α C F) (perm : Nat → Nat → Nat)
    (r : Option (result α)) (u : state α C F) (h : evaluate (p,st) = (r,u)) (he : r ≠ some .Error) :
    ∃ perm', evaluate (p,{st with permute := perm'}) = (r,{u with permute := perm}) := by
  letI : Nonempty C := ⟨(st.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨st.ffi.ffi_state⟩
  have hh := wordProps.permute_swap_lemma p st perm
  rw [h] at hh
  exact hh he

theorem ssim_seq {α C F : Type} {lt : loops} {p p' q q' : wordLang.prog} {ssa ssa1 ssa2 : HOL.num_map Nat} {na n1 n2 : Nat}
    (hp : SSim α C F lt p p' ssa na ssa1 n1) (hq : SSim α C F lt q q' ssa1 n1 ssa2 n2) :
    SSim α C F lt (.Seq p q) (.Seq p' q') ssa na ssa2 n2 := by
  intro st l p0 hl
  obtain ⟨q1,h⟩ := hp st l p0 hl
  generalize h1 : evaluate (p,{st with permute := q1}) = e at h
  obtain ⟨r,u⟩ := e
  dsimp only at h
  by_cases he : r = some .Error
  · refine ⟨q1,Or.inl ?_⟩
    rw [seq_ev,h1]
    subst he
    rfl
  rcases h with h | ⟨l1,q1',h2,h3⟩
  · exact absurd h he
  cases r with
  | some r =>
    refine ⟨q1,Or.inr ⟨l1,q1',?_,?_⟩⟩
    · rw [seq_ev,seq_ev,h1,h2]; rfl
    · rw [seq_ev,h1]; exact post_res h3
  | none =>
    obtain ⟨q2,h4⟩ := hq u l1 q1' h3
    obtain ⟨q3,h5⟩ := perm_swap p {st with permute := q1} q2 none u h1 (by simp)
    have h6 : evaluate (.Seq p q,{st with permute := q3}) = evaluate (q,{u with permute := q2}) := by
      rw [seq_ev]
      dsimp only at h5
      rw [h5]
      rfl
    refine ⟨q3,?_⟩
    rw [h6]
    rcases h4 with h4 | ⟨l2,q2',h4,h7⟩
    · exact Or.inl h4
    · refine Or.inr ⟨l2,q2',?_,h7⟩
      rw [seq_ev,h2]
      exact h4

theorem ssim_must {α C F : Type} {lt : loops} {p p' : wordLang.prog} {ssa ssa1 : HOL.num_map Nat} {na n1 : Nat}
    (hp : SSim α C F lt p p' ssa na ssa1 n1) : SSim α C F lt (.MustTerminate p) (.MustTerminate p') ssa na ssa1 n1 := by
  intro st l p0 hl
  obtain ⟨q1,h⟩ := hp {st with clock := MustTerminate_limit α, termdep := st.termdep - 1} l p0 hl
  refine ⟨q1,?_⟩
  rw [evaluate,evaluate]
  dsimp only at h ⊢
  by_cases ht : st.termdep = 0
  · exact Or.inl (by rw [if_pos ht])
  rw [if_neg ht,if_neg ht]
  generalize evaluate (p,{st with permute := q1, clock := MustTerminate_limit α, termdep := st.termdep - 1}) = e at h ⊢
  obtain ⟨r,u⟩ := e
  dsimp only at h ⊢
  by_cases hto : r = some .TimeOut
  · exact Or.inl (by rw [if_pos hto])
  rcases h with h | ⟨l1,q1',h2,h3⟩
  · exact Or.inl (by rw [if_neg hto]; exact h)
  · refine Or.inr ⟨l1,q1',?_,?_⟩
    · rw [h2]; dsimp only; rw [if_neg hto,if_neg hto]
    · rw [if_neg hto]; exact h3

/-- Appending code that only renames. -/
theorem ssim_cons {α C F : Type} {lt : loops} {p p' c : wordLang.prog} {ssa ssa1 ssa2 : HOL.num_map Nat} {na n1 n2 : Nat}
    (hp : SSim α C F lt p p' ssa na ssa1 n1)
    (hc : ∀ st cst : state α C F, slr n1 ssa1 st.locals cst.locals →
      (evaluate (c,cst)).1 = none ∧ slr n2 ssa2 st.locals (evaluate (c,cst)).2.locals ∧ wrel cst (evaluate (c,cst)).2) :
    SSim α C F lt p (.Seq p' c) ssa na ssa2 n2 := by
  intro st l p0 hl
  obtain ⟨q1,h⟩ := hp st l p0 hl
  refine ⟨q1,?_⟩
  rcases h with h | ⟨l1,q1',h2,h3⟩
  · exact Or.inl h
  generalize evaluate (p,{st with permute := q1}) = e at h2 h3 ⊢
  obtain ⟨r,u⟩ := e
  refine Or.inr ?_
  rw [seq_ev,h2]
  dsimp only at h2 h3 ⊢
  cases r with
  | some r => exact ⟨l1,q1',rfl,post_res h3⟩
  | none =>
    rw [if_pos rfl]
    obtain ⟨h4,h5,h6⟩ := hc u {u with locals := l1, permute := q1'} h3
    exact ⟨_,(evaluate (c,{u with locals := l1, permute := q1'})).2.permute,Prod.ext h4 (wrel_eq h6),h5⟩

def ren_imm (ssa : HOL.num_map Nat) : asm.reg_imm → asm.reg_imm
  | .Reg r => .Reg (option_lookup ssa r)
  | .Imm v => .Imm v

theorem ssim_if {α C F : Type} {lt : loops} {p p' q q' : wordLang.prog} {ssa ssa2 : HOL.num_map Nat} {na n1 n2 : Nat}
    (hle : na ≤ n1) (c : asm.cmp) (r : Nat) (ri : asm.reg_imm)
    (hp : SSim α C F lt p p' ssa na ssa2 n2) (hq : SSim α C F lt q q' ssa n1 ssa2 n2) :
    SSim α C F lt (.If c r ri p q) (.If c (option_lookup ssa r) (ren_imm ssa ri) p' q') ssa na ssa2 n2 := by
  intro st l p0 hl
  have hbad : (∀ q0, (evaluate (.If c r ri p q,{st with permute := q0})).1 = some .Error) →
      ∃ q0, (evaluate (.If c r ri p q,{st with permute := q0})).1 = some .Error ∨
      ∃ l' q'', evaluate (.If c (option_lookup ssa r) (ren_imm ssa ri) p' q',{st with locals := l, permute := p0}) =
          ((evaluate (.If c r ri p q,{st with permute := q0})).1,
            {(evaluate (.If c r ri p q,{st with permute := q0})).2 with locals := l', permute := q''}) ∧
        post lt (evaluate (.If c r ri p q,{st with permute := q0})).1 ssa2 n2 (evaluate (.If c r ri p q,{st with permute := q0})).2.locals l' :=
    fun h => ⟨p0,Or.inl (h p0)⟩
  cases h1 : get_var r st with
  | none =>
    apply hbad
    intro q0
    rw [evaluate,show get_var r {st with permute := q0} = none from h1]
  | some a =>
  cases h2 : get_var_imm ri st with
  | none =>
    apply hbad
    intro q0
    have h2' : get_var_imm ri {st with permute := q0} = none := by cases ri <;> exact h2
    rw [evaluate,h2']
    split
    next h => cases h
    next => rfl
  | some b =>
  have h1' : get_var (option_lookup ssa r) {st with locals := l, permute := p0} = some a := slr_get hl h1
  have h2' : get_var_imm (ren_imm ssa ri) {st with locals := l, permute := p0} = some b := by
    cases ri with
    | Reg n => exact slr_get hl h2
    | Imm w => exact h2
  have h1p : ∀ q0, get_var r {st with permute := q0} = some a := fun _ => h1
  have h2p : ∀ q0, get_var_imm ri {st with permute := q0} = some b := fun _ => by cases ri <;> exact h2
  cases h3 : word_cmp c a b with
  | none =>
    apply hbad
    intro q0
    rw [evaluate,h1p,h2p]
    simp only [h3]
  | some h =>
    by_cases hh : h
    · obtain ⟨q1,h4⟩ := hp st l p0 hl
      refine ⟨q1,?_⟩
      have e1 : evaluate (.If c r ri p q,{st with permute := q1}) = evaluate (p,{st with permute := q1}) := by
        rw [evaluate,h1p,h2p]; simp only [h3,if_pos hh]
      rw [e1]
      rcases h4 with h4 | ⟨l1,q1',h4,h5⟩
      · exact Or.inl h4
      · refine Or.inr ⟨l1,q1',?_,h5⟩
        rw [evaluate,h1',h2']; simp only [h3,if_pos hh]; exact h4
    · obtain ⟨q1,h4⟩ := hq st l p0 (slr_more hl hle)
      refine ⟨q1,?_⟩
      have e1 : evaluate (.If c r ri p q,{st with permute := q1}) = evaluate (q,{st with permute := q1}) := by
        rw [evaluate,h1p,h2p]; simp only [h3,if_neg hh]
      rw [e1]
      rcases h4 with h4 | ⟨l1,q1',h4,h5⟩
      · exact Or.inl h4
      · refine Or.inr ⟨l1,q1',?_,h5⟩
        rw [evaluate,h1',h2']; simp only [h3,if_neg hh]; exact h4

end Aux.M12PartJ
