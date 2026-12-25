import CakeML.Aux.M12PartJ.SsaCut

/-! The SSA translation of `FFI`, `Install` and `Alloc`. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3

/-- The move that saves the variables of a cut-set. -/
abbrev smov (ssa : HOL.num_map Nat) (na : Nat) (names : wordLang.cutsets) :=
  list_next_var_rename_move ssa (na+2) (cutls names)

/-- The names that survive a cut-set. -/
abbrev scut (ssa : HOL.num_map Nat) (names : wordLang.cutsets) : HOL.num_map Nat :=
  sptree.inter ssa (sptree.union names.1 names.2)

/-- The move that restores the variables of a cut-set. -/
abbrev rmov (ssa : HOL.num_map Nat) (na : Nat) (names : wordLang.cutsets) :=
  smov (scut (smov ssa na names).2.1 names) (smov ssa na names).2.2 names

theorem save_names {α C F : Type} (K : Facts α C F) {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1)
    (names : wordLang.cutsets) : smo (smov ssa na names).2.2 (smov ssa na names).2.1 ∧ (smov ssa na names).2.2 % 4 = 3 ∧
      na + 2 ≤ (smov ssa na names).2.2 ∧
      (∀ x ∈ cutls names, ∀ y ∈ cutls names, option_lookup (smov ssa na names).2.1 x =
        option_lookup (smov ssa na names).2.1 y → x = y) := by
  obtain ⟨h1,h2,h3⟩ := rename_names K (smo_more hm (Nat.le_add_right na 2)) (Or.inr (by omega)) (cutls names) (cutls_nodup names)
  have h2' : (smov ssa na names).2.2 = na + 2 + 4*(cutls names).length := h2
  exact ⟨h1,by omega,by omega,h3⟩

theorem restore_names {α C F : Type} (K : Facts α C F) {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1)
    (names : wordLang.cutsets) : smo (rmov ssa na names).2.2 (rmov ssa na names).2.1 ∧ (rmov ssa na names).2.2 % 4 = 1 ∧
      na + 4 ≤ (rmov ssa na names).2.2 := by
  obtain ⟨h1,h2,h3,_⟩ := save_names K hm ha names
  obtain ⟨h4,h5,_⟩ := rename_names K (smo_more (smo_cut h1 names) (Nat.le_add_right _ 2)) (Or.inl (by omega))
    (cutls names) (cutls_nodup names)
  have h5' : (rmov ssa na names).2.2 = (smov ssa na names).2.2 + 2 + 4*(cutls names).length := h5
  exact ⟨h4,by omega,by omega⟩

theorem slr_dom {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t) (ls : List Nat)
    (hin : ∀ x ∈ ls, ∃ v, sptree.lookup x s = some v) : ∀ x ∈ ls, ∃ y, sptree.lookup x ssa = some y := by
  intro x hx
  obtain ⟨v,hv⟩ := hin x hx
  obtain ⟨y,hy,_⟩ := ((slr_iff _ _ _ _).mp h).2 x v hv
  exact ⟨y,hy⟩

theorem save_run {α C F : Type} (K : Facts α C F) (s : state α C F) {src l : HOL.num_map (word_loc α)}
    {ssa : HOL.num_map Nat} {na : Nat} (hl : slr na ssa src l) (hm : smo na ssa) (ha : na % 4 = 1)
    (names : wordLang.cutsets) (hin : ∀ x ∈ cutls names, ∃ v, sptree.lookup x src = some v) :
    ∃ l1, evaluate ((smov ssa na names).1,{s with locals := l}) = (none,{s with locals := l1}) ∧
      slr (smov ssa na names).2.2 (smov ssa na names).2.1 src l1 ∧ under (option_lookup ssa) src l1 := by
  obtain ⟨l1,h1,h2,_,h3⟩ := rename_run K s (slr_more hl (Nat.le_add_right na 2)) (smo_more hm (Nat.le_add_right na 2))
    (Or.inr (by omega)) (cutls names) (slr_dom hl _ hin) (cutls_nodup names)
  exact ⟨l1,h1,h2,h3⟩

theorem restore_run {α C F : Type} (K : Facts α C F) (s : state α C F) {src l s2 t2 : HOL.num_map (word_loc α)}
    {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa) (ha : na % 4 = 1)
    (names : wordLang.cutsets) (hin : ∀ x ∈ cutls names, ∃ v, sptree.lookup x src = some v)
    (hl : slr (smov ssa na names).2.2 (smov ssa na names).2.1 src l)
    (hd : ∀ x, (∃ v, sptree.lookup x s2 = some v) ↔ x ∈ cutls names)
    (hr : under (option_lookup (smov ssa na names).2.1) s2 t2) :
    ∃ l3, evaluate ((rmov ssa na names).1,{s with locals := t2}) = (none,{s with locals := l3}) ∧
      slr (rmov ssa na names).2.2 (rmov ssa na names).2.1 s2 l3 ∧ (∀ w, w % 2 = 0 → sptree.lookup w l3 = sptree.lookup w t2) := by
  obtain ⟨h1,h2,h3,_⟩ := save_names K hm ha names
  have hc := slr_cut hl names hin hd hr
  obtain ⟨l3,h4,h5,h6,_⟩ := rename_run K s (slr_more hc (Nat.le_add_right _ 2)) (smo_more (smo_cut h1 names) (Nat.le_add_right _ 2))
    (Or.inl (by omega)) (cutls names) (slr_dom hc _ (fun x hx => (hd x).mpr hx)) (cutls_nodup names)
  exact ⟨l3,h4,h5,h6⟩

theorem cut_env_sim {α C F : Type} (K : Facts α C F) (f : Nat → Nat) (names : wordLang.cutsets)
    {src l e : HOL.num_map (word_loc α)} (hc : cut_env names src = some e)
    (hi : ∀ x ∈ cutls names, ∀ y ∈ cutls names, f x = f y → x = y) (hr : under f src l) :
    ∃ y, cut_env (apply_nummaps_key f names) l = some y ∧ (∀ x, (∃ v, sptree.lookup x e = some v) ↔ x ∈ cutls names) ∧
      under f e y := by
  have hin : ∀ x, HOL.UNION (sptree.domain names.1) (sptree.domain names.2) x ↔ x ∈ cutls names :=
    fun x => (mem_cutls names x).symm
  obtain ⟨y,h1,h2,h3,h4,h5⟩ := K.cutenv names src l e f
    ⟨⟨fun _ _ => trivial,fun x y hx hy => hi x ((hin x).mp hx) y ((hin y).mp hy)⟩,hc,fun x v _ hv => hr x v hv⟩
  have hd : ∀ x, (∃ v, sptree.lookup x e = some v) ↔ x ∈ cutls names := fun x => by rw [← Aux.domain_iff,h5,hin]
  exact ⟨y,h1,hd,fun x v hv => h3 x v ((hin x).mpr ((hd x).mp ⟨v,hv⟩)) hv⟩

/-- Registers that are even do not matter for `under`. -/
theorem under_phys {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t)
    (hm : smo na ssa) (ds : List Nat) (xs : List β) (hd : ∀ x ∈ ds, x % 2 = 0) :
    under (option_lookup ssa) s (sptree.alist_insert ds xs t) :=
  fun _ _ hv => slr_get (slr_phys h hm ds xs hd) hv

theorem ssim_ffi {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (ha : na % 4 = 1) (i : mlstring.mlstring)(p1 n1 p2 n2 : Nat) (names : wordLang.cutsets) :
    SSim α C F lt (.FFI i p1 n1 p2 n2 names) (ssa_cc_trans bits (.FFI i p1 n1 p2 n2 names) ssa na lt).1 ssa na
      (rmov ssa na names).2.1 (rmov ssa na names).2.2 := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i w1 w2 w3 w4 h1 h2 h3 h4
  split at h
  case h_1 => cases h; exact absurd rfl he
  rename_i env henv
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i b1 b2 hb1 hb2
  have hin := cut_env_dom henv
  obtain ⟨m1,m2,m3,m4⟩ := save_names K hm ha names
  obtain ⟨l1,e1,r1,_⟩ := save_run K st hl hm ha names hin
  let f := option_lookup (smov ssa na names).2.1
  let l2 := sptree.alist_insert [2,4,6,8] [word_loc.Word w2,.Word w1,.Word w4,.Word w3] l1
  have e2 : evaluate (.Move 1 [(2,f p1),(4,f n1),(6,f p2),(8,f n2)],{st with locals := l1}) = (none,{st with locals := l2}) :=
    move_eq 1 [2,4,6,8] [f p1,f n1,f p2,f n2] {st with locals := l1} [.Word w2,.Word w1,.Word w4,.Word w3] (by simp) rfl
      (slr_vars st {st with locals := l1} (fun x v hx => slr_get r1 hx) [p1,n1,p2,n2] _
        (by simp only [get_vars,h1,h2,h3,h4]))
  have r2 : slr _ _ st.locals l2 := slr_phys r1 m1 [2,4,6,8] [word_loc.Word w2,.Word w1,.Word w4,.Word w3] (by simp)
  obtain ⟨y,c1,c2,c3⟩ := cut_env_sim K f names henv m4 (fun x v hx => slr_get r2 hx)
  have g1 : get_var 2 {st with locals := l2} = some (.Word w2) := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have g2 : get_var 4 {st with locals := l2} = some (.Word w1) := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have g3 : get_var 6 {st with locals := l2} = some (.Word w4) := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have g4 : get_var 8 {st with locals := l2} = some (.Word w3) := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have ht : ∀ c, evaluate (.Seq (smov ssa na names).1 (.Seq (.Move 1 [(2,f p1),(4,f n1),(6,f p2),(8,f n2)]) c),{st with locals := l}) =
      evaluate (c,{st with locals := l2}) := by
    intro c
    rw [seq_none_loc _ e1,seq_none_loc _ e2]
  change ∃ l', evaluate (.Seq (smov ssa na names).1 (.Seq (.Move 1 [(2,f p1),(4,f n1),(6,f p2),(8,f n2)])
    (.Seq (.FFI i 2 4 6 8 (apply_nummaps_key f names)) (rmov ssa na names).1)),{st with locals := l}) = _ ∧ _
  rw [ht]
  split at h
  next o hf =>
    cases h
    refine ⟨HOL.LN,?_,by simp [post,flush_state]⟩
    have e4 : evaluate (.FFI i 2 4 6 8 (apply_nummaps_key f names),{st with locals := l2}) =
        (some (.FinalFFI o),flush_state True {st with locals := l2}) := by
      rw [evaluate,g1,g2,g3,g4]
      simp only [c1,hb1,hb2,hf]
    rw [seq_ev,e4,if_neg (by simp)]
    simp [flush_state]
  next nf nb hf =>
    cases h
    let s' : state α C F := {st with memory := write_bytearray w4 nb st.memory st.mdomain st.be, fp_regs := HOL.FEMPTY, ffi := nf}
    obtain ⟨l3,e3,r3,_⟩ := restore_run K s' hm ha names hin r1 c2 c3
    have e4 : evaluate (.FFI i 2 4 6 8 (apply_nummaps_key f names),{st with locals := l2}) = (none,{s' with locals := y}) := by
      rw [evaluate,g1,g2,g3,g4]
      simp only [c1,hb1,hb2,hf]
      rfl
    refine ⟨l3,?_,r3⟩
    rw [seq_ev,e4,if_pos rfl,e3]

theorem ssim_install {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (ha : na % 4 = 1) (r1 r2 r3 r4 r5 : Nat) (names : wordLang.cutsets) (hv : r1 < na) :
    SSim α C F lt (.Install r1 r2 r3 r4 r5 names) (ssa_cc_trans bits (.Install r1 r2 r3 r4 r5 names) ssa na lt).1 ssa na
      (ssa_cc_trans bits (.Install r1 r2 r3 r4 r5 names) ssa na lt).2.1 (ssa_cc_trans bits (.Install r1 r2 r3 r4 r5 names) ssa na lt).2.2 := by
  apply ssim_det
  intro st l hl r rst h he
  rw [evaluate] at h
  split at h
  case h_1 => cases h; exact absurd rfl he
  rename_i env henv
  split at h
  case h_1 => cases h; exact absurd rfl he
  rename_i bytes cb hcb
  split at h
  case h_2 => cases h; exact absurd rfl he
  rename_i a b h4 h5
  generalize hco : st.compile_oracle 0 = co at h
  obtain ⟨cfg,progs⟩ := co
  dsimp only at h
  cases hdb : buffer_flush (γ := α) st.data_buffer a b with
  | none => simp only [hdb] at h; cases h; exact absurd rfl he
  | some q =>
  obtain ⟨data,db⟩ := q
  simp only [hdb] at h
  cases hx : st.compile cfg progs with
  | none => simp only [hx] at h; cases h; exact absurd rfl he
  | some q =>
  obtain ⟨bytes',data',cfg'⟩ := q
  cases progs with
  | nil => simp only [hx] at h; cases h; exact absurd rfl he
  | cons q progs =>
  obtain ⟨k,p⟩ := q
  simp only [hx] at h
  split at h
  case isFalse => cases h; exact absurd rfl he
  rename_i hc
  cases h
  have hin := cut_env_dom henv
  obtain ⟨m1,m2,m3,m4⟩ := save_names K hm ha names
  obtain ⟨l1,e1,rel1,_⟩ := save_run K st hl hm ha names hin
  let f := option_lookup (smov ssa na names).2.1
  have hregs : ∃ w1 w2 w3, get_var r1 st = some w1 ∧ get_var r2 st = some w2 ∧ get_var r3 st = some w3 := by
    unfold code_buffer_install at hcb
    split at hcb
    case h_2 => cases hcb
    rename_i _ _ _ h1 h2 h3
    exact ⟨_,_,_,h1,h2,h3⟩
  obtain ⟨w1,w2,w3,h1,h2,h3⟩ := hregs
  let l2 := sptree.alist_insert [2,4,6] [w1,w2,w3] l1
  have e2 : evaluate (.Move 1 [(2,f r1),(4,f r2),(6,f r3)],{st with locals := l1}) = (none,{st with locals := l2}) :=
    move_eq 1 [2,4,6] [f r1,f r2,f r3] {st with locals := l1} [w1,w2,w3] (by simp) rfl
      (slr_vars st {st with locals := l1} (fun x v hx => slr_get rel1 hx) [r1,r2,r3] _
        (by simp only [get_vars,h1,h2,h3]))
  have rel2 : slr _ _ st.locals l2 := slr_phys rel1 m1 [2,4,6] [w1,w2,w3] (by simp)
  obtain ⟨y,c1,c2,c3⟩ := cut_env_sim K f names henv m4 (fun x v hx => slr_get rel2 hx)
  have g1 : get_var 2 {st with locals := l2} = some w1 := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have g2 : get_var 4 {st with locals := l2} = some w2 := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have g3 : get_var 6 {st with locals := l2} = some w3 := by simp [get_var,l2,sptree.alist_insert,Aux.lookup_insert]
  have g4 : get_var (f r4) {st with locals := l2} = some (.Word a) := slr_get rel2 h4
  have g5 : get_var (f r5) {st with locals := l2} = some (.Word b) := slr_get rel2 h5
  let nb := (smov ssa na names).2.2 + 2
  let sc := scut (smov ssa na names).2.1 names
  let rm := list_next_var_rename_move (sptree.insert r1 nb sc) (nb+4) (cutls names)
  let s' : state α C F := {st with code_buffer := cb, data_buffer := db, code := sptree.union st.code (sptree.fromAList ((k,p) :: progs))
                                   fp_regs := HOL.FEMPTY, compile_oracle := misc.shift_seq 1 st.compile_oracle
                                   ptr_eq_oracle := st.ptr_eq_oracle.map (misc.shift_seq 1)
                                   stack_max := none, stack_size := HOL.LN}
  have e3 : evaluate (.Install 2 4 6 (f r4) (f r5) (apply_nummaps_key f names),{st with locals := l2}) =
      (none,{s' with locals := sptree.insert 2 (.Loc k 0) y}) := by
    rw [evaluate,g1,g2,g3,g4,g5]
    rw [h1,h2,h3] at hcb
    simp only [c1,hcb,hco,hdb,hx]
    rw [if_pos hc]
  have hsc := slr_cut rel1 names hin c2 c3
  have msc : smo nb sc := smo_more (smo_cut m1 names) (Nat.le_add_right _ 2)
  have rel3 : slr nb sc env (sptree.insert 2 (.Loc k 0) y) :=
    slr_phys (slr_more hsc (Nat.le_add_right _ 2)) msc [2] [.Loc k 0] (by simp)
  have rel4 := slr_set (n := r1) (.Loc k 0) rel3 msc (by omega)
  have e4 : evaluate (.Move 1 [(nb,2)],{s' with locals := sptree.insert 2 (.Loc k 0) y}) =
      (none,{s' with locals := sptree.insert nb (.Loc k 0) (sptree.insert 2 (.Loc k 0) y)}) :=
    move1_eq 1 nb 2 {s' with locals := sptree.insert 2 (.Loc k 0) y} _ (Aux.lookup_insert_same _ _ _)
  obtain ⟨l3,e5,rel5,_⟩ := rename_run K s' rel4 (smo_set msc (by omega)) (Or.inl (by omega)) (cutls names)
    (by
      intro x hx
      rw [Aux.lookup_insert]
      split
      next => exact ⟨_,rfl⟩
      next => exact slr_dom hsc _ (fun x hx => (c2 x).mpr hx) x hx) (cutls_nodup names)
  refine ⟨l3,?_,rel5⟩
  change evaluate (.Seq (smov ssa na names).1 (.Seq (.Move 1 [(2,f r1),(4,f r2),(6,f r3)])
    (.Seq (.Install 2 4 6 (f r4) (f r5) (apply_nummaps_key f names)) (.Seq (.Move 1 [(nb,2)]) rm.1))),{st with locals := l}) = _
  rw [seq_none_loc _ e1,seq_none_loc _ e2,seq_ev,e3,if_pos rfl]
  dsimp only
  rw [seq_none_loc _ e4]
  exact e5

theorem ssim_alloc {α C F : Type} (K : Facts α C F) (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (ha : na % 4 = 1) (n : Nat) (names : wordLang.cutsets) :
    SSim α C F lt (.Alloc n names) (ssa_cc_trans bits (.Alloc n names) ssa na lt).1 ssa na
      (rmov ssa na names).2.1 (rmov ssa na names).2.2 := by
  intro st l p0 hl
  letI : Nonempty C := ⟨(st.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨st.ffi.ffi_state⟩
  cases hw : get_var n st with
  | none =>
    refine ⟨p0,Or.inl ?_⟩
    rw [evaluate,show get_var n {st with permute := p0} = none from hw]
  | some w =>
  cases w with
  | Loc a b =>
    refine ⟨p0,Or.inl ?_⟩
    rw [evaluate,show get_var n {st with permute := p0} = some (.Loc a b) from hw]
  | Word w =>
  have hsrc : ∀ q, evaluate (.Alloc n names,{st with permute := q}) = alloc w names {st with permute := q} := by
    intro q
    rw [evaluate,show get_var n {st with permute := q} = some (.Word w) from hw]
  cases hc : cut_envs names st.locals with
  | none =>
    refine ⟨p0,Or.inl ?_⟩
    rw [hsrc]
    unfold alloc
    dsimp only
    rw [hc]
  | some envs =>
  obtain ⟨x1,x2⟩ := envs
  have hin := cut_envs_dom hc
  obtain ⟨m1,m2,m3,m4⟩ := save_names K hm ha names
  obtain ⟨l1,e1,rel1,_⟩ := save_run K {st with permute := p0} hl hm ha names hin
  let f := option_lookup (smov ssa na names).2.1
  let l2 := sptree.insert 2 (word_loc.Word w) l1
  have e2 : evaluate (.Move 1 [(2,f n)],{st with permute := p0, locals := l1}) = (none,{st with permute := p0, locals := l2}) :=
    move1_eq 1 2 (f n) {st with permute := p0, locals := l1} (.Word w) (slr_get rel1 hw)
  have rel2 : slr _ _ st.locals l2 := slr_phys rel1 m1 [2] [word_loc.Word w] (by simp)
  obtain ⟨y1,y2,c1,_,hpush⟩ := push_sim K f names hc m4 (fun x v hx => slr_get rel2 hx)
  let u : state α C F := set_store .AllocSize (.Word w) st
  obtain ⟨perm,L,L',s1,s2,s3,s4⟩ := hpush none none rfl u p0
  refine ⟨perm,?_⟩
  rw [hsrc]
  generalize hS : push_env (x1,x2) none {u with permute := perm} = S at s1 s2
  have a1 : alloc w names {st with permute := perm} = (match gc S with
    | none => (some .Error,flush_state True {st with permute := perm})
    | some s1 => match pop_env s1 with
        | none => (some .Error, flush_state True s1)
        | some s2 => match get_store .AllocSize s2 with
          | some alloc_w => match has_space alloc_w s2 with
            | some h => if h then (none, s2) else (some .NotEnoughSpace, flush_state True s2)
            | none => (some .Error, s2)
          | none => (some .Error, s2)) := by
    rw [← hS]
    unfold alloc
    dsimp only
    rw [hc]
    rfl
  cases hg : gc S with
  | none => left; rw [a1,hg]
  | some v =>
  rw [hg] at a1
  dsimp only at a1
  have hk1 := gc_s_key_eq S v hg
  obtain ⟨zl,zs,hg2,hv2,hk2⟩ := gc_s_val_eq_word_state S v l2
    (.StackFrame u.locals_size (sptree.toAList y1) L' ((none : Option (Nat × wordLang.prog × Nat × Nat)).map (fun h => (u.handler,h.2.2.1,h.2.2.2))) :: u.stack)
    ⟨by
      rw [s1]
      exact ⟨⟨s3,rfl,rfl⟩,(s_val_eq_refl _).mpr trivial⟩,hg⟩
  rw [s1] at hk1
  obtain ⟨m,m',r',q1,q2,k1,k2,k3⟩ := stack_pair hk1 ((s_key_eq_sym _ _).mp hk2) hv2
  obtain ⟨f1,f2,_⟩ := s4 m m' k1 k2 k3
  let v2 : state α C F := {v with locals := frame_env (sptree.toAList x1) m, stack := r', locals_size := u.locals_size}
  have p1 : pop_env v = some v2 := by unfold pop_env; rw [q1]; rfl
  have p2 : pop_env {v with stack := zs, locals := zl} = some {v2 with locals := frame_env (sptree.toAList y1) m'} := by
    unfold pop_env; dsimp only; rw [q2]; rfl
  rw [p1] at a1
  dsimp only at a1
  have a2 : alloc w (apply_nummaps_key f names) {st with permute := p0, locals := l2} =
      (match get_store .AllocSize v2 with
          | some alloc_w => match has_space alloc_w v2 with
            | some h => if h then (none, {v2 with locals := frame_env (sptree.toAList y1) m'}) else (some .NotEnoughSpace, flush_state True v2)
            | none => (some .Error, {v2 with locals := frame_env (sptree.toAList y1) m'})
          | none => (some .Error, {v2 with locals := frame_env (sptree.toAList y1) m'})) := by
    unfold alloc
    dsimp only
    rw [c1]
    dsimp only
    rw [show push_env (y1,y2) none (set_store .AllocSize (.Word w) {st with permute := p0, locals := l2}) = _ from s2,hg2]
    dsimp only
    rw [p2]
    rfl
  have g1 : get_var 2 {st with permute := p0, locals := l2} = some (.Word w) := Aux.lookup_insert_same _ _ _
  have ht : evaluate ((ssa_cc_trans bits (.Alloc n names) ssa na lt).1,{st with locals := l, permute := p0}) =
      evaluate (.Seq (.Alloc 2 (apply_nummaps_key f names)) (rmov ssa na names).1,{st with permute := p0, locals := l2}) := by
    change evaluate (.Seq (smov ssa na names).1 (.Seq (.Move 1 [(2,f n)]) _),{st with permute := p0, locals := l}) = _
    rw [seq_none_loc _ e1,seq_none_loc _ e2]
    rfl
  have ht2 : evaluate (.Alloc 2 (apply_nummaps_key f names),{st with permute := p0, locals := l2}) =
      alloc w (apply_nummaps_key f names) {st with permute := p0, locals := l2} := by rw [evaluate,g1]
  rw [ht,seq_ev,ht2,a2,a1]
  cases hs : get_store .AllocSize v2 with
  | none => left; rfl
  | some aw =>
  dsimp only
  cases hsp : has_space aw v2 with
  | none => left; rfl
  | some h =>
  dsimp only
  right
  by_cases hh : h
  · rw [if_pos hh,if_pos hh,if_pos rfl]
    obtain ⟨l3,e3,r3,_⟩ := restore_run K v2 hm ha names hin rel1 f2 f1
    exact ⟨l3,v2.permute,e3,r3⟩
  · rw [if_neg hh,if_neg hh,if_neg (by simp)]
    exact ⟨HOL.LN,v2.permute,by simp [flush_state],by simp [post,flush_state]⟩

end Aux.M12PartJ
