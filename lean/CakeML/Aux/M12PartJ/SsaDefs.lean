import CakeML.Aux.M12PartJ.DeadMain

/-! The relations of the SSA pass, the facts about renaming that the simulation needs, and
the simulation relation itself.  The relations repeat the ones of `word_allocProof`, which
cannot be imported here; they unfold to the same terms. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false

def wrel {α C F : Type} (s t : state α C F) : Prop :=
  t.fp_regs = s.fp_regs ∧ t.store = s.store ∧ t.locals_size = s.locals_size ∧ t.stack = s.stack ∧
  t.stack_limit = s.stack_limit ∧ t.stack_max = s.stack_max ∧ t.stack_size = s.stack_size ∧
  t.memory = s.memory ∧ t.mdomain = s.mdomain ∧ t.sh_mdomain = s.sh_mdomain ∧ t.gc_fun = s.gc_fun ∧
  t.handler = s.handler ∧ t.clock = s.clock ∧ t.code = s.code ∧ t.ffi = s.ffi ∧ t.be = s.be ∧ t.termdep = s.termdep
  ∧ t.compile = s.compile ∧ t.compile_oracle = s.compile_oracle ∧ t.code_buffer = s.code_buffer ∧ t.data_buffer = s.data_buffer ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧ t.ptr_eq_rel = s.ptr_eq_rel

def strel {β : Type} (f : Nat → Nat) (ls : HOL.set Nat) (s t : HOL.num_map β) : Prop :=
  ∀ n v, ls n → sptree.lookup n s = some v → sptree.lookup (f n) t = some v

def slr {β : Type} (na : Nat) (ssa : HOL.num_map Nat) (s t : HOL.num_map β) : Prop :=
  (∀ x y, sptree.lookup x ssa = some y → sptree.domain t y) ∧
  (∀ x y, sptree.lookup x s = some y → sptree.domain ssa x ∧
    (sptree.lookup x ssa).bind (fun z => sptree.lookup z t) = some y ∧
    (is_alloc_var x → x < na))

def smo (na : Nat) (ssa : HOL.num_map Nat) : Prop :=
  ∀ x y, sptree.lookup x ssa = some y → ¬ is_phy_var y ∧ y < na

abbrev loops := List (HOL.num_map Nat × HOL.num_map Unit × HOL.num_map Unit)

def lto (lt : loops) : Prop :=
  ∀ (tgt_ssa : HOL.num_map Nat) (names exit_names : HOL.num_map Unit),
    (tgt_ssa, names, exit_names) ∈ lt →
      (∀ x y, sptree.domain names x → sptree.domain names y →
        option_lookup tgt_ssa x = option_lookup tgt_ssa y → x = y) ∧
      (∀ x y, sptree.domain exit_names x → sptree.domain exit_names y →
        option_lookup tgt_ssa x = option_lookup tgt_ssa y → x = y)

theorem slr_iff {β : Type} (na : Nat) (ssa : HOL.num_map Nat) (s t : HOL.num_map β) :
    slr na ssa s t ↔ (∀ x y, sptree.lookup x ssa = some y → ∃ v, sptree.lookup y t = some v) ∧
      (∀ x v, sptree.lookup x s = some v → ∃ y, sptree.lookup x ssa = some y ∧
        sptree.lookup y t = some v ∧ (x % 4 = 1 → x < na)) := by
  unfold slr is_alloc_var
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨fun x y h => (Aux.domain_iff _ _).mp (h1 x y h),?_⟩
    intro x v hv
    obtain ⟨hd,hb,hl⟩ := h2 x v hv
    obtain ⟨y,hy⟩ := (Aux.domain_iff _ _).mp hd
    exact ⟨y,hy,by simpa only [hy,Option.bind_some] using hb,hl⟩
  · rintro ⟨h1,h2⟩
    refine ⟨fun x y h => (Aux.domain_iff _ _).mpr (h1 x y h),?_⟩
    intro x v hv
    obtain ⟨y,hy,hb,hl⟩ := h2 x v hv
    exact ⟨(Aux.domain_iff _ _).mpr ⟨y,hy⟩,by simpa only [hy,Option.bind_some] using hb,hl⟩

theorem slr_get {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t)
    {x : Nat} {v : β} (hv : sptree.lookup x s = some v) :
    sptree.lookup (option_lookup ssa x) t = some v := by
  obtain ⟨y,hy,hb,_⟩ := ((slr_iff _ _ _ _).mp h).2 x v hv
  simpa only [option_lookup,hy,Option.getD_some] using hb

theorem slr_opt {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t)
    (hm : smo na ssa) {x : Nat} {v : β} (hv : sptree.lookup x s = some v) :
    option_lookup ssa x % 2 ≠ 0 ∧ option_lookup ssa x < na := by
  obtain ⟨y,hy,hb,_⟩ := ((slr_iff _ _ _ _).mp h).2 x v hv
  simpa only [option_lookup,hy,Option.getD_some] using hm x y hy

/-- Only the values under renamed names matter on the target side. -/
theorem slr_tgt {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s t t' : HOL.num_map β} (h : slr na ssa s t)
    (hm : smo na ssa) (he : ∀ y, y % 2 ≠ 0 → y < na → sptree.lookup y t' = sptree.lookup y t) :
    slr na ssa s t' := by
  rw [slr_iff] at h ⊢
  constructor
  · intro x y hy
    obtain ⟨h1,h2⟩ := hm x y hy
    rw [he y h1 h2]
    exact h.1 x y hy
  · intro x v hv
    obtain ⟨y,hy,hb,hl⟩ := h.2 x v hv
    obtain ⟨h1,h2⟩ := hm x y hy
    exact ⟨y,hy,by rw [he y h1 h2]; exact hb,hl⟩

theorem slr_src {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s s' t : HOL.num_map β} (h : slr na ssa s t)
    (he : ∀ x v, sptree.lookup x s' = some v → sptree.lookup x s = some v) : slr na ssa s' t := by
  rw [slr_iff] at h ⊢
  exact ⟨h.1,fun x v hv => h.2 x v (he x v hv)⟩

theorem slr_more {β : Type} {na na' : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (h : slr na ssa s t)
    (hl : na ≤ na') : slr na' ssa s t :=
  ⟨h.1,fun x v hv => ⟨(h.2 x v hv).1,(h.2 x v hv).2.1,fun ha => Nat.lt_of_lt_of_le ((h.2 x v hv).2.2 ha) hl⟩⟩

theorem smo_more {na na' : Nat} {ssa : HOL.num_map Nat} (h : smo na ssa) (hl : na ≤ na') : smo na' ssa :=
  fun x y hy => ⟨(h x y hy).1,Nat.lt_of_lt_of_le (h x y hy).2 hl⟩

theorem slr_set {β : Type} {na n : Nat} {ssa : HOL.num_map Nat} {s t : HOL.num_map β} (w : β)
    (h : slr na ssa s t) (hm : smo na ssa) (hn : n < na) :
    slr (na+4) (sptree.insert n na ssa) (sptree.insert n w s) (sptree.insert na w t) := by
  rw [slr_iff] at h ⊢
  constructor
  · intro x y hy
    rw [Aux.lookup_insert] at hy
    by_cases hx : x = n
    · rw [if_pos hx] at hy
      cases hy
      exact ⟨w,Aux.lookup_insert_same _ _ _⟩
    · rw [if_neg hx] at hy
      have hne : y ≠ na := Nat.ne_of_lt (hm x y hy).2
      rw [Aux.lookup_insert,if_neg hne]
      exact h.1 x y hy
  · intro x v hv
    rw [Aux.lookup_insert] at hv ⊢
    by_cases hx : x = n
    · rw [if_pos hx] at hv ⊢
      exact ⟨na,rfl,by rw [Aux.lookup_insert_same]; exact hv,fun _ => by omega⟩
    · rw [if_neg hx] at hv ⊢
      obtain ⟨y,hy,hb,hl⟩ := h.2 x v hv
      have hne : y ≠ na := Nat.ne_of_lt (hm x y hy).2
      exact ⟨y,hy,by rw [Aux.lookup_insert,if_neg hne]; exact hb,fun ha => by have := hl ha; omega⟩

theorem smo_set {na n : Nat} {ssa : HOL.num_map Nat} (hm : smo na ssa) (hn : na % 4 = 1) :
    smo (na+4) (sptree.insert n na ssa) := by
  intro x y hy
  rw [Aux.lookup_insert] at hy
  by_cases hx : x = n
  · rw [if_pos hx] at hy
    cases hy
    exact ⟨by unfold is_phy_var; omega,by omega⟩
  · rw [if_neg hx] at hy
    exact ⟨(hm x y hy).1,by have := (hm x y hy).2; omega⟩

theorem wrel_eq {α C F : Type} {s t : state α C F} (h : wrel s t) :
    t = {s with locals := t.locals, permute := t.permute} := by
  cases s; cases t
  unfold wrel at h
  dsimp only at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem wrel_with {α C F : Type} (s : state α C F) (l : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat) :
    wrel s {s with locals := l, permute := p} := by
  unfold wrel; simp

/-- What holds of the locals after a program and its translation. -/
def post {β : Type} (lt : loops) (r : Option (result β)) (ssa : HOL.num_map Nat) (na : Nat)
    (s t : HOL.num_map (word_loc β)) : Prop :=
  match r with
  | none => slr na ssa s t
  | some (.Break n) => match oEL n lt with
      | none => True
      | some (m,_,es) => strel (option_lookup m) (sptree.domain es) s t
  | some (.Continue n) => match oEL n lt with
      | none => True
      | some (m,ns,_) => strel (option_lookup m) (sptree.domain ns) s t
  | some _ => s = t

/-- The translation `p'` run on renamed locals does what `p` does for a suitable `permute`. -/
def SSim (α C F : Type) (lt : loops) (p p' : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat)
    (ssa' : HOL.num_map Nat) (na' : Nat) : Prop :=
  ∀ (st : state α C F) (l : HOL.num_map (word_loc α)) (p0 : Nat → Nat → Nat),
    slr na ssa st.locals l →
    ∃ q, (evaluate (p,{st with permute := q})).1 = some .Error ∨
      ∃ l' q', evaluate (p',{st with locals := l, permute := p0}) =
          ((evaluate (p,{st with permute := q})).1,
            {(evaluate (p,{st with permute := q})).2 with locals := l', permute := q'}) ∧
        post lt (evaluate (p,{st with permute := q})).1 ssa' na' (evaluate (p,{st with permute := q})).2.locals l'

theorem ssim_det {α C F : Type} {lt : loops} {p p' : wordLang.prog} {ssa ssa' : HOL.num_map Nat} {na na' : Nat}
    (h : ∀ (st : state α C F) (l : HOL.num_map (word_loc α)), slr na ssa st.locals l →
      ∀ r rst, evaluate (p,st) = (r,rst) → r ≠ some .Error →
        ∃ l', evaluate (p',{st with locals := l}) = (r,{rst with locals := l'}) ∧
          post lt r ssa' na' rst.locals l') : SSim α C F lt p p' ssa na ssa' na' := by
  intro st l p0 hr
  refine ⟨p0,?_⟩
  generalize he : evaluate (p,{st with permute := p0}) = e
  obtain ⟨r,rst⟩ := e
  by_cases hne : r = some .Error
  · exact Or.inl hne
  · obtain ⟨l',h1,h2⟩ := h {st with permute := p0} l hr r rst he hne
    exact Or.inr ⟨l',rst.permute,h1,h2⟩

/-- The same when the program returns without a result. -/
theorem ssim_none {α C F : Type} {lt : loops} {p p' : wordLang.prog} {ssa ssa' : HOL.num_map Nat} {na na' : Nat}
    (h : ∀ (st : state α C F) (l : HOL.num_map (word_loc α)), slr na ssa st.locals l →
      (evaluate (p,st)).1 = some .Error ∨
      ∃ rst l', evaluate (p,st) = (none,rst) ∧ evaluate (p',{st with locals := l}) = (none,{rst with locals := l'}) ∧
          slr na' ssa' rst.locals l') : SSim α C F lt p p' ssa na ssa' na' := by
  apply ssim_det
  intro st l hr r rst he hne
  rcases h st l hr with h | ⟨u,l',h1,h2,h3⟩
  · rw [he] at h
    exact absurd h hne
  · rw [he] at h1
    cases h1
    exact ⟨l',h2,h3⟩

/-- Running a first part that returns normally and keeps the clocks. -/
theorem seq_none {α C F : Type} {p : wordLang.prog} (q : wordLang.prog) {s t : state α C F}
    (h : evaluate (p,s) = (none,t)) (hc : t.clock = s.clock) (hd : t.termdep = s.termdep) :
    evaluate (.Seq p q,s) = evaluate (q,t) := by
  rw [evaluate,h]
  simp only [fix_clock,← hc,← hd,Nat.min_self,if_true]

theorem seq_none_loc {α C F : Type} {p : wordLang.prog} (q : wordLang.prog) {s : state α C F}
    {l : HOL.num_map (word_loc α)} (h : evaluate (p,s) = (none,{s with locals := l})) :
    evaluate (.Seq p q,s) = evaluate (q,{s with locals := l}) := seq_none q h rfl rfl

theorem move_eq {α C F : Type} (k : Nat) (ds ss : List Nat) (s : state α C F) (xs : List (word_loc α))
    (hd : ds.Nodup) (hl : ds.length = ss.length) (hg : get_vars ss s = some xs) :
    evaluate (.Move k (ds.zip ss),s) = (none,{s with locals := sptree.alist_insert ds xs s.locals}) := by
  rw [evaluate,List.map_fst_zip (Nat.le_of_eq hl),List.map_snd_zip (Nat.le_of_eq hl.symm),
    if_pos ((Aux.ALL_DISTINCT_iff _).mpr hd),hg]
  rfl

theorem move1_eq {α C F : Type} (k a b : Nat) (s : state α C F) (v : word_loc α)
    (h : sptree.lookup b s.locals = some v) :
    evaluate (.Move k [(a,b)],s) = (none,{s with locals := sptree.insert a v s.locals}) :=
  move_eq k [a] [b] s [v] (by simp) rfl (by simp only [get_vars,get_var,h])

theorem move2_eq {α C F : Type} (k a b a' b' : Nat) (s : state α C F) (v v' : word_loc α) (hne : a ≠ a')
    (h : sptree.lookup b s.locals = some v) (h' : sptree.lookup b' s.locals = some v') :
    evaluate (.Move k [(a,b),(a',b')],s) =
      (none,{s with locals := sptree.insert a v (sptree.insert a' v' s.locals)}) :=
  move_eq k [a,a'] [b,b'] s [v,v'] (by simpa using hne) rfl (by simp only [get_vars,get_var,h,h'])

theorem get_vars_len {α C F : Type} (ls : List Nat) (s : state α C F) (xs : List (word_loc α))
    (h : get_vars ls s = some xs) : xs.length = ls.length := by
  induction ls generalizing xs with
  | nil => cases h; rfl
  | cons a ls ih =>
    simp only [get_vars] at h
    split at h
    next x ys _ hy => cases h; simp only [List.length_cons,ih ys hy]
    next => cases h

theorem slr_vars {α C F : Type} {ssa : HOL.num_map Nat} (st cst : state α C F)
    (h : ∀ x v, sptree.lookup x st.locals = some v → sptree.lookup (option_lookup ssa x) cst.locals = some v)
    (ls : List Nat) (xs : List (word_loc α)) (hg : get_vars ls st = some xs) :
    get_vars (ls.map (option_lookup ssa)) cst = some xs := by
  induction ls generalizing xs with
  | nil => exact hg
  | cons a ls ih =>
    simp only [get_vars] at hg
    split at hg
    next x ys hx hy =>
      cases hg
      simp only [List.map_cons,get_vars,ih ys hy,show get_var (option_lookup ssa a) cst = some x from h a x hx]
    next => cases hg

/-- The facts from `word_allocProof` that the simulation uses. -/
structure Facts (α C F : Type) : Prop where
  exp : ∀ (st cst : state α C F) (w : wordLang.exp) (ssa : HOL.num_map Nat) (na : Nat) (res : word_loc α),
    word_exp st w = some res ∧ wrel st cst ∧ slr na ssa st.locals cst.locals →
    word_exp cst (ssa_cc_trans_exp ssa w) = some res
  list : ∀ (xs : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (s t : HOL.num_map (word_loc α)) (ys : List Nat)
    (ssa' : HOL.num_map Nat) (na' : Nat) (vals : List (word_loc α)),
    list_next_var_rename xs ssa na = (ys,ssa',na') ∧ slr na ssa s t ∧ smo na ssa ∧ xs.length = vals.length ∧
      HOL.EVERY (fun x => x < na) xs ∧ HOL.ALL_DISTINCT xs ∧ ¬ is_phy_var na →
    slr na' ssa' (sptree.alist_insert xs vals s) (sptree.alist_insert ys vals t)
  list1 : ∀ (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat),
    list_next_var_rename ls ssa na = (ls',ssa',na') →
    HOL.ALL_DISTINCT ls' ∧ ls' = List.map (fun x => 4*x+na) (List.range ls.length) ∧ na' = na + 4*ls.length
  list2 : ∀ (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat),
    list_next_var_rename ls ssa na = (ls',ssa',na') → HOL.ALL_DISTINCT ls →
    ls' = List.map (fun x => (sptree.lookup x ssa').getD 0) ls ∧
    sptree.domain ssa' = HOL.UNION (sptree.domain ssa) (HOL.LIST_TO_SET ls) ∧
    (∀ x, ¬ List.Mem x ls → sptree.lookup x ssa' = sptree.lookup x ssa) ∧
    (∀ x, List.Mem x ls → ∃ y, sptree.lookup x ssa' = some y)
  inj : ∀ (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat), HOL.ALL_DISTINCT ls →
    let q := list_next_var_rename ls ssa na
    ∀ x ∈ ls, ∀ y ∈ ls, option_lookup q.2.1 x = option_lookup q.2.1 y → x = y
  list_props : ∀ (ls : List Nat) (ssa : HOL.num_map Nat) (na : Nat) (ls' : List Nat) (ssa' : HOL.num_map Nat) (na' : Nat),
    list_next_var_rename ls ssa na = (ls',ssa',na') → (is_alloc_var na ∨ is_stack_var na) ∧ smo na ssa →
    na ≤ na' ∧ (is_alloc_var na → is_alloc_var na') ∧ (is_stack_var na → is_stack_var na') ∧ smo na' ssa'
  move : ∀ (src : HOL.num_map (word_loc α)) (ssa : HOL.num_map Nat) (na : Nat) (ls : List Nat) (cst : state α C F),
    slr na ssa src cst.locals → HOL.SUBSET (HOL.LIST_TO_SET ls) (sptree.domain ssa) → HOL.ALL_DISTINCT ls → smo na ssa →
    let q := list_next_var_rename_move ssa na ls
    let e := evaluate (q.1,cst)
    e.1 = none ∧ slr q.2.2 q.2.1 src e.2.locals ∧ wrel cst e.2 ∧
      (¬ is_phy_var na → ∀ w, is_phy_var w → sptree.lookup w e.2.locals = sptree.lookup w cst.locals) ∧
      (∀ x y, sptree.lookup x src = some y →
        (sptree.lookup x ssa).bind (fun z => sptree.lookup z e.2.locals) = some y)
  force : ∀ (na : Nat) (ssa : HOL.num_map Nat) (s t : HOL.num_map (word_loc α)) (ls : List (Nat × Nat)),
    slr na ssa s t ∧ HOL.EVERY (fun x => sptree.lookup x.1 s = sptree.lookup x.2 t) ls ∧
      HOL.SUBSET (HOL.LIST_TO_SET (List.map Prod.snd ls)) (sptree.domain t) → slr na (force_rename ls ssa) s t
  recon : ∀ (na : Nat) (cur tgt : HOL.num_map Nat) (s : HOL.num_map (word_loc α)) (ns : HOL.num_map Unit) (cst : state α C F),
    slr na cur s cst.locals ∧ HOL.INJ (option_lookup tgt) (sptree.domain ns) HOL.UNIV →
    ∃ cst', evaluate (ssa_reconcile cur tgt ns,cst) = (none,cst') ∧ wrel cst cst' ∧
      strel (option_lookup tgt) (sptree.domain ns) s cst'.locals
  props : ∀ (bits : Nat) (prog : wordLang.prog) (ssa : HOL.num_map Nat) (na : Nat) (lt : loops) (prog' : wordLang.prog)
    (ssa' : HOL.num_map Nat) (na' : Nat), ssa_cc_trans bits prog ssa na lt = (prog',ssa',na') →
    smo na ssa ∧ is_alloc_var na → na ≤ na' ∧ is_alloc_var na' ∧ smo na' ssa'
  fixp : ∀ (ssaL ssaR : HOL.num_map Nat) (na : Nat) (a b : wordLang.prog) (na' : Nat) (ssaU : HOL.num_map Nat)
    (prio : Option (Sum Unit Unit)), fix_inconsistencies prio ssaL ssaR na = (a,b,na',ssaU) →
    is_alloc_var na ∧ smo na ssaL ∧ smo na ssaR → na ≤ na' ∧ is_alloc_var na' ∧ smo na' ssaU
  fixL : ∀ (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)), is_alloc_var na ∧ smo na ssaL →
    let q := fix_inconsistencies prio ssaL ssaR na
    ∀ st cst : state α C F, slr na ssaL st.locals cst.locals →
      let e := evaluate (q.1,cst)
      e.1 = none ∧ slr q.2.2.1 q.2.2.2 st.locals e.2.locals ∧ wrel cst e.2
  fixR : ∀ (na : Nat) (ssaL ssaR : HOL.num_map Nat) (prio : Option (Sum Unit Unit)), is_alloc_var na ∧ smo na ssaR →
    let q := fix_inconsistencies prio ssaL ssaR na
    ∀ st cst : state α C F, slr na ssaR st.locals cst.locals →
      let e := evaluate (q.2.1,cst)
      e.1 = none ∧ slr q.2.2.1 q.2.2.2 st.locals e.2.locals ∧ wrel cst e.2
  cutenv : ∀ (names : HOL.num_map Unit × HOL.num_map Unit) (s t x : HOL.num_map (word_loc α)) (f : Nat → Nat),
    HOL.INJ f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) HOL.UNIV ∧ cut_env names s = some x ∧
      strel f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) s t →
    ∃ y, cut_env (apply_nummaps_key f names) t = some y ∧ sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧
      strel f (HOL.UNION (sptree.domain names.1) (sptree.domain names.2)) x y ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧
      sptree.domain x = HOL.UNION (sptree.domain names.1) (sptree.domain names.2)
  cutenvs : ∀ (n1 n2 : HOL.num_map Unit) (s t x1 x2 : HOL.num_map (word_loc α)) (f : Nat → Nat),
    HOL.INJ f (sptree.domain n1) HOL.UNIV ∧ HOL.INJ f (sptree.domain n2) HOL.UNIV ∧
      cut_envs (n1,n2) s = some (x1,x2) ∧ strel f (sptree.domain n1) s t ∧ strel f (sptree.domain n2) s t →
    ∃ y1 y2, cut_envs (apply_nummaps_key f (n1,n2)) t = some (y1,y2) ∧
      sptree.domain y1 = HOL.IMAGE f (sptree.domain n1) ∧ sptree.domain y2 = HOL.IMAGE f (sptree.domain n2) ∧
      strel f (sptree.domain n1) x1 y1 ∧ strel f (sptree.domain n2) x2 y2 ∧ HOL.INJ f (sptree.domain x1) HOL.UNIV ∧
      HOL.INJ f (sptree.domain x2) HOL.UNIV ∧ sptree.domain x1 = sptree.domain n1 ∧ sptree.domain x2 = sptree.domain n2
  push : ∀ (st cst : state α C F) (x y x' y' : HOL.num_map (word_loc α)) (f : Nat → Nat)
    (b b' : Option (Nat × wordLang.prog × Nat × Nat)) (tperm : Nat → Nat → Nat),
    st.handler = cst.handler ∧ st.stack = cst.stack ∧ st.locals_size = cst.locals_size ∧
      sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧
      sptree.domain y' = HOL.IMAGE f (sptree.domain x') ∧ HOL.INJ f (sptree.domain x') HOL.UNIV ∧
      strel f (sptree.domain x) x y ∧
      (match b with
        | none => b' = none
        | some (_,_,l1,l2) => match b' with | none => False | some (_,_,c,d) => c = l1 ∧ d = l2) →
    ∃ perm, (let q := env_to_list y cst.permute; let q' := env_to_list x perm; q'.2 = tperm ∧
        List.map (fun p => (f p.1,p.2)) q'.1 = q.1 ∧
        ∀ a b, List.Mem a (List.map Prod.fst q'.1) ∧ List.Mem b (List.map Prod.fst q'.1) ∧ f a = f b → a = b) ∧
      s_val_eq (push_env (x',x) b {st with permute := perm}).stack (push_env (y',y) b' cst).stack

theorem facts_exp {α C F : Type} (K : Facts α C F) {st : state α C F} {l : HOL.num_map (word_loc α)}
    {ssa : HOL.num_map Nat} {na : Nat} (h : slr na ssa st.locals l) {e : wordLang.exp} {w : word_loc α}
    (hw : word_exp st e = some w) : word_exp {st with locals := l} (ssa_cc_trans_exp ssa e) = some w :=
  K.exp st {st with locals := l} e ssa na w ⟨hw,wrel_with st l st.permute,h⟩

end Aux.M12PartJ
