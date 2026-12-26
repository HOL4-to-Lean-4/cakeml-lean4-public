import CakeML.Aux.M13PartE.Tree
import CakeML.Aux.M12PartF.Relations

open Classical
noncomputable section
namespace Aux.M13PartE
open HOL wordLang word_cse misc
open asm (inst arith memop)
open stackLang (store_name)
open balanced_map (Tree invariant)

/-- Same body as `word_cseProof.in_names_set`. -/
def Named (a : arith) (tc : HOL.num_map Nat) : Prop :=
  HOL.EVERY (fun r => sptree.lookup r tc = some r) (arithReads a)

/-- Same body as `word_cseProof.wf_data`. -/
def Wf (data : knowledge) : Prop :=
  (∀ r v, sptree.lookup r data.to_canonical = some v →
    sptree.lookup v data.to_canonical = some v ∧ ODD r ∧ ODD v) ∧
  (∀ r v, sptree.lookup r data.to_latest = some v →
    sptree.domain data.to_canonical r ∧ sptree.domain data.to_canonical v) ∧
  (∀ k v, balanced_map.lookup listCmp k data.instrs_mem = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  (∀ a v, balanced_map.lookup listCmp (instToNumList (.Arith a)) data.instrs_mem = some v →
    Named a data.to_canonical ∧ can_mem_arith a) ∧
  (∀ op src v, balanced_map.lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = some v →
    sptree.lookup src data.to_canonical = some src) ∧
  (∀ x v, HOL.ALOOKUP data.gets_mem x = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  HOL.ALL_DISTINCT (data.gets_mem.map Prod.fst) ∧
  balanced_map.invariant listCmp data.instrs_mem ∧
  (∀ k v, balanced_map.lookup listCmp k data.loads_mem = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  (∀ op a ofs v, balanced_map.lookup listCmp (loadToNumList op a ofs) data.loads_mem = some v →
    sptree.lookup a data.to_canonical = some a) ∧
  balanced_map.invariant listCmp data.loads_mem

theorem parity (n : Nat) : (HOL.EVEN n ↔ ¬ HOL.ODD n) ∧ (HOL.ODD n ↔ ¬ HOL.EVEN n) := by
  induction n with
  | zero => simp [HOL.EVEN, HOL.ODD]
  | succ n ih =>
    simp only [HOL.EVEN, HOL.ODD]
    exact ⟨not_congr ih.1, not_congr ih.2⟩

theorem oddOf {n : Nat} (h : ¬ HOL.EVEN n) : HOL.ODD n := (parity n).2.mpr h

theorem everyMem {α : Type} (P : α → Prop) (l : List α) :
    HOL.EVERY P l ↔ ∀ x ∈ l, P x := by
  induction l with
  | nil => simp [HOL.EVERY]
  | cons a l ih => simp [HOL.EVERY, ih]

theorem filterMem {α : Type} (P : α → Prop) (l : List α) (x : α) :
    x ∈ HOL.FILTER P l ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => simp [HOL.FILTER]
  | cons a l ih =>
    simp only [HOL.FILTER]
    split <;> rename_i h
    · rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact (h h2).elim
        · exact ⟨h1, h2⟩

theorem filterDistinct {α β : Type} (P : α × β → Prop) (l : List (α × β))
    (h : HOL.ALL_DISTINCT (l.map Prod.fst)) :
    HOL.ALL_DISTINCT ((HOL.FILTER P l).map Prod.fst) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    simp only [List.map_cons, HOL.ALL_DISTINCT] at h
    simp only [HOL.FILTER]
    split
    · simp only [List.map_cons, HOL.ALL_DISTINCT]
      refine ⟨fun hm => h.1 ?_, ih h.2⟩
      obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨q, ((filterMem _ _ _).mp hq).1, e⟩
    · exact ih h.2

theorem memAlookup {α β : Type} (l : List (α × β)) (x : α) (v : β)
    (h : HOL.ALL_DISTINCT (l.map Prod.fst)) (hm : (x, v) ∈ l) : HOL.ALOOKUP l x = some v := by
  induction l with
  | nil => cases hm
  | cons a l ih =>
    simp only [List.map_cons, HOL.ALL_DISTINCT] at h
    obtain ⟨a, b⟩ := a
    rw [Aux.ALOOKUP_cons]
    rcases List.mem_cons.mp hm with e | hm
    · cases e; simp
    · have ne : a ≠ x := fun e => h.1 (List.mem_map.mpr ⟨(x, v), hm, e.symm⟩)
      rw [if_neg ne]
      exact ih h.2 hm

theorem alookupFilter {α β : Type} (P : α × β → Prop) (l : List (α × β)) (x : α) (v : β)
    (h : HOL.ALL_DISTINCT (l.map Prod.fst)) (hm : HOL.ALOOKUP (HOL.FILTER P l) x = some v) :
    HOL.ALOOKUP l x = some v ∧ P (x, v) := by
  have := (filterMem _ _ _).mp (Aux.ALOOKUP_some_mem _ _ _ hm)
  exact ⟨memAlookup l x v h this.1, this.2⟩

theorem wfEmpty : Wf empty_data := by
  simp [Wf, empty_data, Aux.lookup_LN, balanced_map.empty, balanced_map.lookup,
    balanced_map.invariant, HOL.ALOOKUP, HOL.ALL_DISTINCT]

theorem wfWipe {d : knowledge} (h : Wf d) : Wf {d with loads_mem := balanced_map.empty} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, trivial⟩
  · intro k v hv; cases hv
  · intro op a o v hv; cases hv

/-- Extending the canonical map with a register that is not itself canonical. -/
theorem wfCanon {d : knowledge} (h : Wf d) (x y : Nat)
    (hx : sptree.lookup x d.to_canonical ≠ some x)
    (hy : sptree.lookup y (sptree.insert x y d.to_canonical) = some y)
    (ox : ODD x) (oy : ODD y) : Wf {d with to_canonical := sptree.insert x y d.to_canonical} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have keep : ∀ v, sptree.lookup v d.to_canonical = some v →
      sptree.lookup v (sptree.insert x y d.to_canonical) = some v := by
    intro v hv
    have ne : v ≠ x := fun e => hx (e ▸ hv)
    rwa [Aux.lookup_insert_ne _ _ _ _ ne]
  have dom : ∀ v, sptree.domain d.to_canonical v →
      sptree.domain (sptree.insert x y d.to_canonical) v := by
    intro v hv
    rw [Aux.domain_iff] at hv ⊢
    rw [Aux.lookup_insert]
    split
    · exact ⟨_, rfl⟩
    · exact hv
  refine ⟨?_, fun r v hr => ⟨dom _ (h2 r v hr).1, dom _ (h2 r v hr).2⟩,
    fun k v hk => keep _ (h3 k v hk), ?_, fun op s v hk => keep _ (h5 op s v hk),
    fun k v hk => keep _ (h6 k v hk), h7, h8, fun k v hk => keep _ (h9 k v hk),
    fun op a o v hk => keep _ (h10 op a o v hk), h11⟩
  · intro r v hr
    change sptree.lookup r (sptree.insert x y d.to_canonical) = some v at hr
    rw [Aux.lookup_insert] at hr
    split at hr
    · cases hr; subst r; exact ⟨hy, ox, oy⟩
    · exact ⟨keep _ (h1 r v hr).1, (h1 r v hr).2⟩
  · intro a v hk
    refine ⟨?_, (h4 a v hk).2⟩
    exact (everyMem _ _).mpr fun z hz => keep _ ((everyMem _ _).mp (h4 a v hk).1 z hz)

theorem wfLatest {d : knowledge} (h : Wf d) (x y : Nat)
    (hx : ∃ v, sptree.lookup x d.to_canonical = some v)
    (hy : ∃ v, sptree.lookup y d.to_canonical = some v) :
    Wf {d with to_latest := sptree.insert x y d.to_latest} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  intro r v hr
  change sptree.lookup r (sptree.insert x y d.to_latest) = some v at hr
  rw [Aux.lookup_insert] at hr
  split at hr
  · cases hr; subst r
    exact ⟨(Aux.domain_iff _ _).mpr hx, (Aux.domain_iff _ _).mpr hy⟩
  · exact h2 r v hr

theorem wfInstr {d : knowledge} (h : Wf d) (i : List Nat) (r : Nat)
    (hr : sptree.lookup r d.to_canonical = some r)
    (ha : ∀ a, instToNumList (.Arith a) = i → Named a d.to_canonical ∧ can_mem_arith a)
    (ho : ∀ op s, OpCurrHeapToNumList op s = i → sptree.lookup s d.to_canonical = some s) :
    Wf {d with instrs_mem := balanced_map.insert listCmp i r d.instrs_mem} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hi := fun k => (treeInsert k i r d.instrs_mem h8).2
  refine ⟨h1, h2, ?_, ?_, ?_, h6, h7, (treeInsert i i r d.instrs_mem h8).1, h9, h10, h11⟩
  · intro k v hk
    replace hk := (hi k).symm.trans hk
    split at hk
    · cases hk; exact hr
    · exact h3 k v hk
  · intro a v hk
    replace hk := (hi _).symm.trans hk
    split at hk
    · rename_i e; exact ha a e
    · exact h4 a v hk
  · intro op s v hk
    replace hk := (hi _).symm.trans hk
    split at hk
    · rename_i e; exact ho op s e
    · exact h5 op s v hk

theorem wfLoad {d : knowledge} (h : Wf d) (i : List Nat) (r : Nat)
    (hr : sptree.lookup r d.to_canonical = some r)
    (ho : ∀ op a o, loadToNumList op a o = i → sptree.lookup a d.to_canonical = some a) :
    Wf {d with loads_mem := balanced_map.insert listCmp i r d.loads_mem} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hi := fun k => (treeInsert k i r d.loads_mem h11).2
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, (treeInsert i i r d.loads_mem h11).1⟩
  · intro k v hk
    replace hk := (hi k).symm.trans hk
    split at hk
    · cases hk; exact hr
    · exact h9 k v hk
  · intro op a o v hk
    replace hk := (hi _).symm.trans hk
    split at hk
    · rename_i e; exact ho op a o e
    · exact h10 op a o v hk

theorem wfGets {d : knowledge} (h : Wf d) (x : store_name) (r : Nat)
    (hx : HOL.ALOOKUP d.gets_mem x = none) (hr : sptree.lookup r d.to_canonical = some r) :
    Wf {d with gets_mem := (x, r) :: d.gets_mem} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, h8, h9, h10, h11⟩
  · intro y v hv
    replace hv := (Aux.ALOOKUP_cons x r d.gets_mem y).symm.trans hv
    split at hv
    · cases hv; exact hr
    · exact h6 y v hv
  · exact ⟨(Aux.ALOOKUP_none_iff _ _).mp hx, h7⟩

theorem wfFilter {d : knowledge} (h : Wf d) (P : store_name × Nat → Prop) :
    Wf {d with gets_mem := HOL.FILTER P d.gets_mem} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun y v hv => h6 y v (alookupFilter P _ y v h7 hv).1,
    filterDistinct P _ h7, h8, h9, h10, h11⟩

theorem interLook (a b : HOL.num_map Nat) (k v : Nat) :
    sptree.lookup k (sptree.inter_eq a b) = some v ↔
      sptree.lookup k a = some v ∧ sptree.lookup k b = some v := by
  rw [Aux.M12PartF.lookup_inter_eq, Option.filter_eq_some_iff]
  simp

theorem wfMerge {d e : knowledge} (h : Wf d) (g : Wf e) : Wf (merge_data d e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := g
  have hi := interEq d.instrs_mem e.instrs_mem h8
  have hl := interEq d.loads_mem e.loads_mem h11
  have both : ∀ v, sptree.lookup v d.to_canonical = some v → sptree.lookup v e.to_canonical = some v →
      sptree.lookup v (merge_data d e).to_canonical = some v :=
    fun v a b => (interLook _ _ _ _).mpr ⟨a, b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, filterDistinct _ _ h7, hi.1, ?_, ?_, hl.1⟩
  · intro r v hr
    obtain ⟨a, b⟩ := (interLook _ _ _ _).mp hr
    exact ⟨both v (h1 r v a).1 (g1 r v b).1, (h1 r v a).2⟩
  · intro r v hr
    exact absurd (hr.symm.trans (Aux.lookup_LN r)) (by simp)
  · intro k v hk
    obtain ⟨a, b⟩ := (hi.2 _ _).mp hk
    exact both v (h3 k v a) (g3 k v b)
  · intro a v hk
    obtain ⟨p, q⟩ := (hi.2 _ _).mp hk
    refine ⟨?_, (h4 a v p).2⟩
    exact (everyMem _ _).mpr fun z hz =>
      both z ((everyMem _ _).mp (h4 a v p).1 z hz) ((everyMem _ _).mp (g4 a v q).1 z hz)
  · intro op s v hk
    obtain ⟨a, b⟩ := (hi.2 _ _).mp hk
    exact both s (h5 op s v a) (g5 op s v b)
  · intro x v hx
    obtain ⟨a, b⟩ := alookupFilter _ _ x v h7 hx
    exact both v (h6 x v a) (g6 x v b)
  · intro k v hk
    obtain ⟨a, b⟩ := (hl.2 _ _).mp hk
    exact both v (h9 k v a) (g9 k v b)
  · intro op s o v hk
    obtain ⟨a, b⟩ := (hl.2 _ _).mp hk
    exact both s (h10 op s o v a) (g10 op s o v b)

theorem invalNone (d : knowledge) (r : Nat) :
    sptree.lookup r (invalidate_data d r).to_canonical = none := by
  unfold invalidate_data
  split
  · rename_i h; simpa [keep_data] using h
  · exact Aux.lookup_LN r

theorem wfInval {d : knowledge} (h : Wf d) (r : Nat) : Wf (invalidate_data d r) := by
  unfold invalidate_data
  split
  · exact h
  · exact wfEmpty

theorem wfInvals (rs : List Nat) {d : knowledge} (h : Wf d) : Wf (invalidate_regs d rs) := by
  induction rs generalizing d with
  | nil => exact h
  | cons r rs ih => exact ih (wfInval h r)

theorem invalsKeep (rs : List Nat) (d : knowledge) (r : Nat)
    (h : sptree.lookup r d.to_canonical = none) :
    sptree.lookup r (invalidate_regs d rs).to_canonical = none := by
  induction rs generalizing d with
  | nil => exact h
  | cons x rs ih =>
    apply ih
    unfold invalidate_data
    split
    · exact h
    · exact Aux.lookup_LN r

theorem invalsNone (rs : List Nat) (d : knowledge) (r : Nat) (h : r ∈ rs) :
    sptree.lookup r (invalidate_regs d rs).to_canonical = none := by
  induction rs generalizing d with
  | nil => cases h
  | cons x rs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact invalsKeep rs _ _ (invalNone d r)
    · exact ih _ h

theorem readLook (d : knowledge) (r x : Nat) :
    sptree.lookup x (register_read d r).to_canonical =
      if x = r ∧ ODD r ∧ sptree.lookup r d.to_canonical = none then some r
      else sptree.lookup x d.to_canonical := by
  unfold register_read
  have e : (¬ EVEN r ∧ keep_data d.to_canonical r) ↔
      (ODD r ∧ sptree.lookup r d.to_canonical = none) := by
    rw [(parity r).2]; simp [keep_data]
  by_cases h : ODD r ∧ sptree.lookup r d.to_canonical = none
  · rw [if_pos (e.mpr h)]
    simp [Aux.lookup_insert, h]
  · rw [if_neg (fun g => h (e.mp g)), if_neg (fun g => h g.2)]

theorem wfRead {d : knowledge} (h : Wf d) (r : Nat) : Wf (register_read d r) := by
  unfold register_read
  split
  · rename_i g
    have gn : sptree.lookup r d.to_canonical = none := by simpa [keep_data] using g.2
    exact wfCanon h r r (by simp [gn]) (Aux.lookup_insert_same _ _ _) (oddOf g.1) (oddOf g.1)
  · exact h

theorem wfReads (rs : List Nat) {d : knowledge} (h : Wf d) : Wf (register_reads d rs) := by
  induction rs generalizing d with
  | nil => exact h
  | cons r rs ih => exact ih (wfRead h r)

theorem readsKeep (rs : List Nat) (d : knowledge) (x v : Nat)
    (h : sptree.lookup x d.to_canonical = some v) :
    sptree.lookup x (register_reads d rs).to_canonical = some v := by
  induction rs generalizing d with
  | nil => exact h
  | cons r rs ih =>
    apply ih
    rw [readLook, if_neg, h]
    rintro ⟨rfl, _, g⟩
    rw [g] at h; cases h

theorem readsOther (rs : List Nat) (d : knowledge) (x : Nat) (hx : x ∉ rs) :
    sptree.lookup x (register_reads d rs).to_canonical = sptree.lookup x d.to_canonical := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    rw [List.mem_cons, not_or] at hx
    rw [register_reads, ih _ hx.2, readLook, if_neg (fun g => hx.1 g.1)]

/-- A register is either untracked or canonical. -/
def Good (d : knowledge) (x : Nat) : Prop :=
  sptree.lookup x d.to_canonical = none ∨ sptree.lookup x d.to_canonical = some x

theorem readsSelf (rs : List Nat) (d : knowledge) (x : Nat) (hx : x ∈ rs) (ox : ODD x)
    (hg : Good d x) : sptree.lookup x (register_reads d rs).to_canonical = some x := by
  induction rs generalizing d with
  | nil => cases hx
  | cons r rs ih =>
    by_cases e : x = r
    · subst r
      refine readsKeep rs (register_read d x) x x ?_
      rw [readLook]
      rcases hg with g | g
      · simp [ox, g]
      · simp [g]
    · refine ih _ ((List.mem_cons.mp hx).resolve_left e) ?_
      have := readLook d r x
      rw [if_neg (fun g => e g.1)] at this
      unfold Good; rw [this]; exact hg

theorem readsSome (rs : List Nat) (d : knowledge) (x : Nat) (hx : x ∈ rs) (ox : ODD x) :
    ∃ v, sptree.lookup x (register_reads d rs).to_canonical = some v := by
  cases e : sptree.lookup x d.to_canonical with
  | none => exact ⟨x, readsSelf rs d x hx ox (Or.inl e)⟩
  | some v => exact ⟨v, readsKeep rs d x v e⟩

theorem canonGood {d : knowledge} (h : Wf d) (y : Nat) : Good d (canonicalRegs d y) := by
  unfold canonicalRegs lookup_any
  cases e : sptree.lookup y d.to_canonical with
  | none => exact Or.inl e
  | some v => exact Or.inr (h.1 y v e).1

theorem canonGood' {d : knowledge} (h : Wf d) (r y : Nat)
    (hr : sptree.lookup r d.to_canonical = none) : Good d (canonicalRegs' r d y) := by
  unfold canonicalRegs'
  dsimp only
  split
  · rename_i e
    unfold canonicalRegs lookup_any at e
    cases g : sptree.lookup y d.to_canonical with
    | none => exact Or.inl g
    | some v =>
      rw [g] at e
      change v = r at e
      subst v
      have := (h.1 _ _ g).1
      rw [hr] at this; cases this
  · exact canonGood h y

theorem canonOdd {d : knowledge} (h : Wf d) (r y : Nat) (oy : ODD y) :
    ODD (canonicalRegs' r d y) := by
  unfold canonicalRegs'
  dsimp only
  split
  · exact oy
  · unfold canonicalRegs lookup_any
    cases g : sptree.lookup y d.to_canonical with
    | none => exact oy
    | some v => exact (h.1 _ _ g).2.2

theorem canonNe (d : knowledge) (r y : Nat) (ne : y ≠ r) : canonicalRegs' r d y ≠ r := by
  unfold canonicalRegs'
  dsimp only
  split
  · exact ne
  · assumption

theorem wfNew {d : knowledge} (h : Wf d) (r : Nat)
    (hr : sptree.lookup r d.to_canonical = none) (o : ODD r) :
    Wf {d with to_canonical := sptree.insert r r d.to_canonical,
               to_latest := sptree.insert r r d.to_latest} := by
  have hc := wfCanon h r r (by simp [hr]) (Aux.lookup_insert_same _ _ _) o o
  exact wfLatest hc r r ⟨r, Aux.lookup_insert_same _ _ _⟩ ⟨r, Aux.lookup_insert_same _ _ _⟩

theorem wfOld {d : knowledge} (h : Wf d) (r k : Nat)
    (hr : sptree.lookup r d.to_canonical = none) (o : ODD r)
    (hk : sptree.lookup k d.to_canonical = some k) :
    Wf {d with to_canonical := sptree.insert r k d.to_canonical,
               to_latest := sptree.insert k r d.to_latest} := by
  have ne : k ≠ r := fun e => by subst k; rw [hr] at hk; cases hk
  have kk : sptree.lookup k (sptree.insert r k d.to_canonical) = some k := by
    rw [Aux.lookup_insert_ne _ _ _ _ ne]; exact hk
  have hc := wfCanon h r k (by simp [hr]) kk o (h.1 _ _ hk).2.2
  exact wfLatest hc k r ⟨k, kk⟩ ⟨k, Aux.lookup_insert_same _ _ _⟩

theorem wfAddAux {d : knowledge} (h : Wf d) (r : Nat) (i : List Nat) (x : prog)
    (hr : sptree.lookup r d.to_canonical = none)
    (ha : ∀ a, instToNumList (.Arith a) = i → Named a d.to_canonical ∧ can_mem_arith a)
    (ho : ∀ op s, OpCurrHeapToNumList op s = i → sptree.lookup s d.to_canonical = some s) :
    Wf (add_to_data_aux d r i x).1 := by
  unfold add_to_data_aux
  cases e : balanced_map.lookup listCmp i d.instrs_mem with
  | some k =>
    dsimp only
    split
    · exact h
    · rename_i o
      exact wfOld h r k hr (oddOf o) (h.2.2.1 i k e)
  | none =>
    dsimp only
    split
    · exact h
    · rename_i o
      have keep : ∀ z, sptree.lookup z d.to_canonical = some z →
          sptree.lookup z (sptree.insert r r d.to_canonical) = some z := by
        intro z hz
        rw [Aux.lookup_insert]
        split
        · rename_i e; rw [e]
        · exact hz
      refine wfInstr (wfNew h r hr (oddOf o)) i r (Aux.lookup_insert_same _ _ _) ?_ ?_
      · intro a e
        exact ⟨(everyMem _ _).mpr fun z hz => keep z ((everyMem _ _).mp (ha a e).1 z hz),
          (ha a e).2⟩
      · intro op s e
        exact keep s (ho op s e)

theorem wfAddLoad {d : knowledge} (h : Wf d) (r : Nat) (i : List Nat) (x : prog)
    (hr : sptree.lookup r d.to_canonical = none)
    (ho : ∀ op a o, loadToNumList op a o = i → sptree.lookup a d.to_canonical = some a) :
    Wf (add_to_load_aux d r i x).1 := by
  unfold add_to_load_aux
  cases e : balanced_map.lookup listCmp i d.loads_mem with
  | some k =>
    dsimp only
    split
    · exact h
    · rename_i o
      exact wfOld h r k hr (oddOf o) (h.2.2.2.2.2.2.2.2.1 i k e)
  | none =>
    dsimp only
    split
    · exact h
    · rename_i o
      refine wfLoad (wfNew h r hr (oddOf o)) i r (Aux.lookup_insert_same _ _ _) ?_
      intro op a ofs e
      change sptree.lookup a (sptree.insert r r d.to_canonical) = some a
      rw [Aux.lookup_insert]
      split
      · rename_i e; rw [e]
      · exact ho op a ofs e

theorem wfAddConst {d : knowledge} (h : Wf d) (r : Nat) (w : Int)
    (hr : sptree.lookup r d.to_canonical = none) (o : ¬ EVEN r) :
    Wf (add_to_data_const d r w).1 := by
  have e : (add_to_data_const d r w).1 =
      (add_to_data_aux d r (instToNumList (.Const r w)) .Skip).1 := by
    simp only [add_to_data_const, add_to_data_aux]
    split <;> simp [o]
  rw [e]
  refine wfAddAux h r _ _ hr ?_ ?_
  · intro a e; simp [instToNumList] at e
  · intro op s e; simp [instToNumList, OpCurrHeapToNumList] at e

theorem arithKey (a b : arith) (h : can_mem_arith a)
    (e : instToNumList (.Arith b) = instToNumList (.Arith a)) :
    arithReads b = arithReads a ∧ can_mem_arith b := by
  cases a with
  | Binop op x y ri =>
    cases b <;> rename_i z <;> cases ri <;> try cases z
    all_goals simp_all [instToNumList, arithToNumList, regImmToNumList, arithReads, can_mem_arith]
  | Shift op x y ri =>
    cases b <;> rename_i z <;> cases ri <;> try cases z
    all_goals simp_all [instToNumList, arithToNumList, regImmToNumList, arithReads, can_mem_arith]
  | Div x y z =>
    cases b <;> simp_all [instToNumList, arithToNumList, arithReads, can_mem_arith]
  | _ => simp [can_mem_arith] at h

theorem memOdd (a : arith) (h : can_mem_arith a) : ∀ x ∈ arithReads a, ODD x := by
  cases a with
  | Binop op x y ri => cases ri <;> simp_all [can_mem_arith, arithReads]
  | Shift op x y ri => cases ri <;> simp_all [can_mem_arith, arithReads]
  | Div x y z => simp_all [can_mem_arith, arithReads]
  | _ => simp [can_mem_arith] at h

theorem arithGood {d : knowledge} (h : Wf d) (a : arith)
    (hr : sptree.lookup (firstRegOfArith a) d.to_canonical = none)
    (hc : can_mem_arith (canonicalArith d a)) :
    ∀ x ∈ arithReads (canonicalArith d a), Good d x := by
  have g := canonGood h
  cases a with
  | Binop op x y ri =>
    have g' := fun y => canonGood' h x y hr
    cases ri <;> simp_all [canonicalArith, canonicalImmReg', arithReads]
  | Shift op x y ri =>
    have g' := fun y => canonGood' h x y hr
    cases ri <;> simp_all [canonicalArith, canonicalImmReg', arithReads]
  | Div x y z => simp_all [canonicalArith, arithReads]
  | _ => simp [canonicalArith, can_mem_arith] at hc

theorem firstMem (a : arith) : firstRegOfArith a ∈ arithWrites a := by
  cases a <;> simp [firstRegOfArith, arithWrites]

theorem loadKey (op op' : memop) (a a' : Nat) (o o' : Int)
    (e : loadToNumList op a o = loadToNumList op' a' o') : a = a' := by
  simp [loadToNumList] at e; exact e.2.1

theorem readSelf {d : knowledge} (x : Nat) (ox : ODD x) (hg : Good d x) :
    sptree.lookup x (register_read d x).to_canonical = some x :=
  readsSelf [x] d x (by simp) ox hg

theorem wfInst {d : knowledge} (h : Wf d) (i : inst) : Wf (word_cseInst d i).1 := by
  cases i with
  | Skip => exact h
  | Const r w =>
    simp only [word_cseInst]
    split
    · exact wfInval h r
    · rename_i o
      exact wfAddConst (wfInval h r) r w (invalNone d r) o
  | Arith a =>
    simp only [word_cseInst]
    have hw := wfInvals (arithWrites a) h
    have hn := invalsNone (arithWrites a) d _ (firstMem a)
    split
    · rename_i hc
      have hg := arithGood hw a hn hc.1
      refine wfAddAux (wfReads _ hw) _ _ _ ((readsOther _ _ _ hc.2).trans hn) ?_ ?_
      · intro b e
        obtain ⟨er, hm⟩ := arithKey _ b hc.1 e
        refine ⟨?_, hm⟩
        unfold Named
        rw [er]
        exact (everyMem _ _).mpr fun x hx =>
          readsSelf _ _ x hx (memOdd _ hc.1 x hx) (hg x hx)
      · intro op s e
        simp [instToNumList, OpCurrHeapToNumList] at e
    · exact hw
  | Mem op r a =>
    cases a with
    | Addr a ofs =>
      simp only [word_cseInst]
      split
      · exact wfWipe h
      · have hw := wfInval h r
        have hn := invalNone d r
        split
        · exact hw
        · rename_i hc
          simp only [not_or] at hc
          have ne := canonNe (invalidate_data d r) r a hc.2.2
          refine wfAddLoad (wfRead hw _) r _ _ ?_ ?_
          · rw [readLook, if_neg (fun g => ne g.1.symm)]; exact hn
          · intro op' b o e
            rw [loadKey _ _ _ _ _ _ e]
            exact readSelf _ (canonOdd hw r a (oddOf hc.2.1)) (canonGood' hw r a hn)
  | FP f => exact wfInvals _ h

theorem insertLook (ps : List (Nat × Nat)) (m : HOL.num_map Nat) (z v : Nat)
    (h : sptree.lookup z (map_insert ps m) = some v) :
    sptree.lookup z m = some v ∨ (z, v) ∈ ps := by
  induction ps with
  | nil => exact Or.inl h
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [map_insert, Aux.lookup_insert] at h
    split at h
    · cases h; subst z; exact Or.inr (by simp)
    · rcases ih h with g | g
      · exact Or.inl g
      · exact Or.inr (List.mem_cons_of_mem _ g)

theorem insertKeep (ps : List (Nat × Nat)) (m : HOL.num_map Nat) (z v : Nat)
    (hn : ∀ p ∈ ps, sptree.lookup p.1 m = none) (h : sptree.lookup z m = some v) :
    sptree.lookup z (map_insert ps m) = some v := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    have ne : z ≠ x := fun e => by
      have := hn (x, y) (by simp)
      rw [← e, h] at this; cases this
    rw [map_insert, Aux.lookup_insert_ne _ _ _ _ ne]
    exact ih fun p hp => hn p (List.mem_cons_of_mem _ hp)

theorem wfMoves (ps : List (Nat × Nat)) {d : knowledge} (h : Wf d)
    (hp : ∀ p ∈ ps, sptree.lookup p.1 d.to_canonical = none ∧ ODD p.1 ∧
      sptree.lookup p.2 d.to_canonical = some p.2) :
    Wf {d with to_canonical := map_insert ps d.to_canonical,
               to_latest := map_insert (ps.map fun p => (p.2, p.1)) d.to_latest} := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    have hps := fun p hm => hp p (List.mem_cons_of_mem _ hm)
    obtain ⟨hx, ox, hy⟩ := hp (x, y) (by simp)
    have hw := ih hps
    have hy' := insertKeep ps d.to_canonical y y (fun p hm => (hps p hm).1) hy
    have ne : y ≠ x := fun e => by
      change sptree.lookup y _ = some y at hy
      change sptree.lookup x _ = none at hx
      rw [e, hx] at hy; cases hy
    have hy'' : sptree.lookup y (sptree.insert x y (map_insert ps d.to_canonical)) = some y := by
      rw [Aux.lookup_insert_ne _ _ _ _ ne]; exact hy'
    have hx' : sptree.lookup x (map_insert ps d.to_canonical) ≠ some x := by
      intro e
      rcases insertLook _ _ _ _ e with g | g
      · exact absurd (hx.symm.trans g) (by simp)
      · exact absurd (hx.symm.trans (hps _ g).2.2) (by simp)
    exact wfLatest (wfCanon hw x y hx' hy'' ox (h.1 _ _ hy).2.2) y x ⟨y, hy''⟩
      ⟨y, Aux.lookup_insert_same _ _ _⟩

theorem wfMoveRegs {d : knowledge} (h : Wf d) (rs : List (Nat × Nat)) :
    Wf (canonicalMoveRegs d rs) := by
  simp only [canonicalMoveRegs]
  split
  · rename_i hk
    have hw := wfReads (rs.map Prod.snd) h
    refine wfMoves _ hw ?_
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm, o1, o2⟩ := (filterMem _ _ _).mp hq
    have k1 := (everyMem _ _).mp hk q.1 (List.mem_map.mpr ⟨q, hm, rfl⟩)
    refine ⟨by simpa [keep_data] using k1, oddOf o1, ?_⟩
    obtain ⟨v, hv⟩ := readsSome (rs.map Prod.snd) d q.2 (List.mem_map.mpr ⟨q, hm, rfl⟩) (oddOf o2)
    simp only [canonicalRegs, lookup_any, hv]
    exact (hw.1 _ _ hv).1
  · exact wfEmpty

theorem wfReinsert {d : knowledge} (h : Wf d) (v : Nat) (o : ODD v) :
    Wf {d with to_canonical := sptree.insert v (lookup_any v d.to_canonical v) d.to_canonical} ∧
    sptree.lookup (lookup_any v d.to_canonical v)
      (sptree.insert v (lookup_any v d.to_canonical v) d.to_canonical) =
        some (lookup_any v d.to_canonical v) := by
  cases e : sptree.lookup v d.to_canonical with
  | none =>
    simp only [lookup_any, e]
    exact ⟨wfCanon h v v (by simp [e]) (Aux.lookup_insert_same _ _ _) o o,
      Aux.lookup_insert_same _ _ _⟩
  | some w =>
    simp only [lookup_any, e]
    rw [Aux.M12PartF.insert_lookup_self _ _ _ e]
    exact ⟨h, (h.1 _ _ e).1⟩

theorem filterNone (x : store_name) (l : List (store_name × Nat)) :
    HOL.ALOOKUP (HOL.FILTER (fun p => p.1 ≠ x) l) x = none := by
  rw [Aux.ALOOKUP_none_iff]
  intro hm
  obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
  exact ((filterMem _ _ _).mp hp).2 e

theorem wfCse : ∀ (p : prog) (d : knowledge), Wf d → Wf (word_cse d p).1
  | .MustTerminate p, d, h => by
    rw [word_cse]; exact wfCse p d h
  | .Seq p q, d, h => by
    rw [word_cse]; exact wfCse q _ (wfCse p d h)
  | .If c r ri p q, d, h => by
    rw [word_cse]; exact wfMerge (wfCse p d h) (wfCse q d h)
  | .Inst i, d, h => by
    rw [word_cse]; exact wfInst h i
  | .Move r rs, d, h => by
    simp only [word_cse]; exact wfMoveRegs h rs
  | .Get r x, d, h => by
    simp only [word_cse]
    have hw := wfInval h r
    have hn := invalNone d r
    cases e : HOL.ALOOKUP (invalidate_data d r).gets_mem x with
    | none =>
      dsimp only
      split
      · exact hw
      · rename_i o
        exact wfGets (wfNew hw r hn (oddOf o)) x r e (Aux.lookup_insert_same _ _ _)
    | some k =>
      dsimp only
      split
      · exact hw
      · rename_i o
        exact wfOld hw r k hn (oddOf o) (hw.2.2.2.2.2.1 x k e)
  | .Set x e, d, h => by
    simp only [word_cse]
    have hf := wfFilter h (fun p => p.1 ≠ x)
    split
    · exact wfEmpty
    · split
      · exact hf
      · rename_i v _
        split
        · exact hf
        · rename_i o
          obtain ⟨hw, hc⟩ := wfReinsert hf v (oddOf o)
          exact wfGets hw x _ (filterNone x d.gets_mem) hc
  | .OpCurrHeap b r1 r2, d, h => by
    simp only [word_cse]
    have hw := wfInval h r1
    have hn := invalNone d r1
    split
    · exact hw
    · rename_i hc
      simp only [not_or] at hc
      have ne := canonNe (invalidate_data d r1) r1 r2 hc.2
      refine wfAddAux (wfRead hw _) r1 _ _ ?_ ?_ ?_
      · rw [readLook, if_neg (fun g => ne g.1.symm)]; exact hn
      · intro a e; simp [instToNumList, OpCurrHeapToNumList] at e
      · intro op s e
        have es : s = canonicalRegs' r1 (invalidate_data d r1) r2 := by
          simp [OpCurrHeapToNumList] at e; exact e.2
        rw [es]
        exact readSelf _ (canonOdd hw r1 r2 (oddOf hc.1)) (canonGood' hw r1 r2 hn)
  | .LocValue r l, d, h => by
    simp only [word_cse]
    refine wfAddAux (wfInval h r) r _ _ (invalNone d r) ?_ ?_
    · intro a e; simp [instToNumList] at e
    · intro op s e; simp [OpCurrHeapToNumList] at e
  | .Store e r, d, h => by
    simp only [word_cse]; exact wfWipe h
  | .StoreConsts a b c e ws, d, h => by
    simp only [word_cse]; exact wfWipe (wfInvals _ h)
  | .ShareInst op r e, d, h => by
    simp only [word_cse]
    split
    · exact h
    · exact wfInval h r
  | .PtrEq r _ _ _ _, d, h => by
    simp only [word_cse]; exact wfInval h r
  | .Loop _ _ _, _, _ | .Call _ _ _ _, _, _ | .Alloc _ _, _, _ | .Install _ _ _ _ _ _, _, _
  | .FFI _ _ _ _ _ _, _, _ => by
    simp only [word_cse]; exact wfEmpty
  | .Skip, _, h | .Assign _ _, _, h | .Raise _, _, h | .Return _ _, _, h | .Break _, _, h
  | .Continue _, _, h | .Tick, _, h | .DataBufferWrite _ _, _, h => by
    simpa only [word_cse] using h

end Aux.M13PartE
