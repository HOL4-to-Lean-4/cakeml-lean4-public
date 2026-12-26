import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordCse
import CakeML.Aux.M12PartF.Relations

/-
  Helper lemmas (milestone 13) for `CakeML/Compiler/Backend/Proofs/WordCseProof.lean`.
  `WF` and `SEM` restate the bodies of `wf_data` and `sem_inv`, which live in the importing file.
-/
open Classical
noncomputable section

namespace Aux.M13PartF
open HOL wordLang wordSem word_cse misc
open asm (inst arith memop reg_imm)
open stackLang (store_name)

/-! ## numbering of instructions -/

theorem intToNum_inj {i j : Int} (h : intToNum i = intToNum j) : i = j := by
  unfold intToNum at h
  split at h <;> split at h <;> omega

theorem binop_inj {a b : asm.binop} (h : arithOpToNum a = arithOpToNum b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [arithOpToNum] at h)

theorem shift_inj {a b : ast.shift} (h : shiftToNum a = shiftToNum b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [shiftToNum] at h)

theorem memop_inj {a b : memop} (h : memOpToNum a = memOpToNum b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [memOpToNum] at h)

theorem regImm_inj {a b : reg_imm} (h : regImmToNumList a = regImmToNumList b) : a = b := by
  cases a <;> cases b <;> simp [regImmToNumList] at h
  · simp [h]
  · simp [intToNum_inj h]

theorem load_key {op op' : memop} {a a' : Nat} {ofs ofs' : Int}
    (h : loadToNumList op a ofs = loadToNumList op' a' ofs') : op = op' ∧ a = a' ∧ ofs = ofs' := by
  simp [loadToNumList] at h
  exact ⟨memop_inj h.1, h.2.1, intToNum_inj h.2.2⟩

theorem heap_key {op op' : asm.binop} {a a' : Nat}
    (h : OpCurrHeapToNumList op a = OpCurrHeapToNumList op' a') : op = op' ∧ a = a' := by
  simp [OpCurrHeapToNumList] at h
  exact ⟨binop_inj h.1, h.2⟩

/-! ## the value computed by a memoised arithmetic instruction -/

def immExp : reg_imm → wordLang.exp
  | .Reg r => .Var r
  | .Imm i => .Const i

def aval {α C F : Type} : arith → wordSem.state α C F → Option (word_loc α)
  | .Binop op _ r2 ri, s => word_exp s (.Op op [.Var r2, immExp ri])
  | .Shift sh _ r2 ri, s => word_exp s (.Shift sh (.Var r2) (immExp ri))
  | .Div _ r2 r3, s => match get_vars [r3,r2] s with
      | some [.Word q,.Word w] => if q = HOL.n2w 0 then none else some (.Word (BitVec.sdiv w q))
      | _ => none
  | _, _ => none

theorem inst_aval {α C F : Type} (a : arith) (s : wordSem.state α C F) (h : can_mem_arith a) :
    wordSem.inst (.Arith a) s = (aval a s).map (fun w => set_var (firstRegOfArith a) w s) := by
  cases a with
  | Binop op r1 r2 ri => cases ri <;> rfl
  | Shift op r1 r2 ri => cases ri <;> rfl
  | Div r1 r2 r3 =>
    simp only [wordSem.inst, aval, firstRegOfArith]
    generalize get_vars [r3, r2] s = o
    split
    · rename_i q w
      by_cases hq : q = HOL.n2w 0 <;> simp [hq]
    · split
      · simp_all
      · rfl
  | _ => exact False.elim h

theorem set_var_inj {α C F : Type} {r : Nat} {v w : word_loc α} {s : wordSem.state α C F}
    (h : set_var r v s = set_var r w s) : v = w := by
  have h' := congrArg (fun t => sptree.lookup r t.locals) h
  simpa [set_var, Aux.lookup_insert_same] using h'

theorem eval_aval {α C F : Type} (a : arith) (s : wordSem.state α C F) (w : word_loc α)
    (h : can_mem_arith a) :
    evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s) ↔ aval a s = some w := by
  simp only [evaluate, inst_aval a s h]
  cases aval a s with
  | none => simp
  | some v =>
    simp only [Option.map_some, Prod.mk.injEq, true_and, Option.some.injEq]
    exact ⟨set_var_inj, fun h => by rw [h]⟩

theorem arith_keys {α C F : Type} (a1 a2 : arith) (hc : can_mem_arith a1)
    (hk : arithToNumList a1 = arithToNumList a2) :
    can_mem_arith a2 ∧ arithReads a2 = arithReads a1 ∧
      ∀ s : wordSem.state α C F, aval a2 s = aval a1 s := by
  cases a1 <;> cases a2 <;> simp [arithToNumList] at hk <;> try exact False.elim hc
  case Binop.Binop o1 r1 r2 ri o2 q1 q2 qi =>
    obtain ⟨ho, hr, hi⟩ := hk
    cases binop_inj ho; cases regImm_inj hi; subst hr
    refine ⟨?_, ?_, fun s => rfl⟩
    · cases ri <;> exact hc
    · cases ri <;> rfl
  case Shift.Shift o1 r1 r2 ri o2 q1 q2 qi =>
    obtain ⟨ho, hr, hi⟩ := hk
    cases shift_inj ho; cases regImm_inj hi; subst hr
    refine ⟨?_, ?_, fun s => rfl⟩
    · cases ri <;> exact hc
    · cases ri <;> rfl
  case Div.Div =>
    obtain ⟨h1, h2⟩ := hk
    subst h1; subst h2
    exact ⟨hc, rfl, fun s => rfl⟩

/-! ## well-formed knowledge -/

def NAMES (a : arith) (tc : HOL.num_map Nat) : Prop :=
  HOL.EVERY (fun r => sptree.lookup r tc = some r) (arithReads a)

def WF (data : knowledge) : Prop :=
  (∀ r v, sptree.lookup r data.to_canonical = some v →
    sptree.lookup v data.to_canonical = some v ∧ ODD r ∧ ODD v) ∧
  (∀ r v, sptree.lookup r data.to_latest = some v →
    sptree.domain data.to_canonical r ∧ sptree.domain data.to_canonical v) ∧
  (∀ k v, balanced_map.lookup listCmp k data.instrs_mem = some v →
    sptree.lookup v data.to_canonical = some v) ∧
  (∀ a v, balanced_map.lookup listCmp (instToNumList (.Arith a)) data.instrs_mem = some v →
    NAMES a data.to_canonical ∧ can_mem_arith a) ∧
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

theorem NAMES_mono {a : arith} {tc tc' : HOL.num_map Nat}
    (hm : ∀ v, sptree.lookup v tc = some v → sptree.lookup v tc' = some v) (h : NAMES a tc) :
    NAMES a tc' := by
  unfold NAMES at *
  rw [Aux.EVERY_iff] at *
  exact fun r hr => hm r (h r hr)

/-- Changing the register maps while all canonical registers stay canonical. -/
theorem WF_maps {d : knowledge} (tc tl : HOL.num_map Nat) (h : WF d)
    (h1 : ∀ r v, sptree.lookup r tc = some v → sptree.lookup v tc = some v ∧ ODD r ∧ ODD v)
    (h2 : ∀ r v, sptree.lookup r tl = some v → sptree.domain tc r ∧ sptree.domain tc v)
    (hm : ∀ v, sptree.lookup v d.to_canonical = some v → sptree.lookup v tc = some v) :
    WF {d with to_canonical := tc, to_latest := tl} := by
  obtain ⟨_, _, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  exact ⟨h1, h2, fun k v hk => hm v (a3 k v hk),
    fun a v hk => ⟨NAMES_mono hm (a4 a v hk).1, (a4 a v hk).2⟩,
    fun op src v hk => hm src (a5 op src v hk), fun x v hk => hm v (a6 x v hk), a7, a8,
    fun k v hk => hm v (a9 k v hk), fun op a ofs v hk => hm a (a10 op a ofs v hk), a11⟩

theorem WF_instrs {d : knowledge} (im : balanced_map.Tree (List Nat) Nat) (key : List Nat) (r : Nat)
    (h : WF d) (hr : sptree.lookup r d.to_canonical = some r)
    (hi : balanced_map.invariant listCmp im)
    (hl : ∀ k, balanced_map.lookup listCmp k im =
      if k = key then some r else balanced_map.lookup listCmp k d.instrs_mem)
    (ha : ∀ a, instToNumList (.Arith a) = key → NAMES a d.to_canonical ∧ can_mem_arith a)
    (ho : ∀ op src, OpCurrHeapToNumList op src = key → sptree.lookup src d.to_canonical = some src) :
    WF {d with instrs_mem := im} := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  refine ⟨a1, a2, ?_, ?_, ?_, a6, a7, hi, a9, a10, a11⟩
  · intro k v hk
    dsimp only at hk ⊢
    rw [hl] at hk
    split at hk
    · cases hk; exact hr
    · exact a3 k v hk
  · intro a v hk
    dsimp only at hk ⊢
    rw [hl] at hk
    split at hk
    · exact ha a (by assumption)
    · exact a4 a v hk
  · intro op src v hk
    dsimp only at hk ⊢
    rw [hl] at hk
    split at hk
    · exact ho op src (by assumption)
    · exact a5 op src v hk

theorem WF_loads {d : knowledge} (lm : balanced_map.Tree (List Nat) Nat) (key : List Nat) (r : Nat)
    (h : WF d) (hr : sptree.lookup r d.to_canonical = some r)
    (hi : balanced_map.invariant listCmp lm)
    (hl : ∀ k, balanced_map.lookup listCmp k lm =
      if k = key then some r else balanced_map.lookup listCmp k d.loads_mem)
    (ha : ∀ op a ofs, loadToNumList op a ofs = key → sptree.lookup a d.to_canonical = some a) :
    WF {d with loads_mem := lm} := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, ?_, ?_, hi⟩
  · intro k v hk
    dsimp only at hk ⊢
    rw [hl] at hk
    split at hk
    · cases hk; exact hr
    · exact a9 k v hk
  · intro op a ofs v hk
    dsimp only at hk ⊢
    rw [hl] at hk
    split at hk
    · exact ha op a ofs (by assumption)
    · exact a10 op a ofs v hk

theorem WF_gets {d : knowledge} (gs : List (store_name × Nat)) (h : WF d)
    (hl : ∀ x v, HOL.ALOOKUP gs x = some v → sptree.lookup v d.to_canonical = some v)
    (hd : HOL.ALL_DISTINCT (gs.map Prod.fst)) : WF {d with gets_mem := gs} := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  exact ⟨a1, a2, a3, a4, a5, hl, hd, a8, a9, a10, a11⟩

/-- The extension of the canonical map by one register. -/
theorem canon_insert {tc : HOL.num_map Nat} {x y : Nat}
    (h1 : ∀ r v, sptree.lookup r tc = some v → sptree.lookup v tc = some v ∧ ODD r ∧ ODD v)
    (hx : sptree.lookup x tc = none) (hy : sptree.lookup y (sptree.insert x y tc) = some y)
    (ox : ODD x) (oy : ODD y) :
    (∀ r v, sptree.lookup r (sptree.insert x y tc) = some v →
      sptree.lookup v (sptree.insert x y tc) = some v ∧ ODD r ∧ ODD v) ∧
    (∀ v, sptree.lookup v tc = some v → sptree.lookup v (sptree.insert x y tc) = some v) := by
  have hm : ∀ v, sptree.lookup v tc = some v → sptree.lookup v (sptree.insert x y tc) = some v := by
    intro v hv
    rw [Aux.lookup_insert, if_neg]
    · exact hv
    · intro e; rw [e, hx] at hv; cases hv
  refine ⟨?_, hm⟩
  intro r v hv
  rw [Aux.lookup_insert] at hv
  split at hv
  · cases hv
    rename_i e
    exact ⟨hy, e ▸ ox, oy⟩
  · have := h1 r v hv
    exact ⟨hm v this.1, this.2⟩

theorem domain_mono {tc : HOL.num_map Nat} {x y r : Nat} (h : sptree.domain tc r) :
    sptree.domain (sptree.insert x y tc) r := by
  rw [Aux.domain_iff] at *
  rw [Aux.lookup_insert]
  split
  · exact ⟨_, rfl⟩
  · exact h

theorem WF_canon {d : knowledge} {x y : Nat} (h : WF d)
    (hx : sptree.lookup x d.to_canonical = none)
    (hy : sptree.lookup y (sptree.insert x y d.to_canonical) = some y) (ox : ODD x) (oy : ODD y) :
    WF {d with to_canonical := sptree.insert x y d.to_canonical} := by
  have hc := canon_insert h.1 hx hy ox oy
  exact WF_maps _ d.to_latest h hc.1
    (fun r v hv => ⟨domain_mono (h.2.1 r v hv).1, domain_mono (h.2.1 r v hv).2⟩) hc.2

/-! ## finite maps built from association lists -/

theorem lookup_map_insert {β : Type} (xs : List (Nat × β)) (r : Nat) (m : HOL.num_map β) :
    sptree.lookup r (map_insert xs m) = (HOL.ALOOKUP xs r).or (sptree.lookup r m) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    simp only [map_insert, HOL.ALOOKUP, Aux.lookup_insert, ih]
    by_cases h : r = a
    · subst h; simp
    · simp [h, Ne.symm h]

theorem lookup_map_insert_none {β : Type} (xs : List (Nat × β)) (r : Nat) (m : HOL.num_map β)
    (h : r ∉ xs.map Prod.fst) : sptree.lookup r (map_insert xs m) = sptree.lookup r m := by
  rw [lookup_map_insert, (Aux.ALOOKUP_none_iff _ _).2 h]; rfl

theorem domain_map_insert {β : Type} (xs : List (Nat × β)) (r : Nat) (m : HOL.num_map β)
    (h : r ∈ xs.map Prod.fst ∨ sptree.domain m r) : sptree.domain (map_insert xs m) r := by
  rw [Aux.domain_iff] at *
  rw [lookup_map_insert]
  cases ha : HOL.ALOOKUP xs r with
  | some v => exact ⟨v, rfl⟩
  | none =>
    rcases h with h | h
    · exact absurd h ((Aux.ALOOKUP_none_iff _ _).1 ha)
    · exact h

theorem WF_pairs (ps : List (Nat × Nat)) (d : knowledge) (h : WF d)
    (hp : HOL.EVERY (fun p => sptree.lookup p.1 d.to_canonical = none ∧
      sptree.lookup p.2 d.to_canonical = some p.2 ∧ ODD p.1 ∧ ODD p.2) ps) :
    WF {d with to_canonical := map_insert ps d.to_canonical,
               to_latest := map_insert (ps.map (fun p => (p.2, p.1))) d.to_latest} := by
  rw [Aux.EVERY_iff] at hp
  have hm : ∀ v, sptree.lookup v d.to_canonical = some v →
      sptree.lookup v (map_insert ps d.to_canonical) = some v := by
    intro v hv
    rw [lookup_map_insert_none, hv]
    intro hmem
    obtain ⟨p, hpm, e⟩ := List.mem_map.1 hmem
    have := (hp p hpm).1
    rw [e, hv] at this
    cases this
  refine WF_maps _ _ h ?_ ?_ hm
  · intro r v hv
    rw [lookup_map_insert] at hv
    cases ha : HOL.ALOOKUP ps r with
    | some v' =>
      rw [ha] at hv
      cases hv
      have hq := hp _ (Aux.ALOOKUP_some_mem _ _ _ ha)
      exact ⟨hm _ hq.2.1, hq.2.2⟩
    | none =>
      rw [ha] at hv
      have := h.1 r v hv
      exact ⟨hm _ this.1, this.2⟩
  · intro r v hv
    rw [lookup_map_insert] at hv
    cases ha : HOL.ALOOKUP (ps.map (fun p => (p.2, p.1))) r with
    | some v' =>
      rw [ha] at hv
      cases hv
      obtain ⟨p, hpm, e⟩ := List.mem_map.1 (Aux.ALOOKUP_some_mem _ _ _ ha)
      cases e
      exact ⟨domain_map_insert _ _ _ (Or.inr ((Aux.domain_iff _ _).2 ⟨_, (hp p hpm).2.1⟩)),
        domain_map_insert _ _ _ (Or.inl (List.mem_map.2 ⟨p, hpm, rfl⟩))⟩
    | none =>
      rw [ha] at hv
      have := h.2.1 r v hv
      exact ⟨domain_map_insert _ _ _ (Or.inr this.1), domain_map_insert _ _ _ (Or.inr this.2)⟩

/-! ## knowledge that is true in a state -/

def SEM {α C F : Type} (data : knowledge) (s : wordSem.state α C F) : Prop :=
  (∀ r v, sptree.lookup r data.to_canonical = some v →
    get_var r s = get_var v s) ∧
  (∀ r v, sptree.lookup r data.to_latest = some v →
    get_var r s = get_var v s) ∧
  (∀ n c v, balanced_map.lookup listCmp (instToNumList (.Const n c)) data.instrs_mem = some v →
    sptree.lookup v s.locals = some (.Word (HOL.i2w c))) ∧
  (∀ a v, balanced_map.lookup listCmp (instToNumList (.Arith a)) data.instrs_mem = some v →
    ∃ w, get_var v s = some w ∧
      evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s)) ∧
  (∀ op src v, balanced_map.lookup listCmp (OpCurrHeapToNumList op src) data.instrs_mem = some v →
    ∃ w, word_exp s (.Op op [.Var src, .Lookup .CurrHeap]) = some w ∧ get_var v s = some w) ∧
  (∀ l v, balanced_map.lookup listCmp [48, l] data.instrs_mem = some v →
    sptree.lookup v s.locals = some (.Loc l 0)) ∧
  (∀ x v, HOL.ALOOKUP data.gets_mem x = some v →
    ∃ w, HOL.FLOOKUP s.store x = some w ∧ get_var v s = some w) ∧
  (∀ op a ofs v, ¬ is_store op →
    balanced_map.lookup listCmp (loadToNumList op a ofs) data.loads_mem = some v →
    ∃ w, get_var v s = some w ∧
      ∀ r, evaluate (.Inst (.Mem op r (.Addr a ofs)), s) =
        (none, set_var r w s))

theorem SEM_instrs {α C F : Type} {d : knowledge} {s : wordSem.state α C F}
    (im : balanced_map.Tree (List Nat) Nat) (key : List Nat) (r : Nat) (h : SEM d s)
    (hl : ∀ k, balanced_map.lookup listCmp k im =
      if k = key then some r else balanced_map.lookup listCmp k d.instrs_mem)
    (h1 : ∀ n c, instToNumList (.Const n c) = key →
      sptree.lookup r s.locals = some (.Word (HOL.i2w c)))
    (h2 : ∀ a, instToNumList (.Arith a) = key → ∃ w, get_var r s = some w ∧
      evaluate (.Inst (.Arith a), s) = (none, set_var (firstRegOfArith a) w s))
    (h3 : ∀ op src, OpCurrHeapToNumList op src = key →
      ∃ w, word_exp s (.Op op [.Var src, .Lookup .CurrHeap]) = some w ∧ get_var r s = some w)
    (h4 : ∀ l, [48, l] = key → sptree.lookup r s.locals = some (.Loc l 0)) :
    SEM {d with instrs_mem := im} s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨a1, a2, ?_, ?_, ?_, ?_, a7, a8⟩
  · intro n c v hk
    dsimp only at hk
    rw [hl] at hk
    split at hk
    · cases hk; exact h1 n c (by assumption)
    · exact a3 n c v hk
  · intro a v hk
    dsimp only at hk
    rw [hl] at hk
    split at hk
    · cases hk; exact h2 a (by assumption)
    · exact a4 a v hk
  · intro op src v hk
    dsimp only at hk
    rw [hl] at hk
    split at hk
    · cases hk; exact h3 op src (by assumption)
    · exact a5 op src v hk
  · intro l v hk
    dsimp only at hk
    rw [hl] at hk
    split at hk
    · cases hk; exact h4 l (by assumption)
    · exact a6 l v hk

theorem SEM_loads {α C F : Type} {d : knowledge} {s : wordSem.state α C F}
    (lm : balanced_map.Tree (List Nat) Nat) (key : List Nat) (r : Nat) (h : SEM d s)
    (hl : ∀ k, balanced_map.lookup listCmp k lm =
      if k = key then some r else balanced_map.lookup listCmp k d.loads_mem)
    (h1 : ∀ op a ofs, ¬ is_store op → loadToNumList op a ofs = key →
      ∃ w, get_var r s = some w ∧
        ∀ r, evaluate (.Inst (.Mem op r (.Addr a ofs)), s) = (none, set_var r w s)) :
    SEM {d with loads_mem := lm} s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
  intro op a ofs v hs hk
  dsimp only at hk
  rw [hl] at hk
  split at hk
  · cases hk; exact h1 op a ofs hs (by assumption)
  · exact a8 op a ofs v hs hk

/-! ## parallel moves -/

theorem get_set_vars_mem {α C F : Type} (moves : List (Nat × Nat)) (r p : Nat)
    (x : List (word_loc α)) (s t : wordSem.state α C F) (hm : (r, p) ∈ moves)
    (hd : HOL.ALL_DISTINCT (moves.map Prod.fst))
    (hg : get_vars (moves.map Prod.snd) s = some x) :
    get_var r (set_vars (moves.map Prod.fst) x t) = get_var p s := by
  induction moves generalizing x with
  | nil => simp at hm
  | cons q moves ih =>
    obtain ⟨a, b⟩ := q
    simp only [List.map_cons, get_vars] at hg
    cases h1 : get_var b s with
    | none => simp [h1] at hg
    | some w =>
      cases h2 : get_vars (moves.map Prod.snd) s with
      | none => simp [h1, h2] at hg
      | some ws =>
        simp only [h1, h2, Option.some.injEq] at hg
        subst hg
        simp only [List.map_cons, HOL.ALL_DISTINCT] at hd
        simp only [List.map_cons, set_vars, sptree.alist_insert, get_var, Aux.lookup_insert]
        rcases List.mem_cons.1 hm with e | hm
        · cases e
          simpa [get_var] using h1.symm
        · have hne : r ≠ a := by
            intro e
            exact hd.1 (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
          rw [if_neg hne]
          exact ih ws hm hd.2 h2

theorem list_insert_comm (l : List Nat) (n : Nat) (t : HOL.num_set) :
    sptree.list_insert l (sptree.insert n () t) = sptree.insert n () (sptree.list_insert l t) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [sptree.list_insert]
    by_cases h : a = n
    · subst h; exact ih _
    · rw [Aux.insert_comm () () a n t h]; exact ih _

theorem FILTER_mem {β : Type} (P : β → Prop) (l : List β) (x : β) :
    x ∈ HOL.FILTER P l ↔ x ∈ l ∧ P x := by
  rw [Aux.FILTER_eq]; simp

theorem FILTER_distinct {β γ : Type} (P : β × γ → Prop) (l : List (β × γ))
    (h : HOL.ALL_DISTINCT (l.map Prod.fst)) :
    HOL.ALL_DISTINCT ((HOL.FILTER P l).map Prod.fst) := by
  rw [Aux.ALL_DISTINCT_iff] at *
  rw [Aux.FILTER_eq]
  exact List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) h

theorem ALOOKUP_filter {β γ : Type} (P : β × γ → Prop) (l : List (β × γ)) (x : β) (v : γ)
    (hd : HOL.ALL_DISTINCT (l.map Prod.fst))
    (h : HOL.ALOOKUP (HOL.FILTER P l) x = some v) : HOL.ALOOKUP l x = some v := by
  have hm := ((FILTER_mem P l _).1 (Aux.ALOOKUP_some_mem _ _ _ h)).1
  clear h
  induction l with
  | nil => simp at hm
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, HOL.ALL_DISTINCT] at hd
    rcases List.mem_cons.1 hm with e | hm
    · cases e; simp [HOL.ALOOKUP]
    · have hne : a ≠ x := by
        intro e
        exact hd.1 (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
      simp only [HOL.ALOOKUP, if_neg hne]
      exact ih hd.2 hm

theorem odd_of_not_even {n : Nat} (h : ¬ EVEN n) : ODD n := by
  rw [Aux.EVEN_iff] at h; rw [Aux.ODD_iff]; omega

theorem not_even_of_odd {n : Nat} (h : ODD n) : ¬ EVEN n := by
  rw [Aux.ODD_iff] at h; rw [Aux.EVEN_iff]; omega

/-! ## canonical registers -/

theorem canon_sf {d : knowledge} (hw : WF d) (x : Nat) :
    sptree.lookup (canonicalRegs d x) d.to_canonical = none ∨
      sptree.lookup (canonicalRegs d x) d.to_canonical = some (canonicalRegs d x) := by
  unfold canonicalRegs lookup_any
  cases h : sptree.lookup x d.to_canonical with
  | none => exact Or.inl h
  | some v => exact Or.inr (hw.1 x v h).1

theorem canon'_sf {d : knowledge} (hw : WF d) (r x : Nat)
    (hr : sptree.lookup r d.to_canonical = none) :
    sptree.lookup (canonicalRegs' r d x) d.to_canonical = none ∨
      sptree.lookup (canonicalRegs' r d x) d.to_canonical = some (canonicalRegs' r d x) := by
  by_cases h : canonicalRegs d x = r
  · have e : canonicalRegs' r d x = x := by simp [canonicalRegs', h]
    rw [e]
    cases hx : sptree.lookup x d.to_canonical with
    | none => exact Or.inl rfl
    | some v =>
      have e2 : canonicalRegs d x = v := by simp [canonicalRegs, lookup_any, hx]
      have := (hw.1 x v hx).1
      rw [← e2, h, hr] at this
      cases this
  · have e : canonicalRegs' r d x = canonicalRegs d x := by simp [canonicalRegs', h]
    rw [e]
    exact canon_sf hw x

theorem canon'_ne {d : knowledge} {r x : Nat} (h : x ≠ r) : canonicalRegs' r d x ≠ r := by
  by_cases h' : canonicalRegs d x = r
  · have e : canonicalRegs' r d x = x := by simp [canonicalRegs', h']
    rw [e]; exact h
  · have e : canonicalRegs' r d x = canonicalRegs d x := by simp [canonicalRegs', h']
    rw [e]; exact h'

theorem canon_not_even {d : knowledge} (hw : WF d) {x : Nat} (h : ¬ EVEN x) :
    ¬ EVEN (canonicalRegs d x) := by
  cases hx : sptree.lookup x d.to_canonical with
  | none =>
    have e : canonicalRegs d x = x := by simp [canonicalRegs, lookup_any, hx]
    rw [e]; exact h
  | some v =>
    have e : canonicalRegs d x = v := by simp [canonicalRegs, lookup_any, hx]
    rw [e]; exact not_even_of_odd (hw.1 x v hx).2.2

theorem canon'_not_even {d : knowledge} (hw : WF d) {r x : Nat} (h : ¬ EVEN x) :
    ¬ EVEN (canonicalRegs' r d x) := by
  by_cases h' : canonicalRegs d x = r
  · have e : canonicalRegs' r d x = x := by simp [canonicalRegs', h']
    rw [e]; exact h
  · have e : canonicalRegs' r d x = canonicalRegs d x := by simp [canonicalRegs', h']
    rw [e]; exact canon_not_even hw h

theorem arith_reads_sf {d : knowledge} (hw : WF d) (a : arith)
    (hc : can_mem_arith (canonicalArith d a))
    (hr : sptree.lookup (firstRegOfArith a) d.to_canonical = none) :
    HOL.EVERY (fun w => sptree.lookup w d.to_canonical = none ∨
      sptree.lookup w d.to_canonical = some w) (arithReads (canonicalArith d a)) := by
  cases a with
  | Binop op r1 r2 ri =>
    cases ri with
    | Reg r3 => exact ⟨canon'_sf hw r1 r2 hr, canon'_sf hw r1 r3 hr, trivial⟩
    | Imm i => exact ⟨canon'_sf hw r1 r2 hr, trivial⟩
  | Shift op r1 r2 ri =>
    cases ri with
    | Reg r3 => exact ⟨canon'_sf hw r1 r2 hr, canon'_sf hw r1 r3 hr, trivial⟩
    | Imm i => exact ⟨canon'_sf hw r1 r2 hr, trivial⟩
  | Div r1 r2 r3 => exact ⟨canon_sf hw r2, canon_sf hw r3, trivial⟩
  | _ => exact False.elim hc

theorem arith_reads_not_even {a : arith} (hc : can_mem_arith a) {w : Nat} (hw : w ∈ arithReads a) :
    ¬ EVEN w := by
  apply not_even_of_odd
  cases a with
  | Binop op r1 r2 ri =>
    cases ri with
    | Reg r3 => simp [arithReads] at hw; rcases hw with rfl | rfl; exact hc.1; exact hc.2
    | Imm i => simp [arithReads] at hw; subst hw; exact hc
  | Shift op r1 r2 ri =>
    cases ri with
    | Reg r3 => exact False.elim hc
    | Imm i => simp [arithReads] at hw; subst hw; exact hc
  | Div r1 r2 r3 => simp [arithReads] at hw; rcases hw with rfl | rfl; exact hc.1; exact hc.2
  | _ => exact False.elim hc

/-! ## merging and reinserting -/

theorem inter_some {β : Type} {a b : HOL.num_map β} {k : Nat} {v : β} :
    sptree.lookup k (sptree.inter_eq a b) = some v ↔
      sptree.lookup k a = some v ∧ sptree.lookup k b = some v := by
  rw [Aux.M12PartF.lookup_inter_eq]
  simp [Option.filter_eq_some_iff]

theorem WF_reinsert {d : knowledge} (h : WF d) {v : Nat} (hv : ODD v) :
    WF {d with to_canonical := sptree.insert v (lookup_any v d.to_canonical v) d.to_canonical} := by
  cases hl : sptree.lookup v d.to_canonical with
  | none =>
    have e : lookup_any v d.to_canonical v = v := by simp [lookup_any, hl]
    rw [e]
    exact WF_canon h hl (Aux.lookup_insert_same _ _ _) hv hv
  | some w =>
    have e : lookup_any v d.to_canonical v = w := by simp [lookup_any, hl]
    rw [e]
    have hs : ∀ r, sptree.lookup r (sptree.insert v w d.to_canonical) =
        sptree.lookup r d.to_canonical := by
      intro r
      rw [Aux.lookup_insert]
      split
      · rename_i e; rw [e, hl]
      · rfl
    refine WF_maps _ d.to_latest h ?_ ?_ ?_
    · intro r x hx
      rw [hs] at hx ⊢
      exact h.1 r x hx
    · intro r x hx
      exact ⟨domain_mono (h.2.1 r x hx).1, domain_mono (h.2.1 r x hx).2⟩
    · intro x hx; rw [hs]; exact hx

end Aux.M13PartF
