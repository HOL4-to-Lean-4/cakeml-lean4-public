import CakeML.Aux.M12PartA.ColourBridge

/-! Colouring of the machine instructions. -/

set_option pp.maxSteps 150
set_option linter.unusedSimpArgs false
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc

section Domains
variable {β : Type}

theorem domI (k n : Nat) (v : β) (t : HOL.num_map β) :
    sptree.domain (sptree.insert k v t) n ↔ n = k ∨ sptree.domain t n := by
  simp only [Aux.domain_iff,Aux.lookup_insert]
  by_cases h : n = k <;> simp [h]

theorem domD (k n : Nat) (t : HOL.num_map β) :
    sptree.domain (sptree.delete k t) n ↔ sptree.domain t n ∧ n ≠ k := by
  simp only [Aux.domain_iff,Aux.lookup_delete]
  by_cases h : n = k <;> simp [h]

theorem domU (n : Nat) (s t : HOL.num_map β) :
    sptree.domain (sptree.union s t) n ↔ sptree.domain s n ∨ sptree.domain t n := by
  simp only [Aux.domain_iff,Aux.lookup_union]
  cases sptree.lookup n s <;> simp

theorem domLN (n : Nat) : sptree.domain (HOL.LN : HOL.num_map β) n ↔ False := by
  simp only [Aux.domain_iff,Aux.lookup_LN]; simp

theorem domNL (xs : List Nat) (t : HOL.num_set) (n : Nat) :
    sptree.domain (numset_list_insert xs t) n ↔ n ∈ xs ∨ sptree.domain t n := by
  induction xs with
  | nil => simp [numset_list_insert]
  | cons x xs ih => simp only [numset_list_insert,domI,ih,List.mem_cons,or_assoc]

theorem domLI (xs : List Nat) (t : HOL.num_set) (n : Nat) :
    sptree.domain (sptree.list_insert xs t) n ↔ n ∈ xs ∨ sptree.domain t n := by
  induction xs generalizing t with
  | nil => simp [sptree.list_insert]
  | cons x xs ih =>
      simp only [sptree.list_insert,domI,ih,List.mem_cons]
      grind

end Domains

section Locals
variable {α C F : Type}

theorem gv {f : Nat → Nat} {D : HOL.set Nat} {s : state α C F} {L : HOL.num_map (word_loc α)}
    (hr : Rel f D s.locals L) {n : Nat} {v : word_loc α} (hn : D n) (h : get_var n s = some v) :
    get_var (f n) {s with locals := L} = some v := hr n v hn h

theorem gvs {f : Nat → Nat} {D : HOL.set Nat} {s : state α C F} {L : HOL.num_map (word_loc α)}
    (hr : Rel f D s.locals L) {ns : List Nat} {vs : List (word_loc α)}
    (hn : ∀ n ∈ ns, D n) (h : get_vars ns s = some vs) :
    get_vars (ns.map f) {s with locals := L} = some vs := by
  induction ns generalizing vs with
  | nil => simpa [get_vars] using h
  | cons a ns ih =>
      cases ha : get_var a s with
      | none => simp [get_vars,ha] at h
      | some x =>
          cases ht : get_vars ns s with
          | none => simp [get_vars,ha,ht] at h
          | some xs =>
              have h1 := gv hr (hn a (by simp)) ha
              have h2 := ih (fun n hm => hn n (by simp [hm])) ht
              simp only [get_vars,ha,ht] at h
              simp only [List.map_cons,get_vars,h1,h2]
              exact h

/-- Injectivity on a set of registers. -/
abbrev Inj (f : Nat → Nat) (I : HOL.set Nat) : Prop := ∀ a b, I a → I b → f a = f b → a = b

theorem rel_set {f : Nat → Nat} {D I : HOL.set Nat} {s t : HOL.num_map (word_loc α)}
    (hi : Inj f I) (hD : ∀ k, D k → I k) {n : Nat} (hn : I n) (v : word_loc α)
    (h : Rel f (fun k => D k ∧ k ≠ n) s t) :
    Rel f D (sptree.insert n v s) (sptree.insert (f n) v t) := by
  intro k w hk hw
  rw [Aux.lookup_insert] at hw ⊢
  by_cases hkn : k = n
  · subst k
    simpa using hw
  · rw [if_neg hkn] at hw
    rw [if_neg (fun e => hkn (hi k n (hD k hk) hn e))]
    exact h k w ⟨hk,hkn⟩ hw

theorem rel_set2 {f : Nat → Nat} {D I : HOL.set Nat} {s t : HOL.num_map (word_loc α)}
    (hi : Inj f I) (hD : ∀ k, D k → I k) {n m : Nat} (hn : I n) (hm : I m) (v w : word_loc α)
    (h : Rel f (fun k => D k ∧ k ≠ n ∧ k ≠ m) s t) :
    Rel f D (sptree.insert n v (sptree.insert m w s))
      (sptree.insert (f n) v (sptree.insert (f m) w t)) := by
  refine rel_set hi hD hn v (rel_set hi (fun k hk => hD k hk.1) hm w ?_)
  exact h.mono (fun k hk => ⟨hk.1.1,hk.1.2,hk.2⟩)

end Locals

/-- The expression lemma of the theory file, as a hypothesis. -/
def ExpLemma (α C F : Type) : Prop :=
  ∀ (st cst : state α C F) (w : wordLang.exp) (f : Nat → Nat) (res : word_loc α),
    word_exp st w = some res ∧ StEq st cst ∧
      Rel f (sptree.domain (get_live_exp w)) st.locals cst.locals →
    word_exp cst (apply_colour_exp f w) = some res

section Inst
variable {α C F : Type}

theorem we (H : ExpLemma α C F) {f : Nat → Nat} {D : HOL.set Nat} {s : state α C F}
    {L : HOL.num_map (word_loc α)} (hr : Rel f D s.locals L) {e : wordLang.exp} {v : word_loc α}
    (hd : ∀ n, sptree.domain (get_live_exp e) n → D n) (h : word_exp s e = some v) :
    word_exp {s with locals := L} (apply_colour_exp f e) = some v :=
  H s {s with locals := L} e f v
    ⟨h,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      hr.mono hd⟩

/-- Address computations. -/
theorem we_addr (H : ExpLemma α C F) {f : Nat → Nat} {D : HOL.set Nat} {s : state α C F}
    {L : HOL.num_map (word_loc α)} (hr : Rel f D s.locals L) {a : Nat} {i : Int} {v : word_loc α}
    (hd : D a) (h : word_exp s (.Op .Add [.Var a,.Const i]) = some v) :
    word_exp {s with locals := L} (.Op .Add [.Var (f a),.Const i]) = some v := by
  have ht := we H hr (e := .Op .Add [.Var a,.Const i]) (by
    intro n hn
    simp only [get_live_exp,big_union,List.map,FOLDR,List.foldr,domU,domI,domLN] at hn
    grind) h
  simpa only [apply_colour_exp,List.map] using ht

/-- The simulation of one instruction. -/
def InstOK (f : Nat → Nat) (live : HOL.num_set) (i : asm.inst)
    (s : state α C F) (L : HOL.num_map (word_loc α)) : Prop :=
  ∀ s1, inst i s = some s1 → ∃ L', inst (apply_colour_inst f i) {s with locals := L} =
    some {s1 with locals := L'} ∧ Rel f (sptree.domain live) s1.locals L'

theorem inst_arith (H : ExpLemma α C F) {f : Nat → Nat} {live : HOL.num_set} {bits : Nat}
    {ar : asm.arith} {s : state α C F} {L : HOL.num_map (word_loc α)}
    (hi : Inj f (sptree.domain (sptree.union (get_writes_inst bits (.Arith ar)) live)))
    (hr : Rel f (sptree.domain (get_live_inst bits (.Arith ar) live)) s.locals L) :
    InstOK f live (.Arith ar) s L := by
  intro s1 h
  have hD : ∀ k, sptree.domain live k →
      sptree.domain (sptree.union (get_writes_inst bits (.Arith ar)) live) k :=
    fun k hk => (domU _ _ _).mpr (Or.inr hk)
  cases ar with
  | Binop op r1 r2 ri =>
      simp only [inst,assign,Option.map_eq_some_iff] at h
      obtain ⟨w,hw,rfl⟩ := h
      have hw' := we H hr (by
        intro n hn
        cases ri <;>
          simp only [get_live_exp,big_union,List.map,FOLDR,List.foldr,domU,domI,domLN,
            get_live_inst] at hn ⊢ <;> grind) hw
      refine ⟨sptree.insert (f r1) w L,?_,?_⟩
      · cases ri <;> simp only [apply_colour_exp,List.map] at hw' <;>
          simp only [apply_colour_inst,apply_colour_imm,inst,assign,hw',Option.map_some,set_var]
      · refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) w (hr.mono ?_)
        intro k hk
        cases ri <;> simp only [get_live_inst,domI,domD] <;> grind
  | Shift sh r1 r2 ri =>
      simp only [inst,assign,Option.map_eq_some_iff] at h
      obtain ⟨w,hw,rfl⟩ := h
      have hw' := we H hr (by
        intro n hn
        cases ri <;>
          simp only [get_live_exp,big_union,List.map,FOLDR,List.foldr,domU,domI,domLN,
            get_live_inst] at hn ⊢ <;> grind) hw
      refine ⟨sptree.insert (f r1) w L,?_,?_⟩
      · cases ri <;> simp only [apply_colour_exp] at hw' <;>
          simp only [apply_colour_inst,apply_colour_imm,inst,assign,hw',Option.map_some,set_var]
      · refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) w (hr.mono ?_)
        intro k hk
        cases ri <;> simp only [get_live_inst,domI,domD] <;> grind
  | Div r1 r2 r3 =>
      simp only [inst] at h
      split at h
      next q w hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        split at h
        · cases h
        next hq =>
          cases h
          refine ⟨sptree.insert (f r1) _ L,by
            simp only [apply_colour_inst,inst,hv',hq,if_false,set_var]; rfl,?_⟩
          refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) _ (hr.mono ?_)
          intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | AddCarry r1 r2 r3 r4 =>
      simp only [inst] at h
      split at h
      next l r c hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        cases h
        refine ⟨sptree.insert (f r4) _ (sptree.insert (f r1) _ L),by
          simp only [apply_colour_inst,inst,hv',set_var]; rfl,?_⟩
        refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
          (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | AddOverflow r1 r2 r3 r4 =>
      simp only [inst] at h
      split at h
      next a b hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        cases h
        refine ⟨sptree.insert (f r4) _ (sptree.insert (f r1) _ L),by
          simp only [apply_colour_inst,inst,hv',set_var]; rfl,?_⟩
        refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
          (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | SubOverflow r1 r2 r3 r4 =>
      simp only [inst] at h
      split at h
      next a b hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        cases h
        refine ⟨sptree.insert (f r4) _ (sptree.insert (f r1) _ L),by
          simp only [apply_colour_inst,inst,hv',set_var]; rfl,?_⟩
        refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
          (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | IMul rd ra rb ro =>
      simp only [inst] at h
      split at h
      next a b hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        cases h
        refine ⟨sptree.insert (f ro) _ (sptree.insert (f rd) _ L),by
          simp only [apply_colour_inst,inst,hv',set_var]; rfl,?_⟩
        refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
          (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | LongMul r1 r2 r3 r4 =>
      simp only [inst] at h
      split at h
      next a b hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        cases h
        refine ⟨sptree.insert (f r2) _ (sptree.insert (f r1) _ L),by
          simp only [apply_colour_inst,inst,hv',set_var]; rfl,?_⟩
        refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
          (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | LongDiv r1 r2 r3 r4 r5 =>
      simp only [inst] at h
      split at h
      next a b d hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        split at h
        · cases h
        next hq =>
          cases h
          refine ⟨sptree.insert (f r1) _ (sptree.insert (f r2) _ L),by
            simp only [apply_colour_inst,inst,hv',hq,if_false,set_var]; rfl,?_⟩
          refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
            (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
          intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | IDiv rq rr ra rb =>
      simp only [inst] at h
      split at h
      next a b hv =>
        have hv' := gvs hr (by intro n hn; simp only [get_live_inst,domI,domD]; grind) hv
        simp only [List.map] at hv'
        split at h
        · cases h
        next hz =>
          split at h
          next hq =>
            cases h
            refine ⟨sptree.insert (f rq) _ (sptree.insert (f rr) _ L),by
              simp only [apply_colour_inst,inst,hv',hz,hq,if_false,if_true,set_var]; rfl,?_⟩
            refine rel_set2 hi hD (by simp only [get_writes_inst,domU,domI]; simp)
              (by simp only [get_writes_inst,domU,domI]; simp) _ _ (hr.mono ?_)
            intro k hk; simp only [get_live_inst,domI,domD]; grind
          next => cases h
      next => cases h

theorem inst_mem (H : ExpLemma α C F) {f : Nat → Nat} {live : HOL.num_set} {bits : Nat}
    {m : asm.memop} {r : Nat} {ad : asm.addr} {s : state α C F} {L : HOL.num_map (word_loc α)}
    (hi : Inj f (sptree.domain (sptree.union (get_writes_inst bits (.Mem m r ad)) live)))
    (hr : Rel f (sptree.domain (get_live_inst bits (.Mem m r ad) live)) s.locals L) :
    InstOK f live (.Mem m r ad) s L := by
  intro s1 h
  have hD : ∀ k, sptree.domain live k →
      sptree.domain (sptree.union (get_writes_inst bits (.Mem m r ad)) live) k :=
    fun k hk => (domU _ _ _).mpr (Or.inr hk)
  obtain ⟨a,off⟩ := ad
  cases m with
  | Load16 => simp only [inst] at h; cases h
  | Store16 => simp only [inst] at h; cases h
  | Load =>
      simp only [inst] at h
      split at h
      next w hw =>
        have hw' := we_addr H hr (by simp only [get_live_inst,domI]; simp) hw
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨x,hx,rfl⟩ := h
        have hx' : mem_load w {s with locals := L} = some x := hx
        refine ⟨sptree.insert (f r) x L,by
          simp only [apply_colour_inst,inst,hw',hx',Option.map_some,set_var],?_⟩
        refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | Load8 =>
      simp only [inst] at h
      split at h
      next w hw =>
        have hw' := we_addr H hr (by simp only [get_live_inst,domI]; simp) hw
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨x,hx,rfl⟩ := h
        refine ⟨sptree.insert (f r) (.Word (HOL.w2w x)) L,by
          simp only [apply_colour_inst,inst,hw',hx,Option.map_some,set_var],?_⟩
        refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | Load32 =>
      simp only [inst] at h
      split at h
      next w hw =>
        have hw' := we_addr H hr (by simp only [get_live_inst,domI]; simp) hw
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨x,hx,rfl⟩ := h
        refine ⟨sptree.insert (f r) (.Word (HOL.w2w x)) L,by
          simp only [apply_colour_inst,inst,hw',hx,Option.map_some,set_var],?_⟩
        refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domI,domD]; grind
      next => cases h
  | Store =>
      simp only [inst] at h
      split at h
      next w x hw hx =>
        have hw' := we_addr H hr (by simp only [get_live_inst,domI]; simp) hw
        have hx' := gv hr (by simp only [get_live_inst,domI]; simp) hx
        simp only [mem_store] at h
        split at h
        next hm =>
          cases h
          refine ⟨L,by simp only [apply_colour_inst,inst,hw',hx',mem_store,hm,if_true],hr.mono ?_⟩
          intro k hk; simp only [get_live_inst,domI]; grind
        next => cases h
      next => cases h
  | Store8 =>
      simp only [inst] at h
      split at h
      next w x hw hx =>
        have hw' := we_addr H hr (by simp only [get_live_inst,domI]; simp) hw
        have hx' := gv hr (by simp only [get_live_inst,domI]; simp) hx
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨m,hm,rfl⟩ := h
        refine ⟨L,by simp only [apply_colour_inst,inst,hw',hx',hm,Option.map_some],hr.mono ?_⟩
        intro k hk; simp only [get_live_inst,domI]; grind
      next => cases h
  | Store32 =>
      simp only [inst] at h
      split at h
      next w x hw hx =>
        have hw' := we_addr H hr (by simp only [get_live_inst,domI]; simp) hw
        have hx' := gv hr (by simp only [get_live_inst,domI]; simp) hx
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨m,hm,rfl⟩ := h
        refine ⟨L,by simp only [apply_colour_inst,inst,hw',hx',hm,Option.map_some],hr.mono ?_⟩
        intro k hk; simp only [get_live_inst,domI]; grind
      next => cases h

theorem inst_fp {f : Nat → Nat} {live : HOL.num_set} {bits : Nat} (hb : bits = HOL.dimindex α)
    {fp : asm.fp} {s : state α C F} {L : HOL.num_map (word_loc α)}
    (hi : Inj f (sptree.domain (sptree.union (get_writes_inst bits (.FP fp)) live)))
    (hr : Rel f (sptree.domain (get_live_inst bits (.FP fp) live)) s.locals L) :
    InstOK f live (.FP fp) s L := by
  intro s1 h
  have hD : ∀ k, sptree.domain live k →
      sptree.domain (sptree.union (get_writes_inst bits (.FP fp)) live) k :=
    fun k hk => (domU _ _ _).mpr (Or.inr hk)
  have hfp : ∀ d, get_fp_var d {s with locals := L} = get_fp_var d s := fun _ => rfl
  cases fp with
  | FPLess r d1 d2 | FPLessEqual r d1 d2 | FPEqual r d1 d2 =>
      simp only [inst] at h
      split at h
      next f1 f2 h1 h2 =>
        cases h
        refine ⟨sptree.insert (f r) _ L,by
          simp only [apply_colour_inst,inst,hfp,h1,h2,set_var]; rfl,?_⟩
        refine rel_set hi hD (by simp only [get_writes_inst,domU,domI]; simp) _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,domD]; grind
      next => cases h
  | FPMovToReg r1 r2 d =>
      simp only [inst,Option.map_eq_some_iff] at h
      obtain ⟨v,hv,rfl⟩ := h
      by_cases h64 : HOL.dimindex α = 64
      · refine ⟨sptree.insert (f r1) _ L,by
          simp only [apply_colour_inst,inst,hfp,hv,Option.map_some,h64,if_true,set_var]; rfl,?_⟩
        simp only [h64,if_true,set_var]
        refine rel_set hi hD (by simp only [get_writes_inst,hb,h64,if_true,domU,domI]; simp) _
          (hr.mono ?_)
        intro k hk; simp only [get_live_inst,hb,h64,if_true,domD]; grind
      · refine ⟨sptree.insert (f r2) _ (sptree.insert (f r1) _ L),by
          simp only [apply_colour_inst,inst,hfp,hv,Option.map_some,h64,if_false,set_var]; rfl,?_⟩
        simp only [h64,if_false,set_var]
        refine rel_set2 hi hD (by simp only [get_writes_inst,hb,h64,if_false,domU,domI]; simp)
          (by simp only [get_writes_inst,hb,h64,if_false,domU,domI]; simp) _ _ (hr.mono ?_)
        intro k hk; simp only [get_live_inst,hb,h64,if_false,domD]; grind
  | FPMovFromReg d r1 r2 =>
      simp only [inst] at h
      by_cases h64 : HOL.dimindex α = 64
      · simp only [h64,if_true] at h
        split at h
        next w hw =>
          cases h
          have hw' := gv hr (by simp only [get_live_inst,hb,h64,if_true,domI]; simp) hw
          refine ⟨L,by simp only [apply_colour_inst,inst,h64,if_true,hw',set_fp_var],hr.mono ?_⟩
          intro k hk; simp only [get_live_inst,hb,h64,if_true,domI]; grind
        next => cases h
      · simp only [h64,if_false] at h
        split at h
        next w1 w2 hw1 hw2 =>
          cases h
          have hw1' := gv hr (by simp only [get_live_inst,hb,h64,if_false,domI]; simp) hw1
          have hw2' := gv hr (by simp only [get_live_inst,hb,h64,if_false,domI]; simp) hw2
          refine ⟨L,by simp only [apply_colour_inst,inst,h64,if_false,hw1',hw2',set_fp_var],hr.mono ?_⟩
          intro k hk; simp only [get_live_inst,hb,h64,if_false,domI]; grind
        next => cases h
  | FPToInt d1 d2 =>
      refine ⟨L,?_,?_⟩
      · simp only [inst] at h
        simp only [apply_colour_inst,inst,hfp]
        split at h
        · cases h
        next v hv =>
          split at h
          · cases h
          next i hi' =>
            split at h
            next hw =>
              simp only [hw,if_true]
              split at h
              next h64 => cases h; simp only [h64,if_true]; rfl
              next h64 =>
                simp only [h64,if_false]
                simp only [Option.map_eq_some_iff] at h
                obtain ⟨u,hu,rfl⟩ := h
                simp only [hu,Option.map_some]
                rfl
            next => cases h
      · have hl : s1.locals = s.locals := by
          simp only [inst] at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · split at h
                · cases h; rfl
                · simp only [Option.map_eq_some_iff] at h
                  obtain ⟨u,hu,rfl⟩ := h
                  rfl
              · cases h
        rw [hl]; exact hr
  | FPFromInt d1 d2 =>
      simp only [inst] at h
      by_cases h64 : HOL.dimindex α = 64
      · simp only [h64,if_true,Option.map_eq_some_iff] at h
        obtain ⟨u,hu,rfl⟩ := h
        exact ⟨L,by simp only [apply_colour_inst,inst,hfp,h64,if_true,hu,Option.map_some]; rfl,hr⟩
      · simp only [h64,if_false,Option.map_eq_some_iff] at h
        obtain ⟨u,hu,rfl⟩ := h
        exact ⟨L,by simp only [apply_colour_inst,inst,hfp,h64,if_false,hu,Option.map_some]; rfl,hr⟩
  | FPAbs d1 d2 | FPNeg d1 d2 | FPSqrt d1 d2 | FPMov d1 d2 =>
      simp only [inst,Option.map_eq_some_iff] at h
      obtain ⟨u,hu,rfl⟩ := h
      exact ⟨L,by simp only [apply_colour_inst,inst,hfp,hu,Option.map_some]; rfl,hr⟩
  | FPAdd d1 d2 d3 | FPSub d1 d2 d3 | FPMul d1 d2 d3 | FPDiv d1 d2 d3 =>
      simp only [inst] at h
      split at h
      next f1 f2 h1 h2 =>
        cases h
        exact ⟨L,by simp only [apply_colour_inst,inst,hfp,h1,h2]; rfl,hr⟩
      next => cases h
  | FPFma d1 d2 d3 =>
      simp only [inst] at h
      split at h
      next f1 f2 f3 h1 h2 h3 =>
        cases h
        exact ⟨L,by simp only [apply_colour_inst,inst,hfp,h1,h2,h3]; rfl,hr⟩
      next => cases h

theorem inst_all (H : ExpLemma α C F) {f : Nat → Nat} {live : HOL.num_set} {bits : Nat}
    (hb : bits = HOL.dimindex α)
    {i : asm.inst} {s : state α C F} {L : HOL.num_map (word_loc α)}
    (hi : Inj f (sptree.domain (sptree.union (get_writes_inst bits i) live)))
    (hr : Rel f (sptree.domain (get_live_inst bits i live)) s.locals L) :
    InstOK f live i s L := by
  cases i with
  | Skip =>
      intro s1 h
      simp only [inst] at h
      cases h
      exact ⟨L,by simp only [apply_colour_inst,inst],hr⟩
  | Const r w =>
      intro s1 h
      simp only [inst,assign,word_exp,Option.map_some] at h
      cases h
      refine ⟨sptree.insert (f r) _ L,by
        simp only [apply_colour_inst,inst,assign,word_exp,Option.map_some,set_var]; rfl,?_⟩
      refine rel_set hi (fun k hk => (domU _ _ _).mpr (Or.inr hk))
        (by simp only [get_writes_inst,domU,domI]; simp) _ (hr.mono ?_)
      intro k hk; simp only [get_live_inst,domD]; grind
  | Arith ar => exact inst_arith H hi hr
  | Mem m r ad => exact inst_mem H hi hr
  | FP fp => exact inst_fp hb hi hr

end Inst
end Aux.M12PartA.ColourSim
