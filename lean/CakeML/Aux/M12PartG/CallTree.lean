import CakeML.Compiler.Backend.WordDepth
import CakeML.Compiler.Backend.WordBignum

/-! A computable skeleton of `word_depth.call_graph`, used to evaluate the call graph of the
arithmetic stub without unfolding the generated bignum programs. -/

namespace Aux.M12PartG
open word_depth wordLang word_bignum

/-- The part of a word program that matters for its call graph. `bad` marks unsupported programs. -/
inductive Sk where
  | leaf | bad | alloc
  | br : Sk → Sk → Sk
  | tail : Nat → Sk
  | ret : Nat → Sk → Sk

def sbr : Sk → Sk → Sk
  | .leaf, b => b
  | a, .leaf => a
  | a, b => .br a b

def skel : wordLang.prog → Sk
  | .Seq p q => sbr (skel p) (skel q)
  | .If _ _ _ p q => sbr (skel p) (skel q)
  | .MustTerminate p => skel p
  | .Loop _ p _ => skel p
  | .Alloc _ _ => .alloc
  | .Install _ _ _ _ _ _ => .bad
  | .Call none (some d) _ _ => .tail d
  | .Call (some (_, _, r, _, _)) (some d) _ none => .ret d (skel r)
  | .Call _ _ _ _ => .bad
  | _ => .leaf

/-- Decidable equality of call trees. It is only a local instance, so that no other file changes. -/
def decCT : (t u : call_tree) → Decidable (t = u)
  | .Leaf, .Leaf | .Unknown, .Unknown => .isTrue rfl
  | .Const n t, .Const m u =>
      match Nat.decEq n m, decCT t u with
      | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
      | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
      | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .Call n t, .Call m u =>
      match Nat.decEq n m, decCT t u with
      | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
      | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
      | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .Branch t t', .Branch u u' =>
      match decCT t u, decCT t' u' with
      | .isTrue h, .isTrue h' => .isTrue (by rw [h, h'])
      | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
      | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
  | .Leaf, .Unknown | .Leaf, .Const _ _ | .Leaf, .Call _ _ | .Leaf, .Branch _ _
  | .Unknown, .Leaf | .Unknown, .Const _ _ | .Unknown, .Call _ _ | .Unknown, .Branch _ _
  | .Const _ _, .Leaf | .Const _ _, .Unknown | .Const _ _, .Call _ _ | .Const _ _, .Branch _ _
  | .Call _ _, .Leaf | .Call _ _, .Unknown | .Call _ _, .Const _ _ | .Call _ _, .Branch _ _
  | .Branch _ _, .Leaf | .Branch _ _, .Unknown | .Branch _ _, .Const _ _
  | .Branch _ _, .Call _ _ => .isFalse (by intro e; cases e)

attribute [local instance] decCT

def mkB (t u : call_tree) : call_tree :=
  if t = u then t else if t = .Leaf then u else if u = .Leaf then t else
  if t = .Unknown then t else if u = .Unknown then u else .Branch t u

theorem mkB_eq (t u : call_tree) : mk_Branch t u = mkB t u := by
  unfold mk_Branch mkB
  by_cases h1 : t = u
  · simp only [h1, if_true]
  · by_cases h2 : t = .Leaf
    · simp only [h1, h2, if_false, if_true]
    · by_cases h3 : u = .Leaf
      · simp only [h1, h2, h3, if_false, if_true]
      · by_cases h4 : t = .Unknown
        · simp only [h1, h2, h3, h4, if_false, if_true]
        · by_cases h5 : u = .Unknown
          · simp only [h1, h2, h3, h4, h5, if_false, if_true]
          · simp only [h1, h2, h3, h4, h5, if_false]

def lk {α : Type} (d : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k, a) :: l => if k = d then some a else lk d l

def del {α : Type} (d : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | (k, a) :: l => if k = d then del d l else (k, a) :: del d l

theorem lk_del {α : Type} (d e : Nat) (l : List (Nat × α)) (a : α)
    (h : lk e (del d l) = some a) : e ≠ d ∧ lk e l = some a := by
  induction l with
  | nil => simp [del, lk] at h
  | cons x l ih =>
      obtain ⟨k, b⟩ := x
      by_cases hk : k = d
      · simp only [del, hk, if_true] at h
        have := ih h
        refine ⟨this.1, ?_⟩
        have hne : ¬ d = e := fun x => this.1 x.symm
        simp [lk, hk, hne, this.2]
      · simp only [del, hk, if_false, lk] at h
        by_cases he : k = e
        · subst he
          simp only [if_true] at h
          exact ⟨hk, by simp [lk, h]⟩
        · simp only [he, if_false] at h
          have := ih h
          exact ⟨this.1, by simp [lk, he, this.2]⟩

/-- Evaluates the call graph of a skeleton; `none` when out of fuel or unsupported. -/
def cg : Nat → List (Nat × Sk) → Nat → List Nat → Sk → Option call_tree
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, .leaf => some .Leaf
  | _ + 1, _, _, _, .bad => none
  | _ + 1, _, n, _, .alloc => some (.Call n .Leaf)
  | f + 1, l, n, ns, .br a b =>
      match cg f l n ns a, cg f l n ns b with
      | some x, some y => some (mkB x y)
      | _, _ => none
  | f + 1, l, _, ns, .tail d =>
      if d ∈ ns then some .Leaf else
      match lk d l with
      | none => none
      | some b =>
          if ns.length < 2 then
            match cg f l d (d :: ns) b with
            | some x => some (mkB (.Call d .Leaf) x)
            | none => none
          else none
  | f + 1, l, n, ns, .ret d r =>
      match lk d l with
      | none => none
      | some b =>
          match cg f (del d l) d [d] b, cg f l n ns r with
          | some x, some y => some (.Branch (.Call n (.Call d .Leaf)) (mkB (.Call n x) y))
          | _, _ => none

/-- `l` gives the skeletons of some of the programs in `funs`. -/
def Rel {α : Type} (funs : HOL.spt (Nat × wordLang.prog × α)) (l : List (Nat × Sk)) : Prop :=
  ∀ k s, lk k l = some s → ∃ a p md, sptree.lookup k funs = some (a, p, md) ∧ skel p = s

theorem Rel_delete {α : Type} {funs : HOL.spt (Nat × wordLang.prog × α)} {l : List (Nat × Sk)}
    (h : Rel funs l) (d : Nat) : Rel (sptree.delete d funs) (del d l) := by
  intro k s hs
  obtain ⟨hne, hl⟩ := lk_del d k l s hs
  obtain ⟨a, p, md, h1, h2⟩ := h k s hl
  exact ⟨a, p, md, by rw [_root_.Aux.lookup_delete]; simp [hne, h1], h2⟩

theorem mkB_Leaf_left (t : call_tree) : mkB .Leaf t = t := by
  unfold mkB; split <;> simp_all

theorem mkB_Leaf_right (t : call_tree) : mkB t .Leaf = t := by
  unfold mkB; split <;> simp_all

theorem sbr_cases (a b : Sk) :
    (a = .leaf ∧ sbr a b = b) ∨ (b = .leaf ∧ sbr a b = a) ∨ sbr a b = .br a b := by
  cases a <;> cases b <;> simp [sbr]

theorem cg_sound {α : Type} (total : Nat) (ht : 2 ≤ total) (f : Nat)
    (funs : HOL.spt (Nat × wordLang.prog × α)) (l : List (Nat × Sk)) (n : Nat) (ns : List Nat)
    (p : wordLang.prog) (t : call_tree) (hr : Rel funs l) (h : cg f l n ns (skel p) = some t) :
    call_graph funs n ns total p = t := by
  match f with
  | 0 => simp [cg] at h
  | f + 1 =>
    have two : ∀ p1 p2 : wordLang.prog, sizeOf p1 < sizeOf p → sizeOf p2 < sizeOf p →
        skel p = sbr (skel p1) (skel p2) →
        mk_Branch (call_graph funs n ns total p1) (call_graph funs n ns total p2) = t := by
      intro p1 p2 s1 s2 e
      rw [mkB_eq]
      rw [e] at h
      rcases sbr_cases (skel p1) (skel p2) with ⟨e1, e2⟩ | ⟨e1, e2⟩ | e2
      · rw [e2] at h
        rw [cg_sound total ht (f + 1) funs l n ns p2 t hr h,
          cg_sound total ht (f + 1) funs l n ns p1 .Leaf hr (by rw [e1]; rfl), mkB_Leaf_left]
      · rw [e2] at h
        rw [cg_sound total ht (f + 1) funs l n ns p1 t hr h,
          cg_sound total ht (f + 1) funs l n ns p2 .Leaf hr (by rw [e1]; rfl), mkB_Leaf_right]
      · rw [e2] at h
        simp only [cg] at h
        split at h
        · rename_i x y hx hy
          rw [cg_sound total ht f funs l n ns p1 x hr hx,
            cg_sound total ht f funs l n ns p2 y hr hy]
          exact Option.some.inj h
        · cases h
    match p, two with
    | .Seq p q, two =>
        rw [call_graph]
        exact two p q (by simp only [prog.Seq.sizeOf_spec]; omega)
          (by simp only [prog.Seq.sizeOf_spec]; omega) rfl
    | .If _ _ _ p q, two =>
        rw [call_graph]
        exact two p q (by simp only [prog.If.sizeOf_spec]; omega)
          (by simp only [prog.If.sizeOf_spec]; omega) rfl
    | .MustTerminate p, _ =>
        rw [call_graph]
        exact cg_sound total ht (f + 1) funs l n ns p t hr h
    | .Loop _ p _, _ =>
        rw [call_graph]
        exact cg_sound total ht (f + 1) funs l n ns p t hr h
    | .Alloc _ _, _ =>
        rw [call_graph]
        simpa [skel, cg] using h
    | .Install _ _ _ _ _ _, _ => simp [skel, cg] at h
    | .Call none none _ _, _ => simp [skel, cg] at h
    | .Call (some _) none _ _, _ => simp [skel, cg] at h
    | .Call (some _) (some _) _ (some _), _ => simp [skel, cg] at h
    | .Call none (some d) _ hd, _ =>
        rw [call_graph]
        simp only [skel, cg] at h
        by_cases hm : d ∈ ns
        · simpa [hm] using h
        · simp only [hm, if_false] at h
          split at h
          · cases h
          · rename_i b hb
            obtain ⟨a, q, md, h1, h2⟩ := hr d b hb
            split at h
            · rename_i hlen
              split at h
              · rename_i x hx
                subst h2
                have := cg_sound total ht f funs l d (d :: ns) q x hr hx
                have hlt : ns.length < total := by omega
                simp only [hm, false_and, if_false]
                split
                · rename_i e; rw [h1] at e; cases e
                · rename_i e; rw [h1] at e; cases e
                  rw [if_pos hlt, this, mkB_eq]
                  exact Option.some.inj h
              · cases h
            · cases h
    | .Call (some (_, _, r, _, _)) (some d) _ none, _ =>
        rw [call_graph]
        simp only [skel, cg] at h
        split at h
        · cases h
        · rename_i b hb
          obtain ⟨a, q, md, h1, h2⟩ := hr d b hb
          split at h
          · rename_i x y hx hy
            subst h2
            have e1 := cg_sound total ht f _ _ d [d] q x (Rel_delete hr d) hx
            have e2 := cg_sound total ht f funs l n ns r y hr hy
            simp only [reduceCtorEq, and_false, if_false]
            split
            · rename_i e; rw [h1] at e; cases e
            · rename_i e; rw [h1] at e; cases e
              simp only [e1, e2, mkB_eq]
              exact Option.some.inj h
          · cases h
    | .Skip, _ | .Move _ _, _ | .Inst _, _ | .Assign _ _, _ | .Get _ _, _ | .Set _ _, _
    | .Store _ _, _ | .StoreConsts _ _ _ _ _, _ | .Raise _, _ | .Return _ _, _ | .Break _, _
    | .Continue _, _ | .Tick, _ | .OpCurrHeap _ _ _, _ | .LocValue _ _, _
    | .DataBufferWrite _ _, _ | .FFI _ _ _ _ _ _, _ | .ShareInst _ _ _, _
    | .PtrEq _ _ _ _ _, _ =>
        have h' : some call_tree.Leaf = some t := h
        cases h'
        simp only [call_graph]
termination_by (f, sizeOf p)

/-! ### Skeletons of compiled bignum programs -/

/-- A cheap hash of a mini program that ignores expressions. -/
def key : mini → Nat
  | .Skip => 1
  | .Assign n _ => 2 + 32 * n
  | .Delete ns => 3 + 32 * ns.length
  | .Seq p q => (4 + 1009 * key p + 9173 * key q) % 1000000007
  | .Load a b .In1 => 5 + 32 * (a + 64 * b)
  | .Load a b .In2 => 17 + 32 * (a + 64 * b)
  | .Load a b .Out => 18 + 32 * (a + 64 * b)
  | .Store a b => 6 + 32 * (a + 64 * b)
  | .If _ a _ p q => (7 + 32 * a + 7919 * key p + 6857 * key q) % 1000000007
  | .Swap => 8
  | .Add a b c _ _ => 9 + 32 * (a + 64 * (b + 64 * c))
  | .Sub a b c _ _ => 10 + 32 * (a + 64 * (b + 64 * c))
  | .Mul a b c d => 11 + 32 * (a + 64 * (b + 64 * (c + 64 * d)))
  | .Div a b c d _ => 12 + 32 * (a + 64 * (b + 64 * (c + 64 * d)))
  | .Loop _ ns p => (13 + 32 * ns.length + 7307 * key p) % 1000000007
  | .Continue => 14
  | .Rec ns _ => 15 + 32 * ns.length
  | .LoopBody p => (16 + 6007 * key p) % 1000000007

abbrev SCode := Nat × List (Nat × Nat × Sk)

/-- Skeleton version of `word_bignum.compile`. -/
def sc : mini → Nat → SCode → Sk × SCode
  | .Continue, n, cs => (.tail n, cs)
  | .Rec _ _, n, cs => (.ret n .leaf, cs)
  | .Loop _ _ b, _, cs =>
      match lk (key b) cs.2 with
      | some x => (.ret x.1 .leaf, cs)
      | none =>
          let r := sc b cs.1 (cs.1 + 1, cs.2)
          (.ret cs.1 .leaf, (r.2.1, (key b, cs.1, r.1) :: r.2.2))
  | .LoopBody b, n, cs => sc b n cs
  | .Seq p q, n, cs =>
      let a := sc p n cs
      let b := sc q n a.2
      (sbr a.1 b.1, b.2)
  | .If _ _ _ p q, n, cs =>
      let a := sc p n cs
      let b := sc q n a.2
      (sbr a.1 b.1, b.2)
  | .Div _ _ _ _ _, _, cs => (.ret 23 .leaf, cs)
  | _, _, cs => (.leaf, cs)

/-- Every loop body of the program is in `tbl`. -/
def AL (tbl : List mini) : mini → Prop
  | .Loop _ _ b => b ∈ tbl ∧ AL tbl b
  | .LoopBody b => AL tbl b
  | .Seq p q => AL tbl p ∧ AL tbl q
  | .If _ _ _ p q => AL tbl p ∧ AL tbl q
  | _ => True

/-- Relates the code accumulators of `compile` and `sc`. -/
def CRel (tbl : List mini) : List (mini × Nat × wordLang.prog) → List (Nat × Nat × Sk) → Prop
  | [], [] => True
  | (b, k, p) :: l, (h, k', s) :: l' =>
      b ∈ tbl ∧ key b = h ∧ k = k' ∧ skel p = s ∧ CRel tbl l l'
  | _, _ => False

theorem CRel_lookup (tbl : List mini) (inj : ∀ x ∈ tbl, ∀ y ∈ tbl, key x = key y → x = y)
    (b : mini) (hb : b ∈ tbl) :
    ∀ l l', CRel tbl l l' → (HOL.ALOOKUP l b).map (·.1) = (lk (key b) l').map (·.1)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [CRel] at h
  | _ :: _, [], h => by simp [CRel] at h
  | (c, k, p) :: l, (h, k', s) :: l', hr => by
      obtain ⟨h1, h2, h3, _, h5⟩ := hr
      have ih := CRel_lookup tbl inj b hb l l' h5
      by_cases e : c = b
      · subst e; subst h2; subst h3
        simp [HOL.ALOOKUP, lk]
      · have : ¬ h = key b := fun x => e (inj c h1 b hb (h2.trans x))
        simp only [HOL.ALOOKUP, lk, e, this, if_false]
        exact ih

theorem sbr_leaf (a : Sk) : sbr a .leaf = a := by cases a <;> rfl

theorem skel_SaveRegs (l : List Nat) : skel (SaveRegs l) = .leaf := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [SaveRegs, skel, ih, sbr]

theorem skel_LoadRegs (l : List Nat) (p : wordLang.prog) : skel (LoadRegs l p) = skel p := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [LoadRegs, skel, ih, sbr]

theorem sc_sound (tbl : List mini) (inj : ∀ x ∈ tbl, ∀ y ∈ tbl, key x = key y → x = y)
    (bits : Nat) (m : mini) : ∀ (n l i : Nat) (cs : Nat × List (mini × Nat × wordLang.prog))
      (cs' : SCode), AL tbl m → cs.1 = cs'.1 → CRel tbl cs.2 cs'.2 →
      skel (compile bits n l i cs m).1 = (sc m n cs').1 ∧
      (compile bits n l i cs m).2.2.2.1 = (sc m n cs').2.1 ∧
      CRel tbl (compile bits n l i cs m).2.2.2.2 (sc m n cs').2.2 := by
  induction m with
  | Skip | Assign _ _ | Delete _ | Load _ _ _ | Store _ _ | Swap | Mul _ _ _ _ =>
      intro n l i cs cs' _ h1 h2
      refine ⟨?_, h1, h2⟩
      simp [compile, sc, skel, sbr, SeqTemp, SeqIndex]
  | Add _ _ _ a b | Sub _ _ _ a b =>
      intro n l i cs cs' _ h1 h2
      refine ⟨?_, h1, h2⟩
      cases a <;> cases b <;>
        simp [compile, sc, skel, sbr, SeqTemp, SeqTempImm, SeqTempImmNot]
  | Div _ _ _ _ _ =>
      intro n l i cs cs' _ h1 h2
      refine ⟨?_, h1, h2⟩
      simp [compile, sc, skel, sbr, SeqTemp, DivCode, div_location]
  | Continue =>
      intro n l i cs cs' _ h1 h2
      exact ⟨by simp [compile, sc, skel], h1, h2⟩
  | Rec _ _ =>
      intro n l i cs cs' _ h1 h2
      exact ⟨by simp [compile, sc, skel, skel_LoadRegs, skel_SaveRegs], h1, h2⟩
  | LoopBody b ih =>
      intro n l i cs cs' ha h1 h2
      exact ih n l i cs cs' ha h1 h2
  | Seq p q ihp ihq =>
      intro n l i cs cs' ha h1 h2
      have a := ihp n l i cs cs' ha.1 h1 h2
      have b := ihq n (compile bits n l i cs p).2.1 (compile bits n l i cs p).2.2.1
        (compile bits n l i cs p).2.2.2 (sc p n cs').2 ha.2 a.2.1 a.2.2
      refine ⟨?_, b.2.1, b.2.2⟩
      simp only [compile, sc, skel, a.1, b.1]
  | If t r ri p q ihp ihq =>
      intro n l i cs cs' ha h1 h2
      have a := ihp n l i cs cs' ha.1 h1 h2
      have b := ihq n (compile bits n l i cs p).2.1 (compile bits n l i cs p).2.2.1
        (compile bits n l i cs p).2.2.2 (sc p n cs').2 ha.2 a.2.1 a.2.2
      cases ri with
      | Reg _ =>
          refine ⟨?_, b.2.1, b.2.2⟩
          simp only [compile, sc, skel, SeqTemp, sbr, a.1, b.1]
      | Imm _ =>
          refine ⟨?_, b.2.1, b.2.2⟩
          simp only [compile, sc, skel, SeqTemp, sbr, a.1, b.1]
  | Loop c ns b ih =>
      intro n l i cs cs' ha h1 h2
      have hl := CRel_lookup tbl inj b ha.1 cs.2 cs'.2 h2
      cases e1 : HOL.ALOOKUP cs.2 b with
      | none =>
          cases e2 : lk (key b) cs'.2 with
          | some _ => simp [e1, e2] at hl
          | none =>
              have a := ih cs.1 2 1 (code_acc_next cs) (cs'.1 + 1, cs'.2) ha.2
                (by simp [code_acc_next, h1]) h2
              rw [h1] at a
              simp only [compile, has_compiled, e1, sc, e2, skel, install, h1]
              exact ⟨trivial, a.2.1, ha.1, rfl, rfl, a.1, a.2.2⟩
      | some x =>
          cases e2 : lk (key b) cs'.2 with
          | none => simp [e1, e2] at hl
          | some y =>
              simp [e1, e2] at hl
              obtain ⟨x1, x2⟩ := x
              simp only [compile, has_compiled, e1, sc, e2, skel]
              exact ⟨by simp at hl; rw [hl], h1, h2⟩

end Aux.M12PartG
