import CakeML.Aux.M13PartE.Inv
import CakeML.Aux.M13PartE.Eval

open Classical
noncomputable section
namespace Aux.M13PartE
open HOL wordLang wordSem word_cse
open asm (inst arith memop)

variable {α C F : Type}

/-- Same body as `word_cseProof.sem_inv`. -/
def Sem (data : knowledge) (s : wordSem.state α C F) : Prop :=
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

/-- States that differ only in an untracked register satisfy the same invariant. -/
theorem semAgree {d : knowledge} {s t : wordSem.state α C F} (n : Nat) (hw : Wf d)
    (hn : sptree.lookup n d.to_canonical = none)
    (hg : ∀ x, x ≠ n → get_var x t = get_var x s) (hs : t.store = s.store)
    (hl : ∀ op r a ofs w, ¬ is_store op → a ≠ n →
      evaluate (.Inst (.Mem op r (.Addr a ofs)), s) = (none, set_var r w s) →
      evaluate (.Inst (.Mem op r (.Addr a ofs)), t) = (none, set_var r w t))
    (h : Sem d s) : Sem d t := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have ne : ∀ {x v}, sptree.lookup x d.to_canonical = some v → x ≠ n := by
    intro x v hx e
    subst x; rw [hn] at hx; cases hx
  have dne : ∀ {x}, sptree.domain d.to_canonical x → x ≠ n := by
    intro x hx
    obtain ⟨v, hv⟩ := (Aux.domain_iff _ _).mp hx
    exact ne hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r v hr
    rw [hg r (ne hr), hg v (ne (w1 r v hr).1)]; exact h1 r v hr
  · intro r v hr
    rw [hg r (dne (w2 r v hr).1), hg v (dne (w2 r v hr).2)]; exact h2 r v hr
  · intro m c v hk
    exact (hg v (ne (w3 _ v hk))).trans (h3 m c v hk)
  · intro a v hk
    obtain ⟨w, hv, he⟩ := h4 a v hk
    refine ⟨w, (hg v (ne (w3 _ v hk))).trans hv, ?_⟩
    refine (arithReadsAgree a s t w (w4 a v hk).2 fun x hx => hg x ?_).mpr he
    exact ne ((everyMem _ _).mp (w4 a v hk).1 x hx)
  · intro op src v hk
    obtain ⟨w, he, hv⟩ := h5 op src v hk
    refine ⟨w, ?_, (hg v (ne (w3 _ v hk))).trans hv⟩
    simpa [word_exp, get_store, hg src (ne (w5 op src v hk)), hs] using he
  · intro l v hk
    exact (hg v (ne (w3 _ v hk))).trans (h6 l v hk)
  · intro x v hk
    obtain ⟨w, he, hv⟩ := h7 x v hk
    exact ⟨w, by rw [hs]; exact he, (hg v (ne (w6 x v hk))).trans hv⟩
  · intro op a ofs v ho hk
    obtain ⟨w, hv, he⟩ := h8 op a ofs v ho hk
    exact ⟨w, (hg v (ne (w9 _ v hk))).trans hv,
      fun r => hl op r a ofs w ho (ne (w10 op a ofs v hk)) (he r)⟩

theorem semMergeL {d e : knowledge} {s : wordSem.state α C F} (hw : Wf d) (h : Sem d s) :
    Sem (merge_data d e) s := by
  obtain ⟨_, _, _, _, _, _, w7, w8, _, _, w11⟩ := hw
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := h
  have hi := fun k v => ((interEq d.instrs_mem e.instrs_mem w8).2 k v).mp
  have hl := fun k v => ((interEq d.loads_mem e.loads_mem w11).2 k v).mp
  exact ⟨fun r v hr => h1 r v ((interLook _ _ _ _).mp hr).1,
    fun r v hr => absurd (hr.symm.trans (Aux.lookup_LN r)) (by simp),
    fun n c v hk => h3 n c v (hi _ _ hk).1, fun a v hk => h4 a v (hi _ _ hk).1,
    fun o x v hk => h5 o x v (hi _ _ hk).1, fun l v hk => h6 l v (hi _ _ hk).1,
    fun x v hk => h7 x v (alookupFilter _ _ x v w7 hk).1,
    fun o a f v ho hk => h8 o a f v ho (hl _ _ hk).1⟩

theorem semMergeR {d e : knowledge} {s : wordSem.state α C F} (hw : Wf d) (h : Sem e s) :
    Sem (merge_data d e) s := by
  obtain ⟨_, _, _, _, _, _, w7, w8, _, _, w11⟩ := hw
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8⟩ := h
  have hi := fun k v => ((interEq d.instrs_mem e.instrs_mem w8).2 k v).mp
  have hl := fun k v => ((interEq d.loads_mem e.loads_mem w11).2 k v).mp
  exact ⟨fun r v hr => h1 r v ((interLook _ _ _ _).mp hr).2,
    fun r v hr => absurd (hr.symm.trans (Aux.lookup_LN r)) (by simp),
    fun n c v hk => h3 n c v (hi _ _ hk).2, fun a v hk => h4 a v (hi _ _ hk).2,
    fun o x v hk => h5 o x v (hi _ _ hk).2, fun l v hk => h6 l v (hi _ _ hk).2,
    fun x v hk => h7 x v (alookupFilter _ _ x v w7 hk).2,
    fun o a f v ho hk => h8 o a f v ho (hl _ _ hk).2⟩

theorem semCanon {d : knowledge} {s : wordSem.state α C F} (h : Sem d s) (x y : Nat)
    (e : get_var x s = get_var y s) :
    Sem {d with to_canonical := sptree.insert x y d.to_canonical} s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, h2, h3, h4, h5, h6, h7, h8⟩
  intro r v hr
  change sptree.lookup r (sptree.insert x y d.to_canonical) = some v at hr
  rw [Aux.lookup_insert] at hr
  split at hr
  · cases hr; subst r; exact e
  · exact h1 r v hr

theorem semGets {d : knowledge} {s : wordSem.state α C F} (h : Sem d s)
    (x : stackLang.store_name) (r : Nat) (w : word_loc α)
    (hs : HOL.FLOOKUP s.store x = some w) (hv : get_var r s = some w) :
    Sem {d with gets_mem := (x, r) :: d.gets_mem} s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
  intro y v hk
  replace hk := (Aux.ALOOKUP_cons x r d.gets_mem y).symm.trans hk
  split at hk
  · rename_i e; cases hk; subst y; exact ⟨w, hs, hv⟩
  · exact h7 y v hk

end Aux.M13PartE
