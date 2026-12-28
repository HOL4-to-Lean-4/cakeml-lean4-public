import CakeML.Aux.M19PartN.Inspect

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace Exception Word word_loc)
open dataSem (v)
open data_to_word (config comp adjust_var adjust_sets)
open data_to_word_gcProof
open backendProps (option_le)
open sptree (lookup)
open Aux.M12PartC (ev_Seq ev_If evaluate_ck ev_Call_none ev_Call_some)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]
variable {c : config} {s u : dataSem.state C F} {t z : wordSem.state A C F}
  {n l i j : Nat} {ls : List (Nat × Nat)} {r : DR}
  {p : wordLang.prog} {q : Option (wordSem.result A)}

open ast (thunk_mode Evaluated NotEvaluated)
open data_to_word_memoryProof (memory_rel_Thunk_IMP memory_rel_Thunk_inlined)
open dataSem (dest_thunk dest_thunk_ret)

omit [Nonempty C] [Nonempty F] in
theorem destInfo {a x : v} {mode : thunk_mode}
    (h : dest_thunk a s.refs = .IsThunk mode x) :
    ∃ b p, a = v.RefPtr b p ∧ lookup p s.refs = some (bvlSem.Thunk mode x) := by
  cases a <;> simp only [dest_thunk] at h <;> try contradiction
  rename_i b p
  cases el : lookup p s.refs with
  | none => rw [el] at h; contradiction
  | some ref =>
    rw [el] at h
    cases ref <;> try contradiction
    rename_i ev y
    cases ev <;> by_cases hb : b <;> simp [hb] at h
    all_goals obtain ⟨rfl,rfl⟩ := h; exact ⟨_,_,rfl,el⟩

theorem inlineTest (w : word_loc A)
    (h : (∃ i, w = Loc i 0) ∨ ∃ y, w = Word y ∧ ¬fcp_index y 0) :
    wordSem.word_cmp .Test w (Word (i2w 1)) = some True := by
  rw [show (i2w 1 : word A) = n2w 1 from imm 1]
  rcases h with ⟨i,rfl⟩ | ⟨y,rfl,hy⟩
  · simp [wordSem.word_cmp]
  · rw [word_index_0,not_not] at hy
    rw [wordSem.word_cmp,BitVec.and_comm]
    exact congrArg some (eq_true hy)

theorem readRef {w : word A} {src loc ptr : Nat} {ret : Ret} {mode : thunk_mode}
    {bl : Prop} {y : v}
    (tag : TagSpec A) (delay : DelayedSpec A)
    (ih : Smaller c A s) (ht : t.termdep > 1) (hr : state_rel c i j s t none ls) (hp : ptr_eq_link c s t)
    (hw : wordSem.get_var (adjust_var src) t = some (Word w))
    (bit : fcp_index w 0) (ref : lookup ptr s.refs = some (bvlSem.Thunk mode y))
    (m : Roots c s t [(v.RefPtr bl ptr,Word w)])
    (he : forced s ret loc (v.RefPtr bl ptr) y mode = (r,u)) (hn : r ≠ err) :
    Sim c i j ls t (testThunk c n l ret loc src) r u := by
  have gd := goodDim hr
  have raw := memory_rel_Thunk_IMP c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
    bl ptr (Word w) ((joined s.locals t.locals ++ [(the_global s.global,FAPPLY t.store stackLang.Globals)]) ++
      flat s.stack t.stack) mode y ⟨m,ref,gd⟩
  rcases raw with ⟨_,rfl,f⟩ | ⟨w',a,x,ew,_,b3,b2,b4,_,ea,ex,dm,dm',_,b5,m'⟩
  · obtain ⟨my,a,x,ea,ex,dm,h1,h2⟩ := f w ⟨rfl,bit⟩
    have e := readHead hr hw ea ex dm n l ret loc
    have h56 : mask x ≠ n2w 56 := fun h => h2 ((BitVec.and_comm _ _).trans h)
    have h24 : mask x ≠ n2w 24 := fun h => h1 ((BitVec.and_comm _ _).trans h)
    rw [if_neg h56,if_pos h24] at e
    have g : wordSem.get_var (adjust_var src) (headState t a x) = some (Word w) := by
      obtain ⟨_,e1,e3,_⟩ := adjust_var_NEQ src
      simp only [headState,wordSem.set_var,wordSem.get_var,Aux.lookup_insert,if_neg e1,if_neg e3]
      exact hw
    have m0 : Roots c s t [(y,Word w)] := my
    obtain ⟨hm,hj⟩ := jumpSame (z := headState t a x) (t := t) rfl rfl
    exact rebase e hm (fun ne e => ne (hj.mp e)) (immediateSim (headerRel hr a x) hp (headerRoots m0 a x) he hn g)
  · cases ew
    have e := readHead hr hw ea ex dm n l ret loc
    have m0 : Roots c s t [(y,t.memory (word_add a bytes_in_word)),(v.RefPtr bl ptr,Word w)] := m'
    obtain ⟨hm,hj⟩ := jumpSame (z := headState t a x) (t := t) rfl rfl
    cases mode with
    | Evaluated =>
      have h56 : mask x = n2w 56 := (tag x gd).mpr ⟨b2,b3,b4,b5.mpr rfl⟩
      rw [if_pos h56] at e
      have my : Roots c s t [(y,t.memory (word_add a bytes_in_word))] := by
        apply data_to_word_memoryProof.memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ m0
        intro z hz
        simp only [MEM,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
        rcases hz with ((hz | hz) | hz) | hz
        · exact .inl (.inl (.inl (.inl hz)))
        · exact .inl (.inl (.inr hz))
        · exact .inl (.inr hz)
        · exact .inr hz
      exact rebase e hm (fun ne e => ne (hj.mp e))
        (fetchSim (headerRel hr a x) hp (headerRoots my a x) he hn (payloadLoad hr dm'))
    | NotEvaluated =>
      have neg : ¬word_bit 5 x := fun h => by cases b5.mp h
      have h56 : mask x ≠ n2w 56 := fun h => neg (((tag x gd).mp h).2.2.2)
      have h24 : mask x = n2w 24 := (delay x gd).mpr ⟨b2,b3,b4,neg⟩
      rw [if_neg h56,if_neg (not_not.mpr h24)] at e
      exact rebase e hm (fun ne e => ne (hj.mp e)) (delayed ih ht hr hp hw dm' m0 he hn)

theorem force (c : config) (s : dataSem.state C F) (ret : Ret) (loc src : Nat)
    (tag : TagSpec A) (delay : DelayedSpec A) (lc : LocSpec A C F)
    (ih : Smaller c A s) : Correct c A (.Force ret loc src) s := by
  intro n l i j r u t ls he hn h hp ht
  rw [forceProg h]
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next a ha =>
    cases hd : dest_thunk a s.refs with
    | BadRef | NotThunk =>
      rw [hd] at he; cases he; exact (hn rfl).elim
    | IsThunk ev y =>
      rw [hd] at he
      obtain ⟨bl,ptr,rfl,ref⟩ := destInfo hd
      have hf : forced s ret loc (v.RefPtr bl ptr) y ev = (r,u) := by
        cases ev <;> first | exact he | skip
        unfold forced
        dsimp only at he ⊢
        split at he
        · next e => rw [e]; exact he
        next args prog ss e =>
          rw [e]
          rcases ret with _ | ⟨d,ns⟩
          · exact he
          dsimp only at he ⊢
          split at he
          · next h => rw [h]; exact he
          next env hc =>
            rw [hc]
            dsimp only at he ⊢
            split at he
            · next k => rw [if_pos k]; exact he
            next k =>
              rw [if_neg k]
              generalize dataSem.fix_clock _ _ = res at he ⊢
              rcases res with ⟨_ | (vs | e),z⟩ <;> exact he
      obtain ⟨w,hw⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h ha
      have m := collect (ns := [src]) (xs := [v.RefPtr bl ptr]) (ws := [w]) h
        (by simp [dataSem.get_vars,ha]) (by simp [MAP,wordSem.get_vars,hw])
      simp only [ZIP] at m
      by_cases b : ∃ z, w = Word z ∧ fcp_index z 0
      · obtain ⟨z,rfl,bit⟩ := b
        apply same _ (readRef (n := n) (l := l) tag delay ih ht h hp hw bit ref m hf hn)
        have cmp : wordSem.word_cmp .Test (Word z) (Word (i2w 1)) = some False := by
          rw [show (i2w 1 : word A) = n2w 1 from imm 1,wordSem.word_cmp,BitVec.and_comm]
          exact congrArg some (eq_false ((word_index_0 z).mp bit))
        simp only [ev_If,hw,wordSem.get_var_imm,cmp,if_false]
      have inline : (∃ k, w = Loc k 0) ∨ ∃ z, w = Word z ∧ ¬fcp_index z 0 := by
        cases w with
        | Word z => exact .inr ⟨z,rfl,fun e => b ⟨z,rfl,e⟩⟩
        | Loc a d =>
          have e := lc c i j s t none ls src bl ptr a d ⟨h,ha,hw⟩
          exact .inl ⟨a,by rw [e]⟩
      have inl' : (∃ a b, w = Loc a b) ∨ ∃ z, w = Word z ∧ ¬fcp_index z 0 :=
        inline.imp_left fun ⟨k,hk⟩ => ⟨k,0,hk⟩
      obtain ⟨rfl,my⟩ := memory_rel_Thunk_inlined c t.be (THE s.tstamps) s.refs s.space t.store t.memory
        t.mdomain bl ptr w ((joined s.locals t.locals ++ [(the_global s.global,FAPPLY t.store stackLang.Globals)]) ++
          flat s.stack t.stack) ev y ⟨m,inl',ref,goodDim h⟩
      apply same _ (immediateSim h hp my hf hn hw)
      simp only [ev_If,hw,wordSem.get_var_imm,inlineTest w inline,if_true]

/-- Calls and delayed thunks consume a clock tick. Sequencing and branching may
leave the clock unchanged, but recur on strictly smaller programs. -/
theorem correct (c : config) (A : Type) [Nonempty A]
    (assignOk : AssignSpec c A C F) (cut : CutSpec A C F) (size : SizeSpec A)
    (tag : TagSpec A) (delay : DelayedSpec A) (lc : LocSpec A C F)
    (d : dataLang.prog) (s : dataSem.state C F) : Correct c A d s := by
  suffices go : ∀ k, ∀ (s : dataSem.state C F), s.clock = k → ∀ d, Correct c A d s from
    go s.clock s rfl d
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    suffices localGo : ∀ m, ∀ (s : dataSem.state C F), s.clock = k →
        ∀ d : dataLang.prog, sizeOf d = m → Correct c A d s from
      fun s h d => localGo (sizeOf d) s h d rfl
    intro m
    induction m using Nat.strongRecOn with
    | _ m sub =>
      intro s hs d hd
      have small : Smaller c A s := fun p u hu => ih u.clock (by rw [← hs]; exact hu) u rfl p
      have inner (p : dataLang.prog) (lt : sizeOf p < m) (u : dataSem.state C F)
          (le : u.clock ≤ s.clock) : Correct c A p u := by
        rcases Nat.lt_or_eq_of_le le with h | h
        · exact small p u h
        · exact sub _ lt u (h.trans hs) p rfl
      cases d with
      | Skip => exact skip c s
      | Tick => exact tick c s
      | Raise x => exact raise c s x
      | Return ns => exact ret c s ns
      | Move dest src => exact move c s dest src
      | Assign dest op args names => exact assign c s dest op args names assignOk
      | MakeSpace k ns => exact makeSpace c s k ns cut size
      | Seq p q =>
        change 1 + sizeOf p + sizeOf q = m at hd
        exact seq c s p q (inner p (by omega) s (Nat.le_refl _)) (inner q (by omega))
      | If x p q =>
        change 1 + sizeOf x + sizeOf p + sizeOf q = m at hd
        exact branch c s x p q (inner p (by omega) s (Nat.le_refl _)) (inner q (by omega) s (Nat.le_refl _))
      | Force dest loc src => exact force c s dest loc src tag delay lc small
      | Call dest addr args h =>
        rcases dest with _ | ⟨ns,names⟩
        · exact tailCall c s addr args h small
        · exact call c s ns names addr args h small

end Aux.M19PartN
