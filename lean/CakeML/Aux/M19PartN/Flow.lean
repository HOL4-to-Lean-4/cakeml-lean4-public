import CakeML.Aux.M19PartN.Basic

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

theorem seq (c : config) (s : dataSem.state C F) (d e : dataLang.prog)
    (ih : Correct c A d s) (ih' : ∀ s' : dataSem.state C F, s'.clock ≤ s.clock → Correct c A e s') :
    Correct c A (.Seq d e) s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate,dataSem.evaluateAux_fix_clock] at he
  generalize hd : dataSem.evaluate (d,s) = a at he
  obtain ⟨b,v⟩ := a
  have hb : b ≠ err := by
    rintro rfl
    simp [err] at he
    exact hn he.1.symm
  obtain ⟨z,q,ez,lim,sp,g⟩ := ih n l i j b v t ls hd hb h hp ht
  simp only [comp]
  have ew : wordSem.evaluate (.Seq (comp c n l d).1 (comp c n (comp c n l d).2 e).1,t) =
      if q = none then wordSem.evaluate ((comp c n (comp c n l d).2 e).1,z) else (q,z) := by
    rw [ev_Seq,ez]
  by_cases eb : b = none
  · subst b
    simp only [if_true] at he
    by_cases eq : q = some NotEnoughSpace
    · subst q; rw [if_neg (by simp)] at ew
      exact outLater ew lim (sp rfl) he
    obtain ⟨hr,rfl,pr⟩ := g eq
    rw [if_pos rfl] at ew
    have ck := dataSem.evaluateAux_clock d s
    rw [hd] at ck
    exact rebase ew (evaluate_mk_loc_EQ _ _ _ ez)
      (fun ne a => ne ((eval_NONE_IMP_jump_exc_NONE_EQ _ _ _ ez).mp a))
      (ih' v ck n _ i j r u z ls he hn hr pr (by rw [depth ez]; exact ht))
  · simp only [if_neg eb] at he
    cases he
    have neq : q ≠ none := by
      rintro rfl
      exact goodResult (g (by simp)) eb trivial
    rw [if_neg neq] at ew
    exact ⟨z,q,ew,lim,sp,g⟩

omit [Nonempty A] in
theorem imm (m : Nat) : (i2w (Int.ofNat m) : word A) = n2w m := by
  have h : Num (Int.ofNat m) = m := by
    have e : ∃ k : Nat, if 0 ≤ Int.ofNat m then Int.ofNat m = (k : Int) else Int.ofNat m = -(k : Int) :=
      ⟨m,by simp⟩
    have g := Classical.epsilon_spec e
    rw [if_pos (show 0 ≤ Int.ofNat m from Int.natCast_nonneg m)] at g
    exact Int.ofNat_inj.mp g.symm
  rw [i2w,if_neg (show ¬ Int.ofNat m < 0 from Int.not_lt.mpr (Int.natCast_nonneg m)),h]

theorem branch (c : config) (s : dataSem.state C F) (x : Nat) (d e : dataLang.prog)
    (ih : Correct c A d s) (ih' : Correct c A e s) : Correct c A (.If x d e) s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next a ha =>
    obtain ⟨w,hw⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h ha
    obtain ⟨ne,yes,no⟩ := get_var_isT_OR_isF _ _ _ _ _ _ _ _ _ ⟨h,ha,hw⟩
    have two : (i2w 2 : word A) = n2w 2 := imm 2
    simp only [comp]
    split at he
    · next b =>
      rw [yes b] at hw
      apply same _ (ih n l i j r u t ls he hn h hp ht)
      rw [ev_If,hw,wordSem.get_var_imm,two]
      simp [wordSem.word_cmp]
    split at he
    · next b =>
      rw [no b] at hw
      have diff : (n2w 0 : word A) ≠ n2w 2 := by
        intro eq; apply ne
        simpa [dimword,n2w] using congrArg BitVec.toNat eq.symm
      apply same _ (ih' n (comp c n l d).2 i j r u t ls he hn h hp ht)
      rw [ev_If,hw,wordSem.get_var_imm,two]
      simp [wordSem.word_cmp,diff]
    · cases he; exact (hn rfl).elim

def AssignSpec (c : config) (A C F : Type) [Nonempty A] [Nonempty C] [Nonempty F] :=
  ∀ i j (s : dataSem.state C F) (t : wordSem.state A C F) ls op names x args vs v u n l d,
    state_rel c i j s t none ls ∧ ptr_eq_link c s t ∧
    ¬dataLang.op_requires_names op = (names = none) ∧ dataSem.cut_state_opt names s = some x ∧
    dataSem.get_vars args s.locals = some vs ∧ t.termdep > 1 ∧ dataSem.do_app op vs x = Rval (v,u) →
    ∃ q z, wordSem.evaluate ((data_to_word.assign c n l d op args names).1,t) = (q,z) ∧
      (q = some NotEnoughSpace → z.ffi = t.ffi ∧ option_le z.stack_max u.stack_max ∧
        (GC c → ¬u.safe_for_space)) ∧
      (q ≠ some NotEnoughSpace → state_rel c i j (dataSem.set_var d v u) z none ls ∧ q = none ∧ ptr_eq_link c u z)

omit [Nonempty C] [Nonempty F] in
theorem cutProps {names} (e : dataSem.cut_state_opt names s = some u) :
    u.ffi = s.ffi ∧ u.stack_max = s.stack_max := by
  cases names with
  | none => cases Option.some.inj e; exact ⟨rfl,rfl⟩
  | some ns =>
    simp only [dataSem.cut_state_opt,dataSem.cut_state] at e
    split at e <;> cases e
    exact ⟨rfl,rfl⟩

theorem assign (c : config) (s : dataSem.state C F) (d : Nat) (op : closLang.op)
    (args : List Nat) (names : Option (spt Unit)) (a : AssignSpec c A C F) :
    Correct c A (.Assign d op args names) s := by
  intro n l i j r u t ls he hn h hp ht
  have ev := dataProps.evaluate_io_events_mono _ _ _ _ he
  rw [dataSem.evaluate] at he
  simp only [comp]
  split at he
  · cases he; exact (hn rfl).elim
  next en =>
    have ok : ¬dataLang.op_requires_names op = (names = none) := by
      cases names <;> simpa [IS_NONE] using en
    split at he
    · cases he; exact (hn rfl).elim
    next vs eg =>
      split at he
      · cases he; exact (hn rfl).elim
      next x ec =>
        split at he
        · next y v ea =>
          cases he
          obtain ⟨q,z,ez,sp,g⟩ := a i j s t ls op names x args vs y v n l d ⟨h,hp,ok,ec,eg,ht,ea⟩
          by_cases eq : q = some NotEnoughSpace
          · subst q
            obtain ⟨f,b,sf⟩ := sp rfl
            refine outSim ez b ⟨?_,fun gc hs => sf gc hs.2⟩
            rw [f,h.1]; exact ev
          obtain ⟨hr,rfl,pr⟩ := g eq
          exact doneSim ez hr pr
        · next e ea =>
          cases he
          rcases dataProps.do_app_err _ _ _ _ ea with rfl | ⟨name,f,rfl,rfl⟩
          · exact (hn rfl).elim
          obtain ⟨q,z,ez,le,_,ef,rfl⟩ := data_to_word_assign_miscProof.assign_FFI_final
            c i j s t ls name names x args vs f n l d ⟨h,ok,ec,eg,ht,ea⟩
          obtain ⟨ex,em⟩ := cutProps ec
          apply exactSim ez _ (by simp)
          · exact ⟨rfl,by simpa [dataSem.flush_state,dataSem.install_sfs,ex,h.1] using ef.trans h.1⟩
          · simpa [dataSem.flush_state,dataSem.install_sfs,em] using le

end Aux.M19PartN
