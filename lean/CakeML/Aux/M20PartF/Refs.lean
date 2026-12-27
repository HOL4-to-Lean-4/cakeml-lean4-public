import CakeML.Aux.M20PartF.Scan

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

open word_gcFunctions
open asm (arch_width arch_width_bits arch_bytes arch_shift)
open backend_common (word_shift)
open data_to_word (config)

variable (conf : config) (k : Nat) (a i pa ib pb old : word α)
    (m : word α → word_loc α) (dm : HOL.set (word α))

theorem replace0 (r : fmap Nat (word_loc α)) (u v b c d e f g h i : word_loc α) :
    FUPDATE (regs9 r u b c d e f g h i) (0,v) = regs9 r v b c d e f g h i := by
  apply Aux.fmap_ext
  intro j
  change FLOOKUP _ j = FLOOKUP _ j
  by_cases he : j = 0 <;> simp [regs9,FUPDATE_LIST,lookup_update,he]

theorem get0 {s : state α β γ} {x : word α}
    (hu : s.use_store = true) (h : FLOOKUP s.store (Temp (n2w 4)) = some (Word x)) :
    Run (Get 0 (Temp 4)) s (set_var 0 (Word x) s) := by
  refine ⟨rfl,0,?_⟩
  change FLOOKUP s.store (Temp 4) = some (Word x) at h
  rw [evaluate]
  simp only [hu,not_true_eq_false,↓reduceIte]
  rw [h]
  simp [set_var,hu]

theorem refsScan (aw : arch_width) (s : state α β γ) (stop a' i' pa' ib' pb' : word α)
    (m' : word α → word_loc α) (ha : arch_width_bits aw = dimindex α) (hn : conf.len_size ≠ 0)
    (lists : FullLists α β γ aw conf old dm)
    (hh : Heap s old ib pb m dm) (hr : Ready s a i pa)
    (h0 : get_var 0 s = some (Word stop))
    (h4 : FLOOKUP s.store (Temp (n2w 4)) = some (Word stop))
    (he : word_gen_gc_move_refs conf k (a,stop,i,pa,ib,pb,old,m,dm) = (a',i',pa',ib',pb',m',True)) :
    ∃ r1 r2 r5 r6 r7 t0 t1,
      Run (word_gen_gc_move_refs_code aw conf) s
        {s with
          regs := regs9 s.regs (Word stop) r1 r2 (Word pa') (Word i') r5 r6 r7 (Word a'),
          store := temps4 s.store t0 t1 (Word pb') (Word ib'), memory := m'} := by
  induction k generalizing a i pa ib pb m s with
  | zero =>
    rw [refs_zero] at he
    split at he <;> simp at he
    rename_i h
    subst a
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨x1,h1⟩ := in_dom hr.h1
    obtain ⟨x2,h2⟩ := in_dom hr.h2
    obtain ⟨x5,h5⟩ := in_dom hr.h5
    obtain ⟨x6,h6⟩ := in_dom hr.h6
    obtain ⟨x7,h7⟩ := in_dom hr.h7
    obtain ⟨y0,h0'⟩ := in_dom hh.h0
    obtain ⟨y1,h1'⟩ := in_dom hh.h1
    refine ⟨x1,x2,x5,x6,x7,y0,y1,?_⟩
    rw [regs9_id h0 h1 h2 hr.h3 hr.h4 h5 h6 h7 hr.h8,temps4_id h0' h1' hh.h2 hh.h3,← hh.mem]
    unfold word_gen_gc_move_refs_code
    exact loop_stop h0 hr.h8 (by simp [wordSem.word_cmp])
  | succ k ih =>
    rw [refs_eq] at he
    by_cases h : a = stop
    · rw [if_pos h] at he
      apply ih a i pa ib pb m s hh hr h0 h4
      cases k
      · rwa [refs_zero, if_pos h]
      · rwa [refs_eq, if_pos h]
    rw [if_neg h] at he
    have hc : wordSem.word_cmp .NotEqual (Word stop) (Word a) = some True := by
      simp [wordSem.word_cmp,Ne.symm h]
    cases hx : m a with
    | Loc l r =>
      rw [hx] at he
      repeat' split at he
      all_goals simp [wordSem.isWord] at he
    | Word x =>
      rw [hx] at he
      simp only [wordSem.theWord,wordSem.isWord,and_true] at he
      have hmem := (congrFun hh.mem a).trans hx
      generalize hlist : word_gen_gc_move_list conf _ = res at he
      obtain ⟨a₂,i₂,pa₂,ib₂,pb₂,m₂,c₂⟩ := res
      simp only at he
      generalize hrec : word_gen_gc_move_refs conf k _ = out at he
      obtain ⟨a₃,i₃,pa₃,ib₃,pb₃,m₃,c₃⟩ := out
      simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hd,hc₂,hc₃⟩ := he
      rw [eq_true hc₂] at hlist
      rw [eq_true hc₃] at hrec
      let l := word_gcFunctions.decode_length conf x
      let u := adv s l (a + bytes_in_word)
      have hu : Heap u old ib pb m dm :=
        ⟨hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3⟩
      obtain ⟨ru,hl⟩ := ready_adv hr l (a+bytes_in_word)
      obtain ⟨x0,x1,x2,x5,x6,y0,y1,hp⟩ := lists u _ _ _ _ _ _ _ _ _ _ _ _ _ hlist hu ru hl
      let v := {u with
        regs := regs9 u.regs x0 x1 x2 (Word pa₂) (Word i₂) x5 x6 (Word (n2w 0)) (Word a₂),
        store := temps4 u.store y0 y1 (Word pb₂) (Word ib₂), memory := m₂}
      let z := set_var 0 (Word stop) v
      have h4' : FLOOKUP v.store (Temp (n2w 4)) = some (Word stop) := by
        change FLOOKUP (temps4 s.store y0 y1 (Word pb₂) (Word ib₂)) _ = _
        simpa [temps4,FUPDATE_LIST,lookup_update,n2w,← BitVec.toNat_inj,
          Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat] using h4
      have hbody := run_seq (load7 a s x hr.h8 (by rw [hh.dom]; exact hd) hmem)
        (run_seq (shift7 conf aw s x ha hn)
          (run_seq (inc8 a aw s l ha hr.h8) (run_seq hp (get0 hh.use h4'))))
      have hv : Heap z old ib₂ pb₂ m₂ dm := heap_of hu rfl rfl rfl (t0 := y0) (t1 := y1) rfl
      have hz : z.regs = regs9 u.regs (Word stop) x1 x2 (Word pa₂) (Word i₂) x5 x6 (Word (n2w 0)) (Word a₂) :=
        replace0 _ _ _ _ _ _ _ _ _ _ _
      have hz0 : get_var 0 z = some (Word stop) := by simp [get_var,z,set_var,lookup_update]
      obtain ⟨r1,r2,r5,r6,r7,t0,t1,hrest⟩ := ih a₂ i₂ pa₂ ib₂ pb₂ m₂ z hv (ready_of hz) hz0 h4' hrec
      refine ⟨r1,r2,r5,r6,r7,t0,t1,?_⟩
      rw [hz,regs9_over,regs9_adv] at hrest
      have htotal := loop_step h0 hr.h8 hc hbody hrest
      simp only [z,set_var,v,u,temps4_over] at htotal
      exact htotal
end Aux.M20PartF
