import CakeML.Aux.M20PartF.Move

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

structure Ready (s : state α β γ) (a i pa : word α) : Prop where
  h0 : IN 0 (FDOM s.regs)
  h1 : IN 1 (FDOM s.regs)
  h2 : IN 2 (FDOM s.regs)
  h3 : get_var 3 s = some (Word pa)
  h4 : get_var 4 s = some (Word i)
  h5 : IN 5 (FDOM s.regs)
  h6 : IN 6 (FDOM s.regs)
  h7 : IN 7 (FDOM s.regs)
  h8 : get_var 8 s = some (Word a)

structure Heap (s : state α β γ) (old ib pb : word α) (m : word α → word_loc α)
    (dm : HOL.set (word α)) : Prop where
  curr : FLOOKUP s.store CurrHeap = some (Word old)
  use : s.use_store = true
  mem : s.memory = m
  dom : s.mdomain = dm
  h0 : IN (Temp (n2w 0)) (FDOM s.store)
  h1 : IN (Temp (n2w 1)) (FDOM s.store)
  h2 : FLOOKUP s.store (Temp (n2w 2)) = some (Word pb)
  h3 : FLOOKUP s.store (Temp (n2w 3)) = some (Word ib)

structure Young (s : state α β γ) (old gs rs : word α) (m : word α → word_loc α)
    (dm : HOL.set (word α)) : Prop where
  curr : FLOOKUP s.store CurrHeap = some (Word old)
  use : s.use_store = true
  mem : s.memory = m
  dom : s.mdomain = dm
  h0 : FLOOKUP s.store (Temp (n2w 0)) = some (Word gs)
  h1 : FLOOKUP s.store (Temp (n2w 1)) = some (Word rs)

theorem ready_adv {s : state α β γ} {a i pa : word α} (hr : Ready s a i pa) (l x : word α) :
    Ready (adv s l x) x i pa ∧ get_var 7 (adv s l x) = some (Word l) := by
  have hlookup (j : Nat) (h : j < 7) : FLOOKUP (adv s l x).regs j = FLOOKUP s.regs j := by
    simp [adv,set_var,lookup_update,show j ≠ 8 by omega,show j ≠ 7 by omega]
  have hkeep (j : Nat) (h : j < 7) (hd : IN j (FDOM s.regs)) : IN j (FDOM (adv s l x).regs) := by
    obtain ⟨v,hv⟩ := in_dom hd
    exact dom_of ((hlookup j h).trans hv)
  have h7 : get_var 7 (adv s l x) = some (Word l) := by simp [adv,set_var,get_var,lookup_update]
  exact ⟨⟨hkeep 0 (by decide) hr.h0,hkeep 1 (by decide) hr.h1,hkeep 2 (by decide) hr.h2,
    (hlookup 3 (by decide)).trans hr.h3,(hlookup 4 (by decide)).trans hr.h4,
    hkeep 5 (by decide) hr.h5,hkeep 6 (by decide) hr.h6,dom_of h7,
    by simp [adv,set_var,get_var,lookup_update]⟩,h7⟩

theorem ready_out {s : state α β γ} {a i pa : word α} {r0 r1 r2 r5 r6 r7}
    (h : s.regs = regs9 s.regs r0 r1 r2 (Word pa) (Word i) r5 r6 r7 (Word a)) :
    Ready s a i pa := by
  refine ⟨dom_of (v := r0) ?_,dom_of (v := r1) ?_,dom_of (v := r2) ?_,?_,?_,
    dom_of (v := r5) ?_,dom_of (v := r6) ?_,dom_of (v := r7) ?_,?_⟩
  all_goals
    try unfold get_var
    rw [h]
    simp [regs9,FUPDATE_LIST,lookup_update]

theorem ready_of {s : state α β γ} {a i pa : word α} {r0 r1 r2 r5 r6 r7 r}
    (h : s.regs = regs9 r r0 r1 r2 (Word pa) (Word i) r5 r6 r7 (Word a)) :
    Ready s a i pa :=
  ready_out (r0 := r0) (r1 := r1) (r2 := r2) (r5 := r5) (r6 := r6) (r7 := r7)
    (by rw [h,regs9_over])

theorem heap_of {s t : state α β γ} {old ib pb ib' pb' : word α} {m m' dm t0 t1}
    (h : Heap s old ib pb m dm) (hu : t.use_store = s.use_store) (hd : t.mdomain = s.mdomain)
    (hm : t.memory = m') (hs : t.store = temps4 s.store t0 t1 (Word pb') (Word ib')) :
    Heap t old ib' pb' m' dm := by
  refine ⟨?_,hu.trans h.use,hm,hd.trans h.dom,dom_of (v := t0) ?_,dom_of (v := t1) ?_,?_,?_⟩
  all_goals simp [hs,temps4,FUPDATE_LIST,lookup_update,h.curr,n2w,
    ← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]


def FullLists (α β γ : Type) (aw : arch_width) (conf : config) (old : word α) (dm : HOL.set (word α)) :=
  ∀ (s : state α β γ) (a l i pa ib pb a' i' pa' ib' pb' : word α) (m m' : word α → word_loc α),
    word_gen_gc_move_list conf (a,l,i,pa,ib,pb,old,m,dm) = (a',i',pa',ib',pb',m',True) →
    Heap s old ib pb m dm → Ready s a i pa → get_var 7 s = some (Word l) →
    ∃ r0 r1 r2 r5 r6 t0 t1, Run (word_gen_gc_move_list_code aw conf) s
      {s with
        regs := regs9 s.regs r0 r1 r2 (Word pa') (Word i') r5 r6 (Word (n2w 0)) (Word a'),
        store := temps4 s.store t0 t1 (Word pb') (Word ib'), memory := m'}

def FullDone (aw : arch_width) (conf : config) (s : state α β γ) (i' pa' ib' pb' : word α)
    (m' : word α → word_loc α) :=
  ∃ r0 r1 r2 r5 r6 r7 t0 t1,
    Run (While .NotEqual 3 (.Reg 8) (walk aw conf (word_gen_gc_move_list_code aw conf))) s
      {s with
        regs := regs9 s.regs r0 r1 r2 (Word pa') (Word i') r5 r6 r7 (Word pa'),
        store := temps4 s.store t0 t1 (Word pb') (Word ib'), memory := m'}

theorem FullScan (aw : arch_width) (s : state α β γ) 
    (i' pa' ib' pb' : word α) (m' : word α → word_loc α)
    (ha : arch_width_bits aw = dimindex α) (hn : conf.len_size ≠ 0)
    (hm : ∀ w : word α, word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word)
    (lists : FullLists α β γ aw conf old dm)
    (hh : Heap s old ib pb m dm) (hr : Ready s a i pa)
    (he : word_gen_gc_move_data conf k (a,i,pa,ib,pb,old,m,dm) = (i',pa',ib',pb',m',True)) :
    FullDone aw conf s i' pa' ib' pb' m' := by
  induction k generalizing a i pa ib pb m s with
  | zero =>
    rw [data_zero] at he
    split at he <;> try simp at he
    all_goals
      rename_i h
      subst a
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
      obtain ⟨x0,h0⟩ := in_dom hr.h0
      obtain ⟨x1,h1⟩ := in_dom hr.h1
      obtain ⟨x2,h2⟩ := in_dom hr.h2
      obtain ⟨x5,h5⟩ := in_dom hr.h5
      obtain ⟨x6,h6⟩ := in_dom hr.h6
      obtain ⟨x7,h7⟩ := in_dom hr.h7
      obtain ⟨y0,h0'⟩ := in_dom hh.h0
      obtain ⟨y1,h1'⟩ := in_dom hh.h1
      refine ⟨x0,x1,x2,x5,x6,x7,y0,y1,?_⟩
      rw [regs9_id h0 h1 h2 hr.h3 hr.h4 h5 h6 h7 hr.h8,temps4_id h0' h1' hh.h2 hh.h3,← hh.mem]
      exact loop_stop hr.h3 hr.h8 (by simp [wordSem.word_cmp])
  | succ k ih =>
    rw [data_eq] at he
    by_cases h : a = pa
    · rw [if_pos h] at he
      apply ih a i pa ib pb m s hh hr
      cases k <;> rw [show word_gen_gc_move_data conf _ _ = _ from by first | apply data_zero | apply data_eq, if_pos h]
      all_goals exact he
    rw [if_neg h] at he
    have hc : wordSem.word_cmp .NotEqual (Word pa) (Word a) = some True := by
      simp [wordSem.word_cmp,Ne.symm h]
    cases hx : m a with
    | Loc l r =>
      rw [hx] at he
      simp only [wordSem.isWord,and_false,false_and] at he
      split at he <;> repeat' split at he
      all_goals simp at he
    | Word x =>
      rw [hx] at he
      simp only [wordSem.theWord,wordSem.isWord,and_true] at he
      have hmem := (congrFun hh.mem a).trans hx
      by_cases hb : word_bit 2 x
      · rw [if_pos hb] at he
        let d := (word_gcFunctions.decode_length conf x + 1) * bytes_in_word
        generalize hrec : word_gen_gc_move_data conf k _ = res at he
        obtain ⟨i₂,pa₂,ib₂,pb₂,m₂,c₂⟩ := res
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
        obtain ⟨rfl,rfl,rfl,rfl,rfl,hd,hc₂⟩ := he
        rw [eq_true hc₂] at hrec
        have hbody := walk_bit conf a aw s (word_gen_gc_move_list_code aw conf) x ha hn hr.h8
          (by rw [hh.dom]; exact hd) hmem hm hb
        have hh' : Heap (adv s d (a+d)) old ib pb m dm :=
          ⟨hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3⟩
        obtain ⟨r0,r1,r2,r5,r6,r7,t0,t1,hrest⟩ :=
          ih (a+d) i pa ib pb m _ hh' (ready_adv hr d (a+d)).1 hrec
        refine ⟨r0,r1,r2,r5,r6,r7,t0,t1,?_⟩
        rw [regs9_adv] at hrest
        exact loop_step hr.h3 hr.h8 hc hbody hrest
      · rw [if_neg hb] at he
        generalize hlist : word_gen_gc_move_list conf _ = res at he
        obtain ⟨a₂,i₂,pa₂,ib₂,pb₂,m₂,c₂⟩ := res
        simp only at he
        generalize hrec : word_gen_gc_move_data conf k _ = out at he
        obtain ⟨i₃,pa₃,ib₃,pb₃,m₃,c₃⟩ := out
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
        obtain ⟨rfl,rfl,rfl,rfl,rfl,hd,hc₂,hc₃⟩ := he
        rw [eq_true hc₂] at hlist
        rw [eq_true hc₃] at hrec
        let l := word_gcFunctions.decode_length conf x
        let u := adv s l (a + bytes_in_word)
        have hu : Heap u old ib pb m dm :=
          ⟨hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1,hh.h2,hh.h3⟩
        obtain ⟨ru,hl⟩ := ready_adv hr l (a+bytes_in_word)
        obtain ⟨x0,x1,x2,x5,x6,y0,y1,hp⟩ := lists u _ _ _ _ _ _ _ _ _ _ _ _ _ hlist hu ru hl
        have hbody := walk_list conf a aw s _ _ x ha hn hr.h8
          (by rw [hh.dom]; exact hd) hmem hb hp
        let v := {u with
          regs := regs9 u.regs x0 x1 x2 (Word pa₂) (Word i₂) x5 x6 (Word (n2w 0)) (Word a₂),
          store := temps4 u.store y0 y1 (Word pb₂) (Word ib₂), memory := m₂}
        have hv : Heap v old ib₂ pb₂ m₂ dm :=
          heap_of hu rfl rfl rfl (t0 := y0) (t1 := y1) rfl
        have rv : Ready v a₂ i₂ pa₂ := ready_of (r := u.regs) (r0 := x0) (r1 := x1) (r2 := x2)
          (r5 := x5) (r6 := x6) (r7 := Word (n2w 0)) rfl
        obtain ⟨r0,r1,r2,r5,r6,r7,t0,t1,hrest⟩ := ih a₂ i₂ pa₂ ib₂ pb₂ m₂ v hv rv hrec
        refine ⟨r0,r1,r2,r5,r6,r7,t0,t1,?_⟩
        have htotal := loop_step hr.h3 hr.h8 hc hbody hrest
        simpa only [v,u,regs9_over,temps4_over,regs9_adv] using htotal


def YoungLists (α β γ : Type) (aw : arch_width) (conf : config) (old gs rs : word α) (dm : HOL.set (word α)) :=
  ∀ (s : state α β γ) (a l i pa a' i' pa' : word α) (m m' : word α → word_loc α),
    word_gen_gc_partial_move_list conf (a,l,i,pa,old,m,dm,gs,rs) = (a',i',pa',m',True) →
    Young s old gs rs m dm → Ready s a i pa → get_var 7 s = some (Word l) →
    ∃ r0 r1 r2 r5 r6, Run (word_gen_gc_partial_move_list_code aw conf) s
      {s with
        regs := regs9 s.regs r0 r1 r2 (Word pa') (Word i') r5 r6 (Word (n2w 0)) (Word a'),
         memory := m'}

def YoungDone (aw : arch_width) (conf : config) (s : state α β γ) (i' pa' : word α)
    (m' : word α → word_loc α) :=
  ∃ r0 r1 r2 r5 r6 r7,
    Run (While .NotEqual 3 (.Reg 8) (walk aw conf (word_gen_gc_partial_move_list_code aw conf))) s
      {s with
        regs := regs9 s.regs r0 r1 r2 (Word pa') (Word i') r5 r6 r7 (Word pa'),
         memory := m'}

theorem YoungScan (aw : arch_width) (s : state α β γ) (gs rs : word α)
    (i' pa' : word α) (m' : word α → word_loc α)
    (ha : arch_width_bits aw = dimindex α) (hn : conf.len_size ≠ 0)
    (hm : ∀ w : word α, word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word)
    (lists : YoungLists α β γ aw conf old gs rs dm)
    (hh : Young s old gs rs m dm) (hr : Ready s a i pa)
    (he : word_gen_gc_partial_move_data conf k (a,i,pa,old,m,dm,gs,rs) = (i',pa',m',True)) :
    YoungDone aw conf s i' pa' m' := by
  induction k generalizing a i pa m s with
  | zero =>
    rw [word_gen_gc_partial_move_data] at he
    split at he <;> try simp at he
    all_goals
      rename_i h
      subst a
      obtain ⟨rfl,rfl,rfl⟩ := he
      obtain ⟨x0,h0⟩ := in_dom hr.h0
      obtain ⟨x1,h1⟩ := in_dom hr.h1
      obtain ⟨x2,h2⟩ := in_dom hr.h2
      obtain ⟨x5,h5⟩ := in_dom hr.h5
      obtain ⟨x6,h6⟩ := in_dom hr.h6
      obtain ⟨x7,h7⟩ := in_dom hr.h7
      
      refine ⟨x0,x1,x2,x5,x6,x7,?_⟩
      rw [regs9_id h0 h1 h2 hr.h3 hr.h4 h5 h6 h7 hr.h8,← hh.mem]
      exact loop_stop hr.h3 hr.h8 (by simp [wordSem.word_cmp])
  | succ k ih =>
    rw [word_gen_gc_partial_move_data] at he
    by_cases h : a = pa
    · rw [if_pos h] at he
      apply ih a i pa m s hh hr
      cases k <;> rw [word_gen_gc_partial_move_data, if_pos h]
      all_goals exact he
    rw [if_neg h] at he
    have hc : wordSem.word_cmp .NotEqual (Word pa) (Word a) = some True := by
      simp [wordSem.word_cmp,Ne.symm h]
    cases hx : m a with
    | Loc l r =>
      rw [hx] at he
      simp only [wordSem.isWord,and_false,false_and] at he
      split at he <;> repeat' split at he
      all_goals simp at he
    | Word x =>
      rw [hx] at he
      simp only [wordSem.theWord,wordSem.isWord,and_true] at he
      have hmem := (congrFun hh.mem a).trans hx
      by_cases hb : word_bit 2 x
      · rw [if_pos hb] at he
        let d := (word_gcFunctions.decode_length conf x + 1) * bytes_in_word
        generalize hrec : word_gen_gc_partial_move_data conf k _ = res at he
        obtain ⟨i₂,pa₂,m₂,c₂⟩ := res
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
        obtain ⟨rfl,rfl,rfl,hd,hc₂⟩ := he
        rw [eq_true hc₂] at hrec
        have hbody := walk_bit conf a aw s (word_gen_gc_partial_move_list_code aw conf) x ha hn hr.h8
          (by rw [hh.dom]; exact hd) hmem hm hb
        have hh' : Young (adv s d (a+d)) old gs rs m dm :=
          ⟨hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1⟩
        obtain ⟨r0,r1,r2,r5,r6,r7,hrest⟩ :=
          ih (a+d) i pa m _ hh' (ready_adv hr d (a+d)).1 hrec
        refine ⟨r0,r1,r2,r5,r6,r7,?_⟩
        rw [regs9_adv] at hrest
        exact loop_step hr.h3 hr.h8 hc hbody hrest
      · rw [if_neg hb] at he
        generalize hlist : word_gen_gc_partial_move_list conf _ = res at he
        obtain ⟨a₂,i₂,pa₂,m₂,c₂⟩ := res
        simp only at he
        generalize hrec : word_gen_gc_partial_move_data conf k _ = out at he
        obtain ⟨i₃,pa₃,m₃,c₃⟩ := out
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
        obtain ⟨rfl,rfl,rfl,hd,hc₂,hc₃⟩ := he
        rw [eq_true hc₂] at hlist
        rw [eq_true hc₃] at hrec
        let l := word_gcFunctions.decode_length conf x
        let u := adv s l (a + bytes_in_word)
        have hu : Young u old gs rs m dm :=
          ⟨hh.curr,hh.use,hh.mem,hh.dom,hh.h0,hh.h1⟩
        obtain ⟨ru,hl⟩ := ready_adv hr l (a+bytes_in_word)
        obtain ⟨x0,x1,x2,x5,x6,hp⟩ := lists u _ _ _ _ _ _ _ _ _ hlist hu ru hl
        have hbody := walk_list conf a aw s _ _ x ha hn hr.h8
          (by rw [hh.dom]; exact hd) hmem hb hp
        let v := {u with
          regs := regs9 u.regs x0 x1 x2 (Word pa₂) (Word i₂) x5 x6 (Word (n2w 0)) (Word a₂),
           memory := m₂}
        have hv : Young v old gs rs m₂ dm :=
          ⟨hh.curr,hh.use,rfl,hh.dom,hh.h0,hh.h1⟩
        have rv : Ready v a₂ i₂ pa₂ := ready_of (r := u.regs) (r0 := x0) (r1 := x1) (r2 := x2)
          (r5 := x5) (r6 := x6) (r7 := Word (n2w 0)) rfl
        obtain ⟨r0,r1,r2,r5,r6,r7,hrest⟩ := ih a₂ i₂ pa₂ m₂ v hv rv hrec
        refine ⟨r0,r1,r2,r5,r6,r7,?_⟩
        have htotal := loop_step hr.h3 hr.h8 hc hbody hrest
        simpa only [v,u,regs9_over,temps4_over,regs9_adv] using htotal

end Aux.M20PartF
