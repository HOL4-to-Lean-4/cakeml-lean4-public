import CakeML.Aux.M20PartF.Loop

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

structure Scratch (α : Type) where
  r0 : word_loc α
  r5 : word_loc α
  r6 : word_loc α
  t0 : word_loc α
  t1 : word_loc α
  t5 : word_loc α
  t6 : word_loc α

def temps7 (r : fmap store_name (word_loc α)) (u v w x y z t : word_loc α) :=
  FUPDATE_LIST r [(Temp (n2w 0),u),(Temp (n2w 1),v),(Temp (n2w 2),w),(Temp (n2w 3),x),
    (Temp (n2w 4),y),(Temp (n2w 5),z),(Temp (n2w 6),t)]

def box (s : state α β γ) (a i pa ib pb stop flag : word α)
    (m : word α → word_loc α) (u : Scratch α) :=
  {s with
    memory := m,
    regs := regs9 s.regs u.r0 (Word stop) (Word pb) (Word pa) (Word i) u.r5 u.r6 (Word flag) (Word a),
    store := temps7 s.store u.t0 u.t1 (Word pb) (Word ib) (Word stop) u.t5 u.t6}

variable (s : state α β γ) (stop flag : word α) (u : Scratch α)

theorem boxed (hc : FLOOKUP s.store CurrHeap = some (Word old)) (hu : s.use_store = true)
    (hd : s.mdomain = dm) :
    let v := box s a i pa ib pb stop flag m u
    Heap v old ib pb m dm ∧ Ready v a i pa ∧
    get_var 1 v = some (Word stop) ∧ get_var 2 v = some (Word pb) ∧ get_var 7 v = some (Word flag) := by
  refine ⟨⟨?_,hu,rfl,hd,dom_of (v := u.t0) ?_,dom_of (v := u.t1) ?_,?_,?_⟩,
    ready_of (r := s.regs) (r0 := u.r0) (r1 := Word stop) (r2 := Word pb)
      (r5 := u.r5) (r6 := u.r6) (r7 := Word flag) rfl,?_,?_,?_⟩
  all_goals simp [box,get_var,hc,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]

def refsIn (s : state α β γ) :=
  set_store (Temp (n2w 5)) (Word pb) (set_var 8 (Word pb)
    (set_store (Temp (n2w 6)) (Word a) (set_var 0 (Word stop) s)))

theorem refs_in_ok (hc : FLOOKUP s.store CurrHeap = some (Word old)) (hu : s.use_store = true)
    (hd : s.mdomain = dm) :
    let v := refsIn a pb stop (box s a i pa ib pb stop flag m u)
    Heap v old ib pb m dm ∧ Ready v pb i pa ∧
    get_var 0 v = some (Word stop) ∧ FLOOKUP v.store (Temp (n2w 4)) = some (Word stop) := by
  refine ⟨⟨?_,hu,rfl,hd,dom_of (v := u.t0) ?_,dom_of (v := u.t1) ?_,?_,?_⟩,
    ⟨dom_of (v := Word stop) ?_,dom_of (v := Word stop) ?_,dom_of (v := Word pb) ?_,?_,?_,
      dom_of (v := u.r5) ?_,dom_of (v := u.r6) ?_,dom_of (v := Word flag) ?_,?_⟩,?_,?_⟩
  all_goals simp [refsIn,set_store,set_var,box,get_var,hc,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]

def dataTail := list_Seq [Get 5 (Temp 2), Get 7 (Temp 4),
  move 1 7, move 2 5, sub_inst 7 5]

def refsTail := list_Seq [move 7 8, Get 1 (Temp 5), Get 2 (Temp 5), Set (Temp 4) 2, Get 2 (Temp 2),
  move 3 3, move 4 4, move 7 1, sub_inst 7 2, Get 8 (Temp 6), move 5 8, sub_inst 5 3, or_inst 7 5]

def tailIn (s : state α β γ) (a i pa ib pb : word α)
    (m : word α → word_loc α) (x0 x1 x2 x5 x6 x7 t0 t1 : word_loc α) :=
  {s with
    regs := regs9 s.regs x0 x1 x2 (Word pa) (Word i) x5 x6 x7 (Word a),
    store := temps4 s.store t0 t1 (Word pb) (Word ib),memory := m}

theorem sub_zero (x y : word α) : (x-y = n2w 0) = (x = y) := by
  apply propext
  constructor
  · intro h
    have he := BitVec.sub_add_cancel x y
    simpa [h] using he.symm
  · rintro rfl; simp

theorem flag_zero (x y : word α) : (x ||| y = n2w 0) = (x = n2w 0 ∧ y = n2w 0) := by
  apply propext
  constructor
  · intro h
    constructor
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hh := congrArg (fun w : word α => w.getLsbD j) h
      simp [BitVec.getLsbD_or] at hh
      simp [hh]
  · rintro ⟨rfl,rfl⟩; simp

variable (a' i' pa' ib' pb' : word α) (m' : word α → word_loc α)
  (x0 x1 x2 x5 x6 x7 y0 y1 : word_loc α)

theorem data_tail (hu : s.use_store = true) :
    Run dataTail
      (tailIn (box s a i pa ib pb stop flag m u) pa' i' pa' ib' pb' m' x0 x1 x2 x5 x6 x7 y0 y1)
      (box s pa' i' pa' ib' pb' stop (stop - pb') m'
        ⟨x0,Word pb',x6,y0,y1,u.t5,u.t6⟩) := by
  refine ⟨rfl,0,?_⟩
  simp [dataTail,list_Seq,sub_inst,or_inst,move,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,put_twice,set_store,
    hu,tailIn,box,refsIn,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat,word_or,List.filterMap_cons]
  constructor
  ·
    apply Aux.fmap_ext
    intro j
    change FLOOKUP _ j = FLOOKUP _ j
    simp only [lookup_update]
    by_cases h0 : j = 0
    · simp [h0]
    simp only [if_neg h0]
    by_cases h1 : j = 1
    · simp [h1]
    simp only [if_neg h1]
    by_cases h2 : j = 2
    · simp [h2]
    simp only [if_neg h2]
    by_cases h3 : j = 3
    · simp [h3]
    simp only [if_neg h3]
    by_cases h4 : j = 4
    · simp [h4]
    simp only [if_neg h4]
    by_cases h5 : j = 5
    · simp [h5]
    simp only [if_neg h5]
    by_cases h6 : j = 6
    · simp [h6]
    simp only [if_neg h6]
    by_cases h7 : j = 7
    · simp [h7]
    simp only [if_neg h7]
    by_cases h8 : j = 8
    · simp [h8]
    simp only [if_neg h8]
  ·
    apply Aux.fmap_ext
    intro j
    change FLOOKUP _ j = FLOOKUP _ j
    simp only [lookup_update]
    by_cases h0 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 0)
    · simp [h0,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h0]
    by_cases h1 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 1)
    · simp [h1,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h1]
    by_cases h2 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 2)
    · simp [h2,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h2]
    by_cases h3 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 3)
    · simp [h3,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h3]

theorem refs_tail (hu : s.use_store = true) :
    Run refsTail
      (tailIn (refsIn a pb stop (box s a i pa ib pb stop flag m u)) a' i' pa' ib' pb' m'
        (Word stop) x1 x2 x5 x6 x7 y0 y1)
      (box s a i' pa' ib' pb' pb ((pb-pb') ||| (a-pa')) m'
        ⟨Word stop,Word (a-pa'),x6,y0,y1,Word pb,Word a⟩) := by
  refine ⟨rfl,0,?_⟩
  simp [refsTail,list_Seq,sub_inst,or_inst,move,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,put_twice,set_store,
    hu,tailIn,box,refsIn,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat,word_or,List.filterMap_cons]
  constructor
  ·
    apply Aux.fmap_ext
    intro j
    change FLOOKUP _ j = FLOOKUP _ j
    simp only [lookup_update]
    by_cases h0 : j = 0
    · simp [h0]
    simp only [if_neg h0]
    by_cases h1 : j = 1
    · simp [h1]
    simp only [if_neg h1]
    by_cases h2 : j = 2
    · simp [h2]
    simp only [if_neg h2]
    by_cases h3 : j = 3
    · simp [h3]
    simp only [if_neg h3]
    by_cases h4 : j = 4
    · simp [h4]
    simp only [if_neg h4]
    by_cases h5 : j = 5
    · simp [h5]
    simp only [if_neg h5]
    by_cases h6 : j = 6
    · simp [h6]
    simp only [if_neg h6]
    by_cases h7 : j = 7
    · simp [h7]
    simp only [if_neg h7]
    by_cases h8 : j = 8
    · simp [h8]
    simp only [if_neg h8]
  ·
    apply Aux.fmap_ext
    intro j
    change FLOOKUP _ j = FLOOKUP _ j
    simp only [lookup_update]
    by_cases h0 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 0)
    · simp [h0,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h0]
    by_cases h1 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 1)
    · simp [h1,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h1]
    by_cases h2 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 2)
    · simp [h2,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h2]
    by_cases h3 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 3)
    · simp [h3,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h3]
    by_cases h4 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 4)
    · simp [h4,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h4]
    by_cases h5 : j = Temp (BitVec.ofNat (dimindex (Fin 5)) 5)
    · simp [h5,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]
    simp only [if_neg h5]


theorem prep_refs (hu : s.use_store = true) (p : prog) (t : state α β γ)
    (h : Run p (refsIn a pb stop (box s a i pa ib pb stop flag m u)) t) :
    Run (Seq (move 0 1) (Seq (Set (Temp 6) 8) (Seq (move 8 2) (Seq (Set (Temp 5) 8) p))))
      (box s a i pa ib pb stop flag m u) t := by
  let v := box s a i pa ib pb stop flag m u
  let v1 := set_var 0 (Word stop) v
  let v2 := set_store (Temp 6) (Word a) v1
  let v3 := set_var 8 (Word pb) v2
  refine run_seq (u := v1) ⟨rfl,0,?_⟩ (run_seq (u := v2) ⟨rfl,0,?_⟩
    (run_seq (u := v3) ⟨rfl,0,?_⟩ (run_seq (u := refsIn a pb stop v) ⟨rfl,0,?_⟩ h)))
  all_goals simp [v3,v2,v1,v,refsIn,box,move,inst,evaluate,get_var,set_var,set_store,
    hu,regs9,FUPDATE_LIST,lookup_update,n2w]

theorem temps7_id {r : fmap store_name (word_loc α)} {a b c d e f g}
    (h0 : FLOOKUP r (Temp (n2w 0)) = some a) (h1 : FLOOKUP r (Temp (n2w 1)) = some b)
    (h2 : FLOOKUP r (Temp (n2w 2)) = some c) (h3 : FLOOKUP r (Temp (n2w 3)) = some d)
    (h4 : FLOOKUP r (Temp (n2w 4)) = some e) (h5 : FLOOKUP r (Temp (n2w 5)) = some f)
    (h6 : FLOOKUP r (Temp (n2w 6)) = some g) :
    temps7 r a b c d e f g = r := by
  simp [temps7,FUPDATE_LIST,restore h0,restore h1,restore h2,restore h3,restore h4,restore h5,restore h6]

def DataCall (α β γ : Type) (aw : arch_width) (conf : config) (old : word α) (dm : HOL.set (word α)) :=
  ∀ (s : state α β γ) (a i pa ib pb i' pa' ib' pb' : word α) (m m' : word α → word_loc α),
    word_gen_gc_move_data conf (dimword α) (a,i,pa,ib,pb,old,m,dm) = (i',pa',ib',pb',m',True) →
    Heap s old ib pb m dm → Ready s a i pa →
    ∃ x0 x1 x2 x5 x6 x7 y0 y1, Run (word_gen_gc_move_data_code aw conf) s
      (tailIn s pa' i' pa' ib' pb' m' x0 x1 x2 x5 x6 x7 y0 y1)

def RefsCall (α β γ : Type) (aw : arch_width) (conf : config) (old : word α) (dm : HOL.set (word α)) :=
  ∀ (s : state α β γ) (a stop i pa ib pb a' i' pa' ib' pb' : word α) (m m' : word α → word_loc α),
    word_gen_gc_move_refs conf (dimword α) (a,stop,i,pa,ib,pb,old,m,dm) = (a',i',pa',ib',pb',m',True) →
    Heap s old ib pb m dm → Ready s a i pa → get_var 0 s = some (Word stop) →
    FLOOKUP s.store (Temp (n2w 4)) = some (Word stop) →
    ∃ x1 x2 x5 x6 x7 y0 y1, Run (word_gen_gc_move_refs_code aw conf) s
      (tailIn s a' i' pa' ib' pb' m' (Word stop) x1 x2 x5 x6 x7 y0 y1)


theorem loop_run (aw : arch_width) (hc : FLOOKUP s.store CurrHeap = some (Word old))
    (hu : s.use_store = true) (hd : s.mdomain = dm)
    (data : DataCall α β γ aw conf old dm) (refs : RefsCall α β γ aw conf old dm)
    (hf : (flag = n2w 0) = (stop = pb ∧ a = pa))
    (he : word_gen_gc_move_loop conf k (a,i,pa,ib,pb,stop,old,m,dm) = (i',pa',ib',pb',m',True)) :
    ∃ z f w, Run (word_gen_gc_move_loop_code aw conf)
      (box s a i pa ib pb stop flag m u) (box s pa' i' pa' ib' pb' z f m' w) := by
  induction k generalizing a i pa ib pb m stop flag u with
  | zero =>
    rcases loop_initial conf a i pa ib pb old m dm stop with ⟨e1,e2,eq⟩ | h
    · rw [eq] at he
      cases he
      obtain rfl := e2
      have hf' := hf.mpr ⟨e1,rfl⟩
      obtain ⟨_,_,_,_,h7⟩ := boxed a i' a ib' pb' old m' dm s stop flag u hc hu hd
      refine ⟨stop,flag,u,?_⟩
      unfold word_gen_gc_move_loop_code
      exact loop_stop h7 h7 (by simp [wordSem.word_cmp,hf'])
    · simp [he] at h
  | succ k ih =>
    obtain ⟨heap,ready,h1,h2,h7⟩ := boxed a i pa ib pb old m dm s stop flag u hc hu hd
    rw [loop_eq] at he
    simp only [Nat.succ_ne_zero,↓reduceIte] at he
    by_cases h : stop = pb ∧ a = pa
    · simp only [if_pos h.1,if_pos h.2] at he
      cases he
      refine ⟨stop,flag,u,?_⟩
      unfold word_gen_gc_move_loop_code
      rw [← h.2] at h7 ⊢
      exact loop_stop h7 h7 (by simp [wordSem.word_cmp,hf.mpr h])
    have htest : wordSem.word_cmp .NotTest (Word flag) (Word flag) = some True := by
      simp [wordSem.word_cmp,hf,h]
    by_cases e : stop = pb
    · rw [if_pos e,if_neg (show a ≠ pa from fun h' => h ⟨e,h'⟩)] at he
      generalize hdata : word_gen_gc_move_data conf _ _ = first at he
      obtain ⟨i₂,p₂,b₂,d₂,m₂,c₂⟩ := first
      simp only at he
      generalize hrec : word_gen_gc_move_loop conf k _ = last at he
      obtain ⟨i₃,p₃,b₃,d₃,m₃,c₃⟩ := last
      simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,hc₂,hc₃⟩ := he
      rw [eq_true hc₂] at hdata
      rw [eq_true hc₃] at hrec
      obtain ⟨v0,v1,v2,v5,v6,v7,w0,w1,hp⟩ := data _ _ _ _ _ _ _ _ _ _ _ _ hdata heap ready
      have hbody := run_seq hp
        (data_tail a i pa ib pb m s stop flag u i₂ p₂ b₂ d₂ m₂ v0 v1 v2 v5 v6 v7 w0 w1 hu)
      obtain ⟨z,f,w,hrest⟩ := ih p₂ i₂ p₂ b₂ d₂ m₂ stop (stop-d₂)
        ⟨v0,Word d₂,v6,w0,w1,u.t5,u.t6⟩ (by simp only [sub_zero,and_true]) hrec
      refine ⟨z,f,w,?_⟩
      unfold word_gen_gc_move_loop_code at hrest ⊢
      refine loop_step h7 h7 htest ?_ hrest
      refine run_if h1 (y := Word pb) (v := .Reg 2) (P := stop = pb) h2 ?_ ?_
      · rw [wordSem.word_cmp]
      · rw [if_pos e]; exact hbody
    · rw [if_neg e] at he
      generalize hrefs : word_gen_gc_move_refs conf _ _ = first at he
      obtain ⟨a₂,i₂,p₂,b₂,d₂,m₂,c₂⟩ := first
      simp only at he
      generalize hrec : word_gen_gc_move_loop conf k _ = last at he
      obtain ⟨i₃,p₃,b₃,d₃,m₃,c₃⟩ := last
      simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,hc₂,hc₃⟩ := he
      rw [eq_true hc₂] at hrefs
      rw [eq_true hc₃] at hrec
      obtain ⟨hh,hr,h0,h4⟩ := refs_in_ok a i pa ib pb old m dm s stop flag u hc hu hd
      obtain ⟨v1,v2,v5,v6,v7,w0,w1,hp⟩ := refs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrefs hh hr h0 h4
      have hbody := prep_refs a i pa ib pb m s stop flag u hu _ _ (run_seq hp
        (refs_tail a i pa ib pb m s stop flag u a₂ i₂ p₂ b₂ d₂ m₂ v1 v2 v5 v6 v7 w0 w1 hu))
      obtain ⟨z,f,w,hrest⟩ := ih a i₂ p₂ b₂ d₂ m₂ pb ((pb-d₂) ||| (a-p₂))
        ⟨Word stop,Word (a-p₂),v6,w0,w1,Word pb,Word a⟩ (by rw [flag_zero,sub_zero,sub_zero]) hrec
      refine ⟨z,f,w,?_⟩
      unfold word_gen_gc_move_loop_code at hrest ⊢
      refine loop_step h7 h7 htest ?_ hrest
      refine run_if h1 (y := Word pb) (v := .Reg 2) (P := stop = pb) h2 ?_ ?_
      · rw [wordSem.word_cmp]
      · rw [if_neg e]; exact hbody

end Aux.M20PartF
