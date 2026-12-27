import CakeML.Aux.M20PartJ.Steps
open Classical HOL asm backend_common stackLang stack_remove misc stackSem
open wordSem (word_loc Word)
noncomputable section
namespace Aux.M20PartJ
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {α C F : Type}

def chooseOps (aw : arch_width) : List prog :=
  [move 0 4, sub_inst 0 2, right_shift_inst 0 (1 + arch_shift aw), left_shift_inst 0 (arch_shift aw),
   add_inst 0 2, const_inst 5 (int_of_num (max_stack_alloc * arch_bytes aw)), add_inst 2 5,
   sub_inst 4 5, selectCode, const_inst 0 (int_of_num (max_stack_alloc * arch_bytes aw)),
   sub_inst 2 0, add_inst 4 0]

theorem chooseSteps (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (g : good_dimindex α) (x y z : word α) (hx : FLOOKUP s.regs 2 = some (Word x))
    (hy : FLOOKUP s.regs 3 = some (Word y)) (hz : FLOOKUP s.regs 4 = some (Word z)) :
    ∃ r, Before s (chooseOps aw) {s with regs := r} ∧ FLOOKUP r 2 = some (Word x) ∧
      FLOOKUP r 3 = some (Word (choicePtr x y z)) ∧ FLOOKUP r 4 = some (Word z) := by
  have hs := (width_data aw hw).2
  have ht := (sizes g).2.2.2
  let d : word α := bw * n2w 255
  let v := ((z-x) >>> (1 + arch_shift aw)) <<< arch_shift aw
  have em : v + x = mid x z := by unfold v mid; rw [BitVec.add_comm,hs,Nat.add_comm]
  unfold chooseOps
  refine ⟨_, step (movRun s 0 4 z hz)
      (step (subRun _ 0 2 z x ?_ ?_)
      (step (rightRun _ 0 (1+arch_shift aw) (z-x) ?_ (by omega))
      (step (leftRun _ 0 (arch_shift aw) ((z-x) >>> (1+arch_shift aw)) ?_ (by omega))
      (step (addRun _ 0 2 v x ?_ ?_)
      (step (boundRun _ aw hw 5)
      (step (addRun _ 2 5 x d ?_ ?_)
      (step (subRun _ 4 5 z d ?_ ?_)
      (step (selectRun _ x y z ?_ ?_ ?_ ?_)
      (step (boundRun _ aw hw 0)
      (step (subRun _ 2 0 (x+d) d ?_ ?_)
      (step (addRun _ 4 0 (z-d) d ?_ ?_) (doneSteps _)))))))))))), ?_⟩
  all_goals simp only [putLookup, hx, hy, hz, em, BitVec.add_sub_cancel, BitVec.sub_add_cancel,
    atWord, d] <;> simp <;> rfl

def roundOps (aw : arch_width) (m k : Nat) : List prog :=
  [move 0 3, sub_inst 0 2, const_inst 5 (capInt aw m), capCode, sub_inst 3 2,
   right_shift_inst 3 (arch_shift aw + 1), left_shift_inst 3 (arch_shift aw + 1), add_inst 3 2,
   move 5 3, sub_inst 5 2, right_shift_inst 5 1, move (k+2) 2, add_inst 2 5, move k 4, move (k+1) 3]

def Fixed (r : Regs α) (x z e : word α) (k : Nat) :=
  FLOOKUP r (k+2) = some (Word x) ∧ FLOOKUP r (k+1) = some (Word e) ∧
  FLOOKUP r k = some (Word z) ∧ FLOOKUP r 5 = some (Word ((e-x) >>> 1)) ∧
  FLOOKUP r 2 = some (Word (x + ((e-x) >>> 1)))

theorem roundSteps (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (g : good_dimindex α) (x u z : word α) (m k : Nat) (hk : 8 ≤ k)
    (hx : FLOOKUP s.regs 2 = some (Word x))
    (hu : FLOOKUP s.regs 3 = some (Word u)) (hz : FLOOKUP s.regs 4 = some (Word z)) :
    ∃ r, Before s (roundOps aw m k) {s with regs := r} ∧ Fixed r x z (rounded x (clipped x u m)) k := by
  have hs := (width_data aw hw).2
  have ht := (sizes g).2.2.2
  let v := clipped x u m
  let e := rounded x v
  have he : (((v-x) >>> (arch_shift aw+1)) <<< (arch_shift aw+1)) + x = e := by rw [hs]; rfl
  unfold roundOps
  refine ⟨_, step (movRun s 0 3 u hu)
      (step (subRun _ 0 2 u x ?_ ?_)
      (step (capConstRun _ aw hw m)
      (step (capRun _ x u m ?_ ?_ ?_ ?_)
      (step (subRun _ 3 2 v x ?_ ?_)
      (step (rightRun _ 3 (arch_shift aw+1) (v-x) ?_ (by omega))
      (step (leftRun _ 3 (arch_shift aw+1) ((v-x) >>> (arch_shift aw+1)) ?_ (by omega))
      (step (addRun _ 3 2 (((v-x) >>> (arch_shift aw+1)) <<< (arch_shift aw+1)) x ?_ ?_)
      (step (movRun _ 5 3 e ?_)
      (step (subRun _ 5 2 e x ?_ ?_)
      (step (rightRun _ 5 1 (e-x) ?_ (by omega))
      (step (movRun _ (k+2) 2 x ?_)
      (step (addRun _ 2 5 x ((e-x) >>> 1) ?_ ?_)
      (step (movRun _ k 4 z ?_)
      (step (movRun _ (k+1) 3 e ?_) (doneSteps _))))))))))))))), ?_⟩
  all_goals simp (disch := omega) only [Fixed, putLookup, if_pos, if_neg, he, hx, hu, hz,
    and_self, true_and, and_true, eq_self]
  all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def loads (r : Regs α) (x z e bp d de c ce : word α) (k : Nat) :=
  Fixed r x z e k ∧ FLOOKUP r 3 = some (Word (bp >>> sh α)) ∧
    FLOOKUP r 4 = some (Word d) ∧ FLOOKUP r 6 = some (Word de) ∧
    FLOOKUP r 7 = some (Word c) ∧ FLOOKUP r 1 = some (Word ce)

def readOps (aw : arch_width) (k : Nat) : List prog :=
  [load_inst 3 (k+2), right_shift_inst 3 (arch_shift aw), move 0 (k+2),
    add_bytes_in_word_inst aw 0, load_inst 4 0, add_bytes_in_word_inst aw 0, load_inst 6 0,
    add_bytes_in_word_inst aw 0, load_inst 7 0, add_bytes_in_word_inst aw 0, load_inst 1 0]

theorem nextAddr (x : word α) (i : Nat) : atWord x i + bw = atWord x (i+1) := by
  unfold atWord n2w
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

theorem firstAddr (x : word α) : atWord x 1 = x + bw := by
  unfold atWord n2w
  rw [BitVec.mul_one]

def Header (s : state α C F) (x bp d de c ce : word α) : Prop :=
  s.mdomain x ∧ s.memory x = Word bp ∧
  s.mdomain (atWord x 1) ∧ s.memory (atWord x 1) = Word d ∧
  s.mdomain (atWord x 2) ∧ s.memory (atWord x 2) = Word de ∧
  s.mdomain (atWord x 3) ∧ s.memory (atWord x 3) = Word c ∧
  s.mdomain (atWord x 4) ∧ s.memory (atWord x 4) = Word ce

theorem readSteps (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (g : good_dimindex α) (x z e bp d de c ce : word α) (k : Nat) (hk : 8 ≤ k)
    (hf : Fixed s.regs x z e k) (hm : Header s x bp d de c ce) :
    ∃ r, Before s (readOps aw k) {s with regs := r} ∧ loads r x z e bp d de c ce k := by
  have hs := (width_data aw hw).2
  have ht := (sizes g).2.2.2
  obtain ⟨a,b,f,i,j⟩ := hf
  obtain ⟨d0,m0,d1,m1,d2,m2,d3,m3,d4,m4⟩ := hm
  unfold readOps
  refine ⟨_, step (loadRun s 3 (k+2) x bp a d0 m0)
      (step (rightRun _ 3 (arch_shift aw) bp ?_ (by omega))
      (step (movRun _ 0 (k+2) x ?_)
      (step (incRun _ aw 0 x hw ?_)
      (step (loadRun _ 4 0 (atWord x 1) d ?_ d1 m1)
      (step (incRun _ aw 0 (atWord x 1) hw ?_)
      (step (loadRun _ 6 0 (atWord x 2) de ?_ d2 m2)
      (step (incRun _ aw 0 (atWord x 2) hw ?_)
      (step (loadRun _ 7 0 (atWord x 3) c ?_ d3 m3)
      (step (incRun _ aw 0 (atWord x 3) hw ?_)
      (step (loadRun _ 1 0 (atWord x 4) ce ?_ d4 m4) (doneSteps _))))))))))), ?_⟩
  all_goals simp (disch := omega) only [loads, Fixed, putLookup, if_pos, if_neg, a,b,f,i,j,
    hs, nextAddr, ← firstAddr x, if_true, and_self, true_and, and_true, eq_self]
  all_goals rfl

def zeroOps (aw : arch_width) (k : Nat) : List prog :=
  [const_inst 0 (int_of_num (arch_bytes aw)), sub_inst k 0, const_inst 0 0, store_inst 0 k]

def Inputs (r : Regs α) (x e bp d de c ce : word α) (k : Nat) : Prop :=
  FLOOKUP r (k+2) = some (Word x) ∧ FLOOKUP r 5 = some (Word ((e-x) >>> 1)) ∧
  FLOOKUP r 2 = some (Word (x + ((e-x) >>> 1))) ∧ FLOOKUP r 3 = some (Word (bp >>> sh α)) ∧
  FLOOKUP r 4 = some (Word d) ∧ FLOOKUP r 6 = some (Word de) ∧
  FLOOKUP r 7 = some (Word c) ∧ FLOOKUP r 1 = some (Word ce)

def Ready (r : Regs α) (x z e bp d de c ce : word α) (k : Nat) :=
  Inputs r x e bp d de c ce k ∧ FLOOKUP r k = some (Word (z-bw)) ∧
  FLOOKUP r (k+1) = some (Word e) ∧ FLOOKUP r 0 = some (Word (n2w 0))

theorem zeroSteps (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (x z e bp d de c ce : word α) (k : Nat) (hk : 8 ≤ k)
    (hf : loads s.regs x z e bp d de c ce k) (hd : s.mdomain (z-bw)) :
    ∃ r, Before s (zeroOps aw k)
       {s with regs := r, memory := UPDATE (z-bw) (Word (n2w 0)) s.memory} ∧
       Ready r x z e bp d de c ce k := by
  obtain ⟨⟨a,b,f,i,j⟩,l,o,p,q,u⟩ := hf
  have hb : (n2w (arch_bytes aw) : word α) = bw := by rw [(width_data aw hw).1]; rfl
  unfold zeroOps
  refine ⟨_, step (cnRun s 0 (arch_bytes aw))
      (step (subRun _ k 0 z bw ?_ ?_)
      (step (cnRun _ 0 0)
      (step (storeRun _ 0 k (z-bw) (n2w 0) ?_ hd ?_) (doneSteps _)))), ?_⟩
  all_goals simp (disch := omega) only [Ready, Inputs, putLookup, if_pos, if_neg, if_true, hb,
    a,b,f,i,j,l,o,p,q,u, and_self, true_and, and_true, eq_self]

theorem initPrefix (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (g : good_dimindex α) (x y z bp d de c ce : word α) (k m : Nat) (gg : Prop) (hk : 8 ≤ k)
    (hx : FLOOKUP s.regs 2 = some (Word x))
    (hy : FLOOKUP s.regs 3 = some (Word y)) (hz : FLOOKUP s.regs 4 = some (Word z))
    (hm : Header s x bp d de c ce) (hd : s.mdomain (z-bw)) :
    ∃ r, Ready r x z (rounded x (clipped x (choicePtr x y z) m)) bp d de c ce k ∧
      ∀ t, evaluate (store_list_code aw (k+1) 0 (MAP (store_init gg k) (REVERSE store_list)),
          {s with regs := r, memory := UPDATE (z-bw) (Word (n2w 0)) s.memory}) = (none,t) →
        t.clock = s.clock → sptree.domain t.code 1 →
        evaluate (init_code aw gg m k,s) = (none,set_var 0 (.Loc 1 0) t) := by
  obtain ⟨r1,a,h2,h3,h4⟩ := chooseSteps s aw hw g x y z hx hy hz
  obtain ⟨r2,b,hf⟩ := roundSteps {s with regs := r1} aw hw g x _ z m k hk h2 h3 h4
  obtain ⟨r3,f,hr⟩ := readSteps {s with regs := r2} aw hw g x z _ bp d de c ce k hk hf hm
  obtain ⟨r4,l,he⟩ := zeroSteps {s with regs := r3} aw hw x z _ bp d de c ce k hk hr hd
  refine ⟨r4,he,?_⟩
  intro t ht hclk hd1
  let tail := [prog.LocValue 0 1 0]
  let endOps := init_memory aw k (MAP (store_init gg k) (REVERSE store_list)) :: tail
  refine (a (move 0 3) ((roundOps aw m k).tail ++ (readOps aw k ++ endOps))).trans
    ((b (load_inst 3 (k+2)) ((readOps aw k).tail ++ endOps)).trans
      ((f (init_memory aw k (MAP (store_init gg k) (REVERSE store_list))) tail).trans
        ?_))
  have memRun : Runs {s with regs := r3} (init_memory aw k (MAP (store_init gg k) (REVERSE store_list))) t :=
    ⟨(l (store_list_code aw (k+1) 0 (MAP (store_init gg k) (REVERSE store_list))) []).trans ht, hclk⟩
  have locRun : Runs t (.LocValue 0 1 0) (set_var 0 (.Loc 1 0) t) := by
    refine ⟨?_,rfl⟩
    rw [evaluate, if_pos (show loc_check t.code (1,0) from Or.inl ⟨rfl,hd1⟩)]
  exact (seqRun memRun locRun).1

end Aux.M20PartJ
