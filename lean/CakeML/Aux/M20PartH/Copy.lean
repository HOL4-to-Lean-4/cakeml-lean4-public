import CakeML.Aux.M20PartH.Basic

open Classical HOL set_sep stackLang stackSem stack_remove
open wordSem (Word word_loc word_cmp)
open misc (good_dimindex word_list)
noncomputable section
namespace Aux.M20PartH

variable {α β γ : Type} {s t u : state α β γ} {p q : prog}
def runs (p : prog) (s t : state α β γ) :=
  ∃ c, evaluate (p,{s with clock := s.clock+c}) = (none,t)

theorem now (e : evaluate (p,s) = (none,t)) : runs p s t := ⟨0,e⟩

theorem join (a : runs p s t) (b : runs q t u) : runs (.Seq p q) s u := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,g⟩ := b
  refine ⟨c+d,?_⟩
  rw [← Nat.add_assoc]
  rw [Nat.add_comm] at g
  exact combine h g

theorem condEval (cmp : asm.cmp) (r : Nat) (imm : Int) (p q : prog) (s : state α β γ)
    {w : word α} (h : get_var r s = some (Word w)) {P : Prop}
    (e : word_cmp cmp (Word w) (Word (i2w imm)) = some P) :
    evaluate (.If cmp r (.Imm imm) p q,s) = if P then evaluate (p,s) else evaluate (q,s) := by
  rw [evaluate_def]
  simp only [h,get_var_imm,e]

theorem loopEval (p : prog) (s : state α β γ) :
    evaluate (.Loop p,s) = let z := evaluate (p,s)
                           if cont_loop z.1 then
                             if z.2.clock = 0 then (some .TimeOut,empty_env z.2)
                             else evaluate (.Loop p,dec_clock z.2)
                           else (exit_loop z.1,z.2) := by
  rw [evaluate_def]

variable {cmp : asm.cmp} {imm : Int} {w : word α} {P : Prop}
theorem stopWhile (h : get_var 1 s = some (Word w))
    (e : word_cmp cmp (Word w) (Word (i2w imm)) = some P) (hn : ¬ P) :
    runs (While cmp 1 (.Imm imm) p) s s := by
  apply now
  rw [While,loopEval,condEval _ _ _ _ _ _ h e,if_neg hn]
  have hb : evaluate (.Break 0,s) = (some (.Break 0),s) := by rw [evaluate_def]
  rw [hb]
  simp [cont_loop,exit_loop]

theorem stepWhile (h : get_var 1 s = some (Word w))
    (e : word_cmp cmp (Word w) (Word (i2w imm)) = some P) (hp : P)
    (a : runs p s t) (b : runs (While cmp 1 (.Imm imm) p) t u) :
    runs (While cmp 1 (.Imm imm) p) s u := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  have hx := stackProps.evaluate_add_clock _ _ _ _ (d+1) hc (by simp)
  dsimp only at hx
  refine ⟨c+(d+1),?_⟩
  rw [While,loopEval,condEval _ _ _ _ _ _ (w := w) (by exact h) e,if_pos hp,← Nat.add_assoc,hx]
  simpa only [cont_loop, if_true, ← Nat.add_assoc, Nat.add_one_ne_zero, if_false, dec_clock,
    Nat.add_sub_cancel] using hd

theorem cellRead {bs : List (word α)} {i : Nat} {x : word α} {m : word α → word_loc α}
    {d : set (word α)} {P : set (set (word α × word_loc α))}
    (h : STAR (word_list x (MAP Word bs)) P (fun2set (m,d))) (hi : i < bs.length) :
    d (word_add x (word_mul bytes_in_word (n2w i))) ∧
    m (word_add x (word_mul bytes_in_word (n2w i))) = Word (EL i bs) := by
  induction bs generalizing x i P with
  | nil => contradiction
  | cons a l ih =>
    rw [MAP,List.map_cons,word_list,assoc] at h
    cases i with
    | zero => simpa [EL,HD,word_add,word_mul,n2w] using atCell h
    | succ n =>
      rw [next,EL]
      rw [comm,assoc] at h
      exact ih h (Nat.lt_of_succ_lt_succ hi)

theorem loadW {r j : Nat} {a x : word α} (hr : get_var j s = some (Word a))
    (hd : s.mdomain a) (hm : s.memory a = Word x) :
    runs (load_inst r j) s (set_var r (Word x) s) := by
  apply now
  have h0 : (i2w 0 : word α) = 0 := natWord 0
  simp [load_inst,ein,inst,word_exp,hr,wordSem.word_op,word_add,h0,n2w,mem_load,hd,hm]

theorem storeW {r j : Nat} {a x : word α} (hr : get_var j s = some (Word a))
    (hx : get_var r s = some (Word x)) (hd : s.mdomain a) :
    runs (store_inst r j) s {s with memory := UPDATE a (Word x) s.memory} := by
  apply now
  have h0 : (i2w 0 : word α) = 0 := natWord 0
  simp [store_inst,ein,inst,word_exp,hr,hx,wordSem.word_op,word_add,h0,n2w,mem_store,hd]

theorem bump {r : Nat} {a : word α} {aw : asm.arch_width}
    (hw : asm.arch_width_bits aw = dimindex α) (hr : get_var r s = some (Word a)) :
    runs (add_bytes_in_word_inst aw r) s (set_var r (Word (a+bytes_in_word)) s) := by
  apply now
  have he : (i2w (Int.ofNat (asm.arch_bytes aw)) : word α) = bytes_in_word := by
    have h := offEq hw 1
    simpa [word_offset,word_mul,n2w,int_of_num] using h
  rw [add_bytes_in_word_inst,plus _ _ _ _ hr,he]

theorem shiftOne (hd : good_dimindex α) (h : get_var 1 s = some (Word w)) :
    runs (right_shift_inst 1 1) s (set_var 1 (Word (w >>> 1)) s) := by
  apply now
  have h1 : (i2w 1 : word α) = 1 := natWord 1
  have ht : 1 % 2 ^ dimindex α = 1 := by
    rcases hd with e|e <;> rw [e] <;> decide
  have hl : ¬ 1 ≥ dimindex α := by unfold good_dimindex at hd; omega
  simp [right_shift_inst,ein,inst,assign,word_exp,h,h1,wordSem.word_sh,w2n,ht,hl,set_word,word_lsr]

theorem cmpOne (w : word α) :
    word_cmp .NotEqual (Word w) (Word (i2w 1)) = some (w ≠ 1) := by
  rw [show (i2w 1 : word α) = 1 from natWord 1,word_cmp]

theorem cmpZero (w : word α) (h : good_dimindex α) :
    word_cmp .Less (Word w) (Word (i2w 0)) = some (word_msb w) := by
  have h0 : ¬word_msb (0 : word α) := by
    have hl : dimindex α - 1 < dimindex α := by unfold good_dimindex at h; omega
    simp [word_msb,fcp_index,hl]
  rw [show (i2w 0 : word α) = 0 from natWord 0,word_cmp]
  by_cases hw : word_msb w <;> simp only [word_lt,hw,h0] <;> simp [w2n]

theorem lowBit (hd : good_dimindex α) (w : word α) :
    (w &&& 1 = 0) ↔ ¬ fcp_index w 0 := by
  have hl : 0 < dimindex α := by unfold good_dimindex at hd; omega
  rw [fcp_index,if_pos hl]
  constructor
  · intro h
    have he := congrArg (fun v : word α => v.getLsbD 0) h
    simpa [BitVec.getLsbD_one,hl] using he
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases he : i = 0 <;> simp [BitVec.getLsbD_one,he,h]

abbrev Regs (α : Type) := fmap Nat (word_loc α)
def out (t1 t2 : Nat) (f : Regs α) (b : Prop) (y pat a ptr : word α) :=
  FUPDATE (FUPDATE (FUPDATE (if b then f else FUPDATE f (t1,Word y)) (2,Word a))
    (1,Word pat)) (t2,Word ptr)

def distinct (i j : Nat) : Prop :=
  i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ i ≠ j

theorem distinctOf {i j : Nat} (h : ALL_DISTINCT [1,2,3,i,j]) : distinct i j := by
  simp [ALL_DISTINCT] at h
  unfold distinct
  omega

variable {t1 t2 : Nat} {pat a ptr off y : word α}
theorem keep {i : Nat} {f : Regs α} {v : word_loc α} (h : FLOOKUP f i = some v) :
    FUPDATE f (i,v) = f := by
  apply Aux.fmap_ext
  intro j
  by_cases e : j = i
  · subst j; simp [Aux.look_FUPDATE,← h]; rfl
  · simp [Aux.look_FUPDATE,e]

def input (t2 : Nat) (f : Regs α) (p a off ptr : word α) : Prop :=
  FLOOKUP f 1 = some (Word p) ∧ FLOOKUP f 2 = some (Word a) ∧
  FLOOKUP f 3 = some (Word off) ∧ FLOOKUP f t2 = some (Word ptr)

theorem inputOut {f : Regs α} (h : distinct t1 t2) (b : Prop)
    (e : FLOOKUP f 3 = some (Word off)) :
    input t2 (out t1 t2 f b y pat a ptr) pat a off ptr := by
  obtain ⟨_,_,i,hn,hm,j,_⟩ := h
  by_cases hb : b <;>
    simp [input,out,look,hb,Ne.symm hn,Ne.symm hm,Ne.symm j,Ne.symm i,e]

theorem outId {f : Regs α} (t1 : Nat) (h : input t2 f pat a off ptr) :
    out t1 t2 f True y pat a ptr = f := by
  rw [out,if_pos trivial,keep h.2.1,keep h.1,keep h.2.2.2]

theorem merge (f : Regs α) (b c : Prop) (y z p a ptr p' a' ptr' : word α) :
    out t1 t2 (out t1 t2 f b y p a ptr) c z p' a' ptr' =
    out t1 t2 f (b ∧ c) (if c then y else z) p' a' ptr' := by
  apply Aux.fmap_ext
  intro j
  by_cases hb : b <;> by_cases hc : c <;>
    simp [out,Aux.look_FUPDATE,hb,hc] <;> grind

theorem testAdd {r : Nat} {x : word α} (hd : good_dimindex α)
    (h1 : get_var 1 s = some (Word pat)) (h3 : get_var 3 s = some (Word off))
    (hr : get_var r s = some (Word x)) :
    runs (.If .Test 1 (.Imm 1) .Skip (add_inst r 3)) s
      (set_var r (Word (if fcp_index pat 0 then x+off else x)) s) := by
  apply now
  have cmp : word_cmp .Test (Word pat) (Word (i2w 1)) = some (¬fcp_index pat 0) := by
    rw [word_cmp,show (i2w 1 : word α) = 1 from natWord 1]
    exact congrArg some (propext (lowBit hd pat))
  rw [condEval _ _ _ _ _ _ h1 cmp]
  by_cases h : fcp_index pat 0
  · simp [h,add_inst,ein,inst,assign,word_exp,hr,h3,wordSem.word_op,word_add,n2w,set_word]
  · rw [if_pos h,if_neg h,skip,set_var,keep (show FLOOKUP s.regs r = _ from hr)]

abbrev indexAddr (x : word α) (i : Nat) := word_add x (word_mul bytes_in_word (n2w i))
theorem advance (x : word α) (i : Nat) : indexAddr x (i+1) = indexAddr x i + bytes_in_word := by
  unfold indexAddr
  rw [addr]
  simp [word_add,word_mul,n2w]

def body (aw : asm.arch_width) (r j : Nat) : prog :=
  list_Seq [load_inst r j,add_bytes_in_word_inst aw j,
    .If .Test 1 (.Imm 1) .Skip (add_inst r 3),right_shift_inst 1 1,
    store_inst r 2,add_bytes_in_word_inst aw 2]

variable {aw : asm.arch_width} {x : word α} {i : Nat}

theorem bodyStep (hd : good_dimindex α) (hw : asm.arch_width_bits aw = dimindex α)
    (ht : distinct t1 t2) (hi : input t2 s.regs pat a off (indexAddr x i))
    (ha : s.mdomain a) (hx : s.mdomain (indexAddr x i)) {v : word α}
    (hv : s.memory (indexAddr x i) = Word v) :
    let y := if fcp_index pat 0 then v+off else v
    runs (body aw t1 t2) s {s with
      regs := out t1 t2 s.regs False y (pat >>> 1) (a+bytes_in_word) (indexAddr x (i+1)),
      memory := UPDATE a (Word y) s.memory} := by
  obtain ⟨h1,h2,h3,h4⟩ := hi
  obtain ⟨i1,i2,i3,j1,j2,j3,ij⟩ := ht
  have hl := loadW (r := t1) (s := s) (j := t2) h4 hx hv
  have hb := bump (r := t2) (s := set_var t1 (Word v) s) (a := indexAddr x i) hw
    (by simp [get_var,set_var,look,Ne.symm ij,h4])
  let s0 := set_var t2 (Word (indexAddr x i + bytes_in_word)) (set_var t1 (Word v) s)
  have htest := testAdd (r := t1) (s := s0) (x := v) (pat := pat) (off := off) hd
    (by simp [s0,get_var,set_var,look,Ne.symm j1,Ne.symm i1,h1])
    (by simp [s0,get_var,set_var,look,Ne.symm j3,Ne.symm i3,h3])
    (by simp [s0,get_var,set_var,look,ij])
  let y := if fcp_index pat 0 then v+off else v
  let s1 := set_var t1 (Word y) s0
  have hshift := shiftOne (s := s1) (w := pat) hd
    (by simp [s1,s0,get_var,set_var,look,Ne.symm j1,Ne.symm i1,h1])
  let s2 := set_var 1 (Word (pat >>> 1)) s1
  have hstore := storeW (r := t1) (j := 2) (s := s2) (a := a) (x := y)
    (by simp [s2,s1,s0,get_var,set_var,look,Ne.symm j2,Ne.symm i2,h2])
    (by simp [s2,s1,get_var,set_var,look,i1]) ha
  have hb2 := bump (r := 2) (s := {s2 with memory := UPDATE a (Word y) s.memory}) (a := a) hw
    (by simp [s2,s1,s0,get_var,set_var,look,Ne.symm j2,Ne.symm i2,h2])
  have e := join hl (join hb (join htest (join hshift (join hstore hb2))))
  have eq : FUPDATE s2.regs (2,Word (a+bytes_in_word)) =
      out t1 t2 s.regs False y (pat >>> 1) (a+bytes_in_word) (indexAddr x (i+1)) := by
    apply Aux.fmap_ext
    intro n
    simp [s2,s1,s0,set_var,out,Aux.look_FUPDATE,advance]
    grind
  dsimp only
  rw [body,list_Seq,list_Seq,list_Seq,list_Seq,list_Seq,list_Seq,← eq]
  exact e

abbrev Mem (α : Type) := word α → word_loc α
abbrev Frame (α : Type) := set (set (word α × word_loc α))

def layout (x : word α) (bs : List (word α)) (rest : Frame α)
    (m : Mem α) (d : set (word α)) (s : state α β γ) :=
  STAR (STAR (word_list x (MAP Word bs)) rest)
    (fun u => u = fun2set (m,d)) (fun2set (s.memory,s.mdomain))

variable {bs : List (word α)} {rest : Frame α} {m m1 : Mem α} {d : set (word α)}
    {i1 : Nat} {a1 : word α}

theorem layoutRead (h : layout x bs rest m d s) (hi : i < bs.length) :
    s.mdomain (indexAddr x i) ∧ s.memory (indexAddr x i) = Word (EL i bs) := by
  rw [layout,assoc] at h
  exact cellRead h hi

theorem layoutWrite (h : layout x bs rest m d s) (ha : d a) (v : word α) (f : Regs α) :
    layout x bs rest (UPDATE a (Word v) m) d
      {s with regs := f, memory := UPDATE a (Word v) s.memory} := by
  rw [layout,comm] at h ⊢
  obtain ⟨u,p,h,rfl,hp⟩ := h
  exact ⟨_,p,updateGraph (sd := d) (x := a) ha h (Word v),rfl,hp⟩

theorem eachGo (hd : good_dimindex α) (hw : asm.arch_width_bits aw = dimindex α)
    (ht : distinct t1 t2) (hi : input t2 s.regs pat a off (indexAddr x i))
    (sub : SUBSET d s.mdomain) (hl : layout x bs rest m d s)
    (fuel : Nat)
    (he : copy_words_for_pattern.go off bs d fuel pat i a m = some (i1,a1,m1)) :
    ∃ y m2, runs (copy_each aw t1 t2) s
      {s with regs := out t1 t2 s.regs (pat = 1) y 1 a1 (indexAddr x i1),memory := m2} ∧
      layout x bs rest m1 d {s with memory := m2} := by
  induction fuel generalizing s pat i a m with
  | zero => rw [copy_words_for_pattern.go,if_pos rfl] at he; contradiction
  | succ n ih =>
    rw [copy_words_for_pattern.go,if_neg (Nat.succ_ne_zero _)] at he
    split at he <;> try contradiction
    split at he
    · rename_i hp
      subst pat
      cases he
      refine ⟨0,s.memory,?_,hl⟩
      rw [show ((1 : word α) = 1) = True from eq_true rfl,outId t1 hi]
      exact stopWhile (s := s) hi.1 (cmpOne 1) (fun hn => hn rfl)
    · rename_i hp
      split at he <;> try contradiction
      rename_i ok
      obtain ⟨ha,lt⟩ := ok
      obtain ⟨hx,hv⟩ := layoutRead hl lt
      have hb := bodyStep hd hw ht hi (sub _ ha) hx hv
      let v := if fcp_index pat 0 then EL i bs + off else EL i bs
      let f := out t1 t2 s.regs False v (pat >>> 1) (a+bytes_in_word) (indexAddr x (i+1))
      let t := {s with regs := f,memory := UPDATE a (Word v) s.memory}
      have hreg : input t2 t.regs (pat >>> 1) (a+bytes_in_word) off (indexAddr x (i+1)) :=
        inputOut ht _ hi.2.2.1
      obtain ⟨z,m2,hr,hm⟩ := ih hreg sub (layoutWrite hl ha v f) he
      refine ⟨if pat >>> 1 = 1 then v else z,m2,?_,hm⟩
      have heq : out t1 t2 t.regs (pat >>> 1 = 1) z 1 a1 (indexAddr x i1) =
          out t1 t2 s.regs (pat = 1) (if pat >>> 1 = 1 then v else z) 1 a1 (indexAddr x i1) := by
        simp only [t,f,merge,false_and,eq_false hp]
        by_cases hh : pat >>> 1 = 1
        · simp only [if_pos hh]
        · simp only [if_neg hh]
      rw [heq] at hr
      exact stepWhile (s := s) (t := t) (p := body aw t1 t2) hi.1 (cmpOne pat) hp hb hr

theorem each (hd : good_dimindex α) (hw : asm.arch_width_bits aw = dimindex α)
    (ht : distinct t1 t2) (hi : input t2 s.regs pat a off (indexAddr x i))
    (sub : SUBSET d s.mdomain) (hl : layout x bs rest m d s)
    (he : copy_words_for_pattern pat i a off bs d m = some (i1,a1,m1)) :
    ∃ y m2, runs (copy_each aw t1 t2) s
      {s with regs := out t1 t2 s.regs (pat = 1) y 1 a1 (indexAddr x i1),memory := m2} ∧
      layout x bs rest m1 d {s with memory := m2} := by
  exact eachGo hd hw ht hi sub hl (w2n pat+2) he

def fetch (s : state α β γ) (j : Nat) (w ptr : word α) :=
  set_var j (Word ptr) (set_var 1 (Word w) s)

theorem fetched (ht : distinct t1 t2) (hw : asm.arch_width_bits aw = dimindex α)
    (hr : get_var t2 s = some (Word (indexAddr x i)))
    (ha : get_var 2 s = some (Word a)) (ho : get_var 3 s = some (Word off))
    (hl : layout x bs rest m d s) (lt : i < bs.length) :
    let w := EL i bs
    let z := fetch s t2 w (indexAddr x (i+1))
    runs (load_inst 1 t2) s (set_var 1 (Word w) s) ∧
    runs (add_bytes_in_word_inst aw t2) (set_var 1 (Word w) s) z ∧
    input t2 z.regs w a off (indexAddr x (i+1)) := by
  obtain ⟨hx,hm⟩ := layoutRead hl lt
  obtain ⟨_,_,_,h1,h2,h3,_⟩ := ht
  unfold get_var at hr ha ho
  refine ⟨loadW hr hx hm,?_,?_⟩
  · dsimp only [fetch]
    rw [advance]
    apply bump hw
    simp [get_var,set_var,look,h1,hr]
  · simp [fetch,set_var,input,look,Ne.symm h1,Ne.symm h2,Ne.symm h3,ha,ho]

theorem outFetch (b : Prop) (z p a v : word α) :
    out t1 t2 (fetch s t2 pat ptr).regs b z p a v =
    out t1 t2 s.regs b z p a v := by
  apply Aux.fmap_ext
  intro j
  by_cases hb : b <;> simp [out,fetch,set_var,Aux.look_FUPDATE,hb] <;> grind

def outer (aw : asm.arch_width) (t1 t2 : Nat) : prog :=
  While .Less 1 (.Imm 0)
    (.Seq (copy_each aw t1 t2) (.Seq (load_inst 1 t2) (add_bytes_in_word_inst aw t2)))

theorem tailRun (hd : good_dimindex α) (hw : asm.arch_width_bits aw = dimindex α)
    (ht : distinct t1 t2) (hi : input t2 s.regs (EL i bs) a off (indexAddr x (i+1)))
    (sub : SUBSET d s.mdomain) (hl : layout x bs rest m d s)
    (fuel : Nat) (he : copy_words_fuel fuel i a off bs d m = some (a1,m1)) :
    ∃ b y ptr m2 v, runs (outer aw t1 t2) s v ∧
      runs (copy_each aw t1 t2) v
        {s with regs := out t1 t2 s.regs b y 1 a1 ptr,memory := m2} ∧
      layout x bs rest m1 d {s with memory := m2} := by
  induction fuel generalizing s i a m with
  | zero => simp [copy_words_fuel] at he
  | succ n ih =>
    rw [copy_words_fuel] at he
    split at he <;> try contradiction
    dsimp only at he
    cases hc : copy_words_for_pattern (EL i bs) (i+1) a off bs d m with
    | none => rw [hc] at he; contradiction
    | some z =>
      obtain ⟨j,a',m'⟩ := z
      rw [hc] at he
      dsimp only at he
      obtain ⟨y,m2,hr,hm⟩ := each hd hw ht hi sub hl hc
      let p := EL i bs
      let t := {s with regs := out t1 t2 s.regs (p = 1) y 1 a' (indexAddr x j), memory := m2}
      split at he
      · rename_i hp
        have lt : j < bs.length := by
          cases n with
          | zero => simp [copy_words_fuel] at he
          | succ n =>
            rw [copy_words_fuel] at he
            split at he <;> try contradiction
            omega
        have hh : input t2 t.regs 1 a' off (indexAddr x j) := inputOut ht _ hi.2.2.1
        have hmem : layout x bs rest m' d t := hm
        obtain ⟨hload,hbump,hi'⟩ := fetched ht hw hh.2.2.2 hh.2.1 hh.2.2.1 hmem lt
        let u := fetch t t2 (EL j bs) (indexAddr x (j+1))
        obtain ⟨b,z,v',m3,v,hw',hfinal,hmem'⟩ := ih (s := u) hi' sub hmem he
        refine ⟨p = 1 ∧ b,if b then y else z,v',m3,v,?_,?_,hmem'⟩
        · exact stepWhile (s := s) (t := u) hi.1 (cmpZero p hd) hp
            (join hr (join hload hbump)) hw'
        · have eq : out t1 t2 u.regs b z 1 a1 v' =
              out t1 t2 s.regs (p = 1 ∧ b) (if b then y else z) 1 a1 v' := by
            rw [show u = fetch t t2 (EL j bs) (indexAddr x (j+1)) by rfl,outFetch]
            exact merge _ _ _ _ _ _ _ _ _ _ _
          rw [eq] at hfinal
          exact hfinal
      · rename_i hp
        cases he
        exact ⟨p = 1,y,indexAddr x j,m2,s,stopWhile (s := s) hi.1 (cmpZero p hd) hp,hr,hm⟩

theorem loopRun (hd : good_dimindex α) (hw : asm.arch_width_bits aw = dimindex α)
    (ht : distinct t1 t2) (hr : get_var t2 s = some (Word (indexAddr x i)))
    (ha : get_var 2 s = some (Word a)) (ho : get_var 3 s = some (Word off))
    (sub : SUBSET d s.mdomain) (hl : layout x bs rest m d s)
    (he : copy_words i a off bs d m = some (a1,m1)) :
    ∃ b y ptr m2, runs (copy_loop aw t1 t2) s
        {s with regs := out t1 t2 s.regs b y 1 a1 ptr,memory := m2} ∧
      layout x bs rest m1 d {s with memory := m2} := by
  have lt : i < bs.length := by
    rw [copy_words,copy_words_fuel] at he
    split at he <;> try contradiction
    omega
  obtain ⟨hload,hbump,hi⟩ := fetched ht hw hr ha ho hl lt
  let u := fetch s t2 (EL i bs) (indexAddr x (i+1))
  obtain ⟨b,y,ptr,m2,v,hwhile,hfinal,hm⟩ :=
    tailRun (s := u) (rest := rest) hd hw ht hi sub hl (bs.length+1) he
  refine ⟨b,y,ptr,m2,?_,hm⟩
  unfold u at hfinal
  rw [outFetch] at hfinal
  exact join hload (join hbump (join hwhile hfinal))

end Aux.M20PartH
