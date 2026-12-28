import CakeML.Aux.M19PartE.Frame
open Classical HOL wordSem wordLang sptree
open dataSem (v v_to_list)
open data_to_word (config list_Seq shift_length AppendMainLoop_code AppendMainLoop_location
  AppendLenLoop_code AppendLenLoop_location real_addr)
open data_to_word_memoryProof
open data_to_word_assign_commonProof (word_bit_test_0 get_real_addr_lemma)
open backendProps (option_le)
open misc (good_dimindex fromList2)
open stackLang (Temp NextFree)
open misc (word_list word_list_exists)
open set_sep (STAR fun2set)
namespace Aux.M19PartE
noncomputable section
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {t : state α γ ffi} {sp ts : Nat} {refs : spt (bvlSem.ref v)}
  {vars : List (v × word_loc α)} {z x : v} {xs : List v} {w : word α} {u : word_loc α}

variable {f nf ptr hdr : word α} {k l1 l2 : Nat} {tmp0 tmp2 : word_loc α}

theorem addOff (f : word α) (k i : Nat) :
    f + bytes_in_word * n2w (k+i) = f + bytes_in_word * n2w k + n2w i * bytes_in_word := by
  simp only [n2w,BitVec.ofNat_add,BitVec.mul_add,BitVec.add_assoc]
  rw [BitVec.mul_comm bytes_in_word (BitVec.ofNat _ i)]

theorem writeMem {m : word α → word_loc α} {dm : word α → Prop}
    {st : fmap stackLang.store_name (word_loc α)} {be : Prop}
    (x : word_loc α) (hm : memory_rel c be ts refs sp st m dm vars)
    (hf : FLOOKUP st NextFree = some (Word f)) (hk : k < sp) :
    let a := f + bytes_in_word * n2w k
    dm a ∧ memory_rel c be ts refs sp st (UPDATE a x m) dm vars := by
  obtain ⟨free,he,hu⟩ := memory_rel_write _ _ _ _ _ _ _ _ _ x hm
  rw [hf] at he
  cases he
  exact hu k hk

theorem memThree (x y z : word_loc α)
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain vars)
    (hf : FLOOKUP t.store NextFree = some (Word f))
    (hn : nf = f + bytes_in_word * n2w k) (hk : k + 3 ≤ sp) :
    t.mdomain nf ∧ t.mdomain (nf + bytes_in_word) ∧ t.mdomain (nf + n2w 2 * bytes_in_word) ∧
    memory_rel c t.be ts refs sp t.store (triple nf x y z t.memory) t.mdomain vars := by
  have h1 := writeMem x hm hf (show k < sp by omega)
  dsimp only at h1
  rw [← hn] at h1
  have h2 := writeMem y h1.2 hf (show k+1 < sp by omega)
  dsimp only at h2
  have hone : (n2w 1 : word α) * bytes_in_word = bytes_in_word := BitVec.one_mul _
  rw [addOff, ← hn, hone] at h2
  have h3 := writeMem z h2.2 hf (show k+2 < sp by omega)
  dsimp only at h3
  rw [addOff, ← hn] at h3
  exact ⟨h1.1,h2.1,h3.1,h3.2⟩

theorem timesBytes (n : Nat) :
    (bytes_in_word : word α) * n2w n = n2w (n * (dimindex α / 8)) := by
  rw [BitVec.mul_comm]
  exact (BitVec.ofNat_mul _ _).symm

theorem lowerThree (hg : good_dimindex α) (hb : sp * (dimindex α / 8) < dimword α) :
    word_lo (bytes_in_word * n2w (sp-k) : word α) (n2w 3 * bytes_in_word) = (sp-k < 3) := by
  have ht : 3 * (dimindex α / 8) < dimword α := by
    unfold dimword
    rcases hg with hg | hg <;> rw [hg] <;> decide
  have hl := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le sp k)) hb
  unfold dimword at hl ht
  rw [BitVec.mul_comm (n2w 3), timesBytes, timesBytes]
  simp only [word_lo,w2n,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hl]
  apply propext
  rcases hg with hg | hg <;> rw [hg] <;> omega

theorem subThree (hk : k+3 ≤ sp) :
    (bytes_in_word * n2w (sp-k) : word α) - n2w 3 * bytes_in_word =
      bytes_in_word * n2w (sp-(k+3)) := by
  rw [show sp-k = sp-(k+3)+3 by omega, n2w, BitVec.ofNat_add,
    BitVec.mul_add, BitVec.mul_comm (n2w 3), BitVec.add_sub_cancel]

theorem stepPtr (c : config) :
    (n2w (3*2^shift_length c) : word α) = word_lsl (n2w 3) (shift_length c) := by
  rw [← Nat.shiftLeft_eq, word_lsl, n2w, n2w]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, Nat.testBit_shiftLeft,
    hi, decide_true, Bool.true_and]
  have : i - shift_length c < dimindex α := by omega
  simp [this]
  grind

def mainRest (c : config) := list_Seq [
  .Store (.Var 2) 6, .Store (.Op .Add [.Var 2,.Const (Int.ofNat (asm.arch_bytes c.arch_width))]) 3,
  .If .Test 5 (.Imm 1) .Skip
    (list_Seq [.Assign 10 (.Op .Add [.Var 10,.Const (Int.ofNat (3*2^shift_length c))]),
      .Assign 8 (.Op .Sub [.Var 8,.Const (Int.ofNat (3*asm.arch_bytes c.arch_width))]),
      .Store (.Op .Add [.Var 2,.Const (Int.ofNat (2*asm.arch_bytes c.arch_width))]) 10,
      .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (3*asm.arch_bytes c.arch_width))]),
      .Call none (some AppendMainLoop_location) [0,2,5,6,8,10] none]),
  .Assign 1 (.Lookup (.Temp 0)), .Assign 3 (.Lookup (.Temp 2)),
  .Store (.Op .Add [.Var 2,.Const (Int.ofNat (2*asm.arch_bytes c.arch_width))]) 1,
  .Set .NextFree (.Op .Add [.Var 2,.Const (Int.ofNat (3*asm.arch_bytes c.arch_width))]), .Return 0 [3]]

def mainPrep (t : state α γ ffi) (a wt : word α) :=
  set_var 5 (Word wt) (set_var 3 (t.memory (a+bytes_in_word)) (set_var 1 (Word a) t))

theorem lowerImm {i n : Nat} {p q : prog} (h : get_var i t = some (Word w)) :
    evaluate (.If .Lower i (.Imm (Int.ofNat n)) p q,t) =
      if word_lo w (n2w n) then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate]
  simp only [h, get_var_imm, i2nat, word_cmp]

theorem skipEval : evaluate (.Skip,t) = (none,t) := by rw [evaluate]

theorem checkedNe (r : Option (result α) × state α γ ffi) : (checked r).1 ≠ none := by
  obtain ⟨o,s⟩ := r
  cases o <;> simp [checked,bad_fun_return] <;> split <;> simp

theorem prefixMain {a wt : word α}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain vars)
    (hg : good_dimindex α) (hb : sp * (dimindex α / 8) < dimword α)
    (h4 : get_var 4 t = some (Word w))
    (h8 : get_var 8 t = some (Word (bytes_in_word * n2w (sp-k))))
    (hr : get_real_addr c t.store w = some a) (hd1 : t.mdomain (a+bytes_in_word))
    (hd2 : t.mdomain (a+n2w 2*bytes_in_word)) (he : t.memory (a+n2w 2*bytes_in_word) = Word wt) :
    let u := mainPrep t a wt
    evaluate (AppendMainLoop_code c,t) =
      evaluate (.Seq (.If .Lower 8 (.Imm (Int.ofNat (3*asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 1 (.Const 0)) (.Call none (some AppendLenLoop_location) [0,4,1] none)) .Skip)
        (mainRest c),u) := by
  obtain ⟨hs,ha⟩ := widths hm
  have hreal := get_real_addr_lemma c 4 t w a ⟨hs,hg,ha,h4,hr⟩
  have h1 : get_var 1 (set_var 1 (Word a) t) = some (Word a) := by simp [getSet]
  have h3 : get_var 1 (set_var 3 (t.memory (a+bytes_in_word)) (set_var 1 (Word a) t)) =
      some (Word a) := by simp [getSet]
  simp only [AppendMainLoop_code, list_Seq]
  erw [assignNext hreal, assignNext (load (plus (var h1) (byteExp _ ha)) hd1),
    assignNext (load (plus (var h3) (byteMul _ 2 ha)) hd2), he]
  rfl

theorem mainShort {a wt : word α} {md : backend_common.metadata}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain vars)
    (hg : good_dimindex α) (hb : sp * (dimindex α / 8) < dimword α)
    (h0 : get_var 0 t = some (Loc l1 l2)) (h4 : get_var 4 t = some (Word w))
    (h8 : get_var 8 t = some (Word (bytes_in_word * n2w (sp-k))))
    (hr : get_real_addr c t.store w = some a) (hd1 : t.mdomain (a+bytes_in_word))
    (hd2 : t.mdomain (a+n2w 2*bytes_in_word)) (he : t.memory (a+n2w 2*bytes_in_word) = Word wt)
    (hk : sp < k+3) (hc : lookup AppendLenLoop_location t.code = some (3,AppendLenLoop_code c,md))
    (ht : t.clock ≠ 0) :
    evaluate (AppendMainLoop_code c,t) = checked (evaluate (AppendLenLoop_code c,
      enter AppendLenLoop_location [Loc l1 l2,Word w,Word (n2w 0)] t)) := by
  let u := mainPrep t a wt
  have g8 : get_var 8 u = some (Word (bytes_in_word * n2w (sp-k))) := by
    simp [u,mainPrep,getSet,h8]
  let y := set_var 1 (Word (n2w 0)) u
  have gy : get_vars [0,4,1] y = some [Loc l1 l2,Word w,Word (n2w 0)] := by
    simp [y,u,mainPrep,get_vars,getSet,h0,h4]
  rw [prefixMain hm hg hb h4 h8 hr hd1 hd2 he]
  erw [seq, lowerImm g8, data_to_word_assign_commonProof.arch_bytes_scaled_word c 3 (widths hm).2, lowerThree hg hb, if_pos (show sp - k < 3 by omega),
    assignNext (constNat u 0), tailCall gy hc ht, if_neg (checkedNe _)]
  rfl

def mainBranch (c : config) := (list_Seq [.Assign 10 (.Op .Add [.Var 10,.Const (Int.ofNat (3*2^shift_length c))]),
      .Assign 8 (.Op .Sub [.Var 8,.Const (Int.ofNat (3*asm.arch_bytes c.arch_width))]),
      .Store (.Op .Add [.Var 2,.Const (Int.ofNat (2*asm.arch_bytes c.arch_width))]) 10,
      .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (3*asm.arch_bytes c.arch_width))]),
      .Call none (some AppendMainLoop_location) [0,2,5,6,8,10] none])
def mainEnd (c : config) := list_Seq [.Assign 1 (.Lookup (.Temp 0)), .Assign 3 (.Lookup (.Temp 2)),
  .Store (.Op .Add [.Var 2,.Const (Int.ofNat (2*asm.arch_bytes c.arch_width))]) 1,
  .Set .NextFree (.Op .Add [.Var 2,.Const (Int.ofNat (3*asm.arch_bytes c.arch_width))]), .Return 0 [3]]

def write2 (t : state α γ ffi) (nf hdr a wt : word α) :=
  {mainPrep t a wt with
    memory := UPDATE (nf + bytes_in_word) (t.memory (a+bytes_in_word)) (UPDATE nf (Word hdr) t.memory)}

theorem enough {a wt : word α}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain vars)
    (hg : good_dimindex α) (hb : sp * (dimindex α / 8) < dimword α)
    (h0 : get_var 0 t = some (Loc l1 l2)) (h4 : get_var 4 t = some (Word w))
    (h8 : get_var 8 t = some (Word (bytes_in_word * n2w (sp-k))))
    (hr : get_real_addr c t.store w = some a) (hd1 : t.mdomain (a+bytes_in_word))
    (hd2 : t.mdomain (a+n2w 2*bytes_in_word)) (he : t.memory (a+n2w 2*bytes_in_word) = Word wt)
    (hk : k+3 ≤ sp) (h2 : get_var 2 t = some (Word nf)) (h6 : get_var 6 t = some (Word hdr))
    (d0 : t.mdomain nf) (d1 : t.mdomain (nf+bytes_in_word)) :
    evaluate (AppendMainLoop_code c,t) =
    evaluate (.Seq (.If .Test 5 (.Imm 1) .Skip (mainBranch c)) (mainEnd c),write2 t nf hdr a wt) := by
  let u := mainPrep t a wt
  have g8 : get_var 8 u = some (Word (bytes_in_word * n2w (sp-k))) := by
    simp [u,mainPrep,getSet,h8]
  have g2 : get_var 2 u = some (Word nf) := by simp [u,mainPrep,getSet,h2]
  have g6 : get_var 6 u = some (Word hdr) := by simp [u,mainPrep,getSet,h6]
  let y := {u with memory := UPDATE nf (Word hdr) u.memory}
  have g2' : get_var 2 y = some (Word nf) := g2
  have g3 : get_var 3 y = some (t.memory (a+bytes_in_word)) := by
    change get_var 3 u = _
    simp [u,mainPrep,getSet]
  rw [prefixMain hm hg hb h4 h8 hr hd1 hd2 he]
  erw [seq, lowerImm g8, data_to_word_assign_commonProof.arch_bytes_scaled_word c 3 (widths hm).2,
    lowerThree hg hb, if_neg (show ¬sp-k < 3 by omega), skipEval, if_pos rfl]
  simp only [mainRest,list_Seq]
  erw [storeNext (var g2) g6 d0, storeNext (plus (var g2') (byteExp _ (widths hm).2)) g3 d1]
  rfl

theorem getWrite (i : Nat) (a wt nf hdr : word α) (t : state α γ ffi) :
    get_var i (write2 t nf hdr a wt) = get_var i (mainPrep t a wt) := rfl

theorem lastStep {a wt : word α}
    (ha : asm.arch_width_bits c.arch_width = dimindex α)
    (h0 : get_var 0 t = some (Loc l1 l2)) (h2 : get_var 2 t = some (Word nf))
    (d2 : t.mdomain (nf+n2w 2*bytes_in_word))
    (ht0 : FLOOKUP t.store (Temp (n2w 0)) = some tmp0)
    (ht2 : FLOOKUP t.store (Temp (n2w 2)) = some tmp2)
    (hwt : wt &&& n2w 1 = n2w 0) :
    evaluate (.Seq (.If .Test 5 (.Imm 1) .Skip (mainBranch c)) (mainEnd c),write2 t nf hdr a wt) =
    (some (Result (Loc l1 l2) [tmp2]),{t with
      locals := LN,locals_size := some 0,
      store := FUPDATE t.store (NextFree, Word (nf + n2w 3 * bytes_in_word)),
      memory := triple nf (Word hdr) (t.memory (a+bytes_in_word)) tmp0 t.memory}) := by
  let u := write2 t nf hdr a wt
  have g5 : get_var 5 u = some (Word wt) := by simp [u,getWrite,mainPrep,getSet]
  have g0 : get_var 0 u = some (Loc l1 l2) := by simp [u,getWrite,mainPrep,getSet,h0]
  have g2 : get_var 2 u = some (Word nf) := by simp [u,getWrite,mainPrep,getSet,h2]
  have h1 : word_exp u (.Lookup (.Temp 0)) = some tmp0 := by rw [word_exp]; exact ht0
  have h3 : word_exp (set_var 1 tmp0 u) (.Lookup (.Temp 2)) = some tmp2 := by rw [word_exp]; exact ht2
  let y := set_var 3 tmp2 (set_var 1 tmp0 u)
  have gy : get_var 2 y = some (Word nf) := by simp [y,getSet,g2]
  have gy1 : get_var 1 y = some tmp0 := by simp [y,getSet]
  let z := {y with memory := UPDATE (nf+n2w 2*bytes_in_word) tmp0 y.memory}
  have gz : get_var 2 z = some (Word nf) := gy
  let r := set_store NextFree (Word (nf+n2w 3*bytes_in_word)) z
  have gr : get_var 0 r = some (Loc l1 l2) := by change get_var 0 y = _; simp [y,getSet,g0]
  have gr3 : get_var 3 r = some tmp2 := by change get_var 3 y = _; simp [y,getSet]
  rw [seq, testOne g5, if_pos hwt, skipEval, if_pos rfl]
  simp only [mainEnd,list_Seq]
  erw [assignNext h1,assignNext h3,storeNext (plus (var gy) (byteMul _ 2 ha)) gy1 d2,
    setNext (plus (var gz) (byteMul _ 3 ha)),ret1 gr gr3]
  rfl

def bump (c : config) (ptr : word α) := ptr + word_lsl (n2w 3) (shift_length c)
def advance (c : config) (t : state α γ ffi) (a wt nf hdr ptr : word α)
    (l1 l2 sp k : Nat) :=
  enter AppendMainLoop_location [Loc l1 l2,Word (nf+n2w 3*bytes_in_word),Word wt,
    Word hdr,Word (bytes_in_word*n2w (sp-(k+3))),Word (bump c ptr)]
    {t with memory := triple nf (Word hdr) (t.memory (a+bytes_in_word)) (Word (bump c ptr)) t.memory}

theorem moreStep {a wt : word α} {md : backend_common.metadata}
    (ha : asm.arch_width_bits c.arch_width = dimindex α)
    (h0 : get_var 0 t = some (Loc l1 l2)) (h2 : get_var 2 t = some (Word nf))
    (h6 : get_var 6 t = some (Word hdr)) (h8 : get_var 8 t = some (Word (bytes_in_word*n2w (sp-k))))
    (h10 : get_var 10 t = some (Word ptr))
    (d2 : t.mdomain (nf+n2w 2*bytes_in_word)) (hk : k+3 ≤ sp)
    (hc : lookup AppendMainLoop_location t.code = some (6,AppendMainLoop_code c,md))
    (ht : t.clock ≠ 0) (hwt : ¬wt &&& n2w 1 = n2w 0) :
    evaluate (.Seq (.If .Test 5 (.Imm 1) .Skip (mainBranch c)) (mainEnd c),write2 t nf hdr a wt) =
      checked (evaluate (AppendMainLoop_code c, advance c t a wt nf hdr ptr l1 l2 sp k)) := by
  let u := write2 t nf hdr a wt
  have g5 : get_var 5 u = some (Word wt) := by simp [u,getWrite,mainPrep,getSet]
  have g0 : get_var 0 u = some (Loc l1 l2) := by simp [u,getWrite,mainPrep,getSet,h0]
  have g2 : get_var 2 u = some (Word nf) := by simp [u,getWrite,mainPrep,getSet,h2]
  have g6 : get_var 6 u = some (Word hdr) := by simp [u,getWrite,mainPrep,getSet,h6]
  have g8 : get_var 8 u = some (Word (bytes_in_word*n2w (sp-k))) := by simp [u,getWrite,mainPrep,getSet,h8]
  have g10 : get_var 10 u = some (Word ptr) := by simp [u,getWrite,mainPrep,getSet,h10]
  let y := set_var 10 (Word (bump c ptr)) u
  let r := set_var 8 (Word (bytes_in_word*n2w (sp-(k+3)))) y
  have gy : get_var 8 y = some (Word (bytes_in_word*n2w (sp-k))) := by simp [y,getSet,g8]
  have gr : get_var 2 r = some (Word nf) := by simp [r,y,getSet,g2]
  have gr10 : get_var 10 r = some (Word (bump c ptr)) := by simp [r,y,getSet]
  let z := {r with memory := UPDATE (nf+n2w 2*bytes_in_word) (Word (bump c ptr)) r.memory}
  have gz : get_var 2 z = some (Word nf) := gr
  let q := set_var 2 (Word (nf+n2w 3*bytes_in_word)) z
  have gq : get_vars [0,2,5,6,8,10] q = some [Loc l1 l2,Word (nf+n2w 3*bytes_in_word),
      Word wt,Word hdr,Word (bytes_in_word*n2w (sp-(k+3))),Word (bump c ptr)] := by
    have hz (i : Nat) : get_var i z = get_var i r := rfl
    simp [get_vars,q,hz,r,y,getSet,g0,g5,g6]
  rw [seq, testOne g5, if_neg hwt]
  simp only [mainBranch,list_Seq]
  erw [assignNext (plus (var g10) (constNat _ _)),stepPtr,
    assignNext (minus (var gy) (byteMul _ 3 ha)),subThree hk,
    storeNext (plus (var gr) (byteMul _ 2 ha)) gr10 d2,
    assignNext (plus (var gz) (byteMul _ 3 ha)),tailCall gq hc ht, if_neg (checkedNe _)]
  rfl

def cap (a b s m : Option Nat) :=
  OPTION_MAP2 MAX m (OPTION_MAP2 HAdd.hAdd (OPTION_MAP2 MAX a b) s)

theorem capFlip (a b s m : Option Nat) :
    cap a b s m = OPTION_MAP2 MAX m (OPTION_MAP2 HAdd.hAdd s (OPTION_MAP2 MAX b a)) := by
  unfold cap
  rw [← maxEq]
  cases a <;> cases b <;> cases s <;> simp [OPTION_MAP2,Nat.max_comm,Nat.add_comm]

theorem capEq (a b s m : Option Nat) :
    cap a b s (OPTION_MAP2 MAX m (OPTION_MAP2 HAdd.hAdd s a)) = cap a b s m := by
  cases a <;> cases b <;> cases s <;> cases m <;>
    simp [cap, OPTION_MAP2, ← maxEq] <;> omega

def top (t : state α γ ffi) := cap (lookup AppendMainLoop_location t.stack_size)
    (lookup AppendLenLoop_location t.stack_size) (stack_size t.stack) t.stack_max

theorem lenPeaks (t : state α γ ffi) :
    option_le (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) (lookup AppendLenLoop_location t.stack_size))
      (peak t AppendLenLoop_location) ∧
    option_le (peak t AppendLenLoop_location) (top t) := by
  unfold top peak cap
  generalize lookup AppendMainLoop_location t.stack_size = a
  generalize lookup AppendLenLoop_location t.stack_size = b
  generalize stack_size t.stack = s
  generalize t.stack_max = m
  cases a <;> cases b <;> cases s <;> cases m <;>
    simp [option_le, OPTION_MAP2, ← maxEq] <;> omega

def regs (t : state α γ ffi) (nf w hdr ptr : word α) (sp k l1 l2 : Nat) :=
    get_var 10 t = some (Word ptr) ∧ get_var 8 t = some (Word (bytes_in_word * n2w (sp-k))) ∧
    get_var 6 t = some (Word hdr) ∧ get_var 4 t = some (Word w) ∧
    get_var 2 t = some (Word nf) ∧ get_var 0 t = some (Loc l1 l2)

theorem regsNext (c : config) (t : state α γ ffi) (a wt nf hdr ptr : word α)
    (l1 l2 sp k : Nat) :
    regs (advance c t a wt nf hdr ptr l1 l2 sp k) (nf+n2w 3*bytes_in_word) wt hdr
      (bump c ptr) sp (k+3) l1 l2 := by
  simp [regs,advance,enter,get_var,call_env,fromList2,FOLDL,Aux.lookup_insert]

theorem topNext (c : config) (t : state α γ ffi) (a wt nf hdr ptr : word α)
    (l1 l2 sp k : Nat) :
    top (advance c t a wt nf hdr ptr l1 l2 sp k) = top t := by
  simp only [advance,enterEq,top,peak,capEq]

theorem nextAddr {nf f : word α} (hn : nf = f + bytes_in_word * n2w k) :
    nf + n2w 3 * bytes_in_word = f + bytes_in_word * n2w (k+3) := by rw [addOff,hn]

theorem rehuffle {m : word α → word_loc α} {ys : List (v × word_loc α)}
    (hm : memory_rel c t.be ts refs sp t.store m t.mdomain (APPEND ys ((x,u)::vars))) :
    memory_rel c t.be ts refs sp t.store m t.mdomain ((x,u)::(APPEND ys vars)) := by
  apply memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ hm
  intro y hy
  simp [MEM,APPEND] at hy ⊢
  grind

variable {frame : set (set (word α × word_loc α))} {md md' : backend_common.metadata}

theorem fits
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((z,Word w)::vars))
    (hne : xs ≠ []) (hl : v_to_list z = some xs) (reg : regs t nf w hdr ptr sp k l1 l2)
    (hk : k+3*xs.length ≤ sp) (hg : good_dimindex α) (hb : sp*(dimindex α/8) < dimword α)
    (ht0 : FLOOKUP t.store (Temp (n2w 0)) = some tmp0)
    (ht2 : FLOOKUP t.store (Temp (n2w 2)) = some tmp2)
    (hf : FLOOKUP t.store NextFree = some (Word f)) (hn : nf = f + bytes_in_word * n2w k)
    (hc : lookup AppendMainLoop_location t.code = some (6,AppendMainLoop_code c,md))
    (hs : STAR (word_list_exists nf (3*xs.length)) frame (fun2set (t.memory,t.mdomain)))
    (ht : xs.length ≤ t.clock) :
    ∃ m, ∃ (ws : List (word_loc α)), ∃ sx, evaluate (AppendMainLoop_code c,t) =
      (some (Result (Loc l1 l2) [tmp2]),{t with
        locals := LN,locals_size := some 0,
        store := FUPDATE t.store (NextFree,Word (nf + bytes_in_word * n2w (3*xs.length))),
        stack_max := sx, memory := m, clock := t.clock - (xs.length - 1)}) ∧
      ws.length = xs.length ∧ option_le sx (top t) ∧
      STAR (word_list nf (append_writes c ptr hdr ws tmp0)) frame (fun2set (m,t.mdomain)) ∧
      memory_rel c t.be ts refs sp t.store m t.mdomain (APPEND (ZIP (xs,ws)) vars) := by
  induction xs generalizing t z w vars nf k ptr frame with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨h10,h8,h6,h4,h2,h0⟩ := reg
    obtain ⟨stamp,tail,a,wt,_,hx,hr,hd1,hd2,he,hm'⟩ := fields hm hl hg
    obtain ⟨_,hw,hwt,_⟩ := listTest hm' hx hg
    cases hw
    have ha := (widths hm).2
    simp only [List.length_cons,Nat.mul_succ] at hk ht hs
    have h3 : k+3 ≤ sp := by omega
    let y := t.memory (a+bytes_in_word)
    have go := fun last => memThree (Word hdr) y last hm' hf hn h3
    by_cases hem : xs = []
    · subst xs
      obtain ⟨d0,d1,d2,hm3⟩ := go tmp0
      have hfr := writeThree (n := 0) (Word hdr) y tmp0 hs
      refine ⟨_,[y],t.stack_max,?_,rfl,lowerMax _ _,putLast hfr,
        by simp only [ZIP,APPEND,List.cons_append,List.nil_append]; exact memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm3⟩
      rw [enough hm hg hb h0 h4 h8 hr hd1 hd2 he h3 h2 h6 d0 d1,
        lastStep ha h0 h2 d2 ht0 ht2 (hwt.mpr rfl)]
      rw [BitVec.mul_comm bytes_in_word]
      rfl
    · let last := Word (bump c ptr)
      let u := advance c t a wt nf hdr ptr l1 l2 sp k
      obtain ⟨d0,d1,d2,hm3⟩ := go last
      have hfr := writeThree (Word hdr) y last hs
      have ev := moreStep (a := a) (wt := wt) ha h0 h2 h6 h8 h10 d2 h3 hc (by omega)
        (fun hw => hem (hwt.mp hw))
      have rg := regsNext c t a wt nf hdr ptr l1 l2 sp k
      obtain ⟨m,ws,sx,hev,hlen,hbnd,hsep,hmem⟩ := ih (t := u) (vars := (x,y)::vars)
        (k := k+3) hm3 hem hx rg (by omega) ht0 ht2 hf (nextAddr hn) hc hfr
        (by change xs.length ≤ t.clock - 1; omega)
      have hws : ws ≠ [] := by intro e; subst ws; simp at hlen; exact hem (by simpa using hlen.symm)
      rw [topNext] at hbnd
      refine ⟨m,y::ws,sx,?_,by simp [hlen],hbnd,?_,?_⟩
      · rw [enough hm hg hb h0 h4 h8 hr hd1 hd2 he h3 h2 h6 d0 d1, ev, hev]
        have hclk : t.clock - 1 - (xs.length-1) = t.clock - ((x::xs).length - 1) := by
          have : xs.length ≠ 0 := by simpa using hem
          simp
          omega
        have hadd : nf + n2w 3 * bytes_in_word + bytes_in_word * n2w (3*xs.length) =
            nf + bytes_in_word * n2w (3*(x::xs).length) := by
          rw [List.length_cons,Nat.mul_succ, Nat.add_comm (3 * xs.length), addOff,
            BitVec.mul_comm (n2w 3), BitVec.mul_comm (n2w (3*xs.length))]
        simp only [checked,bad_fun_return,if_false,u,advance,enterEq,hclk,hadd]
      · rw [append_writes, if_neg hws]
        exact putBack hsep
      · simp only [ZIP,APPEND,List.cons_append]
        exact rehuffle (t := t) hmem

theorem runsOut
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((z,Word w)::vars))
    (hne : xs ≠ []) (hl : v_to_list z = some xs) (reg : regs t nf w hdr ptr sp k l1 l2)
    (hk : sp < k+3*xs.length) (hg : good_dimindex α) (hb : sp*(dimindex α/8) < dimword α)
    (hf : FLOOKUP t.store NextFree = some (Word f)) (hn : nf = f + bytes_in_word * n2w k)
    (hc : lookup AppendMainLoop_location t.code = some (6,AppendMainLoop_code c,md))
    (hc' : lookup AppendLenLoop_location t.code = some (3,AppendLenLoop_code c,md'))
    (ht : xs.length ≤ t.clock) :
    ∃ m ww sx, evaluate (AppendMainLoop_code c,t) =
      checked (evaluate (AppendLenLoop_code c,{t with
        locals := fromList2 [Loc l1 l2,Word ww,Word (n2w 0)],
        locals_size := lookup AppendLenLoop_location t.stack_size,stack_max := sx,
        memory := m,clock := t.clock - ((sp-k)/3+1)})) ∧
      option_le (OPTION_MAP2 HAdd.hAdd (stack_size t.stack) (lookup AppendLenLoop_location t.stack_size)) sx ∧
      option_le sx (top t) ∧
      memory_rel c t.be ts refs sp t.store m t.mdomain ((THE (block_drop ((sp-k)/3) z),Word ww)::vars) := by
  induction xs generalizing t z w nf k ptr with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨h10,h8,h6,h4,h2,h0⟩ := reg
    obtain ⟨stamp,tail,a,wt,hz,hx,hr,hd1,hd2,he,hm'⟩ := fields hm hl hg
    obtain ⟨_,hw,hwt,_⟩ := listTest hm' hx hg
    cases hw
    have ha := (widths hm).2
    simp only [List.length_cons,Nat.mul_succ] at hk ht
    by_cases h3 : k+3 ≤ sp
    · have hem : xs ≠ [] := by intro h; subst xs; simp at hk; omega
      let y := t.memory (a+bytes_in_word)
      let u := advance c t a wt nf hdr ptr l1 l2 sp k
      obtain ⟨d0,d1,d2,hm3⟩ := memThree (Word hdr) y (Word (bump c ptr)) hm' hf hn h3
      have hm4 := memory_rel_tl _ _ _ _ _ _ _ _ _ _ (memory_rel_swap _ _ _ _ _ _ _ _ _ _ _ hm3)
      have ev := moreStep (a := a) (wt := wt) ha h0 h2 h6 h8 h10 d2 h3 hc (by omega)
        (fun hw => hem (hwt.mp hw))
      have rg := regsNext c t a wt nf hdr ptr l1 l2 sp k
      obtain ⟨m,ww,sx,hev,bl,br,hmem⟩ := ih (t := u) (k := k+3)
        hm4 hem hx rg (by omega) hf (nextAddr hn) hc hc' (by change xs.length ≤ t.clock - 1; omega)
      rw [topNext] at br
      refine ⟨m,ww,sx,?_,bl,br,?_⟩
      · rw [enough hm hg hb h0 h4 h8 hr hd1 hd2 he h3 h2 h6 d0 d1,ev,hev,checked_twice]
        have hclk : t.clock - 1 - ((sp-(k+3))/3+1) = t.clock - ((sp-k)/3+1) := by omega
        simp only [u,advance,enterEq,hclk]
      · rw [hz,show (sp-k)/3 = (sp-(k+3))/3+1 by omega, block_drop]
        exact hmem
    · obtain ⟨bl,br⟩ := lenPeaks t
      refine ⟨t.memory,w,peak t AppendLenLoop_location,?_,bl,br,?_⟩
      · rw [mainShort hm hg hb h0 h4 h8 hr hd1 hd2 he (by omega) hc' (by omega),
          enterEq,show (sp-k)/3 = 0 by omega]
      · simpa only [show (sp-k)/3 = 0 by omega, block_drop,THE] using hm

end
end Aux.M19PartE
