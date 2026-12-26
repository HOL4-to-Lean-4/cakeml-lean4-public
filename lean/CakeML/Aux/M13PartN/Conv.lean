import CakeML.Aux.M13PartN.Basic

/-! One induction over `word_to_stack.comp` for all inductive program conventions. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

def destOk (b : Nat) (d : Sum Nat Nat) : Prop := ∀ r, d = .inr r → r ≤ b

/-- `P` is closed under the program shapes built by `comp`; `W` is the source condition. -/
structure Conv (conf : asm_config) (perf : Bool) (kf : Nat × Nat × Nat)
    (P : stackLang.prog → Prop) (W : wordLang.prog → Prop) : Prop where
  seq : ∀ p q, P (.Seq p q) ↔ P p ∧ P q
  skip : P .Skip
  tick : P .Tick
  brk : ∀ n, P (.Break n)
  cont : ∀ n, P (.Continue n)
  loop : ∀ p, P p → P (.Loop p)
  ite : ∀ c r ri p q, r ≤ kf.1+1 → (∀ n, ri = .Reg n → n ≤ kf.1+1) → P p → P q → P (.If c r ri p q)
  load : ∀ r n, r ≤ kf.1+1 → P (.StackLoad r n)
  store : ∀ r n, r ≤ kf.1+1 → P (.StackStore r n)
  const : ∀ r c, r ≤ kf.1+1 → P (.Inst (.Const r c))
  const1 : ∀ c, P (.Inst (.Const 1 c))
  move : ∀ a b, a ≤ kf.1+1 → b ≤ kf.1+1 → P (.Inst (.Arith (.Binop .Or a b (.Reg b))))
  ret : ∀ r, r ≤ kf.1+1 → P (.Return r)
  get : ∀ r n, r ≤ kf.1+1 → P (.Get r n)
  set : ∀ s r, r ≤ kf.1+1 → s ≠ .BitmapBase → P (.Set s r)
  locv : ∀ r a b, r ≤ kf.1+1 → P (.LocValue r a b)
  size : ∀ r, r ≤ kf.1+1 → P (.StackGetSize r)
  salloc : ∀ n, P (.StackAlloc n)
  sfree : ∀ n, P (.StackFree n)
  alloc : P (.Alloc 1)
  sconsts : P (.StoreConsts kf.1 (kf.1+1) (some wordLang.store_consts_stub_location))
  dbw : ∀ a b, a ≤ kf.1+1 → b ≤ kf.1+1 → P (.DataBufferWrite a b)
  callN : ∀ d, destOk (kf.1+1) d → P (.Call none d none)
  callR : ∀ d p a b, destOk (kf.1+1) d → P p → P (.Call (some (p,0,a,b)) d none)
  callH : ∀ d p a b q a' b', destOk (kf.1+1) d → P p → P q → P (.Call (some (p,0,a,b)) d (some (q,a',b')))
  pinst : perf = true → ∀ i, P (.Inst i)
  inst : ∀ i, W (.Inst i) → P (wInst (asm.arch_wordsize conf.ISA) i kf)
  share : ∀ op v e a, W (.ShareInst op v e) → wordLang.exp_to_addr e = some a → P (wShareInst op v a kf)
  heap : ∀ b d s, W (.OpCurrHeap b d s) →
    P (wRegWrite1 (fun d => .OpCurrHeap b d (wReg1 s kf).2) d kf)
  install : ∀ r1 r2 r3 r4 r5 l, W (.Install r1 r2 r3 r4 r5 l) → ∀ a b, a ≤ kf.1+1 → b ≤ kf.1+1 →
    P (.Install (r1/2) (r2/2) (r3/2) a b 0)
  ffi : ∀ i r1 r2 r3 r4 l, W (.FFI i r1 r2 r3 r4 l) → P (.FFI i (r1/2) (r2/2) (r3/2) (r4/2) 0)
  wmust : ∀ p, W (.MustTerminate p) → W p
  wseq : ∀ p q, W (.Seq p q) → W p ∧ W q
  wif : ∀ c r ri p q, W (.If c r ri p q) → W p ∧ W q
  wloop : ∀ a p b, W (.Loop a p b) → W p
  wcallR : ∀ vs l p a b d as h, W (.Call (some (vs,l,p,a,b)) d as h) → W p
  wcallH : ∀ x d as v q a b, W (.Call (some x) d as (some (v,q,a,b))) → W q

theorem wReg1_le (r : Nat) (kf : Nat × Nat × Nat) : (wReg1 r kf).2 ≤ kf.1 + 1 := by
  unfold wReg1; dsimp only; split <;> dsimp only <;> omega

theorem wReg2_le (r : Nat) (kf : Nat × Nat × Nat) : (wReg2 r kf).2 ≤ kf.1 + 1 := by
  unfold wReg2; dsimp only; split <;> dsimp only <;> omega

theorem wReg1_mem (r : Nat) (kf : Nat × Nat × Nat) : ∀ x ∈ (wReg1 r kf).1, x.1 ≤ kf.1 + 1 := by
  unfold wReg1; dsimp only; split <;> simp

theorem wReg2_mem (r : Nat) (kf : Nat × Nat × Nat) : ∀ x ∈ (wReg2 r kf).1, x.1 ≤ kf.1 + 1 := by
  unfold wReg2; dsimp only; split <;> simp

theorem dest_ok (d : Option Nat) (a : List Nat) (kf : Nat × Nat × Nat) :
    destOk (kf.1+1) (call_dest d a kf).2 := by
  cases d with
  | some d => intro r h; simp [call_dest] at h
  | none =>
    unfold call_dest; dsimp only
    cases h : a.getLast? with
    | none => intro r h; simp at h
    | some x => intro r h; cases h; exact wReg2_le x kf

variable {conf : asm_config} {perf : Bool} {kf : Nat × Nat × Nat}
  {P : stackLang.prog → Prop} {W : wordLang.prog → Prop}

namespace Conv

theorem loads (C : Conv conf perf kf P W) (l : List (Nat × Nat)) (p : stackLang.prog)
    (hl : ∀ x ∈ l, x.1 ≤ kf.1+1) (hp : P p) : P (wStackLoad l p) := by
  induction l with
  | nil => exact hp
  | cons x xs ih =>
    exact (C.seq _ _).2 ⟨C.load _ _ (hl x (by simp)), ih (fun y hy => hl y (by simp [hy]))⟩

theorem loads1 (C : Conv conf perf kf P W) {r : Nat} {p : stackLang.prog} (hp : P p) :
    P (wStackLoad (wReg1 r kf).1 p) := C.loads _ _ (wReg1_mem r kf) hp

theorem loads12 (C : Conv conf perf kf P W) {r s : Nat} {p : stackLang.prog} (hp : P p) :
    P (wStackLoad ((wReg1 r kf).1 ++ (wReg2 s kf).1) p) := by
  apply C.loads _ _ _ hp
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact wReg1_mem r kf x h
  · exact wReg2_mem s kf x h

theorem write1 (C : Conv conf perf kf P W) {g : Nat → stackLang.prog} {r : Nat}
    (h : ∀ x, x ≤ kf.1 → P (g x)) : P (wRegWrite1 g r kf) := by
  unfold wRegWrite1; dsimp only; split
  · exact h _ (by omega)
  · exact (C.seq _ _).2 ⟨h _ (Nat.le_refl _), C.store _ _ (by omega)⟩

theorem moveSingle (C : Conv conf perf kf P W) (x : Sum Nat Nat × Sum Nat Nat)
    (h1 : ∀ a, x.1 = .inl a → a ≤ kf.1+1) (h2 : ∀ a, x.2 = .inl a → a ≤ kf.1+1) :
    P (wMoveSingle x kf) := by
  obtain ⟨k, f, f'⟩ := kf
  rcases x with ⟨a | a, b | b⟩
  · exact C.move _ _ (h1 _ rfl) (h2 _ rfl)
  · exact C.load _ _ (h1 _ rfl)
  · exact C.store _ _ (h2 _ rfl)
  · exact (C.seq _ _).2 ⟨C.load _ _ (by simp), C.store _ _ (by simp)⟩

theorem moveAux (C : Conv conf perf kf P W) : ∀ xs : List (Sum Nat Nat × Sum Nat Nat),
    (∀ x ∈ xs, (∀ a, x.1 = .inl a → a ≤ kf.1+1) ∧ (∀ a, x.2 = .inl a → a ≤ kf.1+1)) →
    P (wMoveAux xs kf)
  | [], _ => by simpa [wMoveAux] using C.skip
  | [x], h => by
      simp only [wMoveAux]
      exact C.moveSingle x (h x (by simp)).1 (h x (by simp)).2
  | x :: y :: ys, h => by
      simp only [wMoveAux]
      exact (C.seq _ _).2 ⟨C.moveSingle x (h x (by simp)).1 (h x (by simp)).2,
        C.moveAux (y :: ys) (fun z hz => h z (by simp [List.mem_cons] at hz ⊢; exact .inr hz))⟩

theorem format_le (k : Nat) (o : Option Nat) (a : Nat) (h : format_var k o = .inl a) : a ≤ k+1 := by
  unfold format_var at h
  split at h
  · cases h; omega
  · split at h <;> cases h; omega

theorem wmove (C : Conv conf perf kf P W) (xs : List (Nat × Nat)) : P (wMove xs kf) := by
  unfold wMove
  apply C.moveAux
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨fun a h => format_le _ _ _ h, fun a h => format_le _ _ _ h⟩

theorem live (C : Conv conf perf kf P W) (bits : Nat) (l : cutsets) (bs : misc.app_list Nat × Nat) :
    P (wLive bits l bs kf).1 := by
  unfold wLive; split
  · exact C.skip
  · exact (C.seq _ _).2 ⟨C.const _ _ (by omega), C.store _ _ (by omega)⟩

theorem smove (C : Conv conf perf kf P W) (n a b : Nat) (p : stackLang.prog) (hp : P p) :
    P (stack_move n a b kf.1 p) := by
  induction n generalizing a with
  | zero => exact hp
  | succ n ih => exact (C.seq _ _).2 ⟨ih _, (C.seq _ _).2 ⟨C.load _ _ (by omega), C.store _ _ (by omega)⟩⟩

theorem retAux (C : Conv conf perf kf P W) (f n : Nat) : P (copy_ret_aux kf.1 f n) := by
  induction n with
  | zero => exact C.skip
  | succ n ih =>
    simp only [copy_ret_aux, stackLang.list_Seq]
    exact (C.seq _ _).2 ⟨C.load _ _ (by omega), (C.seq _ _).2 ⟨C.store _ _ (by omega), ih⟩⟩

theorem free (C : Conv conf perf kf P W) (n : Nat) {p : stackLang.prog} (hp : P p) :
    P (SeqStackFree n p) := by
  unfold SeqStackFree; split
  · exact hp
  · exact (C.seq _ _).2 ⟨C.sfree _, hp⟩

theorem cret (C : Conv conf perf kf P W) (b : Bool) (vs : List Nat) {p : stackLang.prog} (hp : P p) :
    P (copy_ret perf b kf vs p) := by
  unfold copy_ret; dsimp only; split
  · exact hp
  · exact (C.seq _ _).2 ⟨C.retAux _ _, C.free _ hp⟩

theorem cdest (C : Conv conf perf kf P W) (d : Option Nat) (a : List Nat) :
    P (call_dest d a kf).1 := by
  cases d with
  | some d => exact C.skip
  | none =>
    unfold call_dest; dsimp only
    cases h : a.getLast? with
    | none => exact C.skip
    | some x => exact C.loads _ _ (wReg2_mem x kf) C.skip

theorem args (C : Conv conf perf kf P W) (d : Sum Nat Nat) (n : Nat) : P (StackArgs d n kf) :=
  C.smove _ _ _ _ (C.salloc _)

theorem hargs (C : Conv conf perf kf P W) (d : Sum Nat Nat) (n : Nat) :
    P (StackHandlerArgs perf d n kf) :=
  C.smove _ _ _ _ (C.salloc _)

theorem pre (C : Conv conf perf kf P W) (a b : Nat) :
    P (if perf then perf_call_prefix a b kf.1 else .Skip) := by
  cases hp : perf
  · exact C.skip
  · simp only [perf_call_prefix, stackLang.list_Seq, if_true, C.seq]
    exact ⟨C.locv _ _ _ (by omega), C.pinst hp _, C.pinst hp _, C.pinst hp _, C.pinst hp _⟩

theorem suf (C : Conv conf perf kf P W) : P (if perf then perf_call_suffix else .Skip) := by
  cases hp : perf
  · exact C.skip
  · simp only [perf_call_suffix, stackLang.list_Seq, if_true, C.seq]
    exact ⟨C.pinst hp _, C.pinst hp _⟩

theorem push (C : Conv conf perf kf P W) (a b : Nat) : P (PushHandler perf a b kf) := by
  have e : P (if perf then stackLang.list_Seq [.Inst (.Arith (.Binop .Or kf.1 perf_rsp (.Reg perf_rsp))), .StackStore kf.1 3, .Inst (.Arith (.Binop .Or kf.1 perf_rbp (.Reg perf_rbp))), .StackStore kf.1 4] else .Skip) := by
    cases hp : perf
    · exact C.skip
    · simp only [stackLang.list_Seq, if_true, C.seq]
      exact ⟨C.pinst hp _, C.store _ _ (by omega), C.pinst hp _, C.store _ _ (by omega)⟩
  simp only [PushHandler, C.seq]
  exact ⟨C.salloc _, C.const _ _ (by omega), C.store _ _ (by omega), C.locv _ _ _ (by omega),
    C.store _ _ (by omega), C.get _ _ (by omega), C.store _ _ (by omega), e,
    C.size _ (by omega), C.set _ _ (by omega) (by simp)⟩

theorem pop (C : Conv conf perf kf P W) {p : stackLang.prog} (hp : P p) : P (PopHandler perf kf p) := by
  simp only [PopHandler, C.seq]
  exact ⟨C.load _ _ (by omega), C.set _ _ (by omega) (by simp), C.sfree _, hp⟩

end Conv

theorem le1 {r n : Nat} {kf : Nat × Nat × Nat} {l} (h : wReg1 r kf = (l, n)) : n ≤ kf.1 + 1 := by
  have := wReg1_le r kf; rw [h] at this; exact this

theorem le2 {r n : Nat} {kf : Nat × Nat × Nat} {l} (h : wReg2 r kf = (l, n)) : n ≤ kf.1 + 1 := by
  have := wReg2_le r kf; rw [h] at this; exact this

theorem Conv.ld1 (C : Conv conf perf kf P W) {r n : Nat} {l} {p : stackLang.prog}
    (h : wReg1 r kf = (l, n)) (hp : P p) : P (wStackLoad l p) := by
  have := C.loads1 (r := r) hp; rw [h] at this; exact this

theorem Conv.ld12 (C : Conv conf perf kf P W) {r s n m : Nat} {l l'} {p : stackLang.prog}
    (h : wReg1 r kf = (l, n)) (h' : wReg2 s kf = (l', m)) (hp : P p) : P (wStackLoad (l ++ l') p) := by
  have := C.loads12 (r := r) (s := s) hp; rw [h, h'] at this; exact this

theorem conv_comp (conf : asm_config) (perf : Bool) (p : wordLang.prog)
    (bs : misc.app_list Nat × Nat) (kf : Nat × Nat × Nat) (C : Conv conf perf kf P W) (hw : W p) :
    P (comp conf perf p bs kf).1 := by
  fun_induction comp conf perf p bs kf
  case case1 => exact C.skip
  case case2 => exact C.wmove _
  case case3 => exact C.inst _ hw
  case case4 h => exact C.ld1 h (C.free _ (C.ret _ (le1 h)))
  case case5 => exact C.callN _ (by simp [destOk])
  case case6 h =>
    have := C.heap _ _ _ hw
    rw [h] at this
    exact C.ld1 h this
  case case7 => exact C.tick
  case case8 => exact C.brk _
  case case9 => exact C.cont _
  case case10 ih => exact ih C (C.wmust _ hw)
  case case11 e1 _ _ e2 ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    exact (C.seq _ _).2 ⟨ih1 C (C.wseq _ _ hw).1, ih2 C (C.wseq _ _ hw).2⟩
  case case12 e0 _ _ e1 _ _ e2 _ _ _ e3 ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    have hw := C.wif _ _ _ _ _ hw
    refine C.ld12 e0 e3 (C.ite _ _ _ _ _ (le1 e0) ?_ (ih1 C hw.1) (ih2 C hw.2))
    intro n hn; cases hn; exact le2 e3
  case case13 e0 _ _ e1 _ _ e2 _ _ ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    have hw := C.wif _ _ _ _ _ hw
    refine C.ld1 e0 (C.ite _ _ _ _ _ (le1 e0) ?_ (ih1 C hw.1) (ih2 C hw.2))
    intro n hn; cases hn
  case case14 e0 _ _ e1 _ _ e2 _ _ _ ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    have hw := C.wif _ _ _ _ _ hw
    refine (C.seq _ _).2 ⟨C.const _ _ (Nat.le_refl _), C.ld1 e0 (C.ite _ _ _ _ _ (le1 e0) ?_ (ih1 C hw.1) (ih2 C hw.2))⟩
    intro n hn; cases hn; exact Nat.le_refl _
  case case15 e1 ih1 =>
    rw [e1] at ih1
    exact C.loop _ (ih1 C (C.wloop _ _ _ hw))
  case case16 => exact C.skip
  case case17 => exact C.skip
  case case18 => exact C.skip
  case case19 hn _ _ _ e => exact C.ld1 e (C.set _ _ (le1 e) hn)
  case case20 => exact C.skip
  case case21 => exact C.write1 (fun x hx => C.get _ _ (Nat.le_succ_of_le hx))
  case case22 d as _ _ kf q0 d' e =>
    have h1 := C.cdest d as
    have h2 := dest_ok d as kf
    rw [e] at h1 h2
    exact (C.seq _ _).2 ⟨h1, C.free _ (C.callN _ h2)⟩
  case case23 d as bs kf q0 d' e vs l r a b _ _ e1 _ _ e2 _ _ _ ih =>
    have h1 := C.cdest d as
    have h2 := dest_ok d as kf
    rw [e] at h1 h2
    have h3 := C.live (isa_bits conf) l bs
    rw [e1] at h3
    rw [e2] at ih
    have h4 := C.pre a b
    have h5 := C.suf
    exact (C.seq _ _).2 ⟨h1, (C.seq _ _).2 ⟨h3, (C.seq _ _).2 ⟨C.args _ _, (C.seq _ _).2 ⟨h4,
      C.callR _ _ _ _ h2 ((C.seq _ _).2 ⟨h5, C.cret _ _ (ih C (C.wcallR _ _ _ _ _ _ _ _ hw))⟩)⟩⟩⟩⟩
  case case24 d as bs kf q0 d' e vs l r a b _ _ e1 _ _ e2 _ _ _ hc h1' h2' _ _ _ e3 _ _ ih1 ih2 =>
    have h1 := C.cdest d as
    have h2 := dest_ok d as kf
    rw [e] at h1 h2
    have h3 := C.live (isa_bits conf) l bs
    rw [e1] at h3
    rw [e2] at ih1
    rw [e3] at ih2
    have h4 := C.pre a b
    have h5 := C.suf
    exact (C.seq _ _).2 ⟨h1, (C.seq _ _).2 ⟨h3, (C.seq _ _).2 ⟨C.push _ _, (C.seq _ _).2 ⟨C.hargs _ _,
      (C.seq _ _).2 ⟨h4, C.callH _ _ _ _ _ _ _ h2 ((C.seq _ _).2 ⟨h5, C.cret _ _
        (C.pop (ih1 C (C.wcallR _ _ _ _ _ _ _ _ hw)))⟩) (ih2 C (C.wcallH _ _ _ _ _ _ _ hw))⟩⟩⟩⟩⟩
  case case25 l bs _ _ _ e1 =>
    have h3 := C.live (isa_bits conf) l bs
    rw [e1] at h3
    exact (C.seq _ _).2 ⟨h3, C.alloc⟩
  case case26 => exact (C.seq _ _).2 ⟨C.const1 _, C.sconsts⟩
  case case27 => exact C.write1 (fun x hx => C.locv _ _ _ (Nat.le_succ_of_le hx))
  case case28 e1 _ _ e2 => exact C.ld12 e1 e2 (C.install _ _ _ _ _ _ hw _ _ (le1 e1) (le2 e2))
  case case29 e1 _ _ e2 => exact C.ld12 e1 e2 (C.dbw _ _ (le1 e1) (le2 e2))
  case case30 => exact C.ffi _ _ _ _ _ _ hw
  case case31 => exact C.skip
  case case32 e => exact C.share _ _ _ _ hw e
  case case33 e1 _ _ e2 =>
    refine C.ld12 e1 e2 (C.write1 (fun x hx => C.ite _ _ _ _ _ (le1 e1) ?_
      (C.const _ _ (by omega)) (C.const _ _ (by omega))))
    intro n hn; cases hn; exact le2 e2

end Aux.M13PartN
