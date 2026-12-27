import CakeML.Compiler.Encoders.Asm.AsmSem
import CakeML.Prelude.Numerals

open Classical
noncomputable section
namespace Aux.M16PartA
open HOL

theorem countdown (n k : Nat) :
    GENLIST (fun i => n + 1 - i) (k + 1) =
      (n + 1) :: GENLIST (fun i => n - i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [GENLIST, ih, SNOC, GENLIST, Nat.succ_sub_succ_eq_sub]

theorem fold_countdown {α : Type} (next : Nat → α → α) (s : α) (n k : Nat) :
    FOLDR next s (REVERSE (GENLIST (fun i => n + 1 - i) (k + 1))) =
      FOLDR next (next (n + 1) s) (REVERSE (GENLIST (fun i => n - i) k)) := by
  simp [countdown, FOLDR, REVERSE, List.foldr_append]

end Aux.M16PartA

namespace asmProps
open HOL asmSem

variable {α β γ δ : Type}

/- HOL4: offset_monotonic enc c (a1:int) (a2:int) i1 i2 <=>
  asm_ok i1 c /\ asm_ok i2 c ==>
  (0 <= a1 /\ 0 <= a2 /\ a1 <= a2 ==> LENGTH (enc i1) <= LENGTH (enc i2)) /\
  (a1 < 0 /\ a2 < 0 /\ a2 <= a1 ==> LENGTH (enc i1) <= LENGTH (enc i2)) -/
def offset_monotonic (enc : asm.asm → List α) (c : asm.asm_config)
    (a1 a2 : Int) (i1 i2 : asm.asm) : Prop :=
  asm.asm_ok i1 c ∧ asm.asm_ok i2 c →
  (0 ≤ a1 ∧ 0 ≤ a2 ∧ a1 ≤ a2 → (enc i1).length ≤ (enc i2).length) ∧
  (a1 < 0 ∧ a2 < 0 ∧ a2 ≤ a1 → (enc i1).length ≤ (enc i2).length)

/- HOL4: enc_ok (c : asm_config) <=>
    (* code alignment and length *)
    (2 EXP c.code_alignment = LENGTH (c.encode (Inst Skip))) /\
    (!w. (LENGTH (c.encode w) MOD 2 EXP c.code_alignment = 0) /\
          LENGTH (c.encode w) <> 0) /\
    (* label instantiation predictably affects length of code *)
    (!w1 w2. offset_monotonic c.encode c w1 w2 (Jump w1) (Jump w2)) /\
    (!cmp r ri w1 w2.
       offset_monotonic c.encode c w1 w2
          (JumpCmp cmp r ri w1) (JumpCmp cmp r ri w2)) /\
    (!w1 w2. offset_monotonic c.encode c w1 w2 (Call w1) (Call w2)) /\
    (!w1 w2 r. offset_monotonic c.encode c w1 w2 (Loc r w1) (Loc r w2)) -/
def enc_ok (c : asm.asm_config) : Prop :=
  2 ^ c.code_alignment = (c.encode (.Inst .Skip)).length ∧
  (∀ w, (c.encode w).length % (2 ^ c.code_alignment) = 0 ∧ (c.encode w).length ≠ 0) ∧
  (∀ w1 w2, offset_monotonic c.encode c w1 w2 (.Jump w1) (.Jump w2)) ∧
  (∀ cmp r ri w1 w2, offset_monotonic c.encode c w1 w2
    (.JumpCmp cmp r ri w1) (.JumpCmp cmp r ri w2)) ∧
  (∀ w1 w2, offset_monotonic c.encode c w1 w2 (.Call w1) (.Call w2)) ∧
  (∀ w1 w2 r, offset_monotonic c.encode c w1 w2 (.Loc r w1) (.Loc r w2))

/- HOL4: Datatype:
  target =
    <| config : asm_config
     ; next : 'b -> 'b
     ; get_pc : 'b -> 'a word
     ; get_reg : 'b -> num -> 'a word
     ; get_fp_reg : 'b -> num -> word64
     ; get_byte : 'b -> 'a word -> word8
     ; state_ok : 'b -> bool
     ; proj : 'a word set -> 'b -> 'c
     |> -/
structure target (α β γ : Type) where
  config : asm.asm_config
  next : β → β
  get_pc : β → word α
  get_reg : β → Nat → word α
  get_fp_reg : β → Nat → word64
  get_byte : β → word α → word8
  state_ok : β → Prop
  proj : set (word α) → β → γ
  deriving Inhabited, Nonempty

namespace target

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with config updated_by f6 =
    target (f6 a) f f0 f1 f2 f3 f4 f5 -/
def config_fupd (f : asm.asm_config → asm.asm_config) (t : target α β γ) :=
  { t with config := f t.config }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with next updated_by f6 =
    target a (f6 f) f0 f1 f2 f3 f4 f5 -/
def next_fupd (f : (β → β) → β → β) (t : target α β γ) :=
  { t with next := f t.next }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with get_pc updated_by f6 =
    target a f (f6 f0) f1 f2 f3 f4 f5 -/
def get_pc_fupd (f : (β → word α) → β → word α) (t : target α β γ) :=
  { t with get_pc := f t.get_pc }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with get_reg updated_by f6 =
    target a f f0 (f6 f1) f2 f3 f4 f5 -/
def get_reg_fupd (f : (β → Nat → word α) → β → Nat → word α) (t : target α β γ) :=
  { t with get_reg := f t.get_reg }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with get_fp_reg updated_by f6 =
    target a f f0 f1 (f6 f2) f3 f4 f5 -/
def get_fp_reg_fupd (f : (β → Nat → word64) → β → Nat → word64) (t : target α β γ) :=
  { t with get_fp_reg := f t.get_fp_reg }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with get_byte updated_by f6 =
    target a f f0 f1 f2 (f6 f3) f4 f5 -/
def get_byte_fupd (f : (β → word α → word8) → β → word α → word8) (t : target α β γ) :=
  { t with get_byte := f t.get_byte }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with state_ok updated_by f6 =
    target a f f0 f1 f2 f3 (f6 f4) f5 -/
def state_ok_fupd (f : (β → Prop) → β → Prop) (t : target α β γ) :=
  { t with state_ok := f t.state_ok }

/- HOL4: target a f f0 f1 f2 f3 f4 f5 with proj updated_by f6 =
    target a f f0 f1 f2 f3 f4 (f6 f5) -/
def proj_fupd (f : (set (word α) → β → γ) → set (word α) → β → δ)
    (t : target α β γ) : target α β δ :=
  { t with proj := f t.proj }

end target

/- HOL4: target_CASE (target a0 a1 a2 a3 a4 a5 a6 a7) f = f a0 a1 a2 a3 a4 a5 a6 a7 -/
def target_CASE (t : target α β γ)
    (f : asm.asm_config → (β → β) → (β → word α) → (β → Nat → word α) →
      (β → Nat → word64) → (β → word α → word8) → (β → Prop) →
      (set (word α) → β → γ) → δ) : δ :=
  f t.config t.next t.get_pc t.get_reg t.get_fp_reg t.get_byte t.state_ok t.proj

/- HOL4: target_size f0 f1 f2 (target a0 a1 a2 a3 a4 a5 a6 a7) = 1 + asm_config_size a0 -/
def target_size (_f0 : α → Nat) (_f1 : β → Nat) (_f2 : γ → Nat) (t : target α β γ) : Nat :=
  let c := t.config
  -- Inline asm_config_size. The ISA and flags contribute zero and each offset pair one.
  1 + (1 + (c.code_alignment + (option_size id c.link_reg +
    (list_size id c.avoid_regs + (c.reg_count + (c.fp_reg_count + 6))))))

/- HOL4: targetMAP f (target a0 a1 a2 a3 a4 a5 a6 a7) =
    target a0 a1 a2 a3 a4 a5 a6 ($o f ∘ a7) -/
def targetMAP (f : γ → δ) (t : target α β γ) : target α β δ :=
  target.proj_fupd (fun p d ms => f (p d ms)) t

/- HOL4: targetSET (target a0 a1 a2 a3 a4 a5 a6 a7) =
    BIGUNION (IMAGE (flip IMAGE 𝕌(:β)) (flip IMAGE 𝕌(:α word -> bool) a7)) -/
def targetSET (t : target α β γ) : set γ :=
  BIGUNION (IMAGE (fun g => IMAGE g UNIV) (IMAGE t.proj UNIV))

/- HOL4: targetREL = (λR x y. ∃z. (∀p. p ∈ targetSET z ⇒ R (FST p) (SND p)) ∧
    targetMAP FST z = x ∧ targetMAP SND z = y) -/
def targetREL (R : γ → δ → Prop) (x : target α β γ) (y : target α β δ) : Prop :=
  ∃ z : target α β (γ × δ), (∀ p ∈ targetSET z, R p.1 p.2) ∧
    targetMAP Prod.fst z = x ∧ targetMAP Prod.snd z = y

namespace Aux

abbrev TargetRepr (α β γ : Type) :=
  asm.asm_config × (β → β) × (β → word α) × (β → Nat → word α) ×
  (β → Nat → word64) × (β → word α → word8) × (β → Prop) × (set (word α) → β → γ)

structure TargetRepresentations (α β : Type) where
  bij : (γ : Type) → HOL.Aux.DatatypeBijection (TargetRepr α β γ) (target α β γ)
  map_eq : ∀ (γ δ : Type) (f : γ → δ) t,
    let (a,b,c,d,e,g,h,p) := (bij γ).rep t
    targetMAP f t = (bij δ).abs (a,b,c,d,e,g,h,fun s ms => f (p s ms))
  set_eq : ∀ (γ : Type) t,
    let (_,_,_,_,_,_,_,p) := (bij γ).rep t
    targetSET t = BIGUNION (IMAGE (fun g => IMAGE g UNIV) (IMAGE p UNIV))

end Aux

/- HOL4: (∀a. target_ABS (target_REP a) = a) ∧ ∀r. (λx. T) r ⇔ target_REP (target_ABS r) = r
  targetMAP f = target_ABS ∘ (I ## I ## I ## I ## I ## I ## I ## $o ($o f)) ∘ target_REP
  targetSET (target a0 a1 a2 a3 a4 a5 a6 a7) =
    BIGUNION (IMAGE (flip IMAGE 𝕌(:β)) (flip IMAGE 𝕌(:α word -> bool) a7)) -/
opaque target_bij : Aux.TargetRepresentations α β := {
  bij := fun _ => {
    abs := fun (a,b,c,d,e,f,g,h) => ⟨a,b,c,d,e,f,g,h⟩
    rep := fun t => (t.config,t.next,t.get_pc,t.get_reg,t.get_fp_reg,t.get_byte,t.state_ok,t.proj)
    abs_rep := by intro t; rfl
    rep_abs := by intro r; rfl
  }
  map_eq := by intros; rfl
  set_eq := by intros; rfl
}

/- HOL4: ∀a. target_ABS (target_REP a) = a -/
def target_ABS := ((target_bij (α := α) (β := β)).bij γ).abs

/- HOL4: ∀r. (λx. T) r ⇔ target_REP (target_ABS r) = r -/
def target_REP := ((target_bij (α := α) (β := β)).bij γ).rep

/- HOL4: target_CONS = target_ABS -/
abbrev target_CONS := target_ABS (α := α) (β := β) (γ := γ)

/- HOL4: target_state_rel t s ms <=>
  t.state_ok ms /\ (t.get_pc ms = s.pc) /\
  (!a. a IN s.mem_domain ==> (t.get_byte ms a = s.mem a)) /\
  (!i. i < t.config.reg_count /\ ~MEM i t.config.avoid_regs ==>
       (t.get_reg ms i = s.regs i)) /\
  (!i. i < t.config.fp_reg_count ==> (t.get_fp_reg ms i = s.fp_regs i)) -/
def target_state_rel (t : target α β γ) (s : asm_state α) (ms : β) : Prop :=
  t.state_ok ms ∧ t.get_pc ms = s.pc ∧
  (∀ a ∈ s.mem_domain, t.get_byte ms a = s.mem a) ∧
  (∀ i, i < t.config.reg_count ∧ ¬MEM i t.config.avoid_regs → t.get_reg ms i = s.regs i) ∧
  (∀ i, i < t.config.fp_reg_count → t.get_fp_reg ms i = s.fp_regs i)

/- HOL4: target_ok t <=>
  enc_ok t.config /\
  !ms1 ms2 s.
    (t.proj s.mem_domain ms1 = t.proj s.mem_domain ms2) ==>
    (target_state_rel t s ms1 = target_state_rel t s ms2) /\
    (t.state_ok ms1 = t.state_ok ms2) /\
    (t.get_pc ms1 = t.get_pc ms2) /\
    (!a. a IN s.mem_domain ==> t.get_byte ms1 a = t.get_byte ms2 a) -/
def target_ok (t : target α β γ) : Prop :=
  enc_ok t.config ∧
  ∀ ms1 ms2 (s : asm_state α),
    t.proj s.mem_domain ms1 = t.proj s.mem_domain ms2 →
    (target_state_rel t s ms1 ↔ target_state_rel t s ms2) ∧
    (t.state_ok ms1 ↔ t.state_ok ms2) ∧
    t.get_pc ms1 = t.get_pc ms2 ∧
    (∀ a ∈ s.mem_domain, t.get_byte ms1 a = t.get_byte ms2 a)

/- HOL4: interference_ok env proj <=> !i:num ms. proj (env i ms) = proj ms -/
def interference_ok (env : Nat → α → α) (proj : α → β) : Prop :=
  ∀ i ms, proj (env i ms) = proj ms

/- HOL4: (all_pcs 0n a k = {}) ∧
  (all_pcs n a k = a INSERT all_pcs (n-(2 ** k)) (a + n2w (2 ** k)) k) -/
def all_pcs (n : Nat) (a : word α) (k : Nat) : set (word α) :=
  match n with
  | 0 => EMPTY
  | m + 1 => INSERT a (all_pcs (m + 1 - 2 ^ k) (a + n2w (2 ^ k)) k)
termination_by n
decreasing_by exact Nat.sub_lt (Nat.succ_pos _) (Nat.pow_pos (by decide))

/- HOL4: (asserts 0 next ms _ Q <=> Q (next 0 ms)) /\
  (asserts (SUC n) next ms P Q <=>
     let ms' = next (SUC n) ms in P ms' /\ asserts n next ms' P Q) -/
def asserts (n : Nat) (next : Nat → α → α) (ms : α) (P Q : α → Prop) : Prop :=
  match n with
  | 0 => Q (next 0 ms)
  | k + 1 =>
    let ms' := next (k + 1) ms
    P ms' ∧ asserts k next ms' P Q

/- HOL4: (asserts2 n fi fc ms P =
   if n = 0n then T else
     P ms (fc ms) ∧
     asserts2 (n-1) fi fc (fi n (fc ms)) P) -/
def asserts2 (n : Nat) (fi : Nat → β → α) (fc : α → β) (ms : α) (P : α → β → Prop) : Prop :=
  match n with
  | 0 => True
  | k + 1 => P ms (fc ms) ∧ asserts2 k fi fc (fi (k + 1) (fc ms)) P

/- HOL4: encoder_correct t <=>
    target_ok t /\
    !s1 i s2 ms.
      asm_step t.config s1 i s2 /\ target_state_rel t s1 ms ==>
      ?n. !env.
            interference_ok (env:num->'b->'b) (t.proj s1.mem_domain) ==>
            let pcs = all_pcs (LENGTH (t.config.encode i)) s1.pc in
            asserts n (\k s. env (n - k) (t.next s)) ms
              (\ms'. t.state_ok ms' /\
                     (∀pc. pc ∈ pcs 0 ⇒ t.get_byte ms' pc = t.get_byte ms pc) ∧
                     t.get_pc ms' IN pcs t.config.code_alignment)
              (\ms'. target_state_rel t s2 ms') ∧
            asserts2 (n + 1) (λk. env (n + 1 - k)) t.next ms
              (λms1 ms2. ∀x. x ∉ s1.mem_domain ⇒ t.get_byte ms1 x = t.get_byte ms2 x) -/
def encoder_correct (t : target α β γ) : Prop :=
  target_ok t ∧
  ∀ s1 i s2 ms, asm_step t.config s1 i s2 ∧ target_state_rel t s1 ms →
    ∃ n : Nat, ∀ env : Nat → β → β,
      interference_ok env (t.proj s1.mem_domain) →
      let pcs := all_pcs (t.config.encode i).length s1.pc
      asserts n (fun k s => env (n - k) (t.next s)) ms
        (fun ms' => t.state_ok ms' ∧
          (∀ pc ∈ pcs 0, t.get_byte ms' pc = t.get_byte ms pc) ∧
          t.get_pc ms' ∈ pcs t.config.code_alignment)
        (target_state_rel t s2) ∧
      asserts2 (n + 1) (fun k => env (n + 1 - k)) t.next ms
        (fun ms1 ms2 => ∀ x, x ∉ s1.mem_domain → t.get_byte ms1 x = t.get_byte ms2 x)

/- HOL4:
   all_pcs n a k = { a + n2w (i * (2 ** k)) | i | i * (2 ** k) < n }
-/
theorem all_pcs_thm (n : Nat) (a : word α) (k : Nat) :
    all_pcs n a k = (fun x => ∃ i : Nat, i * (2 ^ k) < n ∧ x = a + n2w (i * (2 ^ k))) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => funext x; simp [all_pcs, EMPTY]
    | succ n =>
      have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [all_pcs, ih _ (Nat.sub_lt (Nat.succ_pos n) hp)]
      funext x
      apply propext
      simp only [INSERT]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, by simp, by simp [n2w]⟩
        · refine ⟨i+1, ?_, ?_⟩
          · rw [Nat.succ_mul]; omega
          · rw [Aux.n2w_add', Nat.succ_mul, Nat.add_comm]
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => left; simp [n2w]
        | succ i =>
          right
          rw [Nat.succ_mul] at hi ⊢
          exact ⟨i, by omega, by rw [Aux.n2w_add', Nat.add_comm]⟩

/- HOL4:
   !xs pc. bytes_in_memory pc xs m d ==> all_pcs (LENGTH xs) pc k SUBSET d
-/
theorem bytes_in_memory_all_pcs (m : word α → word8) (d : set (word α)) (k : Nat) :
    ∀ (xs : List word8) (pc : word α),
      misc.bytes_in_memory pc xs m d → SUBSET (all_pcs xs.length pc k) d := by
  intro xs pc h
  rw [all_pcs_thm]
  rintro _ ⟨i, hi, rfl⟩
  exact misc.bytes_in_memory_in_domain pc xs m d _ ⟨h, hi⟩

/- HOL4:
   ∀k n next ms P Q. asserts n next ms P Q ∧ k < n ⇒
      P (FOLDR next ms (REVERSE (GENLIST ((-) n) (SUC k))))
-/
theorem asserts_IMP_FOLDR_COUNT_LIST_LESS :
    ∀ (k n : Nat) (next : Nat → α → α) (ms : α) (P Q : α → Prop),
      asserts n next ms P Q ∧ k < n →
      P (FOLDR next ms (REVERSE (GENLIST (fun i => n - i) (k + 1)))) := by
  intro k n next ms P Q
  induction n generalizing k ms with
  | zero => rintro ⟨_, h⟩; omega
  | succ n ih =>
    rintro ⟨h, hk⟩
    rw [asserts] at h
    rw [Aux.M16PartA.fold_countdown]
    cases k with
    | zero => exact h.1
    | succ k => exact ih k _ ⟨h.2, Nat.lt_of_succ_lt_succ hk⟩

/- HOL4:
   !n next s P Q.
      (!k. k <= n ==>
        (next k = next' k) ∧
        (P (FOLDR next s (REVERSE (GENLIST ((-) n) (SUC k)))) ⇒
         P' (FOLDR next s (REVERSE (GENLIST ((-) n) (SUC k)))))) ==>
      asserts n next s P Q ==>
      asserts n next' s P' Q
-/
theorem asserts_WEAKEN (next' : Nat → α → α) (P' : α → Prop) :
    ∀ (n : Nat) (next : Nat → α → α) (s : α) (P Q : α → Prop),
      (∀ k, k ≤ n →
        next k = next' k ∧
        (P (FOLDR next s (REVERSE (GENLIST (fun i => n - i) (k + 1)))) →
         P' (FOLDR next s (REVERSE (GENLIST (fun i => n - i) (k + 1)))))) →
      asserts n next s P Q →
      asserts n next' s P' Q := by
  intro n next s P Q
  induction n generalizing s with
  | zero =>
    intro h hs
    rw [asserts, ← (h 0 (by decide)).1]
    exact hs
  | succ n ih =>
    intro h hs
    rw [asserts] at hs
    rw [asserts, ← (h (n+1) (by omega)).1]
    refine ⟨(h 0 (by omega)).2 hs.1, ih _ ?_ hs.2⟩
    intro k hk
    have hstep := (h (k+1) (by omega)).2
    rw [Aux.M16PartA.fold_countdown] at hstep
    exact ⟨(h k (by omega)).1, hstep⟩

/- HOL4:
   asserts2 n fi fc ms P  ∧
   (∀k. k ≤ n ⇒ fi k = fi2 k)
  ⇒
   asserts2 n fi2 fc ms P
-/
theorem asserts2_change_interfer (n : Nat) (fi : Nat → β → α) (fc : α → β)
    (ms : α) (P : α → β → Prop) (fi2 : Nat → β → α) :
    asserts2 n fi fc ms P ∧ (∀ k, k ≤ n → fi k = fi2 k) →
    asserts2 n fi2 fc ms P := by
  induction n generalizing ms with
  | zero => intro _; trivial
  | succ n ih =>
    rintro ⟨h, he⟩
    rw [asserts2, he _ (Nat.le_refl _)] at h
    exact ⟨h.1, ih _ ⟨h.2, fun k hk => he k (by omega)⟩⟩

/- HOL4:
   1 ≤ n ∧ asserts2 n fi fc ms P ⇒ P ms (fc ms)
-/
theorem asserts2_first (n : Nat) (fi : Nat → β → α) (fc : α → β) (ms : α) (P : α → β → Prop) :
    1 ≤ n ∧ asserts2 n fi fc ms P → P ms (fc ms) := by
  rintro ⟨hn, h⟩
  cases n with
  | zero => omega
  | succ n => exact h.1

/- HOL4:
   ((asmSem$upd_pc x s).align = s.align) ∧
   ((asmSem$upd_pc x s).mem_domain = s.mem_domain) ∧
   ((asmSem$upd_pc x s).failed = s.failed) ∧
   ((asmSem$upd_pc x s).be = s.be) ∧
   ((asmSem$upd_pc x s).mem = s.mem) ∧
   ((asmSem$upd_pc x s).regs = s.regs) ∧
   ((asmSem$upd_pc x s).fp_regs = s.fp_regs) ∧
   ((asmSem$upd_pc x s).lr = s.lr) ∧
   ((asmSem$upd_pc x s).pc = x)
-/
theorem upd_pc_simps (x : word α) (s : asm_state α) :
    (upd_pc x s).align = s.align ∧
    (upd_pc x s).mem_domain = s.mem_domain ∧
    ((upd_pc x s).failed ↔ s.failed) ∧
    ((upd_pc x s).be ↔ s.be) ∧
    (upd_pc x s).mem = s.mem ∧
    (upd_pc x s).regs = s.regs ∧
    (upd_pc x s).fp_regs = s.fp_regs ∧
    (upd_pc x s).lr = s.lr ∧
    (upd_pc x s).pc = x := by
  exact ⟨rfl, rfl, Iff.rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4:
   !i v w s. (asm i w s).failed <=> (asm i v s).failed
-/
theorem asm_failed_ignore_new_pc :
    ∀ (i : asm.asm) (v w : word α) (s : asm_state α),
      (asmSem.asm i w s).failed ↔ (asmSem.asm i v s).failed := by
  intro i v w s
  cases i <;> try rfl
  simp only [asmSem.asm]
  split <;> rfl

/- HOL4:
   !i v w s. (asm i w s).mem = (asm i v s).mem
-/
theorem asm_mem_ignore_new_pc :
    ∀ (i : asm.asm) (v w : word α) (s : asm_state α),
      (asmSem.asm i w s).mem = (asmSem.asm i v s).mem := by
  intro i v w s
  cases i <;> try rfl
  simp only [asmSem.asm]
  split <;> rfl

/- HOL4:
  !n a s. ((SND (read_mem_word a n s)).be = s.be) /\
            ((SND (read_mem_word a n s)).lr = s.lr) /\
            ((SND (read_mem_word a n s)).align = s.align) /\
            ((SND (read_mem_word a n s)).mem_domain = s.mem_domain)
-/
theorem SND_read_mem_word_consts {α₁ α₂ α₃ α₄ β : Type} :
    ∀ (n : Nat) (a : word β) (s : asm_state β),
      ((read_mem_word (α := α₁) a n s).2.be ↔ s.be) ∧
      (read_mem_word (α := α₂) a n s).2.lr = s.lr ∧
      (read_mem_word (α := α₃) a n s).2.align = s.align ∧
      (read_mem_word (α := α₄) a n s).2.mem_domain = s.mem_domain := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨Iff.rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro a s
    exact ih (if s.be then a - 1 else a + 1) s

/-- `SND_read_mem_word_consts` with one word type for all four facts, as a rewrite rule. -/
theorem SND_read_mem_word_consts_same {α β : Type} (n : Nat) (a : word β) (s : asm_state β) :
    ((read_mem_word (α := α) a n s).2.be ↔ s.be) ∧
      (read_mem_word (α := α) a n s).2.lr = s.lr ∧
      (read_mem_word (α := α) a n s).2.align = s.align ∧
      (read_mem_word (α := α) a n s).2.mem_domain = s.mem_domain :=
  SND_read_mem_word_consts n a s

/- HOL4:
  !n a w s. ((write_mem_word a n w s).be = s.be) /\
              ((write_mem_word a n w s).lr = s.lr) /\
              ((write_mem_word a n w s).align = s.align) /\
              ((write_mem_word a n w s).mem_domain = s.mem_domain)
-/
theorem write_mem_word_consts :
    ∀ (n : Nat) (a : word α) (w : word β) (s : asm_state α),
      ((write_mem_word a n w s).be ↔ s.be) ∧
      (write_mem_word a n w s).lr = s.lr ∧
      (write_mem_word a n w s).align = s.align ∧
      (write_mem_word a n w s).mem_domain = s.mem_domain := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => ⟨Iff.rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro a w s
    exact ih (if s.be then a - 1 else a + 1) (word_lsr w 8) s

/- HOL4:
   ((binop_upd a b c d x).mem_domain = x.mem_domain) ∧
   ((binop_upd a b c d x).align = x.align) ∧
   ((binop_upd a b c d x).failed = x.failed) ∧
   ((binop_upd a b c d x).mem = x.mem) ∧
   ((binop_upd a b c d x).lr = x.lr) ∧
   ((binop_upd a b c d x).be = x.be)
-/
theorem binop_upd_consts (a : asm.reg) (b : asm.binop) (c d : word α) (x : asm_state α) :
    (binop_upd a b c d x).mem_domain = x.mem_domain ∧
    (binop_upd a b c d x).align = x.align ∧
    ((binop_upd a b c d x).failed ↔ x.failed) ∧
    (binop_upd a b c d x).mem = x.mem ∧
    (binop_upd a b c d x).lr = x.lr ∧
    ((binop_upd a b c d x).be ↔ x.be) := by
  cases b <;> exact ⟨rfl, rfl, Iff.rfl, rfl, rfl, Iff.rfl⟩

/- HOL4:
   ((arith_upd a x).mem_domain = x.mem_domain) ∧
   ((arith_upd a x).align = x.align) ∧
   ((arith_upd a x).mem = x.mem) ∧
   ((arith_upd a x).lr = x.lr) ∧
   ((arith_upd a x).be = x.be)
-/
theorem arith_upd_consts (a : asm.arith) (x : asm_state α) :
    (arith_upd a x).mem_domain = x.mem_domain ∧
    (arith_upd a x).align = x.align ∧
    (arith_upd a x).mem = x.mem ∧
    (arith_upd a x).lr = x.lr ∧
    ((arith_upd a x).be ↔ x.be) := by
  cases a with
  | Binop b r r' ri =>
    obtain ⟨hd, ha, _, hm, hl, hb⟩ :=
      binop_upd_consts r b (read_reg r' x) (reg_imm ri x) x
    exact ⟨hd, ha, hm, hl, hb⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩

/- HOL4:
   ((fp_upd a x).mem_domain = x.mem_domain) ∧
   ((fp_upd a x).align = x.align) ∧
   ((fp_upd a x).mem = x.mem) ∧
   ((fp_upd a x).lr = x.lr) ∧
   ((fp_upd a x).be = x.be)
-/
theorem fp_upd_consts (a : asm.fp) (x : asm_state α) :
    (fp_upd a x).mem_domain = x.mem_domain ∧
    (fp_upd a x).align = x.align ∧
    (fp_upd a x).mem = x.mem ∧
    (fp_upd a x).lr = x.lr ∧
    ((fp_upd a x).be ↔ x.be) := by
  cases a <;> try exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩
  all_goals
    simp only [fp_upd]
    repeat' first | exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩ | split

/- HOL4:
   !i w s. ((asm i w s).be = s.be) /\
            ((asm i w s).lr = s.lr) /\
            ((asm i w s).align = s.align) /\
            ((asm i w s).mem_domain = s.mem_domain)
-/
theorem asm_consts :
    ∀ (i : asm.asm) (w : word α) (s : asm_state α),
      ((asmSem.asm i w s).be ↔ s.be) ∧
      (asmSem.asm i w s).lr = s.lr ∧
      (asmSem.asm i w s).align = s.align ∧
      (asmSem.asm i w s).mem_domain = s.mem_domain := by
  intro i w s
  cases i with
  | Inst j =>
    cases j with
    | Arith a =>
      obtain ⟨hd, ha, _, hl, hb⟩ := arith_upd_consts a s
      exact ⟨hb, hl, ha, hd⟩
    | FP f =>
      obtain ⟨hd, ha, _, hl, hb⟩ := fp_upd_consts f s
      exact ⟨hb, hl, ha, hd⟩
    | Mem m r a =>
      cases m <;>
        simp only [asmSem.asm, upd_pc, inst, mem_op, mem_load, mem_store,
          «assert», upd_reg, SND_read_mem_word_consts_same, write_mem_word_consts, and_self]
    | _ => exact ⟨Iff.rfl, rfl, rfl, rfl⟩
  | JumpCmp cmp r ri l =>
    simp only [asmSem.asm]
    split <;> exact ⟨Iff.rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨Iff.rfl, rfl, rfl, rfl⟩

end asmProps
end

/-! ## More theorems of the script -/

namespace asmProps
open Classical
open HOL
open asm (addr asm_config memop)
open asmSem (asm_state asm_step mem_op read_mem_word write_mem_word)
open misc (all_words bytes_in_memory read_bytearray)

/- HOL4: ∀c i s1 s2 s3. asm_step c s1 i s2 ∧ asm_step c s1 i s3 ⇒ s2 = s3 -/
theorem asm_deterministic {α : Type} (c : asm_config) (i : asm.asm) (s1 : asm_state α) (s2 : asm_state α) (s3 : asm_state α) :
    asm_step c s1 i s2 ∧ asm_step c s1 i s3 → s2 = s3 := by
  rintro ⟨h₂, h₃⟩
  exact h₂.2.2.2.2.1.symm.trans h₃.2.2.2.2.1

/- HOL4: ∀p n m ba m' md.
    n = LENGTH ba ∧ (∀k. k ∈ all_words p n ⇒ k ∈ md ∧ m k = SOME (m' k)) ∧ read_bytearray p n m = SOME ba ⇒
    bytes_in_memory p ba m' md -/
theorem read_bytearray_IMP_bytes_in_memory {α : Type} (p : word α) (n : Nat) (m : word α → Option (word (Fin 8))) (ba : List (word (Fin 8))) (m' : word α → word (Fin 8)) (md : word α → Prop) :
    n = LENGTH ba ∧
        (∀ (k : word α), IN k (all_words p n) → IN k md ∧ m k = some (m' k)) ∧ read_bytearray p n m = some ba →
      bytes_in_memory p ba m' md := by
  rintro ⟨rfl, hall, hread⟩
  induction ba generalizing p with
  | nil => trivial
  | cons b bs ih =>
    change ∀ k, IN k (INSERT p (all_words (p + 1) bs.length)) → _ at hall
    obtain ⟨hp, hm⟩ := hall p (Or.inl rfl)
    change read_bytearray p (bs.length + 1) m = _ at hread
    rw [read_bytearray, hm] at hread
    cases hr : read_bytearray (p + 1) bs.length m with
    | none => rw [hr] at hread; contradiction
    | some ys =>
      simp only [hr, Option.some.injEq, List.cons.injEq] at hread
      obtain ⟨hb, rfl⟩ := hread
      exact ⟨hb, hp, ih _ (fun k hk => hall k (Or.inr hk)) hr⟩

/- HOL4: ∀t s ms.
    target_state_rel t s ms ⇔
    t.state_ok ms ∧ s.pc = t.get_pc ms ∧ (∀a. a ∈ s.mem_domain ⇒ s.mem a = t.get_byte ms a) ∧
    (∀i. i < t.config.reg_count ∧ ¬MEM i t.config.avoid_regs ⇒ s.regs i = t.get_reg ms i) ∧
    ∀i. i < t.config.fp_reg_count ⇒ s.fp_regs i = t.get_fp_reg ms i -/
theorem sym_target_state_rel {α β γ : Type} (t : target α β γ) (s : asm_state α) (ms : β) :
    target_state_rel t s ms =
      (target.state_ok t ms ∧
        asm_state.pc s = target.get_pc t ms ∧
          (∀ (a : word α), IN a (asm_state.mem_domain s) → asm_state.mem s a = target.get_byte t ms a) ∧
            (∀ (i : Nat),
                i < asm_config.reg_count (target.config t) ∧
                    ¬IN i (LIST_TO_SET (asm_config.avoid_regs (target.config t))) →
                  asm_state.regs s i = target.get_reg t ms i) ∧
              ∀ (i : Nat),
                i < asm_config.fp_reg_count (target.config t) → asm_state.fp_regs s i = target.get_fp_reg t ms i) := by
  unfold target_state_rel
  simp only [eq_comm, IN, LIST_TO_SET, MEM]
  <;> rfl

/- HOL4: (asserts 0 next s P Q ⇔ Q (next 0 s)) ∧
  (asserts 1 next s P Q ⇔ (let ms' = next 1 s in P ms' ∧ asserts 0 next ms' P Q)) ∧
  (asserts 2 next s P Q ⇔ (let ms' = next 2 s in P ms' ∧ asserts 1 next ms' P Q)) ∧
  (asserts 3 next s P Q ⇔ (let ms' = next 3 s in P ms' ∧ asserts 2 next ms' P Q)) ∧
  (asserts 4 next s P Q ⇔ (let ms' = next 4 s in P ms' ∧ asserts 3 next ms' P Q)) ∧
  (asserts 5 next s P Q ⇔ (let ms' = next 5 s in P ms' ∧ asserts 4 next ms' P Q)) ∧
  (asserts 6 next s P Q ⇔ (let ms' = next 6 s in P ms' ∧ asserts 5 next ms' P Q)) ∧
  (asserts 7 next s P Q ⇔ (let ms' = next 7 s in P ms' ∧ asserts 6 next ms' P Q)) ∧
  (asserts 8 next s P Q ⇔ (let ms' = next 8 s in P ms' ∧ asserts 7 next ms' P Q)) ∧
  (asserts 9 next s P Q ⇔ (let ms' = next 9 s in P ms' ∧ asserts 8 next ms' P Q)) ∧
  (asserts 10 next s P Q ⇔ (let ms' = next 10 s in P ms' ∧ asserts 9 next ms' P Q)) ∧
  (asserts 11 next s P Q ⇔ (let ms' = next 11 s in P ms' ∧ asserts 10 next ms' P Q)) ∧
  (asserts 12 next s P Q ⇔ (let ms' = next 12 s in P ms' ∧ asserts 11 next ms' P Q)) ∧
  (asserts 13 next s P Q ⇔ (let ms' = next 13 s in P ms' ∧ asserts 12 next ms' P Q)) ∧
  (asserts 14 next s P Q ⇔ (let ms' = next 14 s in P ms' ∧ asserts 13 next ms' P Q)) ∧
  (asserts 15 next s P Q ⇔ (let ms' = next 15 s in P ms' ∧ asserts 14 next ms' P Q)) ∧
  (asserts 16 next s P Q ⇔ (let ms' = next 16 s in P ms' ∧ asserts 15 next ms' P Q)) ∧
  (asserts 17 next s P Q ⇔ (let ms' = next 17 s in P ms' ∧ asserts 16 next ms' P Q)) ∧
  (asserts 18 next s P Q ⇔ (let ms' = next 18 s in P ms' ∧ asserts 17 next ms' P Q)) ∧
  (asserts 19 next s P Q ⇔ (let ms' = next 19 s in P ms' ∧ asserts 18 next ms' P Q)) -/
theorem asserts_eval {α : Type} (next : Nat → α → α) (s : α) (P : α → Prop) (Q : α → Prop) :
    asserts 0 next s P Q = Q (next 0 s) ∧
      (asserts 1 next s P Q =
          let ms' := next 1 s;
          P ms' ∧ asserts 0 next ms' P Q) ∧
        (asserts 2 next s P Q =
            let ms' := next 2 s;
            P ms' ∧ asserts 1 next ms' P Q) ∧
          (asserts 3 next s P Q =
              let ms' := next 3 s;
              P ms' ∧ asserts 2 next ms' P Q) ∧
            (asserts 4 next s P Q =
                let ms' := next 4 s;
                P ms' ∧ asserts 3 next ms' P Q) ∧
              (asserts 5 next s P Q =
                  let ms' := next 5 s;
                  P ms' ∧ asserts 4 next ms' P Q) ∧
                (asserts 6 next s P Q =
                    let ms' := next 6 s;
                    P ms' ∧ asserts 5 next ms' P Q) ∧
                  (asserts 7 next s P Q =
                      let ms' := next 7 s;
                      P ms' ∧ asserts 6 next ms' P Q) ∧
                    (asserts 8 next s P Q =
                        let ms' := next 8 s;
                        P ms' ∧ asserts 7 next ms' P Q) ∧
                      (asserts 9 next s P Q =
                          let ms' := next 9 s;
                          P ms' ∧ asserts 8 next ms' P Q) ∧
                        (asserts 10 next s P Q =
                            let ms' := next 10 s;
                            P ms' ∧ asserts 9 next ms' P Q) ∧
                          (asserts 11 next s P Q =
                              let ms' := next 11 s;
                              P ms' ∧ asserts 10 next ms' P Q) ∧
                            (asserts 12 next s P Q =
                                let ms' := next 12 s;
                                P ms' ∧ asserts 11 next ms' P Q) ∧
                              (asserts 13 next s P Q =
                                  let ms' := next 13 s;
                                  P ms' ∧ asserts 12 next ms' P Q) ∧
                                (asserts 14 next s P Q =
                                    let ms' := next 14 s;
                                    P ms' ∧ asserts 13 next ms' P Q) ∧
                                  (asserts 15 next s P Q =
                                      let ms' := next 15 s;
                                      P ms' ∧ asserts 14 next ms' P Q) ∧
                                    (asserts 16 next s P Q =
                                        let ms' := next 16 s;
                                        P ms' ∧ asserts 15 next ms' P Q) ∧
                                      (asserts 17 next s P Q =
                                          let ms' := next 17 s;
                                          P ms' ∧ asserts 16 next ms' P Q) ∧
                                        (asserts 18 next s P Q =
                                            let ms' := next 18 s;
                                            P ms' ∧ asserts 17 next ms' P Q) ∧
                                          asserts 19 next s P Q =
                                            let ms' := next 19 s;
                                            P ms' ∧ asserts 18 next ms' P Q := by
  repeat' first | apply And.intro | rfl

/- HOL4: ∀n next ms P Q. asserts n next ms P Q ⇒ Q (FOLDR next (next n ms) (COUNT_LIST n)) -/
theorem asserts_IMP_FOLDR_COUNT_LIST {α : Type} (n : Nat) (next : Nat → α → α) (ms : α) (P : α → Prop) (Q : α → Prop) :
    asserts n next ms P Q → Q (FOLDR next (next n ms) (COUNT_LIST n)) := by
  have hcount (k : Nat) : COUNT_LIST (k + 1) = COUNT_LIST k ++ [k] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      conv => lhs; rw [COUNT_LIST, ih, List.map_append]
      rfl
  induction n generalizing ms with
  | zero => exact fun h => h
  | succ n ih =>
    intro h
    rw [hcount]
    simp only [FOLDR, List.foldr_append, List.foldr_cons, List.foldr_nil]
    exact ih _ h.2

/- HOL4: asserts2 0 fi fc s P ∧ (asserts2 1 fi fc s P ⇔ P s (fc s) ∧ asserts2 0 fi fc (fi 1 (fc s)) P) ∧
  (asserts2 2 fi fc s P ⇔ P s (fc s) ∧ asserts2 1 fi fc (fi 2 (fc s)) P) ∧
  (asserts2 3 fi fc s P ⇔ P s (fc s) ∧ asserts2 2 fi fc (fi 3 (fc s)) P) ∧
  (asserts2 4 fi fc s P ⇔ P s (fc s) ∧ asserts2 3 fi fc (fi 4 (fc s)) P) ∧
  (asserts2 5 fi fc s P ⇔ P s (fc s) ∧ asserts2 4 fi fc (fi 5 (fc s)) P) ∧
  (asserts2 6 fi fc s P ⇔ P s (fc s) ∧ asserts2 5 fi fc (fi 6 (fc s)) P) ∧
  (asserts2 7 fi fc s P ⇔ P s (fc s) ∧ asserts2 6 fi fc (fi 7 (fc s)) P) ∧
  (asserts2 8 fi fc s P ⇔ P s (fc s) ∧ asserts2 7 fi fc (fi 8 (fc s)) P) ∧
  (asserts2 9 fi fc s P ⇔ P s (fc s) ∧ asserts2 8 fi fc (fi 9 (fc s)) P) ∧
  (asserts2 10 fi fc s P ⇔ P s (fc s) ∧ asserts2 9 fi fc (fi 10 (fc s)) P) ∧
  (asserts2 11 fi fc s P ⇔ P s (fc s) ∧ asserts2 10 fi fc (fi 11 (fc s)) P) ∧
  (asserts2 12 fi fc s P ⇔ P s (fc s) ∧ asserts2 11 fi fc (fi 12 (fc s)) P) ∧
  (asserts2 13 fi fc s P ⇔ P s (fc s) ∧ asserts2 12 fi fc (fi 13 (fc s)) P) ∧
  (asserts2 14 fi fc s P ⇔ P s (fc s) ∧ asserts2 13 fi fc (fi 14 (fc s)) P) ∧
  (asserts2 15 fi fc s P ⇔ P s (fc s) ∧ asserts2 14 fi fc (fi 15 (fc s)) P) ∧
  (asserts2 16 fi fc s P ⇔ P s (fc s) ∧ asserts2 15 fi fc (fi 16 (fc s)) P) ∧
  (asserts2 17 fi fc s P ⇔ P s (fc s) ∧ asserts2 16 fi fc (fi 17 (fc s)) P) ∧
  (asserts2 18 fi fc s P ⇔ P s (fc s) ∧ asserts2 17 fi fc (fi 18 (fc s)) P) ∧
  (asserts2 19 fi fc s P ⇔ P s (fc s) ∧ asserts2 18 fi fc (fi 19 (fc s)) P) ∧
  (asserts2 20 fi fc s P ⇔ P s (fc s) ∧ asserts2 19 fi fc (fi 20 (fc s)) P) -/
theorem asserts2_eval {α β : Type} (fi : Nat → β → α) (fc : α → β) (s : α) (P : α → β → Prop) :
    asserts2 0 fi fc s P ∧
      asserts2 1 fi fc s P = (P s (fc s) ∧ asserts2 0 fi fc (fi 1 (fc s)) P) ∧
        asserts2 2 fi fc s P = (P s (fc s) ∧ asserts2 1 fi fc (fi 2 (fc s)) P) ∧
          asserts2 3 fi fc s P = (P s (fc s) ∧ asserts2 2 fi fc (fi 3 (fc s)) P) ∧
            asserts2 4 fi fc s P = (P s (fc s) ∧ asserts2 3 fi fc (fi 4 (fc s)) P) ∧
              asserts2 5 fi fc s P = (P s (fc s) ∧ asserts2 4 fi fc (fi 5 (fc s)) P) ∧
                asserts2 6 fi fc s P = (P s (fc s) ∧ asserts2 5 fi fc (fi 6 (fc s)) P) ∧
                  asserts2 7 fi fc s P = (P s (fc s) ∧ asserts2 6 fi fc (fi 7 (fc s)) P) ∧
                    asserts2 8 fi fc s P = (P s (fc s) ∧ asserts2 7 fi fc (fi 8 (fc s)) P) ∧
                      asserts2 9 fi fc s P = (P s (fc s) ∧ asserts2 8 fi fc (fi 9 (fc s)) P) ∧
                        asserts2 10 fi fc s P = (P s (fc s) ∧ asserts2 9 fi fc (fi 10 (fc s)) P) ∧
                          asserts2 11 fi fc s P = (P s (fc s) ∧ asserts2 10 fi fc (fi 11 (fc s)) P) ∧
                            asserts2 12 fi fc s P = (P s (fc s) ∧ asserts2 11 fi fc (fi 12 (fc s)) P) ∧
                              asserts2 13 fi fc s P = (P s (fc s) ∧ asserts2 12 fi fc (fi 13 (fc s)) P) ∧
                                asserts2 14 fi fc s P = (P s (fc s) ∧ asserts2 13 fi fc (fi 14 (fc s)) P) ∧
                                  asserts2 15 fi fc s P = (P s (fc s) ∧ asserts2 14 fi fc (fi 15 (fc s)) P) ∧
                                    asserts2 16 fi fc s P = (P s (fc s) ∧ asserts2 15 fi fc (fi 16 (fc s)) P) ∧
                                      asserts2 17 fi fc s P = (P s (fc s) ∧ asserts2 16 fi fc (fi 17 (fc s)) P) ∧
                                        asserts2 18 fi fc s P = (P s (fc s) ∧ asserts2 17 fi fc (fi 18 (fc s)) P) ∧
                                          asserts2 19 fi fc s P = (P s (fc s) ∧ asserts2 18 fi fc (fi 19 (fc s)) P) ∧
                                            asserts2 20 fi fc s P = (P s (fc s) ∧ asserts2 19 fi fc (fi 20 (fc s)) P) := by
  refine ⟨True.intro, ?_⟩
  repeat' first | apply And.intro | rfl

/- HOL4: ∀n ms j. asserts2 n (λk. f) g ms P ∧ j < n ⇒ P (FUNPOW (f ∘ g) j ms) (g (FUNPOW (f ∘ g) j ms)) -/
theorem asserts2_every {α β : Type} (f : β → α) (g : α → β) (P : α → β → Prop) (n : Nat) (ms : α) (j : Nat) :
    asserts2 n (fun k => f) g ms P ∧ j < n → P (FUNPOW (f ∘ g) j ms) (g (FUNPOW (f ∘ g) j ms)) := by
  induction n generalizing ms j with
  | zero => rintro ⟨_, h⟩; omega
  | succ n ih =>
    rintro ⟨h, hj⟩
    cases j with
    | zero => exact h.1
    | succ j => exact ih (f (g ms)) j ⟨h.2, Nat.lt_of_succ_lt_succ hj⟩

/- HOL4: (λs1 s2. ∃i. asm_step c s1 i s2)꙳ s1 s2 ⇒
  s2.mem_domain = s1.mem_domain ∧ s2.lr = s1.lr ∧ s2.align = s1.align ∧ (s2.be ⇔ s1.be) -/
theorem RTC_asm_step_consts {α : Type} (c : asm_config) (s1 : asm_state α) (s2 : asm_state α) :
    RTC (fun s1 s2 => ∃ i, asm_step c s1 i s2) s1 s2 →
      asm_state.mem_domain s2 = asm_state.mem_domain s1 ∧
        asm_state.lr s2 = asm_state.lr s1 ∧ asm_state.align s2 = asm_state.align s1 ∧ asm_state.be s2 = asm_state.be s1 := by
  intro h
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | step s t u hst _ ih =>
    obtain ⟨i, _, _, _, _, rfl, _⟩ := hst
    obtain ⟨hb, hl, ha, hd⟩ := asm_consts i (s.pc + n2w (c.encode i).length) s
    exact ⟨ih.1.trans hd, ih.2.1.trans hl, ih.2.2.1.trans ha, ih.2.2.2.trans (propext hb)⟩

/- HOL4: ∀a k s w s'. read_mem_word a k s = (w,s') ⇒ s'.mem = s.mem -/
theorem read_mem_word_IMP_mem_eq {α β : Type} (a : word α) (k : Nat) (s : asm_state α) (w : word β) (s' : asm_state α) :
    read_mem_word a k s = (w, s') → asm_state.mem s' = asm_state.mem s := by
  intro h
  have hm : (read_mem_word (α := β) a k s).2.mem = s.mem := by
    clear h
    induction k generalizing a with
    | zero => rfl
    | succ k ih => exact ih (if s.be then a - 1 else a + 1)
  rw [h] at hm
  exact hm

/- HOL4: ∀k b a s. (write_mem_word b k a s).mem_domain = s.mem_domain -/
theorem write_mem_word_mem_domain {α β : Type} (k : Nat) (b : word α) (a : word β) (s : asm_state α) :
    asm_state.mem_domain (write_mem_word b k a s) = asm_state.mem_domain s := by
  exact (write_mem_word_consts k b a s).2.2.2

/- HOL4: ∀k b a s x. ¬(write_mem_word b k a s).failed ∧ x ∉ s.mem_domain ⇒ (write_mem_word b k a s).mem x = s.mem x -/
theorem write_mem_word_mem_eq {α β : Type} (k : Nat) (b : word α) (a : word β) (s : asm_state α) (x : word α) :
    ¬asm_state.failed (write_mem_word b k a s) ∧ ¬IN x (asm_state.mem_domain s) →
      asm_state.mem (write_mem_word b k a s) x = asm_state.mem s x := by
  induction k generalizing b a with
  | zero => intro _; rfl
  | succ k ih =>
    let b' := if s.be then b - 1 else b + 1
    let t := write_mem_word b' k (word_lsr a 8) s
    rintro ⟨hok, hx⟩
    change ¬(¬(b ∈ t.mem_domain) ∨ t.failed) at hok
    have hb : b ≠ x := by
      rintro rfl
      apply hok
      left
      rw [show t.mem_domain = s.mem_domain from write_mem_word_mem_domain _ _ _ _]
      exact hx
    change UPDATE b (w2w a) t.mem x = _
    rw [UPDATE, if_neg hb]
    exact ih b' _ ⟨fun hf => hok (Or.inr hf), hx⟩

/- HOL4: ∀m n a s x. x ∉ s.mem_domain ∧ ¬(mem_op m n a s).failed ⇒ (mem_op m n a s).mem x = s.mem x -/
theorem mem_op_outside_mem_domain {α : Type} (m : memop) (n : Nat) (a : addr) (s : asm_state α) (x : word α) :
    ¬IN x (asm_state.mem_domain s) ∧ ¬asm_state.failed (mem_op m n a s) →
      asm_state.mem (mem_op m n a s) x = asm_state.mem s x := by
  rintro ⟨hx, hok⟩
  have hread (b : word α) (k : Nat) : (read_mem_word (α := α) b k s).2.mem = s.mem :=
    read_mem_word_IMP_mem_eq b k s _ _ rfl
  cases m <;> simp only [mem_op, asmSem.mem_load, asmSem.mem_store, asmSem.«assert»,
    asmSem.upd_reg, hread] at hok ⊢
  all_goals exact write_mem_word_mem_eq _ _ _ s x ⟨fun hf => hok (Or.inr hf), hx⟩

/- HOL4: ∀i. x ∉ s.mem_domain ∧ ¬(inst i s).failed ⇒ (inst i s).mem x = s.mem x -/
theorem inst_outside_mem_domain {α : Type} (x : word α) (s : asm_state α) (i : asm.inst) :
    ¬IN x (asm_state.mem_domain s) ∧ ¬asm_state.failed (asmSem.inst i s) →
      asm_state.mem (asmSem.inst i s) x = asm_state.mem s x := by
  intro h
  cases i with
  | Mem m r a => exact mem_op_outside_mem_domain m r a s x h
  | Arith a => exact congrFun (arith_upd_consts a s).2.2.1 x
  | FP f => exact congrFun (fp_upd_consts f s).2.2.1 x
  | _ => rfl

/- HOL4: ∀i p s x. x ∉ s.mem_domain ∧ ¬(asm i p s).failed ⇒ (asm i p s).mem x = s.mem x -/
theorem asm_outside_mem_domain {α : Type} (i : asm.asm) (p : word α) (s : asm_state α) (x : word α) :
    ¬IN x (asm_state.mem_domain s) ∧ ¬asm_state.failed (asmSem.asm i p s) →
      asm_state.mem (asmSem.asm i p s) x = asm_state.mem s x := by
  intro h
  cases i with
  | Inst j => exact inst_outside_mem_domain x s j h
  | JumpCmp cmp r ri l =>
    simp only [asmSem.asm]
    split <;> rfl
  | _ => rfl

/- HOL4: asm_step c s1 i s2 ⇒ ∀x. x ∉ s1.mem_domain ⇒ s2.mem x = s1.mem x -/
theorem asm_step_outside_mem_domain {α : Type} (c : asm_config) (s1 : asm_state α) (i : asm.asm) (s2 : asm_state α) :
    asm_step c s1 i s2 → ∀ (x : word α), ¬IN x (asm_state.mem_domain s1) → asm_state.mem s2 x = asm_state.mem s1 x := by
  rintro ⟨_, _, _, _, rfl, hok, _⟩ x hx
  exact asm_outside_mem_domain i _ s1 x ⟨hx, hok⟩

/- HOL4: ∀s1 s2. (λs1 s2. ∃i. asm_step c s1 i s2)꙳ s1 s2 ⇒ ∀a. a ∉ s1.mem_domain ⇒ s2.mem a = s1.mem a -/
theorem RTC_asm_step_outside_mem_domain {α : Type} (c : asm_config) (s1 : asm_state α) (s2 : asm_state α) :
    RTC (fun s1 s2 => ∃ i, asm_step c s1 i s2) s1 s2 →
      ∀ (a : word α), ¬IN a (asm_state.mem_domain s1) → asm_state.mem s2 a = asm_state.mem s1 a := by
  intro h
  induction h with
  | refl => intros; rfl
  | step s t u hst _ ih =>
    obtain ⟨i, hi⟩ := hst
    intro a ha
    have hd : t.mem_domain = s.mem_domain :=
      (RTC_asm_step_consts c s t (.step s t t ⟨i, hi⟩ (.refl t))).1
    exact (ih a (by rw [hd]; exact ha)).trans (asm_step_outside_mem_domain c s i t hi a ha)


/- HOL4: (∀k a. all_pcs 0 a k = ∅) ∧ (∀v2 k a. all_pcs <..num comp'n..> a k = a INSERT all_pcs (<..num comp'n..> − 2 ** k) (a + n2w (2 ** k)) k) ∧
    ∀v2 k a. all_pcs <..num comp'n..> a k = a INSERT all_pcs (<..num comp'n..> − 2 ** k) (a + n2w (2 ** k)) k
    (the numerals are BIT1 v2 and BIT2 v2) -/
theorem all_pcs_numeral {α : Type} :
    (∀ (k : Nat) (a : word α), all_pcs 0 a k = EMPTY) ∧
      (∀ (v2 k : Nat) (a : word α),
          all_pcs (NUMERAL (BIT1 v2)) a k = INSERT a (all_pcs (NUMERAL (BIT1 v2) - 2 ^ k) (word_add a (n2w (2 ^ k))) k)) ∧
        ∀ (v2 k : Nat) (a : word α),
          all_pcs (NUMERAL (BIT2 v2)) a k = INSERT a (all_pcs (NUMERAL (BIT2 v2) - 2 ^ k) (word_add a (n2w (2 ^ k))) k) := by
  have hs (n k : Nat) (a : word α) :
      all_pcs (n + 1) a k = INSERT a (all_pcs (n + 1 - 2 ^ k) (a + n2w (2 ^ k)) k) := by
    rw [all_pcs]
  exact ⟨fun k a => by rw [all_pcs],
    fun v k a => hs (v + v) k a, fun v k a => hs (v + v + 1) k a⟩

end asmProps
