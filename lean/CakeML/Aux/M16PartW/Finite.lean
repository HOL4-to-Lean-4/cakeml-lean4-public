import CakeML.Aux.M16PartW.Patterns

noncomputable section
namespace Aux.M16PartW
open Classical HOL mlstring semanticPrimitives «namespace» evaluate ml_translator
open ast (exp pat)
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000


variable {c : Ctx} {α β γ : Type} {ρ : Env} {e : exp}

theorem restrictSol {P Q : Spec} (h : Solvable c P) (r : ∀ ρ v, Q ρ v → P ρ v) : Solvable c Q := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a, fun ρ hc v hv => ha ρ hc v (r ρ v hv)⟩

theorem emptySol {P : Spec} (h : ∀ ρ v, P ρ v → False) : Solvable c P :=
  ⟨.Lit (.IntLit 0), fun ρ _ v hv => (h ρ v hv).elim⟩

-- Splitting on an observation is valid when a program for each possible
-- observation can be combined into one program on the original inputs.
def SplitOn (X : α → Env → Prop) (f : α → β) : Prop :=
  ∀ (c : Ctx) (P : α → Spec),
    (∀ b, Solvable c (fun ρ v => ∃ x, X x ρ ∧ f x = b ∧ P x ρ v)) →
    Solvable c (fun ρ v => ∃ x, X x ρ ∧ P x ρ v)

variable {X : α → Env → Prop} {f : α → β} {g : α → γ}

theorem together (h : SplitOn X f) (k : SplitOn X g) :
    SplitOn X (fun x => (f x,g x)) := by
  intro c P hp
  apply h c P
  intro b
  have hh := k c (fun x ρ v => f x = b ∧ P x ρ v)
  apply hh
  intro d
  apply restrictSol (hp (b,d))
  rintro ρ v ⟨x,hx,hd,hb,hv⟩
  exact ⟨x,hx,Prod.ext hb hd,hv⟩

theorem bitTest {p : α → Prop} (a : exp) (test : ∀ x ρ, X x ρ → Run ρ a (Boolv (p x))) :
    SplitOn X p := by
  intro c P hp
  obtain ⟨t,ht⟩ := hp True
  obtain ⟨f,hf⟩ := hp False
  refine ⟨.If a t f, ?_⟩
  rintro ρ hc v ⟨x,hx,hv⟩
  exact runIf (test x ρ hx) (fun h => ht ρ hc v ⟨x,hx,eq_true h,hv⟩)
    (fun h => hf ρ hc v ⟨x,hx,eq_false h,hv⟩)

theorem bounded {q : α → Nat} (a : exp)
    (run : ∀ x ρ, X x ρ → Run ρ a (INT_v (q x))) (n : Nat) (h : ∀ x, q x < n) :
    SplitOn X q := by
  intro c P hp
  suffices ∀ m : Nat, Solvable c (fun ρ v => ∃ x, X x ρ ∧ q x < m ∧ P x ρ v) by
    apply restrictSol (this n)
    rintro ρ v ⟨x,hx,hv⟩
    exact ⟨x,hx,h x,hv⟩
  intro m
  induction m with
  | zero =>
    apply emptySol
    rintro ρ v ⟨x,_,h,_⟩
    omega
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨f,hf⟩ := hp m
    refine ⟨.If (.App (.Test (.Compare .Lt) .IntT) [a,.Lit (.IntLit m)]) t f,?_⟩
    rintro ρ hc v ⟨x,hx,hm,hv⟩
    exact runIf (runLt (run x ρ hx) (literal ρ (.IntLit m)))
      (fun h => ht ρ hc v ⟨x,hx,by omega,hv⟩)
      (fun h => hf ρ hc v ⟨x,hx,by omega,hv⟩)

theorem residue {q : α → Nat} (a : exp)
    (run : ∀ x ρ, X x ρ → Run ρ a (INT_v (q x))) (n : Nat) (hn : 0 < n) :
    SplitOn X (fun x => q x % n) := by
  apply bounded (.App (.Arith (.Mod .RoundDown) .IntT) [a,.Lit (.IntLit n)]) _ n
    (fun x => Nat.mod_lt _ hn)
  intro x ρ hx
  simpa only [Int.natCast_emod] using
    runMod (run x ρ hx) (literal ρ (.IntLit n)) (by omega)

theorem table {R : α → v → Prop} (P : α → Spec)
    (h : SplitOn (fun x ρ => ∃ y, R x y ∧ Run ρ e y) f)
    (hc : ∀ x y, f x = f y → P x = P y)
    (hs : ∀ x, Solvable c (P x)) : Solvable c (Input R e P) := by
  apply restrictSol (h c P ?_)
  · rintro ρ v ⟨x,y,hy,he,hv⟩
    exact ⟨x,⟨y,hy,he⟩,hv⟩
  intro b
  by_cases hb : ∃ x, f x = b
  · obtain ⟨x,rfl⟩ := hb
    apply restrictSol (hs x)
    rintro ρ v ⟨y,_,he,hv⟩
    rwa [← hc y x he]
  · exact emptySol (by rintro ρ v ⟨y,_,he,_⟩; exact hb ⟨y,he⟩)

theorem numStep (e : exp) (P : Nat → Spec)
    (hc : ∀ x y, (n2w x : word (Fin 5)) = n2w y → P x = P y)
    (hs : ∀ x, Solvable c (P x)) : Solvable c (Input NUM e P) := by
  apply table P (f := fun x => x % (2 ^ dimindex (Fin 5))) _ _ hs
  · apply residue (q := id) e _ _ (Nat.pow_pos (by decide))
    rintro x ρ ⟨y,rfl,h⟩
    exact h
  · intro x y h
    exact hc x y (BitVec.eq_of_toNat_eq h)

theorem absNum (i : Int) : Num i = i.natAbs := by
  let P := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int)
  have h : P (Num i) := Classical.epsilon_spec (p := P) ⟨i.natAbs, by unfold P; split <;> omega⟩
  unfold P at h
  split at h <;> omega

theorem runAbs {i : Int} (hi : Run ρ e (INT_v i)) :
    Run ρ (.If (.App (.Test (.Compare .Lt) .IntT) [e,.Lit (.IntLit 0)])
      (.App (.Arith .Sub .IntT) [.Lit (.IntLit 0),e]) e) (INT_v (Num i)) := by
  apply runIf (runLt hi (literal ρ (.IntLit 0)))
  · intro h
    rw [show (Num i : Int) = 0 - i by rw [absNum]; omega]
    apply runApp _ (literal ρ (.IntLit 0)) hi (by simp)
    intro st
    rw [Aux.M5PartA.arithApp]
    simp [EVERY, do_arith, MAP, check_type, the_Litv_IntLit, INT_v]
  · intro h
    rwa [show (Num i : Int) = i by rw [absNum]; omega]

def intData (i : Int) :=
  (i < 0, Num i < 2 ^ dimindex (Fin 6), Num i % 2 ^ dimindex (Fin 6), Num i % 2 ^ dimindex (Fin 64))

theorem intSplit (e : exp) :
    SplitOn (fun i ρ => ∃ y, INT i y ∧ Run ρ e y) intData := by
  let a := exp.If (.App (.Test (.Compare .Lt) .IntT) [e,.Lit (.IntLit 0)])
      (.App (.Arith .Sub .IntT) [.Lit (.IntLit 0),e]) e
  let X := fun i ρ => ∃ y, INT i y ∧ Run ρ e y
  have he : ∀ i ρ, X i ρ → Run ρ e (INT_v i) := by rintro i ρ ⟨_,rfl,h⟩; exact h
  have ha : ∀ i ρ, X i ρ → Run ρ a (INT_v (Num i)) := fun i ρ h => runAbs (he i ρ h)
  unfold intData
  apply together
  · apply bitTest (.App (.Test (.Compare .Lt) .IntT) [e,.Lit (.IntLit 0)])
    exact fun i ρ h => runLt (he i ρ h) (literal ρ _)
  apply together
  · let n := 2 ^ dimindex (Fin 6)
    apply bitTest (.App (.Test (.Compare .Lt) .IntT) [a,.Lit (.IntLit n)])
    intro i ρ h
    simpa only [Int.ofNat_lt] using runLt (ha i ρ h) (literal ρ (.IntLit n))
  exact together (residue (q := Num) a ha _ (Nat.pow_pos (by decide)))
    (residue (q := Num) a ha _ (Nat.pow_pos (by decide)))

theorem intStep (e : exp) (P : Int → Spec)
    (hc : ∀ x y, (i2w x : word (Fin 64)) = i2w y → (x = -1) = (y = -1) →
      (n2w (Num x) : word (Fin 6)) = n2w (Num y) →
      (Num x < 2 ^ dimindex (Fin 6)) = (Num y < 2 ^ dimindex (Fin 6)) → P x = P y)
    (hs : ∀ x, Solvable c (P x)) : Solvable c (Input INT e P) := by
  apply table P (intSplit e) _ hs
  intro x y h
  simp only [intData, Prod.mk.injEq] at h
  obtain ⟨sign,small,w6,w64⟩ := h
  apply hc x y _ _ (BitVec.eq_of_toNat_eq w6) small
  · have eq : (n2w (Num x) : word (Fin 64)) = n2w (Num y) := BitVec.eq_of_toNat_eq w64
    have neg (x : Int) : Num (-x) = Num x := by simp [absNum]
    simp only [i2w, sign, neg, eq]
  · have hd := Aux.dimindex_fin 6 (by decide)
    rw [hd, absNum, absNum] at small w6
    have eq : x.natAbs < 2 ^ 6 → x.natAbs = y.natAbs := by
      intro h
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (small.mp h)] at w6
      exact w6
    apply propext
    by_cases h : x.natAbs < 2 ^ 6
    · have := eq h
      by_cases hx : x < 0
      · have hy := sign.mp hx; omega
      · have hy := mt sign.mpr hx; omega
    · have hn := mt small.mpr h; omega

def output (w : v) : Spec := fun _ u => u = w

theorem solOut {w : v} {a : exp} (h : ∀ ρ : Env, ρ.c = c → Run ρ a w) :
    Solvable c (output w) := by
  refine ⟨a, ?_⟩
  rintro ρ hc _ rfl
  exact h ρ hc

theorem con0 {st : stamp} (h : Has c (0,st)) (hc : ρ.c = c) :
    Run ρ (.Con (some (Short (sym c (0,st)))) []) (Conv (some st) []) := by
  intro s
  rw [evaluate]
  simp [do_con_check, hc, named h, LENGTH, REVERSE, evaluate, build_conv]

theorem con2 {st : stamp} (h : Has c (2,st)) (hc : ρ.c = c)
    {a b : exp} {x y : v} (ha : Run ρ a x) (hb : Run ρ b y) :
    Run ρ (.Con (some (Short (sym c (2,st)))) [a,b]) (Conv (some st) [x,y]) := by
  intro s
  rw [evaluate]
  simp [do_con_check, hc, named h, LENGTH, show REVERSE [a,b] = [b,a] from rfl,
    runPair hb ha s, build_conv, show REVERSE [y,x] = [x,y] from rfl]

theorem solBool (h : Ready c) (p : Prop) : Solvable c (output (BOOL_v p)) := by
  by_cases hp : p
  · simp only [BOOL_v, Boolv, hp, if_true]
    exact solOut fun _ hc => con0 (has0_1 h) hc
  · simp only [BOOL_v, Boolv, hp, if_false]
    exact solOut fun _ hc => con0 (has0_0 h) hc

abbrev Bytes := List (word (Fin 8))

theorem solBytes (h : Ready c) (l : Bytes) : Solvable c (output (LIST_v WORD_v l)) := by
  induction l with
  | nil => exact solOut fun _ hc => con0 (has1_0 h) hc
  | cons w l ih =>
    obtain ⟨a,ha⟩ := ih
    rw [LIST_v]
    change Solvable c (output (Conv _ [(WORD_v w),_]))
    have ew : ∃ lit, WORD_v w = Litv lit := by
      unfold WORD_v
      rw [if_pos (Nat.le_of_eq Aux.dimindex_8)]
      exact ⟨_,rfl⟩
    obtain ⟨lit,e⟩ := ew
    rw [e]
    exact solOut fun ρ hc => con2 (has1_1 h) hc (literal ρ lit) (ha ρ hc _ rfl)

theorem typedBytes (l : Bytes) : LIST_TYPE WORD l (LIST_v WORD_v l) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    exact ⟨_,_,rfl,⟨by rw [Aux.dimindex_8]; decide,rfl⟩,ih⟩

def arg (n : mlstring) : exp := .Ident (Short n)

def bind (ρ : Env) (n : mlstring) (u : v) : Env := {ρ with v := nsBind n u ρ.v}

theorem runArg (ρ : Env) (n : mlstring) (u : v) :
    Run (bind ρ n u) (arg n) u := by
  apply ident
  unfold bind
  cases ρ.v
  simp [nsBind, nsLookup, ALOOKUP]

theorem closure {R : α → v → Prop} {T : β → v → Prop} {f : α → β}
    {n : mlstring} {a : exp} (h : ∀ x y, R x y → ∃ u, Run (bind ρ n y) a u ∧ T (f x) u) :
    Arrow R T f (Closure ρ n a) := by
  intro x y hr rs po
  obtain ⟨u,hu,ht⟩ := h x y hr
  refine ⟨bind ρ n y,a,[],po,u,?_,?_,ht⟩
  · rw [do_opapp]; rfl
  · simp only [List.append_nil]
    refine ⟨rfl,0,0,?_⟩
    exact hu _

theorem validRealized (h : Ready c) :
    ∃ a, Arrow (std_prelude.SUM_TYPE ag32Prog.ASM_BINOP_TYPE ag32Prog.ASM_CMP_TYPE)
      (Arrow INT BOOL) arm8_target.arm8_valid_imm a := by
  let R := std_prelude.SUM_TYPE ag32Prog.ASM_BINOP_TYPE ag32Prog.ASM_CMP_TYPE
  have hs : Solvable c (Input R (arg (mlit "")) (fun x =>
      Input INT (arg (mlit "i")) (fun i => output (BOOL_v (arm8_target.arm8_valid_imm x i))))) := by
    apply split_sum h
    all_goals first | apply split_binop h | apply split_cmp h
    all_goals
      intro x
      apply intStep
      · intro i j eq _ _ _
        simp only [arm8_target.arm8_valid_imm,eq]
      · intro i; apply solBool h
  obtain ⟨a,ha⟩ := hs
  refine ⟨Closure ⟨nsEmpty,c⟩ (mlit "") (.Fun (mlit "i") a), closure ?_⟩
  intro x y hr
  let r := bind ⟨nsEmpty,c⟩ (mlit "") y
  refine ⟨Closure r (mlit "i") a, ?_, closure ?_⟩
  · intro st; rw [evaluate]
  · intro i j hij
    refine ⟨_,ha (bind r (mlit "i") j) rfl (BOOL_v (arm8_target.arm8_valid_imm x i))
      ⟨x,y,hr,?_,i,j,hij,runArg _ _ _,rfl⟩,rfl⟩
    apply ident
    have hn : mlit "i" ≠ mlit "" := by
      intro he
      exact Nat.one_ne_zero (congrArg strlen he)
    simp [r, bind, nsBind, nsEmpty, nsLookup, ALOOKUP, hn]

end Aux.M16PartW
