import CakeML.Aux.M16PartY.Cases
import CakeML.Aux.M12PartF.Words

noncomputable section
namespace Aux.M16PartY
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog ml_translator Aux.M5PartA
open ml_translator (Eval)
open Classical

variable {X Y Z : Type} {A : X → sem_env v → Prop}

-- A finite branching program can specialize its continuation to the observed value.
def Seen (A : X → sem_env v → Prop) (f : X → Y) :=
  ∀ S : X → sem_env v → (v → Prop) → Prop,
    (∀ x env q, S x env q → A x env) →
    (∀ y, Plan (fun env q => ∃ x, S x env q ∧ f x = y)) →
    Plan (fun env q => ∃ x, S x env q)

theorem Seen.pair {f : X → Y} {g : X → Z} (hf : Seen A f) (hg : Seen A g) :
    Seen A (fun x => (f x, g x)) := by
  intro S h p
  apply hf S h
  intro y
  apply hg (fun x env q => S x env q ∧ f x = y) (fun x env q hx => h x env q hx.1)
  intro z
  apply (p (y,z)).map
  rintro env q ⟨x, ⟨hx, hy⟩, hz⟩
  exact ⟨x, hx, by simp [hy, hz]⟩

theorem Seen.of_eq {f : X → Y} {g : X → Z} (hf : Seen A f)
    (hg : ∀ x y, f x = f y → g x = g y) : Seen A g := by
  intro S h p
  apply hf S h
  intro y
  by_cases he : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := he
    apply (p (g x)).map
    rintro env q ⟨z, hz, hx⟩
    exact ⟨z, hz, hg z x hx⟩
  · exact ⟨True_ast, fun _ _ _ ⟨x, _, hx⟩ => (he ⟨x, hx⟩).elim⟩

theorem seeBool {f : X → Prop} (e : exp)
    (he : ∀ x env, A x env → Eval env e (BOOL (f x))) : Seen A f := by
  intro S h p
  obtain ⟨t, ht⟩ := p True
  obtain ⟨b, hb⟩ := p False
  refine ⟨If e t b, ?_⟩
  rintro env q hr ⟨x,hx⟩
  apply ifBool (he x env (h x env q hx))
  · intro hy; exact ht env q hr ⟨x, hx, eq_true hy⟩
  · intro hy; exact hb env q hr ⟨x, hx, eq_false hy⟩

theorem seeNat (n : Nat) {f : X → Nat} (e : exp)
    (he : ∀ x env, A x env → Eval env e (NUM (f x)))
    (hn : ∀ x, f x < n) : Seen A f := by
  intro S h p
  suffices ∀ k, Plan (fun env q => ∃ x, S x env q ∧ f x < k) by
    apply (this n).map
    rintro env q ⟨x, hx⟩
    exact ⟨x,hx,hn x⟩
  intro k
  induction k with
  | zero => exact ⟨True_ast, fun _ _ _ ⟨_,_,hx⟩ => (Nat.not_lt_zero _ hx).elim⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨t,ht⟩ := p k
    refine ⟨If (App (Test ast.Equal IntT) [e, Lit (IntLit k)]) t b, ?_⟩
    rintro env q hr ⟨x,hx,hk⟩
    apply ifBool (Eval_NUM_EQ env _ _ _ _ (he x env (h x env q hx)) (Eval_Val_NUM env k))
    · intro hy; exact ht env q hr ⟨x,hx,hy⟩
    · intro hy; exact hb env q hr ⟨x,hx,by omega⟩

theorem seeWord {α : Type} {f : X → word α} (e : exp)
    (he : ∀ x env, A x env → Eval env e (NUM (f x).toNat)) : Seen A f := by
  apply (seeNat (2 ^ dimindex α) (f := fun x => (f x).toNat) e he (fun x => (f x).isLt)).of_eq
  intro x y h
  exact BitVec.eq_of_toNat_eq h

theorem seeReg {α : Type} (e : exp) (f : X → Nat)
    (he : ∀ x env, A x env → Eval env e (NUM (f x))) :
    Seen A (fun x => (n2w (f x) : word α)) := by
  let d := 2 ^ dimindex α
  apply seeWord (App (Arith (ast.Mod RoundDown) IntT) [e, Lit (IntLit d)])
  intro x env hx
  rw [n2w, BitVec.toNat_ofNat]
  exact Eval_NUM_MOD env _ _ _ d (he x env hx) (Eval_Val_NUM env d) (Nat.ne_of_gt (Nat.two_pow_pos _))

theorem seeImm (e : exp) (f : X → Int)
    (he : ∀ x env, A x env → Eval env e (INT (f x))) :
    Seen A (fun x => (i2w (f x) : word (Fin 64))) := by
  let d := 2 ^ dimindex (Fin 64)
  apply seeWord (App (Arith (ast.Mod RoundDown) IntT) [e, Lit (IntLit d)])
  intro x env hx
  have hd : (0 : Int) < d := by have h : 0 < d := Nat.two_pow_pos _; omega
  have hm := Eval_INT_MOD env _ _ _ d (he x env hx) (Eval_Val_INT env d) (Int.ne_of_gt hd)
  rw [int_mod, if_neg (Int.ne_of_gt hd), Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hd)] at hm
  rw [Aux.M12PartF.i2w_ofInt, BitVec.toNat_ofInt]
  change Eval env _ (INT ↑((f x % (d : Int)).toNat))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hd))]
  exact hm

theorem seeShift (e : exp) (f : X → Int)
    (he : ∀ x env, A x env → Eval env e (INT (f x))) :
    Seen A (fun x => ((n2w (Num (f x)) : word (Fin 6)),
      (n2w (64 - Num (f x)) : word (Fin 6)))) := by
  let ae := If (App (Test (Compare Lt) IntT) [e, Lit (IntLit 0)])
    (App (Arith ast.Sub IntT) [Lit (IntLit 0), e]) e
  have ha (x : X) (env : sem_env v) (hx : A x env) : Eval env ae (NUM (Num (f x))) := by
    rw [Aux.M12PartF.num_natAbs]
    change Eval env ae (INT ↑(f x).natAbs)
    apply ifBool (Eval_INT_LESS env _ _ _ _ (he x env hx) (Eval_Val_INT env 0))
    · intro h
      rw [show ((f x).natAbs : Int) = -f x by omega]
      exact Eval_int_negate env _ _ (he x env hx)
    · intro h
      rw [show ((f x).natAbs : Int) = f x by omega]
      exact he x env hx
  refine (seeReg ae (fun x => Num (f x)) ha).pair ?_
  let minus := App (Arith ast.Sub IntT) [Lit (IntLit 64), ae]
  let k := Var (Short (mlit "k"))
  apply seeReg (Let (some (mlit "k")) minus
    (If (App (Test (Compare Lt) IntT) [k, Lit (IntLit 0)]) (Lit (IntLit 0)) k))
    (fun x => 64 - Num (f x))
  intro x env hx
  exact Eval_NUM_SUB_check env _ _ _ _ (Eval_Val_NUM env 64) (ha x env hx)

theorem seeEqual (a b : exp) (f g : X → Nat)
    (ha : ∀ x env, A x env → Eval env a (NUM (f x)))
    (hb : ∀ x env, A x env → Eval env b (NUM (g x))) :
    Seen A (fun x => f x = g x) :=
  seeBool (App (Test ast.Equal IntT) [a,b]) fun x env hx =>
    Eval_NUM_EQ env a b _ _ (ha x env hx) (hb x env hx)

def output (xs : List (word (Fin 8))) := LIST_TYPE WORD xs

theorem bytesPlan (xs : List (word (Fin 8))) : Plan (fun _ q => q = output xs) := by
  induction xs with
  | nil =>
    refine ⟨Con (some (Short (mlit "[]"))) [], ?_⟩
    rintro env q hr rfl
    apply listNil
    unfold lookup_cons
    rw [show env.c = _ from hr]
    simp [context, alist_to_ns, nsLookup, ALOOKUP]
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨Con (some (Short (mlit "::"))) [Lit (Word8 x), a], ?_⟩
    rintro env q hr rfl
    apply listCons
    · unfold lookup_cons
      rw [show env.c = _ from hr]
      have hn : mlit "[]" ≠ mlit "::" := by
        intro h
        have he := mlstring.implode.inj h
        change [CHR 91, CHR 93] = [CHR 58, CHR 58] at he
        exact (by decide : CHR 91 ≠ CHR 58) (List.cons.inj he).1
      simp [context, alist_to_ns, nsLookup, ALOOKUP, hn]
    · exact litEval ((word8Eq _ _).mpr rfl)
    · exact ha env _ hr rfl

theorem emit {f : X → Y} (h : Seen A f) (code : Y → List (word (Fin 8))) :
    Plan (fun env q => ∃ x, A x env ∧ q = output (code (f x))) := by
  apply h (fun x env q => A x env ∧ q = output (code (f x))) (fun _ _ _ h => h.1)
  intro y
  apply (bytesPlan (code y)).map
  rintro env q ⟨x, ⟨_, hq⟩, rfl⟩
  exact hq

end Aux.M16PartY
