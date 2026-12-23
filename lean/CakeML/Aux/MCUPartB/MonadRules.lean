/-
  Auxiliary (part B of the saved certificates): evaluation rules for one component of a monadic state.
  A state predicate `H` is split as `H = fun s => STAR (C s) (K s)`, where `C` is the component.
-/
import CakeML.Aux.M7PartE.Monadic
import CakeML.Aux.MCUPartB.Rules

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! positions of a component -/
section
variable {σ τ : Type} {A K C K' : σ → set (set τ)}

theorem atHere : (fun s => STAR (C s) (K s)) = fun s => STAR (C s) (K s) := rfl

theorem atLast : C = fun s => STAR (C s) emp := funext fun _ => (H_STAR_emp _).symm

theorem atNext (h : K = fun s => STAR (C s) (K' s)) :
    (fun s => STAR (A s) (K s)) = fun s => STAR (C s) (STAR (A s) (K' s)) := by
  subst h
  funext s
  show STAR (A s) (STAR (C s) (K' s)) = _
  rw [← Aux.M6PartA.assoc, Aux.M6PartA.comm (A s), Aux.M6PartA.assoc]

/-! `atK` is the position of component number `K` of a state with ten components -/
variable {A0 A1 A2 A3 A4 A5 A6 A7 A8 : σ → set (set τ)}
theorem at0 : (fun s => STAR (C s) (K s)) = fun s => STAR (C s) (K s) := rfl
theorem at1 : (fun s => STAR (A0 s) (STAR (C s) (K s))) = fun s => STAR (C s) (STAR (A0 s) (K s)) := atNext atHere
theorem at2 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (C s) (K s)))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (K s))) := atNext at1
theorem at3 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (C s) (K s))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (K s)))) := atNext at2
theorem at4 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (C s) (K s)))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (K s))))) := atNext at3
theorem at5 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (C s) (K s))))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (K s)))))) := atNext at4
theorem at6 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s)
      (STAR (C s) (K s)))))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (K s))))))) :=
  atNext at5
theorem at7 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (STAR (A6 s)
      (STAR (C s) (K s))))))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (STAR (A6 s)
      (K s)))))))) := atNext at6
theorem at8 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (STAR (A6 s)
      (STAR (A7 s) (STAR (C s) (K s)))))))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (STAR (A6 s)
      (STAR (A7 s) (K s))))))))) := atNext at7
theorem at9 : (fun s => STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (STAR (A6 s)
      (STAR (A7 s) (STAR (A8 s) (C s)))))))))) =
    fun s => STAR (C s) (STAR (A0 s) (STAR (A1 s) (STAR (A2 s) (STAR (A3 s) (STAR (A4 s) (STAR (A5 s) (STAR (A6 s)
      (STAR (A7 s) (STAR (A8 s) emp))))))))) :=
  atNext (atNext (atNext (atNext (atNext (atNext (atNext (atNext (atNext atLast))))))))
end

section
variable {α β γ σ φ : Type} {ro : Prop} {st : σ} {p : ffi_proj φ} {H K : σ → hprop} {env : sem_env v}
  {name : mlstring} {loc : v} {T : α → v → Prop} {E : β → v → Prop} {e : β} {n : Nat} {ne xe : exp}

/-! references -/

theorem refGet {get : σ → α} (h : H = fun s => STAR (REF_REL T loc (get s)) (K s))
    (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App Opderef [Var (Short name)])
      (MONAD T E (fun s => (.M_success (get s), s))) (H, p) := by
  subst h; exact EvalM_read_heap ro env st p _ _ _ _ _ _ hv

theorem refSet {get : σ → α} {set : α → σ → σ} {x : α} (h : H = fun s => STAR (REF_REL T loc (get s)) (K s))
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hv : nsLookup env.v (Short name) = some loc) (hx : ml_translator.Eval env xe (T x)) :
    EvalM ro env st (App Opassign [Var (Short name), xe])
      (MONAD UNIT_TYPE E (fun s => (.M_success (), set x s))) (H, p) := by
  subst h
  have := EvalM_write_heap (β := β) ro st p name loc T (fun _ => True) E K get set x xe env h1 h2 hv
    (fun _ => trivial) hx
  simp only [(H_STAR_TRUE _).1] at this
  exact this

/-! arrays behind a reference -/

theorem rLen {get : σ → List α} (h : H = fun s => STAR (RARRAY_REL T loc (get s)) (K s))
    (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App Alength [App Opderef [Var (Short name)]]) (MONAD NUM E (Marray_length get)) (H, p) := by
  subst h; exact EvalM_R_Marray_length ro st p _ _ _ _ _ _ () _ hv

theorem rSub {get : σ → List α} (h : H = fun s => STAR (RARRAY_REL T loc (get s)) (K s)) (he : E e sub_exn_v)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Asub [App Opderef [Var (Short name)], ne]) (MONAD T E (Marray_sub get e n)) (H, p) := by
  subst h; exact EvalM_R_Marray_sub_subscript ro st p _ _ _ _ _ _ _ _ _ _ he hv hc hn

theorem rUpd {get : σ → List α} {set : List α → σ → σ} {x : α}
    (h : H = fun s => STAR (RARRAY_REL T loc (get s)) (K s)) (he : E e sub_exn_v)
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (T x)) :
    EvalM ro env st (App Aupdate [App Opderef [Var (Short name)], ne, xe])
      (MONAD UNIT_TYPE E (Marray_update get set e n x)) (H, p) := by
  subst h; exact EvalM_R_Marray_update_subscript ro st p _ _ _ _ _ _ _ _ _ _ _ _ _ hv hc he h1 h2 hn hx

theorem rAlloc {get : σ → List α} {set : List α → σ → σ} {x : α}
    (h : H = fun s => STAR (RARRAY_REL T loc (get s)) (K s))
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (T x)) :
    EvalM ro env st (App Opassign [Var (Short name), App Aalloc [ne, xe]])
      (MONAD UNIT_TYPE E (Marray_alloc set n x)) (H, p) := by
  subst h; exact EvalM_R_Marray_alloc ro st p _ _ _ _ _ _ _ _ _ _ _ _ hv h1 h2 hn hx

/-! arrays of a fixed size -/

theorem fLen {get : σ → List α} (h : H = fun s => STAR (ARRAY_REL T loc (get s)) (K s))
    (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App Alength [Var (Short name)]) (MONAD NUM E (Marray_length get)) (H, p) := by
  subst h; exact EvalM_F_Marray_length ro st p _ _ _ _ _ _ () _ hv

theorem fSub {get : σ → List α} (h : H = fun s => STAR (ARRAY_REL T loc (get s)) (K s)) (he : E e sub_exn_v)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Asub [Var (Short name), ne]) (MONAD T E (Marray_sub get e n)) (H, p) := by
  subst h; exact EvalM_F_Marray_sub_subscript ro st p _ _ _ _ _ _ _ _ _ _ he hv hc hn

theorem fUpd {get : σ → List α} {set : List α → σ → σ} {x : α}
    (h : H = fun s => STAR (ARRAY_REL T loc (get s)) (K s)) (he : E e sub_exn_v)
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (T x)) :
    EvalM ro env st (App Aupdate [Var (Short name), ne, xe])
      (MONAD UNIT_TYPE E (Marray_update get set e n x)) (H, p) := by
  subst h; exact EvalM_F_Marray_update_subscript ro st p _ _ _ _ _ _ _ _ _ _ _ _ _ hv hc he h1 h2 hn hx

/-! byte arrays -/

section
variable {get : σ → List word8} {set : List word8 → σ → σ} {x : word8}

theorem bLen (h : H = fun s => STAR (W8ARRAY loc (get s)) (K s)) (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App Aw8length [Var (Short name)]) (MONAD NUM E (Marray_length get)) (H, p) := by
  subst h; exact EvalM_B_Marray_length ro st p _ _ _ _ _ _ hv

theorem bSub (h : H = fun s => STAR (W8ARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Aw8sub [Var (Short name), ne])
      (MONAD (WORD (α := Fin 8)) E (Marray_sub get e n)) (H, p) := by
  subst h; exact EvalM_B_Marray_sub_subscript ro st p _ _ _ _ _ _ _ _ _ he hv hc hn

theorem bUpd (h : H = fun s => STAR (W8ARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (WORD (α := Fin 8) x)) :
    EvalM ro env st (App Aw8update [Var (Short name), ne, xe])
      (MONAD UNIT_TYPE E (Marray_update get set e n x)) (H, p) := by
  subst h; exact EvalM_B_Marray_update_subscript ro st p _ _ _ _ _ _ _ _ _ _ _ _ hv hc he h1 h2 hn hx

theorem rbLen (h : H = fun s => STAR (RW8ARRAY loc (get s)) (K s)) (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App Aw8length [App Opderef [Var (Short name)]]) (MONAD NUM E (Marray_length get)) (H, p) := by
  subst h; exact EvalM_RB_Marray_length ro st p _ _ _ _ _ _ hv

theorem rbSub (h : H = fun s => STAR (RW8ARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Aw8sub [App Opderef [Var (Short name)], ne])
      (MONAD (WORD (α := Fin 8)) E (Marray_sub get e n)) (H, p) := by
  subst h; exact EvalM_RB_Marray_sub_subscript ro st p _ _ _ _ _ _ _ _ _ he hv hc hn

theorem rbUpd (h : H = fun s => STAR (RW8ARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (WORD (α := Fin 8) x)) :
    EvalM ro env st (App Aw8update [App Opderef [Var (Short name)], ne, xe])
      (MONAD UNIT_TYPE E (Marray_update get set e n x)) (H, p) := by
  subst h; exact EvalM_RB_Marray_update_subscript ro st p _ _ _ _ _ _ _ _ _ _ _ _ hv hc he h1 h2 hn hx

theorem rbAlloc (h : H = fun s => STAR (RW8ARRAY loc (get s)) (K s))
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (WORD (α := Fin 8) x)) :
    EvalM ro env st (App Opassign [Var (Short name), App Aw8alloc [ne, xe]])
      (MONAD UNIT_TYPE E (Marray_alloc set n x)) (H, p) := by
  subst h; exact EvalM_RB_Marray_alloc ro st p _ _ _ _ _ _ _ _ _ _ _ hv h1 h2 hn hx
end

/-! bit arrays -/

section
variable {get : σ → List Prop} {set : List Prop → σ → σ} {x : Prop}

theorem bitLen (h : H = fun s => STAR (BITARRAY loc (get s)) (K s)) (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App (Arith ast.Mul IntT) [Lit (IntLit 8), App Aw8length [Var (Short name)]])
      (MONAD NUM E (Marray_length get)) (H, p) := by
  subst h; exact EvalM_BITS_Marray_length ro st p _ _ _ _ _ _ hv

theorem bitSub (h : H = fun s => STAR (BITARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Aw8subBit [Var (Short name), ne]) (MONAD BOOL E (Marray_sub get e n)) (H, p) := by
  subst h; exact EvalM_BITS_Marray_sub_subscript ro st p _ _ _ _ _ _ _ _ _ he hv hc hn

theorem bitUpd (h : H = fun s => STAR (BITARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (BOOL x)) :
    EvalM ro env st (App Aw8updateBit [Var (Short name), ne, xe])
      (MONAD UNIT_TYPE E (Marray_update get set e n x)) (H, p) := by
  subst h; exact EvalM_BITS_Marray_update_subscript ro st p _ _ _ _ _ _ _ _ _ _ _ _ hv hc he h1 h2 hn hx

theorem rbitLen (h : H = fun s => STAR (RBITARRAY loc (get s)) (K s))
    (hv : nsLookup env.v (Short name) = some loc) :
    EvalM ro env st (App (Arith ast.Mul IntT) [Lit (IntLit 8), App Aw8length [App Opderef [Var (Short name)]]])
      (MONAD NUM E (Marray_length get)) (H, p) := by
  subst h; exact EvalM_RBITS_Marray_length ro st p _ _ _ _ _ _ hv

theorem rbitSub (h : H = fun s => STAR (RBITARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Aw8subBit [App Opderef [Var (Short name)], ne])
      (MONAD BOOL E (Marray_sub get e n)) (H, p) := by
  subst h; exact EvalM_RBITS_Marray_sub_subscript ro st p _ _ _ _ _ _ _ _ _ he hv hc hn

theorem rbitUpd (h : H = fun s => STAR (RBITARRAY loc (get s)) (K s)) (he : E e sub_exn_v)
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0, subscript_stamp))
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n))
    (hx : ml_translator.Eval env xe (BOOL x)) :
    EvalM ro env st (App Aw8updateBit [App Opderef [Var (Short name)], ne, xe])
      (MONAD UNIT_TYPE E (Marray_update get set e n x)) (H, p) := by
  subst h; exact EvalM_RBITS_Marray_update_subscript ro st p _ _ _ _ _ _ _ _ _ _ _ _ hv hc he h1 h2 hn hx

theorem rbitAlloc (h : H = fun s => STAR (RBITARRAY loc (get s)) (K s))
    (h1 : ∀ s x, get (set x s) = x) (h2 : ∀ s x, K (set x s) = K s)
    (hv : nsLookup env.v (Short name) = some loc) (hn : ml_translator.Eval env ne (NUM n)) :
    EvalM ro env st (App Opassign [Var (Short name), App Aw8alloc [ne, Lit (Word8 0)]])
      (MONAD UNIT_TYPE E (Marray_alloc set (8 * n) False)) (H, p) := by
  subst h; exact EvalM_RBITS_Marray_alloc ro st p _ _ _ _ _ _ _ _ _ hv h1 h2 hn
end
end

/-! names, closures and sequences -/

section
variable {α β γ σ φ : Type} {ro : Prop} {st : σ} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v}

theorem look {α : Type} {n : «namespace».id mlstring mlstring} {e : «namespace» mlstring mlstring α} {w : α}
    (h : getName e n = some w) : nsLookup e n = some w := by rw [← getName_eq]; exact h

theorem lookC {n : «namespace».id mlstring mlstring} {w : Nat × stamp}
    (h : getName env.c n = some w) : lookup_cons n env = some w := look h

/-- a closure with two arguments -/
theorem clM2 {n m : mlstring} {body : exp} {a : α → v → Prop} {b : β → v → Prop} {c : ml_monad_translator.H γ σ}
    {f : α → β → γ}
    (h : ∀ st x u y w, a x u → b y w → EvalM ro (write m w (write n u env)) st body (c (f x y)) H) :
    ArrowP ro H (PURE a) (ArrowM ro H (PURE b) c) f (Closure env n (Fun m body)) := by
  refine clM fun st u x hu => ?_
  intro s _
  exact ⟨s, Rval [Closure (write n u env) m body], st, s.clock, evaluate.eq_8 _ _ _ _,
    ⟨_, rfl, rfl, clM fun st w y hw => h st x u y w hu hw⟩, REFS_PRED_FRAME_same _ _ _ _⟩

/-- `do x <- m; return x od` is `m` -/
theorem bindRet (m : M σ α β) : st_ex_bind m st_ex_return = m := by
  funext s
  unfold st_ex_bind st_ex_return
  cases h : m s with
  | mk r t => cases r <;> rfl

theorem retM {a : α → v → Prop} {b : β → v → Prop} {x : α} {e : exp} (h : ml_translator.Eval env e (a x)) :
    EvalM ro env st e (MONAD a b (st_ex_return x)) H := EvalM_return ro env st a x e H b h

/-- `let v = e in v` for a monadic operation -/
theorem letRetM {a : α → v → Prop} {b : β → v → Prop} {m : M σ α β} {n : mlstring} {e : exp}
    (hn : ∀ w, getName (write n w env).v (Short n) = some w)
    (h : EvalM ro env st e (MONAD a b m) H) :
    EvalM ro env st (Let (some n) e (Var (Short n))) (MONAD a b m) H := by
  have := bindM (n := n) (a := a) (f := st_ex_return) h fun z w hw => retM (varE (hn w) hw)
  rwa [bindRet] at this

/-- a sequence whose first result is dropped -/
theorem seqM {n : mlstring} {e1 e2 : exp} {a : α → v → Prop} {b : β → v → Prop} {c : γ → v → Prop} {x : M σ β γ}
    {f : M σ α γ} (h1 : EvalM ro env st e1 (MONAD b c x) H)
    (h2 : ∀ w, EvalM ro (write n w env) (x st).2 e2 (MONAD a c f) H) :
    EvalM ro env st (Let (some n) e1 e2) (MONAD a c (st_ex_ignore_bind x f)) H :=
  bindM h1 fun _ w _ => h2 w
end

end Aux.MCUPartB
end
