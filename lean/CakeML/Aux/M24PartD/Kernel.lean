/-
  Auxiliary (milestone 24, part D): rules for the certificates of the Candle kernel functions.
-/
import CakeML.Aux.MCUPartD.MonadRules
import CakeML.Aux.MCUPartC.ListCerts
import CakeML.Characteristic.CfLetAuto
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg

noncomputable section
open Classical
namespace Aux.M24PartD
open HOL mlstring ast «namespace» semanticPrimitives ml_prog cfHeapsBase
open ml_monad_translatorBase ml_monad_translator ml_monadBase ml_hol_kernel_funsProg
open ml_translator hiding Eq And write_list
open Aux.M7PartE Aux.MCUPartD
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {α β φ σ : Type}

/-- lookups by computation -/
theorem shortName {e : «namespace» mlstring mlstring α} {n : mlstring} {r : Option α}
    (h : getName e (Short n) = r) : nsLookup e (Short n) = r := by
  rw [← getName_eq]; exact h

/-- the state of the program contains a state of the environment -/
theorem inhabited {ro : Prop} {T : σ → hprop} {p : ffi_proj φ} {a : ml_monad_translator.H α σ}
    {b : ml_monad_translator.H β σ} {f : α → β} {c : v}
    (h : Nonempty φ → ArrowP ro (T,p) a b f c) : ArrowP ro (T,p) a b f c := by
  intro x t s t' r hs
  exact h ⟨s.ffi.ffi_state⟩ x t s t' r hs

section
variable {ro : Prop} {T : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ} {n : mlstring}
  {a b : exp} {P : v → Prop} {Q : σ → σ × result (List v) v → Prop}

/-- a pure expression before a monadic one -/
theorem pureLet (h : Eval env a P) (g : ∀ w, P w → EvalM ro (write n w env) st b Q T) :
    EvalM ro env st (Let (some n) a b) Q T :=
  EvalM_Let ro env st (fun _ : Unit => P) (fun _ : Unit => Q) id () n a b T ⟨h,g⟩

theorem bindReturn (x : M σ α β) : st_ex_bind x st_ex_return = x := by
  funext s
  unfold st_ex_bind st_ex_return
  rcases h : x s with ⟨r,t⟩
  cases r <;> rfl
end

section
variable {env : sem_env v} {a b : exp}

theorem conTyapp {n : mlstring} {ts : List holSyntax.type}
    (h : getName env.c (Short (mlit "Tyapp")) = some (2,TypeStamp (mlit "Tyapp") 41 1))
    (ha : Eval env a (STRING_TYPE n)) (hb : Eval env b (LIST_TYPE TYPE_TYPE ts)) :
    Eval env (Con (some (Short (mlit "Tyapp"))) [a,b]) (TYPE_TYPE (.Tyapp n ts)) := by
  refine con2 h ha hb fun x y hx hy => ?_
  have e : ∀ (l : List holSyntax.type) u, LIST_TYPE TYPE_TYPE l u → u = LIST_v id (l.map TYPE_v) := by
    intro l
    induction l with
    | nil => intro u h; exact h
    | cons t l ih =>
      rintro u ⟨w,z,rfl,rfl,hz⟩
      rw [ih z hz]; rfl
  rw [e _ _ hy, show x = STRING_v n from hx, TYPE_TYPE, TYPE_v]

theorem conConst {n : mlstring} {t : holSyntax.type}
    (h : getName env.c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1))
    (ha : Eval env a (STRING_TYPE n)) (hb : Eval env b (TYPE_TYPE t)) :
    Eval env (Con (some (Short (mlit "Const"))) [a,b]) (TERM_TYPE (.Const n t)) :=
  con2 h ha hb fun _ _ x y => ⟨_,_,rfl,x,y⟩

theorem conComb {s t : holSyntax.term}
    (h : getName env.c (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2))
    (ha : Eval env a (TERM_TYPE s)) (hb : Eval env b (TERM_TYPE t)) :
    Eval env (Con (some (Short (mlit "Comb"))) [a,b]) (TERM_TYPE (.Comb s t)) :=
  con2 h ha hb fun _ _ x y => ⟨_,_,rfl,x,y⟩

theorem conSequent {l : List holSyntax.term} {t : holSyntax.term}
    (h : getName env.c (Short (mlit "Sequent")) = some (2,TypeStamp (mlit "Sequent") 43 0))
    (ha : Eval env a (LIST_TYPE TERM_TYPE l)) (hb : Eval env b (TERM_TYPE t)) :
    Eval env (Con (some (Short (mlit "Sequent"))) [a,b]) (THM_TYPE (.Sequent l t)) :=
  con2 h ha hb fun _ _ x y => ⟨_,_,rfl,x,y⟩

/-- the failure exception of the kernel -/
theorem failM {ro : Prop} {T : (holKernel.hol_refs → hprop) × ffi_proj φ} {st : holKernel.hol_refs}
    {A : α → v → Prop} (s : mlstring)
    (h : getName env.c (Short (mlit "Failure")) = some (1,ExnStamp 11)) :
    EvalM ro env st (Raise (Con (some (Short (mlit "Failure"))) [Lit (StrLit s)]))
      (MONAD A HOL_EXN_TYPE (holKernel.raise_Failure s)) T := by
  refine raise1 (E := holKernel.hol_exn.Failure s) (T := HOL_EXN_TYPE) (cons_ok h) (strE s) ?_ rfl
  intro w hw
  exact ⟨w,rfl,hw⟩
end

/-! the pattern for equations -/

def eqPat : pat :=
  Pcon (some (Short (mlit "Comb")))
    [Pcon (some (Short (mlit "Comb")))
      [Pcon (some (Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")],
       Pvar (mlit "v12")],
     Pvar (mlit "v11")]

def isEquation (x : holSyntax.term) : Prop :=
  ∃ t l r, x = .Comb (.Comb (.Const (mlit "=") t) l) r

section
variable {c : «namespace» mlstring mlstring (Nat × stamp)} {n : «namespace».id mlstring mlstring}
  {l : Nat} {s t : stamp} {p : pat} {ps : List pat} {u : v} {vs : List v} {bs b d : List (varN × v)}

/-- another constructor of the same type -/
theorem pmOther (h : getName c n = some (l,s)) (ht : stTy s t = true) (hl : Nat.beq ps.length l = true)
    (he : stEq s t = false) : pm c (Pcon (some n) ps) (Conv (some t) vs) bs = .no := by
  rw [pm, h]
  show (bif stTy s t && Nat.beq ps.length l then _ else _) = _
  rw [ht, hl]
  show (bif stEq s t then _ else _) = _
  rw [he]; rfl

/-- the same constructor -/
theorem pmSame (h : getName c n = some (l,s)) (ht : stTy s t = true) (hl : Nat.beq ps.length l = true)
    (he : stEq s t = true) (hv : Nat.beq vs.length l = true) :
    pm c (Pcon (some n) ps) (Conv (some t) vs) bs = pmL c ps vs bs := by
  rw [pm, h]
  show (bif stTy s t && Nat.beq ps.length l then _ else _) = _
  rw [ht, hl]
  show (bif stEq s t then _ else _) = _
  rw [he]
  show (bif Nat.beq vs.length l then _ else _) = _
  rw [hv]; rfl

theorem pmLok (h : pm c p u bs = .ok b) : pmL c (p :: ps) (u :: vs) bs = pmL c ps vs b := by
  rw [pmL, h]

theorem pmLno (h : pm c p u bs = .no) (k : pmL c ps vs bs = .ok d) :
    pmL c (p :: ps) (u :: vs) bs = .no := by
  rw [pmL, h, k]

theorem pmLvar (n : varN) : pmL c [Pvar n] [u] bs = .ok ((n,u) :: bs) := by
  rw [pmLok (b := (n,u) :: bs) (by rw [pm]), pmL]
end

theorem pmEq {c : «namespace» mlstring mlstring (Nat × stamp)} {x : holSyntax.term} {u : v}
    (hu : TERM_TYPE x u)
    (hb : getName c (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2))
    (hc : getName c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1)) :
    (∃ t l r ut ul ur, x = .Comb (.Comb (.Const (mlit "=") t) l) r ∧ TYPE_TYPE t ut ∧ TERM_TYPE l ul ∧
      TERM_TYPE r ur ∧ pm c eqPat u [] = .ok [(mlit "v11",ur),(mlit "v12",ul),(mlit "v14",ut)]) ∨
    (¬ isEquation x ∧ pm c eqPat u [] = .no) := by
  cases x with
  | Var n t =>
    obtain ⟨_,_,rfl,_,_⟩ := hu
    exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), pmOther hb rfl rfl rfl⟩
  | Const n t =>
    obtain ⟨_,_,rfl,_,_⟩ := hu
    exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), pmOther hb rfl rfl rfl⟩
  | Abs s t =>
    obtain ⟨_,_,rfl,_,_⟩ := hu
    exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), pmOther hb rfl rfl rfl⟩
  | Comb s r =>
    obtain ⟨us,ur,rfl,hs,hr⟩ := hu
    have top : ∀ bs, pm c (Pcon (some (Short (mlit "Comb")))
        [Pcon (some (Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")],
          Pvar (mlit "v12")]) us [] = .ok bs →
        pm c eqPat (Conv (some (TypeStamp (mlit "Comb") 42 2)) [us,ur]) [] = .ok ((mlit "v11",ur) :: bs) :=
      fun bs h => (pmSame hb rfl rfl rfl rfl).trans ((pmLok h).trans (pmLvar _))
    have topNo : pm c (Pcon (some (Short (mlit "Comb")))
        [Pcon (some (Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")],
          Pvar (mlit "v12")]) us [] = .no →
        pm c eqPat (Conv (some (TypeStamp (mlit "Comb") 42 2)) [us,ur]) [] = .no :=
      fun h => (pmSame hb rfl rfl rfl rfl).trans (pmLno h (pmLvar _))
    cases s with
    | Var n t =>
      obtain ⟨_,_,rfl,_,_⟩ := hs
      exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), topNo (pmOther hb rfl rfl rfl)⟩
    | Const n t =>
      obtain ⟨_,_,rfl,_,_⟩ := hs
      exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), topNo (pmOther hb rfl rfl rfl)⟩
    | Abs s t =>
      obtain ⟨_,_,rfl,_,_⟩ := hs
      exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), topNo (pmOther hb rfl rfl rfl)⟩
    | Comb q l =>
      obtain ⟨uq,ul,rfl,hq,hl⟩ := hs
      have midNo : pm c (Pcon (some (Short (mlit "Const"))) [Plit (StrLit (mlit "=")), Pvar (mlit "v14")])
          uq [] = .no → pm c eqPat (Conv (some (TypeStamp (mlit "Comb") 42 2))
            [Conv (some (TypeStamp (mlit "Comb") 42 2)) [uq,ul],ur]) [] = .no :=
        fun h => topNo ((pmSame hb rfl rfl rfl rfl).trans (pmLno h (pmLvar _)))
      cases q with
      | Var n t =>
        obtain ⟨_,_,rfl,_,_⟩ := hq
        exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), midNo (pmOther hc rfl rfl rfl)⟩
      | Comb n t =>
        obtain ⟨_,_,rfl,_,_⟩ := hq
        exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), midNo (pmOther hc rfl rfl rfl)⟩
      | Abs n t =>
        obtain ⟨_,_,rfl,_,_⟩ := hq
        exact .inr ⟨(by rintro ⟨_,_,_,h⟩; cases h), midNo (pmOther hc rfl rfl rfl)⟩
      | Const n t =>
        obtain ⟨un,ut,rfl,hn,ht⟩ := hq
        obtain rfl : un = STRING_v n := hn
        by_cases e : n = mlit "="
        · subst n
          refine .inl ⟨t,l,r,ut,ul,ur,rfl,ht,hl,hr,top _ ((pmSame hb rfl rfl rfl rfl).trans
            ((pmLok (b := [(mlit "v14",ut)]) ?_).trans (pmLvar _)))⟩
          refine (pmSame hc rfl rfl rfl rfl).trans ((pmLok (b := []) ?_).trans (pmLvar _))
          rfl
        · have e3 : eqs (mlit "=") n = false := (eqs_false _ _).mpr (Ne.symm e)
          refine .inr ⟨?_, midNo ((pmSame hc rfl rfl rfl rfl).trans (pmLno ?_ (pmLvar _)))⟩
          · rintro ⟨_,_,_,h⟩
            cases h
            exact e rfl
          · show pm c (Plit (StrLit (mlit "="))) (Litv (StrLit n)) [] = _
            simp only [pm, litEq, e3]; rfl

theorem pickHit {c : «namespace» mlstring mlstring (Nat × stamp)} {u : v} {bs : List (varN × v)}
    {n : varN} {e d : exp} (h : pm c eqPat u [] = .ok bs) :
    pick c u [(eqPat,e),(Pvar n,d)] = some (bs,e) := by
  have k : nodup (pat_bindings eqPat) = true := by rfl
  simp [pick,k,h,allFine,fine,pm]

theorem pickMiss {c : «namespace» mlstring mlstring (Nat × stamp)} {u : v}
    {n : varN} {e d : exp} (h : pm c eqPat u [] = .no) :
    pick c u [(eqPat,e),(Pvar n,d)] = some ([(n,u)],d) := by
  have k : nodup (pat_bindings eqPat) = true := by rfl
  have j : nodup (pat_bindings (Pvar n)) = true := by simp [pat_bindings,nodup]
  simp [pick,k,j,h,allFine,pm]

section
variable {ro : Prop} {T : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ} {n : mlstring}
  {a d e : exp} {x : holSyntax.term}

/-- match a term with an equation -/
theorem matEqM {Q : σ → σ × result (List v) v → Prop} (hx : Eval env a (TERM_TYPE x))
    (hb : getName env.c (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2))
    (hc : getName env.c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1))
    (yes : ∀ t l r ut ul ur, x = .Comb (.Comb (.Const (mlit "=") t) l) r → TYPE_TYPE t ut →
      TERM_TYPE l ul → TERM_TYPE r ur →
      EvalM ro (Aux.M7PartE.bindAll [(mlit "v11",ur),(mlit "v12",ul),(mlit "v14",ut)] env) st e Q T)
    (no : ∀ u, ¬ isEquation x → EvalM ro (Aux.M7PartE.bindAll [(n,u)] env) st d Q T) :
    EvalM ro env st (Mat a [(eqPat,e),(Pvar n,d)]) Q T := by
  refine matM hx fun w hw => ?_
  rcases pmEq hw hb hc with ⟨t,l,r,ut,ul,ur,h,h1,h2,h3,hp⟩ | ⟨h,hp⟩
  · exact ⟨_,_,pickHit hp,yes t l r ut ul ur h h1 h2 h3⟩
  · exact ⟨_,_,pickMiss hp,no w h⟩

theorem matEqE {Q : v → Prop} (hx : Eval env a (TERM_TYPE x))
    (hb : getName env.c (Short (mlit "Comb")) = some (2,TypeStamp (mlit "Comb") 42 2))
    (hc : getName env.c (Short (mlit "Const")) = some (2,TypeStamp (mlit "Const") 42 1))
    (yes : ∀ bs, isEquation x → ml_translator.Eval (Aux.M7PartE.bindAll bs env) e Q)
    (no : ∀ bs, ¬ isEquation x → ml_translator.Eval (Aux.M7PartE.bindAll bs env) d Q) :
    Eval env (Mat a [(eqPat,e),(Pvar n,d)]) Q := by
  refine matE hx fun w hw => ?_
  rcases pmEq hw hb hc with ⟨t,l,r,ut,ul,ur,h,h1,h2,h3,hp⟩ | ⟨h,hp⟩
  · exact ⟨_,_,pickHit hp,yes _ ⟨t,l,r,h⟩⟩
  · exact ⟨_,_,pickMiss hp,no _ h⟩
end

theorem isEqIff (x : holSyntax.term) : holKernel.is_eq x ↔ isEquation x := by
  constructor
  · intro h
    unfold holKernel.is_eq at h
    split at h
    · subst h; exact ⟨_,_,_,rfl⟩
    · exact h.elim
  · rintro ⟨t,l,r,rfl⟩
    exact (rfl : mlit "=" = mlit "=")

theorem symMiss {h : List holSyntax.term} {c : holSyntax.term} (n : ¬ isEquation c) :
    holKernel.SYM (.Sequent h c) = holKernel.raise_Failure (mlit "SYM") := by
  unfold holKernel.SYM
  split
  · rename_i m _ _ _ e
    cases e
    split
    · next e => subst e; exact absurd ⟨_,_,_,rfl⟩ n
    · rfl
  · rfl

/-- the function inside of `mk_eq` -/
def mkEqBody (p : holSyntax.term × holSyntax.term) : holKernel.M holSyntax.term :=
  st_ex_bind (holKernel.type_of p.1) fun ty =>
  st_ex_bind (holKernel.mk_const (mlit "=",[])) fun e =>
  st_ex_bind (holKernel.inst [(ty,holKernel.aty)] e) fun e' =>
  st_ex_bind (holKernel.mk_comb (e',p.1)) fun a =>
  st_ex_bind (holKernel.mk_comb (a,p.2)) st_ex_return

theorem mkEqTry (p : holSyntax.term × holSyntax.term) :
    holKernel.try mkEqBody p (mlit "mk_eq") = holKernel.mk_eq p := by
  unfold holKernel.mk_eq mkEqBody
  simp only [bindReturn]
  rfl

theorem alphaEq (h : List holSyntax.term) (c : holSyntax.term) (xs : List holSyntax.term) (p : holSyntax.term) :
    holKernel.ALPHA_THM (.Sequent h c) (xs,p) =
      (if holKernel.aconv c p ∧
          EVERY (fun x => EXISTS (holKernel.aconv x) (holKernel.list_to_hypset xs [])) h then
        st_ex_bind (holKernel.map holKernel.type_of (holKernel.list_to_hypset xs [])) fun ts =>
          if EVERY (fun t => t = holKernel.bool_ty) ts then
            st_ex_return (.Sequent (holKernel.list_to_hypset xs []) p)
          else holKernel.raise_Failure (mlit "ALPHA_THM")
      else holKernel.raise_Failure (mlit "ALPHA_THM")) := rfl

end Aux.M24PartD
