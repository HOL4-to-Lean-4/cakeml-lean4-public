import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

abbrev D := dataSem.state
abbrev B := bviSem.state
abbrev V := dataSem.v
abbrev W := bvlSem.v
abbrev Loc := spt V
abbrev Names := List Nat
abbrev DR := semanticPrimitives.result (List V) V
abbrev BR := semanticPrimitives.result (List W) bviSem.exn_or_ret

structure Model where
  val : V → W
  ref : bvlSem.ref V → bvlSem.ref W

def Codes (c : spt (Nat × bvi.exp × backend_common.metadata))
    (d : spt (Nat × dataLang.prog × backend_common.metadata)) :=
  sptree.wf c ∧ sptree.wf d ∧ sptree.domain c = sptree.domain d ∧
  ∀ i x n md, lookup i c = some (n,x,md) → lookup i d = some (n,compile_exp n x,md)

def Rel (m : Model) (s : B α β) (t : D α β) :=
  s.clock = t.clock ∧ s.arch_width = t.arch_width ∧ Codes s.code t.code ∧
  t.compile_oracle = PAIR_MAP I compile_prog ∘ s.compile_oracle ∧
  (s.compile = fun cfg p => t.compile cfg (compile_prog p)) ∧
  (∀ i, FLOOKUP s.refs i = lookup i (sptree.map m.ref t.refs)) ∧
  s.ffi = t.ffi ∧ s.global = t.global ∧ t.ptr_eq_oracle = s.ptr_eq_oracle

def Bound (l : Loc) (n : Nat) := ∀ k, n ≤ k → lookup k l = none
def Has (l : Loc) (ks : Names) := ∀ k ∈ ks, lookup k l ≠ none
def Keep (l r : Loc) (ks : Names) := ∀ k ∈ ks, lookup k r = lookup k l
def Corr (m : Model) (l : Loc) (ks : Names) (vs : List W) :=
  dataProps.var_corr vs ks (sptree.map m.val l)

variable {m : Model} {l r : Loc} {ks js : Names} {vs ws : List W} {n k : Nat}
theorem every_iff {X : Type} {p : X → Prop} {xs : List X} :
    EVERY p xs ↔ ∀ x ∈ xs, p x := by
  induction xs <;> simp [EVERY, *]

theorem Bound.lt (h : Bound l n) (hk : lookup k l ≠ none) : k < n :=
  Nat.lt_of_not_ge fun e => hk (h k e)

theorem Bound.mono {i : Nat} (h : Bound l n) (e : n ≤ i) : Bound l i :=
  fun k hk => h k (Nat.le_trans e hk)

theorem Bound.insert (h : Bound l n) (x : V) : Bound (sptree.insert n x l) (n+1) := by
  intro i hi
  rw [Aux.lookup_insert_ne _ _ _ _ (by omega), h i (by omega)]

theorem Keep.insert (h : Bound l n) (a : Has l ks) (x : V) : Keep l (sptree.insert n x l) ks :=
  fun k hk => Aux.lookup_insert_ne _ _ _ _ (Nat.ne_of_lt (h.lt (a k hk)))

theorem Corr.nil : Corr m l [] [] := by trivial

theorem corr_cons {x : W} : Corr m l (k::ks) (x::vs) ↔
    (lookup k l).map m.val = some x ∧ Corr m l ks vs := by
  simp only [Corr, dataProps.var_corr, LIST_REL, dataSem.get_var, Aux.lookup_map]

theorem Corr.has (h : Corr m l ks vs) : Has l ks := by
  induction ks generalizing vs with
  | nil => simp [Has]
  | cons i is ih =>
    cases vs with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨a,b⟩ := corr_cons.mp h
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · intro e; simp [e] at a
      exact ih b k hk

theorem Corr.keep (h : Corr m l ks vs) (a : Keep l r ks) : Corr m r ks vs := by
  induction ks generalizing vs with
  | nil => cases vs <;> exact h
  | cons i is ih =>
    cases vs with
    | nil => exact False.elim h
    | cons x xs =>
      rw [corr_cons, a i (by simp)]
      exact ⟨(corr_cons.mp h).1, ih (corr_cons.mp h).2 (fun k hk => a k (by simp [hk]))⟩

theorem Corr.append (h : Corr m l ks vs) (g : Corr m l js ws) : Corr m l (ks ++ js) (vs ++ ws) := by
  induction ks generalizing vs with
  | nil => cases vs with
    | nil => exact g
    | cons => exact False.elim h
  | cons i is ih =>
    cases vs with
    | nil => exact False.elim h
    | cons x xs => exact corr_cons.mpr ⟨(corr_cons.mp h).1, ih (corr_cons.mp h).2⟩

theorem Corr.get (h : Corr m l ks vs) : ∃ xs, dataSem.get_vars ks l = some xs ∧ vs = xs.map m.val := by
  induction ks generalizing vs with
  | nil => cases vs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => exact False.elim h
  | cons i is ih =>
    cases vs with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨a,b⟩ := corr_cons.mp h
      obtain ⟨ys,hy,rfl⟩ := ih b
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp a
      exact ⟨z::ys,by simp [dataSem.get_vars, dataSem.get_var, hz, hy],rfl⟩

theorem Corr.index (h : Corr m l ks vs) (hi : n < vs.length) :
    ∃ z, lookup (misc.any_el n ks 0) l = some z ∧ m.val z = EL n vs := by
  induction ks generalizing n vs with
  | nil => cases vs with
    | nil => simp at hi
    | cons => exact False.elim h
  | cons i is ih =>
    cases vs with
    | nil => simp at hi
    | cons x xs =>
      obtain ⟨a,b⟩ := corr_cons.mp h
      cases n with
      | zero => simpa [misc.any_el, EL, HD] using Option.map_eq_some_iff.mp a
      | succ n => simpa [misc.any_el, EL, TL] using ih b (n := n) (by simpa using hi)

theorem seq_eval (p q : dataLang.prog) (t : D α β) :
    dataSem.evaluate (.Seq p q,t) =
      let x := dataSem.evaluate (p,t)
      if x.1 = none then dataSem.evaluate (q,x.2) else x := by
  rw [dataSem.evaluate, dataSem.evaluateAux_fix_clock]

end Aux.M17PartW
