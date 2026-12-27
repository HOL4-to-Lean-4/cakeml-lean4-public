import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackRawcall
import CakeML.Prelude.M16Library

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type}

abbrev Code := spt (prog × metadata)

def Ok (i : spt Nat) (a : Code) :=
  ∀ n v, lookup n i = some v → ∃ p m, lookup n a = some (.Seq (.StackAlloc v) p,m)

def Codes (a b : Code) :=
  domain b = domain a ∧ ∀ n x, lookup n a = some x →
    ∃ j, Ok j a ∧ lookup n b = some (comp_top j x.1,x.2)

structure Facts : Prop where
  labels : ∀ i p, get_labels (comp_top i p) = get_labels p
  empty : ∀ p, comp_top LN p = p
  seq : ∀ p q i d, comp_seq p q i d ≠ d →
    ∃ k n, p = .StackFree k ∧ q = .Call none (.inl n) none

variable {a b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

theorem okUnion (h : Ok i a) (c : Code) : Ok i (sptree.union a c) := by
  intro n v e
  obtain ⟨p,m,hp⟩ := h n v e
  exact ⟨p,m,by rw [Aux.lookup_union,hp]⟩

theorem okAfter (h : Ok i s.code) (ev : evaluate (p,s) = (r,u)) : Ok i u.code := by
  have fr := (M13PartO.ev_fr p s).code
  rw [ev] at fr
  obtain ⟨_,_,eq,_⟩ := fr
  change u.code = _ at eq
  rw [eq]
  suffices ∀ (cs : List Code) (a : Code), Ok i a → Ok i (FOLDL sptree.union a cs) from
    this _ _ h
  intro cs
  induction cs with
  | nil => exact fun _ e => e
  | cons x xs ih => exact fun _ e => ih _ (okUnion e x)

theorem codesUnion (D : Facts) (h : Codes a b) (c : Code) :
    Codes (sptree.union a c) (sptree.union b c) := by
  have dom (d : Code) (n : Nat) :
      domain (sptree.union d c) n = (domain d n ∨ domain c n) := by
    simp only [Aux.domain_iff,Aux.lookup_union]
    cases lookup n d <;> simp
  constructor
  · funext n
    rw [dom,dom,h.1]
  intro n x hx
  rw [Aux.lookup_union] at hx
  cases ha : lookup n a with
  | some y =>
    rw [ha] at hx
    cases hx
    obtain ⟨j,ok,hj⟩ := h.2 _ _ ha
    exact ⟨j,okUnion ok c,by rw [Aux.lookup_union,hj]⟩
  | none =>
    have hb : lookup n b = none := by
      cases e : lookup n b with
      | none => rfl
      | some y =>
        have mem := (Aux.domain_iff b n).mpr ⟨y,e⟩
        rw [h.1,Aux.domain_iff] at mem
        simp [ha] at mem
    rw [ha] at hx
    refine ⟨LN,by intro n v e; simp [LN,lookup] at e,?_⟩
    rw [Aux.lookup_union,hb,D.empty]
    exact hx

theorem codesMap (h : Codes a b) {n : Nat}
    (e : (lookup n a).map Prod.fst = some p) :
    ∃ j, Ok j a ∧ (lookup n b).map Prod.fst = some (comp_top j p) := by
  obtain ⟨⟨_,_⟩,he,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨j,hj,v⟩ := h.2 _ _ he
  exact ⟨j,hj,by rw [v]; rfl⟩

theorem codesFind (h : Codes a b) {d : Nat ⊕ Nat} {regs : fmap Nat (wordSem.word_loc α)}
    (he : find_code d regs a = some p) :
    ∃ j, Ok j a ∧ find_code d regs b = some (comp_top j p) := by
  cases d with
  | inl n => exact codesMap h he
  | inr r =>
    simp only [find_code] at he ⊢
    split at he
    · exact codesMap h he
    · contradiction


def ExactSpace (r : Option (result α)) (k m : Nat) :=
  r ≠ some .TimeOut ∧ r ≠ some (.Halt (.Word (n2w 2))) → k = m

def Done (s : state α C F) (b : Code) (q : prog) (r : Option (result α)) (u : state α C F) :=
  ∃ d c k, Codes u.code c ∧
    evaluate (q,{s with code := b, clock := s.clock + d}) =
      (r,{u with code := c, stack_space := k}) ∧ ExactSpace r k u.stack_space

def Sim (s : state α C F) (b : Code) (p q : prog) :=
  ∀ ⦃r u⦄, evaluate (p,s) = (r,u) → r ≠ some .Error → Done s b q r u

theorem doneZero (h : Codes u.code b)
    (e : evaluate (q,{s with code := b}) = (r,{u with code := b})) : Done s b q r u :=
  ⟨0,b,u.stack_space,h,e,fun _ => rfl⟩

theorem evalSeq (p q : prog) (s : state α C F) :
    evaluate (.Seq p q,s) = if (evaluate (p,s)).1 = none then
      evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate,fix_clock_evaluate]

theorem addEval {d : Nat} (e : evaluate (q,{s with code := b, clock := s.clock+d}) =
    (r,{u with code := a})) (nt : r ≠ some .TimeOut) (m : Nat) :
    evaluate (q,{s with code := b, clock := s.clock+(d+m)}) =
      (r,{u with code := a, clock := u.clock+m}) := by
  rw [← Nat.add_assoc]
  exact evaluate_add_clock _ _ _ _ m e nt

theorem simSeq {p' q' : prog} (hp : Sim s b p p')
    (hq : ∀ (u : state α C F) c, u.clock ≤ s.clock → Codes u.code c → Ok i u.code → Sim u c q q')
    (ok : Ok i s.code) : Sim s b (.Seq p q) (.Seq p' q') := by
  intro r u ev ne
  rw [evalSeq] at ev
  generalize h : evaluate (p,s) = z' at ev
  obtain ⟨o,z⟩ := z'
  cases o with
  | none =>
    obtain ⟨d,c,k,hc,ec,ek⟩ := hp h (by simp)
    obtain ⟨m,a,l,ha,ea,el⟩ :=
      hq z c (evaluate_clock _ _ _ _ h) hc (okAfter ok h) (by simpa using ev) ne
    rw [ek (by simp)] at ec
    refine ⟨d+m,a,l,ha,?_,el⟩
    rw [evalSeq,addEval ec (by simp) m]
    exact ea
  | some x =>
    simp only [reduceCtorEq,if_false] at ev
    cases ev
    obtain ⟨d,c,k,hc,ec,ek⟩ := hp h ne
    exact ⟨d,c,k,hc,by rw [evalSeq,ec]; simp,ek⟩

end Aux.M20PartQ
end
