/-
  Auxiliary (part D): a Boolean over-approximation of the nullable nonterminals of a grammar,
  and its instance for the CakeML grammar.
-/
import CakeML.Semantics.Proofs.GramProps
import CakeML.Aux.M3PartA.Peg
import CakeML.Aux.M3PartA.PegWellformed

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL grammar NTproperties

variable {α β : Type}

/-- the sentential form contains a symbol that cannot vanish -/
def stuck (eps : inf β → Bool) : List (symbol α β) → Bool
  | [] => false
  | .TOK _ :: _ => true
  | .NT n :: r => !eps n || stuck eps r

theorem stuck_append (eps : inf β → Bool) (a b : List (symbol α β)) :
    stuck eps (a ++ b) = (stuck eps a || stuck eps b) := by
  induction a with
  | nil => rfl
  | cons h t ih => cases h <;> simp [stuck, ih, Bool.or_assoc]

def Blocked (eps : inf β → Bool) (n : inf β) (rules : set (List (symbol α β))) : Prop :=
  eps n = false → ∀ r, rules r → stuck eps r = true

def AllBlocked (eps : inf β → Bool) : List (inf β × set (List (symbol α β))) → Prop
  | [] => True
  | p :: ps => Blocked eps p.1 p.2 ∧ AllBlocked eps ps

theorem allBlocked_mem {eps : inf β → Bool} {xs : List (inf β × set (List (symbol α β)))}
    (h : AllBlocked eps xs) : ∀ p ∈ xs, Blocked eps p.1 p.2 := by
  induction xs with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem not_nullable {G : grammar.grammar α β} (eps : inf β → Bool)
    {xs : List (inf β × set (List (symbol α β)))} (hG : G.rules = FUPDATE_LIST FEMPTY xs)
    (h : AllBlocked eps xs) {n : inf β} (hn : eps n = false) : ¬ nullableNT G n := by
  have key : ∀ a b : List (symbol α β), derives G a b → stuck eps b = false → stuck eps a = false := by
    intro a b hd
    induction hd with
    | refl => exact id
    | step x y z hs _ ih =>
      intro hz
      have hy := ih hz
      obtain ⟨p, m, r, s, rfl, rfl, hm, hr⟩ := hs
      simp only [stuck_append, Bool.or_eq_false_iff] at hy ⊢
      refine ⟨⟨hy.1.1, ?_⟩, hy.2⟩
      cases he : eps m with
      | true => simp [stuck, he]
      | false =>
        exfalso
        cases hl : FLOOKUP G.rules m with
        | none =>
          have hm : (FLOOKUP G.rules m).isSome = true := hm
          rw [hl] at hm
          cases hm
        | some rs =>
          have hmem : (m, rs) ∈ xs := by
            have hl' := hl
            rw [hG] at hl'
            rcases Aux.M3PartA.lookup_mem hl' with h | h
            · exact h
            · cases h
          have hr' : rs r := by
            have hr : FAPPLY G.rules m r := hr
            unfold FAPPLY at hr
            unfold FLOOKUP at hl
            rw [hl] at hr
            exact hr
          have := allBlocked_mem h _ hmem he r hr'
          rw [hy.1.2] at this
          cases this
  intro hd
  have := key _ _ hd rfl
  simp [stuck, hn] at this

def nullableNonterminal : gram.NT → Bool
  | .inl .nOptionalSignatureAscription | .inl .nOptTypEqn | .inl .nNonETopLevelDecs
  | .inl .nTopLevelDecs | .inl .nDecls | .inl .nLetDecs | .inl .nPEsfx
  | .inl .nSpecLineList | .inl .nTbaseList => true
  | _ => false

theorem cml_not_nullable {n : gram.NT} (hn : nullableNonterminal n = false) : ¬ nullableNT gram.cmlG n := by
  apply not_nullable nullableNonterminal (G := gram.cmlG) ?hG ?h hn
  case hG =>
    unfold gram.cmlG
    dsimp only
  repeat' apply And.intro
  all_goals first
    | exact trivial
    | (intro h; cases h; done)
    | (intro _ r hr
       repeat' first
         | (subst hr; rfl)
         | (refine Or.elim hr (fun hr => ?_) (fun hr => ?_))
         | exact False.elim hr
         | (obtain ⟨_, rfl, _⟩ := hr; rfl)
         | (obtain ⟨_, _, rfl, _⟩ := hr; rfl))

theorem nullable_of_rule {G : grammar.grammar α β} {n : inf β} (hd : FDOM G.rules n)
    (hr : FAPPLY G.rules n []) : nullableNT G n :=
  .step _ [] _ ⟨[], n, [], [], rfl, rfl, hd, hr⟩ (.refl _)

/-- membership in a concrete list -/
macro "in_list" : tactic => `(tactic| repeat' first | exact List.Mem.head _ | apply List.Mem.tail)

theorem cml_nullable {n : gram.NT} {l : List (List (symbol tokens.token gram.MMLnonT))}
    (hd : n ∈ [gram.mkNT .nTopLevelDecs, gram.mkNT .nTbaseList, gram.mkNT .nPEsfx])
    (hl : FAPPLY gram.cmlG.rules n = LIST_TO_SET l) (hr : [] ∈ l) : nullableNT gram.cmlG n := by
  apply nullable_of_rule
  · rw [gramProps.cmlG_FDOM]
    show n ∈ (_ : List gram.NT)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> in_list
  · rw [hl]
    exact hr

theorem nullable_TopLevelDecs : nullableNT gram.cmlG (gram.mkNT gram.nTopLevelDecs) :=
  cml_nullable (by in_list) gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.1 (by in_list)

theorem nullable_TbaseList : nullableNT gram.cmlG (gram.mkNT gram.nTbaseList) :=
  cml_nullable (by in_list) gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by in_list)

theorem nullable_PEsfx : nullableNT gram.cmlG (gram.mkNT gram.nPEsfx) :=
  cml_nullable (by in_list) gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by in_list)

end Aux.MCUPartD
