import CakeML.Prelude.Grammar

noncomputable section
open Classical
namespace NTproperties
open HOL grammar

/- HOL4: nullable G sf = derives G sf [] -/
def nullable (G : grammar α β) (sf : List (symbol α β)) := derives G sf []

/- HOL4: nullableNT = λG n. nullable G [NT n] -/
abbrev nullableNT (G : grammar α β) (n : inf β) := nullable G [NT n]

/- HOL4: nullableML seen [] = T ∧
  nullableML seen (TOK t :: _) = F ∧
  nullableML seen (NT n :: rest) =
    if n ∈ FDOM G.rules ∧ n ∉ seen then
      if G.rules ' n ∩ {r | nullableML (n INSERT seen) r} = ∅ then F
      else nullableML seen rest
    else F -/
def nullableML (G : grammar α β) (seen : set (inf β)) (sf : List (symbol α β)) : Prop :=
  go (FCARD G.rules) seen sf
where
  go (fuel : Nat) (seen : set (inf β)) : List (symbol α β) → Prop
    | [] => True
    | .TOK _ :: _ => False
    | .NT n :: rest =>
      match fuel, FLOOKUP G.rules n with
      | k + 1, some rules =>
        ¬ seen n ∧ (∃ r, rules r ∧ go k (INSERT n seen) r) ∧ go (k + 1) seen rest
      | _, _ => False
  termination_by rest => (fuel, rest.length)

/- HOL4: firstSet G sf = { t | ∃rest. derives G sf (TOK t :: rest) } -/
def firstSet (G : grammar α β) (sf : List (symbol α β)) : set α :=
  fun t => ∃ rest, derives G sf (TOK t :: rest)

/- HOL4: firstSetML seen [] = {} ∧ firstSetML seen (TOK t :: _) = {t} ∧
  firstSetML seen (NT n :: rest) =
    if n ∈ FDOM G.rules then
      (if n ∉ seen then BIGUNION (IMAGE (firstSetML (n INSERT seen)) (G.rules ' n)) else {}) ∪
      (if nullable G [NT n] then firstSetML seen rest else {})
    else {} -/
def firstSetML (G : grammar α β) (seen : set (inf β)) (sf : List (symbol α β)) : set α :=
  go (FCARD G.rules) seen sf
where
  go (fuel : Nat) (seen : set (inf β)) : List (symbol α β) → set α
    | [] => EMPTY
    | .TOK t :: _ => INSERT t EMPTY
    | .NT n :: rest =>
      match FLOOKUP G.rules n with
      | none => EMPTY
      | some rules =>
        let heads := match fuel with
          | 0 => EMPTY
          | k + 1 => if seen n then EMPTY else BIGUNION (IMAGE (go k (INSERT n seen)) rules)
        UNION heads (if nullableNT G n then go fuel seen rest else EMPTY)
  termination_by rest => (fuel, rest.length)

end NTproperties
