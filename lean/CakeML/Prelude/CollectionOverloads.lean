import CakeML.Prelude.FiniteMap

noncomputable section
namespace HOL

/- HOL4: list$fEL = “λl i. EL i l” -/
abbrev fEL {α : Type} [Nonempty α] (l : List α) (i : Nat) : α :=
  EL i l

/- HOL4: list$fLUPDATE = “λk v l. LUPDATE v k l” -/
abbrev fLUPDATE {α : Type} (k : Nat) (v : α) (l : List α) : List α :=
  LUPDATE v k l

/- HOL4: finite_map$fmupdate = “λk v fm. fm |+ (k,v)” -/
abbrev fmupdate {α β : Type} (k : α) (v : β) (fm : fmap α β) : fmap α β :=
  FUPDATE fm (k, v)

end HOL
end
