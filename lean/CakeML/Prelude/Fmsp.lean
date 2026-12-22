import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Sptree

noncomputable section
namespace fmsp
open HOL

/- HOL4: fmsp$FMSP AN BC fm sp <=>
    wf sp /\ !a n. AN a n ==> OPTREL BC (FLOOKUP fm a) (lookup n sp) -/
def FMSP (AN : α → Nat → Prop) (BC : β → γ → Prop) (fm : fmap α β) (sp : spt γ) :=
  sptree.wf sp ∧ ∀ a n, AN a n → OPTREL BC (FLOOKUP fm a) (sptree.lookup n sp)

/- HOL4: fmsp$sp2fm sp = FUN_FMAP (λk. THE (lookup k sp)) (domain sp) -/
def sp2fm {α : Type} [Nonempty α] (sp : spt α) :=
  FUN_FMAP (fun k => THE (sptree.lookup k sp)) (sptree.domain sp)

/- HOL4: fmsp$fm2sp fm = ITFMAP insert fm LN -/
def fm2sp (fm : fmap Nat α) : spt α :=
  SELECT (fun sp => sptree.wf sp ∧ ∀ k, sptree.lookup k sp = FLOOKUP fm k)

end fmsp
end
