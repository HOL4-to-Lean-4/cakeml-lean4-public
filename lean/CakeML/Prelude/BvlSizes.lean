import CakeML.Compiler.Backend.ClosLang

open HOL
noncomputable section

/- HOL4: sptree$spt_size -/
def sptree.spt_size {α : Type} (f : α → Nat) : spt α → Nat
  | .LN => 0
  | .LS x => 1 + f x
  | .BN l r => 1 + sptree.spt_size f l + sptree.spt_size f r
  | .BS l x r => 1 + sptree.spt_size f l + f x + sptree.spt_size f r

namespace backend_common
/- HOL4: annotation_size x = 0 -/
def annotation_size (_ : annotation) : Nat := 0
/- HOL4: metadata_size (Metadata a0 a1) = 1 + (mlstring_size a0 + list_size annotation_size a1) -/
def metadata_size : metadata → Nat
  | .Metadata a b => 1 + mlstring.mlstring_size a + list_size annotation_size b
end backend_common
