import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.InferenceSizes
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
noncomputable section
open HOL
/- HOL4: misc$app_list_size f0 (List a0) = 1 + list_size f0 a0 /\
  app_list_size f0 (Append a0 a1) = 1 + (app_list_size f0 a0 + app_list_size f0 a1) /\ app_list_size f0 Nil = 0 -/
def misc.app_list_size {α : Type} (f : α → Nat) : misc.app_list α → Nat
  | .Nil => 0
  | .List xs => 1 + list_size f xs
  | .Append a b => 1 + (misc.app_list_size f a + misc.app_list_size f b)
