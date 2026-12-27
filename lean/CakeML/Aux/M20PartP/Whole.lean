import CakeML.Aux.M20PartP.Calls

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)
variable {α C F : Type} {f : spt Nat}
variable {c : Compiler C} {s : state α C F}

theorem lexLe {a b n m : Nat} (h : a ≤ b) (g : n < m) :
    Prod.Lex (· < ·) (· < ·) (a,n) (b,m) := by
  rcases Nat.lt_or_eq_of_le h with l | rfl
  · exact Prod.Lex.left _ _ l
  · exact Prod.Lex.right _ g

set_option maxHeartbeats 3000000 in
theorem whole (L : Laws α F c f) (p : prog) (s : state α C F) (h : Good c f s) :
    Sim c f p s := by
  have smaller : Smaller c f s := fun q u lt hu => whole L q u hu
  cases ep : p
  case Seq a b =>
    exact simSeq a b (whole L a s h) (whole L b _ (goodFix h a))
  case Loop a => exact simLoop L h a (whole L a s h) smaller
  case If cmp i ri a b => exact simIf L cmp i ri a b (whole L a s h) (whole L b s h)
  case Call ret dest exc =>
    rcases ret with _ | ⟨a,i,l,m⟩
    · exact simTailCall L h smaller dest exc
    · exact simCall L h smaller a i l m dest exc
  case RawCall dest => exact simRaw L h smaller dest
  case JumpLower a b dest => exact simJump L h smaller a b dest
  case Install a b d e g r => exact simInstall L h a b d e g r
  all_goals exact simLeaf L _ h (by trivial)
termination_by (s.clock,sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals try exact Prod.Lex.left _ _ (by omega)
  all_goals subst_vars
  all_goals try simp_wf
  all_goals
    first
    | apply Prod.Lex.right; omega
    | apply lexLe (fixLe _ _)
      omega

end Aux.M20PartP
