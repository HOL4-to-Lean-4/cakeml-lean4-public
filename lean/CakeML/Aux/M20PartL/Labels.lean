import CakeML.Aux.M20PartL.Bound
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.Semantics.LabProps

open Classical HOL misc stack_to_lab labLang
namespace Aux.M20PartL

abbrev labs (a : app_list line) := labProps.extract_labels (append a)

theorem extractApp (xs ys : List line) :
    labProps.extract_labels (xs ++ ys) =
      labProps.extract_labels xs ++ labProps.extract_labels ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [labProps.extract_labels, ih]

theorem labsApp (xs ys : app_list line) :
    labs (.Append xs ys) = labs xs ++ labs ys := by
  unfold labs
  rw [(append_thm (γ := Nat) xs ys ([] : List Nat)).1,extractApp]

theorem labsList (xs : List line) : labs (.List xs) = labProps.extract_labels xs := by
  simp [labs,append,append_aux]

theorem jumpLab (d : Nat ⊕ Nat) (xs : List line) :
    labProps.extract_labels (compile_jump d :: xs) = labProps.extract_labels xs := by
  cases d <;> rfl

def mark (x : Nat × Nat) (n k : Nat) := [(n,k)].count x
def below (x : Nat × Nat) (n k : Nat) := if x.1 = n ∧ x.2 < k then 1 else 0

theorem step (x : Nat × Nat) (n k : Nat) :
    below x n (k+1) = below x n k + mark x n k := by
  rcases x with ⟨a,b⟩
  simp [below,mark,List.count_cons]
  split <;> split <;> split <;> grind

theorem countCons (x a : Nat × Nat) (l : List (Nat × Nat)) :
    (a :: l).count x = mark x a.1 a.2 + l.count x := by
  simp [mark,List.count_cons,Nat.add_comm]

/- Count the source labels and the fresh interval separately. The extra label at
position one belongs only to top-level sequences. -/
set_option maxHeartbeats 1500000 in
theorem counts (x : Nat × Nat) (t : Prop) (p : stackLang.prog) (n m : Nat) (cs bs : List Nat) :
    let f := flatten t p n m cs bs
    (labs f.1).count x + below x n m =
      (stackProps.extract_labels p).count x + below x n f.2.2 +
        (if t ∧ is_Seq p then mark x n 1 else 0) := by
  fun_induction flatten t p n m cs bs
  all_goals try dsimp +zetaDelta only at *
  all_goals
    simp_all only [labsApp,labsList,jumpLab,labProps.extract_labels,stackProps.extract_labels,
      is_Seq, List.count_append, countCons, List.count_nil, step, and_true, and_false,
      false_and,true_and,if_true,if_false,Nat.add_zero,Nat.zero_add]
  all_goals try omega
  case case26 =>
    cases ‹stackLang.prog› <;> try simp [stackProps.extract_labels]
    case Call =>
      rename_i ret _ _ _ _ _ _ _ _ _ _ _ _ _ hn hs _ _ _ _ _
      rcases ret with _ | ⟨p,r,l,k⟩
      · exact (hn _ _ rfl).elim
      · exact (hs _ _ _ _ _ _ rfl).elim
    all_goals grind
  all_goals
    have skip (k : Nat) (c b : List Nat) (a : app_list line) (nr : Prop) (j : Nat) :
        flatten False .Skip n k c b = (a,nr,j) ↔ a = .List [] ∧ nr = False ∧ j = k := by
      simp [flatten,eq_comm]
    simp_all only [labsList, labProps.extract_labels, List.count_nil]
    all_goals omega

end Aux.M20PartL

