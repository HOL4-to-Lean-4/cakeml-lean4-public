import CakeML.Aux.M20PartP.Control

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)
variable {α C F : Type} {f : spt Nat}
variable {c : Compiler C} {s : state α C F}

theorem simTailCall (L : Laws α F c f) (h : Good c f s) (ih : Smaller c f s) (dest) (exc : Option (prog × Nat × Nat)) :
    Sim c f (.Call none dest exc) s := by
  rcases exc with _ | ⟨exc,a,b⟩
  all_goals
    unfold Sim
    rw [comp,evaluate]
    conv => rhs; rw [evaluate]
    rw [L.find]
    all_goals cases find_code dest s.regs s.code with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true,
        renClk,renEmpty L,renDec]
      first
      | rfl
      | split
        · rfl
        · have e := ih q (dec_clock s) (by simp only [dec_clock]; omega) (goodDec h)
          unfold Sim at e
          simp only [e,renFix,postFst,postSnd]
          split <;> rfl

theorem goodStart (h : Good c f s) (i : Nat) (l m : Nat) :
    Good c f {set_var i (.Loc l m) s with clock := s.clock-1} :=
  ⟨h.alloc,h.store,h.stack,h.compiler⟩


def after (p : prog) (exc : Option (prog × Nat × Nat)) (l m : Nat) (z : Option (result α) × state α C F) : Option (result α) × state α C F :=
  match z.1 with
  | some (.Result x) => if x ≠ .Loc l m then (some .Error,z.2) else evaluate (p,z.2)
  | some (.Exception x) => match exc with
    | none => (some (.Exception x),z.2)
    | some (b,u,v) => if x ≠ .Loc u v then (some .Error,z.2) else evaluate (b,z.2)
  | none | some (.Break _) | some (.Continue _) => (some .Error,z.2)
  | r => (r,z.2)

def handlers (f : spt Nat) (exc : Option (prog × Nat × Nat)) :=
  exc.map (fun v => (comp f v.1, v.2))

theorem afterMap (p : prog) (exc : Option (prog × Nat × Nat)) (l m : Nat)
    (z : Option (result α) × state α C F) (hp : Sim c f p z.2)
    (he : ∀ b u v, exc = some (b,u,v) → Sim c f b z.2) :
    after (comp f p) (handlers f exc) l m (post c f z) = post c f (after p exc l m z) := by
  obtain ⟨r,s⟩ := z
  cases r with
  | none => rfl
  | some r =>
    cases r <;> try rfl
    case Result x =>
      unfold after
      simp only [post]
      split
      · rfl
      · exact hp
    case Exception x =>
      rcases exc with _ | ⟨b,u,v⟩
      · rfl
      · unfold after
        simp only [handlers,Option.map_some,post]
        split
        · rfl
        · exact he b u v rfl

set_option maxHeartbeats 2000000 in
theorem simCall (L : Laws α F c f) (h : Good c f s) (ih : Smaller c f s)
    (p : prog) (i l m) (dest) (exc : Option (prog × Nat × Nat)) :
    Sim c f (.Call (some (p,i,l,m)) dest exc) s := by
  have clk (j : Nat) (u : state α C F) :
      ren c f {u with clock := j} = {ren c f u with clock := j} := rfl
  have ce : comp f (.Call (some (p,i,l,m)) dest exc) =
      .Call (some (comp f p,tlookup f i,l,m)) (dest_find_name f dest) (handlers f exc) := by
    rcases exc with _ | ⟨b,u,v⟩ <;> simp [comp,handlers]
  unfold Sim
  rw [ce,evaluate]
  conv => rhs; rw [evaluate]
  simp only [renFindSub L,renClk]
  cases find_code dest (fdomsub s.regs i) s.code with
  | none => rfl
  | some q =>
    simp only [Option.map_some]
    split
    · rw [renEmpty L]; rfl
    · have qev := ih q {set_var i (.Loc l m) s with clock := s.clock-1}
          (by simp only [set_var]; omega) (goodStart h i l m)
      unfold Sim at qev
      simp only [← L.put,← clk]
      simp only [qev,renFix,postFst,postSnd]
      let z := fix_clock {set_var i (.Loc l m) s with clock := s.clock-1}
        (evaluate (q,{set_var i (.Loc l m) s with clock := s.clock-1}))
      have gz : Good c f z.2 := goodFix (goodStart h i l m) q
      have lt : z.2.clock < s.clock := by
        have le := fixLe {set_var i (.Loc l m) s with clock := s.clock-1}
          (evaluate (q,{set_var i (.Loc l m) s with clock := s.clock-1}))
        change z.2.clock ≤ s.clock-1 at le
        omega
      change after (comp f p) (handlers f exc) l m (post c f z) = post c f (after p exc l m z)
      exact afterMap p exc l m z (ih p z.2 lt gz) (fun b u v _ => ih b z.2 lt gz)

end Aux.M20PartP
