import CakeML.Aux.M20PartP.Install

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)
variable {α C F : Type} {f : spt Nat}
variable {c : Compiler C} {s : state α C F}

def Smaller (c : Compiler C) (f : spt Nat) (s : state α C F) :=
  ∀ (q : prog) (u : state α C F), u.clock < s.clock → Good c f u → Sim c f q u

theorem postFst (c : Compiler C) (f : spt Nat) (z : Option (result α) × state α C F) :
    (post c f z).1 = z.1 := rfl
theorem postSnd (c : Compiler C) (f : spt Nat) (z : Option (result α) × state α C F) :
    (post c f z).2 = ren c f z.2 := rfl
theorem renFix (c : Compiler C) (f : spt Nat) (s : state α C F) (z : Option (result α) × state α C F) :
    fix_clock (ren c f s) (post c f z) = post c f (fix_clock s z) := rfl
theorem fixLe (s : state α C F) (z : Option (result α) × state α C F) :
    (fix_clock s z).2.clock ≤ s.clock := Nat.min_le_left _ _

theorem simSeq (p q : prog) (hp : Sim c f p s)
    (hq : Sim c f q (fix_clock s (evaluate (p,s))).2) : Sim c f (.Seq p q) s := by
  unfold Sim at *
  rw [comp,evaluate]
  conv => rhs; rw [evaluate]
  simp only [hp,renFix,postFst,postSnd]
  split
  · exact hq
  · rfl

theorem simLoop (L : Laws α F c f) (h : Good c f s) (p : prog) (hp : Sim c f p s)
    (ih : Smaller c f s) : Sim c f (.Loop p) s := by
  unfold Sim at hp ⊢
  rw [comp,evaluate]
  conv => rhs; rw [evaluate]
  simp only [hp,renFix,postFst,postSnd,renClk,renDec,renEmpty L]
  split
  · split
    · rfl
    · have lt : (dec_clock (fix_clock s (evaluate (p,s))).2).clock < s.clock := by
        have := fixLe s (evaluate (p,s))
        simp only [dec_clock]
        omega
      have e := ih (.Loop p) _ lt (goodDec (goodFix h p))
      unfold Sim at e
      rw [comp] at e
      exact e
  · rfl

theorem simIf (L : Laws α F c f) (cmp i ri) (p q : prog)
    (hp : Sim c f p s) (hq : Sim c f q s) : Sim c f (.If cmp i ri p q) s := by
  have riEq : get_var_imm (ri_find_name f ri) (ren c f s) = get_var_imm ri s := by
    cases ri with
    | Reg j => exact L.get j s
    | Imm => rfl
  unfold Sim
  rw [comp,evaluate]
  conv => rhs; rw [evaluate]
  simp only [find_name,L.get,riEq]
  repeat' first | exact hp | exact hq | rfl | split

theorem simJump (L : Laws α F c f) (h : Good c f s) (ih : Smaller c f s) (a b dest) :
    Sim c f (.JumpLower a b dest) s := by
  have find := L.find (.inl dest) s
  rw [dest_find_name] at find
  unfold Sim
  rw [comp,evaluate]
  conv => rhs; rw [evaluate]
  simp only [find_name,L.get,find,renClk,renEmpty L,renDec]
  split
  · split
    · cases find_code (.inl dest) s.regs s.code with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        split
        · rfl
        · have e := ih q (dec_clock s) (by simp only [dec_clock]; omega) (goodDec h)
          unfold Sim at e
          simp only [e,postFst,postSnd]
          split <;> rfl
    · rfl
  · rfl

theorem renLookup (c : Compiler C) (f : spt Nat) (s : state α C F) (n : Nat) :
    sptree.lookup n (ren c f s).code = (sptree.lookup n s.code).map (fun v => (comp f v.1, v.2)) :=
  codeLookup f s.code n

theorem compDest (f : spt Nat) (p : prog) :
    dest_Seq (comp f p) = (dest_Seq p).map (fun v => (comp f v.1,comp f v.2)) := by
  cases p <;> try simp [comp,dest_Seq]
  case ShMemOp _ _ a => cases a; simp [comp,dest_Seq]
  case Call ret _ exc =>
    rcases ret with _ | ⟨p,i,l,m⟩ <;> rcases exc with _ | ⟨q,x,y⟩ <;> simp [comp,dest_Seq]

theorem simRaw (L : Laws α F c f) (h : Good c f s) (ih : Smaller c f s) (dest) :
    Sim c f (.RawCall dest) s := by
  unfold Sim
  simp only [comp]
  rw [evaluate]
  conv => rhs; rw [evaluate]
  rw [renLookup]
  cases sptree.lookup dest s.code with
  | none => rfl
  | some v =>
    obtain ⟨q,md⟩ := v
    simp only [Option.map_some,compDest,renClk,renEmpty L,renDec]
    cases dest_Seq q with
    | none => rfl
    | some v =>
      obtain ⟨p,b⟩ := v
      simp only [Option.map_some]
      split
      · rfl
      · have e := ih b (dec_clock s) (by simp only [dec_clock]; omega) (goodDec h)
        unfold Sim at e
        simp only [e,postFst,postSnd]
        split <;> rfl

end Aux.M20PartP
