import CakeML.Aux.M20PartQ.Adjust

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

theorem decExtra (s : state α C F) (b : Code) (d : Nat) :
    dec_clock (start s b (d+1)) = start s b d := by
  simp only [dec_clock,start,show s.clock+(d+1)-1 = s.clock+d by omega]

theorem enterSpace (nz : s.clock ≠ 0) (b : Code) (d k : Nat) (p : prog) :
    enter p (space (start s b d) k) =
      checked (evaluate (p,start (space (dec_clock s) k) b d)) := by
  rw [enter,if_neg (show (space (start s b d) k).clock ≠ 0 by simp only [space,start]; omega)]
  change checked (evaluate (p,space (dec_clock (start s b d)) k)) = _
  rw [decStart nz]
  rfl

theorem simAdjust (h : Codes s.code b) (ih : Smaller s) (k l n : Nat) {md : metadata}
    (hf : lookup n s.code = some (.Seq (.StackAlloc l) p,md)) :
    Sim s b (.Seq (.StackFree k) (.Call none (.inl n) none)) (adjust k l n) := by
  intro r u ev ne
  obtain ⟨hs,len⟩ := validFree ev ne
  obtain ⟨j,ok,hj⟩ := h.2 _ _ hf
  simp only [comp_top,comp] at hj
  rw [sourceSeq _ hs len hf] at ev
  split at ev
  · rename_i hz
    cases ev
    by_cases le : l ≤ k
    · refine ⟨0,b,s.stack_space+k-l,h,?_,fun e => (e.1 rfl).elim⟩
      change evaluate (_,start s b 0) = _
      rw [targetLe (start s b 0) hs len hj le,enter,
        if_pos (show (space (start s b 0) ((start s b 0).stack_space+k-l)).clock = 0 from hz)]
      rfl
    · refine ⟨0,b,s.stack_space,h,?_,fun e => (e.1 rfl).elim⟩
      change evaluate (_,start s b 0) = _
      rw [targetGt (start s b 0) hs hj (show k < l by omega),
        if_pos (show (start s b 0).clock = 0 from hz)]
      rfl
  · rename_i nz
    split at ev
    · rename_i overflow
      cases ev
      refine ⟨0,b,s.stack_space,h,?_,fun e => (e.2 rfl).elim⟩
      change evaluate (_,start s b 0) = _
      rw [targetGt (start s b 0) hs hj (show k < l by omega),
        if_neg (show (start s b 0).clock ≠ 0 from nz),
        if_pos (show (start s b 0).stack_space+k < l from overflow)]
      rfl
    · rename_i fits
      have sim := (ih p (space (dec_clock s) (s.stack_space+k-l)) b j
        (by simp only [space,dec_clock]; omega) h ok).2
      by_cases le : l ≤ k
      · apply checkedDone sim ev ne 0
        intro d
        rw [targetLe (start s b (d+0)) hs len hj le,enterSpace (s := s) nz]
        rfl
      · apply checkedDone sim ev ne 1
        intro d
        rw [targetGt (start s b (d+1)) hs hj (show k < l by omega),
          if_neg (show (start s b (d+1)).clock ≠ 0 by simp only [start]; omega),
          if_neg (show ¬(start s b (d+1)).stack_space+k < l from fits),
          decExtra,enterSpace (s := s) nz]
        rfl

theorem seqBoth (D : Facts) (h : Codes s.code b) (ok : Ok i s.code) (ih : Smaller s)
    (normal : Sim s b (.Seq p q) (.Seq (comp i p) (comp i q))) : Both s b i (.Seq p q) := by
  constructor
  · rw [comp_top]; exact normal
  rw [comp]
  by_cases e : comp_seq p q i (.Seq (comp i p) (comp i q)) = .Seq (comp i p) (comp i q)
  · rw [e]; exact normal
  obtain ⟨k,n,rfl,rfl⟩ := D.seq _ _ _ _ e
  simp only [comp_seq,dest_case]
  cases en : lookup n i with
  | none => exact normal
  | some l =>
    obtain ⟨a,m,ha⟩ := ok n l en
    exact simAdjust h ih k l n ha

end Aux.M20PartQ
end
