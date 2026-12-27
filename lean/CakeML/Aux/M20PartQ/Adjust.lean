import CakeML.Aux.M20PartQ.Returns

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

def space (s : state α C F) (k : Nat) := {s with stack_space := k}

def adjust (k l n : Nat) : prog :=
  if l = k then .RawCall n
  else if l < k then .Seq (.StackFree (k-l)) (.RawCall n)
  else .Seq .Tick (.Seq (.StackAlloc (l-k)) (.RawCall n))

theorem freeSeq (s : state α C F) (k : Nat) (q : prog) (hs : s.use_stack = true)
    (len : ¬s.stack.length < s.stack_space+k) :
    evaluate (.Seq (.StackFree k) q,s) = evaluate (q,space s (s.stack_space+k)) := by
  rw [evalSeq,evaluate]
  simp only [if_neg (not_not.mpr hs),if_neg len,if_true]
  rfl

theorem allocSeq (s : state α C F) (k : Nat) (q : prog) (hs : s.use_stack = true) :
    evaluate (.Seq (.StackAlloc k) q,s) =
      if s.stack_space < k then (some (.Halt (.Word 2)),empty_env s)
      else evaluate (q,space s (s.stack_space-k)) := by
  rw [evalSeq,evaluate]
  simp only [if_neg (not_not.mpr hs)]
  split <;> simp [space]

theorem tickSeq (s : state α C F) (q : prog) :
    evaluate (.Seq .Tick q,s) =
      if s.clock = 0 then (some .TimeOut,empty_env s) else evaluate (q,dec_clock s) := by
  rw [evalSeq,evaluate]
  split <;> simp

theorem rawSeq (s : state α C F) {n : Nat} {md : metadata}
    (hf : lookup n s.code = some (.Seq p q,md)) :
    evaluate (.RawCall n,s) = enter q s := by
  rw [evaluate]
  simp only [hf,dest_Seq]
  rfl

theorem sourceSeq (s : state α C F) {k l n : Nat} {md : metadata}
    (hs : s.use_stack = true) (len : ¬s.stack.length < s.stack_space+k)
    (hf : lookup n s.code = some (.Seq (.StackAlloc l) p,md)) :
    evaluate (.Seq (.StackFree k) (.Call none (.inl n) none),s) =
      if s.clock = 0 then (some .TimeOut,empty_env (space s (s.stack_space+k)))
      else if s.stack_space+k < l then
        (some (.Halt (.Word 2)),empty_env (space (dec_clock s) (s.stack_space+k)))
      else checked (evaluate (p,space (dec_clock s) (s.stack_space+k-l))) := by
  rw [freeSeq _ _ _ hs len,evaluate]
  simp only [find_code,space,hf,Option.map_some,Option.isSome_none,Bool.false_eq_true,
    if_false,fix_clock_evaluate]
  split
  · rfl
  · rw [allocSeq (dec_clock {s with stack_space := s.stack_space+k}) _ _ hs]
    simp only [dec_clock]
    split
    · simp only [bad_fun_return,if_false]
    · rfl

theorem targetLe (s : state α C F) {k l n : Nat} {md : metadata}
    (hs : s.use_stack = true) (len : ¬s.stack.length < s.stack_space+k)
    (hf : lookup n s.code = some (.Seq q p,md)) (le : l ≤ k) :
    evaluate (adjust k l n,s) = enter p (space s (s.stack_space+k-l)) := by
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · rw [adjust,if_neg (Nat.ne_of_lt lt),if_pos lt,freeSeq _ _ _ hs (by omega),
      rawSeq (space s (s.stack_space+(k-l))) (p := q) (q := p) (md := md) hf]
    rw [show s.stack_space+(k-l) = s.stack_space+k-l by omega]
  · rw [adjust,if_pos rfl,rawSeq _ hf,Nat.add_sub_cancel]
    rfl

theorem targetGt (s : state α C F) {k l n : Nat} {md : metadata}
    (hs : s.use_stack = true) (hf : lookup n s.code = some (.Seq q p,md)) (lt : k < l) :
    evaluate (adjust k l n,s) =
      if s.clock = 0 then (some .TimeOut,empty_env s)
      else if s.stack_space+k < l then (some (.Halt (.Word 2)),empty_env (dec_clock s))
      else enter p (space (dec_clock s) (s.stack_space+k-l)) := by
  rw [adjust,if_neg (by omega),if_neg (by omega),tickSeq,
    allocSeq (dec_clock s) _ _ hs,
    rawSeq (space (dec_clock s) ((dec_clock s).stack_space-(l-k))) (p := q) (q := p) (md := md) hf]
  simp only [dec_clock,show s.stack_space < l-k ↔ s.stack_space+k < l by omega,
    show s.stack_space-(l-k) = s.stack_space+k-l by omega]

theorem validFree {k : Nat} (ev : evaluate (.Seq (.StackFree k) p,s) = (r,u))
    (ne : r ≠ some .Error) : s.use_stack = true ∧ ¬s.stack.length < s.stack_space+k := by
  rw [evalSeq,evaluate] at ev
  split at ev
  · simp only [reduceCtorEq,if_false] at ev
    cases ev; contradiction
  · rename_i hs
    split at ev
    · simp only [reduceCtorEq,if_false] at ev
      cases ev; contradiction
    · exact ⟨Classical.byContradiction hs,by assumption⟩

end Aux.M20PartQ
end
