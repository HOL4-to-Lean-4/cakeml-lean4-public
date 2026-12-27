import CakeML.Aux.M20PartQ.Atomic

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

def Both (s : state α C F) (b : Code) (i : spt Nat) (p : prog) :=
  Sim s b p (comp_top i p) ∧ Sim s b p (comp i p)

def Smaller (s : state α C F) :=
  ∀ (p : prog) (v : state α C F) (c : Code) (j : spt Nat),
    v.clock < s.clock → Codes v.code c → Ok j v.code → Both v c j p

def checked (z : Option (result α) × state α C F) :=
  if bad_fun_return z.1 then (some result.Error,z.2) else z

def enter (p : prog) (s : state α C F) :=
  if s.clock = 0 then (some result.TimeOut,empty_env s)
  else checked (evaluate (p,dec_clock s))

def start (s : state α C F) (b : Code) (d : Nat) := {s with code := b, clock := s.clock + d}

theorem decStart (nz : s.clock ≠ 0) (b : Code) (d : Nat) :
    dec_clock (start s b d) = start (dec_clock s) b d := by
  simp only [start,dec_clock]
  rw [show s.clock+d-1 = s.clock-1+d by omega]

theorem checkedDone {v : state α C F} {p' : prog} (sim : Sim v b p p')
    (ev : checked (evaluate (p,v)) = (r,u)) (ne : r ≠ some .Error)
    (extra : Nat) (target : ∀ d, evaluate (q,start s b (d+extra)) =
      checked (evaluate (p',start v b d))) : Done s b q r u := by
  unfold checked at ev
  split at ev
  · cases ev; contradiction
  · rename_i hn
    rw [ev] at hn
    obtain ⟨d,c,k,hc,ec,ek⟩ := sim ev ne
    refine ⟨d+extra,c,k,hc,?_,ek⟩
    change evaluate (q,start s b (d+extra)) = _
    rw [target,checked]
    unfold start
    rw [ec,if_neg hn]

theorem enterDone {p' : prog} (h : Codes s.code b)
    (sim : s.clock ≠ 0 → Sim (dec_clock s) b p p')
    (ev : enter p s = (r,u)) (ne : r ≠ some .Error)
    (target : ∀ d, evaluate (q,start s b d) = enter p' (start s b d)) : Done s b q r u := by
  unfold enter at ev
  split at ev
  · rename_i hz
    cases ev
    refine doneZero h ?_
    have e := target 0
    rw [enter,if_pos (show (start s b 0).clock = 0 from hz)] at e
    exact e
  · rename_i nz
    apply checkedDone (sim nz) ev ne 0
    intro d
    rw [target,enter,if_neg (show (start s b (d+0)).clock ≠ 0 by simp only [start]; omega),
      decStart nz,Nat.add_zero]

theorem simTail (h : Codes s.code b) (ih : Smaller s) (dest exc) :
    Sim s b (.Call none dest exc) (.Call none dest exc) := by
  intro r u ev ne
  rw [evaluate] at ev
  cases hf : find_code dest s.regs s.code with
  | none => rw [hf] at ev; cases ev; contradiction
  | some p =>
    obtain ⟨j,ok,hj⟩ := codesFind h hf
    simp only [hf,fix_clock_evaluate] at ev
    split at ev
    · cases ev; contradiction
    · rename_i hn
      apply enterDone (p := p) (p' := comp_top j p) h _ ev ne
      · intro d
        rw [evaluate]
        simp only [start,hj,if_neg hn,fix_clock_evaluate]
        rfl
      · intro nz
        exact (ih p (dec_clock s) b j (by simp only [dec_clock]; omega) h ok).1

theorem simRaw (h : Codes s.code b) (ih : Smaller s) (n) :
    Sim s b (.RawCall n) (.RawCall n) := by
  intro r u ev ne
  rw [evaluate] at ev
  cases hf : lookup n s.code with
  | none => rw [hf] at ev; cases ev; contradiction
  | some v =>
    obtain ⟨p,m⟩ := v
    obtain ⟨j,ok,hj⟩ := h.2 _ _ hf
    simp only [hf] at ev
    cases p <;> simp only [dest_Seq] at ev <;> try (cases ev; contradiction)
    case Seq a p =>
      apply enterDone (p := p) (p' := comp j p) h _ ev ne
      · intro d
        rw [evaluate]
        simp only [start,hj,comp_top,dest_Seq]
        rfl
      · intro nz
        exact (ih p (dec_clock s) b j (by simp only [dec_clock]; omega) h ok).2

theorem simJump (h : Codes s.code b) (ih : Smaller s) (x y n) :
    Sim s b (.JumpLower x y n) (.JumpLower x y n) := by
  intro r u ev ne
  rw [evaluate] at ev
  split at ev
  · rename_i a d ha hd
    split at ev
    · rename_i lo
      split at ev
      · rename_i p hf
        obtain ⟨j,ok,hj⟩ := codesFind h hf
        apply enterDone (p := p) (p' := comp_top j p) h _ ev ne
        · intro k
          rw [evaluate]
          simp only [start,get_var] at ha hd ⊢
          rw [ha,hd]
          simp only [if_pos lo,hj]
          rfl
        · intro nz
          exact (ih p (dec_clock s) b j (by simp only [dec_clock]; omega) h ok).1
      · cases ev; contradiction
    · rename_i lo
      cases ev
      apply doneZero h
      rw [evaluate]
      simp only [get_var] at ha hd ⊢
      rw [ha,hd]
      simp only [if_neg lo]
  · cases ev; contradiction

theorem simIf (cmp x ri) (p' q' : prog)
    (hp : Sim s b p p') (hq : Sim s b q q') :
    Sim s b (.If cmp x ri p q) (.If cmp x ri p' q') := by
  intro r u ev ne
  rw [evaluate] at ev
  have ge (d v) : get_var v (start s b d) = get_var v s := rfl
  have gi (d) : get_var_imm ri (start s b d) = get_var_imm ri s := by cases ri <;> rfl
  split at ev <;> try (cases ev; contradiction)
  rename_i a ha
  split at ev <;> try (cases ev; contradiction)
  rename_i y hy
  split at ev <;> try (cases ev; contradiction)
  rename_i z hz
  split at ev
  · obtain ⟨d,c,k,hc,ec,ek⟩ := hp ev ne
    refine ⟨d,c,k,hc,?_,ek⟩
    change evaluate (_,start s b d) = _
    rw [evaluate]
    simp only [ge,gi,ha,hy,hz,if_pos ‹z›]
    exact ec
  · obtain ⟨d,c,k,hc,ec,ek⟩ := hq ev ne
    refine ⟨d,c,k,hc,?_,ek⟩
    change evaluate (_,start s b d) = _
    rw [evaluate]
    simp only [ge,gi,ha,hy,hz,if_neg ‹¬z›]
    exact ec

end Aux.M20PartQ
end
