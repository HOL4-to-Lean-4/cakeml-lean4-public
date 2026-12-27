import CakeML.Aux.M20PartI.Store

noncomputable section
namespace Aux.M20PartI
open HOL stackSem stackLang stackProps stack_remove Classical
open asm (arch_width)
open wordSem (word_loc Word Loc)
variable {α C F : Type}

abbrev Rel (α C F : Type) := state α C F → state α C F → Prop

def Post (R : Rel α C F) (r : Option (result α)) (s t : state α C F) : Prop :=
  match r with
  | some (.Halt _) | some .TimeOut | some (.FinalFFI _) => t.ffi = s.ffi
  | _ => R s t

def Sim (R : Rel α C F) (p q : prog) (s t : state α C F) : Prop :=
  ∀ ⦃r u⦄, evaluate (p,s) = (r,u) → r ≠ some .Error →
    ∃ c v, evaluate (q,{t with clock := t.clock+c}) = (r,v) ∧ Post R r u v

theorem zeroSim {R : Rel α C F} {r : Option (result α)} {t u v : state α C F} {q : prog}
    (e : evaluate (q,t) = (r,v)) (h : Post R r u v) :
    ∃ c v, evaluate (q,{t with clock := t.clock+c}) = (r,v) ∧ Post R r u v :=
  ⟨0,v,e,h⟩

theorem fixEval (p : prog) (s : state α C F) :
    fix_clock s (evaluate (p,s)) = evaluate (p,s) := stackSem.fix_clock_evaluate p s

theorem evalSeq (p q : prog) (s : state α C F) :
    evaluate (.Seq p q,s) = if (evaluate (p,s)).1 = none then
      evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate, fixEval]

theorem simSeq {R : Rel α C F} {p q p' q' : prog} {s t : state α C F}
    (hp : Sim R p p' s t)
    (hq : ∀ u v, u.clock ≤ s.clock → R u v → Sim R q q' u v) :
    Sim R (.Seq p q) (.Seq p' q') s t := by
  intro r u ev ne
  rw [evalSeq] at ev
  cases h : evaluate (p,s) with
  | mk o z =>
    rw [h] at ev
    cases o with
    | none =>
      obtain ⟨c,v,hv,hr⟩ := hp h (by simp)
      obtain ⟨d,w,hw,post⟩ := hq z v (evaluate_clock _ _ _ _ h) hr (by simpa using ev) ne
      refine ⟨c+d,w,?_,post⟩
      have ee := evaluate_add_clock _ _ _ _ d hv (by simp)
      rw [evalSeq, ← Nat.add_assoc]
      change evaluate (p',{t with clock := (t.clock+c)+d}) = _ at ee
      rw [ee]
      simpa only [if_true] using hw
    | some x =>
      simp only [reduceCtorEq, if_false] at ev
      cases ev
      obtain ⟨c,v,hv,hr⟩ := hp h ne
      exact ⟨c,v,by rw [evalSeq,hv]; simp,hr⟩

structure Links (R : Rel α C F) (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) : Prop where
  clk : ∀ {s t}, R s t → t.clock = s.clock
  ffi : ∀ {s t}, R s t → t.ffi = s.ffi
  dec : ∀ {s t}, R s t → R (dec_clock s) (dec_clock t)
  get : ∀ {s t n}, R s t → n < k → get_var n t = get_var n s
  setReg : ∀ {s t n} (v : word_loc α), R s t → n < k → R (set_var n v s) (set_var n v t)
  code : ∀ {s t n p md}, R s t → sptree.lookup n s.code = some (p,md) →
    sptree.lookup n t.code = some (comp aw jump off k p,md) ∧ reg_bound p k
  find : ∀ {s t d p}, R s t → (match d with | Sum.inr i => i < k | .inl _ => True) →
    find_code d s.regs s.code = some p →
    find_code d t.regs t.code = some (comp aw jump off k p) ∧ reg_bound p k
  findSub : ∀ {s t d p} (n : Nat), R s t → (match d with | Sum.inr i => i < k | .inl _ => True) →
    find_code d (fdomsub s.regs n) s.code = some p →
    find_code d (fdomsub t.regs n) t.code = some (comp aw jump off k p) ∧ reg_bound p k

theorem decExtra (s : state α C F) (c : Nat) (h : s.clock ≠ 0) :
    dec_clock {s with clock := s.clock+c} = {dec_clock s with clock := (dec_clock s).clock+c} := by
  simp only [dec_clock]
  congr 1
  omega

theorem simLoop {R : Rel α C F} {p q : prog} {s t : state α C F}
    (clk : ∀ {s t}, R s t → t.clock = s.clock)
    (ffi : ∀ {s t}, R s t → t.ffi = s.ffi)
    (hp : Sim R p q s t)
    (ih : ∀ u v, u.clock < s.clock → R u v → Sim R (.Loop p) (.Loop q) u v)
    (dec : ∀ {s t}, R s t → R (dec_clock s) (dec_clock t)) :
    Sim R (.Loop p) (.Loop q) s t := by
  intro r u ev ne
  rw [evaluate, fixEval] at ev
  cases h : evaluate (p,s) with
  | mk o z =>
    rw [h] at ev
    have ok : o ≠ some .Error := by
      rintro rfl
      simp only [cont_loop,exit_loop,if_false] at ev
      cases ev
      exact ne rfl
    obtain ⟨c,v,hv,hr⟩ := hp h ok
    by_cases hc : cont_loop o
    · have rel : R z v := by
        cases o with
        | none => exact hr
        | some x => cases x <;> first | exact hr | simp [cont_loop] at hc
      have e := clk rel
      simp only [hc, if_true] at ev
      by_cases hz : z.clock = 0
      · rw [if_pos hz] at ev
        cases ev
        refine ⟨c,empty_env v,?_,ffi (s := z) (t := v) rel⟩
        rw [evaluate,fixEval,hv]
        simp [hc,e,hz]
      · rw [if_neg hz] at ev
        have hz' := evaluate_clock _ _ _ _ h
        have lt : (dec_clock z).clock < s.clock := by simp [dec_clock]; omega
        obtain ⟨d,w,hw,post⟩ := ih _ _ lt (dec rel) ev ne
        refine ⟨c+d,w,?_,post⟩
        have nto : o ≠ some .TimeOut := by rintro rfl; exact hc
        have ee := evaluate_add_clock _ _ _ _ d hv nto
        change evaluate (q,{t with clock := (t.clock+c)+d}) = _ at ee
        rw [evaluate,fixEval, ← Nat.add_assoc, ee]
        simp only [hc, if_true, if_neg (show v.clock+d ≠ 0 by omega)]
        rw [decExtra _ _ (by omega)]
        exact hw
    · simp only [hc, if_false] at ev
      cases ev
      refine ⟨c,v,?_,?_⟩
      · rw [evaluate,fixEval,hv]; simp [hc]
      · cases o with
        | none => exact hr
        | some x =>
          cases x <;> simp only [exit_loop] <;> first | exact hr | split <;> exact hr


def tailRun (p : prog) (s : state α C F) :=
  if s.clock = 0 then (some result.TimeOut,empty_env s) else
    let z := evaluate (p,dec_clock s)
    if bad_fun_return z.1 then (some result.Error,z.2) else z

theorem simTail {R : Rel α C F} {p q : prog} {s t : state α C F}
    (clk : t.clock = s.clock) (ffi : t.ffi = s.ffi)
    (ih : s.clock ≠ 0 → Sim R p q (dec_clock s) (dec_clock t))
    {r u} (ev : tailRun p s = (r,u)) (ne : r ≠ some .Error) :
    ∃ c v, tailRun q {t with clock := t.clock+c} = (r,v) ∧ Post R r u v := by
  unfold tailRun at *
  by_cases h : s.clock = 0
  · rw [if_pos h] at ev
    cases ev
    exact ⟨0,empty_env t,by rw [if_pos (show t.clock+0 = 0 by omega)]; rfl,ffi⟩
  rw [if_neg h] at ev
  try dsimp only at ev
  split at ev
  · cases ev; exact (ne rfl).elim
  · rename_i ok
    rw [ev] at ok
    obtain ⟨c,v,hv,post⟩ := ih h ev ne
    refine ⟨c,v,?_,post⟩
    simp only [if_neg (show t.clock+c ≠ 0 by omega),decExtra t c (by omega),hv]
    exact if_neg ok

def afterCall (ret : prog) (l1 l2 : Nat) (exc : Option (prog × Nat × Nat))
    (r : Option (result α)) (u : state α C F) :=
  match r with
  | some (.Result x) => if x ≠ Loc l1 l2 then (some result.Error,u) else evaluate (ret,u)
  | some (.Exception x) => match exc with
    | none => (some (.Exception x),u)
    | some (h,a,b) => if x ≠ Loc a b then (some .Error,u) else evaluate (h,u)
  | none | some (.Break _) | some (.Continue _) => (some .Error,u)
  | o => (o,u)

def handlerMap (f : prog → prog) (exc : Option (prog × Nat × Nat)) :=
  match exc with
  | none => none
  | some (h,a,b) => some (f h,a,b)

theorem simAfter {R : Rel α C F} {p q : prog} {s t : state α C F}
    {ret : prog} {l1 l2 : Nat} {exc : Option (prog × Nat × Nat)} (f : prog → prog)
    (hp : Sim R p q s t)
    (hret : ∀ u v, u.clock ≤ s.clock → R u v → Sim R ret (f ret) u v)
    (hexc : ∀ b i j, exc = some (b,i,j) →
      ∀ u v, u.clock ≤ s.clock → R u v → Sim R b (f b) u v)
    {r u} (ev : afterCall ret l1 l2 exc (evaluate (p,s)).1 (evaluate (p,s)).2 = (r,u))
    (ne : r ≠ some .Error) :
    ∃ c v, (let z := evaluate (q,{t with clock := t.clock+c})
            afterCall (f ret) l1 l2 (handlerMap f exc) z.1 z.2) = (r,v) ∧ Post R r u v := by
  cases h : evaluate (p,s) with
  | mk o z =>
    rw [h] at ev
    have no : o ≠ some .Error := by
      rintro rfl
      change (some result.Error,z) = (r,u) at ev
      cases ev
      exact ne rfl
    obtain ⟨c,v,hv,hr⟩ := hp h no
    have le := evaluate_clock _ _ _ _ h
    have resume (b : prog) (rel : R z v) (nt : o ≠ some .TimeOut)
        (hs : Sim R b (f b) z v) (e : evaluate (b,z) = (r,u)) :
        ∃ d w, evaluate (q,{t with clock := t.clock+(c+d)}) =
          (o,{v with clock := v.clock+d}) ∧
          evaluate (f b,{v with clock := v.clock+d}) = (r,w) ∧ Post R r u w := by
      obtain ⟨d,w,hw,post⟩ := hs e ne
      refine ⟨d,w,?_,hw,post⟩
      rw [← Nat.add_assoc]
      exact evaluate_add_clock _ _ _ _ d hv nt
    dsimp only
    cases o with
    | none => cases ev; exact (ne rfl).elim
    | some a =>
      cases a with
      | Result x =>
        simp only [afterCall] at ev
        split at ev
        · cases ev; exact (ne rfl).elim
        · rename_i ok
          obtain ⟨d,w,hw,eq,post⟩ := resume ret hr (by simp) (hret z v le hr) ev
          exact ⟨c+d,w,by rw [hw]; simp only [afterCall,if_neg ok]; exact eq,post⟩
      | Exception x =>
        cases hx : exc with
        | none =>
          simp only [hx,afterCall] at ev
          cases ev
          exact ⟨c,v,by rw [hv]; rfl,hr⟩
        | some e =>
          obtain ⟨b,i,j⟩ := e
          simp only [hx,afterCall] at ev
          split at ev
          · cases ev; exact (ne rfl).elim
          · rename_i ok
            obtain ⟨d,w,hw,eq,post⟩ := resume b hr (by simp) (hexc b i j hx z v le hr) ev
            exact ⟨c+d,w,by rw [hw]; simp only [handlerMap,afterCall,if_neg ok]; exact eq,post⟩
      | Break _ | Continue _ => cases ev; exact (ne rfl).elim
      | _ => cases ev; exact ⟨c,v,by rw [hv]; rfl,hr⟩

variable {R : Rel α C F} {aw : arch_width} {jump : Prop} {off : Int × Int} {k : Nat}
    {s t : state α C F}

theorem simCall (L : Links R aw jump off k) (rel : R s t)
    (ret : Option (prog × Nat × Nat × Nat)) (dest : Nat ⊕ Nat) (exc : Option (prog × Nat × Nat))
    (hb : reg_bound (.Call ret dest exc) k)
    (ih : ∀ p u v, u.clock < s.clock → R u v → reg_bound p k →
      Sim R p (comp aw jump off k p) u v) :
    Sim R (.Call ret dest exc) (comp aw jump off k (.Call ret dest exc)) s t := by
  intro r u ev ne
  rw [comp.eq_def]
  rw [reg_bound.eq_def] at hb
  dsimp only at hb
  have clk := L.clk rel
  cases ret with
  | none =>
    rw [evaluate] at ev
    cases h : find_code dest s.regs s.code with
    | none => rw [h] at ev; cases ev; exact (ne rfl).elim
    | some p =>
      obtain ⟨ht,hp⟩ := L.find rel hb.1 h
      cases exc with
      | some e =>
        simp only [h,Option.isSome_some,if_true] at ev
        cases ev; exact (ne rfl).elim
      | none =>
        simp only [h,Option.isSome_none,Bool.false_eq_true,if_false,fixEval] at ev
        have hi (hh : s.clock ≠ 0) := ih p _ _ (by simp [dec_clock]; omega) (L.dec rel) hp
        obtain ⟨c,v,hv,post⟩ := simTail clk (L.ffi rel) hi (r := r) (u := u) ev ne
        refine ⟨c,v,?_,post⟩
        rw [evaluate]
        simp only [ht,Option.isSome_none,Bool.false_eq_true,if_false,fixEval]
        exact hv
  | some e =>
    obtain ⟨b,n,i,j⟩ := e
    rw [evaluate] at ev
    cases h : find_code dest (fdomsub s.regs n) s.code with
    | none => rw [h] at ev; cases ev; exact (ne rfl).elim
    | some p =>
      obtain ⟨ht,hp⟩ := L.findSub n rel hb.1 h
      by_cases hz : s.clock = 0
      · simp only [h,hz,if_true] at ev
        cases ev
        refine ⟨0,empty_env t,?_,L.ffi (s := s) (t := t) rel⟩
        rw [evaluate]
        simp only [ht,if_pos (show t.clock+0 = 0 by omega)]
        <;> rfl
      have rr := L.dec (L.setReg (.Loc i j) rel hb.2.2.1)
      let a := dec_clock (set_var n (.Loc i j) s)
      let d := dec_clock (set_var n (.Loc i j) t)
      have lt : a.clock < s.clock := by simp [a,dec_clock,set_var]; omega
      have hs := ih p a d lt rr hp
      have hr (u v : state α C F) (le : u.clock ≤ a.clock) (uv : R u v) :=
        ih b u v (by omega) uv hb.2.1
      have he (q : prog) (l m : Nat) (eq : exc = some (q,l,m))
          (u v : state α C F) (le : u.clock ≤ a.clock) (uv : R u v) :=
        ih q u v (by omega) uv (by rw [eq] at hb; exact hb.2.2.2)
      simp only [h,if_neg hz,fixEval] at ev
      obtain ⟨c,v,hv,post⟩ := simAfter (l1 := i) (l2 := j) (comp aw jump off k) hs hr he
        (r := r) (u := u) ev ne
      refine ⟨c,v,?_,post⟩
      rw [evaluate]
      simp only [ht,if_neg (show t.clock+c ≠ 0 by omega),fixEval]
      have heq : t.clock + c - 1 = d.clock + c := by simp [d,dec_clock,set_var]; omega
      rw [heq]
      exact hv

def leaf : prog → Prop
  | .Seq .. | .If .. | .Loop .. | .Call .. | .RawCall .. | .JumpLower .. => False
  | _ => True

theorem decLex {a b c d : Nat} (h : a ≤ b) (g : c < d) :
    Prod.Lex (· < ·) (· < ·) (a,c) (b,d) := by
  rcases Nat.lt_or_eq_of_le h with l|rfl
  · exact Prod.Lex.left _ _ l
  · exact Prod.Lex.right _ g

set_option maxHeartbeats 2400000 in
theorem whole (L : Links R aw jump off k)
    (basic : ∀ p u v, leaf p → R u v → reg_bound p k → Sim R p (comp aw jump off k p) u v)
    (p : prog) (s t : state α C F) (rel : R s t) (hb : reg_bound p k) :
    Sim R p (comp aw jump off k p) s t := by
  have clk := L.clk rel
  have smaller (q : prog) (u v : state α C F) (h : u.clock < s.clock)
      (r : R u v) (b : reg_bound q k) := whole L basic q u v r b
  cases ep : p <;> rw [ep] at hb
  case Seq p q =>
    simp only [reg_bound] at hb
    simp only [comp]
    refine simSeq (whole L basic p _ _ rel hb.1) ?_
    intro u v le r
    exact whole L basic q u v r hb.2
  case Loop p =>
    simp only [reg_bound] at hb
    simp only [comp]
    refine simLoop L.clk L.ffi (whole L basic p _ _ rel hb) ?_ L.dec
    intro u v lt r
    have e := smaller (.Loop p) _ _ lt r (by simpa only [reg_bound] using hb)
    rwa [comp] at e
  case Call ret dest exc => exact simCall L rel ret dest exc hb smaller
  case If cmp n ri p q =>
    simp only [reg_bound] at hb
    have hr : get_var_imm ri t = get_var_imm ri s := by
      cases ri with
      | Reg i => exact L.get rel hb.2.1
      | Imm i => rfl
    intro r u ev ne
    rw [evaluate] at ev
    simp only [comp]
    have ok (b : prog) (e : evaluate (b,s) = (r,u)) (h : Sim R b (comp aw jump off k b) s t)
        (eq : ∀ c, evaluate (.If cmp n ri (comp aw jump off k p) (comp aw jump off k q),
            {t with clock := t.clock+c}) = evaluate (comp aw jump off k b,{t with clock := t.clock+c})) :
        ∃ c v, evaluate (.If cmp n ri (comp aw jump off k p) (comp aw jump off k q),
            {t with clock := t.clock+c}) = (r,v) ∧ Post R r u v := by
      obtain ⟨c,v,hv,post⟩ := h e ne
      exact ⟨c,v,(eq c).trans hv,post⟩
    have e (c : Nat) : get_var n {t with clock := t.clock+c} = get_var n s := L.get (t := t) rel hb.1
    have f (c : Nat) : get_var_imm ri {t with clock := t.clock+c} = get_var_imm ri s := by
      cases ri <;> exact hr
    split at ev
    · cases ev; exact (ne rfl).elim
    · rename_i x hx
      split at ev
      · cases ev; exact (ne rfl).elim
      · rename_i y hy
        split at ev
        · rename_i a ha
          split at ev
          · rename_i e1
            exact ok p ev (whole L basic p _ _ rel hb.2.2.1) (by
              intro c; rw [evaluate]; simp only [e,f,hx,hy,ha,if_pos e1])
          · rename_i e1
            exact ok q ev (whole L basic q _ _ rel hb.2.2.2) (by
              intro c; rw [evaluate]; simp only [e,f,hx,hy,ha,if_neg e1])
        · cases ev; exact (ne rfl).elim
  case RawCall n =>
    intro r u ev ne
    rw [evaluate] at ev
    cases h : sptree.lookup n s.code with
    | none => rw [h] at ev; cases ev; exact (ne rfl).elim
    | some z =>
      obtain ⟨b,md⟩ := z
      obtain ⟨ht,bb⟩ := L.code rel h
      rw [h] at ev
      cases b <;> try (cases ev; exact (ne rfl).elim)
      rename_i p q
      simp only [reg_bound] at bb
      have hi (hh : s.clock ≠ 0) := smaller q _ _ (by simp [dec_clock]; omega) (L.dec rel) bb.2
      obtain ⟨c,v,hv,post⟩ := simTail clk (L.ffi rel) hi (r := r) (u := u) ev ne
      refine ⟨c,v,?_,post⟩
      simp only [comp]
      rw [evaluate]
      simp only [comp] at ht
      simp only [ht,dest_Seq]
      exact hv
  case JumpLower i j n =>
    intro r u ev ne
    simp only [reg_bound] at hb
    simp only [comp]
    have a (c : Nat) : get_var i {t with clock := t.clock+c} = get_var i s := L.get (t := t) rel hb.1
    have b (c : Nat) : get_var j {t with clock := t.clock+c} = get_var j s := L.get (t := t) rel hb.2
    rw [evaluate] at ev
    split at ev
    · rename_i x y hx hy
      split at ev
      · rename_i lo
        split at ev
        · rename_i q hq
          obtain ⟨ht,bb⟩ := L.find rel (d := Sum.inl n) trivial hq
          have hi (hh : s.clock ≠ 0) := smaller q _ _ (by simp [dec_clock]; omega) (L.dec rel) bb
          obtain ⟨c,v,hv,post⟩ := simTail clk (L.ffi rel) hi (r := r) (u := u) ev ne
          refine ⟨c,v,?_,post⟩
          rw [evaluate]
          simp only [a,b,hx,hy,if_pos lo,ht]
          exact hv
        · cases ev; exact (ne rfl).elim
      · rename_i lo
        cases ev
        exact ⟨0,t,by rw [evaluate]; simp only [a,b,hx,hy,if_neg lo]; rfl,rel⟩
    · cases ev; exact (ne rfl).elim
  all_goals exact basic _ _ _ (by trivial) rel hb
termination_by (s.clock,sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals try exact Prod.Lex.left _ _ (by omega)
  all_goals subst_vars
  all_goals try simp_wf
  all_goals
    first
    | apply Prod.Lex.right; omega
    | apply decLex <;> omega
end Aux.M20PartI
