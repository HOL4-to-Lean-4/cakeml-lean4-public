import CakeML.Aux.M20PartQ.Loops

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

abbrev Handler := Option (prog × Nat × Nat)

def handlers (i : spt Nat) (exc : Handler) : Handler :=
  exc.map fun x => (comp i x.1,x.2)

def after (p : prog) (exc : Handler) (l m : Nat) (o : Option (result α)) (t : state α C F) :
    Option (result α) × state α C F :=
  match o with
  | some (.Result x) => if x ≠ .Loc l m then (some .Error,t) else evaluate (p,t)
  | some (.Exception x) => match exc with
    | none => (some (.Exception x),t)
    | some (a,f,g) => if x ≠ .Loc f g then (some .Error,t) else evaluate (a,t)
  | none | some (.Break _) | some (.Continue _) => (some .Error,t)
  | v => (v,t)

theorem afterSim {t : state α C F} {c : Code} {k : Nat} (p : prog) (exc : Handler)
    (l m : Nat) (o : Option (result α)) (hc : Codes t.code c)
    (ek : ExactSpace o k t.stack_space) (ih : ∀ a, Sim t c a (comp i a))
    (ev : after p exc l m o t = (r,u)) (ne : r ≠ some .Error) :
    ∃ d a j, (d = 0 ∨ o ≠ some .TimeOut) ∧ Codes u.code a ∧
      after (comp i p) (handlers i exc) l m o {start t c d with stack_space := k} =
        (r,{u with code := a, stack_space := j}) ∧ ExactSpace r j u.stack_space := by
  cases o with
  | none => cases ev; contradiction
  | some v =>
    cases v <;> try (cases ev; contradiction)
    case Result x =>
      simp only [after] at ev ⊢
      split at ev
      · cases ev; contradiction
      · rename_i hx
        obtain ⟨d,a,j,ha,ea,ej⟩ := ih p ev ne
        refine ⟨d,a,j,.inr (by simp),ha,?_,ej⟩
        rw [if_neg hx,ek (by simp)]
        exact ea
    case Exception x =>
      rcases exc with _ | ⟨z,f,g⟩
      · cases ev
        exact ⟨0,c,k,.inl rfl,hc,rfl,ek⟩
      simp only [after,handlers,Option.map_some] at ev ⊢
      split at ev
      · cases ev; contradiction
      · rename_i hx
        obtain ⟨d,a,j,ha,ea,ej⟩ := ih z ev ne
        refine ⟨d,a,j,.inr (by simp),ha,?_,ej⟩
        rw [if_neg hx,ek (by simp)]
        exact ea
    all_goals
      cases ev
      exact ⟨0,c,k,.inl rfl,hc,rfl,ek⟩

def linkState (s : state α C F) (v l m : Nat) :=
  {set_var v (.Loc l m) s with clock := s.clock - 1}

theorem linkStart (nz : s.clock ≠ 0) (b : Code) (d v l m : Nat) :
    linkState (start s b d) v l m = start (linkState s v l m) b d := by
  simp only [linkState,start,set_var]
  rw [show s.clock+d-1 = s.clock-1+d by omega]

theorem evalCall (s : state α C F) (v l m : Nat) (dest : Nat ⊕ Nat) (p : prog)
    (exc : Handler) (hf : find_code dest (fdomsub s.regs v) s.code = some q) :
    evaluate (.Call (some (p,v,l,m)) dest exc,s) =
      if s.clock = 0 then (some .TimeOut,empty_env s) else
        let z := evaluate (q,linkState s v l m)
        after p exc l m z.1 z.2 := by
  rw [evaluate]
  simp only [hf,fix_clock_evaluate]
  rfl

theorem simCall (h : Codes s.code b) (ok : Ok i s.code) (ih : Smaller s)
    (p : prog) (v l m : Nat) (dest : Nat ⊕ Nat) (exc : Handler) :
    Sim s b (.Call (some (p,v,l,m)) dest exc)
      (.Call (some (comp i p,v,l,m)) dest (handlers i exc)) := by
  intro r u ev ne
  cases hf : find_code dest (fdomsub s.regs v) s.code with
  | none =>
    rw [evaluate] at ev
    simp only [hf] at ev
    cases ev; contradiction
  | some q =>
    obtain ⟨j,hj,ef⟩ := codesFind h hf
    rw [evalCall _ _ _ _ _ _ _ hf] at ev
    split at ev
    · rename_i hz
      cases ev
      apply doneZero (u := empty_env s) h
      rw [evalCall _ _ _ _ _ _ _ (q := comp_top j q) ef,if_pos hz]
      rfl
    · rename_i nz
      let v0 := linkState s v l m
      have lt : v0.clock < s.clock := by simp only [v0,linkState]; omega
      have sim := (ih q v0 b j lt h hj).1
      generalize he : evaluate (q,linkState s v l m) = z at ev
      obtain ⟨o,t⟩ := z
      change after p exc l m o t = (r,u) at ev
      have eno : o ≠ some .Error := by
        intro e; subst o; cases ev; contradiction
      obtain ⟨d,c,k,hc,ec,ek⟩ := sim he eno
      have lt' := Nat.lt_of_le_of_lt (evaluate_clock _ _ _ _ he) lt
      have ok' := okAfter (s := v0) ok he
      obtain ⟨x,a,y,hx,ha,ea,ey⟩ := afterSim p exc l m o hc ek
        (fun z => (ih z t c i lt' hc ok').2) ev ne
      refine ⟨d+x,a,y,ha,?_,ey⟩
      have run : evaluate (comp_top j q,start v0 b (d+x)) =
          (o,{start t c x with stack_space := k}) := by
        rcases hx with rfl | nt
        · exact ec
        · exact addEval (u := {t with stack_space := k}) ec nt x
      change evaluate (_,start s b (d+x)) = _
      rw [evalCall _ _ _ _ _ _ _ (q := comp_top j q) ef,
          if_neg (show (start s b (d+x)).clock ≠ 0 by simp only [start]; omega)]
      simp only [linkStart nz,show linkState s v l m = v0 from rfl,run]
      exact ea

end Aux.M20PartQ
end
