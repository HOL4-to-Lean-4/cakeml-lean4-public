import CakeML.Aux.M17PartX.Stack
noncomputable section
open Classical
namespace Aux.M17PartX
open HOL sptree dataLang data_live
open dataSem (v state evaluate get_var get_vars set_var set_vars jump_exc cut_env
  call_env push_env pop_env dec_clock find_code flush_state evaluateAux_fix_clock)
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open backend_common (list_delete)
set_option linter.unusedVariables false
set_option maxHeartbeats 1500000
variable {α β : Type} {s t u w : state α β} {l m : num_set} {x : Nat}

theorem simCongr {p q p' q' : Out α β} (h : Sim l p q) (a : p = p') (b : q = q') :
    Sim l p' q' := a ▸ b ▸ h

def forceResult (n : Nat) : Out α β → Out α β
  | (none,s) => (some (Rerr (Rabort Rtype_error)),s)
  | (some (.Rval xs),s) =>
    if LENGTH xs = 1 then
      match pop_env s with
      | none => (some (Rerr (Rabort Rtype_error)),s)
      | some a => (none,set_var n (HD xs) a)
    else (some (Rerr (Rabort Rtype_error)),s)
  | (some (.Rerr e),s) => (some (Rerr e),s)

theorem forceBody {a b : spt v} {args : List v} {ss : Option Nat} {c : prog}
    (r : Rel s t m) (j : J s t LN) (he : Agree a b (sptree.delete x l)) :
    Sim l (forceResult x (evaluate (c,start s args ss a False)))
      (forceResult x (evaluate (c,start t args ss b False))) := by
  apply afterEval (startEntry r) (pushJ r j he) (forceResult x) (forceResult x)
  · exact fun _ => rfl
  · exact fun _ => rfl
  intro q u w hr fr
  cases q with
  | Rerr e => exact done hr
  | Rval xs =>
    obtain ⟨z,y,hz,hy,rz⟩ := popBoth r he hr fr
    simp only [forceResult, hz, hy]
    split
    · exact done (writeVar rz _)
    · exact bad _

theorem forceTail (loc src : Nat) : Correct α β (.Force none loc src) l := by
  intro s t r j
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate, readVar r]
  cases get_var src t.locals with
  | none => exact bad _
  | some z =>
    simp only
    rw [show dataSem.dest_thunk z s.refs = dataSem.dest_thunk z t.refs by rw [r.refs]]
    cases dataSem.dest_thunk z t.refs with
    | IsThunk mode v =>
      cases mode with
      | Evaluated => exact done (flush r False)
      | NotEvaluated =>
        simp only
        rw [show find_code (some loc) [z,v] s.code s.stack_frame_sizes =
          find_code (some loc) [z,v] t.code t.stack_frame_sizes by rw [r.code,r.sizes]]
        cases find_code (some loc) [z,v] t.code t.stack_frame_sizes with
        | none => exact bad _
        | some p =>
          rcases p with ⟨args,c,ss⟩
          simp only
          by_cases hz : s.clock = 0
          · rw [if_pos hz, if_pos (r.clock.symm.trans hz)]
            exact done (timeout r)
          · rw [if_neg hz, if_neg (by rwa [← r.clock])]
            exact tailSim (c := c) (args := args) (ss := ss) r j
    | _ => exact bad _

theorem forceSome (loc src n : Nat) (names : num_set) :
    Correct α β (.Force (some (n,names)) loc src) l := by
  intro s t r j
  simp only [data_live.compile] at r ⊢
  have r' : Rel s t (sptree.inter names (sptree.delete n l)) :=
    r.weaken (fun k h => (ins src k).mpr (.inr h))
  rw [evaluate, evaluate, readVar r]
  cases get_var src t.locals with
  | none => exact bad _
  | some z =>
    simp only
    rw [show dataSem.dest_thunk z s.refs = dataSem.dest_thunk z t.refs by rw [r.refs]]
    cases dataSem.dest_thunk z t.refs with
    | IsThunk mode v =>
      cases mode with
      | Evaluated =>
        cases h : cut_env names s.locals with
        | none => exact bad _
        | some a =>
          obtain ⟨b,hb,he⟩ := trim r' h
          rw [hb]
          exact done (writeVar (r.localChange a b he) v)
      | NotEvaluated =>
        simp only
        rw [show find_code (some loc) [z,v] s.code s.stack_frame_sizes =
          find_code (some loc) [z,v] t.code t.stack_frame_sizes by rw [r.code,r.sizes]]
        cases find_code (some loc) [z,v] t.code t.stack_frame_sizes with
        | none => exact bad _
        | some p =>
          rcases p with ⟨args,c,ss⟩
          cases h : cut_env names s.locals with
          | none => exact bad _
          | some a =>
            obtain ⟨b,hb,he⟩ := trim r' h
            simp only [hb]
            by_cases hz : s.clock = 0
            · rw [if_pos hz, if_pos (r.clock.symm.trans hz)]
              exact done (timeout (startEntry (args := args) (ss := ss)
                (a := a) (b := b) (flag := False) r).1)
            · rw [if_neg hz, if_neg (by rwa [← r.clock]), evaluateAux_fix_clock, evaluateAux_fix_clock]
              refine simCongr (forceBody (args := args) (c := c) (ss := ss) r j he) ?_ ?_ <;>
                unfold start <;> generalize evaluate _ = p <;>
                rcases p with ⟨_ | (_ | _), _⟩ <;> rfl
    | _ => exact bad _

theorem callTail (dest : Option Nat) (vs : List Nat) (h : Option (Nat × prog)) :
    Correct α β (.Call none dest vs h) l := by
  intro s t r j
  simp only [data_live.compile] at r ⊢
  rw [evaluate, evaluate, tailVars vs r]
  cases get_vars vs t.locals with
  | none => exact bad _
  | some xs =>
    simp only [r.code, r.sizes, r.clock]
    cases find_code dest xs t.code t.stack_frame_sizes with
    | none => exact bad _
    | some p =>
      rcases p with ⟨args,c,ss⟩
      simp only
      split
      · split
        · exact done (flush r True)
        · exact tailSim (c := c) (args := args) (ss := ss) r j
      · exact bad _

def callResult (ns : List Nat) (h : Option (Nat × prog)) : Out α β → Out α β
  | (none,s) => (some (Rerr (Rabort Rtype_error)),s)
  | (some (.Rval xs),s) =>
    if LENGTH xs = LENGTH ns then
      match pop_env s with
      | none => (some (Rerr (Rabort Rtype_error)),s)
      | some z => (none,set_vars ns xs z)
    else (some (Rerr (Rabort Rtype_error)),s)
  | (some (.Rerr (.Rraise x)),s) =>
    match h with
    | none => (some (Rerr (Rraise x)),s)
    | some (n,c) => evaluate (c,set_var n x s)
  | (some (.Rerr (.Rabort e)),s) => (some (Rerr (Rabort e)),s)

inductive Handlers (α β : Type) (l : num_set) (ns : List Nat) :
    Option (Nat × prog) → Option (Nat × prog) → num_set → Prop where
  | plain : Handlers α β l ns none none (list_delete ns l)
  | caught (n : Nat) (c d : prog) (live : num_set) (hc : Correct α β c l)
      (eq : data_live.compile c l = (d,live)) :
      Handlers α β l ns (some (n,c)) (some (n,d))
        (sptree.union (list_delete ns l) (sptree.delete n live))

variable {ns : List Nat} {h h' : Option (Nat × prog)}

theorem Handlers.flag (hnd : Handlers α β l ns h h' m) : IS_SOME h = IS_SOME h' := by
  cases hnd <;> rfl

theorem callBody {a b : spt v} {args : List v} {ss : Option Nat} {c : prog} {k : num_set}
    (r : Rel s t k) (j : J s t LN) (he : Agree a b m) (hnd : Handlers α β l ns h h' m) :
    Sim l (callResult ns h (evaluate (c,start s args ss a (IS_SOME h))))
      (callResult ns h' (evaluate (c,start t args ss b (IS_SOME h)))) := by
  apply afterEval (startEntry r) (pushJ r j he) (callResult ns h) (callResult ns h')
  · exact fun _ => rfl
  · exact fun _ => rfl
  intro q u w hr fr
  cases q with
  | Rval xs =>
    obtain ⟨z,y,hz,hy,rz⟩ := popBoth r he hr fr
    have rv : Rel z y (list_delete ns l) := by
      cases hnd with
      | plain => exact rz
      | caught => exact rz.weaken (fun k hk => (either k).mpr (.inl hk))
    simp only [callResult, hz, hy]
    split
    · exact done (writeVars ns xs rv (by assumption))
    · exact bad _
  | Rerr err =>
    cases err with
    | Rabort e => exact done hr
    | Rraise val =>
      cases hnd with
      | plain => exact done hr
      | caught n src dst live ih eq =>
        simp only [IS_SOME, if_true] at fr
        have henv := fr.1
        have rl : Rel u w (sptree.delete n live) :=
          hr.localChange _ _ (fun k hk => henv k ((either k).mpr (.inr hk)))
        unfold Correct at ih
        rw [eq] at ih
        exact ih _ _ (writeVar rl val) (catchJ j fr)

theorem callSome (names : num_set) (dest : Option Nat) (vs : List Nat)
    (hnd : Handlers α β l ns h h' m) (r : Rel s t (list_insert vs (sptree.inter names m)))
    (j : J s t LN) :
    Sim l (evaluate (.Call (some (ns,names)) dest vs h,s))
      (evaluate (.Call (some (ns,sptree.inter names m)) dest vs h',t)) := by
  obtain ⟨ev,r'⟩ := readVars vs r
  rw [evaluate,evaluate,ev]
  cases get_vars vs t.locals with
  | none => exact bad _
  | some xs =>
    simp only [r.code,r.sizes]
    cases find_code dest xs t.code t.stack_frame_sizes with
    | none => exact bad _
    | some p =>
      rcases p with ⟨args,c,ss⟩
      simp only
      split
      · exact bad _
      cases e : cut_env names s.locals with
      | none => exact bad _
      | some a =>
        obtain ⟨b,hb,he⟩ := trim r' e
        simp only [hb, ← hnd.flag]
        by_cases hz : s.clock = 0
        · rw [if_pos hz, if_pos (r.clock.symm.trans hz)]
          exact done (timeout (startEntry (args := args) (ss := ss)
            (a := a) (b := b) (flag := IS_SOME h) r).1)
        · rw [if_neg hz, if_neg (by rwa [← r.clock]), evaluateAux_fix_clock, evaluateAux_fix_clock]
          rw [← hnd.flag]
          refine simCongr (callBody (args := args) (c := c) (ss := ss) r j he hnd) ?_ ?_ <;>
            unfold start <;> generalize evaluate _ = p <;>
            rcases p with ⟨_ | (_ | (_ | _)), _⟩ <;> rfl

end Aux.M17PartX

