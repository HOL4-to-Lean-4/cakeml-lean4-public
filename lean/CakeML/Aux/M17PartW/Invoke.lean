import CakeML.Aux.M17PartW.Callee
open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

variable {m : Model} {s s' : B α β} {t u w : D α β} {n i j : Nat}
  {env vs : List W} {live corr ks js : Names} {r : BR} {tail : Prop}
  {p q : dataLang.prog} {d : DR} {x y z : bvi.exp} {xs : List bvi.exp}
open dataSem (evaluate call_env dec_clock push_env)
abbrev Handler := Option (Nat × dataLang.prog)
abbrev timeoutD : DR := Rerr (Rabort Rtimeout_error)
abbrev timeoutB : BR := Rerr (Rabort Rtimeout_error)

def TailCall (m : Model) (s : B α β) (t : D α β) (p : dataLang.prog) (args : List V)
    (x : bvi.exp) (ss : Option Nat) :=
  (t.clock = 0 → ∃ u, Rel m s u ∧ evaluate (p,t) = (some timeoutD,u)) ∧
  (t.clock ≠ 0 → ∀ d u, evaluate (compile_exp args.length x,call_env args ss (dec_clock t)) =
    (some d,u) → evaluate (p,t) = (some d,u))

def response (ns : Names) (handler : Handler) (d : DR) (u : D α β) :
    Option DR × D α β :=
  match d with
  | .Rval xs =>
    if xs.length = ns.length then
      match dataSem.pop_env u with
      | some w => (none,dataSem.set_vars ns xs w)
      | none => (some (Rerr (Rabort Rtype_error)),u)
    else (some (Rerr (Rabort Rtype_error)),u)
  | .Rerr (.Rraise v) =>
    match handler with
    | none => (some (Rerr (Rraise v)),u)
    | some (i,h) => evaluate (h,dataSem.set_var i v u)
  | .Rerr (.Rabort a) => (some (Rerr (Rabort a)),u)

def SavedCall (m : Model) (s : B α β) (t : D α β) (p : dataLang.prog) (args : List V)
    (x : bvi.exp) (ss : Option Nat) (l : Loc) (ns : Names) (handler : Handler) :=
  (t.clock = 0 → ∃ u, Rel m s u ∧ evaluate (p,t) = (some timeoutD,u)) ∧
  (t.clock ≠ 0 → ∀ d u, evaluate (compile_exp args.length x,
    call_env args ss (push_env l (IS_SOME handler) (dec_clock t))) =
    (some d,u) → evaluate (p,t) = response ns handler d u)

variable {args zs : List V} {ss : Option Nat} {dest : Option Nat} {handler : Handler}
  {l : Loc} {loc : Nat} {th v : V}

theorem targetTail (h : Rel m s t) (hv : dataSem.get_vars js t.locals = some zs)
    (hf : dataSem.find_code dest zs t.code t.stack_frame_sizes = some (args,compile_exp args.length x,ss)) :
    TailCall m s t (.Call none dest js none) args x ss := by
  unfold TailCall
  rw [evaluate.eq_11,hv]
  simp only [hf,↓reduceIte]
  constructor
  · intro hz
    rw [if_pos hz]; exact ⟨_,h.flush True,rfl⟩
  · intro hz d u e; rw [if_neg hz,e]

theorem targetSave (h : Rel m s t) (hv : dataSem.get_vars js t.locals = some zs)
    (hf : dataSem.find_code dest zs t.code t.stack_frame_sizes = some (args,compile_exp args.length x,ss))
    (hc : dataSem.cut_env (sptree.list_to_num_set ks) t.locals = some l)
    (hd : ALL_DISTINCT corr) (handler : Handler) :
    SavedCall m s t (.Call (some (corr,sptree.list_to_num_set ks)) dest js handler) args x ss l corr handler := by
  unfold SavedCall
  rw [evaluate.eq_11,hv]
  simp only [hf,hd,not_true_eq_false,↓reduceIte,hc]
  constructor
  · intro hz
    rw [if_pos hz]
    refine ⟨_,?_,rfl⟩
    unfold push_env
    split <;> exact ⟨by change s.clock = t.clock - 1; rw [h.1,hz],h.2⟩
  · intro hz d u e
    rw [if_neg hz,dataSem.evaluateAux_fix_clock,e]
    cases d with
    | Rval => cases hp : dataSem.pop_env u <;> simp [response,hp]
    | Rerr err => cases err <;> rfl

theorem forceTail (h : Rel m s t) (hv : dataSem.get_var i t.locals = some th)
    (ht : dataSem.dest_thunk th t.refs = .IsThunk .NotEvaluated v)
    (hf : dataSem.find_code (some loc) [th,v] t.code t.stack_frame_sizes =
      some (args,compile_exp args.length x,ss)) :
    TailCall m s t (.Force none loc i) args x ss := by
  unfold TailCall
  rw [evaluate.eq_10,hv]
  simp only [ht,hf]
  constructor
  · intro hz; rw [if_pos hz]; refine ⟨_,?_,rfl⟩; exact h
  · intro hz d u e; rw [if_neg hz,e]

theorem union_one (i : Nat) (v : V) (l : Loc) :
    sptree.union (sptree.insert i v LN) l = sptree.insert i v l := by
  induction i using Nat.strongRecOn generalizing l with
  | ind i ih =>
    have rec' := ih ((i-1)/2)
    cases l
    all_goals conv => lhs; arg 1; rw [sptree.insert]
    all_goals conv => rhs; rw [sptree.insert]
    all_goals
      split <;> first | rfl | (split <;> simp only [sptree.union,rec' (by omega)])

theorem set_one (i : Nat) (v : V) (t : D α β) :
    dataSem.set_vars [i] [v] t = dataSem.set_var i v t := by
  simp [dataSem.set_vars, dataSem.set_var,Aux.ZIP_eq,sptree.fromAList,union_one]

theorem forceSave (h : Rel m s t) (hv : dataSem.get_var i t.locals = some th)
    (ht : dataSem.dest_thunk th t.refs = .IsThunk .NotEvaluated v)
    (hf : dataSem.find_code (some loc) [th,v] t.code t.stack_frame_sizes =
      some (args,compile_exp args.length x,ss))
    (hc : dataSem.cut_env (sptree.list_to_num_set ks) t.locals = some l) (n : Nat) :
    SavedCall m s t (.Force (some (n,sptree.list_to_num_set ks)) loc i) args x ss l [n] none := by
  unfold SavedCall
  rw [evaluate.eq_10,hv]
  simp only [ht,hf,hc,IS_SOME]
  constructor
  · intro hz; rw [if_pos hz]
    refine ⟨_,?_,rfl⟩
    simp only [push_env,↓reduceIte]
    exact ⟨by change s.clock = t.clock - 1; rw [h.1,hz],h.2⟩
  · intro hz d u e
    rw [if_neg hz,dataSem.evaluateAux_fix_clock,e]
    cases d with
    | Rval ys =>
      simp only [response,LENGTH,List.length_cons,List.length_nil]
      split
      next he =>
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp he
        cases dataSem.pop_env u <;> simp [set_one,HD]
      · rfl
    | Rerr err => cases err <;> rfl

end Aux.M17PartW
