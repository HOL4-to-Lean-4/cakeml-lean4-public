import CakeML.Aux.M19PartN.Tail

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace Exception Word word_loc)
open dataSem (v)
open data_to_word (config comp adjust_var adjust_sets)
open data_to_word_gcProof
open backendProps (option_le)
open sptree (lookup)
open Aux.M12PartC (ev_Seq ev_If evaluate_ck ev_Call_none ev_Call_some)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]
variable {c : config} {s u : dataSem.state C F} {t z : wordSem.state A C F}
  {n l i j : Nat} {ls : List (Nat × Nat)} {r : DR}
  {p : wordLang.prog} {q : Option (wordSem.result A)}

open Aux.M12PartC (callSt callRet)

abbrev Handler := Option (Nat × dataLang.prog)
abbrev Envs (A : Type) := spt (word_loc A) × spt (word_loc A)

def wh (c : config) (n l : Nat) (h : Handler) : Option (Nat × wordLang.prog × Nat × Nat) :=
  h.map fun (x,d) => (adjust_var x,(comp c n (l+2) d).1,n,l+1)

abbrev dc (s : dataSem.state C F) (ys : List v) (ss : Option Nat) (x : spt v) (h : Handler) :=
  dataSem.call_env ys ss (dataSem.push_env x (IS_SOME h) (dataSem.dec_clock s))

/-- The source continuation after a call that saved a frame. A thunk call
with a destination uses the same continuation with a single result. -/
def after (ns : List Nat) (h : Handler) : DR × dataSem.state C F → DR × dataSem.state C F
  | (none,s) => (err,s)
  | (some (.Rval xs),s) =>
    if xs.length = ns.length then
      match dataSem.pop_env s with
      | none => (err,s)
      | some u => (none,dataSem.set_vars ns xs u)
    else (err,s)
  | (some (.Rerr (.Rraise a)),s) =>
    match h with
    | none => (some (Rerr (Rraise a)),s)
    | some (m,d) => dataSem.evaluate (d,dataSem.set_var m a s)
  | (some (.Rerr (.Rabort a)),s) => (some (Rerr (Rabort a)),s)

theorem afterExhaust {ns : List Nat} {h : Handler} {a : DR}
    (e : after ns h (a,s) = (r,u)) (ne : r ≠ err)
    (ew : wordSem.evaluate (p,t) = (some NotEnoughSpace,z))
    (b : option_le z.stack_max s.stack_max) (sp : Exhaust c s z) :
    Sim c i j ls t p r u := by
  rcases a with _ | (vs | (x | ab))
  · rw [after] at e; cases e; contradiction
  · rw [after] at e
    split at e
    · split at e
      · cases e; contradiction
      next w hw =>
        cases e
        obtain ⟨ef,_,em,_⟩ := dataProps.pop_env_const _ _ hw
        have es := dataProps.pop_env_safe_for_space _ _ hw
        apply outSim ew
        · simpa [dataSem.set_vars,em] using b
        · simpa [Exhaust,dataSem.set_vars,ef,es] using sp
    · cases e; contradiction
  · rcases h with _ | ⟨k,d⟩
    · rw [after] at e; cases e; exact outSim ew b sp
    · rw [after] at e
      exact outLater (s := dataSem.set_var k x s) (d := d) ew b sp e
  · rw [after] at e; cases e; exact outSim ew b sp

theorem afterReturn {ns : List Nat} {h : Handler} {xs : List v} {ws : List (word_loc A)}
    {ys : List (word_loc A)} {ss : Option Nat} {envs : Envs A} {prog : wordLang.prog}
    {s' : dataSem.state C F}
    (e : after ns h (some (Rval xs),s') = (r,u)) (ne : r ≠ err)
    (ez : wordSem.evaluate (prog,callSt ys ss envs (wh c n l h) t) = (some (Result (Loc n l) ws),z))
    (ew : wordSem.evaluate (p,t) =
      callRet (MAP adjust_var ns) envs .Skip n l (wh c n l h) (some (Result (Loc n l) ws),z))
    (len : LENGTH ws = LENGTH xs)
    (hr : state_rel c n l s' z (some (ZIP (xs,ws))) ((i,j)::ls))
    (hp : ptr_eq_link c s' z) : Sim c i j ls t p r u := by
  rw [after] at e
  split at e
  case isFalse => cases e; contradiction
  next hlen =>
    split at e
    · cases e; contradiction
    next v' hv =>
      cases e
      obtain ⟨z',i',j',ll,he,eq,rel⟩ := restore ns xs ws hlen.symm len.symm hr hv
      cases eq
      have domain := evaluate_IMP_domain_EQ prog ys ss envs (wh c n l h) t _ _ _ _ ⟨ez,he⟩
      obtain ⟨_,ho,hr',_⟩ := wordProps.pop_env_const _ _ he he
      have hd := (dataProps.pop_env_const _ _ hv).2.2.2
      have hl : ws.length = (MAP adjust_var ns).length := by rw [List.length_map]; exact len.trans hlen
      refine doneSim ?_ rel ⟨hr'.trans hp.1,ho.trans (hp.2.trans (congrArg some hd.symm))⟩
      rw [ew,callRet,if_neg (by simp [hl]),he]
      simp only [if_pos domain]
      rw [wordSem.evaluate]

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem jumpSet (d : Nat) (w : word_loc A) (z : wordSem.state A C F) :
    wordSem.jump_exc (wordSem.set_var d w z) = wordSem.jump_exc z := by
  unfold wordSem.jump_exc wordSem.set_var
  dsimp only

theorem afterRaise {ns : List Nat} {h : Handler} {a : v} {w : word_loc A} {b d : Nat} {ll : Regs}
    {ys : List v} {ss : Option Nat} {env : spt v} {envs : Envs A} {args : List (word_loc A)}
    {prog : dataLang.prog} {wc : wordLang.prog} {s' : dataSem.state C F}
    (ih : Smaller c A s) (ht : t.termdep > 1) (hc : s.clock ≠ 0)
    (hl : s.stack.length = ls.length)
    (ed : dataSem.evaluate (prog,dc s ys ss env h) = (some (Rerr (Rraise a)),s'))
    (e : after ns h (some (Rerr (Rraise a)),s') = (r,u)) (ne : r ≠ err)
    (ez : wordSem.evaluate (wc,callSt args ss envs (wh c n l h) t) =
      (some (Exception (mk_loc (wordSem.jump_exc (callSt args ss envs (wh c n l h) t))) w),z))
    (ew : wordSem.evaluate (p,t) = callRet (MAP adjust_var ns) envs .Skip n l (wh c n l h)
      (some (Exception (mk_loc (wordSem.jump_exc (callSt args ss envs (wh c n l h) t))) w),z))
    (le : option_le z.stack_max s'.stack_max) (hf : z.ffi = s'.ffi) (hp : ptr_eq_link c s' z)
    (hv : wordSem.jump_exc (callSt args ss envs (wh c n l h) t) ≠ none →
      LASTN (LENGTH s'.stack + 1) ((i,j)::ls) = (b,d)::ll ∧
      ∀ m, state_rel c b d (dataSem.set_var m a s') (wordSem.set_var (adjust_var m) w z) none ll) :
    Sim c i j ls t p r u := by
  rcases h with _ | ⟨x,handler⟩
  · rw [after] at e
    cases e
    have hs := eval_exc_stack_shorter prog ys ss env s a u ed
    let y := wordSem.push_env envs none (wordSem.dec_clock t)
    have hj := jumpSame (z := callSt args ss envs none t) (t := y) rfl rfl
    have hm := (jump_exc_push_env_NONE (β := A) (δ := A) (ε := A) (wordSem.dec_clock t) envs none).2.1
    have he : (mk_loc (wordSem.jump_exc (callSt args ss envs (wh c n l none) t)) : word_loc A) =
        mk_loc (wordSem.jump_exc t) := hj.1.trans (hm.trans (jump_exc_dec_clock t))
    refine exactSim (q := some (Exception (mk_loc (wordSem.jump_exc t)) w)) ?_ le (by simp)
      ⟨hf,hp,w,b,d,ll,rfl,?_⟩
    · rw [ew,he]; rfl
    intro hn
    have hy : wordSem.jump_exc y ≠ none := fun e =>
      hn ((jump_exc_push_env_NONE_simp t envs none).1.mp
        ((jump_exc_push_env_NONE_simp (wordSem.dec_clock t) envs none).2.1.mp e))
    obtain ⟨el,hv'⟩ := hv (fun e => hy (hj.2.mp e))
    refine ⟨?_,hv'⟩
    rw [← el]
    simp only [LASTN,List.reverse_cons]
    rw [List.take_append_of_le_length (by simp [LENGTH] at hs ⊢; omega)]
  · let ph := (comp c n (l+2) handler).1
    have hm := mk_loc_jump_exc (α := A) args ss envs x ph n (l+1) t
    have hj := jumpSame (z := callSt args ss envs (wh c n l (some (x,handler))) t)
      (t := wordSem.push_env envs (some (adjust_var x,ph,n,l+1)) (wordSem.dec_clock t)) rfl rfl
    obtain ⟨el,rel⟩ := hv (fun e => jump_exc_push_env_SOME _ _ _ _ _ _ (hj.2.mp e))
    have len := eval_push_env_T_Raise_IMP_stack_length prog ys ss env s a s' ed
    rw [len,show LENGTH s.stack = LENGTH ls from hl,LASTN_ADD1] at el
    cases el
    have dom := evaluate_IMP_domain_EQ_Exc wc args ss envs (adjust_var x) ph n (l+1) t _ w z ez
    have mk := mk_loc_eq_push_env_exc_Exception wc args ss envs (adjust_var x) ph n (l+1) t _ w z ez
    obtain ⟨keys,hand⟩ := eval_push_env_SOME_exc_IMP_s_key_eq wc args ss envs (adjust_var x) ph n (l+1) t _ w z ez
    have jn := s_key_eq_handler_eq_IMP z t ⟨keys,hand.symm⟩
    have ck := dataSem.evaluateAux_clock prog (dc s ys ss env (some (x,handler)))
    rw [ed] at ck
    simp only [dc,dataSem.call_env,dataSem.push_env,IS_SOME,if_true,dataSem.dec_clock] at ck
    have dep : z.termdep = t.termdep := depth (t := callSt args ss envs _ t) ez
    have hh := ih handler (dataSem.set_var x a s') (show s'.clock < s.clock by omega)
      n (l+2) i j r u (wordSem.set_var (adjust_var x) w z) ls e ne (rel x) hp (dep.symm ▸ ht)
    apply rebase _ _ _ hh
    · rw [ew]
      simp only [wh,Option.map,callRet,callSt]
      change (if (mk_loc _ : word_loc A) ≠ Loc n (l+1) then _ else _) = _
      rw [hm,if_neg (by simp),if_pos dom]
    · rw [jumpSet]; exact mk
    · rw [jumpSet]; exact jn.mp

end Aux.M19PartN
