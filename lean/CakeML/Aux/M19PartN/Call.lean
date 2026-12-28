import CakeML.Aux.M19PartN.Frame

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
abbrev retProg (c : config) (n l : Nat) (ns : List Nat) (names : spt Unit)
    (dest : Option Nat) (regs : List Nat) (h : Handler) :=
  wordLang.Call (some (ns.map adjust_var,adjust_sets names,.Skip,n,l)) dest regs (wh c n l h)

theorem afterStep {ns : List Nat} {h : Handler} {ys : List v} {ss : Option Nat} {env : spt v}
    {envs : Envs A} {args : List (word_loc A)} {prog : dataLang.prog} {a b : Nat}
    (ih : Smaller c A s) (ht : t.termdep > 1) (hc : s.clock ≠ 0)
    (hl : s.stack.length = ls.length)
    (hr : state_rel c n l (dc s ys ss env h) (callSt args ss envs (wh c n l h) t) none ((i,j)::ls))
    (hp : ptr_eq_link c s t)
    (he : after ns h (dataSem.evaluate (prog,dc s ys ss env h)) = (r,u)) (hn : r ≠ err)
    (ew : wordSem.evaluate (p,t) = callRet (MAP adjust_var ns) envs .Skip n l (wh c n l h)
      (wordSem.evaluate ((comp c a b prog).1,callSt args ss envs (wh c n l h) t))) :
    Sim c i j ls t p r u := by
  generalize ed : dataSem.evaluate (prog,dc s ys ss env h) = res at he
  obtain ⟨dr,v'⟩ := res
  have ne : dr ≠ err := by
    rintro rfl
    simp [after] at he
    exact hn he.1.symm
  have ck : (dc s ys ss env h).clock < s.clock := by
    simp only [dc,dataSem.call_env,dataSem.push_env,dataSem.dec_clock]
    split <;> dsimp <;> omega
  have ptr : ptr_eq_link c (dc s ys ss env h) (callSt args ss envs (wh c n l h) t) := by
    unfold dc dataSem.push_env
    split <;> exact hp
  obtain ⟨z,w,ez,le,sp,g⟩ := ih prog _ ck a b n l dr v' _ _ ed ne hr ptr ht
  rw [ez] at ew
  by_cases ex : w = some NotEnoughSpace
  · subst w
    exact afterExhaust he hn ew le (sp rfl)
  specialize g ex
  rcases dr with _ | (vs | (x | ab))
  · rw [after] at he; cases he; contradiction
  · obtain ⟨ws,len,rel,rfl,pr⟩ := g
    exact afterReturn he hn ez ew len rel pr
  · obtain ⟨hf,pr,y,b,d,ll,rfl,hv⟩ := g
    exact afterRaise ih ht hc hl ed he hn ez ew le hf pr hv
  · rw [after] at he
    cases he
    cases ab <;> obtain ⟨rfl,hf⟩ := g <;> exact exactSim ew le (by simp) ⟨rfl,hf⟩

theorem mapDistinct {ns : List Nat} (h : ALL_DISTINCT ns) : ALL_DISTINCT (ns.map adjust_var) := by
  rw [Aux.ALL_DISTINCT_iff] at h ⊢
  induction ns with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro e
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp e
    have : y = x := by unfold adjust_var at eq; omega
    exact h.1 (this ▸ hy)

theorem retStep {ns regs : List Nat} {h : Handler} {ys : List v} {ss : Option Nat} {env : spt v}
    {names : spt Unit} {dest : Option Nat} {ws : List (word_loc A)}
    {envs : Envs A} {args : List (word_loc A)} {prog : dataLang.prog} {a b : Nat}
    (ih : Smaller c A s) (ht : t.termdep > 1) (clock : t.clock = s.clock)
    (hl : s.stack.length = ls.length) (hp : ptr_eq_link c s t)
    (hr : state_rel c n l (dc s ys ss env h) (callSt args ss envs (wh c n l h) t) none ((i,j)::ls))
    (hw : wordSem.get_vars regs t = some ws) (bad : ¬wordSem.bad_dest_args dest regs)
    (hf : wordSem.find_code dest (Loc n l::ws) t.code t.stack_size = some (args,(comp c a b prog).1,ss))
    (hd : ALL_DISTINCT ns) (hy : wordSem.cut_envs (adjust_sets names) t.locals = some envs)
    (he : (if s.clock = 0 then
        (some (Rerr (Rabort Rtimeout_error)),{dc s ys ss env h with locals := LN, stack := []})
        else after ns h (dataSem.evaluate (prog,dc s ys ss env h))) = (r,u)) (hn : r ≠ err) :
    Sim c i j ls t (retProg c n l ns names dest regs h) r u := by
  have valid : ¬(sptree.domain (adjust_sets names).1 = EMPTY ∨ ¬ALL_DISTINCT (ns.map adjust_var)) := by
    rintro (e | e)
    · have a : (sptree.domain (adjust_sets names).1) 0 := Or.inl rfl
      rw [e] at a; exact a
    · exact e (mapDistinct hd)
  split at he
  · next hc =>
    cases he
    let z := wordSem.flush_state True {t with stack := [],stack_max :=
      (wordSem.call_env args ss (wordSem.push_env envs (wh c n l h) t)).stack_max}
    refine exactSim (q := some TimeOut) (z := z) ?_ ?_ (by simp) ⟨rfl,?_⟩
    · simp only [retProg,ev_Call_some,hw,if_neg bad,hf,if_neg valid,hy,if_pos (clock.trans hc)]
      rfl
    · have le := bound hr
      simpa only [z,wordSem.flush_state,if_true] using le
    · have f := hr.1
      simpa only [z,wordSem.flush_state,if_true] using f
  next hc =>
    apply afterStep ih ht hc hl hr hp he hn (a := a) (b := b)
    simp only [retProg,ev_Call_some,hw,if_neg bad,hf,if_neg valid,hy,if_neg (fun e => hc (clock.symm.trans e))]

theorem call (c : config) (s : dataSem.state C F) (ns : List Nat) (names : spt Unit)
    (dest : Option Nat) (args : List Nat) (h : Handler) (ih : Smaller c A s) :
    Correct c A (.Call (some (ns,names)) dest args h) s := by
  intro n l i j r u t ls he hn rel hp ht
  have cp : (comp c n l (.Call (some (ns,names)) dest args h)).1 =
      retProg c n l ns names dest (MAP adjust_var args) h := by
    rcases h with _ | ⟨x,p⟩ <;> simp [comp,retProg,wh,MAP]
  rw [cp]
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next xs hx =>
    split at he
    · cases he; exact (hn rfl).elim
    next ys prog ss hf =>
      dsimp only at he
      split at he
      · cases he; exact (hn rfl).elim
      next hd =>
        split at he
        · cases he; exact (hn rfl).elim
        next env ec =>
          obtain ⟨ws,hw,_⟩ := state_rel_get_vars_IMP _ _ _ _ _ _ _ _ rel hx
          obtain ⟨y,ey⟩ := cut_env_IMP_cut_env _ _ _ _ _ _ _ _ ⟨rel,ec⟩
          obtain ⟨y1,y2,hy,_⟩ := cut_env_IMP_cut_envs _ _ _ ey
          have bad : ¬wordSem.bad_dest_args dest (MAP adjust_var args) := by
            rintro ⟨rfl,ea⟩
            simp [MAP] at ea
            subst args
            rw [dataSem.get_vars] at hx; cases hx
            simp [dataSem.find_code] at hf
          have find : ∃ a b k,
              wordSem.find_code dest (Loc n l::ws) t.code t.stack_size = some (a,(comp c b k prog).1,ss) ∧
              state_rel c n l (dc s ys ss env h) (callSt a ss (y1,y2) (wh c n l h) t) none ((i,j)::ls) := by
            rw [frameSizes rel]
            rcases h with _ | ⟨x,d⟩
            · exact find_code_thm_ret c i j s t ls args xs ws dest _ ys prog ss names env _ n l
                ⟨rel,hx,hw,hf,ec,hy⟩
            · exact find_code_thm_handler c i j s t ls args xs ws dest _ ys prog ss names env _ n l
                x (comp c n (l+2) d).1 n ⟨rel,hx,hw,hf,ec,hy⟩
          obtain ⟨a,b,k,ew,hr⟩ := find
          apply retStep ih ht rel.2.1 (lengthLoc rel) hp hr hw bad ew (Classical.byContradiction hd) hy _ hn
          split at he
          · next hc => rw [if_pos hc]; exact he
          next hc =>
            rw [if_neg hc]
            rw [dataSem.evaluateAux_fix_clock] at he
            unfold dc
            generalize dataSem.evaluate (prog,_) = res at he ⊢
            rcases res with ⟨_ | (vs | (x | a')),v'⟩ <;> exact he

end Aux.M19PartN
