import CakeML.Aux.M19PartN.Thunk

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

open ast (NotEvaluated)
open Aux.M12PartC (callSt)

theorem thunkArgs {a x : v} {w y : word_loc A} (ss : Option Nat)
    (hr : state_rel c i j s t none ls) (m : Roots c s t [(a,w),(x,y)]) :
    state_rel c i j (dataSem.call_env [a,x] ss (dataSem.dec_clock s))
      (wordSem.call_env [Loc i j,w,y] ss (wordSem.dec_clock t)) none ls := by
  have hz : state_rel c i j s t (some (ZIP ([a,x],[w,y]))) ls := by
    simp only [ZIP]
    exact withRoots hr m
  have rel := setMany [0,1] [a,x] [w,y] rfl rfl (zero hr) hz
  let u := dataSem.set_vars [0,1] [a,x] s
  let z := wordSem.set_vars (MAP adjust_var [0,1]) [w,y] t
  have hd : dataSem.get_vars [0,1] u.locals = some [a,x] := by
    simp [u,dataSem.get_vars,dataSem.get_var,dataSem.set_vars,ZIP,Aux.lookup_union,sptree.fromAList,Aux.lookup_insert]
  have hw : wordSem.get_vars (MAP adjust_var [0,1]) z = some [w,y] := by
    simp [z,wordSem.get_vars,wordSem.get_var,wordSem.set_vars,MAP,adjust_var,sptree.alist_insert,Aux.lookup_insert]
  have result := state_rel_call_env [0,1] u [a,x] z [w,y] c i j ls i j ss ⟨hd,hw,rel⟩
  exact result

theorem afterOne (d : Nat) (res : DR × dataSem.state C F) :
    (match res with
    | (none,z) => (err,z)
    | (some (.Rval xs),z) =>
      if LENGTH xs = 1 then
        match dataSem.pop_env z with
        | none => (err,z)
        | some z' => (none,dataSem.set_var d (HD xs) z')
      else (err,z)
    | (some (.Rerr e),z) => (some (Rerr e),z)) =
    after [d] none res := by
  rcases res with ⟨_ | (xs | (a | ab)),z⟩ <;> try rfl
  rcases xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> simp [after,LENGTH,HD,singleSet]
  cases dataSem.pop_env z <;> rfl

theorem invokeSim {a x : v} {w y : word_loc A} {ret : Ret} {loc src : Nat}
    (ih : Smaller c A s) (ht : t.termdep > 1) (hr : state_rel c i j s t none ls) (hp : ptr_eq_link c s t)
    (m : Roots c s t [(a,w),(x,y)]) (hw : wordSem.get_var (adjust_var src) t = some w)
    (hy : wordSem.get_var 5 t = some y)
    (he : forced s ret loc a x NotEvaluated = (r,u)) (hn : r ≠ err) :
    Sim c i j ls t (invoke n l ret loc src) r u := by
  have hw' : wordSem.get_vars [adjust_var src,5] t = some [w,y] := by
    simp [wordSem.get_vars,hw,hy]
  rw [forced] at he
  cases hcode : lookup loc s.code with
  | none => simp [dataSem.find_code,hcode] at he; exact (hn he.1.symm).elim
  | some v' =>
    obtain ⟨arity,d,md⟩ := v'
    have tc := hr.2.2.2.2.2.1.2.2 loc arity d md hcode
    by_cases len : arity = 2
    case neg =>
      simp [dataSem.find_code,hcode,LENGTH,Ne.symm len] at he
      exact (hn he.1.symm).elim
    subst arity
    let ss := lookup loc s.stack_frame_sizes
    have find (a b : Nat) : wordSem.find_code (some loc) [Loc a b,w,y] t.code t.stack_size =
        some ([Loc a b,w,y],(comp c loc 2 d).1,ss) := by
      simp [wordSem.find_code,tc,frameSizes hr,ss]
    simp only [dataSem.find_code,hcode,LENGTH,List.length_cons,List.length_nil,if_true] at he
    rcases ret with _ | ⟨dest,names⟩
    · rw [invoke]
      have args : wordSem.get_vars [0,adjust_var src,5] t = some [Loc i j,w,y] := by
        rw [wordSem.get_vars,show wordSem.get_var 0 t = _ from zero hr,hw']
      have bad : ¬wordSem.bad_dest_args (some loc) [0,adjust_var src,5] := by simp [wordSem.bad_dest_args]
      dsimp only at he
      split at he
      · next hc =>
        cases he
        refine exactSim (q := some TimeOut) (z := wordSem.flush_state True t) ?_ ?_ (by simp) ⟨rfl,?_⟩
        · simp only [ev_Call_none,args,if_neg bad,find,if_true,if_pos (hr.2.1.trans hc)]
        · simpa [wordSem.flush_state] using bound hr
        · simpa [wordSem.flush_state] using hr.1
      next hc =>
        split at he
        · cases he; contradiction
        next r' u' ev =>
          cases he
          exact tailStep ih hp ht args bad (find i j) (thunkArgs ss hr m) hc
            (fun e => hc (hr.2.1.symm.trans e)) ev hn (by simp)
    · dsimp only at he
      split at he
      · cases he; contradiction
      next env ec =>
        obtain ⟨v',ev⟩ := cut_env_IMP_cut_env _ _ _ _ _ _ _ _ ⟨hr,ec⟩
        obtain ⟨y1,y2,ey,_⟩ := cut_env_IMP_cut_envs _ _ _ ev
        have hz : state_rel c i j s t (some (ZIP ([a,x],[w,y]))) ls := by
          simp only [ZIP]; exact withRoots hr m
        have rel := state_rel_call_env_push_opt c i j s t [a,x] [w,y] ls names env (y1,y2) n l ss none
          ⟨hz,zero hr,rfl,ec,ey⟩
        rw [invoke]
        apply retStep (ns := [dest]) (h := none) (ys := [a,x]) (env := env) ih ht hr.2.1
          (lengthLoc hr) hp rel hw' (by simp [wordSem.bad_dest_args]) (find n l)
          (by simp [ALL_DISTINCT]) ey _ hn
        split at he
        · next hc => rw [if_pos hc]; exact he
        next hc =>
          rw [if_neg hc]
          rw [dataSem.evaluateAux_fix_clock] at he
          rw [← afterOne]
          exact he

end Aux.M19PartN
