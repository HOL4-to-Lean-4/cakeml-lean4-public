import CakeML.Aux.M19PartN.Flow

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

def Smaller (c : config) (A : Type) [Nonempty A] (s : dataSem.state C F) :=
  ∀ d (u : dataSem.state C F), u.clock < s.clock → Correct c A d u

theorem jumpSame (hs : z.stack = t.stack) (hh : z.handler = t.handler) :
    (mk_loc (wordSem.jump_exc z) : word_loc A) = mk_loc (wordSem.jump_exc t) ∧
    (wordSem.jump_exc z = none) = (wordSem.jump_exc t = none) := by
  unfold wordSem.jump_exc
  rw [hs,hh]
  split
  · split <;> exact ⟨rfl,by simp⟩
  · exact ⟨rfl,rfl⟩

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem frameSizes (h : state_rel c i j s t none ls) : t.stack_size = s.stack_frame_sizes :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem lengthLoc (h : state_rel c i j s t none ls) : s.stack.length = ls.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hs,hl,_⟩ := h
  exact (Aux.LIST_REL_length _ _ _ hs).trans (Aux.LIST_REL_length _ _ _ hl)

theorem tailStep {d : dataLang.prog} {args : List v} {ws : List (word_loc A)} {ss : Option Nat}
    {dest : Option Nat} {regs : List Nat} {args' : List (word_loc A)}
    (ih : Smaller c A s) (hp : ptr_eq_link c s t) (ht : t.termdep > 1)
    (hw : wordSem.get_vars regs t = some ws)
    (hb : ¬wordSem.bad_dest_args dest regs)
    (hf : wordSem.find_code dest ws t.code t.stack_size = some (args',(comp c n l d).1,ss))
    (hr : state_rel c i j (dataSem.call_env args ss (dataSem.dec_clock s))
        (wordSem.call_env args' ss (wordSem.dec_clock t)) none ls)
    (hc : s.clock ≠ 0) (hc' : t.clock ≠ 0)
    (he : dataSem.evaluate (d,dataSem.call_env args ss (dataSem.dec_clock s)) = (r,u))
    (hn : r ≠ err) (hv : r ≠ none) :
    Sim c i j ls t (.Call none dest regs none) r u := by
  let a := wordSem.call_env args' ss (wordSem.dec_clock t)
  obtain ⟨z,q,ez,le,sp,g⟩ := ih d _ (show s.clock - 1 < s.clock by omega) n l i j r u a ls he hn hr hp ht
  have good : ¬wordSem.bad_fun_return q := by
    by_cases eq : q = some NotEnoughSpace
    · rw [eq]; exact id
    exact goodResult (g eq) hv
  refine ⟨z,q,?_,le,sp,?_⟩
  · unfold a at ez
    simp only [ev_Call_none,hw,if_neg hb,hf,if_true,if_neg hc',ez,if_neg good]
  · obtain ⟨hm,hn'⟩ := jumpSame (t := t) (z := a) rfl rfl
    exact fun ne => goodChange (g ne) hm (fun h e => h (hn'.mp e))

theorem tailCall (c : config) (s : dataSem.state C F)
    (dest : Option Nat) (args : List Nat) (hdlr : Option (Nat × dataLang.prog))
    (ih : Smaller c A s) : Correct c A (.Call none dest args hdlr) s := by
  intro n l i j r u t ls he hn h hp ht
  simp only [comp]
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next xs hx =>
    split at he
    · cases he; exact (hn rfl).elim
    next ys d ss hf =>
      dsimp only at he
      by_cases hdl : hdlr = none
      case neg => rw [if_neg hdl] at he; cases he; exact (hn rfl).elim
      rw [if_pos hdl] at he
      obtain ⟨ws,hw,_⟩ := state_rel_0_get_vars_IMP _ _ _ _ _ _ _ _ h hx
      obtain ⟨a,b,k,ha,rel⟩ := find_code_thm _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨h,hx,hw,hf⟩
      rw [← frameSizes h] at ha
      have bad : ¬wordSem.bad_dest_args dest (0 :: MAP adjust_var args) := by simp [wordSem.bad_dest_args]
      split at he
      · next hc =>
        cases he
        refine exactSim (q := some TimeOut) (z := wordSem.flush_state True t) ?_ ?_ (by simp) ⟨rfl,?_⟩
        · simp only [ev_Call_none,hw,if_neg bad,ha,if_true,if_pos (h.2.1.trans hc)]
        · simpa [dataSem.flush_state,wordSem.flush_state] using bound h
        · simpa [dataSem.flush_state,wordSem.flush_state] using h.1
      next hc =>
        split at he
        · cases he; exact (hn rfl).elim
        next a' u' he' =>
          cases he
          exact tailStep ih hp ht hw bad ha rel hc (fun e => hc (h.2.1.symm.trans e)) he' hn (by simp)

theorem singleUnion {B : Type} (n : Nat) (a : B) (d : spt B) :
    sptree.union (sptree.insert n a LN) d = sptree.insert n a d := by
  induction n using Nat.strongRecOn generalizing d with
  | _ n ih =>
    rcases Aux.key_cases n with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · cases d <;> simp [Aux.insert_zero,sptree.union]
    · have k := ih m (by omega)
      cases d <;> simp only [Aux.insert_odd,sptree.union,k]
    · have k := ih m (by omega)
      cases d <;> simp only [Aux.insert_even,sptree.union,k]

omit [Nonempty C] [Nonempty F] in
theorem singleSet (n : Nat) (x : v) (s : dataSem.state C F) :
    dataSem.set_vars [n] [x] s = dataSem.set_var n x s := by
  simp [dataSem.set_vars,dataSem.set_var,ZIP,sptree.fromAList,singleUnion]

end Aux.M19PartN
