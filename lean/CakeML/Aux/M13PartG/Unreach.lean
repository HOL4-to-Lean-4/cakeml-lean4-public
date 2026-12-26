import CakeML.Compiler.Backend.Semantics.WordSem

/-! Helper lemmas for WordUnreachProof: tree insertion and refinement of programs. -/

open Classical
noncomputable section
namespace Aux.M13PartG
open HOL wordLang wordSem

theorem insert_shadow {α : Type} (a b : α) (k : Nat) (t : spt α) :
    sptree.insert k a (sptree.insert k b t) = sptree.insert k a t := by
  rcases Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
  cases t <;>
  simp only [Aux.insert_zero, Aux.insert_odd, Aux.insert_even] <;>
  (congr 1; exact insert_shadow a b m _)
termination_by k
decreasing_by all_goals omega

/-- `q` behaves like `p` whenever `p` does not fail. -/
def Refines (α C F : Type) (p q : wordLang.prog) : Prop :=
  ∀ (s : state α C F) (res : Option (result α)) (s1 : state α C F),
    evaluate (p, s) = (res, s1) ∧ res ≠ some .Error → evaluate (q, s) = (res, s1)

theorem ev_seq {α C F : Type} (a b : wordLang.prog) (u : state α C F) :
    evaluate (.Seq a b,u) =
      if (evaluate (a,u)).1 = none then evaluate (b,(evaluate (a,u)).2) else evaluate (a,u) := by
  rw [evaluate, fix_clock_evaluate]

theorem ev_loop {α C F : Type} (names exits : HOL.num_set) (c : wordLang.prog) (s : state α C F) :
    evaluate (.Loop names c exits,s) =
        match cut_state (names,HOL.LN) s with
        | none => (some .Error,s)
        | some v =>
          if cont_loop (evaluate (c,v)).1 then
            if (evaluate (c,v)).2.clock = 0 then (some .TimeOut,flush_state True (evaluate (c,v)).2)
            else evaluate (.Loop names c exits,dec_clock (evaluate (c,v)).2)
          else if (evaluate (c,v)).1 = some (.Break 0 : result α) then
            match cut_state (exits,HOL.LN) (evaluate (c,v)).2 with
            | none => (some .Error,(evaluate (c,v)).2)
            | some s2 => (none,s2)
          else (exit_loop (evaluate (c,v)).1,(evaluate (c,v)).2) := by
  have h := (@evaluate_def α C F)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := h
  exact h s names exits c

theorem loop_refines {α C F : Type} {p1 p2 : wordLang.prog} (h : Refines α C F p1 p2)
    (names exits : HOL.num_set) :
    Refines α C F (.Loop names p1 exits) (.Loop names p2 exits) := by
  have key : ∀ (n : Nat) (s : state α C F), s.clock ≤ n → ∀ res s1,
      evaluate (.Loop names p1 exits, s) = (res, s1) ∧ res ≠ some .Error →
      evaluate (.Loop names p2 exits, s) = (res, s1) := by
    intro n
    induction n with
    | zero =>
      intro s hs res s1 ⟨he, hr⟩
      rw [ev_loop] at he ⊢
      cases hc : cut_state (names,HOL.LN) s with
      | none => rw [hc] at he; cases he; exact absurd rfl hr
      | some v =>
        rw [hc] at he
        dsimp only at he ⊢
        have hv : v.clock = s.clock := by
          unfold cut_state at hc
          obtain ⟨env,_,ht⟩ := Option.map_eq_some_iff.mp hc
          cases ht; rfl
        generalize hq : evaluate (p1,v) = q at he
        obtain ⟨r,t⟩ := q
        have hb := evaluate_clock p1 v r t hq
        have hrn : r ≠ some .Error := by
          rintro rfl
          simp [cont_loop, exit_loop] at he
          exact hr he.1.symm
        rw [h v r t ⟨hq, hrn⟩]
        have : t.clock = 0 := by omega
        simp only [this, ite_true] at he ⊢
        exact he
    | succ n ih =>
      intro s hs res s1 ⟨he, hr⟩
      rw [ev_loop] at he ⊢
      cases hc : cut_state (names,HOL.LN) s with
      | none => rw [hc] at he; cases he; exact absurd rfl hr
      | some v =>
        rw [hc] at he
        dsimp only at he ⊢
        have hv : v.clock = s.clock := by
          unfold cut_state at hc
          obtain ⟨env,_,ht⟩ := Option.map_eq_some_iff.mp hc
          cases ht; rfl
        generalize hq : evaluate (p1,v) = q at he
        obtain ⟨r,t⟩ := q
        have hb := evaluate_clock p1 v r t hq
        have hrn : r ≠ some .Error := by
          rintro rfl
          simp [cont_loop, exit_loop] at he
          exact hr he.1.symm
        rw [h v r t ⟨hq, hrn⟩]
        dsimp only at he ⊢
        by_cases h1 : cont_loop r
        · rw [if_pos h1] at he ⊢
          by_cases h2 : t.clock = 0
          · rw [if_pos h2] at he ⊢; exact he
          · rw [if_neg h2] at he ⊢
            refine ih _ ?_ _ _ ⟨he, hr⟩
            simp only [dec_clock]; omega
        · rw [if_neg h1] at he ⊢; exact he
  intro s res s1 hh
  exact key s.clock s (Nat.le_refl _) res s1 hh

theorem seq_refines {α C F : Type} {p1 p2 q1 q2 : wordLang.prog} (h : Refines α C F p1 p2)
    (h' : Refines α C F q1 q2) : Refines α C F (.Seq p1 q1) (.Seq p2 q2) := by
  intro s res s1 ⟨he, hr⟩
  rw [ev_seq] at he ⊢
  generalize hq : evaluate (p1,s) = q at he
  obtain ⟨r,t⟩ := q
  dsimp only at he
  by_cases hn : r = none
  · subst hn
    rw [h s none t ⟨hq, by simp⟩]
    rw [if_pos rfl] at he ⊢
    exact h' _ _ _ ⟨he, hr⟩
  · rw [if_neg hn] at he
    cases he
    rw [h s _ _ ⟨hq, hr⟩]
    rw [if_neg hn]

theorem refines_refl {α C F : Type} (p : wordLang.prog) : Refines α C F p p := fun _ _ _ h => h.1

theorem if_refines {α C F : Type} {p1 p2 q1 q2 : wordLang.prog} (h : Refines α C F p1 p2)
    (h' : Refines α C F q1 q2) (c : asm.cmp) (n : Nat) (r : asm.reg_imm) :
    Refines α C F (.If c n r p1 q1) (.If c n r p2 q2) := by
  intro s res s1 ⟨he, hr⟩
  rw [evaluate] at he ⊢
  repeat' split at he
  all_goals first
    | (cases he; exact absurd rfl hr)
    | skip
  all_goals simp_all only [if_true, if_false]
  · exact h _ _ _ ⟨he, hr⟩
  · exact h' _ _ _ ⟨he, hr⟩

theorem mt_refines {α C F : Type} {p1 p2 : wordLang.prog} (h : Refines α C F p1 p2) :
    Refines α C F (.MustTerminate p1) (.MustTerminate p2) := by
  intro s res s1 ⟨he, hr⟩
  rw [evaluate] at he ⊢
  by_cases h0 : s.termdep = 0
  · rw [if_pos h0] at he; cases he; exact absurd rfl hr
  · rw [if_neg h0] at he ⊢
    generalize hq : evaluate (p1,_) = q at he
    obtain ⟨r,t⟩ := q
    dsimp only at he
    by_cases h1 : r = some .TimeOut
    · rw [if_pos h1] at he; cases he; exact absurd rfl hr
    · rw [if_neg h1] at he
      cases he
      rw [h _ _ _ ⟨hq, hr⟩]
      dsimp only
      rw [if_neg h1]

theorem ev_call {α C F : Type} (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (dest : Option Nat) (args : List Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
      evaluate (.Call ret dest args handler,s) =
        match get_vars args s with
        | none => (some .Error,s)
        | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest (add_ret_loc ret xs) s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
            match ret with
            | none =>
              if handler = none then
                if s.clock = 0 then (some .TimeOut,flush_state True s) else
                let (res,s') := evaluate (callee,call_env args1 ss (dec_clock s))
                if bad_fun_return res then (some .Error,s') else (res,s')
              else (some .Error,s)
            | some (n,names,ret_handler,l1,l2) =>
              if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT n then (some .Error,s) else
              match cut_envs names s.locals with
              | none => (some .Error,s)
              | some envs =>
                if s.clock = 0 then
                  (some .TimeOut,flush_state True {s with stack := [], stack_max := (call_env args1 ss (push_env envs handler s)).stack_max})
                else
                  let (res,s2) := evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock s)))
                  match res with
                  | none => (some .Error,s2)
                  | some (.Result x ys) =>
                    if x ≠ (word_loc.Loc l1 l2 : word_loc α) ∨ ys.length ≠ n.length then (some .Error,s2) else
                    match pop_env s2 with
                    | none => (some .Error,s2)
                    | some s1 => if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then evaluate (ret_handler,set_vars n ys s1) else (some .Error,s1)
                  | some (.Exception x' y) =>
                    match handler with
                    | none => (some (.Exception x' y),s2)
                    | some (n',h,l1',l2') => if x' ≠ (word_loc.Loc l1' l2' : word_loc α) then (some .Error,s2) else if sptree.domain s2.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then evaluate (h,set_var n' y s2) else (some .Error,s2)
                  | some (.Break _) => (some .Error,s2)
                  | some (.Continue _) => (some .Error,s2)
                  | some .TimeOut => (some .TimeOut,s2)
                  | some .NotEnoughSpace => (some .NotEnoughSpace,s2)
                  | some (.FinalFFI e) => (some (.FinalFFI e),s2)
                  | some .Error => (some .Error,s2) := by
  have h := (@evaluate_def α C F)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := h
  exact h s ret handler dest args

theorem call_none_ne {α C F : Type} (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    (evaluate (.Call none dest args handler, s)).1 ≠ none := by
  rw [ev_call]
  repeat' split
  all_goals first
    | (intro h; cases h; done)
    | skip
  all_goals (try dsimp only); intro hh; simp_all [bad_fun_return]

/-- New bodies for the return point and the handler of a call. -/
theorem call_refines {α C F : Type} {q1 q1' : wordLang.prog} (h : Refines α C F q1 q1')
    (g : wordLang.prog → wordLang.prog)
    (x1 : List Nat) (x2 : wordLang.cutsets) (x3 x4 : Nat) (dest : Option Nat) (args : List Nat)
    (handler : Option (Nat × wordLang.prog × Nat × Nat))
    (hg : ∀ y1 q2 y2 y3, handler = some (y1,q2,y2,y3) → Refines α C F q2 (g q2)) :
    Refines α C F (.Call (some (x1,x2,q1,x3,x4)) dest args handler)
      (.Call (some (x1,x2,q1',x3,x4)) dest args
        (handler.map fun (y1,q2,y2,y3) => (y1,g q2,y2,y3))) := by
  intro s res s1 ⟨he, hr⟩
  have hp : ∀ (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (u : state α C F),
      push_env envs (handler.map fun (y1,q2,y2,y3) => (y1,g q2,y2,y3)) u = push_env envs handler u := by
    intro envs u
    cases handler <;> rfl
  rw [ev_call] at he ⊢
  have ha : ∀ xs : List (word_loc α), add_ret_loc (some (x1,x2,q1',x3,x4)) xs
      = add_ret_loc (some (x1,x2,q1,x3,x4)) xs := fun _ => rfl
  simp only [hp, ha]
  cases h1 : get_vars args s with
  | none => rw [h1] at he; exact he
  | some xs =>
    rw [h1] at he
    dsimp only at he ⊢
    by_cases h2 : bad_dest_args dest args
    · rw [if_pos h2] at he ⊢; exact he
    rw [if_neg h2] at he ⊢
    cases h3 : find_code dest (add_ret_loc (some (x1,x2,q1,x3,x4)) xs) s.code s.stack_size with
    | none => rw [h3] at he; exact he
    | some c =>
      obtain ⟨args1,callee,ss⟩ := c
      rw [h3] at he
      dsimp only at he ⊢
      by_cases h4 : sptree.domain x2.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT x1
      · rw [if_pos h4] at he ⊢; exact he
      rw [if_neg h4] at he ⊢
      cases h5 : cut_envs x2 s.locals with
      | none => rw [h5] at he; exact he
      | some envs =>
        rw [h5] at he
        dsimp only at he ⊢
        by_cases h6 : s.clock = 0
        · rw [if_pos h6] at he ⊢; exact he
        rw [if_neg h6] at he ⊢
        generalize evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock s))) = q at he ⊢
        obtain ⟨r,s2⟩ := q
        dsimp only at he ⊢
        cases r with
        | none => exact he
        | some r =>
          cases r with
          | Result x ys =>
            dsimp only at he ⊢
            by_cases h7 : x ≠ (word_loc.Loc x3 x4 : word_loc α) ∨ ys.length ≠ x1.length
            · rw [if_pos h7] at he ⊢; exact he
            rw [if_neg h7] at he ⊢
            cases h8 : pop_env s2 with
            | none => rw [h8] at he; exact he
            | some u =>
              rw [h8] at he
              dsimp only at he ⊢
              split at he
              · rename_i h9
                rw [if_pos h9]
                exact h _ _ _ ⟨he, hr⟩
              · rename_i h9
                rw [if_neg h9]
                exact he
          | Exception x y =>
            cases handler with
            | none => exact he
            | some hd =>
              obtain ⟨y1,q2,y2,y3⟩ := hd
              dsimp only [Option.map_some] at he ⊢
              split at he
              · rename_i h9
                rw [if_pos h9]; exact he
              · rename_i h9
                rw [if_neg h9]
                split at he
                · rename_i h10
                  rw [if_pos h10]
                  exact hg _ _ _ _ rfl _ _ _ ⟨he, hr⟩
                · rename_i h10
                  rw [if_neg h10]; exact he
          | _ => exact he

end Aux.M13PartG
