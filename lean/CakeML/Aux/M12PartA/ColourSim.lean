import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Aux.M12PartA.PassFuel

/-! Simulation relation for register colouring, stated over the translated definitions only:
the target state is the source state with other locals and another permutation oracle. -/

set_option pp.maxSteps 150
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc

/-- Locals related through the colouring `f` on the variables of `D`. -/
def Rel {α : Type} (f : Nat → Nat) (D : HOL.set Nat) (s t : HOL.num_map (word_loc α)) : Prop :=
  ∀ n v, D n → sptree.lookup n s = some v → sptree.lookup (f n) t = some v

abbrev All : HOL.set Nat := fun _ => True

theorem Rel.mono {α : Type} {f : Nat → Nat} {D E : HOL.set Nat} {s t : HOL.num_map (word_loc α)}
    (h : Rel f D s t) (hs : ∀ n, E n → D n) : Rel f E s t :=
  fun n v hn hv => h n v (hs n hn) hv

theorem Rel.to {α : Type} {f : Nat → Nat} {D : HOL.set Nat} {s t : HOL.num_map (word_loc α)}
    (h : Rel f All s t) : Rel f D s t := h.mono (fun _ _ => trivial)

/-- What holds of the final locals for each kind of result. -/
def Exit {α : Type} (f : Nat → Nat) (live : HOL.num_set) (lt : List (HOL.num_set × HOL.num_set))
    (res : Option (result α)) (s t : HOL.num_map (word_loc α)) : Prop :=
  match res with
  | none => Rel f (sptree.domain live) s t
  | some (.Break n) => match oEL n lt with
    | some (_, e) => Rel f (sptree.domain e) s t
    | none => True
  | some (.Continue n) => match oEL n lt with
    | some (e, _) => Rel f (sptree.domain e) s t
    | none => True
  | some _ => s = t

theorem Exit.refl {α : Type} {f : Nat → Nat} {live live' : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {res : Option (result α)}
    {s t : HOL.num_map (word_loc α)} (hr : res ≠ none) (h : Exit f live lt res s t) :
    Exit f live' lt res s t := by
  cases res with
  | none => exact (hr rfl).elim
  | some r => cases r <;> exact h

/-- Simulation for one source program from one source state. -/
def Sim {α C F : Type} (f : Nat → Nat) (live : HOL.num_set)
    (lt : List (HOL.num_set × HOL.num_set)) (p p' : wordLang.prog)
    (st : state α C F) (L : HOL.num_map (word_loc α)) (P : Nat → Nat → Nat) : Prop :=
  ∃ perm res rst, evaluate (p,{st with permute := perm}) = (res,rst) ∧
    (res = some .Error ∨ ∃ L' P',
      evaluate (p',{st with locals := L, permute := P}) = (res,{rst with locals := L', permute := P'}) ∧
      Exit f live lt res rst.locals L')

theorem eval_swap {α C F : Type} {p : wordLang.prog} {s t : state α C F}
    {res : Option (result α)} (h : evaluate (p,s) = (res,t)) (hr : res ≠ some .Error)
    (Q : Nat → Nat → Nat) :
    ∃ P, evaluate (p,{s with permute := P}) = (res,{t with permute := Q}) := by
  letI : Nonempty C := ⟨(s.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨s.ffi.ffi_state⟩
  have hs := wordProps.permute_swap_lemma p s Q
  rw [h] at hs
  exact hs hr

theorem error_left {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog}
    {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (perm : Nat → Nat → Nat)
    (h : (evaluate (p,{st with permute := perm})).1 = some .Error) : Sim f live lt p p' st L P :=
  ⟨perm,_,_,rfl,Or.inl h⟩

theorem sim_Seq {α C F : Type} {f : Nat → Nat} {live lq : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' q q' : wordLang.prog}
    {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (hp : Sim f lq lt p p' st L P)
    (hq : ∀ (st : state α C F) L P, Rel f (sptree.domain lq) st.locals L →
      Sim f live lt q q' st L P) :
    Sim f live lt (.Seq p q) (.Seq p' q') st L P := by
  obtain ⟨perm,res,rst,he,hx⟩ := hp
  rcases hx with hx | ⟨L',P',he',hx⟩
  · apply error_left perm
    rw [evaluate,he,hx]
    simp only [fix_clock,reduceCtorEq,if_false]
  · by_cases hr : res = none
    · subst hr
      obtain ⟨perm2,res2,rst2,he2,hx2⟩ := hq
        {rst with clock := min st.clock rst.clock, termdep := st.termdep} L' P' hx
      obtain ⟨perm3,he3⟩ := eval_swap he (by simp) perm2
      refine ⟨perm3,res2,rst2,?_,?_⟩
      · rw [evaluate,he3]
        simpa only [fix_clock,if_true] using he2
      · rcases hx2 with hx2 | ⟨L2,P2,he2',hx2⟩
        · exact Or.inl hx2
        · refine Or.inr ⟨L2,P2,?_,hx2⟩
          rw [evaluate,he']
          simpa only [fix_clock,if_true] using he2'
    · refine ⟨perm,res,_,by rw [evaluate,he]; simp only [fix_clock,hr,if_false]; rfl,
        Or.inr ⟨L',P',by rw [evaluate,he']; simp only [fix_clock,hr,if_false],?_⟩⟩
      exact Exit.refl hr hx

theorem sim_MustTerminate {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog}
    {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (hp : Sim f live lt p p'
      {st with clock := MustTerminate_limit α, termdep := st.termdep - 1} L P) :
    Sim f live lt (.MustTerminate p) (.MustTerminate p') st L P := by
  obtain ⟨perm,res,rst,he,hx⟩ := hp
  by_cases hz : st.termdep = 0
  · apply error_left perm
    rw [evaluate]
    simp only [hz,if_true]
  · by_cases ht : res = some .TimeOut
    · apply error_left perm
      rw [evaluate]
      simp only [hz,if_false,he,ht,if_true]
    · refine ⟨perm,res,{rst with clock := st.clock, termdep := st.termdep},?_,?_⟩
      · rw [evaluate]
        simp only [hz,if_false,he,ht]
      · rcases hx with hx | ⟨L',P',he',hx⟩
        · exact Or.inl hx
        · refine Or.inr ⟨L',P',?_,hx⟩
          rw [evaluate]
          simp only [hz,if_false,he',ht]

theorem sim_If {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' q q' : wordLang.prog}
    {c : asm.cmp} {r r' : Nat} {ri ri' : asm.reg_imm}
    {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (hr : ∀ v, get_var r st = some v → sptree.lookup r' L = some v)
    (hi : ∀ v, get_var_imm ri st = some v →
      get_var_imm ri' {st with locals := L, permute := P} = some v)
    (hp : Sim f live lt p p' st L P) (hq : Sim f live lt q q' st L P) :
    Sim f live lt (.If c r ri p q) (.If c r' ri' p' q') st L P := by
  have hgi : ∀ perm, get_var_imm ri {st with permute := perm} = get_var_imm ri st := by
    intro perm; cases ri <;> rfl
  cases h1 : get_var r st with
  | none =>
      apply error_left P
      have h1' : get_var r {st with permute := P} = none := h1
      rw [evaluate]
      simp only [h1']
  | some a =>
      have h1' : ∀ perm, get_var r {st with permute := perm} = some a := fun _ => h1
      have h1t : get_var r' {st with locals := L, permute := P} = some a := hr a h1
      cases h2 : get_var_imm ri st with
      | none =>
          apply error_left P
          rw [evaluate]
          simp only [h1',hgi,h2]
      | some b =>
          have h2t := hi b h2
          cases h3 : word_cmp c a b with
          | none =>
              apply error_left P
              rw [evaluate]
              simp only [h1',hgi,h2,h3]
          | some h =>
              by_cases hh : h
              · obtain ⟨perm,res,rst,he,hx⟩ := hp
                refine ⟨perm,res,rst,?_,?_⟩
                · rw [evaluate]
                  simp only [h1',hgi,h2,h3,hh,if_true,he]
                · rcases hx with hx | ⟨L',P',he',hx⟩
                  · exact Or.inl hx
                  · refine Or.inr ⟨L',P',?_,hx⟩
                    rw [evaluate]
                    simp only [h1t,h2t,h3,hh,if_true,he']
              · obtain ⟨perm,res,rst,he,hx⟩ := hq
                refine ⟨perm,res,rst,?_,?_⟩
                · rw [evaluate]
                  simp only [h1',hgi,h2,h3,hh,if_false,he]
                · rcases hx with hx | ⟨L',P',he',hx⟩
                  · exact Or.inl hx
                  · refine Or.inr ⟨L',P',?_,hx⟩
                    rw [evaluate]
                    simp only [h1t,h2t,h3,hh,if_false,he']

theorem exit_shift {α : Type} {f : Nat → Nat} {names exits live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {res : Option (result α)}
    {s t : HOL.num_map (word_loc α)} (hc : ¬ cont_loop res) (hb : res ≠ some (.Break 0))
    (h : Exit f names ((names,exits)::lt) res s t) : Exit f live lt (exit_loop res) s t := by
  cases res with
  | none => exact (hc trivial).elim
  | some r =>
      cases r with
      | Break n =>
          cases n with
          | zero => exact (hb rfl).elim
          | succ n => exact h
      | Continue n =>
          cases n with
          | zero => exact (hc rfl).elim
          | succ n => exact h
      | _ => exact h

theorem sim_Loop {α C F : Type} {f : Nat → Nat} {live names exits names' exits' : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {body body' : wordLang.prog}
    (hn : ∀ (s t x : HOL.num_map (word_loc α)), cut_env (names,HOL.LN) s = some x →
      Rel f (sptree.domain names) s t →
      ∃ y, cut_env (names',HOL.LN) t = some y ∧ Rel f All x y)
    (hx : ∀ (s t x : HOL.num_map (word_loc α)), cut_env (exits,HOL.LN) s = some x →
      Rel f (sptree.domain exits) s t →
      ∃ y, cut_env (exits',HOL.LN) t = some y ∧ Rel f All x y)
    (hb : ∀ (st : state α C F) L P, Rel f All st.locals L →
      Sim f names ((names,exits)::lt) body body' st L P)
    (st : state α C F) (L : HOL.num_map (word_loc α)) (P : Nat → Nat → Nat)
    (hr : Rel f (sptree.domain names) st.locals L) :
    Sim f live lt (.Loop names body exits) (.Loop names' body' exits') st L P := by
  obtain ⟨c,hc⟩ : ∃ c, st.clock = c := ⟨_,rfl⟩
  induction c using Nat.strongRecOn generalizing st L P with
  | ind c ih =>
    cases hcut : cut_env (names,HOL.LN) st.locals with
    | none =>
        apply error_left P
        rw [evaluate]
        simp only [hcut]
    | some env =>
        obtain ⟨env',hcut',hrel⟩ := hn _ _ _ hcut hr
        obtain ⟨perm,res,rst,he,hx'⟩ := hb {st with locals := env} env' P hrel
        rcases hx' with hx' | ⟨L1,P1,he',hx1⟩
        · subst hx'
          apply error_left perm
          rw [evaluate]
          simp only [hcut,he,fix_clock,cont_loop,exit_loop,if_false,reduceCtorEq,Option.some.injEq]
        have hcase : (cont_loop res ∧ Rel f (sptree.domain names) rst.locals L1 ∧
              res ≠ some .Error) ∨
            (¬ cont_loop res ∧ res ≠ some (.Break 0)) ∨ res = some (.Break 0) := by
          cases res with
          | none => exact Or.inl ⟨trivial,hx1,by simp⟩
          | some r =>
              cases r with
              | Continue n =>
                  cases n with
                  | zero => exact Or.inl ⟨rfl,hx1,by simp⟩
                  | succ n => exact Or.inr (Or.inl ⟨by simp [cont_loop],by simp⟩)
              | Break n =>
                  cases n with
                  | zero => exact Or.inr (Or.inr rfl)
                  | succ n => exact Or.inr (Or.inl ⟨by simp [cont_loop],by simp⟩)
              | _ => exact Or.inr (Or.inl ⟨by simp [cont_loop],by simp⟩)
        rcases hcase with ⟨hl,hrel1,hne⟩ | ⟨hl,hbk⟩ | hbk
        · by_cases hz : min st.clock rst.clock = 0
          · refine ⟨perm,some .TimeOut,
              flush_state True {rst with clock := 0, termdep := st.termdep},
              ?_,Or.inr ⟨HOL.LN,P1,?_,?_⟩⟩
            · rw [evaluate]
              simp only [hcut,he,fix_clock,hl,hz,if_true]
            · rw [evaluate]
              simp only [hcut',he',fix_clock,hl,hz,if_true,flush_state]
            · simp only [flush_state,if_true]
              rfl
          · obtain ⟨perm2,res2,rst2,he2,hx2⟩ := ih (min st.clock rst.clock - 1) (by omega)
              (dec_clock {rst with clock := min st.clock rst.clock, termdep := st.termdep})
              L1 P1 hrel1 rfl
            obtain ⟨perm3,he3⟩ := eval_swap he hne perm2
            refine ⟨perm3,res2,rst2,?_,?_⟩
            · rw [evaluate]
              simp only [hcut,he3,fix_clock,hl,hz,if_true,if_false]
              exact he2
            · rcases hx2 with hx2 | ⟨L2,P2,he2',hx2⟩
              · exact Or.inl hx2
              · refine Or.inr ⟨L2,P2,?_,hx2⟩
                rw [evaluate]
                simp only [hcut',he',fix_clock,hl,hz,if_true,if_false]
                exact he2'
        · refine ⟨perm,exit_loop res,
            {rst with clock := min st.clock rst.clock, termdep := st.termdep},
            ?_,Or.inr ⟨L1,P1,?_,exit_shift hl hbk hx1⟩⟩
          · rw [evaluate]
            simp only [hcut,he,fix_clock,hl,hbk,if_false]
          · rw [evaluate]
            simp only [hcut',he',fix_clock,hl,hbk,if_false]
        · subst hbk
          cases hcx : cut_env (exits,HOL.LN) rst.locals with
          | none =>
              apply error_left perm
              rw [evaluate]
              simp only [hcut,he,fix_clock,cont_loop,if_false,if_true,cut_state,hcx,Option.map_none]
          | some e2 =>
              obtain ⟨e2',hcx',hrel2⟩ := hx _ _ _ hcx hx1
              refine ⟨perm,none,
                {rst with clock := min st.clock rst.clock, termdep := st.termdep, locals := e2},
                ?_,Or.inr ⟨e2',P1,?_,hrel2.to⟩⟩
              · rw [evaluate]
                simp only [hcut,he,fix_clock,cont_loop,if_false,if_true,cut_state,hcx,Option.map_some]
              · rw [evaluate]
                simp only [hcut',he',fix_clock,cont_loop,if_false,if_true,cut_state,hcx',Option.map_some]

end Aux.M12PartA.ColourSim
