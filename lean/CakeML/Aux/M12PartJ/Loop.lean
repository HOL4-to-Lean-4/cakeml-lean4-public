import CakeML.Compiler.Backend.Semantics.WordProps

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordProps
set_option pp.structureInstances false

theorem cut_env_single {α : Type} (names : HOL.num_set) (locals : HOL.num_map α) :
    cut_env (names,HOL.LN) locals = cut_names names locals := by
  have hn : cut_names (HOL.LN : HOL.num_set) locals = some HOL.LN := by
    have hi : sptree.inter locals (HOL.LN : HOL.num_set) = HOL.LN := by cases locals <;> rfl
    simp [cut_names,sptree.domain,HOL.SUBSET,HOL.EMPTY,hi]
  simp only [cut_env,cut_envs,hn]
  cases cut_names names locals <;> rfl

theorem loop_simulation {α C F : Type} [Nonempty C] [Nonempty F]
    (names exits tnames texits : HOL.num_set) (body tbody : wordLang.prog)
    (I J : wordSem.state α C F → wordSem.state α C F → Prop)
    (R : Option (wordSem.result α) → wordSem.state α C F → wordSem.state α C F → Prop)
    (hdec : ∀ s t, I s t → I (dec_clock s) (dec_clock t))
    (hcut : ∀ s t sl, I s t → cut_env (names,HOL.LN) s.locals = some sl →
      ∃ tl, cut_env (tnames,HOL.LN) t.locals = some tl ∧
        J {s with locals := sl} {t with locals := tl})
    (hbody : ∀ s t, J s t → ∃ p,
      let q := evaluate (body,{s with permute := p})
      q.1 = some .Error ∨
      let z := evaluate (tbody,t)
      q.1 = z.1 ∧ q.2.clock = z.2.clock ∧
      (cont_loop q.1 → I q.2 z.2) ∧
      (q.1 = some (.Break 0) → ∀ sl,
        cut_env (exits,HOL.LN) q.2.locals = some sl →
        ∃ tl, cut_env (texits,HOL.LN) z.2.locals = some tl ∧
          R none {q.2 with locals := sl} {z.2 with locals := tl}) ∧
      (¬ cont_loop q.1 → q.1 ≠ some (.Break 0) → R (exit_loop q.1) q.2 z.2) ∧
      (cont_loop q.1 → q.2.clock = 0 →
        R (some .TimeOut) (flush_state True q.2) (flush_state True z.2)))
    (s t : wordSem.state α C F) (hi : I s t) :
    ∃ p,
      let q := evaluate (.Loop names body exits,{s with permute := p})
      let z := evaluate (.Loop tnames tbody texits,t)
      q.1 = some .Error ∨ q.1 = z.1 ∧ R q.1 q.2 z.2 := by
  have main : ∀ n (s t : wordSem.state α C F), s.clock = n → I s t →
      ∃ p,
        let q := evaluate (.Loop names body exits,{s with permute := p})
        let z := evaluate (.Loop tnames tbody texits,t)
        q.1 = some .Error ∨ q.1 = z.1 ∧ R q.1 q.2 z.2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s t hn hi
      cases hs : cut_env (names,HOL.LN) s.locals with
      | none =>
        exact ⟨s.permute,Or.inl (by rw [evaluate]; simp only [hs])⟩
      | some sl =>
        obtain ⟨tl,ht,hj⟩ := hcut s t sl hi hs
        obtain ⟨p,hp⟩ := hbody {s with locals := sl} {t with locals := tl} hj
        generalize he : evaluate (body,{{s with locals := sl} with permute := p}) = e at hp
        obtain ⟨r,u⟩ := e
        dsimp only at hp
        have hsrc : ∀ p', evaluate (body,{{s with locals := sl} with permute := p'}) =
            (r,u) →
            evaluate (.Loop names body exits,{s with permute := p'}) =
              (if cont_loop r then
                if u.clock = 0 then (some .TimeOut,flush_state True u)
                else evaluate (.Loop names body exits,dec_clock u)
              else if r = some (.Break 0) then
                match cut_state (exits,HOL.LN) u with
                | none => (some .Error,u)
                | some s2 => (none,s2)
              else (exit_loop r,u)) := by
          intro p' hh
          rw [evaluate]
          simp only [hs]
          rw [fix_clock_evaluate]
          change (let z := evaluate (body,{{s with locals := sl} with permute := p'}); _) = _
          rw [hh]
          rfl
        rcases hp with herr | ⟨hr,hclock,hcont,hbreak,hexit,htime⟩
        · subst r
          refine ⟨p,Or.inl ?_⟩
          rw [hsrc p he]
          simp [cont_loop,exit_loop]
        · generalize hz : evaluate (tbody,{t with locals := tl}) = z at hr hclock hcont hbreak hexit htime
          obtain ⟨tr,v⟩ := z
          dsimp only at hr hclock hcont hbreak hexit htime
          subst tr
          have htgt : evaluate (.Loop tnames tbody texits,t) =
              (if cont_loop r then
                if v.clock = 0 then (some .TimeOut,flush_state True v)
                else evaluate (.Loop tnames tbody texits,dec_clock v)
              else if r = some (.Break 0) then
                match cut_state (texits,HOL.LN) v with
                | none => (some .Error,v)
                | some t2 => (none,t2)
              else (exit_loop r,v)) := by
            rw [evaluate]
            simp only [ht]
            rw [fix_clock_evaluate,hz]
            rfl
          by_cases hc : cont_loop r
          · by_cases hzero : u.clock = 0
            · refine ⟨p,Or.inr ?_⟩
              rw [hsrc p he,htgt]
              simp only [if_pos hc,← hclock,if_pos hzero]
              exact ⟨True.intro,htime hc hzero⟩
            · have hb := evaluate_clock body {{s with locals := sl} with permute := p} r u he
              have hlt : (dec_clock u).clock < n := by
                have hb' : u.clock ≤ s.clock := hb.1
                change u.clock - 1 < n
                omega
              obtain ⟨pnext,hnext⟩ := ih _ hlt (dec_clock u) (dec_clock v) rfl (hdec _ _ (hcont hc))
              have herr : r ≠ some .Error := by intro hh; subst r; cases hc
              obtain ⟨pstart,hstart⟩ := permute_swap_lemma body
                {{s with locals := sl} with permute := p} pnext (by simpa only [he] using herr)
              simp only [he] at hstart
              refine ⟨pstart,?_⟩
              rw [evaluate]
              simp only [hs]
              rw [fix_clock_evaluate]
              change (let q := evaluate (body,{{s with locals := sl} with permute := pstart}); _) = _ ∨ _
              rw [hstart]
              simp only [if_pos hc,
                show {u with permute := pnext}.clock ≠ 0 from hzero,if_false]
              rw [htgt]
              simpa only [if_pos hc,← hclock,if_neg hzero,dec_clock] using hnext
          · by_cases hbr : r = some (.Break 0)
            · cases hsl : cut_env (exits,HOL.LN) u.locals with
              | none =>
                refine ⟨p,Or.inl ?_⟩
                rw [hsrc p he]
                simp only [if_neg hc,if_pos hbr,cut_state,hsl,Option.map_none]
              | some ul =>
                obtain ⟨vl,hvl,hrel⟩ := hbreak hbr ul hsl
                refine ⟨p,Or.inr ?_⟩
                rw [hsrc p he,htgt]
                simp only [if_neg hc,if_pos hbr,cut_state,hsl,hvl,Option.map_some]
                exact ⟨True.intro,hrel⟩
            · refine ⟨p,Or.inr ?_⟩
              rw [hsrc p he,htgt]
              simp only [if_neg hc,if_neg hbr]
              exact ⟨True.intro,hexit hc hbr⟩
  exact main s.clock s t rfl hi

end Aux.M12PartJ
