import CakeML.Aux.M19PartN.Simulation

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

open data_to_word_memoryProof (memory_rel memory_rel_rearrange)
abbrev Roots (c : config) (s : dataSem.state C F) (t : wordSem.state A C F) (xs : List (v × word_loc A)) :=
  memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
    (((xs ++ joined s.locals t.locals) ++ [(the_global s.global, FAPPLY t.store stackLang.Globals)]) ++
      flat s.stack t.stack)

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem roots {xs} (h : state_rel c i j s t xs ls) :
    Roots c s t (match xs with | none => [] | some vs => vs) :=
  by cases xs <;> exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem collect (h : state_rel c i j s t none ls)
    {ns xs ws} (hd : dataSem.get_vars ns s.locals = some xs)
    (hw : wordSem.get_vars (MAP adjust_var ns) t = some ws) : Roots c s t (ZIP (xs,ws)) := by
  have sub : ∀ a ∈ ZIP (xs,ws), a ∈ joined s.locals t.locals := by
    clear h
    induction ns generalizing xs ws with
    | nil => simp [dataSem.get_vars] at hd; subst xs; simp [ZIP]
    | cons n ns ih =>
      rw [dataSem.get_vars] at hd
      simp only [MAP,List.map_cons,wordSem.get_vars] at hw
      split at hd <;> try contradiction
      split at hd <;> try contradiction
      split at hw <;> try contradiction
      cases hd; cases hw
      rename_i w ys ew ey
      intro a ha
      rw [ZIP] at ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (joined_iff _ _ _ _).mpr ⟨n,by assumption,ew⟩
      · exact ih (by assumption) ey a ha
  apply memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ (roots h)
  intro a ha
  simp only [MEM,List.mem_append,List.nil_append] at ha ⊢
  rcases ha with ((ha | ha) | ha) | ha
  · exact .inl (.inl (sub _ ha))
  · exact .inl (.inl ha)
  · exact .inl (.inr ha)
  · exact .inr ha

omit [Nonempty C] [Nonempty F] in
theorem storeOne (h : state_rel c i j s t none ls) {x w} (m : Roots c s t [(x,w)]) (d : Nat) :
    state_rel c i j (dataSem.set_var d x s) (wordSem.set_var (adjust_var d) w t) none ls := by
  obtain ⟨a,b,g,e,f,k,y,l',o,p1,p2,hz,hv,h1,h2,h3,h4,h5,h6,h7,_⟩ := h
  refine ⟨a,b,g,e,f,k,y,l',o,p1,p2,?_,?_,h1,h2,h3,h4,h5,h6,h7,?_⟩
  · intro _
    rw [wordSem.set_var]
    simp only [Aux.lookup_insert,if_neg (Ne.symm (adjust_var_NOT_0 d))]
    exact hz rfl
  · intro n
    simp only [dataSem.set_var,wordSem.set_var,Aux.lookup_insert]
    by_cases en : n = d
    · simp [en,IS_SOME]
    · have hne : adjust_var n ≠ adjust_var d := by unfold adjust_var; omega
      simp only [if_neg en,if_neg hne]
      exact hv n
  · apply memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ m
    rintro ⟨v',w'⟩ hm
    simp only [APPEND,MEM,List.nil_append,List.mem_append] at hm ⊢
    rcases hm with (hm | hm) | hm
    · left; left
      obtain ⟨n,hn,hw⟩ := (joined_iff _ _ _ _).mp hm
      simp only [dataSem.set_var,wordSem.set_var,Aux.lookup_insert] at hn hw
      by_cases en : n = d
      · simp [en] at hn hw
        exact .inl (by simp [hn,hw])
      · have hne : adjust_var n ≠ adjust_var d := by unfold adjust_var; omega
        rw [if_neg en] at hn
        rw [if_neg hne] at hw
        exact .inr ((joined_iff _ _ _ _).mpr ⟨n,hn,hw⟩)
    · exact .inl (.inr hm)
    · exact .inr hm

omit [Nonempty C] [Nonempty F] in
theorem flushRel (h : state_rel c i j s t none ls) {xs} (m : Roots c s t xs) :
    state_rel c i j (dataSem.flush_state False s) (wordSem.flush_state False t) (some xs) ls := by
  obtain ⟨a,b,g,e,f,k,y,l',o,p1,p2,_,_,h1,h2,h3,h4,h5,_,h7,_⟩ := h
  simp only [dataSem.flush_state,wordSem.flush_state,if_false]
  refine ⟨a,b,g,e,f,k,y,l',o,p1,p2,by simp,by simp [Aux.lookup_LN,IS_SOME],
    h1,h2,?_,h4,h5,rfl,h7,?_⟩
  · change option_le (OPTION_MAP2 HAdd.hAdd (wordSem.stack_size t.stack) (some 0)) t.stack_max
    cases ha : wordSem.stack_size t.stack <;> cases hb : t.locals_size <;>
      cases hc : t.stack_max <;> simp [ha,hb,hc,OPTION_MAP2,option_le] at h3 ⊢ <;> omega
  · apply memory_rel_rearrange _ _ _ _ _ _ _ _ _ _ _ m
    intro x hx
    simp only [MEM,APPEND,List.mem_append] at hx ⊢
    rcases hx with ((h | h) | h) | h
    · exact .inl (.inl (.inl h))
    · rcases x with ⟨x,w⟩
      obtain ⟨n,hn,_⟩ := (joined_iff LN _ x w).mp h
      rw [Aux.lookup_LN] at hn; contradiction
    · exact .inl (.inr h)
    · exact .inr h

theorem skip (c : config) (s : dataSem.state C F) : Correct c A .Skip s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  cases he
  exact doneSim (by rw [comp]; exact wordSem.evaluate.eq_1 _) h hp

theorem tick (c : config) (s : dataSem.state C F) : Correct c A .Tick s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  have hc := h.2.1
  simp only [comp]
  split at he
  · next e =>
    cases he
    refine exactSim (z := wordSem.flush_state True t) (q := some TimeOut) ?_ ?_ (by simp) ⟨rfl,?_⟩
    · rw [wordSem.evaluate,hc,if_pos e]
    · simpa [wordSem.flush_state,dataSem.flush_state] using bound h
    · simpa [wordSem.flush_state,dataSem.flush_state] using h.1
  · next e =>
    cases he
    refine doneSim (z := wordSem.dec_clock t) ?_ ?_ hp
    · rw [wordSem.evaluate,hc,if_neg e]
    · exact ⟨h.1,congrArg (· - 1) hc,h.2.2⟩

theorem move (c : config) (s : dataSem.state C F) (d x : Nat) : Correct c A (.Move d x) s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next a ha =>
    cases he
    obtain ⟨w,hw⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h ha
    have m := collect (ns := [x]) (xs := [a]) (ws := [w]) h
      (by simp [dataSem.get_vars,ha]) (by simp [MAP,wordSem.get_vars,hw])
    simp only [ZIP] at m
    refine doneSim ?_ (storeOne h m d) hp
    simp only [comp]
    rw [wordSem.evaluate]
    simp [ALL_DISTINCT,wordSem.get_vars,hw,wordSem.set_vars,sptree.alist_insert,wordSem.set_var]

theorem ret (c : config) (s : dataSem.state C F) (ns : List Nat) : Correct c A (.Return ns) s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next xs hx =>
    cases he
    obtain ⟨ws,hw,len⟩ := state_rel_get_vars_IMP _ _ _ _ _ _ _ _ h hx
    have hf := flushRel h (collect h hx hw)
    refine exactSim (q := some (Result (Loc i j) ws)) ?_ (bound hf) (by simp) ⟨ws,len.symm,hf,rfl,?_⟩
    · simp only [comp]
      rw [wordSem.evaluate,show wordSem.get_var 0 t = _ from zero h,hw]
    · simpa [ptr_eq_link,dataSem.flush_state,wordSem.flush_state] using hp

theorem raise (c : config) (s : dataSem.state C F) (n' : Nat) : Correct c A (.Raise n') s := by
  intro n l i j r u t ls he hn h hp ht
  rw [dataSem.evaluate] at he
  split at he
  · cases he; exact (hn rfl).elim
  next x hx =>
    split at he
    · cases he; exact (hn rfl).elim
    next s' e =>
      cases he
      obtain ⟨w,hw⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h hx
      obtain ⟨z,a,b,g,k,ll,ez,el,hv⟩ := state_rel_jump_exc _ _ _ _ _ _ _ _ _ _ ⟨h,hx,hw,e⟩
      have hb := bound (hv 0)
      have hf := (hv 0).1
      refine exactSim (q := some (Exception (Loc a b) w)) (z := z) ?_ hb (by simp)
        ⟨hf,?_,w,g,k,ll,by rw [ez]; rfl,fun _ => ⟨el,hv⟩⟩
      · simp only [comp]
        rw [wordSem.evaluate,hw,ez]
      · obtain ⟨eo,er,_⟩ := wordProps.jump_exc_const _ _ _ ez
        have es : u.ptr_eq_oracle = s.ptr_eq_oracle := by
          unfold dataSem.jump_exc at e
          split at e <;> try contradiction
          split at e <;> try contradiction
          split at e <;> cases e; rfl
        exact ⟨er.trans hp.1,eo.trans (hp.2.trans (congrArg some es.symm))⟩

end Aux.M19PartN
