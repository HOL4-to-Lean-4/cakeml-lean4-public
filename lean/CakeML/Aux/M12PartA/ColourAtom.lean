import CakeML.Aux.M12PartA.ColourInst
import CakeML.Aux.M12PartA.Permutation

/-! Colouring of the program constructors without subprograms. -/

set_option pp.maxSteps 40
set_option linter.unusedSimpArgs false
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc

/-- One step where source and target start with the same permutation. -/
def Step {α C F : Type} (f : Nat → Nat) (live : HOL.num_set)
    (lt : List (HOL.num_set × HOL.num_set)) (p p' : wordLang.prog)
    (s : state α C F) (L : HOL.num_map (word_loc α)) : Prop :=
  ∃ res rst, evaluate (p,s) = (res,rst) ∧
    (res = some .Error ∨ ∃ L', evaluate (p',{s with locals := L}) = (res,{rst with locals := L'}) ∧
      Exit f live lt res rst.locals L')

theorem Step.sim {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog}
    {st : state α C F} {L : HOL.num_map (word_loc α)} {P : Nat → Nat → Nat}
    (h : Step f live lt p p' {st with permute := P} L) : Sim f live lt p p' st L P := by
  obtain ⟨res,rst,he,hx⟩ := h
  refine ⟨P,res,rst,he,?_⟩
  rcases hx with hx | ⟨L',he',hx⟩
  · exact Or.inl hx
  · exact Or.inr ⟨L',rst.permute,he',hx⟩

theorem Step.err {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog}
    {s : state α C F} {L : HOL.num_map (word_loc α)}
    (h : (evaluate (p,s)).1 = some .Error) : Step f live lt p p' s L :=
  ⟨_,_,rfl,Or.inl h⟩

theorem Step.ok {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {p p' : wordLang.prog}
    {s : state α C F} {L : HOL.num_map (word_loc α)}
    (res : Option (result α)) (rst : state α C F) (L' : HOL.num_map (word_loc α))
    (h : evaluate (p,s) = (res,rst))
    (h' : evaluate (p',{s with locals := L}) = (res,{rst with locals := L'}))
    (hx : Exit f live lt res rst.locals L') : Step f live lt p p' s L :=
  ⟨res,rst,h,Or.inr ⟨L',h',hx⟩⟩

theorem exit_same {α : Type} {f : Nat → Nat} {live : HOL.num_set}
    {lt : List (HOL.num_set × HOL.num_set)} {res : Option (result α)}
    {s : HOL.num_map (word_loc α)} (h : ¬ bad_fun_return res) : Exit f live lt res s s := by
  cases res with
  | none => exact (h trivial).elim
  | some r => cases r <;> first | exact (h trivial).elim | exact rfl

theorem colour_unfold (f : Nat → Nat) (p : wordLang.prog) :
    apply_colour f p = apply_colour_fuel (sizeOf p + 1) f p :=
  (apply_colour_fuel_eq f (sizeOf p + 1) p (Nat.le_succ _)).symm

section Multi
variable {α C F : Type}

theorem get_vars_len {ns : List Nat} {s : state α C F} {xs : List (word_loc α)}
    (h : get_vars ns s = some xs) : ns.length = xs.length := by
  induction ns generalizing xs with
  | nil => simp only [get_vars] at h; cases h; rfl
  | cons a ns ih =>
      cases ha : get_var a s <;> cases ht : get_vars ns s <;> simp [get_vars,ha,ht] at h
      subst xs
      simp [ih ht]

theorem rel_sets {f : Nat → Nat} {I : HOL.set Nat} (hi : Inj f I)
    {ns : List Nat} {xs : List (word_loc α)} (hl : ns.length = xs.length)
    {D : HOL.set Nat} (hD : ∀ k, D k → I k) (hn : ∀ n ∈ ns, I n)
    {s t : HOL.num_map (word_loc α)} (h : Rel f (fun k => D k ∧ k ∉ ns) s t) :
    Rel f D (sptree.alist_insert ns xs s) (sptree.alist_insert (ns.map f) xs t) := by
  induction ns generalizing xs D with
  | nil => exact h.mono (fun k hk => ⟨hk,by simp⟩)
  | cons a ns ih =>
      cases xs with
      | nil => simp at hl
      | cons x xs =>
          simp only [List.map_cons,sptree.alist_insert]
          refine rel_set hi hD (hn a (by simp)) x ?_
          refine ih (by simpa using hl) (fun k hk => hD k hk.1) (fun n hm => hn n (by simp [hm])) ?_
          exact h.mono (fun k hk => ⟨hk.1.1,by
            simp only [List.mem_cons,not_or]; exact ⟨hk.1.2,hk.2⟩⟩)

theorem domDel (ns : List Nat) (t : HOL.num_set) (n : Nat) :
    sptree.domain (FOLDR (fun n acc => sptree.delete n acc) t ns) n ↔
      sptree.domain t n ∧ n ∉ ns := by
  induction ns with
  | nil => simp [FOLDR]
  | cons a ns ih =>
      simp only [FOLDR,List.foldr_cons,domD] at ih ⊢
      rw [ih]
      simp only [List.mem_cons,not_or]
      grind

theorem inj_of {f : Nat → Nat} {D : HOL.set Nat} (h : HOL.INJ f D HOL.UNIV) : Inj f D := h.2

end Multi

section Atoms
variable {α C F : Type} {f : Nat → Nat} {live : HOL.num_set}
  {lt : List (HOL.num_set × HOL.num_set)} {bits : Nat}
  {s : state α C F} {L : HOL.num_map (word_loc α)}

/-- The hypotheses a colouring gives for a constructor without subprograms. -/
structure Hyp (bits : Nat) (f : Nat → Nat) (p : wordLang.prog) (live : HOL.num_set)
    (lt : List (HOL.num_set × HOL.num_set)) (s : state α C F) (L : HOL.num_map (word_loc α)) :
    Prop where
  hl : Inj f (sptree.domain (get_live bits p live lt))
  hi : Inj f (sptree.domain (sptree.union (get_writes bits p) live))
  hr : Rel f (sptree.domain (get_live bits p live lt)) s.locals L

theorem Hyp.sub {p : wordLang.prog} (_h : Hyp bits f p live lt s L) :
    ∀ k, sptree.domain live k → sptree.domain (sptree.union (get_writes bits p) live) k :=
  fun _ hk => (domU _ _ _).mpr (Or.inr hk)

theorem at_Skip (h : Hyp bits f .Skip live lt s L) :
    Step f live lt .Skip (apply_colour f .Skip) s L := by
  rw [colour_unfold]
  exact Step.ok none s L (by rw [evaluate]) (by simp only [apply_colour_fuel]; rw [evaluate]) h.hr

theorem at_Move {pri : Nat} {ls : List (Nat × Nat)} (h : Hyp bits f (.Move pri ls) live lt s L) :
    Step f live lt (.Move pri ls) (apply_colour f (.Move pri ls)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  by_cases hd : HOL.ALL_DISTINCT (ls.map Prod.fst)
  · cases hv : get_vars (ls.map Prod.snd) s with
    | none => exact Step.err (by rw [evaluate]; simp only [hd,if_true,hv])
    | some xs =>
        have hw : ∀ n ∈ ls.map Prod.fst,
            sptree.domain (sptree.union (get_writes bits (.Move pri ls)) live) n := by
          intro n hn
          simp only [get_writes,domU,domNL]
          exact Or.inl (Or.inl hn)
        have hv' := gvs h.hr (by
          intro n hn
          simp only [get_live,domNL]
          exact Or.inl hn) hv
        have hd' : HOL.ALL_DISTINCT ((ls.map Prod.fst).map f) := by
          rw [Aux.ALL_DISTINCT_iff] at hd ⊢
          exact nodup_map_on f _ hd (fun a ha b hb => h.hi a b (hw a ha) (hw b hb))
        have e1 : (ls.map fun p => (f p.1,f p.2)).map Prod.fst = (ls.map Prod.fst).map f := by
          simp [List.map_map,Function.comp_def]
        have e2 : (ls.map fun p => (f p.1,f p.2)).map Prod.snd = (ls.map Prod.snd).map f := by
          simp [List.map_map,Function.comp_def]
        refine Step.ok none (set_vars (ls.map Prod.fst) xs s)
          (sptree.alist_insert ((ls.map Prod.fst).map f) xs L)
          (by rw [evaluate]; simp only [hd,if_true,hv])
          (by rw [evaluate]; simp only [e1,e2,hd',if_true,hv',set_vars]) ?_
        refine rel_sets h.hi (by simpa using get_vars_len hv) h.sub hw (h.hr.mono ?_)
        intro k hk
        simp only [get_live,domNL,domDel]
        exact Or.inr hk
  · exact Step.err (by rw [evaluate]; simp only [hd,if_false])

theorem at_Inst (H : ExpLemma α C F) (hb : bits = HOL.dimindex α) {i : asm.inst}
    (h : Hyp bits f (.Inst i) live lt s L) :
    Step f live lt (.Inst i) (apply_colour f (.Inst i)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : inst i s with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some s1 =>
      obtain ⟨L',hv',hr⟩ := inst_all H hb h.hi h.hr s1 hv
      exact Step.ok none s1 L' (by rw [evaluate]; simp only [hv])
        (by rw [evaluate]; simp only [hv']) hr

theorem at_Assign (H : ExpLemma α C F) {n : Nat} {e : wordLang.exp}
    (h : Hyp bits f (.Assign n e) live lt s L) :
    Step f live lt (.Assign n e) (apply_colour f (.Assign n e)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : word_exp s e with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some w =>
      have hv' := we H h.hr (fun n hn => by simp only [get_live,domU]; exact Or.inl hn) hv
      refine Step.ok none (set_var n w s) (sptree.insert (f n) w L)
        (by rw [evaluate]; simp only [hv]) (by rw [evaluate]; simp only [hv',set_var]) ?_
      refine rel_set h.hi h.sub (by simp only [get_writes,domU,domI]; simp) _ (h.hr.mono ?_)
      intro k hk; simp only [get_live,domU,domD]; exact Or.inr hk

theorem at_Get {n : Nat} {x : stackLang.store_name}
    (h : Hyp bits f (.Get n x) live lt s L) :
    Step f live lt (.Get n x) (apply_colour f (.Get n x)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : get_store x s with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some w =>
      have hv' : get_store x {s with locals := L} = some w := hv
      refine Step.ok none (set_var n w s) (sptree.insert (f n) w L)
        (by rw [evaluate]; simp only [hv]) (by rw [evaluate]; simp only [hv',set_var]) ?_
      refine rel_set h.hi h.sub (by simp only [get_writes,domU,domI]; simp) _ (h.hr.mono ?_)
      intro k hk; simp only [get_live,domD]; exact hk

theorem at_LocValue {n l : Nat}
    (h : Hyp bits f (.LocValue n l) live lt s L) :
    Step f live lt (.LocValue n l) (apply_colour f (.LocValue n l)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  by_cases hv : sptree.domain s.code l
  · refine Step.ok none (set_var n (.Loc l 0) s) (sptree.insert (f n) (.Loc l 0) L)
      (by rw [evaluate]; simp only [hv,if_true]) (by rw [evaluate]; simp only [hv,if_true,set_var]) ?_
    refine rel_set h.hi h.sub (by simp only [get_writes,domU,domI]; simp) _ (h.hr.mono ?_)
    intro k hk; simp only [get_live,domD]; exact hk
  · exact Step.err (by rw [evaluate]; simp only [hv,if_false])

theorem at_Set (H : ExpLemma α C F) {x : stackLang.store_name} {e : wordLang.exp}
    (h : Hyp bits f (.Set x e) live lt s L) :
    Step f live lt (.Set x e) (apply_colour f (.Set x e)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  by_cases hx : x = stackLang.store_name.Handler ∨ x = stackLang.store_name.BitmapBase
  · exact Step.err (by rw [evaluate]; simp only [hx,if_true])
  · cases hv : word_exp s e with
    | none => exact Step.err (by rw [evaluate]; simp only [hx,if_false,hv])
    | some w =>
        have hv' := we H h.hr (fun n hn => by simp only [get_live,domU]; exact Or.inl hn) hv
        refine Step.ok none (set_store x w s) L
          (by rw [evaluate]; simp only [hx,if_false,hv])
          (by rw [evaluate]; simp only [hx,if_false,hv',set_store]) (h.hr.mono ?_)
        intro k hk; simp only [get_live,domU]; exact Or.inr hk

theorem at_Store (H : ExpLemma α C F) {n : Nat} {e : wordLang.exp}
    (h : Hyp bits f (.Store e n) live lt s L) :
    Step f live lt (.Store e n) (apply_colour f (.Store e n)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : word_exp s e with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some a =>
      have hv' := we H h.hr (fun n hn => by
        simp only [get_live,domU,domI]; exact Or.inr (Or.inl hn)) hv
      cases a with
      | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [hv])
      | Word a =>
          cases hw : get_var n s with
          | none => exact Step.err (by rw [evaluate]; simp only [hv,hw])
          | some w =>
              have hw' := gv h.hr (by simp only [get_live,domI]; simp) hw
              by_cases hm : s.mdomain a
              · refine Step.ok none {s with memory := HOL.UPDATE a w s.memory} L
                  (by rw [evaluate]; simp only [hv,hw,mem_store,hm,if_true])
                  (by rw [evaluate]; simp only [hv',hw',mem_store,hm,if_true]) (h.hr.mono ?_)
                intro k hk; simp only [get_live,domI,domU]; exact Or.inr (Or.inr hk)
              · exact Step.err (by rw [evaluate]; simp only [hv,hw,mem_store,hm,if_false])

theorem at_OpCurrHeap (H : ExpLemma α C F) {b : asm.binop} {n m : Nat}
    (h : Hyp bits f (.OpCurrHeap b n m) live lt s L) :
    Step f live lt (.OpCurrHeap b n m) (apply_colour f (.OpCurrHeap b n m)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : word_exp s (.Op b [.Var m,.Lookup .CurrHeap]) with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some w =>
      have hv' := we H h.hr (fun k hk => by
        simp only [get_live_exp,big_union,List.map,FOLDR,List.foldr,domU,domI,domLN] at hk
        simp only [get_live,domI]; grind) hv
      simp only [apply_colour_exp,List.map] at hv'
      refine Step.ok none (set_var n w s) (sptree.insert (f n) w L)
        (by rw [evaluate]; simp only [hv]) (by rw [evaluate]; simp only [hv',set_var]) ?_
      refine rel_set h.hi h.sub (by simp only [get_writes,domU,domI]; simp) _ (h.hr.mono ?_)
      intro k hk; simp only [get_live,domI,domD]; exact Or.inr hk

theorem at_Tick (h : Hyp bits f .Tick live lt s L) :
    Step f live lt .Tick (apply_colour f .Tick) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  by_cases hc : s.clock = 0
  · exact Step.ok (some .TimeOut) (flush_state True s) HOL.LN
      (by rw [evaluate]; rw [if_pos hc])
      (by rw [evaluate]; rw [if_pos hc]; simp only [flush_state,if_true])
      (by simp only [flush_state,if_true]; exact rfl)
  · exact Step.ok none (dec_clock s) L (by rw [evaluate]; simp only [hc,if_false])
      (by rw [evaluate]; simp only [hc,if_false,dec_clock]) h.hr

theorem at_Break {n : Nat} (h : Hyp bits f (.Break n) live lt s L) :
    Step f live lt (.Break n) (apply_colour f (.Break n)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  refine Step.ok (some (.Break n)) s L (by rw [evaluate]) (by rw [evaluate]) ?_
  have hr := h.hr
  simp only [get_live] at hr
  simp only [Exit]
  split
  next he => simp only [he] at hr; exact hr
  · trivial

theorem at_Continue {n : Nat} (h : Hyp bits f (.Continue n) live lt s L) :
    Step f live lt (.Continue n) (apply_colour f (.Continue n)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  refine Step.ok (some (.Continue n)) s L (by rw [evaluate]) (by rw [evaluate]) ?_
  have hr := h.hr
  simp only [get_live] at hr
  simp only [Exit]
  split
  next he => simp only [he] at hr; exact hr
  · trivial

theorem jump_exc_locals (s : state α C F) (L : HOL.num_map (word_loc α)) :
    jump_exc {s with locals := L} = jump_exc s := by
  simp only [jump_exc]

theorem at_Raise {n : Nat} (h : Hyp bits f (.Raise n) live lt s L) :
    Step f live lt (.Raise n) (apply_colour f (.Raise n)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : get_var n s with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some w =>
      have hv' := gv h.hr (by simp only [get_live,domI]; simp) hv
      cases hj : jump_exc s with
      | none => exact Step.err (by rw [evaluate]; simp only [hv,hj])
      | some q =>
          obtain ⟨s1,l1,l2⟩ := q
          exact Step.ok (some (.Exception (.Loc l1 l2) w)) s1 s1.locals
            (by rw [evaluate]; simp only [hv,hj])
            (by rw [evaluate]; simp only [hv',jump_exc_locals,hj]) rfl

theorem at_Return {n : Nat} {ns : List Nat} (h : Hyp bits f (.Return n ns) live lt s L) :
    Step f live lt (.Return n ns) (apply_colour f (.Return n ns)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases hv : get_var n s with
  | none => exact Step.err (by rw [evaluate]; simp only [hv])
  | some w =>
      have hv' := gv h.hr (by simp only [get_live,domI]; simp) hv
      cases w with
      | Word w => exact Step.err (by rw [evaluate]; simp only [hv])
      | Loc l1 l2 =>
          cases hs : get_vars ns s with
          | none => exact Step.err (by rw [evaluate]; simp only [hv,hs])
          | some ys =>
              have hs' := gvs h.hr (fun k hk => by
                simp only [get_live,domI,domNL]; exact Or.inr (Or.inl hk)) hs
              exact Step.ok (some (.Result (.Loc l1 l2) ys)) (flush_state False s) HOL.LN
                (by rw [evaluate]; simp only [hv,hs])
                (by rw [evaluate]; simp only [hv',hs',flush_state,if_false])
                (by simp only [flush_state,if_false]; exact rfl)

theorem at_DataBufferWrite {a b : Nat} (h : Hyp bits f (.DataBufferWrite a b) live lt s L) :
    Step f live lt (.DataBufferWrite a b) (apply_colour f (.DataBufferWrite a b)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases h1 : get_var a s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1])
  | some w1 =>
  have h1' := gv h.hr (by simp only [get_live,domLI]; simp) h1
  cases w1 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1])
  | Word w1 =>
  cases h2 : get_var b s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | some w2 =>
  have h2' := gv h.hr (by simp only [get_live,domLI]; simp) h2
  cases w2 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | Word w2 =>
  cases h3 : buffer_write s.data_buffer w1 w2 with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,h3])
  | some db =>
      refine Step.ok none {s with data_buffer := db} L
        (by rw [evaluate]; simp only [h1,h2,h3]) (by rw [evaluate]; simp only [h1',h2',h3])
        (h.hr.mono ?_)
      intro k hk; simp only [get_live,domLI]; exact Or.inr hk

theorem at_PtrEq {d a b : Nat} {t e : Int} (h : Hyp bits f (.PtrEq d a b t e) live lt s L) :
    Step f live lt (.PtrEq d a b t e) (apply_colour f (.PtrEq d a b t e)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases h1 : get_var a s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1])
  | some w1 =>
  have h1' := gv h.hr (by simp only [get_live,domI]; simp) h1
  cases w1 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1])
  | Word w1 =>
  cases h2 : get_var b s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | some w2 =>
  have h2' := gv h.hr (by simp only [get_live,domI]; simp) h2
  cases w2 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | Word w2 =>
  have hrel : ∀ v, Rel f (sptree.domain live) (sptree.insert d v s.locals)
      (sptree.insert (f d) v L) := by
    intro v
    refine rel_set h.hi h.sub (by simp only [get_writes,domU,domI]; simp) _ (h.hr.mono ?_)
    intro k hk; simp only [get_live,domI,domD]; exact Or.inr (Or.inr hk)
  cases h3 : s.ptr_eq_oracle with
  | none =>
      exact Step.ok none (set_var d (.Word (HOL.i2w (if w1 = w2 then t else e))) s)
        (sptree.insert (f d) (.Word (HOL.i2w (if w1 = w2 then t else e))) L)
        (by rw [evaluate]; simp only [h1,h2,h3])
        (by rw [evaluate]; simp only [h1',h2']; simp only [h3,set_var]) (hrel _)
  | some po =>
      exact Step.ok none (set_var d (.Word (HOL.i2w
          (if s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ po 0 0 then t else e)))
          {s with ptr_eq_oracle := some (HOL.UPDATE 0 (misc.shift_seq 1 (po 0)) po)})
        (sptree.insert (f d) (.Word (HOL.i2w
          (if s.ptr_eq_rel s.memory s.mdomain s.store w1 w2 ∧ po 0 0 then t else e))) L)
        (by rw [evaluate]; simp only [h1,h2,h3])
        (by rw [evaluate]; simp only [h1',h2']; simp only [h3,set_var]) (hrel _)

theorem at_StoreConsts {a b c d : Nat} {ws : List (Prop × Int)}
    (h : Hyp bits f (.StoreConsts a b c d ws) live lt s L) :
    Step f live lt (.StoreConsts a b c d ws) (apply_colour f (.StoreConsts a b c d ws)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel]
  cases h1 : get_var c s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1])
  | some w1 =>
  have h1' := gv h.hr (by simp only [get_live,domI]; simp) h1
  cases w1 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1])
  | Word w1 =>
  cases h2 : get_var d s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | some w2 =>
  have h2' := gv h.hr (by simp only [get_live,domI]; simp) h2
  cases w2 with
  | Loc l1 l2 => exact Step.err (by rw [evaluate]; simp only [h1,h2])
  | Word w2 =>
  by_cases h3 : const_addresses w1 ws s.mdomain
  · refine Step.ok none _
      (sptree.insert (f c) _ (sptree.insert (f d) _ (sptree.delete (f a) (sptree.delete (f b) L))))
      (by rw [evaluate]; simp only [h1,h2,h3,not_true_eq_false,if_false]; rfl)
      (by rw [evaluate]; simp only [h1',h2',h3,not_true_eq_false,if_false]; rfl) ?_
    refine rel_set2 h.hi h.sub (by simp only [get_writes,domU,domI]; simp)
      (by simp only [get_writes,domU,domI]; simp) _ _ ?_
    intro k v hk hv
    obtain ⟨hk,hkc,hkd⟩ := hk
    simp only [unset_var,Aux.lookup_delete] at hv ⊢
    by_cases hka : k = a
    · simp [hka] at hv
    · by_cases hkb : k = b
      · simp [hkb] at hv
      · simp only [hka,hkb,if_false] at hv
        have hfa : ¬ f k = f a := fun e => hka (h.hi k a (h.sub k hk)
          (by simp only [get_writes,domU,domI]; simp) e)
        have hfb : ¬ f k = f b := fun e => hkb (h.hi k b (h.sub k hk)
          (by simp only [get_writes,domU,domI]; simp) e)
        simp only [hfa,hfb,if_false]
        exact h.hr k v (by simp only [get_live,domI,domD]; exact Or.inr (Or.inr ⟨⟨hk,hkb⟩,hka⟩)) hv
  · exact Step.err (by rw [evaluate]; simp only [h1,h2,h3,not_false_eq_true,if_true])

theorem at_Call_none {dest : Option Nat} {args : List Nat}
    {hd : Option (Nat × wordLang.prog × Nat × Nat)}
    (h : Hyp bits f (.Call none dest args hd) live lt s L) :
    Step f live lt (.Call none dest args hd) (apply_colour f (.Call none dest args hd)) s L := by
  rw [colour_unfold]
  simp only [apply_colour_fuel,Option.map_none]
  cases h1 : get_vars args s with
  | none => exact Step.err (by rw [evaluate]; simp only [h1])
  | some xs =>
  have h1' := gvs h.hr (fun k hk => by simp only [get_live,domNL]; exact Or.inl hk) h1
  by_cases h2 : bad_dest_args dest args
  · exact Step.err (by rw [evaluate]; simp only [h1,h2,if_true])
  have h2' : ¬ bad_dest_args dest (args.map f) := by
    simpa only [bad_dest_args,List.map_eq_nil_iff] using h2
  cases h3 : find_code dest (add_ret_loc (none : Option (List Nat × cutsets × wordLang.prog × Nat × Nat)) xs)
      s.code s.stack_size with
  | none => exact Step.err (by rw [evaluate]; simp only [h1,h2,if_false,h3])
  | some q =>
  obtain ⟨args1,callee,ss⟩ := q
  cases hd with
  | some hh => exact Step.err (by rw [evaluate]; simp only [h1,h2,if_false,h3,reduceCtorEq])
  | none =>
  simp only [Option.map_none]
  by_cases h4 : s.clock = 0
  · exact Step.ok (some .TimeOut) (flush_state True s) HOL.LN
      (by rw [evaluate]; simp only [h1,h2,if_false,h3,if_true]; rw [if_pos h4])
      (by rw [evaluate]; simp only [h1',h2',if_false,h3,if_true]; rw [if_pos h4]; simp only [flush_state,if_true])
      (by simp only [flush_state,if_true]; exact rfl)
  · obtain ⟨res,s1,he⟩ : ∃ res s1, evaluate (callee,call_env args1 ss (dec_clock s)) = (res,s1) :=
      ⟨_,_,rfl⟩
    have he' : evaluate (callee,call_env args1 ss (dec_clock {s with locals := L})) = (res,s1) := he
    by_cases h5 : bad_fun_return res
    · exact Step.err (by rw [evaluate]; simp only [h1,h2,if_false,h3,h4,if_true,he,h5])
    · exact Step.ok res s1 s1.locals
        (by rw [evaluate]; simp only [h1,h2,if_false,h3,h4,if_true,he,h5])
        (by rw [evaluate]; simp only [h1',h2',if_false,h3,h4,if_true,he',h5]) (exit_same h5)

end Atoms
end Aux.M12PartA.ColourSim
