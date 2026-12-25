import CakeML.Aux.M12PartA.ColourCut

/-! Stack frames of source and target of the colouring: the target frame is the source frame
with its keys mapped by the colouring. -/

set_option pp.maxSteps 40
set_option linter.unusedSimpArgs false
open Classical
noncomputable section
namespace Aux.M12PartA.ColourSim
open HOL wordLang wordSem word_alloc wordProps

variable {α C F : Type} {f : Nat → Nat}

/-- Map the key of a saved variable. -/
def mk (f : Nat → Nat) (p : Nat × word_loc α) : Nat × word_loc α := (f p.1,p.2)

/-- Three lemmas of the theory file, as hypotheses. -/
def CutsLemma (α : Type) : Prop :=
  ∀ (n1 n2 : HOL.num_map Unit) (sloc tloc x1 x2 : HOL.num_map (word_loc α)) (f : Nat → Nat),
    HOL.INJ f (sptree.domain n1) HOL.UNIV ∧ HOL.INJ f (sptree.domain n2) HOL.UNIV ∧
      cut_envs (n1,n2) sloc = some (x1,x2) ∧ Rel f (sptree.domain n1) sloc tloc ∧
      Rel f (sptree.domain n2) sloc tloc →
    ∃ y1 y2, cut_envs (apply_nummaps_key f (n1,n2)) tloc = some (y1,y2) ∧
      sptree.domain y1 = HOL.IMAGE f (sptree.domain n1) ∧
      sptree.domain y2 = HOL.IMAGE f (sptree.domain n2) ∧
      Rel f (sptree.domain n1) x1 y1 ∧ Rel f (sptree.domain n2) x2 y2 ∧
      HOL.INJ f (sptree.domain x1) HOL.UNIV ∧ HOL.INJ f (sptree.domain x2) HOL.UNIV ∧
      sptree.domain x1 = sptree.domain n1 ∧ sptree.domain x2 = sptree.domain n2

def PermLemma (α : Type) : Prop :=
  ∀ (y x : HOL.num_map (word_loc α)) (f : Nat → Nat) (perm tperm : Nat → Nat → Nat),
    sptree.domain y = HOL.IMAGE f (sptree.domain x) ∧ HOL.INJ f (sptree.domain x) HOL.UNIV ∧
      Rel f (sptree.domain x) x y →
    ∃ perm', (env_to_list x perm').2 = tperm ∧
      List.map (fun p => (f p.1,p.2)) (env_to_list x perm').1 = (env_to_list y perm).1

def KeysLemma (α : Type) : Prop :=
  ∀ (x : HOL.num_map (word_loc α)) (perm : Nat → Nat → Nat),
    HOL.LIST_TO_SET (List.map Prod.fst (env_to_list x perm).1) = sptree.domain x

theorem mk_keys (e : List (Nat × word_loc α)) :
    (e.map (mk f)).map Prod.fst = (e.map Prod.fst).map f := by
  simp [mk,List.map_map,Function.comp_def]

theorem mk_vals (e : List (Nat × word_loc α)) :
    (e.map (mk f)).map Prod.snd = e.map Prod.snd := by
  simp [mk,List.map_map,Function.comp_def]

theorem pair_ext {l l' : List (Nat × word_loc α)} (h1 : l.map Prod.fst = l'.map Prod.fst)
    (h2 : l.map Prod.snd = l'.map Prod.snd) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
      cases l' with
      | nil => simp at h1
      | cons b l' =>
          simp only [List.map_cons,List.cons.injEq] at h1 h2
          rw [ih h1.2 h2.2,Prod.ext h1.1 h2.1]

theorem lookup_round (t : HOL.num_map (word_loc α)) (k : Nat) :
    HOL.ALOOKUP (sptree.toAList t) k = sptree.lookup k t := by
  cases h : HOL.ALOOKUP (sptree.toAList t) k with
  | some v => exact (mem_alist_lookup t k v (Aux.ALOOKUP_some_mem _ _ _ h)).symm
  | none =>
      cases h2 : sptree.lookup k t with
      | none => rfl
      | some v =>
          have := (Aux.ALOOKUP_none_iff _ _).mp h
          exact (this (List.mem_map.mpr ⟨(k,v),lookup_mem_alist t k v h2,rfl⟩)).elim

theorem alookup_mk {e : List (Nat × word_loc α)} {n : Nat} {v : word_loc α}
    (hi : ∀ k ∈ e.map Prod.fst, f k = f n → k = n) (h : HOL.ALOOKUP e n = some v) :
    HOL.ALOOKUP (e.map (mk f)) (f n) = some v := by
  induction e with
  | nil => simp [HOL.ALOOKUP] at h
  | cons a e ih =>
      obtain ⟨k,w⟩ := a
      simp only [List.map_cons,mk,Aux.ALOOKUP_cons] at h ⊢
      by_cases hk : k = n
      · subst hk; simpa using h
      · have hk' : ¬ f k = f n := fun he => hk (hi k (by simp) he)
        simp only [hk,hk',if_false] at h ⊢
        exact ih (fun k hk => hi k (by simp only [List.map_cons,List.mem_cons]; exact Or.inr hk)) h

/-- The locals restored from a frame. -/
def restored (e : List (Nat × word_loc α)) (x : HOL.num_map (word_loc α)) :
    HOL.num_map (word_loc α) :=
  sptree.union (sptree.fromAList e) (sptree.fromAList (sptree.toAList x))

theorem restored_dom (e : List (Nat × word_loc α)) (x : HOL.num_map (word_loc α)) (k : Nat) :
    sptree.domain (restored e x) k ↔ k ∈ e.map Prod.fst ∨ sptree.domain x k := by
  simp only [restored,domU]
  simp only [Aux.domain_iff,lookup_round,Aux.lookup_fromAList]
  cases h : HOL.ALOOKUP e k with
  | none => simp only [(Aux.ALOOKUP_none_iff _ _).mp h]; simp
  | some v =>
      have : k ∈ e.map Prod.fst := List.mem_map.mpr ⟨(k,v),Aux.ALOOKUP_some_mem _ _ _ h,rfl⟩
      simp only [this,true_or]; simp

theorem restored_rel {e : List (Nat × word_loc α)} {x y : HOL.num_map (word_loc α)}
    (hi : Inj f (fun k => k ∈ e.map Prod.fst ∨ sptree.domain x k)) (hr : Rel f All x y) :
    Rel f All (restored e x) (restored (e.map (mk f)) y) := by
  intro n v _ hv
  simp only [restored,Aux.lookup_union,lookup_round,Aux.lookup_fromAList] at hv ⊢
  cases h : HOL.ALOOKUP e n with
  | some w =>
      have hn : n ∈ e.map Prod.fst := List.mem_map.mpr ⟨(n,w),Aux.ALOOKUP_some_mem _ _ _ h,rfl⟩
      rw [alookup_mk (fun k hk he => hi k n (Or.inl hk) (Or.inl hn) he) h]
      simpa only [h] using hv
  | none =>
      simp only [h] at hv
      have hn := (Aux.ALOOKUP_none_iff _ _).mp h
      have hd : sptree.domain x n := (Aux.domain_iff _ _).mpr ⟨v,hv⟩
      have : HOL.ALOOKUP (e.map (mk f)) (f n) = none := by
        rw [Aux.ALOOKUP_none_iff,mk_keys]
        intro hm
        obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
        exact hn (hi k n (Or.inl hk) (Or.inr hd) he ▸ hk)
      simp only [this]
      exact hr n v trivial hv

theorem key_symm {a b : List (stack_frame α)} (h : s_key_eq a b) : s_key_eq b a := by
  induction a generalizing b with
  | nil => cases b with
    | nil => trivial
    | cons y b => exact h.elim
  | cons x a ih => cases b with
    | nil => exact h.elim
    | cons y b =>
        cases x; cases y
        obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := h
        exact ⟨⟨h1.symm,h2.symm,h3.symm,h4.symm⟩,ih h5⟩

theorem val_refl (a : List (stack_frame α)) : s_val_eq a a := by
  induction a with
  | nil => trivial
  | cons x a ih => cases x; exact ⟨⟨rfl,rfl,rfl⟩,ih⟩

/-- Two stacks with the keys of a third one and the same values are equal. -/
theorem stack_ext3 {a b c : List (stack_frame α)} (h1 : s_key_eq a b) (h2 : s_key_eq a c)
    (h3 : s_val_eq b c) : c = b := by
  induction a generalizing b c with
  | nil =>
      cases b with
      | cons y b => exact h1.elim
      | nil => cases c with
        | nil => rfl
        | cons y c => exact h2.elim
  | cons x a ih =>
      cases b with
      | nil => exact h1.elim
      | cons y b =>
      cases c with
      | nil => exact h2.elim
      | cons z c =>
          cases x; cases y; cases z
          obtain ⟨⟨a1,a2,a3,a4⟩,a5⟩ := h1
          obtain ⟨⟨b1,b2,b3,b4⟩,b5⟩ := h2
          obtain ⟨⟨c1,_,_⟩,c5⟩ := h3
          subst a2 a3 a4 b2 b3 b4
          rw [ih a5 b5 c5,pair_ext (b1.symm.trans a1) c1.symm]

/-- A stack with the keys of a pushed frame. -/
theorem key_top {n : Option Nat} {l0 e : List (Nat × word_loc α)} {o : Option (Nat × Nat × Nat)}
    {st t : List (stack_frame α)} (h : s_key_eq (.StackFrame n l0 e o :: st) t) :
    ∃ l rest, t = .StackFrame n l0 l o :: rest ∧ e.map Prod.fst = l.map Prod.fst ∧
      s_key_eq st rest := by
  cases t with
  | nil => exact h.elim
  | cons y t =>
      cases y
      obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := h
      subst h2 h3 h4
      exact ⟨_,_,rfl,h1,h5⟩

/-- The state after both pushed frames came back with new, equal values. -/
theorem frames_back {n : Option Nat} {l0 l0' e : List (Nat × word_loc α)}
    {o : Option (Nat × Nat × Nat)} {st t t' : List (stack_frame α)}
    (h1 : s_key_eq (.StackFrame n l0 e o :: st) t)
    (h2 : s_key_eq (.StackFrame n l0' (e.map (mk f)) o :: st) t') (h3 : s_val_eq t t') :
    ∃ l rest, t = .StackFrame n l0 l o :: rest ∧ t' = .StackFrame n l0' (l.map (mk f)) o :: rest ∧
      l.map Prod.fst = e.map Prod.fst := by
  obtain ⟨l,rest,rfl,hl,hr⟩ := key_top h1
  obtain ⟨l',rest',rfl,hl',hr'⟩ := key_top h2
  obtain ⟨⟨hv,_,_⟩,hv'⟩ := h3
  refine ⟨l,rest,rfl,?_,hl.symm⟩
  rw [stack_ext3 hr hr' hv']
  rw [pair_ext (l := l') (l' := l.map (mk f)) (by rw [← hl',mk_keys,mk_keys,hl])
    (by rw [mk_vals]; exact hv.symm)]

/-- Everything needed about the two cut environments. -/
theorem cut_frames (H1 : CutsLemma α) (H2 : PermLemma α) (H3 : KeysLemma α) {c : cutsets}
    {s t : HOL.num_map (word_loc α)} {x1 x2 : HOL.num_map (word_loc α)}
    (hi : HOL.INJ f (HOL.UNION (sptree.domain c.1) (sptree.domain c.2)) HOL.UNIV)
    (hc : cut_envs c s = some (x1,x2))
    (hr : Rel f (HOL.UNION (sptree.domain c.1) (sptree.domain c.2)) s t)
    (P : Nat → Nat → Nat) :
    ∃ y1 y2 e m, cut_envs (apply_nummaps_key f c) t = some (y1,y2) ∧
      (∀ R : Nat → Nat → Nat, ∃ perm : Nat → Nat → Nat, env_to_list x2 perm = (e,R)) ∧
      env_to_list y2 P = (e.map (mk f),m) ∧ Rel f All x1 y1 ∧
      sptree.domain x1 = sptree.domain c.1 ∧
      (∀ k, k ∈ e.map Prod.fst ↔ sptree.domain c.2 k) ∧
      sptree.domain x2 = sptree.domain c.2 ∧
      (∀ k, k ∈ (e.map (mk f)).map Prod.fst ↔ sptree.domain y2 k) := by
  obtain ⟨y1,y2,hc',_,hd2,hr1,hr2,_,hi2,hx1,hx2⟩ := H1 c.1 c.2 s t x1 x2 f
    ⟨⟨fun _ _ => trivial,fun a b ha hb => hi.2 a b (Or.inl ha) (Or.inl hb)⟩,
      ⟨fun _ _ => trivial,fun a b ha hb => hi.2 a b (Or.inr ha) (Or.inr hb)⟩,hc,
      hr.mono (fun _ h => Or.inl h),hr.mono (fun _ h => Or.inr h)⟩
  obtain ⟨perm,_,hm⟩ := H2 y2 x2 f P P ⟨by rw [hd2,hx2],hi2,by rw [hx2]; exact hr2⟩
  refine ⟨y1,y2,(env_to_list x2 perm).1,(env_to_list y2 P).2,hc',?_,?_,?_,hx1,?_,hx2,?_⟩
  · intro R
    exact ⟨fun n => match n with | 0 => perm 0 | n+1 => R n,rfl⟩
  · exact Prod.ext hm.symm rfl
  · exact hr1.all (fun n hn => by rw [← hx1]; exact hn)
  · intro k
    have := congrFun (H3 x2 perm) k
    rw [hx2] at this
    exact Eq.to_iff this
  · intro k
    have := congrFun (H3 y2 P) k
    rw [← hm] at this
    exact Eq.to_iff this

end Aux.M12PartA.ColourSim
