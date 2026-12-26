import CakeML.Misc.Misc
import CakeML.Basis.ListProgSaved

open Classical
noncomputable section
namespace parmove
open HOL misc

abbrev move (α : Type) := Option α × Option α
abbrev state (α : Type) := List (move α) × List (move α) × List (move α)

/- HOL4: Overload NoRead = ``λμ dn. ¬MEM dn (MAP SND μ)`` -/
def NoRead {α β : Type} (μ : List (α × β)) (dn : β) : Prop := ¬ List.Mem dn (μ.map Prod.snd)

/- HOL4: step_rules -/
inductive step {α : Type} : state α → state α → Prop where
  | same (r : Option α) (μ1 μ2 σ τ : List (move α)) : step (μ1 ++ (r,r)::μ2,σ,τ) (μ1 ++ μ2,σ,τ)
  | start (d s : Option α) (μ1 μ2 τ : List (move α)) : step (μ1 ++ (d,s)::μ2,[],τ) (μ1 ++ μ2,[(d,s)],τ)
  | chain (d r s : Option α) (μ1 μ2 σ τ : List (move α)) : step (μ1 ++ (r,d)::μ2,(d,s)::σ,τ) (μ1 ++ μ2,(r,d)::(d,s)::σ,τ)
  | temp (d s : Option α) (μ σ τ : List (move α)) : step (μ,σ++[(d,s)],τ) (μ,σ++[(d,none)],(none,s)::τ)
  | rotate (d0 dn s0 sn : Option α) (μ σ τ : List (move α)) (hread : NoRead μ dn) (hne : dn ≠ s0) : step (μ,(dn,sn)::σ++[(d0,s0)],τ) (μ,σ++[(d0,s0)],(dn,sn)::τ)
  | finish (d s : Option α) (μ τ : List (move α)) (hread : NoRead μ d) : step (μ,[(d,s)],τ) (μ,[],(d,s)::τ)

/- HOL4: dstep_rules -/
inductive dstep {α : Type} : state α → state α → Prop where
  | same (r : Option α) (μ τ : List (move α)) : dstep ([(r,r)]++μ,[],τ) (μ,[],τ)
  | start (d s : Option α) (μ τ : List (move α)) (hne : s ≠ d) : dstep ([(d,s)]++μ,[],τ) (μ,[(d,s)],τ)
  | chain (d r s : Option α) (μ1 μ2 σ τ : List (move α)) (hread : ¬ List.Mem d (μ1.map Prod.snd)) : dstep (μ1++[(r,d)]++μ2,[(d,s)]++σ,τ) (μ1++μ2,[(r,d),(d,s)]++σ,τ)
  | cycle (d r s : Option α) (μ σ τ : List (move α)) (hread : ¬ List.Mem r (μ.map Prod.snd)) : dstep (μ,[(r,s)]++σ++[(d,r)],τ) (μ,σ++[(d,none)],[(r,s),(none,r)]++τ)
  | rotate (d0 dn s0 sn : Option α) (μ σ τ : List (move α)) (hread : NoRead μ dn) (hne : dn ≠ s0) : dstep (μ,[(dn,sn)]++σ++[(d0,s0)],τ) (μ,σ++[(d0,s0)],[(dn,sn)]++τ)
  | finish (d s : Option α) (μ τ : List (move α)) (hread : NoRead μ d) : dstep (μ,[(d,s)],τ) (μ,[],[(d,s)]++τ)

def windmill {α : Type} (moves : List (α × α)) : Prop := (moves.map Prod.fst).Nodup

def path {α : Type} : List (α × α) → Prop
  | [] => True | [_] => True | (c,b')::(b,a)::p => b = b' ∧ path ((b,a)::p)

/- HOL4: wf (μ,σ,τ) ⇔
    windmill (μ++σ) ∧
    EVERY IS_SOME (MAP FST μ) ∧
    EVERY IS_SOME (MAP SND μ) ∧
    (¬NULL σ ⇒ EVERY IS_SOME (MAP SND (FRONT σ))) ∧
    EVERY IS_SOME (MAP FST σ) ∧ path σ -/
def wf {α β : Type} (p : List (move α) × List (move α) × β) : Prop :=
  let μ := p.1; let σ := p.2.1
  windmill (μ ++ σ) ∧ EVERY (fun x => x.isSome) (μ.map Prod.fst) ∧ EVERY (fun x => x.isSome) (μ.map Prod.snd) ∧
    (σ = [] ∨ EVERY (fun x => x.isSome) (σ.dropLast.map Prod.snd)) ∧ EVERY (fun x => x.isSome) (σ.map Prod.fst) ∧ path σ

/- HOL4: state_to_list p = APPEND (FST p) (FST(SND p)) ++ SND(SND p) -/
def state_to_list {α : Type} (p : List α × List α × List α) : List α := p.1 ++ p.2.1 ++ p.2.2

/- HOL4: (seqsem [] ρ = ρ) ∧
  (seqsem ((d,s)::τ) ρ = seqsem τ ((d =+ ρ s) ρ)) -/
def seqsem {α β : Type} : List (α × α) → (α → β) → α → β
  | [], ρ, x => ρ x
  | (d,s)::τ, ρ, x => seqsem τ (UPDATE d (ρ s) ρ) x

/- HOL4: parsem μ ρ = ρ =++ (ZIP(MAP FST μ, MAP (ρ o SND) μ)) -/
def parsem {α β : Type} (μ : List (α × α)) (ρ : α → β) : α → β := UPDATE_LIST ρ (HOL.ZIP (μ.map Prod.fst, μ.map (fun p => ρ p.2)))
/- HOL4: sem (μ,σ,τ) ρ = parsem (μ++σ) (seqsem (REVERSE τ) ρ) -/
def sem {α β : Type} (p : List (α × α) × List (α × α) × List (α × α)) (ρ : α → β) : α → β := parsem (p.1 ++ p.2.1) (seqsem p.2.2.reverse ρ)

/- HOL4: map_state f = let m = MAP (f ## f) in m ## m ## m -/
def map_state {α β : Type} (f : α → β)
    (p : List (α × α) × List (α × α) × List (α × α)) :
    List (β × β) × List (β × β) × List (β × β) :=
  let m : α × α → β × β := fun x => (f x.1, f x.2)
  (p.1.map m,p.2.1.map m,p.2.2.map m)

def inj_on_state {α β : Type} (f : Option α → Option β) (p : state α) : Prop :=
  (∀ x y, List.Mem x ((state_to_list p).map Prod.fst ++ (state_to_list p).map Prod.snd) → List.Mem y ((state_to_list p).map Prod.fst ++ (state_to_list p).map Prod.snd) → f x = f y → x = y) ∧ (∀ x, f x = none ↔ x = none)
def eqenv {α β : Type} (ρ1 ρ2 : Option α → β) : Prop := ∀ r, r.isSome → ρ1 r = ρ2 r

/- HOL4: (not_use_temp_before_assign [] = T) ∧
   (not_use_temp_before_assign ((d,NONE)::ls) = F) ∧
   (not_use_temp_before_assign ((NONE,s)::ls) = T) ∧
   (not_use_temp_before_assign ((d,s)::ls) = not_use_temp_before_assign ls) -/
def not_use_temp_before_assign {α β : Type} : List (Option α × Option β) → Prop
  | [] => True | (_,none)::_ => False | (none,some _)::_ => True | (some _,some _)::xs => not_use_temp_before_assign xs

def fstep {α : Type} (st : state α) : state α :=
  match st with
  | ([],[],l) => ([],[],l)
  | ((d,s)::t,[],l) => if s = d then (t,[],l) else (t,[(d,s)],l)
  | (t',(d',s')::b,l) => HOL.splitAtPki (fun _ p => p.2 = d') (fun t1 rt2 => match rt2 with
      | [] => if b = [] then (t',[],(d',s')::l) else
          match b.getLast? with
          | none => (t',b,(d',s')::l)
          | some (d'',s'') => if s'' = d' then (t',HOL.SNOC (d'',none) b.dropLast,(d',s')::(none,d')::l) else (t',b,(d',s')::l)
      | rd::t2 => (t1++t2,rd::(d',s')::b,l)) t'

/- HOL4: pmov s = case s of
    | ([],[],_) => s
    | _ => pmov (fstep s) -/
def pmov_fuel {α : Type} : Nat → state α → state α
  | 0, s => s
  | fuel+1, s => match s with
    | ([], [], l) => ([], [], l)
    | _ => pmov_fuel fuel (fstep s)
def pmov {α : Type} (s : state α) : state α :=
  pmov_fuel (2 * s.1.length + s.2.1.length + 1) s
def parmove {α : Type} (xs : List (α × α)) : List (Option α × Option α) := (pmov (xs.map (fun p => (some p.1,some p.2)),[],[])).2.2.reverse

/- HOL4: windmill (x::ls) ⇔ ¬MEM (FST x) (MAP FST ls) ∧ windmill ls -/
theorem windmill_cons {α : Type} (x : α × α) (ls : List (α × α)) :
    windmill (x :: ls) ↔ ¬ List.Mem x.1 (ls.map Prod.fst) ∧ windmill ls := by
  unfold windmill
  rw [List.map_cons, List.nodup_cons]
  rfl
/- HOL4: ∀y z x. path (SNOC x y) ∧ FST x = FST z ⇒ path (SNOC z y) -/
theorem path_change_start {α : Type} (y : List (α × α)) (z x : α × α) :
    path (HOL.SNOC x y) ∧ x.1 = z.1 → path (HOL.SNOC z y) := by
  induction y with
  | nil => simp [HOL.SNOC, path]
  | cons a y ih =>
    intro h
    cases y with
    | nil =>
      simp [HOL.SNOC, path] at h ⊢
      exact h.2.symm.trans h.1
    | cons b y =>
      simp only [HOL.SNOC, path] at h ⊢
      exact ⟨h.1.1, ih ⟨h.1.2, h.2⟩⟩
/- HOL4: ∀t h. path (h::t) ⇒ path t -/
theorem path_tail {α : Type} (t : List (α × α)) (h : α × α) : path (h :: t) → path t := by
  cases t with
  | nil => simp [path]
  | cons x t =>
    simp only [path]
    intro hh
    exact hh.2
/- HOL4: path (x::y) ⇒ ¬NULL y ⇒ MEM (SND x) (MAP FST y) -/
theorem path_imp_mem {α : Type} (x : α × α) (y : List (α × α)) :
    path (x :: y) → ¬ HOL.NULL y → List.Mem x.2 (y.map Prod.fst) := by
  cases y with
  | nil => simp [HOL.NULL]
  | cons h t =>
    intro hp hn
    simp only [path] at hp
    simp only [List.map_cons]
    rw [← hp.1]
    exact List.mem_cons_self
/- HOL4: path x ⇒ ∀y. MEM y (MAP SND x) ∧ y ≠ SND(LAST x) ⇒ MEM y (MAP FST x) -/
theorem path_imp_mem2 {α : Type} [Nonempty (α × α)] (x : List (α × α)) :
    path x → ∀ y, List.Mem y (x.map Prod.snd) ∧ y ≠ (HOL.LAST x).2 → List.Mem y (x.map Prod.fst) := by
  induction x with
  | nil =>
    intro _ y hm
    cases hm.1
  | cons a t ih =>
    cases t with
    | nil =>
      intro _ y hm
      rcases hm with ⟨hm, hneq⟩
      change List.Mem y [a.2] at hm
      have hya : y = a.2 := (List.mem_cons.mp hm).resolve_right (by simp)
      have hne : y ≠ a.2 := by simpa [HOL.LAST] using hneq
      exact False.elim (hne hya)
    | cons b t =>
      intro hp y hm
      rcases hm with ⟨hm, hneq⟩
      have hp' : b.1 = a.2 ∧ path (b :: t) := by simpa [path] using hp
      change List.Mem y (a.2 :: (b :: t).map Prod.snd) at hm
      have hy : y = a.2 ∨ List.Mem y ((b :: t).map Prod.snd) := List.mem_cons.mp hm
      have hlast : y ≠ (HOL.LAST (b :: t)).2 := by
        simpa [HOL.LAST] using hneq
      have hg : List.Mem y ((a :: b :: t).map Prod.fst) := by
        rcases hy with hya | hyt
        · have hyb : y = b.1 := hya.trans hp'.1.symm
          apply List.Mem.tail a.1
          change List.Mem y (b.1 :: t.map Prod.fst)
          exact hyb ▸ List.Mem.head _
        · have hrest := ih hp'.2 y ⟨hyt, hlast⟩
          exact List.Mem.tail a.1 hrest
      exact hg
/- HOL4: ∀σ. path σ ∧ windmill σ ∧ LENGTH σ ≥ 2 ∧ FST (HD σ) ≠ SND (LAST σ) ⇒ NoRead (TL σ) (FST (HD σ)) -/
theorem NoRead_path {α : Type} [Nonempty (α × α)] (σ : List (α × α)) :
    path σ ∧ windmill σ ∧ σ.length ≥ 2 ∧ (HOL.HD σ).1 ≠ (HOL.LAST σ).2 →
      NoRead (HOL.TL σ) (HOL.HD σ).1 := by
  cases σ with
  | nil =>
    rintro ⟨_, _, hlen, _⟩
    have : ¬ (0 ≥ 2) := by omega
    exact (this (by simpa using hlen)).elim
  | cons a t =>
    cases t with
    | nil =>
      rintro ⟨_, _, hlen, _⟩
      have : ¬ (1 ≥ 2) := by omega
      exact (this (by simpa using hlen)).elim
    | cons b t =>
      intro h
      rcases h with ⟨hp, hw, hlen, hneq⟩
      simp only [NoRead, HOL.TL, List.map_cons]
      intro hm
      change List.Mem a.1 ((b :: t).map Prod.snd) at hm
      have hp' : b.1 = a.2 ∧ path (b :: t) := by simpa [path] using hp
      have hneq' : a.1 ≠ (HOL.LAST (b :: t)).2 := by
        simpa [HOL.HD, HOL.LAST] using hneq
      have hfst : List.Mem a.1 ((b :: t).map Prod.fst) :=
        path_imp_mem2 (b :: t) hp'.2 a.1 ⟨hm, hneq'⟩
      change List.Nodup (a.1 :: (b :: t).map Prod.fst) at hw
      exact (List.nodup_cons.mp hw).1 hfst
/- HOL4: windmill μ ∧ EVERY IS_SOME (MAP FST μ) ∧ EVERY IS_SOME (MAP SND μ) ⇒ ⊢ (μ,[],[]) -/
theorem wf_init {α β : Type} (μ : List (move α)) :
    windmill μ ∧ EVERY HOL.IS_SOME (μ.map Prod.fst) ∧ EVERY HOL.IS_SOME (μ.map Prod.snd) →
      wf (μ, [], ([] : List β)) := by
  rintro ⟨hw, hf, hs⟩
  have cv {γ : Type} : ∀ xs : List (Option γ), EVERY HOL.IS_SOME xs → EVERY (fun x => x.isSome) xs := by
    intro xs
    induction xs with
    | nil => simp [HOL.EVERY]
    | cons a xs ih =>
      cases a <;> simp [HOL.EVERY, HOL.IS_SOME] <;> exact ih
  have hf' := cv _ hf
  have hs' := cv _ hs
  simp [wf, hw, hf', hs', HOL.EVERY, path]
theorem _root_.Aux.M13PartI.Mem_iff {α : Type} (x : α) (l : List α) : List.Mem x l ↔ x ∈ l := Iff.rfl

/-- `wf` with list membership only. -/
theorem _root_.Aux.M13PartI.wf_iff {α β : Type} (μ σ : List (move α)) (τ : β) :
    wf (μ, σ, τ) ↔ ((μ ++ σ).map Prod.fst).Nodup ∧ (∀ p ∈ μ, p.1.isSome) ∧ (∀ p ∈ μ, p.2.isSome) ∧
      (∀ p ∈ σ.dropLast, p.2.isSome) ∧ (∀ p ∈ σ, p.1.isSome) ∧ path σ := by
  have h4 : (σ = [] ∨ EVERY (fun x => x.isSome) (σ.dropLast.map Prod.snd)) ↔
      (∀ p ∈ σ.dropLast, p.2.isSome) := by
    rw [Aux.EVERY_iff]
    constructor
    · rintro (h | h)
      · subst h; simp
      · intro p hp
        exact h _ (List.mem_map_of_mem hp)
    · intro h
      right
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact h p hp
  have e : ∀ {γ δ : Type} (g : γ → Option δ) (l : List γ),
      EVERY (fun x => x.isSome) (l.map g) ↔ ∀ p ∈ l, (g p).isSome := by
    intro γ δ g l
    rw [Aux.EVERY_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  unfold wf windmill
  simp only []
  rw [h4, e, e, e]

theorem _root_.Aux.M13PartI.path_last {α : Type} (σ : List (α × α)) (d s s' : α)
    (h : path (σ ++ [(d,s)])) : path (σ ++ [(d,s')]) := by
  have := path_change_start σ (d,s') (d,s)
  rw [Aux.SNOC_eq, Aux.SNOC_eq] at this
  exact this ⟨h, rfl⟩

/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ ⊢ s1 ⇒ ⊢ s2 -/
theorem wf_step {α : Type} (s1 s2 : state α) : step s1 s2 → wf s1 → wf s2 := by
  intro h
  cases h with
  | same r μ1 μ2 σ τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, fun p hp => h2 p ?_, fun p hp => h3 p ?_, h4, h5, h6⟩
    · refine h1.sublist (List.Sublist.map _ ?_)
      exact ((List.Sublist.refl μ1).append (List.sublist_cons_self _ μ2)).append (List.Sublist.refl σ)
    all_goals
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
  | start d s μ1 μ2 τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, fun p hp => h2 p ?_, fun p hp => h3 p ?_, by simp, ?_, by simp [path]⟩
    · refine (List.Perm.nodup_iff (List.Perm.map _ ?_)).mp h1
      simp only [List.append_nil, List.append_assoc]
      exact List.Perm.append_left μ1 (List.perm_append_singleton _ μ2).symm
    · simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
    · simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact h2 (d,s) (by simp)
  | chain d r s μ1 μ2 σ τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, fun p hp => h2 p ?_, fun p hp => h3 p ?_, ?_, ?_, ?_⟩
    · refine (List.Perm.nodup_iff (List.Perm.map _ ?_)).mp h1
      simp only [List.append_assoc, List.cons_append]
      exact List.Perm.append_left μ1 List.perm_middle.symm
    · simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
    · simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr hp)
    · intro p hp
      rw [List.dropLast_cons_of_ne_nil (by simp), List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h3 (r,d) (by simp)
      · exact h4 p hp
    · intro p hp
      rw [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h2 (r,d) (by simp)
      · exact h5 p hp
    · exact ⟨rfl, h6⟩
  | temp d s μ σ τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [List.dropLast_concat] at h4
    refine ⟨?_, h2, h3, ?_, ?_, Aux.M13PartI.path_last _ _ _ _ h6⟩
    · simpa using h1
    · rw [List.dropLast_concat]; exact h4
    · intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact h5 p (by simp [hp])
      · exact h5 (d,s) (by simp)
  | rotate d0 dn s0 sn μ σ τ hread hne =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, h2, h3, ?_, fun p hp => h5 p (List.mem_cons_of_mem _ hp), path_tail _ _ h6⟩
    · refine h1.sublist (List.Sublist.map _ ?_)
      exact (List.Sublist.refl μ).append (List.sublist_cons_self _ _)
    · intro p hp
      refine h4 p ?_
      rw [List.cons_append, List.dropLast_cons_of_ne_nil (by simp)]
      exact List.mem_cons_of_mem _ hp
  | finish d s μ τ hread =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, h2, h3, by simp, by simp, by simp [path]⟩
    refine h1.sublist (List.Sublist.map _ ?_)
    exact (List.Sublist.refl μ).append (List.nil_sublist _)
/- HOL4: ∀s1 s2. ⊢ s1 ∧ s1 ▷* s2 ⇒ ⊢ s2 -/
theorem wf_steps {α : Type} (s1 s2 : state α) : wf s1 ∧ RTC step s1 s2 → wf s2 := by
  rintro ⟨hw, hrtc⟩
  induction hrtc with
  | refl => exact hw
  | step x y z hxy hyz ih => exact ih (wf_step x y hxy hw)
/- HOL4: parsem [] = I -/
theorem parsem_nil {α β : Type} : (parsem ([] : List (α × α)) : (α → β) → α → β) = id := by
  funext ρ x
  simp [parsem, UPDATE_LIST, HOL.ZIP, List.foldl]
/- HOL4: ¬MEM x (MAP FST μ) ⇒ parsem ((x,y)::μ) ρ = (x =+ ρ y) (parsem μ ρ) -/
theorem parsem_cons {α β : Type} (x y : α) (μ : List (α × α)) (ρ : α → β) :
    ¬ List.Mem x (μ.map Prod.fst) → parsem ((x,y) :: μ) ρ = UPDATE x (ρ y) (parsem μ ρ) := by
  intro h
  have aux : ∀ (ms : List (α × α)) (f g : α → β) (v : β),
      ¬ List.Mem x (ms.map Prod.fst) →
      UPDATE_LIST (UPDATE x v f) (ms.map (fun p => (p.1, g p.2))) =
        UPDATE x v (UPDATE_LIST f (ms.map (fun p => (p.1, g p.2)))) := by
    intro ms
    induction ms with
    | nil => simp [UPDATE_LIST_THM]
    | cons p ps ih =>
      intro f g v hm
      have hp : x ≠ p.1 := by
        intro he
        apply hm
        change List.Mem x (p.1 :: ps.map Prod.fst)
        exact he ▸ List.Mem.head _
      have hps : ¬ List.Mem x (ps.map Prod.fst) := by
        intro hx
        apply hm
        exact List.Mem.tail p.1 hx
      rw [List.map_cons]
      rw [(UPDATE_LIST_THM _).2, (UPDATE_LIST_THM _).2]
      change UPDATE_LIST (UPDATE p.1 (g p.2) (UPDATE x v f))
          (ps.map (fun q => (q.1, g q.2))) =
        UPDATE x v (UPDATE_LIST (UPDATE p.1 (g p.2) f)
          (ps.map (fun q => (q.1, g q.2))))
      have hcomm : UPDATE p.1 (g p.2) (UPDATE x v f) =
          UPDATE x v (UPDATE p.1 (g p.2) f) := by
        funext z
        by_cases hx : x = z
        · subst z
          by_cases hpz : p.1 = x
          · exact False.elim (hp hpz.symm)
          · simp [UPDATE, hpz, Ne.symm hp]
        · by_cases hpz : p.1 = z
          · simp [UPDATE, hx, hpz]
          · simp [UPDATE, hx, hpz]
      rw [hcomm, ih (UPDATE p.1 (g p.2) f) g v hps]
  unfold parsem
  have hzip : ZIP (μ.map Prod.fst, μ.map (fun p => ρ p.2)) =
      μ.map (fun p => (p.1, ρ p.2)) := by
    simpa using (misc.ZIP_MAP_FST_SND_EQ (μ.map (fun p => (p.1, ρ p.2))))
  rw [hzip]
  simp only [List.map_cons]
  rw [Aux.ZIP_eq]
  simp
  rw [(UPDATE_LIST_THM _).2]
  rw [← Aux.ZIP_eq, hzip]
  have ht := aux μ ρ ρ (ρ y) h
  simpa using ht
theorem _root_.Aux.M13PartI.parsem_perm' {α β : Type} (l1 l2 : List (α × α)) (h : l1.Perm l2) :
    windmill l1 → @parsem α β l1 = @parsem α β l2 := by
  induction h with
  | nil => intro _; rfl
  | cons x h ih =>
    rename_i l1 l2
    intro hw
    obtain ⟨hx, hw'⟩ := (windmill_cons _ _).mp hw
    have hx2 : ¬ List.Mem x.1 (l2.map Prod.fst) := fun hm => hx ((h.map Prod.fst).mem_iff.mpr hm)
    funext ρ
    rw [show x = (x.1, x.2) from rfl, parsem_cons _ _ _ _ hx, parsem_cons _ _ _ _ hx2, ih hw']
  | swap x y l =>
    intro hw
    obtain ⟨hy, hw'⟩ := (windmill_cons _ _).mp hw
    obtain ⟨hx, hw''⟩ := (windmill_cons _ _).mp hw'
    have hne : y.1 ≠ x.1 := fun e => hy (e ▸ List.Mem.head _)
    have hy2 : ¬ List.Mem y.1 (l.map Prod.fst) := fun hm => hy (List.Mem.tail _ hm)
    have hx2 : ¬ List.Mem x.1 ((y :: l).map Prod.fst) := by
      intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact hne e.symm
      · exact hx hm
    funext ρ
    rw [show x = (x.1, x.2) from rfl, show y = (y.1, y.2) from rfl, parsem_cons _ _ _ _ hy,
      parsem_cons _ _ _ _ hx, parsem_cons _ _ _ _ hx2, parsem_cons _ _ _ _ hy2]
    funext z
    unfold UPDATE
    by_cases h1 : y.1 = z
    · by_cases h2 : x.1 = z
      · exact absurd (h1.trans h2.symm) hne
      · rw [if_pos h1, if_neg h2, if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : x.1 = z
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_neg h1]
  | trans h1 h2 ih1 ih2 =>
    intro hw
    exact (ih1 hw).trans (ih2 ((List.Perm.nodup_iff (h1.map Prod.fst)).mp hw))

/- HOL4: ∀μ1 s d μ2 μ. windmill μ ∧ μ = μ1 ++ [(d,s)] ++ μ2 ⇒ parsem μ = parsem ([(d,s)]++μ1++μ2) -/
theorem independence {α β : Type} (μ1 : List (α × α)) (s d : α) (μ2 μ : List (α × α)) :
    windmill μ ∧ μ = μ1 ++ [(d,s)] ++ μ2 → @parsem α β μ = @parsem α β ([(d,s)] ++ μ1 ++ μ2) := by
  rintro ⟨hw, rfl⟩
  exact Aux.M13PartI.parsem_perm' _ _ (List.Perm.append_right μ2 List.perm_append_comm) hw
/- HOL4: windmill l1 ∧ PERM l1 l2 ⇒ parsem l1 = parsem l2 -/
theorem parsem_perm {α β : Type} (l1 l2 : List (α × α)) :
    windmill l1 ∧ HOL.PERM l1 l2 → @parsem α β l1 = @parsem α β l2 := by
  rintro ⟨hw, hp⟩
  exact Aux.M13PartI.parsem_perm' _ _ ((Aux.PERM_iff _ _).mp hp) hw
/- HOL4: ∀ρ μ x. windmill μ ∧ ¬MEM x (MAP FST μ) ⇒ parsem μ ρ x = ρ x -/
theorem parsem_untouched {α β : Type} (ρ : α → β) (μ : List (α × α)) (x : α) :
    windmill μ ∧ ¬ List.Mem x (μ.map Prod.fst) → parsem μ ρ x = ρ x := by
  induction μ with
  | nil => intro _; rw [parsem_nil]; rfl
  | cons p μ ih =>
    rintro ⟨hw, hx⟩
    obtain ⟨hp, hw'⟩ := (windmill_cons _ _).mp hw
    have hne : p.1 ≠ x := fun e => hx (e ▸ List.Mem.head _)
    rw [show p = (p.1, p.2) from rfl, parsem_cons _ _ _ _ hp]
    unfold UPDATE
    rw [if_neg hne]
    exact ih ⟨hw', fun hm => hx (List.Mem.tail _ hm)⟩
theorem _root_.Aux.M13PartI.UPDATE_LIST_change {α β : Type} (x : α) : ∀ (L : List (α × β)) (ρ1 ρ2 : α → β),
    (x ∉ L.map Prod.fst → ρ1 x = ρ2 x) → UPDATE_LIST ρ1 L x = UPDATE_LIST ρ2 L x
  | [], ρ1, ρ2, h => by
    rw [(UPDATE_LIST_THM _).1, (UPDATE_LIST_THM _).1]
    exact h (by simp)
  | p :: L, ρ1, ρ2, h => by
    obtain ⟨a, b⟩ := p
    rw [(UPDATE_LIST_THM _).2, (UPDATE_LIST_THM _).2]
    apply Aux.M13PartI.UPDATE_LIST_change x L
    intro hx
    unfold UPDATE
    by_cases e : a = x
    · rw [if_pos e, if_pos e]
    · rw [if_neg e, if_neg e]
      apply h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun h => e h.symm, hx⟩
theorem _root_.Aux.M13PartI.parsem_eq {α β : Type} (μ : List (α × α)) (ρ : α → β) :
    parsem μ ρ = UPDATE_LIST ρ (μ.map (fun p => (p.1, ρ p.2))) := by
  unfold parsem
  rw [Aux.ZIP_eq, List.zip_map']
/- HOL4: (¬MEM x (MAP FST μ) ⇒ ρ1 x = ρ2 x) ∧ MAP (ρ1 o SND) μ = MAP (ρ2 o SND) μ ⇒ parsem μ ρ1 x = parsem μ ρ2 x -/
theorem parsem_change_env {α β : Type} (μ : List (α × α)) (x : α) (ρ1 ρ2 : α → β) :
    (¬ List.Mem x (μ.map Prod.fst) → ρ1 x = ρ2 x) ∧
      (μ.map (fun p => ρ1 p.2) = μ.map (fun p => ρ2 p.2)) →
      parsem μ ρ1 x = parsem μ ρ2 x := by
  rintro ⟨h1, h2⟩
  have h3 : μ.map (fun p => (p.1, ρ1 p.2)) = μ.map (fun p => (p.1, ρ2 p.2)) := by
    apply List.map_congr_left
    intro p hp
    have := List.map_inj_left.mp h2 p hp
    simp only at this
    rw [this]
  rw [Aux.M13PartI.parsem_eq, Aux.M13PartI.parsem_eq, h3]
  apply Aux.M13PartI.UPDATE_LIST_change
  intro hx
  apply h1
  intro hm
  apply hx
  rw [List.map_map]
  exact hm
/- HOL4: NoRead μ x ⇒ parsem ((x,y)::μ) ρ = parsem μ ((x =+ ρ y) ρ) -/
theorem parsem_NoRead {α β : Type} (μ : List (α × α)) (x y : α) (ρ : α → β) :
    NoRead μ x → parsem ((x,y) :: μ) ρ = parsem μ (UPDATE x (ρ y) ρ) := by
  intro h
  rw [Aux.M13PartI.parsem_eq, Aux.M13PartI.parsem_eq, List.map_cons, (UPDATE_LIST_THM _).2]
  congr 1
  apply List.map_congr_left
  intro p hp
  have : x ≠ p.2 := fun e => h (e ▸ List.mem_map_of_mem hp)
  simp [UPDATE, this]
/- HOL4: ∀ms. windmill ms ∧ INJ f (set (MAP FST ms ++ MAP SND ms)) UNIV ⇒ ∀x. MEM x (MAP FST ms) ⇒ parsem (MAP (f ## f) ms) r (f x) = parsem ms (r o f) x -/
theorem parsem_MAP_INJ {α β γ : Type} (ms : List (α × α)) (f : α → β) (r : β → γ) :
    windmill ms ∧ HOL.INJ f (HOL.LIST_TO_SET (ms.map Prod.fst ++ ms.map Prod.snd)) HOL.UNIV →
      ∀ x, List.Mem x (ms.map Prod.fst) →
        parsem (ms.map (fun p => (f p.1, f p.2))) r (f x) = parsem ms (r ∘ f) x := by
  induction ms with
  | nil => intro _ x hx; cases hx
  | cons p ms ih =>
    rintro ⟨hw, hinj⟩ x hx
    obtain ⟨hp, hw'⟩ := (windmill_cons _ _).mp hw
    have hinj' : ∀ a b, (a ∈ (p :: ms).map Prod.fst ∨ a ∈ (p :: ms).map Prod.snd) →
        (b ∈ (p :: ms).map Prod.fst ∨ b ∈ (p :: ms).map Prod.snd) → f a = f b → a = b := by
      intro a b ha hb
      exact hinj.2 a b (List.mem_append.mpr ha) (List.mem_append.mpr hb)
    have hp' : ¬ List.Mem (f p.1) ((ms.map (fun p => (f p.1, f p.2))).map Prod.fst) := by
      intro hm
      rw [List.map_map] at hm
      obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
      have := hinj' q.1 p.1 (Or.inl (List.mem_map_of_mem (List.mem_cons_of_mem _ hq)))
        (Or.inl (List.mem_map_of_mem List.mem_cons_self)) e
      exact hp (this ▸ List.mem_map_of_mem hq)
    rw [List.map_cons, parsem_cons _ _ _ _ hp', show p = (p.1, p.2) from rfl, parsem_cons _ _ _ _ hp]
    unfold UPDATE
    by_cases e : p.1 = x
    · rw [if_pos e, if_pos (by rw [e])]; rfl
    · have e' : f p.1 ≠ f x := fun h => e (hinj' _ _ (Or.inl (List.mem_map_of_mem List.mem_cons_self)) (Or.inl hx) h)
      rw [if_neg e, if_neg e']
      have hx' : List.Mem x (ms.map Prod.fst) := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm e
        · exact h
      refine ih ⟨hw', ⟨fun _ _ => trivial, ?_⟩⟩ x hx'
      intro a b ha hb
      apply hinj'
      · exact (List.mem_append.mp ha).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      · exact (List.mem_append.mp hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
/- HOL4: ∀l1 l2. seqsem (l1 ++ l2) = seqsem l2 o seqsem l1 -/
theorem seqsem_append {α β : Type} (l1 l2 : List (α × α)) :
    @seqsem α β (l1 ++ l2) = (@seqsem α β l2) ∘ (@seqsem α β l1) := by
  funext ρ x
  induction l1 generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    simp [seqsem, ih, Function.comp_def]
/- HOL4: ∀ms r. ¬MEM k (MAP FST ms) ⇒ seqsem ms r k = r k -/
theorem seqsem_move_unchanged {α β : Type} (ms : List (α × α)) (r : α → β) (k : α) :
    ¬ List.Mem k (ms.map Prod.fst) → seqsem ms r k = r k := by
  induction ms generalizing r with
  | nil => simp [seqsem]
  | cons p ps ih =>
    intro h
    have hne : k ≠ p.1 := by
      intro hk
      apply h
      exact hk ▸ List.mem_cons_self
    have htail : ¬ List.Mem k (ps.map Prod.fst) := by
      intro hm
      apply h
      exact List.mem_cons_of_mem _ hm
    simp [seqsem, ih (UPDATE p.1 (r p.2) r) htail, UPDATE, Ne.symm hne]
/- HOL4: sem (μ,[],[]) = parsem μ -/
theorem sem_init {α β : Type} (μ : List (α × α)) (ρ : α → β) : sem (μ, [], []) ρ = parsem μ ρ := by
  simp [sem, seqsem]
/- HOL4: sem ([],[],τ) = seqsem (REVERSE τ) -/
theorem sem_final {α β : Type} (τ : List (α × α)) (ρ : α → β) : sem ([], [], τ) ρ = seqsem τ.reverse ρ := by
  simp [sem, parsem_nil]
/- HOL4: p1 ≡ p2 ⇒ p2 ≡ p1 -/
theorem eqenv_sym {α β : Type} (p1 p2 : Option α → β) : eqenv p1 p2 → eqenv p2 p1 := by
  intro h r hr
  exact (h r hr).symm
/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ ⊢ s1 ⇒ (∀ρ. sem s1 ρ ≡ sem s2 ρ) -/
theorem step_sem {α β : Type} (s1 s2 : state α) : step s1 s2 → wf s1 → ∀ ρ : Option α → β, eqenv (sem s1 ρ) (sem s2 ρ) := by
  intro h
  cases h with
  | same r μ1 μ2 σ τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩ ρ z hz
    have hp : (μ1 ++ (r,r)::μ2 ++ σ).Perm ((r,r) :: (μ1 ++ μ2 ++ σ)) := by
      simp only [List.append_assoc, List.cons_append]
      exact List.perm_middle
    have hw := (List.Perm.nodup_iff (hp.map Prod.fst)).mp h1
    obtain ⟨hr, hw'⟩ := (windmill_cons _ _).mp hw
    simp only [sem]
    rw [Aux.M13PartI.parsem_perm' _ _ hp h1, parsem_cons _ _ _ _ hr]
    unfold UPDATE
    split
    · rename_i e
      subst e
      exact (parsem_untouched _ _ _ ⟨hw', hr⟩).symm
    · rfl
  | start d s μ1 μ2 τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩ ρ z hz
    simp only [sem]
    rw [Aux.M13PartI.parsem_perm' _ (μ1 ++ μ2 ++ [(d,s)]) _ h1]
    simp only [List.append_nil, List.append_assoc]
    exact List.Perm.append_left μ1 (List.perm_append_singleton _ μ2).symm
  | chain d r s μ1 μ2 σ τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩ ρ z hz
    simp only [sem]
    rw [Aux.M13PartI.parsem_perm' _ (μ1 ++ μ2 ++ (r,d)::(d,s)::σ) _ h1]
    simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left μ1 List.perm_middle.symm
  | temp d s μ σ τ =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩ ρ z hz
    rw [List.dropLast_concat] at h4
    simp only [sem]
    have hp : ∀ s', (μ ++ (σ ++ [(d,s')])).Perm ((d,s') :: (μ ++ σ)) := by
      intro s'
      rw [← List.append_assoc]
      exact List.perm_append_singleton _ _
    have hw := (List.Perm.nodup_iff ((hp s).map Prod.fst)).mp h1
    have h1' : ((μ ++ (σ ++ [(d,(none : Option α))])).map Prod.fst).Nodup := by simpa using h1
    obtain ⟨hd, hw'⟩ := (windmill_cons _ _).mp hw
    rw [Aux.M13PartI.parsem_perm' _ _ (hp s) h1, Aux.M13PartI.parsem_perm' _ _ (hp none) h1',
      parsem_cons _ _ _ _ hd, parsem_cons _ _ _ _ hd, List.reverse_cons, seqsem_append]
    have e : (seqsem [((none : Option α),s)] ∘ seqsem τ.reverse) ρ =
        UPDATE none (seqsem τ.reverse ρ s) (seqsem τ.reverse ρ) := by
      funext w; rfl
    rw [e]
    have hnz : (none : Option α) ≠ z := by
      intro e; subst e; simp at hz
    have hs : ∀ p ∈ μ ++ σ, (none : Option α) ≠ p.2 := by
      intro p hp e
      have : p.2.isSome := by
        rcases List.mem_append.mp hp with hp | hp
        · exact h3 p hp
        · exact h4 p hp
      rw [← e] at this
      simp at this
    have hc : parsem (μ ++ σ) (seqsem τ.reverse ρ) z =
        parsem (μ ++ σ) (UPDATE none (seqsem τ.reverse ρ s) (seqsem τ.reverse ρ)) z := by
      apply parsem_change_env
      constructor
      · intro _
        simp [UPDATE, hnz]
      · apply List.map_congr_left
        intro p hp
        simp [UPDATE, hs p hp]
    unfold UPDATE at hc ⊢
    rw [hc]
    simp
  | rotate d0 dn s0 sn μ σ τ hread hne =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩ ρ z hz
    have hw2 : windmill ((dn,sn) :: σ ++ [(d0,s0)]) :=
      h1.sublist (List.Sublist.map _ (List.sublist_append_right _ _))
    have hr := NoRead_path ((dn,sn) :: σ ++ [(d0,s0)]) ⟨h6, hw2, by simp, by
      rw [Aux.LAST_eq _ (by simp), List.getLast_concat]
      exact hne⟩
    have hp : (μ ++ ((dn,sn) :: σ ++ [(d0,s0)])).Perm ((dn,sn) :: (μ ++ (σ ++ [(d0,s0)]))) :=
      List.perm_middle
    have hr2 : NoRead (μ ++ (σ ++ [(d0,s0)])) dn := by
      intro hm
      rw [List.map_append] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hread hm
      · exact hr hm
    simp only [sem]
    rw [Aux.M13PartI.parsem_perm' _ _ hp h1, parsem_NoRead _ _ _ _ hr2, List.reverse_cons, seqsem_append]
    rfl
  | finish d s μ τ hread =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩ ρ z hz
    simp only [sem]
    rw [Aux.M13PartI.parsem_perm' _ _ (List.perm_append_singleton _ μ) h1, parsem_NoRead _ _ _ _ hread,
      List.reverse_cons, seqsem_append, List.append_nil]
    rfl
/- HOL4: ∀s1 s2. s1 ▷* s2 ∧ ⊢ s1 ⇒ (∀ρ. sem s1 ρ ≡ sem s2 ρ) -/
theorem steps_sem {α β : Type} (s1 s2 : state α) : RTC step s1 s2 ∧ wf s1 → ∀ ρ : Option α → β, eqenv (sem s1 ρ) (sem s2 ρ) := by
  rintro ⟨hrtc, hw⟩ ρ
  induction hrtc with
  | refl => intro r _; rfl
  | step x y z hxy hyz ih =>
    have hxy' := step_sem x y hxy hw ρ
    have hyz' := ih (wf_step x y hxy hw)
    intro r hr
    exact (hxy' r hr).trans (hyz' r hr)
/- HOL4: windmill μ ∧ EVERY IS_SOME (MAP FST μ) ∧ EVERY IS_SOME (MAP SND μ) ∧ (μ,[],[]) ▷* ([],[],τ) ⇒ ∀ρ. parsem μ ρ ≡ seqsem (REVERSE τ) ρ -/
theorem steps_correct {α β : Type} (μ : List (move α)) (τ : List (move α)) :
    windmill μ ∧ EVERY HOL.IS_SOME (μ.map Prod.fst) ∧ EVERY HOL.IS_SOME (μ.map Prod.snd) ∧ RTC step (μ, [], []) ([], [], τ) →
      ∀ ρ : Option α → β, eqenv (parsem μ ρ) (seqsem τ.reverse ρ) := by
  rintro ⟨hw, hf, hs, hrtc⟩ ρ
  have hsem := steps_sem (μ, [], []) ([], [], τ) ⟨hrtc, wf_init μ ⟨hw, hf, hs⟩⟩ ρ
  simp only [sem] at hsem
  simpa [parsem_nil, seqsem] using hsem
/- HOL4: ∀s1 s2. s1 ↪ s2 ⇒ ⊢ s1 ⇒ s1 ▷* s2 -/
theorem dstep_step {α : Type} (s1 s2 : state α) : dstep s1 s2 → wf s1 → RTC step s1 s2 := by
  have one : ∀ {a b : state α}, step a b → RTC step a b := fun h => RTC.step _ _ _ h (RTC.refl _)
  intro h
  cases h with
  | same r μ τ => intro _; exact one (step.same r [] μ [] τ)
  | start d s μ τ hne => intro _; exact one (step.start d s [] μ τ)
  | chain d r s μ1 μ2 σ τ hread =>
    intro _
    have := step.chain d r s μ1 μ2 σ τ
    simpa using one this
  | cycle d r s μ σ τ hread =>
    simp only [Aux.M13PartI.wf_iff]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hr : r ≠ none := by
      have := h5 (r,s) (by simp)
      intro e
      subst e
      simp at this
    exact RTC.step _ _ _ (step.temp d r μ ((r,s) :: σ) τ)
      (one (step.rotate d r none s μ σ ((none,r)::τ) hread hr))
  | rotate d0 dn s0 sn μ σ τ hread hne => intro _; exact one (step.rotate d0 dn s0 sn μ σ τ hread hne)
  | finish d s μ τ hread => intro _; exact one (step.finish d s μ τ hread)
/- HOL4: ∀s1 s2. s1 ↪* s2 ⇒ ⊢ s1 ⇒ s1 ▷* s2 -/
theorem dsteps_steps {α : Type} (s1 s2 : state α) : RTC dstep s1 s2 → wf s1 → RTC step s1 s2 := by
  intro hrtc hw
  have rtcTrans : ∀ {a b c : state α}, RTC step a b → RTC step b c → RTC step a c := by
    intro a b c hab hbc
    induction hab with
    | refl => exact hbc
    | step x y z hxy hyz ih => exact RTC.step _ _ _ hxy (ih hbc)
  induction hrtc with
  | refl => exact RTC.refl _
  | step x y z hxy hyz ih =>
    have hxy' := dstep_step x y hxy hw
    have hwy := wf_steps x y ⟨hw, hxy'⟩
    exact rtcTrans hxy' (ih hwy)
theorem _root_.Aux.M13PartI.splitAtPki_spec {β γ : Type} (Q : β → Prop) : ∀ (l : List β) (k : List β → List β → γ),
    ((∀ p ∈ l, ¬ Q p) ∧ HOL.splitAtPki (fun _ p => Q p) k l = k l []) ∨
      ∃ t1 rd t2, l = t1 ++ rd :: t2 ∧ Q rd ∧ (∀ p ∈ t1, ¬ Q p) ∧
        HOL.splitAtPki (fun _ p => Q p) k l = k t1 (rd :: t2)
  | [], k => Or.inl ⟨by simp, rfl⟩
  | h :: t, k => by
    by_cases hq : Q h
    · refine Or.inr ⟨[], h, t, rfl, hq, by simp, ?_⟩
      rw [HOL.splitAtPki, if_pos hq]
    · have e : HOL.splitAtPki (fun _ p => Q p) k (h :: t) =
          HOL.splitAtPki (fun _ p => Q p) (fun p s => k (h :: p) s) t := by
        rw [HOL.splitAtPki, if_neg hq]
        rfl
      rcases Aux.M13PartI.splitAtPki_spec Q t (fun p s => k (h :: p) s) with ⟨h1, h2⟩ | ⟨t1, rd, t2, h1, h2, h3, h4⟩
      · refine Or.inl ⟨?_, e.trans h2⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hq
        · exact h1 p hp
      · refine Or.inr ⟨h :: t1, rd, t2, by rw [h1]; rfl, h2, ?_, e.trans h4⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hq
        · exact h3 p hp

/- HOL4: (∀τ. s ≠ ([],[],τ)) ⇒ s ↪ fstep s -/
theorem fstep_dstep {α : Type} (s : state α) : (∀ τ, s ≠ ([], [], τ)) → dstep s (fstep s) := by
  intro h
  obtain ⟨μ, σ, τ⟩ := s
  cases σ with
  | nil =>
    cases μ with
    | nil => exact absurd rfl (h τ)
    | cons p t =>
      obtain ⟨d, s⟩ := p
      simp only [fstep]
      by_cases e : s = d
      · rw [if_pos e]; subst e; exact dstep.same s t τ
      · rw [if_neg e]; exact dstep.start d s t τ e
  | cons p b =>
    obtain ⟨d, s⟩ := p
    have nr : ∀ l : List (move α), (∀ p ∈ l, ¬ p.2 = d) → ¬ List.Mem d (l.map Prod.snd) := by
      intro l hl hm
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact hl p hp e
    have ef : ∀ st, fstep (μ, (d,s)::b, τ) = st ↔ HOL.splitAtPki (fun _ (p : move α) => p.2 = d) (fun t1 rt2 => match rt2 with
      | [] => if b = [] then (μ,[],(d,s)::τ) else
          match b.getLast? with
          | none => (μ,b,(d,s)::τ)
          | some (d'',s'') => if s'' = d then (μ,HOL.SNOC (d'',none) b.dropLast,(d,s)::(none,d)::τ) else (μ,b,(d,s)::τ)
      | rd::t2 => (t1++t2,rd::(d,s)::b,τ)) μ = st := by
      intro st
      cases μ <;> rfl
    rcases Aux.M13PartI.splitAtPki_spec (fun p : move α => p.2 = d) μ (fun t1 rt2 => match rt2 with
      | [] => if b = [] then (μ,[],(d,s)::τ) else
          match b.getLast? with
          | none => (μ,b,(d,s)::τ)
          | some (d'',s'') => if s'' = d then (μ,HOL.SNOC (d'',none) b.dropLast,(d,s)::(none,d)::τ) else (μ,b,(d,s)::τ)
      | rd::t2 => (t1++t2,rd::(d,s)::b,τ)) with ⟨h1, h2⟩ | ⟨t1, rd, t2, h1, h2, h3, h4⟩
    · rw [(ef _).mpr h2]
      simp only []
      rcases List.eq_nil_or_concat b with rfl | ⟨b', q, rfl⟩
      · rw [if_pos rfl]
        exact dstep.finish d s μ τ (nr μ h1)
      · obtain ⟨d'', s''⟩ := q
        rw [if_neg (by simp), List.concat_eq_append, List.getLast?_concat]
        simp only []
        by_cases e : s'' = d
        · rw [if_pos e, List.dropLast_concat, Aux.SNOC_eq]
          subst e
          exact dstep.cycle d'' s'' s μ b' τ (nr μ h1)
        · rw [if_neg e]
          exact dstep.rotate d'' d s'' s μ b' τ (nr μ h1) (fun h => e h.symm)
    · rw [(ef _).mpr h4]
      obtain ⟨r, d'⟩ := rd
      simp only at h2
      subst h2
      rw [h1]
      have := dstep.chain d' r s t1 t2 b τ (nr t1 h3)
      simpa using this
theorem _root_.Aux.M13PartI.dstep_measure {α : Type} {s s' : state α} (h : dstep s s') :
    2 * s'.1.length + s'.2.1.length < 2 * s.1.length + s.2.1.length := by
  cases h <;> simp <;> omega
theorem _root_.Aux.M13PartI.pmov_fuel_step {α : Type} (n : Nat) (s : state α) (h : ∀ τ, s ≠ ([], [], τ)) :
    pmov_fuel (n+1) s = pmov_fuel n (fstep s) := by
  obtain ⟨μ, σ, τ⟩ := s
  cases μ with
  | nil => cases σ with
    | nil => exact absurd rfl (h τ)
    | cons _ _ => rfl
  | cons _ _ => rfl
theorem _root_.Aux.M13PartI.pmov_fuel_final {α : Type} (n : Nat) (τ : List (move α)) :
    pmov_fuel n ([], [], τ) = ([], [], τ) := by
  cases n <;> rfl
theorem _root_.Aux.M13PartI.pmov_fuel_dsteps {α : Type} : ∀ (n : Nat) (s : state α),
    RTC dstep s (pmov_fuel n s)
  | 0, s => RTC.refl _
  | n+1, s => by
    by_cases h : ∃ τ, s = ([], [], τ)
    · obtain ⟨τ, rfl⟩ := h
      rw [Aux.M13PartI.pmov_fuel_final]
      exact RTC.refl _
    · have h' : ∀ τ, s ≠ ([], [], τ) := fun τ e => h ⟨τ, e⟩
      rw [Aux.M13PartI.pmov_fuel_step n s h']
      exact RTC.step _ _ _ (fstep_dstep s h') (Aux.M13PartI.pmov_fuel_dsteps n _)
theorem _root_.Aux.M13PartI.pmov_fuel_ends {α : Type} : ∀ (n : Nat) (s : state α),
    2 * s.1.length + s.2.1.length ≤ n → ∃ τ, pmov_fuel n s = ([], [], τ)
  | 0, ⟨μ, σ, τ⟩, h => by
    cases μ with
    | cons _ _ => simp only [List.length_cons] at h; omega
    | nil => cases σ with
      | cons _ _ => simp only [List.length_cons] at h; omega
      | nil => exact ⟨τ, rfl⟩
  | n+1, s, hn => by
    by_cases h : ∃ τ, s = ([], [], τ)
    · obtain ⟨τ, rfl⟩ := h
      exact ⟨τ, rfl⟩
    · have h' : ∀ τ, s ≠ ([], [], τ) := fun τ e => h ⟨τ, e⟩
      rw [Aux.M13PartI.pmov_fuel_step n s h']
      apply Aux.M13PartI.pmov_fuel_ends n
      have := Aux.M13PartI.dstep_measure (fstep_dstep s h')
      omega
/- HOL4: ∀s. s ↪* pmov s -/
theorem pmov_dsteps {α : Type} (s : state α) : RTC dstep s (pmov s) :=
  Aux.M13PartI.pmov_fuel_dsteps _ s
/- HOL4: ∀s. ∃τ. pmov s = ([],[],τ) -/
theorem pmov_final {α : Type} (s : state α) : ∃ τ, pmov s = ([], [], τ) :=
  Aux.M13PartI.pmov_fuel_ends _ s (Nat.le_succ _)
/-- The start state of `parmove` satisfies the hypotheses of `wf_init`. -/
theorem _root_.Aux.M13PartI.parmove_init {α : Type} (xs : List (α × α)) (h : windmill xs) :
    windmill (xs.map (fun p => (some p.1, some p.2))) ∧
      EVERY HOL.IS_SOME ((xs.map (fun p => (some p.1, some p.2))).map Prod.fst) ∧
      EVERY HOL.IS_SOME ((xs.map (fun p => (some p.1, some p.2))).map Prod.snd) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold windmill at h ⊢
    have e : (xs.map (fun p => (some p.1, some p.2))).map Prod.fst = (xs.map Prod.fst).map some := by
      simp [List.map_map, Function.comp_def]
    rw [e]
    exact List.Pairwise.map _ (fun a b hab e => hab (Option.some.inj e)) h
  · rw [Aux.EVERY_iff]
    intro x hx
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    trivial
  · rw [Aux.EVERY_iff]
    intro x hx
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    trivial
theorem _root_.Aux.M13PartI.parmove_wf {α : Type} (xs : List (α × α)) (h : windmill xs) :
    wf (xs.map (fun p => (some p.1, some p.2)), ([] : List (move α)), ([] : List (move α))) :=
  wf_init (β := move α) _ (Aux.M13PartI.parmove_init xs h)
theorem _root_.Aux.M13PartI.pmov_steps {α : Type} (p : state α) (h : wf p) : RTC step p (pmov p) :=
  dsteps_steps _ _ (pmov_dsteps p) h
theorem _root_.Aux.M13PartI.parmove_eq {α : Type} (xs : List (α × α)) :
    pmov (xs.map (fun p => (some p.1, some p.2)), [], []) = ([], [], (parmove xs).reverse) := by
  obtain ⟨τ, h⟩ := pmov_final (xs.map (fun p => (some p.1, some p.2)), [], [])
  unfold parmove
  rw [h, List.reverse_reverse]
/- HOL4: windmill xs ⇒ ∀ρ. seqsem (parmove xs) ρ ≡ parsem (MAP (\(x,y). (SOME x, SOME y)) xs) ρ -/
theorem parmove_correct {α β : Type} (xs : List (α × α)) :
    windmill xs → ∀ ρ : Option α → β, eqenv (seqsem (parmove xs) ρ) (parsem (xs.map (fun p => (some p.1, some p.2))) ρ) := by
  intro h ρ
  have h1 := Aux.M13PartI.pmov_steps _ (Aux.M13PartI.parmove_wf xs h)
  rw [Aux.M13PartI.parmove_eq] at h1
  obtain ⟨a, b, c⟩ := Aux.M13PartI.parmove_init xs h
  have h2 := steps_correct (β := β) _ _ ⟨a, b, c, h1⟩ ρ
  rw [List.reverse_reverse] at h2
  exact eqenv_sym _ _ h2
theorem _root_.Aux.M13PartI.dsteps_mem_fst {α : Type} (x : α) (s s' : state α) (h : RTC dstep s s') :
    some x ∈ (s'.1 ++ s'.2.1 ++ s'.2.2).map Prod.fst → some x ∈ (s.1 ++ s.2.1 ++ s.2.2).map Prod.fst := by
  induction h with
  | refl => exact id
  | step a b c hab hbc ih =>
    intro hx
    have := ih hx
    clear ih hbc hx
    cases hab <;> simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_or, reduceCtorEq] at this ⊢ <;> grind
theorem _root_.Aux.M13PartI.dsteps_mem_snd {α : Type} (x : α) (s s' : state α) (h : RTC dstep s s') :
    some x ∈ (s'.1 ++ s'.2.1 ++ s'.2.2).map Prod.snd → some x ∈ (s.1 ++ s.2.1 ++ s.2.2).map Prod.snd := by
  induction h with
  | refl => exact id
  | step a b c hab hbc ih =>
    intro hx
    have := ih hx
    clear ih hbc hx
    cases hab <;> simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_or, reduceCtorEq] at this ⊢ <;> grind
/- HOL4: ∀p x. MEM (SOME x) (MAP FST (SND(SND(pmov p)))) ⇒ MEM (SOME x) (MAP FST (FST p ++ FST(SND p) ++ SND(SND p))) -/
theorem MEM_MAP_FST_SND_SND_pmov {α : Type} (p : state α) (x : α) :
    List.Mem (some x) ((pmov p).2.2.map Prod.fst) →
      List.Mem (some x) ((p.1 ++ p.2.1 ++ p.2.2).map Prod.fst) := by
  intro h
  apply Aux.M13PartI.dsteps_mem_fst x _ _ (pmov_dsteps p)
  rw [List.map_append]
  exact List.mem_append_right _ h
/- HOL4: MEM (SOME x) (MAP FST (parmove mvs)) ⇒ MEM x (MAP FST mvs) -/
theorem MEM_MAP_FST_parmove {α : Type} (mvs : List (α × α)) (x : α) :
    List.Mem (some x) ((parmove mvs).map Prod.fst) → List.Mem x (mvs.map Prod.fst) := by
  intro h
  have := MEM_MAP_FST_SND_SND_pmov (mvs.map (fun p => (some p.1, some p.2)), [], []) x (by
    rw [Aux.M13PartI.parmove_eq, Aux.M13PartI.Mem_iff, List.map_reverse, List.mem_reverse]
    exact h)
  rw [Aux.M13PartI.Mem_iff] at this ⊢
  simpa using this
/- HOL4: ∀p x. MEM (SOME x) (MAP SND (SND(SND(pmov p)))) ⇒ MEM (SOME x) (MAP SND (FST p ++ FST(SND p) ++ SND(SND p))) -/
theorem MEM_MAP_SND_SND_SND_pmov {α : Type} (p : state α) (x : α) :
    List.Mem (some x) ((pmov p).2.2.map Prod.snd) →
      List.Mem (some x) ((p.1 ++ p.2.1 ++ p.2.2).map Prod.snd) := by
  intro h
  apply Aux.M13PartI.dsteps_mem_snd x _ _ (pmov_dsteps p)
  rw [List.map_append]
  exact List.mem_append_right _ h
/- HOL4: MEM (SOME x) (MAP SND (parmove mvs)) ⇒ MEM x (MAP SND mvs) -/
theorem MEM_MAP_SND_parmove {α : Type} (mvs : List (α × α)) (x : α) :
    List.Mem (some x) ((parmove mvs).map Prod.snd) → List.Mem x (mvs.map Prod.snd) := by
  intro h
  have := MEM_MAP_SND_SND_SND_pmov (mvs.map (fun p => (some p.1, some p.2)), [], []) x (by
    rw [Aux.M13PartI.parmove_eq, Aux.M13PartI.Mem_iff, List.map_reverse, List.mem_reverse]
    exact h)
  rw [Aux.M13PartI.Mem_iff] at this ⊢
  simpa using this
/- HOL4: ∀l1 l2. not_use_temp_before_assign (l1 ++ l2) ⇔ not_use_temp_before_assign l1 ∧ (EVERY IS_SOME (MAP FST l1) ⇒ not_use_temp_before_assign l2) -/
theorem not_use_temp_before_assign_append {α β : Type} (l1 l2 : List (Option α × Option β)) :
    not_use_temp_before_assign (l1 ++ l2) ↔ not_use_temp_before_assign l1 ∧ (EVERY HOL.IS_SOME (l1.map Prod.fst) → not_use_temp_before_assign l2) := by
  induction l1 with
  | nil => simp [not_use_temp_before_assign, HOL.EVERY]
  | cons p ps ih =>
    cases p with
    | mk d s =>
      cases d <;> cases s <;> simp [not_use_temp_before_assign, HOL.EVERY, HOL.IS_SOME, ih] <;> simp_all [HOL.IS_SOME]
/- HOL4: ∀l1 l2. not_use_temp_before_assign (l1 ++ l2) ⇒ not_use_temp_before_assign (l1 ++ [(SOME x,SOME y)] ++ l2) -/
theorem not_use_temp_before_assign_insert {α β : Type} (l1 l2 : List (Option α × Option β)) (x : α) (y : β) :
    not_use_temp_before_assign (l1 ++ l2) → not_use_temp_before_assign (l1 ++ [(some x, some y)] ++ l2) := by
  induction l1 with
  | nil => simp [not_use_temp_before_assign]
  | cons p ps ih =>
    cases p with
    | mk d s =>
      cases d <;> cases s <;> simp [not_use_temp_before_assign] at * <;> exact ih
theorem _root_.Aux.M13PartI.find_index_ge {γ : Type} (y : γ) : ∀ (l : List γ) (n i : Nat),
    find_index y l n = some i → n ≤ i
  | [], n, i, h => by simp [find_index] at h
  | x :: l, n, i, h => by
    unfold find_index at h
    split at h
    · have := Option.some.inj h; omega
    · have := Aux.M13PartI.find_index_ge y l (n+1) i h; omega
theorem _root_.Aux.M13PartI.not_use_temp_thm {α β : Type} : ∀ (ls : List (Option α × Option β)) (n : Nat),
    not_use_temp_before_assign ls ↔ ∀ i, find_index none (ls.map Prod.snd) n = some i →
      ∃ j, find_index none (ls.map Prod.fst) n = some j ∧ j < i
  | [], n => by simp [not_use_temp_before_assign, find_index]
  | (d, none) :: ls, n => by
    simp only [not_use_temp_before_assign, List.map_cons, false_iff]
    intro h
    obtain ⟨j, h1, h2⟩ := h n (by simp [find_index])
    have := Aux.M13PartI.find_index_ge _ _ _ _ h1
    omega
  | (none, some s) :: ls, n => by
    simp only [not_use_temp_before_assign, List.map_cons, true_iff]
    intro i h
    refine ⟨n, by simp [find_index], ?_⟩
    have h' : find_index none (ls.map Prod.snd) (n+1) = some i := by simpa [find_index] using h
    have := Aux.M13PartI.find_index_ge _ _ _ _ h'
    omega
  | (some d, some s) :: ls, n => by
    simp only [not_use_temp_before_assign, List.map_cons]
    rw [Aux.M13PartI.not_use_temp_thm ls (n+1)]
    simp [find_index]
/- HOL4: ∀ls. not_use_temp_before_assign ls = ∀i. find_index NONE (MAP SND ls) 0 = SOME i ⇒ ∃j. find_index NONE (MAP FST ls) 0 = SOME j ∧ j < i -/
theorem not_use_temp_before_assign_thm {α β : Type} (ls : List (Option α × Option β)) :
    not_use_temp_before_assign ls ↔ ∀ i, find_index none (ls.map Prod.snd) 0 = some i →
      ∃ j, find_index none (ls.map Prod.fst) 0 = some j ∧ j < i :=
  Aux.M13PartI.not_use_temp_thm ls 0
/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ ⊢ s1 ∧ not_use_temp_before_assign (...) ⇒ not_use_temp_before_assign (...) -/
theorem step_not_use_temp_before_assign {α : Type} (s1 s2 : state α) :
    step s1 s2 → wf s1 ∧ not_use_temp_before_assign ((s1.2.1 ++ s1.2.2).reverse) →
      not_use_temp_before_assign ((s2.2.1 ++ s2.2.2).reverse) := by
  intro h
  cases h with
  | same r μ1 μ2 σ τ => exact fun h => h.2
  | start d s μ1 μ2 τ =>
    rw [Aux.M13PartI.wf_iff]
    rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    obtain ⟨d', rfl⟩ := Option.isSome_iff_exists.mp (h2 (d,s) (by simp))
    obtain ⟨s', rfl⟩ := Option.isSome_iff_exists.mp (h3 (some d',s) (by simp))
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil] at h ⊢
    exact (not_use_temp_before_assign_append _ _).mpr ⟨h, fun _ => trivial⟩
  | chain d r s μ1 μ2 σ τ =>
    rw [Aux.M13PartI.wf_iff]
    rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    obtain ⟨d', rfl⟩ := Option.isSome_iff_exists.mp (h2 (r,d) (by simp))
    obtain ⟨s', rfl⟩ := Option.isSome_iff_exists.mp (h3 (some d',d) (by simp))
    have e : (((some d', some s') :: (some s', s) :: σ) ++ τ).reverse =
        (((some s', s) :: σ) ++ τ).reverse ++ [(some d', some s')] := by simp
    simp only [] at h ⊢
    rw [e]
    exact (not_use_temp_before_assign_append _ _).mpr ⟨h, fun _ => trivial⟩
  | temp d s μ σ τ =>
    rintro ⟨-, h⟩
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.cons_append] at h ⊢
    rw [not_use_temp_before_assign_append] at h ⊢
    refine ⟨h.1, fun he => ?_⟩
    have := h.2 he
    cases s with
    | none => cases d <;> exact this.elim
    | some s => trivial
  | rotate d0 dn s0 sn μ σ τ hread hne =>
    rw [Aux.M13PartI.wf_iff]
    rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩
    obtain ⟨d', rfl⟩ := Option.isSome_iff_exists.mp (h5 (dn,sn) (by simp))
    obtain ⟨s', rfl⟩ := Option.isSome_iff_exists.mp (h4 (some d',sn) (by
      rw [List.cons_append, List.dropLast_cons_of_ne_nil (by simp)]; simp))
    have e1 : ((((some d', some s') :: σ) ++ [(d0,s0)]) ++ τ).reverse =
        (τ.reverse ++ (σ ++ [(d0,s0)]).reverse) ++ [(some d', some s')] := by simp
    have e2 : ((σ ++ [(d0,s0)]) ++ ((some d', some s') :: τ)).reverse =
        τ.reverse ++ [(some d', some s')] ++ (σ ++ [(d0,s0)]).reverse := by simp
    simp only [] at h ⊢
    rw [e1] at h
    rw [e2]
    exact not_use_temp_before_assign_insert _ _ _ _ ((not_use_temp_before_assign_append _ _).mp h).1
  | finish d s μ τ hread => exact fun h => h.2
/- HOL4: ∀s1 s2. (λs1. ⊢ s1 ∧ not_use_temp_before_assign (...)) s1 ∧ s1 ▷* s2 ⇒ (λs1. ...) s2 -/
theorem steps_not_use_temp_before_assign {α : Type} (s1 s2 : state α) :
    (wf s1 ∧ not_use_temp_before_assign ((s1.2.1 ++ s1.2.2).reverse)) ∧ RTC step s1 s2 →
      wf s2 ∧ not_use_temp_before_assign ((s2.2.1 ++ s2.2.2).reverse) := by
  rintro ⟨⟨hw, hn⟩, hrtc⟩
  induction hrtc with
  | refl => exact ⟨hw, hn⟩
  | step x y z hxy hyz ih =>
    have hwy := wf_step x y hxy hw
    have hny := step_not_use_temp_before_assign x y hxy ⟨hw, hn⟩
    exact ih hwy hny
/- HOL4: ∀p i. ⊢ p ∧ not_use_temp_before_assign (...) ⇒ not_use_temp_before_assign (...) -/
theorem pmov_not_use_temp_before_assign {α : Type} (p : state α) (i : Nat) :
    wf p ∧ not_use_temp_before_assign ((p.2.1 ++ p.2.2).reverse) →
      not_use_temp_before_assign (((pmov p).2.1 ++ (pmov p).2.2).reverse) := by
  rintro ⟨hw, hn⟩
  exact (steps_not_use_temp_before_assign _ _ ⟨⟨hw, hn⟩, Aux.M13PartI.pmov_steps p hw⟩).2
/- HOL4: windmill mvs ⇒ case find_index ... -/
theorem parmove_not_use_temp_before_assign {α : Type} (mvs : List (α × α)) :
    windmill mvs → (match find_index none ((parmove mvs).map Prod.snd) 0 with
      | none => True
      | some i => match find_index none ((parmove mvs).map Prod.fst) 0 with
        | none => False
        | some j => ¬ i ≤ j) := by
  intro h
  have h1 := pmov_not_use_temp_before_assign (mvs.map (fun p => (some p.1, some p.2)), [], []) 0
    ⟨Aux.M13PartI.parmove_wf mvs h, trivial⟩
  rw [Aux.M13PartI.parmove_eq] at h1
  simp only [List.nil_append, List.reverse_reverse] at h1
  rw [not_use_temp_before_assign_thm] at h1
  split
  · trivial
  · rename_i i hi
    obtain ⟨j, h2, h3⟩ := h1 i hi
    rw [h2]
    simp only []
    omega
theorem _root_.Aux.M13PartI.distinct_iff {α : Type} (l : List (Option α)) :
    HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME l) ↔ (l.filter Option.isSome).Nodup := by
  rw [Aux.ALL_DISTINCT_iff, Aux.FILTER_eq]
  have : (fun x : Option α => decide (HOL.IS_SOME x)) = Option.isSome := by
    funext x
    cases x <;> simp [HOL.IS_SOME]
  rw [this]
/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ ALL_DISTINCT (FILTER IS_SOME (MAP FST (...s1))) ⇒ ALL_DISTINCT (FILTER IS_SOME (MAP FST (...s2))) -/
theorem ALL_DISTINCT_step {α : Type} (s1 s2 : state α) :
    step s1 s2 → HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME ((s1.1 ++ s1.2.1 ++ s1.2.2).map Prod.fst)) →
      HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME ((s2.1 ++ s2.2.1 ++ s2.2.2).map Prod.fst)) := by
  rw [Aux.M13PartI.distinct_iff, Aux.M13PartI.distinct_iff]
  have viaPerm : ∀ l1 l2 : List (move α), l1.Perm l2 → ((l1.map Prod.fst).filter Option.isSome).Nodup →
      ((l2.map Prod.fst).filter Option.isSome).Nodup := fun l1 l2 h =>
    (List.Perm.nodup_iff ((h.map Prod.fst).filter _)).mp
  intro h
  cases h with
  | same r μ1 μ2 σ τ =>
    intro h
    refine h.sublist (List.Sublist.filter _ (List.Sublist.map _ ?_))
    exact (((List.Sublist.refl μ1).append (List.sublist_cons_self _ μ2)).append (List.Sublist.refl σ)).append
      (List.Sublist.refl τ)
  | start d s μ1 μ2 τ =>
    apply viaPerm
    simp only [List.append_nil]
    apply List.Perm.append_right
    rw [List.append_assoc]
    exact List.Perm.append_left μ1 (List.perm_append_singleton _ μ2).symm
  | chain d r s μ1 μ2 σ τ =>
    apply viaPerm
    apply List.Perm.append_right
    simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left μ1 List.perm_middle.symm
  | temp d s μ σ τ =>
    intro h
    have e : ((μ ++ (σ ++ [(d,none)]) ++ (none,s) :: τ).map Prod.fst).filter Option.isSome =
        ((μ ++ (σ ++ [(d,s)]) ++ τ).map Prod.fst).filter Option.isSome := by
      simp [List.filter_cons]
    simp only [] at h ⊢
    rw [e]
    exact h
  | rotate d0 dn s0 sn μ σ τ hread hne =>
    apply viaPerm
    simp only [List.append_assoc]
    apply List.Perm.append_left μ
    have := (List.perm_middle (a := (dn,sn)) (l₁ := σ ++ [(d0,s0)]) (l₂ := τ)).symm
    simpa using this
  | finish d s μ τ hread =>
    apply viaPerm
    simp
/- HOL4: ∀s1 s2. ALL_DISTINCT ... s1 ∧ s1 ▷* s2 ⇒ ALL_DISTINCT ... s2 -/
theorem ALL_DISTINCT_steps {α : Type} (s1 s2 : state α) :
    HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME ((s1.1 ++ s1.2.1 ++ s1.2.2).map Prod.fst)) ∧ RTC step s1 s2 →
      HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME ((s2.1 ++ s2.2.1 ++ s2.2.2).map Prod.fst)) := by
  rintro ⟨hd, hrtc⟩
  induction hrtc with
  | refl => exact hd
  | step x y z hxy hyz ih => exact ih (ALL_DISTINCT_step x y hxy hd)
/- HOL4: ∀p. ⊢p ∧ ALL_DISTINCT (...) ⇒ ALL_DISTINCT (...) -/
theorem ALL_DISTINCT_pmov {α : Type} (p : state α) :
    wf p ∧ HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME ((p.1 ++ p.2.1 ++ p.2.2).map Prod.fst)) →
      HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME (((pmov p).1 ++ (pmov p).2.1 ++ (pmov p).2.2).map Prod.fst)) := by
  rintro ⟨hw, h⟩
  exact ALL_DISTINCT_steps _ _ ⟨h, Aux.M13PartI.pmov_steps p hw⟩
/- HOL4: ALL_DISTINCT (MAP FST mvs) ⇒ ALL_DISTINCT (FILTER IS_SOME (MAP FST (parmove mvs))) -/
theorem ALL_DISTINCT_parmove {α : Type} (mvs : List (α × α)) :
    HOL.ALL_DISTINCT (mvs.map Prod.fst) → HOL.ALL_DISTINCT (HOL.FILTER HOL.IS_SOME ((parmove mvs).map Prod.fst)) := by
  intro h
  have hw : windmill mvs := (Aux.ALL_DISTINCT_iff _).mp h
  have h1 := ALL_DISTINCT_pmov (mvs.map (fun p => (some p.1, some p.2)), [], [])
    ⟨Aux.M13PartI.parmove_wf mvs hw, by
      rw [Aux.M13PartI.distinct_iff]
      simp only [List.append_nil]
      exact (Aux.M13PartI.parmove_init mvs hw).1.sublist List.filter_sublist⟩
  rw [Aux.M13PartI.parmove_eq] at h1
  rw [Aux.M13PartI.distinct_iff] at h1 ⊢
  simp only [List.nil_append, List.map_reverse, List.filter_reverse] at h1
  exact (List.reverse_perm _).nodup_iff.mp h1
/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ ∀x. (∃y. MEM (x,y) (state_to_list s1) ∧ x ≠ y) ⇒ ∃y. MEM (x,y) (state_to_list s2) ∧ x ≠ y -/
theorem step_preserves_moves {α : Type} (s1 s2 : state α) :
    step s1 s2 → ∀ x, (∃ y, List.Mem (x,y) (state_to_list s1) ∧ x ≠ y) → ∃ y, List.Mem (x,y) (state_to_list s2) ∧ x ≠ y := by
  rintro h x ⟨y, hm, hne⟩
  rw [Aux.M13PartI.Mem_iff] at hm
  simp only [Aux.M13PartI.Mem_iff]
  cases h with
  | temp d s μ σ τ =>
    simp only [state_to_list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm ⊢
    by_cases hd : x = d ∧ y = s
    · obtain ⟨rfl, rfl⟩ := hd
      cases x with
      | none => exact ⟨y, by simp, hne⟩
      | some x => exact ⟨none, by simp, by simp⟩
    · exact ⟨y, by grind, hne⟩
  | _ =>
    refine ⟨y, ?_, hne⟩
    simp only [state_to_list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm ⊢
    grind
/- HOL4: ∀s1 s2. (λs1. ∃y. MEM (x,y) (state_to_list s1) ∧ x ≠ y) s1 ∧ s1 ▷* s2 ⇒ ... -/
theorem steps_preserves_moves {α : Type} (s1 s2 : state α) (x : Option α) :
    (∃ y, List.Mem (x,y) (state_to_list s1) ∧ x ≠ y) ∧ RTC step s1 s2 → ∃ y, List.Mem (x,y) (state_to_list s2) ∧ x ≠ y := by
  rintro ⟨hm, hrtc⟩
  induction hrtc with
  | refl => exact hm
  | step a b c hab hbc ih => exact ih (step_preserves_moves a b hab x hm)
/- HOL4: ∀p. ⊢p ∧ MEM (x,y) (state_to_list p) ∧ x ≠ y ⇒ MEM x (MAP FST (state_to_list (pmov p))) -/
theorem pmov_preserves_moves {α : Type} (p : state α) (x y : Option α) :
    wf p ∧ List.Mem (x,y) (state_to_list p) ∧ x ≠ y → List.Mem x ((state_to_list (pmov p)).map Prod.fst) := by
  rintro ⟨hw, hm, hne⟩
  obtain ⟨z, h1, _⟩ := steps_preserves_moves p (pmov p) x ⟨⟨y, hm, hne⟩, Aux.M13PartI.pmov_steps p hw⟩
  exact List.mem_map_of_mem (f := Prod.fst) h1
/- HOL4: windmill moves ∧ MEM (x,y) moves ∧ x ≠ y ⇒ MEM (SOME x) (MAP FST (parmove moves)) -/
theorem parmove_preserves_moves {α : Type} (moves : List (α × α)) (x y : α) :
    windmill moves ∧ List.Mem (x,y) moves ∧ x ≠ y → List.Mem (some x) ((parmove moves).map Prod.fst) := by
  rintro ⟨hw, hm, hne⟩
  have h := pmov_preserves_moves (moves.map (fun p => (some p.1, some p.2)), [], []) (some x) (some y)
    ⟨Aux.M13PartI.parmove_wf moves hw, by
      rw [Aux.M13PartI.Mem_iff] at hm ⊢
      simp only [state_to_list, List.append_nil]
      exact List.mem_map.mpr ⟨(x,y), hm, rfl⟩, fun e => hne (Option.some.inj e)⟩
  rw [Aux.M13PartI.parmove_eq, Aux.M13PartI.Mem_iff] at h
  rw [Aux.M13PartI.Mem_iff]
  simpa [state_to_list] using h
theorem _root_.Aux.M13PartI.inj_on_state_iff {α β : Type} (f : Option α → Option β) (p : state α) :
    inj_on_state f p ↔ (∀ x y, (∃ q ∈ state_to_list p, x = q.1 ∨ x = q.2) → (∃ q ∈ state_to_list p, y = q.1 ∨ y = q.2) →
      f x = f y → x = y) ∧ (∀ x, f x = none ↔ x = none) := by
  have e : ∀ x, List.Mem x ((state_to_list p).map Prod.fst ++ (state_to_list p).map Prod.snd) ↔
      ∃ q ∈ state_to_list p, x = q.1 ∨ x = q.2 := by
    intro x
    rw [Aux.M13PartI.Mem_iff, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩)
      · exact ⟨q, h, Or.inl rfl⟩
      · exact ⟨q, h, Or.inr rfl⟩
    · rintro ⟨q, h, rfl | rfl⟩
      · exact Or.inl ⟨q, h, rfl⟩
      · exact Or.inr ⟨q, h, rfl⟩
  unfold inj_on_state
  simp only [e]
theorem _root_.Aux.M13PartI.inj_on_state_mono {α β : Type} (f : Option α → Option β) (p p' : state α)
    (hs : ∀ q ∈ state_to_list p', (q.1 = none ∨ ∃ r ∈ state_to_list p, q.1 = r.1 ∨ q.1 = r.2) ∧
      (q.2 = none ∨ ∃ r ∈ state_to_list p, q.2 = r.1 ∨ q.2 = r.2)) :
    inj_on_state f p → inj_on_state f p' := by
  rw [Aux.M13PartI.inj_on_state_iff, Aux.M13PartI.inj_on_state_iff]
  rintro ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  have k : ∀ x, (∃ q ∈ state_to_list p', x = q.1 ∨ x = q.2) →
      x = none ∨ ∃ r ∈ state_to_list p, x = r.1 ∨ x = r.2 := by
    rintro x ⟨q, hq, rfl | rfl⟩
    · exact (hs q hq).1
    · exact (hs q hq).2
  intro x y hx hy he
  rcases k x hx with rfl | hx
  · have := (h2 none).mpr rfl
    rw [this] at he
    exact ((h2 y).mp he.symm).symm
  · rcases k y hy with rfl | hy
    · have := (h2 none).mpr rfl
      rw [this] at he
      exact (h2 x).mp he
    · exact h1 x y hx hy he
/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ inj_on_state f s1 ⇒ inj_on_state f s2 -/
theorem step_inj_on_state {α β : Type} (f : Option α → Option β) (s1 s2 : state α) :
    step s1 s2 → inj_on_state f s1 → inj_on_state f s2 := by
  intro h
  apply Aux.M13PartI.inj_on_state_mono
  intro q hq
  have triv : q ∈ state_to_list s1 → (q.1 = none ∨ ∃ r ∈ state_to_list s1, q.1 = r.1 ∨ q.1 = r.2) ∧
      (q.2 = none ∨ ∃ r ∈ state_to_list s1, q.2 = r.1 ∨ q.2 = r.2) := fun h =>
    ⟨Or.inr ⟨q, h, Or.inl rfl⟩, Or.inr ⟨q, h, Or.inr rfl⟩⟩
  cases h with
  | temp d s μ σ τ =>
    have hds : (d,s) ∈ state_to_list (μ, σ ++ [(d,s)], τ) := by simp [state_to_list]
    by_cases h1 : q = (d,none)
    · subst h1
      exact ⟨Or.inr ⟨(d,s), hds, Or.inl rfl⟩, Or.inl rfl⟩
    · by_cases h2 : q = (none,s)
      · subst h2
        exact ⟨Or.inl rfl, Or.inr ⟨(d,s), hds, Or.inr rfl⟩⟩
      · apply triv
        simp only [state_to_list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        grind
  | _ =>
    apply triv
    simp only [state_to_list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    grind
/- HOL4: ∀s1 s2. inj_on_state f s1 ∧ s1 ▷* s2 ⇒ inj_on_state f s2 -/
theorem steps_inj_on_state {α β : Type} (f : Option α → Option β) (s1 s2 : state α) :
    inj_on_state f s1 ∧ RTC step s1 s2 → inj_on_state f s2 := by
  rintro ⟨hi, hrtc⟩
  induction hrtc with
  | refl => exact hi
  | step a b c hab hbc ih => exact ih (step_inj_on_state f a b hab hi)
/- HOL4: ∀s1 s2. s1 ▷ s2 ⇒ inj_on_state f s1 ⇒ map_state f s1 ▷ map_state f s2 -/
theorem step_MAP_INJ {α β : Type} (f : Option α → Option β) (s1 s2 : state α) :
    step s1 s2 → inj_on_state f s1 → step (map_state f s1) (map_state f s2) := by
  rw [Aux.M13PartI.inj_on_state_iff]
  rintro h ⟨h1, h2⟩
  have hn : f none = none := (h2 none).mpr rfl
  have nr : ∀ (μ : List (move α)) (d : Option α), (∀ p ∈ μ, p ∈ state_to_list s1) →
      (∃ q ∈ state_to_list s1, d = q.1 ∨ d = q.2) → NoRead μ d →
      NoRead (μ.map (fun x => (f x.1, f x.2))) (f d) := by
    intro μ d hμ hd hr hm
    rw [List.map_map] at hm
    obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
    have := h1 p.2 d ⟨p, hμ p hp, Or.inr rfl⟩ hd e
    exact hr (this ▸ List.mem_map_of_mem hp)
  cases h with
  | same r μ1 μ2 σ τ =>
    simp only [map_state, List.map_append, List.map_cons]
    exact step.same _ _ _ _ _
  | start d s μ1 μ2 τ =>
    simp only [map_state, List.map_append, List.map_cons, List.map_nil]
    exact step.start _ _ _ _ _
  | chain d r s μ1 μ2 σ τ =>
    simp only [map_state, List.map_append, List.map_cons]
    exact step.chain _ _ _ _ _ _ _
  | temp d s μ σ τ =>
    simp only [map_state, List.map_append, List.map_cons, List.map_nil, hn]
    exact step.temp _ _ _ _ _
  | rotate d0 dn s0 sn μ σ τ hread hne =>
    have m1 : (dn,sn) ∈ state_to_list (μ, (dn,sn) :: σ ++ [(d0,s0)], τ) := by simp [state_to_list]
    have m2 : (d0,s0) ∈ state_to_list (μ, (dn,sn) :: σ ++ [(d0,s0)], τ) := by simp [state_to_list]
    have hr := nr μ dn (fun p hp => by simp [state_to_list, hp]) ⟨_, m1, Or.inl rfl⟩ hread
    have hne' : f dn ≠ f s0 := fun e => hne (h1 _ _ ⟨_, m1, Or.inl rfl⟩ ⟨_, m2, Or.inr rfl⟩ e)
    simp only [map_state, List.map_append, List.map_cons, List.map_nil]
    exact step.rotate _ _ _ _ _ _ _ hr hne'
  | finish d s μ τ hread =>
    have m1 : (d,s) ∈ state_to_list (μ, [(d,s)], τ) := by simp [state_to_list]
    have hr := nr μ d (fun p hp => by simp [state_to_list, hp]) ⟨_, m1, Or.inl rfl⟩ hread
    simp only [map_state, List.map_cons, List.map_nil]
    exact step.finish _ _ _ _ hr
/- HOL4: ∀s1 s2. s1 ▷* s2 ⇒ inj_on_state f s1 ⇒ map_state f s1 ▷* map_state f s2 -/
theorem steps_MAP_INJ {α β : Type} (f : Option α → Option β) (s1 s2 : state α) :
    RTC step s1 s2 → inj_on_state f s1 → RTC step (map_state f s1) (map_state f s2) := by
  intro hrtc hi
  induction hrtc with
  | refl => exact RTC.refl _
  | step a b c hab hbc ih =>
    exact RTC.step _ _ _ (step_MAP_INJ f a b hab hi) (ih (step_inj_on_state f a b hab hi))
theorem _root_.Aux.M13PartI.splitAtPki_map {γ δ ε ζ : Type} (m : γ → δ) (g : ε → ζ) (P : γ → Prop) (Q : δ → Prop)
    (k : List γ → List γ → ε) (k' : List δ → List δ → ζ) :
    ∀ (l : List γ) (a : List γ → List γ), (∀ p ∈ l, Q (m p) ↔ P p) →
      ∀ a' : List δ → List δ, (∀ t1 t2, k' (a' (t1.map m)) (t2.map m) = g (k (a t1) t2)) →
      HOL.splitAtPki (fun _ p => Q p) (fun p s => k' (a' p) s) (l.map m) =
        g (HOL.splitAtPki (fun _ p => P p) (fun p s => k (a p) s) l)
  | [], a, _, a', hk => hk [] []
  | h :: t, a, hq, a', hk => by
    rw [List.map_cons, HOL.splitAtPki, HOL.splitAtPki]
    by_cases hp : P h
    · rw [if_pos hp, if_pos ((hq h List.mem_cons_self).mpr hp)]
      exact hk [] (h :: t)
    · rw [if_neg hp, if_neg (fun h' => hp ((hq h List.mem_cons_self).mp h'))]
      exact Aux.M13PartI.splitAtPki_map m g P Q k k' t (fun p => a (h :: p))
        (fun p hp => hq p (List.mem_cons_of_mem _ hp)) (fun p => a' (m h :: p)) (fun t1 t2 => hk (h :: t1) t2)
theorem _root_.Aux.M13PartI.splitAtPki_map' {γ δ ε ζ : Type} (m : γ → δ) (g : ε → ζ) (P : γ → Prop) (Q : δ → Prop)
    (k : List γ → List γ → ε) (k' : List δ → List δ → ζ) (l : List γ) (hq : ∀ p ∈ l, Q (m p) ↔ P p)
    (hk : ∀ t1 t2, k' (t1.map m) (t2.map m) = g (k t1 t2)) :
    HOL.splitAtPki (fun _ p => Q p) k' (l.map m) = g (HOL.splitAtPki (fun _ p => P p) k l) :=
  Aux.M13PartI.splitAtPki_map m g P Q k k' l id hq id hk
/- HOL4: ∀p. inj_on_state f p ⇒ fstep (map_state f p) = map_state f (fstep p) -/
theorem fstep_MAP_INJ {α β : Type} (f : Option α → Option β) (p : state α) :
    inj_on_state f p → fstep (map_state f p) = map_state f (fstep p) := by
  rw [Aux.M13PartI.inj_on_state_iff]
  rintro ⟨h1, h2⟩
  have hn : f none = none := (h2 none).mpr rfl
  obtain ⟨μ, σ, τ⟩ := p
  cases σ with
  | nil =>
    cases μ with
    | nil => rfl
    | cons p t =>
      obtain ⟨d, s⟩ := p
      have m1 : (d,s) ∈ state_to_list ((d,s) :: t, ([] : List (move α)), τ) := by simp [state_to_list]
      simp only [map_state, List.map_cons, List.map_nil, fstep]
      by_cases e : s = d
      · rw [if_pos e, if_pos (by rw [e])]; rfl
      · rw [if_neg e, if_neg (fun e' => e (h1 _ _ ⟨_, m1, Or.inr rfl⟩ ⟨_, m1, Or.inl rfl⟩ e'))]; rfl
  | cons p b =>
    obtain ⟨d, s⟩ := p
    have m1 : (d,s) ∈ state_to_list (μ, (d,s) :: b, τ) := by simp [state_to_list]
    have ef : ∀ {γ : Type} (μ : List (move γ)) d s b τ, fstep (μ, (d,s)::b, τ) = HOL.splitAtPki (fun _ (p : move γ) => p.2 = d) (fun t1 rt2 => match rt2 with
      | [] => if b = [] then (μ,[],(d,s)::τ) else
          match b.getLast? with
          | none => (μ,b,(d,s)::τ)
          | some (d'',s'') => if s'' = d then (μ,HOL.SNOC (d'',none) b.dropLast,(d,s)::(none,d)::τ) else (μ,b,(d,s)::τ)
      | rd::t2 => (t1++t2,rd::(d,s)::b,τ)) μ := by
      intro γ μ d s b τ
      cases μ <;> rfl
    rw [show map_state f (μ, (d,s)::b, τ) = (μ.map (fun x => (f x.1, f x.2)),
      (f d, f s) :: b.map (fun x => (f x.1, f x.2)), τ.map (fun x => (f x.1, f x.2))) from rfl, ef, ef]
    refine Aux.M13PartI.splitAtPki_map' (fun x : move α => (f x.1, f x.2)) (map_state f) (fun p => p.2 = d)
      (fun p => p.2 = f d) _ _ μ ?_ ?_
    · intro p hp
      constructor
      · exact h1 _ _ ⟨p, by simp [state_to_list, hp], Or.inr rfl⟩ ⟨_, m1, Or.inl rfl⟩
      · intro e; simp only [e]
    · intro t1 t2
      cases t2 with
      | cons rd t2 => simp [map_state]
      | nil =>
        simp only [List.map_nil]
        rcases List.eq_nil_or_concat b with rfl | ⟨b', q, rfl⟩
        · simp [map_state]
        · obtain ⟨d'', s''⟩ := q
          have m2 : (d'',s'') ∈ state_to_list (μ, (d,s) :: b'.concat (d'',s''), τ) := by simp [state_to_list]
          rw [if_neg (by simp), if_neg (by simp)]
          simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
            List.getLast?_concat, List.dropLast_concat, Aux.SNOC_eq]
          by_cases e : s'' = d
          · rw [if_pos e, if_pos (by rw [e])]
            simp [map_state, hn]
          · rw [if_neg e, if_neg (fun e' => e (h1 _ _ ⟨_, m2, Or.inr rfl⟩ ⟨_, m1, Or.inl rfl⟩ e'))]
            simp [map_state]
theorem _root_.Aux.M13PartI.pmov_fuel_MAP_INJ {α β : Type} (f : Option α → Option β) : ∀ (n : Nat) (p : state α),
    wf p ∧ inj_on_state f p → pmov_fuel n (map_state f p) = map_state f (pmov_fuel n p)
  | 0, p, _ => rfl
  | n+1, p, ⟨hw, hi⟩ => by
    by_cases h : ∃ τ, p = ([], [], τ)
    · obtain ⟨τ, rfl⟩ := h
      rfl
    · have h' : ∀ τ, p ≠ ([], [], τ) := fun τ e => h ⟨τ, e⟩
      have h'' : ∀ τ, map_state f p ≠ ([], [], τ) := by
        intro τ e
        obtain ⟨μ, σ, τ'⟩ := p
        simp only [map_state, Prod.mk.injEq, List.map_eq_nil_iff] at e
        obtain ⟨rfl, rfl, _⟩ := e
        exact h ⟨_, rfl⟩
      rw [Aux.M13PartI.pmov_fuel_step n _ h', Aux.M13PartI.pmov_fuel_step n _ h'', fstep_MAP_INJ f p hi]
      have hs := dstep_step _ _ (fstep_dstep p h') hw
      exact Aux.M13PartI.pmov_fuel_MAP_INJ f n _ ⟨wf_steps _ _ ⟨hw, hs⟩, steps_inj_on_state f _ _ ⟨hi, hs⟩⟩
/- HOL4: ∀p. ⊢ p ∧ inj_on_state f p ⇒ pmov (map_state f p) = map_state f (pmov p) -/
theorem pmov_MAP_INJ {α β : Type} (f : Option α → Option β) (p : state α) :
    wf p ∧ inj_on_state f p → pmov (map_state f p) = map_state f (pmov p) := by
  intro h
  have := Aux.M13PartI.pmov_fuel_MAP_INJ f (2 * p.1.length + p.2.1.length + 1) p h
  unfold pmov
  rw [← this]
  simp [map_state]
/- HOL4: (let ls1 = MAP FST ls ++ MAP SND ls in (∀x y. MEM x ls1 ∧ MEM y ls1 ∧ f x = f y ⇒ x = y)) ∧ windmill ls ⇒ parmove (MAP (f ## f) ls) = MAP (OPTION_MAP f ## OPTION_MAP f) (parmove ls) -/
theorem parmove_MAP_INJ {α β : Type} (f : α → β) (ls : List (α × α)) :
    (∀ x y, List.Mem x (ls.map Prod.fst ++ ls.map Prod.snd) ∧ List.Mem y (ls.map Prod.fst ++ ls.map Prod.snd) ∧ f x = f y → x = y) ∧ windmill ls →
      parmove (ls.map (fun p => (f p.1, f p.2))) = (parmove ls).map (fun p => (Option.map f p.1, Option.map f p.2)) := by
  rintro ⟨hi, hw⟩
  have hi' : inj_on_state (Option.map f) (ls.map (fun p => (some p.1, some p.2)), [], []) := by
    rw [Aux.M13PartI.inj_on_state_iff]
    refine ⟨?_, fun x => by cases x <;> simp⟩
    have k : ∀ x, (∃ q ∈ state_to_list (ls.map (fun p => (some p.1, some p.2)), ([] : List (move α)), ([] : List (move α))),
        x = q.1 ∨ x = q.2) → ∃ y, x = some y ∧ List.Mem y (ls.map Prod.fst ++ ls.map Prod.snd) := by
      rintro x ⟨q, hq, hx⟩
      simp only [state_to_list, List.append_nil] at hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rcases hx with rfl | rfl
      · exact ⟨p.1, rfl, List.mem_append_left _ (List.mem_map_of_mem hp)⟩
      · exact ⟨p.2, rfl, List.mem_append_right _ (List.mem_map_of_mem hp)⟩
    intro x y hx hy e
    obtain ⟨x', rfl, hx'⟩ := k x hx
    obtain ⟨y', rfl, hy'⟩ := k y hy
    simp only [Option.map_some, Option.some.injEq] at e
    rw [hi x' y' ⟨hx', hy', e⟩]
  have h := pmov_MAP_INJ (Option.map f) _ ⟨Aux.M13PartI.parmove_wf ls hw, hi'⟩
  rw [Aux.M13PartI.parmove_eq] at h
  have e : map_state (Option.map f) (ls.map (fun p => (some p.1, some p.2)), [], []) =
      ((ls.map (fun p => (f p.1, f p.2))).map (fun p => (some p.1, some p.2)), [], []) := by
    simp [map_state, Function.comp_def]
  rw [e, Aux.M13PartI.parmove_eq] at h
  have h3 := congrArg (fun s => s.2.2.reverse) h
  simpa [map_state] using h3

end parmove
