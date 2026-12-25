import CakeML.Candle.Overloading.Syntax.HolSyntaxRenaming
import CakeML.Candle.Overloading.Syntax.HolSyntaxExtra
import CakeML.Prelude.Toto
import CakeML.Characteristic.CfDiv
import CakeML.Aux.M15PartD.Renaming

noncomputable section
open Classical
namespace holSyntaxRenamingTyvar
open HOL mlstring holSyntaxRenaming overloading_holSyntax

/- HOL4: Definition rename_bij_def:
  rename_bij s =
    (set (MAP FST s) = set (MAP SND s)
    ∧ EVERY (UNCURRY $<>) s
    ∧ ALL_DISTINCT (MAP SND s)) -/
def rename_bij {α : Type} (s : List (α × α)) :=
  LIST_TO_SET (s.map Prod.fst) = LIST_TO_SET (s.map Prod.snd) ∧
  EVERY (fun p => p.1 ≠ p.2) s ∧ ALL_DISTINCT (s.map Prod.snd)

/- HOL4: Definition var_renaming_def:
  var_renaming s =
    (rename_bij s ∧ EVERY (λ(x,y). ∃a. y = Tyvar a) s) -/
def var_renaming (s : List (type × type)) :=
  rename_bij s ∧ EVERY (fun p => ∃ a, p.2 = Tyvar a) s

namespace Aux
open _root_.Aux _root_.Aux.M5PartC _root_.Aux.M6PartB
variable {α : Type}

-- A nonempty lazy list has an entry at this index. If the length is
-- NONE, every index works, independently of the value of THE NONE.
theorem endpoint_exists (l : llist α) (head : LNTH 0 l ≠ none) :
    LNTH (THE (LLENGTH l) - 1) l ≠ none := by
  by_cases fin : LFINITE l
  · have ex : ∃ n, llength_rel l n := by
      clear head
      induction fin with
      | nil => exact ⟨0, .nil⟩
      | cons a t _ ih =>
        obtain ⟨n,hn⟩ := ih
        exact ⟨n+1, .cons a _ _ hn⟩
    have valid {xs : llist α} {n : Nat} (h : llength_rel xs n) :
        LNTH 0 xs ≠ none → LNTH (n-1) xs ≠ none := by
      clear head
      induction h with
      | nil => exact id
      | cons a n t ht ih =>
        intro _
        cases ht with
        | nil => simp [nthHead]
        | cons => exact (nthCons _ _ _).symm ▸ ih (by simp [nthHead])
    rw [LLENGTH, if_pos fin, THE]
    exact valid (Classical.epsilon_spec ex) head
  · suffices ∀ n, LNTH n l ≠ none from this _
    clear head
    intro n
    induction n generalizing l with
    | zero =>
      rcases splitLL l with rfl | ⟨a,t,rfl⟩
      · exact absurd .nil fin
      · simp [nthHead]
    | succ n ih =>
      rcases splitLL l with rfl | ⟨a,t,rfl⟩
      · exact absurd .nil fin
      · rw [nthCons]
        exact ih t (fun h => fin (.cons a _ h))

theorem endpoint_mem [Nonempty α] (s : List (α × α)) (a : α)
    (ha : a ∈ s.map Prod.fst) :
    let l := LUNFOLD (fun x => OPTION_MAP (fun y => (y,y)) (ALOOKUP s x)) a
    THE (LNTH (THE (LLENGTH l) - 1) l) ∈ s.map Prod.snd := by
  let f := fun x => OPTION_MAP (fun y => (y,y)) (ALOOKUP s x)
  have head : LNTH 0 (LUNFOLD f a) ≠ none := by
    rw [unfoldStep]
    unfold f
    cases h : ALOOKUP s a with
    | none => exact absurd ha ((ALOOKUP_none_iff _ _).mp h)
    | some => simp [OPTION_MAP, nthHead]
  have hit (n : Nat) (x : α) (h : LNTH n (LUNFOLD f x) ≠ none) :
      THE (LNTH n (LUNFOLD f x)) ∈ s.map Prod.snd := by
    induction n generalizing x with
    | _ =>
      rw [unfoldStep] at h ⊢
      cases e : ALOOKUP s x with
      | none => simp [f, e, OPTION_MAP, nthRep, nilRep] at h
      | some y =>
        simp only [f, e, OPTION_MAP] at h ⊢
        first
        | rw [nthHead, THE]
          exact List.mem_map.mpr ⟨(x,y), ALOOKUP_some_mem s x y e, rfl⟩
        | rw [nthCons] at h ⊢
          solve_by_elim
  exact hit _ a (endpoint_exists _ head)

theorem missing_head [Nonempty α] {xs ys : List α} (nd : xs.Nodup)
    (len : ys.length = xs.length) (ne : LIST_TO_SET ys ≠ LIST_TO_SET xs) :
    HD (FILTER (fun x => x ∉ ys) xs) ∈ FILTER (fun x => x ∉ ys) xs := by
  cases h : FILTER (fun x => x ∉ ys) xs with
  | cons => simp [HD]
  | nil =>
    exfalso
    apply ne
    have sub : ∀ x ∈ xs, x ∈ ys := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      have m : x ∈ FILTER (fun x => x ∉ ys) xs := by simp [FILTER_eq, hx, hn]
      simp [h] at m
    have eq := perm_of_nodup_subset_length nd sub (Nat.le_of_eq len)
    exact funext fun x => propext eq.symm.mem_iff

theorem missing_lt {xs ys : List α} {a b : α} (nd : xs.Nodup)
    (ha : a ∈ FILTER (fun x => x ∉ ys) xs) (hb : b ∈ ys) :
    (FILTER (fun x => x ∉ ys ++ [a]) (xs ++ [b])).length <
      (FILTER (fun x => x ∉ ys) xs).length := by
  rw [FILTER_eq] at ha ⊢
  rw [FILTER_eq, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, List.mem_append, hb, true_or,
    not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.append_nil]
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one, ← List.length_cons (a := a)]
  apply length_le_of_nodup_subset
  · exact List.nodup_cons.mpr ⟨by simp, nd.filter _⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ha
    · simp at hm
      simp [hm]

end Aux

set_option wf.preprocess false in
/- HOL4: Definition ALOOKUP_bij_def:
  ALOOKUP_bij s =
    if ~ALL_DISTINCT (MAP SND s)
      \/ ~ALL_DISTINCT (MAP FST s)
      \/ EXISTS (UNCURRY $=) s
    then []
    else if set (MAP SND s) = set (MAP FST s)
    then s
    else
      let f = LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s)) ;
        a = HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s))
      in
        ALOOKUP_bij (SNOC (THE (LNTH (PRE (THE (LLENGTH (f a)))) (f a)),a) s) -/
def ALOOKUP_bij {α : Type} [Nonempty α] (s : List (α × α)) : List (α × α) :=
  let ys := s.map Prod.snd
  let xs := s.map Prod.fst
  if ok : ¬ ALL_DISTINCT ys ∨ ¬ ALL_DISTINCT xs ∨ EXISTS (fun p => p.1 = p.2) s then []
  else if ne : LIST_TO_SET ys = LIST_TO_SET xs then s
  else
    let a := HD (FILTER (fun x => x ∉ ys) xs)
    let l := LUNFOLD (fun x => OPTION_MAP (fun y => (y,y)) (ALOOKUP s x)) a
    ALOOKUP_bij (SNOC (THE (LNTH (THE (LLENGTH l) - 1) l), a) s)
termination_by (FILTER (fun x => x ∉ s.map Prod.snd) (s.map Prod.fst)).length
decreasing_by
  have nd := (_root_.Aux.ALL_DISTINCT_iff xs).mp (not_not.mp (fun bad => ok (.inr (.inl bad))))
  have ha := Aux.missing_head (ys := ys) nd (by simp [ys, xs]) ne
  rw [_root_.Aux.SNOC_eq, List.map_append, List.map_append]
  apply Aux.missing_lt nd ha
  apply Aux.endpoint_mem
  rw [_root_.Aux.FILTER_eq] at ha ⊢
  exact (List.mem_filter.mp ha).1

/- HOL4: Definition renaming_compute_def:
  renaming_compute s = EVERY (λ(y,x). case x of
    | Tyvar a => (
      case (ALOOKUP (MAP SWAP s) (Tyvar a)) of
      | SOME (Tyvar b) => T
      | NONE => T
      | _ => F
    ) | _ => T) s -/
def renaming_compute (s : List (type × type)) :=
  EVERY (fun p => match p.2 with
    | Tyvar a => match ALOOKUP (s.map SWAP) (Tyvar a) with
      | some (Tyvar _) | none => True
      | _ => False
    | _ => True) s

/- HOL4: Definition renaming_def:
  renaming s = !x pfx sfx.
    MAP SND s = pfx ++ [Tyvar x] ++ sfx /\ ~MEM (Tyvar x) pfx
    ==> ?a. ALOOKUP (MAP SWAP s) (Tyvar x) = SOME (Tyvar a) -/
def «renaming» (s : List (type × type)) :=
  ∀ x pfx sfx, s.map Prod.snd = pfx ++ [Tyvar x] ++ sfx ∧ Tyvar x ∉ pfx →
    ∃ a, ALOOKUP (s.map SWAP) (Tyvar x) = some (Tyvar a)

/- HOL4: Definition ren_def:
  ren rs cs =
    MAP (Tyvar ## Tyvar) (rename_apart_by #"A" rs cs) -/
def ren (rs cs : List mlstring) :=
  (rename_apart_by (CHR 65) rs cs).map (Prod.map Tyvar Tyvar)

/- HOL4: Definition renn_def:
  renn r c =
    ren r c ++ MAP SWAP (ren r c) -/
def renn (r c : List mlstring) := ren r c ++ (ren r c).map SWAP

open holSyntaxLib overloading_holSyntaxExtra

/- HOL4: !x s. MEM x (MAP SWAP s) = MEM (SWAP x) s -/
theorem MEM_MAP_SWAP' {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (x : α × β) (s : List (β × α)), MEM x (MAP SWAP s) ↔ MEM (SWAP x) s := by
  intro x s
  rcases x with ⟨a, b⟩
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨⟨c,d⟩, hp, he⟩
    change (d,c) = (a,b) at he
    cases he
    exact hp
  · intro h
    exact List.mem_map.mpr ⟨(b,a), h, by rfl⟩

/- HOL4: !x s. MEM (SWAP x) (MAP SWAP s) = MEM x s -/
theorem MEM_MAP_SWAP {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (x : α × β) (s : List (α × β)), MEM (SWAP x) (MAP SWAP s) ↔ MEM x s := by
  intro x s
  rcases x with ⟨a, b⟩
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨⟨c,d⟩, hp, he⟩
    change (d,c) = (b,a) at he
    cases he
    exact hp
  · intro h
    exact List.mem_map.mpr ⟨(a,b), h, by rfl⟩

/- HOL4: !s. EVERY (λx. MEM (SWAP x) s) s ⇔  set (MAP SWAP s) = set s -/
theorem EVERY_MEM_SWAP_eq {α : Type} [Nonempty α] :
    ∀ s : List (α × α), EVERY (fun x => MEM (SWAP x) s) s ↔
      LIST_TO_SET (MAP SWAP s) = LIST_TO_SET s := by
  intro s
  constructor
  · intro h
    apply _root_.Aux.set_ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simpa using (_root_.Aux.EVERY_iff _ _).mp h y hy
    · intro hx
      have hsx : SWAP x ∈ s := (_root_.Aux.EVERY_iff _ _).mp h x hx
      exact List.mem_map.mpr ⟨SWAP x, hsx, by simp [SWAP]⟩
  · intro h
    apply (_root_.Aux.EVERY_iff _ _).mpr
    intro x hx
    have hx' : x ∈ LIST_TO_SET (MAP SWAP s) := h ▸ hx
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx'
    rcases x with ⟨xa, xb⟩
    rcases y with ⟨ya, yb⟩
    simp [SWAP] at he
    rcases he with ⟨he1, he2⟩
    subst ya
    subst yb
    exact hy

/- HOL4: !x. SWAP x = x ⇔  FST x = SND x -/
theorem SWAP_EQ_FST_SND {α : Type} [Nonempty α] :
    ∀ x : α × α, SWAP x = x ↔ x.1 = x.2 := by
  intro ⟨a,b⟩
  change (b,a) = (a,b) ↔ a = b
  constructor
  · intro h
    have hh := congrArg Prod.fst h
    exact hh.symm
  · intro h
    cases h
    rfl

/- HOL4: SWAP = λ(x,y). (y,x) -/
theorem SWAP_eq {α β : Type} [Nonempty α] [Nonempty β] :
    (@SWAP α β) = fun (x, y) => (y, x) := by rfl

/- HOL4: !f xs ys. INVOL f ==> (MAP f xs = ys) = (xs = MAP f ys) -/
theorem MAP_INVOL {α : Type} [Nonempty α] :
    ∀ (f : α → α) (xs ys : List α), INVOL f → (MAP f xs = ys ↔ xs = MAP f ys) := by
  intro f xs
  induction xs with
  | nil =>
    intro ys hf
    cases ys <;> simp [MAP]
  | cons x xs ih =>
    intro ys hf
    cases ys with
    | nil => simp [MAP]
    | cons y ys =>
      constructor
      · intro h
        injection h with hxy hxs
        have hxfy : x = f y := by
          calc
            x = f (f x) := (congrFun hf x).symm
            _ = f y := congrArg f hxy
        have ht := (ih ys hf).mp hxs
        cases hxfy
        cases ht
        rfl
      · intro h
        injection h with hxy hxs
        have hfyx : f x = y := by
          calc
            f x = f (f y) := congrArg f hxy
            _ = y := congrFun hf y
        have ht := (ih ys hf).mpr hxs
        cases hfyx
        cases ht
        rfl

/- HOL4: SWAP o SWAP = I -/
theorem SWAP_SWAP_INVOL {α β : Type} [Nonempty α] [Nonempty β] :
    SWAP ∘ (@SWAP α β) = I := by
  funext x
  cases x
  rfl

/- HOL4: !a b c d x y.
    a ++ [x] ++ b = c ++ [y] ++ d
    ∧ ¬MEM (SND x) (MAP SND a) ∧ ¬MEM (SND y) (MAP SND c)
    ∧ SND x = SND y
    ==> a = c -/
theorem MEM_APPEND_SND_lemma {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (a b c d : List (α × β)) (x y : α × β),
      a ++ [x] ++ b = c ++ [y] ++ d ∧
      ¬ MEM x.2 (MAP Prod.snd a) ∧ ¬ MEM y.2 (MAP Prod.snd c) ∧ x.2 = y.2 →
      a = c := by
  intro a b c d x y h
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => rfl
      | cons z c =>
          rcases h with ⟨he,hx,hy,hxy⟩
          simp only [List.nil_append, List.cons_append] at he
          have hz := (List.cons.inj he).1
          subst z
          exact False.elim (hy (by simpa [hxy]))
  | cons z a ih =>
      cases c with
      | nil =>
          rcases h with ⟨he,hx,hy,hxy⟩
          simp only [List.nil_append, List.cons_append] at he
          have hz := (List.cons.inj he).1
          subst z
          exact False.elim (hx (by simpa [hxy]))
      | cons w c =>
          rcases h with ⟨he,hx,hy,hxy⟩
          simp only [List.cons_append] at he
          have hzw := (List.cons.inj he).1
          subst w
          apply congrArg (List.cons z)
          apply ih c
          exact ⟨(List.cons.inj he).2, (fun m => hx (by simp [m])),
            (fun m => hy (by simp [m])), hxy⟩

/- HOL4: !a b c d x y.
    a ++ [x] ++ b = c ++ [y] ++ d
    ∧ ¬MEM (FST x) (MAP FST a) ∧ ¬MEM (FST y) (MAP FST c)
    ∧ FST x = FST y
    ==> a = c -/
theorem MEM_APPEND_FST_lemma {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (a b c d : List (α × β)) (x y : α × β),
      a ++ [x] ++ b = c ++ [y] ++ d ∧
      ¬ MEM x.1 (MAP Prod.fst a) ∧ ¬ MEM y.1 (MAP Prod.fst c) ∧ x.1 = y.1 →
      a = c := by
  intro a b c d x y h
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => rfl
      | cons z c =>
          rcases h with ⟨he,hx,hy,hxy⟩
          simp only [List.nil_append, List.cons_append] at he
          have hz := (List.cons.inj he).1
          subst z
          exact False.elim (hy (by simpa [hxy]))
  | cons z a ih =>
      cases c with
      | nil =>
          rcases h with ⟨he,hx,hy,hxy⟩
          simp only [List.nil_append, List.cons_append] at he
          have hz := (List.cons.inj he).1
          subst z
          exact False.elim (hx (by simpa [hxy]))
      | cons w c =>
          rcases h with ⟨he,hx,hy,hxy⟩
          simp only [List.cons_append] at he
          have hzw := (List.cons.inj he).1
          subst w
          apply congrArg (List.cons z)
          apply ih c
          exact ⟨(List.cons.inj he).2, (fun m => hx (by simp [m])),
            (fun m => hy (by simp [m])), hxy⟩

/- HOL4: !s x y. (ALOOKUP s x = SOME y)
  = ?pfx sfx. s = pfx ++ [(x,y)] ++ sfx /\ ~MEM x (MAP FST pfx) -/
theorem ALOOKUP_MEM_eq {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (s : List (α × β)) (x : α) (y : β), ALOOKUP s x = some y ↔
      ∃ pfx sfx, s = pfx ++ [(x,y)] ++ sfx ∧ ¬ MEM x (MAP Prod.fst pfx) := by
  intro s x y
  induction s with
  | nil => simp [ALOOKUP]
  | cons p s ih =>
      rcases p with ⟨a,b⟩
      constructor
      · intro h
        by_cases hax : a = x
        · subst a
          have hby : b = y := by simpa [ALOOKUP] using h
          subst y
          exact ⟨[], s, by simp, by simp⟩
        · have hs : ALOOKUP s x = some y := by simpa [ALOOKUP, hax] using h
          obtain ⟨pfx, sfx, he, hp⟩ := ih.mp hs
          exact ⟨(a,b) :: pfx, sfx, by simp [he], by simp [hp, Ne.symm hax]⟩
      · rintro ⟨pfx, sfx, he, hp⟩
        have hn : ALOOKUP pfx x = none :=
          (_root_.Aux.ALOOKUP_none_iff pfx x).2 (by simpa [MAP] using hp)
        rw [he, _root_.Aux.ALOOKUP_append, _root_.Aux.ALOOKUP_append, hn]
        simp [ALOOKUP]

/- HOL4: !f g xs x v. (!x y. f x = f y ==> x = y) /\ (!x y. g x = g y ==> x = y)
   ==> (ALOOKUP (MAP (f ## g) xs) (f x) = SOME (g v))
     = (ALOOKUP xs x = SOME v) -/
theorem MEM_ALOOKUP_INJ {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] :
    ∀ (f : α → γ) (g : β → δ) (xs : List (α × β)) (x : α) (v : β),
      (∀ x y, f x = f y → x = y) ∧ (∀ x y, g x = g y → x = y) →
      (ALOOKUP (MAP (PAIR_MAP f g) xs) (f x) = some (g v) ↔ ALOOKUP xs x = some v) := by
  intro f g xs x v hinj
  induction xs with
  | nil => simp [ALOOKUP, MAP]
  | cons p xs ih =>
      rcases p with ⟨a,b⟩
      simp only [MAP, List.map_cons, PAIR_MAP, ALOOKUP]
      by_cases h : a = x
      · subst a
        simp only [if_pos rfl]
        constructor
        · intro e
          have : g b = g v := Option.some.inj e
          exact congrArg some (hinj.2 b v this)
        · intro e
          have : b = v := Option.some.inj e
          simp [this]
      · have hf : f a ≠ f x := by
          intro e
          exact h (hinj.1 a x e)
        simp only [if_neg h, if_neg hf]
        exact ih

/- HOL4: !s x. MEM x (MAP FST s) ==>
  ?pfx sfx q. s = pfx ++ [(x,q)] ++ sfx /\ ~MEM x (MAP FST pfx) -/
theorem MEM_SPLIT_APPEND_FST_first {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (s : List (α × β)) (x : α), MEM x (MAP Prod.fst s) →
      ∃ pfx sfx q, s = pfx ++ [(x,q)] ++ sfx ∧ ¬ MEM x (MAP Prod.fst pfx) := by
  intro s x
  induction s with
  | nil => simp [MAP, MEM]
  | cons p s ih =>
      rcases p with ⟨a,b⟩
      intro h
      simp only [MAP, List.map_cons, MEM, List.mem_cons] at h
      by_cases hxa : x = a
      · subst a
        exact ⟨[], s, b, by simp, by simp⟩
      · have htail : MEM x (MAP Prod.fst s) := h.resolve_left hxa
        obtain ⟨pfx, sfx, q, hs, hp⟩ := ih htail
        have hneq : x ≠ a := hxa
        exact ⟨(a,b) :: pfx, sfx, q, by simp [hs], by simp [hp, hneq]⟩

/- HOL4: !l x. MEM (Tyvar x) (MAP Tyvar l) = MEM x l -/
theorem MEM_Tyvar_MAP_Tyvar :
    ∀ l x, MEM (Tyvar x) (MAP Tyvar l) ↔ MEM x l := by
  intro l x
  induction l with
  | nil => simp [MEM, MAP]
  | cons a l ih => simp [MEM, MAP, ih]

/- HOL4: !f l1 l2.  (!x y. f x = f y ==> x = y) ==>
  NULL (list_inter (MAP f l1) (MAP f l2)) = NULL (list_inter l1 l2) -/
theorem NULL_list_inter_INJ {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (f : α → β) (l1 l2 : List α), (∀ x y, f x = f y → x = y) →
      (NULL (misc.list_inter (MAP f l1) (MAP f l2)) ↔ NULL (misc.list_inter l1 l2)) := by
  intro f l1 l2 hf
  simp [_root_.Aux.M14PartA.null_inter_iff, MEM, MAP] <;> grind

/- HOL4: !l1 l2. NULL (list_inter (MAP Tyvar l1) (MAP Tyvar l2)) = NULL (list_inter l1 l2) -/
theorem NULL_list_inter_MAP_Tyvar :
    ∀ l1 l2, NULL (misc.list_inter (MAP Tyvar l1) (MAP Tyvar l2)) ↔
      NULL (misc.list_inter l1 l2) := by
  intro l1 l2
  apply NULL_list_inter_INJ Tyvar l1 l2
  intro x y h
  cases h
  rfl

/- HOL4: !l. list_subset l l -/
theorem list_subset_id {α : Type} [Nonempty α] :
    ∀ l : List α, misc.list_subset l l := by
  intro l
  induction l with
  | nil => simp [misc.list_subset, EVERY]
  | cons x l ih =>
    simp only [misc.list_subset, EVERY, MEM]
    constructor
    · simp
    · apply (_root_.Aux.EVERY_iff _ _).mpr
      intro z hz
      simpa [MEM] using (Or.inr ((_root_.Aux.EVERY_iff _ _).mp ih z hz) : z = x ∨ MEM z l)

/- HOL4: !a b. MAP Tyvar (list_complement a b) = (list_complement (MAP Tyvar a) (MAP Tyvar b)) -/
theorem list_complement_MAP_Tyvar :
    ∀ a b, MAP Tyvar (list_complement a b) = list_complement (MAP Tyvar a) (MAP Tyvar b) := by
  intro a b
  exact _root_.Aux.M15PartD.compl_map_inj Tyvar (fun _ _ => _root_.Aux.M15PartD.tyvar_inj) a b

/- HOL4: !a b. MAP Tyvar (LIST_INSERT a b) = (LIST_INSERT (Tyvar a) (MAP Tyvar b)) -/
theorem LIST_INSERT_MAP_Tyvar :
    ∀ a b, MAP Tyvar (LIST_INSERT a b) = LIST_INSERT (Tyvar a) (MAP Tyvar b) := by
  intro a b
  by_cases h : MEM a b
  · simp [LIST_INSERT, MAP, h]
  · simp [LIST_INSERT, MAP, h]

/- HOL4: !a b. MAP Tyvar (LIST_UNION a b) = LIST_UNION (MAP Tyvar a) (MAP Tyvar b) -/
theorem LIST_UNION_MAP_Tyvar :
    ∀ a b, MAP Tyvar (LIST_UNION a b) = LIST_UNION (MAP Tyvar a) (MAP Tyvar b) := by
  intro a b
  induction a with
  | nil => rfl
  | cons x a ih =>
    change MAP Tyvar (LIST_INSERT x (LIST_UNION a b)) =
      LIST_INSERT (Tyvar x) (LIST_UNION (MAP Tyvar a) (MAP Tyvar b))
    rw [LIST_INSERT_MAP_Tyvar, ih]

/- HOL4: !a b c. NULL (list_inter a (LIST_UNION b c))
  = (NULL (list_inter a b) /\ NULL (list_inter a c)) -/
theorem list_inter_LIST_UNION_NULL {α : Type} [Nonempty α] :
    ∀ a b c : List α, NULL (misc.list_inter a (LIST_UNION b c)) ↔
      NULL (misc.list_inter a b) ∧ NULL (misc.list_inter a c) := by
  intro a b c
  rw [_root_.Aux.M14PartA.null_inter_iff, _root_.Aux.M14PartA.null_inter_iff,
    _root_.Aux.M14PartA.null_inter_iff]
  have mem_union (x : α) : MEM x (LIST_UNION b c) ↔ MEM x b ∨ MEM x c := by
    have h := congrFun (holSyntaxLib.MEM_LIST_UNION b c) x
    simpa [LIST_TO_SET, UNION, MEM] using h
  constructor
  · intro h
    constructor
    · intro x hx hb
      exact h x hx ((mem_union x).mpr (.inl hb))
    · intro x hx hc
      exact h x hx ((mem_union x).mpr (.inr hc))
  · rintro ⟨h1,h2⟩ x hx hu
    rcases (mem_union x).mp hu with hb | hc
    · exact h1 x hx hb
    · exact h2 x hx hc

/- HOL4: !x a b. MEM x (LIST_UNION a b) = (MEM x a \/ MEM x b) -/
theorem MEM_LIST_UNION {α : Type} [Nonempty α] :
    ∀ (x : α) (a b : List α), MEM x (LIST_UNION a b) ↔ MEM x a ∨ MEM x b := by
  intro x a b
  have h := congrFun (holSyntaxLib.MEM_LIST_UNION a b) x
  simpa [LIST_TO_SET, UNION, MEM] using h

/- HOL4: !s t. ((s:'a -> bool) ∪ (t DIFF s)) = (s ∪ t) -/
theorem UNION_DIFF_EQ {α : Type} [Nonempty α] :
    ∀ s t : set α, UNION s (DIFF t s) = UNION s t := by
  intro s t
  funext x
  by_cases h : s x <;> simp [UNION, DIFF, h]

/- HOL4: ∀ls. CARD (set ls) = LENGTH ls ⇔ ALL_DISTINCT ls -/
theorem CARD_LIST_TO_SET_ALL_DISTINCT_eq {α : Type} [Nonempty α] :
    ∀ ls : List α, CARD (LIST_TO_SET ls) = LENGTH ls ↔ ALL_DISTINCT ls := by
  open _root_.Aux.M15PartD in
  intro ls
  rw [ad, _root_.Aux.CARD_eq (LIST_TO_SET ls) (nub ls) (nodup_nub ls) (fun x => mem_nub.symm)]
  constructor
  · exact nodup_of_length_nub ls
  · intro h
    exact (_root_.Aux.perm_of_nodup_subset_length h (fun x hx => mem_nub.mpr hx)
      (length_nub_le ls)).length_eq.symm

/- HOL4: !A B. ALL_DISTINCT A
  ∧ LENGTH A = LENGTH B
  ∧ set A = set B
  ⇒ ALL_DISTINCT B -/
theorem ALL_DISTINCT_set_eq {α : Type} [Nonempty α] :
    ∀ A B : List α, ALL_DISTINCT A ∧ LENGTH A = LENGTH B ∧ LIST_TO_SET A = LIST_TO_SET B →
      ALL_DISTINCT B := by
  intro A B h
  rw [_root_.Aux.ALL_DISTINCT_iff] at h ⊢
  have hs : ∀ x ∈ A, x ∈ B := by
    intro x hx
    have hx' : x ∈ LIST_TO_SET A := hx
    rw [h.2.2] at hx'
    exact hx'
  have hp := _root_.Aux.perm_of_nodup_subset_length h.1 hs (Nat.le_of_eq h.2.1.symm)
  exact hp.nodup h.1

/- HOL4: !s. rename_bij s⇒ ALL_DISTINCT (MAP FST s) -/
theorem rename_bij_ALL_DISTINCT_FST {α : Type} [Nonempty α] :
    ∀ s : List (α × α), rename_bij s → ALL_DISTINCT (MAP Prod.fst s) := by
  intro s h
  apply ALL_DISTINCT_set_eq (MAP Prod.snd s) (MAP Prod.fst s)
  refine ⟨h.2.2, ?_, h.1.symm⟩
  simp [LENGTH]

/- HOL4: !s. rename_bij s ⇒ rename_bij (MAP SWAP s) -/
theorem rename_bij_SWAP_IMP {α : Type} [Nonempty α] :
    ∀ s : List (α × α), rename_bij s → rename_bij (MAP SWAP s) := by
  intro s h
  have hfst : ALL_DISTINCT (MAP Prod.fst s) := rename_bij_ALL_DISTINCT_FST s h
  have hsnd : ALL_DISTINCT (MAP Prod.snd (MAP SWAP s)) := by
    simpa [MAP, SWAP] using hfst
  refine ⟨?_, ?_, hsnd⟩
  · simpa [MAP, SWAP] using h.1.symm
  · apply (_root_.Aux.EVERY_iff _ _).mpr
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    simpa [SWAP] using Ne.symm ((_root_.Aux.EVERY_iff _ _).mp h.2.1 x hx)

/- HOL4: (∀s. rename_bij s ⇒ set (MAP FST s) = set (MAP SND s)) ∧ (∀s. rename_bij s ⇒ EVERY (λ(x,y). x ≠ y) s) ∧
  ∀s. rename_bij s ⇒ ALL_DISTINCT (MAP SND s) -/
theorem rename_bij_def_imps {α : Type} [Nonempty α] :
    (∀ s : List (α × α), rename_bij s →
      LIST_TO_SET (MAP Prod.fst s) = LIST_TO_SET (MAP Prod.snd s)) ∧
    (∀ s : List (α × α), rename_bij s → EVERY (fun p => p.1 ≠ p.2) s) ∧
    (∀ s : List (α × α), rename_bij s → ALL_DISTINCT (MAP Prod.snd s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s h; exact h.1
  · intro s h; exact h.2.1
  · intro s h; exact h.2.2

/- HOL4: !s x. MEM x s ∧ rename_bij s
  ⇒ REV_ASSOCD (SND x) s (SND x) = FST x -/
theorem rename_bij_MEM_REV_ASSOCD {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (x : α × α), MEM x s ∧ rename_bij s → REV_ASSOCD x.2 s x.2 = x.1 := by
  open _root_.Aux.M15PartD in
  rintro s ⟨a, b⟩ ⟨m, h⟩
  exact ra_mem (ad.mp h.2.2) m _

/- HOL4: !s. rename_bij s ⇒
  !y. ¬MEM y (MAP SND s) ⇔ REV_ASSOCD y s y = y -/
theorem rename_bij_NOT_MEM_REV_ASSOCD {α : Type} [Nonempty α] :
    ∀ s : List (α × α), rename_bij s →
      ∀ y, ¬ MEM y (MAP Prod.snd s) ↔ REV_ASSOCD y s y = y := by
  open _root_.Aux.M15PartD in
  intro s h y
  constructor
  · exact fun n => ra_not n _
  · intro e m
    obtain ⟨a, ha⟩ := mem_snd.mp m
    rw [ra_mem (ad.mp h.2.2) ha] at e
    exact (ev.mp h.2.1 _ ha) e

/- HOL4: !s t. rename_bij s ⇒
  REV_ASSOCD (REV_ASSOCD t s t) (MAP SWAP s) (REV_ASSOCD t s t) = t -/
theorem rename_bij_SWAP_id {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (t : α), rename_bij s →
      REV_ASSOCD (REV_ASSOCD t s t) (MAP SWAP s) (REV_ASSOCD t s t) = t := by
  open _root_.Aux.M15PartD in
  intro s t h
  have n2 : ((MAP SWAP s).map Prod.snd).Nodup := by
    rw [snd_swap]; exact ad.mp (rename_bij_ALL_DISTINCT_FST s h)
  by_cases m : t ∈ s.map Prod.snd
  · obtain ⟨a, ha⟩ := mem_snd.mp m
    rw [ra_mem (ad.mp h.2.2) ha]
    exact ra_mem n2 (mem_swap.mpr ha) _
  · rw [ra_not m]
    exact ra_not (by rw [snd_swap]; exact fun k => m ((set_mem h.1 t).mp k)) _

/- HOL4: !s t. rename_bij s ⇒
  REV_ASSOCD (REV_ASSOCD t (MAP SWAP s) t) s (REV_ASSOCD t (MAP SWAP s) t) = t -/
theorem rename_bij_SWAP_id' {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (t : α), rename_bij s →
      REV_ASSOCD (REV_ASSOCD t (MAP SWAP s) t) s (REV_ASSOCD t (MAP SWAP s) t) = t := by
  intro s t h
  have k := rename_bij_SWAP_id (MAP SWAP s) t (rename_bij_SWAP_IMP s h)
  rw [_root_.Aux.M15PartD.swap_swap] at k
  exact k

/- HOL4: !s x x'. rename_bij s
  /\ REV_ASSOCD x s x = REV_ASSOCD x' s x'
  /\ MEM x (MAP SND s)
  ==> x = x' -/
theorem rename_bij_inj_MEM {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (x x' : α), rename_bij s ∧
      REV_ASSOCD x s x = REV_ASSOCD x' s x' ∧ MEM x (MAP Prod.snd s) → x = x' := by
  rintro s x x' ⟨h, e, _⟩
  have a := rename_bij_SWAP_id s x h
  rw [e] at a
  exact a.symm.trans (rename_bij_SWAP_id s x' h)

/- HOL4: !s x x'. rename_bij s
  /\ REV_ASSOCD x s x = REV_ASSOCD x' s x'
  /\ ~MEM x' (MAP SND s)
  ==> x = x' -/
theorem rename_bij_inj_NOT_MEM {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (x x' : α), rename_bij s ∧
      REV_ASSOCD x s x = REV_ASSOCD x' s x' ∧ ¬ MEM x' (MAP Prod.snd s) → x = x' := by
  rintro s x x' ⟨h, e, _⟩
  have a := rename_bij_SWAP_id s x h
  rw [e] at a
  exact a.symm.trans (rename_bij_SWAP_id s x' h)

/- HOL4: !s x x'. rename_bij s
  /\ REV_ASSOCD x s x = REV_ASSOCD x' s x'
  ==> x = x' -/
theorem rename_bij_inj {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (x x' : α), rename_bij s ∧
      REV_ASSOCD x s x = REV_ASSOCD x' s x' → x = x' := by
  rintro s x x' ⟨h, e⟩
  have a := rename_bij_SWAP_id s x h
  rw [e] at a
  exact a.symm.trans (rename_bij_SWAP_id s x' h)

/- HOL4: x ∉ A ∧ x INSERT A = B ⇒ A = B DELETE x -/
theorem INSERT_DELETE' {α : Type} [Nonempty α] (x : α) (A B : set α) :
    (x : α) ∉ A ∧ INSERT x A = B → A = DELETE B x := by
  rintro ⟨hx, hAB⟩
  funext y
  by_cases hxy : y = x
  · subst y
    simp [DELETE, hx]
    exact hx
  · have hy := congrFun hAB y
    simp [DELETE, INSERT, hxy] at hy ⊢
    exact hy

/- HOL4: !s. set (MAP SWAP s) = set s ∧ EVERY (UNCURRY $<>) s
  ∧ ALL_DISTINCT s
  ⇒ EVEN (LENGTH s) -/
theorem set_SWAP_EVEN {α : Type} [Nonempty α] :
    ∀ s : List (α × α), LIST_TO_SET (MAP SWAP s) = LIST_TO_SET s ∧
      EVERY (fun p => p.1 ≠ p.2) s ∧ ALL_DISTINCT s → EVEN (LENGTH s) := by
  open _root_.Aux.M15PartD in
  rintro s ⟨h, ne, nd⟩
  exact (even_iff _).mpr (swap_even _ s rfl (ad.mp nd) (ev.mp ne)
    (fun a b m => (set_mem h _).mp (mem_swap.mpr m)))

/- HOL4: !s. var_renaming s =
    (rename_bij s ∧ EVERY (λx. ∃a b. x = (Tyvar a,Tyvar b)) s) -/
theorem var_renaming_eq :
    ∀ s, var_renaming s ↔
      rename_bij s ∧ EVERY (fun x => ∃ a b, x = (Tyvar a, Tyvar b)) s := by
  open _root_.Aux.M15PartD in
  intro s
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ev.mpr ?_⟩
    rintro ⟨a, b⟩ m
    obtain ⟨c, hc⟩ := mem_snd.mp ((set_mem h1.1 a).mp (mem_fst.mpr ⟨b, m⟩))
    obtain ⟨x, hx⟩ := ev.mp h2 _ hc
    obtain ⟨y, hy⟩ := ev.mp h2 _ m
    simp only at hx hy
    exact ⟨x, y, by rw [hx, hy]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ev.mpr fun p m => ?_⟩
    obtain ⟨a, b, rfl⟩ := ev.mp h2 p m
    exact ⟨b, rfl⟩

/- HOL4: var_renaming [] -/
theorem var_renaming_nil :
    var_renaming [] := by
  simp [var_renaming, rename_bij, EVERY, ALL_DISTINCT]

/- HOL4: !s. var_renaming s ⇒ var_renaming (MAP SWAP s) -/
theorem var_renaming_SWAP_IMP :
    ∀ s, var_renaming s → var_renaming (MAP SWAP s) := by
  open _root_.Aux.M15PartD in
  intro s h
  refine ⟨rename_bij_SWAP_IMP s h.1, ev.mpr ?_⟩
  rintro ⟨a, b⟩ m
  obtain ⟨x, y, e⟩ := ev.mp ((var_renaming_eq s).mp h).2 _ (mem_swap.mp m)
  exact ⟨x, (Prod.mk.inj e).1⟩

/- HOL4: !s. var_renaming (MAP SWAP s) = var_renaming s -/
theorem var_renaming_SWAP_eq :
    ∀ s, var_renaming (MAP SWAP s) ↔ var_renaming s := by
  intro s
  refine ⟨fun h => ?_, var_renaming_SWAP_IMP s⟩
  have k := var_renaming_SWAP_IMP _ h
  rw [_root_.Aux.M15PartD.swap_swap] at k
  exact k

/- HOL4: !s x y. MEM (x,Tyvar y) s ∧ var_renaming s
  ⇒ TYPE_SUBST s (Tyvar y) = x -/
theorem var_renaming_MEM_TYPE_SUBST :
    ∀ s x y, MEM (x, Tyvar y) s ∧ var_renaming s → TYPE_SUBST s (Tyvar y) = x := by
  open _root_.Aux.M15PartD in
  rintro s x y ⟨m, h⟩
  rw [ts_var]
  exact ra_mem (ad.mp h.1.2.2) m _

/- HOL4: ∀s x y. MEM (x,Tyvar y) s ∧ var_renaming s ⇒ REV_ASSOCD (Tyvar y) s (Tyvar y) = x -/
theorem var_renaming_MEM_REV_ASSOCD :
    ∀ s x y, MEM (x, Tyvar y) s ∧ var_renaming s → REV_ASSOCD (Tyvar y) s (Tyvar y) = x := by
  open _root_.Aux.M15PartD in
  rintro s x y ⟨m, h⟩
  exact ra_mem (ad.mp h.1.2.2) m _

/- HOL4: !s. var_renaming s ⇒
  !y. ¬MEM (Tyvar y) (MAP SND s) ⇔ TYPE_SUBST s (Tyvar y) = Tyvar y -/
theorem var_renaming_NOT_MEM_TYPE_SUBST :
    ∀ s, var_renaming s → ∀ y,
      ¬ MEM (Tyvar y) (MAP Prod.snd s) ↔ TYPE_SUBST s (Tyvar y) = Tyvar y := by
  intro s h y
  rw [_root_.Aux.M15PartD.ts_var]
  exact rename_bij_NOT_MEM_REV_ASSOCD s h.1 _

/- HOL4: ∀s y. var_renaming s ∧ ¬MEM (Tyvar y) (MAP SND s) ⇒ REV_ASSOCD (Tyvar y) s (Tyvar y) = Tyvar y -/
theorem var_renaming_NOT_MEM_REV_ASSOCD_IMP :
    ∀ s y, var_renaming s ∧ ¬ MEM (Tyvar y) (MAP Prod.snd s) →
      REV_ASSOCD (Tyvar y) s (Tyvar y) = Tyvar y := by
  rintro s y ⟨_, h⟩
  exact _root_.Aux.M15PartD.ra_not h _

/- HOL4: !s t. var_renaming s ⇒
  TYPE_SUBST (MAP SWAP s) (TYPE_SUBST s t) = t -/
theorem var_renaming_SWAP_id :
    ∀ s t, var_renaming s → TYPE_SUBST (MAP SWAP s) (TYPE_SUBST s t) = t := by
  open _root_.Aux.M15PartD in
  intro s t h
  apply ts_inverse
  intro x
  have k := rename_bij_SWAP_id s (Tyvar x) h.1
  obtain ⟨b, hb⟩ := ra_tyvar s (fun p hp => by
    obtain ⟨a, b, rfl⟩ := ev.mp ((var_renaming_eq s).mp h).2 p hp
    exact ⟨a, rfl⟩) x
  rw [hb] at k
  rw [ts_var, hb, ts_var]
  exact k

/- HOL4: !s t. var_renaming s ⇒
  TYPE_SUBST s (TYPE_SUBST (MAP SWAP s) t) = t -/
theorem var_renaming_SWAP_id' :
    ∀ s t, var_renaming s → TYPE_SUBST s (TYPE_SUBST (MAP SWAP s) t) = t := by
  intro s t h
  have k := var_renaming_SWAP_id (MAP SWAP s) t (var_renaming_SWAP_IMP s h)
  rw [_root_.Aux.M15PartD.swap_swap] at k
  exact k

/- HOL4: !s t t'. var_renaming s ⇒
  (TYPE_SUBST s t' = t <=> t' = TYPE_SUBST (MAP SWAP s) t) -/
theorem var_renaming_TYPE_SUBST_SWAP_eq :
    ∀ s t t', var_renaming s → (TYPE_SUBST s t' = t ↔ t' = TYPE_SUBST (MAP SWAP s) t) := by
  intro s t t' h
  constructor
  · rintro rfl
    exact (var_renaming_SWAP_id s t' h).symm
  · rintro rfl
    exact var_renaming_SWAP_id' s t h

/- HOL4: (!s x. var_renaming s ∧
  MEM x (MAP FST s) ⇒ ∃a. x = Tyvar a)
  /\ (!s x. var_renaming s ∧
  MEM x (MAP SND s) ⇒ ∃a. x = Tyvar a)
  /\ (!s x. var_renaming s ∧
  MEM x s ⇒ ∃a b. x = (Tyvar a,Tyvar b)) -/
theorem var_renaming_Tyvar_imp :
    (∀ s x, var_renaming s ∧ MEM x (MAP Prod.fst s) → ∃ a, x = Tyvar a) ∧
    (∀ s x, var_renaming s ∧ MEM x (MAP Prod.snd s) → ∃ a, x = Tyvar a) ∧
    (∀ s x, var_renaming s ∧ MEM x s → ∃ a b, x = (Tyvar a, Tyvar b)) := by
  open _root_.Aux.M15PartD in
  have k : ∀ s x, var_renaming s ∧ MEM x s → ∃ a b, x = (Tyvar a, Tyvar b) :=
    fun s x h => ev.mp ((var_renaming_eq s).mp h.1).2 x h.2
  refine ⟨?_, ?_, k⟩
  · rintro s x ⟨h, m⟩
    obtain ⟨y, m⟩ := mem_fst.mp m
    obtain ⟨a, b, e⟩ := k s _ ⟨h, m⟩
    exact ⟨a, (Prod.mk.inj e).1⟩
  · rintro s x ⟨h, m⟩
    obtain ⟨y, m⟩ := mem_snd.mp m
    obtain ⟨a, b, e⟩ := k s _ ⟨h, m⟩
    exact ⟨b, (Prod.mk.inj e).2⟩

/- HOL4: !s m x. var_renaming s
  /\ TYPE_SUBST s (Tyvar m) = x
  ==> ?b. x = Tyvar b -/
theorem var_renaming_TYPE_SUBST_Tyvar :
    ∀ s m x, var_renaming s ∧ TYPE_SUBST s (Tyvar m) = x → ∃ b, x = Tyvar b := by
  open _root_.Aux.M15PartD in
  rintro s m x ⟨h, rfl⟩
  rw [ts_var]
  apply ra_tyvar
  intro p hp
  obtain ⟨a, b, rfl⟩ := var_renaming_Tyvar_imp.2.2 s p ⟨h, hp⟩
  exact ⟨a, rfl⟩

/- HOL4: !s x x'. var_renaming s
  /\ TYPE_SUBST s x = TYPE_SUBST s x'
  ==> x = x' -/
theorem var_renaming_inj :
    ∀ s x x', var_renaming s ∧ TYPE_SUBST s x = TYPE_SUBST s x' → x = x' := by
  rintro s x x' ⟨h, e⟩
  exact (var_renaming_SWAP_id s x h).symm.trans
    ((congrArg (TYPE_SUBST (MAP SWAP s)) e).trans (var_renaming_SWAP_id s x' h))

/- HOL4: !s x. var_renaming s ∧ MEM x s ⇒ FST x ≠ SND x -/
theorem var_renaming_MEM_ineq :
    ∀ s x, var_renaming s ∧ MEM x s → x.1 ≠ x.2 := by
  intro s x h
  exact (_root_.Aux.EVERY_iff _ _).mp h.1.1.2.1 x h.2

/- HOL4: !s. var_renaming s
  ⇒ set (MAP FST s) = set (MAP SND s) -/
theorem var_renaming_MAP_FST_SND :
    ∀ s, var_renaming s → LIST_TO_SET (MAP Prod.fst s) = LIST_TO_SET (MAP Prod.snd s) := by
  intro s h
  exact h.1.1

/- HOL4: !r s. var_renaming r ∧ var_renaming s⇒
  set (MAP FST (MAP (TYPE_SUBST s ## I) r))
  = ({ FST x | MEM x s ∧ MEM (SND x) (MAP FST r) }
      ∪ (set (MAP FST r) DIFF set (MAP SND s))) -/
theorem var_renaming_compose_set :
    ∀ r s, var_renaming r ∧ var_renaming s →
      LIST_TO_SET (MAP Prod.fst (MAP (PAIR_MAP (TYPE_SUBST s) I) r)) =
        UNION (fun y => ∃ x : type × type, x.1 = y ∧ MEM x s ∧ MEM x.2 (MAP Prod.fst r))
          (DIFF (LIST_TO_SET (MAP Prod.fst r)) (LIST_TO_SET (MAP Prod.snd s))) := by
  open _root_.Aux.M15PartD in
  rintro r s ⟨hr, hs⟩
  funext y
  apply propext
  constructor
  · intro h
    obtain ⟨a, b, hm, rfl⟩ := mem_pm.mp h
    obtain ⟨u, v, e⟩ := var_renaming_Tyvar_imp.2.2 r _ ⟨hr, hm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    by_cases k : Tyvar u ∈ s.map Prod.snd
    · obtain ⟨c, hc⟩ := mem_snd.mp k
      exact Or.inl ⟨(c, Tyvar u), (var_renaming_MEM_TYPE_SUBST s c u ⟨hc, hs⟩).symm, hc,
        mem_fst.mpr ⟨_, hm⟩⟩
    · refine Or.inr ?_
      rw [(var_renaming_NOT_MEM_TYPE_SUBST s hs u).mp k]
      exact ⟨mem_fst.mpr ⟨_, hm⟩, k⟩
  · rintro (⟨⟨c, a⟩, rfl, m, k⟩ | ⟨k, n⟩)
    · obtain ⟨u, v, e⟩ := var_renaming_Tyvar_imp.2.2 s _ ⟨hs, m⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨b, hb⟩ := mem_fst.mp k
      exact mem_pm.mpr ⟨_, b, hb, var_renaming_MEM_TYPE_SUBST s _ v ⟨m, hs⟩⟩
    · obtain ⟨u, rfl⟩ := var_renaming_Tyvar_imp.1 r y ⟨hr, k⟩
      obtain ⟨b, hb⟩ := mem_fst.mp k
      exact mem_pm.mpr ⟨_, b, hb, (var_renaming_NOT_MEM_TYPE_SUBST s hs u).mp n⟩

/- HOL4: ∀r s. var_renaming s ∧ var_renaming r
  ⇒ let s = MAP (TYPE_SUBST s ## I) r ++ s
  in
    (set (MAP FST s) = set (MAP SND s)
    ∧ EVERY (λ(x,y). ∃a. y = Tyvar a) s) -/
theorem var_renaming_compose_props :
    ∀ r s, var_renaming s ∧ var_renaming r →
      let s := MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s
      LIST_TO_SET (MAP Prod.fst s) = LIST_TO_SET (MAP Prod.snd s) ∧
        EVERY (fun p => ∃ a, p.2 = Tyvar a) s := by
  open _root_.Aux.M15PartD in
  rintro r s ⟨hs, hr⟩
  have es := set_mem hs.1.1
  have er := set_mem hr.1.1
  have ec : ∀ x, x ∈ MAP Prod.fst (MAP (PAIR_MAP (TYPE_SUBST s) I) r) ↔ _ :=
    fun x => Iff.of_eq (congrFun (var_renaming_compose_set r s ⟨hr, hs⟩) x)
  constructor
  · apply setExt
    intro x
    show x ∈ List.map Prod.fst _ ↔ x ∈ List.map Prod.snd _
    rw [List.map_append, List.map_append, List.mem_append, List.mem_append]
    refine Iff.trans (or_congr (ec x) Iff.rfl) ?_
    refine Iff.trans ?_ (or_congr (Iff.of_eq (congrArg (x ∈ ·)
      (snd_pm (TYPE_SUBST s) r))).symm Iff.rfl)
    constructor
    · rintro ((⟨p, rfl, m, _⟩ | ⟨m, _⟩) | m)
      · exact Or.inr ((es _).mp (List.mem_map_of_mem m))
      · exact Or.inl ((er _).mp m)
      · exact Or.inr ((es _).mp m)
    · rintro (m | m)
      · by_cases k : x ∈ s.map Prod.snd
        · exact Or.inr ((es _).mpr k)
        · exact Or.inl (Or.inr ⟨(er _).mpr m, k⟩)
      · exact Or.inr ((es _).mpr m)
  · apply ev.mpr
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ev.mp hr.2 q hq
    · exact ev.mp hs.2 p hp

/- HOL4: !r s.  var_renaming s ∧ var_renaming r
  ⇒ set (MAP FST (FILTER (λ(x,y). x ≠ y) (MAP (TYPE_SUBST s ## I) r)))
  = ({ FST x | ∃a. MEM x s ∧ MEM (SND x,a) r ∧ a ≠ FST x}
      ∪ (set (MAP FST r) DIFF set (MAP SND s))) -/
theorem var_renaming_compose_set_FST_FILTER :
    ∀ r s, var_renaming s ∧ var_renaming r →
      LIST_TO_SET (MAP Prod.fst (FILTER (fun p => p.1 ≠ p.2) (MAP (PAIR_MAP (TYPE_SUBST s) I) r))) =
        UNION (fun y => ∃ x : type × type, x.1 = y ∧
          ∃ a, MEM x s ∧ MEM (x.2, a) r ∧ a ≠ x.1)
          (DIFF (LIST_TO_SET (MAP Prod.fst r)) (LIST_TO_SET (MAP Prod.snd s))) := by
  open _root_.Aux.M15PartD in
  rintro r s ⟨hs, hr⟩
  funext y
  apply propext
  constructor
  · intro h
    obtain ⟨a, b, hm, rfl, hn⟩ := mem_pmf_fst.mp h
    obtain ⟨u, v, e⟩ := var_renaming_Tyvar_imp.2.2 r _ ⟨hr, hm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    by_cases k : Tyvar u ∈ s.map Prod.snd
    · obtain ⟨c, hc⟩ := mem_snd.mp k
      have e := var_renaming_MEM_TYPE_SUBST s c u ⟨hc, hs⟩
      exact Or.inl ⟨(c, Tyvar u), e.symm, Tyvar v, hc, hm, fun g => hn (e.trans g.symm)⟩
    · refine Or.inr ?_
      rw [(var_renaming_NOT_MEM_TYPE_SUBST s hs u).mp k]
      exact ⟨mem_fst.mpr ⟨_, hm⟩, k⟩
  · rintro (⟨⟨c, a⟩, rfl, b, m, k, n⟩ | ⟨k, n⟩)
    · obtain ⟨u, v, e⟩ := var_renaming_Tyvar_imp.2.2 s _ ⟨hs, m⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact mem_pmf_fst.mpr ⟨_, b, k, var_renaming_MEM_TYPE_SUBST s _ v ⟨m, hs⟩, Ne.symm n⟩
    · obtain ⟨u, rfl⟩ := var_renaming_Tyvar_imp.1 r y ⟨hr, k⟩
      obtain ⟨b, hb⟩ := mem_fst.mp k
      exact mem_pmf_fst.mpr ⟨_, b, hb, (var_renaming_NOT_MEM_TYPE_SUBST s hs u).mp n,
        var_renaming_MEM_ineq r _ ⟨hr, hb⟩⟩

/- HOL4: !r s.  var_renaming s ∧ var_renaming r
  ⇒ set (MAP SND (FILTER (λ(x,y). x ≠ y) (MAP (TYPE_SUBST s ## I) r)))
  = { SND x | MEM x r ∧ ¬MEM (SWAP x) s} -/
theorem var_renaming_compose_set_SND_FILTER :
    ∀ r s, var_renaming s ∧ var_renaming r →
      LIST_TO_SET (MAP Prod.snd (FILTER (fun p => p.1 ≠ p.2) (MAP (PAIR_MAP (TYPE_SUBST s) I) r))) =
        (fun y => ∃ x : type × type, x.2 = y ∧ MEM x r ∧ ¬ MEM (SWAP x) s) := by
  open _root_.Aux.M15PartD in
  rintro r s ⟨hs, hr⟩
  have key : ∀ a b, (a, b) ∈ r → (TYPE_SUBST s a = b ↔ (b, a) ∈ s) := by
    intro a b hm
    obtain ⟨u, v, e⟩ := var_renaming_Tyvar_imp.2.2 r _ ⟨hr, hm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    constructor
    · intro e
      by_cases k : Tyvar u ∈ s.map Prod.snd
      · obtain ⟨c, hc⟩ := mem_snd.mp k
        rw [← e, var_renaming_MEM_TYPE_SUBST s c u ⟨hc, hs⟩]
        exact hc
      · rw [(var_renaming_NOT_MEM_TYPE_SUBST s hs u).mp k] at e
        exact absurd e (var_renaming_MEM_ineq r _ ⟨hr, hm⟩)
    · exact fun m => var_renaming_MEM_TYPE_SUBST s _ u ⟨m, hs⟩
  funext y
  apply propext
  constructor
  · intro h
    obtain ⟨a, hm, hn⟩ := mem_pmf_snd.mp h
    exact ⟨(a, y), rfl, hm, fun k => hn ((key a y hm).mpr k)⟩
  · rintro ⟨⟨a, b⟩, rfl, hm, hn⟩
    exact mem_pmf_snd.mpr ⟨a, hm, fun k => hn ((key a b hm).mp k)⟩

/- HOL4: !s. var_renaming s ⇒ clean_tysubst s = s -/
theorem var_renaming_clean_tysubst_eq :
    ∀ s, var_renaming s → clean_tysubst s = s := by
  intro s h
  exact clean_tysubst_id s ⟨h.1.2.2, h.2, h.1.2.1⟩

/- HOL4: ∀r s. var_renaming s ∧ var_renaming r
  ⇒ var_renaming (clean_tysubst (MAP (TYPE_SUBST s ## I) r ++ s)) -/
theorem var_renaming_compose :
    ∀ r s, var_renaming s ∧ var_renaming r →
      var_renaming (clean_tysubst (MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s)) := by
  open _root_.Aux.M15PartD in
  rintro r s ⟨hs, hr⟩
  generalize hc : clean_tysubst (MAP (PAIR_MAP (TYPE_SUBST s) I) r ++ s) = c
  have nd : ALL_DISTINCT (MAP Prod.snd c) := hc ▸ clean_tysubst_prop.1 _
  have tv : ∀ p ∈ c, ∃ a, p.2 = Tyvar a := hc ▸ ev.mp (clean_tysubst_prop.2.1 _)
  have ne : ∀ p ∈ c, p.1 ≠ p.2 := hc ▸ ev.mp (clean_tysubst_prop.2.2 _)
  have eq : ∀ t, TYPE_SUBST c t = TYPE_SUBST s (TYPE_SUBST r t) := by
    intro t
    rw [← hc]
    exact (clean_tysubst_TYPE_SUBST_eq t _).symm.trans (TYPE_SUBST_compose r t s).symm
  have inj : ∀ a b, TYPE_SUBST c a = TYPE_SUBST c b → a = b := by
    intro a b e
    rw [eq, eq] at e
    exact var_renaming_inj r a b ⟨hr, var_renaming_inj s _ _ ⟨hs, e⟩⟩
  have ts : ∀ a b, (a, b) ∈ c → TYPE_SUBST c b = a := by
    intro a b m
    obtain ⟨v, hv⟩ := tv _ m
    simp only at hv
    subst hv
    rw [ts_var]
    exact ra_mem (ad.mp nd) m _
  have var : ∀ x, ∃ y, TYPE_SUBST c (Tyvar x) = Tyvar y := by
    intro x
    obtain ⟨y, hy⟩ := var_renaming_TYPE_SUBST_Tyvar r x _ ⟨hr, rfl⟩
    rw [eq, hy]
    exact var_renaming_TYPE_SUBST_Tyvar s y _ ⟨hs, rfl⟩
  have moved : ∀ x, TYPE_SUBST c (Tyvar x) ≠ Tyvar x → Tyvar x ∈ c.map Prod.snd := by
    intro x h
    apply Classical.byContradiction
    intro n
    exact h (by rw [ts_var]; exact ra_not n _)
  refine ⟨⟨setExt fun x => ⟨fun h => ?_, fun h => ?_⟩, ev.mpr ne, nd⟩, ev.mpr tv⟩
  · obtain ⟨b, hb⟩ := mem_fst.mp h
    have e := ts x b hb
    obtain ⟨v, hv⟩ := tv _ hb
    simp only at hv
    subst hv
    obtain ⟨y, hy⟩ := var v
    rw [hy] at e
    subst e
    apply moved
    intro k
    exact ne _ hb (inj _ _ (k.trans hy.symm))
  · obtain ⟨a, ha⟩ := mem_snd.mp h
    obtain ⟨v, hv⟩ := tv _ ha
    simp only at hv
    subst hv
    have hs' := var_renaming_SWAP_IMP s hs
    have hr' := var_renaming_SWAP_IMP r hr
    obtain ⟨y, hy⟩ := var_renaming_TYPE_SUBST_Tyvar _ v _ ⟨hs', rfl⟩
    obtain ⟨z, hz⟩ := var_renaming_TYPE_SUBST_Tyvar _ y _ ⟨hr', rfl⟩
    have e : TYPE_SUBST c (Tyvar z) = Tyvar v := by
      rw [eq, ← hz, var_renaming_SWAP_id' r _ hr, ← hy, var_renaming_SWAP_id' s _ hs]
    have hzv : Tyvar z ∈ c.map Prod.snd := by
      apply moved
      intro k
      have g : Tyvar v = Tyvar z := e.symm.trans k
      have := ts _ _ ha
      rw [g, k] at this
      exact ne _ ha (this.symm.trans g.symm)
    obtain ⟨w, hw⟩ := mem_snd.mp hzv
    have := ts _ _ hw
    rw [e] at this
    exact mem_fst.mpr ⟨_, this ▸ hw⟩

/- HOL4: !s t. var_renaming s ∧ set (MAP SWAP s) = set s
    ⇒ TYPE_SUBST (MAP SWAP s) t = TYPE_SUBST s t -/
theorem var_renaming_SWAP_inv :
    ∀ s t, var_renaming s ∧ LIST_TO_SET (MAP SWAP s) = LIST_TO_SET s →
      TYPE_SUBST (MAP SWAP s) t = TYPE_SUBST s t := by
  open _root_.Aux.M15PartD in
  rintro s t ⟨h, e⟩
  have h' := var_renaming_SWAP_IMP s h
  apply ts_congr
  intro x _
  by_cases m : Tyvar x ∈ s.map Prod.snd
  · obtain ⟨a, ha⟩ := mem_snd.mp m
    rw [var_renaming_MEM_TYPE_SUBST s a x ⟨ha, h⟩]
    exact var_renaming_MEM_TYPE_SUBST _ a x ⟨(set_mem e _).mpr ha, h'⟩
  · rw [(var_renaming_NOT_MEM_TYPE_SUBST s h x).mp m]
    refine (var_renaming_NOT_MEM_TYPE_SUBST _ h' x).mp (fun k => m ?_)
    obtain ⟨a, ha⟩ := mem_snd.mp k
    exact mem_snd.mpr ⟨a, (set_mem e _).mp ha⟩

/- HOL4: !s x y. var_renaming s ∧ set (MAP SWAP s) = set s
    ∧ TYPE_SUBST s (Tyvar x) = (Tyvar y)
    ==> TYPE_SUBST s (Tyvar y) = (Tyvar x) -/
theorem var_renaming_SWAP_inverse :
    ∀ s x y, var_renaming s ∧ LIST_TO_SET (MAP SWAP s) = LIST_TO_SET s ∧
      TYPE_SUBST s (Tyvar x) = Tyvar y → TYPE_SUBST s (Tyvar y) = Tyvar x := by
  rintro s x y ⟨h, e, k⟩
  have g := var_renaming_SWAP_id s (Tyvar x) h
  rw [k] at g
  exact (var_renaming_SWAP_inv s (Tyvar y) ⟨h, e⟩).symm.trans g

/- HOL4: !s x. var_renaming s ∧ set (MAP SWAP s) = set s
    ==> TYPE_SUBST s (TYPE_SUBST s (Tyvar x)) = (Tyvar x) -/
theorem var_renaming_SWAP_inverse' :
    ∀ s x, var_renaming s ∧ LIST_TO_SET (MAP SWAP s) = LIST_TO_SET s →
      TYPE_SUBST s (TYPE_SUBST s (Tyvar x)) = Tyvar x := by
  rintro s x ⟨h, e⟩
  exact (var_renaming_SWAP_inv s _ ⟨h, e⟩).symm.trans (var_renaming_SWAP_id s (Tyvar x) h)

/- HOL4: !s. ALL_DISTINCT (MAP SND s) /\ ALL_DISTINCT (MAP FST s)
    ==>
    (set (MAP SND s) SUBSET set (MAP FST s)  ==> set (MAP FST s) SUBSET set (MAP SND s))
    /\ (set (MAP FST s) SUBSET set (MAP SND s) ==> (set (MAP SND s)) SUBSET set (MAP FST s)) -/
theorem FST_SND_SUBSET {α : Type} [Nonempty α] :
    ∀ s : List (α × α), ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) →
      (SUBSET (LIST_TO_SET (MAP Prod.snd s)) (LIST_TO_SET (MAP Prod.fst s)) →
        SUBSET (LIST_TO_SET (MAP Prod.fst s)) (LIST_TO_SET (MAP Prod.snd s))) ∧
      (SUBSET (LIST_TO_SET (MAP Prod.fst s)) (LIST_TO_SET (MAP Prod.snd s)) →
        SUBSET (LIST_TO_SET (MAP Prod.snd s)) (LIST_TO_SET (MAP Prod.fst s))) := by
  open _root_.Aux.M15PartD in
  rintro s ⟨d2, d1⟩
  constructor
  · intro h x hx
    exact (_root_.Aux.perm_of_nodup_subset_length (ad.mp d2) h (by simp)).mem_iff.mpr hx
  · intro h x hx
    exact (_root_.Aux.perm_of_nodup_subset_length (ad.mp d1) h (by simp)).mem_iff.mpr hx

/- HOL4: !s y. MEM y s /\ ALL_DISTINCT s
  ==> LENGTH (FILTER (λx. x <> y) s) = PRE (LENGTH s) -/
theorem ALL_DISTINCT_MEM_LENGTH_FILTER {α : Type} [Nonempty α] :
    ∀ (s : List α) (y : α), MEM y s ∧ ALL_DISTINCT s →
      LENGTH (FILTER (fun x => x ≠ y) s) = PRE (LENGTH s) := by
  rintro s y ⟨m, d⟩
  exact _root_.Aux.M15PartD.filter_length (_root_.Aux.M15PartD.ad.mp d) m

/- HOL4: !n m ll x. LNTH n ll = SOME x /\ m <= n ==> IS_SOME (LNTH m ll) -/
theorem LNTH_SOME_MONO {α : Type} [Nonempty α] :
    ∀ (n m : Nat) (ll : llist α) (x : α), LNTH n ll = some x ∧ m ≤ n → IS_SOME (LNTH m ll) := by
  open _root_.Aux.M15PartD in
  rintro n m ll x ⟨h, l⟩
  refine (isSome_ne _).mpr (fun e => ?_)
  rw [nth_mono ll m n l e] at h
  cases h

/- HOL4: !n m ll. IS_SOME (LNTH n ll) /\ m <= n ==> IS_SOME (LNTH m ll) -/
theorem LNTH_IS_SOME_MONO {α : Type} [Nonempty α] :
    ∀ (n m : Nat) (ll : llist α), IS_SOME (LNTH n ll) ∧ m ≤ n → IS_SOME (LNTH m ll) := by
  rintro n m ll ⟨h, l⟩
  obtain ⟨x, hx⟩ := (_root_.Aux.M15PartD.isSome_iff _).mp h
  exact LNTH_SOME_MONO n m ll x ⟨hx, l⟩

/- HOL4: !n f x. IS_SOME (f x) ==>
  LNTH (SUC n) (LUNFOLD (OPTION_MAP (λx. (x,x)) o f) x)
    = LNTH n (LUNFOLD (OPTION_MAP (λx. (x,x)) o f) (THE (f x))) -/
theorem LUNFOLD_f_iter_index_shift {α : Type} [Nonempty α] :
    ∀ (n : Nat) (f : α → Option α) (x : α), IS_SOME (f x) →
      LNTH (n + 1) (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x) =
        LNTH n (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) (THE (f x))) := by
  open _root_.Aux.M15PartD in
  intro n f x h
  obtain ⟨y, e⟩ := (isSome_iff _).mp h
  rw [ll_some e, _root_.Aux.M6PartB.nthCons, show THE (f x) = y by rw [e]; rfl]

/- HOL4: !n f x. let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o f) x in
  IS_SOME (LNTH n ll) ==> LNTH (SUC n) ll = f (THE (LNTH n ll)) -/
theorem LUNFOLD_f_iter {α : Type} [Nonempty α] :
    ∀ (n : Nat) (f : α → Option α) (x : α),
      let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x
      IS_SOME (LNTH n ll) → LNTH (n + 1) ll = f (THE (LNTH n ll)) := by
  open _root_.Aux.M15PartD in
  intro n f x ll h
  obtain ⟨y, e⟩ := (isSome_iff _).mp h
  rw [show THE (LNTH n ll) = y by rw [e]; rfl]
  exact ll_succ f n x y e

/- HOL4: !k n f x. let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o f) x in
  (!x y. IS_SOME (f x) /\ (f x = f y) ==> x = y)
  /\ LNTH (n + k) ll = LNTH n ll /\ IS_SOME (LNTH (n + k) ll)
  /\ 0 < k
  ==> THE (LNTH (PRE k) ll) = x -/
theorem LUNFOLD_f_iter_inj {α : Type} [Nonempty α] :
    ∀ (k n : Nat) (f : α → Option α) (x : α),
      let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ f) x
      (∀ x y, IS_SOME (f x) ∧ f x = f y → x = y) ∧
        LNTH (n + k) ll = LNTH n ll ∧ IS_SOME (LNTH (n + k) ll) ∧ 0 < k →
        THE (LNTH (PRE k) ll) = x := by
  open _root_.Aux.M15PartD in
  rintro k n f x ll ⟨inj, e, h, hk⟩
  obtain ⟨v, hv⟩ := (isSome_iff _).mp h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have g : LNTH j ll = some x := ll_cycle f x
    (fun a b v ha hb => inj a b ⟨(isSome_iff _).mpr ⟨v, ha⟩, ha.trans hb.symm⟩)
    j n v hv (e.symm.trans hv)
  show THE (LNTH j ll) = x
  rw [g]; rfl

/- HOL4: !P ll k l. every P ll /\ LTAKE k ll = SOME l ==> EVERY P l -/
theorem every_LTAKE_EVERY {α : Type} [Nonempty α] :
    ∀ (P : α → Prop) (ll : llist α) (k : Nat) (l : List α),
      llist.every P ll ∧ LTAKE k ll = some l → EVERY P l := by
  open _root_.Aux.M15PartD in
  rintro P ll k l ⟨h, e⟩
  refine ev.mpr (fun x hx => ?_)
  obtain ⟨i, hi⟩ := take_nth k ll l e x hx
  exact h i x hi

/- HOL4: !s n. ALL_DISTINCT (MAP SND s) /\ ALL_DISTINCT (MAP FST s) /\ EVERY (UNCURRY $<>) s
    ==> let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
                  (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))
        in IS_SOME (LNTH (SUC n) ll) ==> IS_SOME (LNTH n ll) -/
theorem ALOOKUP_bij_LNTH_SUC_LNTH_SOME {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (n : Nat),
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s →
      let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))
      IS_SOME (LNTH (n + 1) ll) → IS_SOME (LNTH n ll) := by
  intro s n _ ll h
  exact LNTH_IS_SOME_MONO (n+1) n ll ⟨h, Nat.le_succ n⟩

/- HOL4: !s. ALL_DISTINCT (MAP SND s)
    /\ ALL_DISTINCT (MAP FST s)
    /\ EVERY (UNCURRY $<>) s
    ==> every (λx. MEM x (MAP SND s))
          (LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
            (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))) -/
theorem ALOOKUP_bij_every {α : Type} [Nonempty α] :
    ∀ s : List (α × α),
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s →
      llist.every (fun x => MEM x (MAP Prod.snd s))
        (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))) := by
  intro s _ i x h
  exact _root_.Aux.M15PartD.chain_mem s _ i x h

/- HOL4: !s n. let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
                (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))
      in ALL_DISTINCT (MAP SND s) /\ ALL_DISTINCT (MAP FST s) /\ EVERY (UNCURRY $<>) s
        /\ IS_SOME (LNTH (SUC n) ll)
        ==> MEM (THE (LNTH n ll)) (MAP FST s) /\ MEM (THE (LNTH n ll)) (MAP SND s) -/
theorem ALOOKUP_bij_LNTH_SUC_MEM_LNTH {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (n : Nat),
      let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s ∧ IS_SOME (LNTH (n + 1) ll) →
      MEM (THE (LNTH n ll)) (MAP Prod.fst s) ∧ MEM (THE (LNTH n ll)) (MAP Prod.snd s) := by
  open _root_.Aux.M15PartD in
  rintro s n ll ⟨_, _, _, h⟩
  obtain ⟨y, hy⟩ := (isSome_iff _).mp (LNTH_IS_SOME_MONO (n+1) n ll ⟨h, Nat.le_succ n⟩)
  obtain ⟨z, hz⟩ := (isSome_iff _).mp h
  rw [show THE (LNTH n ll) = y by rw [hy]; rfl]
  have g := (ll_succ (ALOOKUP s) n _ y hy).symm.trans hz
  exact ⟨mem_fst.mpr ⟨z, _root_.Aux.ALOOKUP_some_mem _ _ _ g⟩, chain_mem s _ n y hy⟩

/- HOL4: !s n k. ALL_DISTINCT (MAP SND s)
    /\ ALL_DISTINCT (MAP FST s)
    /\ EVERY (UNCURRY $<>) s
    /\ set (MAP SND s) <> set (MAP FST s)
    /\ (let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
                  (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))
    in IS_SOME (LNTH n ll) /\ 0 < k /\ LNTH (n + k) ll = LNTH n ll)
    ==> F -/
theorem ALOOKUP_bij_distinct {α : Type} [Nonempty α] :
    ∀ (s : List (α × α)) (n k : Nat),
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s ∧
      LIST_TO_SET (MAP Prod.snd s) ≠ LIST_TO_SET (MAP Prod.fst s) ∧
      (let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))
       IS_SOME (LNTH n ll) ∧ 0 < k ∧ LNTH (n + k) ll = LNTH n ll) → False := by
  open _root_.Aux.M15PartD in
  rintro s n k ⟨d2, d1, _, ne, h, hk, e⟩
  obtain ⟨v, hv⟩ := (isSome_iff _).mp h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have g := ll_cycle (ALOOKUP s) _ (fun a b v => lookup_inj (ad.mp d2)) j n v (e.trans hv) hv
  have hd := Aux.missing_head (ys := s.map Prod.snd) (ad.mp d1) (by simp) ne
  exact (mem_FILTER.mp hd).2 (chain_mem s _ j _ g)

/- HOL4: !s. ALL_DISTINCT (MAP SND s)
    /\ ALL_DISTINCT (MAP FST s)
    /\ EVERY (UNCURRY $<>) s
    /\ set (MAP SND s) <> set (MAP FST s)
    ==> LFINITE (LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
                  (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))) -/
theorem ALOOKUP_bij_LFINITE {α : Type} [Nonempty α] :
    ∀ s : List (α × α),
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s ∧
      LIST_TO_SET (MAP Prod.snd s) ≠ LIST_TO_SET (MAP Prod.fst s) →
      LFINITE (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))) := by
  open _root_.Aux.M15PartD in
  rintro s ⟨d2, d1, _, ne⟩
  have hd := Aux.missing_head (ys := s.map Prod.snd) (ad.mp d1) (by simp) ne
  exact chain_finite s _ (ad.mp d2) (mem_FILTER.mp hd).2

/- HOL4: !s. ALL_DISTINCT (MAP SND s)
    /\ ALL_DISTINCT (MAP FST s)
    /\ EVERY (UNCURRY $<>) s
    /\ set (MAP SND s) <> set (MAP FST s)
    ==> let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
                  (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))
        in IS_SOME (LNTH (PRE (THE (LLENGTH ll))) ll) -/
theorem ALOOKUP_bij_IS_SOME_llast {α : Type} [Nonempty α] :
    ∀ s : List (α × α),
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s ∧
      LIST_TO_SET (MAP Prod.snd s) ≠ LIST_TO_SET (MAP Prod.fst s) →
      let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))
      IS_SOME (LNTH (PRE (THE (LLENGTH ll))) ll) := by
  open _root_.Aux.M15PartD in
  rintro s ⟨d2, d1, _, ne⟩ ll
  have hd := Aux.missing_head (ys := s.map Prod.snd) (ad.mp d1) (by simp) ne
  refine (isSome_ne _).mpr (Aux.endpoint_exists ll (fun e => ?_))
  have e' := (ll_zero (ALOOKUP s) _).symm.trans e
  exact (_root_.Aux.ALOOKUP_none_iff _ _).mp e' (mem_FILTER.mp hd).1

/- HOL4: !ll. LFINITE ll ==> LNTH (THE (LLENGTH ll)) ll = NONE -/
theorem LFINITE_LNTH_LLENGTH_NONE {α : Type} [Nonempty α] :
    ∀ ll : llist α, LFINITE ll → LNTH (THE (LLENGTH ll)) ll = none := by
  intro ll h
  obtain ⟨n, e, hn⟩ := _root_.Aux.M15PartD.len_spec h
  rw [e]
  exact (hn n).mpr (Nat.le_refl n)

/- HOL4: !ll n. LFINITE ll /\ n < THE (LLENGTH ll) ==> IS_SOME (LNTH n ll) -/
theorem LFINITE_LNTH_IS_SOME {α : Type} [Nonempty α] :
    ∀ (ll : llist α) (n : Nat), LFINITE ll ∧ n < THE (LLENGTH ll) → IS_SOME (LNTH n ll) := by
  rintro ll n ⟨h, l⟩
  obtain ⟨m, e, hm⟩ := _root_.Aux.M15PartD.len_spec h
  rw [e] at l
  exact (_root_.Aux.M15PartD.isSome_ne _).mpr (fun k => Nat.not_le.mpr l ((hm n).mp k))

/- HOL4: !s. ALL_DISTINCT (MAP SND s)
    /\ ALL_DISTINCT (MAP FST s)
    /\ EVERY (UNCURRY $<>) s
    /\ set (MAP SND s) <> set (MAP FST s)
    ==> let ll = LUNFOLD (OPTION_MAP (λx. (x,x)) o (ALOOKUP s))
                  (HD (FILTER (λx. ~MEM x (MAP SND s)) (MAP FST s)))
        in IS_SOME (LLENGTH ll) /\ 0 < THE (LLENGTH ll) -/
theorem ALOOKUP_bij_LLENGTH {α : Type} [Nonempty α] :
    ∀ s : List (α × α),
      ALL_DISTINCT (MAP Prod.snd s) ∧ ALL_DISTINCT (MAP Prod.fst s) ∧
      EVERY (fun p => p.1 ≠ p.2) s ∧
      LIST_TO_SET (MAP Prod.snd s) ≠ LIST_TO_SET (MAP Prod.fst s) →
      let ll := LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
          (HD (FILTER (fun x => ¬ MEM x (MAP Prod.snd s)) (MAP Prod.fst s)))
      IS_SOME (LLENGTH ll) ∧ 0 < THE (LLENGTH ll) := by
  open _root_.Aux.M15PartD in
  intro s h ll
  obtain ⟨n, e, hn⟩ := len_spec (ALOOKUP_bij_LFINITE s h)
  obtain ⟨d2, d1, _, ne⟩ := h
  have hd := Aux.missing_head (ys := s.map Prod.snd) (ad.mp d1) (by simp) ne
  have e2 : LLENGTH ll = some n := e
  rw [e2]
  refine ⟨trivial, Nat.pos_of_ne_zero (fun z => ?_)⟩
  have z' : n = 0 := z
  have k := (ll_zero (ALOOKUP s) _).symm.trans ((hn 0).mpr (Nat.le_of_eq z'))
  exact (_root_.Aux.ALOOKUP_none_iff _ _).mp k (mem_FILTER.mp hd).1

/- HOL4: (!a b (c:'a set). a ⊆ b ∪ c /\ (a ∩ b) = EMPTY ==> a ⊆ c)
  /\ (!a b (c:'a set). a ⊆ b ∪ c /\ (a ∩ c) = EMPTY ==> a ⊆ b) -/
theorem SUBSET_UNION_DISJ {α : Type} [Nonempty α] :
    (∀ a b c : set α, SUBSET a (UNION b c) ∧ INTER a b = EMPTY → SUBSET a c) ∧
    (∀ a b c : set α, SUBSET a (UNION b c) ∧ INTER a c = EMPTY → SUBSET a b) := by
  constructor
  · intro a b c h x hx
    rcases h.1 x hx with hb | hc
    · exfalso
      have : x ∈ INTER a b := ⟨hx, hb⟩
      rw [h.2] at this
      exact this
    · exact hc
  · intro a b c h x hx
    rcases h.1 x hx with hb | hc
    · exact hb
    · exfalso
      have : x ∈ INTER a c := ⟨hx, hc⟩
      rw [h.2] at this
      exact this

/- HOL4: !s. ALL_DISTINCT (MAP FST s) /\ ALL_DISTINCT (MAP SND s) /\ EVERY (UNCURRY $<>) s
  ==>
  ALL_DISTINCT (MAP FST (ALOOKUP_bij s))
  /\ ALL_DISTINCT (MAP SND (ALOOKUP_bij s)) /\ EVERY ($~ o UNCURRY $=) (ALOOKUP_bij s)
  /\ set (MAP FST (ALOOKUP_bij s)) = set (MAP SND (ALOOKUP_bij s))
  /\ ?e. ALOOKUP_bij s = s ++ e /\ set (MAP FST e) ⊆ set (MAP SND s) /\ set (MAP SND e) ⊆ set (MAP FST s) -/
theorem ALOOKUP_bij_prop {α : Type} [Nonempty α] :
    ∀ s : List (α × α),
      ALL_DISTINCT (MAP Prod.fst s) ∧ ALL_DISTINCT (MAP Prod.snd s) ∧
      EVERY (fun p => p.1 ≠ p.2) s →
      ALL_DISTINCT (MAP Prod.fst (ALOOKUP_bij s)) ∧
      ALL_DISTINCT (MAP Prod.snd (ALOOKUP_bij s)) ∧
      EVERY (fun p => ¬ (p.1 = p.2)) (ALOOKUP_bij s) ∧
      LIST_TO_SET (MAP Prod.fst (ALOOKUP_bij s)) = LIST_TO_SET (MAP Prod.snd (ALOOKUP_bij s)) ∧
      ∃ e, ALOOKUP_bij s = s ++ e ∧
        SUBSET (LIST_TO_SET (MAP Prod.fst e)) (LIST_TO_SET (MAP Prod.snd s)) ∧
        SUBSET (LIST_TO_SET (MAP Prod.snd e)) (LIST_TO_SET (MAP Prod.fst s)) := by
  open _root_.Aux.M15PartD in
  suffices H : ∀ (n : Nat) (s : List (α × α)),
      (FILTER (fun x => x ∉ s.map Prod.snd) (s.map Prod.fst)).length = n →
      ALL_DISTINCT (MAP Prod.fst s) ∧ ALL_DISTINCT (MAP Prod.snd s) ∧
      EVERY (fun p => p.1 ≠ p.2) s →
      ALL_DISTINCT (MAP Prod.fst (ALOOKUP_bij s)) ∧
      ALL_DISTINCT (MAP Prod.snd (ALOOKUP_bij s)) ∧
      EVERY (fun p => ¬ (p.1 = p.2)) (ALOOKUP_bij s) ∧
      LIST_TO_SET (MAP Prod.fst (ALOOKUP_bij s)) = LIST_TO_SET (MAP Prod.snd (ALOOKUP_bij s)) ∧
      ∃ e, ALOOKUP_bij s = s ++ e ∧
        SUBSET (LIST_TO_SET (MAP Prod.fst e)) (LIST_TO_SET (MAP Prod.snd s)) ∧
        SUBSET (LIST_TO_SET (MAP Prod.snd e)) (LIST_TO_SET (MAP Prod.fst s)) from
    fun s h => H _ s rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro s hn ⟨d1, d2, ne⟩
    have ok : ¬ (¬ ALL_DISTINCT (s.map Prod.snd) ∨ ¬ ALL_DISTINCT (s.map Prod.fst) ∨
        EXISTS (fun p => p.1 = p.2) s) := by
      rintro (k | k | k)
      · exact k d2
      · exact k d1
      · obtain ⟨p, hp, e⟩ := (_root_.Aux.EXISTS_iff _ _).mp k
        exact ev.mp ne p hp e
    by_cases eq : LIST_TO_SET (s.map Prod.snd) = LIST_TO_SET (s.map Prod.fst)
    · have e : ALOOKUP_bij s = s := by
        rw [ALOOKUP_bij]
        simp only [dif_neg ok, dif_pos eq]
      rw [e]
      exact ⟨d1, d2, ne, eq.symm, [], by simp, fun x hx => absurd hx (by simp [LIST_TO_SET]),
        fun x hx => absurd hx (by simp [LIST_TO_SET])⟩
    · have hd := Aux.missing_head (ys := s.map Prod.snd) (ad.mp d1) (by simp) eq
      have e : ∃ a b, a ∈ FILTER (fun x => x ∉ s.map Prod.snd) (s.map Prod.fst) ∧
          b ∈ s.map Prod.snd ∧ b ∉ s.map Prod.fst ∧
          ALOOKUP_bij s = ALOOKUP_bij (s ++ [(b, a)]) := by
        refine ⟨HD (FILTER (fun x => x ∉ s.map Prod.snd) (s.map Prod.fst)),
          THE (LNTH (THE (LLENGTH (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
            (HD (FILTER (fun x => x ∉ s.map Prod.snd) (s.map Prod.fst))))) - 1)
            (LUNFOLD (OPTION_MAP (fun x => (x,x)) ∘ ALOOKUP s)
            (HD (FILTER (fun x => x ∉ s.map Prod.snd) (s.map Prod.fst))))), hd, ?_, ?_, ?_⟩
        · exact Aux.endpoint_mem s _ (mem_FILTER.mp hd).1
        · obtain ⟨m, em, hm⟩ := len_spec (ALOOKUP_bij_LFINITE s ⟨d2, d1, ne, eq⟩)
          obtain ⟨v, hv⟩ := (isSome_iff _).mp (ALOOKUP_bij_IS_SOME_llast s ⟨d2, d1, ne, eq⟩)
          have hv' := hv
          rw [em] at hv
          have pos := (ALOOKUP_bij_LLENGTH s ⟨d2, d1, ne, eq⟩).2
          rw [em] at pos
          have pos' : 0 < m := pos
          have hv2 : LNTH (m - 1) _ = some v := hv
          have g := ll_succ (ALOOKUP s) (m-1) _ v hv2
          rw [show m - 1 + 1 = m by omega, (hm m).mpr (Nat.le_refl m)] at g
          have nm := (_root_.Aux.ALOOKUP_none_iff _ _).mp g.symm
          intro k
          apply nm
          have q : THE (some v) = v := rfl
          rw [← q, ← hv']
          exact k
        · conv => lhs; rw [ALOOKUP_bij]
          simp only [dif_neg ok, dif_neg eq, _root_.Aux.SNOC_eq]
          rfl
      obtain ⟨a, b, ha, hb, nb, e⟩ := e
      obtain ⟨ha1, ha2⟩ := mem_FILTER.mp ha
      have lt := Aux.missing_lt (ad.mp d1) ha hb
      have k := ih _ (hn ▸ lt) (s ++ [(b, a)]) (by simp only [List.map_append]; rfl)
        ⟨ad.mpr (by
            show (List.map Prod.fst (s ++ [(b,a)])).Nodup
            rw [List.map_append, List.nodup_append]
            refine ⟨ad.mp d1, by simp, fun x hx y hy exy => ?_⟩
            simp at hy
            exact nb (hy ▸ exy ▸ hx)),
         ad.mpr (by
            show (List.map Prod.snd (s ++ [(b,a)])).Nodup
            rw [List.map_append, List.nodup_append]
            refine ⟨ad.mp d2, by simp, fun x hx y hy exy => ?_⟩
            simp at hy
            exact ha2 (hy ▸ exy ▸ hx)),
         ev.mpr (by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · exact ev.mp ne p hp
            · simp at hp
              subst hp
              exact fun e => ha2 ((show b = a from e) ▸ hb))⟩
      rw [← e] at k
      obtain ⟨k1, k2, k3, k4, e', k5, k6, k7⟩ := k
      refine ⟨k1, k2, k3, k4, (b, a) :: e', by rw [k5]; simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hb
        · have mem : x ∈ List.map Prod.snd (s ++ [(b, a)]) := k6 x hx1
          rw [List.map_append] at mem
          rcases List.mem_append.mp mem with g | g
          · exact g
          · simp at g
            subst g
            exfalso
            have nd := ad.mp k1
            rw [k5] at nd
            have nd' : (List.map Prod.fst (s ++ [(b, x)] ++ e')).Nodup := nd
            rw [List.map_append, List.nodup_append, List.map_append] at nd'
            exact nd'.2.2 x (List.mem_append.mpr (Or.inl ha1)) x hx1 rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact ha1
        · have mem : x ∈ List.map Prod.fst (s ++ [(b, a)]) := k7 x hx1
          rw [List.map_append] at mem
          rcases List.mem_append.mp mem with g | g
          · exact g
          · simp at g
            subst g
            exfalso
            have nd := ad.mp k2
            rw [k5] at nd
            have nd' : (List.map Prod.snd (s ++ [(x, a)] ++ e')).Nodup := nd
            rw [List.map_append, List.nodup_append, List.map_append] at nd'
            exact nd'.2.2 x (List.mem_append.mpr (Or.inl hb)) x hx1 rfl

/- HOL4: !s x. renaming s /\ MEM (Tyvar x) (MAP SND s)
  ==> ?pfx sfx q. s = pfx ++ [Tyvar q,Tyvar x] ++ sfx /\ ~MEM (Tyvar x) (MAP SND pfx) -/
theorem renaming_imp :
    ∀ s x, «renaming» s ∧ MEM (Tyvar x) (MAP Prod.snd s) →
      ∃ pfx sfx q, s = pfx ++ [(Tyvar q, Tyvar x)] ++ sfx ∧ ¬ MEM (Tyvar x) (MAP Prod.snd pfx) := by
  open _root_.Aux.M15PartD in
  rintro s x ⟨h, m⟩
  obtain ⟨pfx, sfx, q, e, n⟩ := MEM_SPLIT_APPEND_SND_first s (Tyvar x) m
  have e' : s = pfx ++ [(q, Tyvar x)] ++ sfx := by rw [e]; simp
  obtain ⟨a, ha⟩ := h x (pfx.map Prod.snd) (sfx.map Prod.snd) ⟨by rw [e']; simp, n⟩
  have g := lookup_swap_split pfx sfx q (Tyvar x) n
  rw [← e', ha] at g
  have g' : Tyvar a = q := Option.some.inj g
  exact ⟨pfx, sfx, a, by rw [g', e'], n⟩

/- HOL4: !s. renaming s = renaming_compute s -/
theorem renaming_compute_eq :
    ∀ s, «renaming» s ↔ renaming_compute s := by
  open _root_.Aux.M15PartD in
  intro s
  constructor
  · intro h
    refine ev.mpr ?_
    rintro ⟨y, t⟩ m
    cases t with
    | Tyapp n ts => trivial
    | Tyvar a =>
      obtain ⟨pfx, sfx, q, e, n⟩ := renaming_imp s a ⟨h, mem_snd.mpr ⟨y, m⟩⟩
      have g := lookup_swap_split pfx sfx (Tyvar q) (Tyvar a) n
      rw [← e] at g
      simp only [g]
  · rintro h x pfx sfx ⟨e, _⟩
    have m : Tyvar x ∈ s.map Prod.snd := by rw [e]; simp
    obtain ⟨y, hy⟩ := mem_snd.mp m
    have k := ev.mp h _ hy
    cases g : ALOOKUP (s.map SWAP) (Tyvar x) with
    | none =>
      exact absurd (by rw [fst_swap]; exact m) ((_root_.Aux.ALOOKUP_none_iff _ _).mp g)
    | some t =>
      cases t with
      | Tyvar b => exact ⟨b, rfl⟩
      | Tyapp n ts => simp [g] at k

/- HOL4: !s. renaming s = !x. MEM (Tyvar x) (MAP SND s)
  ==> ?a. ALOOKUP (MAP SWAP s) (Tyvar x) = SOME (Tyvar a) -/
theorem renaming_eq :
    ∀ s, «renaming» s ↔
      ∀ x, MEM (Tyvar x) (MAP Prod.snd s) → ∃ a, ALOOKUP (MAP SWAP s) (Tyvar x) = some (Tyvar a) := by
  intro s
  constructor
  · intro h x m
    obtain ⟨pfx, sfx, e, n⟩ := _root_.Aux.M15PartD.split_first m
    exact h x pfx sfx ⟨e, n⟩
  · rintro h x pfx sfx ⟨e, _⟩
    exact h x (by show _ ∈ s.map Prod.snd; rw [e]; simp)

/- HOL4: !e. EVERY (λ(x,y). (?m n. (x = Tyvar m) /\ (y = Tyvar n))) e
  ==> renaming e -/
theorem renaming_imp' :
    ∀ e : Subst, EVERY (fun p => ∃ m n, p.1 = Tyvar m ∧ p.2 = Tyvar n) e → «renaming» e := by
  open _root_.Aux.M15PartD in
  intro e h
  refine (renaming_eq e).mpr (fun x m => ?_)
  cases g : ALOOKUP (MAP SWAP e) (Tyvar x) with
  | none =>
    exact absurd (by rw [fst_swap]; exact m) ((_root_.Aux.ALOOKUP_none_iff _ _).mp g)
  | some t =>
    obtain ⟨a, b, h1, _⟩ := ev.mp h _ (mem_swap.mp (_root_.Aux.ALOOKUP_some_mem _ _ _ g))
    exact ⟨a, congrArg some h1⟩

/- HOL4: !r. list_subset (clean_tysubst r) r -/
theorem list_subset_clean_tysubst :
    ∀ r, misc.list_subset (clean_tysubst r) r := by
  intro r
  exact _root_.Aux.M15PartD.ev.mpr (clean_tysubst_SUBSET r)

/- HOL4: !r x. MEM x (clean_tysubst r)
  = (ALOOKUP (MAP SWAP r) (SND x) = SOME (FST x) /\ SND x <> FST x /\ !a b. (SND x <> Tyapp a b )) -/
theorem clean_tysubst_ALOOKUP :
    ∀ r x, MEM x (clean_tysubst r) ↔
      ALOOKUP (MAP SWAP r) x.2 = some x.1 ∧ x.2 ≠ x.1 ∧ ∀ a b, x.2 ≠ Tyapp a b := by
  open _root_.Aux.M15PartD in
  rintro r ⟨a, b⟩
  show (a, b) ∈ clean_tysubst r ↔ ALOOKUP (r.map SWAP) b = some a ∧ b ≠ a ∧ ∀ n l, b ≠ Tyapp n l
  induction r with
  | nil => simp [clean_tysubst, ALOOKUP]
  | cons p l ih =>
    obtain ⟨t, u⟩ := p
    have look : ALOOKUP (((t, u) :: l).map SWAP) b =
        if u = b then some t else ALOOKUP (l.map SWAP) b := rfl
    rw [look]
    cases u with
    | Tyapp n ts =>
      have e : clean_tysubst ((t, Tyapp n ts) :: l) = clean_tysubst l := by rw [clean_tysubst]
      rw [e, ih]
      by_cases k : Tyapp n ts = b
      · subst k
        constructor
        · exact fun h => absurd rfl (h.2.2 n ts)
        · exact fun h => absurd rfl (h.2.2 n ts)
      · rw [if_neg k]
    | Tyvar v =>
      have e : (a, b) ∈ clean_tysubst ((t, Tyvar v) :: l) ↔
          (t ≠ Tyvar v ∧ a = t ∧ b = Tyvar v) ∨ ((a, b) ∈ clean_tysubst l ∧ b ≠ Tyvar v) := by
        rw [clean_tysubst]
        split
        · rename_i h
          rw [mem_FILTER]
          constructor
          · exact Or.inr
          · rintro (k | k)
            · exact absurd h k.1
            · exact k
        · rename_i h
          rw [List.mem_cons, mem_FILTER, Prod.mk.injEq]
          constructor
          · rintro (k | k)
            · exact Or.inl ⟨h, k⟩
            · exact Or.inr k
          · rintro (k | k)
            · exact Or.inl k.2
            · exact Or.inr k
      rw [e, ih]
      by_cases k : Tyvar v = b
      · subst k
        rw [if_pos rfl]
        constructor
        · rintro (⟨h1, rfl, _⟩ | h)
          · exact ⟨rfl, Ne.symm h1, fun _ _ h => by cases h⟩
          · exact absurd rfl h.2
        · rintro ⟨h1, h2, _⟩
          have h1 : t = a := Option.some.inj h1
          subst h1
          exact Or.inl ⟨Ne.symm h2, rfl, rfl⟩
      · rw [if_neg k]
        constructor
        · rintro (h | h)
          · exact absurd h.2.2.symm k
          · exact h.1
        · exact fun h => Or.inr ⟨h, Ne.symm k⟩

/- HOL4: !pfx a sfx q. ¬MEM (Tyvar a) (MAP SND pfx)
   ==> ~MEM (q,Tyvar a) (clean_tysubst (pfx ++ [(Tyvar a,Tyvar a)] ++ sfx)) -/
theorem clean_tysubst_NOT_MEM :
    ∀ (pfx : Subst) a sfx q, ¬ MEM (Tyvar a) (MAP Prod.snd pfx) →
      ¬ MEM (q, Tyvar a) (clean_tysubst (pfx ++ [(Tyvar a, Tyvar a)] ++ sfx)) := by
  intro pfx a sfx q n m
  obtain ⟨h1, h2, _⟩ := (clean_tysubst_ALOOKUP _ _).mp m
  have g := _root_.Aux.M15PartD.lookup_swap_split pfx sfx (Tyvar a) (Tyvar a) n
  exact h2 (Option.some.inj (g.symm.trans h1))

/- HOL4: !r c. ALL_DISTINCT (MAP SND (ren r c))
  /\ ALL_DISTINCT (MAP FST (ren r c)) -/
theorem ren_ALL_DISTINCT :
    ∀ r c, ALL_DISTINCT (MAP Prod.snd (ren r c)) ∧ ALL_DISTINCT (MAP Prod.fst (ren r c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  exact ⟨ad.mpr (rn_nd_snd r c), ad.mpr (rn_nd_fst r c)⟩

/- HOL4: !x y r c. MEM (Tyvar y,Tyvar x) (ren r c) ==> (~MEM y c /\ MEM x (list_inter c r)) -/
theorem ren_MEM :
    ∀ x y r c, MEM (Tyvar y, Tyvar x) (ren r c) → ¬ MEM y c ∧ MEM x (misc.list_inter c r) := by
  open _root_.Aux.M15PartD in
  intro x y r c h
  obtain ⟨z, e, hz⟩ := rn_snd.mp (mem_snd.mpr ⟨_, h⟩)
  exact ⟨(rn_fst (mem_fst.mpr ⟨_, h⟩)).2, mem_inter.mpr (tyvar_inj e ▸ hz)⟩

/- HOL4: !r c. EVERY (λx. ?y1 y2. x = (Tyvar y1,Tyvar y2)) (ren r c) -/
theorem ren_Tyvars :
    ∀ r c, EVERY (fun x => ∃ y1 y2, x = (Tyvar y1, Tyvar y2)) (ren r c) := by
  intro r c
  exact _root_.Aux.M15PartD.ev.mpr (fun _ => _root_.Aux.M15PartD.rn_tyvars)

/- HOL4: !r c. EVERY (λa. ?x. a = Tyvar x /\ MAX_LIST (MAP strlen (r++c)) < strlen x) (MAP FST (ren r c)) -/
theorem ren_strlen_FST :
    ∀ r c, EVERY (fun a => ∃ x, a = Tyvar x ∧ MAX_LIST (MAP strlen (r ++ c)) < strlen x)
      (MAP Prod.fst (ren r c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine ev.mpr (fun a ha => ?_)
  obtain ⟨x, e, l, _⟩ := rn_fst_len ha
  exact ⟨x, e, l⟩

/- HOL4: !r c x. MEM x (list_inter r c) = MEM (Tyvar x) (MAP SND (ren r c)) -/
theorem ren_MEM_SND :
    ∀ r c x, MEM x (misc.list_inter r c) ↔ MEM (Tyvar x) (MAP Prod.snd (ren r c)) := by
  open _root_.Aux.M15PartD in
  intro r c x
  constructor
  · exact fun h => rn_snd.mpr ⟨x, rfl, (mem_inter.mp h).symm⟩
  · intro h
    obtain ⟨z, e, hz⟩ := rn_snd.mp h
    exact mem_inter.mpr (tyvar_inj e ▸ hz.symm)

/- HOL4: ∀r c x. MEM x (c ∩ r) ⇔ MEM (Tyvar x) (MAP SND (ren r c)) -/
theorem ren_MEM_SND1 :
    ∀ r c x, MEM x (misc.list_inter c r) ↔ MEM (Tyvar x) (MAP Prod.snd (ren r c)) := by
  open _root_.Aux.M15PartD in
  intro r c x
  exact Iff.trans (mem_inter.trans (And.comm.trans mem_inter.symm)) (ren_MEM_SND r c x)

/- HOL4: !r c. NULL (list_inter (MAP FST (ren r c)) (MAP SND (ren r c))) -/
theorem ren_disj_dom_img :
    ∀ r c, NULL (misc.list_inter (MAP Prod.fst (ren r c)) (MAP Prod.snd (ren r c))) := by
  intro r c
  exact _root_.Aux.M15PartD.ni.mpr (fun _ => _root_.Aux.M15PartD.rn_disj)

/- HOL4: !r c. EVERY (UNCURRY $<>) (ren r c) -/
theorem ren_diff :
    ∀ r c, EVERY (fun p => p.1 ≠ p.2) (ren r c) := by
  intro r c
  exact _root_.Aux.M15PartD.ev.mpr (fun _ => _root_.Aux.M15PartD.rn_diff)

/- HOL4: !r c. NULL (list_inter (MAP FST (ren r c)) (MAP Tyvar c)) -/
theorem ren_disj_img_c :
    ∀ r c, NULL (misc.list_inter (MAP Prod.fst (ren r c)) (MAP Tyvar c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp k
  exact (rn_fst hu).2 hx

/- HOL4: !r c. NULL (list_inter (MAP ((TYPE_SUBST (ren r c)) o $Tyvar) r) (MAP Tyvar c)) -/
theorem ren_disj_dom_img2 :
    ∀ r c, NULL (misc.list_inter (MAP (TYPE_SUBST (ren r c) ∘ Tyvar) r) (MAP Tyvar c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨y, hy, e⟩ := List.mem_map.mp k
  have e : Tyvar y = TYPE_SUBST (rn r c) (Tyvar x) := e
  by_cases g : x ∈ c
  · obtain ⟨a, ea, _, _, n⟩ := rn_in g hx
    exact n (tyvar_inj (e.trans ea) ▸ hy)
  · rw [rn_out (fun k => g k.1)] at e
    exact g (tyvar_inj e ▸ hy)

/- HOL4: !r c. NULL (list_inter (MAP FST (ren r c)) (MAP Tyvar r)) -/
theorem ren_disj_img_r :
    ∀ r c, NULL (misc.list_inter (MAP Prod.fst (ren r c)) (MAP Tyvar r)) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp k
  exact (rn_fst hu).1 hx

/- HOL4: !f. SWAP o (f ## f) = (f ## f) o SWAP -/
theorem SWAP_PAIR_MAP_COMM {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ f : α → β, SWAP ∘ PAIR_MAP f f = PAIR_MAP f f ∘ SWAP := by
  intro f
  funext x
  rcases x with ⟨a,b⟩
  rfl

/- HOL4: !v x r c. MEM (v,x) (ren r c)
    = (ALOOKUP (MAP SWAP (ren r c)) x = SOME v) -/
theorem ren_ALOOKUP :
    ∀ v x r c, MEM (v,x) (ren r c) ↔ ALOOKUP (MAP SWAP (ren r c)) x = some v := by
  open _root_.Aux.M15PartD in
  intro v x r c
  exact ((lookup_iff (by rw [fst_swap]; exact rn_nd_snd r c) x v).trans mem_swap).symm

/- HOL4: !x r c. (!v. ~MEM (v,x) (ren r c))
    = (ALOOKUP (MAP SWAP (ren r c)) x = NONE) -/
theorem ren_ALOOKUP_NONE :
    ∀ x r c, (∀ v, ¬ MEM (v,x) (ren r c)) ↔ ALOOKUP (MAP SWAP (ren r c)) x = none := by
  open _root_.Aux.M15PartD in
  intro x r c
  rw [_root_.Aux.ALOOKUP_none_iff, fst_swap, mem_snd]
  exact not_exists.symm

/- HOL4: !r c x k.
  TYPE_SUBST (ren r c) (Tyvar x) = k
  <=> MEM (k,Tyvar x) (ren r c) \/
  (~MEM (Tyvar x) (MAP SND (ren r c))  /\ k = Tyvar x) -/
theorem ren_INJ1 :
    ∀ r c x k, TYPE_SUBST (ren r c) (Tyvar x) = k ↔
      MEM (k, Tyvar x) (ren r c) ∨ ¬ MEM (Tyvar x) (MAP Prod.snd (ren r c)) ∧ k = Tyvar x := by
  open _root_.Aux.M15PartD in
  intro r c x k
  rw [ts_var]
  constructor
  · rintro rfl
    by_cases m : Tyvar x ∈ (ren r c).map Prod.snd
    · obtain ⟨a, ha⟩ := mem_snd.mp m
      rw [ra_mem (s := ren r c) (rn_nd_snd r c) ha]
      exact Or.inl ha
    · exact Or.inr ⟨m, ra_not m _⟩
  · rintro (m | ⟨m, rfl⟩)
    · exact ra_mem (rn_nd_snd r c) m _
    · exact ra_not m _

/- HOL4: ∀r c x k. MEM (k,Tyvar x) (ren r c) ∨ ¬(MEM x r ∧ MEM x c) ∧ k = Tyvar x ⇔ TYPE_SUBST (ren r c) (Tyvar x) = k -/
theorem ren_INJ :
    ∀ r c x k, MEM (k, Tyvar x) (ren r c) ∨ ¬ (MEM x r ∧ MEM x c) ∧ k = Tyvar x ↔
      TYPE_SUBST (ren r c) (Tyvar x) = k := by
  open _root_.Aux.M15PartD in
  intro r c x k
  have e : MEM x r ∧ MEM x c ↔ MEM (Tyvar x) (MAP Prod.snd (ren r c)) :=
    mem_inter.symm.trans (ren_MEM_SND r c x)
  rw [e]
  exact (ren_INJ1 r c x k).symm

/- HOL4: !r c x. MEM x (list_complement c r) \/ MEM x (list_complement r c) ==>
  TYPE_SUBST (ren r c) (Tyvar x) = (Tyvar x) -/
theorem ren_ID :
    ∀ r c x, MEM x (list_complement c r) ∨ MEM x (list_complement r c) →
      TYPE_SUBST (ren r c) (Tyvar x) = Tyvar x := by
  open _root_.Aux.M15PartD in
  intro r c x h
  refine rn_out (fun k => ?_)
  rcases h with h | h
  · exact (mem_compl.mp h).2 k.2
  · exact (mem_compl.mp h).2 k.1

/- HOL4: !r c. renaming (ren r c) -/
theorem ren_renaming :
    ∀ r c, «renaming» (ren r c) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine renaming_imp' _ (ev.mpr (fun p hp => ?_))
  obtain ⟨a, b, rfl⟩ := rn_tyvars hp
  exact ⟨a, b, rfl, rfl⟩

/- HOL4: !r rc c. NULL (list_inter (MAP SND (ren (list_complement r rc) c)) (MAP Tyvar rc)) -/
theorem ren_list_complement :
    ∀ r rc c, NULL (misc.list_inter (MAP Prod.snd (ren (list_complement r rc) c)) (MAP Tyvar rc)) := by
  open _root_.Aux.M15PartD in
  intro r rc c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp k
  obtain ⟨y, e, _, hy⟩ := rn_snd.mp hu
  exact (mem_compl.mp hy).2 (tyvar_inj e ▸ hx)

/- HOL4: (!r c1 c2. NULL (list_inter (MAP FST (ren r (LIST_UNION c1 c2))) (MAP Tyvar c1)))
   /\ !r c1 c2. NULL (list_inter (MAP FST (ren r (LIST_UNION c1 c2))) (MAP Tyvar c2)) -/
theorem ren_LIST_UNION :
    (∀ r c1 c2, NULL (misc.list_inter (MAP Prod.fst (ren r (LIST_UNION c1 c2))) (MAP Tyvar c1))) ∧
    (∀ r c1 c2, NULL (misc.list_inter (MAP Prod.fst (ren r (LIST_UNION c1 c2))) (MAP Tyvar c2))) := by
  open _root_.Aux.M15PartD in
  constructor
  · intro r c1 c2
    refine ni.mpr (fun u hu k => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp k
    exact (rn_fst hu).2 (mem_UNION.mpr (Or.inl hx))
  · intro r c1 c2
    refine ni.mpr (fun u hu k => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp k
    exact (rn_fst hu).2 (mem_UNION.mpr (Or.inr hx))

/- HOL4: !p s. is_const_or_type p ==>
  LR_TYPE_SUBST (FILTER (λx. MEM (SND x) (MAP Tyvar (FV p))) s) p
  = LR_TYPE_SUBST s p -/
theorem LR_TYPE_SUBST_FILTER_SND_tyvars :
    ∀ p s, is_const_or_type p →
      LR_TYPE_SUBST (FILTER (fun x => MEM x.2 (MAP Tyvar (FV p))) s) p = LR_TYPE_SUBST s p := by
  open _root_.Aux.M15PartD in
  intro p s h
  refine lr_congr _ _ p h (fun x hx => ?_)
  rw [ts_var, ts_var]
  exact ra_filter (fun u => u ∈ List.map Tyvar (FV p)) s _ _ (List.mem_map_of_mem hx)

/- HOL4: !x y r c. is_const_or_type x ==>
    MEM y (MAP (TYPE_SUBST (ren r c) o Tyvar) (FV x)) = MEM y (MAP Tyvar (FV (LR_TYPE_SUBST (ren r c) x))) -/
theorem FV_renaming_comm :
    ∀ x y r c, is_const_or_type x →
      (MEM y (MAP (TYPE_SUBST (ren r c) ∘ Tyvar) (FV x)) ↔
        MEM y (MAP Tyvar (FV (LR_TYPE_SUBST (ren r c) x)))) := by
  open _root_.Aux.M15PartD in
  intro x y r c h
  have key := fv_ts_iff (rn r c) (rn_ts_tyvar r c) x h
  constructor
  · intro m
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp m
    obtain ⟨a, ha⟩ := rn_ts_tyvar r c v
    exact List.mem_map.mpr ⟨a, (key a).mpr ⟨v, hv, ha⟩, ha.symm⟩
  · intro m
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp m
    obtain ⟨v, hv, e⟩ := (key a).mp ha
    exact List.mem_map.mpr ⟨v, hv, e⟩

/- HOL4: !x tv l1 l2. MEM x tv ==>
  TYPE_SUBST (FILTER (λx. MEM (SND x) (MAP Tyvar (tv))) l1 ++ FILTER (λx. ~MEM (SND x) (MAP Tyvar (tv))) l2) (Tyvar x)
  = TYPE_SUBST l1 (Tyvar x) -/
theorem TYPE_SUBST_FILTER_MEM1 :
    ∀ x tv l1 l2, MEM x tv →
      TYPE_SUBST (FILTER (fun x => MEM x.2 (MAP Tyvar tv)) l1 ++
        FILTER (fun x => ¬ MEM x.2 (MAP Tyvar tv)) l2) (Tyvar x) = TYPE_SUBST l1 (Tyvar x) := by
  open _root_.Aux.M15PartD in
  intro x tv l1 l2 h
  have hx : Tyvar x ∈ List.map Tyvar tv := List.mem_map_of_mem h
  have f := ra_filter (fun u => u ∈ List.map Tyvar tv) l1 (Tyvar x) (Tyvar x) hx
  rw [ts_var, ts_var, ra_append]
  split
  · exact f
  · rename_i n
    refine Eq.trans (ra_not (fun k => ?_) _) (Eq.trans (ra_not n _).symm f)
    obtain ⟨a, ha⟩ := mem_snd.mp k
    exact (mem_FILTER.mp ha).2 hx

/- HOL4: !x tv l1 l2. ~MEM x tv ==>
  TYPE_SUBST (FILTER (λx. MEM (SND x) (MAP Tyvar tv)) l1
    ++ FILTER (λx. ~MEM (SND x) (MAP Tyvar tv)) l2) (Tyvar x)
  = TYPE_SUBST l2 (Tyvar x) -/
theorem TYPE_SUBST_FILTER_MEM2 :
    ∀ x tv l1 l2, ¬ MEM x tv →
      TYPE_SUBST (FILTER (fun x => MEM x.2 (MAP Tyvar tv)) l1 ++
        FILTER (fun x => ¬ MEM x.2 (MAP Tyvar tv)) l2) (Tyvar x) = TYPE_SUBST l2 (Tyvar x) := by
  open _root_.Aux.M15PartD in
  intro x tv l1 l2 h
  have hx : ¬ Tyvar x ∈ List.map Tyvar tv := by
    intro k
    obtain ⟨y, hy, e⟩ := List.mem_map.mp k
    exact h (tyvar_inj e ▸ hy)
  rw [ts_var, ts_var, ra_append, if_neg]
  · exact ra_filter (fun u => ¬ u ∈ List.map Tyvar tv) l2 (Tyvar x) (Tyvar x) hx
  · intro k
    obtain ⟨a, ha⟩ := mem_snd.mp k
    exact hx (mem_FILTER.mp ha).2

/- HOL4: ∀s r c x. MEM x ((r \ s) ∩ (s ∪ c)) ⇔ MEM (Tyvar x) (MAP SND (ren (r \ s) (s ∪ c))) -/
theorem ren_MEM_SND_compl_union :
    ∀ s r c x, MEM x (misc.list_inter (list_complement r s) (LIST_UNION s c)) ↔
      MEM (Tyvar x) (MAP Prod.snd (ren (list_complement r s) (LIST_UNION s c))) := by
  intro s r c x
  exact ren_MEM_SND _ _ x

/- HOL4: ∀s r c x. MEM x ((s ∪ c) \ (r \ s)) ∨ MEM x ((r \ s) \ (s ∪ c)) ⇒ TYPE_SUBST (ren (r \ s) (s ∪ c)) (Tyvar x) = Tyvar x -/
theorem ren_ID_compl_union :
    ∀ s r c x, MEM x (list_complement (LIST_UNION s c) (list_complement r s)) ∨
      MEM x (list_complement (list_complement r s) (LIST_UNION s c)) →
      TYPE_SUBST (ren (list_complement r s) (LIST_UNION s c)) (Tyvar x) = Tyvar x := by
  intro s r c x
  exact ren_ID _ _ x

/- HOL4: !r c x y.
    MEM x (LIST_UNION r c) /\ MEM y (LIST_UNION r c)
    /\ ~MEM x (list_inter r c) /\ ~MEM y (list_inter r c)
    /\ TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y)
    ==> x = y -/
theorem ren_TYPE_SUBST_INJ1 :
    ∀ r c x y, MEM x (LIST_UNION r c) ∧ MEM y (LIST_UNION r c) ∧
      ¬ MEM x (misc.list_inter r c) ∧ ¬ MEM y (misc.list_inter r c) ∧
      TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y) → x = y := by
  open _root_.Aux.M15PartD in
  rintro r c x y ⟨hx, hy, _, _, e⟩
  exact rn_inj (mem_UNION.mp hx) (mem_UNION.mp hy) e

/- HOL4: !r c x y. MEM x (list_inter r c) /\ MEM y (list_inter r c)
    /\ TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y)
    ==> x = y -/
theorem ren_TYPE_SUBST_INJ2 :
    ∀ r c x y, MEM x (misc.list_inter r c) ∧ MEM y (misc.list_inter r c) ∧
      TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y) → x = y := by
  open _root_.Aux.M15PartD in
  rintro r c x y ⟨hx, hy, e⟩
  exact rn_inj (Or.inl (mem_inter.mp hx).1) (Or.inl (mem_inter.mp hy).1) e

/- HOL4: !r c x y.
    MEM x (list_inter r c)
    /\ ~MEM y (list_inter r c) /\ MEM y (LIST_UNION r c)
    /\ TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y)
    ==> x = y -/
theorem ren_TYPE_SUBST_INJ3 :
    ∀ r c x y, MEM x (misc.list_inter r c) ∧ ¬ MEM y (misc.list_inter r c) ∧
      MEM y (LIST_UNION r c) ∧
      TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y) → x = y := by
  open _root_.Aux.M15PartD in
  rintro r c x y ⟨hx, _, hy, e⟩
  exact rn_inj (Or.inl (mem_inter.mp hx).1) (mem_UNION.mp hy) e

/- HOL4: !r c x y.
    MEM x (LIST_UNION r c) /\ MEM y (LIST_UNION r c)
    /\ TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y)
    ==> x = y -/
theorem ren_TYPE_SUBST_INJ :
    ∀ r c x y, MEM x (LIST_UNION r c) ∧ MEM y (LIST_UNION r c) ∧
      TYPE_SUBST (ren r c) (Tyvar x) = TYPE_SUBST (ren r c) (Tyvar y) → x = y := by
  open _root_.Aux.M15PartD in
  rintro r c x y ⟨hx, hy, e⟩
  exact rn_inj (mem_UNION.mp hx) (mem_UNION.mp hy) e

/- HOL4: !f a b x. (!x y. (MEM x a \/ MEM x b) /\ (MEM y a \/ MEM y b) ==> f x = f y ==> x = y) ==>
  (MEM x (MAP f (list_complement a b))) = MEM x (list_complement (MAP f a) (MAP f b)) -/
theorem list_complement_MAP_INJ1 {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (f : α → β) (a b : List α) (x : β),
      (∀ x y, (MEM x a ∨ MEM x b) ∧ (MEM y a ∨ MEM y b) → f x = f y → x = y) →
      (MEM x (MAP f (list_complement a b)) ↔ MEM x (list_complement (MAP f a) (MAP f b))) := by
  intro f a b x h
  exact _root_.Aux.M15PartD.compl_map f a b h x

/- HOL4: !r s c x. let sigma = ren (list_complement r s) (LIST_UNION s c) in
  MEM (Tyvar x) (MAP (TYPE_SUBST sigma o Tyvar) (list_complement r s))
  = MEM (Tyvar x) (list_complement (MAP (TYPE_SUBST sigma o Tyvar) r) (MAP (TYPE_SUBST sigma o Tyvar) s)) -/
theorem ren_MEM_list_complement :
    ∀ r s c x,
      let sigma := ren (list_complement r s) (LIST_UNION s c)
      MEM (Tyvar x) (MAP (TYPE_SUBST sigma ∘ Tyvar) (list_complement r s)) ↔
        MEM (Tyvar x) (list_complement (MAP (TYPE_SUBST sigma ∘ Tyvar) r)
          (MAP (TYPE_SUBST sigma ∘ Tyvar) s)) := by
  open _root_.Aux.M15PartD in
  intro r s c x sigma
  have k : ∀ z, z ∈ r ∨ z ∈ s → z ∈ list_complement r s ∨ z ∈ LIST_UNION s c := by
    intro z hz
    by_cases m : z ∈ s
    · exact Or.inr (mem_UNION.mpr (Or.inl m))
    · exact Or.inl (mem_compl.mpr ⟨hz.resolve_right m, m⟩)
  exact compl_map (TYPE_SUBST sigma ∘ Tyvar) r s
    (fun u v h e => rn_inj (k u h.1) (k v h.2) e) (Tyvar x)

/- HOL4: !r c. ALL_DISTINCT (MAP SND (renn r c))
  /\ ALL_DISTINCT (MAP FST (renn r c)) -/
theorem renn_ALL_DISTINCT :
    ∀ r c, ALL_DISTINCT (MAP Prod.snd (renn r c)) ∧ ALL_DISTINCT (MAP Prod.fst (renn r c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  exact ⟨ad.mpr (rnn_nd_snd r c), ad.mpr (rnn_nd_fst r c)⟩

/- HOL4: !r c. EVERY (λx. ?y1 y2. x = (Tyvar y1,Tyvar y2)) (renn r c) -/
theorem renn_Tyvars :
    ∀ r c, EVERY (fun x => ∃ y1 y2, x = (Tyvar y1, Tyvar y2)) (renn r c) := by
  intro r c
  exact _root_.Aux.M15PartD.ev.mpr (fun _ => _root_.Aux.M15PartD.rnn_tyvars)

/- HOL4: !r c. EVERY (UNCURRY $<>) (renn r c) -/
theorem renn_diff :
    ∀ r c, EVERY (fun p => p.1 ≠ p.2) (renn r c) := by
  intro r c
  exact _root_.Aux.M15PartD.ev.mpr (fun _ => _root_.Aux.M15PartD.rnn_diff)

/- HOL4: !r c. set (MAP SWAP (renn r c)) = set (renn r c) -/
theorem renn_set_MAP_SWAP :
    ∀ r c, LIST_TO_SET (MAP SWAP (renn r c)) = LIST_TO_SET (renn r c) := by
  intro r c
  exact _root_.Aux.M15PartD.setExt (fun _ => _root_.Aux.M15PartD.rnn_swap (r := r) (c := c))

/- HOL4: !r c x. MEM x (MAP SWAP (renn r c)) <=> MEM x (renn r c) -/
theorem renn_MEM_MAP_SWAP :
    ∀ r c x, MEM x (MAP SWAP (renn r c)) ↔ MEM x (renn r c) := by
  intro r c x
  exact _root_.Aux.M15PartD.rnn_swap (r := r) (c := c)

/- HOL4: var_renaming (renn r c) -/
theorem renn_var_renaming (r c : List mlstring) :
    var_renaming (renn r c) := by
  open _root_.Aux.M15PartD in
  refine (var_renaming_eq _).mpr ⟨⟨setExt (fun u => ?_), renn_diff r c, (renn_ALL_DISTINCT r c).1⟩,
    renn_Tyvars r c⟩
  exact (rnn_fst (r := r) (c := c)).trans (Or.comm.trans (rnn_snd (r := r) (c := c)).symm)

/- HOL4: !r c x y. MEM (x,y) (renn r c) <=> MEM (y,x) (renn r c) -/
theorem renn_MEM :
    ∀ r c x y, MEM (x,y) (renn r c) ↔ MEM (y,x) (renn r c) := by
  intro r c x y
  exact _root_.Aux.M15PartD.rnn_sym (r := r) (c := c)

/- HOL4: !r c x. MEM x (MAP FST (renn r c)) <=> MEM x (MAP SND (renn r c)) -/
theorem renn_MAP_FST_SND :
    ∀ r c x, MEM x (MAP Prod.fst (renn r c)) ↔ MEM x (MAP Prod.snd (renn r c)) := by
  intro r c x
  exact _root_.Aux.M15PartD.set_mem (var_renaming_MAP_FST_SND _ (renn_var_renaming r c)) x

/- HOL4: !r c x y. TYPE_SUBST (renn r c) (Tyvar x) = (Tyvar y)
  ==> TYPE_SUBST (renn r c) (Tyvar y) = (Tyvar x) -/
theorem renn_bij :
    ∀ r c x y, TYPE_SUBST (renn r c) (Tyvar x) = Tyvar y → TYPE_SUBST (renn r c) (Tyvar y) = Tyvar x := by
  intro r c x y h
  exact var_renaming_SWAP_inverse _ x y ⟨renn_var_renaming r c, renn_set_MAP_SWAP r c, h⟩

/- HOL4: !r c x y z.
  TYPE_SUBST (renn r c) (Tyvar x) = (Tyvar z)
  /\ TYPE_SUBST (renn r c) (Tyvar y) = (Tyvar z)
  ==> x = y -/
theorem renn_bij2 :
    ∀ r c x y z, TYPE_SUBST (renn r c) (Tyvar x) = Tyvar z ∧
      TYPE_SUBST (renn r c) (Tyvar y) = Tyvar z → x = y := by
  rintro r c x y z ⟨h1, h2⟩
  exact _root_.Aux.M15PartD.tyvar_inj
    (var_renaming_inj _ _ _ ⟨renn_var_renaming r c, h1.trans h2.symm⟩)

/- HOL4: !r c x. ?a. TYPE_SUBST (renn r c) (Tyvar x) = Tyvar a -/
theorem renn_Tyvars_TYPE_SUBST :
    ∀ r c x, ∃ a, TYPE_SUBST (renn r c) (Tyvar x) = Tyvar a := by
  intro r c x
  exact var_renaming_TYPE_SUBST_Tyvar _ x _ ⟨renn_var_renaming r c, rfl⟩

/- HOL4: !r c x y.
  TYPE_SUBST (renn r c) (Tyvar x)
  = TYPE_SUBST (renn r c) (Tyvar y)
  ==> x = y -/
theorem renn_bij3 :
    ∀ r c x y, TYPE_SUBST (renn r c) (Tyvar x) = TYPE_SUBST (renn r c) (Tyvar y) → x = y := by
  intro r c x y h
  exact _root_.Aux.M15PartD.tyvar_inj (var_renaming_inj _ _ _ ⟨renn_var_renaming r c, h⟩)

/- HOL4: !r c x. TYPE_SUBST (renn r c) (TYPE_SUBST (renn r c) (Tyvar x)) = Tyvar x -/
theorem renn_TYPE_SUBST_inverse :
    ∀ r c x, TYPE_SUBST (renn r c) (TYPE_SUBST (renn r c) (Tyvar x)) = Tyvar x := by
  intro r c x
  exact var_renaming_SWAP_inverse' _ x ⟨renn_var_renaming r c, renn_set_MAP_SWAP r c⟩

/- HOL4: !r c x. is_const_or_type x ==> LR_TYPE_SUBST (renn r c) (LR_TYPE_SUBST (renn r c) x) = x -/
theorem renn_LR_TYPE_SUBST_inverse :
    ∀ r c x, is_const_or_type x → LR_TYPE_SUBST (renn r c) (LR_TYPE_SUBST (renn r c) x) = x := by
  open _root_.Aux.M15PartD in
  intro r c x h
  have k := ts_inverse (renn r c) (renn r c) (renn_TYPE_SUBST_inverse r c)
  refine node_cases (P := fun x => LR_TYPE_SUBST (renn r c) (LR_TYPE_SUBST (renn r c) x) = x) x h ?_ ?_
  · intro ty; rw [lr_inl, lr_inl, k]
  · intro n ty; rw [lr_const, lr_const, k]

/- HOL4: !r c x. ?a. TYPE_SUBST (ren r c) (Tyvar x) = Tyvar a -/
theorem ren_Tyvars_TYPE_SUBST :
    ∀ r c x, ∃ a, TYPE_SUBST (ren r c) (Tyvar x) = Tyvar a := by
  intro r c x
  exact _root_.Aux.M15PartD.rn_ts_tyvar r c x

/- HOL4: !x t.
  MEM x (FV (LR_TYPE_SUBST (ren r c) t)) /\ is_const_or_type t
  ==> ?y. MEM y (FV t) /\ TYPE_SUBST (ren r c) (Tyvar y) = Tyvar x -/
theorem MEM_FV_LR_TYPE_SUBST_ren_imp (r c : List mlstring) :
    ∀ x t, MEM x (FV (LR_TYPE_SUBST (ren r c) t)) ∧ is_const_or_type t →
      ∃ y, MEM y (FV t) ∧ TYPE_SUBST (ren r c) (Tyvar y) = Tyvar x := by
  rintro x t ⟨m, h⟩
  exact (_root_.Aux.M15PartD.fv_ts_iff _ (ren_Tyvars_TYPE_SUBST r c) t h x).mp m

/- HOL4: !x t r c. MEM x (FV (LR_TYPE_SUBST (renn r c) t)) /\ is_const_or_type t
  ==> ?y. MEM y (FV t) /\ TYPE_SUBST (renn r c) (Tyvar y) = Tyvar x -/
theorem MEM_FV_LR_TYPE_SUBST_renn_imp :
    ∀ x t r c, MEM x (FV (LR_TYPE_SUBST (renn r c) t)) ∧ is_const_or_type t →
      ∃ y, MEM y (FV t) ∧ TYPE_SUBST (renn r c) (Tyvar y) = Tyvar x := by
  rintro x t r c ⟨m, h⟩
  exact (_root_.Aux.M15PartD.fv_ts_iff _ (renn_Tyvars_TYPE_SUBST r c) t h x).mp m

/- HOL4: !r c x. MEM x (LIST_UNION r c) ==>
  MEM x (list_inter r c) = MEM (Tyvar x) (MAP SND (renn r c)) -/
theorem renn_MEM_SND :
    ∀ r c x, MEM x (LIST_UNION r c) →
      (MEM x (misc.list_inter r c) ↔ MEM (Tyvar x) (MAP Prod.snd (renn r c))) := by
  open _root_.Aux.M15PartD in
  intro r c x h
  constructor
  · intro m
    exact (rnn_snd (r := r) (c := c)).mpr (Or.inl ((ren_MEM_SND r c x).mp m))
  · intro m
    apply Classical.byContradiction
    intro n
    exact rnn_not_snd (mem_UNION.mp h) (fun k => n (mem_inter.mpr k.symm)) m

/- HOL4: ∀s r c x. MEM x ((r \ s) ∪ (s ∪ c)) ⇒ (MEM x ((r \ s) ∩ (s ∪ c)) ⇔ MEM (Tyvar x) (MAP SND (renn (r \ s) (s ∪ c)))) -/
theorem renn_MEM_SND_compl_union :
    ∀ s r c x, MEM x (LIST_UNION (list_complement r s) (LIST_UNION s c)) →
      (MEM x (misc.list_inter (list_complement r s) (LIST_UNION s c)) ↔
        MEM (Tyvar x) (MAP Prod.snd (renn (list_complement r s) (LIST_UNION s c)))) := by
  intro s r c x
  exact renn_MEM_SND _ _ x

/- HOL4: !r c x. MEM x (list_complement r c) \/ MEM x (list_complement c r)
  ==> TYPE_SUBST (renn r c) (Tyvar x) = Tyvar x -/
theorem renn_ID :
    ∀ r c x, MEM x (list_complement r c) ∨ MEM x (list_complement c r) →
      TYPE_SUBST (renn r c) (Tyvar x) = Tyvar x := by
  open _root_.Aux.M15PartD in
  rintro r c x (h | h)
  · exact rnn_out (Or.inl (mem_compl.mp h).1) (fun k => (mem_compl.mp h).2 k.1)
  · exact rnn_out (Or.inr (mem_compl.mp h).1) (fun k => (mem_compl.mp h).2 k.2)

/- HOL4: !r s c t. is_const_or_type t
  /\ list_subset (FV t) s
  ==> LR_TYPE_SUBST (renn (list_complement r s) (LIST_UNION s c)) t = t -/
theorem renn_ID_LR_TYPE_SUBST :
    ∀ r s c t, is_const_or_type t ∧ misc.list_subset (FV t) s →
      LR_TYPE_SUBST (renn (list_complement r s) (LIST_UNION s c)) t = t := by
  open _root_.Aux.M15PartD in
  rintro r s c t ⟨h, l⟩
  exact lr_id _ t h (fun x hx => rnn_id_s (ev.mp l x hx))

/- HOL4: !r s c. NULL (list_inter (MAP SND (renn (list_complement r s) (LIST_UNION s c))) (MAP Tyvar s)) -/
theorem renn_disj_dom_s :
    ∀ r s c, NULL (misc.list_inter
      (MAP Prod.snd (renn (list_complement r s) (LIST_UNION s c))) (MAP Tyvar s)) := by
  open _root_.Aux.M15PartD in
  intro r s c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp k
  exact rnn_not_snd (Or.inr (mem_UNION.mpr (Or.inl hx))) (fun k => (mem_compl.mp k.2).2 hx) hu

/- HOL4: !r s c. NULL (list_inter (MAP ((TYPE_SUBST (renn (list_complement r s) (LIST_UNION s c))) o $Tyvar) (list_complement r s)) (MAP Tyvar s)) -/
theorem renn_disj_dom_img2 :
    ∀ r s c, NULL (misc.list_inter
      (MAP (TYPE_SUBST (renn (list_complement r s) (LIST_UNION s c)) ∘ Tyvar)
        (list_complement r s)) (MAP Tyvar s)) := by
  open _root_.Aux.M15PartD in
  intro r s c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨y, hy, e⟩ := List.mem_map.mp k
  have e : Tyvar y = TYPE_SUBST (rnn (list_complement r s) (LIST_UNION s c)) (Tyvar x) := e
  have ys := rnn_id_s (r := r) (c := c) hy
  have xy := renn_bij3 (list_complement r s) (LIST_UNION s c) x y (e.symm.trans ys.symm)
  exact (mem_compl.mp hx).2 (xy ▸ hy)

/- HOL4: !r c. NULL (list_inter (MAP ((TYPE_SUBST (renn r c)) o $Tyvar) (list_inter r c)) (MAP Tyvar c)) -/
theorem renn_disj_dom_img3 :
    ∀ r c, NULL (misc.list_inter
      (MAP (TYPE_SUBST (renn r c) ∘ Tyvar) (misc.list_inter r c)) (MAP Tyvar c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨y, hy, e⟩ := List.mem_map.mp k
  have e : Tyvar y = TYPE_SUBST (rnn r c) (Tyvar x) := e
  obtain ⟨a, ea, _, n⟩ := rnn_in (mem_inter.mp hx).2 (mem_inter.mp hx).1
  exact n (tyvar_inj (e.trans ea) ▸ hy)

/- HOL4: !r c. NULL (list_inter (MAP ((TYPE_SUBST (renn r c)) o $Tyvar) r) (MAP Tyvar c)) -/
theorem renn_disj_dom_img4 :
    ∀ r c, NULL (misc.list_inter (MAP (TYPE_SUBST (renn r c) ∘ Tyvar) r) (MAP Tyvar c)) := by
  open _root_.Aux.M15PartD in
  intro r c
  refine ni.mpr (fun u hu k => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  obtain ⟨y, hy, e⟩ := List.mem_map.mp k
  have e : Tyvar y = TYPE_SUBST (rnn r c) (Tyvar x) := e
  by_cases g : x ∈ c
  · obtain ⟨a, ea, _, n⟩ := rnn_in g hx
    exact n (tyvar_inj (e.trans ea) ▸ hy)
  · rw [rnn_out (Or.inl hx) (fun k => g k.1)] at e
    exact g (tyvar_inj e ▸ hy)

/- HOL4: !r s c y x. let sigma = renn (list_complement r s) (LIST_UNION s c) in
  MEM y r /\ TYPE_SUBST sigma (Tyvar y) = Tyvar x
  /\ ~MEM x s
  ==> ~MEM (Tyvar x) (MAP ((TYPE_SUBST sigma) o Tyvar) s) -/
theorem renn_compl_union_TYPE_SUBST_s :
    ∀ r s c y x,
      let sigma := renn (list_complement r s) (LIST_UNION s c)
      MEM y r ∧ TYPE_SUBST sigma (Tyvar y) = Tyvar x ∧ ¬ MEM x s →
        ¬ MEM (Tyvar x) (MAP (TYPE_SUBST sigma ∘ Tyvar) s) := by
  open _root_.Aux.M15PartD in
  rintro r s c y x sigma ⟨_, _, n⟩ m
  obtain ⟨z, hz, e⟩ := List.mem_map.mp m
  have e : TYPE_SUBST (rnn (list_complement r s) (LIST_UNION s c)) (Tyvar z) = Tyvar x := e
  rw [rnn_id_s hz] at e
  exact n (tyvar_inj e ▸ hz)

end holSyntaxRenamingTyvar
