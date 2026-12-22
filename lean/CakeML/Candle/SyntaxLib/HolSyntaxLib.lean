/-
  Translation of CakeML `candle/syntax-lib/holSyntaxLibScript.sml` (milestone 2).
  Everything of HOL4 theory `holSyntaxLib` is in namespace `holSyntaxLib`; the constructors
  `Clash` and `Result` of `result` are exported.
  Ancestors: mlstring.
  Notes:
  * `RESULT (Clash t)` and `CLASH (Result t)` have no clause in HOL4 and the saved theorems say
    nothing about them: they are the opaque values `RESULT_unspec t` / `CLASH_unspec t`
    (one unknown value per argument, ALLOW_OPAQUE.txt).
-/
import CakeML.Basis.Pure.Mlstring
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace holSyntaxLib
open HOL mlstring

/- HOL4: Definition ALPHAVARS_def:
  (ALPHAVARS [] tmp ⇔ (FST tmp = SND tmp)) ∧
  (ALPHAVARS (tp::oenv) tmp ⇔
    (tmp = tp) ∨
    (FST tp ≠ FST tmp) ∧ (SND tp ≠ SND tmp) ∧ ALPHAVARS oenv tmp) -/
def ALPHAVARS {α : Type} : List (α × α) → α × α → Prop
  | [], tmp => tmp.1 = tmp.2
  | tp :: oenv, tmp => tmp = tp ∨ (tp.1 ≠ tmp.1 ∧ tp.2 ≠ tmp.2 ∧ ALPHAVARS oenv tmp)

/- HOL4: Theorem ALPHAVARS_REFL:
   ∀env t. EVERY (UNCURRY $=) env ==> ALPHAVARS env (t,t) -/
theorem ALPHAVARS_REFL {α : Type} :
    ∀ (env : List (α × α)) (t : α),
      EVERY (UNCURRY (fun (a b : α) => a = b)) env → ALPHAVARS env (t, t) := by
  intro env t
  induction env with
  | nil => simp [ALPHAVARS]
  | cons p env ih =>
    rcases p with ⟨a,b⟩
    rintro ⟨(rfl : a = b), h⟩
    by_cases e : a = t <;> simp [ALPHAVARS, e, Ne.symm, ih h, eq_comm]

/- HOL4: Theorem ALPHAVARS_MEM:
   ∀env tp. ALPHAVARS env tp ⇒ MEM tp env ∨ (FST tp = SND tp) -/
theorem ALPHAVARS_MEM {α : Type} :
    ∀ (env : List (α × α)) (tp : α × α), ALPHAVARS env tp → MEM tp env ∨ tp.1 = tp.2 := by
  intro env tp
  induction env with
  | nil => simp [ALPHAVARS, MEM]
  | cons p env ih =>
    rintro (rfl | ⟨_, _, h⟩)
    · exact Or.inl (.head _)
    · rcases ih h with h | h
      · exact Or.inl (.tail _ h)
      · exact Or.inr h

/- HOL4: Definition REV_ASSOCD_def:
  (REV_ASSOCD a [] d = d) ∧
  (REV_ASSOCD a (p::t) d = if SND p = a then FST p else REV_ASSOCD a t d) -/
def REV_ASSOCD {α β : Type} (a : β) : List (α × β) → α → α
  | [], d => d
  | p :: t, d => if p.2 = a then p.1 else REV_ASSOCD a t d

/- HOL4: Theorem REV_ASSOCD:
   (∀a d. REV_ASSOCD a [] d = d) ∧
    (∀a x y t d. REV_ASSOCD a ((x,y)::t) d =
                 if y = a then x else REV_ASSOCD a t d)
   (Lean name `REV_ASSOCD_thm`; the two conjuncts have independent type variables, as in HOL4.) -/
theorem REV_ASSOCD_thm {α β γ δ : Type} :
    (∀ (a : β) (d : α), REV_ASSOCD a ([] : List (α × β)) d = d) ∧
    (∀ (a : δ) (x : γ) (y : δ) (t : List (γ × δ)) (d : γ),
      REV_ASSOCD a ((x, y) :: t) d = if y = a then x else REV_ASSOCD a t d) := by
  exact ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/- HOL4: Theorem REV_ASSOCD_ALOOKUP:
   ∀ls x d. REV_ASSOCD x ls d = case ALOOKUP (MAP (λ(x,y). (y,x)) ls) x of NONE => d | SOME y => y -/
theorem REV_ASSOCD_ALOOKUP {α β : Type} :
    ∀ (ls : List (α × β)) (x : β) (d : α),
      REV_ASSOCD x ls d =
        match ALOOKUP (MAP (fun p : α × β => (p.2, p.1)) ls) x with
        | none => d
        | some y => y := by
  intro ls x d
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    by_cases h : p.2 = x <;> simp_all [REV_ASSOCD, MAP, ALOOKUP]

/- HOL4: Theorem PRIMED_INFINITE:
   INFINITE (IMAGE (λn. APPEND x (GENLIST (K #"'") n)) UNIV) -/
theorem PRIMED_INFINITE (x : string) :
    INFINITE (IMAGE (fun n : Nat => APPEND x (GENLIST (K (chr '\'')) n)) (UNIV : set Nat)) := by
  intro h
  have bound : ∀ s : set string, FINITE s → ∃ n, ∀ z, s z → z.length < n := by
    intro s hs
    induction hs with
    | empty => exact ⟨0, fun _ h => False.elim h⟩
    | insert e s _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n (e.length + 1), fun z hz => ?_⟩
      rcases hz with rfl | hz
      · omega
      · have := hn z hz
        omega
  obtain ⟨n, hn⟩ := bound _ h
  have snoc (a : char) (l : List char) : (SNOC a l).length = l.length + 1 := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [SNOC, ih]
  have len : ∀ k, (GENLIST (K (chr '\'')) k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [GENLIST, snoc, ih]
  have := hn _ ⟨n, rfl, trivial⟩
  simp [APPEND, len] at this <;> omega

/- HOL4: Theorem REV_ASSOCD_FILTER:
   ∀l a b d.
      REV_ASSOCD a (FILTER (λ(y,x). P x) l) b =
        if P a then REV_ASSOCD a l b else b
   (`P` is free; `d` does not occur in the body and has its own type variable, as in HOL4.) -/
theorem REV_ASSOCD_FILTER {α β γ : Type} (P : β → Prop) :
    ∀ (l : List (α × β)) (a : β) (b : α) (d : γ),
      REV_ASSOCD a (FILTER (fun p : α × β => P p.2) l) b =
        if P a then REV_ASSOCD a l b else b := by
  intro l a b d
  induction l with
  | nil => simp [REV_ASSOCD, FILTER]
  | cons p t ih =>
    by_cases e : p.2 = a <;> by_cases hp : P p.2 <;> by_cases ha : P a <;>
      simp_all [REV_ASSOCD, FILTER]

/- HOL4: Theorem REV_ASSOCD_MEM:
   ∀l x d. MEM (REV_ASSOCD x l d,x) l ∨ (REV_ASSOCD x l d = d) -/
theorem REV_ASSOCD_MEM {α β : Type} :
    ∀ (l : List (α × β)) (x : β) (d : α),
      MEM (REV_ASSOCD x l d, x) l ∨ REV_ASSOCD x l d = d := by
  intro l x d
  induction l with
  | nil => exact Or.inr rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : b = x <;> simp_all [REV_ASSOCD, MEM] <;> grind

/- HOL4: Theorem tyvar_inst_exists:
   ∃i. ty = REV_ASSOCD tyvar i b -/
theorem tyvar_inst_exists {α β : Type} (ty : α) (tyvar : β) (b : α) :
    ∃ i, ty = REV_ASSOCD tyvar i b := by
  exact ⟨[(ty,tyvar)], by simp [REV_ASSOCD]⟩

/- HOL4: Datatype:
  result = Clash 'a | Result 'a -/
inductive result (α : Type) where
  | Clash : α → result α
  | Result : α → result α

export result (Clash Result)

instance {α : Type} [Inhabited α] : Inhabited (result α) := ⟨Result default⟩
instance {α : Type} [Nonempty α] : Nonempty (result α) :=
  let ⟨a⟩ := (inferInstance : Nonempty α); ⟨Result a⟩

/- HOL4: Definition IS_RESULT_def[simp]:
  IS_RESULT(Clash _) = F ∧
  IS_RESULT(Result _) = T -/
def IS_RESULT {α : Type} : result α → Prop
  | Clash _ => False
  | Result _ => True

/- HOL4: Definition IS_CLASH_def[simp]:
  IS_CLASH(Clash _) = T ∧
  IS_CLASH(Result _) = F -/
def IS_CLASH {α : Type} : result α → Prop
  | Clash _ => True
  | Result _ => False

/-- Unspecified value of `RESULT (Clash t)` (no HOL4 clause; one unknown value per `t`). -/
opaque RESULT_unspec {α : Type} : α → α := fun x => x

/- HOL4: Definition RESULT_def[simp]:
  RESULT(Result t) = t -/
def RESULT {α : Type} : result α → α
  | Result t => t
  | Clash t => RESULT_unspec t

/-- Unspecified value of `CLASH (Result t)` (no HOL4 clause; one unknown value per `t`). -/
opaque CLASH_unspec {α : Type} : α → α := fun x => x

/- HOL4: Definition CLASH_def[simp]:
  CLASH(Clash t) = t -/
def CLASH {α : Type} : result α → α
  | Clash t => t
  | Result t => CLASH_unspec t

/- HOL4: Theorem NOT_IS_CLASH_IS_RESULT:
   ∀x. IS_CLASH x ⇔ ¬IS_RESULT x -/
theorem NOT_IS_CLASH_IS_RESULT {α : Type} :
    ∀ (x : result α), IS_CLASH x ↔ ¬ IS_RESULT x := by
  intro x
  cases x <;> simp [IS_CLASH, IS_RESULT]

/- HOL4: Theorem RESULT_eq_suff:
   x = Result y ⇒ RESULT x = y -/
theorem RESULT_eq_suff {α : Type} (x : result α) (y : α) :
    x = Result y → RESULT x = y := by
  rintro rfl
  rfl

/- HOL4: Theorem IS_CLASH_IMP:
   !x. IS_CLASH x ==> !tm. ~(x = Result tm) -/
theorem IS_CLASH_IMP {α : Type} :
    ∀ (x : result α), IS_CLASH x → ∀ (tm : α), ¬ (x = Result tm) := by
  intro x
  cases x <;> simp [IS_CLASH]

/- HOL4: Theorem NOT_IS_CLASH_IMP:
   !x. ~IS_CLASH x ==> !tm. ~(x = Clash tm) -/
theorem NOT_IS_CLASH_IMP {α : Type} :
    ∀ (x : result α), ¬ IS_CLASH x → ∀ (tm : α), ¬ (x = Clash tm) := by
  intro x
  cases x <;> simp [IS_CLASH]

/- HOL4: Theorem IS_RESULT_IMP:
   !x. IS_RESULT x ==> (!tm. ~(x = Clash tm)) -/
theorem IS_RESULT_IMP {α : Type} :
    ∀ (x : result α), IS_RESULT x → ∀ (tm : α), ¬ (x = Clash tm) := by
  intro x
  cases x <;> simp [IS_RESULT]

/- HOL4: Theorem NOT_IS_RESULT_IMP_Clash:
   !x. ~IS_RESULT x ==> ?var. x = Clash var -/
theorem NOT_IS_RESULT_IMP_Clash {α : Type} :
    ∀ (x : result α), ¬ IS_RESULT x → ∃ var, x = Clash var := by
  intro x
  cases x <;> simp [IS_RESULT]

/- HOL4: Theorem IS_RESULT_IMP_Result:
   !x. IS_RESULT x ==> ?res. x = Result res -/
theorem IS_RESULT_IMP_Result {α : Type} :
    ∀ (x : result α), IS_RESULT x → ∃ res, x = Result res := by
  intro x
  cases x <;> simp [IS_RESULT]

/- HOL4: Theorem NOT_IS_CLASH_IMP_Result:
   !x. ~IS_CLASH x ==> ?res. x = Result res -/
theorem NOT_IS_CLASH_IMP_Result {α : Type} :
    ∀ (x : result α), ¬ IS_CLASH x → ∃ res, x = Result res := by
  intro x
  cases x <;> simp [IS_CLASH]

/- HOL4: Definition LIST_INSERT_def:
  LIST_INSERT x xs = if MEM x xs then xs else x::xs -/
def LIST_INSERT {α : Type} (x : α) (xs : List α) : List α :=
  if MEM x xs then xs else x :: xs

/- HOL4: Theorem MEM_LIST_INSERT:
   ∀l x. set (LIST_INSERT x l) = x INSERT set l -/
theorem MEM_LIST_INSERT {α : Type} :
    ∀ (l : List α) (x : α), LIST_TO_SET (LIST_INSERT x l) = INSERT x (LIST_TO_SET l) := by
  intro l x
  funext y
  by_cases h : x ∈ l <;> simp [LIST_INSERT, INSERT, LIST_TO_SET, MEM, h] <;> grind

/- HOL4: Definition LIST_UNION_def:
  LIST_UNION xs ys = FOLDR LIST_INSERT ys xs -/
def LIST_UNION {α : Type} (xs ys : List α) : List α :=
  FOLDR LIST_INSERT ys xs

/- HOL4: Theorem MEM_LIST_UNION:
   ∀l1 l2. set (LIST_UNION l1 l2) = set l1 ∪ set l2 -/
theorem MEM_LIST_UNION {α : Type} :
    ∀ (l1 l2 : List α),
      LIST_TO_SET (LIST_UNION l1 l2) = UNION (LIST_TO_SET l1) (LIST_TO_SET l2) := by
  intro l r
  induction l with
  | nil => funext x; simp [LIST_UNION, LIST_TO_SET, UNION]
  | cons a l ih =>
    change LIST_TO_SET (LIST_INSERT a (LIST_UNION l r)) = _
    rw [MEM_LIST_INSERT, ih]
    funext x
    simp [INSERT, UNION, LIST_TO_SET, or_assoc]

/- HOL4: Theorem MEM_FOLDR_LIST_UNION:
   ∀ls x f b. MEM x (FOLDR (λx y. LIST_UNION (f x) y) b ls) ⇔ MEM x b ∨ ∃y. MEM y ls ∧ MEM x (f y) -/
theorem MEM_FOLDR_LIST_UNION {α β : Type} :
    ∀ (ls : List β) (x : α) (f : β → List α) (b : List α),
      MEM x (FOLDR (fun x y => LIST_UNION (f x) y) b ls) ↔
        MEM x b ∨ ∃ y, MEM y ls ∧ MEM x (f y) := by
  intro ls x f b
  induction ls with
  | nil => simp [FOLDR, MEM]
  | cons a ls ih =>
    change LIST_TO_SET (LIST_UNION (f a) _) x ↔ _
    rw [MEM_LIST_UNION]
    change (_ ∨ MEM x (FOLDR _ b ls)) ↔ _
    rw [ih]
    simp [MEM, LIST_TO_SET] <;> grind

/- HOL4: Theorem LIST_UNION_NIL[simp]:
   ∀l2. (LIST_UNION [] l2 = l2) -/
theorem LIST_UNION_NIL {α : Type} :
    ∀ (l2 : List α), LIST_UNION [] l2 = l2 := by
  exact fun _ => rfl

/- HOL4: Theorem set_LIST_UNION[simp]:
   ∀l1 l2. set (LIST_UNION l1 l2) = set l1 ∪ set l2 -/
theorem set_LIST_UNION {α : Type} :
    ∀ (l1 l2 : List α),
      LIST_TO_SET (LIST_UNION l1 l2) = UNION (LIST_TO_SET l1) (LIST_TO_SET l2) := by
  exact MEM_LIST_UNION

/- HOL4: Theorem LIST_UNION_NIL_2:
   ∀ls. ALL_DISTINCT ls ⇒ LIST_UNION ls [] = ls -/
theorem LIST_UNION_NIL_2 {α : Type} :
    ∀ (ls : List α), ALL_DISTINCT ls → LIST_UNION ls [] = ls := by
  intro ls
  induction ls with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    rintro ⟨h, hd⟩
    change LIST_INSERT a (LIST_UNION l []) = _
    simp [ih hd, LIST_INSERT, MEM, h]

/- HOL4: Theorem LIST_UNION_same:
   ∀l1 l2. set l1 ⊆ set l2 ⇒ LIST_UNION l1 l2 = l2 -/
theorem LIST_UNION_same {α : Type} :
    ∀ (l1 l2 : List α), SUBSET (LIST_TO_SET l1) (LIST_TO_SET l2) → LIST_UNION l1 l2 = l2 := by
  intro l r
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    intro h
    change LIST_INSERT a (LIST_UNION l r) = _
    rw [ih (fun x hx => h x (.tail _ hx))]
    exact if_pos (h a (.head _))

/- HOL4: Definition INORDER_INSERT_def:
  INORDER_INSERT x xs =
    APPEND (FILTER (λy. string_lt y x) xs)
   (APPEND [x] (FILTER (λy. string_lt x y) xs)) -/
def INORDER_INSERT (x : string) (xs : List string) : List string :=
  APPEND (FILTER (fun y => string_lt y x) xs)
    (APPEND [x] (FILTER (fun y => string_lt x y) xs))

end holSyntaxLib

namespace Aux.PartD
open HOL holSyntaxLib

theorem perm_insert (x : string) (xs : List string) (h : x ∉ xs) :
    (INORDER_INSERT x xs).Perm (x :: xs) := by
  apply List.perm_middle.trans
  apply List.Perm.cons
  induction xs with
  | nil => exact List.Perm.nil
  | cons a xs ih =>
    have ne : a ≠ x := by intro e; exact h (e ▸ List.mem_cons_self)
    have ht := ih (fun hx => h (.tail _ hx))
    rcases Aux.PD_string_lt_tri a x with lt | eq | gt
    · have ng : ¬ string_lt x a := Aux.PD_string_lt_asym a x lt
      simpa [FILTER, lt, ng] using ht.cons a
    · contradiction
    · have nl : ¬ string_lt a x := Aux.PD_string_lt_asym x a gt
      simp only [FILTER, gt, nl, if_true, if_false]
      exact List.perm_middle.trans (ht.cons a)

theorem pairwise_insert (x : string) (xs : List string) (h : xs.Pairwise string_lt) :
    (INORDER_INSERT x xs).Pairwise string_lt := by
  unfold INORDER_INSERT
  simp only [APPEND, List.singleton_append, Aux.PD_FILTER_eq, List.pairwise_append,
    List.pairwise_cons, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  refine ⟨h.filter _, ⟨fun a ha => ha.2, h.filter _⟩, ?_⟩
  rintro a ha b (rfl | hb)
  · exact ha.2
  · exact Aux.PD_string_lt_trans _ _ _ ha.2 hb.2

end Aux.PartD

namespace holSyntaxLib
open HOL mlstring

/- HOL4: Theorem LENGTH_INORDER_INSERT[local]:
  !xs. ALL_DISTINCT (x::xs) ==> (LENGTH (INORDER_INSERT x xs) = SUC (LENGTH xs)) -/
theorem LENGTH_INORDER_INSERT (x : string) :
    ∀ (xs : List string),
      ALL_DISTINCT (x :: xs) → LENGTH (INORDER_INSERT x xs) = LENGTH xs + 1 := by
  intro xs h
  exact (Aux.PartD.perm_insert x xs h.1).length_eq

/- HOL4: Theorem ALL_DISTINCT_INORDER_INSERT[local]:
  !xs h. ALL_DISTINCT xs ==> ALL_DISTINCT (INORDER_INSERT h xs) -/
theorem ALL_DISTINCT_INORDER_INSERT :
    ∀ (xs : List string) (h : string), ALL_DISTINCT xs → ALL_DISTINCT (INORDER_INSERT h xs) := by
  intro xs x hd
  rw [Aux.PD_ALL_DISTINCT_iff] at hd ⊢
  simp only [INORDER_INSERT, APPEND, List.singleton_append, Aux.PD_FILTER_eq, List.nodup_append,
    List.nodup_cons, List.mem_filter, decide_eq_true_eq, List.mem_cons]
  refine ⟨hd.filter _, ⟨fun h => Aux.PD_string_lt_irrefl _ h.2, hd.filter _⟩, ?_⟩
  rintro a ha b (rfl | hb) rfl
  · exact Aux.PD_string_lt_irrefl _ ha.2
  · exact Aux.PD_string_lt_asym _ _ ha.2 hb.2

/- HOL4: Theorem ALL_DISTINCT_FOLDR_INORDER_INSERT[local]:
  !xs. ALL_DISTINCT (FOLDR INORDER_INSERT [] xs) -/
theorem ALL_DISTINCT_FOLDR_INORDER_INSERT :
    ∀ (xs : List string), ALL_DISTINCT (FOLDR INORDER_INSERT [] xs) := by
  intro xs
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ALL_DISTINCT_INORDER_INSERT _ a ih

/- HOL4: Theorem MEM_FOLDR_INORDER_INSERT[simp]:
   !xs x. MEM x (FOLDR INORDER_INSERT [] xs) = MEM x xs -/
theorem MEM_FOLDR_INORDER_INSERT :
    ∀ (xs : List string) (x : string), MEM x (FOLDR INORDER_INSERT [] xs) ↔ MEM x xs := by
  intro xs x
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [FOLDR, List.foldr_cons, INORDER_INSERT, APPEND, Aux.PD_FILTER_eq, MEM,
      List.singleton_append, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq] at *
    rcases Aux.PD_string_lt_tri x a with h | h | h <;> grind

/- HOL4: Definition STRING_SORT_def:
  STRING_SORT xs = FOLDR INORDER_INSERT [] xs -/
def STRING_SORT (xs : List string) : List string :=
  FOLDR INORDER_INSERT [] xs

/- HOL4: Theorem PERM_STRING_SORT:
   ∀ls. ALL_DISTINCT ls ⇒ PERM ls (STRING_SORT ls) -/
theorem PERM_STRING_SORT :
    ∀ (ls : List string), ALL_DISTINCT ls → PERM ls (STRING_SORT ls) := by
  intro xs h
  apply (Aux.PERM_iff _ _).2
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    have hn : a ∉ STRING_SORT xs := fun ha => h.1 ((MEM_FOLDR_INORDER_INSERT xs a).1 ha)
    exact ((ih h.2).cons a).trans (Aux.PartD.perm_insert a _ hn).symm

/- HOL4: Theorem LENGTH_STRING_SORT[simp]:
   ∀ls. ALL_DISTINCT ls ⇒ (LENGTH (STRING_SORT ls) = LENGTH ls) -/
theorem LENGTH_STRING_SORT :
    ∀ (ls : List string), ALL_DISTINCT ls → LENGTH (STRING_SORT ls) = LENGTH ls := by
  intro ls h
  exact ((Aux.PERM_iff _ _).1 (PERM_STRING_SORT ls h)).length_eq.symm

/- HOL4: Theorem MEM_STRING_SORT[simp]:
   ∀ls. set (STRING_SORT ls) = set ls -/
theorem MEM_STRING_SORT :
    ∀ (ls : List string), LIST_TO_SET (STRING_SORT ls) = LIST_TO_SET ls := by
  intro ls
  exact funext fun x => propext (MEM_FOLDR_INORDER_INSERT ls x)

/- HOL4: Theorem ALL_DISTINCT_STRING_SORT[simp]:
   !xs. ALL_DISTINCT (STRING_SORT xs) -/
theorem ALL_DISTINCT_STRING_SORT :
    ∀ (xs : List string), ALL_DISTINCT (STRING_SORT xs) := by
  exact ALL_DISTINCT_FOLDR_INORDER_INSERT

/- HOL4: Theorem STRING_SORT_SORTED:
   ∀ls. SORTED $< (STRING_SORT ls)
   (`$<` is `string_lt` here, as the saved theorem shows.) -/
theorem STRING_SORT_SORTED :
    ∀ (ls : List string), SORTED string_lt (STRING_SORT ls) := by
  intro xs
  have pw : (STRING_SORT xs).Pairwise string_lt := by
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact Aux.PartD.pairwise_insert _ _ ih
  suffices ∀ l : List string, l.Pairwise string_lt → SORTED string_lt l from this _ pw
  intro l hl
  induction l with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b xs => exact ⟨(List.pairwise_cons.mp hl).1 _ (.head _), ih hl.tail⟩

/- HOL4: Theorem STRING_SORT_EQ:
   ∀l1 l2. ALL_DISTINCT l1 ∧ ALL_DISTINCT l2 ⇒
      (STRING_SORT l1 = STRING_SORT l2 ⇔ PERM l1 l2) -/
theorem STRING_SORT_EQ :
    ∀ (l1 l2 : List string), ALL_DISTINCT l1 ∧ ALL_DISTINCT l2 →
      (STRING_SORT l1 = STRING_SORT l2 ↔ PERM l1 l2) := by
  intro l r ⟨hl,hr⟩
  rw [Aux.PERM_iff]
  have pl := (Aux.PERM_iff _ _).1 (PERM_STRING_SORT l hl)
  have pr := (Aux.PERM_iff _ _).1 (PERM_STRING_SORT r hr)
  constructor
  · intro e
    rw [e] at pl
    exact pl.trans pr.symm
  · intro p
    have pw (xs : List string) : (STRING_SORT xs).Pairwise string_lt := by
      induction xs with
      | nil => exact .nil
      | cons a xs ih => exact Aux.PartD.pairwise_insert _ _ ih
    exact List.Perm.eq_of_pairwise (fun a b _ _ h g => (Aux.PD_string_lt_asym a b h g).elim)
      (pw l) (pw r) (pl.symm.trans (p.trans pr))

/- HOL4: Theorem ALL_DISTINCT_LIST_UNION:
   ∀l1 l2. ALL_DISTINCT l2 ⇒ ALL_DISTINCT (LIST_UNION l1 l2) -/
theorem ALL_DISTINCT_LIST_UNION {α : Type} :
    ∀ (l1 l2 : List α), ALL_DISTINCT l2 → ALL_DISTINCT (LIST_UNION l1 l2) := by
  intro l r hd
  induction l with
  | nil => exact hd
  | cons a l ih =>
    change ALL_DISTINCT (LIST_INSERT a (LIST_UNION l r))
    unfold LIST_INSERT
    split <;> simp_all [ALL_DISTINCT, MEM]

/- HOL4: Theorem set_MAP_implode_STRING_SORT_MAP_explode:
   set (MAP implode (STRING_SORT (MAP explode ls))) = set ls -/
theorem set_MAP_implode_STRING_SORT_MAP_explode (ls : List mlstring) :
    LIST_TO_SET (MAP implode (STRING_SORT (MAP explode ls))) = LIST_TO_SET ls := by
  funext x
  apply propext
  change x ∈ List.map implode _ ↔ _
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ((MEM_FOLDR_INORDER_INSERT _ _).1 hs)
    simpa [implode_explode] using hm
  · intro h
    exact ⟨explode x, (MEM_FOLDR_INORDER_INSERT _ _).2 (List.mem_map_of_mem h), implode_explode x⟩

/- HOL4: Definition mlstring_sort_def:
  mlstring_sort ls = MAP implode (STRING_SORT (MAP explode ls)) -/
def mlstring_sort (ls : List mlstring) : List mlstring :=
  MAP implode (STRING_SORT (MAP explode ls))

/- HOL4: Theorem mlstring_sort_eq:
   ∀l1 l2. ALL_DISTINCT l1 ∧ ALL_DISTINCT l2 ⇒
    ((mlstring_sort l1 = mlstring_sort l2) ⇔ PERM l1 l2) -/
theorem mlstring_sort_eq :
    ∀ (l1 l2 : List mlstring), ALL_DISTINCT l1 ∧ ALL_DISTINCT l2 →
      (mlstring_sort l1 = mlstring_sort l2 ↔ PERM l1 l2) := by
  intro l r ⟨hl,hr⟩
  have eq := STRING_SORT_EQ (MAP explode l) (MAP explode r)
    ⟨(ALL_DISTINCT_MAP_explode _).2 hl, (ALL_DISTINCT_MAP_explode _).2 hr⟩
  rw [Aux.PERM_iff] at eq ⊢
  constructor
  · intro h
    have e := congrArg (List.map explode) h
    simp [mlstring_sort, MAP, List.map_map, Function.comp_def, explode_implode] at e
    have p := (eq.mp e).map implode
    simpa [MAP, List.map_map, Function.comp_def, implode_explode] using p
  · intro p
    exact congrArg (List.map implode) (eq.mpr (p.map explode))

/- HOL4: Theorem mlstring_sort_nil:
  !l. mlstring_sort l = [] ⇒ l = [] -/
theorem mlstring_sort_nil :
    ∀ (l : List mlstring), mlstring_sort l = [] → l = [] := by
  intro l h
  have e := set_MAP_implode_STRING_SORT_MAP_explode l
  change LIST_TO_SET (mlstring_sort l) = _ at e
  rw [h] at e
  cases l with
  | nil => rfl
  | cons a l =>
    have bad : LIST_TO_SET [] a := e ▸ (show LIST_TO_SET (a :: l) a from .head _)
    exact (List.not_mem_nil bad).elim

end holSyntaxLib

end
