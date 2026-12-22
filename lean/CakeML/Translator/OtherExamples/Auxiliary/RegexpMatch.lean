-- Translation of CakeML `translator/other-examples/auxiliary/regexpMatchScript.sml` (milestone 7).
import CakeML.Prelude.List
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.DatatypeSets

noncomputable section
open Classical
namespace regexpMatch
open HOL
variable {α : Type}

/- HOL4: !x l. MEM x l = EXISTS (\y. y = x) l -/
theorem MEM_EXISTS_LEM : ∀ (x : α) (l : List α), MEM x l ↔ EXISTS (fun y => y = x) l := by
  intro x l
  induction l <;> simp_all [MEM,EXISTS,eq_comm]

/- HOL4: Datatype:
  regexp = Epsilon              (* Empty string *)
         | Charset ('a list)    (* Character set *)
         | Or regexp regexp     (* Union *)
         | Then regexp regexp   (* Concatenation *)
         | Repeat regexp        (* Iterated concat, >= 0 *) -/
inductive regexp (α : Type) where
  | Epsilon : regexp α
  | Charset : (List α) → regexp α
  | Or : (regexp α) → (regexp α) → regexp α
  | Then : (regexp α) → (regexp α) → regexp α
  | Repeat : (regexp α) → regexp α
instance {α : Type} : Nonempty (regexp α) := ⟨.Epsilon⟩
export regexp (Epsilon Charset Or Then Repeat)
/- HOL4: (∀v f f0 f1 f2. regexp_CASE Epsilon v f f0 f1 f2 = v) ∧
  (∀a0 v f f0 f1 f2. regexp_CASE (Charset a0) v f f0 f1 f2 = f a0) ∧
  (∀a0 a1 v f f0 f1 f2. regexp_CASE (a0 + a1) v f f0 f1 f2 = f0 a0 a1) ∧
  (∀a0 a1 v f f0 f1 f2. regexp_CASE (a0 # a1) v f f0 f1 f2 = f1 a0 a1) ∧
  ∀a0 v f f0 f1 f2. regexp_CASE (Repeat a0) v f f0 f1 f2 = f2 a0 -/
def regexp_CASE {α ρ : Type} : regexp α → (ρ) → ((List α) → ρ) → ((regexp α) → (regexp α) → ρ) → ((regexp α) → (regexp α) → ρ) → ((regexp α) → ρ) → ρ
  | .Epsilon, v, f, f0, f1, f2 => v
  | .Charset a0, v, f, f0, f1, f2 => f a0
  | .Or a0 a1, v, f, f0, f1, f2 => f0 a0 a1
  | .Then a0 a1, v, f, f0, f1, f2 => f1 a0 a1
  | .Repeat a0, v, f, f0, f1, f2 => f2 a0
/- HOL4: (∀f0. regexp_size f0 Epsilon = 0) ∧ (∀f0 a0. regexp_size f0 (Charset a0) = 1 + list_size f0 a0) ∧
  (∀f0 a0 a1. regexp_size f0 (a0 + a1) = 1 + regexp_size f0 a0 + regexp_size f0 a1) ∧
  (∀f0 a0 a1. regexp_size f0 (a0 # a1) = 1 + regexp_size f0 a0 + regexp_size f0 a1) ∧
  ∀f0 a0. regexp_size f0 (Repeat a0) = 1 + regexp_size f0 a0 -/
def regexp_size  {α : Type} (f0 : α → Nat) : regexp α → Nat
  | .Epsilon => 0
  | .Charset a0 => 1 + (HOL.list_size f0 a0)
  | .Or a0 a1 => (1 + (regexp_size f0 a0)) + (regexp_size f0 a1)
  | .Then a0 a1 => (1 + (regexp_size f0 a0)) + (regexp_size f0 a1)
  | .Repeat a0 => 1 + (regexp_size f0 a0)
/- HOL4: regexpMAP f Epsilon = Epsilon ∧ regexpMAP f (Charset a0) = Charset (MAP f a0) ∧
  regexpMAP f (a0 + a1) = regexpMAP f a0 + regexpMAP f a1 ∧ regexpMAP f (a0 # a1) = regexpMAP f a0 # regexpMAP f a1 ∧
  regexpMAP f (Repeat a0) = Repeat (regexpMAP f a0) -/
def regexpMAP {α β : Type} (f : α → β) : regexp α → regexp β
  | .Epsilon => Epsilon
  | .Charset a0 => Charset (MAP f a0)
  | .Or a0 a1 => Or (regexpMAP f a0) (regexpMAP f a1)
  | .Then a0 a1 => Then (regexpMAP f a0) (regexpMAP f a1)
  | .Repeat a0 => Repeat (regexpMAP f a0)
/- HOL4: regexpSET Epsilon = ∅ ∧ regexpSET (Charset a0) = set a0 ∧ regexpSET (a0 + a1) = regexpSET a0 ∪ regexpSET a1 ∧
  regexpSET (a0 # a1) = regexpSET a0 ∪ regexpSET a1 ∧ regexpSET (Repeat a0) = regexpSET a0 -/
def regexpSET {α : Type} : regexp α → set α
  | .Epsilon => EMPTY
  | .Charset a0 => LIST_TO_SET a0
  | .Or a0 a1 => UNION (regexpSET a0) (regexpSET a1)
  | .Then a0 a1 => UNION (regexpSET a0) (regexpSET a1)
  | .Repeat a0 => regexpSET a0
/- HOL4: regexpREL = (λR x y. ∃z. (∀p. p ∈ regexpSET z ⇒ R (FST p) (SND p)) ∧ regexpMAP FST z = x ∧ regexpMAP SND z = y) -/
def regexpREL {α β : Type} (R : α → β → Prop) (x : regexp α) (y : regexp β) : Prop :=
  ∃ z : regexp (α × β), (∀ p, p ∈ regexpSET z → R p.1 p.2) ∧ regexpMAP Prod.fst z = x ∧ regexpMAP Prod.snd z = y
def Aux.regexp_from {α : Type} : Unit ⊕ ((List α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α)) → regexp α
  | .inl () => .Epsilon 
  | .inr (.inl x0) => .Charset x0
  | .inr (.inr (.inl (x0, x1))) => .Or x0 x1
  | .inr (.inr (.inr (.inl (x0, x1)))) => .Then x0 x1
  | .inr (.inr (.inr (.inr (x0)))) => .Repeat x0
def Aux.regexp_layerSET {α : Type} : Unit ⊕ ((List α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α)) → set α
  | .inl () => EMPTY
  | .inr (.inl x0) => (LIST_TO_SET x0)
  | .inr (.inr (.inl (x0, x1))) => (UNION (regexpSET x0) (regexpSET x1))
  | .inr (.inr (.inr (.inl (x0, x1)))) => (UNION (regexpSET x0) (regexpSET x1))
  | .inr (.inr (.inr (.inr (x0)))) => (regexpSET x0)
/- HOL4: ∀f af.
    regexpMAP f (regexp_CONS af) =
    regexp_CONS
      (SUM_MAP I
         (SUM_MAP (MAP f) (SUM_MAP (regexpMAP f ## regexpMAP f) (SUM_MAP (regexpMAP f ## regexpMAP f) (regexpMAP f))))
         af) -/
/- HOL4: ∀af.
    regexpSET (regexp_CONS af) =
    S ($UNION ∘ BIMG (K ∅) ∘ setL)
      (BIMG
         (S ($UNION ∘ BIMG (BIMG $= ∘ set) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG (K ∅) ∘ setSND)) ∘ setL)
                        (BIMG (K ∅) ∘ setR)) ∘ setR)) ∘ setR)) ∘ setR) af ∪
    BIGUNION
      (IMAGE regexpSET
         (S ($UNION ∘ BIMG (K ∅) ∘ setL)
            (BIMG
               (S ($UNION ∘ BIMG (BIMG (K ∅) ∘ set) ∘ setL)
                  (BIMG
                     (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
                        (BIMG
                           (S ($UNION ∘ BIMG (S ($UNION ∘ BIMG $= ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL) (BIMG $= ∘ setR)) ∘
                         setR)) ∘ setR)) ∘ setR) af)) -/
structure Aux.regexpLayer where
  pack : {α : Type} → Unit ⊕ ((List α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α)) → regexp α
  natural : ∀ {α β : Type} (f : α → β) (x : Unit ⊕ ((List α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α))),
    regexpMAP f (pack x) = pack ((Sum.map _root_.id (Sum.map (List.map f) (Sum.map (Prod.map (regexpMAP f) (regexpMAP f)) (Sum.map (Prod.map (regexpMAP f) (regexpMAP f)) (regexpMAP f))))) x)
  support : ∀ {α : Type} (x : Unit ⊕ ((List α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α))), regexpSET (pack x) = Aux.regexp_layerSET x
def Aux.regexp_layer : Aux.regexpLayer :=
  Classical.choice ⟨⟨Aux.regexp_from, by
    intro α β f x
    rcases x with ⟨⟩ | x0 | ⟨x0, x1⟩ | ⟨x0, x1⟩ | x0 <;> simp [Aux.regexp_from, regexpMAP, Prod.map, Sum.map], by
    intro α x
    rcases x with ⟨⟩ | x0 | ⟨x0, x1⟩ | ⟨x0, x1⟩ | x0 <;> (funext y; simp [Aux.regexp_from, regexpSET, Aux.regexp_layerSET, UNION, INSERT, EMPTY, or_comm, or_left_comm, or_assoc])⟩⟩
/- HOL4: ∀f af.
    regexpMAP f (regexp_CONS af) =
    regexp_CONS
      (SUM_MAP I
         (SUM_MAP (MAP f) (SUM_MAP (regexpMAP f ## regexpMAP f) (SUM_MAP (regexpMAP f ## regexpMAP f) (regexpMAP f))))
         af) -/
def regexp_CONS {α : Type} : Unit ⊕ ((List α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α) × (regexp α)) ⊕ ((regexp α)) → regexp α := Aux.regexp_layer.pack

/- HOL4: (∀w. sem Epsilon w ⇔ w = []) ∧ (∀C w. sem (Charset C) w ⇔ ∃x. w = [x] ∧ MEM x C) ∧
  (∀r1 r2 w. sem (r1 + r2) w ⇔ sem r1 w ∨ sem r2 w) ∧
  (∀r1 r2 w. sem (r1 # r2) w ⇔ ∃w1 w2. w = w1 ++ w2 ∧ sem r1 w1 ∧ sem r2 w2) ∧
  ∀r w. sem (Repeat r) w ⇔ ∃wlist. w = FLAT wlist ∧ EVERY (sem r) wlist -/
def sem : regexp α → List α → Prop
  | .Epsilon, w => w = []
  | .Charset C, w => ∃ x, (w = [x]) ∧ (MEM x C)
  | .Or r1 r2, w => (sem r1 w) ∨ (sem r2 w)
  | .Then r1 r2, w => ∃ w1 w2, (w = (w1 ++ w2)) ∧ ((sem r1 w1) ∧ (sem r2 w2))
  | .Repeat r, w => ∃ wlist, (w = (FLAT wlist)) ∧ (EVERY (sem r) wlist)

/- HOL4: !r w.sem (Repeat r) w = sem (Epsilon + (r # (Repeat r))) w -/
theorem regexp_repeat_thm : ∀ (r : regexp α) (w : List α),
    sem (Repeat r) w ↔ sem (Or Epsilon (Then r (Repeat r))) w := by
  intro r w
  rw [sem,sem,sem,sem]
  constructor
  · rintro ⟨l,rfl,h⟩
    cases l with
    | nil => exact Or.inl rfl
    | cons a l => exact Or.inr ⟨a,FLAT l,rfl,h.1,l,rfl,h.2⟩
  rintro (rfl | ⟨a,b,rfl,h,g⟩)
  · exact ⟨[],rfl,trivial⟩
  rw [sem] at g
  obtain ⟨l,rfl,o⟩ := g
  exact ⟨a::l,rfl,h,o⟩

/- HOL4: !r w.sem (Repeat r) w ==> ?n. sem (FUNPOW ($# r) n Epsilon) w -/
theorem repeat_to_ncat_thm : ∀ (r : regexp α) (w : List α),
    sem (Repeat r) w → ∃ n, sem (FUNPOW (Then r) n Epsilon) w := by
  intro r w h
  have fp : ∀ n (a : regexp α), FUNPOW (Then r) (n+1) a = Then r (FUNPOW (Then r) n a) := by
    intro n a
    induction n generalizing a with
    | zero => rfl
    | succ n ih => exact ih (Then r a)
  rw [sem] at h
  obtain ⟨l,rfl,hl⟩ := h
  induction l with
  | nil => exact ⟨0,by simp [FUNPOW,sem,FLAT]⟩
  | cons a l ih =>
    obtain ⟨n,e⟩ := ih hl.2
    refine ⟨n+1,?_⟩
    rw [fp,sem]
    exact ⟨a,FLAT l,rfl,hl.1,e⟩

/- HOL4: !r w n. sem (FUNPOW ($# r) n Epsilon) w ==> sem (Repeat r) w -/
theorem ncat_to_repeat_thm : ∀ (r : regexp α) (w : List α) (n : Nat),
    sem (FUNPOW (Then r) n Epsilon) w → sem (Repeat r) w := by
  intro r w n
  have fp : ∀ n (a : regexp α), FUNPOW (Then r) (n+1) a = Then r (FUNPOW (Then r) n a) := by
    intro n a
    induction n generalizing a with
    | zero => rfl
    | succ n ih => exact ih (Then r a)
  induction n generalizing w with
  | zero =>
    simp [FUNPOW,sem]
    exact fun e => ⟨[],e,trivial⟩
  | succ n ih =>
    rw [fp,sem,regexp_repeat_thm,sem,sem]
    rintro ⟨a,b,rfl,h,g⟩
    exact Or.inr ⟨a,b,rfl,h,ih _ g⟩

/- HOL4: !r w. sem (Repeat r) w = ?n. sem (FUNPOW ($# r) n Epsilon) w -/
theorem repeat_equals_ncat_thm : ∀ (r : regexp α) (w : List α),
    sem (Repeat r) w ↔ ∃ n, sem (FUNPOW (Then r) n Epsilon) w := by
  intro r w
  exact ⟨repeat_to_ncat_thm r w,fun ⟨n,h⟩ => ncat_to_repeat_thm r w n h⟩

/- HOL4: my_regexp_size Epsilon = 1 ∧ (∀v0. my_regexp_size (Charset v0) = 1) ∧
  (∀r1 r2. my_regexp_size (r1 + r2) = 1 + my_regexp_size r1 + my_regexp_size r2) ∧
  (∀r1 r2. my_regexp_size (r1 # r2) = 1 + my_regexp_size r1 + my_regexp_size r2) ∧
  ∀r. my_regexp_size (Repeat r) = 1 + my_regexp_size r -/
def my_regexp_size : regexp α → Nat
  | .Epsilon => 1
  | .Charset v0 => 1
  | .Or r1 r2 => (1 + (my_regexp_size r1)) + (my_regexp_size r2)
  | .Then r1 r2 => (1 + (my_regexp_size r1)) + (my_regexp_size r2)
  | .Repeat r => 1 + (my_regexp_size r)
/- HOL4: starHeight Epsilon = 0 ∧ (∀v0. starHeight (Charset v0) = 0) ∧
  (∀r1 r2. starHeight (r1 + r2) = MAX (starHeight r1) (starHeight r2)) ∧
  (∀r1 r2. starHeight (r1 # r2) = MAX (starHeight r1) (starHeight r2)) ∧ ∀r. starHeight (Repeat r) = 1 + starHeight r -/
def starHeight : regexp α → Nat
  | .Epsilon => 0
  | .Charset v0 => 0
  | .Or r1 r2 => MAX (starHeight r1) (starHeight r2)
  | .Then r1 r2 => MAX (starHeight r1) (starHeight r2)
  | .Repeat r => 1 + (starHeight r)
/- HOL4: (∀sl. front_starHeight [] sl = 0) ∧
  ∀h t sl.
    front_starHeight (h::t) sl =
    if sl = SOME (h::t) ∧ ∃r. h = Repeat r then 0 else MAX (starHeight h) (front_starHeight t sl) -/
def front_starHeight : List (regexp α) → Option (List (regexp α)) → Nat
  | [], sl => 0
  | h :: t, sl => if (sl = (some (h :: t))) ∧ (∃ r, h = (Repeat r)) then 0 else MAX (starHeight h) (front_starHeight t sl)
/- HOL4: ∀res str stop. term_meas (res,str,stop) = (LENGTH str,front_starHeight res stop,SUM (MAP my_regexp_size res)) -/
def term_meas {β : Type} : List (regexp α) × List β × Option (List (regexp α)) → Nat × Nat × Nat
  | (res, str, stop) => (LENGTH str, front_starHeight res stop, SUM (List.map my_regexp_size res))

theorem Aux.lex3 {a b1 b2 c1 c2 : Nat} (h : b1 ≤ b2) (h' : c1 < c2) :
    Prod.Lex (fun x y : Nat => x < y) (Prod.Lex (fun x y : Nat => x < y) (fun x y : Nat => x < y))
      (a, b1, c1) (a, b2, c2) := by
  apply Prod.Lex.right
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ h'
theorem Aux.front_le (r : regexp α) (t : List (regexp α)) (s : Option (List (regexp α))) :
    front_starHeight (r :: t) s ≤ MAX (starHeight r) (front_starHeight t s) := by
  rw [front_starHeight]; split <;> simp
theorem Aux.front_other (r : regexp α) (t : List (regexp α)) (s : Option (List (regexp α)))
    (h : ¬ (s = some (r :: t) ∧ ∃ r', r = .Repeat r')) :
    front_starHeight (r :: t) s = MAX (starHeight r) (front_starHeight t s) := by
  rw [front_starHeight, if_neg h]
theorem Aux.front_repeat (r : regexp α) (t : List (regexp α)) :
    front_starHeight (.Repeat r :: t) (some (.Repeat r :: t)) = 0 := by
  rw [front_starHeight, if_pos ⟨rfl, r, rfl⟩]
theorem Aux.MAX_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : MAX a b ≤ c := by
  unfold MAX; split <;> omega
theorem Aux.le_MAX_left (a b : Nat) : a ≤ MAX a b := by unfold MAX; split <;> omega
theorem Aux.le_MAX_right (a b : Nat) : b ≤ MAX a b := by unfold MAX; split <;> omega

/- HOL4: (match [] [] v0 ⇔ T) ∧ (match [] (v8::v9) v2 ⇔ F) ∧ (match (Epsilon::t) w s ⇔ match t w s) ∧
  (match (Charset C::t) [] s ⇔ F) ∧ (match (Charset C::t) (d::w) s ⇔ MEM d C ∧ match t w NONE) ∧
  (match (r1 + r2::t) w s ⇔ match (r1::t) w s ∨ match (r2::t) w s) ∧ (match (r1 # r2::t) w s ⇔ match (r1::r2::t) w s) ∧
  (match (Repeat r::t) w s ⇔
   if s = SOME (Repeat r::t) then F else match t w s ∨ match (r::Repeat r::t) w (SOME (Repeat r::t))) -/
def «match» : List (regexp α) → List α → Option (List (regexp α)) → Prop
  | [], [], _ => True
  | [], _ :: _, _ => False
  | .Epsilon :: t, w, s => «match» t w s
  | .Charset _ :: _, [], _ => False
  | .Charset C :: t, d :: w, _ => MEM d C ∧ «match» t w none
  | .Or r1 r2 :: t, w, s => «match» (r1 :: t) w s ∨ «match» (r2 :: t) w s
  | .Then r1 r2 :: t, w, s => «match» (r1 :: r2 :: t) w s
  | .Repeat r :: t, w, s =>
    if _h : s = some (.Repeat r :: t) then False
    else «match» t w s ∨ «match» (r :: .Repeat r :: t) w (some (.Repeat r :: t))
termination_by r w s => (w.length, front_starHeight r s, SUM (List.map my_regexp_size r))
decreasing_by
  · apply Aux.lex3
    · rw [Aux.front_other _ _ _ (by rintro ⟨_, r', h⟩; cases h)]; exact Aux.le_MAX_right _ _
    · simp [SUM, my_regexp_size]
  · apply Prod.Lex.left; simp
  · apply Aux.lex3
    · rw [Aux.front_other (.Or r1 r2) _ _ (by rintro ⟨_, r', h⟩; cases h)]
      refine Nat.le_trans (Aux.front_le _ _ _) (Aux.MAX_le ?_ (Aux.le_MAX_right _ _))
      exact Nat.le_trans (Aux.le_MAX_left _ _) (Aux.le_MAX_left (starHeight (.Or r1 r2)) _)
    · simp [SUM, my_regexp_size]; omega
  · apply Aux.lex3
    · rw [Aux.front_other (.Or r1 r2) _ _ (by rintro ⟨_, r', h⟩; cases h)]
      refine Nat.le_trans (Aux.front_le _ _ _) (Aux.MAX_le ?_ (Aux.le_MAX_right _ _))
      exact Nat.le_trans (Aux.le_MAX_right _ _) (Aux.le_MAX_left (starHeight (.Or r1 r2)) _)
    · simp [SUM, my_regexp_size] <;> omega
  · apply Aux.lex3
    · rw [Aux.front_other (.Then r1 r2) _ _ (by rintro ⟨_, r', h⟩; cases h)]
      refine Nat.le_trans (Aux.front_le _ _ _) (Aux.MAX_le ?_ ?_)
      · exact Nat.le_trans (Aux.le_MAX_left _ _) (Aux.le_MAX_left (starHeight (.Then r1 r2)) _)
      · refine Nat.le_trans (Aux.front_le _ _ _) (Aux.MAX_le ?_ (Aux.le_MAX_right _ _))
        exact Nat.le_trans (Aux.le_MAX_right _ _) (Aux.le_MAX_left (starHeight (.Then r1 r2)) _)
    · simp [SUM, my_regexp_size]; omega
  · apply Aux.lex3
    · rw [Aux.front_other (.Repeat r) _ _ (fun h => _h h.1)]; exact Aux.le_MAX_right _ _
    · simp [SUM, my_regexp_size] <;> omega
  · apply Prod.Lex.right
    apply Prod.Lex.left
    rw [Aux.front_other (.Repeat r) t s (fun h => _h h.1)]
    refine Nat.lt_of_le_of_lt (Aux.front_le _ _ _) ?_
    rw [Aux.front_repeat]
    refine Nat.lt_of_lt_of_le ?_ (Aux.le_MAX_left _ _)
    have : MAX (starHeight r) 0 ≤ starHeight r := Aux.MAX_le (Nat.le_refl _) (Nat.zero_le _)
    rw [starHeight]; omega
/- HOL4: ∀x x0 x1. match x x0 x1 ⇔ match_tupled (x,x0,x1) -/
def match_tupled (x : List (regexp α) × List α × Option (List (regexp α))) : Prop := «match» x.1 x.2.1 x.2.2

/- HOL4: (match [] [] v0 ⇔ T) ∧ (match [] (v8::v9) v2 ⇔ F) ∧ (match (Epsilon::t) w s ⇔ match t w s) ∧
  (match (Charset C::t) [] s ⇔ F) ∧ (match (Charset C::t) (d::w) s ⇔ MEM d C ∧ match t w NONE) ∧
  (match (r1 + r2::t) w s ⇔ match (r1::t) w s ∨ match (r2::t) w s) ∧ (match (r1 # r2::t) w s ⇔ match (r1::r2::t) w s) ∧
  (match (Repeat r::t) w s ⇔
   if s = SOME (Repeat r::t) then F else match t w s ∨ match (r::Repeat r::t) w (SOME (Repeat r::t))) -/
theorem match_def (v0 v2 s : Option (List (regexp α))) (v8 d : α) (v9 w C : List α)
    (t : List (regexp α)) (r1 r2 r : regexp α) :
    («match» [] [] v0 ↔ True) ∧
    («match» [] (v8 :: v9) v2 ↔ False) ∧
    («match» (Epsilon :: t) w s ↔ «match» t w s) ∧
    («match» (Charset C :: t) [] s ↔ False) ∧
    («match» (Charset C :: t) (d :: w) s ↔ MEM d C ∧ «match» t w none) ∧
    («match» (Or r1 r2 :: t) w s ↔ «match» (r1 :: t) w s ∨ «match» (r2 :: t) w s) ∧
    («match» (Then r1 r2 :: t) w s ↔ «match» (r1 :: r2 :: t) w s) ∧
    («match» (Repeat r :: t) w s ↔
      if s = some (Repeat r :: t) then False
      else «match» t w s ∨ «match» (r :: Repeat r :: t) w (some (Repeat r :: t))) := by
  by_cases e : s = some (Repeat r :: t) <;> simp [«match»,e]

/- HOL4: ∀P. (∀v0. P [] [] v0) ∧ (∀v8 v9 v2. P [] (v8::v9) v2) ∧ (∀t w s. P t w s ⇒ P (Epsilon::t) w s) ∧
      (∀C t s. P (Charset C::t) [] s) ∧ (∀C t d w s. P t w NONE ⇒ P (Charset C::t) (d::w) s) ∧
      (∀r1 r2 t w s. P (r1::t) w s ∧ P (r2::t) w s ⇒ P (r1 + r2::t) w s) ∧
      (∀r1 r2 t w s. P (r1::r2::t) w s ⇒ P (r1 # r2::t) w s) ∧
      (∀r t w s.
         (s ≠ SOME (Repeat r::t) ⇒ P t w s) ∧ (s ≠ SOME (Repeat r::t) ⇒ P (r::Repeat r::t) w (SOME (Repeat r::t))) ⇒
         P (Repeat r::t) w s) ⇒
      ∀v v1 v2. P v v1 v2 -/
theorem match_ind : ∀ P : List (regexp α) → List α → Option (List (regexp α)) → Prop,
    (∀ v0, P [] [] v0) ∧
    (∀ v8 v9 v2, P [] (v8 :: v9) v2) ∧
    (∀ t w s, P t w s → P (Epsilon :: t) w s) ∧
    (∀ C t s, P (Charset C :: t) [] s) ∧
    (∀ C t d w s, P t w none → P (Charset C :: t) (d :: w) s) ∧
    (∀ r1 r2 t w s, P (r1 :: t) w s ∧ P (r2 :: t) w s → P (Or r1 r2 :: t) w s) ∧
    (∀ r1 r2 t w s, P (r1 :: r2 :: t) w s → P (Then r1 r2 :: t) w s) ∧
    (∀ r t w s,
      (s ≠ some (Repeat r :: t) → P t w s) ∧
      (s ≠ some (Repeat r :: t) → P (r :: Repeat r :: t) w (some (Repeat r :: t))) →
      P (Repeat r :: t) w s) →
    ∀ v v1 v2, P v v1 v2 := by
  rintro P ⟨a,b,c,d,e,f,g,h⟩ l w s
  induction l,w,s using «match».induct <;> grind

/- HOL4: !rl w s. match rl w s ==> sem (FOLDR $# Epsilon rl) w -/
theorem match_implies_sem : ∀ (rl : List (regexp α)) (w : List α) (s : Option (List (regexp α))),
    «match» rl w s → sem (FOLDR Then Epsilon rl) w := by
  apply match_ind (fun l w s => «match» l w s → sem (FOLDR Then Epsilon l) w)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [sem,FOLDR]
  · simp [«match»]
  · intro t w s i h
    rw [«match»] at h
    simp only [FOLDR,List.foldr_cons,sem]
    exact ⟨[],w,rfl,rfl,i h⟩
  · simp [«match»]
  · intro C t d w s ih h
    rw [«match»] at h
    simp only [FOLDR,List.foldr_cons,sem.eq_4]
    exact ⟨[d],w,rfl,by rw [sem]; exact ⟨d,rfl,h.1⟩,ih h.2⟩
  · rintro a b t w s ⟨i,j⟩ h
    rw [«match»] at h
    simp only [FOLDR,List.foldr_cons,sem] at *
    grind
  · intro a b t w s i h
    rw [«match»] at h
    have g := i h
    simp only [FOLDR,List.foldr_cons,sem] at g ⊢
    obtain ⟨u,_,rfl,ha,v,z,rfl,hb,hz⟩ := g
    exact ⟨u++v,z,by simp,⟨u,v,rfl,ha,hb⟩,hz⟩
  · rintro r t w s ⟨i,j⟩ h
    rw [«match»] at h
    split at h
    · contradiction
    next ne =>
      simp only [FOLDR,List.foldr_cons,sem.eq_4]
      rcases h with h|h
      · exact ⟨[],w,rfl,by rw [sem]; exact ⟨[],rfl,trivial⟩,i ne h⟩
      have g := j ne h
      simp only [FOLDR,List.foldr_cons,sem.eq_4] at g
      obtain ⟨u,_,rfl,ha,v,z,rfl,hb,hz⟩ := g
      refine ⟨u++v,z,by simp,?_,hz⟩
      rw [regexp_repeat_thm,sem]
      exact Or.inr (by rw [sem]; exact ⟨u,v,rfl,ha,hb⟩)

/- HOL4: (m (Epsilon::t,w,s) x ⇔ x = (t,w,s)) ∧ (m (Charset C'::t,d::w,s) x ⇔ x = (t,w,NONE) ∧ MEM d C') ∧
  (m (r1 + r2::t,w,s) x ⇔ x = (r1::t,w,s) ∨ x = (r2::t,w,s)) ∧ (m (r1 # r2::t,w,s) x ⇔ x = (r1::r2::t,w,s)) ∧
  (m (Repeat r::t,w,s) x ⇔ x = (t,w,s) ∨ x = (r::Repeat r::t,w,SOME (Repeat r::t))) ∧ (m ([],v7,v8) v1 ⇔ F) ∧
  (m (Charset v15::v12,[],v8) v1 ⇔ F) -/
def m : List (regexp α) × List α × Option (List (regexp α)) →
    List (regexp α) × List α × Option (List (regexp α)) → Prop
  | (.Epsilon :: t, w, s), x => x = (t, w, s)
  | (.Charset C :: t, d :: w, _), x => x = (t, w, none) ∧ MEM d C
  | (.Or r1 r2 :: t, w, s), x => x = (r1 :: t, w, s) ∨ x = (r2 :: t, w, s)
  | (.Then r1 r2 :: t, w, s), x => x = (r1 :: r2 :: t, w, s)
  | (.Repeat r :: t, w, s), x =>
    x = (t, w, s) ∨ x = (r :: .Repeat r :: t, w, some (.Repeat r :: t))
  | ([], _, _), _ => False
  | (.Charset _ :: _, [], _), _ => False

/- HOL4: (match_seq [] ⇔ T) ∧ (∀a. match_seq [a] ⇔ FST a = [] ∧ FST (SND a) = []) ∧
  ∀rest b a. match_seq (a::b::rest) ⇔ m a b ∧ match_seq (b::rest) -/
def match_seq : List (List (regexp α) × List α × Option (List (regexp α))) → Prop
  | [] => True
  | [a] => a.1 = [] ∧ a.2.1 = []
  | a :: b :: rest => m a b ∧ match_seq (b :: rest)

/- HOL4: !P:'a regexp list # 'a list # 'a regexp list option ->
     'a regexp list # 'a list # 'a regexp list option -> bool.
  (!t w s x. P (Epsilon::t,w,s) x) /\
  (!c t d w s x. P (Charset c::t,d::w,s) x) /\
  (!r1 r2 t w s x. P ((r1 + r2)::t,w,s) x) /\
  (!r1 r2 t w s x. P ((r1 # r2)::t,w,s) x) /\
  (!r t w s x. P (Repeat r::t,w,s) x) /\
  (!c t s x. P (Charset c::t,[],s) x) /\
  (!w s. P ([],w) s) ==>
  !v v1 v2 v3 v4 v5. P (v,v1,v2) (v3,v4,v5) -/
theorem m_ind_thm :
    ∀ P : List (regexp α) × List α × Option (List (regexp α)) →
      List (regexp α) × List α × Option (List (regexp α)) → Prop,
    (∀ t w s x, P (Epsilon :: t, w, s) x) ∧
    (∀ c t d w s x, P (Charset c :: t, d :: w, s) x) ∧
    (∀ r1 r2 t w s x, P (Or r1 r2 :: t, w, s) x) ∧
    (∀ r1 r2 t w s x, P (Then r1 r2 :: t, w, s) x) ∧
    (∀ r t w s x, P (Repeat r :: t, w, s) x) ∧
    (∀ c t s x, P (Charset c :: t, [], s) x) ∧
    (∀ w s, P ([], w) s) →
    ∀ v v1 v2 v3 v4 v5, P (v, v1, v2) (v3, v4, v5) := by
  rintro P ⟨a,b,c,d,e,f,g⟩ l w s r u z
  cases l with
  | nil => exact g _ _
  | cons x t => cases x <;> cases w <;> first | apply a | apply b | apply c | apply d | apply e | apply f

/- HOL4: !rl w s rl' w' s'. ~(w = w') ==> m (rl, w, s) (rl',w',s') ==> (s' = NONE) -/
theorem m_thm2 : ∀ (rl : List (regexp α)) (w : List α) (s : Option (List (regexp α)))
    (rl' : List (regexp α)) (w' : List α) (s' : Option (List (regexp α))),
    ¬ (w = w') → m (rl, w, s) (rl', w', s') → s' = none := by
  intro l w s l' w' s'
  cases l with
  | nil => simp [m]
  | cons x t => cases x <;> cases w <;> simp [m] <;> grind

/- HOL4: !a: 'a regexp list # 'a list # 'a regexp list option.
     (?x. a = ([],[],x)) \/ (?h t x. a = ([],h::t,x)) \/
     (?t w s. a = (Epsilon::t,w,s)) \/
     (?c t w s. a = (Charset c::t,[],s)) \/
     (?c d t w s. a = (Charset c::t,d::w,s)) \/
     (?r1 r2 t w s. a = ((r1+r2)::t,w,s)) \/
     (?r1 r2 t w s. a = ((r1#r2)::t,w,s)) \/
     (?r t w s. a = (Repeat r::t,w,s)) -/
theorem cases_lemma {β : Type} [Nonempty β] : ∀ a : List (regexp α) × List α × Option (List (regexp α)),
    (∃ x, a = ([], [], x)) ∨ (∃ h t x, a = ([], h :: t, x)) ∨
    (∃ t w s, a = (Epsilon :: t, w, s)) ∨
    (∃ (c : List α) (t : List (regexp α)) (w : β) (s : Option (List (regexp α))),
      a = (Charset c :: t, [], s)) ∨
    (∃ c d t w s, a = (Charset c :: t, d :: w, s)) ∨
    (∃ r1 r2 t w s, a = (Or r1 r2 :: t, w, s)) ∨
    (∃ r1 r2 t w s, a = (Then r1 r2 :: t, w, s)) ∨
    (∃ r t w s, a = (Repeat r :: t, w, s)) := by
  rintro ⟨l,w,s⟩
  cases l with
  | nil => cases w <;> simp
  | cons a l => cases a <;> cases w <;> simp

/- HOL4: !P:('a regexp list # 'a list # 'a regexp list option) list -> bool.
    P [] /\
    (!x. P [([],[],x)]) /\
    (!r t w s. P [(Repeat r::t,w,s)]) /\
    (!r1 r2 t w s. P [((r1 # r2)::t,w,s)]) /\
    (!r1 r2 t w s. P [((r1 + r2)::t,w,s)]) /\
    (!c d t w s. P [(Charset c::t,d::w,s)]) /\
    (!c t s. P [(Charset c::t,[],s)]) /\
    (!t w s. P [(Epsilon::t,w,s)]) /\
    (!h t s. P [([],h::t,s)]) /\
    (!t w s t' w' s' rst.
        P ((t',w',s')::rst) ==> P((Epsilon::t,w,s)::(t',w',s')::rst)) /\
    (!c t d w s t' w' s' rst.
        P ((t',w',s')::rst) ==> P((Charset c::t,d::w,s)::(t',w',s')::rst)) /\
    (!r1 r2 t w s t' w' s' rst.
        P ((t',w',s')::rst) ==> P(((r1 + r2)::t,w,s)::(t',w',s')::rst)) /\
    (!r1 r2 t w s t' w' s' rst.
        P ((t',w',s')::rst) ==> P(((r1 # r2)::t,w,s)::(t',w',s')::rst)) /\
    (!r t w s t' w' s' rst.
        P ((t',w',s')::rst) ==> P((Repeat r::t,w,s)::(t',w',s')::rst)) /\
    (!c t s h1 t1. P ((Charset c::t,[],s)::h1::t1)) /\
    (!c w s h1 t1. P (([],c::w,s)::h1::t1)) /\
    (!s h1 t1. P (([],[],s)::h1::t1))
   ==>
       !v. P v -/
theorem ms_ind_thm :
    ∀ P : List (List (regexp α) × List α × Option (List (regexp α))) → Prop,
    P [] ∧
    (∀ x, P [([], [], x)]) ∧
    (∀ r t w s, P [(Repeat r :: t, w, s)]) ∧
    (∀ r1 r2 t w s, P [(Then r1 r2 :: t, w, s)]) ∧
    (∀ r1 r2 t w s, P [(Or r1 r2 :: t, w, s)]) ∧
    (∀ c d t w s, P [(Charset c :: t, d :: w, s)]) ∧
    (∀ c t s, P [(Charset c :: t, [], s)]) ∧
    (∀ t w s, P [(Epsilon :: t, w, s)]) ∧
    (∀ h t s, P [([], h :: t, s)]) ∧
    (∀ t w s t' w' s' rst,
      P ((t', w', s') :: rst) → P ((Epsilon :: t, w, s) :: (t', w', s') :: rst)) ∧
    (∀ c t d w s t' w' s' rst,
      P ((t', w', s') :: rst) → P ((Charset c :: t, d :: w, s) :: (t', w', s') :: rst)) ∧
    (∀ r1 r2 t w s t' w' s' rst,
      P ((t', w', s') :: rst) → P ((Or r1 r2 :: t, w, s) :: (t', w', s') :: rst)) ∧
    (∀ r1 r2 t w s t' w' s' rst,
      P ((t', w', s') :: rst) → P ((Then r1 r2 :: t, w, s) :: (t', w', s') :: rst)) ∧
    (∀ r t w s t' w' s' rst,
      P ((t', w', s') :: rst) → P ((Repeat r :: t, w, s) :: (t', w', s') :: rst)) ∧
    (∀ c t s h1 t1, P ((Charset c :: t, [], s) :: h1 :: t1)) ∧
    (∀ c w s h1 t1, P (([], c :: w, s) :: h1 :: t1)) ∧
    (∀ s h1 t1, P (([], [], s) :: h1 :: t1)) →
    ∀ v, P v := by
  rintro P ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q⟩ v
  induction v with
  | nil => exact a
  | cons x xs ih =>
    obtain ⟨r,w,s⟩ := x
    cases xs with
    | nil =>
      cases r with
      | nil => cases w <;> first | apply b | apply i
      | cons x t => cases x <;> cases w <;> first | apply c | apply d | apply e | apply f | apply g | apply h
    | cons y ys =>
      obtain ⟨u,v,z⟩ := y
      cases r with
      | nil => cases w <;> first | apply p | apply q
      | cons x t =>
        cases x <;> cases w <;> first | apply j | apply k | apply l | apply m | apply n | apply o
        all_goals assumption

/- HOL4: !L1 L2. match_seq (L1 ++ L2) ==> match_seq L2 -/
theorem match_seq_down_closed :
    ∀ L1 L2 : List (List (regexp α) × List α × Option (List (regexp α))),
    match_seq (L1 ++ L2) → match_seq L2 := by
  intro l t
  induction l with
  | nil => exact id
  | cons a l ih =>
    rw [List.cons_append]
    intro h
    apply ih
    generalize l ++ t = u at *
    cases u with
    | nil => trivial
    | cons b u => exact h.2

/- HOL4: (∀P acc. split P [] acc = NONE) ∧
  ∀P h t acc. split P (h::t) acc = if P h then SOME (acc,h,t) else split P t (acc ++ [h]) -/
def split {α : Type} : (α → Prop) → List α → List α → Option (List α × α × List α)
  | P, [], acc => none
  | P, h :: t, acc => if P h then some (acc, h, t) else split P t (acc ++ [h])

/- HOL4: (∀ns. change_stop_on_prefix [] ns = []) ∧
  (∀w t s r ns c b.
     change_stop_on_prefix ((Repeat r::t,w,s)::b::c) ns =
     if b = (r::Repeat r::t,w,SOME (Repeat r::t)) then (Repeat r::t,w,ns)::b::c
     else (Repeat r::t,w,ns)::change_stop_on_prefix (b::c) ns) ∧
  (∀w t s ns c1 c. change_stop_on_prefix ((Charset c1::t,w,s)::c) ns = (Charset c1::t,w,ns)::c) ∧
  (∀w s ns c. change_stop_on_prefix (([],w,s)::c) ns = ([],w,ns)::change_stop_on_prefix c ns) ∧
  (∀w v9 s ns c. change_stop_on_prefix ((Epsilon::v9,w,s)::c) ns = (Epsilon::v9,w,ns)::change_stop_on_prefix c ns) ∧
  (∀w v9 v14 v13 s ns c.
     change_stop_on_prefix ((v13 + v14::v9,w,s)::c) ns = (v13 + v14::v9,w,ns)::change_stop_on_prefix c ns) ∧
  (∀w v9 v16 v15 s ns c.
     change_stop_on_prefix ((v15 # v16::v9,w,s)::c) ns = (v15 # v16::v9,w,ns)::change_stop_on_prefix c ns) ∧
  ∀w v9 v17 s ns. change_stop_on_prefix [(Repeat v17::v9,w,s)] ns = (Repeat v17::v9,w,ns)::change_stop_on_prefix [] ns -/
def change_stop_on_prefix : List (List (regexp α) × List α × Option (List (regexp α))) →
    Option (List (regexp α)) → List (List (regexp α) × List α × Option (List (regexp α)))
  | [], _ => []
  | (.Repeat r :: t, w, _) :: b :: c, ns =>
    if b = (r :: .Repeat r :: t, w, some (.Repeat r :: t)) then (.Repeat r :: t, w, ns) :: b :: c
    else (.Repeat r :: t, w, ns) :: change_stop_on_prefix (b :: c) ns
  | (.Charset c1 :: t, w, _) :: c, ns => (.Charset c1 :: t, w, ns) :: c
  | ([], w, _) :: c, ns => ([], w, ns) :: change_stop_on_prefix c ns
  | (.Epsilon :: v9, w, _) :: c, ns => (.Epsilon :: v9, w, ns) :: change_stop_on_prefix c ns
  | (.Or v13 v14 :: v9, w, _) :: c, ns => (.Or v13 v14 :: v9, w, ns) :: change_stop_on_prefix c ns
  | (.Then v15 v16 :: v9, w, _) :: c, ns => (.Then v15 v16 :: v9, w, ns) :: change_stop_on_prefix c ns
  | [(.Repeat v17 :: v9, w, _)], ns => (.Repeat v17 :: v9, w, ns) :: change_stop_on_prefix [] ns
termination_by l => l.length

/- HOL4: !alist stop rl w s x.
    (alist = ((rl,w,s)::x)) ==>
    ?t. change_stop_on_prefix alist stop = (rl,w,stop)::t -/
theorem csp_step_lem :
    ∀ (alist : List (List (regexp α) × List α × Option (List (regexp α))))
      (stop : Option (List (regexp α))) (rl : List (regexp α)) (w : List α)
      (s : Option (List (regexp α))) (x : List (List (regexp α) × List α × Option (List (regexp α)))),
    alist = (rl, w, s) :: x →
    ∃ t, change_stop_on_prefix alist stop = (rl, w, stop) :: t := by
  rintro _ stop rl w s x rfl
  cases rl with
  | nil => simp [change_stop_on_prefix]
  | cons a t =>
    cases a <;> cases x <;> rw [change_stop_on_prefix] <;> (try split) <;> simp

/- HOL4: !L stop. match_seq L ==> match_seq (change_stop_on_prefix L stop) -/
theorem change_stop_on_prefix_thm :
    ∀ (L : List (List (regexp α) × List α × Option (List (regexp α)))) (stop : Option (List (regexp α))),
    match_seq L → match_seq (change_stop_on_prefix L stop) := by
  intro L stop
  induction L with
  | nil => simp [change_stop_on_prefix,match_seq]
  | cons a l ih =>
    obtain ⟨r,w,s⟩ := a
    cases l with
    | nil =>
      cases r with
      | nil => simp [change_stop_on_prefix,match_seq]
      | cons => simp [match_seq]
    | cons b l =>
      obtain ⟨u,v,z⟩ := b
      intro h
      have ht := ih h.2
      obtain ⟨ys,he⟩ := csp_step_lem _ stop u v z l rfl
      rw [he] at ht
      clear ih
      rw [match_seq] at h
      cases r with
      | nil => simp [m] at h
      | cons x t =>
        cases x <;> rw [change_stop_on_prefix] <;> simp only [he,match_seq] at *
        all_goals try split
        all_goals cases w <;> simp only [m, match_seq] at h ⊢ <;> grind

/- HOL4: !l s. LENGTH (change_stop_on_prefix l s) = LENGTH l -/
theorem LENGTH_CSP :
    ∀ (l : List (List (regexp α) × List α × Option (List (regexp α)))) (s : Option (List (regexp α))),
    LENGTH (change_stop_on_prefix l s) = LENGTH l := by
  intro l s
  fun_induction change_stop_on_prefix l s <;> simp_all [LENGTH]

/- HOL4: compose_m_seq [] x2 = x2 ∧ compose_m_seq (v2::v3) [] = v2::v3 ∧
  compose_m_seq (v4::v5) ((r1,w1,s1)::x2) =
  (let
     x1 = MAP (λ(r,w,s). (r ++ r1,w ++ w1,OPTION_MAP (λe. e ++ r1) s)) (v4::v5);
     x2 = change_stop_on_prefix ((r1,w1,s1)::x2) (SND (SND (LAST x1)))
   in
     x1 ++ TL x2) -/
def compose_m_seq : List (List (regexp α) × List α × Option (List (regexp α))) →
    List (List (regexp α) × List α × Option (List (regexp α))) →
      List (List (regexp α) × List α × Option (List (regexp α)))
  | [], x2 => x2
  | v2 :: v3, [] => v2 :: v3
  | v4 :: v5, (r1, w1, s1) :: x2 =>
    let x1 := List.map (fun (r, w, s) => (r ++ r1, w ++ w1, OPTION_MAP (fun e => e ++ r1) s)) (v4 :: v5)
    let x2 := change_stop_on_prefix ((r1, w1, s1) :: x2) (LAST x1).2.2
    x1 ++ TL x2

/- HOL4: (!x. compose_m_seq [] x = x) /\ (!x. compose_m_seq x [] = x) -/
theorem compose_m_seq_null {β : Type} :
    (∀ x : List (List (regexp α) × List α × Option (List (regexp α))), compose_m_seq [] x = x) ∧
    (∀ x : List (List (regexp β) × List β × Option (List (regexp β))), compose_m_seq x [] = x) := by
  constructor <;> intro l <;> cases l <;> rfl

/- HOL4: !mseq r w s r1 w1 s1 s2 x.
     (mseq = ((r1,w1,s1)::x)) ==>
      match_seq mseq ==>
      m (r,w,s) (r1,w1, s2) ==>
      match_seq ((r,w,s)::change_stop_on_prefix ((r1,w1,s1)::x) s2) -/
theorem lem :
    ∀ (mseq : List (List (regexp α) × List α × Option (List (regexp α))))
      (r : List (regexp α)) (w : List α) (s : Option (List (regexp α)))
      (r1 : List (regexp α)) (w1 : List α) (s1 s2 : Option (List (regexp α)))
      (x : List (List (regexp α) × List α × Option (List (regexp α)))),
    mseq = (r1, w1, s1) :: x →
    match_seq mseq →
    m (r, w, s) (r1, w1, s2) →
    match_seq ((r, w, s) :: change_stop_on_prefix ((r1, w1, s1) :: x) s2) := by
  rintro _ r w s u v a b x rfl h e
  have t := change_stop_on_prefix_thm _ b h
  obtain ⟨l,eq⟩ := csp_step_lem _ b u v a x rfl
  rw [eq] at t ⊢
  exact ⟨e,t⟩

/- HOL4: !x1 x2. match_seq x1 ==> match_seq x2 ==> match_seq (compose_m_seq x1 x2) -/
theorem compose_m_seq_thm :
    ∀ x1 x2 : List (List (regexp α) × List α × Option (List (regexp α))),
    match_seq x1 → match_seq x2 → match_seq (compose_m_seq x1 x2) := by
  intro a b ha hb
  cases b with
  | nil => cases a <;> simp [compose_m_seq,ha,match_seq] <;> assumption
  | cons b bs =>
    obtain ⟨r,w,s⟩ := b
    let F := fun (p : List (regexp α) × List α × Option (List (regexp α))) =>
      (p.1 ++ r, p.2.1 ++ w, OPTION_MAP (fun e => e ++ r) p.2.2)
    have step : ∀ a b, m a b → m (F a) (F b) := by
      rintro ⟨l,u,t⟩ b e
      cases l with
      | nil => simp [m] at e
      | cons x l =>
        cases x <;> cases u <;> simp [m] at e <;>
          simp [F,m,OPTION_MAP] <;> grind
    induction a with
    | nil => exact hb
    | cons a l ih =>
      cases l with
      | nil =>
        obtain ⟨x,y,z⟩ := a
        simp [match_seq] at ha
        obtain ⟨rfl,rfl⟩ := ha
        let t := OPTION_MAP (fun e => e ++ r) z
        obtain ⟨u,e⟩ := csp_step_lem _ t r w s bs rfl
        have g := change_stop_on_prefix_thm _ t hb
        rw [e] at g
        simp only [compose_m_seq,List.map_cons,List.map_nil,List.nil_append,LAST]
        change match_seq ((r,w,t) :: TL (change_stop_on_prefix _ t))
        rw [e]; exact g
      | cons b l =>
        rw [match_seq] at ha
        specialize ih ha.2
        simp only [compose_m_seq,List.map_cons,LAST,List.cons_append] at ih ⊢
        exact ⟨step a b ha.1,ih⟩

/- HOL4: !a x y z. match_seq (x++[a]++z) /\ match_seq ([a]++y)
            ==> match_seq (x++[a]++y) -/
theorem match_seq_lemma :
    ∀ (a : List (regexp α) × List α × Option (List (regexp α)))
      (x y z : List (List (regexp α) × List α × Option (List (regexp α)))),
    match_seq (x ++ [a] ++ z) ∧ match_seq ([a] ++ y) → match_seq (x ++ [a] ++ y) := by
  intro a x y z
  induction x with
  | nil => exact fun h => h.2
  | cons b x ih =>
    cases x <;> simp only [List.cons_append,List.nil_append,match_seq] at * <;> grind

/- HOL4: !(r: 'a regexp list) (w:'a list) s r' w' s' x x'.
  ?t. compose_m_seq ((r, w, s)::x) ((r', w', s')::x')
        =
      (r++r', w++w', OPTION_MAP (\e.e++r') s)::t -/
theorem lem_504 :
    ∀ (r : List (regexp α)) (w : List α) (s : Option (List (regexp α)))
      (r' : List (regexp α)) (w' : List α) (s' : Option (List (regexp α)))
      (x x' : List (List (regexp α) × List α × Option (List (regexp α)))),
    ∃ t, compose_m_seq ((r, w, s) :: x) ((r', w', s') :: x') =
      (r ++ r', w ++ w', OPTION_MAP (fun e => e ++ r') s) :: t := by
  intros
  rw [compose_m_seq]
  exact ⟨_,rfl⟩

/- HOL4: !r w. sem r w ==> ?x. match_seq (([r], w, NONE)::x) -/
theorem sem_implies_match_seq_exists : ∀ (r : regexp α) (w : List α),
    sem r w → ∃ x, match_seq (([r], w, none) :: x) := by
  intro r w
  have cat : ∀ (a b : List (regexp α)) (u v : List α),
      (∃ x, match_seq ((a,u,none)::x)) → (∃ y, match_seq ((b,v,none)::y)) →
      ∃ z, match_seq ((a ++ b,u ++ v,none)::z) := by
    rintro a b u v ⟨x,hx⟩ ⟨y,hy⟩
    have e := compose_m_seq_thm _ _ hx hy
    obtain ⟨z,h⟩ := lem_504 a u none b v none x y
    rw [h] at e
    exact ⟨z,e⟩
  induction r generalizing w with
  | Epsilon =>
    rw [sem]
    rintro rfl
    exact ⟨[([],[],none)],rfl,rfl,rfl⟩
  | Charset c =>
    rw [sem]
    rintro ⟨d,rfl,h⟩
    exact ⟨[([],[],none)],⟨rfl,h⟩,rfl,rfl⟩
  | Or a b i j =>
    rw [sem]
    rintro (h|h)
    · obtain ⟨x,hx⟩ := i w h
      exact ⟨([a],w,none)::x,Or.inl rfl,hx⟩
    obtain ⟨x,hx⟩ := j w h
    exact ⟨([b],w,none)::x,Or.inr rfl,hx⟩
  | Then a b i j =>
    rw [sem]
    rintro ⟨u,v,rfl,ha,hb⟩
    obtain ⟨x,hx⟩ := cat _ _ _ _ (i u ha) (j v hb)
    exact ⟨([a,b],u++v,none)::x,rfl,hx⟩
  | Repeat a i =>
    rw [sem]
    rintro ⟨l,rfl,hl⟩
    induction l with
    | nil => exact ⟨[([],[],none)],Or.inl rfl,rfl,rfl⟩
    | cons u l ih =>
      obtain ⟨x,hx⟩ := cat _ _ _ _ (i u hl.1) (ih hl.2)
      exact ⟨_,lem _ _ _ _ _ _ _ (some [Repeat a]) _ rfl hx (Or.inr rfl)⟩

/- HOL4: !P l acc l1 v l2.
     (split P l acc = (SOME (l1, v, l2))) ==> (l1 ++ [v] ++ l2 = acc ++ l) -/
theorem split_thm : ∀ (P : α → Prop) (l acc l1 : List α) (v : α) (l2 : List α),
    split P l acc = some (l1, v, l2) → l1 ++ [v] ++ l2 = acc ++ l := by
  intro P l
  induction l with
  | nil => simp [split,EXISTS]
  | cons a l ih =>
    intro acc
    rw [split]
    split
    · simp
    intro b c d h
    simpa using ih _ b c d h

/- HOL4: !P l acc l1 v l2.
     (split P l acc = (SOME (l1, v, l2))) ==> ?l3. (l1 = acc++l3) -/
theorem split_thm2 : ∀ (P : α → Prop) (l acc l1 : List α) (v : α) (l2 : List α),
    split P l acc = some (l1, v, l2) → ∃ l3, l1 = acc ++ l3 := by
  intro P l
  induction l with
  | nil => simp [split,EXISTS]
  | cons a l ih =>
    intro acc
    rw [split]
    split
    · simp
    intro b c d h
    obtain ⟨u,rfl⟩ := ih _ b c d h
    exact ⟨a::u,by simp⟩

/- HOL4: !P l acc l1 v l2 l3.
    (split P l (l3 ++ acc) = SOME (l3++l1, v, l2))
       =
    (split P l acc = (SOME (l1, v, l2))) -/
theorem split_thm3 : ∀ (P : α → Prop) (l acc l1 : List α) (v : α) (l2 l3 : List α),
    split P l (l3 ++ acc) = some (l3 ++ l1, v, l2) ↔ split P l acc = some (l1, v, l2) := by
  intro P l
  induction l with
  | nil => simp [split]
  | cons a l ih =>
    intro acc b c d e
    rw [split,split]
    split
    · simp
    simpa using ih (acc ++ [a]) b c d e

/- HOL4: !P l acc. (split P l acc = NONE) ==> ~EXISTS P l -/
theorem split_thm4 : ∀ (P : α → Prop) (l acc : List α),
    split P l acc = none → ¬ EXISTS P l := by
  intro P l
  induction l with
  | nil => simp [split,EXISTS]
  | cons a l ih =>
    intro acc
    rw [split]
    split
    · simp
    · simp_all [EXISTS]; exact ih _

/- HOL4: !P l acc acc2. (split P l acc = NONE) ==> (split P l acc2 = NONE) -/
theorem split_thm5 : ∀ (P : α → Prop) (l acc acc2 : List α),
    split P l acc = none → split P l acc2 = none := by
  intro P l
  induction l with
  | nil => simp [split]
  | cons a l ih =>
    intro acc acc2
    rw [split,split]
    split
    · simp
    · exact ih _ _

/- HOL4: !L P a b c acc. (split P L acc = SOME(a,b,c)) ==> P b -/
theorem split_prop_thm : ∀ (L : List α) (P : α → Prop) (a : List α) (b : α) (c acc : List α),
    split P L acc = some (a, b, c) → P b := by
  intro l P a b c
  induction l <;> simp [split] <;> grind

/- HOL4: !l P acc P' l' acc'.
     (l=l') /\ (!x. MEM x l ==> (P x = P' x)) /\ (acc=acc')
       ==> (split P l acc = split P' l' acc') -/
theorem split_cong_thm : ∀ (l : List α) (P : α → Prop) (acc : List α) (P' : α → Prop) (l' acc' : List α),
    l = l' ∧ (∀ x, MEM x l → (P x ↔ P' x)) ∧ acc = acc' →
    split P l acc = split P' l' acc' := by
  rintro l P acc Q _ _ ⟨rfl,h,rfl⟩
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih =>
    rw [split,split,h a (by simp [MEM])]
    rw [ih _ (by intro x e; exact h _ (List.mem_cons_of_mem _ e))]

/- HOL4: !ms l1 r l w z.
  match_seq ms
   ==> (split (\x. ?r l w. x = (Repeat r::l, w, SOME (Repeat r::l))) ms [] =
        SOME (l1,(Repeat r::l,w,SOME(Repeat r::l)), z))
   ==> (~((SND(SND(HD ms))) = SOME (Repeat r::l)) \/ ~((FST(SND(HD ms))) = w))
   ==> ?s. MEM (Repeat r::l, w, s) l1 -/
theorem match_seq_find_lemma :
    ∀ (ms l1 : List (List (regexp α) × List α × Option (List (regexp α))))
      (r : regexp α) (l : List (regexp α)) (w : List α)
      (z : List (List (regexp α) × List α × Option (List (regexp α)))),
    match_seq ms →
    split (fun x => ∃ r l w, x = (Repeat r :: l, w, some (Repeat r :: l))) ms [] =
      some (l1, (Repeat r :: l, w, some (Repeat r :: l)), z) →
    (¬ ((HD ms).2.2 = some (Repeat r :: l)) ∨ ¬ ((HD ms).2.1 = w)) →
    ∃ s, MEM (Repeat r :: l, w, s) l1 := by
  intro ms l r t w z valid eq hd
  have form := split_thm _ _ _ _ _ _ eq
  simp only [List.nil_append,List.append_assoc,List.singleton_append] at form
  subst ms
  clear eq
  induction l with
  | nil => simp [HD] at hd
  | cons a l ih =>
    obtain ⟨u,v,s⟩ := a
    by_cases h : u = Repeat r :: t ∧ v = w
    · exact ⟨s,by simp [MEM,h.1,h.2]⟩
    rw [List.cons_append] at valid hd
    generalize he : l ++ (Repeat r :: t, w, some (Repeat r :: t)) :: z = rest at valid hd
    cases rest with
    | nil => simp at he
    | cons b bs =>
      obtain ⟨u',v',s'⟩ := b
      rw [match_seq] at valid
      have hn : s' ≠ some (Repeat r :: t) ∨ v' ≠ w := by
        have e := valid.1
        change s ≠ _ ∨ v ≠ _ at hd
        cases u with
        | nil => simp [m] at e
        | cons x xs => cases x <;> cases v <;> simp [m] at e <;> grind
      rw [he] at ih
      obtain ⟨a,ha⟩ := ih valid.2 hn
      exact ⟨a,List.mem_cons_of_mem _ ha⟩

theorem Aux.split_length {β : Type} (P : β → Prop) : ∀ (l acc : List β) (a : List β) (h : β) (t : List β),
    split P l acc = some (a, h, t) → a.length + 1 + t.length = acc.length + l.length := by
  intro l
  induction l with
  | nil => intro acc a h t e; simp [split] at e
  | cons x l ih =>
    intro acc a h t e
    rw [split] at e
    split at e
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [List.length_cons]; omega
    · have := ih _ _ _ _ e
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
theorem Aux.change_stop_length (l : List (List (regexp α) × List α × Option (List (regexp α))))
    (ns : Option (List (regexp α))) : (change_stop_on_prefix l ns).length = l.length := by
  fun_induction change_stop_on_prefix l ns <;> simp_all

/- HOL4: ∀ms.
    NS ms =
    case split (λx. ∃r l w. x = (Repeat r::l,w,SOME (Repeat r::l))) ms [] of
      NONE => ms
    | SOME (l1,(bad_r,bad_w,bad_s),z) =>
      (let
         opt = split (λx. ∃s. x = (bad_r,bad_w,s)) l1 []
       in
         if opt = NONE then []
         else
           (let
              (x1,(rl,w1,s1),y) = THE opt
            in
              if ∃ra L. rl = Repeat ra::L ∧ FST (HD z) = L then NS (x1 ++ [(rl,w1,s1)] ++ change_stop_on_prefix z s1)
              else NS (x1 ++ [(rl,w1,s1)] ++ z))) -/
def NS (ms : List (List (regexp α) × List α × Option (List (regexp α)))) :
    List (List (regexp α) × List α × Option (List (regexp α))) :=
  match _h1 : split (fun x => ∃ r l w, x = (.Repeat r :: l, w, some (.Repeat r :: l))) ms [] with
  | none => ms
  | some (l1, (bad_r, bad_w, _), z) =>
    match _h2 : split (fun x => ∃ s, x = (bad_r, bad_w, s)) l1 [] with
    | none => []
    | some (x1, (rl, w1, s1), _) =>
      if ∃ ra L, rl = .Repeat ra :: L ∧ (HD z).1 = L then
        NS (x1 ++ [(rl, w1, s1)] ++ change_stop_on_prefix z s1)
      else NS (x1 ++ [(rl, w1, s1)] ++ z)
termination_by ms.length
decreasing_by
  all_goals
    have e1 := Aux.split_length _ _ _ _ _ _ _h1
    have e2 := Aux.split_length _ _ _ _ _ _ _h2
    simp only [List.length_append, List.length_cons, List.length_nil, Aux.change_stop_length] at e1 e2 ⊢
    omega

/- HOL4: !ms l1 bad_r bad_w z x1 rl w1 s1 y.
        match_seq ms ==>
        (split (\x. ?r l w. x = (Repeat r::l, w, SOME (Repeat r::l))) ms [] =
         SOME (l1, (bad_r, bad_w, bad_s), z)) ==>
        (split (\x. ?s. x = (bad_r, bad_w, s)) l1 [] =
         SOME (x1, (rl, w1, s1), y)) ==>
        if (?ra L. (rl = Repeat ra::L) /\ (FST(HD z) = L)) then
          match_seq (x1 ++ [(rl, w1, s1)] ++ change_stop_on_prefix z s1)
        else
          match_seq (x1 ++ [(rl, w1, s1)] ++ z) -/
theorem match_seq_surg_thm (bad_s : Option (List (regexp α))) :
    ∀ (ms l1 : List (List (regexp α) × List α × Option (List (regexp α))))
      (bad_r : List (regexp α)) (bad_w : List α)
      (z x1 : List (List (regexp α) × List α × Option (List (regexp α))))
      (rl : List (regexp α)) (w1 : List α) (s1 : Option (List (regexp α)))
      (y : List (List (regexp α) × List α × Option (List (regexp α)))),
    match_seq ms →
    split (fun x => ∃ r l w, x = (Repeat r :: l, w, some (Repeat r :: l))) ms [] =
      some (l1, (bad_r, bad_w, bad_s), z) →
    split (fun x => ∃ s, x = (bad_r, bad_w, s)) l1 [] = some (x1, (rl, w1, s1), y) →
    if ∃ ra L, rl = Repeat ra :: L ∧ (HD z).1 = L then
      match_seq (x1 ++ [(rl, w1, s1)] ++ change_stop_on_prefix z s1)
    else match_seq (x1 ++ [(rl, w1, s1)] ++ z) := by
  intro ms l br bw z x rl w s y h e f
  have p := split_prop_thm _ _ _ _ _ _ e
  have q := split_prop_thm _ _ _ _ _ _ f
  obtain ⟨r,t,v,ep⟩ := p
  cases ep
  obtain ⟨s',eq⟩ := q
  cases eq
  have a := split_thm _ _ _ _ _ _ e
  have b := split_thm _ _ _ _ _ _ f
  simp only [List.nil_append,List.append_assoc,List.singleton_append] at a b ⊢
  subst ms l
  clear e f
  have splice : ∀ (u v : List (List (regexp α) × List α × Option (List (regexp α)))) c d,
      match_seq (u ++ c :: d) → match_seq (c :: v) → match_seq (u ++ c :: v) := by
    intro u v c d
    induction u with
    | nil => exact fun _ g => g
    | cons a u ih =>
      cases u <;> simp only [List.cons_append,List.nil_append,match_seq] at * <;> grind
  rw [List.append_assoc,List.cons_append] at h
  have tail := match_seq_down_closed ((Repeat r :: t,bw,s)::y) _ (match_seq_down_closed x _ h)
  split <;> apply splice _ _ _ _ h
  all_goals
    cases z with
    | nil => simp [match_seq] at tail
    | cons u z =>
      rw [match_seq,m] at tail
      obtain ⟨e,g⟩ := tail
      rcases e with rfl|rfl
      all_goals first
        | exact lem _ _ _ _ _ _ _ _ _ rfl g (by rw [m]; exact Or.inl rfl)
        | exact ⟨by rw [m]; exact Or.inr rfl,g⟩
        | simp [HD] at * <;> rename_i bad <;> have := congrArg List.length bad <;> simp at this <;> omega

/- HOL4: !ms. match_seq ms ==> match_seq (NS ms) -/
theorem NS_match_thm : ∀ ms : List (List (regexp α) × List α × Option (List (regexp α))),
    match_seq ms → match_seq (NS ms) := by
  intro l
  fun_induction NS l
  · exact id
  · exact fun _ => trivial
  all_goals
    rename_i e _ _ _ _ _ f c ih
    intro h
    have g := match_seq_surg_thm _ _ _ _ _ _ _ _ _ _ _ h e f
    apply ih
    simpa only [c,if_true,if_false] using g

/- HOL4: !ms r w t. ~MEM (Repeat r::t, w, SOME (Repeat r::t)) (NS ms) -/
theorem NS_is_normal_thm :
    ∀ (ms : List (List (regexp α) × List α × Option (List (regexp α))))
      (r : regexp α) (w : List α) (t : List (regexp α)),
    ¬ MEM (Repeat r :: t, w, some (Repeat r :: t)) (NS ms) := by
  intro l r w t
  fun_induction NS l
  · rename_i l e
    have hn := split_thm4 _ _ _ e
    intro hm
    apply hn
    rw [MEM_EXISTS_LEM] at hm
    clear hn e
    induction l <;> simp_all [EXISTS] <;> grind
  · simp [MEM]
  · assumption
  · assumption

/- HOL4: EXISTS (\y. y = (a,b,c)) L ==> EXISTS (\y. ?c. y = (a,b,c)) L -/
theorem lem_856 {β γ : Type} (a : α) (b : β) (c : γ) (L : List (α × β × γ)) :
    EXISTS (fun y => y = (a, b, c)) L → EXISTS (fun y => ∃ c, y = (a, b, c)) L := by
  induction L <;> simp_all [EXISTS] <;> grind

/- HOL4: !t t' r w. (t = (r,w,NONE)::t') ==>
              match_seq t ==>
             ?t''. (NS t = (r, w, NONE)::t'') -/
theorem NS_HD_THM :
    ∀ (t t' : List (List (regexp α) × List α × Option (List (regexp α))))
      (r : List (regexp α)) (w : List α),
    t = (r, w, none) :: t' → match_seq t → ∃ t'', NS t = (r, w, none) :: t'' := by
  intro l
  fun_induction NS l
  · exact fun t r w e _ => ⟨t,e⟩
  · rename_i e f
    rintro t r w h g
    obtain ⟨a,b,v,eq⟩ := split_prop_thm _ _ _ _ _ _ e
    cases eq
    obtain ⟨s,hs⟩ := match_seq_find_lemma _ _ _ _ _ _ g e (by simp [h,HD])
    have ne := split_thm4 _ _ _ f
    exact (ne (lem_856 _ _ _ _ ((MEM_EXISTS_LEM _ _).mp hs))).elim
  all_goals
    rename_i e u _ _ _ _ f c ih
    intro t r w h g
    have a := split_thm _ _ _ _ _ _ e
    have b := split_thm _ _ _ _ _ _ f
    have v := match_seq_surg_thm _ _ _ _ _ _ _ _ _ _ _ g e f
    simp only [List.nil_append] at a b
    rw [← b, h] at a
    cases u <;> simp only [List.cons_append,List.nil_append,List.cons.injEq] at a <;> obtain ⟨eq, _⟩ := a <;> cases eq <;>
      exact ih _ _ _ rfl (by simpa only [c,if_true,if_false] using v)

/- HOL4: !r w. sem r w ==> match [r] w NONE -/
theorem sem_implies_match : ∀ (r : regexp α) (w : List α), sem r w → «match» [r] w none := by
  intro r w h
  obtain ⟨x,hx⟩ := sem_implies_match_seq_exists r w h
  obtain ⟨y,hy⟩ := NS_HD_THM _ x [r] w rfl hx
  have g := NS_match_thm _ hx
  have normal := NS_is_normal_thm (([r],w,none)::x)
  rw [hy] at g normal
  suffices step : ∀ (l : List (regexp α)) u s t,
      match_seq ((l,u,s) :: t) →
      (∀ a b c, ¬ MEM (Repeat a :: c,b,some (Repeat a :: c)) ((l,u,s)::t)) →
      «match» l u s from step _ _ _ _ g normal
  intro l u s t
  induction t generalizing l u s with
  | nil =>
    simp [match_seq]
    rintro rfl rfl _
    simp [«match»]
  | cons a t ih =>
    obtain ⟨v,w',z⟩ := a
    rintro ⟨e,f⟩ hn
    have recm := ih v w' z f (fun a b c h => hn a b c (List.mem_cons_of_mem _ h))
    cases l with
    | nil => simp [m] at e
    | cons x l =>
      cases x with
      | Repeat a =>
        have ne : s ≠ some (Repeat a :: l) := by
          intro eq
          subst s
          exact hn a u l (by simp [MEM])
        rw [«match», dif_neg ne]
        simp [m] at e
        grind
      | _ => cases u <;> simp [m,«match»] at e ⊢ <;> grind

/- HOL4: !r w. sem r w = match [r] w NONE -/
theorem match_is_correct : ∀ (r : regexp α) (w : List α), sem r w ↔ «match» [r] w none := by
  intro r w
  refine ⟨sem_implies_match r w,fun h => ?_⟩
  have e := match_implies_sem _ _ _ h
  simpa [FOLDR,sem] using e

end regexpMatch

