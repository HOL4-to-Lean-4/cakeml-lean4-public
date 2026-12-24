import CakeML.Prelude.CardinalSets
import CakeML.Prelude.TypeDefinition

noncomputable section
namespace jrhSet
open HOL Classical

/- HOL4: ∃rep. TYPE_DEFINITION (@s. s ≠ ∅ ∧ FINITE s) rep -/
def indCarrier := SELECT (fun s : HOL.set Nat => s ≠ EMPTY ∧ FINITE s)

/- HOL4: ∃rep. TYPE_DEFINITION (@s. s ≠ ∅ ∧ FINITE s) rep -/
structure ind_model where
  n : Nat
  valid : indCarrier n

instance : Nonempty ind_model := by
  have h : indCarrier ≠ EMPTY ∧ FINITE indCarrier := by
    apply Classical.epsilon_spec (p := fun s : HOL.set Nat => s ≠ EMPTY ∧ FINITE s)
    exact ⟨INSERT 0 EMPTY, fun e => by
      have h : INSERT 0 (EMPTY : HOL.set Nat) 0 := Or.inl rfl
      rw [e] at h
      exact h, FINITE.insert _ _ FINITE.empty⟩
  apply Classical.byContradiction
  intro hn
  apply h.1
  funext n
  exact propext ⟨fun p => hn ⟨⟨n,p⟩⟩, False.elim⟩

/- HOL4: (∀a. mk_ind (dest_ind a) = a) ∧ ∀r. (@s. s ≠ ∅ ∧ FINITE s) r ⇔ dest_ind (mk_ind r) = r -/
def dest_ind := ind_model.n

/- HOL4: ind_model_bij leaves mk_ind outside the selected finite set unspecified. -/
opaque mk_ind_other : Nat → ind_model

/- HOL4: (∀a. mk_ind (dest_ind a) = a) ∧ ∀r. (@s. s ≠ ∅ ∧ FINITE s) r ⇔ dest_ind (mk_ind r) = r -/
def mk_ind (n : Nat) : ind_model :=
  if h : indCarrier n then ⟨n,h⟩ else mk_ind_other n

/- HOL4: ∃rep. TYPE_DEFINITION 𝕌(:num) rep -/
structure I where
  n : Nat
  deriving Inhabited

/- HOL4: (∀a. mk_I (dest_I a) = a) ∧ ∀r. 𝕌(:num) r ⇔ dest_I (mk_I r) = r -/
def mk_I := I.mk
/- HOL4: (∀a. mk_I (dest_I a) = a) ∧ ∀r. 𝕌(:num) r ⇔ dest_I (mk_I r) = r -/
def dest_I := I.n

/- An opaque witness exposes its specification as soon as existence is supplied.
   The local existence statements use the same inputs and predicates. -/
namespace Aux
abbrev Witness {α : Type} (p : α → Prop) := {x : α // (∃ y, p y) → p x}

def witness {α : Type} [Nonempty α] (p : α → Prop) : Witness p :=
  ⟨SELECT p, fun h => Classical.epsilon_spec h⟩
end Aux

/- HOL4: ∀x y. I_PAIR x = I_PAIR y ⇔ x = y -/
opaque pairCode : Aux.Witness (fun f : I × I → I => ∀ x y, f x = f y ↔ x = y) :=
  Aux.witness _

/- HOL4: ∀x y. I_PAIR x = I_PAIR y ⇔ x = y -/
def I_PAIR := Subtype.val pairCode

/- HOL4: ∀x y. I_BOOL x = I_BOOL y ⇔ (x ⇔ y) -/
opaque boolCode : {f : Prop → I // ∀ x y, f x = f y ↔ (x ↔ y)} :=
  ⟨fun p => if p then mk_I 1 else mk_I 0, by
    intro x y
    by_cases a : x <;> by_cases b : y <;> simp [a,b,mk_I]⟩

/- HOL4: ∀x y. I_BOOL x = I_BOOL y ⇔ (x ⇔ y) -/
def I_BOOL := boolCode.val

/- HOL4: ∀x y. I_IND x = I_IND y ⇔ x = y -/
opaque indCode : {f : ind_model → I // ∀ x y, f x = f y ↔ x = y} :=
  ⟨fun x => mk_I (dest_ind x), by
    intro x y
    cases x
    cases y
    simp [mk_I, dest_ind]⟩

/- HOL4: ∀x y. I_IND x = I_IND y ⇔ x = y -/
def I_IND := indCode.val

/- HOL4: ∀s. s ≺ 𝕌(:I) ⇒ ∀x y. x ⊆ s ∧ y ⊆ s ∧ I_SET s x = I_SET s y ⇒ x = y -/
opaque setCode (s : HOL.set I) : Aux.Witness (fun f : HOL.set I → I =>
    cardlt s (UNIV : HOL.set I) → ∀ x y, SUBSET x s ∧ SUBSET y s ∧ f x = f y → x = y) :=
  Aux.witness _

/- HOL4: ∀s. s ≺ 𝕌(:I) ⇒ ∀x y. x ⊆ s ∧ y ⊆ s ∧ I_SET s x = I_SET s y ⇒ x = y -/
def I_SET (s : HOL.set I) := Subtype.val (setCode s)

/- HOL4: Datatype:
  setlevel = Ur_bool
           | Ur_ind
           | Powerset setlevel
           | Cartprod setlevel setlevel -/
inductive setlevel_t where
  | Ur_bool
  | Ur_ind
  | Powerset : setlevel_t → setlevel_t
  | Cartprod : setlevel_t → setlevel_t → setlevel_t
  deriving Inhabited

export setlevel_t (Ur_bool Ur_ind Powerset Cartprod)

/- HOL4: setlevel_size Ur_bool = 0 ∧ setlevel_size Ur_ind = 0 ∧ (∀a0. setlevel_size (Powerset a0) = 1 + setlevel_size a0) ∧
  ∀a0 a1. setlevel_size (Cartprod a0 a1) = 1 + (setlevel_size a0 + setlevel_size a1) -/
def setlevel_size : setlevel_t → Nat
  | Ur_bool | Ur_ind => 0
  | Powerset l => 1 + setlevel_size l
  | Cartprod l r => 1 + (setlevel_size l + setlevel_size r)

/- HOL4: (∀v v0 f f0. setlevel_CASE Ur_bool v v0 f f0 = v) ∧ (∀v v0 f f0. setlevel_CASE Ur_ind v v0 f f0 = v0) ∧
  (∀a0 v v0 f f0. setlevel_CASE (Powerset a0) v v0 f f0 = f a0) ∧
  ∀a0 a1 v v0 f f0. setlevel_CASE (Cartprod a0 a1) v v0 f f0 = f0 a0 a1 -/
def setlevel_CASE {α : Type} (l : setlevel_t) (b i : α) (p : setlevel_t → α)
    (c : setlevel_t → setlevel_t → α) : α :=
  match l with
  | Ur_bool => b
  | Ur_ind => i
  | Powerset x => p x
  | Cartprod x y => c x y

/- HOL4: jrhSet$setlevel_CONS -/
opaque setlevel_CONS : Sum Unit (Sum Unit (Sum setlevel_t (setlevel_t × setlevel_t))) → setlevel_t

/- HOL4: setlevel Ur_bool = IMAGE I_BOOL 𝕌(:bool) ∧ setlevel Ur_ind = IMAGE I_IND 𝕌(:ind_model) ∧
  (∀l1 l2. setlevel (Cartprod l1 l2) = IMAGE I_PAIR (setlevel l1 × setlevel l2)) ∧
  ∀l. setlevel (Powerset l) = IMAGE (I_SET (setlevel l)) (POW (setlevel l)) -/
def setlevel : setlevel_t → HOL.set I
  | Ur_bool => IMAGE I_BOOL UNIV
  | Ur_ind => IMAGE I_IND UNIV
  | Cartprod l r => IMAGE I_PAIR (CROSS (setlevel l) (setlevel r))
  | Powerset l => IMAGE (I_SET (setlevel l)) (POW (setlevel l))

/- HOL4: universe = {(t,x) | x ∈ setlevel t} -/
def «universe» : HOL.set (setlevel_t × I) := fun z => setlevel z.1 z.2

/- HOL4: ∃rep. TYPE_DEFINITION universe rep -/
structure V where
  code : setlevel_t × I
  valid : «universe» code

instance : Nonempty V := ⟨⟨(Ur_bool, I_BOOL True), ⟨True, rfl, True.intro⟩⟩⟩

/- HOL4: (∀a. mk_V (dest_V a) = a) ∧ ∀r. universe r ⇔ dest_V (mk_V r) = r -/
def dest_V := V.code

/- HOL4: v_bij leaves mk_V outside universe unspecified. -/
opaque mk_V_other : setlevel_t × I → V

/- HOL4: (∀a. mk_V (dest_V a) = a) ∧ ∀r. universe r ⇔ dest_V (mk_V r) = r -/
def mk_V (r : setlevel_t × I) : V :=
  if h : «universe» r then ⟨r,h⟩ else mk_V_other r

/- HOL4: droplevel (Powerset l) = l, with no other clauses. -/
opaque droplevel_other : setlevel_t → setlevel_t

/- HOL4: ∀l. droplevel (Powerset l) = l -/
def droplevel : setlevel_t → setlevel_t
  | Powerset l => l
  | l => droplevel_other l

/- HOL4: (isasetlevel (Powerset v0) ⇔ T) ∧ (isasetlevel Ur_bool ⇔ F) ∧ (isasetlevel Ur_ind ⇔ F) ∧
  (isasetlevel (Cartprod v2 v3) ⇔ F) -/
def isasetlevel : setlevel_t → Prop
  | Powerset _ => True
  | _ => False

/- HOL4: ∀x. level x = FST (dest_V x) -/
def level (x : V) := (dest_V x).1
/- HOL4: ∀x. element x = SND (dest_V x) -/
def element (x : V) := (dest_V x).2

/- HOL4: ∀x. set x = @s. s ⊆ setlevel (droplevel (level x)) ∧ I_SET (setlevel (droplevel (level x))) s = element x -/
def set (x : V) : HOL.set I :=
  let l := setlevel (droplevel (level x))
  SELECT (fun s => SUBSET s l ∧ I_SET l s = element x)

/- HOL4: ∀x. isaset x ⇔ ∃l. level x = Powerset l -/
def isaset (x : V) := ∃ l, level x = Powerset l

/- HOL4: ∀x s. x ⋲ s ⇔ level s = Powerset (level x) ∧ element x ∈ set s -/
def inset (x s : V) := level s = Powerset (level x) ∧ set s (element x)

/- HOL4: ∀s t. s <=: t ⇔ level s = level t ∧ ∀x. x ⋲ s ⇒ x ⋲ t -/
def subset (s t : V) := level s = level t ∧ ∀ x, inset x s → inset x t

/- HOL4: ∀l. level (emptyset l) = l ∧ ∀x. ¬(x ⋲ emptyset l) -/
opaque emptyPick (l : setlevel_t) : Aux.Witness (fun s : V => level s = l ∧ ∀ x, ¬ inset x s) :=
  Aux.witness _

/- HOL4: ∀l. level (emptyset l) = l ∧ ∀x. ¬(x ⋲ emptyset l) -/
def emptyset (l : setlevel_t) := Subtype.val (emptyPick l)

/- HOL4: ∀s p. level (s suchthat p) = level s ∧ ∀x. x ⋲ (s suchthat p) ⇔ x ⋲ s ∧ p x -/
opaque filterPick (s : V) (p : V → Prop) : Aux.Witness (fun t : V =>
    level t = level s ∧ ∀ x, inset x t ↔ inset x s ∧ p x) := Aux.witness _

/- HOL4: ∀s p. level (s suchthat p) = level s ∧ ∀x. x ⋲ (s suchthat p) ⇔ x ⋲ s ∧ p x -/
def suchthat (s : V) (p : V → Prop) := Subtype.val (filterPick s p)

/- HOL4: ∀s. level (powerset s) = Powerset (level s) ∧ ∀x. x ⋲ powerset s ⇔ x <=: s -/
opaque powerPick (s : V) : Aux.Witness (fun t : V =>
    level t = Powerset (level s) ∧ ∀ x, inset x t ↔ subset x s) := Aux.witness _

/- HOL4: ∀s. level (powerset s) = Powerset (level s) ∧ ∀x. x ⋲ powerset s ⇔ x <=: s -/
def powerset (s : V) := Subtype.val (powerPick s)

/- HOL4: ∀x y. pair x y = mk_V (Cartprod (level x) (level y),I_PAIR (element x,element y)) -/
def pair (x y : V) := mk_V (Cartprod (level x) (level y), I_PAIR (element x,element y))

/- HOL4: ∀p. fst p = @x. ∃y. p = pair x y -/
def fst (p : V) := SELECT (fun x => ∃ y, p = pair x y)
/- HOL4: ∀p. snd p = @y. ∃x. p = pair x y -/
def snd (p : V) := SELECT (fun y => ∃ x, p = pair x y)

/- HOL4: ∀s t.
    level (product s t) = Powerset (Cartprod (droplevel (level s)) (droplevel (level t))) ∧
    ∀z. z ⋲ product s t ⇔ ∃x y. z = pair x y ∧ x ⋲ s ∧ y ⋲ t -/
opaque productPick (s t : V) : Aux.Witness (fun u : V =>
    level u = Powerset (Cartprod (droplevel (level s)) (droplevel (level t))) ∧
    ∀ z, inset z u ↔ ∃ x y, z = pair x y ∧ inset x s ∧ inset y t) := Aux.witness _

/- HOL4: ∀s t.
    level (product s t) = Powerset (Cartprod (droplevel (level s)) (droplevel (level t))) ∧
    ∀z. z ⋲ product s t ⇔ ∃x y. z = pair x y ∧ x ⋲ s ∧ y ⋲ t -/
def product (s t : V) := Subtype.val (productPick s t)

/- HOL4: true = mk_V (Ur_bool,I_BOOL T) -/
def «true» := mk_V (Ur_bool,I_BOOL True)
/- HOL4: false = mk_V (Ur_bool,I_BOOL F) -/
def «false» := mk_V (Ur_bool,I_BOOL False)

/- HOL4: boolset = mk_V (Powerset Ur_bool,I_SET (setlevel Ur_bool) (setlevel Ur_bool)) -/
def boolset := mk_V (Powerset Ur_bool,I_SET (setlevel Ur_bool) (setlevel Ur_bool))

/- HOL4: indset = mk_V (Powerset Ur_ind,I_SET (setlevel Ur_ind) (setlevel Ur_ind)) -/
def indset := mk_V (Powerset Ur_ind,I_SET (setlevel Ur_ind) (setlevel Ur_ind))

/- HOL4: ∀s. (∃x. x ⋲ s) ⇒ ch s ⋲ s -/
opaque memberPick (s : V) : Aux.Witness (fun x => inset x s) := Aux.witness _

/- HOL4: ∀s. (∃x. x ⋲ s) ⇒ ch s ⋲ s -/
def ch (s : V) := Subtype.val (memberPick s)

/- HOL4: ∀s t. funspace s t = (powerset (product s t) suchthat (λu. ∀x. x ⋲ s ⇒ ∃!y. pair x y ⋲ u)) -/
def funspace (s t : V) :=
  suchthat (powerset (product s t)) (fun u => ∀ x, inset x s → EXISTS_UNIQUE (fun y => inset (pair x y) u))

/- HOL4: ∀f x. apply f x = @y. pair x y ⋲ f -/
def apply (f x : V) := SELECT (fun y => inset (pair x y) f)

/- HOL4: ∀s t f. abstract s t f = (product s t suchthat (λz. ∀x y. pair x y = z ⇒ y = f x)) -/
def «abstract» (s t : V) (f : V → V) :=
  suchthat (product s t) (fun z => ∀ x y, pair x y = z → y = f x)

/- HOL4: ∀b. boolean b = if b then true else false -/
def boolean (b : Prop) := if b then jrhSet.true else jrhSet.false
/- HOL4: ∀s x. holds s x ⇔ apply s x = true -/
def holds (s x : V) := apply s x = jrhSet.true

/- HOL4: ∃x. (@s:num->bool. s ≠ {} ∧ FINITE s) x -/
theorem ind_model_exists :
  ∃ x, (SELECT (fun s : HOL.set Nat => s ≠ EMPTY ∧ FINITE s)) x := by
  let x := Classical.choice (inferInstance : Nonempty ind_model)
  exact ⟨x.n,x.valid⟩

/- HOL4: ∃x:num. UNIV x -/
theorem inacc_exists :
  ∃ x : Nat, UNIV x := by
  exact ⟨0,trivial⟩

/- HOL4: ∀s. FINITE s ⇔ s ≺ 𝕌(:num) -/
end jrhSet

namespace Aux.M14PartD
open HOL Classical jrhSet

variable {α β : Type}

theorem finImage (f : α → β) {s : HOL.set α} (h : FINITE s) : FINITE (IMAGE f s) := by
  induction h with
  | empty =>
    have e : IMAGE f EMPTY = EMPTY := by funext y; simp [IMAGE, EMPTY]
    rw [e]; exact .empty
  | insert x s _ ih =>
    have e : IMAGE f (INSERT x s) = INSERT (f x) (IMAGE f s) := by
      funext y
      apply propext
      constructor
      · rintro ⟨u,rfl,rfl|h⟩
        · exact .inl rfl
        · exact .inr ⟨_,rfl,h⟩
      · rintro (rfl|⟨u,rfl,h⟩)
        · exact ⟨_,rfl,.inl rfl⟩
        · exact ⟨_,rfl,.inr h⟩
    rw [e]; exact .insert _ _ ih

theorem finUnion {s t : HOL.set α} (h : FINITE s) (k : FINITE t) : FINITE (UNION s t) := by
  induction h with
  | empty =>
    have e : UNION EMPTY t = t := by funext x; simp [UNION, EMPTY]
    exact e.symm ▸ k
  | insert x s _ ih =>
    have e : UNION (INSERT x s) t = INSERT x (UNION s t) := by
      funext y; simp [UNION, INSERT, or_assoc]
    rw [e]; exact .insert _ _ ih

theorem finPow {s : HOL.set α} (h : FINITE s) : FINITE (POW s) := by
  induction h with
  | empty =>
    have e : POW (EMPTY : HOL.set α) = INSERT EMPTY EMPTY := by
      funext x
      apply propext
      constructor
      · exact fun k => .inl (funext fun y => propext ⟨k y,False.elim⟩)
      · rintro (rfl|h)
        · exact fun _ h => h
        · contradiction
    rw [e]; exact .insert _ _ .empty
  | insert x s _ ih =>
    have e : POW (INSERT x s) = UNION (POW s) (IMAGE (INSERT x) (POW s)) := by
      funext t
      apply propext
      constructor
      · intro k
        by_cases b : t x
        · refine .inr ⟨DELETE t x,?_,fun y u => (k y u.1).resolve_left u.2⟩
          funext y
          by_cases a : y = x <;> simp [INSERT,DELETE,a,b]
        · exact .inl fun y u => (k y u).resolve_left fun a => b (a ▸ u)
      · rintro (k|⟨u,rfl,k⟩)
        · exact fun y h => .inr (k y h)
        · exact fun y h => h.imp_right (k y)
    rw [e]; exact finUnion ih (finImage _ ih)

theorem finCross {s : HOL.set α} {t : HOL.set β} (h : FINITE s) (k : FINITE t) :
    FINITE (CROSS s t) := by
  induction h with
  | empty =>
    have e : CROSS (EMPTY : HOL.set α) t = EMPTY := by funext x; simp [CROSS, EMPTY]
    rw [e]; exact .empty
  | insert x s _ ih =>
    have e : CROSS (INSERT x s) t = UNION (IMAGE (Prod.mk x) t) (CROSS s t) := by
      funext ⟨a,b⟩
      simp [CROSS,INSERT,UNION,IMAGE,or_and_right,and_assoc,exists_and_left]
    rw [e]; exact finUnion (finImage _ k) ih

theorem finCode {s : HOL.set α} (h : FINITE s) :
    ∃ f : α → Nat, ∀ a b, s a → s b → f a = f b → a = b := by
  induction h with
  | empty => exact ⟨fun _ => 0, fun _ _ u => False.elim u⟩
  | insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨fun a => if a = x then 0 else f a + 1, ?_⟩
    intro a b ha hb
    by_cases u : a = x <;> by_cases v : b = x <;> simp [u,v]
    exact hf a b (ha.resolve_left u) (hb.resolve_left v)

theorem freshSeq [Nonempty α] {s : HOL.set α} (h : ¬ FINITE s) :
    ∃ f : Nat → α, INJ f UNIV s := by
  have fresh (t : HOL.set α) (ht : FINITE t) (k : SUBSET t s) : ∃ x, s x ∧ ¬t x := by
    apply byContradiction
    intro hn
    exact h ((show t = s from funext fun x => propext
      ⟨k x,fun u => byContradiction fun v => hn ⟨x,u,v⟩⟩) ▸ ht)
  let pick (t : HOL.set α) := SELECT fun x => s x ∧ ¬ t x
  let seq : Nat → HOL.set α := Nat.rec EMPTY (fun _ t => INSERT (pick t) t)
  have inv (n : Nat) : FINITE (seq n) ∧ SUBSET (seq n) s := by
    induction n with
    | zero => exact ⟨.empty, fun _ u => False.elim u⟩
    | succ n ih =>
      refine ⟨.insert _ _ ih.1, ?_⟩
      intro x hx
      change x = pick (seq n) ∨ seq n x at hx
      rcases hx with rfl|u
      · exact (epsilon_spec (fresh _ ih.1 ih.2)).1
      · exact ih.2 _ u
  have spec (n : Nat) : s (pick (seq n)) ∧ ¬ seq n (pick (seq n)) :=
    epsilon_spec (fresh _ (inv n).1 (inv n).2)
  have ne (i j : Nat) (lt : i < j) : pick (seq i) ≠ pick (seq j) := by
    have hx : seq j (pick (seq i)) := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases a : i = j
        · subst i; exact Or.inl rfl
        · exact Or.inr (ih (by omega))
    exact fun e => (spec j).2 (e ▸ hx)
  refine ⟨fun n => pick (seq n),fun n _ => (spec n).1,?_⟩
  intro i j _ _ e
  have a := mt (ne i j) (fun k => k e)
  have b := mt (ne j i) (fun k => k e.symm)
  omega

theorem squareCode (a b c d : Nat) (h : (a+b)*(a+b)+a = (c+d)*(c+d)+c) :
    a = c ∧ b = d := by
  have lt (x y u v : Nat) (e : x+y < u+v) :
      (x+y)*(x+y)+x < (u+v)*(u+v)+u := by
    have m := Nat.mul_le_mul e e
    simp only [Nat.succ_mul, Nat.mul_succ] at m
    omega
  have e : a+b = c+d := by
    have i := lt a b c d
    have j := lt c d a b
    omega
  rw [e] at h
  omega

end Aux.M14PartD

namespace jrhSet
open HOL Classical _root_.Aux.M14PartD

theorem FINITE_CARD_LT {α : Type} [Nonempty α] :
  ∀ s : HOL.set α, FINITE s ↔ cardlt s (UNIV : HOL.set Nat) := by
  intro s
  constructor
  · intro h
    induction h with
    | empty => rintro ⟨f,h,_⟩; exact h 0 trivial
    | insert x s _ ih =>
      rintro ⟨f,h,k⟩
      by_cases e : ∃ n, f n = x
      · obtain ⟨n,rfl⟩ := e
        refine ih ⟨fun i => f (i+n+1),fun i _ => (h _ trivial).resolve_left
          (fun e => by have := k _ _ trivial trivial e; omega),?_⟩
        intro i j _ _ e
        have := k _ _ trivial trivial e
        omega
      · exact ih ⟨f,fun i _ => (h _ trivial).resolve_left fun a => e ⟨i,a⟩,k⟩
  · exact fun h => byContradiction fun k => h (freshSeq k)

/- HOL4: ∀s. s ≺ 𝕌(:I) ⇔ FINITE s -/
theorem lemma {α : Type} [Nonempty α] :
  ∀ s : HOL.set α, cardlt s (UNIV : HOL.set I) ↔ FINITE s := by
  intro s
  rw [FINITE_CARD_LT]
  constructor
  · rintro h ⟨f,k,i⟩
    apply h
    refine ⟨fun x => f x.n,fun x _ => k _ trivial,?_⟩
    rintro ⟨x⟩ ⟨y⟩ _ _ e
    exact congrArg I.mk (i x y trivial trivial e)
  · rintro h ⟨f,k,i⟩
    exact h ⟨fun n => f ⟨n⟩,fun n _ => k _ trivial,
      fun x y _ _ e => congrArg I.n (i _ _ trivial trivial e)⟩

/- HOL4: 𝕌(:ind_model) ≺ 𝕌(:I) ∧
    ∀s. s ≺ 𝕌(:I) ⇒ POW s ≺ 𝕌(:I) -/
theorem I_AXIOM {α : Type} [Nonempty α] :
  cardlt (UNIV : HOL.set ind_model) (UNIV : HOL.set I) ∧
  ∀ s : HOL.set α, cardlt s (UNIV : HOL.set I) → cardlt (POW s) (UNIV : HOL.set I) := by
  refine ⟨(lemma _).2 ?_, fun s h => (lemma _).2 (finPow ((lemma s).1 h))⟩
  have h : indCarrier ≠ EMPTY ∧ FINITE indCarrier := by
    apply epsilon_spec (p := fun s : HOL.set Nat => s ≠ EMPTY ∧ FINITE s)
    refine ⟨INSERT 0 EMPTY, ?_, .insert _ _ .empty⟩
    intro e
    have u : INSERT 0 (EMPTY : HOL.set Nat) 0 := .inl rfl
    rw [e] at u
    exact u
  have e : (UNIV : HOL.set ind_model) = IMAGE mk_ind indCarrier := by
    funext ⟨n,hn⟩
    exact propext ⟨fun _ => ⟨n,by simp [mk_ind,hn],hn⟩, fun _ => trivial⟩
  rw [e]
  exact finImage _ h.2

/- HOL4: INFINITE 𝕌(:I) -/
theorem I_INFINITE :
  INFINITE (UNIV : HOL.set I) := by
  intro h
  exact (lemma _).2 h ⟨id,fun _ h => h,fun _ _ _ _ e => e⟩

/- HOL4: ∃f:I#I->I. !x y. (f x = f y) ==> (x = y) -/
theorem I_PAIR_EXISTS :
  ∃ f : I × I → I, ∀ x y, f x = f y → x = y := by
  refine ⟨fun (x,y) => ⟨(x.n+y.n)*(x.n+y.n)+x.n⟩, ?_⟩
  rintro ⟨⟨a⟩,⟨b⟩⟩ ⟨⟨c⟩,⟨d⟩⟩ e
  obtain ⟨rfl,rfl⟩ := squareCode a b c d (congrArg I.n e)
  rfl

/- HOL4: 𝕌(:bool) ≺ 𝕌(:I) -/
theorem CARD_BOOL_LT_I :
  cardlt (UNIV : HOL.set Prop) (UNIV : HOL.set I) := by
  apply (lemma _).2
  have e : (UNIV : HOL.set Prop) = INSERT True (INSERT False EMPTY) := by
    funext p
    apply propext
    exact ⟨fun _ => (em p).imp (fun h => propext (iff_true_intro h))
      (fun h => .inl (propext (iff_false_intro h))),fun _ => trivial⟩
  rw [e]
  exact .insert _ _ (.insert _ _ .empty)

/- HOL4: ∃f:bool->I. !x y. (f x = f y) ==> (x = y) -/
theorem I_BOOL_EXISTS :
  ∃ f : Prop → I, ∀ x y, f x = f y → (x ↔ y) := by
  exact ⟨I_BOOL,fun x y => (boolCode.property x y).mp⟩

/- HOL4: ∃f:ind_model->I. !x y. (f x = f y) ==> (x = y) -/
theorem I_IND_EXISTS :
  ∃ f : ind_model → I, ∀ x y, f x = f y → x = y := by
  exact ⟨I_IND,fun x y => (indCode.property x y).mp⟩

/- HOL4: ∀s:I->bool. s ≺ 𝕌(:I) ⇒ ∃f:(I->bool)->I. !x y. x ⊆ s ∧ y ⊆ s ∧ (f x = f y) ==> (x = y) -/
theorem I_SET_EXISTS :
  ∀ s : HOL.set I, cardlt s (UNIV : HOL.set I) →
    ∃ f : HOL.set I → I, ∀ x y, SUBSET x s ∧ SUBSET y s ∧ f x = f y → x = y := by
  intro s h
  obtain ⟨f,k⟩ := finCode (finPow ((lemma _).1 h))
  exact ⟨fun x => ⟨f x⟩,fun x y u => k _ _ u.1 u.2.1 (congrArg I.n u.2.2)⟩

/- HOL4: ∀l. setlevel l ≺ 𝕌(:I) -/
theorem setlevel_CARD :
  ∀ l, cardlt (setlevel l) (UNIV : HOL.set I) := by
  intro l
  apply (lemma _).2
  induction l with
  | Ur_bool => exact finImage I_BOOL ((lemma _).1 CARD_BOOL_LT_I)
  | Ur_ind => exact finImage I_IND ((lemma _).1 (I_AXIOM (α := I)).1)
  | Powerset _ ih => exact finImage _ (finPow ih)
  | Cartprod _ _ i j => exact finImage _ (finCross i j)

/- HOL4: ∀l s t. s ⊆ setlevel l ∧ t ⊆ setlevel l ∧
            (I_SET (setlevel l) s = I_SET (setlevel l) t)
            ⇒ s = t -/
theorem I_SET_SETLEVEL :
  ∀ l s t, SUBSET s (setlevel l) ∧ SUBSET t (setlevel l) ∧
    I_SET (setlevel l) s = I_SET (setlevel l) t → s = t := by
  intro l
  obtain ⟨f,h⟩ := I_SET_EXISTS _ (setlevel_CARD l)
  exact (setCode _).property ⟨f,fun _ => h⟩ (setlevel_CARD l)

/- HOL4: ∃a. a ∈ universe -/
theorem v_exists :
  ∃ a, a ∈ «universe» := by
  exact ⟨_,jrhSet.true.valid⟩

/- HOL4: universe x ⇔ x ∈ universe -/
theorem universe_IN :
  ∀ x, «universe» x ↔ x ∈ «universe» := by
  exact fun _ => Iff.rfl

/- HOL4: ∀l e. e ∈ setlevel l ⇔ dest_V(mk_V(l,e)) = (l,e) -/
theorem V_bij :
  ∀ l e, e ∈ setlevel l ↔ dest_V (mk_V (l,e)) = (l,e) := by
  intro l e
  constructor
  · intro h
    change «universe» (l,e) at h
    simp [mk_V,h,dest_V]
  · intro h
    have u : «universe» (dest_V (mk_V (l,e))) := (mk_V _).valid
    rw [h] at u
    exact u

/- HOL4: ∀x. (element x) ∈ setlevel (level x) -/
theorem ELEMENT_IN_LEVEL :
  ∀ x, element x ∈ setlevel (level x) := by
  exact fun x => x.valid

/- HOL4: ∀x. mk_V(level x,element x) = x -/
theorem SET :
  ∀ x, mk_V (level x,element x) = x := by
  intro x
  change mk_V x.code = x
  rw [mk_V,dif_pos x.valid]

/- HOL4: ∀x s. x <: s ⇒ isaset s -/
theorem MEMBERS_ISASET :
  ∀ x s, inset x s → isaset s := by
  exact fun x _ h => ⟨level x,h.1⟩

/- HOL4: ∀l. ∃x. x ∈ setlevel l -/
theorem LEVEL_NONEMPTY :
  ∀ l, ∃ x, x ∈ setlevel l := by
  intro l
  induction l with
  | Ur_bool => exact ⟨_,True,rfl,trivial⟩
  | Ur_ind => exact ⟨_,Classical.choice inferInstance,rfl,trivial⟩
  | Powerset l _ => exact ⟨_,setlevel l,rfl,fun _ h => h⟩
  | Cartprod _ _ i j =>
    obtain ⟨x,h⟩ := i
    obtain ⟨y,k⟩ := j
    exact ⟨_,(x,y),rfl,h,k⟩

/- HOL4: ∀l. ∃s. level s = l -/
theorem LEVEL_SET_EXISTS :
  ∀ l, ∃ s, level s = l := by
  intro l
  obtain ⟨e,h⟩ := LEVEL_NONEMPTY l
  exact ⟨_,congrArg Prod.fst ((V_bij l e).mp h)⟩

/- HOL4: e ∈ setlevel l ⇒
      level(mk_V(l,e)) = l ∧ element(mk_V(l,e)) = e -/
theorem MK_V_CLAUSES :
  ∀ e l, e ∈ setlevel l → level (mk_V (l,e)) = l ∧ element (mk_V (l,e)) = e := by
  intro e l h
  have k := (V_bij l e).mp h
  exact ⟨congrArg Prod.fst k,congrArg Prod.snd k⟩

/- HOL4: s ⊆ setlevel l ⇒
    set(mk_V(Powerset l,I_SET (setlevel l) s)) = s ∧
    level(mk_V(Powerset l,I_SET (setlevel l) s)) = Powerset l ∧
    element(mk_V(Powerset l,I_SET (setlevel l) s)) = I_SET (setlevel l) s -/
theorem MK_V_SET :
  ∀ s l, SUBSET s (setlevel l) →
    set (mk_V (Powerset l,I_SET (setlevel l) s)) = s ∧
    level (mk_V (Powerset l,I_SET (setlevel l) s)) = Powerset l ∧
    element (mk_V (Powerset l,I_SET (setlevel l) s)) = I_SET (setlevel l) s := by
  intro s l h
  obtain ⟨a,b⟩ := MK_V_CLAUSES (I_SET (setlevel l) s) (Powerset l) ⟨s,rfl,h⟩
  refine ⟨?_,a,b⟩
  unfold set
  rw [a,b,droplevel]
  have k := epsilon_spec (p := fun t => SUBSET t (setlevel l) ∧
    I_SET (setlevel l) t = I_SET (setlevel l) s) ⟨s,h,rfl⟩
  exact I_SET_SETLEVEL l _ s ⟨k.1,h,k.2⟩

/- HOL4: ∀l. ∃s. level s = l ∧ ∀x. ¬(x <: s) -/
end jrhSet

namespace Aux.M14PartD
open HOL Classical jrhSet

theorem sameCode {x y : V} (h : level x = level y) (e : element x = element y) : x = y := by
  calc
    x = mk_V (level x,element x) := (SET x).symm
    _ = mk_V (level y,element y) := by rw [h,e]
    _ = y := SET y

theorem collect (l : setlevel_t) (p : V → Prop) (hp : ∀ x, p x → level x = l) :
    ∃ s, level s = Powerset l ∧ ∀ x, inset x s ↔ p x := by
  let t : HOL.set I := IMAGE element p
  have sub : SUBSET t (setlevel l) := by
    rintro _ ⟨x,rfl,h⟩
    rw [← hp x h]
    exact ELEMENT_IN_LEVEL x
  obtain ⟨a,b,_⟩ := MK_V_SET t l sub
  refine ⟨_,b,?_⟩
  intro x
  rw [inset,b,a]
  constructor
  · rintro ⟨e,y,k,h⟩
    exact (sameCode ((setlevel_t.Powerset.inj e).symm.trans (hp y h).symm) k).symm ▸ h
  · exact fun h => ⟨congrArg Powerset (hp x h).symm,x,rfl,h⟩

end Aux.M14PartD

namespace jrhSet
open HOL Classical _root_.Aux.M14PartD

theorem EMPTY_EXISTS :
  ∀ l, ∃ s, level s = l ∧ ∀ x, ¬ inset x s := by
  intro l
  by_cases h : ∃ a, l = Powerset a
  · obtain ⟨a,rfl⟩ := h
    obtain ⟨s,k,u⟩ := collect a (fun _ => False) (fun _ => False.elim)
    exact ⟨s,k,fun x => (u x).mp⟩
  · obtain ⟨s,k⟩ := LEVEL_SET_EXISTS l
    exact ⟨s,k,fun x u => h ⟨_,k.symm.trans u.1⟩⟩

/- HOL4: ∀s p. ∃t. level t = level s ∧ ∀x. x <: t ⇔ x <: s ∧ p x -/
theorem COMPREHENSION_EXISTS :
  ∀ s (p : V → Prop), ∃ t, level t = level s ∧ ∀ x, inset x t ↔ inset x s ∧ p x := by
  intro s p
  by_cases h : isaset s
  · obtain ⟨l,e⟩ := h
    rw [e]
    exact collect l _ fun x u => setlevel_t.Powerset.inj (u.1.1.symm.trans e)
  · exact ⟨s,rfl,fun x => ⟨fun u => (h (MEMBERS_ISASET x s u)).elim,And.left⟩⟩

/- HOL4: ∀l. ∃s. (level s = Powerset l) ∧
            ∀x. x <: s ⇔ level x = l ∧ element x ∈ setlevel l -/
theorem SETLEVEL_EXISTS :
  ∀ l, ∃ s, level s = Powerset l ∧
    ∀ x, inset x s ↔ level x = l ∧ element x ∈ setlevel l := by
  exact fun l => collect l _ fun _ h => h.1

/- HOL4: ∀s. isaset s ⇒
        set s ⊆ setlevel(droplevel(level s)) ∧
        I_SET (setlevel(droplevel(level s))) (set s) = element s -/
theorem SET_DECOMP :
  ∀ s, isaset s → SUBSET (set s) (setlevel (droplevel (level s))) ∧
    I_SET (setlevel (droplevel (level s))) (set s) = element s := by
  rintro s ⟨l,e⟩
  have h := ELEMENT_IN_LEVEL s
  rw [e,setlevel] at h
  obtain ⟨t,a,b⟩ := h
  unfold set
  rw [e,droplevel]
  exact epsilon_spec (p := fun u => SUBSET u (setlevel l) ∧ I_SET (setlevel l) u = element s) ⟨t,b,a.symm⟩

/- HOL4: ∀s. isaset s ⇒ set s ⊆ setlevel(droplevel(level s)) -/
theorem SET_SUBSET_SETLEVEL :
  ∀ s, isaset s → SUBSET (set s) (setlevel (droplevel (level s))) := by
  exact fun s h => (SET_DECOMP s h).1

/- HOL4: ∀s. ∃t. level t = Powerset(level s) ∧ ∀x. x <: t ⇔ x <=: s -/
theorem POWERSET_EXISTS :
  ∀ s, ∃ t, level t = Powerset (level s) ∧ ∀ x, inset x t ↔ subset x s := by
  exact fun s => collect _ _ fun _ h => h.1

/- HOL4: ∀x y l m. x ∈ setlevel l ∧ y ∈ setlevel m
              ⇒ I_PAIR(x,y) ∈ setlevel (Cartprod l m) -/
theorem PAIR_IN_LEVEL :
  ∀ x y l m, x ∈ setlevel l ∧ y ∈ setlevel m → I_PAIR (x,y) ∈ setlevel (Cartprod l m) := by
  exact fun x y _ _ h => ⟨(x,y),rfl,h⟩

/- HOL4: dest_V(pair x y) = (Cartprod (level x) (level y), I_PAIR(element x,element y)) -/
theorem DEST_MK_PAIR :
  ∀ x y, dest_V (pair x y) = (Cartprod (level x) (level y), I_PAIR (element x,element y)) := by
  exact fun x y => (V_bij _ _).mp (PAIR_IN_LEVEL _ _ _ _ ⟨ELEMENT_IN_LEVEL x,ELEMENT_IN_LEVEL y⟩)

/- HOL4: ∀x1 y1 x2 y2. (pair x1 y1 = pair x2 y2) ⇔ (x1 = x2) ∧ (y1 = y2) -/
theorem PAIR_INJ :
  ∀ x1 y1 x2 y2, pair x1 y1 = pair x2 y2 ↔ x1 = x2 ∧ y1 = y2 := by
  intro a b c d
  constructor
  · intro e
    have k := congrArg dest_V e
    rw [DEST_MK_PAIR,DEST_MK_PAIR] at k
    obtain ⟨u,v⟩ := Prod.mk.inj k
    obtain ⟨l,m⟩ := setlevel_t.Cartprod.inj u
    obtain ⟨f,h⟩ := I_PAIR_EXISTS
    have i := pairCode.property ⟨f,fun x y => ⟨h x y,congrArg f⟩⟩
    obtain ⟨x,y⟩ := Prod.mk.inj ((i _ _).mp v)
    exact ⟨sameCode l x,sameCode m y⟩
  · rintro ⟨rfl,rfl⟩; rfl

/- HOL4: ∀x y. level(pair x y) = Cartprod (level x) (level y) -/
theorem LEVEL_PAIR :
  ∀ x y, level (pair x y) = Cartprod (level x) (level y) := by
  exact fun x y => congrArg Prod.fst (DEST_MK_PAIR x y)

/- HOL4: ∀x y. (fst(pair x y) = x) ∧ (snd(pair x y) = y) -/
theorem PAIR_CLAUSES :
  ∀ x y, fst (pair x y) = x ∧ snd (pair x y) = y := by
  intro x y
  have a : ∃ z, pair x y = pair (fst (pair x y)) z :=
    epsilon_spec (p := fun t => ∃ z, pair x y = pair t z) ⟨x,y,rfl⟩
  have b : ∃ z, pair x y = pair z (snd (pair x y)) :=
    epsilon_spec (p := fun t => ∃ z, pair x y = pair z t) ⟨y,x,rfl⟩
  exact ⟨((PAIR_INJ _ _ _ _).mp a.choose_spec).1.symm,((PAIR_INJ _ _ _ _).mp b.choose_spec).2.symm⟩

/- HOL4: ∀s t. ∃u. level u = Powerset(Cartprod (droplevel(level s))
                                          (droplevel(level t))) ∧
              ∀z. z <: u ⇔ ∃x y. (z = pair x y) ∧ x <: s ∧ y <: t -/
theorem CARTESIAN_EXISTS :
  ∀ s t, ∃ u, level u = Powerset (Cartprod (droplevel (level s)) (droplevel (level t))) ∧
    ∀ z, inset z u ↔ ∃ x y, z = pair x y ∧ inset x s ∧ inset y t := by
  intro s t
  apply collect
  rintro _ ⟨x,y,rfl,h,k⟩
  rw [LEVEL_PAIR,h.1,k.1,droplevel,droplevel]

/- HOL4: ∀s. isaset s ∧ e ∈ set s ⇒
        ∃x. e = element x ∧ level s = Powerset (level x) ∧ x <: s -/
theorem IN_SET_ELEMENT :
  ∀ e s, isaset s ∧ e ∈ set s →
    ∃ x, e = element x ∧ level s = Powerset (level x) ∧ inset x s := by
  rintro e s ⟨h,k⟩
  have u := SET_SUBSET_SETLEVEL s h e k
  obtain ⟨l,r⟩ := h
  rw [r,droplevel] at u
  obtain ⟨a,b⟩ := MK_V_CLAUSES _ _ u
  have m := r.trans (congrArg Powerset a.symm)
  exact ⟨_,b.symm,m,m,b.symm ▸ k⟩

/- HOL4: isaset s ∧ isaset t ⇒
    (s <=: t ⇔ level s = level t ∧ set s SUBSET set t) -/
theorem SUBSET_ALT :
  ∀ s t, isaset s ∧ isaset t → (subset s t ↔ level s = level t ∧ SUBSET (set s) (set t)) := by
  rintro s t ⟨hs,ht⟩
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro i hi
    obtain ⟨x,rfl,_,k⟩ := IN_SET_ELEMENT i s ⟨hs,hi⟩
    exact (h x k).2
  · exact fun ⟨e,h⟩ => ⟨e,fun _ k => ⟨e.symm.trans k.1,h _ k.2⟩⟩

/- HOL4: ∀s t. isaset s ∧ isaset t ∧ s <=: t ∧ t <=: s ⇒ s = t -/
theorem SUBSET_ANTISYM_LEVEL :
  ∀ s t, isaset s ∧ isaset t ∧ subset s t ∧ subset t s → s = t := by
  rintro s t ⟨a,b,h,k⟩
  obtain ⟨e,u⟩ := (SUBSET_ALT _ _ ⟨a,b⟩).mp h
  have v := ((SUBSET_ALT _ _ ⟨b,a⟩).mp k).2
  have d : set s = set t := funext fun x => propext ⟨u x,v x⟩
  apply sameCode e
  rw [← (SET_DECOMP s a).2, ← (SET_DECOMP t b).2,e,d]

/- HOL4: ∀s t. isaset s ∧ isaset t ∧ level s = level t ∧ (∀x. x <: s ⇔ x <: t) ⇒ s = t -/
theorem EXTENSIONALITY_LEVEL :
  ∀ s t, isaset s ∧ isaset t ∧ level s = level t ∧ (∀ x, inset x s ↔ inset x t) → s = t := by
  rintro s t ⟨a,b,e,h⟩
  exact SUBSET_ANTISYM_LEVEL s t ⟨a,b,⟨e,fun x => (h x).mp⟩,e.symm,fun x => (h x).mpr⟩

/- HOL4: ∀s t. (∃x. x <: s) ∧ (∃x. x <: t) ∧ (∀x. x <: s ⇔ x <: t) ⇒ s = t -/
theorem EXTENSIONALITY_NONEMPTY :
  ∀ s t, (∃ x, inset x s) ∧ (∃ x, inset x t) ∧ (∀ x, inset x s ↔ inset x t) → s = t := by
  rintro s t ⟨⟨x,h⟩,_,k⟩
  have u := (k x).mp h
  exact EXTENSIONALITY_LEVEL _ _ ⟨MEMBERS_ISASET _ _ h,MEMBERS_ISASET _ _ u,h.1.trans u.1.symm,k⟩

/- HOL4: ∀b. I_BOOL b ∈ setlevel Ur_bool -/
theorem setlevel_bool :
  ∀ b, I_BOOL b ∈ setlevel Ur_bool := by
  exact fun b => ⟨b,rfl,trivial⟩

/- HOL4: ∀x. x <: boolset ⇔ x = true ∨ x = false -/
theorem IN_BOOL :
  ∀ x, inset x boolset ↔ x = jrhSet.true ∨ x = jrhSet.false := by
  intro x
  obtain ⟨a,b,_⟩ := MK_V_SET (setlevel Ur_bool) Ur_bool (fun _ h => h)
  rw [inset,boolset,b,a]
  constructor
  · rintro ⟨l,p,e,_⟩
    have eq : x = mk_V (Ur_bool,I_BOOL p) := by
      calc
        _ = _ := (SET x).symm
        _ = _ := by rw [← setlevel_t.Powerset.inj l,e]
    rcases em p with h|h
    · rw [propext (iff_true_intro h)] at eq; exact .inl eq
    · rw [propext (iff_false_intro h)] at eq; exact .inr eq
  · rintro (rfl|rfl)
    · obtain ⟨u,v⟩ := MK_V_CLAUSES _ _ (setlevel_bool True)
      unfold jrhSet.true
      rw [u,v]; exact ⟨rfl,setlevel_bool _⟩
    · obtain ⟨u,v⟩ := MK_V_CLAUSES _ _ (setlevel_bool False)
      unfold jrhSet.false
      rw [u,v]; exact ⟨rfl,setlevel_bool _⟩

/- HOL4: true ≠ false -/
theorem TRUE_NE_FALSE :
  jrhSet.true ≠ jrhSet.false := by
  intro h
  have k := congrArg element h
  unfold jrhSet.true jrhSet.false at k
  rw [(MK_V_CLAUSES _ _ (setlevel_bool True)).2,(MK_V_CLAUSES _ _ (setlevel_bool False)).2] at k
  exact ((boolCode.property True False).mp k).mp trivial

/- HOL4: ∀x y. x <: boolset ∧ y <: boolset ∧ ((x = true) ⇔ (y = true))
          ⇒ x = y -/
theorem BOOLEAN_EQ :
  ∀ x y, inset x boolset ∧ inset y boolset ∧ (x = jrhSet.true ↔ y = jrhSet.true) → x = y := by
  rintro x y ⟨a,b,h⟩
  rcases (IN_BOOL x).mp a with rfl|u
  · exact ((h.mp rfl).symm)
  rcases (IN_BOOL y).mp b with rfl|v
  · exact h.mpr rfl
  exact u.trans v.symm

/- HOL4: ∃f. (∀i:ind_model. f i <: indset) ∧ (∀i j. f i = f j ⇒ i = j) -/
theorem INDSET_IND_MODEL :
  ∃ f : ind_model → V, (∀ i, inset (f i) indset) ∧ ∀ i j, f i = f j → i = j := by
  have k (i : ind_model) : I_IND i ∈ setlevel Ur_ind := ⟨i,rfl,trivial⟩
  refine ⟨fun i => mk_V (Ur_ind,I_IND i),?_,?_⟩
  · intro i
    obtain ⟨a,b,_⟩ := MK_V_SET (setlevel Ur_ind) Ur_ind (fun _ h => h)
    obtain ⟨u,v⟩ := MK_V_CLAUSES _ _ (k i)
    rw [inset,indset,a,b,u,v]
    exact ⟨rfl,k _⟩
  · intro i j h
    have e := congrArg element h
    rw [(MK_V_CLAUSES _ _ (k i)).2,(MK_V_CLAUSES _ _ (k j)).2] at e
    exact (indCode.property _ _).mp e

/- HOL4: ∃x. x <: indset -/
theorem INDSET_INHABITED :
  ∃ x, inset x indset := by
  obtain ⟨f,h,_⟩ := INDSET_IND_MODEL
  exact ⟨_,h (Classical.choice inferInstance)⟩

/- HOL4: !x s. x <: powerset s <=> x <=: s -/
theorem IN_POWERSET :
  ∀ x s, inset x (powerset s) ↔ subset x s := by
  exact fun x s => ((powerPick s).property (POWERSET_EXISTS s)).2 x

/- HOL4: !z s t. z <: product s t <=> ?x y. (z = pair x y) /\ x <: s /\ y <: t -/
theorem IN_PRODUCT :
  ∀ z s t, inset z (product s t) ↔ ∃ x y, z = pair x y ∧ inset x s ∧ inset y t := by
  exact fun z s t => ((productPick s t).property (CARTESIAN_EXISTS s t)).2 z

/- HOL4: !p s x. x <: (s suchthat p) <=> x <: s /\ p x -/
theorem IN_COMPREHENSION :
  ∀ p s x, inset x (suchthat s p) ↔ inset x s ∧ p x := by
  exact fun p s x => ((filterPick s p).property (COMPREHENSION_EXISTS s p)).2 x

/- HOL4: (?x. x <: s) /\ (?y. y <: t) ==> ?z. z <: product s t -/
theorem PRODUCT_INHABITED :
  ∀ s t, (∃ x, inset x s) ∧ (∃ y, inset y t) → ∃ z, inset z (product s t) := by
  rintro s t ⟨⟨x,h⟩,⟨y,k⟩⟩
  exact ⟨_,(IN_PRODUCT _ _ _).mpr ⟨x,y,rfl,h,k⟩⟩

/- HOL4: ∀f x s t. x <: s ∧ f x <: t ⇒ apply(abstract s t f) x = f x -/
end jrhSet

namespace Aux.M14PartD
open HOL Classical jrhSet

theorem graph {s t x : V} {f : V → V} (h : inset x s) (k : inset (f x) t) :
    inset (pair x (f x)) («abstract» s t f) := by
  rw [«abstract», IN_COMPREHENSION]
  refine ⟨(IN_PRODUCT _ _ _).mpr ⟨_,_,rfl,h,k⟩,?_⟩
  intro a b e
  obtain ⟨rfl,rfl⟩ := (PAIR_INJ _ _ _ _).mp e
  rfl

theorem graphValue {s t x y : V} {f : V → V} (h : inset (pair x y) («abstract» s t f)) :
    y = f x := ((IN_COMPREHENSION _ _ _).mp h).2 _ _ rfl

theorem functionGraph {s t f : V} (h : inset f (funspace s t)) :
    subset f (product s t) ∧ ∀ x, inset x s →
      EXISTS_UNIQUE (fun y => inset (pair x y) f) := by
  rw [funspace, IN_COMPREHENSION, IN_POWERSET] at h
  exact h

theorem applied {s t f x : V} (h : inset f (funspace s t)) (k : inset x s) :
    inset (pair x (jrhSet.apply f x)) f :=
  epsilon_spec (p := fun y => inset (pair x y) f) ((functionGraph h).2 x k).1

end Aux.M14PartD

namespace jrhSet
open HOL Classical _root_.Aux.M14PartD

theorem APPLY_ABSTRACT :
  ∀ (f : V → V) x s t, inset x s ∧ inset (f x) t → apply («abstract» s t f) x = f x := by
  rintro f x s t ⟨h,k⟩
  exact graphValue (s := s) (t := t) (epsilon_spec
    (p := fun y => inset (pair x y) («abstract» s t f)) ⟨_,graph h k⟩)

/- HOL4: ∀f x s t. x <: s ∧ f <: funspace s t ⇒ apply f x <: t -/
theorem APPLY_IN_RANSPACE :
  ∀ f x s t, inset x s ∧ inset f (funspace s t) → inset (apply f x) t := by
  rintro f x s t ⟨a,b⟩
  have h := (functionGraph b).1.2 _ (applied b a)
  obtain ⟨u,v,e,_,hv⟩ := (IN_PRODUCT _ _ _).mp h
  exact ((PAIR_INJ _ _ _ _).mp e).2.symm ▸ hv

/- HOL4: ∀f x s t. (∀x. x <: s ⇒ f x <: t) ⇒ abstract s t f <: funspace s t -/
theorem ABSTRACT_IN_FUNSPACE {α : Type} [Nonempty α] :
  ∀ (f : V → V) (x : α) s t, (∀ x, inset x s → inset (f x) t) →
    inset («abstract» s t f) (funspace s t) := by
  intro f _ s t h
  rw [funspace,IN_COMPREHENSION,IN_POWERSET]
  refine ⟨⟨((filterPick _ _).property (COMPREHENSION_EXISTS _ _)).1,
    fun _ k => ((IN_COMPREHENSION _ _ _).mp k).1⟩,?_⟩
  intro x hx
  exact ⟨⟨_,graph hx (h _ hx)⟩,fun _ _ a b => (graphValue a).trans (graphValue b).symm⟩

/- HOL4: ∀s t. ((∃x. x <: s) ⇒ (∃y. y <: t)) ⇒ ∃f. f <: funspace s t -/
theorem FUNSPACE_INHABITED :
  ∀ s t, ((∃ x, inset x s) → ∃ y, inset y t) → ∃ f, inset f (funspace s t) := by
  intro s t h
  exact ⟨_,ABSTRACT_IN_FUNSPACE (fun _ => ch t) () s t
    fun x hx => (memberPick t).property (h ⟨x,hx⟩)⟩

/- HOL4: ∀s t1 t2 f g.
      (∃x. x <: s) ∧
      (∀x. x <: s ⇒ f x <: t1 ∧ g x <: t2 ∧ f x = g x)
      ⇒ abstract s t1 f = abstract s t2 g -/
theorem ABSTRACT_EQ :
  ∀ s t1 t2 (f g : V → V), (∃ x, inset x s) ∧
    (∀ x, inset x s → inset (f x) t1 ∧ inset (g x) t2 ∧ f x = g x) →
    «abstract» s t1 f = «abstract» s t2 g := by
  rintro s t u f g ⟨⟨a,ha⟩,h⟩
  apply EXTENSIONALITY_NONEMPTY
  refine ⟨⟨_,graph ha (h _ ha).1⟩,⟨_,graph ha (h _ ha).2.1⟩,?_⟩
  intro z
  constructor
  · intro k
    obtain ⟨x,y,rfl,hx,_⟩ := (IN_PRODUCT _ _ _).mp ((IN_COMPREHENSION _ _ _).mp k).1
    rw [graphValue k,(h x hx).2.2]
    exact graph hx (h x hx).2.1
  · intro k
    obtain ⟨x,y,rfl,hx,_⟩ := (IN_PRODUCT _ _ _).mp ((IN_COMPREHENSION _ _ _).mp k).1
    rw [graphValue k,← (h x hx).2.2]
    exact graph hx (h x hx).1

/- HOL4: ∀b. boolean b <: boolset -/
theorem BOOLEAN_IN_BOOLSET :
  ∀ b, inset (boolean b) boolset := by
  intro b
  rw [IN_BOOL,boolean]
  split <;> simp

/- HOL4: ∀b. boolean b = true ⇔ b -/
theorem BOOLEAN_EQ_TRUE :
  ∀ b, boolean b = jrhSet.true ↔ b := by
  intro b
  by_cases h : b <;> simp [boolean,h,Ne.symm TRUE_NE_FALSE]

/- HOL4: ∀z s t. z <: funspace s t ∧ (∃z. z <: s) ∧ (∃z. z <: t) ⇒
    ∃f. z = abstract s t f ∧ (∀x. x <: s ⇒ f x <: t) -/
theorem in_funspace_abstract :
  ∀ z s t, inset z (funspace s t) ∧ (∃ z, inset z s) ∧ (∃ z, inset z t) →
    ∃ f, z = «abstract» s t f ∧ (∀ x, inset x s → inset (f x) t) := by
  rintro z s t ⟨h,⟨a,k⟩,_⟩
  have r := fun x hx => APPLY_IN_RANSPACE z x s t ⟨hx,h⟩
  refine ⟨apply z,?_,r⟩
  apply EXTENSIONALITY_NONEMPTY
  refine ⟨⟨_,applied h k⟩,⟨_,graph k (r _ k)⟩,?_⟩
  intro w
  constructor
  · intro m
    obtain ⟨x,y,rfl,hx,_⟩ := (IN_PRODUCT _ _ _).mp ((functionGraph h).1.2 _ m)
    rw [((functionGraph h).2 x hx).2 y _ m (applied h hx)]
    exact graph hx (r _ hx)
  · intro m
    obtain ⟨x,y,rfl,hx,_⟩ := (IN_PRODUCT _ _ _).mp ((IN_COMPREHENSION _ _ _).mp m).1
    rw [graphValue m]
    exact applied h hx

/- HOL4: WF $<: -/
theorem WF_inset :
  WF inset := by
  rintro B ⟨x,h⟩
  generalize e : setlevel_size (level x) = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases b : ∃ y, inset y x ∧ B y
    · obtain ⟨y,k,m⟩ := b
      rw [k.1,setlevel_size] at e
      exact ih (setlevel_size (level y)) (by omega) y m rfl
    · exact ⟨x,h,fun y u v => b ⟨y,u,v⟩⟩

/- HOL4: ∀P. (∀x. (∀y. y ⋲ x ⇒ P y) ⇒ P x) ⇒ ∀x. P x -/
theorem inset_ind :
  ∀ P : V → Prop, (∀ x, (∀ y, inset y x → P y) → P x) → ∀ x, P x := by
  intro P h x
  apply byContradiction
  intro k
  obtain ⟨y,u,v⟩ := WF_inset (fun z => ¬P z) ⟨x,k⟩
  exact u (h y fun z e => byContradiction (v z e))

end jrhSet
end
