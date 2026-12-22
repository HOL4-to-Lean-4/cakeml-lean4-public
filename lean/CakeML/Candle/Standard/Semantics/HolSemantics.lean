/-
  Translation of CakeML `candle/standard/semantics/holSemanticsScript.sml` (milestone 2).
  Everything of HOL4 theory `holSemantics` is in namespace `holSemantics`.
  Ancestors: holSyntax holSyntaxExtra setSpec.
  Notes (details in CONVENTIONS.md, milestone 2):
  * As in setSpec, every constant whose HOL4 definition has `^mem` takes the membership relation
    `mem : U → U → Prop` as its first argument; the HOL4 overloads that hide `mem` are written as
    the constant applied to `mem`: `is_type_assignment` = `is_type_assignment0 mem`,
    `is_type_valuation` = `is_type_valuation0 mem`, `is_term_assignment` = `is_term_assignment0 mem`,
    `is_term_valuation` = `is_term_valuation0 mem`, `is_valuation` = `is_valuation0 mem`,
    `termsem` = `termsem0 mem`, `satisfies` = `satisfies0 mem`, `is_interpretation` =
    `is_interpretation0 mem`, `is_std_type_assignment` = `is_std_type_assignment0 mem`,
    `interprets` = `interprets0 mem` (`γ interprets name on vs as f` = `interprets0 mem γ name vs f`),
    `is_std_interpretation` = `is_std_interpretation0 mem`, `models` = `models0 mem`,
    `|=` = `entails0 mem`, `is_structure` = `is_structure0 mem`, `inhabited` = `inhabited mem`.
  * `instance` (a `new_specification`) is fixed by its specification on instances of a constant of
    the signature; on other arguments it is the opaque `instance_unspec` (one unknown value per
    argument tuple). `termsem0` on `Abs t b` where `t` is not a variable has no HOL4 clause: it is
    the opaque `termsem_unspec` (ALLOW_OPAQUE.txt).
-/
import CakeML.Candle.Standard.Syntax.HolSyntaxExtra
import CakeML.Candle.SetTheory.SetSpec
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace holSemantics
open HOL mlstring holSyntaxLib holSyntax setSpec

/- HOL4: Overload inhabited = ``λs. ∃x. x <: s`` -/
abbrev inhabited {U : Type} (mem : U → U → Prop) (s : U) : Prop := ∃ x, mem x s

/- HOL4: Type tyass = ``:mlstring -> 'U list -> 'U`` -/
abbrev tyass (U : Type) : Type := mlstring → List U → U

/- HOL4: Definition is_type_assignment_def:
  is_type_assignment0 ^mem tysig (δ:'U tyass) ⇔
    FEVERY
      (λ(name,arity).
        ∀ls. LENGTH ls = arity ∧ EVERY inhabited ls ⇒
             inhabited ((δ name) ls))
      tysig -/
def is_type_assignment0 {U : Type} (mem : U → U → Prop) (tys : tysig) (δ : tyass U) : Prop :=
  FEVERY (fun p => ∀ ls, LENGTH ls = p.2 ∧ EVERY (inhabited mem) ls → inhabited mem (δ p.1 ls)) tys

/- HOL4: Overload is_type_assignment = ``is_type_assignment0 ^mem`` -/

/- HOL4: Type tyval = ``:mlstring -> 'U`` -/
abbrev tyval (U : Type) : Type := mlstring → U

/- HOL4: Definition is_type_valuation_def:
  is_type_valuation0 ^mem (τ:'U tyval) ⇔ ∀x. inhabited (τ x) -/
def is_type_valuation0 {U : Type} (mem : U → U → Prop) (τ : tyval U) : Prop :=
  ∀ x, inhabited mem (τ x)

/- HOL4: Overload is_type_valuation = ``is_type_valuation0 ^mem`` -/

/- HOL4: Definition typesem_def:
  (typesem δ (τ:'U tyval) (Tyvar s) = τ s) ∧
  (typesem δ τ (Tyapp name args) =
    (δ name) (MAP (typesem δ τ) args)) -/
def typesem {U : Type} (δ : tyass U) (τ : tyval U) : type → U
  | Tyvar s => τ s
  | Tyapp name args => δ name (MAP (typesem δ τ) args)
decreasing_by hol_decr

/- HOL4: Type tmass = ``:mlstring -> 'U list -> 'U`` -/
abbrev tmass (U : Type) : Type := mlstring → List U → U

/- HOL4: Definition is_term_assignment_def:
  is_term_assignment0 ^mem tmsig δ (γ:'U tmass) ⇔
    FEVERY
      (λ(name,ty).
        ∀τ. is_type_valuation τ ⇒
              γ name (MAP τ (MAP implode (STRING_SORT (MAP explode (tyvars ty))))) <: typesem δ τ ty)
      tmsig -/
def is_term_assignment0 {U : Type} (mem : U → U → Prop) (tms : tmsig) (δ : tyass U) (γ : tmass U) :
    Prop :=
  FEVERY (fun p => ∀ τ, is_type_valuation0 mem τ →
      mem (γ p.1 (MAP τ (MAP implode (STRING_SORT (MAP explode (tyvars p.2)))))) (typesem δ τ p.2))
    tms

/- HOL4: Overload is_term_assignment = ``is_term_assignment0 ^mem`` -/

/- HOL4: Type tmval = ``:mlstring # type -> 'U`` -/
abbrev tmval (U : Type) : Type := mlstring × type → U

/- HOL4: Definition is_term_valuation_def:
  is_term_valuation0 ^mem tysig δ τ (σ:'U tmval) ⇔
    ∀v ty. type_ok tysig ty ⇒ σ (v,ty) <: typesem δ τ ty -/
def is_term_valuation0 {U : Type} (mem : U → U → Prop) (tys : tysig) (δ : tyass U) (τ : tyval U)
    (σ : tmval U) : Prop :=
  ∀ v ty, type_ok tys ty → mem (σ (v, ty)) (typesem δ τ ty)

/- HOL4: Overload is_term_valuation = ``is_term_valuation0 ^mem`` -/

/- HOL4: Type interpretation = ``:'U tyass # 'U tmass`` -/
abbrev interpretation (U : Type) : Type := tyass U × tmass U
/- HOL4: Overload tyaof = ``FST:'U interpretation->'U tyass`` -/
abbrev tyaof {U : Type} (i : interpretation U) : tyass U := i.1
/- HOL4: Overload tmaof = ``SND:'U interpretation->'U tmass`` -/
abbrev tmaof {U : Type} (i : interpretation U) : tmass U := i.2
/- HOL4: Type valuation = ``:'U tyval # 'U tmval`` -/
abbrev valuation (U : Type) : Type := tyval U × tmval U
/- HOL4: Overload tyvof = ``FST:'U valuation->'U tyval`` -/
abbrev tyvof {U : Type} (v : valuation U) : tyval U := v.1
/- HOL4: Overload tmvof = ``SND:'U valuation->'U tmval`` -/
abbrev tmvof {U : Type} (v : valuation U) : tmval U := v.2

/- HOL4: Definition is_valuation_def:
  is_valuation0 ^mem tysig δ v ⇔
    is_type_valuation (tyvof v) ∧
    is_term_valuation tysig δ (tyvof v) (tmvof v) -/
def is_valuation0 {U : Type} (mem : U → U → Prop) (tys : tysig) (δ : tyass U) (v : valuation U) :
    Prop :=
  is_type_valuation0 mem (tyvof v) ∧ is_term_valuation0 mem tys δ (tyvof v) (tmvof v)

/- HOL4: Overload is_valuation = ``is_valuation0 ^mem`` -/

/-- Unspecified value of `instance tmsig i name ty` when `ty` is not an instance of the type of a
    constant `name` of `tmsig` (one unknown value per argument tuple). -/
opaque instance_unspec {U : Type} [Nonempty U] :
    tmsig → interpretation U → mlstring → type → tyval U → U

/- HOL4: new_specification instance_def ["instance"]:
  ⊢ ∀tmsig i name ty ty0 tyin.
      FLOOKUP tmsig name = SOME ty0 ∧ ty = TYPE_SUBST tyin ty0 ⇒
      instance tmsig i name ty =
      (λτ.
         tmaof i name
           (MAP (typesem (tyaof i) τ ∘ TYPE_SUBST tyin ∘ Tyvar)
              (MAP implode (STRING_SORT (MAP explode (tyvars ty0))))))
   (`instance : tmsig -> 'U interpretation -> mlstring -> type -> 'U tyval -> 'U`.) When some
   `ty0`, `tyin` satisfy the hypothesis the value is the right-hand side for chosen `ty0`, `tyin`
   (`ty0` is fixed by `FLOOKUP`; the right-hand side does not depend on which `tyin` is chosen);
   otherwise the specification says nothing and the value is `instance_unspec`. -/
def «instance» {U : Type} [Nonempty U] (tms : tmsig) (i : interpretation U) (name : mlstring)
    (ty : type) : tyval U → U :=
  if h : ∃ ty0 tyin, FLOOKUP tms name = some ty0 ∧ ty = TYPE_SUBST tyin ty0 then
    let ty0 := Classical.choose h
    let tyin := Classical.choose (Classical.choose_spec h)
    fun τ => tmaof i name
      (MAP (typesem (tyaof i) τ ∘ TYPE_SUBST tyin ∘ Tyvar)
        (MAP implode (STRING_SORT (MAP explode (tyvars ty0)))))
  else instance_unspec tms i name ty

/-- Unspecified value of `termsem0 mem tmsig i v (Abs t b)` when `t` is not a variable (HOL4 has
    no clause for it; one unknown value per argument tuple). -/
opaque termsem_unspec {U : Type} [Nonempty U] :
    (U → U → Prop) → tmsig → interpretation U → valuation U → term → U

/- HOL4: Definition termsem_def:
  (termsem0 ^mem (tmsig:tmsig) (i:'U interpretation) (v:'U valuation) (Var x ty) = tmvof v (x,ty)) ∧
  (termsem0 ^mem tmsig i v (Const name ty) = instance tmsig i name ty (tyvof v)) ∧
  (termsem0 ^mem tmsig i v (Comb t1 t2) =
   termsem0 ^mem tmsig i v t1 ' (termsem0 ^mem tmsig i v t2)) ∧
  (termsem0 ^mem tmsig i v (Abs (Var x ty) b) =
   Abstract (typesem (tyaof i) (tyvof v) ty) (typesem (tyaof i) (tyvof v) (typeof b))
     (λm. termsem0 ^mem tmsig i (tyvof v, ((x,ty)=+m)(tmvof v)) b)) -/
def termsem0 {U : Type} [Nonempty U] (mem : U → U → Prop) (tms : tmsig) (i : interpretation U) :
    valuation U → term → U
  | v, Var x ty => tmvof v (x, ty)
  | v, Const name ty => «instance» tms i name ty (tyvof v)
  | v, Comb t1 t2 => apply mem (termsem0 mem tms i v t1) (termsem0 mem tms i v t2)
  | v, Abs (Var x ty) b =>
    abstract mem (typesem (tyaof i) (tyvof v) ty) (typesem (tyaof i) (tyvof v) (typeof b))
      (fun m => termsem0 mem tms i (tyvof v, UPDATE (x, ty) m (tmvof v)) b)
  | v, Abs (Const x ty) b => termsem_unspec mem tms i v (Abs (Const x ty) b)
  | v, Abs (Comb s t) b => termsem_unspec mem tms i v (Abs (Comb s t) b)
  | v, Abs (Abs s t) b => termsem_unspec mem tms i v (Abs (Abs s t) b)

/- HOL4: Overload termsem = ``termsem0 ^mem`` -/

/- HOL4: Definition satisfies_def:   (infix satisfies; `i satisfies (sig,h,c)`)
  satisfies0 ^mem i (sig:sig,h,c) ⇔
    ∀v. is_valuation (tysof sig) (tyaof i) v ∧
      EVERY (λt. termsem (tmsof sig) i v t = True) h
      ⇒ termsem (tmsof sig) i v c = True
   The argument is the triple `(sig, h, c)`. -/
def satisfies0 {U : Type} [Nonempty U] (mem : U → U → Prop) (i : interpretation U)
    (shc : sig × List term × term) : Prop :=
  ∀ v, is_valuation0 mem (tysof shc.1) (tyaof i) v ∧
      EVERY (fun t => termsem0 mem (tmsof shc.1) i v t = setSpec.true mem) shc.2.1 →
    termsem0 mem (tmsof shc.1) i v shc.2.2 = setSpec.true mem

/- HOL4: Overload satisfies = ``satisfies0 ^mem`` -/

/- HOL4: Definition is_interpretation_def:
  is_interpretation0 ^mem (sig:sig) int ⇔
    is_type_assignment (tysof sig) (tyaof int) ∧
    is_term_assignment (tmsof sig) (tyaof int) (tmaof int) -/
def is_interpretation0 {U : Type} (mem : U → U → Prop) (sg : sig) (int : interpretation U) : Prop :=
  is_type_assignment0 mem (tysof sg) (tyaof int) ∧
  is_term_assignment0 mem (tmsof sg) (tyaof int) (tmaof int)

/- HOL4: Overload is_interpretation = ``is_interpretation0 ^mem`` -/

/- HOL4: Definition is_std_type_assignment_def:
  is_std_type_assignment0 ^mem (δ:'U tyass) ⇔
    (∀dom rng. δ «fun» [dom;rng] = Funspace dom rng) ∧
    (δ «bool» [] = boolset) -/
def is_std_type_assignment0 {U : Type} [Nonempty U] (mem : U → U → Prop) (δ : tyass U) : Prop :=
  (∀ dom rng, δ (mlit "fun") [dom, rng] = funspace mem dom rng) ∧
  δ (mlit "bool") [] = two mem

/- HOL4: Overload is_std_type_assignment = ``is_std_type_assignment0 ^mem`` -/

/- HOL4: Definition interprets_def:   (`γ interprets name on vs as f`)
  interprets0 ^mem γ name vs f ⇔ ∀τ. is_type_valuation τ ⇒ γ name (MAP τ vs) = f (MAP τ vs)
   (type variables 'U 'a 'b: `γ : 'a -> 'U list -> 'b`) -/
def interprets0 {U α β : Type} (mem : U → U → Prop) (γ : α → List U → β) (name : α)
    (vs : List mlstring) (f : List U → β) : Prop :=
  ∀ τ, is_type_valuation0 mem τ → γ name (MAP τ vs) = f (MAP τ vs)

/- HOL4: Overload interprets = ``interprets0 ^mem`` -/

/- HOL4: Definition is_std_interpretation_def:
  is_std_interpretation0 ^mem (i:'U interpretation) ⇔
    is_std_type_assignment (tyaof i) ∧
    tmaof i interprets «=» on [«A»] as
    λl. (Abstract (HD l) (Funspace (HD l) boolset)
          (λx. Abstract (HD l) boolset (λy. Boolean (x = y)))) -/
def is_std_interpretation0 {U : Type} [Nonempty U] (mem : U → U → Prop) (i : interpretation U) :
    Prop :=
  is_std_type_assignment0 mem (tyaof i) ∧
  interprets0 mem (tmaof i) (mlit "=") [mlit "A"]
    (fun l => abstract mem (HD l) (funspace mem (HD l) (two mem))
      (fun x => abstract mem (HD l) (two mem) (fun y => boolean mem (x = y))))

/- HOL4: Overload is_std_interpretation = ``is_std_interpretation0 ^mem`` -/

/- HOL4: Definition models_def:   (infix models)
  models0 ^mem i (thy:thy) ⇔
    is_interpretation (sigof thy) i ∧
    is_std_interpretation i ∧
    ∀p. p ∈ (axsof thy) ⇒ i satisfies (sigof thy,[],p) -/
def models0 {U : Type} [Nonempty U] (mem : U → U → Prop) (i : interpretation U) (th : thy) : Prop :=
  is_interpretation0 mem (sigof th) i ∧
  is_std_interpretation0 mem i ∧
  ∀ p, p ∈ axsof th → satisfies0 mem i (sigof th, [], p)

/- HOL4: Overload models = ``models0 ^mem`` -/

/- HOL4: Definition entails_def:   (infix |=; `(thy,h) |= c`)
  entails0 ^mem (thy,h) c ⇔
    theory_ok thy ∧
    EVERY (term_ok (sigof thy)) (c::h) ∧
    EVERY (λp. p has_type Bool) (c::h) ∧
    hypset_ok h ∧
    ∀i. i models thy
        ⇒ i satisfies (sigof thy,h,c)
   The first argument is the pair `(thy, h)`. -/
def entails0 {U : Type} [Nonempty U] (mem : U → U → Prop) (th_h : thy × List term) (c : term) :
    Prop :=
  theory_ok th_h.1 ∧
  EVERY (term_ok (sigof th_h.1)) (c :: th_h.2) ∧
  EVERY (fun p => has_type p holSyntax.Bool) (c :: th_h.2) ∧
  hypset_ok th_h.2 ∧
  ∀ i : interpretation U, models0 mem i th_h.1 → satisfies0 mem i (sigof th_h.1, th_h.2, c)

/- HOL4: Overload "|=" = ``entails0 ^mem`` -/

/- HOL4: Definition is_structure_def:
  is_structure0 ^mem sig int val ⇔
    is_std_sig sig ∧
    is_std_interpretation int ∧
    is_interpretation sig int ∧
    is_valuation (tysof sig) (tyaof int) val -/
def is_structure0 {U : Type} [Nonempty U] (mem : U → U → Prop) (sg : sig) (int : interpretation U)
    (val : valuation U) : Prop :=
  is_std_sig sg ∧
  is_std_interpretation0 mem int ∧
  is_interpretation0 mem sg int ∧
  is_valuation0 mem (tysof sg) (tyaof int) val

/- HOL4: Overload is_structure = ``is_structure0 ^mem`` -/

end holSemantics

end
