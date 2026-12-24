import CakeML.Candle.Overloading.Syntax.HolSyntaxExtra
import CakeML.Candle.SetTheory.SetSpec
open Classical
noncomputable section
namespace overloading_holSemantics
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec

abbrev CI := mlstring × type
abbrev Frag := set type × set CI
abbrev Delta (U : Type) := type → U
/- HOL4: Type valuation = ``:mlstring # type -> 'U`` -/
abbrev valuation (U : Type) := CI → U
abbrev SigmaTy := mlstring → type
variable {U : Type}
/- HOL4: Overload inhabited = ``λs. ∃x. x <: s`` -/
abbrev inhabited (mem : U → U → Prop) (s : U) := ∃ x, mem x s
/- HOL4: Inductive builtin_closure:
  (!T ty. T ty ==> builtin_closure T ty)
  /\ (!T. builtin_closure T Bool)
  /\ (!T ty1 ty2. builtin_closure T ty1 /\ builtin_closure T ty2
        ==> builtin_closure T (Fun ty1 ty2)) -/
inductive builtin_closure (T : set type) : type → Prop
  | inj : T t → builtin_closure T t
  | bool : builtin_closure T overloading_holSyntax.Bool
  | fn : builtin_closure T a → builtin_closure T b → builtin_closure T (Fun a b)
/- HOL4: Definition ground_types_def:
  ground_types (sig:sig) =
  {ty | tyvars ty = [] /\ type_ok (tysof sig) ty} -/
def ground_types (s : sig) : set type := fun t => tyvars t = [] ∧ type_ok (tysof s) t
/- HOL4: Definition ground_consts_def:
  ground_consts sig =
  {(n,ty) | ty ∈ ground_types sig /\ term_ok sig (Const n ty)} -/
def ground_consts (s : sig) : set CI := fun (n,t) => t ∈ ground_types s ∧ term_ok s (Const n t)
/- HOL4: Definition nonbuiltin_types_def:
  nonbuiltin_types = {ty | ¬is_builtin_type ty} -/
def nonbuiltin_types : set type := fun t => ¬ is_builtin_type t
/- HOL4: Definition builtin_consts_def:
  builtin_consts = {(s,ty) | s = «=» /\ ?ty'. ty = Fun ty' (Fun ty' Bool)} -/
def builtin_consts : set CI := fun (n,t) => n = mlit "=" ∧ ∃ u, t = Fun u (Fun u overloading_holSyntax.Bool)
/- HOL4: Definition nonbuiltin_constinsts_def:
  nonbuiltin_constinsts = {c | c ∉ builtin_consts} -/
def nonbuiltin_constinsts : set CI := fun c => c ∉ builtin_consts
/- HOL4: Definition consts_of_term_def:
  (consts_of_term(Abs x y) = consts_of_term x ∪ consts_of_term y) /\
   (consts_of_term(Comb x y) = consts_of_term x ∪ consts_of_term y) /\
   (consts_of_term(Const n ty) = {(n,ty)}) /\
   (consts_of_term _ = {}) -/
def consts_of_term : term → set CI
  | Abs x y | Comb x y => UNION (consts_of_term x) (consts_of_term y)
  | Const n t => fun c => c = (n,t)
  | _ => EMPTY
/- HOL4: Definition is_sig_fragment_def:
  is_sig_fragment sig (tys,consts) =
   (tys ⊆ ground_types sig ∧ tys ⊆ nonbuiltin_types
    ∧ consts ⊆ ground_consts sig ∧ consts ⊆ nonbuiltin_constinsts
    ∧ (!s c. (s,c) ∈ consts ==> c ∈ builtin_closure tys)
   ) -/
def is_sig_fragment (s : sig) (f : Frag) :=
  SUBSET f.1 (ground_types s) ∧ SUBSET f.1 nonbuiltin_types ∧ SUBSET f.2 (ground_consts s) ∧
  SUBSET f.2 nonbuiltin_constinsts ∧ ∀ n t, (n,t) ∈ f.2 → builtin_closure f.1 t
/- HOL4: Definition terms_of_frag_def:
  terms_of_frag (tys,consts) =
   {t | consts_of_term t ∩ nonbuiltin_constinsts ⊆ consts
        /\ set(allTypes t) ⊆ tys /\ welltyped t} -/
def terms_of_frag (f : Frag) : set term := fun t =>
  SUBSET (INTER (consts_of_term t) nonbuiltin_constinsts) f.2 ∧
  SUBSET (LIST_TO_SET (allTypes t)) f.1 ∧ welltyped t
/- HOL4: Definition TYPE_SUBSTf_def[simp]:
  (TYPE_SUBSTf i (Tyvar v) = i v) ∧
  (TYPE_SUBSTf i (Tyapp v tys) =
    Tyapp v (MAP (λa. TYPE_SUBSTf i a) tys)) -/
def TYPE_SUBSTf (i : SigmaTy) : type → type
  | Tyvar v => i v
  | Tyapp v ts => Tyapp v (ts.map (TYPE_SUBSTf i))
/- HOL4: Definition terms_of_frag_uninst_def:
  terms_of_frag_uninst (tys,consts) sigma =
   {t | (IMAGE (I ## TYPE_SUBSTf sigma) (consts_of_term t) ∩ nonbuiltin_constinsts) ⊆ consts
        /\ set(FLAT (MAP allTypes'(MAP (TYPE_SUBSTf sigma) (allTypes t)))) ⊆ tys /\ welltyped t} -/
def terms_of_frag_uninst (f : Frag) (s : SigmaTy) : set term := fun t =>
  SUBSET (INTER (IMAGE (Prod.map id (TYPE_SUBSTf s)) (consts_of_term t)) nonbuiltin_constinsts) f.2 ∧
  SUBSET (LIST_TO_SET (((allTypes t).map (TYPE_SUBSTf s)).flatMap allTypes')) f.1 ∧ welltyped t
/- HOL4: Definition ground_terms_def:
  ground_terms sig = {t | ?ty. t has_type ty /\ ty ∈ ground_types sig} -/
def ground_terms (s : sig) : set term := fun t => ∃ u, has_type t u ∧ u ∈ ground_types s
/- HOL4: Definition ground_terms_uninst_def:
  ground_terms_uninst sig sigma = {t | ?ty. t has_type ty /\ TYPE_SUBSTf sigma ty ∈ ground_types sig} -/
def ground_terms_uninst (s : sig) (i : SigmaTy) : set term :=
  fun t => ∃ u, has_type t u ∧ TYPE_SUBSTf i u ∈ ground_types s
/- HOL4: Definition types_of_frag_def:
  types_of_frag (tys,consts) = builtin_closure tys -/
def types_of_frag {α : Type} (f : set type × α) : set type := builtin_closure f.1

variable [Nonempty U] (mem : U → U → Prop)
/- HOL4: Definition is_type_frag_interpretation_def:
  is_type_frag_interpretation0 ^mem (tyfrag: type -> bool) (δ: type -> 'U) ⇔
    (∀ty. ty ∈ tyfrag ⇒ inhabited(δ ty)) -/
def is_type_frag_interpretation0 (T : set type) (δ : Delta U) :=
  ∀ t, t ∈ T → inhabited mem (δ t)
/- HOL4: Definition ext_type_frag_builtins_def:
  ext_type_frag_builtins0 ^mem (δ: type -> 'U) ty ⇔
  case ty of Bool => boolset
    |  Fun dom rng => Funspace (ext_type_frag_builtins0 ^mem δ dom)
                               (ext_type_frag_builtins0 ^mem δ rng)
    | _ => δ ty -/
def ext_type_frag_builtins0 (δ : Delta U) : type → U
  | Tyapp n [] => if n = mlit "bool" then two mem else δ (Tyapp n [])
  | Tyapp n [a,b] => if n = mlit "fun" then
      funspace mem (ext_type_frag_builtins0 δ a) (ext_type_frag_builtins0 δ b)
    else δ (Tyapp n [a,b])
  | t => δ t
/- HOL4: Definition is_frag_interpretation_def:
  is_frag_interpretation0 ^mem (tyfrag,tmfrag)
                               (δ: type -> 'U) (γ: mlstring # type -> 'U) ⇔
  (is_type_frag_interpretation tyfrag δ /\
   ∀(c,ty). (c,ty) ∈ tmfrag ⇒ γ(c,ty) ⋲ ext_type_frag_builtins δ ty) -/
def is_frag_interpretation0 (f : Frag) (δ : Delta U) (γ : valuation U) :=
  is_type_frag_interpretation0 mem f.1 δ ∧
  ∀ n t, (n,t) ∈ f.2 → mem (γ (n,t)) (ext_type_frag_builtins0 mem δ t)
/- HOL4: Definition ext_term_frag_builtins_def:
  ext_term_frag_builtins0 ^mem (δ: type -> 'U) (γ: mlstring # type -> 'U) tm =
  if ?ty. tm = («=»,Fun ty (Fun ty Bool)) then
    case tm of (_, Fun ty _) =>
      Abstract (δ ty) (Funspace (δ ty) boolset)
        (λx. Abstract (δ ty) boolset (λy. Boolean (x = y)))
    | _ => γ tm
  else γ tm -/
def ext_term_frag_builtins0 (δ : Delta U) (γ : valuation U) (c : CI) :=
  if c ∈ builtin_consts then
    let t := domain c.2
    abstract mem (δ t) (funspace mem (δ t) (two mem))
      (fun x => abstract mem (δ t) (two mem) (fun y => boolean mem (x = y)))
  else γ c
/- HOL4: Definition builtin_terms_def:
  builtin_terms tyfrag = builtin_consts ∩ {const | SND const ∈ tyfrag} -/
def builtin_terms (T : set type) := INTER builtin_consts (fun c => c.2 ∈ T)

/- HOL4: termsem0 has no clause for Abs with a non-variable binder. -/
opaque termsem_unspec {V : Type} [Nonempty V] :
  (V → V → Prop) → Delta V → valuation V → valuation V → SigmaTy → term → V
/- HOL4: Definition termsem_def:
  (termsem0 ^mem (δ: type -> 'U) (γ: mlstring # type -> 'U) (v:'U valuation) sigma (Var x ty)
   = v (x,ty)) ∧
  (termsem0 ^mem δ γ v sigma (Const name ty) = γ(name,TYPE_SUBSTf sigma ty)) ∧
  (termsem0 ^mem δ γ v sigma (Comb t1 t2) =
   termsem0 ^mem δ γ v sigma t1 ' (termsem0 ^mem δ γ v sigma t2)) ∧
  (termsem0 ^mem δ γ v sigma (Abs (Var x ty) b) =
   Abstract (δ (TYPE_SUBSTf sigma ty)) (δ (TYPE_SUBSTf sigma (typeof b)))
     (λm. termsem0 ^mem δ γ (((x,ty)=+m)v) sigma b)) -/
def termsem0 (δ : Delta U) (γ : valuation U) : valuation U → SigmaTy → term → U
  | v, _, Var x t => v (x,t)
  | _, s, Const n t => γ (n,TYPE_SUBSTf s t)
  | v, s, Comb a b => apply mem (termsem0 δ γ v s a) (termsem0 δ γ v s b)
  | v, s, Abs (Var x t) b =>
    abstract mem (δ (TYPE_SUBSTf s t)) (δ (TYPE_SUBSTf s (typeof b)))
      (fun m => termsem0 δ γ (UPDATE (x,t) m v) s b)
  | v, s, t => termsem_unspec mem δ γ v s t
/- HOL4: Definition is_std_type_assignment_def:
  is_std_type_assignment0 ^mem (δ: type -> 'U) ⇔
    (∀dom rng. δ(Fun dom rng) = Funspace (δ dom) (δ rng)) ∧
    (δ(Bool) = boolset) -/
def is_std_type_assignment0 (δ : Delta U) :=
  (∀ a b, δ (Fun a b) = funspace mem (δ a) (δ b)) ∧ δ overloading_holSyntax.Bool = two mem
/- HOL4: Definition is_std_interpretation_def:
  is_std_interpretation0 ^mem tyfrag δ γ ⇔
    is_std_type_assignment δ ∧
    builtin_closure tyfrag = tyfrag ∧
    (!ty1 ty2. Fun ty1 ty2 ∈ tyfrag ==> ty1 ∈ tyfrag /\ ty2 ∈ tyfrag) ∧
    !ty. ty ∈ tyfrag ==> γ(«=», Fun ty (Fun ty Bool)) = Abstract (δ ty) (Funspace (δ ty) boolset)
          (λx. Abstract (δ ty) boolset (λy. Boolean (x = y))) -/
def is_std_interpretation0 (T : set type) (δ : Delta U) (γ : valuation U) :=
  is_std_type_assignment0 mem δ ∧ builtin_closure T = T ∧
  (∀ a b, Fun a b ∈ T → a ∈ T ∧ b ∈ T) ∧
  ∀ t, t ∈ T → γ (mlit "=",Fun t (Fun t overloading_holSyntax.Bool)) =
    abstract mem (δ t) (funspace mem (δ t) (two mem))
      (fun x => abstract mem (δ t) (two mem) (fun y => boolean mem (x = y)))
/- HOL4: Definition empty_valuation_def:
  empty_valuation0 ^mem = (K One):(mlstring # type -> 'U) -/
def empty_valuation0 : valuation U := fun _ => one mem
/- HOL4: Definition fleq_def:
  fleq ((tyfrag1,tmfrag1),(δ1: type -> 'U,γ1: mlstring # type -> 'U)) ((tyfrag2,tmfrag2),(δ2,γ2)) =
   (tmfrag1 ⊆ tmfrag2 /\ tyfrag1 ⊆ tyfrag2
    /\ (!c ty. (c,ty) ∈ tmfrag1 ==> γ1(c,ty) = γ2(c,ty))
    /\ (!ty. ty ∈ tyfrag1 ==> δ1 ty = δ2 ty)) -/
def fleq (a b : Frag × Delta U × valuation U) :=
  SUBSET a.1.2 b.1.2 ∧ SUBSET a.1.1 b.1.1 ∧
  (∀ n t, (n,t) ∈ a.1.2 → a.2.2 (n,t) = b.2.2 (n,t)) ∧
  ∀ t, t ∈ a.1.1 → a.2.1 t = b.2.1 t
/- HOL4: Definition valuates_frag_def:
  valuates_frag0 ^mem frag δ v sigma = (!x ty. TYPE_SUBSTf sigma ty ∈ types_of_frag frag ==> v(x,ty) ⋲ (ext_type_frag_builtins δ (TYPE_SUBSTf sigma ty))) -/
def valuates_frag0 {α β : Type} (f : set type × α) (δ : Delta U) (v : β × type → U) (s : SigmaTy) :=
  ∀ x t, TYPE_SUBSTf s t ∈ types_of_frag f →
    mem (v (x,t)) (ext_type_frag_builtins0 mem δ (TYPE_SUBSTf s t))
/- HOL4: Definition satisfies_def:
  satisfies0 ^mem frag δ γ sigma (h,c) ⇔
    ∀v. valuates_frag frag δ v sigma ∧ c ∈ terms_of_frag_uninst frag sigma ∧ EVERY (λt. t ∈ terms_of_frag_uninst frag sigma) h ∧
      EVERY (λt. termsem δ γ v sigma t = True) h
      ⇒ termsem δ γ v sigma c = True -/
def satisfies0 (f : Frag) (δ : Delta U) (γ : valuation U) (s : SigmaTy) (z : List term × term) :=
  ∀ v, valuates_frag0 mem f δ v s → z.2 ∈ terms_of_frag_uninst f s →
    EVERY (terms_of_frag_uninst f s) z.1 →
    EVERY (fun t => termsem0 mem δ γ v s t = setSpec.true mem) z.1 →
    termsem0 mem δ γ v s z.2 = setSpec.true mem
/- HOL4: Definition total_fragment_def:
  total_fragment sig = (ground_types sig ∩ nonbuiltin_types, ground_consts sig ∩ nonbuiltin_constinsts) -/
def total_fragment (s : sig) : Frag :=
  (INTER (ground_types s) nonbuiltin_types, INTER (ground_consts s) nonbuiltin_constinsts)
/- HOL4: Definition satisfies_t_def:
  satisfies_t0 ^mem sig δ γ (h,c) ⇔
  !sigma.
    (!ty. tyvars(sigma ty) = []) /\
    (!ty. type_ok (tysof sig) (sigma ty)) /\
    EVERY (λtm. tm ∈ ground_terms_uninst sig sigma) h /\ c ∈ ground_terms_uninst sig sigma
    ==> satisfies (total_fragment sig) δ γ sigma (h,c) -/
def satisfies_t0 (g : sig) (δ : Delta U) (γ : valuation U) (z : List term × term) :=
  ∀ s : SigmaTy, (∀ t, tyvars (s t) = []) → (∀ t, type_ok (tysof g) (s t)) →
    EVERY (ground_terms_uninst g s) z.1 → z.2 ∈ ground_terms_uninst g s →
    satisfies0 mem (total_fragment g) δ γ s z
/- HOL4: Definition models_def:
  models0 ^mem δ γ (thy:thy) ⇔
    is_frag_interpretation (total_fragment (sigof thy)) δ γ ∧
    ∀p. p ∈ (axsof thy) ⇒
    satisfies_t (sigof thy)
                (ext_type_frag_builtins δ)
                (ext_term_frag_builtins (ext_type_frag_builtins δ) γ)
                ([],p) -/
def models0 (δ : Delta U) (γ : valuation U) (th : thy) :=
  is_frag_interpretation0 mem (total_fragment th.1) δ γ ∧
  ∀ p, p ∈ th.2 → satisfies_t0 mem th.1 (ext_type_frag_builtins0 mem δ)
    (ext_term_frag_builtins0 mem (ext_type_frag_builtins0 mem δ) γ) ([],p)
/- HOL4: Definition entails_def:
  entails0 ^mem (thy,h) c ⇔
    theory_ok thy ∧
    EVERY (term_ok (sigof thy)) (c::h) ∧
    EVERY (λp. p has_type Bool) (c::h) ∧
    hypset_ok h ∧
    ∀δ γ. models δ γ thy
      ⇒ satisfies_t (sigof thy)
                    (ext_type_frag_builtins δ)
                    (ext_term_frag_builtins (ext_type_frag_builtins δ) γ)
                    (h,c) -/
def entails0 (z : thy × List term) (c : term) :=
  theory_ok z.1 ∧ EVERY (term_ok z.1.1) (c::z.2) ∧ EVERY (fun p => has_type p overloading_holSyntax.Bool) (c::z.2) ∧
  hypset_ok z.2 ∧ ∀ δ γ, models0 mem δ γ z.1 →
    satisfies_t0 mem z.1.1 (ext_type_frag_builtins0 mem δ)
      (ext_term_frag_builtins0 mem (ext_type_frag_builtins0 mem δ) γ) (z.2,c)
/- HOL4: Definition termsem_ext_def:
  termsem_ext0 ^mem δ γ v t = termsem (ext_type_frag_builtins δ)
                                      (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) v t -/
def termsem_ext0 (δ : Delta U) (γ v : valuation U) (s : SigmaTy) :=
  termsem0 mem (ext_type_frag_builtins0 mem δ)
    (ext_term_frag_builtins0 mem (ext_type_frag_builtins0 mem δ) γ) v s
/- HOL4: Definition is_structure_def:
  is_structure0 ^mem sig δ γ v ⇔
    is_frag_interpretation (total_fragment sig) δ γ -/
def is_structure0 {α : Type} (g : sig) (δ : Delta U) (γ : valuation U) (_v : α) :=
  is_frag_interpretation0 mem (total_fragment g) δ γ

/- HOL4: Overload is_type_frag_interpretation = ``is_type_frag_interpretation0 ^mem`` -/
abbrev is_type_frag_interpretation {M : Type} (m : M → M → Prop) := is_type_frag_interpretation0 m
/- HOL4: Overload "ext_type_frag_builtins" = ``ext_type_frag_builtins0 ^mem`` -/
abbrev ext_type_frag_builtins {M : Type} [Nonempty M] (m : M → M → Prop) := ext_type_frag_builtins0 m
/- HOL4: Overload is_frag_interpretation = ``is_frag_interpretation0 ^mem`` -/
abbrev is_frag_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_frag_interpretation0 m
/- HOL4: Overload ext_term_frag_builtins = ``ext_term_frag_builtins0 ^mem`` -/
abbrev ext_term_frag_builtins {M : Type} [Nonempty M] (m : M → M → Prop) := ext_term_frag_builtins0 m
/- HOL4: Overload termsem = ``termsem0 ^mem`` -/
abbrev termsem {M : Type} [Nonempty M] (m : M → M → Prop) := termsem0 m
/- HOL4: Overload is_std_type_assignment = ``is_std_type_assignment0 ^mem`` -/
abbrev is_std_type_assignment {M : Type} [Nonempty M] (m : M → M → Prop) := is_std_type_assignment0 m
/- HOL4: Overload is_std_interpretation = ``is_std_interpretation0 ^mem`` -/
abbrev is_std_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_std_interpretation0 m
/- HOL4: Overload empty_valuation = ``empty_valuation0 ^mem`` -/
abbrev empty_valuation {M : Type} [Nonempty M] (m : M → M → Prop) := empty_valuation0 m
/- HOL4: Overload valuates_frag = ``valuates_frag0 ^mem`` -/
abbrev valuates_frag {M α β : Type} [Nonempty M] (m : M → M → Prop) :=
  valuates_frag0 (α := α) (β := β) m
/- HOL4: Overload satisfies = ``satisfies0 ^mem`` -/
abbrev satisfies {M : Type} [Nonempty M] (m : M → M → Prop) := satisfies0 m
/- HOL4: Overload satisfies_t = ``satisfies_t0 ^mem`` -/
abbrev satisfies_t {M : Type} [Nonempty M] (m : M → M → Prop) := satisfies_t0 m
/- HOL4: Overload models = ``models0 ^mem`` -/
abbrev models {M : Type} [Nonempty M] (m : M → M → Prop) := models0 m
/- HOL4: Overload "|=" = ``entails0 ^mem`` -/
abbrev entails {M : Type} [Nonempty M] (m : M → M → Prop) := entails0 m
/- HOL4: Overload termsem_ext = ``termsem_ext0 ^mem`` -/
abbrev termsem_ext {M : Type} [Nonempty M] (m : M → M → Prop) := termsem_ext0 m
/- HOL4: Overload is_structure = ``is_structure0 ^mem`` -/
abbrev is_structure {M α : Type} [Nonempty M] (m : M → M → Prop) := is_structure0 (α := α) m

/- HOL4: !tyfrag. builtin_closure (builtin_closure tyfrag) = builtin_closure tyfrag -/
end overloading_holSemantics

namespace Aux.M14PartD
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics

theorem partsFun (a b : type) : allTypes' (Fun a b) = allTypes' a ++ allTypes' b := by
  simp [Fun, allTypes']

theorem partsOther {a : type} (h : ¬is_builtin_type a) : allTypes' a = [a] := by
  cases a with
  | Tyvar => rw [allTypes']
  | Tyapp n ts =>
    simp only [is_builtin_type, List.length_eq_zero_iff] at h
    rw [allTypes', if_neg (mt Or.inl h), if_neg (mt Or.inr h)]

theorem byType (P : type → Prop) (other : ∀ a, ¬is_builtin_type a → P a)
    (bo : P overloading_holSyntax.Bool) (fn : ∀ a b, P a → P b → P (Fun a b)) :
    ∀ a, P a := by
  intro a
  by_cases h : is_builtin_type a
  · cases a with
    | Tyvar => contradiction
    | Tyapp n ts =>
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · match ts with
        | [a,b] => exact fn a b (byType P other bo fn a) (byType P other bo fn b)
        | [] | [_] | _::_::_::_ => simp at h
      · rw [List.length_eq_zero_iff.mp h]
        exact bo
  · exact other a h
termination_by a => sizeOf a

theorem closureParts (q : set type) (ty : type)
    (h : ∀ x, MEM x (allTypes' ty) → builtin_closure q x) : builtin_closure q ty := by
  induction ty using byType with
  | other a ha => exact h a (by simp [partsOther ha, MEM])
  | bo => exact .bool
  | fn a b ia ib =>
    rw [partsFun] at h
    exact .fn (ia fun x hx => h x (List.mem_append_left _ hx))
      (ib fun x hx => h x (List.mem_append_right _ hx))

theorem groundParts {q : set type} {sg : sig} {ty : type}
    (h : builtin_closure q ty) (g : ∀ x, q x → ground_types sg x) (s : is_std_sig sg) :
    ground_types sg ty := by
  induction h with
  | inj h => exact g _ h
  | bool => exact ⟨by rw [overloading_holSyntax.Bool, tyvars]; rfl,
      by rw [overloading_holSyntax.Bool, type_ok]; exact ⟨s.2.1,trivial⟩⟩
  | fn _ _ i j =>
    obtain ⟨ia,ib⟩ := i
    obtain ⟨ja,jb⟩ := j
    constructor
    · rw [Fun, tyvars]
      simp [FOLDR, ia, ja, LIST_UNION]
    · rw [Fun, type_ok]
      exact ⟨s.1,ib,jb,trivial⟩

theorem substFun (s : SigmaTy) (a b : type) :
    TYPE_SUBSTf s (Fun a b) = Fun (TYPE_SUBSTf s a) (TYPE_SUBSTf s b) := by
  rw [Fun, TYPE_SUBSTf]
  rfl

theorem typedEq {t : term} {a : type} (h : has_type t a) : typeof t = a := by
  induction h with
  | var | const => rfl
  | comb _ _ ih _ => rw [typeof, ih]; rfl
  | abs _ ih => rw [typeof, ih]; rfl

theorem typedSelf {t : term} (h : welltyped t) : has_type t (typeof t) := by
  obtain ⟨_,ha⟩ := h
  rw [typedEq ha]
  exact ha

end Aux.M14PartD

namespace overloading_holSemantics
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open Aux.M14PartD
variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem builtin_closure_idem :
  ∀ tyfrag, builtin_closure (builtin_closure tyfrag) = builtin_closure tyfrag := by
  intro q
  funext t
  apply propext
  constructor
  · intro h
    induction h with
    | inj h => exact h
    | bool => exact .bool
    | fn _ _ i j => exact .fn i j
  · exact builtin_closure.inj

/- HOL4: !ty. (∀x. x ∈ q ⇒ tyvars x = [] /\ type_ok (tysof sig) x)
        /\ (∀x. MEM x (allTypes' ty) ⇒ x ∈ q)
        /\ is_std_sig sig
        ==> tyvars ty = [] /\ type_ok (tysof sig) ty -/
theorem allTypes_no_tyvars_and_ok :
  ∀ (q : set type) (sg : sig) (ty : type),
    (∀ x, x ∈ q → tyvars x = [] ∧ type_ok (tysof sg) x) ∧
    (∀ x, MEM x (allTypes' ty) → x ∈ q) ∧ is_std_sig sg →
    tyvars ty = [] ∧ type_ok (tysof sg) ty := by
  rintro q sg ty ⟨g,h,s⟩
  exact groundParts (closureParts q ty fun x hx => .inj (h x hx)) g s

/- HOL4: !tm ty1 ty2. tm has_type ty1 /\
           MEM ty2 (allTypes' ty1)
           ==> MEM ty2 (allTypes tm) -/
theorem allTypes_no_tyvars2 :
  ∀ tm ty1 ty2, has_type tm ty1 ∧ MEM ty2 (allTypes' ty1) → MEM ty2 (allTypes tm) := by
  rintro t a x ⟨h,hx⟩
  induction h with
  | var | const => exact hx
  | comb _ _ i _ =>
    rw [allTypes]
    exact List.mem_append_left _ (i (by rw [partsFun]; exact List.mem_append_right _ hx))
  | abs _ i =>
    rw [partsFun] at hx
    rw [allTypes, allTypes]
    exact List.mem_append.mpr (List.mem_append.mp hx |>.imp_right i)

/- HOL4: ∀q x. x ∈ builtin_closure q /\ (∀x. x ∈ q ⇒ tyvars x = []) ==> tyvars x = [] -/
theorem builtin_closure_tyvars :
  ∀ q x, builtin_closure q x ∧ (∀ x, x ∈ q → tyvars x = []) → tyvars x = [] := by
  rintro q x ⟨h,g⟩
  induction h with
  | inj h => exact g _ h
  | bool => rw [overloading_holSyntax.Bool, tyvars]; rfl
  | fn _ _ i j => rw [Fun, tyvars]; simp [FOLDR, i, j, LIST_UNION]

/- HOL4: ∀q x. x ∈ builtin_closure q /\ (∀x. x ∈ q ⇒ type_ok (tysof sig) x)
   /\ is_std_sig sig
   ==> type_ok (tysof sig) x -/
theorem builtin_closure_type_ok :
  ∀ sg q x, builtin_closure q x ∧ (∀ x, x ∈ q → type_ok (tysof sg) x) ∧
    is_std_sig sg → type_ok (tysof sg) x := by
  rintro sg q x ⟨h,g,s⟩
  induction h with
  | inj h => exact g _ h
  | bool => rw [overloading_holSyntax.Bool, type_ok]; exact ⟨s.2.1,trivial⟩
  | fn _ _ i j => rw [Fun, type_ok]; exact ⟨s.1,i,j,trivial⟩

/- HOL4: !ty q. (∀x. MEM x (allTypes' ty) ⇒ x ∈ q) ==> ty ∈ builtin_closure q -/
theorem builtin_closure_allTypes :
  ∀ ty (q : set type), (∀ x, MEM x (allTypes' ty) → x ∈ q) → builtin_closure q ty := by
  exact fun t q h => closureParts q t fun x hx => .inj (h x hx)

/- HOL4: !ty sigma q. (∀x. MEM x (allTypes' ty) ⇒ TYPE_SUBSTf sigma x ∈ q) ==> TYPE_SUBSTf sigma  ty ∈ builtin_closure q -/
theorem builtin_closure_allTypes'' :
  ∀ ty sigma (q : set type), (∀ x, MEM x (allTypes' ty) → TYPE_SUBSTf sigma x ∈ q) →
    builtin_closure q (TYPE_SUBSTf sigma ty) := by
  intro ty s q h
  induction ty using byType with
  | other a ha => exact .inj (h a (by simp [partsOther ha, MEM]))
  | bo => rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; exact .bool
  | fn a b i j =>
    rw [substFun]
    rw [partsFun] at h
    exact .fn (i fun x hx => h x (List.mem_append_left _ hx))
      (j fun x hx => h x (List.mem_append_right _ hx))

/- HOL4: !ty sigma q. (∀y x. MEM x (allTypes' ty) /\ MEM y (allTypes' (TYPE_SUBSTf sigma x)) ⇒ y ∈ q) ==> TYPE_SUBSTf sigma ty ∈ builtin_closure q -/
theorem builtin_closure_allTypes''' :
  ∀ ty sigma (q : set type),
    (∀ y x, MEM x (allTypes' ty) ∧ MEM y (allTypes' (TYPE_SUBSTf sigma x)) → y ∈ q) →
    builtin_closure q (TYPE_SUBSTf sigma ty) := by
  intro t s q h
  rw [← builtin_closure_idem]
  exact builtin_closure_allTypes'' t s _ fun x hx =>
    builtin_closure_allTypes _ _ fun y hy => h y x ⟨hx,hy⟩

/- HOL4: !q ty x. ty ∈ builtin_closure q /\ q ⊆ nonbuiltin_types /\ MEM x (allTypes' ty) ⇒ x ∈ q -/
theorem allTypes'_builtin_closure :
  ∀ q ty x, builtin_closure q ty ∧ SUBSET q nonbuiltin_types ∧ MEM x (allTypes' ty) → x ∈ q := by
  rintro q t x ⟨h,g,hx⟩
  induction h with
  | inj h =>
    rw [partsOther (g _ h)] at hx
    exact List.mem_singleton.mp hx ▸ h
  | bool => simp [MEM, overloading_holSyntax.Bool, allTypes'] at hx
  | fn _ _ i j => rw [partsFun] at hx; exact (List.mem_append.mp hx).elim i j

/- HOL4: !tm x v. x ∈ consts_of_term v /\ VFREE_IN v tm
            ==> v = Const (FST x) (SND x) -/
theorem consts_of_free_const :
  ∀ tm (x : CI) v, x ∈ consts_of_term v ∧ VFREE_IN v tm → v = Const x.1 x.2 := by
  rintro t x v ⟨hx,h⟩
  induction t with
  | Var => rw [VFREE_IN] at h; subst v; rw [consts_of_term.eq_def] at hx; contradiction
  | Const => rw [VFREE_IN] at h; subst v; rw [consts_of_term] at hx; change x = _ at hx; subst x; rfl
  | Comb _ _ i j => rw [VFREE_IN] at h; exact h.elim i j
  | Abs _ _ _ j => rw [VFREE_IN] at h; exact j h.2

/- HOL4: !tm s ty. VFREE_IN (Const s ty) tm
            ==> (s,ty) ∈ consts_of_term tm -/
theorem VFREEs_IN_consts :
  ∀ tm s ty, VFREE_IN (Const s ty) tm → (s,ty) ∈ consts_of_term tm := by
  intro t n a h
  induction t with
  | Var => simp [VFREE_IN] at h
  | Const => simp [VFREE_IN] at h; rcases h with ⟨rfl,rfl⟩; rw [consts_of_term]; rfl
  | Comb _ _ i j => rw [VFREE_IN] at h; rw [consts_of_term]; exact Or.imp i j h
  | Abs _ _ _ j => rw [VFREE_IN] at h; rw [consts_of_term]; exact Or.inr (j h.2)

/- HOL4: !tm ty v. VFREE_IN v tm /\ MEM ty (allTypes v)
            ==> MEM ty (allTypes tm) -/
theorem var_type_in_types :
  ∀ tm ty v, VFREE_IN v tm ∧ MEM ty (allTypes v) → MEM ty (allTypes tm) := by
  rintro t a v ⟨h,hx⟩
  induction t with
  | Var | Const => rw [VFREE_IN] at h; exact h.symm ▸ hx
  | Comb _ _ i j =>
    rw [VFREE_IN] at h
    rw [allTypes]
    exact List.mem_append.mpr (Or.imp i j h)
  | Abs _ _ _ j =>
    rw [VFREE_IN] at h
    rw [allTypes]
    exact List.mem_append_right _ (j h.2)

/- HOL4: !tm v. VFREE_IN v tm ==> v has_type typeof v -/
theorem VFREE_type :
  ∀ tm v, VFREE_IN v tm → has_type v (typeof v) := by
  intro t v h
  induction t with
  | Var => rw [VFREE_IN] at h; subst v; exact .var
  | Const => rw [VFREE_IN] at h; subst v; exact .const
  | Comb _ _ i j => rw [VFREE_IN] at h; exact h.elim i j
  | Abs _ _ _ j => rw [VFREE_IN] at h; exact j h.2

/- HOL4: (∀x y. P x ∧ R y x ⇒ P y) ⇒ ∀x y. P x ∧ R^* y x ⇒ P y -/
theorem RTC_lifts_invariants_inv {α : Type} [Nonempty α] :
  ∀ (P : α → Prop) (R : α → α → Prop),
    (∀ x y, P x ∧ R y x → P y) → ∀ x y, P x ∧ RTC R y x → P y := by
  rintro P R h x y ⟨px,r⟩
  induction r with
  | refl => exact px
  | step _ _ _ a _ ih => exact h _ _ ⟨ih px,a⟩

/- HOL4: !f a b sig. is_sig_fragment sig f /\ Comb a b ∈ terms_of_frag f ==>
   a ∈ terms_of_frag f /\ b ∈ terms_of_frag f -/
theorem terms_of_frag_combE :
  ∀ f a b sg, is_sig_fragment sg f ∧ Comb a b ∈ terms_of_frag f →
    a ∈ terms_of_frag f ∧ b ∈ terms_of_frag f := by
  rintro f a b sg ⟨_,c,g,w⟩
  have hw : welltyped a ∧ welltyped b := by
    obtain ⟨_,p⟩ := w
    cases p with
    | comb a b => exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  rw [consts_of_term] at c
  rw [allTypes] at g
  refine ⟨⟨?_,fun x hx => g x (List.mem_append_left _ hx),hw.1⟩,
    ⟨?_,fun x hx => g x (List.mem_append_right _ hx),hw.2⟩⟩
  · exact fun x hx => c x ⟨Or.inl hx.1,hx.2⟩
  · exact fun x hx => c x ⟨Or.inr hx.1,hx.2⟩

/- HOL4: !f a b sig sigma. is_sig_fragment sig f /\ Comb a b ∈ terms_of_frag_uninst f sigma ==>
   a ∈ terms_of_frag_uninst f sigma /\ b ∈ terms_of_frag_uninst f sigma -/
theorem terms_of_frag_uninst_combE :
  ∀ f a b sg sigma, is_sig_fragment sg f ∧ Comb a b ∈ terms_of_frag_uninst f sigma →
    a ∈ terms_of_frag_uninst f sigma ∧ b ∈ terms_of_frag_uninst f sigma := by
  rintro f a b sg s ⟨_,c,g,w⟩
  have hw : welltyped a ∧ welltyped b := by
    obtain ⟨_,p⟩ := w
    cases p with
    | comb a b => exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  rw [consts_of_term] at c
  rw [allTypes, List.map_append,List.flatMap_append] at g
  refine ⟨⟨?_,fun x hx => g x (List.mem_append_left _ hx),hw.1⟩,
    ⟨?_,fun x hx => g x (List.mem_append_right _ hx),hw.2⟩⟩
  · rintro x ⟨⟨y,e,p⟩,q⟩
    exact c x ⟨⟨y,e,Or.inl p⟩,q⟩
  · rintro x ⟨⟨y,e,p⟩,q⟩
    exact c x ⟨⟨y,e,Or.inr p⟩,q⟩

/- HOL4: !f a b sig. is_sig_fragment sig f /\ Abs a b ∈ terms_of_frag f ==>
   a ∈ terms_of_frag f /\ b ∈ terms_of_frag f -/
theorem terms_of_frag_AbsE :
  ∀ f a b sg, is_sig_fragment sg f ∧ Abs a b ∈ terms_of_frag f →
    a ∈ terms_of_frag f ∧ b ∈ terms_of_frag f := by
  rintro f a b sg ⟨_,c,g,w⟩
  have hw : welltyped a ∧ welltyped b := by
    obtain ⟨_,p⟩ := w
    cases p with
    | abs b => exact ⟨⟨_,.var⟩,⟨_,b⟩⟩
  rw [consts_of_term] at c
  rw [allTypes] at g
  refine ⟨⟨?_,fun x hx => g x (List.mem_append_left _ hx),hw.1⟩,
    ⟨?_,fun x hx => g x (List.mem_append_right _ hx),hw.2⟩⟩
  · exact fun x hx => c x ⟨Or.inl hx.1,hx.2⟩
  · exact fun x hx => c x ⟨Or.inr hx.1,hx.2⟩

/- HOL4: !f a b sig sigma. is_sig_fragment sig f /\ Abs a b ∈ terms_of_frag_uninst f sigma ==>
   a ∈ terms_of_frag_uninst f sigma /\ b ∈ terms_of_frag_uninst f sigma -/
theorem terms_of_frag_uninst_AbsE :
  ∀ f a b sg sigma, is_sig_fragment sg f ∧ Abs a b ∈ terms_of_frag_uninst f sigma →
    a ∈ terms_of_frag_uninst f sigma ∧ b ∈ terms_of_frag_uninst f sigma := by
  rintro f a b sg s ⟨_,c,g,w⟩
  have hw : welltyped a ∧ welltyped b := by
    obtain ⟨_,p⟩ := w
    cases p with
    | abs b => exact ⟨⟨_,.var⟩,⟨_,b⟩⟩
  rw [consts_of_term] at c
  rw [allTypes, List.map_append,List.flatMap_append] at g
  refine ⟨⟨?_,fun x hx => g x (List.mem_append_left _ hx),hw.1⟩,
    ⟨?_,fun x hx => g x (List.mem_append_right _ hx),hw.2⟩⟩
  · rintro x ⟨⟨y,e,p⟩,q⟩
    exact c x ⟨⟨y,e,Or.inl p⟩,q⟩
  · rintro x ⟨⟨y,e,p⟩,q⟩
    exact c x ⟨⟨y,e,Or.inr p⟩,q⟩

/- HOL4: !f a b sig. is_sig_fragment sig f /\ a ∈ terms_of_frag f /\ b ∈ terms_of_frag f
           /\ welltyped(Comb a b)==>
   Comb a b ∈ terms_of_frag f -/
theorem terms_of_frag_combI :
  ∀ f a b sg, is_sig_fragment sg f ∧ a ∈ terms_of_frag f ∧ b ∈ terms_of_frag f ∧
    welltyped (Comb a b) → Comb a b ∈ terms_of_frag f := by
  rintro f a b sg ⟨_,⟨c,g,_⟩,⟨d,j,_⟩,w⟩
  refine ⟨?_,?_,w⟩
  · rw [consts_of_term]
    rintro x ⟨p|p,q⟩
    · exact c x ⟨p,q⟩
    · exact d x ⟨p,q⟩
  · rw [allTypes]
    exact fun x hx => (List.mem_append.mp hx).elim (g x) (j x)

/- HOL4: !f a b sig sigma. is_sig_fragment sig f /\ a ∈ terms_of_frag_uninst f sigma /\ b ∈ terms_of_frag_uninst f sigma
           /\ welltyped(Comb a b)==>
   Comb a b ∈ terms_of_frag_uninst f sigma -/
theorem terms_of_frag_uninst_combI :
  ∀ f a b sg sigma, is_sig_fragment sg f ∧ a ∈ terms_of_frag_uninst f sigma ∧ b ∈ terms_of_frag_uninst f sigma ∧
    welltyped (Comb a b) → Comb a b ∈ terms_of_frag_uninst f sigma := by
  rintro f a b sg s ⟨_,⟨c,g,_⟩,⟨d,j,_⟩,w⟩
  refine ⟨?_,?_,w⟩
  · rw [consts_of_term]
    rintro x ⟨⟨y,e,p|p⟩,q⟩
    · exact c x ⟨⟨y,e,p⟩,q⟩
    · exact d x ⟨⟨y,e,p⟩,q⟩
  · rw [allTypes, List.map_append,List.flatMap_append]
    exact fun x hx => (List.mem_append.mp hx).elim (g x) (j x)

/- HOL4: !f a b sig. is_sig_fragment sig f /\ a ∈ terms_of_frag f /\ b ∈ terms_of_frag f
           /\ welltyped(Abs a b)==>
   Abs a b ∈ terms_of_frag f -/
theorem terms_of_frag_absI :
  ∀ f a b sg, is_sig_fragment sg f ∧ a ∈ terms_of_frag f ∧ b ∈ terms_of_frag f ∧
    welltyped (Abs a b) → Abs a b ∈ terms_of_frag f := by
  rintro f a b sg ⟨_,⟨c,g,_⟩,⟨d,j,_⟩,w⟩
  refine ⟨?_,?_,w⟩
  · rw [consts_of_term]
    rintro x ⟨p|p,q⟩
    · exact c x ⟨p,q⟩
    · exact d x ⟨p,q⟩
  · rw [allTypes]
    exact fun x hx => (List.mem_append.mp hx).elim (g x) (j x)

/- HOL4: !f a b sig sigma. is_sig_fragment sig f /\ a ∈ terms_of_frag_uninst f sigma /\ b ∈ terms_of_frag_uninst f sigma
           /\ welltyped(Abs a b)==>
   Abs a b ∈ terms_of_frag_uninst f sigma -/
theorem terms_of_frag_uninst_absI :
  ∀ f a b sg sigma, is_sig_fragment sg f ∧ a ∈ terms_of_frag_uninst f sigma ∧ b ∈ terms_of_frag_uninst f sigma ∧
    welltyped (Abs a b) → Abs a b ∈ terms_of_frag_uninst f sigma := by
  rintro f a b sg s ⟨_,⟨c,g,_⟩,⟨d,j,_⟩,w⟩
  refine ⟨?_,?_,w⟩
  · rw [consts_of_term]
    rintro x ⟨⟨y,e,p|p⟩,q⟩
    · exact c x ⟨⟨y,e,p⟩,q⟩
    · exact d x ⟨⟨y,e,p⟩,q⟩
  · rw [allTypes, List.map_append,List.flatMap_append]
    exact fun x hx => (List.mem_append.mp hx).elim (g x) (j x)

/- HOL4: !x t ilist d. x ∈ consts_of_term (REV_ASSOCD t ilist d)
   ==> x ∈ consts_of_term d \/ EXISTS ($IN x) (MAP (consts_of_term o FST) ilist) -/
end overloading_holSemantics

namespace Aux.M14PartD
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics

theorem existsMap {α β : Type} (p : β → Prop) (f : α → β) (l : List α) :
    EXISTS p (MAP f l) ↔ ∃ z, z ∈ l ∧ p (f z) := by
  induction l with
  | nil => simp [MAP, EXISTS]
  | cons a l i => simp only [MAP] at *; simp [EXISTS,i]

theorem subTail {a b c : term} (h : subterm a b) (r : subterm1 b c) : subterm a c := by
  induction h with
  | refl => exact .step _ _ _ r (.refl _)
  | step _ _ _ h _ i => exact .step _ _ _ h (i r)

theorem substPres (P : term → Prop)
    (comb : ∀ a b, P (Comb a b) ↔ P a ∨ P b)
    (abs : ∀ a b, P (Abs a b) ↔ P a ∨ P b)
    (t : term) (l : List (term × term))
    (rename : ∀ a b, subterm (Abs a b) t → ∀ n, P (Var n (dest_var a).2) → P a)
    (h : P (VSUBST l t)) : P t ∨ ∃ z, z ∈ l ∧ P z.1 := by
  induction t generalizing l with
  | Var n a =>
    rw [VSUBST] at h
    rcases overloading_holSyntax.Aux.REV_ASSOCD_cases (Var n a) l (Var n a) with ⟨z,hz,e⟩|e
    · exact .inr ⟨z,hz,e ▸ h⟩
    · exact .inl (e ▸ h)
  | Const => rw [VSUBST] at h; exact .inl h
  | Comb a b i j =>
    rw [VSUBST,comb] at h
    rw [comb]
    rcases h with h|h
    · exact (i l (fun _ _ r => rename _ _ (subTail r .comb1)) h).imp_left Or.inl
    · exact (j l (fun _ _ r => rename _ _ (subTail r .comb2)) h).imp_left Or.inr
  | Abs a b _ j =>
    have jr := fun l => j l (fun _ _ r => rename _ _ (subTail r .abs_body))
    have lift : ∀ z ∈ FILTER (fun p => ¬ p.2 = a) l, P z.1 → ∃ w, w ∈ l ∧ P w.1 :=
      fun z hz hp => ⟨z,overloading_holSyntax.Aux.mem_FILTER_of _ hz,hp⟩
    rw [abs]
    rw [VSUBST] at h
    dsimp only at h
    split at h <;> rw [abs] at h
    · rcases h with h|h
      · exact .inl (.inl (rename a b (.refl _) _ h))
      rcases jr _ h with hb|⟨z,hz,hp⟩
      · exact .inl (.inr hb)
      rcases List.mem_cons.mp hz with rfl|hz
      · exact .inl (.inl (rename a b (.refl _) _ hp))
      · exact .inr (lift z hz hp)
    · rcases h with h|h
      · exact .inl (.inl h)
      rcases jr _ h with hb|⟨z,hz,hp⟩
      · exact .inl (.inr hb)
      · exact .inr (lift z hz hp)

end Aux.M14PartD

namespace overloading_holSemantics
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open Aux.M14PartD
variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem consts_of_term_REV_ASSOCD {α : Type} [Nonempty α] :
  ∀ x (t : α) ilist d, x ∈ consts_of_term (REV_ASSOCD t ilist d) →
    x ∈ consts_of_term d ∨ EXISTS (IN x) (MAP (consts_of_term ∘ Prod.fst) ilist) := by
  intro x t l d h
  rw [existsMap]
  rcases overloading_holSyntax.Aux.REV_ASSOCD_cases t l d with ⟨z,hz,e⟩|e
  · rw [e] at h
    exact .inr ⟨z,hz,h⟩
  · rw [e] at h
    exact .inl h

/- HOL4: !x t ilist d. MEM x (allTypes (REV_ASSOCD t ilist d))
   ==> MEM x (allTypes d) \/ EXISTS ($MEM x) (MAP (allTypes o FST) ilist) -/
theorem allTypes_REV_ASSOCD {α : Type} [Nonempty α] :
  ∀ x (t : α) ilist d, MEM x (allTypes (REV_ASSOCD t ilist d)) →
    MEM x (allTypes d) ∨ EXISTS (MEM x) (MAP (allTypes ∘ Prod.fst) ilist) := by
  intro x t l d h
  rw [existsMap]
  rcases overloading_holSyntax.Aux.REV_ASSOCD_cases t l d with ⟨z,hz,e⟩|e
  · rw [e] at h
    exact .inr ⟨z,hz,h⟩
  · rw [e] at h
    exact .inl h

/- HOL4: !x n ty tm1 ilist. x ∈ consts_of_term (VSUBST ilist tm1)
   ==> x ∈ consts_of_term tm1 \/ EXISTS ($IN x) (MAP (consts_of_term o FST) ilist) -/
theorem consts_of_term_VSUBST {α β : Type} [Nonempty α] [Nonempty β] :
  ∀ x (n : α) (ty : β) tm1 ilist, x ∈ consts_of_term (VSUBST ilist tm1) →
    x ∈ consts_of_term tm1 ∨ EXISTS (IN x) (MAP (consts_of_term ∘ Prod.fst) ilist) := by
  intro x _ _ t l h
  rw [existsMap]
  exact substPres (fun a => x ∈ consts_of_term a)
    (fun _ _ => by dsimp only; rw [consts_of_term]; rfl)
    (fun _ _ => by dsimp only; rw [consts_of_term]; rfl) t l
    (fun _ _ _ _ hp => by dsimp only at hp; rw [consts_of_term.eq_def] at hp; contradiction) h

/- HOL4: !x tm1 ilist. MEM x (allTypes (VSUBST ilist tm1))
                      /\ welltyped tm1
                      ==> MEM x (allTypes tm1) \/ EXISTS ($MEM x) (MAP (allTypes o FST) ilist) -/
theorem allTypes_VSUBST :
  ∀ x tm1 ilist, MEM x (allTypes (VSUBST ilist tm1)) ∧ welltyped tm1 →
    MEM x (allTypes tm1) ∨ EXISTS (MEM x) (MAP (allTypes ∘ Prod.fst) ilist) := by
  rintro x t l ⟨h,w⟩
  rw [existsMap]
  refine substPres (fun a => MEM x (allTypes a))
    (fun _ _ => by dsimp only; rw [allTypes]; exact List.mem_append)
    (fun _ _ => by dsimp only; rw [allTypes]; exact List.mem_append) t l ?_ h
  intro a b r n hp
  have u : welltyped (Abs a b) := by
    apply RTC_lifts_invariants_inv welltyped subterm1 _ t _ ⟨w,r⟩
    rintro y z ⟨⟨_,p⟩,q⟩
    cases q <;> cases p
    · exact ⟨_,by assumption⟩
    · exact ⟨_,by assumption⟩
    · exact ⟨_,by assumption⟩
    · exact ⟨_,.var⟩
  obtain ⟨_,p⟩ := u
  cases p
  exact hp

/- HOL4: !f sig. is_sig_fragment sig f /\ is_std_sig sig ==> types_of_frag f ⊆ ground_types sig -/
theorem types_of_frag_ground :
  ∀ f sg, is_sig_fragment sg f ∧ is_std_sig sg → SUBSET (types_of_frag f) (ground_types sg) := by
  rintro f sg ⟨h,s⟩ t ht
  exact groundParts ht h.1 s

/- HOL4: !f. is_sig_fragment sig f /\ is_std_sig sig ==> terms_of_frag f ⊆ ground_terms sig -/
theorem terms_of_frag_ground :
  ∀ sg f, is_sig_fragment sg f ∧ is_std_sig sg → SUBSET (terms_of_frag f) (ground_terms sg) := by
  rintro sg f ⟨h,s⟩ t ⟨_,g,a,u⟩
  exact ⟨a,u,allTypes_no_tyvars_and_ok _ sg a
    ⟨h.1, fun x hx => g x (allTypes_no_tyvars2 t a x ⟨u,hx⟩),s⟩⟩

/- HOL4: !f tm ty sig. is_sig_fragment sig f /\ tm ∈ terms_of_frag f ==>
          typeof tm ∈ types_of_frag f -/
theorem term_frag_in_type_frag {α : Type} [Nonempty α] :
  ∀ f tm (ty : α) sg, is_sig_fragment sg f ∧ tm ∈ terms_of_frag f →
    typeof tm ∈ types_of_frag f := by
  rintro f t _ sg ⟨_,_,g,u⟩
  exact builtin_closure_allTypes _ _ fun x hx =>
    g x (allTypes_no_tyvars2 _ _ _ ⟨typedSelf u,hx⟩)

/- HOL4: !f tm ty sig. is_sig_fragment sig f /\ tm ∈ terms_of_frag_uninst f sigma ==>
          TYPE_SUBSTf sigma (typeof tm) ∈ types_of_frag f -/
theorem term_frag_uninst_in_type_frag {α : Type} [Nonempty α] :
  ∀ sigma f tm (ty : α) sg, is_sig_fragment sg f ∧ tm ∈ terms_of_frag_uninst f sigma →
    TYPE_SUBSTf sigma (typeof tm) ∈ types_of_frag f := by
  rintro s f t _ sg ⟨_,_,g,u⟩
  apply builtin_closure_allTypes'''
  rintro y x ⟨hx,hy⟩
  exact g y (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr
    ⟨x,allTypes_no_tyvars2 _ _ _ ⟨typedSelf u,hx⟩,rfl⟩,hy⟩)

/- HOL4: !f tm v sig. is_sig_fragment sig f /\ tm ∈ terms_of_frag f /\ VFREE_IN v tm ==>
          v ∈ terms_of_frag f -/
theorem term_vars_in_term_frag :
  ∀ f tm v sg, is_sig_fragment sg f ∧ tm ∈ terms_of_frag f ∧ VFREE_IN v tm →
    v ∈ terms_of_frag f := by
  rintro f t v sg ⟨_,⟨c,g,_⟩,h⟩
  refine ⟨?_,fun x hx => g x (var_type_in_types t x v ⟨h,hx⟩),_,VFREE_type t v h⟩
  rintro ⟨n,a⟩ ⟨ha,hb⟩
  have e := consts_of_free_const t (n,a) v ⟨ha,h⟩
  subst v
  exact c _ ⟨VFREEs_IN_consts t n a h,hb⟩

/- HOL4: !f tm1 tm2 sig. is_sig_fragment sig f /\ tm1 ∈ terms_of_frag f /\ subterm1 tm2 tm1 ==>
          tm2 ∈ terms_of_frag f -/
theorem subterm1_in_term_frag :
  ∀ f tm1 tm2 sg, is_sig_fragment sg f ∧ tm1 ∈ terms_of_frag f ∧ subterm1 tm2 tm1 →
    tm2 ∈ terms_of_frag f := by
  rintro f a b sg ⟨i,p,h⟩
  cases h with
  | comb1 => exact (terms_of_frag_combE f _ _ sg ⟨i,p⟩).1
  | comb2 => exact (terms_of_frag_combE f _ _ sg ⟨i,p⟩).2
  | abs_var => exact (terms_of_frag_AbsE f _ _ sg ⟨i,p⟩).1
  | abs_body => exact (terms_of_frag_AbsE f _ _ sg ⟨i,p⟩).2

/- HOL4: !f tm1 tm2 sig sigma.
     is_sig_fragment sig f
     /\ tm1 ∈ terms_of_frag_uninst f sigma
     /\ subterm1 tm2 tm1
     ==> tm2 ∈ terms_of_frag_uninst f sigma -/
theorem subterm1_in_term_frag_uninst :
  ∀ f tm1 tm2 sg sigma,
    is_sig_fragment sg f ∧ tm1 ∈ terms_of_frag_uninst f sigma ∧ subterm1 tm2 tm1 →
    tm2 ∈ terms_of_frag_uninst f sigma := by
  rintro f a b sg s ⟨i,p,h⟩
  cases h with
  | comb1 => exact (terms_of_frag_uninst_combE f _ _ sg s ⟨i,p⟩).1
  | comb2 => exact (terms_of_frag_uninst_combE f _ _ sg s ⟨i,p⟩).2
  | abs_var => exact (terms_of_frag_uninst_AbsE f _ _ sg s ⟨i,p⟩).1
  | abs_body => exact (terms_of_frag_uninst_AbsE f _ _ sg s ⟨i,p⟩).2

/- HOL4: !f tm1 tm2 sig. is_sig_fragment sig f /\ tm1 ∈ terms_of_frag f /\ tm2 subterm tm1 ==>
          tm2 ∈ terms_of_frag f -/
theorem subterm_in_term_frag :
  ∀ f tm1 tm2 sg, is_sig_fragment sg f ∧ tm1 ∈ terms_of_frag f ∧ subterm tm2 tm1 →
    tm2 ∈ terms_of_frag f := by
  rintro f a b sg ⟨i,p,h⟩
  exact RTC_lifts_invariants_inv (terms_of_frag f) subterm1
    (fun x y h => subterm1_in_term_frag f x y sg ⟨i,h⟩) a b ⟨p,h⟩

/- HOL4: !f tm1 tm2 sig sigma.
   is_sig_fragment sig f /\ tm1 ∈ terms_of_frag_uninst f sigma /\ tm2 subterm tm1
   ==> tm2 ∈ terms_of_frag_uninst f sigma -/
theorem subterm_in_term_frag_uninst :
  ∀ f tm1 tm2 sg sigma,
    is_sig_fragment sg f ∧ tm1 ∈ terms_of_frag_uninst f sigma ∧ subterm tm2 tm1 →
    tm2 ∈ terms_of_frag_uninst f sigma := by
  rintro f a b sg s ⟨i,p,h⟩
  exact RTC_lifts_invariants_inv (terms_of_frag_uninst f s) subterm1
    (fun x y h => subterm1_in_term_frag_uninst f x y sg s ⟨i,h⟩) a b ⟨p,h⟩

/- HOL4: !f n ty tm1 tm2 sig. is_sig_fragment sig f /\ tm1 ∈ terms_of_frag f /\ tm2 ∈ terms_of_frag f
                    /\ ty ∈ types_of_frag f
                    /\ tm2 has_type ty ==>
          VSUBST [(tm2, Var n ty)] tm1 ∈ terms_of_frag f -/
theorem term_frag_subst_clos :
  ∀ f n ty tm1 tm2 sg, is_sig_fragment sg f ∧ tm1 ∈ terms_of_frag f ∧
    tm2 ∈ terms_of_frag f ∧ ty ∈ types_of_frag f ∧ has_type tm2 ty →
    VSUBST [(tm2, Var n ty)] tm1 ∈ terms_of_frag f := by
  rintro f n ty t b sg ⟨_,⟨c,g,a,w⟩,⟨d,j,_⟩,_,hb⟩
  refine ⟨?_,?_,a,VSUBST_HAS_TYPE _ _ _ ⟨w,?_⟩⟩
  · rintro x ⟨hx,q⟩
    rcases consts_of_term_VSUBST x n ty _ _ hx with p|p
    · exact c x ⟨p,q⟩
    · exact d x ⟨p.resolve_right id,q⟩
  · intro x hx
    rcases allTypes_VSUBST _ _ _ ⟨hx,a,w⟩ with p|p
    · exact g x p
    · exact j x (p.resolve_right id)
  · intro x y h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨_,_,rfl,hb⟩

/- HOL4: !tyfrag tmfrag δ sig. is_sig_fragment sig (tyfrag,tmfrag) /\ is_set_theory ^mem /\ is_type_frag_interpretation tyfrag δ ==>
   is_type_frag_interpretation (builtin_closure tyfrag) (ext_type_frag_builtins δ) -/
end overloading_holSemantics

namespace Aux.M14PartD
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem extFun (d : Delta U) (a b : type) :
    ext_type_frag_builtins mem d (Fun a b) =
    funspace mem (ext_type_frag_builtins mem d a) (ext_type_frag_builtins mem d b) := by
  simp only [ext_type_frag_builtins, Fun, ext_type_frag_builtins0, if_true]

theorem extBool (d : Delta U) :
    ext_type_frag_builtins mem d overloading_holSyntax.Bool = two mem := by
  simp only [ext_type_frag_builtins, overloading_holSyntax.Bool, ext_type_frag_builtins0, if_true]

theorem extOther (d : Delta U) {a : type} (ha : ¬is_builtin_type a) :
    ext_type_frag_builtins mem d a = d a := by
  unfold ext_type_frag_builtins
  cases a with
  | Tyvar => rw [ext_type_frag_builtins0.eq_def]
  | Tyapp n ts =>
    match ts with
    | [] => rw [ext_type_frag_builtins0, if_neg (fun e => ha (.inr ⟨e,rfl⟩))]
    | [_,_] => rw [ext_type_frag_builtins0, if_neg (fun e => ha (.inl ⟨e,rfl⟩))]
    | [_] | _::_::_::_ => rw [ext_type_frag_builtins0.eq_def]

theorem eqInterp (d : Delta U) (g : valuation U) (t : type) :
    ext_term_frag_builtins mem d g (mlit "=",Fun t (Fun t overloading_holSyntax.Bool)) =
      abstract mem (d t) (funspace mem (d t) (two mem))
        (fun x => abstract mem (d t) (two mem) (fun y => boolean mem (x = y))) := by
  have h : (mlit "=",Fun t (Fun t overloading_holSyntax.Bool)) ∈ builtin_consts :=
    ⟨rfl,t,rfl⟩
  unfold ext_term_frag_builtins ext_term_frag_builtins0
  rw [if_pos h]
  rfl

theorem closureSplit {q : set type} (g : SUBSET q nonbuiltin_types) (a b : type)
    (h : builtin_closure q (Fun a b)) : builtin_closure q a ∧ builtin_closure q b := by
  cases h with
  | inj h => exact (g _ h (.inl ⟨rfl,rfl⟩)).elim
  | fn i j => exact ⟨i,j⟩

theorem extStd {q : set type} (g : SUBSET q nonbuiltin_types) (d : Delta U) (v : valuation U) :
    is_std_interpretation mem (builtin_closure q) (ext_type_frag_builtins mem d)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) v) :=
  ⟨⟨extFun mem d,extBool mem d⟩,builtin_closure_idem _,closureSplit g,
    fun t _ => eqInterp mem _ _ t⟩

end Aux.M14PartD

namespace overloading_holSemantics
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open Aux.M14PartD
variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem is_type_frag_interpretation_ext :
  ∀ tyfrag tmfrag δ sg, is_sig_fragment sg (tyfrag,tmfrag) ∧ is_set_theory mem ∧
    is_type_frag_interpretation mem tyfrag δ →
    is_type_frag_interpretation mem (builtin_closure tyfrag) (ext_type_frag_builtins mem δ) := by
  rintro q c d sg ⟨f,st,u⟩ t h
  change builtin_closure q t at h
  induction h with
  | inj h => rw [extOther mem d (f.2.1 _ h)]; exact u _ h
  | bool => rw [extBool]; exact ⟨_,boolean_in_boolset mem st True⟩
  | fn _ _ i j => rw [extFun]; exact funspace_inhabited mem st _ _ ⟨i,j⟩

/- HOL4: !ty δ.
    (ext_type_frag_builtins (ext_type_frag_builtins δ) ty)
     = ext_type_frag_builtins δ ty -/
theorem ext_type_frag_idem :
  ∀ ty δ, ext_type_frag_builtins mem (ext_type_frag_builtins mem δ) ty =
    ext_type_frag_builtins mem δ ty := by
  intro t d
  induction t using byType with
  | other a ha => rw [extOther mem _ ha]
  | bo => rw [extBool,extBool]
  | fn a b i j => rw [extFun,extFun mem d,i,j]

/- HOL4: !ty δ1 δ2.
    (!ty'. MEM ty' (allTypes' ty) ==> δ1 ty' = δ2 ty')
    ==> ext_type_frag_builtins δ1 ty = ext_type_frag_builtins δ2 ty -/
theorem ext_type_frag_mono_eq :
  ∀ ty (δ1 δ2 : Delta U), (∀ ty', MEM ty' (allTypes' ty) → δ1 ty' = δ2 ty') →
    ext_type_frag_builtins mem δ1 ty = ext_type_frag_builtins mem δ2 ty := by
  intro t d e h
  induction t using byType with
  | other a ha =>
    rw [extOther mem _ ha,extOther mem _ ha]
    exact h a (by simp [MEM,partsOther ha])
  | bo => rw [extBool,extBool]
  | fn a b i j =>
    rw [partsFun] at h
    rw [extFun,extFun mem e,i (fun x hx => h x (List.mem_append_left _ hx)),
      j (fun x hx => h x (List.mem_append_right _ hx))]

/- HOL4: !ty δ1 δ2 sigma.
    (!ty' ty''. MEM ty' (allTypes' ty) /\ MEM ty'' (allTypes' (TYPE_SUBSTf sigma ty')) ==> δ1 ty'' = δ2 ty'')
    ==> ext_type_frag_builtins δ1 (TYPE_SUBSTf sigma ty) = ext_type_frag_builtins δ2 (TYPE_SUBSTf sigma ty) -/
theorem ext_type_frag_mono_eq'' :
  ∀ ty (δ1 δ2 : Delta U) sigma,
    (∀ ty' ty'', MEM ty' (allTypes' ty) ∧ MEM ty'' (allTypes' (TYPE_SUBSTf sigma ty')) →
      δ1 ty'' = δ2 ty'') →
    ext_type_frag_builtins mem δ1 (TYPE_SUBSTf sigma ty) =
      ext_type_frag_builtins mem δ2 (TYPE_SUBSTf sigma ty) := by
  intro t d e s h
  induction t using byType with
  | other a ha =>
    exact ext_type_frag_mono_eq mem _ _ _ fun x hx => h a x ⟨by simp [MEM,partsOther ha],hx⟩
  | bo => simp only [overloading_holSyntax.Bool, TYPE_SUBSTf,List.map_nil]; exact (extBool mem d).trans (extBool mem e).symm
  | fn a b i j =>
    rw [partsFun] at h
    rw [substFun,extFun,extFun mem e,i (fun x y hx => h x y ⟨List.mem_append_left _ hx.1,hx.2⟩),
      j (fun x y hx => h x y ⟨List.mem_append_right _ hx.1,hx.2⟩)]

/- HOL4: !tyfrag tmfrag sig δ γ. is_sig_fragment sig (tyfrag,tmfrag) /\ is_set_theory ^mem
           /\ is_frag_interpretation (tyfrag,tmfrag) δ γ==>
   is_frag_interpretation (builtin_closure tyfrag,
                           tmfrag ∪ builtin_terms(builtin_closure tyfrag))
                          (ext_type_frag_builtins δ)
                          (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) -/
theorem is_frag_interpretation_ext :
  ∀ tyfrag tmfrag sg δ γ, is_sig_fragment sg (tyfrag,tmfrag) ∧ is_set_theory mem ∧
    is_frag_interpretation mem (tyfrag,tmfrag) δ γ →
    is_frag_interpretation mem
      (builtin_closure tyfrag, UNION tmfrag (builtin_terms (builtin_closure tyfrag)))
      (ext_type_frag_builtins mem δ) (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) := by
  rintro q c sg d g ⟨f,st,u⟩
  refine ⟨is_type_frag_interpretation_ext mem q c d sg ⟨f,st,u.1⟩,?_⟩
  intro n t h
  change mem _ (ext_type_frag_builtins mem (ext_type_frag_builtins mem d) t)
  rw [ext_type_frag_idem]
  rcases h with h|⟨⟨e,a,ha⟩,_⟩
  · unfold ext_term_frag_builtins ext_term_frag_builtins0
    rw [if_neg (f.2.2.2.1 _ h)]
    exact u.2 n t h
  · subst n t
    rw [eqInterp,extFun,extFun,extBool]
    exact abstract_in_funspace mem st _ _ _ fun _ _ =>
      abstract_in_funspace mem st _ _ _ fun _ _ => boolean_in_boolset mem st _

/- HOL4: !ty δ. is_std_type_assignment δ ==> ext_type_frag_builtins δ ty = δ ty -/
theorem ext_std_type_assignment :
  ∀ ty δ, is_std_type_assignment mem δ → ext_type_frag_builtins mem δ ty = δ ty := by
  intro t d h
  induction t using byType with
  | other a ha => exact extOther mem d ha
  | bo => exact (extBool mem d).trans h.2.symm
  | fn a b i j => rw [extFun,i,j,h.1]

/- HOL4: !tyfrag tmfrag δ γ v sigma tm.
  is_set_theory ^mem /\
  is_std_interpretation tyfrag δ γ /\
  is_frag_interpretation (tyfrag,tmfrag) δ γ /\
  tm ∈ terms_of_frag_uninst (tyfrag,tmfrag) sigma /\
  (!x ty. VFREE_IN (Var x ty) tm ==> v(x,ty) ⋲ δ(TYPE_SUBSTf sigma ty))
  ==> termsem δ γ v sigma tm ⋲ δ (TYPE_SUBSTf sigma (typeof tm)) -/
theorem termsem_in_type :
  ∀ tyfrag tmfrag δ γ (v : valuation U) sigma tm,
    is_set_theory mem ∧ is_std_interpretation mem tyfrag δ γ ∧
    is_frag_interpretation mem (tyfrag,tmfrag) δ γ ∧
    tm ∈ terms_of_frag_uninst (tyfrag,tmfrag) sigma ∧
    (∀ x ty, VFREE_IN (Var x ty) tm → mem (v (x,ty)) (δ (TYPE_SUBSTf sigma ty))) →
    mem (termsem mem δ γ v sigma tm) (δ (TYPE_SUBSTf sigma (typeof tm))) := by
  rintro q c d g v s t ⟨st,std,i,⟨hc,ht,a,u⟩,hv⟩
  suffices mem (termsem0 mem d g v s t) (d (TYPE_SUBSTf s a)) by
    rw [typedEq u]
    exact this
  induction u generalizing v with
  | var =>
    rw [termsem0]
    exact hv _ _ (by rw [VFREE_IN])
  | @const n a =>
    rw [termsem0]
    by_cases h : (n,TYPE_SUBSTf s a) ∈ builtin_consts
    · obtain ⟨e,b,p⟩ := h
      have hq : TYPE_SUBSTf s a ∈ q := by
        rw [← std.2.1]
        apply builtin_closure_allTypes'''
        rintro y x ⟨hx,hy⟩
        rw [allTypes] at ht
        exact ht y (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,hy⟩)
      rw [p] at hq
      rw [e,p,std.2.2.2 b (std.2.2.1 _ _ hq).1,std.1.1,std.1.1 _ overloading_holSyntax.Bool,std.1.2]
      exact abstract_in_funspace mem st _ _ _ fun _ _ =>
        abstract_in_funspace mem st _ _ _ fun _ _ => boolean_in_boolset mem st _
    · rw [← ext_std_type_assignment mem _ d std.1]
      apply i.2
      exact hc _ ⟨⟨(n,a),rfl,by rw [consts_of_term]⟩,h⟩
  | comb a b ia ib =>
    rw [consts_of_term] at hc
    rw [allTypes,List.map_append,List.flatMap_append] at ht
    have l := ia v (fun x y h => hv x y (by rw [VFREE_IN]; exact Or.inl h))
      (fun x h => hc x ⟨⟨_,h.1.choose_spec.1,Or.inl h.1.choose_spec.2⟩,h.2⟩)
      (fun x h => ht x (List.mem_append_left _ h))
    have r := ib v (fun x y h => hv x y (by rw [VFREE_IN]; exact Or.inr h))
      (fun x h => hc x ⟨⟨_,h.1.choose_spec.1,Or.inr h.1.choose_spec.2⟩,h.2⟩)
      (fun x h => ht x (List.mem_append_right _ h))
    rw [substFun,std.1.1] at l
    rw [termsem0]
    exact apply_in_rng mem st _ _ _ _ ⟨r,l⟩
  | @abs b n a r u ih =>
    rw [termsem0,typedEq u,substFun,std.1.1]
    rw [consts_of_term] at hc
    rw [allTypes,List.map_append,List.flatMap_append] at ht
    apply abstract_in_funspace mem st
    intro z hz
    refine ih _ ?_ (fun x h => hc x ⟨⟨_,h.1.choose_spec.1,Or.inr h.1.choose_spec.2⟩,h.2⟩)
      (fun x h => ht x (List.mem_append_right _ h))
    intro x y h
    unfold UPDATE
    split
    · next e => cases Prod.mk.inj e; subst x y; exact hz
    · next e => exact hv x y (by rw [VFREE_IN]; exact ⟨fun p => e (by cases p; rfl),h⟩)

/- HOL4: !tyfrag tmfrag δ γ v sigma tm sig.
  is_set_theory ^mem /\ is_sig_fragment sig (tyfrag,tmfrag) /\
  is_frag_interpretation (tyfrag,tmfrag) δ γ /\
  tm ∈ terms_of_frag_uninst (tyfrag,tmfrag) sigma /\
  (!x ty. VFREE_IN (Var x ty) tm ==> v(x,ty) ⋲ (ext_type_frag_builtins δ) (TYPE_SUBSTf sigma ty))
  ==> termsem (ext_type_frag_builtins δ) (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) v sigma tm ⋲ ext_type_frag_builtins δ (TYPE_SUBSTf sigma(typeof tm)) -/
theorem termsem_in_type_ext :
  ∀ tyfrag tmfrag δ γ (v : valuation U) sigma tm sg,
    is_set_theory mem ∧ is_sig_fragment sg (tyfrag,tmfrag) ∧
    is_frag_interpretation mem (tyfrag,tmfrag) δ γ ∧
    tm ∈ terms_of_frag_uninst (tyfrag,tmfrag) sigma ∧
    (∀ x ty, VFREE_IN (Var x ty) tm →
      mem (v (x,ty)) (ext_type_frag_builtins mem δ (TYPE_SUBSTf sigma ty))) →
    mem (termsem mem (ext_type_frag_builtins mem δ)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) v sigma tm)
      (ext_type_frag_builtins mem δ (TYPE_SUBSTf sigma (typeof tm))) := by
  rintro q c d g v s t sg ⟨st,f,i,⟨hc,ht,w⟩,hv⟩
  exact termsem_in_type mem _ _ _ _ v s t
    ⟨st,extStd mem (q := q) f.2.1 d g,is_frag_interpretation_ext mem q c sg d g ⟨f,st,i⟩,
      ⟨fun x hx => Or.inl (hc x hx),fun x hx => builtin_closure.inj (ht x hx),w⟩,hv⟩

/- HOL4: !frag δ γ v sigma tm sig.
  is_set_theory ^mem /\ is_sig_fragment sig frag /\
  is_frag_interpretation frag δ γ /\
  tm ∈ terms_of_frag_uninst frag sigma /\
  (!x ty. VFREE_IN (Var x ty) tm ==> v(x,ty) ⋲ (ext_type_frag_builtins δ) (TYPE_SUBSTf sigma ty))
  ==> termsem (ext_type_frag_builtins δ) (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) v sigma tm ⋲ ext_type_frag_builtins δ (TYPE_SUBSTf sigma(typeof tm)) -/
theorem termsem_in_type_ext2 :
  ∀ frag δ γ (v : valuation U) sigma tm sg,
    is_set_theory mem ∧ is_sig_fragment sg frag ∧ is_frag_interpretation mem frag δ γ ∧
    tm ∈ terms_of_frag_uninst frag sigma ∧
    (∀ x ty, VFREE_IN (Var x ty) tm →
      mem (v (x,ty)) (ext_type_frag_builtins mem δ (TYPE_SUBSTf sigma ty))) →
    mem (termsem mem (ext_type_frag_builtins mem δ)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) v sigma tm)
      (ext_type_frag_builtins mem δ (TYPE_SUBSTf sigma (typeof tm))) := by
  rintro ⟨q,c⟩ d g v s t sg h
  exact termsem_in_type_ext mem q c d g v s t sg h

/- HOL4: !tys1 ty. builtin_closure tys1 ty ==> !tys2. tys1 ⊆ tys2 ==> builtin_closure tys2 ty -/
theorem builtin_closure_mono_lemma :
  ∀ tys1 ty, builtin_closure tys1 ty → ∀ tys2, SUBSET tys1 tys2 → builtin_closure tys2 ty := by
  intro q t h r u
  induction h with
  | inj h => exact .inj (u _ h)
  | bool => exact .bool
  | fn _ _ i j => exact .fn i j

/- HOL4: !tys1 tys2. tys1 ⊆ tys2 ==> builtin_closure tys1 ⊆ builtin_closure tys2 -/
theorem builtin_closure_mono :
  ∀ tys1 tys2, SUBSET tys1 tys2 → SUBSET (builtin_closure tys1) (builtin_closure tys2) := by
  exact fun q r h t ht => builtin_closure_mono_lemma q t ht r h

/- HOL4: !frag1 i1 frag2 i2. fleq (frag1,i1) (frag2,i2)
   ==> types_of_frag frag1 ⊆ types_of_frag frag2 -/
theorem fleq_types_le :
  ∀ frag1 (i1 : Delta U × valuation U) frag2 i2, fleq (frag1,i1) (frag2,i2) →
    SUBSET (types_of_frag frag1) (types_of_frag frag2) := by
  exact fun _ _ _ _ h => builtin_closure_mono _ _ h.2.1

/- HOL4: !frag1 i1 frag2 i2. fleq (frag1,i1) (frag2,i2)
   ==> terms_of_frag frag1 ⊆ terms_of_frag frag2 -/
theorem fleq_terms_le :
  ∀ frag1 (i1 : Delta U × valuation U) frag2 i2, fleq (frag1,i1) (frag2,i2) →
    SUBSET (terms_of_frag frag1) (terms_of_frag frag2) := by
  rintro _ _ _ _ h t ⟨c,g,u⟩
  exact ⟨fun x hx => h.1 x (c x hx),fun x hx => h.2.1 x (g x hx),u⟩

/- HOL4: !ty frag1 δ1 γ1 frag2 δ2 γ2 sig. fleq (frag1,(δ1,γ1)) (frag2,(δ2,γ2)) /\
    is_sig_fragment sig frag1 /\ ty ∈ types_of_frag frag1
   ==> ext_type_frag_builtins δ1 ty = ext_type_frag_builtins δ2 ty -/
theorem fleq_type_interp_le :
  ∀ ty frag1 δ1 γ1 frag2 δ2 γ2 sg, fleq (frag1,δ1,γ1) (frag2,δ2,γ2) ∧
    is_sig_fragment sg frag1 ∧ ty ∈ types_of_frag frag1 →
    ext_type_frag_builtins mem δ1 ty = ext_type_frag_builtins mem δ2 ty := by
  rintro t f d g f' d' g' sg ⟨h,i,u⟩
  exact ext_type_frag_mono_eq mem t d d' fun x hx =>
    h.2.2.2 x (allTypes'_builtin_closure _ _ x ⟨u,i.2.1,hx⟩)

/- HOL4: !tm v frag1 δ1 γ1 frag2 δ2 γ2 sig sigma. fleq (frag1,(δ1,γ1)) (frag2,(δ2,γ2)) /\
   is_sig_fragment sig frag1 /\ tm ∈ terms_of_frag_uninst frag1 sigma /\ is_set_theory ^mem /\
   is_frag_interpretation frag1 δ1 γ1 /\
   (!x ty. VFREE_IN (Var x ty) tm ==> v(x,ty) ⋲ (ext_type_frag_builtins δ1 (TYPE_SUBSTf sigma ty)))
   ==>
   termsem (ext_type_frag_builtins δ1) (ext_term_frag_builtins (ext_type_frag_builtins δ1) γ1) v sigma tm
   = termsem (ext_type_frag_builtins δ2) (ext_term_frag_builtins (ext_type_frag_builtins δ2) γ2) v sigma tm -/
theorem fleq_term_interp_le :
  ∀ tm (v : valuation U) frag1 δ1 γ1 frag2 δ2 γ2 sg sigma,
    fleq (frag1,δ1,γ1) (frag2,δ2,γ2) ∧ is_sig_fragment sg frag1 ∧
    tm ∈ terms_of_frag_uninst frag1 sigma ∧ is_set_theory mem ∧
    is_frag_interpretation mem frag1 δ1 γ1 ∧
    (∀ x ty, VFREE_IN (Var x ty) tm →
      mem (v (x,ty)) (ext_type_frag_builtins mem δ1 (TYPE_SUBSTf sigma ty))) →
    termsem mem (ext_type_frag_builtins mem δ1)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ1) γ1) v sigma tm =
    termsem mem (ext_type_frag_builtins mem δ2)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ2) γ2) v sigma tm := by
  rintro t v f d g f' d' g' sg s ⟨h,i,u,rest⟩
  clear rest
  have eq := fun a (ha : a ∈ types_of_frag f) => fleq_type_interp_le mem a f d g f' d' g' sg ⟨h,i,ha⟩
  have te := fun b (hb : b ∈ terms_of_frag_uninst f s) =>
    eq _ (term_frag_uninst_in_type_frag s f b () sg ⟨i,hb⟩)
  
  induction t generalizing v with
  | Var => simp only [termsem,termsem0]
  | Const n a =>
    simp only [termsem,termsem0]
    by_cases p : (n,TYPE_SUBSTf s a) ∈ builtin_consts
    · have m := term_frag_uninst_in_type_frag s f (Const n a) () sg ⟨i,u⟩
      rw [typeof] at m
      obtain ⟨e,b,r⟩ := p
      rw [r] at m
      rw [e,r,eqInterp,eqInterp,eq b (closureSplit i.2.1 _ _ m).1]
    · unfold ext_term_frag_builtins ext_term_frag_builtins0
      rw [if_neg p,if_neg p]
      exact h.2.2.1 _ _ (u.1 _ ⟨⟨(n,a),rfl,by rw [consts_of_term]⟩,p⟩)
  | Comb a b ia ib =>
    obtain ⟨ha,hb⟩ := terms_of_frag_uninst_combE f a b sg s ⟨i,u⟩
    unfold termsem at *
    rw [termsem0,termsem0,ia v ha,ib v hb]
  | Abs a b _ ib =>
    obtain ⟨ha,hb⟩ := terms_of_frag_uninst_AbsE f a b sg s ⟨i,u⟩
    obtain ⟨_,w⟩ := u.2.2
    cases w
    have he := te _ ha
    rw [typeof] at he
    unfold termsem at *
    rw [termsem0,termsem0,he,te _ hb]
    exact congrArg _ (funext fun z => ib _ hb)

/- HOL4: !tm v frag1 δ1 γ1 frag2 δ2 γ2 sig sigma. fleq (frag1,(δ1,γ1)) (frag2,(δ2,γ2)) /\
   is_sig_fragment sig frag1 /\ tm ∈ terms_of_frag_uninst frag1 sigma /\ is_set_theory ^mem /\
   is_frag_interpretation frag1 δ1 γ1 /\
   CLOSED tm
   ==>
   termsem (ext_type_frag_builtins δ1) (ext_term_frag_builtins (ext_type_frag_builtins δ1) γ1) v sigma tm
   = termsem (ext_type_frag_builtins δ2) (ext_term_frag_builtins (ext_type_frag_builtins δ2) γ2) v sigma tm -/
theorem fleq_term_interp_le_closed :
  ∀ tm (v : valuation U) frag1 δ1 γ1 frag2 δ2 γ2 sg sigma,
    fleq (frag1,δ1,γ1) (frag2,δ2,γ2) ∧ is_sig_fragment sg frag1 ∧
    tm ∈ terms_of_frag_uninst frag1 sigma ∧ is_set_theory mem ∧
    is_frag_interpretation mem frag1 δ1 γ1 ∧ CLOSED tm →
    termsem mem (ext_type_frag_builtins mem δ1)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ1) γ1) v sigma tm =
    termsem mem (ext_type_frag_builtins mem δ2)
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ2) γ2) v sigma tm := by
  rintro t v f d g f' d' g' sg s ⟨h,i,u,st,j,c⟩
  exact fleq_term_interp_le mem t v f d g f' d' g' sg s
    ⟨h,i,u,st,j,fun x a ha => (c x a ha).elim⟩

/- HOL4: LIST_UNION a1 a2 = [] <=> (a1 = [] /\ a2 = []) -/
theorem LIST_UNION_EQ_NIL {α : Type} [Nonempty α] :
  ∀ a1 a2 : List α, LIST_UNION a1 a2 = [] ↔ a1 = [] ∧ a2 = [] := by
  intro a b
  cases a with
  | nil => simp [LIST_UNION, FOLDR]
  | cons x a =>
    have h : x ∈ LIST_UNION (x::a) b := by
      change LIST_TO_SET (LIST_UNION (x::a) b) x
      rw [MEM_LIST_UNION]
      exact Or.inl List.mem_cons_self
    simp only [List.cons_ne_nil, false_and, iff_false]
    intro e
    rw [e] at h
    contradiction

/- HOL4: !c sig. c ∈ ground_types sig ==> c ∈ builtin_closure (ground_types sig ∩ nonbuiltin_types) -/
theorem ground_types_builtin_closure :
  ∀ c sg, c ∈ ground_types sg → builtin_closure (INTER (ground_types sg) nonbuiltin_types) c := by
  intro c sg h
  induction c using byType with
  | other a ha => exact .inj ⟨h,ha⟩
  | bo => exact .bool
  | fn a b i j =>
    obtain ⟨v,o⟩ := h
    rw [Fun, type_ok] at o
    rw [Fun, tyvars] at v
    change LIST_UNION (tyvars a) (LIST_UNION (tyvars b) []) = [] at v
    obtain ⟨va,vb,_⟩ := (LIST_UNION_EQ_NIL ..).mp v |>.imp_right (LIST_UNION_EQ_NIL ..).mp
    exact .fn (i ⟨va,o.2.1⟩) (j ⟨vb,o.2.2.1⟩)

/- HOL4: !sig. is_sig_fragment sig (total_fragment sig) -/
theorem total_fragment_is_fragment :
  ∀ sg, is_sig_fragment sg (total_fragment sg) := by
  intro sg
  exact ⟨fun _ h => h.1,fun _ h => h.2,fun _ h => h.1,fun _ h => h.2,
    fun _ _ h => ground_types_builtin_closure _ sg h.1.1⟩

/- HOL4: !sig frag. is_sig_fragment sig frag
   ==> FST frag ⊆ FST(total_fragment sig) /\ SND frag ⊆ SND(total_fragment sig) -/
theorem total_fragment_is_top_fragment :
  ∀ sg frag, is_sig_fragment sg frag →
    SUBSET frag.1 (total_fragment sg).1 ∧ SUBSET frag.2 (total_fragment sg).2 := by
  intro sg f h
  exact ⟨fun x hx => ⟨h.1 x hx,h.2.1 x hx⟩,fun x hx => ⟨h.2.2.1 x hx,h.2.2.2.1 x hx⟩⟩

end overloading_holSemantics
