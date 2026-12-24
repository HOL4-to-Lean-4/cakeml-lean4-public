import CakeML.Candle.Overloading.Syntax.HolBoolSyntax
import CakeML.Candle.Overloading.Semantics.HolSemanticsExtra
open Classical
noncomputable section
namespace overloading_holBool
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics

variable {U : Type} [Nonempty U] (mem : U → U → Prop)
/- HOL4: Definition Boolrel_def:
  Boolrel0 ^mem R =
      (Abstract boolset (Funspace boolset boolset)
           (λp. (Abstract boolset boolset
              (λq. Boolean (R (p = True) (q = True)))))) -/
def Boolrel0 (R : Prop → Prop → Prop) :=
  abstract mem (two mem) (funspace mem (two mem) (two mem)) fun p =>
    abstract mem (two mem) (two mem) fun q => boolean mem (R (p = setSpec.true mem) (q = setSpec.true mem))
/- HOL4: Definition is_true_interpretation_def:
  is_true_interpretation0 ^mem γ ⇔ γ(«T»,Bool) = True:'U -/
def is_true_interpretation0 (γ : valuation U) := γ (mlit "T",overloading_holSyntax.Bool) = setSpec.true mem
/- HOL4: Definition is_and_interpretation_def:
  is_and_interpretation0 ^mem γ ⇔ γ(«/\\», Fun Bool (Fun Bool Bool)) = Boolrel $/\ -/
def is_and_interpretation0 (γ : valuation U) :=
  γ (mlit "/\\",Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) = Boolrel0 mem And
/- HOL4: Definition is_implies_interpretation_def:
  is_implies_interpretation0 ^mem γ ⇔ γ(«==>»,Fun Bool (Fun Bool Bool)) = Boolrel $==> -/
def is_implies_interpretation0 (γ : valuation U) :=
  γ (mlit "==>",Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) = Boolrel0 mem (fun a b => a → b)
/- HOL4: Definition is_forall_interpretation_def:
  is_forall_interpretation0 ^mem γ δ ty ⇔
    γ(«!»,Fun (Fun ty Bool) Bool) = Abstract (Funspace (δ ty) boolset) boolset
              (λP. Boolean (∀x. x <: δ ty ⇒ Holds P x)) -/
def is_forall_interpretation0 (γ : valuation U) (δ : Delta U) (t : type) :=
  γ (mlit "!",Fun (Fun t overloading_holSyntax.Bool) overloading_holSyntax.Bool) = abstract mem (funspace mem (δ t) (two mem)) (two mem)
    (fun P => boolean mem (∀ x, mem x (δ t) → holds mem P x))
/- HOL4: Definition is_exists_interpretation_def:
  is_exists_interpretation0 ^mem γ δ ty ⇔
    γ(«?»,Fun (Fun ty Bool) Bool) =
       Abstract (Funspace (δ ty) boolset) boolset
              (λP. Boolean (∃x. x <: (δ ty) ∧ Holds P x)) -/
def is_exists_interpretation0 (γ : valuation U) (δ : Delta U) (t : type) :=
  γ (mlit "?",Fun (Fun t overloading_holSyntax.Bool) overloading_holSyntax.Bool) = abstract mem (funspace mem (δ t) (two mem)) (two mem)
    (fun P => boolean mem (∃ x, mem x (δ t) ∧ holds mem P x))
/- HOL4: Definition is_or_interpretation_def:
  is_or_interpretation0 ^mem γ ⇔ γ(«\\/»,Fun Bool (Fun Bool Bool)) = Boolrel $\/ -/
def is_or_interpretation0 (γ : valuation U) :=
  γ (mlit "\\/",Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) = Boolrel0 mem Or
/- HOL4: Definition is_false_interpretation_def:
  is_false_interpretation0 ^mem γ ⇔ γ(«F»,Bool) = False:'U -/
def is_false_interpretation0 (γ : valuation U) := γ (mlit "F",overloading_holSyntax.Bool) = setSpec.false mem
/- HOL4: Definition is_not_interpretation_def:
  is_not_interpretation0 ^mem γ ⇔ γ(«~»,Fun Bool Bool) = Abstract boolset boolset (λp. Boolean (p ≠ True)) -/
def is_not_interpretation0 (γ : valuation U) :=
  γ (mlit "~",Fun overloading_holSyntax.Bool overloading_holSyntax.Bool) = abstract mem (two mem) (two mem) (fun p => boolean mem (p ≠ setSpec.true mem))
/- HOL4: Definition is_bool_interpretation_def:
  is_bool_interpretation0 ^mem sig δ γ ⇔
    is_std_interpretation (types_of_frag(total_fragment sig)) δ γ ∧
    is_true_interpretation γ ∧
    is_and_interpretation γ ∧
    is_implies_interpretation γ ∧
    (!ty. ty ∈ ground_types sig ==> is_forall_interpretation γ δ ty) ∧
    (!ty. ty ∈ ground_types sig ==> is_exists_interpretation γ δ ty) ∧
    is_or_interpretation γ ∧
    is_false_interpretation γ ∧
    is_not_interpretation γ -/
def is_bool_interpretation0 (s : sig) (δ : Delta U) (γ : valuation U) :=
  is_std_interpretation0 mem (types_of_frag (total_fragment s)) δ γ ∧
  is_true_interpretation0 mem γ ∧ is_and_interpretation0 mem γ ∧ is_implies_interpretation0 mem γ ∧
  (∀ t, t ∈ ground_types s → is_forall_interpretation0 mem γ δ t) ∧
  (∀ t, t ∈ ground_types s → is_exists_interpretation0 mem γ δ t) ∧
  is_or_interpretation0 mem γ ∧ is_false_interpretation0 mem γ ∧ is_not_interpretation0 mem γ
/- HOL4: Definition is_bool_interpretation_ext_def:
  is_bool_interpretation_ext0 ^mem sig δ γ ⇔
  is_bool_interpretation sig
    (ext_type_frag_builtins δ)
    (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) -/
def is_bool_interpretation_ext0 (s : sig) (δ : Delta U) (γ : valuation U) :=
  is_bool_interpretation0 mem s (ext_type_frag_builtins0 mem δ)
    (ext_term_frag_builtins0 mem (ext_type_frag_builtins0 mem δ) γ)

/- HOL4: Overload Boolrel = ``Boolrel0 ^mem`` -/
abbrev Boolrel {M : Type} [Nonempty M] (m : M → M → Prop) := Boolrel0 m
/- HOL4: Overload is_true_interpretation = ``is_true_interpretation0 ^mem`` -/
abbrev is_true_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_true_interpretation0 m
/- HOL4: Overload is_and_interpretation = ``is_and_interpretation0 ^mem`` -/
abbrev is_and_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_and_interpretation0 m
/- HOL4: Overload is_implies_interpretation = ``is_implies_interpretation0 ^mem`` -/
abbrev is_implies_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_implies_interpretation0 m
/- HOL4: Overload is_forall_interpretation = ``is_forall_interpretation0 ^mem`` -/
abbrev is_forall_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_forall_interpretation0 m
/- HOL4: Overload is_exists_interpretation = ``is_exists_interpretation0 ^mem`` -/
abbrev is_exists_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_exists_interpretation0 m
/- HOL4: Overload is_or_interpretation = ``is_or_interpretation0 ^mem`` -/
abbrev is_or_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_or_interpretation0 m
/- HOL4: Overload is_false_interpretation = ``is_false_interpretation0 ^mem`` -/
abbrev is_false_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_false_interpretation0 m
/- HOL4: Overload is_not_interpretation = ``is_not_interpretation0 ^mem`` -/
abbrev is_not_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_not_interpretation0 m
/- HOL4: Overload is_bool_interpretation = ``is_bool_interpretation0 ^mem`` -/
abbrev is_bool_interpretation {M : Type} [Nonempty M] (m : M → M → Prop) := is_bool_interpretation0 m
/- HOL4: Overload is_bool_interpretation_ext = ``is_bool_interpretation_ext0 ^mem`` -/
abbrev is_bool_interpretation_ext {M : Type} [Nonempty M] (m : M → M → Prop) := is_bool_interpretation_ext0 m

open overloading_holBoolSyntax

/- HOL4: (!δ. ext_type_frag_builtins δ Bool = boolset) /\
  (!δ dom rng.
       ext_type_frag_builtins δ (Fun dom rng) =
       Funspace (ext_type_frag_builtins δ dom) (ext_type_frag_builtins δ rng)) -/
theorem ext_type_frag_builtins_simps :
  (∀ δ, ext_type_frag_builtins mem δ overloading_holSyntax.Bool = two mem) ∧
  (∀ δ dom rng, ext_type_frag_builtins mem δ (Fun dom rng) =
    funspace mem (ext_type_frag_builtins mem δ dom) (ext_type_frag_builtins mem δ rng)) := by
  exact ⟨Aux.M14PartD.extBool mem, Aux.M14PartD.extFun mem⟩

/- HOL4: is_set_theory ^mem ⇒ Boolrel R <: Funspace boolset (Funspace boolset boolset) -/
theorem boolrel_in_funspace :
  ∀ R, is_set_theory mem →
    mem (Boolrel mem R) (funspace mem (two mem) (funspace mem (two mem) (two mem))) := by
  intro R h
  apply abstract_in_funspace mem h
  intro x _
  exact abstract_in_funspace mem h _ _ _ (fun _ _ => boolean_in_boolset mem h _)

/- HOL4: is_bool_sig sig ==>
   (term_ok sig (Const «/\\» (Fun Bool (Fun Bool Bool))) /\
    term_ok sig (Const «\\/» (Fun Bool (Fun Bool Bool))) /\
    term_ok sig (Const «~» (Fun Bool Bool)) /\
    term_ok sig (Const «==>» (Fun Bool (Fun Bool Bool))) /\
    term_ok sig (Const «!» (Fun (Fun A Bool) Bool)) /\
    term_ok sig (Const «?» (Fun (Fun A Bool) Bool))) -/
theorem bool_term_ok_rator :
  ∀ sg, is_bool_sig sg →
    term_ok sg (Const (mlit "/\\") (Fun overloading_holSyntax.Bool
      (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))) ∧
    term_ok sg (Const (mlit "\\/") (Fun overloading_holSyntax.Bool
      (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))) ∧
    term_ok sg (Const (mlit "~") (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) ∧
    term_ok sg (Const (mlit "==>") (Fun overloading_holSyntax.Bool
      (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool))) ∧
    term_ok sg (Const (mlit "!") (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool)) ∧
    term_ok sg (Const (mlit "?") (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool)) := by
  intro sg hs
  obtain ⟨ht,ha,hi,hf,he,ho,_,hn⟩ := bool_term_ok sg hs
  have hh : typeof objTrue = overloading_holSyntax.Bool := rfl
  have h := And.intro ht (And.intro ht (And.intro hh hh))
  have hh' : type_ok (tysof sg) A := by rw [type_ok]; trivial
  exact ⟨((ha _ _).2 h).1.1, ((ho _ _).2 h).1.1, ((hn _).2 ⟨ht,hh⟩).1,
    ((hi _ _).2 h).1.1, ((hf (mlit "x") A _).2 ⟨hh',ht,hh⟩).1,
    ((he (mlit "x") A _).2 ⟨hh',ht,hh⟩).1⟩

/- HOL4: is_set_theory ^mem ==> !a b. Boolean a = Boolean b <=> a = b -/
theorem boolean_eq_boolean :
  is_set_theory mem → ∀ a b, boolean mem a = boolean mem b ↔ (a ↔ b) := by
  intro h a b
  constructor
  · intro e
    rw [← boolean_eq_true mem h a, ← boolean_eq_true mem h b, e]
  · exact fun e => congrArg (boolean mem) (propext e)

/- HOL4: is_set_theory ^mem ⇒
    ∀b1 b2 b3. b1 <: boolset ∧ b2 <: boolset ∧ (b3 = Boolean (R (b1 = True) (b2 = True))) ⇒
      Boolrel R ' b1 ' b2 = b3 -/
theorem apply_boolrel :
  ∀ R : Prop → Prop → Prop, is_set_theory mem →
    ∀ b1 b2 b3, mem b1 (two mem) ∧ mem b2 (two mem) ∧
      b3 = boolean mem (R (b1 = setSpec.true mem) (b2 = setSpec.true mem)) →
      apply mem (apply mem (Boolrel mem R) b1) b2 = b3 := by
  rintro R h a b _ ⟨ha,hb,rfl⟩
  unfold Boolrel Boolrel0
  rw [apply_abstract mem h _ _ _ _ ⟨ha,abstract_in_funspace mem h _ _ _ (fun _ _ => boolean_in_boolset mem h _)⟩]
  exact apply_abstract mem h _ _ _ _ ⟨hb,boolean_in_boolset mem h _⟩

/- HOL4: is_set_theory ^mem ⇒
    ∀b1 b2 b3. b1 <: boolset ∧ b2 <: boolset ⇒
      Boolrel R ' b1 ' b2 = Boolean (R (b1 = True) (b2 = True)) -/
theorem apply_boolrel_rw {α : Type} [Nonempty α] :
  ∀ R : Prop → Prop → Prop, is_set_theory mem →
    ∀ b1 b2 (b3 : α), mem b1 (two mem) ∧ mem b2 (two mem) →
      apply mem (apply mem (Boolrel mem R) b1) b2 =
        boolean mem (R (b1 = setSpec.true mem) (b2 = setSpec.true mem)) := by
  rintro R h a b _ ⟨ha,hb⟩
  exact apply_boolrel mem R h a b _ ⟨ha,hb,rfl⟩

/- HOL4: is_std_type_assignment(ext_type_frag_builtins δ) -/
theorem builtins_std_assignment :
  ∀ δ, is_std_type_assignment mem (ext_type_frag_builtins mem δ) := by
  intro d
  exact ⟨Aux.M14PartD.extFun mem d, Aux.M14PartD.extBool mem d⟩

/- HOL4: !sig δ γ.
   is_std_interpretation
     (types_of_frag (total_fragment sig))
     (ext_type_frag_builtins δ)
     (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) -/
theorem is_std_interpretation_total_fragment :
  ∀ sg δ γ, is_std_interpretation mem (types_of_frag (total_fragment sg))
    (ext_type_frag_builtins mem δ)
    (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) := by
  intro sg d g
  exact Aux.M14PartD.extStd mem (q := (total_fragment sg).1) (fun _ h => h.2) d g

end overloading_holBool

namespace Aux.M14PartD
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics overloading_holSemanticsExtra overloading_holBoolSyntax overloading_holBool

local notation "B₀" => overloading_holSyntax.Bool

theorem subB (s : SigmaTy) : TYPE_SUBSTf s B₀ = B₀ := by
  rw [overloading_holSyntax.Bool, TYPE_SUBSTf]
  rfl

theorem subA (t : type) : TYPE_SUBSTf (K t) A = t := by
  rw [A, TYPE_SUBSTf]
  rfl

theorem codFun (a b : type) : codomain (Fun a b) = b := rfl

theorem boolGround {s : sig} (h : is_std_sig s) : B₀ ∈ ground_types s := by
  constructor
  · rw [overloading_holSyntax.Bool, tyvars]
    rfl
  · rw [overloading_holSyntax.Bool, type_ok]
    exact ⟨h.2.1, trivial⟩

theorem defMember {c : List update} {n : mlstring} {r : term}
    (h : ConstDef n r ∈ c) (hf : ¬ VFREE_IN (Var n (typeof r)) r) :
    equation (Const n (typeof r)) r ∈ ctxt_axsof c := by
  have he : VSUBST [(Const n (typeof r),Var n (typeof r))] (equation (Var n (typeof r)) r) =
      equation (Const n (typeof r)) r := by
    unfold equation overloading_holSyntax.Equal
    rw [VSUBST, VSUBST, VSUBST, VSUBST, fresh_vsubst _ _ _ _ hf]
    simp only [REV_ASSOCD, if_true, typeof]
  induction c with
  | nil => contradiction
  | cons a c ih =>
    change _ ∈ axiom_list (a :: c)
    simp only [axiom_list, MAP, List.map_cons, FLAT, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · left
      exact Or.inr (List.mem_singleton.mpr he.symm)
    · exact Or.inr (ih h)

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem defValue (st : is_set_theory mem) {s : sig} {axs : set term}
    {d : Delta U} {g : valuation U} (m : models mem d g (s,axs))
    (std : is_std_sig s) {n : mlstring} {r : term}
    (ax : equation (Const n (typeof r)) r ∈ axs)
    (ok : term_ok s (equation (Const n (typeof r)) r))
    (typed : has_type (equation (Const n (typeof r)) r) B₀)
    {t : type} (ht : t ∈ ground_types s) :
    ∃ v, ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g
      (n,TYPE_SUBSTf (K t) (typeof r)) =
      termsem0 mem (ext_type_frag_builtins mem d)
        (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) v (K t) r := by
  obtain ⟨v,hv⟩ := exists_valuation mem _ s d g t st ⟨m.1,total_fragment_is_fragment s,ht⟩
  have frag := fun a (ha : term_ok s a) =>
    terms_of_frag_uninst_term_ok s (K t) a ⟨ha,fun _ => ht.1,fun _ => ht.2⟩
  have h := m.2 _ ax (K t) (fun _ => ht.1) (fun _ => ht.2) trivial
    ⟨_,typed,by rw [subB]; exact boolGround std⟩ v
    ((valuates_frag_builtins mem _ _ _ _).2 hv) (frag _ ok) trivial trivial
  obtain ⟨l,u,_⟩ := (term_ok_equation s _ _ std).mp ok
  have eq := termsem_ext_equation mem (K t) st s _ d g v _ _
    ⟨total_fragment_is_fragment s, m.1, hv, frag _ l, frag _ u, ok⟩
  have val := (boolean_eq_true mem st _).mp (eq.symm.trans h)
  unfold termsem_ext termsem_ext0 at val
  rw [termsem0] at val
  exact ⟨v,val⟩

theorem absCong (st : is_set_theory mem) {a b : U} {f g : U → U}
    (hg : ∀ z, mem z a → mem (g z) b) (h : ∀ z, mem z a → f z = g z) :
    abstract mem a b f = abstract mem a b g :=
  abstract_eq mem st _ _ _ _ _ fun z hz =>
    ⟨(h z hz).symm ▸ hg z hz,hg z hz,h z hz⟩

theorem binCong (st : is_set_theory mem) {f : U → U → U} {R : Prop → Prop → Prop}
    (h : ∀ a b, mem a (two mem) → mem b (two mem) →
      f a b = boolean mem (R (a = setSpec.true mem) (b = setSpec.true mem))) :
    abstract mem (two mem) (funspace mem (two mem) (two mem))
      (fun a => abstract mem (two mem) (two mem) (f a)) = Boolrel mem R := by
  apply absCong mem st (fun _ _ => abstract_in_funspace mem st _ _ _
    (fun _ _ => boolean_in_boolset mem st _))
  intro a ha
  exact absCong mem st (fun _ _ => boolean_in_boolset mem st _) (fun b hb => h a b ha hb)

theorem applyEq (st : is_set_theory mem) {a b s : U} (ha : mem a s) (hb : mem b s) :
    apply mem (apply mem (abstract mem s (funspace mem s (two mem))
      (fun x => abstract mem s (two mem) (fun y => boolean mem (x = y)))) a) b =
      boolean mem (a = b) := by
  rw [apply_abstract mem st _ _ _ _ ⟨ha,abstract_in_funspace mem st _ _ _
    (fun _ _ => boolean_in_boolset mem st _)⟩]
  exact apply_abstract mem st _ _ _ _ ⟨hb,boolean_in_boolset mem st _⟩

theorem allAbs (st : is_set_theory mem) {s : U} {f : U → U}
    (h : ∀ a, mem a s → mem (f a) (two mem)) :
    apply mem (abstract mem (funspace mem s (two mem)) (two mem)
      (fun g => boolean mem (∀ a, mem a s → holds mem g a)))
      (abstract mem s (two mem) f) =
      boolean mem (∀ a, mem a s → f a = setSpec.true mem) := by
  rw [apply_abstract mem st _ _ _ _
    ⟨abstract_in_funspace mem st _ _ _ h,boolean_in_boolset mem st _⟩]
  apply congrArg (boolean mem)
  apply propext
  constructor <;> intro hh a ha <;> specialize hh a ha
  · unfold holds at hh
    rw [apply_abstract mem st _ _ _ _ ⟨ha,h a ha⟩] at hh
    exact hh
  · unfold holds
    rw [apply_abstract mem st _ _ _ _ ⟨ha,h a ha⟩]
    exact hh

theorem inTrue (st : is_set_theory mem) : mem (setSpec.true mem) (two mem) :=
  (mem_boolset mem st _).2 (.inl rfl)

theorem inFalse (st : is_set_theory mem) : mem (setSpec.false mem) (two mem) :=
  (mem_boolset mem st _).2 (.inr rfl)

theorem pairTest (st : is_set_theory mem) {a b : U}
    (ha : mem a (two mem)) (hb : mem b (two mem)) :
    let s := funspace mem (two mem) (funspace mem (two mem) (two mem))
    let pair := fun a b => abstract mem s (two mem) (fun f => apply mem (apply mem f a) b)
    apply mem (apply mem (abstract mem (funspace mem s (two mem))
      (funspace mem (funspace mem s (two mem)) (two mem))
      (fun x => abstract mem (funspace mem s (two mem)) (two mem)
        (fun y => boolean mem (x = y)))) (pair a b))
      (pair (setSpec.true mem) (setSpec.true mem)) =
      boolean mem (a = setSpec.true mem ∧ b = setSpec.true mem) := by
  intro s pair
  have ht := inTrue mem st
  have rng {u v f : U} (hu : mem u (two mem)) (hv : mem v (two mem)) (hf : mem f s) :=
    apply_in_rng mem st _ _ _ _ ⟨hv,apply_in_rng mem st _ _ _ _ ⟨hu,hf⟩⟩
  rw [applyEq mem st (abstract_in_funspace mem st _ s (two mem) (fun _ hf => rng ha hb hf))
    (abstract_in_funspace mem st _ _ _ (fun _ hf => rng ht ht hf))]
  apply congrArg (boolean mem)
  apply propext
  constructor
  · intro e
    have proj (R : Prop → Prop → Prop) :
        R (a = setSpec.true mem) (b = setSpec.true mem) ↔ R True True := by
      have hr := boolrel_in_funspace mem R st
      have h := congrArg (fun z => apply mem z (Boolrel mem R)) e
      dsimp only [pair] at h
      rw [apply_abstract mem st (fun f => apply mem (apply mem f a) b) _ _ _ ⟨hr,rng ha hb hr⟩,
          apply_abstract mem st (fun f => apply mem (apply mem f (setSpec.true mem)) (setSpec.true mem)) _ _ _ ⟨hr,rng ht ht hr⟩,
          apply_boolrel mem R st _ _ _ ⟨ha,hb,rfl⟩,
          apply_boolrel mem R st _ _ _ ⟨ht,ht,rfl⟩,boolean_eq_boolean mem st] at h
      simpa only [eq_self] using h
    exact ⟨(proj (fun p _ => p)).mpr trivial,(proj (fun _ q => q)).mpr trivial⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem impApp (st : is_set_theory mem) {a b : U} (ha : mem a (two mem)) (hb : mem b (two mem)) :
    apply mem (apply mem (Boolrel mem (fun p q => p → q)) a) b =
      boolean mem (a = setSpec.true mem → b = setSpec.true mem) :=
  apply_boolrel mem _ st _ _ _ ⟨ha,hb,rfl⟩

theorem impMem (st : is_set_theory mem) {a b : U} (ha : mem a (two mem)) (hb : mem b (two mem)) :
    mem (apply mem (apply mem (Boolrel mem (fun p q => p → q)) a) b) (two mem) := by
  rw [impApp mem st ha hb]
  exact boolean_in_boolset mem st _

theorem allMem (st : is_set_theory mem) {s : U} {f : U → U}
    (h : ∀ a, mem a s → mem (f a) (two mem)) :
    mem (apply mem (abstract mem (funspace mem s (two mem)) (two mem)
      (fun g => boolean mem (∀ a, mem a s → holds mem g a)))
      (abstract mem s (two mem) f)) (two mem) := by
  rw [allAbs mem st h]
  exact boolean_in_boolset mem st _

set_option maxHeartbeats 1200000 in
theorem boolModel {c : List update} {s : sig} {axs : set term}
    {d : Delta U} {g : valuation U}
    (st : is_set_theory mem) (ok : theory_ok (thyof (mk_bool_ctxt c)))
    (ty : SUBMAP (ctxt_tysof (mk_bool_ctxt c)) (tysof s))
    (tm : SUBMAP (ctxt_tmsof (mk_bool_ctxt c)) (tmsof s))
    (ax : SUBSET (ctxt_axsof (mk_bool_ctxt c)) axs) (m : models mem d g (s,axs)) :
    is_bool_interpretation_ext mem s d g := by
  have std : is_std_sig s := is_std_sig_extend _ _ _ _ ⟨ok.2.2,ty,tm⟩
  have val (n : mlstring) (r : term) (hr : ConstDef n r ∈ mk_bool_ctxt c)
      (hf : ¬ VFREE_IN (Var n (typeof r)) r) (t : type) (ht : t ∈ ground_types s) := by
    have h := defMember hr hf
    obtain ⟨o,w⟩ := ok.2.1 _ h
    exact defValue mem st m std (ax _ h) (term_ok_extend _ _ _ _ _ ⟨ty,tm,o⟩) w ht
  have hb := boolGround std
  have hqp : mlit "q" ≠ mlit "p" := by intro h; cases h
  have hfp : mlit "f" ≠ mlit "p" := by intro h; cases h
  have hfq : mlit "f" ≠ mlit "q" := by intro h; cases h
  have hTrue : is_true_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) := by
    obtain ⟨v,e⟩ := val (mlit "T") TrueDef (by simp [mk_bool_ctxt])
      (by simp [TrueDef, p, equation, overloading_holSyntax.Equal, VFREE_IN] <;> grind) B₀ hb
    simp only [TrueDef, p, equation, overloading_holSyntax.Equal,
      termsem0, typeof, codFun, substFun, subB, eqInterp, extFun, extBool, UPDATE,
      eq_self, if_true] at e
    refine e.trans ?_
    have h := abstract_in_funspace mem st (fun x => x) (two mem) (two mem) (fun _ h => h)
    rw [applyEq mem st h h]
    exact (boolean_eq_true mem st _).2 rfl
  have hAnd : is_and_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) := by
    obtain ⟨v,e⟩ := val (mlit "/\\") AndDef (by simp [mk_bool_ctxt])
      (by simp [AndDef, p, q, f, objTrue, equation, overloading_holSyntax.Equal, VFREE_IN] <;> grind) B₀ hb
    simp only [AndDef, p, q, f, objTrue, equation, overloading_holSyntax.Equal,
      termsem0, typeof, codFun, substFun, subB, eqInterp, extFun, extBool, UPDATE,
      Prod.mk.injEq, eq_self, and_true, if_true] at e
    refine e.trans ?_
    unfold is_true_interpretation is_true_interpretation0 at hTrue
    rw [hTrue]
    apply binCong mem st
    intro a b ha hb
    simp only [hqp, hfp, hfq, false_and, if_false]
    exact pairTest mem st ha hb
  have hImplies : is_implies_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) := by
    obtain ⟨v,e⟩ := val (mlit "==>") ImpliesDef (by simp [mk_bool_ctxt])
      (by simp [ImpliesDef, p, q, objAnd, equation, overloading_holSyntax.Equal, VFREE_IN] <;> grind) B₀ hb
    simp only [ImpliesDef, p, q, objAnd, equation, overloading_holSyntax.Equal,
      termsem0, typeof, codFun, substFun, subB, eqInterp, extFun, extBool, UPDATE,
      Prod.mk.injEq, eq_self, and_true, if_true] at e
    refine e.trans ?_
    unfold is_and_interpretation is_and_interpretation0 at hAnd
    simp only [hAnd, hqp, if_false]
    apply binCong mem st
    intro a b ha hb
    rw [apply_boolrel mem And st _ _ _ ⟨ha,hb,rfl⟩,
        applyEq mem st (boolean_in_boolset mem st _) ha]
    apply congrArg (boolean mem)
    apply propext
    constructor
    · intro e ha
      exact ((boolean_eq_true mem st _).mp (e.trans ha)).2
    · intro h
      rcases (mem_boolset mem st _).mp ha with rfl|rfl
      · exact (boolean_eq_true mem st _).2 ⟨rfl,h rfl⟩
      · simp [boolean,Ne.symm (true_neq_false mem st)]
  have hForall (t : type) (ht : t ∈ ground_types s) : is_forall_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) (ext_type_frag_builtins mem d) t := by
    obtain ⟨v,e⟩ := val (mlit "!") ForallDef (by simp [mk_bool_ctxt])
      (by simp [ForallDef, P, x, objTrue, equation, overloading_holSyntax.Equal, VFREE_IN] <;> grind) t ht
    simp only [ForallDef, P, x, objTrue, equation, overloading_holSyntax.Equal,
      termsem0, typeof, codFun, substFun, subB, subA, eqInterp, extFun, extBool, UPDATE,
      eq_self, if_true] at e
    refine e.trans ?_
    unfold is_true_interpretation is_true_interpretation0 at hTrue
    rw [hTrue]
    apply absCong mem st (fun _ _ => boolean_in_boolset mem st _)
    intro z hz
    have h := inTrue mem st
    rw [applyEq mem st hz (abstract_in_funspace mem st (fun _ => setSpec.true mem) _ _ (fun _ _ => h))]
    apply congrArg (boolean mem)
    apply propext
    constructor
    · rintro rfl a ha
      exact apply_abstract mem st _ _ _ _ ⟨ha,h⟩
    · intro hall
      obtain ⟨f,rfl,hf⟩ := in_funspace_abstract mem st _ _ _ hz
      apply absCong mem st (fun _ _ => h)
      intro a ha
      specialize hall a ha
      unfold holds at hall
      rw [apply_abstract mem st _ _ _ _ ⟨ha,hf a ha⟩] at hall
      exact hall
  have hAll := hForall B₀ hb
  unfold is_forall_interpretation is_forall_interpretation0 at hAll
  rw [extBool] at hAll
  have hi := hImplies
  unfold is_implies_interpretation is_implies_interpretation0 at hi
  have hExists (t : type) (ht : t ∈ ground_types s) : is_exists_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) (ext_type_frag_builtins mem d) t := by
    obtain ⟨v,e⟩ := val (mlit "?") ExistsDef (by simp [mk_bool_ctxt])
      (by simp [ExistsDef, P, x, q, FAq, FAx, objForall, objImplies, VFREE_IN] <;> grind) t ht
    simp only [ExistsDef, P, x, q, FAq, FAx, objForall, objImplies,
      termsem0, typeof, codFun, substFun, subB, subA, extFun, extBool, UPDATE,
      Prod.mk.injEq, eq_self, if_true] at e
    refine e.trans ?_
    have ht' := hForall t ht
    unfold is_forall_interpretation is_forall_interpretation0 at ht'
    have hxq : mlit "x" ≠ mlit "q" := by intro h; cases h
    have hxP : mlit "x" ≠ mlit "P" := by intro h; cases h
    have hqP : mlit "q" ≠ mlit "P" := by intro h; cases h
    simp only [hxq, hxP, hqP, false_and, if_false, hi, hAll, ht']
    apply absCong mem st (fun _ _ => boolean_in_boolset mem st _)
    intro z hz
    have hz' (a) (ha : mem a (ext_type_frag_builtins mem d t)) :=
      apply_in_rng mem st _ _ _ _ ⟨ha,hz⟩
    rw [allAbs mem st]
    · apply congrArg (boolean mem)
      apply propext
      constructor
      · intro hh
        apply Classical.byContradiction
        intro hn
        have hf := inFalse mem st
        specialize hh _ hf
        rw [impApp mem st (allMem mem st (fun a ha => impMem mem st (hz' a ha) hf)) hf,
          boolean_eq_true mem st, allAbs mem st, boolean_eq_true mem st] at hh
        · apply Ne.symm (true_neq_false mem st)
          apply hh
          intro a ha
          rw [impApp mem st (hz' a ha) hf,boolean_eq_true mem st]
          exact fun h => False.elim (hn ⟨a,ha,h⟩)
        · exact fun a ha => impMem mem st (hz' a ha) hf
      · rintro ⟨a,ha,h⟩ b hb
        rw [impApp mem st (allMem mem st (fun a ha => impMem mem st (hz' a ha) hb)) hb,
          boolean_eq_true mem st, allAbs mem st, boolean_eq_true mem st]
        · intro hall
          specialize hall a ha
          rw [impApp mem st (hz' a ha) hb,boolean_eq_true mem st] at hall
          exact hall h
        · exact fun a ha => impMem mem st (hz' a ha) hb
    · exact fun b hb => impMem mem st (allMem mem st (fun a ha => impMem mem st (hz' a ha) hb)) hb
  have hOr : is_or_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) := by
    obtain ⟨v,e⟩ := val (mlit "\\/") OrDef (by simp [mk_bool_ctxt])
      (by simp [OrDef, p, q, r, FAr, objForall, objImplies, VFREE_IN] <;> grind) B₀ hb
    simp only [OrDef, p, q, r, FAr, objForall, objImplies,
      termsem0, typeof, codFun, substFun, subB, extFun, extBool, UPDATE,
      Prod.mk.injEq, eq_self, and_true, if_true] at e
    refine e.trans ?_
    have hrp : mlit "r" ≠ mlit "p" := by intro h; cases h
    have hrq : mlit "r" ≠ mlit "q" := by intro h; cases h
    simp only [hrp,hrq,hqp,if_false,hi,hAll]
    apply binCong mem st
    intro a b ha hb
    rw [allAbs mem st]
    · apply congrArg (boolean mem)
      apply propext
      have eval (u) (hu : mem u (two mem)) := impApp mem st (impMem mem st ha hu)
        (impMem mem st (impMem mem st hb hu) hu)
      constructor
      · intro h
        have hf := inFalse mem st
        specialize h _ hf
        rw [eval _ hf,boolean_eq_true mem st,impApp mem st (impMem mem st hb hf) hf,
          boolean_eq_true mem st,impApp mem st ha hf,boolean_eq_true mem st,
          impApp mem st hb hf,boolean_eq_true mem st] at h
        exact Classical.or_iff_not_imp_left.mpr fun na =>
          Classical.byContradiction fun nb => true_neq_false mem st
            (h (fun x => (na x).elim) (fun x => (nb x).elim)).symm
      · intro h u hu
        rw [eval _ hu,boolean_eq_true mem st,impApp mem st (impMem mem st hb hu) hu,
          boolean_eq_true mem st,impApp mem st ha hu,boolean_eq_true mem st,
          impApp mem st hb hu,boolean_eq_true mem st]
        exact fun f g => h.elim f g
    · exact fun u hu => impMem mem st (impMem mem st ha hu)
        (impMem mem st (impMem mem st hb hu) hu)
  have hFalse : is_false_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) := by
    obtain ⟨v,e⟩ := val (mlit "F") FalseDef (by simp [mk_bool_ctxt])
      (by simp [FalseDef, p, FAp, objForall, VFREE_IN] <;> grind) B₀ hb
    simp only [FalseDef, p, FAp, objForall,
      termsem0, typeof, codFun, substFun, subB, extBool, UPDATE,
      eq_self, if_true] at e
    refine e.trans ?_
    rw [hAll,allAbs mem st (fun _ h => h)]
    have h : ¬ ∀ a, mem a (two mem) → a = setSpec.true mem :=
      fun e => true_neq_false mem st (e _ (inFalse mem st)).symm
    simp [boolean,h]
  have hNot : is_not_interpretation mem
      (ext_term_frag_builtins mem (ext_type_frag_builtins mem d) g) := by
    obtain ⟨v,e⟩ := val (mlit "~") NotDef (by simp [mk_bool_ctxt])
      (by simp [NotDef, p, objFalse, objImplies, VFREE_IN] <;> grind) B₀ hb
    simp only [NotDef, p, objFalse, objImplies,
      termsem0, typeof, codFun, substFun, subB, extBool, UPDATE,
      eq_self, if_true] at e
    refine e.trans ?_
    unfold is_false_interpretation is_false_interpretation0 at hFalse
    rw [hi,hFalse]
    apply absCong mem st (fun _ _ => boolean_in_boolset mem st _)
    intro a ha
    rw [impApp mem st ha (inFalse mem st)]
    simp [Ne.symm (true_neq_false mem st)]
  exact ⟨is_std_interpretation_total_fragment mem s d g,hTrue,hAnd,hImplies,
    hForall,hExists,hOr,hFalse,hNot⟩

end Aux.M14PartD

namespace overloading_holBool
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics overloading_holBoolSyntax
variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: is_set_theory ^mem ⇒
    ∀ctxt δ γ. theory_ok (thyof (mk_bool_ctxt ctxt)) ∧
             models δ γ (thyof (mk_bool_ctxt ctxt)) ⇒
             is_bool_interpretation_ext (sigof(mk_bool_ctxt ctxt)) δ γ -/
theorem bool_has_bool_interpretation :
  is_set_theory mem → ∀ ctxt δ γ,
    theory_ok (thyof (mk_bool_ctxt ctxt)) ∧ models mem δ γ (thyof (mk_bool_ctxt ctxt)) →
    is_bool_interpretation_ext mem (ctxt_sigof (mk_bool_ctxt ctxt)) δ γ := by
  rintro st c d g ⟨ok,m⟩
  exact Aux.M14PartD.boolModel mem st ok (fun _ h => ⟨h,rfl⟩) (fun _ h => ⟨h,rfl⟩)
    (fun _ h => h) m

/- HOL4: bool_ops_not_overloadable (mk_bool_ctxt ctxt) <=> bool_ops_not_overloadable ctxt -/
theorem bool_ops_not_overloadable_mk_bool_ctxt :
  ∀ ctxt, bool_ops_not_overloadable (mk_bool_ctxt ctxt) ↔ bool_ops_not_overloadable ctxt := by
  intro c
  simp [mk_bool_ctxt, bool_ops_not_overloadable, overloadable_in, ConstDef]

/- HOL4: overloadable_in name (ctxt ++ ctxt')
  = (overloadable_in name ctxt ∨ overloadable_in name ctxt') -/
theorem overloadable_in_APPEND :
  ∀ name ctxt ctxt', overloadable_in name (ctxt ++ ctxt') ↔
    overloadable_in name ctxt ∨ overloadable_in name ctxt' := by
  intro n a b
  simp only [overloadable_in, List.mem_append, exists_or, and_or_left]

/- HOL4: (ConstDef name def)::ctxt extends []
  ⇒ ~overloadable_in name ctxt -/
end overloading_holBool

namespace Aux.M14PartD
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics overloading_holSemanticsExtra

theorem distinctSplit (a b : List mlstring) (h : ALL_DISTINCT (a ++ b)) :
    ALL_DISTINCT b ∧ ∀ n, n ∈ a → n ∉ b := by
  induction a with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    rw [List.cons_append, ALL_DISTINCT] at h
    obtain ⟨u,v⟩ := ih h.2
    refine ⟨u, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl|hn
    · exact fun e => h.1 (List.mem_append_right _ e)
    · exact v _ hn

theorem updName {n : mlstring} {c : List update} {u : update}
    (h : u ∈ c) (k : n ∈ (consts_of_upd u).map Prod.fst) :
    n ∈ MAP Prod.fst (const_list c) := by
  induction c with
  | nil => contradiction
  | cons a c ih =>
    simp only [const_list, MAP, List.map_cons, FLAT, List.map_append, List.mem_append]
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl k
    · exact Or.inr (ih h)

theorem noOver {c : List update} {n : mlstring} {r : term}
    (e : «extends» c []) (m : ConstDef n r ∈ c) : ¬ overloadable_in n c := by
  rintro ⟨_,t,k⟩
  have h := (extends_ALL_DISTINCT _ _ e).2 (by trivial)
  clear e
  induction c with
  | nil => contradiction
  | cons a c ih =>
    simp only [const_list, MAP, List.map_cons, FLAT, List.map_append] at h
    obtain ⟨d,f⟩ := distinctSplit _ _ h
    rcases List.mem_cons.mp m with rfl|hm <;> rcases List.mem_cons.mp k with e|k
    · contradiction
    · exact f n (by simp [consts_of_upd]) (updName k (by simp [consts_of_upd]))
    · subst a; exact f n (by simp [consts_of_upd]) (updName hm (by simp [consts_of_upd]))
    · exact ih hm k d

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem semBool {d : Delta U} {g v : valuation U} {s : sig} {σ : SigmaTy} {p : term}
    (st : is_set_theory mem) (i : is_frag_interpretation mem (total_fragment s) d g)
    (w : valuates_frag mem (total_fragment s) d v σ)
    (a : ∀ t, tyvars (σ t) = []) (b : ∀ t, type_ok (tysof s) (σ t))
    (o : term_ok s p) (t : typeof p = overloading_holSyntax.Bool) :
    mem (termsem_ext mem d g v σ p) (two mem) := by
  have h := termsem_in_type_ext2 mem _ d g v σ p s
    ⟨st,total_fragment_is_fragment s,i,terms_of_frag_uninst_term_ok s σ p ⟨o,a,b⟩,
      fun x y hy => w x y (ground_types_builtin_closure _ s
        ⟨ground_TYPE_SUBSTf σ _ a,type_ok_TYPE_SUBSTf _ _ _
          ⟨by simpa only [term_ok] using term_ok_VFREE_IN _ _ _ ⟨hy,o⟩,b⟩⟩)⟩
  rw [t, show TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl, extBool] at h
  exact h

end Aux.M14PartD

namespace overloading_holBool
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec
open overloading_holSemantics overloading_holBoolSyntax Aux.M14PartD
variable {U : Type} [Nonempty U] (mem : U → U → Prop)

theorem ConstDef_extends_not_overloadable :
  ∀ name rhs ctxt, «extends» (ConstDef name rhs :: ctxt) [] → ¬ overloadable_in name ctxt := by
  intro n r c h k
  exact noOver h (r := r) (by simp) ⟨k.1,k.2.imp fun _ m => List.mem_cons_of_mem _ m⟩

/- HOL4: ctxt' ++ (ConstDef name def)::ctxt extends []
  ⇒ ~overloadable_in name (ctxt' ++ (ConstDef name def)::ctxt) -/
theorem ConstDef_extends_not_overloadable' :
  ∀ (ctxt' : List update) name rhs ctxt, «extends» (ctxt' ++ (ConstDef name rhs :: ctxt)) [] →
    ¬ overloadable_in name (ctxt' ++ (ConstDef name rhs :: ctxt)) := by
  intro a n r c h
  exact noOver h (r := r) (by simp)

/- HOL4: !ctxt' ctxt. ctxt' ++ (mk_bool_ctxt ctxt) extends []
  ⇒ bool_ops_not_overloadable (ctxt' ++ mk_bool_ctxt ctxt) -/
theorem mk_bool_ctxt_extends_bool_ops_not_overloadable :
  ∀ (ctxt' : List update) ctxt, «extends» (ctxt' ++ mk_bool_ctxt ctxt) [] →
    bool_ops_not_overloadable (ctxt' ++ mk_bool_ctxt ctxt) := by
  intro a c h
  refine ⟨noOver h (r := TrueDef) (by simp [mk_bool_ctxt]),
    noOver h (r := FalseDef) (by simp [mk_bool_ctxt]),
    noOver h (r := ImpliesDef) (by simp [mk_bool_ctxt]),
    noOver h (r := AndDef) (by simp [mk_bool_ctxt]),
    noOver h (r := OrDef) (by simp [mk_bool_ctxt]),
    noOver h (r := NotDef) (by simp [mk_bool_ctxt]),
    noOver h (r := ForallDef) (by simp [mk_bool_ctxt]),
    noOver h (r := ExistsDef) (by simp [mk_bool_ctxt]),
    fun e => e.1 rfl⟩

/- HOL4: is_set_theory ^mem ∧
    theory_ok (thyof (mk_bool_ctxt ctxt)) ∧
    tysof(mk_bool_ctxt ctxt) ⊑ tyenv ∧ tmsof(mk_bool_ctxt ctxt) ⊑ tmenv ∧ axsof(mk_bool_ctxt ctxt) ⊆ axs ∧
    models δ γ ((tyenv,tmenv),axs) ⇒
    is_bool_interpretation_ext (tyenv,tmenv) δ γ -/
theorem extends_is_bool_interpretation :
  ∀ ctxt tyenv tmenv axs δ γ, is_set_theory mem ∧ theory_ok (thyof (mk_bool_ctxt ctxt)) ∧
    SUBMAP (ctxt_tysof (mk_bool_ctxt ctxt)) tyenv ∧ SUBMAP (ctxt_tmsof (mk_bool_ctxt ctxt)) tmenv ∧
    SUBSET (ctxt_axsof (mk_bool_ctxt ctxt)) axs ∧ models mem δ γ ((tyenv,tmenv),axs) →
    is_bool_interpretation_ext mem (tyenv,tmenv) δ γ := by
  rintro c ty tm ax d g ⟨st,ok,t,u,h,m⟩
  exact Aux.M14PartD.boolModel mem st ok t u h m

/- HOL4: is_set_theory ^mem ⇒
  ∀δ γ sigma v s p1 p2.
    is_frag_interpretation (total_fragment s) δ γ ∧
    valuates_frag(total_fragment s) δ v sigma ∧
    (∀ty. tyvars (sigma ty) = []) ∧
    (∀ty. type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ term_ok s p2 ∧
    typeof p1 = Bool ∧ typeof p2 = Bool ∧
    is_implies_sig (tmsof s) ∧
    is_implies_interpretation(ext_term_frag_builtins (ext_type_frag_builtins δ) γ) ⇒
    termsem_ext δ γ v sigma (Implies p1 p2) =
    Boolean (termsem_ext δ γ v sigma p1 = True ⇒
             termsem_ext δ γ v sigma p2 = True) -/
theorem termsem_implies :
  is_set_theory mem → ∀ δ γ sigma (v : valuation U) s p1 p2,
    is_frag_interpretation mem (total_fragment s) δ γ ∧
    valuates_frag mem (total_fragment s) δ v sigma ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ term_ok s p2 ∧
    typeof p1 = overloading_holSyntax.Bool ∧ typeof p2 = overloading_holSyntax.Bool ∧
    is_implies_sig (tmsof s) ∧
    is_implies_interpretation mem (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) →
    termsem_ext mem δ γ v sigma (objImplies p1 p2) =
      boolean mem (termsem_ext mem δ γ v sigma p1 = setSpec.true mem →
        termsem_ext mem δ γ v sigma p2 = setSpec.true mem) := by
  rintro st d g σ v s p q ⟨i,w,a,b,o,u,t,r,_,h⟩
  unfold is_implies_interpretation is_implies_interpretation0 at h
  have sb : TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl
  unfold objImplies termsem_ext termsem_ext0
  simp only [termsem0, substFun, sb]
  unfold ext_term_frag_builtins ext_type_frag_builtins at h
  rw [h]
  exact apply_boolrel mem _ st _ _ _ ⟨semBool mem st i w a b o t,semBool mem st i w a b u r,rfl⟩

/- HOL4: is_set_theory ^mem ⇒
  ∀δ γ sigma v s f y b.
    is_frag_interpretation (total_fragment s) δ γ ∧
    valuates_frag(total_fragment s) δ v sigma ∧
    (∀ty. tyvars (sigma ty) = []) ∧
    (∀ty. type_ok (tysof s) (sigma ty)) ∧
    type_ok (tysof s) y ∧ term_ok s b ∧ typeof b = Bool ∧
    is_forall_sig (tmsof s) ∧
    is_forall_interpretation (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) (ext_type_frag_builtins δ) (TYPE_SUBSTf sigma y) ⇒
    termsem_ext δ γ v sigma (Forall f y b) =
    Boolean (∀x. x <: ext_type_frag_builtins δ (TYPE_SUBSTf sigma y) ⇒
                 termsem_ext δ γ (((f,y) =+ x) v) sigma b = True) -/
theorem termsem_forall :
  is_set_theory mem → ∀ δ γ sigma (v : valuation U) s f y b,
    is_frag_interpretation mem (total_fragment s) δ γ ∧
    valuates_frag mem (total_fragment s) δ v sigma ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof s) (sigma ty)) ∧
    type_ok (tysof s) y ∧ term_ok s b ∧ typeof b = overloading_holSyntax.Bool ∧
    is_forall_sig (tmsof s) ∧
    is_forall_interpretation mem (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ)
      (ext_type_frag_builtins mem δ) (TYPE_SUBSTf sigma y) →
    termsem_ext mem δ γ v sigma (objForall f y b) =
      boolean mem (∀ x, mem x (ext_type_frag_builtins mem δ (TYPE_SUBSTf sigma y)) →
        termsem_ext mem δ γ (UPDATE (f,y) x v) sigma b = setSpec.true mem) := by
  rintro st d g σ v s n y p ⟨i,w,a,b,_,o,t,_,h⟩
  unfold is_forall_interpretation is_forall_interpretation0 at h
  have sb : TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl
  unfold objForall termsem_ext termsem_ext0
  simp only [termsem0, substFun, t, sb]
  unfold ext_term_frag_builtins ext_type_frag_builtins at h
  rw [h]
  have eb := extBool mem d
  unfold ext_type_frag_builtins at eb
  rw [eb]
  have body : ∀ z, mem z (ext_type_frag_builtins0 mem d (TYPE_SUBSTf σ y)) →
      mem (termsem_ext mem d g (UPDATE (n,y) z v) σ p) (two mem) := by
    intro z hz
    refine semBool mem st i ?_ a b o t
    intro x ty hy
    unfold UPDATE
    split
    · next e => cases Prod.mk.inj e; subst x ty; exact hz
    · exact w x ty hy
  unfold termsem_ext termsem_ext0 at body
  rw [apply_abstract mem st _ _ _ _ ⟨abstract_in_funspace mem st _ _ _ body,boolean_in_boolset mem st _⟩]
  apply congrArg (boolean mem)
  apply propext
  constructor <;> intro h z hz <;> specialize h z hz
  · unfold holds at h
    rw [apply_abstract mem st _ _ _ _ ⟨hz,body z hz⟩] at h
    exact h
  · unfold holds
    rw [apply_abstract mem st _ _ _ _ ⟨hz,body z hz⟩]
    exact h

/- HOL4: is_set_theory ^mem ⇒
  ∀δ γ sigma v s f y b.
    is_frag_interpretation (total_fragment s) δ γ ∧
    valuates_frag(total_fragment s) δ v sigma ∧
    (∀ty. tyvars (sigma ty) = []) ∧
    (∀ty. type_ok (tysof s) (sigma ty)) ∧
    type_ok (tysof s) y ∧ term_ok s b ∧ typeof b = Bool ∧
    is_forall_sig (tmsof s) ∧
    is_exists_interpretation (ext_term_frag_builtins (ext_type_frag_builtins δ) γ) (ext_type_frag_builtins δ) (TYPE_SUBSTf sigma y) ⇒
    termsem_ext δ γ v sigma (Exists f y b) =
    Boolean (∃x. x <: ext_type_frag_builtins δ (TYPE_SUBSTf sigma y) /\
                 termsem_ext δ γ (((f,y) =+ x) v) sigma b = True) -/
theorem termsem_exists :
  is_set_theory mem → ∀ δ γ sigma (v : valuation U) s f y b,
    is_frag_interpretation mem (total_fragment s) δ γ ∧
    valuates_frag mem (total_fragment s) δ v sigma ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof s) (sigma ty)) ∧
    type_ok (tysof s) y ∧ term_ok s b ∧ typeof b = overloading_holSyntax.Bool ∧
    is_forall_sig (tmsof s) ∧
    is_exists_interpretation mem (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ)
      (ext_type_frag_builtins mem δ) (TYPE_SUBSTf sigma y) →
    termsem_ext mem δ γ v sigma (objExists f y b) =
      boolean mem (∃ x, mem x (ext_type_frag_builtins mem δ (TYPE_SUBSTf sigma y)) ∧
        termsem_ext mem δ γ (UPDATE (f,y) x v) sigma b = setSpec.true mem) := by
  rintro st d g σ v s n y p ⟨i,w,a,b,_,o,t,_,h⟩
  unfold is_exists_interpretation is_exists_interpretation0 at h
  have sb : TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl
  unfold objExists termsem_ext termsem_ext0
  simp only [termsem0, substFun, t, sb]
  unfold ext_term_frag_builtins ext_type_frag_builtins at h
  rw [h]
  have eb := extBool mem d
  unfold ext_type_frag_builtins at eb
  rw [eb]
  have body : ∀ z, mem z (ext_type_frag_builtins0 mem d (TYPE_SUBSTf σ y)) →
      mem (termsem_ext mem d g (UPDATE (n,y) z v) σ p) (two mem) := by
    intro z hz
    refine semBool mem st i ?_ a b o t
    intro x ty hy
    unfold UPDATE
    split
    · next e => cases Prod.mk.inj e; subst x ty; exact hz
    · exact w x ty hy
  unfold termsem_ext termsem_ext0 at body
  rw [apply_abstract mem st _ _ _ _ ⟨abstract_in_funspace mem st _ _ _ body,boolean_in_boolset mem st _⟩]
  apply congrArg (boolean mem)
  apply propext
  constructor <;> rintro ⟨z,hz,h⟩ <;> refine ⟨z,hz,?_⟩
  · unfold holds at h
    rw [apply_abstract mem st _ _ _ _ ⟨hz,body z hz⟩] at h
    exact h
  · unfold holds
    rw [apply_abstract mem st _ _ _ _ ⟨hz,body z hz⟩]
    exact h

/- HOL4: is_set_theory ^mem ⇒
  ∀δ γ sigma v s p1 p2.
    is_frag_interpretation (total_fragment s) δ γ ∧
    valuates_frag(total_fragment s) δ v sigma ∧
    (∀ty. tyvars (sigma ty) = []) ∧
    (∀ty. type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ term_ok s p2 ∧
    typeof p1 = Bool ∧ typeof p2 = Bool ∧
    is_and_sig (tmsof s) ∧
    is_and_interpretation(ext_term_frag_builtins (ext_type_frag_builtins δ) γ) ⇒
    termsem_ext δ γ v sigma (And p1 p2) =
    Boolean (termsem_ext δ γ v sigma p1 = True /\
             termsem_ext δ γ v sigma p2 = True) -/
theorem termsem_and :
  is_set_theory mem → ∀ δ γ sigma (v : valuation U) s p1 p2,
    is_frag_interpretation mem (total_fragment s) δ γ ∧
    valuates_frag mem (total_fragment s) δ v sigma ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ term_ok s p2 ∧
    typeof p1 = overloading_holSyntax.Bool ∧ typeof p2 = overloading_holSyntax.Bool ∧
    is_and_sig (tmsof s) ∧
    is_and_interpretation mem (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) →
    termsem_ext mem δ γ v sigma (objAnd p1 p2) =
      boolean mem (termsem_ext mem δ γ v sigma p1 = setSpec.true mem ∧
        termsem_ext mem δ γ v sigma p2 = setSpec.true mem) := by
  rintro st d g σ v s p q ⟨i,w,a,b,o,u,t,r,_,h⟩
  unfold is_and_interpretation is_and_interpretation0 at h
  have sb : TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl
  unfold objAnd termsem_ext termsem_ext0
  simp only [termsem0, substFun, sb]
  unfold ext_term_frag_builtins ext_type_frag_builtins at h
  rw [h]
  exact apply_boolrel mem _ st _ _ _ ⟨semBool mem st i w a b o t,semBool mem st i w a b u r,rfl⟩

/- HOL4: is_set_theory ^mem ⇒
  ∀δ γ sigma v s p1 p2.
    is_frag_interpretation (total_fragment s) δ γ ∧
    valuates_frag(total_fragment s) δ v sigma ∧
    (∀ty. tyvars (sigma ty) = []) ∧
    (∀ty. type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ term_ok s p2 ∧
    typeof p1 = Bool ∧ typeof p2 = Bool ∧
    is_or_sig (tmsof s) ∧
    is_or_interpretation(ext_term_frag_builtins (ext_type_frag_builtins δ) γ) ⇒
    termsem_ext δ γ v sigma (Or p1 p2) =
    Boolean (termsem_ext δ γ v sigma p1 = True \/
             termsem_ext δ γ v sigma p2 = True) -/
theorem termsem_or :
  is_set_theory mem → ∀ δ γ sigma (v : valuation U) s p1 p2,
    is_frag_interpretation mem (total_fragment s) δ γ ∧
    valuates_frag mem (total_fragment s) δ v sigma ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ term_ok s p2 ∧
    typeof p1 = overloading_holSyntax.Bool ∧ typeof p2 = overloading_holSyntax.Bool ∧
    is_or_sig (tmsof s) ∧
    is_or_interpretation mem (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) →
    termsem_ext mem δ γ v sigma (objOr p1 p2) =
      boolean mem (termsem_ext mem δ γ v sigma p1 = setSpec.true mem ∨
        termsem_ext mem δ γ v sigma p2 = setSpec.true mem) := by
  rintro st d g σ v s p q ⟨i,w,a,b,o,u,t,r,_,h⟩
  unfold is_or_interpretation is_or_interpretation0 at h
  have sb : TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl
  unfold objOr termsem_ext termsem_ext0
  simp only [termsem0, substFun, sb]
  unfold ext_term_frag_builtins ext_type_frag_builtins at h
  rw [h]
  exact apply_boolrel mem _ st _ _ _ ⟨semBool mem st i w a b o t,semBool mem st i w a b u r,rfl⟩

/- HOL4: is_set_theory ^mem ⇒
  ∀δ γ sigma v s p1 p2.
    is_frag_interpretation (total_fragment s) δ γ ∧
    valuates_frag(total_fragment s) δ v sigma ∧
    (∀ty. tyvars (sigma ty) = []) ∧
    (∀ty. type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧
    typeof p1 = Bool ∧
    is_not_sig (tmsof s) ∧
    is_not_interpretation(ext_term_frag_builtins (ext_type_frag_builtins δ) γ) ⇒
    termsem_ext δ γ v sigma (Not p1) =
    Boolean (termsem_ext δ γ v sigma p1 ≠ True) -/
theorem termsem_not {α : Type} [Nonempty α] :
  is_set_theory mem → ∀ δ γ sigma (v : valuation U) s p1 (p2 : α),
    is_frag_interpretation mem (total_fragment s) δ γ ∧
    valuates_frag mem (total_fragment s) δ v sigma ∧
    (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (tysof s) (sigma ty)) ∧
    term_ok s p1 ∧ typeof p1 = overloading_holSyntax.Bool ∧
    is_not_sig (tmsof s) ∧
    is_not_interpretation mem (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ) →
    termsem_ext mem δ γ v sigma (objNot p1) =
      boolean mem (termsem_ext mem δ γ v sigma p1 ≠ setSpec.true mem) := by
  rintro st d g σ v s p _ ⟨i,w,a,b,o,t,_,h⟩
  unfold is_not_interpretation is_not_interpretation0 at h
  have sb : TYPE_SUBSTf σ overloading_holSyntax.Bool = overloading_holSyntax.Bool := by
    rw [overloading_holSyntax.Bool, TYPE_SUBSTf]; rfl
  unfold objNot termsem_ext termsem_ext0
  simp only [termsem0, substFun, sb]
  unfold ext_term_frag_builtins ext_type_frag_builtins at h
  rw [h]
  exact apply_abstract mem st _ _ _ _ ⟨semBool mem st i w a b o t,boolean_in_boolset mem st _⟩

end overloading_holBool
