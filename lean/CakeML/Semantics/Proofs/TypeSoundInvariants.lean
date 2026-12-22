/-
  Translation of CakeML `semantics/proofs/typeSoundInvariantsScript.sml` (milestone 1). Everything of HOL4 theory `typeSoundInvariants` is in namespace
  `typeSoundInvariants`. Ancestors: ast namespace semanticPrimitives typeSystem namespaceProps.
  Notes on the inductive relation `type_v` (see the comment above it): Lean does not accept a
  recursive occurrence of `type_v` as an argument of the HOL4 functions `LIST_REL`, `EVERY` or
  `nsAll2`. These hypotheses are written in an equivalent unfolded form.
  `weak_decls_only_mods`, `consistent_decls` and `decls_ok` are inside a comment in the HOL4
  source and are not HOL4 constants; not translated.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.NamespaceProps
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace typeSoundInvariants
open HOL ast «namespace» semanticPrimitives typeSystem namespaceProps mlstring

/- HOL4: Datatype:
 store_t =
 | Ref_t t
 | W8array_t
 | Varray_t t -/
inductive store_t where
  | Ref_t : t → store_t
  | W8array_t : store_t
  | Varray_t : t → store_t
  deriving Inhabited

export store_t (Ref_t W8array_t Varray_t)

/- HOL4: Type tenv_store = ``:(num, store_t) fmap`` -/
abbrev tenv_store : Type := fmap Nat store_t

/- HOL4: Definition tenv_abbrev_ok_def:
  tenv_abbrev_ok tenvT ⇔ nsAll (\id (tvs,t). check_freevars 0 tvs t) tenvT -/
def tenv_abbrev_ok {m n : Type} (tenvT : «namespace» m n (List mlstring × t)) : Prop :=
  nsAll (fun _ (tvs, ty) => check_freevars 0 tvs ty) tenvT

/- HOL4: Definition tenv_ctor_ok_def:
  tenv_ctor_ok tenvC ⇔ nsAll (\id (tvs,ts,tn). EVERY (check_freevars 0 tvs) ts) tenvC -/
def tenv_ctor_ok {m n α : Type} (tenvC : «namespace» m n (List mlstring × List t × α)) : Prop :=
  nsAll (fun _ (tvs, ts, _tn) => EVERY (check_freevars 0 tvs) ts) tenvC

/- HOL4: Definition tenv_val_ok_def:
  tenv_val_ok tenvV ⇔ nsAll (\id (tvs,t). check_freevars tvs [] t) tenvV -/
def tenv_val_ok {m n : Type} (tenvV : «namespace» m n (Nat × t)) : Prop :=
  nsAll (fun _ (tvs, ty) => check_freevars tvs [] ty) tenvV

/- HOL4: Definition tenv_ok_def:
  tenv_ok tenv ⇔
    tenv_val_ok tenv.v ∧
    tenv_ctor_ok tenv.c ∧
    tenv_abbrev_ok tenv.t -/
def tenv_ok (tenv : type_env) : Prop :=
  tenv_val_ok tenv.v ∧ tenv_ctor_ok tenv.c ∧ tenv_abbrev_ok tenv.t

/- HOL4: Definition tenv_val_exp_ok_def:
  (tenv_val_exp_ok Empty ⇔ T) ∧
  (tenv_val_exp_ok (Bind_tvar n tenv) ⇔ tenv_val_exp_ok tenv) ∧
  (tenv_val_exp_ok (Bind_name x tvs t tenv) ⇔
    check_freevars (tvs + num_tvs tenv) [] t ∧
    tenv_val_exp_ok tenv) -/
def tenv_val_exp_ok : tenv_val_exp → Prop
  | .Empty => True
  | Bind_tvar _ tenv => tenv_val_exp_ok tenv
  | Bind_name _ tvs ty tenv => check_freevars (tvs + num_tvs tenv) [] ty ∧ tenv_val_exp_ok tenv

/- HOL4: Type ctMap = ``:(stamp, (tvarN list # t list # type_ident)) fmap`` -/
abbrev ctMap : Type := fmap stamp (List tvarN × List t × type_ident)

/- HOL4: Definition datatype_signature_def:
  datatype_signature (ctMap:ctMap) ti =
    {entry | ?cn n pos tvs ts.
      entry = (cn,n,pos,tvs,ts) /\
      FLOOKUP ctMap (TypeStamp cn n pos) = SOME (tvs,ts,ti)} -/
def datatype_signature (cm : ctMap) (ti : type_ident) : set (conN × Nat × Nat × List tvarN × List t) :=
  fun entry => ∃ cn n pos tvs ts, entry = (cn, n, pos, tvs, ts) ∧
    FLOOKUP cm (TypeStamp cn n pos) = some (tvs, ts, ti)

/- HOL4: Definition preserves_datatype_signatures_def:
  preserves_datatype_signatures tids (ctMap:ctMap) ctMap' <=>
    !ti. ti NOTIN tids ==>
      datatype_signature ctMap' ti = datatype_signature ctMap ti -/
def preserves_datatype_signatures (tids : set type_ident) (cm cm' : ctMap) : Prop :=
  ∀ ti, ¬ IN ti tids → datatype_signature cm' ti = datatype_signature cm ti

/- HOL4: Theorem datatype_signature_member:
  (cn,n,pos,tvs,ts) IN datatype_signature ctMap ti <=>
  FLOOKUP ctMap (TypeStamp cn n pos) = SOME (tvs,ts,ti) -/
theorem datatype_signature_member :
    ∀ (cn : conN) (n pos : Nat) (tvs : List tvarN) (ts : List t) (cm : ctMap) (ti : type_ident),
      IN (cn, n, pos, tvs, ts) (datatype_signature cm ti) ↔
        FLOOKUP cm (TypeStamp cn n pos) = some (tvs, ts, ti) := by
  intro cn n pos tvs ts cm ti
  constructor
  · rintro ⟨cn', n', pos', tvs', ts', he, hl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hl
  · intro hl; exact ⟨cn, n, pos, tvs, ts, rfl, hl⟩

theorem _root_.Aux.PD_SUBMAP_FLOOKUP {α β : Type} [Nonempty β] {f g : fmap α β} (h : SUBMAP f g)
    {x : α} {y : β} (hx : FLOOKUP f x = some y) : FLOOKUP g x = some y := by
  unfold FLOOKUP at hx ⊢
  have hd : FDOM f x := by show (f.look x).isSome = true; rw [hx]; rfl
  obtain ⟨hd2, he⟩ := h x hd
  unfold FAPPLY at he
  rw [hx] at he
  cases hg : g.look x with
  | none => unfold FDOM at hd2; rw [hg] at hd2; exact absurd hd2 (by simp)
  | some z => rw [hg] at he; simp only at he; rw [he]

theorem _root_.Aux.PD_FUNION_FLOOKUP {α β : Type} (f g : fmap α β) (x : α) :
    FLOOKUP (FUNION f g) x = (match FLOOKUP f x with | some y => some y | none => FLOOKUP g x) := rfl

theorem _root_.Aux.PD_FUPDATE_FLOOKUP {α β : Type} (f : fmap α β) (p : α × β) (x : α) :
    FLOOKUP (FUPDATE f p) x = if x = p.1 then some p.2 else FLOOKUP f x := rfl

theorem _root_.Aux.PD_sig_ext (cm cm' : ctMap) (ti : type_ident)
    (h : ∀ cn n pos tvs ts, FLOOKUP cm (TypeStamp cn n pos) = some (tvs, ts, ti) ↔
      FLOOKUP cm' (TypeStamp cn n pos) = some (tvs, ts, ti)) :
    datatype_signature cm ti = datatype_signature cm' ti := by
  funext e
  apply propext
  constructor
  · rintro ⟨cn, n, pos, tvs, ts, rfl, hl⟩; exact ⟨cn, n, pos, tvs, ts, rfl, (h _ _ _ _ _).1 hl⟩
  · rintro ⟨cn, n, pos, tvs, ts, rfl, hl⟩; exact ⟨cn, n, pos, tvs, ts, rfl, (h _ _ _ _ _).2 hl⟩

/- HOL4: Theorem preserves_datatype_signatures_refl:
  preserves_datatype_signatures tids ctMap ctMap -/
theorem preserves_datatype_signatures_refl :
    ∀ (tids : set type_ident) (cm : ctMap), preserves_datatype_signatures tids cm cm := by
  intro tids cm ti _; rfl

/- HOL4: Theorem preserves_datatype_signatures_mono:
  preserves_datatype_signatures tids ctMap ctMap' /\ tids SUBSET tids' ==>
  preserves_datatype_signatures tids' ctMap ctMap' -/
theorem preserves_datatype_signatures_mono :
    ∀ (tids tids' : set type_ident) (cm cm' : ctMap),
      preserves_datatype_signatures tids cm cm' ∧ SUBSET tids tids' →
        preserves_datatype_signatures tids' cm cm' := by
  intro tids tids' cm cm' ⟨h, hs⟩ ti hti
  exact h ti (fun h' => hti (hs ti h'))

/- HOL4: Theorem preserves_datatype_signatures_trans:
  preserves_datatype_signatures tids ctMap ctMap' /\
  preserves_datatype_signatures tids' ctMap' ctMap'' ==>
  preserves_datatype_signatures (tids UNION tids') ctMap ctMap'' -/
theorem preserves_datatype_signatures_trans :
    ∀ (tids tids' : set type_ident) (cm cm' cm'' : ctMap),
      preserves_datatype_signatures tids cm cm' ∧ preserves_datatype_signatures tids' cm' cm'' →
        preserves_datatype_signatures (UNION tids tids') cm cm'' := by
  intro tids tids' cm cm' cm'' ⟨h1, h2⟩ ti hti
  rw [h2 ti (fun h => hti (Or.inr h)), h1 ti (fun h => hti (Or.inl h))]

/- HOL4: Theorem preserves_datatype_signatures_fresh:
  ctMap SUBMAP ctMap' /\
  (!cn n pos tvs ts ti.
    FLOOKUP ctMap' (TypeStamp cn n pos) = SOME (tvs,ts,ti) /\
    FLOOKUP ctMap (TypeStamp cn n pos) = NONE ==> ti IN tids) ==>
  preserves_datatype_signatures tids ctMap ctMap' -/
theorem preserves_datatype_signatures_fresh :
    ∀ (tids : set type_ident) (cm cm' : ctMap),
      SUBMAP cm cm' ∧
      (∀ cn n pos tvs ts ti,
        FLOOKUP cm' (TypeStamp cn n pos) = some (tvs, ts, ti) ∧
        FLOOKUP cm (TypeStamp cn n pos) = none → IN ti tids) →
        preserves_datatype_signatures tids cm cm' := by
  intro tids cm cm' ⟨hsub, hnew⟩ ti hti
  apply Aux.PD_sig_ext
  intro cn n pos tvs ts
  constructor
  · intro hl
    cases hc : FLOOKUP cm (TypeStamp cn n pos) with
    | none => exact absurd (hnew cn n pos tvs ts ti ⟨hl, hc⟩) hti
    | some w =>
      have := Aux.PD_SUBMAP_FLOOKUP hsub hc
      rw [hl] at this
      rw [this]
  · intro hl; exact Aux.PD_SUBMAP_FLOOKUP hsub hl

/- HOL4: Theorem preserves_datatype_signatures_funion:
  ctMap SUBMAP (FUNION added ctMap) /\
  (!cn n pos tvs ts ti.
    FLOOKUP added (TypeStamp cn n pos) = SOME (tvs,ts,ti) ==> ti IN tids) ==>
  preserves_datatype_signatures tids ctMap (FUNION added ctMap) -/
theorem preserves_datatype_signatures_funion :
    ∀ (tids : set type_ident) (cm added : ctMap),
      SUBMAP cm (FUNION added cm) ∧
      (∀ cn n pos tvs ts ti, FLOOKUP added (TypeStamp cn n pos) = some (tvs, ts, ti) → IN ti tids) →
        preserves_datatype_signatures tids cm (FUNION added cm) := by
  intro tids cm added ⟨hsub, hadd⟩
  apply preserves_datatype_signatures_fresh
  refine ⟨hsub, ?_⟩
  intro cn n pos tvs ts ti ⟨h1, h2⟩
  rw [Aux.PD_FUNION_FLOOKUP] at h1
  cases ha : FLOOKUP added (TypeStamp cn n pos) with
  | none => rw [ha] at h1; simp only at h1; rw [h2] at h1; exact absurd h1 (by simp)
  | some w =>
    rw [ha] at h1; simp only at h1
    rw [h1] at ha
    exact hadd cn n pos tvs ts ti ha

/- HOL4: Theorem preserves_datatype_signatures_exn:
  preserves_datatype_signatures tids ctMap (ctMap |+ (ExnStamp n,entry)) -/
theorem preserves_datatype_signatures_exn :
    ∀ (tids : set type_ident) (cm : ctMap) (n : Nat) (entry : List tvarN × List t × type_ident),
      preserves_datatype_signatures tids cm (FUPDATE cm (ExnStamp n, entry)) := by
  intro tids cm n entry ti _
  apply Aux.PD_sig_ext
  intro cn n' pos tvs ts
  rw [Aux.PD_FUPDATE_FLOOKUP, if_neg (by simp)]

/- HOL4: Theorem datatype_signature_empty:
  datatype_signature ctMap ti = EMPTY <=>
  !cn n pos tvs ts. FLOOKUP ctMap (TypeStamp cn n pos) <> SOME (tvs,ts,ti) -/
theorem datatype_signature_empty :
    ∀ (cm : ctMap) (ti : type_ident),
      datatype_signature cm ti = EMPTY ↔
        ∀ cn n pos tvs ts, FLOOKUP cm (TypeStamp cn n pos) ≠ some (tvs, ts, ti) := by
  intro cm ti
  constructor
  · intro h cn n pos tvs ts hl
    have : datatype_signature cm ti (cn, n, pos, tvs, ts) := ⟨cn, n, pos, tvs, ts, rfl, hl⟩
    rw [h] at this
    exact this
  · intro h
    funext e
    apply propext
    constructor
    · rintro ⟨cn, n, pos, tvs, ts, rfl, hl⟩; exact h cn n pos tvs ts hl
    · intro he; exact False.elim he

/- HOL4: Theorem datatype_signature_funion_new:
  datatype_signature ctMap ti = EMPTY ==>
  datatype_signature (FUNION added ctMap) ti = datatype_signature added ti -/
theorem datatype_signature_funion_new :
    ∀ (cm added : ctMap) (ti : type_ident),
      datatype_signature cm ti = EMPTY →
        datatype_signature (FUNION added cm) ti = datatype_signature added ti := by
  intro cm added ti h
  rw [datatype_signature_empty] at h
  apply Aux.PD_sig_ext
  intro cn n pos tvs ts
  rw [Aux.PD_FUNION_FLOOKUP]
  cases ha : FLOOKUP added (TypeStamp cn n pos) with
  | none =>
    simp only
    constructor
    · intro hl; exact absurd hl (h cn n pos tvs ts)
    · intro hl; exact absurd hl (by simp)
  | some w => simp only

/- HOL4: Definition ctMap_ok_def:
  ctMap_ok ctMap ⇔
    FEVERY (\ (stamp,(tvs,ts, _)). EVERY (check_freevars 0 tvs) ts) ctMap ∧
    (!ex tvs ts ti. FLOOKUP ctMap (ExnStamp ex) = SOME (tvs, ts, ti) ⇒
      tvs = [] ∧ ti = Texn_num) ∧
    (!cn x pos tvs ts ti. FLOOKUP ctMap (TypeStamp cn x pos) = SOME (tvs, ts, ti) ⇒
      ~MEM ti prim_type_nums) ∧
    (!stamp1 tvs1 ts1 ti stamp2 tvs2 ts2.
      FLOOKUP ctMap stamp1 = SOME (tvs1, ts1, ti) ∧
      FLOOKUP ctMap stamp2 = SOME (tvs2, ts2, ti) ⇒
      same_type stamp1 stamp2)
  (source comments omitted) -/
def ctMap_ok (cm : ctMap) : Prop :=
  FEVERY (fun (_stamp, (tvs, ts, _)) => EVERY (check_freevars 0 tvs) ts) cm ∧
  (∀ ex tvs ts ti, FLOOKUP cm (ExnStamp ex) = some (tvs, ts, ti) → tvs = [] ∧ ti = Texn_num) ∧
  (∀ cn x pos tvs ts ti, FLOOKUP cm (TypeStamp cn x pos) = some (tvs, ts, ti) →
    ¬ MEM ti prim_type_nums) ∧
  (∀ stamp1 tvs1 ts1 ti stamp2 tvs2 ts2,
    FLOOKUP cm stamp1 = some (tvs1, ts1, ti) ∧ FLOOKUP cm stamp2 = some (tvs2, ts2, ti) →
    same_type stamp1 stamp2)

/- HOL4: Definition type_ctor_def:
  type_ctor ctMap _ (n, stamp) (tvs, ts, ti) ⇔
    FLOOKUP ctMap stamp = SOME (tvs, ts, ti) ∧
    LENGTH ts = n -/
def type_ctor {κ ι α β γ : Type} (cm : fmap κ (α × List β × γ)) : ι → Nat × κ → α × List β × γ → Prop
  | _, (n, st), (tvs, ts, ti) => FLOOKUP cm st = some (tvs, ts, ti) ∧ LENGTH ts = n

/- HOL4: Definition add_tenvE_def:
  (add_tenvE Empty tenvV = tenvV) ∧
  (add_tenvE (Bind_tvar _ tenvE) tenvV = add_tenvE tenvE tenvV) ∧
  (add_tenvE (Bind_name x tvs t tenvE) tenvV = nsBind x (tvs,t) (add_tenvE tenvE tenvV)) -/
def add_tenvE {m : Type} : tenv_val_exp → «namespace» m mlstring (Nat × t) → «namespace» m mlstring (Nat × t)
  | .Empty, tenvV => tenvV
  | Bind_tvar _ tenvE, tenvV => add_tenvE tenvE tenvV
  | Bind_name x tvs ty tenvE, tenvV => nsBind x (tvs, ty) (add_tenvE tenvE tenvV)

/- HOL4: Inductive type_v:
  (!tvs ctMap tenvS n.
    type_v tvs ctMap tenvS (Litv (IntLit n)) Tint) ∧
  (!tvs ctMap tenvS c.
    type_v tvs ctMap tenvS (Litv (Char c)) Tchar) ∧
  (!tvs ctMap tenvS s.
    type_v tvs ctMap tenvS (Litv (StrLit s)) Tstring) ∧
  (!tvs ctMap tenvS w.
    type_v tvs ctMap tenvS (Litv (Word8 w)) Tword8) ∧
  (!tvs ctMap tenvS w.
    type_v tvs ctMap tenvS (Litv (Word64 w)) Tword64) ∧
  (!tvs ctMap tenvS w.
    type_v tvs ctMap tenvS (Litv (Float64 w)) Tdouble) ∧
  (!tvs ctMap tenvS vs tvs' stamp ts' ts ti.
    EVERY (check_freevars tvs []) ts' ∧
    LENGTH tvs' = LENGTH ts' ∧
    LIST_REL (type_v tvs ctMap tenvS)
      vs (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs', ts'))))) ts) ∧
    FLOOKUP ctMap stamp = SOME (tvs',ts,ti)
    ⇒
    type_v tvs ctMap tenvS (Conv (SOME stamp) vs) (Tapp ts' ti)) ∧
  (!tvs ctMap tenvS vs ts.
    LIST_REL (type_v tvs ctMap tenvS) vs ts
    ⇒
    type_v tvs ctMap tenvS (Conv NONE vs) (Ttup ts)) ∧
  (!tvs ctMap tenvS env tenv tenvE n e t1 t2.
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    nsAll2 (type_ctor ctMap) env.c tenv.c ∧
    nsAll2 (\i v (tvs,t). type_v tvs ctMap tenvS v t) env.v (add_tenvE tenvE tenv.v) ∧
    check_freevars tvs [] t1 ∧
    type_e tenv (Bind_name n 0 t1 (bind_tvar tvs tenvE)) e t2
    ⇒
    type_v tvs ctMap tenvS (Closure env n e) (Tfn t1 t2)) ∧
  (!tvs ctMap tenvS env funs n t tenv tenvE bindings.
    tenv_ok tenv ∧
    tenv_val_exp_ok tenvE ∧
    num_tvs tenvE = 0 ∧
    nsAll2 (type_ctor ctMap) env.c tenv.c ∧
    nsAll2 (\i v (tvs,t). type_v tvs ctMap tenvS v t) env.v (add_tenvE tenvE tenv.v) ∧
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings ∧
    ALOOKUP bindings n = SOME t ∧
    ALL_DISTINCT (MAP FST funs) ∧
    MEM n (MAP FST funs)
    ⇒
    type_v tvs ctMap tenvS (Recclosure env funs n) t) ∧
  (!tvs ctMap tenvS n t.
    check_freevars 0 [] t ∧
    FLOOKUP tenvS n = SOME (Ref_t t)
    ⇒
    type_v tvs ctMap tenvS (Loc T n) (Tref t)) ∧
  (!tvs ctMap tenvS n.
    FLOOKUP tenvS n = SOME W8array_t
    ⇒
    type_v tvs ctMap tenvS (Loc T n) Tword8array) ∧
  (!tvs ctMap tenvS n t.
    check_freevars 0 [] t ∧
    FLOOKUP tenvS n = SOME (Varray_t t)
    ⇒
    type_v tvs ctMap tenvS (Loc T n) (Tarray t)) ∧
  (!tvs ctMap tenvS vs t.
    check_freevars 0 [] t ∧
    EVERY (\v. type_v tvs ctMap tenvS v t) vs
    ⇒
    type_v tvs ctMap tenvS (Vectorv vs) (Tvector t))
  Lean: hypotheses are curried (`A ∧ B ⇒ C` becomes `A → B → C`). Hypotheses with a recursive
  occurrence of type_v under a HOL4 function are unfolded into equivalent forms:
  * `LIST_REL (type_v tvs ctMap tenvS) vs ts` becomes
    `LENGTH vs = LENGTH ts` and `∀ i, i < LENGTH vs → type_v tvs ctMap tenvS (EL i vs) (EL i ts)`;
  * `EVERY (\v. type_v tvs ctMap tenvS v t) vs` becomes `∀ x, MEM x vs → type_v tvs ctMap tenvS x t`;
  * `nsAll2 (\i v (tvs,t). type_v tvs ctMap tenvS v t) env.v E` becomes
    `nsAll2 (fun _ _ _ => True) env.v E` (same domains and module structure) and
    `∀ i x y, nsLookup env.v i = some x → nsLookup E i = some y → type_v y.1 ctMap tenvS x y.2`
    (equivalent because nsLookup is a function). -/
inductive type_v : Nat → ctMap → tenv_store → v → t → Prop
  | lit_int {tvs cm tenvS n} : type_v tvs cm tenvS (Litv (IntLit n)) Tint
  | lit_char {tvs cm tenvS c} : type_v tvs cm tenvS (Litv (.Char c)) Tchar
  | lit_str {tvs cm tenvS s} : type_v tvs cm tenvS (Litv (StrLit s)) Tstring
  | lit_word8 {tvs cm tenvS w} : type_v tvs cm tenvS (Litv (Word8 w)) Tword8
  | lit_word64 {tvs cm tenvS w} : type_v tvs cm tenvS (Litv (Word64 w)) Tword64
  | lit_float64 {tvs cm tenvS w} : type_v tvs cm tenvS (Litv (.Float64 w)) Tdouble
  | conv_some {tvs cm tenvS vs tvs' st ts' ts ti} :
      EVERY (check_freevars tvs []) ts' →
      LENGTH tvs' = LENGTH ts' →
      LENGTH vs = LENGTH (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs', ts'))))) ts) →
      (∀ i, i < LENGTH vs → type_v tvs cm tenvS (EL i vs)
        (EL i (MAP (type_subst (FUPDATE_LIST FEMPTY (REVERSE (ZIP (tvs', ts'))))) ts))) →
      FLOOKUP cm st = some (tvs', ts, ti) →
      type_v tvs cm tenvS (Conv (some st) vs) (Tapp ts' ti)
  | conv_none {tvs cm tenvS vs ts} :
      LENGTH vs = LENGTH ts →
      (∀ i, i < LENGTH vs → type_v tvs cm tenvS (EL i vs) (EL i ts)) →
      type_v tvs cm tenvS (Conv none vs) (Ttup ts)
  | closure {tvs cm tenvS env tenv tenvE n e t1 t2} :
      tenv_ok tenv →
      tenv_val_exp_ok tenvE →
      num_tvs tenvE = 0 →
      nsAll2 (type_ctor cm) env.c tenv.c →
      nsAll2 (fun _ _ _ => True) env.v (add_tenvE tenvE tenv.v) →
      (∀ i x y, nsLookup env.v i = some x → nsLookup (add_tenvE tenvE tenv.v) i = some y →
        type_v y.1 cm tenvS x y.2) →
      check_freevars tvs [] t1 →
      type_e tenv (Bind_name n 0 t1 (bind_tvar tvs tenvE)) e t2 →
      type_v tvs cm tenvS (Closure env n e) (Tfn t1 t2)
  | recclosure {tvs cm tenvS env funs n ty tenv tenvE bindings} :
      tenv_ok tenv →
      tenv_val_exp_ok tenvE →
      num_tvs tenvE = 0 →
      nsAll2 (type_ctor cm) env.c tenv.c →
      nsAll2 (fun _ _ _ => True) env.v (add_tenvE tenvE tenv.v) →
      (∀ i x y, nsLookup env.v i = some x → nsLookup (add_tenvE tenvE tenv.v) i = some y →
        type_v y.1 cm tenvS x y.2) →
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs tenvE)) funs bindings →
      ALOOKUP bindings n = some ty →
      ALL_DISTINCT (MAP Prod.fst funs) →
      MEM n (MAP Prod.fst funs) →
      type_v tvs cm tenvS (Recclosure env funs n) ty
  | loc_ref {tvs cm tenvS n ty} :
      check_freevars 0 [] ty → FLOOKUP tenvS n = some (Ref_t ty) →
      type_v tvs cm tenvS (Loc True n) (Tref ty)
  | loc_w8array {tvs cm tenvS n} :
      FLOOKUP tenvS n = some W8array_t → type_v tvs cm tenvS (Loc True n) Tword8array
  | loc_varray {tvs cm tenvS n ty} :
      check_freevars 0 [] ty → FLOOKUP tenvS n = some (Varray_t ty) →
      type_v tvs cm tenvS (Loc True n) (Tarray ty)
  | vectorv {tvs cm tenvS vs ty} :
      check_freevars 0 [] ty →
      (∀ x, MEM x vs → type_v tvs cm tenvS x ty) →
      type_v tvs cm tenvS (Vectorv vs) (Tvector ty)

/- HOL4: Definition type_sv_def:
  (type_sv ctMap tenvS (Refv v) (Ref_t t) ⇔ type_v 0 ctMap tenvS v t) ∧
  (type_sv ctMap tenvS (W8array v) W8array_t ⇔ T) ∧
  (type_sv ctMap tenvS (Varray vs) (Varray_t t) ⇔
    EVERY (\v. type_v 0 ctMap tenvS v t) vs) ∧
  (type_sv _ _ _ _ ⇔ F) -/
def type_sv : ctMap → tenv_store → store_v v → store_t → Prop
  | cm, tenvS, Refv x, Ref_t ty => type_v 0 cm tenvS x ty
  | _, _, W8array _, W8array_t => True
  | cm, tenvS, Varray vs, Varray_t ty => EVERY (fun x => type_v 0 cm tenvS x ty) vs
  | _, _, _, _ => False

/- HOL4: Definition type_s_def:
  type_s ctMap envS tenvS ⇔
    (!l.
      ((?st. FLOOKUP tenvS l = SOME st) ⇔ (?v. store_lookup l envS = SOME v)) ∧
      (!st sv.
        FLOOKUP tenvS l = SOME st ∧ store_lookup l envS = SOME sv
        ⇒
        type_sv ctMap tenvS sv st)) -/
def type_s (cm : ctMap) (envS : List (store_v v)) (tenvS : tenv_store) : Prop :=
  ∀ l,
    ((∃ st, FLOOKUP tenvS l = some st) ↔ (∃ x, store_lookup l envS = some x)) ∧
    (∀ st sv, FLOOKUP tenvS l = some st ∧ store_lookup l envS = some sv → type_sv cm tenvS sv st)

/- HOL4: Definition ctMap_has_exns_def:
  ctMap_has_exns ctMap ⇔
    FLOOKUP ctMap bind_stamp = SOME ([],[],Texn_num) ∧
    FLOOKUP ctMap chr_stamp = SOME ([],[],Texn_num) ∧
    FLOOKUP ctMap div_stamp = SOME ([],[],Texn_num) ∧
    FLOOKUP ctMap subscript_stamp = SOME ([],[],Texn_num) -/
def ctMap_has_exns {α β : Type} (cm : fmap stamp (List α × List β × type_ident)) : Prop :=
  FLOOKUP cm bind_stamp = some ([], [], Texn_num) ∧
  FLOOKUP cm chr_stamp = some ([], [], Texn_num) ∧
  FLOOKUP cm div_stamp = some ([], [], Texn_num) ∧
  FLOOKUP cm subscript_stamp = some ([], [], Texn_num)

/- HOL4: Definition ctMap_has_lists_def:
  ctMap_has_lists ctMap ⇔
    FLOOKUP ctMap (TypeStamp «[]» list_type_num 0) = SOME ([«'a»],[],Tlist_num) ∧
    FLOOKUP ctMap (TypeStamp «::» list_type_num 1) =
      SOME ([«'a»],[Tvar «'a»; Tlist (Tvar «'a»)],Tlist_num) ∧
    (!cn pos. (cn,pos) ≠ («::»,1) ∧ (cn,pos) ≠ («[]»,0) ⇒
      FLOOKUP ctMap (TypeStamp cn list_type_num pos) = NONE) -/
def ctMap_has_lists (cm : ctMap) : Prop :=
  FLOOKUP cm (TypeStamp (mlit "[]") list_type_num 0) = some ([mlit "'a"], [], Tlist_num) ∧
  FLOOKUP cm (TypeStamp (mlit "::") list_type_num 1) =
    some ([mlit "'a"], [Tvar (mlit "'a"), Tlist (Tvar (mlit "'a"))], Tlist_num) ∧
  (∀ cn pos, (cn, pos) ≠ (mlit "::", 1) ∧ (cn, pos) ≠ (mlit "[]", 0) →
    FLOOKUP cm (TypeStamp cn list_type_num pos) = none)

/- HOL4: Definition ctMap_has_bools_def:
  ctMap_has_bools ctMap ⇔
    FLOOKUP ctMap (TypeStamp «True» bool_type_num 1) = SOME ([],[],Tbool_num) ∧
    FLOOKUP ctMap (TypeStamp «False» bool_type_num 0) = SOME ([],[],Tbool_num) ∧
    (!cn pos. (cn,pos) ≠ («True»,1) ∧ (cn,pos) ≠ («False»,0) ⇒
      FLOOKUP ctMap (TypeStamp cn bool_type_num pos) = NONE) -/
def ctMap_has_bools {α β : Type} (cm : fmap stamp (List α × List β × type_ident)) : Prop :=
  FLOOKUP cm (TypeStamp (mlit "True") bool_type_num 1) = some ([], [], Tbool_num) ∧
  FLOOKUP cm (TypeStamp (mlit "False") bool_type_num 0) = some ([], [], Tbool_num) ∧
  (∀ cn pos, (cn, pos) ≠ (mlit "True", 1) ∧ (cn, pos) ≠ (mlit "False", 0) →
    FLOOKUP cm (TypeStamp cn bool_type_num pos) = none)

/- HOL4: Definition good_ctMap_def:
  good_ctMap ctMap ⇔
    ctMap_ok ctMap ∧
    ctMap_has_bools ctMap ∧
    ctMap_has_exns ctMap ∧
    ctMap_has_lists ctMap -/
def good_ctMap (cm : ctMap) : Prop :=
  ctMap_ok cm ∧ ctMap_has_bools cm ∧ ctMap_has_exns cm ∧ ctMap_has_lists cm

/- HOL4: Definition consistent_ctMap_def:
  consistent_ctMap st type_ids ctMap ⇔
    (DISJOINT type_ids (FRANGE ((SND o SND) o_f ctMap))) ∧
    !cn id pos.
      (TypeStamp cn id pos ∈ FDOM ctMap ⇒ id < st.next_type_stamp) ∧
      (ExnStamp id ∈ FDOM ctMap ⇒ id < st.next_exn_stamp) -/
def consistent_ctMap {φ α β γ : Type} [Nonempty γ] (st : state φ) (type_ids : set γ)
    (cm : fmap stamp (α × β × γ)) : Prop :=
  DISJOINT type_ids (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)) ∧
  ∀ cn i pos,
    (IN (TypeStamp cn i pos) (FDOM cm) → i < st.next_type_stamp) ∧
    (IN (ExnStamp i) (FDOM cm) → i < st.next_exn_stamp)

/- HOL4: Definition type_all_env_def:
  type_all_env ctMap tenvS env tenv ⇔
    nsAll2 (type_ctor ctMap) (sem_env_c env) tenv.c ∧
    nsAll2 (\i v (tvs,t). type_v tvs ctMap tenvS v t) (sem_env_v env) tenv.v
  (sem_env_c env = env.c, sem_env_v env = env.v: record fields) -/
def type_all_env (cm : ctMap) (tenvS : tenv_store) (env : sem_env v) (tenv : type_env) : Prop :=
  nsAll2 (type_ctor cm) env.c tenv.c ∧
  nsAll2 (fun _ x (tvs, ty) => type_v tvs cm tenvS x ty) env.v tenv.v

/- HOL4: Definition type_sound_invariant_def:
type_sound_invariant st env ctMap tenvS type_idents tenv ⇔
  tenv_ok tenv ∧
  good_ctMap ctMap ∧
  consistent_ctMap st type_idents ctMap ∧
  type_all_env ctMap tenvS env tenv ∧
  type_s ctMap st.refs tenvS -/
def type_sound_invariant {φ : Type} (st : state φ) (env : sem_env v) (cm : ctMap) (tenvS : tenv_store)
    (type_idents : set type_ident) (tenv : type_env) : Prop :=
  tenv_ok tenv ∧ good_ctMap cm ∧ consistent_ctMap st type_idents cm ∧
  type_all_env cm tenvS env tenv ∧ type_s cm st.refs tenvS

/- HOL4: Theorem type_v_reference:
  type_v tvs ctMap tenvS (Loc T loc) (Tref ty) <=>
  check_freevars 0 [] ty /\ FLOOKUP tenvS loc = SOME (Ref_t ty) -/
theorem type_v_reference :
    ∀ (tvs : Nat) (cm : ctMap) (tenvS : tenv_store) (loc : Nat) (ty : t),
      type_v tvs cm tenvS (Loc True loc) (Tref ty) ↔
        check_freevars 0 [] ty ∧ FLOOKUP tenvS loc = some (Ref_t ty) := by
  intro tvs cm tenvS loc ty
  constructor
  · intro h
    generalize hv : Loc True loc = x at h
    generalize ht : Tref ty = y at h
    cases h <;> (try cases hv) <;>
      simp_all [Tref, Tarray, Tword8array, Tref_num, Tarray_num, Tword8array_num]
  · rintro ⟨h1, h2⟩; exact type_v.loc_ref h1 h2

/- HOL4: Theorem type_all_env_reference:
  type_all_env ctMap tenvS env tenv /\
  nsLookup env.v name = SOME (Loc T loc) /\
  nsLookup tenv.v name = SOME (0,Tref ty) ==>
  check_freevars 0 [] ty /\ FLOOKUP tenvS loc = SOME (Ref_t ty) -/
theorem type_all_env_reference :
    ∀ (cm : ctMap) (tenvS : tenv_store) (env : sem_env v) (tenv : type_env) (name : id modN varN)
      (loc : Nat) (ty : t),
      type_all_env cm tenvS env tenv ∧ nsLookup env.v name = some (Loc True loc) ∧
        nsLookup tenv.v name = some (0, Tref ty) →
        check_freevars 0 [] ty ∧ FLOOKUP tenvS loc = some (Ref_t ty) := by
  intro cm tenvS env tenv name loc ty ⟨⟨_, hv⟩, h1, h2⟩
  obtain ⟨x2, hx2, hr⟩ := hv.1.1 name _ h1
  rw [h2] at hx2
  cases hx2
  exact (type_v_reference 0 cm tenvS loc ty).1 hr

/- HOL4: Theorem type_s_reference:
  type_s ctMap refs tenvS /\ FLOOKUP tenvS loc = SOME (Ref_t ty) ==>
  ?value. store_lookup loc refs = SOME (Refv value) /\
    type_v 0 ctMap tenvS value ty -/
theorem type_s_reference :
    ∀ (cm : ctMap) (refs : List (store_v v)) (tenvS : tenv_store) (loc : Nat) (ty : t),
      type_s cm refs tenvS ∧ FLOOKUP tenvS loc = some (Ref_t ty) →
        ∃ value, store_lookup loc refs = some (Refv value) ∧ type_v 0 cm tenvS value ty := by
  intro cm refs tenvS loc ty ⟨hs, hl⟩
  obtain ⟨x, hx⟩ := (hs loc).1.1 ⟨_, hl⟩
  have ht := (hs loc).2 _ _ ⟨hl, hx⟩
  cases x with
  | Refv w => exact ⟨w, hx, ht⟩
  | _ => simp [type_sv] at ht

/- HOL4: Theorem constructor_type_stamp_index:
  ctMap_ok ctMap /\
  FLOOKUP ctMap (TypeStamp anchor index anchor_pos) = SOME (ctor_params,ctor_fields,ti) /\
  FLOOKUP ctMap (TypeStamp cn n pos) = SOME (other_params,other_fields,ti) ==>
  n = index -/
theorem constructor_type_stamp_index :
    ∀ (cm : ctMap) (anchor : conN) (index anchor_pos : Nat) (ctor_params : List tvarN) (ctor_fields : List t)
      (ti : type_ident) (cn : conN) (n pos : Nat) (other_params : List tvarN) (other_fields : List t),
      ctMap_ok cm ∧
        FLOOKUP cm (TypeStamp anchor index anchor_pos) = some (ctor_params, ctor_fields, ti) ∧
        FLOOKUP cm (TypeStamp cn n pos) = some (other_params, other_fields, ti) →
        n = index := by
  intro cm anchor index anchor_pos ctor_params ctor_fields ti cn n pos other_params other_fields
    ⟨hok, h1, h2⟩
  have := hok.2.2.2 _ _ _ _ _ _ _ ⟨h1, h2⟩
  simp only [same_type] at this
  exact this.symm

/- HOL4: Theorem type_sound_invariant_reserve:
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS {} tenv /\
  DISJOINT tids (FRANGE ((SND o SND) o_f ctMap)) ==>
  type_sound_invariant st env ctMap tenvS tids tenv -/
theorem type_sound_invariant_reserve {ffi : Type} :
    ∀ (st : state ffi) (env : sem_env v) (cm : ctMap) (tenvS : tenv_store) (tenv : type_env)
      (tids : set type_ident),
      type_sound_invariant st env cm tenvS EMPTY tenv ∧ DISJOINT tids (FRANGE (o_f (Prod.snd ∘ Prod.snd) cm)) →
        type_sound_invariant st env cm tenvS tids tenv := by
  intro st env cm tenvS tenv tids ⟨⟨h1, h2, ⟨_, h3⟩, h4, h5⟩, hd⟩
  exact ⟨h1, h2, ⟨hd, h3⟩, h4, h5⟩

/- HOL4: Theorem type_sound_invariant_clock:
  type_sound_invariant ((st:'ffi semanticPrimitives$state) with clock := ck)
    env ctMap tenvS tids tenv <=>
  type_sound_invariant st env ctMap tenvS tids tenv -/
theorem type_sound_invariant_clock {ffi : Type} :
    ∀ (st : state ffi) (ck : Nat) (env : sem_env v) (cm : ctMap) (tenvS : tenv_store) (tids : set type_ident)
      (tenv : type_env),
      type_sound_invariant { st with clock := ck } env cm tenvS tids tenv ↔
        type_sound_invariant st env cm tenvS tids tenv := by
  intro st ck env cm tenvS tids tenv
  exact Iff.rfl

/- HOL4: Theorem type_sound_invariant_retarget:
  type_sound_invariant (st:'ffi semanticPrimitives$state) env ctMap tenvS tids
    input_tenv /\
  tenv_ok output_tenv /\
  output_tenv.c = input_tenv.c /\ output_tenv.v = input_tenv.v ==>
  type_sound_invariant st env ctMap tenvS tids output_tenv -/
theorem type_sound_invariant_retarget {ffi : Type} :
    ∀ (st : state ffi) (env : sem_env v) (cm : ctMap) (tenvS : tenv_store) (tids : set type_ident)
      (input_tenv output_tenv : type_env),
      type_sound_invariant st env cm tenvS tids input_tenv ∧ tenv_ok output_tenv ∧
        output_tenv.c = input_tenv.c ∧ output_tenv.v = input_tenv.v →
        type_sound_invariant st env cm tenvS tids output_tenv := by
  intro st env cm tenvS tids input_tenv output_tenv ⟨⟨_, h2, h3, ⟨h4c, h4v⟩, h5⟩, hok, hc, hv⟩
  refine ⟨hok, h2, h3, ⟨?_, ?_⟩, h5⟩
  · rw [hc]; exact h4c
  · rw [hv]; exact h4v

end typeSoundInvariants

end
