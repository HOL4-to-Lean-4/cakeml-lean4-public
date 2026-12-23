import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Compiler.Inference.InferProps
import CakeML.Aux.M8PartC.Rename

noncomputable section
open Classical
namespace type_dCanon
open HOL ast «namespace» semanticPrimitives typeSystem inferProps

/- HOL4: Definition tenv_equiv_def:
  tenv_equiv tenv1 tenv2 ⇔
     nsAll2 (λi v1 v2. v1 = v2) tenv1.t tenv2.t ∧
     nsAll2 (λi v1 v2. v1 = v2) tenv1.c tenv2.c ∧
     nsAll2 (λi v1 v2. v1 = v2) tenv1.v tenv2.v
End -/
def tenv_equiv (a b : type_env) :=
  nsAll2 (fun _ x y => x = y) a.t b.t ∧ nsAll2 (fun _ x y => x = y) a.c b.c ∧
  nsAll2 (fun _ x y => x = y) a.v b.v
/- HOL4: Definition set_tids_tenv_def:
  set_tids_tenv tids tenv ⇔
  nsAll (λi (ls,t). set_tids_subset tids t) tenv.t ∧
  nsAll (λi (ls,ts,tid). EVERY (λt. set_tids_subset tids t) ts ∧ tid ∈ tids) tenv.c ∧
  nsAll (λi (n,t). set_tids_subset tids t) tenv.v
End -/
def set_tids_tenv (s : set type_ident) (a : type_env) :=
  nsAll (fun _ x => set_tids_subset s x.2) a.t ∧
  nsAll (fun _ x => EVERY (set_tids_subset s) x.2.1 ∧ s x.2.2) a.c ∧
  nsAll (fun _ x => set_tids_subset s x.2) a.v
/- HOL4: Definition type_pe_determ_canon_def:
  type_pe_determ_canon n tenv tenvE p e ⇔
  ∀t1 tenv1 t2 tenv2.
    type_p 0 tenv p t1 tenv1 ∧ type_e tenv tenvE e t1 ∧
    EVERY (λ(k,t).  set_tids_subset (count n) t) tenv1 ∧
    type_p 0 tenv p t2 tenv2 ∧ type_e tenv tenvE e t2 ∧
    EVERY (λ(k,t).  set_tids_subset (count n) t) tenv2
    ⇒ tenv1 = tenv2
End -/
def type_pe_determ_canon (n : Nat) (a : type_env) (b : tenv_val_exp) (p : pat) (e : exp) :=
  ∀ t₁ b₁ t₂ b₂, type_p 0 a p t₁ b₁ ∧ type_e a b e t₁ ∧
    EVERY (fun x => set_tids_subset (count n) x.2) b₁ ∧
    type_p 0 a p t₂ b₂ ∧ type_e a b e t₂ ∧
    EVERY (fun x => set_tids_subset (count n) x.2) b₂ → b₁ = b₂
/- HOL4: Inductive type_d_canon:
(!n tvs tenv p e t bindings locs.
  (is_value e /\
  ALL_DISTINCT (pat_bindings p) /\
  type_p tvs tenv p t bindings /\
  type_e tenv (bind_tvar tvs Empty) e t /\
  (! tvs' bindings' t'.
  (type_p tvs' tenv p t' bindings' /\
  type_e tenv (bind_tvar tvs' Empty) e t' ∧
  EVERY (λ(k,t).  set_tids_subset (count n) t) bindings'
  ) ==>
        EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings))))
  ==>
  type_d_canon n tenv (Dlet locs p e)
    0
    <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>) ∧
(!n tenv p e t bindings locs.
  ((~ (is_value e) /\ type_pe_determ_canon n tenv Empty p e) /\
  ALL_DISTINCT (pat_bindings p) /\
  type_p(( 0 : num)) tenv p t bindings /\
  type_e tenv Empty e t)
  ==>
  type_d_canon n tenv (Dlet locs p e)
    0 <| v := (alist_to_ns (tenv_add_tvs(( 0 : num)) bindings)); c := nsEmpty; t := nsEmpty |>) ∧
(!n tenv funs bindings tvs locs.
  (type_funs tenv (bind_var_list(( 0 : num)) bindings (bind_tvar tvs Empty)) funs bindings /\
  (! tvs' bindings'.
      type_funs tenv (bind_var_list(( 0 : num)) bindings' (bind_tvar tvs' Empty)) funs bindings' /\
      EVERY (λ(k,t).  set_tids_subset (count n) t) bindings'
      ==>
        EVERY2 tscheme_inst (MAP SND (tenv_add_tvs tvs' bindings')) (MAP SND (tenv_add_tvs tvs bindings))))
  ==>
  type_d_canon n tenv (Dletrec locs funs)
  0 <| v := (alist_to_ns (tenv_add_tvs tvs bindings)); c := nsEmpty; t := nsEmpty |>) ∧
(!n type_identities tenv tdefs tenvT locs.
  (FOLDR MAX 0 (Tlist_num :: (Tbool_num :: prim_type_nums)) < n ∧
  type_identities = GENLIST (\i. i+n) (LENGTH tdefs) ∧
  check_ctor_tenv (nsAppend tenvT tenv.t) tdefs /\
  (tenvT = alist_to_ns (MAP2
                        (\ (tvs,tn,ctors) i .
                          (tn, (tvs, Tapp (MAP Tvar tvs) i)))
                        tdefs type_identities)))
  ==>
  type_d_canon n tenv (Dtype locs tdefs)
    (LENGTH tdefs)
    <| v := nsEmpty; c := (build_ctor_tenv (nsAppend tenvT tenv.t) tdefs type_identities); t := tenvT |>) ∧
(!n tenv tvs tn t locs.
  (check_freevars_ast tvs t /\
  check_type_names tenv.t t /\
  ALL_DISTINCT tvs)
  ==>
  type_d_canon n tenv (Dtabbrev locs tvs tn t)
    0
    <| v := nsEmpty; c := nsEmpty; t := (nsSing tn (tvs,type_name_subst tenv.t t)) |>) ∧
(!n tenv cn ts locs.
  (EVERY (check_freevars_ast []) ts /\
  EVERY (check_type_names tenv.t) ts)
  ==>
  type_d_canon n tenv (Dexn locs cn ts)
    0
    [HOL4 proof text removed]
       c := (nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num));
       t := nsEmpty |>) ∧
(!n tenv mn ds decls tenv'.
  (type_ds_canon n tenv ds decls tenv')
  ==>
  type_d_canon n tenv (Dmod mn ds) decls (tenvLift mn tenv')) ∧
(!n tenv lds ds decls1 decls2 tenv1 tenv2.
  (type_ds_canon n tenv lds decls1 tenv1) ∧
  (type_ds_canon (n+decls1) (extend_dec_tenv tenv1 tenv) ds decls2 tenv2)
  ==>
  type_d_canon n tenv (Dlocal lds ds) (decls1 + decls2) tenv2) ∧
(!n tenv locs path opened.
  open_tenv path tenv = SOME opened
  ==>
  type_d_canon n tenv (Dopen locs path) 0 opened) ∧
(!n tenv.
  T
  ==>
  type_ds_canon n tenv []
    0
    <| v := nsEmpty; c := nsEmpty; t := nsEmpty |>) ∧
(!n tenv d ds tenv1 tenv2 decls1 decls2.
  (type_d_canon n tenv d decls1 tenv1 /\
  type_ds_canon (n+decls1) (extend_dec_tenv tenv1 tenv) ds decls2 tenv2)
  ==>
  type_ds_canon n tenv (d::ds)
    (decls1 + decls2) (extend_dec_tenv tenv2 tenv1))
End -/
mutual
inductive type_d_canon : Nat → type_env → dec → Nat → type_env → Prop
  | dlet_poly {n tvs tenv p e ty bindings locs} :
      is_value e →
      ALL_DISTINCT (pat_bindings p) →
      type_p tvs tenv p ty bindings →
      type_e tenv (bind_tvar tvs .Empty) e ty →
      (
        ∀ tvs' bindings' t',
          (type_p tvs' tenv p t' bindings' ∧ type_e tenv (bind_tvar tvs' .Empty) e t' ∧
            EVERY (fun x => set_tids_subset (count n) x.2) bindings') →
          EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs tvs' bindings'))
            (MAP Prod.snd (tenv_add_tvs tvs bindings))) →
      type_d_canon n tenv (Dlet locs p e) 0
        { v := alist_to_ns (tenv_add_tvs tvs bindings), c := nsEmpty, t := nsEmpty }
  | dlet_mono {n tenv p e ty bindings locs} :
      ( (¬ is_value e ∧ type_pe_determ_canon n tenv .Empty p e)) →
      ALL_DISTINCT (pat_bindings p) →
      type_p 0 tenv p ty bindings →
      type_e tenv .Empty e ty →
      type_d_canon n tenv (Dlet locs p e) 0
        { v := alist_to_ns (tenv_add_tvs 0 bindings), c := nsEmpty, t := nsEmpty }
  | dletrec {n tenv funs bindings tvs locs} :
      type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs .Empty)) funs bindings →
      (
        ∀ tvs' bindings',
          type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs' .Empty)) funs bindings' →
          EVERY (fun x => set_tids_subset (count n) x.2) bindings' →
          EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs tvs' bindings'))
            (MAP Prod.snd (tenv_add_tvs tvs bindings))) →
      type_d_canon n tenv (Dletrec locs funs) 0
        { v := alist_to_ns (tenv_add_tvs tvs bindings), c := nsEmpty, t := nsEmpty }
  | dtype {n tenv tdefs type_identities tenvT locs} :
      FOLDR max 0 (Tlist_num :: Tbool_num :: prim_type_nums) < n →
      type_identities = GENLIST (fun i => i+n) (LENGTH tdefs) →
      check_ctor_tenv (nsAppend tenvT tenv.t) tdefs →
      tenvT = alist_to_ns (MAP2 (fun (tvs, tn, _ctors) i => (tn, (tvs, Tapp (MAP Tvar tvs) i)))
        tdefs type_identities) →
      type_d_canon n tenv (Dtype locs tdefs) (LENGTH tdefs)
        { v := nsEmpty, c := build_ctor_tenv (nsAppend tenvT tenv.t) tdefs type_identities, t := tenvT }
  | dtabbrev {n tenv tvs tn ty locs} :
      check_freevars_ast tvs ty → check_type_names tenv.t ty → ALL_DISTINCT tvs →
      type_d_canon n tenv (Dtabbrev locs tvs tn ty) 0
        { v := nsEmpty, c := nsEmpty, t := nsSing tn (tvs, type_name_subst tenv.t ty) }
  | dexn {n tenv cn ts locs} :
      EVERY (check_freevars_ast []) ts → EVERY (check_type_names tenv.t) ts →
      type_d_canon n tenv (Dexn locs cn ts) 0
        { v := nsEmpty, c := nsSing cn ([], MAP (type_name_subst tenv.t) ts, Texn_num), t := nsEmpty }
  | dopen {n tenv locs path opened} :
      open_tenv path tenv = some opened → type_d_canon n tenv (Dopen locs path) 0 opened
  | dmod {n tenv mn ds decls tenv'} :
      type_ds_canon n tenv ds decls tenv' →
      type_d_canon n tenv (Dmod mn ds) decls (tenvLift mn tenv')
  | dlocal {n tenv lds ds tenv1 tenv2 decls1 decls2} :
      type_ds_canon n tenv lds decls1 tenv1 →
      type_ds_canon (n+decls1) (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 →
      type_d_canon n tenv (Dlocal lds ds) (decls1 + decls2) tenv2
inductive type_ds_canon : Nat → type_env → List dec → Nat → type_env → Prop
  | nil {n tenv} :
      type_ds_canon n tenv [] 0 { v := nsEmpty, c := nsEmpty, t := nsEmpty }
  | cons {n tenv d ds tenv1 tenv2 decls1 decls2} :
      type_d_canon n tenv d decls1 tenv1 →
      type_ds_canon (n+decls1) (extend_dec_tenv tenv1 tenv) ds decls2 tenv2 →
      type_ds_canon n tenv (d :: ds) (decls1 + decls2) (extend_dec_tenv tenv2 tenv1)
end
/- HOL4: Definition good_remap_def:
  good_remap f ⇔
  MAP f (Tlist_num :: (Tbool_num :: prim_type_nums)) =
    Tlist_num :: (Tbool_num :: prim_type_nums)
End -/
def good_remap (f : type_ident → type_ident) :=
  let xs := Tlist_num :: Tbool_num :: prim_type_nums
  MAP f xs = xs
/- HOL4: Definition extend_bij_def:
  extend_bij (f:type_ident->type_ident) g ids n v =
  if v ∈ ids then
    n + g v
  else
    f v
End -/
def extend_bij (f g : type_ident → type_ident) (ids : set type_ident) (n x : Nat) :=
  if ids x then n + g x else f x
/- HOL4: Definition sing_renum_def:
  sing_renum m n = λx. if x = m then n else x
End -/
def sing_renum {α : Type} (m n x : α) := if x = m then n else x
/- HOL4: Definition remap_tenvE_def:
  (remap_tenvE f Empty = Empty) ∧
  (remap_tenvE f (Bind_tvar n e) = Bind_tvar n (remap_tenvE f e)) ∧
  (remap_tenvE f (Bind_name s n t e) = Bind_name s n (ts_tid_rename f t) (remap_tenvE f e))
End -/
def remap_tenvE (f : type_ident → type_ident) : tenv_val_exp → tenv_val_exp
  | .Empty => .Empty
  | .Bind_tvar n e => .Bind_tvar n (remap_tenvE f e)
  | .Bind_name s n t e => .Bind_name s n (ts_tid_rename f t) (remap_tenvE f e)
/- HOL4: Definition LINVI_def:
  LINVI f s y = case LINV_OPT f s y of SOME x => x | NONE => f y
End -/
def LINVI {α : Type} [Nonempty α] (f : α → α) (s : set α) (y : α) :=
  (LINV_OPT f s y).getD (f y)

open typeSoundInvariants (tenv_ok)

/- HOL4: tenv_equiv tenv tenv -/
theorem tenv_equiv_refl :
    ∀ tenv,
    tenv_equiv tenv tenv := by
  intro e
  simp [tenv_equiv, nsAll2, nsSub]

/- HOL4: tenv_equiv t1 t2 ⇒ tenv_equiv t2 t1 -/
theorem tenv_equiv_sym :
    ∀ t1 t2,
    tenv_equiv t1 t2 → tenv_equiv t2 t1 := by
  intro a b h
  simp only [tenv_equiv, nsAll2, nsSub] at *
  grind

/- HOL4: tenv_equiv added1 added2 /\ tenv_equiv tenv1 tenv2 ==>
  tenv_equiv (extend_dec_tenv added1 tenv1) (extend_dec_tenv added2 tenv2) -/
theorem tenv_equiv_extend_dec_tenv :
    ∀ added1 added2 tenv1 tenv2,
    tenv_equiv added1 added2 ∧ tenv_equiv tenv1 tenv2 →
      tenv_equiv (extend_dec_tenv added1 tenv1) (extend_dec_tenv added2 tenv2) := by
  rintro a b c d ⟨⟨at',ac,av⟩,bt,bc,bv⟩
  exact ⟨namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨at',bt⟩,
    namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨ac,bc⟩,
    namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨av,bv⟩⟩

/- HOL4: tenv_equiv tenv1 tenv2 ==>
  nsLookup tenv1.v name = nsLookup tenv2.v name -/
theorem tenv_equiv_nsLookup_v :
    ∀ tenv1 tenv2 name,
    tenv_equiv tenv1 tenv2 →
      nsLookup tenv1.v name = nsLookup tenv2.v name := by
  intro a b n h
  obtain ⟨⟨p,_⟩,⟨q,_⟩⟩ := h.2.2
  cases ha : nsLookup a.v n with
  | some x => obtain ⟨y,hy,rfl⟩ := p n x ha; exact hy.symm
  | none => cases hb : nsLookup b.v n with
    | none => rfl
    | some y => obtain ⟨x,hx,_⟩ := q n y hb; simp [ha] at hx

/- HOL4: tenv_equiv tenv1 tenv2 ∧
   open_tenv path tenv1 = SOME opened1 ⇒
   ∃opened2.
     open_tenv path tenv2 = SOME opened2 ∧
     tenv_equiv opened1 opened2 -/
theorem tenv_equiv_open_tenv :
    ∀ tenv1 tenv2 path opened1,
    tenv_equiv tenv1 tenv2 ∧
       open_tenv path tenv1 = some opened1 →
       ∃ opened2,
         open_tenv path tenv2 = some opened2 ∧
         tenv_equiv opened1 opened2 := by
  rintro a b path z ⟨⟨ht,hc,hv⟩,h⟩
  unfold open_tenv at h ⊢
  split at h <;> try contradiction
  rename_i v he
  split at h <;> try contradiction
  rename_i c hec
  split at h <;> try contradiction
  rename_i t het
  cases h
  obtain ⟨v',ev,hv'⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ path ⟨hv,he⟩
  obtain ⟨c',ec,hc'⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ path ⟨hc,hec⟩
  obtain ⟨t',et,ht'⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ path ⟨ht,het⟩
  rw [ev,ec,et]
  exact ⟨_,rfl,ht',hc',hv'⟩

/- HOL4: tenv_equiv t1 t2 ⇒ tenv_equiv (tenvLift m t1) (tenvLift m t2) -/
theorem tenv_equiv_tenvLift :
    ∀ t1 t2 m,
    tenv_equiv t1 t2 → tenv_equiv (tenvLift m t1) (tenvLift m t2) := by
  rintro a b m ⟨ht,hc,hv⟩
  unfold tenv_equiv tenvLift
  simp only [namespaceProps.nsAll2_nsLift]
  exact ⟨ht,hc,hv⟩

/- HOL4: ∀t1 t t2.
   nsAll2 (λi v1 v2. v1 = v2) t1 t2 ∧
   check_type_names t1 t ⇒
   check_type_names t2 t -/
theorem check_type_names_tenv_equiv :
    ∀ t1 t t2,
       nsAll2 (fun i v1 v2 => v1 = v2) t1 t2 ∧
       check_type_names t1 t →
       check_type_names t2 t := by
  rintro a x b ⟨he,h⟩
  have eq : check_type_names a x = check_type_names b x := by
    clear h
    induction x using ast_t.rec (motive_2 := fun xs =>
      EVERY (check_type_names a) xs = EVERY (check_type_names b) xs) <;>
      simp_all only [check_type_names, EVERY, Aux.M8PartC.lookupEq he]
  exact eq.mp h

/- HOL4: tenv_equiv tenv1 tenv2 ⇒ lookup_var n bvs tenv1 = lookup_var n bvs tenv2 -/
theorem lookup_var_tenv_equiv :
    ∀ tenv1 tenv2 n bvs,
    tenv_equiv tenv1 tenv2 → lookup_var n bvs tenv1 = lookup_var n bvs tenv2 := by
  intro a b n e h
  simp only [lookup_var, tenv_equiv_nsLookup_v a b n h]

/- HOL4: ∀t1 t t2.
    nsAll2 (λi v1 v2. v1 = v2) t1 t2 ⇒
    type_name_subst t1 t = type_name_subst t2 t -/
theorem type_name_subst_tenv_equiv :
    ∀ t1 t t2,
        nsAll2 (fun i v1 v2 => v1 = v2) t1 t2 →
        type_name_subst t1 t = type_name_subst t2 t := by
  intro a x b he
  induction x using ast_t.rec (motive_2 := fun xs =>
      MAP (type_name_subst a) xs = MAP (type_name_subst b) xs) <;>
    simp_all only [type_name_subst, MAP, List.map_cons, List.map_nil, Aux.M8PartC.lookupEq he]

/- HOL4: (∀tvs tenv1 p t bindings.
     type_p tvs tenv1 p t bindings ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒
     type_p tvs tenv2 p t bindings) ∧
   (∀tvs tenv1 ps ts bindings.
     type_ps tvs tenv1 ps ts bindings ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒
     type_ps tvs tenv2 ps ts bindings) -/
theorem type_p_tenv_equiv :
    (∀ tvs tenv1 p t bindings,
         type_p tvs tenv1 p t bindings →
         ∀ tenv2, tenv_equiv tenv1 tenv2 →
         type_p tvs tenv2 p t bindings) ∧
       (∀ tvs tenv1 ps ts bindings,
         type_ps tvs tenv1 ps ts bindings →
         ∀ tenv2, tenv_equiv tenv1 tenv2 →
         type_ps tvs tenv2 ps ts bindings) := by
  have main : ∀ n a p t bs, type_p n a p t bs → ∀ b, tenv_equiv a b → type_p n b p t bs := by
    intro n a p t bs h
    induction h using type_p.rec (motive_2 := fun ps ts bs _ =>
        ∀ b, tenv_equiv a b → type_ps n b ps ts bs) <;> try intro b he
    case pcon_some free len _ look ih =>
      exact .pcon_some free len (ih b he) ((Aux.M8PartC.lookupEq he.2.1 _).symm.trans look)
    case ptannot free names _ ih =>
      have p := ih b he
      rw [type_name_subst_tenv_equiv _ _ _ he.1] at p ⊢
      exact .ptannot free (check_type_names_tenv_equiv _ _ _ ⟨he.1,names⟩) p
    case cons _ _ ih it b he => exact .cons (ih b he) (it b he)
    all_goals constructor <;> first | assumption | solve_by_elim
  refine ⟨main, ?_⟩
  intro n a ps ts bs h b he
  induction ps generalizing ts bs with
  | nil => cases h; constructor
  | cons p ps ih =>
    cases h with
    | cons hp ht => exact .cons (main _ _ _ _ _ hp _ he) (ih _ _ ht)

/- HOL4: (∀tvs tenv1 sa t.
     type_shape tvs tenv1 sa t ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒ type_shape tvs tenv2 sa t) ∧
  (∀tvs tenv1 sas ts.
     type_shapes tvs tenv1 sas ts ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒ type_shapes tvs tenv2 sas ts) -/
theorem type_shape_tenv_equiv :
    (∀ tvs tenv1 sa t,
         type_shape tvs tenv1 sa t →
         ∀ tenv2, tenv_equiv tenv1 tenv2 → type_shape tvs tenv2 sa t) ∧
      (∀ tvs tenv1 sas ts,
         type_shapes tvs tenv1 sas ts →
         ∀ tenv2, tenv_equiv tenv1 tenv2 → type_shapes tvs tenv2 sas ts) := by
  have main : ∀ n a sa t, type_shape n a sa t → ∀ b, tenv_equiv a b → type_shape n b sa t := by
    intro n a sa
    induction sa using shape_assert.rec (motive_2 := fun sas =>
      ∀ ts, type_shapes n a sas ts → ∀ b, tenv_equiv a b → type_shapes n b sas ts) <;>
      try intro ty h b he
    case AnyA => exact h
    case PrimA => exact h
    case ConsA =>
      simp only [type_shape] at h ⊢
      obtain ⟨k,bs,p⟩ := h
      exact ⟨k,bs,type_p_tenv_equiv.1 _ _ _ _ _ p b he⟩
    case TupleA ih =>
      simp only [type_shape] at h ⊢
      obtain ⟨ts,rfl,q⟩ := h
      exact ⟨ts,rfl,ih _ q _ he⟩
    case ListA ih =>
      simp only [type_shape] at h ⊢
      obtain ⟨t,rfl,q⟩ := h
      exact ⟨t,rfl,ih _ q _ he⟩
    case nil ty h b he => cases ty <;> simp_all [type_shapes]
    case cons ih it ty h b he =>
      cases ty <;> simp only [type_shapes] at h ⊢
      exact ⟨ih _ h.1 _ he,it _ h.2 _ he⟩
  refine ⟨main, ?_⟩
  intro n a sas ts h b he
  induction sas generalizing ts with
  | nil => cases ts <;> simp_all [type_shapes]
  | cons s ss ih =>
    cases ts <;> simp only [type_shapes] at h ⊢
    exact ⟨main _ _ _ _ h.1 b he,ih _ h.2⟩

/- HOL4: (∀tenv1 bvs e t.
     type_e tenv1 bvs e t ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒
     type_e tenv2 bvs e t) ∧
   (∀tenv1 bvs es ts.
     type_es tenv1 bvs es ts ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒
     type_es tenv2 bvs es ts) ∧
   (∀tenv1 bvs funs ts.
     type_funs tenv1 bvs funs ts ⇒
     ∀tenv2. tenv_equiv tenv1 tenv2 ⇒
     type_funs tenv2 bvs funs ts) -/
theorem type_e_tenv_equiv :
    (∀ tenv1 bvs e t,
         type_e tenv1 bvs e t →
         ∀ tenv2, tenv_equiv tenv1 tenv2 →
         type_e tenv2 bvs e t) ∧
       (∀ tenv1 bvs es ts,
         type_es tenv1 bvs es ts →
         ∀ tenv2, tenv_equiv tenv1 tenv2 →
         type_es tenv2 bvs es ts) ∧
       (∀ tenv1 bvs funs ts,
         type_funs tenv1 bvs funs ts →
         ∀ tenv2, tenv_equiv tenv1 tenv2 →
         type_funs tenv2 bvs funs ts) := by
  have main : ∀ a v e t, type_e a v e t → ∀ b, tenv_equiv a b → type_e b v e t := by
    intro a v e t h
    induction h using type_e.rec
      (motive_2 := fun a v es ts _ => ∀ b, tenv_equiv a b → type_es b v es ts)
      (motive_3 := fun a v fs ts _ => ∀ b, tenv_equiv a b → type_funs b v fs ts) <;>
        try intro b he
    case raise free _ ih => exact .raise free (ih b he)
    case handle bs _ ne hp _ ih it =>
      exact .handle bs (ih _ he) ne (fun x hx =>
        ⟨(hp x hx).1,type_p_tenv_equiv.1 _ _ _ _ _ (hp x hx).2 _ he⟩) (fun x hx => it x hx _ he)
    case con_some free len _ look ih =>
      exact .con_some free len (ih b he) ((Aux.M8PartC.lookupEq he.2.1 _).symm.trans look)
    case con_none _ ih => exact .con_none (ih _ he)
    case var len free look => exact .var len free ((lookup_var_tenv_equiv _ _ _ _ he).symm.trans look)
    case fn free _ ih => exact .fn free (ih _ he)
    case app _ op free ih => exact .app (ih _ he) op free
    case log _ _ i j => exact .log (i _ he) (j _ he)
    case «if» _ _ _ i j k => exact .«if» (i _ he) (j _ he) (k _ he)
    case mat bs _ ne hp _ ih it =>
      exact .mat bs (ih _ he) ne (fun x hx =>
        ⟨(hp x hx).1,type_p_tenv_equiv.1 _ _ _ _ _ (hp x hx).2 _ he⟩) (fun x hx => it x hx _ he)
    case «let» _ _ i j => exact .«let» (i _ he) (j _ he)
    case letrec _ _ i j => exact .letrec (i _ he) (j _ he)
    case tannot free names _ ih =>
      have p := ih _ he
      rw [type_name_subst_tenv_equiv _ _ _ he.1] at p ⊢
      exact .tannot free (check_type_names_tenv_equiv _ _ _ ⟨he.1,names⟩) p
    case lannot _ ih => exact .lannot (ih _ he)
    case «open» op _ ih =>
      obtain ⟨z,hz,eq⟩ := tenv_equiv_open_tenv _ _ _ _ ⟨he,op⟩
      apply type_e.«open» hz
      have h := ih _ (tenv_equiv_extend_dec_tenv _ _ _ _ ⟨eq,he⟩)
      simp only [tenv_equiv_nsLookup_v _ _ _ eq] at h
      exact h
    case assert _ sh ih => exact .assert (ih _ he) (type_shape_tenv_equiv.1 _ _ _ _ sh _ he)
    all_goals first | constructor <;> done | (rename_i i j b he; exact .cons (i _ he) (j _ he)) |
      (intros; apply type_funs.cons <;> solve_by_elim)
  refine ⟨main,?_,?_⟩
  · intro a v es ts h b he
    induction es generalizing ts with
    | nil => cases h; constructor
    | cons x xs ih =>
      cases h with
      | cons hx ht => exact .cons (main _ _ _ _ hx b he) (ih _ ht)
  · intro a v fs ts h b he
    induction fs generalizing ts with
    | nil => cases h; constructor
    | cons x xs ih =>
      cases h with
      | cons fr hx ht l => exact .cons fr (main _ _ _ _ hx b he) (ih _ ht) l

/- HOL4: type_pe_determ t1 x y z ∧
   tenv_equiv t1 t2 ⇒
   type_pe_determ t2 x y z -/
theorem type_pe_determ_tenv_equiv :
    ∀ t1 x y z t2,
    type_pe_determ t1 x y z ∧
       tenv_equiv t1 t2 →
       type_pe_determ t2 x y z := by
  rintro a x y z b ⟨h,e⟩ u v w r ⟨p,q,p',q'⟩
  have he := tenv_equiv_sym _ _ e
  exact h u v w r ⟨type_p_tenv_equiv.1 _ _ _ _ _ p _ he,
    type_e_tenv_equiv.1 _ _ _ _ q _ he, type_p_tenv_equiv.1 _ _ _ _ _ p' _ he,
    type_e_tenv_equiv.1 _ _ _ _ q' _ he⟩

/- HOL4: set_tids_tenv tids tenv ∧
  open_tenv path tenv = SOME opened ⇒
  set_tids_tenv tids opened -/
theorem set_tids_tenv_open_tenv :
    ∀ tids tenv path opened,
    set_tids_tenv tids tenv ∧
      open_tenv path tenv = some opened →
      set_tids_tenv tids opened := by
  rintro s a path z ⟨⟨ht,hc,hv⟩,h⟩
  unfold open_tenv at h
  split at h <;> try contradiction
  rename_i v he
  split at h <;> try contradiction
  rename_i c hec
  split at h <;> try contradiction
  rename_i t het
  cases h
  refine ⟨?_,?_,?_⟩
  · intro i x hx; rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ het] at hx; exact ht _ x hx
  · intro i x hx; rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ hec] at hx; exact hc _ x hx
  · intro i x hx; rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ he] at hx; exact hv _ x hx

/- HOL4: type_pe_determ_canon n t1 x y z ∧
   tenv_equiv t1 t2 ⇒
   type_pe_determ_canon n t2 x y z -/
theorem type_pe_determ_canon_tenv_equiv :
    ∀ n t1 x y z t2,
    type_pe_determ_canon n t1 x y z ∧
       tenv_equiv t1 t2 →
       type_pe_determ_canon n t2 x y z := by
  rintro n a x y z b ⟨h,e⟩ u v w r ⟨p,q,l,p',q',l'⟩
  have he := tenv_equiv_sym _ _ e
  exact h u v w r ⟨type_p_tenv_equiv.1 _ _ _ _ _ p _ he,
    type_e_tenv_equiv.1 _ _ _ _ q _ he, l, type_p_tenv_equiv.1 _ _ _ _ _ p' _ he,
    type_e_tenv_equiv.1 _ _ _ _ q' _ he, l'⟩

/- HOL4: ∀s t f.
  ts_tid_rename f (type_subst s t) =
  type_subst (ts_tid_rename f o_f s) (ts_tid_rename f t) -/
theorem ts_tid_rename_type_subst :
    ∀ s t f,
      ts_tid_rename f (type_subst s t) =
      type_subst (o_f (ts_tid_rename f) s) (ts_tid_rename f t) := by
  intro s x f
  induction x using t.rec (motive_2 := fun xs =>
      (xs.map (type_subst s)).map (ts_tid_rename f) =
      (xs.map (ts_tid_rename f)).map (type_subst (o_f (ts_tid_rename f) s))) <;>
    simp_all only [ts_tid_rename, type_subst, MAP, List.map_cons, List.map_nil, FLOOKUP, o_f]
  all_goals split <;> simp_all [ts_tid_rename]

/- HOL4: ∀tenvt t f tenv.
  good_remap f ∧
  check_type_names tenvt t ⇒
  ts_tid_rename f (type_name_subst tenvt t) =
  type_name_subst (nsMap (λ(ls,t). (ls,ts_tid_rename f t)) tenvt) t -/
theorem ts_tid_rename_type_name_subst {α : Type} [Nonempty α] :
    ∀ tenvt t f (tenv : α),
      good_remap f ∧
      check_type_names tenvt t →
      ts_tid_rename f (type_name_subst tenvt t) =
      type_name_subst (nsMap (fun (ls,t) => (ls,ts_tid_rename f t)) tenvt) t := by
  rintro a x f _ ⟨hf,h⟩
  have fixed := (Aux.M8PartC.fixedList _ _).mp hf
  simp only [prim_type_nums, List.mem_cons, List.not_mem_nil,or_false] at fixed
  have tu := fixed Ttup_num (by simp)
  have fn := fixed Tfn_num (by simp)
  let b := nsMap (fun (ls,t) => (ls,ts_tid_rename f t)) a
  change _ = type_name_subst b x
  induction x using ast_t.rec (motive_2 := fun xs => EVERY (check_type_names a) xs →
      (xs.map (type_name_subst a)).map (ts_tid_rename f) = xs.map (type_name_subst b)) with
  | Atvar => simp [type_name_subst,ts_tid_rename]
  | Attup xs ih =>
    simp only [type_name_subst,Ttup,ts_tid_rename,tu,MAP,ih (by simpa [check_type_names] using h)]
  | Atfun x y ix iy =>
    rw [check_type_names] at h
    simp [type_name_subst,Tfn,ts_tid_rename,fn,ix h.1,iy h.2]
  | Atapp xs i ih =>
    rw [check_type_names] at h
    specialize ih h.2
    unfold b at *
    simp only [type_name_subst, namespaceProps.nsLookup_nsMap, OPTION_MAP, MAP]
    cases nsLookup a i with
    | none => simp only [Option.map_none,Ttup,ts_tid_rename,tu,ih]
    | some v =>
      cases v
      simp only [Option.map_some, ts_tid_rename_type_subst, Aux.M8PartC.renameZip,ih]
  | nil => rfl
  | cons y ys iy it =>
    rename_i hy
    simp only [List.map_cons, iy hy.1,it hy.2]

/- HOL4: ∀tenvt t.
  check_type_names tenvt t <=>
  check_type_names (nsMap (λ(ls,t). (ls,ts_tid_rename f t)) tenvt) t -/
theorem check_type_names_ts_tid_rename :
    ∀ f,
    ∀ tenvt t,
      check_type_names tenvt t ↔
      check_type_names (nsMap (fun (ls,t) => (ls,ts_tid_rename f t)) tenvt) t := by
  intro f a x
  let b := nsMap (fun (ls,t) => (ls,ts_tid_rename f t)) a
  change check_type_names a x ↔ check_type_names b x
  induction x using ast_t.rec (motive_2 := fun xs =>
      EVERY (check_type_names a) xs ↔ EVERY (check_type_names b) xs) <;>
    simp_all [check_type_names, EVERY, b, namespaceProps.nsLookup_nsMap, OPTION_MAP]
  all_goals split <;> simp_all

/- HOL4: (extend_bij f f s 0 = f) ∧
  (extend_bij f g {} n = f) -/
theorem extend_bij_id :
    ∀ f s g n,
    (extend_bij f f s 0 = f) ∧
      (extend_bij f g EMPTY n = f) := by
  intros
  constructor <;> funext x <;> simp [extend_bij, EMPTY]

/- HOL4: extend_bij (extend_bij f g ids n) h jds (n + m) =
    extend_bij f (extend_bij g h jds m) (ids ∪ jds) n -/
theorem extend_bij_compose :
    ∀ f g ids n h jds m,
    extend_bij (extend_bij f g ids n) h jds (n + m) =
        extend_bij f (extend_bij g h jds m) (UNION ids jds) n := by
  intros
  funext x
  simp [extend_bij, UNION]
  split <;> split <;> simp_all [Nat.add_assoc]

/- HOL4: ∀s t s' t'.
  set_tids_tenv (s' ∪ s) t' ∧
  set_tids_tenv (s' ∪ s) t ⇒
  set_tids_tenv (s' ∪ s) (extend_dec_tenv t' t) -/
theorem set_tids_tenv_extend_dec_tenv :
    ∀ s t s' t',
      set_tids_tenv (UNION s' s) t' ∧
      set_tids_tenv (UNION s' s) t →
      set_tids_tenv (UNION s' s) (extend_dec_tenv t' t) := by
  rintro s t u v ⟨⟨a,b,c⟩,d,e,f⟩
  exact ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨a,d⟩,
    namespaceProps.nsAll_nsAppend _ _ _ ⟨b,e⟩, namespaceProps.nsAll_nsAppend _ _ _ ⟨c,f⟩⟩

/- HOL4: set_tids_tenv tids tenv ⇒
   set_tids_tenv (IMAGE f tids) (remap_tenv f tenv) -/
theorem set_tids_tenv_remap :
    ∀ tids tenv f,
    set_tids_tenv tids tenv →
       set_tids_tenv (IMAGE f tids) (remap_tenv f tenv) := by
  rintro s a f ⟨ht,hc,hv⟩
  simp only [set_tids_tenv, remap_tenv, namespaceProps.nsAll_nsMap]
  refine ⟨fun i x h => Aux.M8PartC.inRenamed f s _ (ht i x h), ?_,
    fun i x h => Aux.M8PartC.inRenamed f s _ (hv i x h)⟩
  intro i x h
  obtain ⟨p,q⟩ := hc i x h
  refine ⟨?_,_,rfl,q⟩
  simp only [Aux.M8PartC.allMem, List.mem_map] at p ⊢
  rintro _ ⟨y,hy,rfl⟩
  exact Aux.M8PartC.inRenamed f s _ (p y hy)

/- HOL4: good_remap f ∧ prim_tids F ids ⇒
  good_remap (extend_bij f g ids n) -/
theorem good_remap_extend_bij :
    ∀ f ids g n,
    good_remap f ∧ prim_tids False ids →
      good_remap (extend_bij f g ids n) := by
  rintro f s g n ⟨hf,hs⟩
  simp only [good_remap, MAP, Aux.M8PartC.fixedList, prim_tids, Aux.M8PartC.allMem] at *
  intro x hx
  rw [extend_bij, if_neg (fun h => (hs x hx).mp h), hf x hx]

/- HOL4: remap_tenv f (extend_dec_tenv t t') =
  extend_dec_tenv (remap_tenv f t) (remap_tenv f t') -/
theorem remap_tenv_extend_dec_tenv :
    ∀ f t t',
    remap_tenv f (extend_dec_tenv t t') =
      extend_dec_tenv (remap_tenv f t) (remap_tenv f t') := by
  intros
  simp [extend_dec_tenv, remap_tenv, namespaceProps.nsMap_nsAppend]

/- HOL4: DISJOINT tids ids ∧
  BIJ f tids (count n) ∧
  BIJ g ids (count (CARD ids)) ⇒
  BIJ (extend_bij f g ids n) (tids ∪ ids) (count (n + CARD ids)) -/
theorem BIJ_extend_bij :
    ∀ tids ids f n g,
    DISJOINT tids ids ∧
      BIJ f tids (count n) ∧
      BIJ g ids (count (CARD ids)) →
      BIJ (extend_bij f g ids n) (UNION tids ids) (count (n + CARD ids)) := by
  rintro s u f n g ⟨hd,hf,hg⟩
  have dis (x) (h : s x) : ¬u x := by
    intro k
    have e : INTER s u x := ⟨h,k⟩
    rw [show INTER s u = EMPTY from hd] at e
    exact e
  have small (x) (h : s x) : f x < n := hf.1.1 x h
  have big (x) (h : u x) : g x < CARD u := hg.1.1 x h
  have into : ∀ x, UNION s u x → count (n + CARD u) (extend_bij f g u n x) := by
    rintro x (h|h)
    · rw [extend_bij, if_neg (dis _ h)]
      exact Nat.lt_of_lt_of_le (small x h) (Nat.le_add_right _ _)
    · rw [extend_bij, if_pos h]
      exact Nat.add_lt_add_left (big x h) n
  refine ⟨⟨into,?_⟩,into,?_⟩
  · rintro x y (a|a) (b|b) eq
    · rw [extend_bij, if_neg (dis _ a), extend_bij, if_neg (dis _ b)] at eq
      exact hf.1.2 _ _ a b eq
    · rw [extend_bij, if_neg (dis _ a), extend_bij, if_pos b] at eq
      have := small _ a
      omega
    · rw [extend_bij, if_pos a, extend_bij, if_neg (dis _ b)] at eq
      have := small _ b
      omega
    · rw [extend_bij, if_pos a, extend_bij, if_pos b] at eq
      exact hg.1.2 _ _ a b (Nat.add_left_cancel eq)
  · intro x hx
    change x < n + CARD u at hx
    by_cases l : x < n
    · obtain ⟨y,hy,rfl⟩ := hf.2.2 x l
      exact ⟨y,.inl hy,if_neg (dis y hy)⟩
    · obtain ⟨y,hy,he⟩ := hg.2.2 (x-n) (show x-n < CARD u by omega)
      refine ⟨y,.inr hy,?_⟩
      rw [extend_bij, if_pos hy,he]; omega

/- HOL4: ∀tids t tids'.
  set_tids_subset tids t ∧ tids ⊆ tids' ⇒
  set_tids_subset tids' t -/
theorem set_tids_subset_mono :
    ∀ tids t tids',
      set_tids_subset tids t ∧ SUBSET tids tids' →
      set_tids_subset tids' t := by
  rintro s t u ⟨h,k⟩ x hx
  exact k _ (h _ hx)

/- HOL4: set_tids_tenv tids tenv ∧ tids ⊆ tids' ⇒
  set_tids_tenv tids' tenv -/
theorem set_tids_tenv_mono :
    ∀ tids tenv tids',
    set_tids_tenv tids tenv ∧ SUBSET tids tids' →
      set_tids_tenv tids' tenv := by
  rintro s a u ⟨⟨ht,hc,hv⟩,h⟩
  refine ⟨fun i x hx => set_tids_subset_mono _ _ _ ⟨ht i x hx,h⟩, ?_,
    fun i x hx => set_tids_subset_mono _ _ _ ⟨hv i x hx,h⟩⟩
  intro i x hx
  obtain ⟨p,q⟩ := hc i x hx
  rw [Aux.M8PartC.allMem] at p
  exact ⟨(Aux.M8PartC.allMem _ _).mpr fun y hy =>
    set_tids_subset_mono _ _ _ ⟨p y hy,h⟩, h _ q⟩

/- HOL4: ∀ts ls t.
  check_freevars ts ls (ts_tid_rename f t) ⇔
  check_freevars ts ls t -/
theorem check_freevars_ts_tid_rename :
    ∀ f,
    ∀ ts ls t,
      check_freevars ts ls (ts_tid_rename f t) ↔
      check_freevars ts ls t := by
  intro f n l x
  induction x using t.rec (motive_2 := fun xs => EVERY (check_freevars n l) (xs.map (ts_tid_rename f)) ↔ EVERY (check_freevars n l) xs) <;>
    simp_all [ts_tid_rename, check_freevars, EVERY]

/- HOL4: ∀t.
  m ∈ set_tids t ∧
  m ≠ n ⇒
  ts_tid_rename (sing_renum m n) t ≠ t ∧
  ∀tvs tvs'.
  ¬tscheme_inst (tvs,ts_tid_rename (sing_renum m n) t) (tvs',t) ∧
  ¬tscheme_inst (tvs',t) (tvs,ts_tid_rename (sing_renum m n) t) -/
theorem sing_renum_NOT_tscheme_inst :
    ∀ m n,
    ∀ t,
      m ∈ set_tids t ∧
      m ≠ n →
      ts_tid_rename (sing_renum m n) t ≠ t ∧
      ∀ tvs tvs',
      ¬tscheme_inst (tvs,ts_tid_rename (sing_renum m n) t) (tvs',t) ∧
      ¬tscheme_inst (tvs',t) (tvs,ts_tid_rename (sing_renum m n) t) := by
  rintro m n x ⟨hm,ne⟩
  let f := sing_renum m n
  have mismatch (s : List t) (y : t) (h : set_tids y m) :
      deBruijn_subst 0 s y ≠ ts_tid_rename f y ∧
      deBruijn_subst 0 s (ts_tid_rename f y) ≠ y := by
    induction y using t.rec (motive_2 := fun xs =>
        BIGUNION (LIST_TO_SET (xs.map set_tids)) m →
        xs.map (deBruijn_subst 0 s) ≠ xs.map (ts_tid_rename f) ∧
        (xs.map (ts_tid_rename f)).map (deBruijn_subst 0 s) ≠ xs) with
    | Tvar | Tvar_db => simp [set_tids,EMPTY] at h
    | Tapp xs i ih =>
      rw [set_tids] at h
      rcases h with rfl | h
      · simp [deBruijn_subst, ts_tid_rename, f, sing_renum, ne, Ne.symm ne]
      · simp [deBruijn_subst, ts_tid_rename, MAP, (ih h).1, (ih h).2] <;>
          simp only [← List.map_map, (ih h).2, false_and, not_false_eq_true, false_implies]
    | nil => simp [BIGUNION,LIST_TO_SET] at *
    | cons z zs iz it =>
      rename_i hw
      obtain ⟨u,hu,hi⟩ := hw
      simp only [List.map_cons,ne_eq,List.cons.injEq]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨fun k => (iz hi).1 k.1,fun k => (iz hi).2 k.1⟩
      · have v := it ⟨u,hu,hi⟩
        exact ⟨fun k => v.1 k.2,fun k => v.2 k.2⟩
  constructor
  · have h := (mismatch [] x hm).1
    have e : deBruijn_subst 0 [] x = x := by
      clear h hm
      induction x using t.rec (motive_2 := fun xs => xs.map (deBruijn_subst 0 []) = xs) <;>
        simp_all [deBruijn_subst, LENGTH, MAP]
    rw [e] at h
    exact Ne.symm h
  · intro a b
    constructor
    · rintro ⟨s,_,_,_,he⟩; exact (mismatch s x hm).1 he
    · rintro ⟨s,_,_,_,he⟩; exact (mismatch s x hm).2 he

/- HOL4: ∀t.
  m ∉ set_tids t ⇒
  ts_tid_rename (sing_renum m n) t = t -/
theorem sing_renum_NOTIN_ID :
    ∀ m n,
    ∀ t,
      m ∉ set_tids t →
      ts_tid_rename (sing_renum m n) t = t := by
  intro m n x h
  apply Aux.M8PartC.fixType
  intro i hi
  exact if_neg (by rintro rfl; exact h hi)

/- HOL4: ∀t.  m ∈ set_tids t ∧ m ≠ n ⇒ ts_tid_rename (sing_renum m n) t ≠ t -/
theorem sing_renum_IN_NOT_ID :
    ∀ m n,
    ∀ t,  m ∈ set_tids t ∧ m ≠ n → ts_tid_rename (sing_renum m n) t ≠ t := by
  rintro m n x ⟨hm,ne⟩ eq
  have h : ∀ y, ts_tid_rename (sing_renum m n) y = y → ¬set_tids y m := by
    intro y
    induction y using t.rec (motive_2 := fun xs =>
        xs.map (ts_tid_rename (sing_renum m n)) = xs →
        ¬BIGUNION (LIST_TO_SET (xs.map set_tids)) m) <;>
      simp_all [ts_tid_rename, set_tids, INSERT, BIGUNION, LIST_TO_SET, EMPTY]
    all_goals unfold sing_renum at *; grind
  exact h _ eq hm

/- HOL4: set_tids_tenv tids tenv ∧
  m ∉ tids ⇒
  tenv_equiv (remap_tenv (sing_renum m n) tenv) (tenv) -/
theorem sing_renum_NOTIN_tenv_ID :
    ∀ tids tenv m n,
    set_tids_tenv tids tenv ∧
      m ∉ tids →
      tenv_equiv (remap_tenv (sing_renum m n) tenv) (tenv) := by
  rintro s a m n ⟨⟨ht,hc,hv⟩,hm⟩
  let f' := sing_renum m n
  have point (x) (h : s x) : f' x = x := if_neg (by rintro rfl; exact hm h)
  have fix {t} (h : set_tids_subset s t) : ts_tid_rename f' t = t :=
    Aux.M8PartC.fixType _ _ fun x hx => point x (h x hx)
  change tenv_equiv (remap_tenv f' a) a
  simp only [tenv_equiv, remap_tenv]
  refine ⟨Aux.M8PartC.mapFixed ?_, Aux.M8PartC.mapFixed ?_, Aux.M8PartC.mapFixed ?_⟩
  · intro i x hx
    simp [fix (ht i x hx)]
  · intro i x hx
    obtain ⟨p,q⟩ := hc i x hx
    have l : x.2.1.map (ts_tid_rename f') = x.2.1 :=
      (Aux.M8PartC.fixedList _ _).mpr fun y hy => fix ((Aux.M8PartC.allMem _ _).mp p y hy)
    simp [l, point _ q]
  · intro i x hx
    simp [fix (hv i x hx)]

/- HOL4: good_remap f ⇒
  (∀tvs tenv p t bindings.
  type_p tvs tenv p t bindings ⇒
  type_p tvs (remap_tenv f tenv) p (ts_tid_rename f t)
    (MAP (λn,t. (n,ts_tid_rename f t)) bindings)) ∧
  (∀tvs tenv ps ts bindings.
  type_ps tvs tenv ps ts bindings ⇒
  type_ps tvs (remap_tenv f tenv) ps (MAP (ts_tid_rename f) ts)
    (MAP (λn,t. (n,ts_tid_rename f t)) bindings)) -/
theorem type_p_ts_tid_rename :
    ∀ f,
    good_remap f →
      (∀ tvs tenv p t bindings,
      type_p tvs tenv p t bindings →
      type_p tvs (remap_tenv f tenv) p (ts_tid_rename f t)
        (MAP (fun (n,t) => (n,ts_tid_rename f t)) bindings)) ∧
      (∀ tvs tenv ps ts bindings,
      type_ps tvs tenv ps ts bindings →
      type_ps tvs (remap_tenv f tenv) ps (MAP (ts_tid_rename f) ts)
        (MAP (fun (n,t) => (n,ts_tid_rename f t)) bindings)) := by
  intro f hf
  have fixed := (Aux.M8PartC.fixedList _ _).mp hf
  simp only [prim_type_nums, List.mem_cons, List.not_mem_nil,or_false] at fixed
  have tu := fixed Ttup_num (by simp)
  have fn := fixed Tfn_num (by simp)
  let B := fun (x : varN × t) => (x.1,ts_tid_rename f x.2)
  have main : ∀ n a p x bs, type_p n a p x bs →
      type_p n (remap_tenv f a) p (ts_tid_rename f x) (bs.map B) := by
    intro n a p x bs h
    induction h using type_p.rec (motive_2 := fun ps ts bs _ =>
        type_ps n (remap_tenv f a) ps (ts.map (ts_tid_rename f)) (bs.map B))
    case pany h => exact .pany ((check_freevars_ts_tid_rename _ _ _ _).mpr h)
    case pvar h => exact .pvar ((check_freevars_ts_tid_rename _ _ _ _).mpr h)
    case pcon_some free len _ look ih =>
      rename_i ts tvs tn ts' bindings deriv
      rw [ts_tid_rename]
      simp only [MAP,List.map_map,Function.comp_def,ts_tid_rename_type_subst,
        Aux.M8PartC.renameZip] at ih
      refine .pcon_some (ts := ts.map (ts_tid_rename f)) (tvs' := tvs) ?_ ?_ ?_ ?_
      · simp only [Aux.M8PartC.allMem,List.mem_map] at free ⊢
        rintro _ ⟨y,hy,rfl⟩
        exact (check_freevars_ts_tid_rename _ _ _ _).mpr (free _ hy)
      · simpa [LENGTH] using len
      · simpa only [MAP,List.map_map,Function.comp_def] using ih
      · simp [remap_tenv,namespaceProps.nsLookup_nsMap,look,OPTION_MAP]
    case pcon_none _ ih =>
      simp only [Ttup, ts_tid_rename, tu]
      exact .pcon_none ih
    case pref _ ih =>
      have ref := fixed Tref_num (by simp)
      simp only [Tref, ts_tid_rename, List.map_cons,List.map_nil,ref]
      exact .pref ih
    case pas _ ih =>
      rw [List.map_append]
      exact .pas ih
    case ptannot free names _ ih =>
      rw [ts_tid_rename_type_name_subst _ _ _ () ⟨hf,names⟩] at ih ⊢
      exact .ptannot free ((check_type_names_ts_tid_rename _ _ _).mp names) ih
    case nil => exact .nil
    case cons _ _ ih it => rw [List.map_append]; exact .cons ih it
    all_goals simp only [Tint,Tchar,Tstring,Tword8,Tword64,ts_tid_rename,List.map_nil,
      fixed Tint_num (by simp),fixed Tchar_num (by simp),fixed Tstring_num (by simp),
      fixed Tword8_num (by simp),fixed Tword64_num (by simp)] <;> constructor
  refine ⟨main,?_⟩
  intro n a ps ts bs h
  induction ps generalizing ts bs with
  | nil => cases h; exact .nil
  | cons p ps ih =>
    cases h with
    | cons hp ht =>
      simp only [MAP,List.map_append,List.map_cons]
      exact .cons (main _ _ _ _ _ hp) (ih _ _ ht)

/- HOL4: good_remap f ⇒
  ∀op ts t.
  type_op op ts t ⇒
  type_op op (MAP (ts_tid_rename f) ts) (ts_tid_rename f t) -/
set_option maxHeartbeats 3000000 in
theorem type_op_ts_tid_rename :
    ∀ f,
    good_remap f →
      ∀ op ts t,
      type_op op ts t →
      type_op op (MAP (ts_tid_rename f) ts) (ts_tid_rename f t) := by
  intro f hf op ts t h
  have fixed := (Aux.M8PartC.fixedList _ _).mp hf
  simp only [prim_type_nums, List.mem_cons, List.not_mem_nil,or_false] at fixed
  have fTbool := fixed Tbool_num (by simp)
  have fTint := fixed Tint_num (by simp)
  have fTchar := fixed Tchar_num (by simp)
  have fTstring := fixed Tstring_num (by simp)
  have fTword8 := fixed Tword8_num (by simp)
  have fTword64 := fixed Tword64_num (by simp)
  have fTdouble := fixed Tdouble_num (by simp)
  have fTword8array := fixed Tword8array_num (by simp)
  have fTfn := fixed Tfn_num (by simp)
  have fTref := fixed Tref_num (by simp)
  have fTtup := fixed Ttup_num (by simp)
  have fTlist := fixed Tlist_num (by simp)
  have fTarray := fixed Tarray_num (by simp)
  have fTvector := fixed Tvector_num (by simp)
  have prim (p : prim_type) : ts_tid_rename f (t_of p) = t_of p := by
    cases p <;> try rename_i sz; cases sz
    all_goals simp [t_of,Tbool,Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,ts_tid_rename,fTbool,fTint,fTchar,fTstring,fTword8,fTword64,fTdouble]
  unfold type_op at h
  split at h <;> try contradiction
  all_goals
    repeat' (first | (obtain ⟨⟨x,hx,hy⟩,h⟩ := h) | (obtain ⟨a,h⟩ := h))
    subst_vars
  all_goals simp [MAP,type_op,prim,Tbool,Tint,Tchar,Tstring,Tword8,Tword8array,Tfn,Tref,Ttup,Tlist,Tarray,Tvector,ts_tid_rename,
    fTbool,fTint,fTchar,fTstring,fTword8,fTword8array,fTfn,fTref,fTtup,fTlist,fTarray,fTvector]
  all_goals first | assumption | (constructor <;> assumption) | (exact ⟨_,rfl⟩) | skip
  rename_i a p
  have hs : EVERY (fun x => x = t_of p) ts := by assumption
  refine ⟨?_,by assumption⟩
  rw [Aux.M8PartC.allMem] at hs ⊢
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  rw [hs x hx, prim]

/- HOL4: ∀tenvE. num_tvs (remap_tenvE f tenvE) = num_tvs tenvE -/
theorem num_tvs_remap_tenvE :
    ∀ f,
    ∀ tenvE, num_tvs (remap_tenvE f tenvE) = num_tvs tenvE := by
  intro f e
  induction e <;> simp_all [remap_tenvE, num_tvs]

/- HOL4: !tenvE.
  remap_tenvE f (tveMask hidden tenvE) =
  tveMask hidden (remap_tenvE f tenvE) -/
theorem remap_tenvE_tveMask :
    ∀ f hidden,
    ∀ tenvE,
      remap_tenvE f (tveMask hidden tenvE) =
      tveMask hidden (remap_tenvE f tenvE) := by
  intro f h e
  induction e <;> simp_all [remap_tenvE, tveMask]
  split <;> simp_all [remap_tenvE]

/- HOL4: ∀n env tenvE.
  remap_tenvE f (bind_var_list n env tenvE) =
  bind_var_list n (MAP (λ(n,t). (n, ts_tid_rename f t)) env) (remap_tenvE f tenvE) -/
theorem remap_tenvE_bind_var_list :
    ∀ f,
    ∀ n env tenvE,
      remap_tenvE f (bind_var_list n env tenvE) =
      bind_var_list n (MAP (fun (n,t) => (n, ts_tid_rename f t)) env) (remap_tenvE f tenvE) := by
  intro f n e b
  induction e <;> simp_all [remap_tenvE, bind_var_list, MAP]

/- HOL4: remap_tenvE f (bind_tvar tvs e) = bind_tvar tvs (remap_tenvE f e) -/
theorem remap_tenvE_bind_tvar :
    ∀ f tvs e,
    remap_tenvE f (bind_tvar tvs e) = bind_tvar tvs (remap_tenvE f e) := by
  intro f n e
  unfold bind_tvar
  split <;> rfl

/- HOL4: ∀skip n t.
  ts_tid_rename f (deBruijn_inc skip n t) =
  deBruijn_inc skip n (ts_tid_rename f t) -/
theorem deBruijn_inc_ts_tid_rename :
    ∀ f,
    ∀ skip n t,
      ts_tid_rename f (deBruijn_inc skip n t) =
      deBruijn_inc skip n (ts_tid_rename f t) := by
  intro f k n x
  induction x using t.rec (motive_2 := fun xs => (xs.map (deBruijn_inc k n)).map (ts_tid_rename f) = (xs.map (ts_tid_rename f)).map (deBruijn_inc k n)) <;>
    simp_all [ts_tid_rename, deBruijn_inc, MAP]
  split <;> simp [ts_tid_rename]

/- HOL4: ∀n tenvE.
  lookup_varE n (remap_tenvE f tenvE)
  = OPTION_MAP (λid,t. (id, ts_tid_rename f t)) (lookup_varE n tenvE) -/
theorem lookup_varE_remap_tenvE :
    ∀ f,
    ∀ n tenvE,
      lookup_varE n (remap_tenvE f tenvE)
      = OPTION_MAP (fun (idx,t) => (idx, ts_tid_rename f t)) (lookup_varE n tenvE) := by
  intro f n e
  cases n with
  | Long => rfl
  | Short x =>
    suffices H : ∀ k, tveLookup x k (remap_tenvE f e) = OPTION_MAP (fun p => (p.1, ts_tid_rename f p.2)) (tveLookup x k e) from H 0
    induction e <;> intro k <;> simp_all [tveLookup, remap_tenvE]
    all_goals first | rfl | split <;> simp_all [OPTION_MAP, deBruijn_inc_ts_tid_rename]

/- HOL4: ∀n targs t.
  ts_tid_rename f (deBruijn_subst n targs t) =
  deBruijn_subst n (MAP (ts_tid_rename f) targs) (ts_tid_rename f t) -/
theorem ts_tid_rename_deBruijn_subst :
    ∀ f,
    ∀ n targs t,
      ts_tid_rename f (deBruijn_subst n targs t) =
      deBruijn_subst n (MAP (ts_tid_rename f) targs) (ts_tid_rename f t) := by
  intro f n args x
  have el (i : Nat) (ts : List t) (h : i < ts.length) :
      ts_tid_rename f (EL i ts) = EL i (ts.map (ts_tid_rename f)) := by
    induction i generalizing ts <;> cases ts <;> simp_all [EL, HD, TL]
  induction x using t.rec (motive_2 := fun xs =>
      (xs.map (deBruijn_subst n args)).map (ts_tid_rename f) =
      (xs.map (ts_tid_rename f)).map (deBruijn_subst n (args.map (ts_tid_rename f)))) <;>
    simp_all only [ts_tid_rename, deBruijn_subst, MAP, List.map_cons, List.map_nil, LENGTH,
      List.length_map]
  split <;> simp_all [ts_tid_rename]
  all_goals first | exact el _ _ (by omega) | split <;> simp [ts_tid_rename]

/- HOL4: good_remap f ⇒
  (∀tvs tenv sa t.
     type_shape tvs tenv sa t ⇒
     type_shape tvs (remap_tenv f tenv) sa (ts_tid_rename f t)) ∧
  (∀tvs tenv sas ts.
     type_shapes tvs tenv sas ts ⇒
     type_shapes tvs (remap_tenv f tenv) sas (MAP (ts_tid_rename f) ts)) -/
theorem type_shape_ts_tid_rename :
    ∀ f,
    good_remap f →
      (∀ tvs tenv sa t,
         type_shape tvs tenv sa t →
         type_shape tvs (remap_tenv f tenv) sa (ts_tid_rename f t)) ∧
      (∀ tvs tenv sas ts,
         type_shapes tvs tenv sas ts →
         type_shapes tvs (remap_tenv f tenv) sas (MAP (ts_tid_rename f) ts)) := by
  intro f hf
  have fixed := (Aux.M8PartC.fixedList _ _).mp hf
  simp only [prim_type_nums, List.mem_cons, List.not_mem_nil,or_false] at fixed
  have fTbool := fixed Tbool_num (by simp)
  have fTint := fixed Tint_num (by simp)
  have fTchar := fixed Tchar_num (by simp)
  have fTstring := fixed Tstring_num (by simp)
  have fTword8 := fixed Tword8_num (by simp)
  have fTword64 := fixed Tword64_num (by simp)
  have fTdouble := fixed Tdouble_num (by simp)
  have fTtup := fixed Ttup_num (by simp)
  have fTlist := fixed Tlist_num (by simp)
  have prim (p : prim_type) : ts_tid_rename f (t_of p) = t_of p := by
    cases p <;> try rename_i sz; cases sz
    all_goals simp [t_of,Tbool,Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,ts_tid_rename,fTbool,fTint,fTchar,fTstring,fTword8,fTword64,fTdouble]
  have main : ∀ n a sa t, type_shape n a sa t →
      type_shape n (remap_tenv f a) sa (ts_tid_rename f t) := by
    intro n a sa
    induction sa using shape_assert.rec (motive_2 := fun sas =>
      ∀ ts, type_shapes n a sas ts →
        type_shapes n (remap_tenv f a) sas (ts.map (ts_tid_rename f))) <;> try intro ty h
    case AnyA => simp [type_shape]
    case PrimA => simp only [type_shape] at h ⊢; rw [h,prim]
    case ConsA =>
      simp only [type_shape] at h ⊢
      obtain ⟨k,bs,p⟩ := h
      exact ⟨k,_,(type_p_ts_tid_rename f hf).1 _ _ _ _ _ p⟩
    case TupleA ih =>
      simp only [type_shape] at h ⊢
      obtain ⟨ts,rfl,q⟩ := h
      exact ⟨_,by simp [Ttup,ts_tid_rename,fTtup],ih _ q⟩
    case ListA ih =>
      simp only [type_shape] at h ⊢
      obtain ⟨t,rfl,q⟩ := h
      exact ⟨_,by simp [Tlist,ts_tid_rename,fTlist],ih _ q⟩
    case nil ty h => cases ty <;> simp_all [type_shapes]
    case cons ih it ty h =>
      cases ty <;> simp only [type_shapes,List.map_cons,List.map_nil] at h ⊢
      exact ⟨ih _ h.1,it _ h.2⟩
  refine ⟨main, ?_⟩
  intro n a sas ts h
  induction sas generalizing ts with
  | nil => cases ts <;> simp_all [type_shapes,MAP]
  | cons s ss ih =>
    cases ts <;> simp only [type_shapes,MAP,List.map_cons,List.map_nil] at h ⊢
    exact ⟨main _ _ _ _ h.1,ih _ h.2⟩

/- HOL4: good_remap f ⇒
  (∀tenv tenvE e t.
    type_e tenv tenvE e t ⇒
    type_e (remap_tenv f tenv) (remap_tenvE f tenvE) e (ts_tid_rename f t)) ∧
  (∀tenv tenvE es ts.
    type_es tenv tenvE es ts ⇒
    type_es (remap_tenv f tenv) (remap_tenvE f tenvE) es (MAP (ts_tid_rename f) ts)) ∧
  (∀tenv tenvE funs env.
    type_funs tenv tenvE funs env ⇒
    type_funs (remap_tenv f tenv) (remap_tenvE f tenvE) funs (MAP (λ(n,t). (n, ts_tid_rename f t)) env)) -/
set_option maxHeartbeats 2500000 in
theorem type_e_ts_tid_rename :
    ∀ f,
    good_remap f →
      (∀ tenv tenvE e t,
        type_e tenv tenvE e t →
        type_e (remap_tenv f tenv) (remap_tenvE f tenvE) e (ts_tid_rename f t)) ∧
      (∀ tenv tenvE es ts,
        type_es tenv tenvE es ts →
        type_es (remap_tenv f tenv) (remap_tenvE f tenvE) es (MAP (ts_tid_rename f) ts)) ∧
      (∀ tenv tenvE funs env,
        type_funs tenv tenvE funs env →
        type_funs (remap_tenv f tenv) (remap_tenvE f tenvE) funs (MAP (fun (n,t) => (n, ts_tid_rename f t)) env)) := by
  intro f hf
  let B := fun (x : varN × t) => (x.1,ts_tid_rename f x.2)
  have fixed := (Aux.M8PartC.fixedList _ _).mp hf
  simp only [prim_type_nums, List.mem_cons, List.not_mem_nil,or_false] at fixed
  have exc : ts_tid_rename f Texn = Texn := by simp [Texn,ts_tid_rename,fixed Texn_num (by simp)]
  have bool : ts_tid_rename f Tbool = Tbool := by simp [Tbool,ts_tid_rename,fixed Tbool_num (by simp)]
  have fn (x y) : ts_tid_rename f (Tfn x y) = Tfn (ts_tid_rename f x) (ts_tid_rename f y) := by
    simp [Tfn,ts_tid_rename,fixed Tfn_num (by simp)]
  have free {v x} (h : check_freevars (num_tvs v) [] x) :
      check_freevars (num_tvs (remap_tenvE f v)) [] (ts_tid_rename f x) := by
    rw [num_tvs_remap_tenvE,check_freevars_ts_tid_rename]; exact h
  have frees {v xs} (h : EVERY (check_freevars (num_tvs v) []) xs) :
      EVERY (check_freevars (num_tvs (remap_tenvE f v)) []) (xs.map (ts_tid_rename f)) := by
    rw [Aux.M8PartC.allMem] at h ⊢
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact free (h y hy)
  have missing {n} {b : List (varN × t)} (h : ALOOKUP b n = none) :
      ALOOKUP (b.map B) n = none := by
    induction b with
    | nil => rfl
    | cons x xs ih => cases x; simp [ALOOKUP,B] at *; split <;> simp_all
  have main : ∀ a v e x, type_e a v e x →
      type_e (remap_tenv f a) (remap_tenvE f v) e (ts_tid_rename f x) := by
    intro a v e x h
    induction h using type_e.rec
      (motive_2 := fun a v es ts _ => type_es (remap_tenv f a) (remap_tenvE f v) es (ts.map (ts_tid_rename f)))
      (motive_3 := fun a v fs bs _ => type_funs (remap_tenv f a) (remap_tenvE f v) fs (bs.map B))
    case raise fr _ ih => rw [exc] at ih; exact .raise (free fr) ih
    case handle bs _ ne hp _ ih it =>
      refine .handle (fun z => (bs z).map B) ih ne ?_ ?_
      · intro z hz
        have h := (type_p_ts_tid_rename _ hf).1 _ _ _ _ _ (hp z hz).2
        rw [exc] at h
        rw [num_tvs_remap_tenvE]
        exact ⟨(hp z hz).1,h⟩
      · intro z hz
        have h := it z hz
        rw [remap_tenvE_bind_var_list] at h
        exact h
    case con_some fr len _ look ih =>
      rename_i tvs tn ts' ts deriv
      rw [ts_tid_rename]
      simp only [MAP,List.map_map,Function.comp_def,ts_tid_rename_type_subst,
        Aux.M8PartC.renameZip] at ih
      refine .con_some (ts := ts.map (ts_tid_rename f)) (tvs := tvs) (frees fr) ?_ ?_ ?_
      · simpa [LENGTH] using len
      · simpa only [MAP,List.map_map,Function.comp_def] using ih
      · simp [remap_tenv,namespaceProps.nsLookup_nsMap,look,OPTION_MAP]
    case con_none _ ih =>
      simp only [Ttup,ts_tid_rename,fixed Ttup_num (by simp)]
      exact .con_none ih
    case var len fr look =>
      rw [ts_tid_rename_deBruijn_subst]
      rename_i n ty args tvs
      refine .var (tvs := tvs) (by simpa [LENGTH,MAP] using len) (frees fr) ?_
      simp only [lookup_var,lookup_varE_remap_tenvE, remap_tenv,
        namespaceProps.nsLookup_nsMap,OPTION_MAP] at look ⊢
      split at look <;> rename_i h <;> simp_all
    case fn fr _ ih => rw [fn]; exact .fn (free fr) ih
    case app _ op fr ih => exact .app ih (type_op_ts_tid_rename _ hf _ _ _ op) (free fr)
    case log _ _ i j => rw [bool] at i j ⊢; exact .log i j
    case «if» _ _ _ i j k => rw [bool] at i; exact .«if» i j k
    case mat bs _ ne hp _ ih it =>
      refine .mat (fun z => (bs z).map B) ih ne ?_ ?_
      · intro z hz
        rw [num_tvs_remap_tenvE]
        exact ⟨(hp z hz).1,(type_p_ts_tid_rename _ hf).1 _ _ _ _ _ (hp z hz).2⟩
      · intro z hz
        have h := it z hz
        rw [remap_tenvE_bind_var_list] at h
        exact h
    case «let» _ _ i j =>
      apply type_e.«let» i
      unfold opt_bind_name at j ⊢
      split <;> simp_all [remap_tenvE]
    case letrec _ _ i j =>
      rw [remap_tenvE_bind_var_list] at i j
      exact .letrec i j
    case tannot fr names _ ih =>
      rw [ts_tid_rename_type_name_subst _ _ _ () ⟨hf,names⟩] at ih ⊢
      exact .tannot fr ((check_type_names_ts_tid_rename _ _ _).mp names) ih
    case lannot _ ih => exact .lannot ih
    case «open» op _ ih =>
      rename_i a' v' path opened e ty deriv
      have h : open_tenv path (remap_tenv f a') = some (remap_tenv f opened) := by
        simp only [open_tenv,remap_tenv,namespaceProps.nsOpen_nsMap,OPTION_MAP] at op ⊢
        split at op <;> simp_all
        split at op <;> simp_all
        split at op <;> simp_all
        subst_vars; exact ⟨rfl,rfl,rfl⟩
      apply type_e.«open» h
      rw [remap_tenv_extend_dec_tenv,remap_tenvE_tveMask] at ih
      have mask : (fun n => IS_SOME (nsLookup (remap_tenv f opened).v (Short n))) =
          (fun n => IS_SOME (nsLookup opened.v (Short n))) := by
        funext n
        simp only [remap_tenv,namespaceProps.nsLookup_nsMap,OPTION_MAP]
        cases nsLookup opened.v (Short n) <;> rfl
      rw [mask]
      exact ih
    case assert _ sh ih =>
      apply type_e.assert ih
      rw [num_tvs_remap_tenvE]
      exact (type_shape_ts_tid_rename _ hf).1 _ _ _ _ sh
    all_goals first | (constructor <;> done) | (rename_i i j; exact .cons i j) |
      (intros; simp only [List.map_cons,B,fn]; apply type_funs.cons
       · rw [← fn]; apply free; assumption
       · assumption
       · assumption
       · apply missing; assumption) |
      (simp only [Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,ts_tid_rename,List.map_nil,
        fixed Tint_num (by simp),fixed Tchar_num (by simp),fixed Tstring_num (by simp),
        fixed Tdouble_num (by simp),fixed Tword8_num (by simp),fixed Tword64_num (by simp)]; constructor)
  refine ⟨main,?_,?_⟩
  · intro a v es ts h
    induction es generalizing ts with
    | nil => cases h; exact .nil
    | cons x xs ih =>
      cases h with
      | cons hx ht => exact .cons (main _ _ _ _ hx) (ih _ ht)
  · intro a v fs ts h
    induction fs generalizing ts with
    | nil => cases h; exact .nil
    | cons x xs ih =>
      cases h with
      | cons fr hx ht l =>
        simp only [MAP,List.map_cons,fn]
        exact .cons (by rw [← fn]; exact free fr) (main _ _ _ _ hx) (ih _ ht) (missing l)

/- HOL4: good_remap f ∧ prim_tids T s ∧ INJ f s t ⇒ good_remap (LINV f s o f) -/
theorem good_remap_LINV :
    ∀ f s t,
    good_remap f ∧ prim_tids True s ∧ INJ f s t → good_remap (LINV f s ∘ f) := by
  rintro f s t ⟨_,hs,h⟩
  simp only [prim_tids, Aux.M8PartC.allMem] at hs
  apply (Aux.M8PartC.fixedList _ _).mpr
  exact fun x hx => Aux.M8PartC.invAt h ((hs x hx).mpr trivial)

/- HOL4: ∀f x. INJ f s t ∧ set_tids_subset s x ⇒ ts_tid_rename (LINV f s) (ts_tid_rename f x) = x -/
theorem ts_tid_rename_LINV :
    ∀ s t,
    ∀ f x, INJ f s t ∧ set_tids_subset s x → ts_tid_rename (LINV f s) (ts_tid_rename f x) = x := by
  rintro s t f x ⟨h,hx⟩
  rw [Aux.M8PartC.combineTypes]
  exact Aux.M8PartC.fixType _ _ fun i hi => Aux.M8PartC.invAt h (hx _ hi)

/- HOL4: BIJ f s t ∧ set_tids_tenv s tenv ⇒
   tenv_equiv (remap_tenv (LINV f s) (remap_tenv f tenv)) tenv -/
theorem remap_tenv_LINV :
    ∀ f s t tenv,
    BIJ f s t ∧ set_tids_tenv s tenv →
       tenv_equiv (remap_tenv (LINV f s) (remap_tenv f tenv)) tenv := by
  rintro f s t a ⟨h,ht,hc,hv⟩
  let f' := LINV f s ∘ f
  have point (x) (hx : s x) : f' x = x := Aux.M8PartC.invAt h.1 hx
  have fix {t} (h : set_tids_subset s t) : ts_tid_rename f' t = t :=
    Aux.M8PartC.fixType _ _ fun x hx => point x (h x hx)
  have eq : remap_tenv (LINV f s) (remap_tenv f a) = remap_tenv f' a := by
    simp [remap_tenv, f', namespaceProps.nsMap_compose, Function.comp_def, Aux.M8PartC.combineTypes]
  rw [eq]
  simp only [tenv_equiv, remap_tenv]
  refine ⟨Aux.M8PartC.mapFixed ?_, Aux.M8PartC.mapFixed ?_, Aux.M8PartC.mapFixed ?_⟩
  · intro i x hx
    simp [fix (ht i x hx)]
  · intro i x hx
    obtain ⟨p,q⟩ := hc i x hx
    have l : x.2.1.map (ts_tid_rename f') = x.2.1 :=
      (Aux.M8PartC.fixedList _ _).mpr fun y hy => fix ((Aux.M8PartC.allMem _ _).mp p y hy)
    simp [l, point _ q]
  · intro i x hx
    simp [fix (hv i x hx)]

/- HOL4: good_remap f ∧ prim_tids T s ∧ BIJ f s t ⇒ good_remap (LINV f s) -/
theorem good_remap_BIJ :
    ∀ f s t,
    good_remap f ∧ prim_tids True s ∧ BIJ f s t → good_remap (LINV f s) := by
  rintro f s t ⟨hf,hs,h⟩
  have a := good_remap_LINV f s t ⟨hf,hs,h.1⟩
  simp only [good_remap, MAP] at hf a ⊢
  rw [← List.map_map,hf] at a
  exact a

/- HOL4: good_remap f ∧ prim_tids T s ∧ INJ f s t ⇒ good_remap (LINVI f s) -/
theorem good_remap_LINVI :
    ∀ f s t,
    good_remap f ∧ prim_tids True s ∧ INJ f s t → good_remap (LINVI f s) := by
  rintro f s t ⟨hf,hs,h⟩
  simp only [good_remap, MAP, Aux.M8PartC.fixedList, prim_tids, Aux.M8PartC.allMem] at *
  intro x hx
  have hx' := (hs x hx).mpr trivial
  have hi : IMAGE f s x := ⟨x,(hf x hx).symm,hx'⟩
  have he : ∃ z, s z ∧ f z = x := ⟨x,hx',hf x hx⟩
  have H := Classical.epsilon_spec he
  rw [LINVI, LINV_OPT, if_pos hi]
  exact h.2 _ _ H.1 hx' (H.2.trans (hf x hx).symm)

/- HOL4: INJ f s t ∧ x ∈ s ⇒ LINVI f s (f x) = x -/
theorem INJ_LINVI {α : Type} [Nonempty α] :
    ∀ (f : α → α) s t x,
    INJ f s t ∧ x ∈ s → LINVI f s (f x) = x := by
  rintro f s t x ⟨h,hx⟩
  have hi : IMAGE f s (f x) := ⟨x,rfl,hx⟩
  have he : ∃ z, s z ∧ f z = f x := ⟨x,hx,rfl⟩
  have H := Classical.epsilon_spec he
  rw [LINVI, LINV_OPT, if_pos hi]
  exact h.2 _ _ H.1 hx H.2

/- HOL4: INJ f s t ∧ (∃x. x ∈ s ∧ f x = y) ⇒
   f (LINVI f s y) = y -/
theorem LINVI_RINV {α : Type} [Nonempty α] :
    ∀ (f : α → α) s t y,
    INJ f s t ∧ (∃ x, x ∈ s ∧ f x = y) →
       f (LINVI f s y) = y := by
  rintro f s t _ ⟨h,x,hx,rfl⟩
  rw [INJ_LINVI f s t x ⟨h,hx⟩]

/- HOL4: ∀f x. INJ f s t ∧ set_tids_subset s x ⇒ ts_tid_rename (LINVI f s) (ts_tid_rename f x) = x -/
theorem ts_tid_rename_LINVI :
    ∀ s t,
    ∀ f x, INJ f s t ∧ set_tids_subset s x → ts_tid_rename (LINVI f s) (ts_tid_rename f x) = x := by
  rintro s t f x ⟨h,hx⟩
  rw [Aux.M8PartC.combineTypes]
  exact Aux.M8PartC.fixType _ _ fun i hi => INJ_LINVI f s t i ⟨h,hx _ hi⟩

/- HOL4: INJ f s t ∧ set_tids_tenv s tenv ⇒
   tenv_equiv (remap_tenv (LINVI f s) (remap_tenv f tenv)) tenv -/
theorem remap_tenv_LINVI :
    ∀ f s t tenv,
    INJ f s t ∧ set_tids_tenv s tenv →
       tenv_equiv (remap_tenv (LINVI f s) (remap_tenv f tenv)) tenv := by
  rintro f s t a ⟨h,ht,hc,hv⟩
  let f' := LINVI f s ∘ f
  have point (x) (hx : s x) : f' x = x := INJ_LINVI _ _ _ _ ⟨h,hx⟩
  have fix {t} (h : set_tids_subset s t) : ts_tid_rename f' t = t :=
    Aux.M8PartC.fixType _ _ fun x hx => point x (h x hx)
  have eq : remap_tenv (LINVI f s) (remap_tenv f a) = remap_tenv f' a := by
    simp [remap_tenv, f', namespaceProps.nsMap_compose, Function.comp_def, Aux.M8PartC.combineTypes]
  rw [eq]
  simp only [tenv_equiv, remap_tenv]
  refine ⟨Aux.M8PartC.mapFixed ?_, Aux.M8PartC.mapFixed ?_, Aux.M8PartC.mapFixed ?_⟩
  · intro i x hx
    simp [fix (ht i x hx)]
  · intro i x hx
    obtain ⟨p,q⟩ := hc i x hx
    have l : x.2.1.map (ts_tid_rename f') = x.2.1 :=
      (Aux.M8PartC.fixedList _ _).mpr fun y hy => fix ((Aux.M8PartC.allMem _ _).mp p y hy)
    simp [l, point _ q]
  · intro i x hx
    simp [fix (hv i x hx)]

/- HOL4: ∀g t f. ts_tid_rename f (ts_tid_rename g t) = ts_tid_rename (f o g) t -/
theorem ts_tid_rename_compose :
    ∀ g t f, ts_tid_rename f (ts_tid_rename g t) = ts_tid_rename (f ∘ g) t := by
  intro g x f
  induction x using t.rec (motive_2 := fun xs => (xs.map (ts_tid_rename g)).map (ts_tid_rename f) = xs.map (ts_tid_rename (f ∘ g))) <;>
    simp_all [ts_tid_rename]

/- HOL4: remap_tenv f (remap_tenv g tenv) = remap_tenv (f o g) tenv -/
theorem remap_tenv_compose :
    ∀ f g tenv,
    remap_tenv f (remap_tenv g tenv) = remap_tenv (f ∘ g) tenv := by
  intro f g a
  simp [remap_tenv, namespaceProps.nsMap_compose, Function.comp_def, ts_tid_rename_compose]

/- HOL4: ∀f t. (ts_tid_rename f t = t ⇔ ∀x. x ∈ set_tids t ⇒ f x = x) -/
theorem ts_tid_rename_eq_id :
    ∀ f t, (ts_tid_rename f t = t ↔ ∀ x, x ∈ set_tids t → f x = x) := by
  intro f x
  have mem : ∀ (s : set type_ident) i, i ∈ s ↔ s i := fun _ _ => Iff.rfl
  induction x using t.rec (motive_2 := fun xs => xs.map (ts_tid_rename f) = xs ↔ ∀ i, BIGUNION (LIST_TO_SET (xs.map set_tids)) i → f i = i) <;>
    simp_all [ts_tid_rename, set_tids, INSERT, BIGUNION, LIST_TO_SET, EMPTY, mem]
  case Tapp => exact and_comm
  case cons =>
    constructor
    · rintro ⟨p,q⟩ i (hi | ⟨_,⟨a,ha,rfl⟩,hi⟩)
      · exact p i hi
      · exact q i a ha hi
    · intro H
      exact ⟨fun i h => H i (.inl h), fun i a ha hi => H i (.inr ⟨_,⟨a,ha,rfl⟩,hi⟩)⟩

/- HOL4: ∀f t g. (ts_tid_rename f t = ts_tid_rename g t ⇔ ∀x. x ∈ set_tids t ⇒ f x = g x) -/
theorem ts_tid_rename_eq_f :
    ∀ f t g, (ts_tid_rename f t = ts_tid_rename g t ↔ ∀ x, x ∈ set_tids t → f x = g x) := by
  intro f x g
  have mem : ∀ (s : set type_ident) i, i ∈ s ↔ s i := fun _ _ => Iff.rfl
  induction x using t.rec (motive_2 := fun xs => xs.map (ts_tid_rename f) = xs.map (ts_tid_rename g) ↔ ∀ i, BIGUNION (LIST_TO_SET (xs.map set_tids)) i → f i = g i) <;>
    simp_all [ts_tid_rename, set_tids, INSERT, BIGUNION, LIST_TO_SET, EMPTY, mem]
  case Tapp => exact and_comm
  case cons =>
    constructor
    · rintro ⟨p,q⟩ i (hi | ⟨_,⟨a,ha,rfl⟩,hi⟩)
      · exact p i hi
      · exact q i a ha hi
    · intro H
      exact ⟨fun i h => H i (.inl h), fun i a ha hi => H i (.inr ⟨_,⟨a,ha,rfl⟩,hi⟩)⟩

/- HOL4: ∀f t1 t2.
    (∀x y.
      x ∈ set_tids t1 ∧ y ∈ set_tids t2 ∧
      f x = f y ⇒ x = y) ∧
    (ts_tid_rename f t1 = ts_tid_rename f t2 )
    ⇒ t1 = t2 -/
theorem inj_ts_tid_rename_eq :
    ∀ f t1 t2,
        (∀ x y,
          x ∈ set_tids t1 ∧ y ∈ set_tids t2 ∧
          f x = f y → x = y) ∧
        (ts_tid_rename f t1 = ts_tid_rename f t2 )
        → t1 = t2 := by
  intro f x
  let ids := fun xs : List t => BIGUNION (LIST_TO_SET (xs.map set_tids))
  have congrArg₂ {α β γ : Type} (g : α → β → γ) {a a' b b'}
      (ha : a = a') (hb : b = b') : g a b = g a' b' := by rw [ha,hb]
  induction x using t.rec (motive_2 := fun xs => ∀ ys,
    (∀ i j, ids xs i ∧ ids ys j ∧ f i = f j → i = j) ∧
      xs.map (ts_tid_rename f) = ys.map (ts_tid_rename f) → xs = ys) with
  | Tvar | Tvar_db =>
    intro y
    cases y <;> simp [ts_tid_rename] <;> grind
  | Tapp xs n ih =>
    rintro y ⟨h,eq⟩
    cases y <;> simp only [ts_tid_rename, t.Tapp.injEq] at eq
    case Tapp ys m =>
      simp only [set_tids] at h
      exact congrArg₂ Tapp (ih ys ⟨fun i j ⟨a,b,c⟩ => h i j ⟨.inr a,.inr b,c⟩,eq.1⟩)
        (h n m ⟨.inl rfl,.inl rfl,eq.2⟩)
    all_goals contradiction
  | nil =>
    rename_i ys hs
    cases ys <;> simp_all
  | cons x xs ih it =>
    rename_i ys hs
    obtain ⟨h,eq⟩ := hs
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      have tail {i z zs} (hi : ids zs i) : ids (z :: zs) i := by
        obtain ⟨u,hu,h⟩ := hi
        exact ⟨u,List.mem_cons_of_mem _ hu,h⟩
      exact congrArg₂ List.cons (ih y ⟨fun i j ⟨a,b,c⟩ =>
        h i j ⟨⟨_,List.mem_cons_self,a⟩,⟨_,List.mem_cons_self,b⟩,c⟩,eq.1⟩)
        (it ys ⟨fun i j ⟨a,b,c⟩ => h i j ⟨tail a,tail b,c⟩,eq.2⟩)

/- HOL4: m ∉ tids ∧ prim_tids T tids ∧
  type_p tvs tenv p t bindings ∧
  set_tids_tenv tids tenv
  ⇒
  type_p tvs tenv p (ts_tid_rename (sing_renum m n) t)
  (MAP (λ(nn,t). (nn,ts_tid_rename (sing_renum m n) t)) bindings) -/
theorem type_p_ts_tid_rename_sing_renum :
    ∀ m tids tvs tenv p t bindings n,
    m ∉ tids ∧ prim_tids True tids ∧
      type_p tvs tenv p t bindings ∧
      set_tids_tenv tids tenv
      →
      type_p tvs tenv p (ts_tid_rename (sing_renum m n) t)
      (MAP (fun (nn,t) => (nn,ts_tid_rename (sing_renum m n) t)) bindings) := by
  rintro m s tv a p t b n ⟨hm,hp,h,ha⟩
  have good : good_remap (sing_renum m n) := by
    apply (Aux.M8PartC.fixedList _ _).mpr
    intro i hi
    exact if_neg (by rintro rfl; exact hm (((Aux.M8PartC.allMem _ _).mp hp _ hi).mpr trivial))
  exact type_p_tenv_equiv.1 _ _ _ _ _ ((type_p_ts_tid_rename _ good).1 _ _ _ _ _ h)
    a (sing_renum_NOTIN_tenv_ID s a m n ⟨ha,hm⟩)

/- HOL4: m ∉ tids ∧ prim_tids T tids ∧
  type_e tenv tenvE e t ∧
  set_tids_tenv tids tenv
  ⇒
  type_e tenv (remap_tenvE (sing_renum m n) tenvE) e (ts_tid_rename (sing_renum m n) t) -/
theorem type_e_ts_tid_rename_sing_renum :
    ∀ m tids tenv tenvE e t n,
    m ∉ tids ∧ prim_tids True tids ∧
      type_e tenv tenvE e t ∧
      set_tids_tenv tids tenv
      →
      type_e tenv (remap_tenvE (sing_renum m n) tenvE) e (ts_tid_rename (sing_renum m n) t) := by
  rintro m s a b e t n ⟨hm,hp,h,ha⟩
  have good : good_remap (sing_renum m n) := by
    apply (Aux.M8PartC.fixedList _ _).mpr
    intro i hi
    exact if_neg (by rintro rfl; exact hm (((Aux.M8PartC.allMem _ _).mp hp _ hi).mpr trivial))
  exact type_e_tenv_equiv.1 _ _ _ _ ((type_e_ts_tid_rename _ good).1 _ _ _ _ h)
    a (sing_renum_NOTIN_tenv_ID s a m n ⟨ha,hm⟩)

/- HOL4: m ∉ tids ∧ prim_tids T tids ∧
  type_funs tenv tenvE funs res ∧
  set_tids_tenv tids tenv
  ⇒
  type_funs tenv (remap_tenvE (sing_renum m n) tenvE) funs
    (MAP (λ(z,t). (z, ts_tid_rename (sing_renum m n) t)) res) -/
theorem type_funs_ts_tid_rename_sing_renum :
    ∀ m tids tenv tenvE funs res n,
    m ∉ tids ∧ prim_tids True tids ∧
      type_funs tenv tenvE funs res ∧
      set_tids_tenv tids tenv
      →
      type_funs tenv (remap_tenvE (sing_renum m n) tenvE) funs
        (MAP (fun (z,t) => (z, ts_tid_rename (sing_renum m n) t)) res) := by
  rintro m s a b fs r n ⟨hm,hp,h,ha⟩
  have good : good_remap (sing_renum m n) := by
    apply (Aux.M8PartC.fixedList _ _).mpr
    intro i hi
    exact if_neg (by rintro rfl; exact hm (((Aux.M8PartC.allMem _ _).mp hp _ hi).mpr trivial))
  exact type_e_tenv_equiv.2.2 _ _ _ _ ((type_e_ts_tid_rename _ good).2.2 _ _ _ _ h)
    a (sing_renum_NOTIN_tenv_ID s a m n ⟨ha,hm⟩)

/- HOL4: prim_tids T tids ∧
  set_tids_tenv tids tenv ∧
  type_p tvs tenv p t bindings ∧
  type_e tenv (bind_tvar tvs Empty) e t ∧
  (∀tvs' bindings' t'.
      type_p tvs' tenv p t' bindings' ∧
      type_e tenv (bind_tvar tvs' Empty) e t' ⇒
      LIST_REL tscheme_inst
        (MAP SND (MAP (λ(n,t). (n,tvs',t)) bindings'))
        (MAP SND (MAP (λ(n,t). (n,tvs,t)) bindings))) ⇒
  ∀p_1 p_2. MEM (p_1,p_2) bindings ⇒ set_tids_subset tids p_2 -/
theorem type_pe_bindings_tids :
    ∀ tids tenv tvs p t bindings e,
    prim_tids True tids ∧
      set_tids_tenv tids tenv ∧
      type_p tvs tenv p t bindings ∧
      type_e tenv (bind_tvar tvs .Empty) e t ∧
      (∀ tvs' bindings' t',
          type_p tvs' tenv p t' bindings' ∧
          type_e tenv (bind_tvar tvs' .Empty) e t' →
          LIST_REL tscheme_inst
            (MAP Prod.snd (MAP (fun (n,t) => (n,tvs',t)) bindings'))
            (MAP Prod.snd (MAP (fun (n,t) => (n,tvs,t)) bindings))) →
      ∀ p_1 p_2, MEM (p_1,p_2) bindings → set_tids_subset tids p_2 := by
  rintro s a n p t bs e ⟨prim,good,hp,he,inst⟩ name x hx m hm
  apply Classical.byContradiction
  intro hn
  have P := type_p_ts_tid_rename_sing_renum m s n a p t bs (m+1) ⟨hn,prim,hp,good⟩
  have E := type_e_ts_tid_rename_sing_renum m s a _ e t (m+1) ⟨hn,prim,he,good⟩
  rw [remap_tenvE_bind_tvar,remap_tenvE] at E
  have h := inst n _ _ ⟨P,E⟩
  have bad := ((sing_renum_NOT_tscheme_inst m (m+1) x ⟨hm,Nat.ne_of_lt (Nat.lt_succ_self m)⟩).2 n n).1
  clear P E inst hp
  induction bs with
  | nil => simp [MEM] at hx
  | cons y ys ih =>
    simp only [MAP,List.map_cons,LIST_REL] at h
    rcases List.mem_cons.mp hx with rfl|hx
    · exact bad h.1
    · exact ih hx h.2

/- HOL4: type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs Empty)) funs bindings ∧
   set_tids_tenv tids tenv ∧ prim_tids T tids ∧
   (∀tvs' bindings'.
     type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs' Empty)) funs bindings' ⇒
     LIST_REL tscheme_inst (MAP (λx. (tvs', SND x)) bindings')
       (MAP (λx. (tvs, SND x)) bindings))
   ⇒
   EVERY (set_tids_subset tids o SND) bindings -/
theorem type_funs_bindings_tids :
    ∀ tenv bindings tvs funs tids,
    type_funs tenv (bind_var_list 0 bindings (bind_tvar tvs .Empty)) funs bindings ∧
       set_tids_tenv tids tenv ∧ prim_tids True tids ∧
       (∀ tvs' bindings',
         type_funs tenv (bind_var_list 0 bindings' (bind_tvar tvs' .Empty)) funs bindings' →
         LIST_REL tscheme_inst (MAP (fun x => (tvs', Prod.snd x)) bindings')
           (MAP (fun x => (tvs, Prod.snd x)) bindings))
       →
       EVERY (set_tids_subset tids ∘ Prod.snd) bindings := by
  rintro a bs n fs s ⟨hf,good,prim,inst⟩
  rw [Aux.M8PartC.allMem]
  intro x hx m hm
  apply Classical.byContradiction
  intro hn
  have F := type_funs_ts_tid_rename_sing_renum m s a _ fs bs (m+1) ⟨hn,prim,hf,good⟩
  rw [remap_tenvE_bind_var_list,remap_tenvE_bind_tvar,remap_tenvE] at F
  have h := inst n _ F
  have bad := ((sing_renum_NOT_tscheme_inst m (m+1) x.2 ⟨hm,Nat.ne_of_lt (Nat.lt_succ_self m)⟩).2 n n).1
  clear F inst hf
  induction bs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [MAP,List.map_cons,LIST_REL] at h
    rcases List.mem_cons.mp hx with rfl|hx
    · exact bad h.1
    · exact ih hx h.2

/- HOL4: prim_tids T tids ∧
   set_tids_tenv tids tenv ∧
   type_p 0 tenv p t bindings ∧
   type_e tenv Empty e t ∧
   type_pe_determ tenv Empty p e ⇒
   ∀p_1 p_2. MEM (p_1,p_2) bindings ⇒ set_tids_subset tids p_2 -/
theorem type_pe_bindings_tids_0 :
    ∀ tids tenv p t bindings e,
    prim_tids True tids ∧
       set_tids_tenv tids tenv ∧
       type_p 0 tenv p t bindings ∧
       type_e tenv .Empty e t ∧
       type_pe_determ tenv .Empty p e →
       ∀ p_1 p_2, MEM (p_1,p_2) bindings → set_tids_subset tids p_2 := by
  rintro s a p t bs e ⟨prim,good,hp,he,det⟩ name x hx m hm
  apply Classical.byContradiction
  intro hn
  have P := type_p_ts_tid_rename_sing_renum m s 0 a p t bs (m+1) ⟨hn,prim,hp,good⟩
  have E := type_e_ts_tid_rename_sing_renum m s a _ e t (m+1) ⟨hn,prim,he,good⟩
  have h := det _ _ _ _ ⟨P,E,hp,he⟩
  exact sing_renum_IN_NOT_ID m (m+1) x ⟨hm,Nat.ne_of_lt (Nat.lt_succ_self m)⟩
    (congrArg Prod.snd ((Aux.M8PartC.fixedList _ _).mp h (name,x) hx))

/- HOL4: type_pe_determ tenv Empty p e ∧
   good_remap f ∧
   prim_tids T tids ∧
   BIJ f tids (count n) ∧
   set_tids_tenv tids tenv
   ⇒
   type_pe_determ_canon n (remap_tenv f tenv) Empty p e -/
theorem type_pe_determ_remap :
    ∀ tenv p e f tids n,
    type_pe_determ tenv .Empty p e ∧
       good_remap f ∧
       prim_tids True tids ∧
       BIJ f tids (count n) ∧
       set_tids_tenv tids tenv
       →
       type_pe_determ_canon n (remap_tenv f tenv) .Empty p e := by
  rintro a p e f s n ⟨hd,hf,hp,hb,ha⟩ t1 b1 t2 b2 ⟨p1,e1,s1,p2,e2,s2⟩
  let g := LINV f s
  let mapB := fun (q : type_ident → type_ident) (b : List (varN × t)) =>
    MAP (fun (x,t) => (x,ts_tid_rename q t)) b
  have hg := good_remap_BIJ _ _ _ ⟨hf,hp,hb⟩
  have eq := remap_tenv_LINV _ _ _ _ ⟨hb,ha⟩
  have back {t b} (P : type_p 0 (remap_tenv f a) p t b)
      (E : type_e (remap_tenv f a) .Empty e t) :
      type_p 0 a p (ts_tid_rename g t) (mapB g b) ∧ type_e a .Empty e (ts_tid_rename g t) :=
    ⟨type_p_tenv_equiv.1 _ _ _ _ _ ((type_p_ts_tid_rename g hg).1 _ _ _ _ _ P) _ eq,
     type_e_tenv_equiv.1 _ _ _ _ ((type_e_ts_tid_rename g hg).1 _ _ _ _ E) _ eq⟩
  have rev (b : List (varN × t)) (h : EVERY (fun x => set_tids_subset (count n) x.2) b) :
      mapB f (mapB g b) = b := by
    unfold mapB MAP
    rw [List.map_map]
    apply (Aux.M8PartC.fixedList _ _).mpr
    rintro ⟨x,t⟩ hx
    have ht := (Aux.M8PartC.allMem _ _).mp h _ hx
    simp only [Function.comp_apply,Prod.mk.injEq,true_and,ts_tid_rename_compose]
    apply Aux.M8PartC.fixType
    intro i hi
    obtain ⟨j,hj,rfl⟩ := hb.2.2 i (ht _ hi)
    exact congrArg f (Aux.M8PartC.invAt hb.1 hj)
  have h := hd _ _ _ _ ⟨(back p1 e1).1,(back p1 e1).2,back p2 e2⟩
  exact (rev b1 s1).symm.trans ((congrArg (mapB f) h).trans (rev b2 s2))

/- HOL4: ∀tenvt xs type_identities tids.
  prim_tids T tids ∧
  nsAll (λi (ls,t). set_tids_subset (tids ∪ set type_identities) t) tenvt ∧
  LENGTH xs = LENGTH type_identities ⇒
  nsAll ((λi (ls,ts,tid).
    EVERY (λt. set_tids_subset (tids ∪ set type_identities) t) ts ∧
    (tid ∈ tids ∨ MEM tid type_identities)))
    (build_ctor_tenv tenvt xs type_identities) -/
theorem build_ctor_tenv_type_identities {α β γ μ : Type} :
    ∀ tenvt xs type_identities tids,
      prim_tids True tids ∧
      nsAll (fun i (ls,t) => set_tids_subset (UNION tids (LIST_TO_SET type_identities)) t) tenvt ∧
      LENGTH xs = LENGTH type_identities →
      nsAll ((fun i (ls,ts,tid) =>
        EVERY (fun t => set_tids_subset (UNION tids (LIST_TO_SET type_identities)) t) ts ∧
        (tid ∈ tids ∨ MEM tid type_identities)))
        (build_ctor_tenv (α := α) (β := β) (γ := γ) (μ := μ) tenvt xs type_identities) := by
  rintro env xs ids tids ⟨hp,he,hl⟩
  let s := UNION tids (LIST_TO_SET ids)
  have prim : prim_tids True s := by
    apply (Aux.M8PartC.allMem _ _).mpr
    intro x hx
    exact ⟨fun _ => trivial, fun _ => Or.inl (((Aux.M8PartC.allMem _ _).mp hp x hx).mpr trivial)⟩
  have sub (t : ast_t) : set_tids_subset s (type_name_subst env t) :=
    set_tids_subset_type_name_subst env t s ⟨prim,he⟩
  have mem : ∀ x ∈ ids, s x := fun _ h => Or.inr h
  change nsAll (fun _ (p : β × List t × Nat) => EVERY (set_tids_subset s) p.2.1 ∧ s p.2.2) _
  clear hl he prim
  generalize ids = ys at mem ⊢
  induction xs generalizing ys with
  | nil =>
    cases ys <;> rw [build_ctor_tenv.eq_def] <;> exact namespaceProps.nsAll_nsEmpty _
  | cons td xs ih =>
    rcases td with ⟨vs,tn,cs⟩
    cases ys with
    | nil => rw [build_ctor_tenv.eq_def]; exact namespaceProps.nsAll_nsEmpty _
    | cons i ys =>
      rw [build_ctor_tenv.eq_def]
      apply namespaceProps.nsAll_nsAppend
      refine ⟨ih ys (fun j hj => mem j (List.mem_cons_of_mem _ hj)), ?_⟩
      apply namespaceProps.nsAll_alist_to_ns
      apply (Aux.M8PartC.allMem _ _).mpr
      intro p h
      simp only [REVERSE, MAP, List.mem_reverse, List.mem_map] at h
      obtain ⟨⟨n,ts⟩,_,rfl⟩ := h
      refine ⟨(Aux.M8PartC.allMem _ _).mpr ?_,mem i (by simp)⟩
      intro t ht
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      exact sub x

/- HOL4: FINITE s /\ FINITE t /\ DISJOINT s t
    ==> CARD (s UNION t) = CARD s + CARD t -/
theorem DISJOINT_CARD_UNION {α : Type} :
    ∀ (s t : set α),
    FINITE s ∧ FINITE t ∧ DISJOINT s t
        → CARD (UNION s t) = CARD s + CARD t := by
  rintro s t ⟨hs,ht,hd⟩
  obtain ⟨xs,hx,ex⟩ := Aux.FINITE_list hs
  obtain ⟨ys,hy,ey⟩ := Aux.FINITE_list ht
  have dis : ∀ x ∈ xs, x ∉ ys := by
    intro x a b
    have h : INTER s t x := ⟨(ex x).mpr a,(ey x).mpr b⟩
    rw [show INTER s t = EMPTY from hd] at h
    exact h
  have nodup : (xs ++ ys).Nodup := by
    clear ex
    induction xs with
    | nil => exact hy
    | cons a xs ih =>
      simp only [List.cons_append,List.nodup_cons,List.mem_append,not_or] at *
      exact ⟨⟨hx.1,dis a List.mem_cons_self⟩,ih hx.2 fun x h => dis x (List.mem_cons_of_mem a h)⟩
  rw [Aux.CARD_eq s xs hx ex,Aux.CARD_eq t ys hy ey,Aux.CARD_eq _ _ nodup]
  · exact List.length_append
  · intro x; simp [UNION,ex,ey]

theorem _root_.Aux.M8PartC.nsEqTrans {α β γ : Type} {a b c : «namespace» α β γ}
    (h : nsAll2 (fun _ x y => x = y) a b) (g : nsAll2 (fun _ x y => x = y) b c) :
    nsAll2 (fun _ x y => x = y) a c := by
  refine ⟨⟨fun i x hx => ?_, fun p hp => h.1.2 p (g.1.2 p hp)⟩,
    ⟨fun i x hx => ?_, fun p hp => g.2.2 p (h.2.2 p hp)⟩⟩
  · obtain ⟨y,hy,rfl⟩ := h.1.1 i x hx; exact g.1.1 i _ hy
  · obtain ⟨y,hy,rfl⟩ := g.2.1 i x hx; exact h.2.1 i _ hy

theorem _root_.Aux.M8PartC.equivTrans {a b c : type_env} (h : tenv_equiv a b) (g : tenv_equiv b c) :
    tenv_equiv a c :=
  ⟨Aux.M8PartC.nsEqTrans h.1 g.1, Aux.M8PartC.nsEqTrans h.2.1 g.2.1, Aux.M8PartC.nsEqTrans h.2.2 g.2.2⟩

theorem _root_.Aux.M8PartC.nsEqRefl {α β γ : Type} (a : «namespace» α β γ) :
    nsAll2 (fun _ x y => x = y) a a :=
  ⟨⟨fun _ x h => ⟨x,h,rfl⟩, fun _ h => h⟩, ⟨fun _ x h => ⟨x,h,rfl⟩, fun _ h => h⟩⟩

theorem _root_.Aux.M8PartC.mapAgree {α β γ : Type} {e : «namespace» α β γ} {f g : γ → γ}
    (h : nsAll (fun _ x => f x = g x) e) : nsAll2 (fun _ x y => x = y) (nsMap f e) (nsMap g e) := by
  have eq (i) : nsLookup (nsMap f e) i = nsLookup (nsMap g e) i := by
    rw [namespaceProps.nsLookup_nsMap, namespaceProps.nsLookup_nsMap]
    cases he : nsLookup e i with
    | none => rfl
    | some x => simp [OPTION_MAP, h i x he]
  have modEq (p) : nsLookupMod (nsMap f e) p = none ↔ nsLookupMod (nsMap g e) p = none := by
    rw [namespaceProps.nsLookupMod_nsMap, namespaceProps.nsLookupMod_nsMap]
    cases nsLookupMod e p <;> simp [OPTION_MAP]
  exact ⟨⟨fun i x hx => ⟨x,(eq i).symm.trans hx,rfl⟩, fun p => (modEq p).mpr⟩,
    ⟨fun i x hx => ⟨x,(eq i).trans hx,rfl⟩,fun p => (modEq p).mp⟩⟩

theorem _root_.Aux.M8PartC.agree {s : set type_ident} {a : type_env} {f g : type_ident → type_ident}
    (h : set_tids_tenv s a) (e : ∀ x, s x → f x = g x) :
    tenv_equiv (remap_tenv f a) (remap_tenv g a) := by
  have ty (x : t) (hx : set_tids_subset s x) : ts_tid_rename f x = ts_tid_rename g x :=
    (ts_tid_rename_eq_f f x g).mpr fun i hi => e i (hx i hi)
  refine ⟨Aux.M8PartC.mapAgree ?_, Aux.M8PartC.mapAgree ?_, Aux.M8PartC.mapAgree ?_⟩
  · intro i x hx
    simp only [ty _ (h.1 i x hx)]
  · intro i x hx
    obtain ⟨p,q⟩ := h.2.1 i x hx
    have l : x.2.1.map (ts_tid_rename f) = x.2.1.map (ts_tid_rename g) :=
      List.map_congr_left fun y hy => ty y ((Aux.M8PartC.allMem _ _).mp p y hy)
    simp only [l, e _ q]
  · intro i x hx
    simp only [ty _ (h.2.2 i x hx)]

abbrev _root_.Aux.M8PartC.renameB (f : type_ident → type_ident) (bs : List (varN × t)) :
    List (varN × t) := MAP (fun (n,t) => (n,ts_tid_rename f t)) bs

/-- What the induction hypotheses of `type_d_type_d_canon` say about the environments. -/
structure _root_.Aux.M8PartC.Mapped (s : set type_ident) (f : type_ident → type_ident) (n : Nat)
    (a b : type_env) : Prop where
  tids : set_tids_tenv s a
  bij : BIJ f s (count n)
  prim : prim_tids True s
  good : good_remap f
  equiv : tenv_equiv (remap_tenv f a) b

section
open Aux.M8PartC
variable {s : set type_ident} {f : type_ident → type_ident} {n : Nat} {a b : type_env}

theorem _root_.Aux.M8PartC.fwdP (M : Mapped s f n a b) {m p t bs} (h : type_p m a p t bs) :
    type_p m b p (ts_tid_rename f t) (renameB f bs) :=
  type_p_tenv_equiv.1 _ _ _ _ _ ((type_p_ts_tid_rename f M.good).1 _ _ _ _ _ h) _ M.equiv
theorem _root_.Aux.M8PartC.fwdE (M : Mapped s f n a b) {v e t} (h : type_e a v e t) :
    type_e b (remap_tenvE f v) e (ts_tid_rename f t) :=
  type_e_tenv_equiv.1 _ _ _ _ ((type_e_ts_tid_rename f M.good).1 _ _ _ _ h) _ M.equiv
theorem _root_.Aux.M8PartC.fwdF (M : Mapped s f n a b) {v fs bs} (h : type_funs a v fs bs) :
    type_funs b (remap_tenvE f v) fs (renameB f bs) :=
  type_e_tenv_equiv.2.2 _ _ _ _ ((type_e_ts_tid_rename f M.good).2.2 _ _ _ _ h) _ M.equiv

theorem _root_.Aux.M8PartC.backGood (M : Mapped s f n a b) : good_remap (LINV f s) :=
  good_remap_BIJ _ _ _ ⟨M.good,M.prim,M.bij⟩
theorem _root_.Aux.M8PartC.backEquiv (M : Mapped s f n a b) :
    tenv_equiv (remap_tenv (LINV f s) (remap_tenv f a)) a :=
  remap_tenv_LINV _ _ _ _ ⟨M.bij,M.tids⟩
theorem _root_.Aux.M8PartC.backP (M : Mapped s f n a b) {m p t bs} (h : type_p m b p t bs) :
    type_p m a p (ts_tid_rename (LINV f s) t) (renameB (LINV f s) bs) :=
  type_p_tenv_equiv.1 _ _ _ _ _ ((type_p_ts_tid_rename _ (backGood M)).1 _ _ _ _ _
    (type_p_tenv_equiv.1 _ _ _ _ _ h _ (tenv_equiv_sym _ _ M.equiv))) _ (backEquiv M)
theorem _root_.Aux.M8PartC.backE (M : Mapped s f n a b) {v e t} (h : type_e b v e t) :
    type_e a (remap_tenvE (LINV f s) v) e (ts_tid_rename (LINV f s) t) :=
  type_e_tenv_equiv.1 _ _ _ _ ((type_e_ts_tid_rename _ (backGood M)).1 _ _ _ _
    (type_e_tenv_equiv.1 _ _ _ _ h _ (tenv_equiv_sym _ _ M.equiv))) _ (backEquiv M)
theorem _root_.Aux.M8PartC.backF (M : Mapped s f n a b) {v fs bs} (h : type_funs b v fs bs) :
    type_funs a (remap_tenvE (LINV f s) v) fs (renameB (LINV f s) bs) :=
  type_e_tenv_equiv.2.2 _ _ _ _ ((type_e_ts_tid_rename _ (backGood M)).2.2 _ _ _ _
    (type_e_tenv_equiv.2.2 _ _ _ _ h _ (tenv_equiv_sym _ _ M.equiv))) _ (backEquiv M)

theorem _root_.Aux.M8PartC.roundTrip (M : Mapped s f n a b) (x : t) (h : set_tids_subset (count n) x) :
    ts_tid_rename f (ts_tid_rename (LINV f s) x) = x := by
  rw [ts_tid_rename_compose]
  apply Aux.M8PartC.fixType
  intro i hi
  obtain ⟨j,hj,rfl⟩ := M.bij.2.2 i (h _ hi)
  exact congrArg f (Aux.M8PartC.invAt M.bij.1 hj)

theorem _root_.Aux.M8PartC.instRename (f : type_ident → type_ident) {m k : Nat} {x y : t}
    (h : tscheme_inst (m,x) (k,y)) : tscheme_inst (m,ts_tid_rename f x) (k,ts_tid_rename f y) := by
  obtain ⟨ts,l,free,frees,rfl⟩ := h
  refine ⟨MAP (ts_tid_rename f) ts, by simpa [LENGTH,MAP] using l,
    (check_freevars_ts_tid_rename _ _ _ _).mpr free, ?_, (ts_tid_rename_deBruijn_subst _ _ _ _).symm⟩
  rw [Aux.M8PartC.allMem] at frees ⊢
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact (check_freevars_ts_tid_rename _ _ _ _).mpr (frees w hw)

theorem _root_.Aux.M8PartC.instBack (f g : type_ident → type_ident) (m k : Nat) :
    ∀ xs ys : List (varN × t), (∀ x ∈ xs, ts_tid_rename f (ts_tid_rename g x.2) = x.2) →
      EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs m (renameB g xs))) (MAP Prod.snd (tenv_add_tvs k ys)) →
      EVERY2 tscheme_inst (MAP Prod.snd (tenv_add_tvs m xs)) (MAP Prod.snd (tenv_add_tvs k (renameB f ys))) := by
  intro xs
  induction xs with
  | nil => intro ys _ h; cases ys <;> simp_all [tenv_add_tvs, MAP, LIST_REL]
  | cons x xs ih =>
    intro ys hx h
    cases ys with
    | nil => simp [tenv_add_tvs, MAP, LIST_REL] at h
    | cons y ys =>
      simp only [tenv_add_tvs, MAP, List.map_cons, LIST_REL] at h ⊢
      refine ⟨?_, ih ys (fun z hz => hx z (List.mem_cons_of_mem _ hz)) h.2⟩
      have := Aux.M8PartC.instRename f h.1
      rw [hx x List.mem_cons_self] at this
      exact this

theorem _root_.Aux.M8PartC.remapVals (f : type_ident → type_ident) (m : Nat) (bs : List (varN × t)) :
    remap_tenv f { v := alist_to_ns (tenv_add_tvs m bs), c := nsEmpty, t := nsEmpty } =
      { v := alist_to_ns (tenv_add_tvs m (renameB f bs)), c := nsEmpty, t := nsEmpty } := by
  simp [remap_tenv, Aux.PD_nsMap_alist, namespaceProps.nsMap_nsEmpty, tenv_add_tvs, MAP, Function.comp_def]

theorem _root_.Aux.M8PartC.valTids (s : set type_ident) (m : Nat) (bs : List (varN × t))
    (h : ∀ x t, MEM (x,t) bs → set_tids_subset s t) :
    set_tids_tenv s { v := alist_to_ns (tenv_add_tvs m bs), c := nsEmpty, t := nsEmpty } := by
  refine ⟨namespaceProps.nsAll_nsEmpty _, namespaceProps.nsAll_nsEmpty _, ?_⟩
  apply namespaceProps.nsAll_alist_to_ns
  rw [Aux.M8PartC.allMem]
  intro p hp
  obtain ⟨⟨x,t⟩,hx,rfl⟩ := List.mem_map.mp hp
  exact h x t hx

theorem _root_.Aux.M8PartC.sndAdd (m : Nat) (bs : List (varN × t)) :
    MAP Prod.snd (tenv_add_tvs m bs) = MAP (fun x => (m,x.2)) bs := by
  simp [tenv_add_tvs, MAP, Function.comp_def]

theorem _root_.Aux.M8PartC.unionEmpty {α : Type} (s : set α) : UNION s EMPTY = s := by
  funext x; simp [UNION, EMPTY]

theorem _root_.Aux.M8PartC.cardEmpty {α : Type} : CARD (EMPTY : set α) = 0 :=
  Aux.CARD_eq EMPTY [] List.nodup_nil (fun x => by simp [EMPTY])

/-- The conclusion of `type_d_type_d_canon`, for a canonical judgement `R` of declarations. -/
abbrev _root_.Aux.M8PartC.Result (R : Nat → type_env → Prop) (s : set type_ident)
    (f : type_ident → type_ident) (n : Nat) (ids : set type_ident) (a' : type_env) : Prop :=
  ∃ g b', set_tids_tenv (UNION s ids) a' ∧ prim_tids False ids ∧ FINITE ids ∧
    BIJ g ids (count (CARD ids)) ∧ R (CARD ids) b' ∧ tenv_equiv (remap_tenv (extend_bij f g ids n) a') b'

theorem _root_.Aux.M8PartC.leaf {R : Nat → type_env → Prop} {a' b' : type_env} (h1 : set_tids_tenv s a')
    (h2 : R 0 b') (h3 : tenv_equiv (remap_tenv f a') b') : Result R s f n EMPTY a' := by
  refine ⟨id, b', by rwa [unionEmpty], ?_, .empty, ?_, by rwa [cardEmpty], ?_⟩
  · rw [prim_tids, Aux.M8PartC.allMem]
    intro x _; exact ⟨fun h => h, fun h => h⟩
  · rw [cardEmpty]
    exact ⟨⟨fun _ h => h.elim, fun _ _ h => h.elim⟩, fun _ h => h.elim, fun x h => absurd h (Nat.not_lt_zero x)⟩
  · rwa [(extend_bij_id f s id n).2]

theorem _root_.Aux.M8PartC.indexList : ∀ L : List Nat, L.Nodup →
    ∃ g : Nat → Nat, L.map g = List.range L.length ∧ ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y := by
  intro L
  induction L with
  | nil => intro _; exact ⟨id, rfl, by simp⟩
  | cons z L ih =>
    intro h
    obtain ⟨hz,hL⟩ := List.nodup_cons.mp h
    obtain ⟨g,hg,inj⟩ := ih hL
    refine ⟨fun x => if x = z then 0 else g x + 1, ?_, ?_⟩
    · rw [List.map_cons, if_pos rfl, List.length_cons, List.range_succ_eq_map, ← hg, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [if_neg (by rintro rfl; exact hz hx)]
      rfl
    · intro x hx y hy e
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · have : y ≠ x := by rintro rfl; exact hz hy'
        simp [this] at e
      · have : x ≠ y := by rintro rfl; exact hz hx'
        simp [this] at e
      · have h1 : x ≠ z := by rintro rfl; exact hz hx'
        have h2 : y ≠ z := by rintro rfl; exact hz hy'
        simp only [h1, h2, if_false] at e
        exact inj x hx' y hy' (by omega)

theorem _root_.Aux.M8PartC.genlistRange {α : Type} (f : Nat → α) (n : Nat) :
    GENLIST f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GENLIST, ih, List.range_succ, List.map_append]
    generalize (List.range n).map f = l
    induction l <;> simp_all [SNOC]

theorem _root_.Aux.M8PartC.maxBelow (n : Nat) (h : 0 < n) :
    ∀ xs : List Nat, (∀ x ∈ xs, x < n) → FOLDR max 0 xs < n := by
  intro xs
  induction xs with
  | nil => intro _; exact h
  | cons x xs ih =>
    intro hx
    have a := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have b := hx x List.mem_cons_self
    show max x (FOLDR max 0 xs) < n
    omega

theorem _root_.Aux.M8PartC.memMAP2 {α β γ : Type} (F : α → β → γ) :
    ∀ (xs : List α) (ys : List β) (z : γ), z ∈ MAP2 F xs ys → ∃ x ∈ xs, ∃ y ∈ ys, z = F x y := by
  intro xs
  induction xs with
  | nil => intro ys z h; cases ys <;> simp [MAP2] at h
  | cons x xs ih =>
    intro ys z h
    cases ys with
    | nil => simp [MAP2] at h
    | cons y ys =>
      simp only [MAP2, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · obtain ⟨u,hu,v,hv,e⟩ := ih ys z h
        exact ⟨u, by simp [hu], v, by simp [hv], e⟩

abbrev _root_.Aux.M8PartC.typeEntry (d : List tvarN × typeN × List (conN × List ast_t)) (i : Nat) :
    typeN × List tvarN × t := match d with
  | (tvs, tn, _ctors) => (tn, (tvs, Tapp (MAP Tvar tvs) i))

theorem _root_.Aux.M8PartC.entriesRename (h : type_ident → type_ident) :
    ∀ (tds : List (List tvarN × typeN × List (conN × List ast_t))) (L : List Nat),
      (MAP2 typeEntry tds L).map (fun p => (p.1, (p.2.1, ts_tid_rename h p.2.2))) =
        MAP2 typeEntry tds (L.map h) := by
  intro tds
  induction tds with
  | nil => intro L; cases L <;> rfl
  | cons td tds ih =>
    intro L
    cases L with
    | nil => rfl
    | cons i L =>
      obtain ⟨tvs,tn,cs⟩ := td
      simp only [MAP2, List.map_cons, ih, List.cons.injEq, and_true]
      simp [typeEntry, ts_tid_rename, MAP, Function.comp_def]

theorem _root_.Aux.M8PartC.checkCtors {E E' : «namespace» modN typeN (List tvarN × t)}
    (h : ∀ t, check_type_names E t → check_type_names E' t) :
    ∀ tds, check_ctor_tenv E tds → check_ctor_tenv E' tds := by
  intro tds
  induction tds with
  | nil => intro _; rw [check_ctor_tenv]; trivial
  | cons td tds ih =>
    obtain ⟨tvs,tn,cs⟩ := td
    rw [check_ctor_tenv, check_ctor_tenv]
    rintro ⟨h1,h2,h3,h4,h5⟩
    refine ⟨h1,h2,?_,h4,ih h5⟩
    rw [Aux.M8PartC.allMem] at h3 ⊢
    intro c hc
    obtain ⟨p,q⟩ := h3 c hc
    refine ⟨p, ?_⟩
    rw [Aux.M8PartC.allMem] at q ⊢
    exact fun t ht => h t (q t ht)

theorem _root_.Aux.M8PartC.buildRename {E E' : «namespace» modN typeN (List tvarN × t)}
    {h : type_ident → type_ident}
    (H : ∀ t, check_type_names E t → type_name_subst E' t = ts_tid_rename h (type_name_subst E t)) :
    ∀ (tds : List (List tvarN × typeN × List (conN × List ast_t))) (L : List Nat),
      check_ctor_tenv E tds →
      nsMap (fun (ls, ts, tid) => (ls, ts.map (ts_tid_rename h), h tid))
        (build_ctor_tenv E tds L : «namespace» modN conN _) = build_ctor_tenv E' tds (L.map h) := by
  intro tds
  induction tds with
  | nil => intro L _; cases L <;> simp [build_ctor_tenv, Aux.PD_nsMap_alist]
  | cons td tds ih =>
    obtain ⟨tvs,tn,cs⟩ := td
    intro L hc
    rw [check_ctor_tenv] at hc
    cases L with
    | nil => simp [build_ctor_tenv, Aux.PD_nsMap_alist]
    | cons i L =>
      rw [List.map_cons, build_ctor_tenv, build_ctor_tenv, Aux.PD_nsMap_nsAppend, ih L hc.2.2.2.2,
        Aux.PD_nsMap_alist]
      congr 2
      simp only [REVERSE, MAP, List.map_reverse, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨cn,ts⟩ hm
      have hn := ((Aux.M8PartC.allMem _ _).mp hc.2.2.1 _ hm).2
      rw [Aux.M8PartC.allMem] at hn
      simp only [Function.comp, List.map_map, Prod.mk.injEq, true_and, and_true]
      apply List.map_congr_left
      intro t ht
      exact (H t (hn t ht)).symm

theorem _root_.Aux.M8PartC.notBoth {α : Type} {s t : set α} (h : DISJOINT s t) {x : α}
    (hs : s x) (ht : t x) : False := by
  have e : INTER s t x := ⟨hs,ht⟩
  rw [show INTER s t = EMPTY from h] at e
  exact e
theorem _root_.Aux.M8PartC.apart {α : Type} {s t : set α} (h : ∀ x, s x → t x → False) :
    DISJOINT s t := by
  show INTER s t = EMPTY
  funext x
  exact propext ⟨fun ⟨a,b⟩ => h x a b, fun h => h.elim⟩
theorem _root_.Aux.M8PartC.finUnion {α : Type} {a b : set α} (ha : FINITE a) (hb : FINITE b) :
    FINITE (UNION a b) := by
  obtain ⟨l,hl⟩ := (Aux.FINITE_iff _).1 ha
  obtain ⟨r,hr⟩ := (Aux.FINITE_iff _).1 hb
  exact Aux.FINITE_of_list (l ++ r) _ fun x => by simp [UNION, hl, hr]

theorem _root_.Aux.M8PartC.primAt (M : Mapped s f n a b) :
    ∀ x ∈ Tlist_num :: Tbool_num :: prim_type_nums, s x ∧ f x = x := fun x hx =>
  ⟨((Aux.M8PartC.allMem _ _).mp M.prim x hx).mpr trivial, (Aux.M8PartC.fixedList _ _).mp M.good x hx⟩

/-- Two consecutive groups of declarations. -/
theorem _root_.Aux.M8PartC.chain {R1 : Nat → type_env → Prop} {R2 : Nat → type_env → Nat → type_env → Prop}
    {a1 a2 : type_env} {i1 i2 : set type_ident}
    (M : Mapped s f n a b) (d1 : DISJOINT (UNION i1 i2) s) (d2 : DISJOINT i1 i2)
    (r1 : Result R1 s f n i1 a1)
    (r2 : ∀ s f n b, DISJOINT i2 s → Mapped s f n (extend_dec_tenv a1 a) b → Result (R2 n b) s f n i2 a2) :
    ∃ g b1 b2, prim_tids False (UNION i1 i2) ∧ FINITE (UNION i1 i2) ∧
      BIJ g (UNION i1 i2) (count (CARD (UNION i1 i2))) ∧ CARD (UNION i1 i2) = CARD i1 + CARD i2 ∧
      R1 (CARD i1) b1 ∧ R2 (n + CARD i1) (extend_dec_tenv b1 b) (CARD i2) b2 ∧
      set_tids_tenv (UNION s (UNION i1 i2)) a1 ∧ set_tids_tenv (UNION s (UNION i1 i2)) a2 ∧
      tenv_equiv (remap_tenv (extend_bij f g (UNION i1 i2) n) a1) b1 ∧
      tenv_equiv (remap_tenv (extend_bij f g (UNION i1 i2) n) a2) b2 := by
  obtain ⟨g1,b1,t1,p1,fin1,bij1,c1,e1⟩ := r1
  have M1 : Mapped (UNION s i1) (extend_bij f g1 i1 n) (n + CARD i1) (extend_dec_tenv a1 a)
      (extend_dec_tenv b1 b) := by
    refine ⟨set_tids_tenv_extend_dec_tenv _ _ _ _ ⟨t1, set_tids_tenv_mono _ _ _ ⟨M.tids, fun _ h => .inl h⟩⟩,
      BIJ_extend_bij _ _ _ _ _ ⟨apart fun x h k => notBoth d1 (.inl k) h, M.bij, bij1⟩, ?_,
      good_remap_extend_bij _ _ _ _ ⟨M.good,p1⟩, ?_⟩
    · exact (Aux.M8PartC.allMem _ _).mpr fun x hx => ⟨fun _ => trivial, fun _ => .inl (primAt M x hx).1⟩
    · rw [remap_tenv_extend_dec_tenv]
      exact tenv_equiv_extend_dec_tenv _ _ _ _ ⟨e1, equivTrans
        (agree M.tids fun x hx => if_neg fun k => notBoth d1 (.inl k) hx) M.equiv⟩
  obtain ⟨g2,b2,t2,p2,fin2,bij2,c2,e2⟩ := r2 _ _ _ _
    (apart fun x h k => k.elim (fun k => notBoth d1 (.inr h) k) (fun k => notBoth d2 k h)) M1
  have card := DISJOINT_CARD_UNION i1 i2 ⟨fin1,fin2,d2⟩
  have grow : SUBSET (UNION (UNION s i1) i2) (UNION s (UNION i1 i2)) := by
    rintro x ((h|h)|h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  refine ⟨extend_bij g1 g2 i2 (CARD i1), b1, b2, ?_, finUnion fin1 fin2, ?_, card, c1, c2,
    set_tids_tenv_mono _ _ _ ⟨t1, fun x h => grow x (.inl h)⟩, set_tids_tenv_mono _ _ _ ⟨t2, grow⟩, ?_, ?_⟩
  · exact (Aux.M8PartC.allMem _ _).mpr fun x hx => ⟨fun h => h.elim
      (((Aux.M8PartC.allMem _ _).mp p1 x hx).mp) (((Aux.M8PartC.allMem _ _).mp p2 x hx).mp), fun h => h.elim⟩
  · rw [card]; exact BIJ_extend_bij _ _ _ _ _ ⟨d2,bij1,bij2⟩
  · rw [← extend_bij_compose]
    refine equivTrans (agree t1 fun x hx => if_neg fun k => ?_) e1
    exact hx.elim (fun h => notBoth d1 (.inr k) h) (fun h => notBoth d2 h k)
  · rw [← extend_bij_compose]; exact e2

theorem _root_.Aux.M8PartC.substEq (M : Mapped s f n a b) {ty : ast_t} (h : check_type_names a.t ty) :
    ts_tid_rename f (type_name_subst a.t ty) = type_name_subst b.t ty := by
  rw [ts_tid_rename_type_name_subst _ _ _ () ⟨M.good,h⟩]
  exact type_name_subst_tenv_equiv _ _ _ M.equiv.1
theorem _root_.Aux.M8PartC.namesOk (M : Mapped s f n a b) {ty : ast_t} (h : check_type_names a.t ty) :
    check_type_names b.t ty :=
  check_type_names_tenv_equiv _ _ _ ⟨M.equiv.1,(check_type_names_ts_tid_rename f _ _).mp h⟩

theorem _root_.Aux.M8PartC.openRename (f : type_ident → type_ident) {path : List modN} {o : type_env}
    (op : open_tenv path a = some o) : open_tenv path (remap_tenv f a) = some (remap_tenv f o) := by
  simp only [open_tenv,remap_tenv,namespaceProps.nsOpen_nsMap,OPTION_MAP] at op ⊢
  split at op <;> simp_all
  split at op <;> simp_all
  split at op <;> simp_all
  subst_vars; exact ⟨rfl,rfl,rfl⟩

theorem _root_.Aux.M8PartC.liftRename (f : type_ident → type_ident) (mn : modN) (o : type_env) :
    remap_tenv f (tenvLift mn o) = tenvLift mn (remap_tenv f o) := by
  simp [remap_tenv, tenvLift, nsLift, nsMap]

theorem _root_.Aux.M8PartC.dtypeCase (M : Mapped s f n a b)
    {tdefs : List (List tvarN × typeN × List (conN × List ast_t))} {L : List type_ident}
    {T : «namespace» modN typeN (List tvarN × t)} {locs}
    (nd : ALL_DISTINCT L)
    (np : DISJOINT (LIST_TO_SET L) (LIST_TO_SET (Tlist_num :: (Tbool_num :: prim_type_nums))))
    (hc : check_ctor_tenv (nsAppend T a.t) tdefs) (len : LENGTH L = LENGTH tdefs)
    (hT : T = alist_to_ns (MAP2 typeEntry tdefs L)) (d : DISJOINT (LIST_TO_SET L) s) :
    Result (fun k b' => type_d_canon n b (Dtype locs tdefs) k b') s f n (LIST_TO_SET L)
      { v := nsEmpty, c := build_ctor_tenv (nsAppend T a.t) tdefs L, t := T } := by
  have nd' : L.Nodup := (Aux.PD_ALL_DISTINCT_iff _).mp nd
  have card : CARD (LIST_TO_SET L) = L.length := Aux.CARD_eq _ L nd' fun _ => Iff.rfl
  obtain ⟨g,hg,inj⟩ := indexList L nd'
  have noPrim : prim_tids False (LIST_TO_SET L) :=
    (Aux.M8PartC.allMem _ _).mpr fun x hx => ⟨fun h => notBoth np h hx, fun h => h.elim⟩
  have good := good_remap_extend_bij f (LIST_TO_SET L) g n ⟨M.good,noPrim⟩
  have ids : L.map (extend_bij f g (LIST_TO_SET L) n) = GENLIST (fun i => i + n) (LENGTH tdefs) := by
    rw [genlistRange, ← len, show LENGTH L = L.length from rfl, ← hg, List.map_map]
    apply List.map_congr_left
    intro x hx
    show extend_bij f g (LIST_TO_SET L) n x = g x + n
    rw [extend_bij, if_pos (show LIST_TO_SET L x from hx)]
    omega
  have off : tenv_equiv (remap_tenv (extend_bij f g (LIST_TO_SET L) n) a) b :=
    equivTrans (agree M.tids fun x hx => if_neg fun k => notBoth d k hx) M.equiv
  generalize eh : extend_bij f g (LIST_TO_SET L) n = h at good ids off
  let T' : «namespace» modN typeN (List tvarN × t) :=
    alist_to_ns (MAP2 typeEntry tdefs (GENLIST (fun i => i + n) (LENGTH tdefs)))
  have eT : nsMap (fun (ls, t) => (ls, ts_tid_rename h t)) T = T' := by
    rw [hT, Aux.PD_nsMap_alist]
    show alist_to_ns ((MAP2 typeEntry tdefs L).map (fun p => (p.1, (p.2.1, ts_tid_rename h p.2.2)))) = _
    rw [entriesRename, ids]
  have eE : nsAll2 (fun _ x y => x = y) (nsMap (fun (ls, t) => (ls, ts_tid_rename h t)) (nsAppend T a.t))
      (nsAppend T' b.t) := by
    rw [Aux.PD_nsMap_nsAppend, eT]
    exact namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨nsEqRefl _, off.1⟩
  have names (t) (ht : check_type_names (nsAppend T a.t) t) : check_type_names (nsAppend T' b.t) t :=
    check_type_names_tenv_equiv _ _ _ ⟨eE,(check_type_names_ts_tid_rename h _ _).mp ht⟩
  have subst (t) (ht : check_type_names (nsAppend T a.t) t) :
      type_name_subst (nsAppend T' b.t) t = ts_tid_rename h (type_name_subst (nsAppend T a.t) t) := by
    rw [ts_tid_rename_type_name_subst _ _ _ () ⟨good,ht⟩]
    exact (type_name_subst_tenv_equiv _ _ _ eE).symm
  have tidsT : nsAll (fun _ x => set_tids_subset (UNION s (LIST_TO_SET L)) x.2) T := by
    rw [hT]
    apply namespaceProps.nsAll_alist_to_ns
    rw [Aux.M8PartC.allMem]
    intro p hp
    obtain ⟨⟨tvs,tn,cs⟩,_,i,hi,rfl⟩ := memMAP2 _ _ _ _ hp
    intro x hx
    rw [set_tids] at hx
    rcases hx with rfl | ⟨u,hu,hx⟩
    · exact .inr hi
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      rw [set_tids] at hx
      · exact False.elim hx
      · intro _ _ e; cases e
  have tidsE : nsAll (fun _ x => set_tids_subset (UNION s (LIST_TO_SET L)) x.2) (nsAppend T a.t) :=
    namespaceProps.nsAll_nsAppend _ _ _ ⟨tidsT, fun i x hx =>
      set_tids_subset_mono _ _ _ ⟨M.tids.1 i x hx, fun _ h => .inl h⟩⟩
  have small : FOLDR max 0 (Tlist_num :: Tbool_num :: prim_type_nums) < n := by
    have lt (x) (hx : x ∈ Tlist_num :: Tbool_num :: prim_type_nums) : x < n := by
      have := M.bij.1.1 x (primAt M x hx).1
      rw [(primAt M x hx).2] at this
      exact this
    exact maxBelow n (Nat.lt_of_le_of_lt (Nat.zero_le _) (lt Tlist_num (by simp))) _ lt
  let I := GENLIST (fun i => i + n) (LENGTH tdefs)
  refine ⟨g, { v := nsEmpty, c := build_ctor_tenv (nsAppend T' b.t) tdefs I, t := T' }, ⟨tidsT, ?_, namespaceProps.nsAll_nsEmpty _⟩, noPrim,
      Aux.FINITE_of_list L _ (fun _ => Iff.rfl), ?_, ?_, ?_⟩
  · exact build_ctor_tenv_type_identities _ _ _ _ ⟨M.prim, tidsE, len.symm⟩
  · have into : ∀ x, LIST_TO_SET L x → count (CARD (LIST_TO_SET L)) (g x) := by
      intro x hx
      have : g x ∈ L.map g := List.mem_map_of_mem hx
      rw [hg, List.mem_range] at this
      rw [card]; exact this
    refine ⟨⟨into, fun x y hx hy => inj x hx y hy⟩, into, ?_⟩
    intro x hx
    rw [card] at hx
    have : x ∈ L.map g := by rw [hg]; exact List.mem_range.mpr hx
    obtain ⟨y,hy,e⟩ := List.mem_map.mp this
    exact ⟨y,hy,e⟩
  · have e : CARD (LIST_TO_SET L) = LENGTH tdefs := card.trans len
    show type_d_canon n b (Dtype locs tdefs) (CARD (LIST_TO_SET L)) _
    rw [e]
    exact .dtype small rfl (checkCtors names _ hc) rfl
  · have eC := buildRename subst tdefs L hc
    rw [ids] at eC
    rw [eh]
    simp only [remap_tenv, namespaceProps.nsMap_nsEmpty]
    rw [eT, eC]
    exact tenv_equiv_refl _

end

/- HOL4: (∀extra_checks tenv d ids tenv'.
    type_d extra_checks tenv d ids tenv' ==>
    ∀tids f n mapped_tenv.
    (* These restrict the kinds of type_d that we are thinking about *)
    extra_checks = T ∧
    DISJOINT ids tids ∧
    (* Over-approximation of the tids in tenv *)
    set_tids_tenv tids tenv ∧
    (* f injects all of the tids already used in tenv into the canonical system *)
    BIJ f tids (count n) ∧
    (* tids contains at least the primitive type numbers and f is identity on them *)
    prim_tids T tids ∧ good_remap f ∧
    tenv_equiv (remap_tenv f tenv) mapped_tenv ⇒
      ∃g mapped_tenv'.
        (* This is actually a property of the type system *)
        set_tids_tenv (tids ∪ ids) tenv' ∧ prim_tids F ids ∧ FINITE ids ∧
        (* This forces g to extend the injection on f *)
        BIJ g ids (count (CARD ids)) ∧
        type_d_canon n mapped_tenv d (CARD ids) mapped_tenv' ∧
        tenv_equiv (remap_tenv (extend_bij f g ids n) tenv') mapped_tenv') ∧
  (∀extra_checks tenv ds ids tenv'.
    type_ds extra_checks tenv ds ids tenv' ==>
    ∀tids f n mapped_tenv.
    extra_checks = T ∧
    DISJOINT ids tids ∧
    set_tids_tenv tids tenv ∧
    BIJ f tids (count n) ∧
    prim_tids T tids ∧ good_remap f ∧
    tenv_equiv (remap_tenv f tenv) mapped_tenv
    ⇒
    ∃g mapped_tenv'.
      set_tids_tenv (tids ∪ ids) tenv' ∧ prim_tids F ids ∧ FINITE ids ∧
      BIJ g ids (count (CARD ids)) ∧
      type_ds_canon n mapped_tenv ds (CARD ids) mapped_tenv' ∧
      tenv_equiv (remap_tenv (extend_bij f g ids n) tenv') mapped_tenv') -/
theorem type_d_type_d_canon :
    (∀ extra_checks tenv d ids tenv',
        type_d extra_checks tenv d ids tenv' →
        ∀ tids f n mapped_tenv,
        extra_checks = True ∧
        DISJOINT ids tids ∧
        set_tids_tenv tids tenv ∧
        BIJ f tids (count n) ∧
        prim_tids True tids ∧ good_remap f ∧
        tenv_equiv (remap_tenv f tenv) mapped_tenv →
          ∃ g mapped_tenv',
            set_tids_tenv (UNION tids ids) tenv' ∧ prim_tids False ids ∧ FINITE ids ∧
            BIJ g ids (count (CARD ids)) ∧
            type_d_canon n mapped_tenv d (CARD ids) mapped_tenv' ∧
            tenv_equiv (remap_tenv (extend_bij f g ids n) tenv') mapped_tenv') ∧
      (∀ extra_checks tenv ds ids tenv',
        type_ds extra_checks tenv ds ids tenv' →
        ∀ tids f n mapped_tenv,
        extra_checks = True ∧
        DISJOINT ids tids ∧
        set_tids_tenv tids tenv ∧
        BIJ f tids (count n) ∧
        prim_tids True tids ∧ good_remap f ∧
        tenv_equiv (remap_tenv f tenv) mapped_tenv
        →
        ∃ g mapped_tenv',
          set_tids_tenv (UNION tids ids) tenv' ∧ prim_tids False ids ∧ FINITE ids ∧
          BIJ g ids (count (CARD ids)) ∧
          type_ds_canon n mapped_tenv ds (CARD ids) mapped_tenv' ∧
          tenv_equiv (remap_tenv (extend_bij f g ids n) tenv') mapped_tenv') := by
  open Aux.M8PartC in
  have nilTids (s : set type_ident) : set_tids_tenv s { v := nsEmpty, c := nsEmpty, t := nsEmpty } :=
    ⟨namespaceProps.nsAll_nsEmpty _, namespaceProps.nsAll_nsEmpty _, namespaceProps.nsAll_nsEmpty _⟩
  have nilMap (f : type_ident → type_ident) : remap_tenv f { v := nsEmpty, c := nsEmpty, t := nsEmpty } =
      { v := nsEmpty, c := nsEmpty, t := nsEmpty } := by
    simp [remap_tenv, namespaceProps.nsMap_nsEmpty]
  have nilCase {s f n a b} (_ : Aux.M8PartC.Mapped s f n a b) :
      Aux.M8PartC.Result (fun k b' => type_ds_canon n b [] k b') s f n EMPTY
        { v := nsEmpty, c := nsEmpty, t := nsEmpty } :=
    Aux.M8PartC.leaf (nilTids s) .nil (by rw [nilMap]; exact tenv_equiv_refl _)
  have consCase {d ds a a1 a2 i1 i2} (d2 : DISJOINT i1 i2)
      (r1 : ∀ s f n b, DISJOINT i1 s → Aux.M8PartC.Mapped s f n a b →
        Aux.M8PartC.Result (fun k b' => type_d_canon n b d k b') s f n i1 a1)
      (r2 : ∀ s f n b, DISJOINT i2 s → Aux.M8PartC.Mapped s f n (extend_dec_tenv a1 a) b →
        Aux.M8PartC.Result (fun k b' => type_ds_canon n b ds k b') s f n i2 a2) :
      ∀ s f n b, DISJOINT (UNION i1 i2) s → Aux.M8PartC.Mapped s f n a b →
        Aux.M8PartC.Result (fun k b' => type_ds_canon n b (d :: ds) k b') s f n (UNION i1 i2)
          (extend_dec_tenv a2 a1) := by
    intro s f n b d1 M
    obtain ⟨g,b1,b2,p,fin,bij,card,c1,c2,t1,t2,e1,e2⟩ :=
      Aux.M8PartC.chain (R2 := fun n b k b' => type_ds_canon n b ds k b') M d1 d2
        (r1 s f n b (Aux.M8PartC.apart fun x h k => Aux.M8PartC.notBoth d1 (.inl h) k) M) r2
    refine ⟨g, extend_dec_tenv b2 b1, ⟨namespaceProps.nsAll_nsAppend _ _ _ ⟨t2.1,t1.1⟩,
      namespaceProps.nsAll_nsAppend _ _ _ ⟨t2.2.1,t1.2.1⟩,
      namespaceProps.nsAll_nsAppend _ _ _ ⟨t2.2.2,t1.2.2⟩⟩, p, fin, bij, ?_, ?_⟩
    · show type_ds_canon n b (d :: ds) (CARD (UNION i1 i2)) _
      rw [card]; exact .cons c1 c2
    · rw [remap_tenv_extend_dec_tenv]
      exact tenv_equiv_extend_dec_tenv _ _ _ _ ⟨e2,e1⟩
  have main : ∀ x a d ids a', type_d x a d ids a' → x → ∀ s f n b, DISJOINT ids s →
      Aux.M8PartC.Mapped s f n a b →
      Aux.M8PartC.Result (fun k b' => type_d_canon n b d k b') s f n ids a' := by
    intro x a d ids a' h
    refine @type_d.rec x
      (fun a d ids a' _ => x → ∀ s f n b, DISJOINT ids s → Aux.M8PartC.Mapped s f n a b →
        Aux.M8PartC.Result (fun k b' => type_d_canon n b d k b') s f n ids a')
      (fun a ds ids a' _ => x → ∀ s f n b, DISJOINT ids s → Aux.M8PartC.Mapped s f n a b →
        Aux.M8PartC.Result (fun k b' => type_ds_canon n b ds k b') s f n ids a')
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a d ids a' h
    · intro tvs a p e ty bs locs val dis hp he gen hx s f n b _ M
      have tids := type_pe_bindings_tids s a tvs p ty bs e ⟨M.prim,M.tids,hp,he,gen hx⟩
      have he' := Aux.M8PartC.fwdE M he
      rw [remap_tenvE_bind_tvar, remap_tenvE] at he'
      refine Aux.M8PartC.leaf (Aux.M8PartC.valTids s tvs bs tids)
        (.dlet_poly val dis (Aux.M8PartC.fwdP M hp) he' ?_)
        (by rw [Aux.M8PartC.remapVals]; exact tenv_equiv_refl _)
      rintro tvs' bs' t' ⟨p',e',sub⟩
      have e'' := Aux.M8PartC.backE M e'
      rw [remap_tenvE_bind_tvar, remap_tenvE] at e''
      exact Aux.M8PartC.instBack f _ tvs' tvs bs' bs
        (fun z hz => Aux.M8PartC.roundTrip M _ ((Aux.M8PartC.allMem _ _).mp sub z hz))
        (gen hx tvs' _ _ ⟨Aux.M8PartC.backP M p',e''⟩)
    · intro a p e ty bs locs det dis hp he hx s f n b _ M
      have tids := type_pe_bindings_tids_0 s a p ty bs e ⟨M.prim,M.tids,hp,he,(det hx).2⟩
      have he' := Aux.M8PartC.fwdE M he
      rw [remap_tenvE] at he'
      exact Aux.M8PartC.leaf (Aux.M8PartC.valTids s 0 bs tids)
        (.dlet_mono ⟨(det hx).1, type_pe_determ_canon_tenv_equiv _ _ _ _ _ _
          ⟨type_pe_determ_remap _ _ _ _ _ _ ⟨(det hx).2,M.good,M.prim,M.bij,M.tids⟩,M.equiv⟩⟩
          dis (Aux.M8PartC.fwdP M hp) he')
        (by rw [Aux.M8PartC.remapVals]; exact tenv_equiv_refl _)
    · intro a fs bs tvs locs hf gen hx s f n b _ M
      have tids := type_funs_bindings_tids a bs tvs fs s ⟨hf,M.tids,M.prim,fun tvs' bs' h => by
        have := gen hx tvs' bs' h
        rw [Aux.M8PartC.sndAdd, Aux.M8PartC.sndAdd] at this
        exact this⟩
      have hf' := Aux.M8PartC.fwdF M hf
      rw [remap_tenvE_bind_var_list, remap_tenvE_bind_tvar, remap_tenvE] at hf'
      refine Aux.M8PartC.leaf (Aux.M8PartC.valTids s tvs bs
          fun x t h => (Aux.M8PartC.allMem _ _).mp tids (x,t) h)
        (.dletrec hf' ?_) (by rw [Aux.M8PartC.remapVals]; exact tenv_equiv_refl _)
      intro tvs' bs' h sub
      have h' := Aux.M8PartC.backF M h
      rw [remap_tenvE_bind_var_list, remap_tenvE_bind_tvar, remap_tenvE] at h'
      exact Aux.M8PartC.instBack f _ tvs' tvs bs' bs
        (fun z hz => Aux.M8PartC.roundTrip M _ ((Aux.M8PartC.allMem _ _).mp sub z hz))
        (gen hx tvs' _ h')
    · intro a tdefs L T locs nd np hc len hT _ s f n b d M
      exact Aux.M8PartC.dtypeCase M nd np hc len hT d
    · intro a tvs tn ty locs hf hc hd _ s f n b _ M
      refine Aux.M8PartC.leaf ⟨(namespaceProps.nsAll_nsSing _ _ _).mpr
          (set_tids_subset_type_name_subst _ _ _ ⟨M.prim,M.tids.1⟩),
          namespaceProps.nsAll_nsEmpty _, namespaceProps.nsAll_nsEmpty _⟩
        (.dtabbrev hf (Aux.M8PartC.namesOk M hc) hd) ?_
      simp only [remap_tenv, namespaceProps.nsMap_nsEmpty, namespaceProps.nsMap_nsSing,
        Aux.M8PartC.substEq M hc]
      exact tenv_equiv_refl _
    · intro a cn ts locs hf hc _ s f n b _ M
      rw [Aux.M8PartC.allMem] at hc
      have hexn := Aux.M8PartC.primAt M Texn_num (by simp [prim_type_nums])
      refine Aux.M8PartC.leaf ⟨namespaceProps.nsAll_nsEmpty _,
          (namespaceProps.nsAll_nsSing _ _ _).mpr ⟨(Aux.M8PartC.allMem _ _).mpr ?_, hexn.1⟩,
          namespaceProps.nsAll_nsEmpty _⟩
        (.dexn hf ((Aux.M8PartC.allMem _ _).mpr fun t ht => Aux.M8PartC.namesOk M (hc t ht))) ?_
      · intro t ht
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
        exact set_tids_subset_type_name_subst _ _ _ ⟨M.prim,M.tids.1⟩
      · have l : (MAP (type_name_subst a.t) ts).map (ts_tid_rename f) = MAP (type_name_subst b.t) ts := by
          simp only [MAP, List.map_map]
          exact List.map_congr_left fun t ht => Aux.M8PartC.substEq M (hc t ht)
        simp only [remap_tenv, namespaceProps.nsMap_nsEmpty, namespaceProps.nsMap_nsSing, l, hexn.2]
        exact tenv_equiv_refl _
    · intro a locs path o ho _ s f n b _ M
      obtain ⟨o2,h2,e⟩ := tenv_equiv_open_tenv _ b path _ ⟨M.equiv,Aux.M8PartC.openRename f ho⟩
      exact Aux.M8PartC.leaf (set_tids_tenv_open_tenv _ _ _ _ ⟨M.tids,ho⟩) (.dopen h2) e
    · intro a mn ds ids a' _ ih hx s f n b d M
      obtain ⟨g,b',t,p,fin,bij,c,e⟩ := ih hx s f n b d M
      refine ⟨g, tenvLift mn b', ⟨(namespaceProps.nsAll_nsLift _ _ _).mpr t.1,
        (namespaceProps.nsAll_nsLift _ _ _).mpr t.2.1, (namespaceProps.nsAll_nsLift _ _ _).mpr t.2.2⟩,
        p, fin, bij, .dmod c, ?_⟩
      rw [Aux.M8PartC.liftRename]
      exact tenv_equiv_tenvLift _ _ _ e
    · intro a lds ds a1 a2 i1 i2 _ _ d2 ih1 ih2 hx s f n b d1 M
      obtain ⟨g,b1,b2,p,fin,bij,card,c1,c2,_,t2,_,e2⟩ :=
        Aux.M8PartC.chain (R2 := fun n b k b' => type_ds_canon n b ds k b') M d1 d2
          (ih1 hx s f n b (Aux.M8PartC.apart fun x h k => Aux.M8PartC.notBoth d1 (.inl h) k) M) (ih2 hx)
      refine ⟨g, b2, t2, p, fin, bij, ?_, e2⟩
      show type_d_canon n b (Dlocal lds ds) (CARD (UNION i1 i2)) _
      rw [card]; exact .dlocal c1 c2
    · intro a _ s f n b _ M
      exact nilCase M
    · intro a d ds a1 a2 i1 i2 _ _ d2 ih1 ih2 hx
      exact consCase d2 (ih1 hx) (ih2 hx)
  refine ⟨?_, ?_⟩
  · rintro x a d ids a' h s f n b ⟨rfl,hd,ht,hb,hp,hg,he⟩
    exact main _ _ _ _ _ h trivial s f n b hd ⟨ht,hb,hp,hg,he⟩
  · have all : ∀ ds x a ids a', type_ds x a ds ids a' → x → ∀ s f n b, DISJOINT ids s →
        Aux.M8PartC.Mapped s f n a b →
        Aux.M8PartC.Result (fun k b' => type_ds_canon n b ds k b') s f n ids a' := by
      intro ds
      induction ds with
      | nil => intro x a ids a' h _ s f n b _ M; cases h; exact nilCase M
      | cons d ds ih =>
        intro x a ids a' h hx
        cases h with
        | cons h1 h2 d2 => exact consCase d2 (main _ _ _ _ _ h1 hx) (ih _ _ _ _ h2 hx)
    rintro x a d ids a' h s f n b ⟨rfl,hd,ht,hb,hp,hg,he⟩
    exact all _ _ _ _ _ h trivial s f n b hd ⟨ht,hb,hp,hg,he⟩

/- HOL4: (∀check tenv d tdecs tenv'.
   type_d_canon check tenv d tdecs tenv' ⇒
   tenv_ok tenv
   ⇒
   tenv_ok tenv') ∧
  (∀check tenv d tdecs tenv'.
   type_ds_canon check tenv d tdecs tenv' ⇒
   tenv_ok tenv
   ⇒
   tenv_ok tenv') -/
theorem type_d_canon_tenv_ok :
    (∀ check tenv d tdecs tenv',
       type_d_canon check tenv d tdecs tenv' →
       tenv_ok tenv
       →
       tenv_ok tenv') ∧
      (∀ check tenv d tdecs tenv',
       type_ds_canon check tenv d tdecs tenv' →
       tenv_ok tenv
       →
       tenv_ok tenv') := by
  have main : ∀ {n : Nat} {tenv : type_env} {d : dec} {k : Nat} {tenv' : type_env},
      type_d_canon n tenv d k tenv' → tenv_ok tenv → tenv_ok tenv' := by
    intro n tenv d k tenv' h
    refine @type_d_canon.rec
      (fun _ tenv _ _ tenv' _ => tenv_ok tenv → tenv_ok tenv')
      (fun _ tenv _ _ tenv' _ => tenv_ok tenv → tenv_ok tenv')
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ n tenv d k tenv' h
    · intro _ tvs _ _ _ _ bindings _ _ _ hp _ _ _
      exact ⟨Aux.PD_tvok_add_tvs tvs bindings (Aux.PD_tp_fv hp).2, Aux.PD_nsAll_empty,
        Aux.PD_nsAll_empty⟩
    · intro _ _ _ _ _ bindings _ _ _ hp _ _
      exact ⟨Aux.PD_tvok_add_tvs 0 bindings (Aux.PD_tp_fv hp).2, Aux.PD_nsAll_empty,
        Aux.PD_nsAll_empty⟩
    · intro _ _ funs bindings tvs _ hf _ _
      have hf' := Aux.PD_type_funs_fv funs bindings hf
      have e0 : num_tvs tenv_val_exp.Empty = 0 := rfl
      rw [typeSysProps.num_tvs_bind_var_list, (typeSysProps.bind_tvar_rewrites (α := Unit) (β := Unit)).2.1,
        e0, Nat.add_zero] at hf'
      exact ⟨Aux.PD_tvok_add_tvs tvs bindings hf', Aux.PD_nsAll_empty, Aux.PD_nsAll_empty⟩
    · intro n tenv tdefs ids tenvT _ _ hl hc hT htok
      have habT : typeSoundInvariants.tenv_abbrev_ok tenvT := by
        subst hT
        apply Aux.PD_nsAll_alist
        intro k x hk
        have hm := Aux.PD_ALOOKUP_mem_pair _ _ _ hk
        obtain ⟨⟨tvs, tn, ctors⟩, _, b, he⟩ := Aux.PD_mem_MAP2 _ _ _ _ hm
        have he' : (k, x) = (tn, (tvs, Tapp (MAP Tvar tvs) b)) := he
        cases he'
        show check_freevars 0 tvs (Tapp (MAP Tvar tvs) b)
        rw [Aux.PD_cf_tapp, Aux.PD_EVERY_iff]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        rw [check_freevars]
        exact hz
      have hab' : typeSoundInvariants.tenv_abbrev_ok (nsAppend tenvT tenv.t) :=
        Aux.PD_nsAll_nsAppend habT htok.2.2
      have len : LENGTH tdefs = LENGTH ids := by
        rw [hl, Aux.M8PartC.genlistRange]; simp [LENGTH]
      exact ⟨Aux.PD_nsAll_empty, typeSysProps.check_ctor_tenv_ok _ _ _ ⟨len, hc, hab'⟩, habT⟩
    · intro _ tenv tvs tn ty _ h1 h2 _ htok
      refine ⟨Aux.PD_nsAll_empty, Aux.PD_nsAll_empty, ?_⟩
      refine (namespaceProps.nsAll_nsSing _ _ _).mpr ?_
      exact typeSysProps.check_freevars_type_name_subst tvs ty 0 tenv.t ⟨htok.2.2, h2, h1⟩
    · intro _ tenv cn ts _ h1 h2 htok
      refine ⟨Aux.PD_nsAll_empty, (namespaceProps.nsAll_nsSing _ _ _).mpr ?_, Aux.PD_nsAll_empty⟩
      show EVERY (check_freevars 0 []) (MAP (type_name_subst tenv.t) ts)
      rw [Aux.PD_EVERY_iff]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact typeSysProps.check_freevars_type_name_subst [] z 0 tenv.t
        ⟨htok.2.2, (Aux.PD_EVERY_iff _ _).1 h2 z hz, (Aux.PD_EVERY_iff _ _).1 h1 z hz⟩
    · intro _ tenv _ path opened h1 htok
      exact typeSysProps.tenv_ok_open_tenv tenv path opened ⟨htok, h1⟩
    · intro _ _ mn _ _ _ _ ih htok
      obtain ⟨a, b, c⟩ := ih htok
      exact ⟨Aux.PD_nsAll_lift (fun _ _ _ h => h) mn a, Aux.PD_nsAll_lift (fun _ _ _ h => h) mn b,
        Aux.PD_nsAll_lift (fun _ _ _ h => h) mn c⟩
    · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 htok
      exact ih2 (typeSysProps.extend_dec_tenv_ok _ _ ⟨ih1 htok, htok⟩)
    · intro _ _ _
      exact ⟨Aux.PD_nsAll_empty, Aux.PD_nsAll_empty, Aux.PD_nsAll_empty⟩
    · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 htok
      have o1 := ih1 htok
      exact typeSysProps.extend_dec_tenv_ok _ _ ⟨ih2 (typeSysProps.extend_dec_tenv_ok _ _ ⟨o1, htok⟩), o1⟩
  refine ⟨fun _ _ _ _ _ h => main h, ?_⟩
  intro n tenv d
  induction d generalizing n tenv with
  | nil =>
    intro k tenv' h _
    cases h
    exact ⟨Aux.PD_nsAll_empty, Aux.PD_nsAll_empty, Aux.PD_nsAll_empty⟩
  | cons d ds ih =>
    intro k tenv' h hok
    cases h with
    | cons h1 h2 =>
      have o1 := main h1 hok
      exact typeSysProps.extend_dec_tenv_ok _ _
        ⟨ih _ _ _ _ h2 (typeSysProps.extend_dec_tenv_ok _ _ ⟨o1, hok⟩), o1⟩

end type_dCanon
