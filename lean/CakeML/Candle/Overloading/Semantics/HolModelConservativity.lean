import CakeML.Candle.Overloading.Semantics.HolExtension
import CakeML.Prelude.RichList
open Classical
noncomputable section
namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension

/- HOL4: Definition indep_frag_def:
  indep_frag ctxt us (frag:(type -> bool) # (mlstring # type -> bool)) =
    let
      v = { x | ?s u. MEM u us
      /\ (RTC (subst_clos (dependency ctxt))) x (LR_TYPE_SUBST s u) };
      v_c = { (x,ty) | (INR (Const x ty)) ∈ v };
      v_t = { x | (INL x) ∈ v };
    in
      ((FST frag) DIFF v_t, (SND frag) DIFF v_c) -/
def indep_frag (c : List update) (us : List Node) (f : Frag) : Frag :=
  let v := fun x => ∃ s u, u ∈ us ∧ RTC (subst_clos (dependency c)) x (LR_TYPE_SUBST s u)
  (DIFF f.1 (fun t => v (.inl t)), DIFF f.2 (fun (n,t) => v (.inr (Const n t))))
/- HOL4: Definition upd_introduces_def:
  (upd_introduces (ConstSpec ov eqs prop)
    = MAP (λ(s,t). INR (Const s (typeof t))) eqs)
  /\ (upd_introduces (TypeDefn name pred abs rep)
    = [INL (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))])
  /\ (upd_introduces (NewType name n)
    = [INL (Tyapp name (MAP Tyvar (GENLIST (λx. implode (REPLICATE (SUC x) #"a")) n)))])
  /\ (upd_introduces (NewConst name ty) = [INR (Const name ty)])
  /\ (upd_introduces (NewAxiom prop) = []) -/
def upd_introduces : update → List Node
  | ConstSpec _ l _ => l.map (fun (n,t) => .inr (Const n (typeof t)))
  | TypeDefn n p _ _ => [.inl (Tyapp n (MAP Tyvar (mlstring_sort (tvars p))))]
  | NewType n k => [.inl (Tyapp n (MAP Tyvar (tyNames k)))]
  | NewConst n t => [.inr (Const n t)]
  | NewAxiom _ => []
/- HOL4: Definition indep_frag_upd_def:
  (indep_frag_upd ctxt upd frag = indep_frag ctxt (upd_introduces upd) frag) -/
def indep_frag_upd (c : List update) (u : update) := indep_frag c (upd_introduces u)

variable {U : Type}
abbrev ExtArg (U A : Type) :=
  (U → U → Prop) × U × update × List update × Delta U × valuation U × A
abbrev ExtArgs (U : Type) := Sum (ExtArg U type) (ExtArg U CI)
/- HOL4: Definition subst_clos_term_ext_rel_def:
 subst_clos_term_ext_rel
 (a1: ('U -> 'U -> bool) # 'U # update # update list # (type -> 'U) # (mlstring # type -> 'U) # type
    + ('U -> 'U -> bool) # 'U # update # update list # (type -> 'U) # (mlstring # type -> 'U) # mlstring # type)
(a2: ('U -> 'U -> bool) # 'U # update # update list # (type -> 'U) # (mlstring # type -> 'U) # type
    + ('U -> 'U -> bool) # 'U # update # update list # (type -> 'U) # (mlstring # type -> 'U) # mlstring # type)
 =
 let
   upd1 = sum_CASE a1 (FST o SND o SND) (FST o SND o SND);
   upd2 = sum_CASE a2 (FST o SND o SND) (FST o SND o SND);
   ctxt1 = sum_CASE a1 (FST o SND o SND o SND) (FST o SND o SND o SND);
   ctxt2 = sum_CASE a2 (FST o SND o SND o SND) (FST o SND o SND o SND);
   mem1 = sum_CASE a1 FST FST;
   mem2 = sum_CASE a2 FST FST;
   ind1 = sum_CASE a1 (FST o SND) (FST o SND);
   ind2 = sum_CASE a2 (FST o SND) (FST o SND);
   Δ1 = sum_CASE a1 (FST o SND o SND o SND o SND) (FST o SND o SND o SND o SND);
   Δ2 = sum_CASE a2 (FST o SND o SND o SND o SND) (FST o SND o SND o SND o SND);
   Γ1 = sum_CASE a1 (FST o SND o SND o SND o SND o SND) (FST o SND o SND o SND o SND o SND);
   Γ2 = sum_CASE a2 (FST o SND o SND o SND o SND o SND) (FST o SND o SND o SND o SND o SND);
 in
   if ctxt1 = ctxt2 /\ upd1 = upd2
   /\ mem1 = mem2 /\ ind1 = ind2 /\ terminating(subst_clos(dependency (upd2::ctxt2)))
   /\ Δ1 = Δ2 /\ Γ1 = Γ2
   then
     case (a1,a2) of
     | (INL(_,_,_,_,_,_,typ1),INL(_,_,_,_,_,_,typ2)) => (subst_clos (dependency (upd2::ctxt2)))⁺ (INL typ2) (INL typ1)
     | (INL(_,_,_,_,_,_,typ1),INR(_,_,_,_,_,_,c2,typ2)) => (subst_clos (dependency (upd2::ctxt2)))⁺ (INR(Const c2 typ2)) (INL typ1)
     | (INR(_,_,_,_,_,_,c1,typ1),INL(_,_,_,_,_,_,typ2)) => (subst_clos (dependency (upd2::ctxt2)))⁺ (INL typ2) (INR(Const c1 typ1))
     | (INR(_,_,_,_,_,_,c1,typ1),INR(_,_,_,_,_,_,c2,typ2)) => (subst_clos (dependency (upd2::ctxt2)))⁺ (INR(Const c2 typ2)) (INR(Const c1 typ1))
   else F -/
def subst_clos_term_ext_rel (a b : ExtArgs U) :=
  let unpack : ExtArgs U → ((U → U → Prop) × U × update × List update × Delta U × valuation U) × Node := fun
    | .inl (m,i,u,c,d,g,t) => ((m,i,u,c,d,g),.inl t)
    | .inr (m,i,u,c,d,g,n,t) => ((m,i,u,c,d,g),.inr (Const n t))
  let z := (unpack b).1.2.2
  let R := subst_clos (dependency (z.1::z.2.1))
  (unpack a).1 = (unpack b).1 ∧ terminating R ∧ TC R (unpack b).2 (unpack a).2

namespace Aux
theorem wfCalls {R : Node → Node → Prop} (h : terminating R) :
    WellFounded (fun y x => TC R x y) := by
  let C := fun y x => TC R x y
  constructor
  intro x
  apply Classical.byContradiction
  intro hx
  obtain ⟨m,hm,hs⟩ := h (fun a => ¬ Acc C a) ⟨x,hx⟩
  apply hm
  constructor
  intro y hy
  have liftAcc : ∀ {a b}, TC R a b → Acc C a → Acc C b :=
    fun {_ _} hab ha => Acc.inv ha hab
  have walk : ∀ {a b}, TC R a b → (∀ z, R a z → ¬ ¬ Acc C z) → Acc C b := by
    intro a b hab
    induction hab with
    | base a b hab => exact fun hb => Classical.byContradiction (hb b hab)
    | step a b d _ hbd ih _ => exact fun ha => liftAcc hbd (ih ha)
  exact walk hy hs

abbrev select_ax := HD (overloading_holAxiomsSyntax.mk_select_ctxt [])
abbrev select_ty :=
  let a := Tyvar (mlit "A")
  Fun (Fun a overloading_holSyntax.Bool) a

variable [Nonempty U] (mem : U → U → Prop)

def evalDefinition (recall : Node → U) (s : Subst) (t : term) :=
  let cs := INTER (consts_of_term t) nonbuiltin_constinsts
  let γ : valuation U := fun (n,a) =>
    if ∃ b, a = TYPE_SUBST s b ∧ (n,b) ∈ cs then recall (.inr (Const n a)) else one mem
  let ts := ((allTypes t).map (TYPE_SUBST s)).flatMap allTypes'
  let δ := fun a => if a ∈ ts then recall (.inl a) else one mem
  termsem_ext0 mem δ γ (empty_valuation0 mem) (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) t

def interpretType (ind : U) (c : List update) (recall : Node → U) (t : type) :=
  match mapPartial (type_matches t) c with
  | [] => if t = Tyapp (mlit "ind") [] then ind else one mem
  | [(p,n,vs)] =>
    match instance_subst [(t,Tyapp n (MAP Tyvar vs))] [] [] with
    | none => one mem
    | some (s,_) =>
      let b := TYPE_SUBST s (domain (typeof p))
      let δ := fun a => if a ∈ allTypes' b then recall (.inl a) else one mem
      let base := ext_type_frag_builtins0 mem δ b
      let test := evalDefinition mem recall s p
      let subset := sub mem base (fun v => apply mem test v = setSpec.true mem)
      if inhabited mem subset then subset else base
  | _ => one mem

def interpretConst (c : List update) (recall : Node → U) (n : mlstring) (t : type) :=
  let ext := fun b => ext_type_frag_builtins0 mem
    (fun a => if a ∈ allTypes' b then recall (.inl a) else one mem)
  match FILTER (fun l => l ≠ []) (MAP (defn_matches n t) c) with
  | [] =>
    match mapPartial (abs_or_rep_matches n t) c with
    | [(isAbs,_,a,r)] =>
      let ct := if isAbs then Fun r a else Fun a r
      match instance_subst [(t,ct)] [] [] with
      | some (s,_) =>
        let δ := ext (TYPE_SUBST s ct)
        let A := δ (TYPE_SUBST s a)
        let B := δ (TYPE_SUBST s r)
        if isAbs then abstract mem B A (fun v => if mem v A then v else SELECT (fun w => mem w A))
        else abstract mem A B id
      | none => one mem
    | _ =>
      if term_ok (ctxt_sigof c) (Const n t) then
        let δ := ext t
        let B := overloading_holSyntax.Bool
        if n = mlit "@" ∧ select_ax ∈ c ∧ FLOOKUP (ctxt_tmsof c) (mlit "==>") = some (Fun B (Fun B B)) ∧
            FLOOKUP (ctxt_tmsof c) (mlit "@") = some select_ty then
          let ran := δ (codomain t)
          abstract mem (δ (domain t)) ran fun p =>
            match option_some (fun x => mem x ran ∧ apply mem p x = setSpec.true mem) with
            | none => SELECT (fun x => mem x ran)
            | some v => v
        else SELECT (fun v => mem v (δ t))
      else one mem
  | l :: _ =>
    let t₀ := (HD l).2
    match instance_subst [(t,typeof t₀)] [] [] with
    | some (s,_) => evalDefinition mem recall s t₀
    | none => one mem

/- HOL4: Definition type_interpretation_ext_of0_def:
  (type_interpretation_ext_of0
   ^mem ind upd ctxt Δ (Γ :mlstring # type -> 'U) ty =
   if ~terminating(subst_clos (dependency (upd::ctxt))) then
     One:'U
   else if ~(orth_ctxt (upd::ctxt) /\ extends_init (upd::ctxt)) then
     One:'U
   else if ty ∈ FST (indep_frag_upd (upd::ctxt) upd (total_fragment (sigof (upd::ctxt)))) ∧
           (∀tm. upd ≠ NewAxiom tm) then
    Δ ty
   else
     case mapPartial (type_matches ty) (upd::ctxt) of
     | [] =>
       if ty = Tyapp «ind» [] then
         ind
       else
         One
     | [(pred,ty',tvs)] =>
       (case instance_subst [(ty, (Tyapp ty' (MAP Tyvar tvs)))] [] [] of
         | SOME(sigma,e) =>
            let pty = domain(typeof pred);
                consts = consts_of_term pred ∩ nonbuiltin_constinsts;
                inst_consts = {(c,ty) | ?ty'. ty = TYPE_SUBST sigma ty' /\ (c,ty') ∈ consts};
                sigma' = (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x));
                γ = (λ(c,ty).
                      if (c,ty) ∈ inst_consts then
                        term_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ c ty
                      else One);
                δ = (λty.
                       if MEM ty (allTypes' (TYPE_SUBST sigma pty)) then
                         type_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ ty
                       else One);
                atys = MAP (TYPE_SUBST sigma) (allTypes pred);
                δ' = (λty.
                       if MEM ty(FLAT (MAP allTypes' atys)) then
                         type_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ ty
                       else One);
                tst = termsem (ext_type_frag_builtins δ')
                              [HOL4 proof text removed]
                                (ext_type_frag_builtins δ')
                                γ)
                              empty_valuation
                              sigma'
                              pred
            in
              if ?tm.
                  tm ⋲
                  (ext_type_frag_builtins δ (TYPE_SUBST sigma pty)
                  suchthat (λtm. tst ' tm = True)) then
                ext_type_frag_builtins δ (TYPE_SUBST sigma pty)
                  suchthat (λtm. tst ' tm = True)
              else
                ext_type_frag_builtins δ (TYPE_SUBST sigma pty)
         | NONE => One:'U)
     | _ => One:'U
  ) /\
  (term_interpretation_ext_of0
   ^mem ind upd ctxt Δ (Γ :mlstring # type -> 'U) (name:mlstring) ty =
   if ~terminating(subst_clos (dependency (upd::ctxt))) then
     One:'U
   else if ~(orth_ctxt (upd::ctxt) /\ extends_init (upd::ctxt)) then
     One:'U
   else if ((name,ty) ∈ SND (indep_frag_upd (upd::ctxt) upd (total_fragment (sigof (upd::ctxt))))) ∧
           (∀tm. upd ≠ NewAxiom tm) then
     Γ (name,ty)
   else
     case FILTER ($<> []) (MAP (defn_matches name ty) (upd::ctxt)) of
       [] =>
       (case mapPartial (abs_or_rep_matches name ty) (upd::ctxt) of
        | [(is_abs,name0,abs_type,rep_type)] =>
          (let cty = if is_abs then Fun rep_type abs_type else Fun abs_type rep_type
           in
             case instance_subst [(ty, cty)] [] [] of
             | SOME(sigma,e) =>
               let
                 δ = (λty.
                         if MEM ty (allTypes' (TYPE_SUBST sigma cty)) then
                           type_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ ty
                         else One);
                 sigma' = (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x));
               in
                 if is_abs then
                   Abstract (ext_type_frag_builtins δ (TYPE_SUBST sigma rep_type))
                            (ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type))
                            (λv. if v <: ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type) then
                                   v
                                 else
                                   @v. v <: ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type))
                 else
                   Abstract (ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type))
                            (ext_type_frag_builtins δ (TYPE_SUBST sigma rep_type))
                            I
             | NONE => One (* cannot happen *))
        | _ =>
          (if term_ok (sigof (upd::ctxt)) (Const name ty) then
             let δ = (λty'.
                         if MEM ty' (allTypes' ty) then
                           type_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ ty'
                         else One)
             in
               if name = «@» /\ MEM ^select_ax (upd::ctxt) /\
                  FLOOKUP (tmsof (upd::ctxt)) «==>» = SOME (Fun Bool (Fun Bool Bool)) /\
                  FLOOKUP (tmsof (upd::ctxt)) «@» = SOME(^select_ty)
                then
                 Abstract (ext_type_frag_builtins δ (domain ty))
                          (ext_type_frag_builtins δ (codomain ty))
                          (λp.
                            case some x. x <: (ext_type_frag_builtins δ (codomain ty)) ∧
                                         p ' x = True of
                              NONE => (@x. x <: ext_type_frag_builtins δ (codomain ty))
                            | SOME v => v
                          )
               else
                 @v. v <: ext_type_frag_builtins δ ty
           else One
          )
       )
     | l =>
       let (name0,trm0) = HD(HD l)
       in
         case instance_subst [(ty, typeof trm0)] [] [] of
         | SOME(sigma,e) =>
           let
             pty = domain(typeof trm0);
             consts = consts_of_term trm0 ∩ nonbuiltin_constinsts;
             inst_consts = {(c,ty) | ?ty'. ty = TYPE_SUBST sigma ty' /\ (c,ty') ∈ consts};
             sigma' = (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x));
             γ = (λ(c,ty).
                   if (c,ty) ∈ inst_consts then
                     term_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ c ty
                   else One);
             atys = MAP (TYPE_SUBST sigma) (allTypes trm0);
             δ = (λty.
                    if MEM ty(FLAT (MAP allTypes' atys)) then
                      type_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ ty
                    else One)
           in
             termsem (ext_type_frag_builtins δ)
                       [HOL4 proof text removed]
                         (ext_type_frag_builtins δ)
                         γ)
                       empty_valuation
                       sigma'
                       trm0
         | NONE => One (* cannot happen *)
  ) -/
def interpret (ind : U) (u : update) (c : List update) (Δ : Delta U) (Γ : valuation U) : Node → U :=
  let ctx := u::c
  let R := subst_clos (dependency ctx)
  if h : terminating R then
    if orth_ctxt ctx ∧ extends_init ctx then
      let f := indep_frag_upd ctx u (total_fragment (ctxt_sigof ctx))
      (wfCalls h).fix (C := fun _ => U) fun z ih =>
        let recall := fun w => if hw : TC R z w then ih w hw else one mem
        match z with
        | .inl t => if t ∈ f.1 ∧ (∀ p, u ≠ NewAxiom p) then Δ t else interpretType mem ind ctx recall t
        | .inr (Const n t) => if (n,t) ∈ f.2 ∧ (∀ p, u ≠ NewAxiom p) then Γ (n,t)
          else interpretConst mem ctx recall n t
        | _ => one mem
    else fun _ => one mem
  else fun _ => one mem
end Aux

variable [Nonempty U] (mem : U → U → Prop)
/- HOL4: Overload type_interpretation_ext_of = ``type_interpretation_ext_of0 ^mem`` -/
def type_interpretation_ext_of0 (i : U) (u : update) (c : List update) (d : Delta U) (g : valuation U) (t : type) :=
  Aux.interpret mem i u c d g (.inl t)
/- HOL4: Overload term_interpretation_ext_of = ``term_interpretation_ext_of0 ^mem`` -/
def term_interpretation_ext_of0 (i : U) (u : update) (c : List update) (d : Delta U) (g : valuation U)
    (n : mlstring) (t : type) := Aux.interpret mem i u c d g (.inr (Const n t))
/- HOL4: Definition models_ConstSpec_witnesses_def:
  models_ConstSpec_witnesses0 ^mem (Δ:type->'U) (Γ :mlstring # type -> 'U) ctxt =
    ∀ov cl prop c cdefn ty sigma. MEM (ConstSpec ov cl prop) ctxt
    ∧ MEM (c,cdefn) cl
    ∧ ty = typeof cdefn
    ∧ (c, TYPE_SUBST sigma ty) ∈ ground_consts (sigof ctxt)
    ∧ (c, TYPE_SUBST sigma ty) ∈ nonbuiltin_constinsts
    ==> Γ (c, TYPE_SUBST sigma ty)
      = termsem (ext_type_frag_builtins Δ)
                (ext_term_frag_builtins (ext_type_frag_builtins Δ) Γ)
                empty_valuation (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x)) cdefn -/
def models_ConstSpec_witnesses0 (Δ : Delta U) (Γ : valuation U) (c : List update) :=
  ∀ o l p n d t s, ConstSpec o l p ∈ c → (n,d) ∈ l → t = typeof d →
    (n,TYPE_SUBST s t) ∈ ground_consts (ctxt_sigof c) → (n,TYPE_SUBST s t) ∈ nonbuiltin_constinsts →
    Γ (n,TYPE_SUBST s t) = termsem_ext0 mem Δ Γ (empty_valuation0 mem)
      (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) d
/- HOL4: Definition dep_frag_def:
  dep_frag ctxt tm =
    let
      us = MAP INR (allCInsts tm) ++ MAP INL (allTypes tm);
      v = { x | ?s u. MEM u us ∧ (RTC (subst_clos (dependency ctxt))) (LR_TYPE_SUBST s u) x };
      v_c = { (x,ty) | (INR (Const x ty)) ∈ v };
      v_t = { x | (INL x) ∈ v };
    in (v_t ∩ ground_types (sigof ctxt) ∩ nonbuiltin_types, v_c ∩ ground_consts (sigof ctxt) ∩ nonbuiltin_constinsts) -/
def dep_frag (c : List update) (t : term) : Frag :=
  let us : List Node := (allCInsts t).map Sum.inr ++ (allTypes t).map Sum.inl
  let v := fun x => ∃ s u, u ∈ us ∧ RTC (subst_clos (dependency c)) (LR_TYPE_SUBST s u) x
  let f := total_fragment (ctxt_sigof c)
  (INTER (fun t => v (.inl t)) f.1, INTER (fun (n,t) => v (.inr (Const n t))) f.2)

/- HOL4: Overload type_interpretation_ext_of = ``type_interpretation_ext_of0 ^mem`` -/
abbrev type_interpretation_ext_of {M : Type} [Nonempty M] (m : M → M → Prop) := type_interpretation_ext_of0 m
/- HOL4: Overload term_interpretation_ext_of = ``term_interpretation_ext_of0 ^mem`` -/
abbrev term_interpretation_ext_of {M : Type} [Nonempty M] (m : M → M → Prop) := term_interpretation_ext_of0 m
/- HOL4: Overload models_ConstSpec_witnesses = ``models_ConstSpec_witnesses0 ^mem`` -/
abbrev models_ConstSpec_witnesses {M : Type} [Nonempty M] (m : M → M → Prop) := models_ConstSpec_witnesses0 m

end holModelConservativity

namespace Aux.M14PartB
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension holModelConservativity

theorem flat_eq {α : Type} (l : List (List α)) : FLAT l = l.flatten := by
  induction l <;> simp_all [FLAT]

theorem mem_flat_map {α β : Type} (f : α → List β) (l : List α) (x : β) :
    MEM x (FLAT (MAP f l)) ↔ ∃ y, y ∈ l ∧ x ∈ f y := by
  rw [flat_eq]
  exact List.mem_flatMap

theorem distinct_iff {α : Type} (l : List α) : ALL_DISTINCT l ↔ l.Nodup := by
  induction l <;> simp_all [ALL_DISTINCT]

theorem gen_eq {α : Type} (f : Nat → α) (n : Nat) : GENLIST f n = (List.range n).map f := by
  have sn (l : List α) (x : α) : SNOC x l = l ++ [x] := by
    induction l <;> simp_all [SNOC]
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST,sn,ih,List.range_succ,List.map_append]; rfl

theorem has_type_eq {t : term} {a : type} (h : has_type t a) : typeof t = a := by
  induction h with
  | var | const => rfl
  | abs _ ih => simp [typeof,ih]
  | comb _ _ ih _ => rw [typeof,ih]; rfl

theorem typed {sg : sig} {t : term} (h : term_ok sg t) : has_type t (typeof t) := by
  obtain ⟨a,g⟩ := term_ok_welltyped _ _ h
  rw [has_type_eq g]; exact g

theorem rtc_join {α : Type} {r : α → α → Prop} {a b c : α}
    (h : RTC r a b) (g : RTC r b c) : RTC r a c := by
  induction h with
  | refl => exact g
  | step _ _ _ e _ ih => exact .step _ _ _ e (ih g)

theorem tc_rtc {α : Type} {r : α → α → Prop} {a b : α} (h : TC r a b) : RTC r a b := by
  induction h with
  | base _ _ e => exact .step _ _ _ e (.refl _)
  | step _ _ _ _ _ i j => exact rtc_join i j

theorem lr_const (s : Subst) (n : mlstring) (t : type) :
    LR_TYPE_SUBST s (.inr (Const n t)) = .inr (Const n (TYPE_SUBST s t)) := by
  change Sum.inr (INST s (Const n t)) = _
  rw [INST,INST_CORE]; rfl

theorem lr_nil {a : Node} (h : is_const_or_type a) : LR_TYPE_SUBST [] a = a := by
  cases a with
  | inl t => exact congrArg Sum.inl (TYPE_SUBST_NIL t)
  | inr t =>
    cases t <;> simp [is_const_or_type] at h
    rw [lr_const,TYPE_SUBST_NIL]

theorem in_types_nb (t x : type) (h : x ∈ allTypes' t) : x ∈ nonbuiltin_types := by
  change ¬is_builtin_type x
  cases t with
  | Tyvar => simp [allTypes'] at h; subst x; simp [is_builtin_type]
  | Tyapp n l =>
    rw [allTypes'] at h
    split at h
    · obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      exact in_types_nb a x hx
    · split at h
      · contradiction
      · obtain rfl := List.mem_singleton.mp h
        simp only [is_builtin_type,List.length_eq_zero_iff]
        grind
termination_by sizeOf t
decreasing_by subst t; exact Nat.lt_trans (List.sizeOf_lt_of_mem ha) (by simp +arith)

theorem lookup_eq {α β : Type} (l : List (α × β)) (x : α) :
    FLOOKUP (alist_to_fmap l) x = ALOOKUP l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨y,z⟩
    change (if x = y then some z else FLOOKUP (alist_to_fmap l) x) = _
    rw [ALOOKUP,ih,eq_comm (a := x) (b := y)]

theorem lookup_mem {α β : Type} {l : List (α × β)} {x : α} {y : β}
    (h : ALOOKUP l x = some y) : (x,y) ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases a with ⟨k,v⟩
    rw [ALOOKUP] at h
    split at h
    · simp_all
    · exact .tail _ (ih h)

theorem type_def_fun {c : List update} {n a r : mlstring} {p : term}
    (e : «extends» c []) (m : TypeDefn n p a r ∈ c) : is_fun (typeof p) := by
  obtain ⟨l,d,rfl⟩ := List.append_of_mem m
  cases extends_NIL_CONS_updates _ _ (extends_APPEND_NIL l _ e) with
  | new_type_definition hp _ _ _ _ _ =>
    have h := (proves_term_ok _ _ hp).2.1.2
    cases h with
    | comb g _ => rw [has_type_eq g]; exact ⟨rfl,rfl⟩

theorem ctxt_fresh {l : List update} {u : update} {r : List update}
    (h : extends_init (l ++ u :: r)) (g : u ∉ init_ctxt) : extends_init r ∧ updates u r := by
  exact ⟨extends_append_MID l u r _ ⟨h,g⟩,
    extends_NIL_CONS_updates _ _ (extends_APPEND_NIL l _ (extends_trans _ _ _ ⟨h,init_ctxt_extends⟩))⟩

theorem td_names {c : List update} {n a r : mlstring} {p : term}
    (e : extends_init c) (m : TypeDefn n p a r ∈ c) :
    n ≠ mlit "fun" ∧ n ≠ mlit "bool" ∧ a ≠ mlit "=" ∧ r ≠ mlit "=" ∧ a ≠ r := by
  obtain ⟨l,d,rfl⟩ := List.append_of_mem m
  obtain ⟨g,u⟩ := ctxt_fresh (l := l) e (by simp [init_ctxt])
  have hs := is_std_sig_extends _ _ g is_std_sig_init
  cases u with
  | new_type_definition _ _ hf ha hr ne =>
    have some_mem {α β : Type} {f : fmap α β} {x : α} {y : β}
        (h : FLOOKUP f x = some y) : x ∈ FDOM f := by
      change (FLOOKUP f x).isSome = true
      rw [h]; rfl
    exact ⟨fun eq => hf (eq.symm ▸ some_mem hs.1), fun eq => hf (eq.symm ▸ some_mem hs.2.1),
      fun eq => ha (eq.symm ▸ some_mem hs.2.2),fun eq => hr (eq.symm ▸ some_mem hs.2.2),ne⟩

theorem key_unique {β : Type} {f : update → List (mlstring × β)}
    {c : List update} (nd : ALL_DISTINCT (MAP Prod.fst (FLAT (MAP f c))))
    {u v : update} {k : mlstring} (hu : u ∈ c) (hv : v ∈ c)
    (gu : k ∈ MAP Prod.fst (f u)) (gv : k ∈ MAP Prod.fst (f v)) : u = v := by
  rw [distinct_iff] at nd
  induction c with
  | nil => contradiction
  | cons w c ih =>
    simp only [MAP,List.map_cons,FLAT,List.map_append,List.nodup_append] at nd
    have key {z : update} (h : z ∈ c) (g : k ∈ MAP Prod.fst (f z)) :
        k ∈ List.map Prod.fst (FLAT (MAP f c)) := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp g
      exact List.mem_map_of_mem ((mem_flat_map f c _).mpr ⟨z,h,hp⟩)
    rcases List.mem_cons.mp hu with rfl|mu <;> rcases List.mem_cons.mp hv with rfl|mv
    · rfl
    · exact (nd.2.2 k gu k (key mv gv) rfl).elim
    · exact (nd.2.2 k gv k (key mu gu) rfl).elim
    · exact ih nd.2.1 mu mv

theorem unique_const {c : List update} (e : «extends» c []) {u v : update} {k : mlstring}
    (hu : u ∈ c) (hv : v ∈ c) (gu : k ∈ MAP Prod.fst (consts_of_upd u))
    (gv : k ∈ MAP Prod.fst (consts_of_upd v)) : u = v :=
  key_unique ((extends_ALL_DISTINCT [] c e).2 (by trivial)) hu hv gu gv

theorem lookup_of_mem {β : Type} {l : List (mlstring × β)} {k : mlstring} {t : β}
    (nd : ALL_DISTINCT (MAP Prod.fst l)) (m : (k,t) ∈ l) : ALOOKUP l k = some t := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rcases p with ⟨n,a⟩
    rw [ALOOKUP]
    rcases List.mem_cons.mp m with eq|m
    · cases eq; simp
    · have ne : n ≠ k := by
        rintro rfl
        exact nd.1 (List.mem_map.mpr ⟨_,m,rfl⟩)
      rw [if_neg ne]
      exact ih nd.2 m

theorem spec_origin {c : List update} {o : Prop} {l : List (mlstring × term)}
    {p t : term} {n : mlstring} (e : «extends» c []) (m : ConstSpec o l p ∈ c) (k : (n,t) ∈ l) :
    (∃ ty, NewConst n ty ∈ c) ∨ (¬o ∧ n ∈ MAP Prod.fst (consts_of_upd (ConstSpec o l p))) := by
  by_cases h : o
  · left
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    cases extends_NIL_CONS_updates _ _ (extends_APPEND_NIL a _ e) with
    | new_specification _ _ _ g =>
      rw [constspec_ok,if_pos h] at g
      obtain ⟨y,hy,_⟩ := g.2.2 _ _ k
      exact ⟨y,List.mem_append_right _ (.tail _ hy)⟩
  · right
    refine ⟨h,?_⟩
    rw [consts_of_upd,if_neg h]
    exact List.mem_map_of_mem (List.mem_map_of_mem k)

theorem spec_unique {c : List update} {u : update} {o : Prop} {l : List (mlstring × term)}
    {p t : term} {n : mlstring} (e : «extends» c []) (m : ConstSpec o l p ∈ c) (k : (n,t) ∈ l)
    (hu : u ∈ c) (hn : n ∈ MAP Prod.fst (consts_of_upd u)) (g : ∀ y, u ≠ NewConst n y) :
    ConstSpec o l p = u := by
  rcases spec_origin e m k with ⟨y,hy⟩|⟨_,he⟩
  · exact (g y (unique_const e hu hy hn (by simp [MAP,consts_of_upd]))).elim
  · exact unique_const e m hu he hn

theorem td_look {c : List update} {n a r : mlstring} {p : term}
    (e : extends_init c) (m : TypeDefn n p a r ∈ c) :
    ALOOKUP (const_list c) a = some (Fun (domain (typeof p)) (absType n p)) ∧
    ALOOKUP (const_list c) r = some (Fun (absType n p) (domain (typeof p))) ∧
    ALOOKUP (type_list c) n = some (LENGTH (tvars p)) := by
  have hd := extends_ALL_DISTINCT [] c (extends_trans _ _ _ ⟨e,init_ctxt_extends⟩)
  refine ⟨lookup_of_mem (hd.2 (by trivial)) ?_,lookup_of_mem (hd.2 (by trivial)) ?_,
    lookup_of_mem (hd.1 (by trivial)) ?_⟩
  all_goals apply (mem_flat_map _ _ _).mpr; refine ⟨_,m,?_⟩
  · exact .head _
  · exact .tail _ (.head _)
  · exact .head _

theorem el_mem {l : List type} {i : Nat} (h : i < l.length) : EL i l ∈ l := by
  induction l generalizing i with
  | nil => contradiction
  | cons a l ih =>
    cases i with
    | zero => exact .head _
    | succ i => exact .tail _ (ih (Nat.lt_of_succ_lt_succ h))

theorem mem_el {l : List type} {x : type} (h : x ∈ l) : ∃ i, i < l.length ∧ EL i l = x := by
  induction h with
  | head => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail _ _ ih =>
    obtain ⟨i,g,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ g,e⟩

theorem app_builtin (n : mlstring) (l : List type) (h : is_builtin_type (Tyapp n l)) :
    allTypes' (Tyapp n l) = (l.map allTypes').flatten := by
  rw [allTypes']
  rcases h with g|⟨rfl,e⟩
  · exact if_pos g
  · simp [List.length_eq_zero_iff.mp e]

theorem interpret_keep {U : Type} [Nonempty U] (mem : U → U → Prop)
    (ind : U) (u : update) (c : List update) (d : Delta U) (g : valuation U)
    (h : extends_init (u :: c)) (na : ∀ p, u ≠ NewAxiom p) :
    let f := indep_frag_upd (u :: c) u (total_fragment (ctxt_sigof (u :: c)))
    (∀ n t, (n,t) ∈ f.2 → term_interpretation_ext_of mem ind u c d g n t = g (n,t)) ∧
    (∀ t, t ∈ f.1 → type_interpretation_ext_of mem ind u c d g t = d t) := by
  have ht := extends_init_ctxt_terminating _ h
  have ho := extends_nil_orth _ (extends_trans _ _ _ ⟨h,init_ctxt_extends⟩)
  dsimp only
  constructor
  · intro n t m
    unfold term_interpretation_ext_of term_interpretation_ext_of0 holModelConservativity.Aux.interpret
    dsimp only
    rw [dif_pos ht,if_pos ⟨ho,h⟩,WellFounded.fix_eq]
    exact if_pos ⟨m,na⟩
  · intro t m
    unfold type_interpretation_ext_of type_interpretation_ext_of0 holModelConservativity.Aux.interpret
    dsimp only
    rw [dif_pos ht,if_pos ⟨ho,h⟩,WellFounded.fix_eq]
    exact if_pos ⟨m,na⟩

theorem ground_fn {s : sig} (h : is_std_sig s) {a b : type}
    (g : a ∈ ground_types s) (k : b ∈ ground_types s) : Fun a b ∈ ground_types s := by
  constructor
  · simp [Fun,tyvars,FOLDR,g.1,k.1,LIST_UNION]
  · rw [type_ok]; exact ⟨h.1,g.2,k.2,trivial⟩

theorem ground_bool {s : sig} (h : is_std_sig s) : overloading_holSyntax.Bool ∈ ground_types s := by
  constructor
  · simp [overloading_holSyntax.Bool,tyvars,FOLDR]
  · rw [type_ok]; exact ⟨h.2.1,trivial⟩

theorem ground_const_mem {c : List update} {n : mlstring} {t a : type} (e : extends_init c)
    (m : (n,t) ∈ const_list c) (i : is_instance t a) (g : a ∈ ground_types (ctxt_sigof c)) :
    (n,a) ∈ ground_consts (ctxt_sigof c) := by
  refine ⟨g,?_⟩
  rw [term_ok]
  exact ⟨t,(lookup_eq _ _).trans (lookup_of_mem
    ((extends_ALL_DISTINCT _ _ (extends_trans c _ [] ⟨e,init_ctxt_extends⟩)).2 (by trivial)) m),g.2,i⟩

theorem def_key {c : List update} {n : mlstring} {t : term} (h : ConstDef n t ∈ c) :
    (n,typeof t) ∈ const_list c :=
  (mem_flat_map _ _ _).mpr ⟨_,h,by simp [MAP,consts_of_upd]⟩

theorem def_spec {c : List update} {o : Prop} {l : List (mlstring × term)} {p d : term}
    {n : mlstring} (e : «extends» c []) (m : ConstSpec o l p ∈ c) (k : n ∈ MAP Prod.fst l)
    (h : ConstDef n d ∈ c) : ConstSpec o l p = ConstDef n d := by
  obtain ⟨⟨a,t⟩,g,rfl⟩ := List.mem_map.mp k
  exact spec_unique e m g h (by simp [MAP,consts_of_upd]) (by simp [ConstDef])

theorem def_not_new {c : List update} {n : mlstring} {d : term} (e : «extends» c [])
    (h : ConstDef n d ∈ c) (ty : type) (m : NewConst n ty ∈ c) : False := by
  have eq := unique_const e h m (k := n) (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd])
  contradiction

theorem def_edge {c : List update} {n : mlstring} {d : term} {t : type} {z : Node}
    (e : «extends» c []) (h : ConstDef n d ∈ c) (g : subst_clos (dependency c) (.inr (Const n t)) z) :
    ∃ s, t = TYPE_SUBST s (typeof d) ∧
      ((∃ a, a ∈ allTypes d ∧ z = Sum.inl (TYPE_SUBST s a)) ∨
       (∃ k a, Const k a ∈ allCInsts d ∧ z = Sum.inr (Const k (TYPE_SUBST s a)))) := by
  obtain ⟨x,y,s,eq,rfl,hd⟩ := g
  cases hd with
  | tt | tc | nt => contradiction
  | nc _ m =>
    rw [lr_const] at eq
    cases eq
    exact (def_not_new e h _ m).elim
  | ar m _ _ _ _ b =>
    rcases b with rfl|rfl <;> rw [lr_const] at eq <;> cases eq
    all_goals
      have he := unique_const e h m (k := n) (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd])
      contradiction
  | cc m k ht hm =>
    rw [lr_const] at eq
    cases eq
    have he := def_spec e m (List.mem_map_of_mem k) h
    cases he
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp k)).2
    obtain ⟨a,b,rfl⟩ := allCInsts_is_Const _ _ hm
    exact ⟨s,congrArg _ (has_type_eq ht).symm,.inr ⟨a,b,hm,lr_const _ _ _⟩⟩
  | ct m k ht hm =>
    rw [lr_const] at eq
    cases eq
    have he := def_spec e m (List.mem_map_of_mem k) h
    cases he
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp k)).2
    exact ⟨s,congrArg _ (has_type_eq ht).symm,.inl ⟨_,hm,rfl⟩⟩

end Aux.M14PartB

namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension _root_.Aux.M14PartB

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: Theorem IS_SUFFIX_APPEND_NOT_MEM:
  !a b x c. IS_SUFFIX (a ++ [x] ++ b) c /\ ~MEM x c ==> IS_SUFFIX b c -/
theorem IS_SUFFIX_APPEND_NOT_MEM {α : Type} [Nonempty α] :
    ∀ (a b : List α) (x : α) (c : List α),
      IS_SUFFIX (a ++ [x] ++ b) c ∧ ¬MEM x c → IS_SUFFIX b c := by
  rintro a b x c ⟨⟨l,e⟩,h⟩
  induction a generalizing l with
  | nil =>
    cases l with
    | nil => simp at e; subst c; exact (h (.head _)).elim
    | cons _ l => exact ⟨l,(List.cons.inj e).2⟩
  | cons y a ih =>
    cases l with
    | nil => simp at e; subst c; simp [MEM] at h
    | cons _ l => exact ih _ (List.cons.inj e).2

/- HOL4: Theorem REPLICATE_inj[local]:
  !x y a. REPLICATE x a = REPLICATE y a ==> x = y -/
theorem REPLICATE_inj {α : Type} [Nonempty α] :
    ∀ x y (a : α), REPLICATE x a = REPLICATE y a → x = y := by
  intro i j a h
  have len (n : Nat) : (REPLICATE n a).length = n := by
    induction n <;> simp_all [REPLICATE]
  rw [←len i, h, len]

/- HOL4: Theorem TYPE_SUBST_ZIP_ident:
  !ll l. ALL_DISTINCT ll /\ LENGTH l = LENGTH ll ==>
  TYPE_SUBST (ZIP (l,MAP Tyvar ll)) (Tyapp m (MAP Tyvar ll)) = Tyapp m l -/
theorem TYPE_SUBST_ZIP_ident (m : mlstring) :
    ∀ (ll : List mlstring) (l : List type), ALL_DISTINCT ll ∧ LENGTH l = LENGTH ll →
      TYPE_SUBST (ZIP (l, MAP Tyvar ll)) (Tyapp m (MAP Tyvar ll)) = Tyapp m l := by
  intro ll l
  rw [TYPE_SUBST]
  induction ll generalizing l with
  | nil => simp [LENGTH, MAP]
  | cons a as ih =>
    cases l with
    | nil => simp [LENGTH]
    | cons b bs =>
      rintro ⟨⟨hn,hd⟩,len⟩
      have e := ih bs ⟨hd,Nat.succ.inj len⟩
      simp only [MAP, type.Tyapp.injEq, true_and] at e ⊢
      rw [List.map_cons, ZIP, List.map_cons]
      congr 1
      · simp [TYPE_SUBST,REV_ASSOCD]
      · refine Eq.trans ?_ e
        apply List.map_congr_left
        intro t ht
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        have ne : a ≠ v := fun he => hn (he.symm ▸ hv)
        simp [TYPE_SUBST,REV_ASSOCD,ne]

/- HOL4: Theorem LENGTH_mlstring_sort[local]:
  LENGTH (mlstring_sort (tvars a)) = LENGTH (tvars a) -/
theorem LENGTH_mlstring_sort (a : term) :
    LENGTH (mlstring_sort (tvars a)) = LENGTH (tvars a) := by
  have d := (ALL_DISTINCT_MAP_explode _).mpr (tvars_ALL_DISTINCT a)
  have e := LENGTH_STRING_SORT _ d
  simpa [mlstring_sort, LENGTH, MAP] using e

/- HOL4: Theorem type_instantiations:
  (∀name l. ?σ.
    TYPE_SUBST σ (Tyapp name (MAP Tyvar (GENLIST (λx. implode (REPLICATE (SUC x) #"a")) (LENGTH l))))
    = Tyapp name l)
  ∧ (∀pred l name. LENGTH l = LENGTH (tvars pred) ⇒
      ?σ.
        TYPE_SUBST σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) = Tyapp name l) -/
theorem type_instantiations :
    (∀ name (l : List type), ∃ σ,
      TYPE_SUBST σ (Tyapp name (MAP Tyvar
        (GENLIST (fun x => implode (REPLICATE (x + 1) (chr 'a'))) (LENGTH l)))) = Tyapp name l) ∧
    (∀ pred (l : List type) name, LENGTH l = LENGTH (tvars pred) →
      ∃ σ, TYPE_SUBST σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) = Tyapp name l) := by
  constructor
  · intro n l
    have inj : Function.Injective (fun x : Nat => implode (REPLICATE (x + 1) (chr 'a'))) := by
      intro x y e
      exact Nat.succ.inj (REPLICATE_inj _ _ _ (mlstring.implode.inj e))
    refine ⟨_, TYPE_SUBST_ZIP_ident n (tyNames (LENGTH l)) l ?_⟩
    rw [distinct_iff,tyNames,gen_eq]
    exact ⟨List.nodup_range.map _ (fun _ _ g e => g (inj e)), by simp [LENGTH]⟩
  · intro p l n h
    refine ⟨_,TYPE_SUBST_ZIP_ident n _ l ⟨?_, h.trans (LENGTH_mlstring_sort p).symm⟩⟩
    rw [distinct_iff]
    exact ((distinct_iff _).mp (ALL_DISTINCT_STRING_SORT _)).map implode (fun _ _ g e => g (mlstring.implode.inj e))

/- HOL4: Theorem allTypes_subtypes_at[local]:
  !ty x. MEM x (allTypes' ty)
  ==> ?p. subtype_at ty p = SOME x
  /\ !q. IS_PREFIX p q /\ p <> q ==>  (THE (subtype_at ty q)) ∉ nonbuiltin_types -/
theorem allTypes_subtypes_at :
    ∀ ty x, MEM x (allTypes' ty) →
      ∃ p, subtype_at ty p = some x ∧
        ∀ q, IS_PREFIX p q ∧ p ≠ q → THE (subtype_at ty q) ∉ nonbuiltin_types := by
  intro t x h
  by_cases hn : t ∈ nonbuiltin_types
  · have e : allTypes' t = [t] := by
      cases t with
      | Tyvar => rw [allTypes']
      | Tyapp n l =>
        change ¬is_builtin_type (Tyapp n l) at hn
        simp only [is_builtin_type,List.length_eq_zero_iff] at hn
        rw [allTypes',if_neg (fun g => hn (.inl g)),if_neg (fun g => hn (.inr g))]
    rw [e] at h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨[],rfl,?_⟩
    rintro (_|_) ⟨g,ne⟩ <;> contradiction
  have b : is_builtin_type t := Classical.byContradiction hn
  cases t with
  | Tyvar => contradiction
  | Tyapp n l =>
    rw [app_builtin _ _ b] at h
    obtain ⟨v,hv,hx⟩ := List.mem_flatten.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,hi,ei⟩ := mem_el ha
    obtain ⟨p,e,g⟩ := allTypes_subtypes_at a x hx
    refine ⟨(n,i)::p,by rw [subtype_at,if_pos ⟨rfl,hi⟩,ei,e],?_⟩
    rintro (_|⟨⟨k,j⟩,q⟩) ⟨hp,ne⟩
    · exact fun f => f b
    · obtain ⟨he,hq⟩ := (show (k,j) = (n,i) ∧ isPREFIX q p from hp)
      cases he
      rw [subtype_at,if_pos ⟨rfl,hi⟩,ei]
      exact g q ⟨hq,fun eq => ne (by rw [eq])⟩
termination_by t _ _ => sizeOf t
decreasing_by simp_wf; subst_vars; exact Nat.lt_trans (List.sizeOf_lt_of_mem ha) (by simp +arith)

/- HOL4: Theorem subtype_at_allTypes_eq:
  !ty x. MEM x (allTypes' ty)
  <=> x ∈ nonbuiltin_types
  /\ ?p. subtype_at ty p = SOME x
  /\ !q. IS_PREFIX p q /\ p <> q ==>  (THE (subtype_at ty q)) ∉ nonbuiltin_types -/
theorem subtype_at_allTypes_eq :
    ∀ ty x, MEM x (allTypes' ty) ↔
      x ∈ nonbuiltin_types ∧ ∃ p, subtype_at ty p = some x ∧
        ∀ q, IS_PREFIX p q ∧ p ≠ q → THE (subtype_at ty q) ∉ nonbuiltin_types := by
  intro t x
  constructor
  · exact fun h => ⟨in_types_nb _ _ h,allTypes_subtypes_at _ _ h⟩
  rintro ⟨hx,p,h,g⟩
  induction p generalizing t with
  | nil =>
    rw [subtype_at] at h
    cases h
    cases x with
    | Tyvar => simp [allTypes',MEM]
    | Tyapp n l =>
      change ¬is_builtin_type (Tyapp n l) at hx
      simp only [is_builtin_type,List.length_eq_zero_iff] at hx
      rw [allTypes',if_neg (fun e => hx (.inl e)),if_neg (fun e => hx (.inr e))]
      exact .head _
  | cons z p ih =>
    rcases z with ⟨k,i⟩
    cases t with
    | Tyvar => contradiction
    | Tyapp n l =>
      rw [subtype_at] at h
      split at h
      · rename_i e
        have b : is_builtin_type (Tyapp n l) := Classical.byContradiction (g [] ⟨trivial,by simp⟩)
        rw [app_builtin _ _ b]
        refine List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (el_mem e.2),ih _ h ?_⟩
        rintro q ⟨hq,ne⟩
        have hh := g ((k,i)::q) ⟨⟨rfl,hq⟩,fun he => ne (List.cons.inj he).2⟩
        rw [subtype_at,if_pos e] at hh
        exact hh
      · contradiction

/- HOL4: Theorem type_ok_TYPE_SUBST_eq:
  !sig sigma t. type_ok sig (TYPE_SUBST sigma t) <=>
  (type_ok sig t
  /\ ∀x. MEM x (tyvars t) ⇒ type_ok sig (TYPE_SUBST sigma (Tyvar x))) -/
theorem type_ok_TYPE_SUBST_eq :
    ∀ tys sigma t, type_ok tys (TYPE_SUBST sigma t) ↔
      type_ok tys t ∧ ∀ x, MEM x (tyvars t) → type_ok tys (TYPE_SUBST sigma (Tyvar x)) := by
  intro tys s t
  refine ⟨fun h => ⟨?_,type_ok_TYPE_SUBST_imp _ _ _ h⟩,type_ok_TYPE_SUBST_alt _ _ _⟩
  have aux (l : List type) (p : type → Prop) : EVERY p l ↔ ∀ x ∈ l, p x := by
    induction l <;> simp_all [EVERY]
  induction t using type_ok.induct with
  | case1 => rw [type_ok]; trivial
  | case2 n l ih =>
    rw [TYPE_SUBST,type_ok,aux] at h
    rw [type_ok,aux]
    exact ⟨by simpa [MAP,LENGTH] using h.1,fun x hx =>
      ih x hx (h.2 _ (List.mem_map_of_mem hx))⟩

/- HOL4: Theorem TYPE_SUBST_nonbuiltin_types:
  !ty i. TYPE_SUBST i ty ∈ nonbuiltin_types
  ==> ty ∈ nonbuiltin_types -/
theorem TYPE_SUBST_nonbuiltin_types :
    ∀ ty i, TYPE_SUBST i ty ∈ nonbuiltin_types → ty ∈ nonbuiltin_types := by
  intro t i h
  change ¬is_builtin_type t
  change ¬is_builtin_type (TYPE_SUBST i t) at h
  cases t with
  | Tyvar => simp [is_builtin_type]
  | Tyapp => simpa [TYPE_SUBST, MAP, is_builtin_type] using h

/- HOL4: Theorem nonbuiltin_types_TYPE_SUBST[local]:
  !m l i. (Tyapp m l) ∈ nonbuiltin_types
  ==> TYPE_SUBST i (Tyapp m l) ∈ nonbuiltin_types -/
theorem nonbuiltin_types_TYPE_SUBST :
    ∀ m l i, Tyapp m l ∈ nonbuiltin_types → TYPE_SUBST i (Tyapp m l) ∈ nonbuiltin_types := by
  intro m l i h
  change ¬is_builtin_type (Tyapp m l) at h
  change ¬is_builtin_type _
  simpa [TYPE_SUBST, MAP, is_builtin_type] using h

/- HOL4: Theorem nonbuiltin_types_TYPE_SUBSTf[local]:
  !m l i. (Tyapp m l) ∈ nonbuiltin_types
  ==> TYPE_SUBSTf i (Tyapp m l) ∈ nonbuiltin_types -/
theorem nonbuiltin_types_TYPE_SUBSTf :
    ∀ m l i, Tyapp m l ∈ nonbuiltin_types → TYPE_SUBSTf i (Tyapp m l) ∈ nonbuiltin_types := by
  intro m l i h
  change ¬is_builtin_type (Tyapp m l) at h
  change ¬is_builtin_type _
  simpa [TYPE_SUBSTf, is_builtin_type] using h

/- HOL4: Theorem ground_types_allTypes:
  !x t. MEM x (allTypes' t)
  /\ t ∈ ground_types (sigof ctxt)
  ==> x ∈ ground_types (sigof ctxt) -/
theorem ground_types_allTypes (ctxt : List update) :
    ∀ x t, MEM x (allTypes' t) ∧ t ∈ ground_types (ctxt_sigof ctxt) →
      x ∈ ground_types (ctxt_sigof ctxt) := by
  rintro x t ⟨hm,ht⟩
  refine ⟨?_,allTypes'_type_ok _ _ _ ⟨hm,ht.2⟩⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  have h := MEM_tyvars_allTypes' t v x ⟨hv,hm⟩
  simp [MEM, ht.1] at h

/- HOL4: Theorem nonbuiltin_types_allTypes[local]:
  !ty. ty ∈ nonbuiltin_types ==> allTypes' ty = [ty] -/
theorem nonbuiltin_types_allTypes :
    ∀ ty, ty ∈ nonbuiltin_types → allTypes' ty = [ty] := by
  intro t h
  change ¬is_builtin_type t at h
  cases t with
  | Tyvar => rw [allTypes']
  | Tyapp n l =>
    simp only [is_builtin_type, List.length_eq_zero_iff] at h
    rw [allTypes',if_neg (fun e => h (.inl e)),if_neg (fun e => h (.inr e))]

/- HOL4: Theorem tyvars_allTypes_eq:
  ∀t x. MEM x (tyvars t) = MEM x (FLAT (MAP tyvars (allTypes' t))) -/
theorem tyvars_allTypes_eq :
    ∀ t x, MEM x (tyvars t) ↔ MEM x (FLAT (MAP tyvars (allTypes' t))) := by
  intro t x
  rw [mem_flat_map]
  exact ⟨tyvars_in_allTypes'_lemma _ _,fun ⟨y,h,g⟩ => MEM_tyvars_allTypes' t x y ⟨g,h⟩⟩

/- HOL4: Theorem tvars_tyvars_allTypes_eq:
  !pred x. MEM x (tvars pred) = MEM x (FLAT (MAP tyvars (allTypes pred))) -/
theorem tvars_tyvars_allTypes_eq :
    ∀ pred x, MEM x (tvars pred) ↔ MEM x (FLAT (MAP tyvars (allTypes pred))) := by
  intro t x
  rw [mem_flat_map]
  exact ⟨tyvars_in_allTypes_lemma _ _,fun ⟨y,h,g⟩ => MEM_tyvars_allTypes x y t ⟨g,h⟩⟩

/- HOL4: Theorem bool_not_allTypes:
  (!t. ¬MEM Bool (allTypes' t))
  ∧ !tm. ¬MEM Bool (allTypes tm) -/
theorem bool_not_allTypes :
    (∀ t, ¬MEM overloading_holSyntax.Bool (allTypes' t)) ∧ (∀ tm, ¬MEM overloading_holSyntax.Bool (allTypes tm)) := by
  have hb (t : type) : ¬ MEM overloading_holSyntax.Bool (allTypes' t) :=
    fun h => in_types_nb _ _ h (.inr ⟨rfl,rfl⟩)
  refine ⟨hb,?_⟩
  intro t
  induction t <;> simp_all [allTypes,MEM]

/- HOL4: Theorem extends_IS_SUFFIX:
  !ctxt ctxt1. ctxt extends ctxt1 ==> IS_SUFFIX ctxt ctxt1 -/
theorem extends_IS_SUFFIX :
    ∀ ctxt ctxt1, «extends» ctxt ctxt1 → IS_SUFFIX ctxt ctxt1 := by
  intro a b h
  induction h with
  | refl => exact ⟨[],rfl⟩
  | step _ _ _ he _ ih =>
    obtain ⟨u,rfl,_⟩ := he
    obtain ⟨l,rfl⟩ := ih
    exact ⟨u::l,rfl⟩

/- HOL4: Theorem extends_LENGTH:
  !ctxt ctxt1. ctxt extends ctxt1 ==> LENGTH ctxt1 <= LENGTH ctxt -/
theorem extends_LENGTH :
    ∀ ctxt ctxt1, «extends» ctxt ctxt1 → LENGTH ctxt1 ≤ LENGTH ctxt := by
  intro a b h
  obtain ⟨l,rfl⟩ := extends_IS_SUFFIX _ _ h
  simp [LENGTH]

/- HOL4: Theorem extends_init_LENGTH:
  ∀ctxt. extends_init ctxt ⇒ 3 ≤ LENGTH ctxt -/
theorem extends_init_LENGTH :
    ∀ ctxt, extends_init ctxt → 3 ≤ LENGTH ctxt := by
  exact fun c h => extends_LENGTH c init_ctxt h

/- HOL4: Theorem extends_init_NOT_NULL:
  !ctxt. extends_init ctxt ⇒ ~NULL ctxt -/
theorem extends_init_NOT_NULL :
    ∀ ctxt, extends_init ctxt → ¬NULL ctxt := by
  intro c h
  have := extends_init_LENGTH c h
  cases c <;> simp [LENGTH,NULL] at *

/- HOL4: Theorem extends_init_IS_SUFFIX:
  ∀ctxt. extends_init ctxt ⇒ IS_SUFFIX ctxt init_ctxt -/
theorem extends_init_IS_SUFFIX :
    ∀ ctxt, extends_init ctxt → IS_SUFFIX ctxt init_ctxt := by
  exact fun c => extends_IS_SUFFIX c init_ctxt

/- HOL4: Theorem extends_init_Fun[local]:
  extends_init ctxt ==> MEM (NewType «fun» 2) ctxt -/
theorem extends_init_Fun (ctxt : List update) :
    extends_init ctxt → MEM (NewType (mlit "fun") 2) ctxt := by
  intro h
  obtain ⟨l,rfl⟩ := extends_init_IS_SUFFIX _ h
  simp [MEM, init_ctxt]

/- HOL4: Theorem extends_init_Bool[local]:
  extends_init ctxt ==> MEM (NewType «bool» 0) ctxt -/
theorem extends_init_Bool (ctxt : List update) :
    extends_init ctxt → MEM (NewType (mlit "bool") 0) ctxt := by
  intro h
  obtain ⟨l,rfl⟩ := extends_init_IS_SUFFIX _ h
  simp [MEM, init_ctxt]

/- HOL4: Theorem extends_init_ctxt_is_std_sig:
  !ctxt. ctxt extends init_ctxt
  ==> is_std_sig (sigof ctxt) -/
theorem extends_init_ctxt_is_std_sig :
    ∀ ctxt, «extends» ctxt init_ctxt → is_std_sig (ctxt_sigof ctxt) := by
  exact fun c h => is_std_sig_extends _ _ h is_std_sig_init

/- HOL4: Theorem extends_init_NIL_orth_ctxt:
  !ctxt. extends_init ctxt
  ==> ctxt extends [] /\ orth_ctxt ctxt -/
theorem extends_init_NIL_orth_ctxt :
    ∀ ctxt, extends_init ctxt → «extends» ctxt [] ∧ orth_ctxt ctxt := by
  intro c h
  have e := extends_trans c init_ctxt [] ⟨h, init_ctxt_extends⟩
  exact ⟨e,extends_nil_orth _ e⟩

/- HOL4: Theorem extends_init_APPEND_CONS_updates:
  extends_init (l1 ++ upd::l2)
  ⇒ upd updates l2 -/
theorem extends_init_APPEND_CONS_updates (l1 : List update) (upd : update) (l2 : List update) :
    extends_init (l1 ++ upd :: l2) → updates upd l2 := by
  intro h
  exact extends_NIL_CONS_updates _ _ (extends_APPEND_NIL _ _ (extends_init_NIL_orth_ctxt _ h).1)

/- HOL4: Theorem dependency_INR_is_Const[local]:
  (!a b. dependency ctxt a (INR b) ==> ?c ty. b = Const c ty)
  ∧ !a b. dependency ctxt (INR b) a ==> ?c ty. b = Const c ty -/
theorem dependency_INR_is_Const (ctxt : List update) :
    (∀ a b, dependency ctxt a (.inr b) → ∃ c ty, b = Const c ty) ∧
    (∀ a b, dependency ctxt (.inr b) a → ∃ c ty, b = Const c ty) := by
  constructor
  · intro u t h
    cases h <;> apply allCInsts_is_Const <;> assumption
  · intro u t h
    cases h with
    | ar _ _ _ _ _ e => rcases e with rfl|rfl <;> exact ⟨_,_,rfl⟩
    | _ => exact ⟨_,_,rfl⟩

/- HOL4: Theorem subst_clos_twice[simp]:
  !a b. subst_clos (subst_clos (dependency ctxt)) a b
    = subst_clos (dependency ctxt) a b -/
theorem subst_clos_twice (ctxt : List update) :
    ∀ a b, subst_clos (subst_clos (dependency ctxt)) a b ↔ subst_clos (dependency ctxt) a b := by
  have ok {a b : Node} (h : dependency ctxt a b) : is_const_or_type a ∧ is_const_or_type b := by
    constructor
    · cases a with
      | inl => trivial
      | inr t => obtain ⟨_,_,rfl⟩ := (dependency_INR_is_Const _).2 _ _ h; trivial
    · cases b with
      | inl => trivial
      | inr t => obtain ⟨_,_,rfl⟩ := (dependency_INR_is_Const _).1 _ _ h; trivial
  intro a b
  constructor
  · rintro ⟨_,_,s,rfl,rfl,x,y,t,rfl,rfl,h⟩
    exact ⟨x,y,_,LR_TYPE_SUBST_compose _ _ _ (ok h).1,LR_TYPE_SUBST_compose _ _ _ (ok h).2,h⟩
  · rintro ⟨x,y,s,rfl,rfl,h⟩
    exact ⟨x,y,s,rfl,rfl,x,y,[],(lr_nil (ok h).1).symm,(lr_nil (ok h).2).symm,h⟩

/- HOL4: Theorem subst_clos_subset:
  !ctxt a b. dependency ctxt a b ⇒ subst_clos (dependency ctxt) a b -/
theorem subst_clos_subset :
    ∀ ctxt a b, dependency ctxt a b → subst_clos (dependency ctxt) a b := by
  intro c a b h
  refine ⟨a,b,[],(lr_nil ?_).symm,(lr_nil ?_).symm,h⟩
  · cases a with
    | inl => trivial
    | inr => obtain ⟨_,_,rfl⟩ := (dependency_INR_is_Const _).2 _ _ h; trivial
  · cases b with
    | inl => trivial
    | inr => obtain ⟨_,_,rfl⟩ := (dependency_INR_is_Const _).1 _ _ h; trivial

/- HOL4: Theorem subst_clos_dependency_INR_is_Const:
    (∀a b. subst_clos (dependency ctxt) a (INR b) ⇒ ∃c ty. b = Const c ty)
  ∧ ∀a b. subst_clos (dependency ctxt) (INR b) a ⇒ ∃c ty. b = Const c ty -/
theorem subst_clos_dependency_INR_is_Const (ctxt : List update) :
    (∀ a b, subst_clos (dependency ctxt) a (.inr b) → ∃ c ty, b = Const c ty) ∧
    (∀ a b, subst_clos (dependency ctxt) (.inr b) a → ∃ c ty, b = Const c ty) := by
  constructor
  · rintro _ t ⟨a,b,s,rfl,e,h⟩
    cases b with
    | inl => contradiction
    | inr =>
      obtain ⟨_,_,rfl⟩ := (dependency_INR_is_Const _).1 _ _ h
      rw [lr_const] at e
      exact ⟨_,_,Sum.inr.inj e⟩
  · rintro _ t ⟨a,b,s,e,rfl,h⟩
    cases a with
    | inl => contradiction
    | inr =>
      obtain ⟨_,_,rfl⟩ := (dependency_INR_is_Const _).2 _ _ h
      rw [lr_const] at e
      exact ⟨_,_,Sum.inr.inj e⟩

/- HOL4: Theorem bool_not_dependency:
  (!ctxt x. extends_init ctxt ==> ~(dependency ctxt) (INL Bool) x)
  ∧ !ctxt x. extends_init ctxt ==> ~(dependency ctxt) x (INL Bool) -/
theorem bool_not_dependency :
    (∀ ctxt x, extends_init ctxt → ¬dependency ctxt (.inl overloading_holSyntax.Bool) x) ∧
    (∀ ctxt x, extends_init ctxt → ¬dependency ctxt x (.inl overloading_holSyntax.Bool)) := by
  have ne {c : List update} {n a r : mlstring} {p : term} (e : extends_init c)
      (m : TypeDefn n p a r ∈ c) : absType n p ≠ overloading_holSyntax.Bool :=
    fun eq => (td_names e m).2.1 (type.Tyapp.inj eq).1
  constructor
  · intro c y e hd
    generalize ht : overloading_holSyntax.Bool = t at hd
    cases hd with
    | tt m _ | tc m _ => exact ne e m ht.symm
    | nt m g =>
      have eq := (type.Tyapp.inj ht).2
      simp [MAP] at eq
      rw [eq] at g
      contradiction
  · intro c x e hd
    cases hd with
    | ct _ _ _ g | tt _ g => exact bool_not_allTypes.2 _ g
    | nc g _ => exact bool_not_allTypes.1 _ g
    | ar m _ _ ev g _ =>
      exact (List.mem_cons.mp g).elim (fun eq => ne e m (eq.trans ev).symm) (bool_not_allTypes.1 _)

/- HOL4: Theorem type_constructor_dependency:
  !x l m ctxt. MEM (NewType m (LENGTH l)) ctxt /\ MEM x l
  ==> (subst_clos (dependency ctxt)) (INL (Tyapp m l)) (INL x) -/
theorem type_constructor_dependency :
    ∀ x (l : List type) m ctxt, MEM (NewType m (LENGTH l)) ctxt ∧ MEM x l →
      subst_clos (dependency ctxt) (.inl (Tyapp m l)) (.inl x) := by
  rintro x l m c ⟨h,hx⟩
  obtain ⟨s,e⟩ := type_instantiations.1 m l
  rw [TYPE_SUBST] at e
  have g := (type.Tyapp.inj e).2
  change (List.map _ (List.map _ _)) = l at g
  have hm : x ∈ List.map (TYPE_SUBST s) (List.map Tyvar (tyNames (LENGTH l))) := by rw [g]; exact hx
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact ⟨_,_,s,by change Sum.inl _ = Sum.inl (TYPE_SUBST s (Tyapp m (MAP Tyvar (tyNames (LENGTH l))))); rw [TYPE_SUBST]; exact congrArg Sum.inl e.symm,congrArg Sum.inl he.symm,.nt h hz⟩

/- HOL4: Theorem types_dependency:
  !a x ctxt. extends_init ctxt
  /\ MEM x (allTypes' a)
  ==> RTC (subst_clos (dependency ctxt)) (INL a) (INL x) -/
theorem types_dependency :
    ∀ a x ctxt, extends_init ctxt ∧ MEM x (allTypes' a) →
      RTC (subst_clos (dependency ctxt)) (.inl a) (.inl x) := by
  rintro t x c ⟨h,g⟩
  by_cases e : x = t
  · subst x; exact .refl _
  exact tc_rtc (allTypes'_subst_clos_dependency t x c ⟨h,g,e⟩)

/- HOL4: Theorem constants_dependency':
  !ctxt c σ t. extends_init ctxt
  ∧ ALOOKUP (const_list ctxt) c = SOME σ
  ∧ MEM t (allTypes' σ)
  ==> dependency ctxt (INR (Const c σ)) (INL t) -/
theorem constants_dependency' :
    ∀ ctxt c σ t, extends_init ctxt ∧ ALOOKUP (const_list ctxt) c = some σ ∧ MEM t (allTypes' σ) →
      dependency ctxt (.inr (Const c σ)) (.inl t) := by
  rintro c n t x ⟨h,g,hx⟩
  have he := (extends_init_NIL_orth_ctxt _ h).1
  have hm : MEM (n,t) (const_list c) := lookup_mem g
  rw [const_list,mem_flat_map] at hm
  obtain ⟨u,hu,hv⟩ := hm
  cases u with
  | NewAxiom | NewType => contradiction
  | NewConst =>
    simp [consts_of_upd] at hv
    obtain ⟨rfl,rfl⟩ := hv
    exact .nc hx hu
  | ConstSpec ov l p =>
    rw [consts_of_upd] at hv
    split at hv
    · contradiction
    obtain ⟨⟨k,d⟩,hd,eq⟩ := List.mem_map.mp hv
    cases eq
    have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨he,hu,hd⟩).1
    exact .ct hu hd (typed ok) (allTypes_no_tyvars2 _ _ _ ⟨typed ok,hx⟩)
  | TypeDefn k p a r =>
    have hn : absType k p ∈ nonbuiltin_types := by
      have H := td_names h hu
      change ¬is_builtin_type (Tyapp _ _)
      simp [is_builtin_type,H.1,H.2.1]
    have eq : allTypes' (absType k p) = [absType k p] := nonbuiltin_types_allTypes _ hn
    change (n,t) ∈ [(a,Fun (domain (typeof p)) (absType k p)),(r,Fun (absType k p) (domain (typeof p)))] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hv
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      refine .ar hu (type_def_fun he hu) rfl rfl ?_ (by first | left; rfl | right; rfl)
      rw [allTypes',if_pos ⟨rfl,rfl⟩] at hx
      simp [eq] at hx
      simp only [List.mem_cons]
      grind

/- HOL4: Theorem constants_dependency:
  !ctxt c ty0 ty i x. extends_init ctxt
  ∧ ALOOKUP (const_list ctxt) c = SOME ty0
  ∧ ty = TYPE_SUBST i ty0
  ∧ MEM x (allTypes' ty)
  ⇒  RTC (subst_clos (dependency ctxt)) (INR (Const c ty)) (INL x) -/
theorem constants_dependency :
    ∀ ctxt c ty0 ty i x, extends_init ctxt ∧ ALOOKUP (const_list ctxt) c = some ty0 ∧
      ty = TYPE_SUBST i ty0 ∧ MEM x (allTypes' ty) →
      RTC (subst_clos (dependency ctxt)) (.inr (Const c ty)) (.inl x) := by
  rintro c n a _ i x ⟨h,g,rfl,hx⟩
  obtain ⟨y,m,k⟩ := MEM_allTypes'_TYPE_SUBST_decompose i a x hx
  exact .step _ (.inl (TYPE_SUBST i y)) _ ⟨_,_,i,(lr_const i n a).symm,rfl,
    constants_dependency' c n a y ⟨h,g,m⟩⟩ (types_dependency _ _ _ ⟨h,k⟩)

/- HOL4: Theorem constants_dependency_TYPE_SUBSTf:
  !ctxt c ty0 ty i x. extends_init ctxt
  ∧ ALOOKUP (const_list ctxt) c = SOME ty0
  ∧ ty = TYPE_SUBSTf i ty0
  ∧ MEM x (allTypes' ty)
  ⇒ RTC (subst_clos (dependency ctxt)) (INR (Const c ty)) (INL x) -/
theorem constants_dependency_TYPE_SUBSTf :
    ∀ ctxt c ty0 ty i x, extends_init ctxt ∧ ALOOKUP (const_list ctxt) c = some ty0 ∧
      ty = TYPE_SUBSTf i ty0 ∧ MEM x (allTypes' ty) →
      RTC (subst_clos (dependency ctxt)) (.inr (Const c ty)) (.inl x) := by
  rintro c n a t s x ⟨h,g,e,hx⟩
  exact constants_dependency c n a t _ x ⟨h,g,e.trans (TYPE_SUBSTf_eq_TYPE_SUBST _ _),hx⟩

/- HOL4: Theorem indep_frag_subset_frag[local]:
  !ctxt u frag.
  (FST (indep_frag ctxt u frag)) ⊆ (FST (frag))
  /\ (SND (indep_frag ctxt u frag)) ⊆ (SND (frag)) -/
theorem indep_frag_subset_frag :
    ∀ ctxt u frag, SUBSET (indep_frag ctxt u frag).1 frag.1 ∧ SUBSET (indep_frag ctxt u frag).2 frag.2 := by
  exact fun _ _ _ => ⟨fun _ h => h.1,fun _ h => h.1⟩

/- HOL4: Theorem indep_frag_is_frag:
  !ctxt us. extends_init ctxt
  ⇒ is_sig_fragment (sigof ctxt) (indep_frag ctxt us (total_fragment (sigof ctxt))) -/
theorem indep_frag_is_frag :
    ∀ ctxt us, extends_init ctxt →
      is_sig_fragment (ctxt_sigof ctxt) (indep_frag ctxt us (total_fragment (ctxt_sigof ctxt))) := by
  intro c us h
  refine ⟨fun _ g => g.1.1,fun _ g => g.1.2,fun _ g => g.1.1,fun _ g => g.1.2,?_⟩
  intro n t hm
  apply builtin_closure_allTypes
  intro x hx
  have ht := hm.1.1.2
  rw [term_ok] at ht
  obtain ⟨a,g,_,i,e⟩ := ht
  have l := (lookup_eq (const_list c) n).symm.trans g
  have d := constants_dependency _ _ _ _ _ _ ⟨h,l,e,hx⟩
  refine ⟨⟨ground_types_allTypes c _ _ ⟨hx,hm.1.1.1⟩,in_types_nb _ _ hx⟩,?_⟩
  rintro ⟨s,u,m,k⟩
  exact hm.2 ⟨s,u,m,rtc_join d k⟩

/- HOL4: Theorem extends_init_NewType_nonbuiltin_types:
  !ctxt name l. extends_init ((NewType name (LENGTH l))::ctxt)
  ==> Tyapp name l ∈ nonbuiltin_types -/
theorem extends_init_NewType_nonbuiltin_types :
    ∀ ctxt name (l : List type), extends_init (NewType name (LENGTH l) :: ctxt) →
      Tyapp name l ∈ nonbuiltin_types := by
  intro c n l h
  have hn : NewType n (LENGTH l) ∉ init_ctxt := by
    intro m
    simp [init_ctxt] at m
    cases extends_NIL_CONS_updates _ _ (extends_init_NIL_orth_ctxt _ h).1 with
      | new_type hf =>
        have hd : extends_init c := by
          unfold extends_init at *
          cases h with
          | step _ _ _ he hd => obtain ⟨_,eq,_⟩ := he; cases eq; exact hd
        have hs := extends_init_ctxt_is_std_sig _ hd
        apply hf
        change (FLOOKUP (ctxt_tysof c) n).isSome = true
        rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
        · rw [show FLOOKUP (ctxt_tysof c) _ = _ from hs.2.1]; rfl
        · rw [show FLOOKUP (ctxt_tysof c) _ = _ from hs.1]; rfl
  change ¬is_builtin_type _
  simp only [is_builtin_type]
  rintro (⟨rfl,e⟩|⟨rfl,e⟩) <;> apply hn <;> simp [init_ctxt,LENGTH,e]

/- HOL4: Theorem extends_init_TypeDefn_nonbuiltin_types:
  !ctxt name pred abs rep l. extends_init ctxt
  /\ MEM (TypeDefn name pred abs rep) ctxt
  /\ LENGTH l = LENGTH (tvars pred)
  ==> Tyapp name l ∈ nonbuiltin_types -/
theorem extends_init_TypeDefn_nonbuiltin_types :
    ∀ ctxt name pred abs rep (l : List type),
      extends_init ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧ LENGTH l = LENGTH (tvars pred) →
      Tyapp name l ∈ nonbuiltin_types := by
  rintro c n p a r l ⟨h,g,_⟩
  have hn := td_names h g
  change ¬is_builtin_type _
  simp [is_builtin_type,hn.1,hn.2.1]

/- HOL4: Theorem upd_introduces_is_const_or_type[local]:
  !upd u. MEM u (upd_introduces upd) ⇒ is_const_or_type u -/
theorem upd_introduces_is_const_or_type :
    ∀ upd u, MEM u (upd_introduces upd) → is_const_or_type u := by
  intro u v h
  cases u <;> simp [upd_introduces,MEM] at h
  all_goals first | subst v; trivial | obtain ⟨_,_,_,rfl⟩ := h; trivial

/- HOL4: Theorem upd_introduces_nonbuiltin_types:
  !ctxt ty. extends_init ctxt
  ∧ MEM (INL ty) (upd_introduces (HD ctxt))
  ⇒ ?name l. ty = Tyapp name l ∧ Tyapp name l ∈ nonbuiltin_types -/
theorem upd_introduces_nonbuiltin_types :
    ∀ ctxt ty, extends_init ctxt ∧ MEM (.inl ty) (upd_introduces (HD ctxt)) →
      ∃ name l, ty = Tyapp name l ∧ Tyapp name l ∈ nonbuiltin_types := by
  rintro c t ⟨h,g⟩
  cases c with
  | nil => exact (extends_init_NOT_NULL _ h trivial).elim
  | cons u d =>
    cases u <;> simp [HD,upd_introduces,MEM] at g
    all_goals subst t; refine ⟨_,_,rfl,?_⟩
    · rename_i n p a r
      exact extends_init_TypeDefn_nonbuiltin_types _ _ p _ _ _ ⟨h,.head _,by
        simpa [LENGTH,MAP] using LENGTH_mlstring_sort p⟩
    · apply extends_init_NewType_nonbuiltin_types d
      simpa [tyNames,gen_eq,LENGTH,MAP] using h

/- HOL4: Theorem indep_frag_upd_is_frag:
  !ctxt upd. extends_init ctxt
  ⇒ is_sig_fragment (sigof ctxt) (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem indep_frag_upd_is_frag :
    ∀ ctxt upd, extends_init ctxt →
      is_sig_fragment (ctxt_sigof ctxt) (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))) := by
  exact fun c u h => indep_frag_is_frag c _ h

/- HOL4: Theorem indep_frag_upd_subst_clos:
  (!upd ctxt frag ty ty'. ty ∈ FST (indep_frag_upd ctxt upd frag)
  ∧ RTC (subst_clos (dependency ctxt)) (INL ty) (INL ty')
  ∧ ty' ∈ FST frag
  ==> ty' ∈ FST (indep_frag_upd ctxt upd frag))
  ∧ (!upd ctxt frag ty ty' c. ty ∈ FST (indep_frag_upd ctxt upd frag)
  ∧ RTC (subst_clos (dependency ctxt)) (INL ty) (INR (Const c ty'))
  ∧ (c,ty') ∈ SND frag
  ==> (c,ty') ∈ SND (indep_frag_upd ctxt upd frag))
  ∧ (!upd ctxt frag ty ty' c. (c,ty) ∈ SND (indep_frag_upd ctxt upd frag)
  ∧ RTC (subst_clos (dependency ctxt)) (INR (Const c ty)) (INL ty')
  ∧ ty' ∈ FST frag
  ==> ty' ∈ FST (indep_frag_upd ctxt upd frag))
  ∧ (!upd ctxt frag ty ty' c d. (c,ty) ∈ SND (indep_frag_upd ctxt upd frag)
  ∧ RTC (subst_clos (dependency ctxt)) (INR (Const c ty)) (INR (Const d ty'))
  ∧ (d,ty') ∈ SND frag
  ==> (d,ty') ∈ SND (indep_frag_upd ctxt upd frag)) -/
theorem indep_frag_upd_subst_clos :
    (∀ upd ctxt frag ty ty',
      ty ∈ (indep_frag_upd ctxt upd frag).1 ∧
      RTC (subst_clos (dependency ctxt)) (.inl ty) (.inl ty') ∧ ty' ∈ frag.1 →
      ty' ∈ (indep_frag_upd ctxt upd frag).1) ∧
    (∀ upd ctxt frag ty ty' c,
      ty ∈ (indep_frag_upd ctxt upd frag).1 ∧
      RTC (subst_clos (dependency ctxt)) (.inl ty) (.inr (Const c ty')) ∧ (c,ty') ∈ frag.2 →
      (c,ty') ∈ (indep_frag_upd ctxt upd frag).2) ∧
    (∀ upd ctxt frag ty ty' c,
      (c,ty) ∈ (indep_frag_upd ctxt upd frag).2 ∧
      RTC (subst_clos (dependency ctxt)) (.inr (Const c ty)) (.inl ty') ∧ ty' ∈ frag.1 →
      ty' ∈ (indep_frag_upd ctxt upd frag).1) ∧
    (∀ upd ctxt frag ty ty' c d,
      (c,ty) ∈ (indep_frag_upd ctxt upd frag).2 ∧
      RTC (subst_clos (dependency ctxt)) (.inr (Const c ty)) (.inr (Const d ty')) ∧ (d,ty') ∈ frag.2 →
      (d,ty') ∈ (indep_frag_upd ctxt upd frag).2) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intros
    rename_i h
    refine ⟨h.2.2,?_⟩
    rintro ⟨s,u,m,k⟩
    exact h.1.2 ⟨s,u,m,rtc_join h.2.1 k⟩

/- HOL4: Theorem dependency_LHS_const:
  dependency ctxt (INR c) u ==>
  ?cn ty. c = Const cn ty -/
theorem dependency_LHS_const (ctxt : List update) (c : term) (u : Node) :
    dependency ctxt (.inr c) u → ∃ cn ty, c = Const cn ty := by
  exact (dependency_INR_is_Const _).2 _ _

/- HOL4: Theorem extends_init_TypeDefn_nonbuiltin_constinsts:
  !ctxt name pred abs rep ty. extends_init ctxt
  /\ MEM (TypeDefn name pred abs rep) ctxt
  ==> (abs,ty) ∈ nonbuiltin_constinsts ∧ (rep,ty) ∈ nonbuiltin_constinsts -/
theorem extends_init_TypeDefn_nonbuiltin_constinsts :
    ∀ ctxt name pred abs rep ty, extends_init ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt →
      (abs,ty) ∈ nonbuiltin_constinsts ∧ (rep,ty) ∈ nonbuiltin_constinsts := by
  intro c n p a r ty h
  have e := td_names h.1 h.2
  exact ⟨fun g => e.2.2.1 g.1,fun g => e.2.2.2.1 g.1⟩

/- HOL4: Theorem abs_not_rep:
  ctxt extends init_ctxt ∧
  MEM (TypeDefn name pred abs rep) ctxt ⇒
  abs ≠ rep -/
theorem abs_not_rep (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
    «extends» ctxt init_ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt → abs ≠ rep := by
  exact fun h => (td_names h.1 h.2).2.2.2.2

/- HOL4: Theorem abs_rep_not_eq:
  ctxt extends init_ctxt ∧
  MEM (TypeDefn name pred abs rep) ctxt ⇒
  abs ≠ «=» ∧ rep ≠ «=» -/
theorem abs_rep_not_eq (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
    «extends» ctxt init_ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt → abs ≠ mlit "=" ∧ rep ≠ mlit "=" := by
  intro h
  have e := td_names h.1 h.2
  exact ⟨e.2.2.1,e.2.2.2.1⟩

/- HOL4: Theorem ALOOKUP_MEM_TypeDefn:
  ctxt extends init_ctxt ∧
  MEM (TypeDefn name pred abs rep) ctxt ⇒
  ALOOKUP (const_list ctxt) abs =
  ALOOKUP (consts_of_upd(TypeDefn name pred abs rep)) abs ∧
  ALOOKUP (const_list ctxt) rep =
  ALOOKUP (consts_of_upd(TypeDefn name pred abs rep)) rep ∧
  ALOOKUP (type_list ctxt) name =
  ALOOKUP (types_of_upd(TypeDefn name pred abs rep)) name -/
theorem ALOOKUP_MEM_TypeDefn (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
    «extends» ctxt init_ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt →
      ALOOKUP (const_list ctxt) abs = ALOOKUP (consts_of_upd (TypeDefn name pred abs rep)) abs ∧
      ALOOKUP (const_list ctxt) rep = ALOOKUP (consts_of_upd (TypeDefn name pred abs rep)) rep ∧
      ALOOKUP (type_list ctxt) name = ALOOKUP (types_of_upd (TypeDefn name pred abs rep)) name := by
  rintro ⟨h,m⟩
  have ne := (td_names h m).2.2.2.2
  obtain ⟨a,b,d⟩ := td_look h m
  rw [a,b,d]
  simp [ALOOKUP,consts_of_upd,types_of_upd,ne,absType]

/- HOL4: Theorem MEM_ConstSpec_NewConst:
  ctxt extends [] /\ MEM (ConstSpec T cl prop) ctxt /\
  MEM (name,trm) cl ==>
  ∃ty'. MEM (NewConst name ty') ctxt -/
theorem MEM_ConstSpec_NewConst (ctxt : List update) (cl : List (mlstring × term)) (prop : term)
    (name : mlstring) (trm : term) :
    «extends» ctxt [] ∧ MEM (ConstSpec True cl prop) ctxt ∧ MEM (name,trm) cl →
      ∃ ty', MEM (NewConst name ty') ctxt := by
  rintro ⟨h,g,m⟩
  exact (spec_origin h g m).resolve_right (fun z => z.1 trivial)

/- HOL4: Theorem TypeDefn_NewConst_non_overlapping:
  MEM (TypeDefn tyname pred abs cn) ctxt
  /\ MEM (NewConst cn ty) ctxt
  /\ ctxt extends [] ==>
  F -/
theorem TypeDefn_NewConst_non_overlapping (ctxt : List update) (tyname : mlstring)
    (pred : term) (abs cn : mlstring) (ty : type) :
    MEM (TypeDefn tyname pred abs cn) ctxt ∧ MEM (NewConst cn ty) ctxt ∧ «extends» ctxt [] → False := by
  rintro ⟨a,b,e⟩
  have eq := unique_const (k := cn) e a b (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd])
  contradiction

/- HOL4: Theorem TypeDefn_NewConst_non_overlapping_abs:
  MEM (TypeDefn tyname pred cn rep) ctxt
  /\ MEM (NewConst cn ty) ctxt
  /\ ctxt extends [] ==>
  F -/
theorem TypeDefn_NewConst_non_overlapping_abs (ctxt : List update) (tyname : mlstring)
    (pred : term) (cn rep : mlstring) (ty : type) :
    MEM (TypeDefn tyname pred cn rep) ctxt ∧ MEM (NewConst cn ty) ctxt ∧ «extends» ctxt [] → False := by
  rintro ⟨a,b,e⟩
  have eq := unique_const (k := cn) e a b (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd])
  contradiction

/- HOL4: Theorem TypeDefn_ConstSpec_non_overlapping:
  MEM (ConstSpec ov cl prop) ctxt
  /\ MEM (cn,cdefn) cl
  /\ MEM (TypeDefn tyname pred abs cn) ctxt
  /\ ctxt extends [] ==>
  F -/
theorem TypeDefn_ConstSpec_non_overlapping (ctxt : List update) (ov : Prop)
    (cl : List (mlstring × term)) (prop cdefn : term) (tyname : mlstring)
    (pred : term) (abs cn : mlstring) :
    MEM (ConstSpec ov cl prop) ctxt ∧ MEM (cn,cdefn) cl ∧
      MEM (TypeDefn tyname pred abs cn) ctxt ∧ «extends» ctxt [] → False := by
  rintro ⟨a,k,b,e⟩
  have eq := spec_unique e a k b (by simp [MAP,consts_of_upd]) (by simp)
  contradiction

/- HOL4: Theorem TypeDefn_ConstSpec_non_overlapping_abs:
  MEM (ConstSpec ov cl prop) ctxt
  /\ MEM (cn,cdefn) cl
  /\ MEM (TypeDefn tyname pred cn rep) ctxt
  /\ ctxt extends [] ==>
  F -/
theorem TypeDefn_ConstSpec_non_overlapping_abs (ctxt : List update) (ov : Prop)
    (cl : List (mlstring × term)) (prop cdefn : term) (tyname : mlstring)
    (pred : term) (cn rep : mlstring) :
    MEM (ConstSpec ov cl prop) ctxt ∧ MEM (cn,cdefn) cl ∧
      MEM (TypeDefn tyname pred cn rep) ctxt ∧ «extends» ctxt [] → False := by
  rintro ⟨a,k,b,e⟩
  have eq := spec_unique e a k b (by simp [MAP,consts_of_upd]) (by simp)
  contradiction

/- HOL4: Theorem TypeDefn_unique:
  MEM (TypeDefn tyname pred abs cn) ctxt /\
  MEM (TypeDefn tyname pred' abs' cn') ctxt /\
  ctxt extends [] ==>
  pred = pred' /\ abs = abs' /\ cn = cn' -/
theorem TypeDefn_unique (ctxt : List update) (tyname : mlstring)
    (pred pred' : term) (abs cn abs' cn' : mlstring) :
    MEM (TypeDefn tyname pred abs cn) ctxt ∧ MEM (TypeDefn tyname pred' abs' cn') ctxt ∧
      «extends» ctxt [] → pred = pred' ∧ abs = abs' ∧ cn = cn' := by
  rintro ⟨a,b,e⟩
  have eq := key_unique (f := types_of_upd) (k := tyname) ((extends_ALL_DISTINCT _ _ e).1 (by trivial))
    a b (by simp [MAP,types_of_upd]) (by simp [MAP,types_of_upd])
  cases eq
  exact ⟨rfl,rfl,rfl⟩

end holModelConservativity

namespace Aux.M14PartB
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension holModelConservativity

open _root_.Aux.M14PartB
theorem substFun (s : Subst) (a b : type) :
    TYPE_SUBST s (Fun a b) = Fun (TYPE_SUBST s a) (TYPE_SUBST s b) := by
  rw [TYPE_SUBST]; rfl

theorem substfFun (s : SigmaTy) (a b : type) :
    TYPE_SUBSTf s (Fun a b) = Fun (TYPE_SUBSTf s a) (TYPE_SUBSTf s b) := by
  rw [TYPE_SUBSTf]; rfl

theorem abs_vars (n : mlstring) (p : term) (x : mlstring) :
    x ∈ tyvars (absType n p) ↔ x ∈ tvars p := by
  have hd : ALL_DISTINCT (mlstring_sort (tvars p)) := by
    rw [distinct_iff]
    exact ((distinct_iff _).mp (ALL_DISTINCT_STRING_SORT _)).map implode (fun _ _ g e => g (mlstring.implode.inj e))
  change x ∈ tyvars (Tyapp n (MAP Tyvar (mlstring_sort (tvars p)))) ↔ _
  rw [tyvars_Tyapp_MAP_Tyvar _ _ hd]
  exact Iff.of_eq (congrFun (set_MAP_implode_STRING_SORT_MAP_explode (tvars p)) x)

theorem td_dep {tName : mlstring} {c : List update} {n a r : mlstring} {p : term} {t : type} {z : Node}
    (e : extends_init c) (m : TypeDefn n p a r ∈ c)
    (h : dependency c (.inr (Const tName t)) z) (g : tName = a ∨ tName = r) :
    t = (if tName = a then Fun (domain (typeof p)) (absType n p) else Fun (absType n p) (domain (typeof p))) ∧
    (z = Sum.inl (absType n p) ∨ dependency c (.inl (absType n p)) z) := by
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have hk : tName ∈ MAP Prod.fst (consts_of_upd (TypeDefn n p a r)) := by
    simp [MAP,consts_of_upd,g]
  have ne := (td_names e m).2.2.2.2
  cases h with
  | cc hu k _ _ | ct hu k _ _ =>
    have eq := spec_unique he hu k m hk (by simp)
    contradiction
  | nc _ hu =>
    have eq := unique_const he m hu hk (by simp [MAP,consts_of_upd])
    contradiction
  | ar hu _ eu ev hm hz =>
    rename_i n₂ p₂ a₂ r₂ x y z w
    have key : tName ∈ MAP Prod.fst (consts_of_upd (TypeDefn n₂ p₂ a₂ r₂)) := by
      simp only [term.Const.injEq] at hz
      simp [MAP,consts_of_upd]; grind
    have eq := unique_const he m hu hk key
    cases eq
    subst_vars
    constructor
    · simp only [term.Const.injEq] at hz
      split <;> grind
    · rcases List.mem_cons.mp hm with hm|hm
      · exact .inl (congrArg Sum.inl hm)
      · right
        apply dependency.tt m
        have ht := typed (extends_update_ok_TypeDefn _ _ _ _ _ ⟨he,m⟩)
        apply allTypes_no_tyvars2 _ _ _ ⟨ht,?_⟩
        have hf := type_def_fun he m
        cases htp : typeof p with
        | Tyvar => rw [htp] at hf; contradiction
        | Tyapp k l =>
          rw [htp] at hf hm
          rcases hf with ⟨rfl,hl⟩
          rw [allTypes',if_pos ⟨rfl,hl⟩]
          cases l with
          | nil => contradiction
          | cons => exact List.mem_flatten.mpr ⟨_,.head _,hm⟩

theorem td_path {c : List update} {n a r k : mlstring} {p : term} {s : Subst} {z : Node}
    (e : extends_init c) (m : TypeDefn n p a r ∈ c) (g : k = a ∨ k = r)
    (h : TC (subst_clos (dependency c)) (.inr (Const k
      (TYPE_SUBST s (if k = a then Fun (domain (typeof p)) (absType n p) else Fun (absType n p) (domain (typeof p)))))) z) :
    RTC (subst_clos (dependency c)) (.inl (TYPE_SUBST s (absType n p))) z := by
  have front {x y : Node} (v : TC (subst_clos (dependency c)) x y) :
      ∃ w, subst_clos (dependency c) x w ∧ RTC (subst_clos (dependency c)) w y := by
    induction v with
    | base _ _ f => exact ⟨_,f,.refl _⟩
    | step _ _ _ _ d ih _ =>
      obtain ⟨w,j,k⟩ := ih
      exact ⟨w,j,rtc_join k (tc_rtc d)⟩
  obtain ⟨w,⟨x,y,i,eq,rfl,d⟩,hw⟩ := front h
  cases x with
  | inl => contradiction
  | inr =>
    obtain ⟨b,t,rfl⟩ := (dependency_INR_is_Const _).2 _ _ d
    rw [lr_const] at eq
    obtain ⟨rfl,ht⟩ := term.Const.inj (Sum.inr.inj eq)
    obtain ⟨rfl,hy⟩ := td_dep e m d g
    have he : TYPE_SUBST s (absType n p) = TYPE_SUBST i (absType n p) := by
      split at ht <;> simp only [substFun,Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at ht
      · exact ht.2
      · exact ht.1
    rw [he]
    rcases hy with rfl|h'
    · exact hw
    · exact .step _ _ _ ⟨_,_,i,rfl,rfl,h'⟩ hw

end Aux.M14PartB

namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension _root_.Aux.M14PartB

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: Theorem rep_dependency_through_abs_type:
  extends_init ctxt
  ∧ (subst_clos (dependency ctxt))⁺ (INR (Const rep (TYPE_SUBST sigma (Fun abs_type rep_type)))) u
  ∧ MEM (TypeDefn tyname pred abs rep) ctxt
  [HOL4 proof text removed]
  ∧ rep_type = domain (typeof pred)
  ==> RTC (subst_clos (dependency ctxt)) (INL (TYPE_SUBST sigma abs_type)) u -/
theorem rep_dependency_through_abs_type (ctxt : List update)
    (tyname : mlstring) (pred : term) (abs rep : mlstring)
    (sigma : Subst) (abs_type rep_type : type) (u : Node) :
    extends_init ctxt ∧
      TC (subst_clos (dependency ctxt))
        (.inr (Const rep (TYPE_SUBST sigma (Fun abs_type rep_type)))) u ∧
      MEM (TypeDefn tyname pred abs rep) ctxt ∧
      abs_type = Tyapp tyname (MAP Tyvar (mlstring_sort (tvars pred))) ∧
      rep_type = domain (typeof pred) →
      RTC (subst_clos (dependency ctxt)) (.inl (TYPE_SUBST sigma abs_type)) u := by
  rintro ⟨e,h,m,rfl,rfl⟩
  apply td_path (s := sigma) (k := rep) e m (.inr rfl)
  rw [if_neg (Ne.symm (td_names e m).2.2.2.2)]
  exact h

/- HOL4: Theorem abs_dependency_through_abs_type:
  extends_init ctxt
  ∧ (subst_clos (dependency ctxt))⁺ (INR (Const abs (TYPE_SUBST sigma (Fun rep_type abs_type)))) u
  ∧ MEM (TypeDefn tyname pred abs rep) ctxt
  [HOL4 proof text removed]
  ∧ rep_type = domain (typeof pred)
  ==> RTC (subst_clos (dependency ctxt)) (INL (TYPE_SUBST sigma abs_type)) u -/
theorem abs_dependency_through_abs_type (ctxt : List update)
    (tyname : mlstring) (pred : term) (abs rep : mlstring)
    (sigma : Subst) (abs_type rep_type : type) (u : Node) :
    extends_init ctxt ∧
      TC (subst_clos (dependency ctxt))
        (.inr (Const abs (TYPE_SUBST sigma (Fun rep_type abs_type)))) u ∧
      MEM (TypeDefn tyname pred abs rep) ctxt ∧
      abs_type = Tyapp tyname (MAP Tyvar (mlstring_sort (tvars pred))) ∧
      rep_type = domain (typeof pred) →
      RTC (subst_clos (dependency ctxt)) (.inl (TYPE_SUBST sigma abs_type)) u := by
  rintro ⟨e,h,m,rfl,rfl⟩
  apply td_path (s := sigma) (k := abs) e m (.inl rfl)
  rw [if_pos rfl]
  exact h

/- HOL4: Theorem rep_abs_indep_frag_upd:
  ∀σ name pred l abs rep ctxt upd.
  MEM upd ctxt
  ∧ MEM (TypeDefn name pred abs rep) ctxt
  ∧ is_fun (typeof pred)
  ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types
  ∧ ((abs, (TYPE_SUBST σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))))) ∈ (SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))))
  ∨ (rep, (TYPE_SUBST σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))))
  ∈ SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))))
  ⇒ (TYPE_SUBST σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))
    ∈ FST (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem rep_abs_indep_frag_upd {α : Type} [Nonempty α] :
    ∀ σ name pred (_l : α) abs rep ctxt upd,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      is_fun (typeof pred) ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      ((abs, TYPE_SUBST σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 ∨
       (rep, TYPE_SUBST σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2) →
      TYPE_SUBST σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).1 := by
  rintro s n p _ a r c u ⟨_,m,g,h,k⟩
  have sub_ground (a b : type) (sg : sig) (g : subtype a b ∧ b ∈ ground_types sg) :
      a ∈ ground_types sg := by
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_,subtype_type_ok _ _ _ ⟨g.2.2,g.1⟩⟩
    intro x hx
    have k := (subtype_tyvars x b).mpr (subtype_trans _ _ _ ⟨(subtype_tyvars _ _).mp hx,g.1⟩)
    simp [MEM,g.2.1] at k
  have nb := nonbuiltin_types_TYPE_SUBST _ _ s h
  have edge (b : mlstring) (t : type)
      (eq : Const b t = Const a (Fun (domain (typeof p)) (absType n p)) ∨
          Const b t = Const r (Fun (absType n p) (domain (typeof p)))) :
      subst_clos (dependency c) (.inr (Const b (TYPE_SUBST s t))) (.inl (TYPE_SUBST s (absType n p))) :=
    ⟨_,_,s,(lr_const _ _ _).symm,rfl,.ar m g rfl rfl (.head _) eq⟩
  rcases k with k|k
  · refine indep_frag_upd_subst_clos.2.2.1 u c _ _ _ a ⟨k,
      .step _ _ _ (edge _ _ (.inl rfl)) (.refl _),?_,nb⟩
    refine sub_ground _ _ _ ⟨?_,k.1.1.1⟩
    rw [substFun]; exact (subtype_Tyapp _ _ _).mpr (.inr ⟨_,.refl _,.tail _ (.head _)⟩)
  · refine indep_frag_upd_subst_clos.2.2.1 u c _ _ _ r ⟨k,
      .step _ _ _ (edge _ _ (.inr rfl)) (.refl _),?_,nb⟩
    refine sub_ground _ _ _ ⟨?_,k.1.1.1⟩
    rw [substFun]; exact (subtype_Tyapp _ _ _).mpr (.inr ⟨_,.refl _,.head _⟩)

/- HOL4: Theorem rep_abs_indep_frag_upd_TYPE_SUBSTf:
  ∀ctxt upd σ name pred abs rep.
  MEM upd ctxt
  ∧ MEM (TypeDefn name pred abs rep) ctxt
  ∧ is_fun (typeof pred)
  ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types
  ∧ ((abs, (TYPE_SUBSTf σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))))) ∈ (SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))))
  ∨ (rep, (TYPE_SUBSTf σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))))
  ∈ SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))))
  ⇒ (TYPE_SUBSTf σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))
    ∈ FST (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem rep_abs_indep_frag_upd_TYPE_SUBSTf :
    ∀ ctxt upd σ name pred abs rep,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      is_fun (typeof pred) ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      ((abs, TYPE_SUBSTf σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 ∨
       (rep, TYPE_SUBSTf σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2) →
      TYPE_SUBSTf σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).1 := by
  rintro c u s n p a r ⟨m,g,h,k,d⟩
  let i := MAP (fun x => (s x,Tyvar x)) (tyvars (Fun (domain (typeof p)) (absType n p)))
  have e : TYPE_SUBSTf s (Fun (domain (typeof p)) (absType n p)) = TYPE_SUBST i (Fun (domain (typeof p)) (absType n p)) :=
    TYPE_SUBSTf_eq_TYPE_SUBST _ _
  change _ ∨ _ at d
  rw [substfFun,substFun] at e
  simp only [Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at e
  simp only [substfFun,show TYPE_SUBSTf s (domain (typeof p)) = _ from e.1,
    show TYPE_SUBSTf s (Tyapp n (MAP Tyvar (mlstring_sort (tvars p)))) = _ from e.2,← substFun] at d
  change TYPE_SUBSTf s (absType n p) ∈ _
  rw [e.2]
  exact rep_abs_indep_frag_upd i n p () a r c u ⟨m,g,h,k,d⟩

/- HOL4: Theorem rep_abs_indep_frag_upd':
  ∀σ name pred abs rep ctxt upd.
  MEM upd ctxt
  ∧ MEM (TypeDefn name pred abs rep) ctxt
  ∧ ctxt extends init_ctxt
  ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types
  ∧ (TYPE_SUBST σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))
    ∈ FST (indep_frag_upd ctxt upd (total_fragment (sigof ctxt)))
  ⇒ (abs, (TYPE_SUBST σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))))) ∈ (SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))))
  ∧ (rep, (TYPE_SUBST σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))))
  ∈ SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem rep_abs_indep_frag_upd' :
    ∀ σ name pred abs rep ctxt upd,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      «extends» ctxt init_ctxt ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      TYPE_SUBST σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).1 →
      (abs, TYPE_SUBST σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 ∧
      (rep, TYPE_SUBST σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 := by
  rintro s n p a r c u ⟨mu,m,e,h,k⟩
  have hs := extends_init_ctxt_is_std_sig _ e
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have hv : TYPE_SUBST s (absType n p) ∈ ground_types (ctxt_sigof c) := k.1.1
  have ht : TYPE_SUBST s (domain (typeof p)) ∈ ground_types (ctxt_sigof c) := by
    have sub (x : mlstring) (hx : x ∈ tyvars (domain (typeof p))) :=
      (abs_vars n p x).mpr (extends_update_ok_TypeDefn'' _ _ _ _ _ _ ⟨he,hs,m,hx⟩)
    constructor
    · have tv := hv.1
      rw [TYPE_SUBST_eq_TYPE_SUBSTf,tyvars_TYPE_SUBSTf_eq_NIL] at tv ⊢
      exact fun x hx => tv x (sub x hx)
    · apply (type_ok_TYPE_SUBST_eq _ _ _).mpr
      exact ⟨extends_update_ok_TypeDefn' _ _ _ _ _ ⟨he,hs,m⟩,
        fun x hx => ((type_ok_TYPE_SUBST_eq _ _ _).mp hv.2).2 x (sub x hx)⟩
  have l := td_look e m
  have aux (b : mlstring) (t : type) (hb : b = a ∨ b = r)
      (look : ALOOKUP (const_list c) b = some t)
      (gt : TYPE_SUBST s t ∈ ground_types (ctxt_sigof c))
      (path : ∀ z, TC (subst_clos (dependency c)) (.inr (Const b (TYPE_SUBST s t))) z →
          RTC (subst_clos (dependency c)) (.inl (TYPE_SUBST s (absType n p))) z) :
      (b,TYPE_SUBST s t) ∈ (indep_frag_upd c u (total_fragment (ctxt_sigof c))).2 := by
    have nb := extends_init_TypeDefn_nonbuiltin_constinsts c n p a r (TYPE_SUBST s t) ⟨e,m⟩
    refine ⟨⟨ground_const_mem e (lookup_mem look) ⟨s,rfl⟩ gt,hb.elim (fun eq => eq.symm ▸ nb.1) (fun eq => eq.symm ▸ nb.2)⟩,?_⟩
    rintro ⟨i,v,g,d⟩
    have ne : Sum.inr (Const b (TYPE_SUBST s t)) ≠ LR_TYPE_SUBST i v := by
      intro eq
      cases u <;> simp [upd_introduces] at g
      · obtain ⟨x,y,mx,rfl⟩ := g
        rw [lr_const] at eq
        obtain rfl := (term.Const.inj (Sum.inr.inj eq)).1
        rcases hb with rfl|rfl
        · exact TypeDefn_ConstSpec_non_overlapping_abs _ _ _ _ _ _ _ _ _ ⟨mu,mx,m,he⟩
        · exact TypeDefn_ConstSpec_non_overlapping _ _ _ _ _ _ _ _ _ ⟨mu,mx,m,he⟩
      · subst v; contradiction
      · subst v; contradiction
      · subst v
        rw [lr_const] at eq
        obtain rfl := (term.Const.inj (Sum.inr.inj eq)).1
        rcases hb with rfl|rfl
        · exact TypeDefn_NewConst_non_overlapping_abs _ _ _ _ _ _ ⟨m,mu,he⟩
        · exact TypeDefn_NewConst_non_overlapping _ _ _ _ _ _ ⟨m,mu,he⟩
    have tc {x y : Node} (d : RTC (subst_clos (dependency c)) x y) :
        x ≠ y → TC (subst_clos (dependency c)) x y := by
      clear ne
      induction d with
      | refl => exact fun g => (g rfl).elim
      | step x y z h _ ih =>
        intro _
        by_cases eq : y = z
        · subst z; exact .base _ _ h
        exact .step _ _ _ (.base _ _ h) (ih eq)
    exact k.2 ⟨i,v,g,path _ (tc d ne)⟩
  exact ⟨aux _ _ (.inl rfl) l.1 (by rw [substFun]; exact ground_fn hs ht hv)
      (fun _ d => abs_dependency_through_abs_type _ _ _ _ _ _ _ _ _ ⟨e,d,m,rfl,rfl⟩),
    aux _ _ (.inr rfl) l.2.1 (by rw [substFun]; exact ground_fn hs hv ht)
      (fun _ d => rep_dependency_through_abs_type _ _ _ _ _ _ _ _ _ ⟨e,d,m,rfl,rfl⟩)⟩

/- HOL4: Theorem rep_abs_indep_frag_upd'_TYPE_SUBSTf:
  ∀ctxt upd σ name pred abs rep.
  MEM upd ctxt
  ∧ MEM (TypeDefn name pred abs rep) ctxt
  ∧ ctxt extends init_ctxt
  ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types
  ∧ (TYPE_SUBSTf σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))
    ∈ FST (indep_frag_upd ctxt upd (total_fragment (sigof ctxt)))
  ⇒ (abs, (TYPE_SUBSTf σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))))) ∈ (SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))))
  ∧ (rep, (TYPE_SUBSTf σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))))
  ∈ SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem rep_abs_indep_frag_upd'_TYPE_SUBSTf :
    ∀ ctxt upd σ name pred abs rep,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      «extends» ctxt init_ctxt ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      TYPE_SUBSTf σ (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).1 →
      (abs, TYPE_SUBSTf σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 ∧
      (rep, TYPE_SUBSTf σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 := by
  rintro c u s n p a r ⟨m,g,h,k,d⟩
  let i := MAP (fun x => (s x,Tyvar x)) (tyvars (Fun (domain (typeof p)) (absType n p)))
  have e := TYPE_SUBSTf_eq_TYPE_SUBST (Fun (domain (typeof p)) (absType n p)) s
  rw [substfFun,substFun] at e
  simp only [Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at e
  have ea : TYPE_SUBSTf s (Tyapp n (MAP Tyvar (mlstring_sort (tvars p)))) = TYPE_SUBST i (absType n p) := e.2
  have er : TYPE_SUBSTf s (domain (typeof p)) = TYPE_SUBST i (domain (typeof p)) := e.1
  rw [ea] at d
  simp only [substfFun,ea,er,← substFun]
  exact rep_abs_indep_frag_upd' i n p a r c u ⟨m,g,h,k,d⟩

/- HOL4: Theorem type_ok_subtype_lemma:
  !ty0.
  type_ok (tysig |+ (name,arity)) ty0 /\
  ~type_ok tysig ty0 ==>
  ?args. RTC subtype1 (Tyapp name args) ty0 /\
          arity = LENGTH args /\
          EVERY (type_ok(tysig |+ (name,arity))) args -/
theorem type_ok_subtype_lemma (tys : tysig) (name : mlstring) (arity : Nat) :
    ∀ ty0, type_ok (FUPDATE tys (name,arity)) ty0 ∧ ¬type_ok tys ty0 →
      ∃ args, subtype (Tyapp name args) ty0 ∧ arity = LENGTH args ∧
        EVERY (type_ok (FUPDATE tys (name,arity))) args := by
  have ev (l : List type) (p : type → Prop) : EVERY p l ↔ ∀ x ∈ l, p x := by
    induction l <;> simp_all [EVERY]
  intro t
  induction t using type_ok.induct with
  | case1 => simp [type_ok]
  | case2 n l ih =>
    simp only [type_ok]
    rintro ⟨⟨h,g⟩,bad⟩
    by_cases eq : n = name
    · subst n
      exact ⟨l,.refl _,by simpa [FLOOKUP,FUPDATE] using h,g⟩
    have hn : FLOOKUP tys n = some (LENGTH l) := by simpa [FLOOKUP,FUPDATE,eq] using h
    by_cases ok : ∀ a ∈ l, type_ok tys a
    · exact (bad ⟨hn,(ev _ _).mpr ok⟩).elim
    simp only [Classical.not_forall] at ok
    obtain ⟨a,ha,na⟩ := ok
    obtain ⟨b,g₁,g₂⟩ := ih a ha ⟨(ev _ _).mp g a ha,na⟩
    exact ⟨b,(subtype_Tyapp _ _ _).mpr (.inr ⟨a,g₁,ha⟩),g₂⟩

/- HOL4: Theorem indep_frag_upd_frag_reduce:
  !ctxt upd.
  let ext = upd::ctxt;
    idf = indep_frag_upd ext upd (total_fragment (sigof ext));
  in extends_init ext
  ⇒ FST idf ⊆ FST (total_fragment (sigof ctxt))
  /\ SND idf ⊆ SND (total_fragment (sigof ctxt)) -/
theorem indep_frag_upd_frag_reduce :
    ∀ (ctxt : List update) (upd : update),
      let ext := upd :: ctxt
      let idf := indep_frag_upd ext upd (total_fragment (ctxt_sigof ext))
      extends_init ext →
        SUBSET idf.1 (total_fragment (ctxt_sigof ctxt)).1 ∧
        SUBSET idf.2 (total_fragment (ctxt_sigof ctxt)).2 := by
  intro c u
  dsimp only
  intro e
  let f := indep_frag_upd (u::c) u (total_fragment (ctxt_sigof (u::c)))
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have dep {x t : type} (sub : subtype x t) (nb : x ∈ nonbuiltin_types)
      (ok : type_ok (ctxt_tysof (u::c)) t) : RTC (subst_clos (dependency (u::c))) (.inl t) (.inl x) := by
    have aux {a b : type} (h : subtype a b) : a = b ∨ TC subtype1 a b := by
      induction h with
      | refl => exact .inl rfl
      | step _ _ _ d _ ih =>
        rcases ih with rfl|k
        · exact .inr (.base _ _ d)
        · exact .inr (.step _ _ _ (.base _ _ d) k)
    rcases aux sub with rfl|k
    · exact .refl _
    exact subtype_dependency_nonbuiltin _ _ _ ⟨k,nb,ok,e⟩
  have keep (t : type) (k : t ∈ f.1) : type_ok (ctxt_tysof c) t := by
    have ok : type_ok (ctxt_tysof (u::c)) t := k.1.1.2
    apply Classical.byContradiction
    intro bad
    have use_new (n : mlstring) (arity : Nat)
        (lk : ctxt_tysof (u::c) = FUPDATE (ctxt_tysof c) (n,arity))
        (sub : ∀ l : List type, LENGTH l = arity → ∃ v s, v ∈ upd_introduces u ∧
            LR_TYPE_SUBST s v = Sum.inl (Tyapp n l) ∧ Tyapp n l ∈ nonbuiltin_types) : False := by
      obtain ⟨l,g,len⟩ := (type_ok_type_ext c n arity t (lk ▸ ok)).resolve_left bad
      obtain ⟨v,s,m,eq,nb⟩ := sub l len
      exact k.2 ⟨s,v,m,eq.symm ▸ dep g nb ok⟩
    cases u with
    | NewType n ar =>
      apply use_new n ar rfl
      rintro l rfl
      obtain ⟨s,eq⟩ := type_instantiations.1 n l
      exact ⟨_,s,.head _,congrArg Sum.inl eq,extends_init_NewType_nonbuiltin_types _ _ _ e⟩
    | TypeDefn n p a r =>
      apply use_new n _ rfl
      intro l len
      obtain ⟨s,eq⟩ := type_instantiations.2 p l n len
      exact ⟨_,s,.head _,congrArg Sum.inl eq,extends_init_TypeDefn_nonbuiltin_types _ _ _ _ _ _ ⟨e,.head _,len⟩⟩
    | _ => exact bad ok
  refine ⟨fun t k => ⟨⟨k.1.1.1,keep t k⟩,k.1.2⟩,?_⟩
  rintro ⟨n,t⟩ k
  have h : term_ok (ctxt_sigof (u::c)) (Const n t) := k.1.1.2
  rw [term_ok] at h
  obtain ⟨a,look,ok,s,rfl⟩ := h
  have ok' : type_ok (ctxt_tysof c) (TYPE_SUBST s a) := by
    by_cases same : ctxt_tysof (u::c) = ctxt_tysof c
    · exact same ▸ (show type_ok (ctxt_tysof (u::c)) _ from ok)
    have ec : extends_init c := by
      unfold extends_init at *
      cases e with
      | refl => exact (same rfl).elim
      | step _ _ _ q d => obtain ⟨_,eq,_⟩ := q; cases eq; exact d
    apply allTypes'_type_ok2 (ctxt_sigof c) _ ⟨extends_init_ctxt_is_std_sig _ ec,?_⟩
    intro y hy
    exact keep y (allTypes'_builtin_closure f.1 _ _ ⟨(indep_frag_upd_is_frag _ u e).2.2.2.2 _ _ k,
      fun _ m => m.1.2,hy⟩)
  refine ⟨⟨⟨k.1.1.1.1,ok'⟩,?_⟩,k.1.2⟩
  rw [term_ok]
  refine ⟨a,?_,ok',s,rfl⟩
  have m := lookup_mem ((lookup_eq (const_list (u::c)) n).symm.trans look)
  rcases List.mem_append.mp m with m|m
  · exfalso
    have block (v : Node) (hv : v ∈ upd_introduces u) (eq : v = .inr (Const n a)) : False := by
      subst v
      exact k.2 ⟨s,_,hv,by rw [lr_const]; exact .refl _⟩
    cases u with
    | NewType | NewAxiom => contradiction
    | NewConst =>
      simp [consts_of_upd] at m
      obtain ⟨rfl,rfl⟩ := m
      exact block _ (.head _) rfl
    | ConstSpec o l p =>
      rw [consts_of_upd] at m
      split at m
      · contradiction
      obtain ⟨⟨b,d⟩,hm,eq⟩ := List.mem_map.mp m
      cases eq
      exact block _ (List.mem_map_of_mem hm) rfl
    | TypeDefn b p x y =>
      have hm : TypeDefn b p x y ∈ TypeDefn b p x y :: c := .head _
      have nb : absType b p ∈ nonbuiltin_types :=
        extends_init_TypeDefn_nonbuiltin_types _ _ _ _ _ _ ⟨e,hm,by
          simpa [MAP,LENGTH,mlstring_sort] using LENGTH_mlstring_sort p⟩
      have g := rep_abs_indep_frag_upd s b p () x y _ _ ⟨hm,hm,type_def_fun he hm,nb,by
        change (n,a) ∈ [(x,Fun (domain (typeof p)) (absType b p)),(y,Fun (absType b p) (domain (typeof p)))] at m
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
        rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl k
        · exact .inr k⟩
      exact g.2 ⟨s,_,.head _,.refl _⟩
  · exact (lookup_eq (const_list c) n).trans (lookup_of_mem
      ((extends_ALL_DISTINCT _ _ (extends_APPEND_NIL [u] c he)).2 (by trivial)) m)

/- HOL4: Theorem indep_frag_upd_is_frag':
  !ctxt upd. extends_init ctxt
  ⇒ is_sig_fragment (sigof (TL ctxt)) (indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt))) -/
theorem indep_frag_upd_is_frag' {α : Type} [Nonempty α] :
    ∀ ctxt (_upd : α), extends_init ctxt →
      is_sig_fragment (ctxt_sigof (TL ctxt)) (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))) := by
  intro c _ h
  have g := indep_frag_upd_is_frag c (HD c) h
  have sub : SUBSET (indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))).1 (total_fragment (ctxt_sigof (TL c))).1 ∧
      SUBSET (indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))).2 (total_fragment (ctxt_sigof (TL c))).2 := by
    cases c with
    | nil => exact (extends_init_NOT_NULL _ h trivial).elim
    | cons u c => exact indep_frag_upd_frag_reduce c u h
  exact ⟨fun x k => (sub.1 x k).1,g.2.1,fun x k => (sub.2 x k).1,g.2.2.2⟩

/- HOL4: Theorem indep_frag_upd_frag_reduce_TL:
  !ctxt.
  ctxt extends init_ctxt
  ⇒ FST(indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt))) ⊆ FST (total_fragment (sigof(TL ctxt)))
  /\ SND(indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt))) ⊆ SND (total_fragment (sigof(TL ctxt))) -/
theorem indep_frag_upd_frag_reduce_TL :
    ∀ ctxt, «extends» ctxt init_ctxt →
      SUBSET (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))).1
        (total_fragment (ctxt_sigof (TL ctxt))).1 ∧
      SUBSET (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))).2
        (total_fragment (ctxt_sigof (TL ctxt))).2 := by
  intro c h
  cases c with
  | nil => exact (extends_init_NOT_NULL _ h trivial).elim
  | cons u c => exact indep_frag_upd_frag_reduce c u h

/- HOL4: Theorem model_conservative_extension_prop:
  is_set_theory ^mem ⇒
    ∀ctxt upd Δ Γ ind. extends_init (upd::ctxt)
    ∧ inhabited ind
    ∧ is_frag_interpretation (total_fragment (sigof ctxt)) Δ Γ
    ⇒
      (!c ty. (c,ty) ∈ SND (indep_frag_upd (upd::ctxt) upd (total_fragment (sigof (upd::ctxt)))) ∧
          (∀tm. upd ≠ NewAxiom tm)
        ⇒ term_interpretation_ext_of ind upd ctxt Δ Γ c ty = Γ (c,ty))
      ∧
      (!ty. ty ∈ FST (indep_frag_upd (upd::ctxt) upd (total_fragment (sigof (upd::ctxt)))) ∧
          (∀tm. upd ≠ NewAxiom tm)
        ⇒ type_interpretation_ext_of ind upd ctxt Δ Γ ty = Δ ty) -/
theorem model_conservative_extension_prop :
    is_set_theory mem →
      ∀ ctxt upd Δ Γ ind, extends_init (upd :: ctxt) ∧ inhabited mem ind ∧
        is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt)) Δ Γ →
        (∀ c ty, (c,ty) ∈ (indep_frag_upd (upd :: ctxt) upd (total_fragment (ctxt_sigof (upd :: ctxt)))).2 ∧
          (∀ tm, upd ≠ NewAxiom tm) →
          term_interpretation_ext_of mem ind upd ctxt Δ Γ c ty = Γ (c,ty)) ∧
        (∀ ty, ty ∈ (indep_frag_upd (upd :: ctxt) upd (total_fragment (ctxt_sigof (upd :: ctxt)))).1 ∧
          (∀ tm, upd ≠ NewAxiom tm) →
          type_interpretation_ext_of mem ind upd ctxt Δ Γ ty = Δ ty) := by
  rintro _ c u d g i ⟨h,_,_⟩
  exact ⟨fun n t k => (interpret_keep mem i u c d g h k.2).1 n t k.1,
    fun t k => (interpret_keep mem i u c d g h k.2).2 t k.1⟩

/- HOL4: Theorem upd_introduces_introduced_before:
  MEM (INR (Const c ty)) (upd_introduces upd)
  ∧ extends_init (upd::ctxt)
  ∧ MEM (TypeDefn tyname pred abs c) ctxt
  ⇒ F -/
theorem upd_introduces_introduced_before (c : mlstring) (ty : type)
    (upd : update) (ctxt : List update) (tyname : mlstring) (pred : term) (abs : mlstring) :
    MEM (.inr (Const c ty)) (upd_introduces upd) ∧ extends_init (upd :: ctxt) ∧
      MEM (TypeDefn tyname pred abs c) ctxt → False := by
  rintro ⟨m,h,g⟩
  have e := (extends_init_NIL_orth_ctxt _ h).1
  cases upd <;> simp [upd_introduces,MEM] at m
  · obtain ⟨a,b,k,rfl,rfl⟩ := m
    exact TypeDefn_ConstSpec_non_overlapping _ _ _ _ _ _ _ _ _ ⟨.head _,k,.tail _ g,e⟩
  · obtain ⟨rfl,rfl⟩ := m
    exact TypeDefn_NewConst_non_overlapping _ _ _ _ _ _ ⟨.tail _ g,.head _,e⟩

/- HOL4: Theorem terms_of_frag_uninst_subst:
  ∀p frag sigma sigma'.
  p ∈ terms_of_frag_uninst frag sigma ∧
  (∀x. MEM x (tvars p) ⇒ sigma x = sigma' x)
  ⇒
  p ∈ terms_of_frag_uninst frag sigma' -/
theorem terms_of_frag_uninst_subst :
    ∀ p frag (sigma sigma' : SigmaTy),
      p ∈ terms_of_frag_uninst frag sigma ∧ (∀ x, MEM x (tvars p) → sigma x = sigma' x) →
      p ∈ terms_of_frag_uninst frag sigma' := by
  rintro p f s r ⟨h,g⟩
  refine ⟨?_,?_,h.2.2⟩
  · rintro _ ⟨⟨⟨n,t⟩,rfl,m⟩,nb⟩
    apply h.1
    refine ⟨⟨(n,t),?_,m⟩,nb⟩
    have e := (TYPE_SUBSTf_eq_TYPE_SUBSTf t s r).mpr (fun x hx => g x (consts_of_term_tyvars_tvars _ _ _ _ ⟨m,hx⟩))
    simp [e]
  · have e : (allTypes p).map (TYPE_SUBSTf s) = (allTypes p).map (TYPE_SUBSTf r) := by
      apply List.map_congr_left
      intro t m
      exact (TYPE_SUBSTf_eq_TYPE_SUBSTf t s r).mpr (fun x hx => g x (MEM_tyvars_allTypes _ _ _ ⟨hx,m⟩))
    rw [← e]
    exact h.2.1

end holModelConservativity

namespace Aux.M14PartB
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension holModelConservativity

open _root_.Aux.M14PartB holModelConservativity.Aux
variable {U : Type} [Nonempty U] (mem : U → U → Prop)
theorem all_fn (a b : type) : allTypes' (Fun a b) = allTypes' a ++ allTypes' b := by
  rw [allTypes',if_pos ⟨rfl,rfl⟩]
  simp

theorem ext_agree (d g : Delta U) (t : type) (h : ∀ a ∈ allTypes' t, d a = g a) :
    ext_type_frag_builtins mem d t = ext_type_frag_builtins mem g t := by
  have k := builtin_closure_allTypes t (LIST_TO_SET (allTypes' t)) (fun _ m => m)
  generalize he : LIST_TO_SET (allTypes' t) = f at k
  have hn : SUBSET f nonbuiltin_types := by rw [←he]; exact fun x m => in_types_nb t x m
  clear he
  induction k with
  | inj m =>
    have b := hn _ m
    rw [ext_type_frag_builtins_nonbuiltin _ _ _ b,ext_type_frag_builtins_nonbuiltin _ _ _ b]
    exact h _ (by rw [nonbuiltin_types_allTypes _ b]; exact .head _)
  | bool => rw [ext_type_frag_builtins_Bool,ext_type_frag_builtins_Bool]
  | fn _ _ i j =>
    rw [all_fn] at h
    rw [ext_type_frag_builtins_Fun,ext_type_frag_builtins_Fun,
      i (fun _ m => h _ (List.mem_append_left _ m)),j (fun _ m => h _ (List.mem_append_right _ m))]

theorem eval_agree (s : Subst) (d d' : Delta U) (g g' : valuation U)
    (t : term) (v : valuation U) (sg : sig) (ok : term_ok sg t)
    (ht : ∀ x ∈ allTypes t, ∀ y ∈ allTypes' (TYPE_SUBST s x), d y = d' y)
    (hc : ∀ n a, (n,a) ∈ consts_of_term t → (n,a) ∈ nonbuiltin_constinsts →
      g (n,TYPE_SUBST s a) = g' (n,TYPE_SUBST s a)) :
    termsem_ext0 mem d g v (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) t =
    termsem_ext0 mem d' g' v (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) t := by
  unfold termsem_ext0
  induction t generalizing v with
  | Var => rfl
  | Const n a =>
    rw [termsem0,termsem0,←TYPE_SUBST_eq_TYPE_SUBSTf,ext_term_frag_builtins0,ext_term_frag_builtins0]
    split
    · rename_i hb
      obtain ⟨_,b,eq⟩ := hb
      have eg : ext_type_frag_builtins mem d b = ext_type_frag_builtins mem d' b := by
        apply ext_agree
        intro y hy
        have hm : y ∈ allTypes' (TYPE_SUBST s a) := by
          rw [eq,all_fn]; exact List.mem_append_left _ hy
        obtain ⟨x,hx,gx⟩ := MEM_allTypes'_TYPE_SUBST_decompose _ _ _ hm
        exact ht x hx y gx
      rw [eq]
      dsimp only [domain]
      unfold ext_type_frag_builtins at eg
      rw [eg]
    · rename_i hb
      apply hc n a (by simp [consts_of_term]; rfl)
      rw [TYPE_SUBST_eq_TYPE_SUBSTf] at hb
      exact nonbuiltin_constinsts_TYPE_SUBSTf _ _ _ hb
  | Comb a b i j =>
    rw [term_ok] at ok
    rw [termsem0,termsem0,
      i v ok.1 (fun x m => ht x (List.mem_append_left _ m)) (fun n t m => hc n t (Or.inl m)),
      j v ok.2.1 (fun x m => ht x (List.mem_append_right _ m)) (fun n t m => hc n t (Or.inr m))]
  | Abs a b _ j =>
    rw [term_ok] at ok
    obtain ⟨n,t,rfl,_,ok⟩ := ok
    have eg (l : type) (m : ∀ x ∈ allTypes' l, x ∈ allTypes (Abs (Var n t) b)) :
        ext_type_frag_builtins0 mem d (TYPE_SUBST s l) = ext_type_frag_builtins0 mem d' (TYPE_SUBST s l) := by
      apply ext_agree
      intro y hy
      obtain ⟨x,hx,gx⟩ := MEM_allTypes'_TYPE_SUBST_decompose _ _ _ hy
      exact ht x (m _ hx) y gx
    rw [termsem0,termsem0,← TYPE_SUBST_eq_TYPE_SUBSTf,← TYPE_SUBST_eq_TYPE_SUBSTf,
      eg t (fun _ m => List.mem_append_left _ m),
      eg (typeof b) (fun _ m => List.mem_append_right _ (allTypes_no_tyvars2 _ _ _ ⟨typed ok,m⟩))]
    apply congrArg
    funext x
    exact j _ ok (fun _ m => ht _ (List.mem_append_right _ m)) (fun n t m => hc n t (Or.inr m))

theorem step_tc {α : Type} {R : α → α → Prop} {x y z : α} (h : R x y) (k : RTC R y z) : TC R x z := by
  induction k generalizing x with
  | refl => exact .base _ _ h
  | step _ _ _ g _ i => exact .step _ _ _ (.base _ _ h) (i g)

theorem eval_def_eq {c : List update} {z : Node} (s : Subst) (t : term)
    (recall full : Node → U) (e : extends_init c) (ok : term_ok (ctxt_sigof c) t)
    (agree : ∀ w, TC (subst_clos (dependency c)) z w → recall w = full w)
    (ty : ∀ x ∈ allTypes t, subst_clos (dependency c) z (.inl (TYPE_SUBST s x)))
    (co : ∀ b ∈ allCInsts t, subst_clos (dependency c) z (LR_TYPE_SUBST s (.inr b))) :
    evalDefinition mem recall s t = termsem_ext0 mem (fun x => full (.inl x))
      (fun y => full (.inr (Const y.1 y.2))) (empty_valuation0 mem) (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) t := by
  unfold evalDefinition
  apply eval_agree _ _ _ _ _ _ _ _ _ ok
  · intro x hx y hy
    rw [if_pos (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hx,hy⟩)]
    exact agree _ (step_tc (ty x hx) (types_dependency _ _ _ ⟨e,hy⟩))
  · intro n a m b
    have hd := co _ (consts_of_term_nonbuiltin_allCInsts _ _ _ _ ⟨m,b,ok⟩)
    rw [lr_const] at hd
    dsimp only
    rw [if_pos ⟨a,rfl,m,b⟩]
    exact agree _ (.base _ _ hd)

theorem partial_source {α β : Type} {f : α → Option β} {l : List α} {b : β}
    (m : b ∈ mapPartial f l) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [mapPartial] at m
    split at m
    · obtain ⟨x,k,h⟩ := ih m
      exact ⟨x,.tail _ k,h⟩
    · rename_i u hu
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨a,.head _,hu⟩
      obtain ⟨x,k,h⟩ := ih m
      exact ⟨x,.tail _ k,h⟩

theorem filter_src {α : Type} {f : α → Prop} {l : List α} {a : α} (m : a ∈ FILTER f l) :
    a ∈ l ∧ f a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [FILTER] at m
    split at m
    · rename_i h
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨.head _,h⟩
      exact ⟨.tail _ (ih m).1,(ih m).2⟩
    · exact ⟨.tail _ (ih m).1,(ih m).2⟩

theorem type_src {t : type} {c : List update} {p : term} {n : mlstring} {vs : List mlstring}
    (h : mapPartial (type_matches t) c = [(p,n,vs)]) :
    ∃ a r, TypeDefn n p a r ∈ c ∧ vs = mlstring_sort (tvars p) := by
  obtain ⟨u,k,g⟩ := partial_source (f := type_matches t) (l := c) (b := (p,n,vs)) (by rw [h];exact .head _)
  cases u <;> cases t <;> simp [type_matches] at g
  obtain ⟨_,rfl,rfl,rfl⟩ := g
  exact ⟨_,_,k,rfl⟩

theorem const_src {t : type} {c : List update} {l : List (mlstring × term)} {ls : List (List (mlstring × term))} {n : mlstring}
    (h : FILTER (fun l => [] ≠ l) (MAP (defn_matches n t) c) = l :: ls) :
    ∃ o eqs p, ConstSpec o eqs p ∈ c ∧ (n,(HD l).2) ∈ eqs := by
  have m : l ∈ FILTER (fun l => [] ≠ l) (MAP (defn_matches n t) c) := by rw [h];exact .head _
  obtain ⟨k,g⟩ := filter_src m
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp k
  cases l with
  | nil => contradiction
  | cons y l =>
    rcases y with ⟨b,d⟩
    cases u <;> simp only [defn_matches] at eq <;> try contradiction
    rename_i o eqs p
    have k := filter_src (f := fun z : mlstring × term => n = z.1 ∧ is_instance (typeof z.2) t)
      (l := eqs) (a := (b,d)) (by rw [eq];exact .head _)
    exact ⟨_,_,_,hu,by rw [k.2.1]; exact k.1⟩

theorem lookup_tc {n : mlstring} {t : type} {c : List update}
    (e : extends_init c) (ok : term_ok (ctxt_sigof c) (Const n t)) :
    ∀ x ∈ allTypes' t, TC (subst_clos (dependency c)) (.inr (Const n t)) (.inl x) := by
  intro x hx
  rw [term_ok] at ok
  obtain ⟨a,l,_,s,rfl⟩ := ok
  obtain ⟨y,hy,g⟩ := MEM_allTypes'_TYPE_SUBST_decompose _ _ _ hx
  exact step_tc ⟨_,_,s,(lr_const _ _ _).symm,rfl,
    constants_dependency' c n a y ⟨e,(lookup_eq _ _).symm.trans l,hy⟩⟩ (types_dependency _ _ _ ⟨e,g⟩)

theorem unroll (i : U) (u : update) (c : List update) (d : Delta U) (g : valuation U)
    (h : extends_init (u::c)) (z : Node) :
    let full := interpret mem i u c d g
    let f := indep_frag_upd (u::c) u (total_fragment (ctxt_sigof (u::c)))
    ∃ recall : Node → U, (∀ w, TC (subst_clos (dependency (u::c))) z w → recall w = full w) ∧
      full z = match z with
      | .inl t => if t ∈ f.1 ∧ (∀ p, u ≠ NewAxiom p) then d t else interpretType mem i (u::c) recall t
      | .inr (Const n t) => if (n,t) ∈ f.2 ∧ (∀ p, u ≠ NewAxiom p) then g (n,t)
        else interpretConst mem (u::c) recall n t
      | _ => one mem := by
  have ht := extends_init_ctxt_terminating _ h
  have ho := (extends_init_NIL_orth_ctxt _ h).2
  dsimp only
  refine ⟨fun w => if TC (subst_clos (dependency (u::c))) z w then interpret mem i u c d g w else one mem,
    fun w m => if_pos m,?_⟩
  unfold interpret
  dsimp only
  rw [dif_pos ht,if_pos ⟨ho,h⟩,WellFounded.fix_eq]
  simp only [dite_eq_ite]
  cases z with
  | inl => rfl
  | inr t => cases t <;> rfl

theorem restrict_eq {z : Node} {c : List update} {t : type} (recall full : Node → U)
    (agree : ∀ w, TC (subst_clos (dependency c)) z w → recall w = full w)
    (dep : ∀ x ∈ allTypes' t, TC (subst_clos (dependency c)) z (.inl x)) (a : type)
    (sub : ∀ x ∈ allTypes' a, x ∈ allTypes' t) :
    ext_type_frag_builtins0 mem (fun x => if x ∈ allTypes' t then recall (.inl x) else one mem) a =
    ext_type_frag_builtins0 mem (fun x => full (.inl x)) a := by
  apply ext_agree
  intro x hx
  rw [if_pos (sub x hx),agree _ (dep x (sub x hx))]

theorem fun_shape {t : type} (h : is_fun t) : t = Fun (domain t) (codomain t) := by
  cases t with
  | Tyvar => contradiction
  | Tyapp n l =>
    obtain ⟨rfl,e⟩ := h
    cases l with
    | nil => contradiction
    | cons a l =>
      cases l with
      | nil => simp at e
      | cons b l =>
        have : l = [] := List.length_eq_zero_iff.mp (Nat.succ.inj (Nat.succ.inj e))
        subst l
        rfl

theorem mapped_dep {c : List update} {t : type} {n a r : mlstring} {p : term}
    (e : extends_init c) (m : TypeDefn n p a r ∈ c) (s : Subst) (eq : t = TYPE_SUBST s (absType n p)) :
    ∀ x ∈ allTypes' (TYPE_SUBST s (domain (typeof p))),
      TC (subst_clos (dependency c)) (.inl t) (.inl x) := by
  intro x hx
  obtain ⟨y,hy,k⟩ := MEM_allTypes'_TYPE_SUBST_decompose _ _ _ hx
  have h := (extends_init_NIL_orth_ctxt _ e).1
  have g := typed (extends_update_ok_TypeDefn _ _ _ _ _ ⟨h,m⟩)
  have u : MEM y (allTypes' (typeof p)) := by
    rw [fun_shape (type_def_fun h m),all_fn]
    exact List.mem_append_left _ hy
  exact step_tc ⟨.inl (absType n p),.inl y,s,congrArg Sum.inl eq,rfl,
    .tt m (allTypes_no_tyvars2 _ _ _ ⟨g,u⟩)⟩ (types_dependency _ _ _ ⟨e,k⟩)

set_option maxHeartbeats 3500000 in
theorem ext_eqs :
    (∀ (mem : U → U → Prop) ind ctxt ty Δ Γ,
      is_set_theory mem ∧ «extends» ctxt init_ctxt ∧
      ty ∈ ground_types (ctxt_sigof ctxt) ∧ ty ∈ nonbuiltin_types ∧ ctxt ≠ [] →
      type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ ty =
        if ¬terminating (subst_clos (dependency ctxt)) then one mem
        else if ¬orth_ctxt ctxt then one mem
        else if ty ∈ (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))).1 ∧
            (∀ tm, HD ctxt ≠ NewAxiom tm) then Δ ty
        else
          match mapPartial (type_matches ty) ctxt with
          | [] => if ty = Tyapp (mlit "ind") [] then ind else one mem
          | [(pred,ty',tvs)] =>
            match instance_subst [(ty,Tyapp ty' (MAP Tyvar tvs))] [] [] with
            | some (sigma,_) =>
                let pty := domain (typeof pred)
                let sigma' := fun x => REV_ASSOCD (Tyvar x) sigma (Tyvar x)
                let γ : valuation U := fun (c,t) =>
                  term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ c t
                let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
                let tst := termsem mem (ext_type_frag_builtins mem δ)
                  (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ)
                  (empty_valuation mem) sigma' pred
                let base := ext_type_frag_builtins mem δ (TYPE_SUBST sigma pty)
                let subset := sub mem base (fun tm => apply mem tst tm = setSpec.true mem)
                if ∃ tm, mem tm subset then subset else base
            | none => one mem
          | _ => one mem) ∧
    (∀ (mem : U → U → Prop) ind ctxt name ty Δ Γ,
      is_set_theory mem ∧ «extends» ctxt init_ctxt ∧
      (name,ty) ∈ ground_consts (ctxt_sigof ctxt) ∧ (name,ty) ∈ nonbuiltin_constinsts ∧
      ctxt ≠ [] →
      term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ name ty =
        if ¬terminating (subst_clos (dependency ctxt)) then one mem
        else if ¬orth_ctxt ctxt then one mem
        else if (name,ty) ∈ (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))).2 ∧
            (∀ tm, HD ctxt ≠ NewAxiom tm) then Γ (name,ty)
        else
          match FILTER (fun l => [] ≠ l) (MAP (defn_matches name ty) ctxt) with
          | [] =>
            match mapPartial (abs_or_rep_matches name ty) ctxt with
            | [(is_abs,_,abs_type,rep_type)] =>
              let cty := if is_abs then Fun rep_type abs_type else Fun abs_type rep_type
              match instance_subst [(ty,cty)] [] [] with
              | some (sigma,_) =>
                let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
                let a := ext_type_frag_builtins mem δ (TYPE_SUBST sigma abs_type)
                let r := ext_type_frag_builtins mem δ (TYPE_SUBST sigma rep_type)
                if is_abs then
                  abstract mem r a (fun v => if mem v a then v else SELECT (fun w => mem w a))
                else abstract mem a r id
              | none => one mem
            | _ =>
              let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
              let B := overloading_holSyntax.Bool
              let A := Tyvar (mlit "A")
              let P := Var (mlit "P") (Fun A B)
              let selectAx := NewAxiom (overloading_holBoolSyntax.objImplies
                (Comb P (Var (mlit "x") A)) (Comb P (Comb (overloading_holAxiomsSyntax.Select A) P)))
              if name = mlit "@" ∧ MEM selectAx ctxt ∧
                  FLOOKUP (ctxt_tmsof ctxt) (mlit "==>") = some (Fun B (Fun B B)) ∧
                  FLOOKUP (ctxt_tmsof ctxt) (mlit "@") = some (Fun (Fun A B) A) then
                let ran := ext_type_frag_builtins mem δ (codomain ty)
                abstract mem (ext_type_frag_builtins mem δ (domain ty)) ran (fun p =>
                  match option_some (fun x => mem x ran ∧ apply mem p x = setSpec.true mem) with
                  | none => SELECT (fun x => mem x ran)
                  | some v => v)
              else SELECT (fun v => mem v (ext_type_frag_builtins mem δ ty))
          | l@(_ :: _) =>
            let (_,trm0) := HD (HD l)
            match instance_subst [(ty,typeof trm0)] [] [] with
            | some (sigma,_) =>
                let sigma' := fun x => REV_ASSOCD (Tyvar x) sigma (Tyvar x)
                let γ : valuation U := fun (c,t) =>
                  term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ c t
                let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
                termsem mem (ext_type_frag_builtins mem δ)
                  (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ)
                  (empty_valuation mem) sigma' trm0
            | none => one mem) := by
  constructor
  · rintro m i (_|⟨u,c⟩) t d g ⟨_,e,_,_,ne⟩
    · contradiction
    let full := holModelConservativity.Aux.interpret m i u c d g
    obtain ⟨recall,agree,eq⟩ := unroll m i u c d g e (.inl t)
    simp only [HD,TL,if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),
      if_neg (not_not.mpr (extends_init_NIL_orth_ctxt _ e).2)]
    unfold type_interpretation_ext_of type_interpretation_ext_of0
    rw [eq]
    dsimp only
    split
    · rfl
    unfold holModelConservativity.Aux.interpretType
    split
    · rfl
    · rename_i p n vs hm
      obtain ⟨a,r,hm',ev⟩ := type_src hm
      split
      · rename_i hs; simp only [hs]
      · rename_i s b hs
        have et := instance_subst_soundness _ _ _ _ hs
        subst vs
        have hd := mapped_dep e hm' s et
        have hg := restrict_eq m recall full agree hd _ (fun _ h => h)
        have ok := extends_update_ok_TypeDefn _ _ _ _ _ ⟨(extends_init_NIL_orth_ctxt _ e).1,hm'⟩
        have er := eval_def_eq m s p recall full e ok agree
          (fun x hx => ⟨.inl (absType n p),.inl x,s,congrArg Sum.inl et,rfl,.tt hm' hx⟩)
          (fun x hx => ⟨.inl (absType n p),.inr x,s,congrArg Sum.inl et,rfl,.tc hm' hx⟩)
        simp only [hs]
        rw [hg,er]
        rfl
    · rfl
  · rintro m i (_|⟨u,c⟩) n t d g ⟨_,e,gt,_,ne⟩
    · contradiction
    let full := holModelConservativity.Aux.interpret m i u c d g
    obtain ⟨recall,agree,eq⟩ := unroll m i u c d g e (.inr (Const n t))
    have hd := lookup_tc (n := n) (t := t) e gt.2
    have rg := restrict_eq m recall full agree hd
    simp only [HD,TL,if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),
      if_neg (not_not.mpr (extends_init_NIL_orth_ctxt _ e).2)]
    unfold term_interpretation_ext_of term_interpretation_ext_of0
    rw [eq]
    dsimp only
    split
    · rfl
    unfold holModelConservativity.Aux.interpretConst
    dsimp only
    rw [show (fun l : List (mlstring × term) => l ≠ []) = (fun l => [] ≠ l) from funext fun _ => propext ne_comm]
    split
    · rename_i hf
      simp only [hf]
      split
      · rename_i b name a r hm
        try simp only [hm]
        split
        · rename_i s vs hs
          have en := instance_subst_soundness _ _ _ _ hs
          try simp only [hs]
          rw [← en]
          have sub : ∀ x ∈ allTypes' (TYPE_SUBST s a), x ∈ allTypes' t := by
            intro x hx
            rw [en]
            split <;> rw [substFun,all_fn] <;> simp [hx]
          have sub' : ∀ x ∈ allTypes' (TYPE_SUBST s r), x ∈ allTypes' t := by
            intro x hx
            rw [en]
            split <;> rw [substFun,all_fn] <;> simp [hx]
          rw [rg _ sub,rg _ sub']
          rfl
        · rfl
      · rw [if_pos (show term_ok (ctxt_sigof (u::c)) (Const n t) from gt.2)]
        split
        · rename_i h
          have lk := h.2.2.2
          obtain ⟨v,l,_,s,et⟩ := (term_ok.eq_2 _ _ _).mp gt.2
          rw [h.1] at l
          have ev := Option.some.inj (l.symm.trans lk)
          subst v
          rw [substFun] at et
          have shape : t = Fun (domain t) (codomain t) := by rw [et];rfl
          have sub (x : type) (hx : x ∈ allTypes' (domain t)) : x ∈ allTypes' t := by
            rw [shape,all_fn]
            exact List.mem_append_left _ hx
          have sub' (x : type) (hx : x ∈ allTypes' (codomain t)) : x ∈ allTypes' t := by
            rw [shape,all_fn]
            exact List.mem_append_right _ hx
          rw [rg _ sub,rg _ sub']
          exact (if_pos h).symm
        · rename_i h
          rw [rg _ (fun _ h => h)]
          exact (if_neg h).symm
    · rename_i l ls hm
      obtain ⟨o,eqs,p,hu,k⟩ := const_src hm
      simp only [hm,HD]
      split
      · rename_i s vs hs
        have et := instance_subst_soundness _ _ _ _ hs
        have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨(extends_init_NIL_orth_ctxt _ e).1,hu,k⟩).1
        have ec := (congrArg (fun a => Sum.inr (Const n a)) et).trans (lr_const _ _ _).symm
        simp only [hs]
        exact eval_def_eq m s (HD l).2 recall full e ok agree
          (fun x hx => ⟨_,.inl x,s,ec,rfl,.ct hu k (typed ok) hx⟩)
          (fun x hx => ⟨_,.inr x,s,ec,rfl,.cc hu k (typed ok) hx⟩)
      · rename_i hs; simp only [hs]

def validAt (c : List update) (D : Delta U) (G : valuation U) : Node → Prop
  | .inl t => t ∈ (total_fragment (ctxt_sigof c)).1 → inhabited mem (D t)
  | .inr (Const n t) => (n,t) ∈ (total_fragment (ctxt_sigof c)).2 →
      mem (G (n,t)) (ext_type_frag_builtins mem D t)
  | _ => True

theorem wf_type {c : List update} {n a r : mlstring} {p : term} (s : Subst)
    (e : extends_init c) (m : TypeDefn n p a r ∈ c)
    (hv : TYPE_SUBST s (absType n p) ∈ ground_types (ctxt_sigof c)) :
    TYPE_SUBST s (domain (typeof p)) ∈ ground_types (ctxt_sigof c) := by
  have hs := extends_init_ctxt_is_std_sig _ e
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have sub (x : mlstring) (hx : x ∈ tyvars (domain (typeof p))) :=
    (abs_vars n p x).mpr (extends_update_ok_TypeDefn'' _ _ _ _ _ _ ⟨he,hs,m,hx⟩)
  constructor
  · have tv := hv.1
    rw [TYPE_SUBST_eq_TYPE_SUBSTf,tyvars_TYPE_SUBSTf_eq_NIL] at tv ⊢
    exact fun x hx => tv x (sub x hx)
  · apply (type_ok_TYPE_SUBST_eq _ _ _).mpr
    exact ⟨extends_update_ok_TypeDefn' _ _ _ _ _ ⟨he,hs,m⟩,
      fun x hx => ((type_ok_TYPE_SUBST_eq _ _ _).mp hv.2).2 x (sub x hx)⟩

theorem valid_type {u : update} {c : List update} {i : U} {d : Delta U} {g : valuation U}
    (hs : is_set_theory mem) (hi : inhabited mem i) (e : extends_init (u::c))
    (old : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) d g)
    (t : type) (ih : ∀ w, TC (subst_clos (dependency (u::c))) (.inl t) w →
      validAt mem (u::c) (type_interpretation_ext_of mem i u c d g)
        (UNCURRY (term_interpretation_ext_of mem i u c d g)) w) :
    validAt mem (u::c) (type_interpretation_ext_of mem i u c d g)
      (UNCURRY (term_interpretation_ext_of mem i u c d g)) (.inl t) := by
  intro k
  have one_ok : inhabited mem (one mem) := ⟨_,(mem_one mem hs _).mpr rfl⟩
  have eq := ext_eqs.1 mem i (u::c) t d g ⟨hs,e,k.1,k.2,by simp⟩
  simp only [HD,TL,if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),
    if_neg (not_not.mpr (extends_init_NIL_orth_ctxt _ e).2)] at eq
  rw [eq]
  split
  · rename_i h
    exact old.1 _ ((indep_frag_upd_frag_reduce c u e).1 _ h.1)
  split
  · split <;> assumption
  · rename_i p n vs hm
    obtain ⟨a,r,m,rfl⟩ := type_src hm
    split
    · rename_i s l hv
      have et := instance_subst_soundness _ _ _ _ hv
      have ht := mapped_dep e m s et
      have gt := wf_type s e m (et ▸ k.1)
      split
      · assumption
      · exact ext_inhabited_frag_inhabited' _ mem hs _ _ ⟨gt,
          fun x h => ih _ (ht _ h.2.2) ⟨h.1,h.2.1⟩⟩
    · exact one_ok
  · exact one_ok

theorem valid_def {c : List update} (d : Delta U) (g : valuation U) (hs : is_set_theory mem)
    (e : extends_init c) (n : mlstring) (s : Subst) (t : term)
    (gt : (n,TYPE_SUBST s (typeof t)) ∈ ground_consts (ctxt_sigof c))
    {o : Prop} {l : List (mlstring × term)} {p : term} (m : ConstSpec o l p ∈ c) (k : (n,t) ∈ l)
    (ih : ∀ w, TC (subst_clos (dependency c)) (.inr (Const n (TYPE_SUBST s (typeof t)))) w →
      validAt mem c d g w) :
    mem (termsem_ext0 mem d g (empty_valuation0 mem) (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) t)
      (ext_type_frag_builtins mem d (TYPE_SUBST s (typeof t))) := by
  let z := Sum.inr (α := type) (Const n (TYPE_SUBST s (typeof t)))
  let f : Frag :=
    (fun x => x ∈ (total_fragment (ctxt_sigof c)).1 ∧ TC (subst_clos (dependency c)) z (.inl x),
     fun y => y ∈ (total_fragment (ctxt_sigof c)).2 ∧ TC (subst_clos (dependency c)) z (.inr (Const y.1 y.2)))
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨he,m,k⟩).1
  have tv := extends_update_ok_ConstSpec' _ _ _ _ _ _ ⟨he,m,k⟩
  have ht := typed ok
  have cl : CLOSED t := by
    obtain ⟨b,q,rfl⟩ := List.append_of_mem m
    cases extends_NIL_CONS_updates _ _ (extends_APPEND_NIL b _ he) with
    | new_specification _ hall _ _ =>
      have ev (ls : List term) (P : term → Prop) : EVERY P ls → ∀ x ∈ ls, P x := by
        induction ls <;> simp_all only [EVERY,List.mem_cons,List.not_mem_nil]
        all_goals grind
      exact (ev _ _ hall t (List.mem_map.mpr ⟨_,k,rfl⟩)).1
  have sf : is_sig_fragment (ctxt_sigof c) f := by
    refine ⟨fun _ h => h.1.1,fun _ h => h.1.2,fun _ h => h.1.1,fun _ h => h.1.2,?_⟩
    intro b a h
    exact builtin_closure_allTypes _ _ (fun x hx =>
      ⟨⟨ground_types_allTypes _ _ _ ⟨hx,h.1.1.1⟩,in_types_nb _ _ hx⟩,
        TC.step _ _ _ h.2 (lookup_tc e h.1.1.2 _ hx)⟩)
  have fi : is_frag_interpretation mem f d g :=
    ⟨fun _ h => ih _ h.2 h.1,fun _ _ h => ih _ h.2 h.1⟩
  have tm : t ∈ terms_of_frag_uninst f (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) := by
    refine ⟨?_,?_,⟨_,ht⟩⟩
    · rintro _ ⟨⟨⟨b,a⟩,rfl,hb⟩,nb⟩
      have hc := consts_of_term_nonbuiltin_allCInsts _ _ _ _ ⟨hb,nonbuiltin_constinsts_TYPE_SUBSTf a b _ nb,ok⟩
      change (b,TYPE_SUBSTf (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) a) ∈ f.2
      rw [← TYPE_SUBST_eq_TYPE_SUBSTf]
      exact ⟨⟨ground_consts_TYPE_SUBST_lemma _ _ _ _ _ _ ⟨gt,ok,tv,hb⟩,
        by rw [TYPE_SUBST_eq_TYPE_SUBSTf]; exact nb⟩,
        .base _ _ ⟨_,_,s,(lr_const _ _ _).symm,(lr_const _ _ _).symm,.cc m k ht hc⟩⟩
    · intro x hx
      obtain ⟨_,hy',hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hy'
      rw [← TYPE_SUBST_eq_TYPE_SUBSTf] at hx
      have gy : TYPE_SUBST s y ∈ ground_types (ctxt_sigof c) := by
        exact ⟨allTypes_TYPE_SUBST_no_tyvars _ _ _ _ ⟨gt.1.1,hy,tv⟩,
          (type_ok_TYPE_SUBST_eq _ _ _).mpr ⟨allTypes_type_ok _ _ _ ⟨hy,ok⟩,
            fun v hv => ((type_ok_TYPE_SUBST_eq _ _ _).mp gt.1.2).2 v
              (tv v (MEM_tyvars_allTypes _ _ _ ⟨hv,hy⟩))⟩⟩
      exact ⟨⟨ground_types_allTypes _ _ _ ⟨hx,gy⟩,in_types_nb _ _ hx⟩,
        step_tc ⟨_,_,s,(lr_const _ _ _).symm,rfl,.ct m k ht hy⟩ (types_dependency _ _ _ ⟨e,hx⟩)⟩
  rw [TYPE_SUBST_eq_TYPE_SUBSTf]
  exact termsem_in_type_ext2 mem f d g _ _ _ _ ⟨hs,sf,fi,tm,fun x a h => (cl x a h).elim⟩

theorem ar_instance {n : mlstring} {t : type} {c : List update}
    {b : Prop} {x : mlstring} {a r : type}
    (h : mapPartial (abs_or_rep_matches n t) c = [(b,x,a,r)]) :
    is_instance (if b then Fun r a else Fun a r) t := by
  by_cases g : b
  · rw [if_pos g]
    rw [show b = True from propext (iff_true_intro g)] at h
    exact (abs_matches_is_instance _ _ _ _ _ _ h).2
  · rw [if_neg g]
    rw [show b = False from propext (iff_false_intro g)] at h
    exact (rep_matches_is_instance _ _ _ _ _ _ h).2

theorem subst_agrees_rep {c : List update} {n a r : mlstring} {p : term} {s i : Subst}
    (h : extends_init c) (m : TypeDefn n p a r ∈ c)
    (eq : TYPE_SUBST s (absType n p) = TYPE_SUBST i (absType n p)) :
    TYPE_SUBST s (domain (typeof p)) = TYPE_SUBST i (domain (typeof p)) := by
  exact (TYPE_SUBST_tyvars _ _ _).mpr fun x hx =>
    (TYPE_SUBST_tyvars _ _ _).mp eq x ((abs_vars _ _ _).mpr (extends_update_ok_TypeDefn'' _ _ _ _ _ _
      ⟨(extends_init_NIL_orth_ctxt _ h).1,extends_init_ctxt_is_std_sig _ h,m,hx⟩))

theorem rep_subset {u : update} {c : List update} {i : U} {d : Delta U} {g : valuation U}
    (hs : is_set_theory mem) (e : extends_init (u::c)) (n : mlstring) (a r : type) (s : Subst)
    (name : mlstring)
    (hm : mapPartial (abs_or_rep_matches n (Fun (TYPE_SUBST s a) (TYPE_SUBST s r))) (u::c) = [(False,name,a,r)])
    (gt : Fun (TYPE_SUBST s a) (TYPE_SUBST s r) ∈ ground_types (ctxt_sigof (u::c)))
    (neg : ¬((n,TYPE_SUBST s (Fun a r)) ∈ (indep_frag_upd (u::c) u
      (total_fragment (ctxt_sigof (u::c)))).2 ∧ (∀ p, u ≠ NewAxiom p))) :
    let D := type_interpretation_ext_of mem i u c d g
    ∀ x, mem x (ext_type_frag_builtins mem D (TYPE_SUBST s a)) →
      mem x (ext_type_frag_builtins mem D (TYPE_SUBST s r)) := by
  intro D x hx
  obtain ⟨l,v,q,eq,_,hl,_,hq,hv,hmt⟩ := abs_or_rep_matches_type_matches _ _ _ _ _ _ ⟨hm,e⟩
  change IS_SOME (type_matches (TYPE_SUBST s a) v) at hmt
  cases he : type_matches (TYPE_SUBST s a) v with
  | none => rw [he] at hmt; contradiction
  | some w =>
    rcases w with ⟨p,k,vs⟩
    have mt : mapPartial (type_matches (TYPE_SUBST s a)) (u::c) = [(p,k,vs)] := by
      change mapPartial (type_matches (TYPE_SUBST s a)) l = [] at hl
      rw [eq,List.append_assoc,mapPartial_APPEND,hl,List.nil_append,List.singleton_append,mapPartial,he]
      exact congrArg (List.cons _) hq
    obtain ⟨b,y,m,ev⟩ := type_src mt
    obtain ⟨er,ea⟩ := abs_or_rep_matches_type_matches' _ _ _ _ _ _ _ _ _ _ _ ⟨hv,he⟩
    have nz : n = y := by
      have mv : v ∈ u::c := by rw [eq]; simp
      cases v <;> simp only [abs_or_rep_matches,abs_matches,rep_matches] at hv <;> try contradiction
      rename_i n₁ p₁ b₁ y₁
      have eg : n = y₁ := by
        apply Classical.byContradiction
        intro nh
        simp [nh] at hv
        split at hv <;> simp at hv
      have en : n₁ = k := by
        cases et : TYPE_SUBST s a <;> rw [et] at he <;> simp [type_matches] at he
        grind
      subst n₁
      have z := TypeDefn_unique _ _ _ _ _ _ _ _ ⟨mv,m,(extends_init_NIL_orth_ctxt _ e).1⟩
      exact eg.trans z.2.2
    subst n
    subst r
    subst a
    subst vs
    have nb : absType k p ∈ nonbuiltin_types :=
      extends_init_TypeDefn_nonbuiltin_types _ _ _ _ _ _ ⟨e,m,by
        simpa [MAP,LENGTH,mlstring_sort] using LENGTH_mlstring_sort p⟩
    have ga := (TYPE_SUBST_allTypes'_ground_types s (ctxt_sigof (u::c)) (Fun (absType k p) (domain (typeof p)))
      (by rw [substFun]; exact gt)) (TYPE_SUBST s (absType k p))
      (List.mem_map_of_mem (by rw [all_fn,nonbuiltin_types_allTypes _ nb];simp))
    have alt := ext_eqs.1 mem i (u::c) _ d g ⟨hs,e,ga,nonbuiltin_types_TYPE_SUBST _ _ _ nb,by simp⟩
    have no : ¬(TYPE_SUBST s (absType k p) ∈ (indep_frag_upd (u::c) u
        (total_fragment (ctxt_sigof (u::c)))).1 ∧ (∀ q, u ≠ NewAxiom q)) :=
      fun h => neg ⟨(rep_abs_indep_frag_upd' s _ _ _ _ _ _ ⟨.head _,m,e,nb,h.1⟩).2,h.2⟩
    simp only [HD,TL,if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),
      if_neg (not_not.mpr (extends_init_NIL_orth_ctxt _ e).2),if_neg no,mt] at alt
    rw [ext_type_frag_builtins_nonbuiltin _ _ _ (nonbuiltin_types_TYPE_SUBST _ _ _ nb)] at hx
    unfold D at hx
    rw [alt] at hx
    split at hx
    · rename_i j z hj
      have sub := subst_agrees_rep e m (s := s) (i := j) (instance_subst_soundness _ _ _ _ hj)
      rw [sub]
      split at hx
      · exact ((mem_sub mem hs _ _ _).mp hx).1
      · exact hx
    · rename_i hno
      have z := (instance_subst_completeness (absType k p) (TYPE_SUBST s (absType k p))).mp ⟨s,rfl⟩
      change instance_subst [(TYPE_SUBST s (absType k p),absType k p)] [] [] = none at hno
      rw [hno] at z
      contradiction

theorem valid_const {u : update} {c : List update} {i : U} {d : Delta U} {g : valuation U}
    (hs : is_set_theory mem) (e : extends_init (u::c))
    (old : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) d g)
    (n : mlstring) (t : type) (ih : ∀ w, TC (subst_clos (dependency (u::c))) (.inr (Const n t)) w →
      validAt mem (u::c) (type_interpretation_ext_of mem i u c d g)
        (UNCURRY (term_interpretation_ext_of mem i u c d g)) w) :
    validAt mem (u::c) (type_interpretation_ext_of mem i u c d g)
      (UNCURRY (term_interpretation_ext_of mem i u c d g)) (.inr (Const n t)) := by
  intro k
  let D := type_interpretation_ext_of mem i u c d g
  let G := UNCURRY (term_interpretation_ext_of mem i u c d g)
  let f := indep_frag_upd (u::c) u (total_fragment (ctxt_sigof (u::c)))
  have gt := k.1.1
  have ok := k.1.2
  have hd := lookup_tc (n := n) (t := t) e ok
  have inh (a : type) (sub : ∀ x ∈ allTypes' a, x ∈ allTypes' t) (ha : a ∈ ground_types (ctxt_sigof (u::c))) :
      inhabited mem (ext_type_frag_builtins mem D a) := by
    apply ext_inhabited_frag_inhabited' _ mem hs _ _ ⟨ha,?_⟩
    intro x h
    exact ih _ (hd x (sub x h.2.2)) ⟨h.1,h.2.1⟩
  have each (a b : type) (eq : t = Fun a b) :
      inhabited mem (ext_type_frag_builtins mem D a) ∧ inhabited mem (ext_type_frag_builtins mem D b) := by
    have sf : ∀ x ∈ allTypes' (Fun a b), x ∈ ground_types (ctxt_sigof (u::c)) :=
      fun x hx => ground_types_allTypes _ _ _ ⟨hx,eq ▸ gt⟩
    rw [all_fn] at sf
    have st := extends_init_ctxt_is_std_sig _ e
    constructor
    · apply inh
      · intro x hx; rw [eq,all_fn]; exact List.mem_append_left _ hx
      exact allTypes_no_tyvars_and_ok (ground_types _) _ _
        ⟨fun _ h => h,fun _ m => sf _ (List.mem_append_left _ m),st⟩
    · apply inh
      · intro x hx; rw [eq,all_fn]; exact List.mem_append_right _ hx
      exact allTypes_no_tyvars_and_ok (ground_types _) _ _
        ⟨fun _ h => h,fun _ m => sf _ (List.mem_append_right _ m),st⟩
  have eq := ext_eqs.2 mem i (u::c) n t d g ⟨hs,e,k.1,k.2,by simp⟩
  simp only [HD,TL,if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),
    if_neg (not_not.mpr (extends_init_NIL_orth_ctxt _ e).2)] at eq
  change mem (term_interpretation_ext_of mem i u c d g n t) (ext_type_frag_builtins mem D t)
  rw [eq]
  split
  · rename_i cond
    have hh := old.2 n t ((indep_frag_upd_frag_reduce c u e).2 _ cond.1)
    have agree : ext_type_frag_builtins mem D t = ext_type_frag_builtins mem d t :=
      ext_agree mem _ _ _ fun x hx => (interpret_keep mem i u c d g e cond.2).2 _
        (allTypes'_builtin_closure f.1 _ _ ⟨(indep_frag_upd_is_frag _ u e).2.2.2.2 n t cond.1,
          fun _ m => m.1.2,hx⟩)
    rw [agree]
    exact hh
  rename_i neg
  split
  · split
    · rename_i b name a r hm
      have ex := (instance_subst_completeness _ _).mp (ar_instance hm)
      split
      · rename_i s vs he
        have et := instance_subst_soundness _ _ _ _ he
        split
        · rename_i hb
          rw [if_pos hb,substFun] at et
          have z := (each _ _ et).2
          rw [et,ext_type_frag_builtins_Fun]
          apply abstract_in_funspace mem hs
          intro x hx
          split
          · assumption
          exact Classical.epsilon_spec z
        · rename_i hb
          rw [if_neg hb] at et
          have heq := et.trans (substFun _ _ _)
          rw [show b = False from propext (iff_false_intro hb),heq] at hm
          rw [heq,ext_type_frag_builtins_Fun]
          apply abstract_in_funspace mem hs
          apply rep_subset mem (i := i) (d := d) (g := g) hs e n a r s name hm (heq ▸ gt)
          exact et ▸ neg
      · rename_i he
        rw [he] at ex
        contradiction
    · split
      · rename_i h
        have lk := h.2.2.2
        rw [term_ok] at ok
        obtain ⟨v,l,_,s,et⟩ := ok
        rw [h.1] at l
        have ev := Option.some.inj (l.symm.trans lk)
        subst v
        rw [substFun] at et
        have shape : t = Fun (domain t) (codomain t) := by rw [et];rfl
        have ran := (each _ _ shape).2
        apply abstract_in_funspace_matchable mem hs
        constructor
        · intro x _
          unfold option_some
          split
          · exact Classical.epsilon_spec ran
          · rename_i y hy
            split at hy
            · rename_i h
              cases hy
              exact (Classical.epsilon_spec h).1
            · contradiction
        · conv => lhs; arg 3; rw [shape]
          exact ext_type_frag_builtins_Fun mem D _ _
      · exact Classical.epsilon_spec (inh t (fun _ h => h) gt)
  · rename_i l ls hm
    obtain ⟨o,eqs,p,hu,k'⟩ := const_src hm
    have hdl := filter_src (f := fun l => [] ≠ l) (l := MAP (defn_matches n t) (u::c))
      (a := l) (by rw [hm]; exact .head _)
    have ex : IS_SOME (instance_subst [(t,typeof (HD l).2)] [] []) := by
      obtain ⟨v,mv,hv⟩ := List.mem_map.mp hdl.1
      cases l with
      | nil => exact (hdl.2 rfl).elim
      | cons y l => exact (instance_subst_completeness _ _).mp (defn_matches_is_instance _ _ _ y.1 y.2 _ hv).2
    dsimp only [HD]
    split
    · rename_i s vs he
      have et := instance_subst_soundness _ _ _ _ he
      rw [et] at ih ⊢
      exact valid_def mem D G hs e n s _ (et ▸ k.1) hu k' ih
    · rename_i he
      simp only [HD,he] at ex
      contradiction

end Aux.M14PartB

namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension _root_.Aux.M14PartB

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: Theorem interpretation_is_total_frag_interpretation_lemma:
  (∀^mem ind upd ctxt Δ Γ ty.
      is_set_theory ^mem ⇒
        orth_ctxt (upd::ctxt) /\ terminating(subst_clos (dependency (upd::ctxt)))
        ∧ ctxt extends [] /\ ctxt extends init_ctxt
        ∧ upd updates ctxt
        ∧ is_frag_interpretation (total_fragment (sigof ctxt)) Δ Γ
        ∧ ty ∈ ground_types (sigof (upd::ctxt)) /\ inhabited ind /\
        ty ∈ nonbuiltin_types
    ⇒
        inhabited (type_interpretation_ext_of ind upd ctxt Δ Γ ty)) /\
  (∀^mem ind upd ctxt Δ Γ c ty.
     is_set_theory ^mem ⇒
        orth_ctxt (upd::ctxt) /\ terminating(subst_clos (dependency (upd::ctxt)))
        ∧ ctxt extends [] /\ ctxt extends init_ctxt
        ∧ upd updates ctxt
        ∧ is_frag_interpretation (total_fragment (sigof ctxt)) Δ Γ
        ∧ (c,ty) ∈ ground_consts (sigof (upd::ctxt)) /\ inhabited ind
        /\ (c,ty) ∈ nonbuiltin_constinsts ⇒
        term_interpretation_ext_of0 ^mem ind upd ctxt Δ Γ c ty ⋲
        ext_type_frag_builtins (type_interpretation_ext_of ind upd ctxt Δ Γ) ty
  ) -/
theorem interpretation_is_total_frag_interpretation_lemma :
    (∀ (mem : U → U → Prop) ind upd ctxt Δ Γ ty, is_set_theory mem →
      orth_ctxt (upd :: ctxt) ∧ terminating (subst_clos (dependency (upd :: ctxt))) ∧
      «extends» ctxt [] ∧ «extends» ctxt init_ctxt ∧ updates upd ctxt ∧
      is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt)) Δ Γ ∧
      ty ∈ ground_types (ctxt_sigof (upd :: ctxt)) ∧ inhabited mem ind ∧ ty ∈ nonbuiltin_types →
      inhabited mem (type_interpretation_ext_of mem ind upd ctxt Δ Γ ty)) ∧
    (∀ (mem : U → U → Prop) ind upd ctxt Δ Γ c ty, is_set_theory mem →
      orth_ctxt (upd :: ctxt) ∧ terminating (subst_clos (dependency (upd :: ctxt))) ∧
      «extends» ctxt [] ∧ «extends» ctxt init_ctxt ∧ updates upd ctxt ∧
      is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt)) Δ Γ ∧
      (c,ty) ∈ ground_consts (ctxt_sigof (upd :: ctxt)) ∧ inhabited mem ind ∧
      (c,ty) ∈ nonbuiltin_constinsts →
      mem (term_interpretation_ext_of mem ind upd ctxt Δ Γ c ty)
        (ext_type_frag_builtins mem (type_interpretation_ext_of mem ind upd ctxt Δ Γ) ty)) := by
  have aux (m : U → U → Prop) (i : U) (u : update) (c : List update) (d : Delta U) (g : valuation U)
      (hs : is_set_theory m) (ht : terminating (subst_clos (dependency (u::c))))
      (e : extends_init c) (hu : updates u c)
      (old : is_frag_interpretation m (total_fragment (ctxt_sigof c)) d g) (hi : inhabited m i) :
      ∀ z, validAt m (u::c) (type_interpretation_ext_of m i u c d g)
        (UNCURRY (term_interpretation_ext_of m i u c d g)) z := by
    have he : extends_init (u::c) := .step _ _ _ ⟨_,rfl,hu⟩ e
    intro z
    induction z using (Aux.wfCalls ht).induction with
    | h z ih =>
      cases z with
      | inl t => exact valid_type m hs hi he old t ih
      | inr t =>
        cases t with
        | Const n a => exact valid_const m hs he old n a ih
        | _ => trivial
  constructor
  · rintro m i u c d g t hs ⟨_,ht,_,e,hu,old,h,hi,k⟩
    exact aux m i u c d g hs ht e hu old hi (.inl t) ⟨h,k⟩
  · rintro m i u c d g n t hs ⟨_,ht,_,e,hu,old,h,hi,k⟩
    exact aux m i u c d g hs ht e hu old hi (.inr (Const n t)) ⟨h,k⟩

/- HOL4: Theorem interpretation_is_total_frag_interpretation:
  is_set_theory ^mem ⇒
    ∀ctxt. orth_ctxt(upd::ctxt) /\ terminating(subst_clos (dependency(upd::ctxt))) /\ ctxt extends [] /\ ctxt extends init_ctxt /\ inhabited ind ∧ upd updates ctxt ∧
        is_frag_interpretation (total_fragment (sigof ctxt))
          Δ Γ
    ⇒
        is_frag_interpretation (total_fragment (sigof(upd::ctxt)))
          (type_interpretation_ext_of ind upd ctxt Δ Γ)
          (UNCURRY (term_interpretation_ext_of ind upd ctxt Δ Γ)) -/
theorem interpretation_is_total_frag_interpretation (upd : update) (ind : U)
    (Δ : Delta U) (Γ : valuation U) :
    is_set_theory mem → ∀ ctxt,
      orth_ctxt (upd :: ctxt) ∧ terminating (subst_clos (dependency (upd :: ctxt))) ∧
      «extends» ctxt [] ∧ «extends» ctxt init_ctxt ∧ inhabited mem ind ∧ updates upd ctxt ∧
      is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt)) Δ Γ →
      is_frag_interpretation mem (total_fragment (ctxt_sigof (upd :: ctxt)))
        (type_interpretation_ext_of mem ind upd ctxt Δ Γ)
        (UNCURRY (term_interpretation_ext_of mem ind upd ctxt Δ Γ)) := by
  rintro hs c ⟨ho,ht,h₀,h,hi,hu,hg⟩
  exact ⟨fun t k => interpretation_is_total_frag_interpretation_lemma.1 mem ind upd c Δ Γ t hs
      ⟨ho,ht,h₀,h,hu,hg,k.1,hi,k.2⟩,
    fun n t k => interpretation_is_total_frag_interpretation_lemma.2 mem ind upd c Δ Γ n t hs
      ⟨ho,ht,h₀,h,hu,hg,k.1,hi,k.2⟩⟩

/- HOL4: Theorem type_interpretation_ext_of_alt:
  (!^mem ind ctxt ty Δ Γ. is_set_theory ^mem /\ ctxt extends init_ctxt /\
                  is_frag_interpretation (total_fragment(sigof ctxt))
                   (type_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ)
                   (UNCURRY (term_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ)) /\
                  ty ∈ ground_types (sigof ctxt) /\
                  ty ∈ nonbuiltin_types ∧ ctxt ≠ []
   ==> type_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ ty =
   if ~terminating(subst_clos (dependency ctxt)) then
     One:'U
   else if ~orth_ctxt ctxt then
     One:'U
   else if ty ∈ FST (indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt))) ∧
           (∀tm. HD ctxt ≠ NewAxiom tm) then
     Δ ty
   else
     case mapPartial (type_matches ty) ctxt of
     | [] =>
       if ty = Tyapp «ind» [] then
         ind
       else
         One
     | [(pred,ty',tvs)] =>
       (case instance_subst [(ty, (Tyapp ty' (MAP Tyvar tvs)))] [] [] of
         | SOME(sigma,e) =>
            let pty = domain(typeof pred);
                consts = consts_of_term pred ∩ nonbuiltin_constinsts;
                inst_consts = {(c,ty) | ?ty'. ty = TYPE_SUBST sigma ty' /\ (c,ty') ∈ consts};
                sigma' = (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x));
                γ = (λ(c,ty). term_interpretation_ext_of0 ^mem ind (HD ctxt) (TL ctxt) Δ Γ c ty);
                δ = type_interpretation_ext_of0 ^mem ind (HD ctxt) (TL ctxt) Δ Γ;
                tst = termsem (ext_type_frag_builtins δ)
                              [HOL4 proof text removed]
                                (ext_type_frag_builtins δ)
                                γ)
                              empty_valuation
                              sigma'
                              pred
            in
              if ?tm.
                  tm ⋲
                  (ext_type_frag_builtins δ (TYPE_SUBST sigma pty)
                  suchthat (λtm. tst ' tm = True)) then
                ext_type_frag_builtins δ (TYPE_SUBST sigma pty)
                  suchthat (λtm. tst ' tm = True)
              else
                ext_type_frag_builtins δ (TYPE_SUBST sigma pty)
         | NONE => One:'U)
     | _ => One:'U
  ) /\
  (!^mem ind ctxt name ty Δ Γ.
   is_set_theory ^mem /\ ctxt extends init_ctxt /\
   (name,ty) ∈ ground_consts (sigof ctxt) /\
   (name,ty) ∈ nonbuiltin_constinsts /\
   inhabited ind ∧ ctxt ≠ [] ∧
   is_frag_interpretation (total_fragment(sigof ctxt))
     (type_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ)
     (UNCURRY (term_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ)) ==>
   term_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ (name:mlstring) ty =
   if ~terminating(subst_clos (dependency ctxt)) then
     One:'U
   else if ~orth_ctxt ctxt then
     One:'U
   else if (name,ty) ∈ SND (indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt))) ∧
           (∀tm. HD ctxt ≠ NewAxiom tm) then
     Γ (name,ty)
   else
     case FILTER ($<> []) (MAP (defn_matches name ty) ctxt) of
       [] =>
       (case mapPartial (abs_or_rep_matches name ty) ctxt of
        | [(is_abs,name0,abs_type,rep_type)] =>
          (let cty = if is_abs then Fun rep_type abs_type else Fun abs_type rep_type
           in
             case instance_subst [(ty, cty)] [] [] of
             | SOME(sigma,e) =>
               let
                 δ = type_interpretation_ext_of0 ^mem ind (HD ctxt) (TL ctxt) Δ Γ;
                 sigma' = (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x));
               in
                 if is_abs then
                   Abstract (ext_type_frag_builtins δ (TYPE_SUBST sigma rep_type))
                            (ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type))
                            (λv. if v <: ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type) then
                                   v
                                 else
                                   @v. v <: ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type))
                 else
                   Abstract (ext_type_frag_builtins δ (TYPE_SUBST sigma abs_type))
                            (ext_type_frag_builtins δ (TYPE_SUBST sigma rep_type))
                            I
             | NONE => One (* cannot happen *))
        | _ =>
          let δ = type_interpretation_ext_of0 ^mem ind (HD ctxt) (TL ctxt) Δ Γ in
            if name = «@» /\ MEM ^select_ax ctxt /\
               FLOOKUP (tmsof ctxt) «==>» = SOME (Fun Bool (Fun Bool Bool)) /\
               FLOOKUP (tmsof ctxt) «@» = SOME(^select_ty)
             then
              Abstract (ext_type_frag_builtins δ (domain ty))
                       (ext_type_frag_builtins δ (codomain ty))
                       (λp.
                         case some x. x <: (ext_type_frag_builtins δ (codomain ty)) ∧
                                      p ' x = True of
                           NONE => (@x. x <: ext_type_frag_builtins δ (codomain ty))
                         | SOME v => v
                       )
            else
              @v. v <: ext_type_frag_builtins δ ty
       )
     | l =>
       let (name0,trm0) = HD(HD l)
       in
         case instance_subst [(ty, typeof trm0)] [] [] of
         | SOME(sigma,e) =>
           let
             pty = domain(typeof trm0);
             consts = consts_of_term trm0 ∩ nonbuiltin_constinsts;
             inst_consts = {(c,ty) | ?ty'. ty = TYPE_SUBST sigma ty' /\ (c,ty') ∈ consts};
             sigma' = (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x));
             γ = (λ(c,ty). term_interpretation_ext_of0 ^mem ind (HD ctxt) (TL ctxt) Δ Γ c ty);
             atys = MAP (TYPE_SUBST sigma) (allTypes trm0);
             δ = type_interpretation_ext_of0 ^mem ind (HD ctxt) (TL ctxt) Δ Γ
           in
             termsem (ext_type_frag_builtins δ)
                       [HOL4 proof text removed]
                         (ext_type_frag_builtins δ)
                         γ)
                       empty_valuation
                       sigma'
                       trm0
         | NONE => One (* cannot happen *)
  ) -/
theorem type_interpretation_ext_of_alt :
    (∀ (mem : U → U → Prop) ind ctxt ty Δ Γ,
      is_set_theory mem ∧ «extends» ctxt init_ctxt ∧
      is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt))
        (type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ)
        (UNCURRY (term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ)) ∧
      ty ∈ ground_types (ctxt_sigof ctxt) ∧ ty ∈ nonbuiltin_types ∧ ctxt ≠ [] →
      type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ ty =
        if ¬terminating (subst_clos (dependency ctxt)) then one mem
        else if ¬orth_ctxt ctxt then one mem
        else if ty ∈ (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))).1 ∧
            (∀ tm, HD ctxt ≠ NewAxiom tm) then Δ ty
        else
          match mapPartial (type_matches ty) ctxt with
          | [] => if ty = Tyapp (mlit "ind") [] then ind else one mem
          | [(pred,ty',tvs)] =>
            match instance_subst [(ty,Tyapp ty' (MAP Tyvar tvs))] [] [] with
            | some (sigma,_) =>
                let pty := domain (typeof pred)
                let sigma' := fun x => REV_ASSOCD (Tyvar x) sigma (Tyvar x)
                let γ : valuation U := fun (c,t) =>
                  term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ c t
                let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
                let tst := termsem mem (ext_type_frag_builtins mem δ)
                  (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ)
                  (empty_valuation mem) sigma' pred
                let base := ext_type_frag_builtins mem δ (TYPE_SUBST sigma pty)
                let subset := sub mem base (fun tm => apply mem tst tm = setSpec.true mem)
                if ∃ tm, mem tm subset then subset else base
            | none => one mem
          | _ => one mem) ∧
    (∀ (mem : U → U → Prop) ind ctxt name ty Δ Γ,
      is_set_theory mem ∧ «extends» ctxt init_ctxt ∧
      (name,ty) ∈ ground_consts (ctxt_sigof ctxt) ∧ (name,ty) ∈ nonbuiltin_constinsts ∧
      inhabited mem ind ∧ ctxt ≠ [] ∧
      is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt))
        (type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ)
        (UNCURRY (term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ)) →
      term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ name ty =
        if ¬terminating (subst_clos (dependency ctxt)) then one mem
        else if ¬orth_ctxt ctxt then one mem
        else if (name,ty) ∈ (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))).2 ∧
            (∀ tm, HD ctxt ≠ NewAxiom tm) then Γ (name,ty)
        else
          match FILTER (fun l => [] ≠ l) (MAP (defn_matches name ty) ctxt) with
          | [] =>
            match mapPartial (abs_or_rep_matches name ty) ctxt with
            | [(is_abs,_,abs_type,rep_type)] =>
              let cty := if is_abs then Fun rep_type abs_type else Fun abs_type rep_type
              match instance_subst [(ty,cty)] [] [] with
              | some (sigma,_) =>
                let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
                let a := ext_type_frag_builtins mem δ (TYPE_SUBST sigma abs_type)
                let r := ext_type_frag_builtins mem δ (TYPE_SUBST sigma rep_type)
                if is_abs then
                  abstract mem r a (fun v => if mem v a then v else SELECT (fun w => mem w a))
                else abstract mem a r id
              | none => one mem
            | _ =>
              let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
              let B := overloading_holSyntax.Bool
              let A := Tyvar (mlit "A")
              let P := Var (mlit "P") (Fun A B)
              let selectAx := NewAxiom (overloading_holBoolSyntax.objImplies
                (Comb P (Var (mlit "x") A)) (Comb P (Comb (overloading_holAxiomsSyntax.Select A) P)))
              if name = mlit "@" ∧ MEM selectAx ctxt ∧
                  FLOOKUP (ctxt_tmsof ctxt) (mlit "==>") = some (Fun B (Fun B B)) ∧
                  FLOOKUP (ctxt_tmsof ctxt) (mlit "@") = some (Fun (Fun A B) A) then
                let ran := ext_type_frag_builtins mem δ (codomain ty)
                abstract mem (ext_type_frag_builtins mem δ (domain ty)) ran (fun p =>
                  match option_some (fun x => mem x ran ∧ apply mem p x = setSpec.true mem) with
                  | none => SELECT (fun x => mem x ran)
                  | some v => v)
              else SELECT (fun v => mem v (ext_type_frag_builtins mem δ ty))
          | l@(_ :: _) =>
            let (_,trm0) := HD (HD l)
            match instance_subst [(ty,typeof trm0)] [] [] with
            | some (sigma,_) =>
                let sigma' := fun x => REV_ASSOCD (Tyvar x) sigma (Tyvar x)
                let γ : valuation U := fun (c,t) =>
                  term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ c t
                let δ := type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ
                termsem mem (ext_type_frag_builtins mem δ)
                  (ext_term_frag_builtins mem (ext_type_frag_builtins mem δ) γ)
                  (empty_valuation mem) sigma' trm0
            | none => one mem) := by
  constructor
  · rintro m i c t d g ⟨hs,h,_,ht,hb,ne⟩
    exact ext_eqs.1 m i c t d g ⟨hs,h,ht,hb,ne⟩
  · rintro m i c n t d g ⟨hs,h,ht,hb,_,ne,_⟩
    exact ext_eqs.2 m i c n t d g ⟨hs,h,ht,hb,ne⟩

/- HOL4: Theorem is_sig_fragment_const_in_type_frag:
  ∀sig frag c ty ty'.
    is_sig_fragment sig frag ∧ (c,ty) ∈ SND frag ∧
    MEM ty' (allTypes' ty) ⇒
    ty' ∈ (FST frag) -/
theorem is_sig_fragment_const_in_type_frag :
    ∀ sg frag c ty ty', is_sig_fragment sg frag ∧ (c,ty) ∈ frag.2 ∧ MEM ty' (allTypes' ty) →
      ty' ∈ frag.1 := by
  rintro s f c t x ⟨h,m,g⟩
  exact allTypes'_builtin_closure _ _ _ ⟨h.2.2.2.2 c t m,h.2.1,g⟩

/- HOL4: Theorem terms_of_frag_uninst_ConstSpec_indep_frag_upd:
  !cdefn c sigma ctxt upd ov eqs prop.
  ctxt extends [] /\ ctxt extends init_ctxt ∧ upd updates ctxt
  ∧ MEM (ConstSpec ov eqs prop) (upd::ctxt)
  ∧ MEM (c,cdefn) eqs
  ∧ (c,TYPE_SUBST sigma (typeof cdefn)) ∈
    ground_consts (sigof (upd::ctxt))
  ∧ (c,TYPE_SUBST sigma (typeof cdefn)) ∈ nonbuiltin_constinsts
  ∧ (c,TYPE_SUBST sigma (typeof cdefn)) ∈
      SND (indep_frag_upd (upd::ctxt) upd (total_fragment (sigof (upd::ctxt))))
  ∧ (c,TYPE_SUBST sigma (typeof cdefn)) ∈ ground_consts (sigof ctxt)
  ⇒ cdefn ∈ terms_of_frag_uninst
        (indep_frag_upd (upd::ctxt) upd
            (total_fragment (sigof (upd::ctxt))))
        (λx. REV_ASSOCD (Tyvar x) sigma (Tyvar x)) -/
theorem terms_of_frag_uninst_ConstSpec_indep_frag_upd :
    ∀ cdefn c sigma ctxt upd ov eqs prop,
      «extends» ctxt [] ∧ «extends» ctxt init_ctxt ∧ updates upd ctxt ∧
      MEM (ConstSpec ov eqs prop) (upd :: ctxt) ∧ MEM (c,cdefn) eqs ∧
      (c,TYPE_SUBST sigma (typeof cdefn)) ∈ ground_consts (ctxt_sigof (upd :: ctxt)) ∧
      (c,TYPE_SUBST sigma (typeof cdefn)) ∈ nonbuiltin_constinsts ∧
      (c,TYPE_SUBST sigma (typeof cdefn)) ∈
        (indep_frag_upd (upd :: ctxt) upd (total_fragment (ctxt_sigof (upd :: ctxt)))).2 ∧
      (c,TYPE_SUBST sigma (typeof cdefn)) ∈ ground_consts (ctxt_sigof ctxt) →
      cdefn ∈ terms_of_frag_uninst
        (indep_frag_upd (upd :: ctxt) upd (total_fragment (ctxt_sigof (upd :: ctxt))))
        (fun x => REV_ASSOCD (Tyvar x) sigma (Tyvar x)) := by
  rintro t n s c u o l p ⟨he,h,g,m,k,ground,_,ind,_⟩
  have e : extends_init (u::c) := .step _ _ _ ⟨_,rfl,g⟩ h
  have nil := (extends_NIL_CONS_extends _ _).mpr ⟨g,he⟩
  have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨nil,m,k⟩).1
  have tv := extends_update_ok_ConstSpec' _ _ _ _ _ _ ⟨nil,m,k⟩
  have ht := typed ok
  refine ⟨?_,?_,⟨_,ht⟩⟩
  · rintro _ ⟨⟨⟨b,a⟩,rfl,hb⟩,nb⟩
    have hc := consts_of_term_nonbuiltin_allCInsts _ _ _ _ ⟨hb,
      nonbuiltin_constinsts_TYPE_SUBSTf a b _ nb,ok⟩
    change (b,TYPE_SUBSTf (fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)) a) ∈ (indep_frag_upd (u::c) u (total_fragment (ctxt_sigof (u::c)))).2
    rw [← TYPE_SUBST_eq_TYPE_SUBSTf]
    refine indep_frag_upd_subst_clos.2.2.2 _ _ _ _ _ _ _ ⟨ind,?_,?_,?_⟩
    · exact .step _ _ _ ⟨_,_,s,(lr_const _ _ _).symm,(lr_const _ _ _).symm,.cc m k ht hc⟩ (.refl _)
    · exact ground_consts_TYPE_SUBST_lemma _ _ _ _ _ _ ⟨ground,ok,tv,hb⟩
    · rw [TYPE_SUBST_eq_TYPE_SUBSTf]; exact nb
  · intro x hx
    obtain ⟨_,hy',hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hy'
    rw [← TYPE_SUBST_eq_TYPE_SUBSTf] at hx
    have gt : TYPE_SUBST s y ∈ ground_types (ctxt_sigof (u::c)) := by
      refine ⟨allTypes_TYPE_SUBST_no_tyvars _ _ _ _ ⟨ground.1.1,hy,tv⟩,
        (type_ok_TYPE_SUBST_eq _ _ _).mpr ⟨allTypes_type_ok _ _ _ ⟨hy,ok⟩,?_⟩⟩
      exact fun v hv => ((type_ok_TYPE_SUBST_eq _ _ _).mp ground.1.2).2 v
        (tv v (MEM_tyvars_allTypes _ _ _ ⟨hv,hy⟩))
    exact indep_frag_upd_subst_clos.2.2.1 _ _ _ _ _ _ ⟨ind,
      .step _ _ _ ⟨_,_,s,(lr_const _ _ _).symm,rfl,.ct m k ht hy⟩ (types_dependency _ _ _ ⟨e,hx⟩),
      ground_types_allTypes _ _ _ ⟨hx,gt⟩,in_types_nb _ _ hx⟩

/- HOL4: Theorem models_ConstSpec_witnesses_model_ext:
  is_set_theory ^mem ⇒
    ∀ctxt. orth_ctxt(upd::ctxt)
      ∧ terminating(subst_clos (dependency(upd::ctxt)))
      ∧ ctxt extends [] /\ ctxt extends init_ctxt /\ inhabited ind ∧ upd updates ctxt
      ∧ is_frag_interpretation (total_fragment (sigof ctxt)) Δ Γ
      ∧ models_ConstSpec_witnesses Δ Γ ctxt
    ⇒
      models_ConstSpec_witnesses
        (type_interpretation_ext_of ind upd ctxt Δ Γ)
        (UNCURRY (term_interpretation_ext_of ind upd ctxt Δ Γ))
        (upd::ctxt) -/
set_option maxHeartbeats 1500000 in
theorem models_ConstSpec_witnesses_model_ext (upd : update) (ind : U)
    (Δ : Delta U) (Γ : valuation U) :
    is_set_theory mem → ∀ ctxt,
      orth_ctxt (upd :: ctxt) ∧ terminating (subst_clos (dependency (upd :: ctxt))) ∧
      «extends» ctxt [] ∧ «extends» ctxt init_ctxt ∧ inhabited mem ind ∧ updates upd ctxt ∧
      is_frag_interpretation mem (total_fragment (ctxt_sigof ctxt)) Δ Γ ∧
      models_ConstSpec_witnesses mem Δ Γ ctxt →
      models_ConstSpec_witnesses mem (type_interpretation_ext_of mem ind upd ctxt Δ Γ)
        (UNCURRY (term_interpretation_ext_of mem ind upd ctxt Δ Γ)) (upd :: ctxt) := by
  rintro hs c ⟨ho,ht,h₀,h,hi,hu,hg,hw⟩ o l p n t _ s m k rfl gt nb
  have e : extends_init (upd::c) := .step _ _ _ ⟨_,rfl,hu⟩ h
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have ok := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨he,m,k⟩).1
  have tv := extends_update_ok_ConstSpec' _ _ _ _ _ _ ⟨he,m,k⟩
  let f := indep_frag_upd (upd::c) upd (total_fragment (ctxt_sigof (upd::c)))
  let D := type_interpretation_ext_of mem ind upd c Δ Γ
  let G := UNCURRY (term_interpretation_ext_of mem ind upd c Δ Γ)
  let a := TYPE_SUBST s (typeof t)
  let v := fun x => REV_ASSOCD (Tyvar x) s (Tyvar x)
  change G (n,a) = termsem_ext0 mem D G (empty_valuation0 mem) v t
  by_cases cond : (n,a) ∈ f.2 ∧ ∀ q, upd ≠ NewAxiom q
  · have keep := interpret_keep mem ind upd c Δ Γ e cond.2
    have sub := indep_frag_upd_frag_reduce c upd e
    have old := (sub.2 _ cond.1).1
    have mc : ConstSpec o l p ∈ c := by
      rcases List.mem_cons.mp m with rfl|m
      · exact (cond.1.2 ⟨s,.inr (Const n (typeof t)),List.mem_map_of_mem k,
          by rw [lr_const]; exact .refl _⟩).elim
      · exact m
    have cl : CLOSED t := by
      obtain ⟨b,d,rfl⟩ := List.append_of_mem mc
      cases extends_NIL_CONS_updates _ _ (extends_APPEND_NIL b _ h₀) with
      | new_specification _ hall _ _ =>
        have ev (ls : List term) (P : term → Prop) : EVERY P ls → ∀ x ∈ ls, P x := by
          induction ls <;> simp_all only [EVERY,List.mem_cons,List.not_mem_nil]
          all_goals grind
        exact (ev _ _ hall t (List.mem_map.mpr ⟨_,k,rfl⟩)).1
    have tm := terms_of_frag_uninst_ConstSpec_indep_frag_upd _ _ _ _ _ _ _ _
      ⟨h₀,h,hu,m,k,gt,nb,cond.1,old⟩
    have fl : fleq (f,Δ,Γ) (total_fragment (ctxt_sigof (upd::c)),D,G) :=
      ⟨fun _ m => m.1,fun _ m => m.1,fun n t m => (keep.1 n t m).symm,fun t m => (keep.2 t m).symm⟩
    exact (keep.1 n a cond.1).trans ((hw o l p n t _ s mc k rfl old nb).trans
      (fleq_term_interp_le_closed mem t _ f Δ Γ _ D G _ v
        ⟨fl,indep_frag_upd_is_frag _ _ e,tm,hs,is_frag_interpretation_mono mem _ _ _ _ ⟨hg,sub⟩,cl⟩))
  · have fi := interpretation_is_total_frag_interpretation mem upd ind Δ Γ hs c ⟨ho,ht,h₀,h,hi,hu,hg⟩
    have alt := type_interpretation_ext_of_alt.2 mem ind (upd::c) n a Δ Γ
      ⟨hs,e,gt,nb,hi,by simp,fi⟩
    obtain ⟨l₁,l₂,eq⟩ := orth_ctxt_FILTER_ctxt n t l o p (upd::c) v ⟨k,m,ho⟩
    have ea : TYPE_SUBSTf v (typeof t) = a := (TYPE_SUBST_eq_TYPE_SUBSTf _ _).symm
    rw [ea] at eq
    have is := (instance_subst_completeness (typeof t) a).mp ⟨s,rfl⟩
    cases ei : instance_subst [(a,typeof t)] [] [] with
    | none => rw [ei] at is; contradiction
    | some pair =>
      rcases pair with ⟨s',vs⟩
      have es := instance_subst_soundness _ _ _ _ ei
      have agree := (TYPE_SUBST_tyvars _ s s').mp es
      simp only [HD,TL] at alt
      unfold f at cond
      rw [if_neg (not_not.mpr ht),if_neg (not_not.mpr ho),if_neg cond,eq] at alt
      simp only [ei] at alt
      exact alt.trans (termsem_subst mem _ _ _ _ v t
        ⟨term_ok_welltyped _ _ ok,fun x hx => agree x (tv x hx)⟩)

/- HOL4: Theorem TYPE_SUBSTf_eq_TYPE_SUBST_simultaneous:
  !sigma a b. ∃s.
  TYPE_SUBSTf sigma a = TYPE_SUBST s a
  ∧ TYPE_SUBSTf sigma b = TYPE_SUBST s b -/
theorem TYPE_SUBSTf_eq_TYPE_SUBST_simultaneous :
    ∀ sigma a b, ∃ s, TYPE_SUBSTf sigma a = TYPE_SUBST s a ∧ TYPE_SUBSTf sigma b = TYPE_SUBST s b := by
  intro s a b
  have h := TYPE_SUBSTf_eq_TYPE_SUBST (Fun a b) s
  rw [TYPE_SUBSTf, TYPE_SUBST] at h
  simp only [MAP, List.map_cons, List.map_nil, type.Tyapp.injEq, List.cons.injEq, true_and, and_true] at h
  exact ⟨_,h⟩

/- HOL4: Theorem is_fun_pred_extends:
  ctxt extends [] ∧
  MEM (TypeDefn name pred abs rep) ctxt ⇒
  is_fun(typeof pred) -/
theorem is_fun_pred_extends (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
    «extends» ctxt [] ∧ MEM (TypeDefn name pred abs rep) ctxt → is_fun (typeof pred) := by
  exact fun h => type_def_fun h.1 h.2

/- HOL4: Theorem is_fun_pred_extends':
  ctxt extends init_ctxt ∧
  MEM (TypeDefn name pred abs rep) ctxt ⇒
  is_fun(typeof pred) -/
theorem is_fun_pred_extends' (ctxt : List update) (name : mlstring) (pred : term) (abs rep : mlstring) :
    «extends» ctxt init_ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt → is_fun (typeof pred) := by
  exact fun h => type_def_fun (extends_init_NIL_orth_ctxt _ h.1).1 h.2

/- HOL4: Theorem terms_of_frag_uninst_TypeDefn_indep_frag_upd:
  !ctxt upd name pred abs rep sigma abstype reptype.
  extends_init (upd::ctxt)
  ∧ MEM (TypeDefn name pred abs rep) ctxt
  ∧ (rep,TYPE_SUBSTf sigma (Fun reptype abstype)) ∈ ground_consts (sigof (upd::ctxt))
  ∧ (rep,TYPE_SUBSTf sigma (Fun reptype abstype)) ∈
      SND (indep_frag_upd (upd::ctxt) upd (total_fragment (sigof (upd::ctxt))))
  ∧ abstype = domain (typeof pred)
  ∧ reptype = Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))
  ∧ pred ∈ terms_of_frag_uninst (total_fragment (sigof ctxt)) sigma
  ∧ (∀ty. tyvars (sigma ty) = [])
  ∧ (∀ty. type_ok (tysof (upd::ctxt)) (sigma ty))
  ⇒ pred ∈ terms_of_frag_uninst
        (indep_frag_upd (upd::ctxt) upd
            (total_fragment (sigof (upd::ctxt)))) sigma -/
theorem terms_of_frag_uninst_TypeDefn_indep_frag_upd :
    ∀ ctxt upd name pred abs rep sigma abstype reptype,
      extends_init (upd :: ctxt) ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      (rep,TYPE_SUBSTf sigma (Fun reptype abstype)) ∈ ground_consts (ctxt_sigof (upd :: ctxt)) ∧
      (rep,TYPE_SUBSTf sigma (Fun reptype abstype)) ∈
        (indep_frag_upd (upd :: ctxt) upd (total_fragment (ctxt_sigof (upd :: ctxt)))).2 ∧
      abstype = domain (typeof pred) ∧ reptype = Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∧
      pred ∈ terms_of_frag_uninst (total_fragment (ctxt_sigof ctxt)) sigma ∧
      (∀ ty, tyvars (sigma ty) = []) ∧ (∀ ty, type_ok (ctxt_tysof (upd :: ctxt)) (sigma ty)) →
      pred ∈ terms_of_frag_uninst
        (indep_frag_upd (upd :: ctxt) upd (total_fragment (ctxt_sigof (upd :: ctxt)))) sigma := by
  rintro c u n p a r s _ _ ⟨e,m,_,ind,rfl,rfl,old,_,_⟩
  have h := (extends_init_NIL_orth_ctxt _ e).1
  have hm : TypeDefn n p a r ∈ u::c := .tail _ m
  have ok := extends_update_ok_TypeDefn _ _ _ _ _ ⟨h,hm⟩
  have nb : absType n p ∈ nonbuiltin_types :=
    extends_init_TypeDefn_nonbuiltin_types _ _ _ _ _ _ ⟨e,hm,by
      simpa [MAP,LENGTH,mlstring_sort] using LENGTH_mlstring_sort p⟩
  have v := rep_abs_indep_frag_upd_TYPE_SUBSTf _ u s _ _ _ _
    ⟨.head _,hm,type_def_fun h hm,nb,.inr ind⟩
  have he := extends_sub _ _ ((show «extends» (u::c) c from .step _ _ _ ⟨_,rfl,extends_NIL_CONS_updates _ _ h⟩ (.refl _)))
  refine ⟨?_,?_,old.2.2⟩
  · rintro x ⟨⟨⟨b,t⟩,rfl,g⟩,nt⟩
    have hc := consts_of_term_nonbuiltin_allCInsts _ _ _ _ ⟨g,nonbuiltin_constinsts_TYPE_SUBSTf _ _ s nt,ok⟩
    have og := old.1 _ ⟨⟨(b,t),rfl,g⟩,nt⟩
    obtain ⟨i,ha,ht⟩ := TYPE_SUBSTf_eq_TYPE_SUBST_simultaneous s (absType n p) t
    refine indep_frag_upd_subst_clos.2.1 _ _ _ _ _ _ ⟨v,?_,?_,nt⟩
    · exact .step _ _ _ ⟨.inl (absType n p),.inr (Const b t),i,congrArg Sum.inl ha,
        (congrArg (fun z => Sum.inr (Const b z)) ht).trans (lr_const _ _ _).symm,.tc hm hc⟩ (.refl _)
    · exact ⟨⟨og.1.1.1,type_ok_extend _ _ _ ⟨he.2.1,og.1.1.2⟩⟩,
        term_ok_extend _ _ _ _ _ ⟨he.2.1,he.1,og.1.2⟩⟩
  · intro x hx
    have og := old.2.1 x hx
    obtain ⟨_,hy',hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hy'
    obtain ⟨i,ha,ht⟩ := TYPE_SUBSTf_eq_TYPE_SUBST_simultaneous s (absType n p) y
    exact indep_frag_upd_subst_clos.1 _ _ _ _ _ ⟨v,
      .step _ _ _ ⟨.inl (absType n p),.inl y,i,congrArg Sum.inl ha,congrArg Sum.inl ht,.tt hm hy⟩
        (types_dependency _ _ _ ⟨e,hx⟩),⟨og.1.1,type_ok_extend _ _ _ ⟨he.2.1,og.1.2⟩⟩,og.2⟩

/- HOL4: Theorem dep_frag_allTypes':
  !ctxt tm x. term_ok (sigof ctxt) tm ∧ MEM x (allTypes' (typeof tm))
    ∧ x ∈ ground_types (sigof ctxt)
    ∧ x ∈ nonbuiltin_types
  ⇒  x ∈ FST (dep_frag ctxt tm) -/
theorem dep_frag_allTypes' :
    ∀ ctxt tm x, term_ok (ctxt_sigof ctxt) tm ∧ MEM x (allTypes' (typeof tm)) ∧
      x ∈ ground_types (ctxt_sigof ctxt) ∧ x ∈ nonbuiltin_types →
      x ∈ (dep_frag ctxt tm).1 := by
  rintro c t x ⟨h,g,k,l⟩
  have m := allTypes_no_tyvars2 _ _ _ ⟨typed h,g⟩
  refine ⟨⟨[],.inl x,List.mem_append_right _ (List.mem_map_of_mem m),?_⟩,k,l⟩
  rw [lr_nil (by trivial)]
  exact .refl _

/- HOL4: Theorem dep_frag_is_sig_fragment:
  !ctxt tm. extends_init ctxt ⇒
  is_sig_fragment (sigof ctxt) (dep_frag ctxt tm) -/
theorem dep_frag_is_sig_fragment :
    ∀ ctxt tm, extends_init ctxt → is_sig_fragment (ctxt_sigof ctxt) (dep_frag ctxt tm) := by
  intro c t h
  refine ⟨fun _ g => g.2.1,fun _ g => g.2.2,fun _ g => g.2.1,fun _ g => g.2.2,?_⟩
  intro n a hm
  apply builtin_closure_allTypes
  intro x hx
  have ht := hm.2.1.2
  rw [term_ok] at ht
  obtain ⟨b,g,_,i,e⟩ := ht
  have l := (lookup_eq (const_list c) n).symm.trans g
  have d := constants_dependency _ _ _ _ _ _ ⟨h,l,e,hx⟩
  obtain ⟨s,u,m,k⟩ := hm.1
  exact ⟨⟨s,u,m,rtc_join k d⟩,ground_types_allTypes c _ _ ⟨hx,hm.2.1.1⟩,in_types_nb _ _ hx⟩

/- HOL4: Theorem dep_frag_total_fragment:
  !ctxt tm. FST (dep_frag ctxt tm) ⊆ FST (total_fragment (sigof ctxt))
    /\ SND (dep_frag ctxt tm) ⊆ SND (total_fragment (sigof ctxt)) -/
theorem dep_frag_total_fragment :
    ∀ ctxt tm, SUBSET (dep_frag ctxt tm).1 (total_fragment (ctxt_sigof ctxt)).1 ∧
      SUBSET (dep_frag ctxt tm).2 (total_fragment (ctxt_sigof ctxt)).2 := by
  exact fun _ _ => ⟨fun _ h => h.2,fun _ h => h.2⟩

/- HOL4: Theorem terms_of_frag_uninst_ext:
  !frag1 frag2 sigma p sig. FST frag1 ⊆ FST frag2
  ∧ SND frag1 ⊆ SND frag2
  ∧ term_ok sig p
  ∧ p ∈ terms_of_frag_uninst frag1 sigma
  ⇒ p ∈ terms_of_frag_uninst frag2 sigma -/
theorem terms_of_frag_uninst_ext :
    ∀ (frag1 frag2 : Frag) sigma p sg,
      SUBSET frag1.1 frag2.1 ∧ SUBSET frag1.2 frag2.2 ∧ term_ok sg p ∧
      p ∈ terms_of_frag_uninst frag1 sigma → p ∈ terms_of_frag_uninst frag2 sigma := by
  rintro a b s p sg ⟨ht,hc,_,hp⟩
  exact ⟨fun x h => hc x (hp.1 x h),fun x h => ht x (hp.2.1 x h),hp.2.2⟩

/- HOL4: Theorem subtype_TYPE_SUBSTf:
  ∀a b s. a subtype b ⇒ TYPE_SUBSTf s a subtype TYPE_SUBSTf s b -/
theorem subtype_TYPE_SUBSTf :
    ∀ a b s, subtype a b → subtype (TYPE_SUBSTf s a) (TYPE_SUBSTf s b) := by
  intro a b s h
  obtain ⟨i,g,k⟩ := TYPE_SUBSTf_eq_TYPE_SUBST_simultaneous s a b
  rw [g,k]
  exact subtype_TYPE_SUBST a b i h

/- HOL4: Theorem extends_init_type_ok_Bool:
  ctxt extends init_ctxt ⇒ type_ok (tysof ctxt) Bool -/
theorem extends_init_type_ok_Bool (ctxt : List update) :
    «extends» ctxt init_ctxt → type_ok (ctxt_tysof ctxt) overloading_holSyntax.Bool := by
  intro h
  rw [type_ok]
  exact ⟨(extends_init_ctxt_is_std_sig _ h).2.1,trivial⟩

/- HOL4: Theorem allTypes_nonbuiltin_types:
  !t ty. welltyped t ∧ MEM ty (allTypes t) ⇒ ty ∈ nonbuiltin_types -/
theorem allTypes_nonbuiltin_types :
    ∀ t ty, welltyped t ∧ MEM ty (allTypes t) → ty ∈ nonbuiltin_types := by
  rintro t x ⟨ht,h⟩
  clear ht
  induction t with
  | Var | Const => exact in_types_nb _ _ h
  | Comb _ _ i j | Abs _ _ i j => exact (List.mem_append.mp h).elim i j

/- HOL4: Theorem MEM_FLAT_MAP_TL_IMP:
  MEM x (FLAT (MAP f (TL l))) ⇒
  MEM x (FLAT (MAP f l)) -/
theorem MEM_FLAT_MAP_TL_IMP {α β : Type} [Nonempty α] [Nonempty β] (x : β) (f : α → List β) (l : List α) :
    MEM x (FLAT (MAP f (TL l))) → MEM x (FLAT (MAP f l)) := by
  cases l with
  | nil => exact id
  | cons a l => exact fun h => List.mem_append_right _ h

/- HOL4: Theorem TypeDefn_nonunique_nonoverlapping:
  MEM (TypeDefn name pred abs rep) ctxt ∧
  MEM (TypeDefn name' pred' abs' rep') ctxt ∧
  ctxt extends [] ∧ name ≠ name' ⇒
  abs ≠ abs' ∧ abs ≠ rep' ∧ rep ≠ abs' ∧ rep ≠ rep' -/
theorem TypeDefn_nonunique_nonoverlapping (ctxt : List update) (name name' : mlstring)
    (pred pred' : term) (abs rep abs' rep' : mlstring) :
    MEM (TypeDefn name pred abs rep) ctxt ∧ MEM (TypeDefn name' pred' abs' rep') ctxt ∧
      «extends» ctxt [] ∧ name ≠ name' →
      abs ≠ abs' ∧ abs ≠ rep' ∧ rep ≠ abs' ∧ rep ≠ rep' := by
  rintro ⟨a,b,e,n⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    have ee := unique_const e a b (k := abs) (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd,eq])
    cases ee
    exact n rfl
  · intro eq
    have ee := unique_const e a b (k := abs) (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd,eq])
    cases ee
    exact n rfl
  · intro eq
    have ee := unique_const e a b (k := rep) (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd,eq])
    cases ee
    exact n rfl
  · intro eq
    have ee := unique_const e a b (k := rep) (by simp [MAP,consts_of_upd]) (by simp [MAP,consts_of_upd,eq])
    cases ee
    exact n rfl

/- HOL4: Theorem nonbuiltin_types_allTypes_eq:
  !f. Tyapp s tys ∉ nonbuiltin_types
  ⇒ allTypes' (Tyapp s (MAP f tys)) = FLAT (MAP (allTypes' o f) tys) -/
theorem nonbuiltin_types_allTypes_eq (s : mlstring) (tys : List type) :
    ∀ f, Tyapp s tys ∉ nonbuiltin_types →
      allTypes' (Tyapp s (MAP f tys)) = FLAT (MAP (allTypes' ∘ f) tys) := by
  intro f h
  have g : is_builtin_type (Tyapp s tys) := Classical.byContradiction h
  simp only [is_builtin_type,List.length_eq_zero_iff] at g
  rcases g with ⟨rfl,e⟩ | ⟨rfl,rfl⟩ <;> simp_all [allTypes', MAP, flat_eq]

/- HOL4: Theorem nonbuiltin_types_allTypes_eq':
  Tyapp s tys ∉ nonbuiltin_types ⇒ allTypes' (Tyapp s tys) = FLAT (MAP allTypes' tys) -/
theorem nonbuiltin_types_allTypes_eq' (s : mlstring) (tys : List type) :
    Tyapp s tys ∉ nonbuiltin_types → allTypes' (Tyapp s tys) = FLAT (MAP allTypes' tys) := by
  intro h
  simpa [MAP] using nonbuiltin_types_allTypes_eq s tys id h

/- HOL4: Theorem allTypes_TYPE_SUBSTf:
  !ty. set (allTypes' ty) ⊆ set (allTypes p) ∧ MEM x' (allTypes' (TYPE_SUBSTf s ty)) ⇒
  MEM x' (FLAT (MAP allTypes' (MAP (TYPE_SUBSTf s) (allTypes p)))) -/
theorem allTypes_TYPE_SUBSTf (p : term) (x' : type) (s : SigmaTy) :
    ∀ ty, SUBSET (LIST_TO_SET (allTypes' ty)) (LIST_TO_SET (allTypes p)) ∧
      MEM x' (allTypes' (TYPE_SUBSTf s ty)) →
      MEM x' (FLAT (MAP allTypes' (MAP (TYPE_SUBSTf s) (allTypes p)))) := by
  rintro t ⟨h,g⟩
  have hc := builtin_closure_allTypes''' t s
    (LIST_TO_SET (FLAT (MAP allTypes' (MAP (TYPE_SUBSTf s) (allTypes p))))) (by
      rintro y x ⟨m,k⟩
      exact (mem_flat_map _ _ _).mpr ⟨_,List.mem_map_of_mem (h x m),k⟩)
  apply allTypes'_builtin_closure _ _ _ ⟨hc,?_,g⟩
  intro y hy
  obtain ⟨u,_,hu⟩ := (mem_flat_map _ _ _).mp hy
  exact in_types_nb u y hu

/- HOL4: Theorem abs_IN_indep_frag_IMP_rep_IN_indep_frag:
  ∀σ name pred abs rep ctxt upd.
  MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧ ctxt extends init_ctxt ∧
  Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈
             nonbuiltin_types ∧
  (abs,
   TYPE_SUBST σ
              (Fun (domain (typeof pred))
               (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
   SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) ⇒
  (rep,
   TYPE_SUBST σ
              (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))
               (domain (typeof pred)))) ∈
  SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem abs_IN_indep_frag_IMP_rep_IN_indep_frag :
    ∀ σ name pred abs rep ctxt upd,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      «extends» ctxt init_ctxt ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      (abs, TYPE_SUBST σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 →
      (rep, TYPE_SUBST σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 := by
  rintro s n p a r c u ⟨m,g,h,k,d⟩
  have b := rep_abs_indep_frag_upd s n p () a r c u
    ⟨m,g,is_fun_pred_extends' _ _ _ _ _ ⟨h,g⟩,k,.inl d⟩
  exact (rep_abs_indep_frag_upd' s n p a r c u ⟨m,g,h,k,b⟩).2

/- HOL4: Theorem abs_IN_indep_frag_IMP_rep_IN_indep_frag_TYPE_SUBSTf:
  ∀σ ctxt upd name pred abs rep.
  MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧ ctxt extends init_ctxt ∧
  Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈
             nonbuiltin_types ∧
  (abs,
   TYPE_SUBSTf σ
              (Fun (domain (typeof pred))
               (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
   SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) ⇒
  (rep,
   TYPE_SUBSTf σ
              (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))
               (domain (typeof pred)))) ∈
  SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem abs_IN_indep_frag_IMP_rep_IN_indep_frag_TYPE_SUBSTf :
    ∀ σ ctxt upd name pred abs rep,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      «extends» ctxt init_ctxt ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      (abs, TYPE_SUBSTf σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 →
      (rep, TYPE_SUBSTf σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 := by
  rintro s c u n p a r ⟨m,g,h,k,d⟩
  have b := rep_abs_indep_frag_upd_TYPE_SUBSTf c u s n p a r
    ⟨m,g,is_fun_pred_extends' _ _ _ _ _ ⟨h,g⟩,k,.inl d⟩
  exact (rep_abs_indep_frag_upd'_TYPE_SUBSTf c u s n p a r ⟨m,g,h,k,b⟩).2

/- HOL4: Theorem rep_IN_indep_frag_IMP_abs_IN_indep_frag:
  ∀σ name pred abs rep ctxt upd.
  MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧ ctxt extends init_ctxt ∧
  Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈
             nonbuiltin_types ∧
  (rep,
   TYPE_SUBST σ
              (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))
               (domain (typeof pred)))) ∈
  SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) ⇒
  (abs,
   TYPE_SUBST σ
              (Fun (domain (typeof pred))
               (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
   SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem rep_IN_indep_frag_IMP_abs_IN_indep_frag :
    ∀ σ name pred abs rep ctxt upd,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      «extends» ctxt init_ctxt ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      (rep, TYPE_SUBST σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 →
      (abs, TYPE_SUBST σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 := by
  rintro s n p a r c u ⟨m,g,h,k,d⟩
  have b := rep_abs_indep_frag_upd s n p () a r c u
    ⟨m,g,is_fun_pred_extends' _ _ _ _ _ ⟨h,g⟩,k,.inr d⟩
  exact (rep_abs_indep_frag_upd' s n p a r c u ⟨m,g,h,k,b⟩).1

/- HOL4: Theorem rep_IN_indep_frag_IMP_abs_IN_indep_frag_TYPE_SUBSTf:
  ∀σ ctxt upd name pred abs rep.
  MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧ ctxt extends init_ctxt ∧
  Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈
             nonbuiltin_types ∧
  (rep,
   TYPE_SUBSTf σ
              (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))))
               (domain (typeof pred)))) ∈
  SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) ⇒
  (abs,
   TYPE_SUBSTf σ
              (Fun (domain (typeof pred))
               (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
   SND (indep_frag_upd ctxt upd (total_fragment (sigof ctxt))) -/
theorem rep_IN_indep_frag_IMP_abs_IN_indep_frag_TYPE_SUBSTf :
    ∀ σ ctxt upd name pred abs rep,
      MEM upd ctxt ∧ MEM (TypeDefn name pred abs rep) ctxt ∧
      «extends» ctxt init_ctxt ∧ Tyapp name (MAP Tyvar (mlstring_sort (tvars pred))) ∈ nonbuiltin_types ∧
      (rep, TYPE_SUBSTf σ (Fun (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))) (domain (typeof pred)))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 →
      (abs, TYPE_SUBSTf σ (Fun (domain (typeof pred)) (Tyapp name (MAP Tyvar (mlstring_sort (tvars pred)))))) ∈
        (indep_frag_upd ctxt upd (total_fragment (ctxt_sigof ctxt))).2 := by
  rintro s c u n p a r ⟨m,g,h,k,d⟩
  have b := rep_abs_indep_frag_upd_TYPE_SUBSTf c u s n p a r
    ⟨m,g,is_fun_pred_extends' _ _ _ _ _ ⟨h,g⟩,k,.inr d⟩
  exact (rep_abs_indep_frag_upd'_TYPE_SUBSTf c u s n p a r ⟨m,g,h,k,b⟩).1

/- HOL4: Theorem ALOOKUP_thy_TL:
  (∀ctxt name.
    ALOOKUP(const_list ctxt) name = NONE ⇒
    ALOOKUP(const_list(TL ctxt)) name = NONE) ∧
  (∀ctxt name.
    ALOOKUP(type_list ctxt) name = NONE ⇒
    ALOOKUP(type_list(TL ctxt)) name = NONE) -/
theorem ALOOKUP_thy_TL :
    (∀ ctxt name, ALOOKUP (const_list ctxt) name = none →
      ALOOKUP (const_list (TL ctxt)) name = none) ∧
    (∀ ctxt name, ALOOKUP (type_list ctxt) name = none →
      ALOOKUP (type_list (TL ctxt)) name = none) := by
  have aux {α : Type} (l r : List (mlstring × α)) (n : mlstring) :
      ALOOKUP (l ++ r) n = none → ALOOKUP r n = none := by
    induction l with
    | nil => exact id
    | cons a l ih =>
      rcases a with ⟨x,y⟩
      simp only [List.cons_append, ALOOKUP]
      split <;> simp_all
  constructor <;> intro c n <;> cases c
  · exact id
  · exact aux _ _ n
  · exact id
  · exact aux _ _ n

/- HOL4: Theorem subterm_tvars_mono:
  ∀t1 t2 x. t1 subterm t2 ∧ MEM x (tvars t1) ⇒ MEM x (tvars t2) -/
theorem subterm_tvars_mono :
    ∀ t1 t2 x, subterm t1 t2 ∧ MEM x (tvars t1) → MEM x (tvars t2) := by
  rintro a b x ⟨h,g⟩
  induction h with
  | refl => exact g
  | step _ _ _ e _ ih =>
    apply ih
    cases e <;> rw [tvars] <;> change LIST_TO_SET (LIST_UNION _ _) x <;>
      rw [MEM_LIST_UNION] <;> first | exact Or.inl g | exact Or.inr g

/- HOL4: Theorem subtype_ground_types:
  !a b sig. a subtype b ∧ b ∈ ground_types sig
  ⇒ a ∈ ground_types sig -/
theorem subtype_ground_types :
    ∀ a b sg, subtype a b ∧ b ∈ ground_types sg → a ∈ ground_types sg := by
  rintro a b s ⟨h,g⟩
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_,subtype_type_ok _ _ _ ⟨g.2,h⟩⟩
  intro x hx
  have k := (subtype_tyvars x b).mpr (subtype_trans _ _ _ ⟨(subtype_tyvars _ _).mp hx,h⟩)
  simp [MEM,g.1] at k

/- HOL4: Theorem builtin_closure_total_fragment_subtype:
  !a b sig. is_std_sig sig ∧ a subtype b ∧ b ∈ builtin_closure (FST (total_fragment sig))
  ∧ a ∈ nonbuiltin_types
  ⇒ a ∈ builtin_closure (FST (total_fragment sig)) -/
theorem builtin_closure_total_fragment_subtype :
    ∀ a b sg, is_std_sig sg ∧ subtype a b ∧ builtin_closure (total_fragment sg).1 b ∧
      a ∈ nonbuiltin_types → builtin_closure (total_fragment sg).1 a := by
  rintro a b s ⟨hs,h,g,k⟩
  exact .inj ⟨subtype_ground_types _ _ _ ⟨h,builtin_closure_tyvars _ _ ⟨g,fun _ m => m.1.1⟩,
    builtin_closure_type_ok _ _ _ ⟨g,fun _ m => m.1.2,hs⟩⟩,k⟩

/- HOL4: Theorem total_fragment_allTypes:
  !a b sig. is_std_sig sig ∧ MEM a (allTypes' b) ∧ b ∈ FST (total_fragment sig)
  ⇒ a ∈ FST (total_fragment sig) -/
theorem total_fragment_allTypes :
    ∀ a b sg, is_std_sig sg ∧ MEM a (allTypes' b) ∧ b ∈ (total_fragment sg).1 →
      a ∈ (total_fragment sg).1 := by
  rintro a b sg ⟨_,hm,h⟩
  rw [nonbuiltin_types_allTypes b h.2] at hm
  exact List.mem_singleton.mp hm ▸ h

/- HOL4: Theorem builtin_closure_total_fragment_allTypes:
  !sig. is_std_sig sig ⇒
  ∀ty q. ty ∈ builtin_closure (FST (total_fragment sig))
  ⇒ ∀x. MEM x (allTypes' ty) ⇒ x ∈ FST (total_fragment sig) -/
theorem builtin_closure_total_fragment_allTypes {α : Type} [Nonempty α] :
    ∀ sg, is_std_sig sg →
      ∀ ty (_q : α), builtin_closure (total_fragment sg).1 ty →
        ∀ x, MEM x (allTypes' ty) → x ∈ (total_fragment sg).1 := by
  exact fun sg _ t _ h x g => allTypes'_builtin_closure _ _ _ ⟨h,fun _ k => k.2,g⟩

/- HOL4: Theorem builtin_closure_total_fragment_type_ok:
  is_std_sig sig
  ∧ ty ∈ builtin_closure (FST (total_fragment sig))
  ⇒ type_ok (tysof sig) ty -/
theorem builtin_closure_total_fragment_type_ok (sg : sig) (ty : type) :
    is_std_sig sg ∧ builtin_closure (total_fragment sg).1 ty → type_ok (tysof sg) ty := by
  exact fun h => builtin_closure_type_ok sg _ _ ⟨h.2,fun _ k => k.1.2,h.1⟩

/- HOL4: Theorem indep_frag_allTypes:
  extends_init ctxt
  ∧ ty ∈ FST (indep_frag ctxt us (total_fragment (sigof ctxt)))
  ⇒ set(allTypes' ty) ⊆ FST (indep_frag ctxt us (total_fragment (sigof ctxt))) -/
theorem indep_frag_allTypes (ctxt : List update) (ty : type) (us : List Node) :
    extends_init ctxt ∧ ty ∈ (indep_frag ctxt us (total_fragment (ctxt_sigof ctxt))).1 →
      SUBSET (LIST_TO_SET (allTypes' ty)) (indep_frag ctxt us (total_fragment (ctxt_sigof ctxt))).1 := by
  rintro ⟨_,h⟩ x hx
  change x ∈ allTypes' ty at hx
  rw [nonbuiltin_types_allTypes ty h.1.2] at hx
  exact List.mem_singleton.mp hx ▸ h

/- HOL4: Theorem indep_frag_allTypes_types_of_frag:
  !ctxt ty us. extends_init ctxt
  ∧ ty ∈ types_of_frag (indep_frag ctxt us (total_fragment (sigof ctxt)))
  ⇒ set(allTypes' ty) ⊆ FST (indep_frag ctxt us (total_fragment (sigof ctxt))) -/
theorem indep_frag_allTypes_types_of_frag :
    ∀ ctxt ty us, extends_init ctxt ∧ ty ∈ types_of_frag (indep_frag ctxt us (total_fragment (ctxt_sigof ctxt))) →
      SUBSET (LIST_TO_SET (allTypes' ty)) (indep_frag ctxt us (total_fragment (ctxt_sigof ctxt))).1 := by
  rintro c t u ⟨_,h⟩ x hx
  exact allTypes'_builtin_closure _ _ _ ⟨h,fun _ k => k.1.2,hx⟩

/- HOL4: Theorem ConstDef_extends_not_overloadable'':
  !ctxt ctxt' name defn ov eqs prop.
  (ctxt ++ ctxt') extends []
  ∧ MEM (ConstSpec ov eqs prop) ctxt
  ∧ MEM (ConstDef name defn) ctxt'
  ⇒ ¬MEM name (MAP FST eqs) -/
theorem ConstDef_extends_not_overloadable'' :
    ∀ (ctxt ctxt' : List update) name defn ov eqs prop,
      «extends» (ctxt ++ ctxt') [] ∧ MEM (ConstSpec ov eqs prop) ctxt ∧
      MEM (ConstDef name defn) ctxt' → ¬MEM name (MAP Prod.fst eqs) := by
  rintro a b n d o l p ⟨e,m,g⟩ k
  obtain ⟨⟨x,t⟩,hx,eq⟩ := List.mem_map.mp k
  change x = n at eq
  subst x
  have eq := spec_unique e (List.mem_append_left b m) hx (List.mem_append_right a g)
    (by simp [MAP,consts_of_upd]) (by simp [ConstDef])
  rw [eq] at m
  have hd := (distinct_iff _).mp ((extends_ALL_DISTINCT _ _ e).2 (by trivial))
  simp only [const_list,MAP,List.map_append,flat_eq,List.flatten_append,List.nodup_append] at hd
  have key (c : List update) (h : ConstDef n d ∈ c) : n ∈ List.map Prod.fst ((c.map consts_of_upd).flatten) := by
    exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem h,show (n,typeof d) ∈ _ by
      simp [consts_of_upd,MAP]⟩)
  exact hd.2.2 n (key a m) n (key b g) rfl

/- HOL4: Theorem MEM_mk_bool_ctxt_nil[local]:
  MEM x (mk_bool_ctxt [])⇒ ?name defn. x = ConstDef name defn -/
theorem MEM_mk_bool_ctxt_nil (x : update) :
    MEM x (overloading_holBoolSyntax.mk_bool_ctxt []) → ∃ name defn, x = ConstDef name defn := by
  simp only [overloading_holBoolSyntax.mk_bool_ctxt, MEM, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact ⟨_,_,rfl⟩

/- HOL4: Theorem mk_bool_ctxt_nil_eq[local]:
  !ctxt. mk_bool_ctxt ctxt = (mk_bool_ctxt [] ++ ctxt) -/
theorem mk_bool_ctxt_nil_eq :
    ∀ ctxt, overloading_holBoolSyntax.mk_bool_ctxt ctxt =
      overloading_holBoolSyntax.mk_bool_ctxt [] ++ ctxt := by
  intro c; rfl

/- HOL4: Theorem mk_infinity_ctxt_nil_eq[local]:
  !ctxt. mk_infinity_ctxt ctxt = (mk_infinity_ctxt [] ++ ctxt) -/
theorem mk_infinity_ctxt_nil_eq :
    ∀ ctxt, overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt =
      overloading_holAxiomsSyntax.mk_infinity_ctxt [] ++ ctxt := by
  intro c; rfl

/- HOL4: Theorem mk_select_ctxt_nil_eq[local]:
  !ctxt.  mk_select_ctxt ctxt = (mk_select_ctxt [] ++ ctxt) -/
theorem mk_select_ctxt_nil_eq :
    ∀ ctxt, overloading_holAxiomsSyntax.mk_select_ctxt ctxt =
      overloading_holAxiomsSyntax.mk_select_ctxt [] ++ ctxt := by
  intro c; rfl

/- HOL4: Theorem extends_mk_bool_ctxt_ConstSpec:
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ MEM (ConstSpec ov eqs prop) (ctxt ++ mk_bool_ctxt ctxt')
  ∧ MEM k (MAP FST eqs)
  ∧ MEM k (MAP FST (const_list (mk_bool_ctxt [])))
  ⇒ MEM (ConstSpec ov eqs prop) (mk_bool_ctxt [])
    ∧ MEM (ConstSpec ov eqs prop) (mk_bool_ctxt ctxt') -/
theorem extends_mk_bool_ctxt_ConstSpec (ctxt ctxt' : List update)
    (ov : Prop) (eqs : List (mlstring × term)) (prop : term) (k : mlstring) :
    extends_init (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') ∧
    MEM (ConstSpec ov eqs prop) (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') ∧
    MEM k (MAP Prod.fst eqs) ∧
    MEM k (MAP Prod.fst (const_list (overloading_holBoolSyntax.mk_bool_ctxt []))) →
      MEM (ConstSpec ov eqs prop) (overloading_holBoolSyntax.mk_bool_ctxt []) ∧
      MEM (ConstSpec ov eqs prop) (overloading_holBoolSyntax.mk_bool_ctxt ctxt') := by
  rintro ⟨e,m,g,k⟩
  obtain ⟨⟨n,t⟩,hk,rfl⟩ := List.mem_map.mp k
  obtain ⟨u,hu,hm⟩ := (mem_flat_map _ _ _).mp hk
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have incl (v : update) (hv : v ∈ overloading_holBoolSyntax.mk_bool_ctxt []) :
      v ∈ overloading_holBoolSyntax.mk_bool_ctxt ctxt' := by
    rw [mk_bool_ctxt_nil_eq]; exact List.mem_append_left _ hv
  have hn : ∀ y, u ≠ NewConst n y := by
    intro y eq
    subst u
    simp [overloading_holBoolSyntax.mk_bool_ctxt,ConstDef] at hu
  obtain ⟨⟨a,d⟩,hd,eq⟩ := List.mem_map.mp g
  change a = n at eq
  subst a
  have eq := spec_unique he m hd (List.mem_append_right ctxt (incl _ hu))
    (List.mem_map_of_mem hm) hn
  rw [eq]
  exact ⟨hu,incl _ hu⟩

/- HOL4: Theorem extends_mk_infinity_ctxt_ConstSpec:
  extends_init (ctxt ++ mk_infinity_ctxt ctxt')
  ∧ MEM (ConstSpec ov eqs prop) (ctxt ++ mk_infinity_ctxt ctxt')
  ∧ MEM k (MAP FST eqs)
  ∧ MEM k (MAP FST (const_list (mk_infinity_ctxt [])))
  ⇒ MEM (ConstSpec ov eqs prop) (mk_infinity_ctxt [])
    ∧ MEM (ConstSpec ov eqs prop) (mk_infinity_ctxt ctxt') -/
theorem extends_mk_infinity_ctxt_ConstSpec (ctxt ctxt' : List update)
    (ov : Prop) (eqs : List (mlstring × term)) (prop : term) (k : mlstring) :
    extends_init (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt') ∧
    MEM (ConstSpec ov eqs prop) (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt') ∧
    MEM k (MAP Prod.fst eqs) ∧
    MEM k (MAP Prod.fst (const_list (overloading_holAxiomsSyntax.mk_infinity_ctxt []))) →
      MEM (ConstSpec ov eqs prop) (overloading_holAxiomsSyntax.mk_infinity_ctxt []) ∧
      MEM (ConstSpec ov eqs prop) (overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt') := by
  rintro ⟨e,m,g,k⟩
  obtain ⟨⟨n,t⟩,hk,rfl⟩ := List.mem_map.mp k
  obtain ⟨u,hu,hm⟩ := (mem_flat_map _ _ _).mp hk
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have incl (v : update) (hv : v ∈ overloading_holAxiomsSyntax.mk_infinity_ctxt []) :
      v ∈ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt' := by
    rw [mk_infinity_ctxt_nil_eq]; exact List.mem_append_left _ hv
  have hn : ∀ y, u ≠ NewConst n y := by
    intro y eq
    subst u
    simp [overloading_holAxiomsSyntax.mk_infinity_ctxt,ConstDef] at hu
  obtain ⟨⟨a,d⟩,hd,eq⟩ := List.mem_map.mp g
  change a = n at eq
  subst a
  have eq := spec_unique he m hd (List.mem_append_right ctxt (incl _ hu))
    (List.mem_map_of_mem hm) hn
  rw [eq]
  exact ⟨hu,incl _ hu⟩

/- HOL4: Theorem NewConst_ConstDef_contradiction:
  !name ctxt ty tm. ctxt extends []
  ∧ MEM (NewConst name ty) ctxt
  ∧ MEM (ConstDef name tm) ctxt
  ⇒ F -/
theorem NewConst_ConstDef_contradiction :
    ∀ name ctxt ty tm, «extends» ctxt [] ∧ MEM (NewConst name ty) ctxt ∧
      MEM (ConstDef name tm) ctxt → False := by
  rintro n c t d ⟨e,m,g⟩
  have eq := unique_const e m g (k := n) (by simp [MAP,consts_of_upd])
    (by simp [MAP,consts_of_upd])
  contradiction

/- HOL4: Theorem NOT_subst_clos_dependency_True:
  !u ctxt ctxt'. extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ⇒ ¬subst_clos (dependency (ctxt ++ mk_bool_ctxt ctxt')) (INR True) u -/
theorem NOT_subst_clos_dependency_True :
    ∀ u (ctxt ctxt' : List update), extends_init (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') →
      ¬subst_clos (dependency (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt')) (.inr overloading_holBoolSyntax.objTrue) u := by
  intro u a b e g
  have h : ConstDef (mlit "T") overloading_holBoolSyntax.TrueDef ∈
      a ++ overloading_holBoolSyntax.mk_bool_ctxt b := by
    simp [overloading_holBoolSyntax.mk_bool_ctxt]
  obtain ⟨s,_,m⟩ := def_edge (extends_init_NIL_orth_ctxt _ e).1 h g
  have eq : allCInsts overloading_holBoolSyntax.TrueDef = [] := by
    have hb : NewConst (mlit "=") (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool)) ∈ builtin_const := by
      simp [builtin_const,init_ctxt,FILTER]
    let t := Fun overloading_holSyntax.Bool overloading_holSyntax.Bool
    have sub : is_instance (Fun (Tyvar (mlit "A")) (Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool))
        (Fun t (Fun t overloading_holSyntax.Bool)) := by
      refine ⟨[(t,Tyvar (mlit "A"))],?_⟩
      simp [TYPE_SUBST,Fun,MAP,REV_ASSOCD,overloading_holSyntax.Bool]
    simp only [overloading_holBoolSyntax.TrueDef,equation,overloading_holSyntax.Equal,
      overloading_holBoolSyntax.p,allCInsts,List.append_nil]
    exact if_pos ⟨_,hb,sub⟩
  rcases m with ⟨x,hx,_⟩|⟨n,t,ht,_⟩
  · simp [overloading_holBoolSyntax.TrueDef,equation,overloading_holSyntax.Equal,
      overloading_holBoolSyntax.p,typeof,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at hx
  · rw [eq] at ht; contradiction

/- HOL4: Theorem extends_init_mk_bool_ctxt_is_std_sig:
  !ctxt ctxt'. extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ⇒ is_std_sig (sigof ctxt') -/
theorem extends_init_mk_bool_ctxt_is_std_sig :
    ∀ (ctxt ctxt' : List update), extends_init (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') →
      is_std_sig (ctxt_sigof ctxt') := by
  intro a b h
  apply extends_init_ctxt_is_std_sig
  rw [mk_bool_ctxt_nil_eq,←List.append_assoc] at h
  exact extends_append_MID (a ++ (overloading_holBoolSyntax.mk_bool_ctxt []).dropLast) (ConstDef (mlit "T") overloading_holBoolSyntax.TrueDef) b _
    ⟨by simp only [List.append_assoc] at h ⊢; exact h,by simp [ConstDef,init_ctxt]⟩

/- HOL4: Theorem extends_init_mk_infinity_ctxt_is_std_sig':
  !ctxt ctxt'. extends_init (ctxt ++ mk_infinity_ctxt ctxt')
  ⇒ is_std_sig (sigof (mk_infinity_ctxt ctxt')) -/
theorem extends_init_mk_infinity_ctxt_is_std_sig' :
    ∀ (ctxt ctxt' : List update), extends_init (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt') →
      is_std_sig (ctxt_sigof (overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt')) := by
  intro a b h
  apply extends_init_ctxt_is_std_sig
  have e := (extends_init_NIL_orth_ctxt _ h).1
  have f := extends_APPEND_NIL a _ e
  obtain ⟨g,_⟩ := ctxt_fresh (l := a) h (by simp [init_ctxt])
  exact .step _ _ _ ⟨_,rfl,extends_NIL_CONS_updates _ _ f⟩ g

end holModelConservativity

namespace Aux.M14PartB
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension holModelConservativity

open _root_.Aux.M14PartB
theorem old_def_not_intro {c : List update} {n : mlstring} {d : term} (e : extends_init c)
    (hd : ConstDef n d ∈ TL c) {u : Node} (m : u ∈ upd_introduces (HD c)) (s : Subst) (t : type) :
    Sum.inr (Const n t) ≠ LR_TYPE_SUBST s u := by
  cases c with
  | nil => exact (extends_init_NOT_NULL _ e trivial).elim
  | cons v l =>
    have he := (extends_init_NIL_orth_ctxt _ e).1
    cases v <;> simp [HD,upd_introduces] at m
    · obtain ⟨k,b,g,rfl⟩ := m
      rw [lr_const]
      intro eq
      cases eq
      exact ConstDef_extends_not_overloadable'' [_] l _ _ _ _ _ ⟨he,.head _,hd⟩ (List.mem_map_of_mem g)
    · subst u; intro eq; contradiction
    · subst u; intro eq; contradiction
    · subst u
      rw [lr_const]
      intro eq
      cases eq
      exact def_not_new he (.tail _ hd) _ (.head _)

theorem bool_defs {n : mlstring} {t : type}
    (m : (n,t) ∈ const_list (overloading_holBoolSyntax.mk_bool_ctxt [])) :
    ∃ d, ConstDef n d ∈ overloading_holBoolSyntax.mk_bool_ctxt [] ∧ t = typeof d := by
  obtain ⟨u,h,g⟩ := (mem_flat_map _ _ _).mp m
  obtain ⟨a,b,rfl⟩ := MEM_mk_bool_ctxt_nil _ h
  simp [MAP,consts_of_upd] at g
  obtain ⟨rfl,rfl⟩ := g
  exact ⟨_,h,rfl⟩

theorem old_mem {x : update} {a b : List update} (h : ¬NULL a) (m : x ∈ b) :
    x ∈ TL (a ++ b) := by
  cases a with
  | nil => exact (h trivial).elim
  | cons => exact List.mem_append_right _ m

end Aux.M14PartB

namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension _root_.Aux.M14PartB

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: Theorem MEM_const_list_mk_bool_ctxt:
  !ctxt ctxt' name ty.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ MEM (name,ty) (const_list (mk_bool_ctxt []))
  ∧ name ≠ «!»
  ∧ name ≠ «?»
  ⇒ (name,ty) ∈ ground_consts (sigof (ctxt ++ mk_bool_ctxt ctxt')) -/
theorem MEM_const_list_mk_bool_ctxt :
    ∀ (ctxt ctxt' : List update) name ty,
      extends_init (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') ∧
      MEM (name,ty) (const_list (overloading_holBoolSyntax.mk_bool_ctxt [])) ∧
      name ≠ mlit "!" ∧ name ≠ mlit "?" →
        (name,ty) ∈ ground_consts (ctxt_sigof (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt')) := by
  rintro a b n t ⟨h,m,ne,nq⟩
  obtain ⟨d,hd,rfl⟩ := bool_defs m
  have hs := extends_init_ctxt_is_std_sig _ h
  have hb := ground_bool hs
  apply ground_const_mem h (def_key (n := n) (t := d) ?_) (is_instance_refl _)
  · simp only [overloading_holBoolSyntax.mk_bool_ctxt,ConstDef,List.mem_cons,update.ConstSpec.injEq,
      List.not_mem_nil,List.cons.injEq,Prod.mk.injEq,true_and,and_true,or_false] at hd
    rcases hd with ⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩,_⟩
    all_goals first | exact hb | exact ground_fn hs hb hb | exact ground_fn hs hb (ground_fn hs hb hb) | contradiction
  · rw [mk_bool_ctxt_nil_eq]
    exact List.mem_append_right _ (List.mem_append_left _ hd)

/- HOL4: Theorem MEM_const_list_mk_bool_ctxt':
  !ctxt ctxt' name ty a.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ((name = «!» ∧ ty = typeof ForallDef)
    ∨ (name = «?» ∧ ty = typeof ExistsDef))
  ∧ a ∈ ground_types (sigof (ctxt ++ mk_bool_ctxt ctxt'))
  ⇒ (name,TYPE_SUBST [(a,Tyvar «A»)] ty) ∈ ground_consts (sigof (ctxt ++ mk_bool_ctxt ctxt')) -/
theorem MEM_const_list_mk_bool_ctxt' :
    ∀ (ctxt ctxt' : List update) name ty a,
      extends_init (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') ∧
      ((name = mlit "!" ∧ ty = typeof overloading_holBoolSyntax.ForallDef) ∨
       (name = mlit "?" ∧ ty = typeof overloading_holBoolSyntax.ExistsDef)) ∧
      a ∈ ground_types (ctxt_sigof (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt')) →
        (name, TYPE_SUBST [(a, Tyvar (mlit "A"))] ty) ∈
          ground_consts (ctxt_sigof (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt')) := by
  rintro c b n t a ⟨h,g,k⟩
  have hs := extends_init_ctxt_is_std_sig _ h
  have hb := ground_bool hs
  refine ground_const_mem (t := t) h ?_ ⟨_,rfl⟩ ?_
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply def_key <;> simp [overloading_holBoolSyntax.mk_bool_ctxt]
  · have e : t = Fun (Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool) overloading_holSyntax.Bool := by
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    rw [e]
    simpa [Fun, TYPE_SUBST, MAP, REV_ASSOCD,overloading_holSyntax.Bool] using ground_fn hs (ground_fn hs k hb) hb

/- HOL4: Theorem MEM_const_list_mk_infinity_ctxt:
  !ctxt ctxt' a b name.
  extends_init (ctxt ++ mk_infinity_ctxt ctxt')
  ∧ a ∈ ground_types (sigof (ctxt ++ mk_infinity_ctxt ctxt'))
  ∧ b ∈ ground_types (sigof (ctxt ++ mk_infinity_ctxt ctxt'))
  ∧ (name = «ONTO» ∨ name = «ONE_ONE»)
  ⇒ (name, TYPE_SUBST [(b, Tyvar «B»);(a, Tyvar «A»)] (Fun (Fun (Tyvar «A») (Tyvar «B»)) Bool)) ∈ ground_consts (sigof (ctxt ++ mk_infinity_ctxt ctxt')) -/
theorem MEM_const_list_mk_infinity_ctxt :
    ∀ (ctxt ctxt' : List update) a b name,
      extends_init (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt') ∧
      a ∈ ground_types (ctxt_sigof (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt')) ∧
      b ∈ ground_types (ctxt_sigof (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt')) ∧
      (name = mlit "ONTO" ∨ name = mlit "ONE_ONE") →
        (name, TYPE_SUBST [(b, Tyvar (mlit "B")), (a, Tyvar (mlit "A"))]
          (Fun (Fun (Tyvar (mlit "A")) (Tyvar (mlit "B"))) overloading_holSyntax.Bool)) ∈
          ground_consts (ctxt_sigof (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt')) := by
  rintro c d a b n ⟨h,ha,hb,g⟩
  have hs := extends_init_ctxt_is_std_sig _ h
  refine ground_const_mem h ?_ ⟨_,rfl⟩ ?_
  · rcases g with rfl|rfl
    · exact def_key (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
    · exact def_key (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · have ne : mlit "B" ≠ mlit "A" := by simp [mlit]; decide
    simpa [Fun,TYPE_SUBST,MAP,REV_ASSOCD,overloading_holSyntax.Bool,ne] using ground_fn hs (ground_fn hs ha hb) (ground_bool hs)

/- HOL4: Theorem const_list_mk_bool_ctxt_NOT_upd_introduces:
  !ctxt ctxt' name s' ty s u. extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ∧ MEM u (upd_introduces (HD (ctxt ++ mk_bool_ctxt ctxt')))
  ∧ MEM (name,ty) (const_list (mk_bool_ctxt []))
  ⇒ INR (Const name (TYPE_SUBST s' ty)) ≠ LR_TYPE_SUBST s u -/
theorem const_list_mk_bool_ctxt_NOT_upd_introduces :
    ∀ (ctxt ctxt' : List update) name s' ty s u,
      extends_init (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt') ∧ ¬NULL ctxt ∧
      MEM u (upd_introduces (HD (ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'))) ∧
      MEM (name,ty) (const_list (overloading_holBoolSyntax.mk_bool_ctxt [])) →
        Sum.inr (Const name (TYPE_SUBST s' ty)) ≠ LR_TYPE_SUBST s u := by
  rintro c d n i t s u ⟨h,g,k,m⟩
  obtain ⟨v,hv,_⟩ := bool_defs m
  apply old_def_not_intro h (d := v) (old_mem g ?_) k
  rw [mk_bool_ctxt_nil_eq]
  exact List.mem_append_left _ hv

/- HOL4: Theorem const_list_mk_infinity_ctxt_NOT_upd_introduces:
  !ctxt ctxt' name s' ty s u. extends_init (ctxt ++ mk_infinity_ctxt ctxt')
  ∧ ~NULL ctxt
  ∧ MEM u (upd_introduces (HD (ctxt ++ mk_infinity_ctxt ctxt')))
  ∧ (name = «ONTO» ∨ name = «ONE_ONE»)
  ⇒ INR (Const name (TYPE_SUBST s' (Fun (Fun (Tyvar «A») (Tyvar «B»)) Bool))) ≠ LR_TYPE_SUBST s u -/
theorem const_list_mk_infinity_ctxt_NOT_upd_introduces {α : Type} [Nonempty α] :
    ∀ (ctxt ctxt' : List update) name s' (_ty : α) s u,
      extends_init (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt') ∧ ¬NULL ctxt ∧
      MEM u (upd_introduces (HD (ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt ctxt'))) ∧
      (name = mlit "ONTO" ∨ name = mlit "ONE_ONE") →
        Sum.inr (Const name (TYPE_SUBST s'
          (Fun (Fun (Tyvar (mlit "A")) (Tyvar (mlit "B"))) overloading_holSyntax.Bool))) ≠ LR_TYPE_SUBST s u := by
  rintro c d n i t s u ⟨h,g,k,m⟩
  rcases m with rfl|rfl
  · exact old_def_not_intro h (old_mem g (.tail _ (.tail _ (.head _)))) k s _
  · exact old_def_not_intro h (old_mem g (.tail _ (.tail _ (.tail _ (.head _))))) k s _

/- HOL4: Theorem MEM_Bool_indep_frag:
  !ctxt ctxt' s u.
  extends_init ctxt
  ∧ MEM u (upd_introduces (HD ctxt))
  ⇒ ~RTC (subst_clos (dependency ctxt)) (INL Bool) (LR_TYPE_SUBST s u) -/
theorem MEM_Bool_indep_frag {α : Type} [Nonempty α] :
    ∀ ctxt (_ctxt' : α) s u, extends_init ctxt ∧ MEM u (upd_introduces (HD ctxt)) →
      ¬RTC (subst_clos (dependency ctxt)) (.inl overloading_holSyntax.Bool) (LR_TYPE_SUBST s u) := by
  rintro c _ s u ⟨e,m⟩ h
  have bad (a : type) (i : Subst) (eq : TYPE_SUBST i a = overloading_holSyntax.Bool) :
      a = overloading_holSyntax.Bool ∨ ∃ n, a = Tyvar n := by
    cases a with
    | Tyvar => exact .inr ⟨_,rfl⟩
    | Tyapp n l =>
      simp [TYPE_SUBST,MAP,overloading_holSyntax.Bool] at eq
      exact .inl (by rw [eq.1,eq.2])
  generalize hz : LR_TYPE_SUBST s u = z at h
  cases h with
  | refl =>
    cases u with
    | inr => contradiction
    | inl t =>
      obtain ⟨n,l,rfl,hn⟩ := upd_introduces_nonbuiltin_types _ _ ⟨e,m⟩
      have k := nonbuiltin_types_TYPE_SUBST n l s hn
      exact k (by rw [Sum.inl.inj hz]; exact .inr ⟨rfl,rfl⟩)
  | step _ _ _ hd _ =>
    obtain ⟨x,y,i,g,_,d⟩ := hd
    cases x with
    | inr => contradiction
    | inl t =>
      rcases bad t i (Sum.inl.inj g.symm) with rfl|⟨_,rfl⟩
      · exact bool_not_dependency.1 _ _ e d
      · cases d

/- HOL4: Theorem types_of_frag_indep_frag_not_dependency:
  !ctxt ty s u. extends_init ctxt
  ∧ ty ∈ types_of_frag (indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt)))
  ∧ MEM u (upd_introduces (HD ctxt))
  ==> ¬(RTC (subst_clos (dependency ctxt)) (INL ty) (LR_TYPE_SUBST s u)) -/
theorem types_of_frag_indep_frag_not_dependency :
    ∀ ctxt ty s u, extends_init ctxt ∧
      ty ∈ types_of_frag (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt))) ∧
      MEM u (upd_introduces (HD ctxt)) →
        ¬RTC (subst_clos (dependency ctxt)) (.inl ty) (LR_TYPE_SUBST s u) := by
  rintro c t s u ⟨e,h,m⟩
  by_cases n : t ∈ nonbuiltin_types
  · have k := allTypes'_builtin_closure _ _ t ⟨h,fun _ g => g.1.2,by
      rw [nonbuiltin_types_allTypes _ n]; exact .head _⟩
    exact fun r => k.2 ⟨s,u,m,r⟩
  have b : is_builtin_type t := Classical.byContradiction n
  cases t with
  | Tyvar => contradiction
  | Tyapp a l =>
    rcases b with ⟨rfl,len⟩|⟨rfl,len⟩
    · intro r
      have hd : ∀ z, subst_clos (dependency c) (.inl (Tyapp (mlit "fun") l)) z →
          ∃ x, x ∈ l ∧ z = Sum.inl x := by
        rintro _ ⟨x,y,i,g,rfl,k⟩
        cases x with
        | inr => contradiction
        | inl t =>
          have eq := Sum.inl.inj g
          change Tyapp _ _ = TYPE_SUBST _ _ at eq
          cases k with
          | tt hm _ | tc hm _ =>
            rw [TYPE_SUBST] at eq
            exact ((td_names e hm).1 (type.Tyapp.inj eq).1.symm).elim
          | nt hm hg =>
            rw [TYPE_SUBST] at eq
            exact ⟨_,by rw [(type.Tyapp.inj eq).2]; exact List.mem_map_of_mem (List.mem_map_of_mem hg),rfl⟩
      generalize he : LR_TYPE_SUBST s u = z at r
      cases r with
      | refl =>
        cases u with
        | inr => contradiction
        | inl t =>
          obtain ⟨n,l',rfl,hn⟩ := upd_introduces_nonbuiltin_types _ _ ⟨e,m⟩
          exact nonbuiltin_types_TYPE_SUBST _ _ s hn (by rw [Sum.inl.inj he];exact .inl ⟨rfl,len⟩)
      | step _ y _ d k =>
        obtain ⟨x,hx,rfl⟩ := hd y d
        rw [← he] at k
        apply types_of_frag_indep_frag_not_dependency c x s u ⟨e,?_,m⟩ k
        unfold types_of_frag at h
        cases h with
        | inj j => exact (j.1.2 (.inl ⟨rfl,len⟩)).elim
        | fn f g =>
          simp at hx
          rcases hx with rfl|rfl <;> assumption
    · rw [List.length_eq_zero_iff.mp len]
      exact MEM_Bool_indep_frag _ () _ _ ⟨e,m⟩
  termination_by c t _ _ _ => sizeOf t
  decreasing_by simp_wf; subst_vars; exact Nat.lt_trans (List.sizeOf_lt_of_mem hx) (by simp +arith)

end holModelConservativity

namespace Aux.M14PartB
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension holModelConservativity

open _root_.Aux.M14PartB
abbrev restFrag (c : List update) := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))

theorem rest_ground {c : List update} (e : extends_init c) {a : type}
    (h : a ∈ types_of_frag (restFrag c)) : a ∈ ground_types (ctxt_sigof c) :=
  ⟨builtin_closure_tyvars (restFrag c).1 _ ⟨h,fun _ m => m.1.1.1⟩,
   builtin_closure_type_ok _ (restFrag c).1 _ ⟨h,fun _ m => m.1.1.2,extends_init_ctxt_is_std_sig _ e⟩⟩

theorem rest_def {c : List update} {n : mlstring} {t : type} {d : term}
    (e : extends_init c) (hd : ConstDef n d ∈ TL c) (ne : n ≠ mlit "=")
    (g : (n,t) ∈ ground_consts (ctxt_sigof c))
    (ht : ∀ s, t = TYPE_SUBST s (typeof d) → ∀ x, x ∈ allTypes d →
      TYPE_SUBST s x ∈ types_of_frag (restFrag c))
    (hc : ∀ s, t = TYPE_SUBST s (typeof d) → ∀ k a, Const k a ∈ allCInsts d →
      (k,TYPE_SUBST s a) ∈ (restFrag c).2) : (n,t) ∈ (restFrag c).2 := by
  refine ⟨⟨g,fun b => ne b.1⟩,?_⟩
  rintro ⟨i,u,m,h⟩
  have mem : ConstDef n d ∈ c := by
    cases c with
    | nil => contradiction
    | cons => exact .tail _ hd
  generalize hz : LR_TYPE_SUBST i u = z at h
  cases h with
  | refl => exact old_def_not_intro e hd m i t hz.symm
  | step _ _ _ he h =>
    obtain ⟨s,eq,(⟨x,hx,rfl⟩|⟨k,a,ha,rfl⟩)⟩ := def_edge (extends_init_NIL_orth_ctxt _ e).1 mem he
    · exact types_of_frag_indep_frag_not_dependency _ _ _ _ ⟨e,ht s eq x hx,m⟩ (hz.symm ▸ h)
    · exact (hc s eq k a ha).2 ⟨i,u,m,hz.symm ▸ h⟩

theorem eq_cs (t : type) : allCInsts (overloading_holSyntax.Equal t) = [] := by
  rw [allCInsts]
  refine if_pos ⟨[Tyvar (mlit "A"), Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool],?_,[(t,Tyvar (mlit "A"))],?_⟩
  · simp [builtin_const,init_ctxt,FILTER,Fun]
  · simp [TYPE_SUBST,MAP,Fun,overloading_holSyntax.Bool,REV_ASSOCD]

theorem cs_only (n k : mlstring) (a t : type) (h : k ≠ mlit "=") :
    Const n a ∈ allCInsts (Const k t) ↔ n = k ∧ a = t := by
  cases t with
  | Tyvar => simp [allCInsts]
  | Tyapp => simp [allCInsts,builtin_const,init_ctxt,FILTER,h]

theorem qtype (a : type) :
    TYPE_SUBST [(a,Tyvar (mlit "A"))] (typeof overloading_holBoolSyntax.ForallDef) =
      Fun (Fun a overloading_holSyntax.Bool) overloading_holSyntax.Bool := by
  change TYPE_SUBST _ (Fun (Fun (Tyvar (mlit "A")) overloading_holSyntax.Bool) overloading_holSyntax.Bool) = _
  simp [substFun,TYPE_SUBST_Bool,TYPE_SUBST,REV_ASSOCD]

end Aux.M14PartB

namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension _root_.Aux.M14PartB

variable {U : Type} [Nonempty U] (mem : U → U → Prop)

open overloading_holBoolSyntax
/- HOL4: Theorem MEM_True_indep_frag:
  !ctxt ctxt'.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ⇒ («T», Bool) ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_True_indep_frag :
    ∀ (ctxt ctxt' : List update),
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt →
        (mlit "T", overloading_holSyntax.Bool) ∈ frag.2 := by
  intro c b
  dsimp only
  rintro ⟨h,g⟩
  
  refine rest_def (d := TrueDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt c b _ _ ⟨h,def_key (t := TrueDef) (by simp [mk_bool_ctxt]),
      by simp [mlit]; decide,by simp [mlit]; decide⟩
  · intro s e y m
    simp [TrueDef,p,equation,overloading_holSyntax.Equal,typeof,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
  · intro s e k t m
    simp only [TrueDef,p,equation,allCInsts.eq_1,allCInsts.eq_4,allCInsts.eq_5,eq_cs,List.mem_append,List.not_mem_nil,or_false] at m

/- HOL4: Theorem MEM_And_indep_frag:
  !ctxt ctxt'.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ⇒ («/\\», Fun Bool (Fun Bool Bool)) ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_And_indep_frag :
    ∀ (ctxt ctxt' : List update),
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt →
        (mlit "/\\", Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) ∈ frag.2 := by
  intro c b
  dsimp only
  rintro ⟨h,g⟩
  have ht := MEM_True_indep_frag c b ⟨h,g⟩
  refine rest_def (d := AndDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt c b _ _ ⟨h,def_key (t := AndDef) (by simp [mk_bool_ctxt]),
      by simp [mlit]; decide,by simp [mlit]; decide⟩
  · intro s e y m
    simp [AndDef,p,q,f,objTrue,equation,overloading_holSyntax.Equal,typeof,codomain,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
  · intro s e k t m
    simp only [AndDef,p,q,f,objTrue,equation,allCInsts.eq_1,allCInsts.eq_4,allCInsts.eq_5,eq_cs,List.mem_append,List.not_mem_nil,false_or,or_false] at m
    simp (config := { decide := true }) [allCInsts,builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    
    obtain ⟨rfl,rfl⟩ := m
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_nil]
      first | exact ht

/- HOL4: Theorem MEM_Implies_indep_frag:
  !ctxt ctxt'.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ⇒ («==>», Fun Bool (Fun Bool Bool)) ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_Implies_indep_frag :
    ∀ (ctxt ctxt' : List update),
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt →
        (mlit "==>", Fun overloading_holSyntax.Bool (Fun overloading_holSyntax.Bool overloading_holSyntax.Bool)) ∈ frag.2 := by
  intro c b
  dsimp only
  rintro ⟨h,g⟩
  have hand := MEM_And_indep_frag c b ⟨h,g⟩
  refine rest_def (d := ImpliesDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt c b _ _ ⟨h,def_key (t := ImpliesDef) (by simp [mk_bool_ctxt]),
      by simp [mlit]; decide,by simp [mlit]; decide⟩
  · intro s e y m
    simp [ImpliesDef,p,q,objAnd,equation,overloading_holSyntax.Equal,typeof,codomain,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
  · intro s e k t m
    simp only [ImpliesDef,p,q,objAnd,equation,allCInsts.eq_1,allCInsts.eq_4,allCInsts.eq_5,eq_cs,List.mem_append,List.not_mem_nil,false_or,or_false] at m
    simp (config := { decide := true }) [allCInsts,builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    
    obtain ⟨rfl,rfl⟩ := m
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil]
      first | exact hand

/- HOL4: Theorem MEM_Forall_indep_frag:
  !ctxt ctxt' a.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ∧ a ∈ types_of_frag (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt'))))
  ⇒ («!», TYPE_SUBST [(a,Tyvar «A»)] (typeof ForallDef))
    ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt'))
      (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_Forall_indep_frag :
    ∀ (ctxt ctxt' : List update) a,
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt ∧ a ∈ types_of_frag frag →
        (mlit "!", TYPE_SUBST [(a, Tyvar (mlit "A"))] (typeof overloading_holBoolSyntax.ForallDef)) ∈ frag.2 := by
  intro c b a
  dsimp only
  rintro ⟨h,g,ha⟩
  have ht := MEM_True_indep_frag c b ⟨h,g⟩
  refine rest_def (d := ForallDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt' c b _ _ a ⟨h,.inl ⟨rfl,rfl⟩,rest_ground h ha⟩
  · intro s e y m
    simp [ForallDef,P,x,A,objTrue,equation,overloading_holSyntax.Equal,typeof,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
    change TYPE_SUBST [(a,Tyvar (mlit "A"))] (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) =
      TYPE_SUBST s (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) at e
    simp only [substFun,Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at e
    have ea : TYPE_SUBST s A = a := e.1.1.symm.trans (by simp [A,TYPE_SUBST,REV_ASSOCD])
    subst y
    rw [show TYPE_SUBST s (Tyvar (mlit "A")) = _ from ea]
    exact ha
  · intro s e k t m
    simp only [ForallDef,P,x,A,objTrue,equation,allCInsts.eq_1,allCInsts.eq_4,allCInsts.eq_5,eq_cs,List.mem_append,List.not_mem_nil,false_or,or_false] at m
    simp (config := { decide := true }) [allCInsts,builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    
    obtain ⟨rfl,rfl⟩ := m
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_nil]
      first | exact ht

/- HOL4: Theorem MEM_Exists_indep_frag:
  !ctxt ctxt' a.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ a ∈ types_of_frag (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt'))))
  ∧ ~NULL ctxt
  ⇒ («?», TYPE_SUBST [(a,Tyvar «A»)] (typeof ExistsDef))
    ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt'))
      (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_Exists_indep_frag :
    ∀ (ctxt ctxt' : List update) a,
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ a ∈ types_of_frag frag ∧ ¬NULL ctxt →
        (mlit "?", TYPE_SUBST [(a, Tyvar (mlit "A"))] (typeof overloading_holBoolSyntax.ExistsDef)) ∈ frag.2 := by
  intro c b a
  dsimp only
  rintro ⟨h,ha,g⟩
  have hq := MEM_Forall_indep_frag c b overloading_holSyntax.Bool ⟨h,g,builtin_closure.bool⟩
  rw [qtype] at hq
  have hqa := MEM_Forall_indep_frag c b a ⟨h,g,ha⟩
  rw [qtype] at hqa
  have hi := MEM_Implies_indep_frag c b ⟨h,g⟩
  refine rest_def (d := ExistsDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt' c b _ _ a ⟨h,.inr ⟨rfl,rfl⟩,rest_ground h ha⟩
  · intro s e y m
    simp [ExistsDef,FAq,FAx,objForall,objImplies,q,x,A,P,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
    change TYPE_SUBST [(a,Tyvar (mlit "A"))] (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) =
      TYPE_SUBST s (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) at e
    simp only [substFun,Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at e
    have ea : TYPE_SUBST s A = a := e.1.1.symm.trans (by simp [A,TYPE_SUBST,REV_ASSOCD])
    subst y
    rw [show TYPE_SUBST s (Tyvar (mlit "A")) = _ from ea]
    exact ha
  · intro s e k t m
    simp only [ExistsDef,FAq,FAx,objForall,objImplies,q,x,A,P,allCInsts,List.mem_append,List.not_mem_nil,or_false] at m
    simp (config := { decide := true }) [builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    change TYPE_SUBST [(a,Tyvar (mlit "A"))] (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) =
      TYPE_SUBST s (Fun (Fun A overloading_holSyntax.Bool) overloading_holSyntax.Bool) at e
    simp only [substFun,Fun,type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at e
    have ea : TYPE_SUBST s A = a := e.1.1.symm.trans (by simp [A,TYPE_SUBST,REV_ASSOCD])
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      have ev : REV_ASSOCD (Tyvar (implode (lit "A"))) s (Tyvar (implode (lit "A"))) = a := by
        rw [TYPE_SUBST] at ea; exact ea
      simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil,ev]
      first | exact hq | exact hqa | exact hi

/- HOL4: Theorem MEM_False_indep_frag:
  !ctxt ctxt'.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ⇒ («F», typeof FalseDef) ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_False_indep_frag :
    ∀ (ctxt ctxt' : List update),
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt →
        (mlit "F", typeof overloading_holBoolSyntax.FalseDef) ∈ frag.2 := by
  intro c b
  dsimp only
  rintro ⟨h,g⟩
  have hq := MEM_Forall_indep_frag c b overloading_holSyntax.Bool ⟨h,g,builtin_closure.bool⟩
  rw [qtype] at hq
  refine rest_def (d := FalseDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt c b _ _ ⟨h,def_key (t := FalseDef) (by simp [mk_bool_ctxt]),
      by simp [mlit]; decide,by simp [mlit]; decide⟩
  · intro s e y m
    simp [FalseDef,FAp,objForall,p,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
  · intro s e k t m
    simp only [FalseDef,FAp,objForall,p,allCInsts,List.mem_append,List.not_mem_nil,or_false] at m
    simp (config := { decide := true }) [builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    
    obtain ⟨rfl,rfl⟩ := m
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil]
      first | exact hq

/- HOL4: Theorem MEM_Not_indep_frag:
  !ctxt ctxt'.
  extends_init (ctxt ++ mk_bool_ctxt ctxt')
  ∧ ~NULL ctxt
  ⇒ («~», Fun Bool Bool) ∈ SND (indep_frag_upd (ctxt ++ mk_bool_ctxt ctxt') (HD (ctxt ++ mk_bool_ctxt ctxt')) (total_fragment (sigof (ctxt ++ mk_bool_ctxt ctxt')))) -/
theorem MEM_Not_indep_frag :
    ∀ (ctxt ctxt' : List update),
      let c := ctxt ++ overloading_holBoolSyntax.mk_bool_ctxt ctxt'
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt →
        (mlit "~", Fun overloading_holSyntax.Bool overloading_holSyntax.Bool) ∈ frag.2 := by
  intro c b
  dsimp only
  rintro ⟨h,g⟩
  have hi := MEM_Implies_indep_frag c b ⟨h,g⟩
  have hf := MEM_False_indep_frag c b ⟨h,g⟩
  refine rest_def (d := NotDef) h (old_mem g (by simp [mk_bool_ctxt])) (by simp [mlit]; decide) ?_ ?_ ?_
  · exact MEM_const_list_mk_bool_ctxt c b _ _ ⟨h,def_key (t := NotDef) (by simp [mk_bool_ctxt]),
      by simp [mlit]; decide,by simp [mlit]; decide⟩
  · intro s e y m
    simp [NotDef,objImplies,objFalse,p,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
  · intro s e k t m
    simp only [NotDef,objImplies,objFalse,p,allCInsts,List.mem_append,List.not_mem_nil,or_false] at m
    simp (config := { decide := true }) [builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil]
      first | exact hi | exact hf

/- HOL4: Theorem MEM_ONTO_indep_frag:
  !ctxt ctxt' a b.
  extends_init (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
  ∧ ~NULL ctxt
  ∧ a ∈ types_of_frag (indep_frag_upd (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
    (HD (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))
    (total_fragment (sigof (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))))
  ∧ b ∈ types_of_frag (indep_frag_upd (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
    (HD (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))
    (total_fragment (sigof (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))))
  ⇒ («ONTO», TYPE_SUBST [(b, Tyvar «B»);(a, Tyvar «A»)] (Fun (Fun (Tyvar «A») (Tyvar «B»)) Bool))
    ∈ SND (indep_frag_upd (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
      (HD (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))
      (total_fragment (sigof (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))))) -/
theorem MEM_ONTO_indep_frag :
    ∀ (ctxt ctxt' : List update) a b,
      let c := ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt (overloading_holAxiomsSyntax.mk_select_ctxt (overloading_holBoolSyntax.mk_bool_ctxt ctxt'))
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt ∧
      a ∈ types_of_frag frag ∧ b ∈ types_of_frag frag →
        (mlit "ONTO", TYPE_SUBST [(b, Tyvar (mlit "B")), (a, Tyvar (mlit "A"))]
          (Fun (Fun (Tyvar (mlit "A")) (Tyvar (mlit "B"))) overloading_holSyntax.Bool)) ∈ frag.2 := by
  intro c d a b
  dsimp only
  rintro ⟨h,g,ha,hb⟩
  let l := overloading_holAxiomsSyntax.mk_infinity_ctxt (overloading_holAxiomsSyntax.mk_select_ctxt [])
  have h' : extends_init (c ++ l ++ mk_bool_ctxt d) := by
    rw [List.append_assoc]; exact h
  have g' : ¬NULL (c ++ l) := by cases c <;> simp [l,overloading_holAxiomsSyntax.mk_infinity_ctxt,NULL]
  have qa := MEM_Exists_indep_frag (c ++ l) d a ⟨h',by rw [List.append_assoc]; exact ha,g'⟩
  have qb := MEM_Forall_indep_frag (c ++ l) d b ⟨h',g',by rw [List.append_assoc];exact hb⟩
  
  simp only [List.append_assoc] at qa qb
  rw [qtype] at qb
  have ef : typeof ExistsDef = typeof ForallDef := rfl
  rw [ef,qtype] at qa
  have ne : mlit "B" ≠ mlit "A" := by simp [mlit]; decide
  have eq (s : Subst) (e : TYPE_SUBST [(b,Tyvar (mlit "B")),(a,A)] (Fun (Fun A (Tyvar (mlit "B"))) overloading_holSyntax.Bool) =
      TYPE_SUBST s (Fun (Fun A (Tyvar (mlit "B"))) overloading_holSyntax.Bool)) :
      REV_ASSOCD A s A = a ∧ REV_ASSOCD (Tyvar (mlit "B")) s (Tyvar (mlit "B")) = b := by
    simp [substFun,Fun,TYPE_SUBST,MAP,REV_ASSOCD,A,ne] at e
    exact ⟨e.1.symm,e.2.symm⟩
  refine rest_def (d := (Abs overloading_holAxiomsSyntax.g (overloading_holAxiomsSyntax.FAy (overloading_holAxiomsSyntax.EXx (overloading_holAxiomsSyntax.y === Comb overloading_holAxiomsSyntax.g overloading_holAxiomsSyntax.x))))) h
    (old_mem g (by simp [overloading_holAxiomsSyntax.mk_infinity_ctxt])) (by simp [mlit]; decide)
    (MEM_const_list_mk_infinity_ctxt _ _ _ _ _ ⟨h,rest_ground h ha,rest_ground h hb,.inl rfl⟩) ?_ ?_
  · intro s e t m
    obtain ⟨u,v⟩ := eq s e
    simp [overloading_holAxiomsSyntax.y,overloading_holAxiomsSyntax.x,overloading_holAxiomsSyntax.g,overloading_holAxiomsSyntax.A,overloading_holAxiomsSyntax.B,equation,overloading_holSyntax.Equal,typeof,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
    simp only [A] at u
    have hm : t = Tyvar (mlit "A") ∨ t = Tyvar (mlit "B") := by grind
    rcases hm with rfl|rfl <;> simp only [TYPE_SUBST,u,v] <;> assumption
  · intro s e n t m
    obtain ⟨u,v⟩ := eq s e
    simp only [overloading_holAxiomsSyntax.FAy,overloading_holAxiomsSyntax.EXx,objExists,overloading_holAxiomsSyntax.y,overloading_holAxiomsSyntax.x,overloading_holAxiomsSyntax.g,overloading_holAxiomsSyntax.A,overloading_holAxiomsSyntax.B,objForall,equation,allCInsts.eq_1,allCInsts.eq_4,allCInsts.eq_5,eq_cs,List.mem_append,List.not_mem_nil,or_false] at m
    simp (config := { decide := true }) [allCInsts,builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    simp only [A,mlit] at u v
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil,u,v]
      first | exact qa | exact qb

/- HOL4: Theorem MEM_ONE_ONE_indep_frag:
  !ctxt ctxt' a b.
  extends_init (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
  ∧ ~NULL ctxt
  ∧ a ∈ types_of_frag (indep_frag_upd (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
    (HD (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))
    (total_fragment (sigof (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))))
  ∧ b ∈ types_of_frag (indep_frag_upd (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
    (HD (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))
    (total_fragment (sigof (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))))
  ⇒ («ONE_ONE», TYPE_SUBST [(b, Tyvar «B»);(a, Tyvar «A»)] (Fun (Fun (Tyvar «A») (Tyvar «B»)) Bool))
    ∈ SND (indep_frag_upd (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))
      (HD (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt'))))
      (total_fragment (sigof (ctxt ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt ctxt')))))) -/
theorem MEM_ONE_ONE_indep_frag :
    ∀ (ctxt ctxt' : List update) a b,
      let c := ctxt ++ overloading_holAxiomsSyntax.mk_infinity_ctxt (overloading_holAxiomsSyntax.mk_select_ctxt (overloading_holBoolSyntax.mk_bool_ctxt ctxt'))
      let frag := indep_frag_upd c (HD c) (total_fragment (ctxt_sigof c))
      extends_init c ∧ ¬NULL ctxt ∧
      a ∈ types_of_frag frag ∧ b ∈ types_of_frag frag →
        (mlit "ONE_ONE", TYPE_SUBST [(b, Tyvar (mlit "B")), (a, Tyvar (mlit "A"))]
          (Fun (Fun (Tyvar (mlit "A")) (Tyvar (mlit "B"))) overloading_holSyntax.Bool)) ∈ frag.2 := by
  intro c d a b
  dsimp only
  rintro ⟨h,g,ha,hb⟩
  let l := overloading_holAxiomsSyntax.mk_infinity_ctxt (overloading_holAxiomsSyntax.mk_select_ctxt [])
  have h' : extends_init (c ++ l ++ mk_bool_ctxt d) := by
    rw [List.append_assoc]; exact h
  have g' : ¬NULL (c ++ l) := by cases c <;> simp [l,overloading_holAxiomsSyntax.mk_infinity_ctxt,NULL]
  have qa := MEM_Forall_indep_frag (c ++ l) d a ⟨h',g',by rw [List.append_assoc];exact ha⟩
  have qb := MEM_Forall_indep_frag (c ++ l) d b ⟨h',g',by rw [List.append_assoc];exact hb⟩
  have hi := MEM_Implies_indep_frag (c ++ l) d ⟨h',g'⟩
  simp only [List.append_assoc] at hi
  simp only [List.append_assoc] at qa qb
  rw [qtype] at qb
  rw [qtype] at qa
  have ne : mlit "B" ≠ mlit "A" := by simp [mlit]; decide
  have eq (s : Subst) (e : TYPE_SUBST [(b,Tyvar (mlit "B")),(a,A)] (Fun (Fun A (Tyvar (mlit "B"))) overloading_holSyntax.Bool) =
      TYPE_SUBST s (Fun (Fun A (Tyvar (mlit "B"))) overloading_holSyntax.Bool)) :
      REV_ASSOCD A s A = a ∧ REV_ASSOCD (Tyvar (mlit "B")) s (Tyvar (mlit "B")) = b := by
    simp [substFun,Fun,TYPE_SUBST,MAP,REV_ASSOCD,A,ne] at e
    exact ⟨e.1.symm,e.2.symm⟩
  refine rest_def (d := (Abs overloading_holAxiomsSyntax.g (overloading_holAxiomsSyntax.FAx1 (overloading_holAxiomsSyntax.FAx2 (objImplies (Comb overloading_holAxiomsSyntax.g overloading_holAxiomsSyntax.x1 === Comb overloading_holAxiomsSyntax.g overloading_holAxiomsSyntax.x2) (overloading_holAxiomsSyntax.x1 === overloading_holAxiomsSyntax.x2)))))) h
    (old_mem g (by simp [overloading_holAxiomsSyntax.mk_infinity_ctxt])) (by simp [mlit]; decide)
    (MEM_const_list_mk_infinity_ctxt _ _ _ _ _ ⟨h,rest_ground h ha,rest_ground h hb,.inr rfl⟩) ?_ ?_
  · intro s e t m
    obtain ⟨u,v⟩ := eq s e
    simp [overloading_holAxiomsSyntax.x1,overloading_holAxiomsSyntax.x2,overloading_holAxiomsSyntax.g,overloading_holAxiomsSyntax.A,overloading_holAxiomsSyntax.B,equation,overloading_holSyntax.Equal,typeof,codomain,allTypes,allTypes',Fun,overloading_holSyntax.Bool] at m
    simp only [A] at u
    have hm : t = Tyvar (mlit "A") ∨ t = Tyvar (mlit "B") := by grind
    rcases hm with rfl|rfl <;> simp only [TYPE_SUBST,u,v] <;> assumption
  · intro s e n t m
    obtain ⟨u,v⟩ := eq s e
    simp only [overloading_holAxiomsSyntax.FAx1,overloading_holAxiomsSyntax.FAx2,objImplies,overloading_holAxiomsSyntax.x1,overloading_holAxiomsSyntax.x2,overloading_holAxiomsSyntax.g,overloading_holAxiomsSyntax.A,overloading_holAxiomsSyntax.B,objForall,equation,allCInsts.eq_1,allCInsts.eq_4,allCInsts.eq_5,eq_cs,List.mem_append,List.not_mem_nil,or_false] at m
    simp (config := { decide := true }) [allCInsts,builtin_const,init_ctxt,FILTER,mlit,Fun,overloading_holSyntax.Bool] at m
    simp only [A,mlit] at u v
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      try simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil,u]
      first | exact qa | exact qb | subst t; simp only [TYPE_SUBST,MAP,List.map_cons,List.map_nil]; exact hi

/- HOL4: Theorem indep_frag_upd_fleq_le:
  extends_init ctxt ∧
  (∀tm. HD ctxt ≠ NewAxiom tm)
  ⇒
  fleq (indep_frag_upd ctxt (HD ctxt) (total_fragment (sigof ctxt)),Δ,Γ)
       (total_fragment (sigof ctxt),
        type_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ,
        UNCURRY (term_interpretation_ext_of ind (HD ctxt) (TL ctxt) Δ Γ)) -/
theorem indep_frag_upd_fleq_le (ctxt : List update) (ind : U) (Δ : Delta U) (Γ : valuation U) :
    extends_init ctxt ∧ (∀ tm, HD ctxt ≠ NewAxiom tm) →
      fleq (indep_frag_upd ctxt (HD ctxt) (total_fragment (ctxt_sigof ctxt)), Δ, Γ)
        (total_fragment (ctxt_sigof ctxt),
         type_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ,
         UNCURRY (term_interpretation_ext_of mem ind (HD ctxt) (TL ctxt) Δ Γ)) := by
  rintro ⟨h,g⟩
  cases ctxt with
  | nil => exact (extends_init_NOT_NULL _ h trivial).elim
  | cons u c =>
    have k := interpret_keep mem ind u c Δ Γ h g
    exact ⟨fun _ m => m.1,fun _ m => m.1,fun n t m => (k.1 n t m).symm,fun t m => (k.2 t m).symm⟩

/- HOL4: Theorem total_fragment_mono_term:
  FST sig ⊑ FST sig' ∧ SND sig ⊑ SND sig' ⇒
  SND(total_fragment sig) ⊆ SND(total_fragment sig') -/
theorem total_fragment_mono_term (sg sg' : sig) :
    SUBMAP sg.1 sg'.1 ∧ SUBMAP sg.2 sg'.2 →
      SUBSET (total_fragment sg).2 (total_fragment sg').2 := by
  rintro ⟨ht,hc⟩ ⟨n,t⟩ h
  exact ⟨⟨⟨h.1.1.1,type_ok_extend _ _ _ ⟨ht,h.1.1.2⟩⟩,
    term_ok_extend _ _ _ _ _ ⟨ht,hc,h.1.2⟩⟩,h.2⟩

/- HOL4: Theorem total_fragment_mono_ty:
  FST sig ⊑ FST sig' ⇒
  FST(total_fragment sig) ⊆ FST(total_fragment sig') -/
theorem total_fragment_mono_ty (sg sg' : sig) :
    SUBMAP sg.1 sg'.1 → SUBSET (total_fragment sg).1 (total_fragment sg').1 := by
  exact fun ht _ h => ⟨⟨h.1.1,type_ok_extend _ _ _ ⟨ht,h.1.2⟩⟩,h.2⟩

/- HOL4: Theorem builtin_closure_nonbuiltin:
  ty ∈ nonbuiltin_types ∧ ty ∈ builtin_closure frag ⇒
  ty ∈ frag -/
theorem builtin_closure_nonbuiltin (ty : type) (frag : HOL.set type) :
    ty ∈ nonbuiltin_types ∧ builtin_closure frag ty → ty ∈ frag := by
  rintro ⟨h,g⟩
  cases g with
  | inj e => exact e
  | bool => exact (h (Or.inr ⟨rfl,rfl⟩)).elim
  | fn => exact (h (Or.inl ⟨rfl,rfl⟩)).elim

/- HOL4: Theorem builtin_closure_SUBS:
  ty ∈ frag ⇒ ty ∈ builtin_closure frag -/
theorem builtin_closure_SUBS (ty : type) (frag : HOL.set type) :
    ty ∈ frag → builtin_closure frag ty := by
  exact builtin_closure.inj

end holModelConservativity

namespace Aux.M14PartB
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension holModelConservativity overloading_holBool overloading_holAxiomsSyntax
open overloading_holBoolSyntax hiding x P A
variable {U : Type} [Nonempty U] {mem : U → U → Prop}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
abbrev D (m : U → U → Prop) (d : Delta U) := ext_type_frag_builtins0 m d
abbrev G (m : U → U → Prop) (d : Delta U) (z : valuation U) := ext_term_frag_builtins0 m (D m d) z
abbrev satAx (m : U → U → Prop) (S : sig) (d : Delta U) (z : valuation U) (t : term) :=
  satisfies_t m S (D m d) (G m d z) ([],t)
abbrev Bty := overloading_holSyntax.Bool
theorem ev_iff {α : Type} {P : α → Prop} {l : List α} : EVERY P l ↔ ∀ a ∈ l, P a := by
  induction l <;> simp_all [EVERY]

theorem lift_proof {c b : List update} {l : List term} {t : term}
    (e : «extends» c b) (th : theory_ok (thyof c))
    (h : proves (thyof b,l) t) (hs : is_set_theory mem)
    {d : Delta U} {z : valuation U}
    (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) d z)
    (old : ∀ q, MEM q (axiom_list b) → satAx mem (ctxt_sigof c) d z q) :
    satisfies_t mem (ctxt_sigof c) (D mem d) (G mem d z) (l,t) := by
  obtain ⟨hc,ht,ha⟩ := extends_sub _ _ e
  have th' : theory_ok (ctxt_sigof c,ctxt_axsof b) :=
    ⟨th.1,fun p hp => th.2.1 p (ha p hp),th.2.2⟩
  have pr := proves_theory_mono _ _ h _ _ _ _ _ l ⟨rfl,ht,hc,th'⟩
  exact (overloading_holSoundness.proves_sound mem hs _ _ pr).2.2.2.2 d z ⟨fi,old⟩

omit [Nonempty U] in
theorem upd_vals (l : List (mlstring × term)) (v z : valuation U) (key : CI) :
    misc.UPDATE_LIST v (MAP (fun q => ((q.1,typeof q.2),z (q.1,typeof q.2))) (REVERSE l)) key =
    if key ∈ MAP (fun q => (q.1,typeof q.2)) l then z key else v key := by
  induction l with
  | nil => simp [misc.UPDATE_LIST,MAP,REVERSE,FOLDL]
  | cons a l ih =>
    simp only [misc.UPDATE_LIST,MAP,REVERSE,FOLDL,List.reverse_cons,List.map_append,List.foldl_append,
      List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,C,UNCURRY,UPDATE,List.mem_cons] at *
    split <;> grind

open overloading_holSemanticsExtra
theorem gr_inst {S : sig} {s : SigmaTy} (ng : ∀ x, tyvars (s x) = [])
    (ok : ∀ x, type_ok (tysof S) (s x)) {t : type} (ht : type_ok (tysof S) t) :
    TYPE_SUBSTf s t ∈ ground_types S :=
  ⟨ground_TYPE_SUBSTf _ _ ng,type_ok_TYPE_SUBSTf _ _ _ ⟨ht,ok⟩⟩

theorem sem_eq {S : sig} {d : Delta U} {z v : valuation U} {s : SigmaTy}
    (hs : is_set_theory mem) (std : is_std_sig S)
    (fi : is_frag_interpretation mem (total_fragment S) d z)
    (ng : ∀ x, tyvars (s x) = []) (ok : ∀ x, type_ok (tysof S) (s x))
    (hv : valuates_frag mem (total_fragment S) d v s)
    {a b : term} (h : term_ok S (equation a b)) :
    termsem_ext0 mem d z v s (equation a b) =
    boolean mem (termsem_ext0 mem d z v s a = termsem_ext0 mem d z v s b) := by
  obtain ⟨ha,hb,_⟩ := (term_ok_equation _ _ _ std).mp h
  exact termsem_ext_equation mem s hs S _ _ _ _ _ _
    ⟨total_fragment_is_fragment _,fi,hv,terms_of_frag_uninst_term_ok _ _ _ ⟨ha,ng,ok⟩,
      terms_of_frag_uninst_term_ok _ _ _ ⟨hb,ng,ok⟩,h⟩

-- Interpret the simultaneous substitution by assigning each variable its constant witness.
theorem spec_sat {c b : List update} {l : List (mlstring × term)} {p : term} {o : Prop}
    (e : «extends» c b) (eb : extends_init b) (ec : extends_init c)
    (m : ConstSpec o l p ∈ c) (up : updates (ConstSpec o l p) b)
    (hs : is_set_theory mem) {d : Delta U} {z : valuation U}
    (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) d z)
    (hw : models_ConstSpec_witnesses mem d z c)
    (old : ∀ q, MEM q (axiom_list b) → satAx mem (ctxt_sigof c) d z q) :
    satAx mem (ctxt_sigof c) d z (VSUBST (MAP (fun q => (Const q.1 (typeof q.2),Var q.1 (typeof q.2))) l) p) := by
  cases up with
  | new_specification pr hall _ cs =>
    intro s ng ok _ _ v hv _ _ _
    have th := extends_theory_ok _ _ ec init_theory_ok
    have st : is_std_sig (ctxt_sigof c) := th.2.2
    have hv' := (valuates_frag_builtins mem _ _ _ _).mp hv
    let Z : valuation U := fun k => G mem d z (k.1,TYPE_SUBSTf s k.2)
    let w : valuation U := fun k => if k ∈ MAP (fun q => (q.1,typeof q.2)) l then Z k else v k
    have inst (n : mlstring) (t : term) (k : (n,t) ∈ l) :
        (n,TYPE_SUBSTf s (typeof t)) ∈ (total_fragment (ctxt_sigof c)).2 := by
      have ot := (extends_update_ok_ConstSpec _ _ _ _ _ _ ⟨(extends_init_NIL_orth_ctxt _ ec).1,m,k⟩).2
      have gt := gr_inst (S := ctxt_sigof c) ng ok ot
      by_cases ho : o
      · rw [constspec_ok,if_pos ho] at cs
        obtain ⟨a,ma,⟨r,hr⟩,_,nr⟩ := cs.2.2 _ _ k
        refine ⟨ground_const_mem ec ((mem_flat_map _ _ _).mpr ⟨NewConst n a,?_,.head _⟩) ?_ gt,
          fun h => nr (.inl h.1)⟩
        · exact show NewConst n a ∈ c from by
            obtain ⟨l',hl⟩ := extends_IS_SUFFIX _ _ e
            rw [hl]; exact List.mem_append_right _ ma
        · rw [TYPE_SUBSTf_eq_TYPE_SUBST,hr]; exact ⟨_,TYPE_SUBST_compose _ _ _⟩
      · rw [constspec_ok,if_neg ho] at cs
        refine ⟨ground_const_mem ec ((mem_flat_map _ _ _).mpr ⟨_,m,?_⟩)
          (TYPE_SUBSTf_TYPE_SUBST _ _) gt,?_⟩
        · rw [consts_of_upd,if_neg ho]; exact List.mem_map_of_mem k
        · intro h
          apply cs.2 n (List.mem_map_of_mem k)
          rw [h.1]
          change (FLOOKUP (ctxt_tmsof b) (mlit "=")).isSome = Bool.true
          rw [(extends_init_ctxt_is_std_sig _ eb).2.2]; rfl
    have vw : valuates_frag mem (total_fragment (ctxt_sigof c)) d w s := by
      intro n a ha
      unfold w
      split
      next h =>
        obtain ⟨⟨n',t⟩,k,eq⟩ := List.mem_map.mp h
        cases eq
        have gi := inst _ _ k
        change mem (ext_term_frag_builtins0 _ _ _ _) _
        rw [ext_term_frag_builtins0,if_neg gi.2]
        exact fi.2 _ _ gi
      exact hv' n a ha
    have ht := (proves_term_ok _ _ pr).2
    rw [EVERY] at ht
    have wt := term_ok_welltyped _ _ ht.1.1
    let il := MAP (fun q : mlstring × term => (Const q.1 (typeof q.2),Var q.1 (typeof q.2))) l
    have vs := termsem_VSUBST mem p il ⟨wt,by
      intro a b h
      obtain ⟨⟨n,t⟩,_,eq⟩ := List.mem_map.mp h
      cases eq; exact ⟨_,_,rfl,.const⟩⟩ (D mem d) (G mem d z) v s
    change termsem mem (D mem d) (G mem d z) v s (VSUBST il p) = _
    rw [vs]
    have we : misc.UPDATE_LIST v (MAP (fun q : term × term => (dest_var q.2,termsem mem (D mem d) (G mem d z) v s q.1)) (REVERSE il)) = w := by
      funext key
      simp only [il,REVERSE,MAP,← List.map_reverse,List.map_map,Function.comp_def,dest_var,termsem,termsem0]
      exact upd_vals l v Z key
    rw [we]
    obtain ⟨hc,hy,_⟩ := extends_sub _ _ e
    have ot {t} (h : term_ok (ctxt_sigof b) t) := term_ok_extend _ _ _ _ _ ⟨hy,hc,h⟩
    have gb : TYPE_SUBSTf s Bty ∈ ground_types (ctxt_sigof c) := gr_inst (S := ctxt_sigof c) ng ok (ground_bool st).2
    refine lift_proof e th pr hs fi old s ng ok ?_ ⟨_,ht.1.2,gb⟩ w
      ((valuates_frag_builtins mem _ _ _ _).mpr vw)
      (terms_of_frag_uninst_term_ok _ _ _ ⟨ot ht.1.1,ng,ok⟩) ?_ ?_
    · exact ev_iff.mpr fun a ha => ⟨_,(ev_iff.mp ht.2 a ha).2,gb⟩
    · exact ev_iff.mpr fun a ha => terms_of_frag_uninst_term_ok _ _ _ ⟨ot (ev_iff.mp ht.2 a ha).1,ng,ok⟩
    apply ev_iff.mpr
    intro a ha
    have oa := ot (ev_iff.mp ht.2 a ha).1
    obtain ⟨⟨n,t⟩,k,rfl⟩ := List.mem_map.mp ha
    change termsem_ext0 mem d z w s (equation (Var n (typeof t)) t) = _
    rw [sem_eq hs st fi ng ok vw oa,boolean_eq_true mem hs]
    have gi := inst _ _ k
    have kt : (n,typeof t) ∈ MAP (fun q => (q.1,typeof q.2)) l := List.mem_map_of_mem k
    change w (n,typeof t) = _
    simp only [w,if_pos kt,Z,G,ext_term_frag_builtins0,if_neg gi.2]
    obtain ⟨cl,tv⟩ := ev_iff.mp hall t (List.mem_map_of_mem k)
    have wt' := term_ok_welltyped _ _ ((term_ok_equation _ _ _ st).mp oa).2.1
    have eq := TYPE_SUBSTf_eq_TYPE_SUBST (typeof t) s
    have eq' := eq.trans (TYPE_SUBST_eq_TYPE_SUBSTf _ _)
    rw [eq] at gi
    rw [eq,hw _ _ _ _ _ _ _ m k rfl gi.1 gi.2]
    exact (termsem_subst mem _ _ _ _ s t ⟨wt',fun x hx =>
      ((TYPE_SUBSTf_eq_TYPE_SUBSTf _ _ _).mp eq' x (tv x hx)).symm⟩).trans
      (termsem_frees mem s _ _ _ _ _ ⟨wt',fun n a h => (cl n a h).elim⟩)


abbrev dExt (m : U → U → Prop) (i : U) (c : List update) (d : Delta U) (z : valuation U) :=
  type_interpretation_ext_of m i (HD c) (TL c) d z
abbrev zExt (m : U → U → Prop) (i : U) (c : List update) (d : Delta U) (z : valuation U) :=
  UNCURRY (term_interpretation_ext_of m i (HD c) (TL c) d z)
-- Restrict the substitution to the variables of the old formula, then transfer its valuation.
theorem sat_old {c : List update} {i : U} {d : Delta U} {z v : valuation U} {t : term} {s : SigmaTy}
    (hs : is_set_theory mem) (e : extends_init c) (na : ∀ q, HD c ≠ NewAxiom q)
    (th : theory_ok (thyof (TL c))) (hm : models mem d z (thyof (TL c)))
    (m : t ∈ axiom_list (TL c)) (ng : ∀ x, tyvars (s x) = [])
    (hv : valuates_frag mem (total_fragment (ctxt_sigof c)) (dExt mem i c d z) v s)
    (tm : t ∈ terms_of_frag_uninst (restFrag c) s) :
    termsem_ext0 mem (dExt mem i c d z) (zExt mem i c d z) v s t = setSpec.true mem := by
  have sf := indep_frag_upd_is_frag' c () e
  have fl := indep_frag_upd_fleq_le mem c i d z ⟨e,na⟩
  have sub := indep_frag_upd_frag_reduce_TL c e
  have fi := is_frag_interpretation_mono mem _ _ _ _ ⟨hm.1,sub⟩
  have ok (x) (hx : x ∈ tvars t) : type_ok (ctxt_tysof (TL c)) (s x) := by
    obtain ⟨y,hy,hx⟩ := (mem_flat_map _ _ _).mp ((tvars_tyvars_allTypes_eq _ _).mp hx)
    have gt : TYPE_SUBSTf s y ∈ types_of_frag (total_fragment (ctxt_sigof (TL c))) :=
      builtin_closure_allTypes _ _ fun a ha => sub.1 _ (tm.2.1 _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem hy,ha⟩))
    have h := builtin_closure_total_fragment_type_ok _ _ ⟨th.2.2,gt⟩
    have eq := TYPE_SUBSTf_eq_TYPE_SUBST y s
    rw [eq] at h
    have aux := ((type_ok_TYPE_SUBST_eq _ _ _).mp h).2 x hx
    rw [TYPE_SUBST_eq_TYPE_SUBSTf,TYPE_SUBSTf,← (TYPE_SUBSTf_eq_TYPE_SUBSTf _ _ _).mp
      (eq.trans (TYPE_SUBST_eq_TYPE_SUBSTf _ _)) x hx] at aux
    exact aux
  let r := fun x => if x ∈ tvars t then s x else Bty
  have nr (x) : tyvars (r x) = [] := by
    unfold r; split; exact ng _; exact (ground_bool th.2.2).1
  have kr (x) : type_ok (ctxt_tysof (TL c)) (r x) := by
    unfold r; split; exact ok _ (by assumption); exact (ground_bool th.2.2).2
  have eq (x) (h : x ∈ tvars t) : s x = r x := (if_pos h).symm
  have tr := terms_of_frag_uninst_subst _ _ _ _ ⟨tm,eq⟩
  obtain ⟨w,hw⟩ := overloading_holExtension.exists_valuation mem _ _ _ r ⟨hs,hm.1,nr,kr⟩
  let v' : valuation U := fun k => if VFREE_IN (Var k.1 k.2) t then v k else w k
  have vf (x a) (h : VFREE_IN (Var x a) t) :
      mem (v (x,a)) (D mem d (TYPE_SUBSTf s a)) := by
    have ht := TYPE_SUBSTf_in_types_of_frag_I _ _ _ _ _ _ ⟨h,sf,tm⟩
    change mem _ (ext_type_frag_builtins mem d _)
    rw [fleq_type_interp_le mem _ _ _ _ _ _ _ _ ⟨fl,sf,ht⟩]
    exact hv _ _ (fleq_types_le _ _ _ _ fl _ ht)
  have hv' : valuates_frag mem (total_fragment (ctxt_sigof (TL c))) d v' r := by
    intro x a ha
    unfold v'
    split
    next h =>
      rw [← (TYPE_SUBSTf_eq_TYPE_SUBSTf a s r).mpr (fun y hy => eq y (by
        exact subterm_tvars_mono _ _ _ ⟨VFREE_IN_subterm _ _ h,by simpa [tvars] using hy⟩))]
      exact vf _ _ h
    exact hw _ _ ha
  have hd := (th.2.1 t m).2
  have gt := gr_inst (S := ctxt_sigof (TL c)) nr kr (ground_bool th.2.2).2
  exact (fleq_term_interp_le mem _ _ _ _ _ _ _ _ _ _ ⟨fl,sf,tm,hs,fi,vf⟩).symm.trans
    ((termsem_subst mem _ _ _ _ _ _ ⟨tm.2.2,eq⟩).trans
    ((termsem_frees mem r _ _ t v v' ⟨tm.2.2,fun x a h => (if_pos h).symm⟩).trans
    (hm.2 t m r nr kr trivial ⟨_,hd,gt⟩ v' ((valuates_frag_builtins mem _ _ _ _).mpr hv')
       ⟨fun x hx => sub.2 _ (tr.1 x hx),fun x hx => sub.1 _ (tr.2.1 x hx),tm.2.2⟩ trivial trivial)))

theorem sf_fun (s : SigmaTy) (a b : type) :
    TYPE_SUBSTf s (Fun a b) = Fun (TYPE_SUBSTf s a) (TYPE_SUBSTf s b) := by
  simp only [Fun,TYPE_SUBSTf,List.map_cons,List.map_nil]
theorem sf_bool (s : SigmaTy) : TYPE_SUBSTf s Bty = Bty := by
  simp only [Bty,overloading_holSyntax.Bool,TYPE_SUBSTf,List.map_nil]
theorem dfun (d : Delta U) (a b : type) : D mem d (Fun a b) = funspace mem (D mem d a) (D mem d b) :=
  ext_type_frag_builtins_Fun _ _ _ _
theorem dbool (d : Delta U) : D mem d Bty = two mem := ext_type_frag_builtins_Bool _ _
theorem frag_var {c : List update} {s : SigmaTy} {n : mlstring} {a : type} (e : extends_init c)
    (k : TYPE_SUBSTf s a ∈ types_of_frag (restFrag c)) :
    Var n a ∈ terms_of_frag_uninst (restFrag c) s := by
  refine ⟨?_,?_,⟨_,.var⟩⟩
  · rintro _ ⟨⟨_,_,h⟩,_⟩; exact h.elim
  intro y hy
  exact indep_frag_allTypes_types_of_frag _ _ _ ⟨e,k⟩ _ (by
    obtain ⟨_,hh,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    rw [allTypes] at hx
    have gen {b : type} (hb : x ∈ allTypes' b) : y ∈ allTypes' (TYPE_SUBSTf s b) := by
      have u := builtin_closure_allTypes b (LIST_TO_SET (allTypes' b)) (fun _ m => m)
      generalize he : LIST_TO_SET (allTypes' b) = f at u
      have hn : SUBSET f nonbuiltin_types := by rw [←he]; exact fun z m => in_types_nb b z m
      clear he
      induction u with
      | inj m => rw [nonbuiltin_types_allTypes _ (hn _ m)] at hb; rwa [List.mem_singleton.mp hb] at h
      | bool => simp [allTypes',overloading_holSyntax.Bool,mlit] at hb
      | fn _ _ i j => rw [all_fn] at hb; rw [sf_fun,all_fn]; exact List.mem_append.mpr ((List.mem_append.mp hb).imp i j)
    exact gen hx)
theorem frag_const {c : List update} {s : SigmaTy} {n : mlstring} {a : type} (e : extends_init c)
    (k : (n,TYPE_SUBSTf s a) ∈ (restFrag c).2) :
    Const n a ∈ terms_of_frag_uninst (restFrag c) s := by
  refine ⟨?_,?_,⟨_,.const⟩⟩
  · rintro _ ⟨⟨q,rfl,h⟩,_⟩
    change q = (n,a) at h; subst q; exact k
  rw [allTypes]
  have h := (indep_frag_upd_is_frag' _ () e).2.2.2.2 _ _ k
  have v := (frag_var (s := s) (n := n) e h).2.1
  rw [allTypes] at v
  exact v

theorem frag_app {c : List update} {s : SigmaTy} {a b : term} (e : extends_init c)
    (ok : term_ok (ctxt_sigof c) (Comb a b))
    (ha : term_ok (ctxt_sigof c) a → a ∈ terms_of_frag_uninst (restFrag c) s)
    (hb : term_ok (ctxt_sigof c) b → b ∈ terms_of_frag_uninst (restFrag c) s) :
    Comb a b ∈ terms_of_frag_uninst (restFrag c) s := by
  rw [term_ok] at ok
  exact terms_of_frag_uninst_combI _ _ _ _ _ ⟨indep_frag_upd_is_frag' _ () e,ha ok.1,hb ok.2.1,ok.2.2⟩

theorem frag_eqn {c : List update} {s : SigmaTy} {a b : term} (e : extends_init c)
    (ok : term_ok (ctxt_sigof c) (equation a b))
    (ha : term_ok (ctxt_sigof c) a → a ∈ terms_of_frag_uninst (restFrag c) s)
    (hb : term_ok (ctxt_sigof c) b → b ∈ terms_of_frag_uninst (restFrag c) s) :
    equation a b ∈ terms_of_frag_uninst (restFrag c) s := by
  have h := (term_ok_equation _ _ _ (extends_init_ctxt_is_std_sig _ e)).mp ok
  exact (terms_of_frag_uninst_equation _ _ _ _ _
    ⟨indep_frag_upd_is_frag' _ () e,term_ok_welltyped _ _ ok⟩).mpr ⟨ha h.1,hb h.2.1⟩

theorem no_defs {c : List update} {n : mlstring} {t : type}
    (h : ∀ o l p d, ConstSpec o l p ∈ c → (n,d) ∈ l → False) :
    FILTER (fun l => [] ≠ l) (MAP (defn_matches n t) c) = [] := by
  have aux (u : update) (m : u ∈ c) : defn_matches n t u = [] := by
    cases u <;> try rfl
    rename_i o l p
    rw [defn_matches]
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨a,d⟩ k
    obtain ⟨hm,rfl,_⟩ := filter_src k
    exact h o l p d m hm
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l ml
  obtain ⟨k,ne⟩ := filter_src ml
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp k
  exact ne (aux _ m).symm

theorem map_single {α β : Type} {u : update} {c : List update}
    {f : update → List (mlstring × α)} {g : update → Option β} {k : mlstring} {b : β}
    (nd : ALL_DISTINCT (MAP Prod.fst (FLAT (MAP f c))))
    (m : u ∈ c) (hk : k ∈ MAP Prod.fst (f u)) (gu : g u = some b)
    (ok : ∀ v y, g v = some y → k ∈ MAP Prod.fst (f v)) : mapPartial g c = [b] := by
  rw [distinct_iff] at nd
  induction c with
  | nil => contradiction
  | cons v c ih =>
    simp only [MAP,List.map_cons,FLAT,List.map_append,List.nodup_append] at nd
    have key {w : update} (h : w ∈ c) (a : k ∈ MAP Prod.fst (f w)) :
        k ∈ List.map Prod.fst (FLAT (MAP f c)) := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp a
      exact List.mem_map_of_mem ((mem_flat_map f c _).mpr ⟨w,h,hp⟩)
    rcases List.mem_cons.mp m with rfl|m
    · rw [mapPartial,gu]
      have hn : mapPartial g c = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨w,hw,eq⟩ := partial_source hy
        exact nd.2.2 k hk k (key hw (ok w _ eq)) rfl
      simp [hn]
    · rw [mapPartial]
      cases h : g v with
      | none => exact ih nd.2.1 m
      | some y => exact (nd.2.2 k (ok _ _ h) k (key m hk) rfl).elim

theorem inst_result (s : SigmaTy) (a : type) :
    ∃ i l, instance_subst [(TYPE_SUBSTf s a,a)] [] [] = some (i,l) ∧ TYPE_SUBSTf s a = TYPE_SUBST i a := by
  have h := (instance_subst_completeness a _).mp (TYPE_SUBSTf_TYPE_SUBST a s)
  cases he : instance_subst [(TYPE_SUBSTf s a,a)] [] [] with
  | none => rw [he] at h; contradiction
  | some pair => exact ⟨_,_,rfl,instance_subst_soundness _ _ _ _ he⟩

abbrev NotKept (c : List update) (h : Prop) := ¬(h ∧ ∀ q, HD c ≠ NewAxiom q)
-- The defining predicate selects the carrier whenever the selected subset is inhabited.
theorem td_type {c : List update} {i : U} {d : Delta U} {z : valuation U} {n a r : mlstring}
    {p : term} (s : SigmaTy) (hs : is_set_theory mem) (e : extends_init c) (m : TypeDefn n p a r ∈ c)
    (gt : TYPE_SUBSTf s (absType n p) ∈ ground_types (ctxt_sigof c))
    (neg : NotKept c (TYPE_SUBSTf s (absType n p) ∈ (restFrag c).1))
    (v : valuation U) (cl : CLOSED p) :
    let d' := dExt mem i c d z
    let z' := zExt mem i c d z
    let test := termsem_ext0 mem d' z' v s p
    let base := D mem d' (TYPE_SUBSTf s (domain (typeof p)))
    let subty := sub mem base (fun x => apply mem test x = setSpec.true mem)
    inhabited mem subty → D mem d' (TYPE_SUBSTf s (absType n p)) = subty := by
  intro d' z' test base subty inh
  obtain ⟨he,ho⟩ := extends_init_NIL_orth_ctxt _ e
  have nb : TYPE_SUBSTf s (absType n p) ∈ nonbuiltin_types := by
    rw [absType,TYPE_SUBSTf]
    exact extends_init_TypeDefn_nonbuiltin_types _ _ _ _ _ _ ⟨e,m,by
      simpa [MAP,LENGTH,mlstring_sort] using LENGTH_mlstring_sort p⟩
  have mat : mapPartial (type_matches (TYPE_SUBSTf s (absType n p))) c = [(p,n,mlstring_sort (tvars p))] := by
    apply map_single ((extends_ALL_DISTINCT _ _ he).1 trivial) m (k := n) (.head _)
    · have k := TYPE_SUBSTf_TYPE_SUBST (absType n p) s
      rw [absType,TYPE_SUBSTf] at k ⊢
      rw [type_matches,if_pos ⟨rfl,k⟩]; rfl
    · intro u y h
      cases u <;> simp only [absType,TYPE_SUBSTf,type_matches] at h <;> try contradiction
      split at h
      next hn => rw [←hn.1]; exact .head _
      contradiction
  obtain ⟨j,l,hj,eq⟩ := inst_result s (absType n p)
  have alt := ext_eqs.1 mem i c _ d z ⟨hs,e,gt,nb,fun hc => extends_init_NOT_NULL c e (hc ▸ trivial)⟩
  rw [if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),if_neg (not_not.mpr ho),if_neg neg,mat] at alt
  simp only [show Tyapp n (MAP Tyvar (mlstring_sort (tvars p))) = absType n p from rfl,hj] at alt
  have agree := (TYPE_SUBSTf_eq_TYPE_SUBSTf _ _ _).mp (eq.trans (TYPE_SUBST_eq_TYPE_SUBSTf _ _))
  have er : TYPE_SUBST j (domain (typeof p)) = TYPE_SUBSTf s (domain (typeof p)) := by
    rw [TYPE_SUBST_eq_TYPE_SUBSTf]
    exact ((TYPE_SUBSTf_eq_TYPE_SUBSTf _ _ _).mpr fun x hx => agree x ((abs_vars _ _ _).mpr
      (extends_update_ok_TypeDefn'' _ _ _ _ _ _ ⟨he,extends_init_ctxt_is_std_sig _ e,m,hx⟩))).symm
  have wt := term_ok_welltyped _ _ (extends_update_ok_TypeDefn _ _ _ _ _ ⟨he,m⟩)
  have et : termsem_ext0 mem d' z' (empty_valuation mem) (fun x => REV_ASSOCD (Tyvar x) j (Tyvar x)) p = test :=
    (termsem_subst mem _ _ _ _ s p ⟨wt,fun x hx => (agree x ((abs_vars n p x).mpr hx)).symm⟩).trans
      (termsem_frees mem s _ _ p _ _ ⟨wt,fun x t h => (cl x t h).elim⟩)
  refine (ext_type_frag_builtins_nonbuiltin mem _ d' nb).trans (alt.trans ?_)
  rw [er]
  have eqt := congrArg (fun t => sub mem base (fun y => apply mem t y = setSpec.true mem)) et
  exact (if_pos (Eq.mpr (congrArg (fun b => ∃ x, mem x b) eqt) inh)).trans eqt

abbrev retractFn (m : U → U → Prop) (A : U) (x : U) := if m x A then x else SELECT (fun w => m w A)

theorem td_const {c : List update} {i : U} {d : Delta U} {z : valuation U} {n a r : mlstring}
    {p : term} (s : SigmaTy) (hs : is_set_theory mem) (e : extends_init c) (m : TypeDefn n p a r ∈ c)
    (ga : TYPE_SUBSTf s (absType n p) ∈ ground_types (ctxt_sigof c))
    (gr : TYPE_SUBSTf s (domain (typeof p)) ∈ ground_types (ctxt_sigof c))
    (nb : absType n p ∈ nonbuiltin_types)
    (neg : NotKept c (TYPE_SUBSTf s (absType n p) ∈ (restFrag c).1)) :
    let d' := dExt mem i c d z
    let z' := zExt mem i c d z
    let atp := absType n p
    let rt := domain (typeof p)
    let A₀ := D mem d' (TYPE_SUBSTf s atp)
    let R := D mem d' (TYPE_SUBSTf s rt)
    G mem d' z' (a,TYPE_SUBSTf s (Fun rt atp)) = abstract mem R A₀ (retractFn mem A₀) ∧
    G mem d' z' (r,TYPE_SUBSTf s (Fun atp rt)) = abstract mem A₀ R id := by
  intro d' z' atp rt A₀ R
  obtain ⟨he,ho⟩ := extends_init_NIL_orth_ctxt _ e
  have st := extends_init_ctxt_is_std_sig _ e
  have nd := (extends_ALL_DISTINCT _ _ he).2 trivial
  have ne := (td_names e m).2.2.2.2
  have src (x : mlstring) (t : type) (u : update) (y) (h : abs_or_rep_matches x t u = some y) :
      x ∈ MAP Prod.fst (consts_of_upd u) := by
    cases u <;> simp only [abs_or_rep_matches,abs_matches,rep_matches] at h <;> try contradiction
    simp [consts_of_upd,MAP]
    rename_i u p' b y'
    by_cases ha : x = b
    · exact Or.inl ha
    by_cases hr : x = y'
    · exact Or.inr hr
    simp [ha,hr] at h
  have core (x : mlstring) (t : type) (gt : TYPE_SUBSTf s t ∈ ground_types (ctxt_sigof c))
      (hk : x ∈ MAP Prod.fst (consts_of_upd (TypeDefn n p a r)))
      (k : (x,t) ∈ const_list c)
      (nn : (x,TYPE_SUBSTf s t) ∈ nonbuiltin_constinsts)
      (nh : NotKept c ((x,TYPE_SUBSTf s t) ∈ (restFrag c).2))
      (f : Prop) (ma : abs_or_rep_matches x (TYPE_SUBSTf s t) (TypeDefn n p a r) = some (f,x,atp,rt))
      (ef : (if f then Fun rt atp else Fun atp rt) = t)
      (ag : ∀ j, TYPE_SUBSTf s t = TYPE_SUBST j t →
        TYPE_SUBST j atp = TYPE_SUBSTf s atp ∧ TYPE_SUBST j rt = TYPE_SUBSTf s rt) :
      G mem d' z' (x,TYPE_SUBSTf s t) = if f then abstract mem R A₀ (retractFn mem A₀) else abstract mem A₀ R id := by
    have mat := map_single nd m hk ma (src _ _)
    have nf : FILTER (fun l => [] ≠ l) (MAP (defn_matches x (TYPE_SUBSTf s t)) c) = [] := by
      apply no_defs
      intro o l q b h mb
      cases spec_unique he h mb m hk (by intro y h; cases h)
    have gc := ground_const_mem e k (TYPE_SUBSTf_TYPE_SUBST t s) gt
    have alt := ext_eqs.2 mem i c _ _ d z ⟨hs,e,gc,nn,fun hc => extends_init_NOT_NULL c e (hc ▸ trivial)⟩
    rw [if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),if_neg (not_not.mpr ho),if_neg nh,nf] at alt
    obtain ⟨j,l,hj,eq⟩ := inst_result s t
    obtain ⟨ea,er⟩ := ag j eq
    simp only [mat,ef,hj,ea,er] at alt
    rw [G,ext_term_frag_builtins0,if_neg nn]
    exact alt
  have l := td_look e m
  have nh := fun h => rep_abs_indep_frag_upd_TYPE_SUBSTf c (HD c) s n p a r
    ⟨by cases c <;> first | contradiction | exact .head _,m,type_def_fun he m,nb,h⟩
  constructor
  · simpa only [if_true,if_false] using core a (Fun rt atp) (by rw [sf_fun]; exact ground_fn st gr ga) (.head _) (lookup_mem l.1)
      (extends_init_TypeDefn_nonbuiltin_constinsts _ _ _ _ _ _ ⟨e,m⟩).1
      (fun h => neg ⟨nh (.inl h.1),h.2⟩) True
      (by simp [abs_or_rep_matches,abs_matches,TYPE_SUBSTf_TYPE_SUBST,rt,atp])
      (if_pos trivial) (by intro j eq; simp only [Fun,TYPE_SUBST,TYPE_SUBSTf,MAP,List.map_cons,List.map_nil,
        type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at eq; exact ⟨eq.2.symm,eq.1.symm⟩)
  · simpa only [if_true,if_false] using core r (Fun atp rt) (by rw [sf_fun]; exact ground_fn st ga gr) (.tail _ (.head _)) (lookup_mem l.2.1)
      (extends_init_TypeDefn_nonbuiltin_constinsts _ _ _ _ _ _ ⟨e,m⟩).2
      (fun h => neg ⟨nh (.inr h.1),h.2⟩) False
      (by simp [abs_or_rep_matches,abs_matches,rep_matches,Ne.symm ne,TYPE_SUBSTf_TYPE_SUBST,rt,atp])
      (if_neg id) (by intro j eq; simp only [Fun,TYPE_SUBST,TYPE_SUBSTf,MAP,List.map_cons,List.map_nil,
        type.Tyapp.injEq,List.cons.injEq,true_and,and_true] at eq; exact ⟨eq.1.symm,eq.2.symm⟩)

theorem eval_mem {S : sig} {s : SigmaTy} {v z : valuation U} {d : Delta U}
    (hs : is_set_theory mem) (fi : is_frag_interpretation mem (total_fragment S) d z)
    (ng : ∀ x, tyvars (s x) = []) (ok : ∀ x, type_ok (tysof S) (s x))
    (hv : valuates_frag mem (total_fragment S) d v s)
    {t : term} (h : term_ok S t) :
    mem (termsem_ext0 mem d z v s t) (D mem d (TYPE_SUBSTf s (typeof t))) := by
  have hm := terms_of_frag_uninst_term_ok _ _ _ ⟨h,ng,ok⟩
  exact termsem_in_type_ext2 mem _ _ _ _ _ _ _ ⟨hs,total_fragment_is_fragment _,fi,hm,
    fun _ _ hx => hv _ _ (TYPE_SUBSTf_in_types_of_frag_I _ _ _ _ _ _ ⟨hx,total_fragment_is_fragment _,hm⟩)⟩

theorem retract_laws {X Y f : U} (hs : is_set_theory mem) (hy : inhabited mem Y)
    (eq : Y = sub mem X (fun x => apply mem f x = setSpec.true mem))
    (hf : mem f (funspace mem X (two mem))) :
    let a := abstract mem X Y (retractFn mem Y)
    let r := abstract mem Y X id
    (∀ y, mem y Y → apply mem a (apply mem r y) = y) ∧
    (∀ x, mem x X → apply mem f x = boolean mem (apply mem r (apply mem a x) = x)) := by
  intro a r
  have subY (x) : mem x Y ↔ mem x X ∧ apply mem f x = setSpec.true mem := by
    rw [eq,mem_sub mem hs]
  have rep (x) (h : mem x Y) : apply mem r x = x :=
    apply_abstract mem hs id _ _ _ ⟨h,((subY _).mp h).1⟩
  have norm (x) : mem (retractFn mem Y x) Y := by
    unfold retractFn; split; assumption; exact Classical.epsilon_spec hy
  have abs (x) (h : mem x X) : apply mem a x = retractFn mem Y x :=
    apply_abstract mem hs _ _ _ _ ⟨h,norm x⟩
  constructor
  · intro y h
    rw [rep _ h,abs _ ((subY _).mp h).1,retractFn,if_pos h]
  · intro x h
    rw [abs _ h,rep _ (norm x),boolean]
    split
    next k => exact ((subY _).mp (k ▸ norm x)).2
    next k =>
      exact ((mem_boolset mem hs _).mp (apply_in_rng mem hs _ _ _ _ ⟨h,hf⟩)).resolve_left
        (fun ht => k (if_pos ((subY _).mpr ⟨h,ht⟩)))

theorem ax_mem {u : update} {c : List update} {t : term} (m : u ∈ c) (k : t ∈ axioms_of_upd u) :
    t ∈ axiom_list c := (mem_flat_map _ _ _).mpr ⟨u,m,k⟩

-- Recompute the abstraction and representation maps together, or preserve both.
theorem td_sat {c b : List update} {i : U} {d : Delta U} {z : valuation U} {n a r : mlstring}
    {p t : term} (hs : is_set_theory mem) (e : extends_init c) (eb : «extends» c b)
    (m : TypeDefn n p a r ∈ c) (up : updates (TypeDefn n p a r) b)
    (tl : extends_init (TL c)) (hm : models mem d z (thyof (TL c)))
    (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) (dExt mem i c d z) (zExt mem i c d z))
    (old : ∀ q, MEM q (axiom_list b) → satAx mem (ctxt_sigof c) (dExt mem i c d z) (zExt mem i c d z) q)
    (k : t ∈ axioms_of_upd (TypeDefn n p a r)) :
    satAx mem (ctxt_sigof c) (dExt mem i c d z) (zExt mem i c d z) t := by
  intro s ng ok _ _ v hv _ _ _
  have hv' := (valuates_frag_builtins mem _ _ _ _).mp hv
  let d' := dExt mem i c d z
  let z' := zExt mem i c d z
  let atp := absType n p
  let rt := domain (typeof p)
  have th := extends_theory_ok _ _ e init_theory_ok
  have st := extends_init_ctxt_is_std_sig _ e
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have ot : term_ok (ctxt_sigof c) t := (th.2.1 t (ax_mem m k)).1
  have op := extends_update_ok_TypeDefn _ _ _ _ _ ⟨he,m⟩
  have nb : atp ∈ nonbuiltin_types := extends_init_TypeDefn_nonbuiltin_types _ _ _ _ _ _ ⟨e,m,by
    simpa [MAP,LENGTH,mlstring_sort] using LENGTH_mlstring_sort p⟩
  have ga : TYPE_SUBSTf s atp ∈ ground_types (ctxt_sigof c) := by
    apply gr_inst ng ok
    rw [show atp = Tyapp n (MAP Tyvar (mlstring_sort (tvars p))) from rfl,type_ok]
    refine ⟨?_,ev_iff.mpr ?_⟩
    · rw [lookup_eq,(td_look e m).2.2]
      simpa [MAP,LENGTH,mlstring_sort] using (LENGTH_mlstring_sort p).symm
    · intro y my; obtain ⟨_,_,rfl⟩ := List.mem_map.mp my; rw [type_ok]; trivial
  have gr := gr_inst (S := ctxt_sigof c) ng ok (extends_update_ok_TypeDefn' _ _ _ _ _ ⟨he,st,m⟩)
  change termsem_ext0 mem d' z' v s t = _
  by_cases neg : NotKept c (TYPE_SUBSTf s atp ∈ (restFrag c).1)
  · cases up with
    | @new_type_definition _ _ w _ _ _ pr cl _ _ _ _ =>
      have pr' := lift_proof eb th pr hs fi old
      have hw := (proves_term_ok _ _ pr).2
      rw [EVERY] at hw
      obtain ⟨hc,hy,_⟩ := extends_sub _ _ eb
      have oc := term_ok_extend _ _ _ _ _ ⟨hy,hc,hw.1.1⟩
      have truth := pr' s ng ok trivial ⟨_,hw.1.2,gr_inst (S := ctxt_sigof c) ng ok (ground_bool st).2⟩ v hv
        (terms_of_frag_uninst_term_ok _ _ _ ⟨oc,ng,ok⟩) trivial trivial
      rw [term_ok] at oc
      have ep : typeof p = Fun rt Bty ∧ typeof w = rt := by
        cases hw.1.2 with
        | comb hp hw => simp only [rt,has_type_eq hp,has_type_eq hw]; exact ⟨rfl,rfl⟩
      have mw := eval_mem hs fi ng ok hv' oc.2.1
      rw [ep.2] at mw
      have mp := eval_mem hs fi ng ok hv' op
      rw [ep.1,sf_fun,sf_bool,dfun,dbool] at mp
      have subty := td_type (i := i) (d := d) (z := z) s hs e m ga neg v cl
        ⟨_,(mem_sub mem hs _ _ _).mpr ⟨mw,by
          change termsem0 _ _ _ _ _ (Comb p w) = _ at truth
          rw [termsem0] at truth; exact truth⟩⟩
      have inh := inhabited_ext mem _ _ d' hs ⟨ground_types_builtin_closure _ _ ga,fun _ h => h.2,fi.1⟩
      obtain ⟨ha,hr⟩ := td_const (i := i) (d := d) (z := z) s hs e m ga gr nb neg
      obtain ⟨l₁,l₂⟩ := retract_laws hs inh subty mp
      simp only [axioms_of_upd,axexts_of_upd,conexts_of_upd,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl
      · rw [sem_eq hs st fi ng ok hv' ot,boolean_eq_true mem hs]
        simp only [termsem_ext0,termsem0]
        simp only [G,D,absType] at ha hr
        rw [ha,hr]
        exact l₁ _ (hv' _ _ (ground_types_builtin_closure _ _ ga))
      · rw [sem_eq hs st fi ng ok hv' ot,boolean_eq_true mem hs,
          sem_eq hs st fi ng ok hv' ((term_ok_equation _ _ _ st).mp ot).2.1]
        simp only [termsem_ext0,termsem0]
        simp only [G,D,absType] at ha hr
        rw [ha,hr]
        exact l₂ _ (hv' _ _ (ground_types_builtin_closure _ _ gr))
  · obtain ⟨ka,na⟩ := Classical.byContradiction neg
    have mt : TypeDefn n p a r ∈ TL c := by
      cases c with
      | nil => contradiction
      | cons u c =>
        rcases List.mem_cons.mp m with rfl|m
        · exact (ka.2 ⟨MAP (fun x => (s x,Tyvar x)) (tyvars atp),Sum.inl atp,.head _,by
            rw [show LR_TYPE_SUBST _ (.inl _) = Sum.inl (TYPE_SUBST _ _) from rfl,
              ←TYPE_SUBSTf_eq_TYPE_SUBST atp s]; exact .refl _⟩).elim
        exact m
    have mh : HD c ∈ c := by cases c <;> first | contradiction | exact .head _
    obtain ⟨aa,rr⟩ := rep_abs_indep_frag_upd'_TYPE_SUBSTf _ _ _ _ _ _ _ ⟨mh,m,e,nb,ka⟩
    have sf := indep_frag_upd_is_frag' c () e
    have kr := sf.2.2.2.2 _ _ rr
    rw [sf_fun] at kr
    have fr : TYPE_SUBSTf s rt ∈ types_of_frag (restFrag c) := by
      cases kr with
      | inj h => exact (h.1.2 (.inl ⟨rfl,rfl⟩)).elim
      | fn _ h => exact h
    have pred : p ∈ terms_of_frag_uninst (restFrag c) s := by
      have pt : p ∈ terms_of_frag_uninst (total_fragment (ctxt_sigof (TL c))) s := by
        have close (x) (hx : x ∈ tvars p) : type_ok (ctxt_tysof (TL c)) (s x) := by
          have ht := ((indep_frag_upd_frag_reduce_TL _ e).1 _ ka).1.2
          have eq := TYPE_SUBSTf_eq_TYPE_SUBST atp s
          rw [eq] at ht
          have aux := ((type_ok_TYPE_SUBST_eq _ _ _).mp ht).2 x ((abs_vars n p x).mpr hx)
          rw [TYPE_SUBST_eq_TYPE_SUBSTf,TYPE_SUBSTf,← (TYPE_SUBSTf_eq_TYPE_SUBSTf _ _ _).mp
            (eq.trans (TYPE_SUBST_eq_TYPE_SUBSTf _ _)) x ((abs_vars n p x).mpr hx)] at aux
          exact aux
        have std := extends_init_ctxt_is_std_sig _ tl
        let s' := fun x => if x ∈ tvars p then s x else Bty
        refine terms_of_frag_uninst_subst p _ s' s ⟨terms_of_frag_uninst_term_ok _ _ _
          ⟨extends_update_ok_TypeDefn _ _ _ _ _ ⟨(extends_init_NIL_orth_ctxt _ tl).1,mt⟩,?_,?_⟩,
          fun _ h => if_pos h⟩
        · intro x; unfold s'; split; exact ng _; exact (ground_bool std).1
        · intro x; unfold s'; split; exact close _ (by assumption); exact (ground_bool std).2
      cases c with
      | nil => contradiction
      | cons u c =>
        exact terms_of_frag_uninst_TypeDefn_indep_frag_upd _ _ _ _ _ _ s rt atp
          ⟨e,mt,rr.1.1,rr,rfl,rfl,pt,ng,ok⟩
    apply sat_old hs e na (extends_theory_ok _ _ tl init_theory_ok) hm (ax_mem mt k) ng hv'
    simp only [axioms_of_upd,axexts_of_upd,conexts_of_upd,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl
    · exact frag_eqn e ot (fun h => frag_app e h (fun _ => frag_const e aa)
        (fun h => frag_app e h (fun _ => frag_const e rr) (fun _ => frag_var e (.inj ka))))
        (fun _ => frag_var e (.inj ka))
    · exact frag_eqn e ot (fun h => frag_app e h (fun _ => pred) (fun _ => frag_var e fr))
        (fun h => frag_eqn e h (fun h => frag_app e h (fun _ => frag_const e rr)
          (fun h => frag_app e h (fun _ => frag_const e aa) (fun _ => frag_var e fr)))
          (fun _ => frag_var e fr))

abbrev etaAx := equation (Abs x (Comb g x)) g
abbrev selAx := objImplies (Comb P x) (Comb P (Comb (Select A) P))
abbrev infAx := Exh (objAnd (One_One h) (objNot (Onto h)))

theorem eta_sat {S : sig} {d : Delta U} {z : valuation U}
    (hs : is_set_theory mem) (st : is_std_sig S)
    (fi : is_frag_interpretation mem (total_fragment S) d z) (ot : term_ok S etaAx) :
    satAx mem S d z etaAx := by
  intro s ng ok _ _ v hv _ _ _
  have hv' := (valuates_frag_builtins mem _ _ _ _).mp hv
  change termsem_ext0 mem d z v s etaAx = _
  unfold etaAx at ot ⊢
  rw [sem_eq hs st fi ng ok hv' ot,boolean_eq_true mem hs]
  have mg := hv' (mlit "f") (Fun A B) (by
    rw [sf_fun,A,B,TYPE_SUBSTf,TYPE_SUBSTf]
    exact .fn (ground_types_builtin_closure _ _ ⟨ng _,ok _⟩) (ground_types_builtin_closure _ _ ⟨ng _,ok _⟩))
  change mem _ (D mem d _) at mg
  rw [sf_fun,dfun] at mg
  obtain ⟨f,ef,hf⟩ := in_funspace_abstract mem hs _ _ _ mg
  simp (config := {decide := true}) only [x,g,termsem_ext0,termsem0,UPDATE,Prod.mk.injEq, show mlit "x" ≠ mlit "f" by simp (config := {decide := true}) [mlit], false_and,if_false,if_true]
  change abstract mem (D mem d (TYPE_SUBSTf s A)) (D mem d (TYPE_SUBSTf s B))
    (fun y => apply mem (v (mlit "f",Fun A B)) y) = v (mlit "f",Fun A B)
  rw [ef]
  apply abstract_eq mem hs
  intro y hy
  rw [apply_abstract mem hs _ _ _ _ ⟨hy,hf y hy⟩]
  exact ⟨hf y hy,hf y hy,rfl⟩

theorem bool_env {c b l : List update} {d : Delta U} {z : valuation U} (hs : is_set_theory mem)
    (e : extends_init c) (eq : c = l ++ mk_bool_ctxt b)
    (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) d z)
    (old : ∀ q, MEM q (axiom_list (mk_bool_ctxt b)) → satAx mem (ctxt_sigof c) d z q) :
    is_bool_sig (ctxt_sigof c) ∧ is_bool_interpretation_ext mem (ctxt_sigof c) d z := by
  subst c
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have ex := extends_NIL_APPEND_extends _ _ he
  have sub := extends_sub _ _ ex
  have st := extends_init_mk_bool_ctxt_is_std_sig _ _ e
  have nd : bool_ops_not_overloadable (mk_bool_ctxt b) :=
    mk_bool_ctxt_extends_bool_ops_not_overloadable [] b (extends_APPEND_NIL _ _ he)
  have eb : extends_init b := by
    rw [mk_bool_ctxt_nil_eq,←List.append_assoc] at e
    exact extends_append_MID (l ++ (mk_bool_ctxt []).dropLast) (ConstDef (mlit "T") overloading_holBoolSyntax.TrueDef) b _
      ⟨by simp only [List.append_assoc] at e ⊢; exact e,by simp [ConstDef,init_ctxt]⟩
  have th := extends_theory_ok b (mk_bool_ctxt b) (by
    have h := extends_APPEND_NIL l _ he
    rw [mk_bool_ctxt_nil_eq] at h ⊢
    exact extends_NIL_APPEND_extends _ _ h) (extends_theory_ok _ _ eb init_theory_ok)
  exact ⟨is_bool_sig_extends _ _ ex (bool_has_bool_sig b st) nd,
    extends_is_bool_interpretation mem b _ _ (ctxt_axsof (mk_bool_ctxt b)) d z
      ⟨hs,th,sub.2.1,sub.1,fun _ h => h,fi,old⟩⟩

theorem choice_eval {X f y : U} (hs : is_set_theory mem)
    (mf : mem f (funspace mem X (two mem))) (my : mem y X) (hy : apply mem f y = setSpec.true mem) :
    apply mem f (apply mem (abstract mem (funspace mem X (two mem)) X (fun p =>
      match option_some (fun x => mem x X ∧ apply mem p x = setSpec.true mem) with
      | none => SELECT (fun x => mem x X)
      | some v => v)) f) = setSpec.true mem := by
  have hp : ∃ x, mem x X ∧ apply mem f x = setSpec.true mem := ⟨_,my,hy⟩
  have h : let q := match option_some (fun x => mem x X ∧ apply mem f x = setSpec.true mem) with
      | none => SELECT (fun x => mem x X)
      | some v => v
      mem q X ∧ apply mem f q = setSpec.true mem := by
    simp only [option_some,dif_pos hp]
    exact Classical.epsilon_spec hp
  rw [apply_abstract mem hs _ _ _ _ ⟨mf,h.1⟩]
  exact h.2


-- Shift a sequence of distinct elements by one and fix everything outside the sequence.
theorem infinite_map {X : U} (hs : is_set_theory mem) (inf : is_infinite mem X) :
    ∃ f, mem f (funspace mem X X) ∧ (∀ a b, mem a X → mem b X → apply mem f a = apply mem f b → a = b) ∧
      ∃ a, mem a X ∧ ∀ b, mem b X → a ≠ apply mem f b := by
  have next (l : List U) : ∃ x, mem x X ∧ x ∉ l := by
    apply Classical.byContradiction
    intro h
    apply inf
    have fin (ls : List U) : FINITE (fun x => mem x X ∧ x ∈ ls) := by
      induction ls with
      | nil =>
        rw [show (fun x => mem x X ∧ x ∈ ([] : List U)) = EMPTY by funext x; simp [EMPTY]]
        exact .empty
      | cons b ls ih =>
        by_cases hb : mem b X
        · rw [show (fun x => mem x X ∧ x ∈ b::ls) = INSERT b (fun x => mem x X ∧ x ∈ ls) by
            funext x; apply propext; simp [INSERT]; grind]
          exact .insert _ _ ih
        · rw [show (fun x => mem x X ∧ x ∈ b::ls) = (fun x => mem x X ∧ x ∈ ls) by
            funext x; apply propext; simp; grind]
          exact ih
    have eq : (fun x => mem x X) = (fun x => mem x X ∧ x ∈ l) := by
      funext x; apply propext; exact ⟨fun hx => ⟨hx,Classical.byContradiction fun hn => h ⟨x,hx,hn⟩⟩,And.left⟩
    exact Eq.mpr (congrArg FINITE eq) (fin l)
  let ls : Nat → List U := Nat.rec [] (fun _ l => (next l).choose :: l)
  let a (n : Nat) := (next (ls n)).choose
  have prop (n) : mem (a n) X ∧ a n ∉ ls n := (next _).choose_spec
  have lt (n k : Nat) (h : n < k) : a n ∈ ls k := by
    induction k with
    | zero => omega
    | succ k ih =>
      change a n ∈ a k :: ls k
      by_cases he : n = k
      · subst n; exact .head _
      exact .tail _ (ih (by omega))
  have inj {n k} (eq : a n = a k) : n = k := by
    rcases Nat.lt_trichotomy n k with h|h|h
    · exact ((prop k).2 (eq ▸ lt n k h)).elim
    · exact h
    · exact ((prop n).2 (eq.symm ▸ lt k n h)).elim
  let f (x : U) := if h : ∃ n, a n = x then a (h.choose+1) else x
  have ff (x) (hx : mem x X) : mem (f x) X := by
    unfold f; split
    next h => exact (prop (h.choose+1)).1
    exact hx
  have ap (x) (hx : mem x X) := apply_abstract mem hs f x X X ⟨hx,ff x hx⟩
  refine ⟨abstract mem X X f,abstract_in_funspace mem hs _ _ _ ff,?_,a 0,(prop 0).1,?_⟩
  · intro x y hx hy h
    rw [ap _ hx,ap _ hy] at h
    unfold f at h
    split at h <;> split at h
    · rename_i u w
      exact u.choose_spec.symm.trans ((congrArg a (Nat.succ.inj (inj h))).trans w.choose_spec)
    · rename_i u w; exact (w ⟨u.choose+1,h⟩).elim
    · rename_i u w; exact (u ⟨w.choose+1,h.symm⟩).elim
    · exact h
  · intro x hx
    rw [ap _ hx]
    unfold f; split
    · intro h; exact Nat.zero_ne_add_one _ (inj h)
    · rename_i h; exact fun e => h ⟨0,e⟩

theorem sel_sat {c l b : List update} {i : U} {d : Delta U} {z : valuation U}
    (hs : is_set_theory mem) (e : extends_init c) (eq : c = l ++ mk_select_ctxt (mk_bool_ctxt b))
    (tl : extends_init (TL c)) (hm : models mem d z (thyof (TL c)))
    (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) (dExt mem i c d z) (zExt mem i c d z))
    (old : ∀ q, MEM q (axiom_list (mk_bool_ctxt b)) → satAx mem (ctxt_sigof c) (dExt mem i c d z) (zExt mem i c d z) q) :
    satAx mem (ctxt_sigof c) (dExt mem i c d z) (zExt mem i c d z) selAx := by
  intro s ng ok _ _ v hv _ _ _
  let d' := dExt mem i c d z
  let z' := zExt mem i c d z
  let T := Fun (Fun A Bty) A
  have hv' := (valuates_frag_builtins mem _ _ _ _).mp hv
  have m : NewAxiom selAx ∈ c := by rw [eq]; exact List.mem_append_right l (.head _)
  have mc : NewConst (mlit "@") T ∈ c := by rw [eq]; exact List.mem_append_right l (.tail _ (.head _))
  let l' := l ++ mk_select_ctxt []
  have eq' : c = l' ++ mk_bool_ctxt b := by rw [eq]; simp [l',mk_select_ctxt]
  obtain ⟨bs,bi⟩ := bool_env hs e eq' fi old
  have th := extends_theory_ok _ _ e init_theory_ok
  have ot : term_ok (ctxt_sigof c) selAx := (th.2.1 _ (ax_mem m (.head _))).1
  change termsem_ext0 mem d' z' v s selAx = _
  by_cases neg : NotKept c ((mlit "@",TYPE_SUBSTf s T) ∈ (restFrag c).2)
  · obtain ⟨he,ho⟩ := extends_init_NIL_orth_ctxt _ e
    have key : (mlit "@",T) ∈ const_list c := (mem_flat_map _ _ _).mpr ⟨_,mc,.head _⟩
    have look := (lookup_eq _ _).trans (lookup_of_mem ((extends_ALL_DISTINCT _ _ he).2 trivial) key)
    have gt := gr_inst (S := ctxt_sigof c) ng ok (extends_update_ok_NewConst _ _ _ ⟨he,mc⟩).2
    have gc := ground_const_mem e key (TYPE_SUBSTf_TYPE_SUBST _ _) gt
    have nb : (mlit "@",TYPE_SUBSTf s T) ∈ nonbuiltin_constinsts := by
      intro h; have := h.1; simp (config := {decide := true}) [mlit] at this
    have nf : FILTER (fun q => [] ≠ q) (MAP (defn_matches (mlit "@") (TYPE_SUBSTf s T)) c) = [] := by
      apply no_defs
      intro o ls p t mu k
      by_cases ov : o
      · obtain ⟨a,b',h⟩ := List.append_of_mem mu
        rw [h] at he
        cases extends_NIL_CONS_updates _ _ (extends_APPEND_NIL a _ he) with
        | new_specification _ _ _ cs =>
          rw [constspec_ok,if_pos ov] at cs
          obtain ⟨_,_,_,_,nr⟩ := cs.2.2 _ _ k
          exact nr (.inr rfl)
      · have kn : mlit "@" ∈ MAP Prod.fst (consts_of_upd (ConstSpec o ls p)) := by
          rw [consts_of_upd,if_neg ov]; exact List.mem_map_of_mem (List.mem_map_of_mem k)
        cases unique_const he mu mc kn (.head _)
    have alt := ext_eqs.2 mem i c _ _ d z ⟨hs,e,gc,nb,fun hc => extends_init_NOT_NULL c e (hc ▸ trivial)⟩
    rw [if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),if_neg (not_not.mpr ho),if_neg neg,nf] at alt
    have mat := NewConst_no_abs_rep _ _ _ (TYPE_SUBSTf s T) ⟨he,mc⟩
    simp only [mat] at alt
    rw [if_pos ⟨trivial,m,bs.2.2.2.1,look⟩] at alt
    have terms := ot
    simp only [selAx,objImplies,term_ok.eq_3] at terms
    have imp := termsem_implies mem hs _ _ s v _ (Comb P x) (Comb P (Comb (Select A) P))
      ⟨fi,hv',ng,ok,terms.1.2.1,terms.2.1,rfl,rfl,bs.2.2.2.1,bi.2.2.2.1⟩
    refine imp.trans ((boolean_eq_true mem hs _).mpr ?_)
    have ma : TYPE_SUBSTf s A ∈ types_of_frag (total_fragment (ctxt_sigof c)) := by
      rw [A,TYPE_SUBSTf]; exact ground_types_builtin_closure _ _ ⟨ng _,ok _⟩
    have mf := hv' (mlit "P") (Fun A Bty) (by rw [sf_fun,sf_bool]; exact .fn ma .bool)
    change mem _ (D mem d' _) at mf
    rw [sf_fun,sf_bool,dfun,dbool] at mf
    intro hy
    change apply mem (v (mlit "P",Fun A Bty)) (apply mem (G mem d' z' (mlit "@",TYPE_SUBSTf s T))
      (v (mlit "P",Fun A Bty))) = _
    rw [G,ext_term_frag_builtins0,if_neg nb]
    change apply mem _ (apply mem (term_interpretation_ext_of mem i (HD c) (TL c) d z _ _) _) = _
    rw [alt]
    simp only [T,sf_fun,sf_bool, show ∀ a b, domain (Fun a b) = a from fun _ _ => rfl,
      show ∀ a b, codomain (Fun a b) = b from fun _ _ => rfl,ext_type_frag_builtins_Fun,ext_type_frag_builtins_Bool]
    exact choice_eval hs mf (hv' (mlit "x") A ma) (by
      change termsem_ext0 mem d' z' v s (Comb P x) = _ at hy
      simpa only [termsem_ext0,P,x,termsem0] using hy)
  · obtain ⟨ka,na⟩ := Classical.byContradiction neg
    have mt : NewAxiom selAx ∈ TL c := by
      cases c with
      | nil => contradiction
      | cons u c => exact (List.mem_cons.mp m).resolve_left (Ne.symm (na _))
    apply sat_old hs e na (extends_theory_ok _ _ tl init_theory_ok) hm (ax_mem mt (.head _)) ng hv'
    have mi : (mlit "==>",TYPE_SUBSTf s (Fun Bty (Fun Bty Bty))) ∈ (restFrag c).2 := by
      rw [eq',sf_fun,sf_fun,sf_bool]
      exact MEM_Implies_indep_frag l' b ⟨eq' ▸ e,by cases l <;> simp [l',mk_select_ctxt,NULL]⟩
    have k := (indep_frag_upd_is_frag' c () e).2.2.2.2 _ _ ka
    rw [show T = Fun (Fun A Bty) A from rfl,sf_fun] at k
    have fr : TYPE_SUBSTf s A ∈ types_of_frag (restFrag c) := by
      cases k with
      | inj h => exact (h.1.2 (.inl ⟨rfl,rfl⟩)).elim
      | fn _ h => exact h
    have fp : P ∈ terms_of_frag_uninst (restFrag c) s :=
      frag_var e (by rw [sf_fun,sf_bool]; exact .fn fr .bool)
    exact frag_app e ot (fun h => frag_app e h (fun _ => frag_const e mi)
      (fun h => frag_app e h (fun _ => fp) (fun _ => frag_var e fr)))
      (fun h => frag_app e h (fun _ => fp)
        (fun h => frag_app e h (fun _ => frag_const e ka) (fun _ => fp)))

theorem val_upd {S : sig} {d : Delta U} {v : valuation U} {s : SigmaTy}
    (hv : valuates_frag mem (total_fragment S) d v s)
    {a : type} {u : U} (n : mlstring) (hu : mem u (D mem d (TYPE_SUBSTf s a))) :
    valuates_frag mem (total_fragment S) d (UPDATE (n,a) u v) s := by
  intro x t h
  rw [UPDATE]
  split
  next he => cases he; exact hu
  exact hv _ _ h

abbrev ii := Fun Ind Ind
abbrev injBody := FAx1 (FAx2 (objImplies (equation (Comb g x1) (Comb g x2)) (equation x1 x2)))
abbrev surBody := FAy (EXx (equation y (Comb g x)))
abbrev iSig : SigmaTy := fun _ => Ind

theorem def_eval {c : List update} {d : Delta U} {z : valuation U} {n : mlstring} {t : term}
    (e : extends_init c) (hw : models_ConstSpec_witnesses mem d z c)
    (m : ConstDef n t ∈ c) (ne : n ≠ mlit "=")
    (gi : Ind ∈ ground_types (ctxt_sigof c)) :
    G mem d z (n,TYPE_SUBSTf iSig (typeof t)) =
      termsem_ext0 mem d z (empty_valuation mem) iSig t := by
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have h := extends_update_ok_ConstSpec _ _ _ _ n t ⟨he,m,.head _⟩
  have tv := extends_update_ok_ConstSpec' _ _ _ _ n t ⟨he,m,.head _⟩
  have gt := gr_inst (s := iSig) (S := ctxt_sigof c) (fun _ => gi.1) (fun _ => gi.2) h.2
  have gc := ground_const_mem e (def_key m) (TYPE_SUBSTf_TYPE_SUBST _ _) gt
  have nb (t) : (n,t) ∈ nonbuiltin_constinsts := fun h => ne h.1
  have eq := TYPE_SUBSTf_eq_TYPE_SUBST (typeof t) iSig
  rw [G,ext_term_frag_builtins0,if_neg (nb _),eq]
  rw [eq] at gc
  rw [hw _ _ _ _ _ _ _ m (.head _) rfl gc (nb _)]
  exact termsem_subst mem _ _ _ _ _ _ ⟨term_ok_welltyped _ _ h.1,fun x hx =>
    ((TYPE_SUBSTf_eq_TYPE_SUBSTf _ _ _).mp (eq.trans (TYPE_SUBST_eq_TYPE_SUBSTf _ _)) x (tv x hx)).symm⟩

theorem body_eval {S : sig} {d : Delta U} {z : valuation U}
    (hs : is_set_theory mem) (bs : is_bool_sig S) (bi : is_bool_interpretation_ext mem S d z)
    (gi : Ind ∈ ground_types S) (fi : is_frag_interpretation mem (total_fragment S) d z)
    {f : U} (mf : mem f (funspace mem (D mem d Ind) (D mem d Ind)))
    (inj : ∀ a b, mem a (D mem d Ind) → mem b (D mem d Ind) → apply mem f a = apply mem f b → a = b)
    (sur : ∃ a, mem a (D mem d Ind) ∧ ∀ b, mem b (D mem d Ind) → a ≠ apply mem f b)
    (cl₁ : CLOSED (Abs g injBody)) (cl₂ : CLOSED (Abs g surBody))
    (ok₁ : term_ok S injBody) (ok₂ : term_ok S surBody) :
    let v := UPDATE (mlit "f",Fun A B) f (empty_valuation mem)
    termsem_ext0 mem d z v iSig injBody = setSpec.true mem ∧
    termsem_ext0 mem d z v iSig surBody ≠ setSpec.true mem := by
  intro v
  have ng (x) : tyvars (iSig x) = [] := gi.1
  have ok (x) : type_ok (tysof S) (iSig x) := gi.2
  obtain ⟨w,hw⟩ := overloading_holExtension.exists_valuation mem S d z iSig ⟨hs,fi,ng,ok⟩
  have fm : mem f (D mem d (TYPE_SUBSTf iSig (Fun A B))) := by
    rw [sf_fun,dfun,A,B,TYPE_SUBSTf,TYPE_SUBSTf]; exact mf
  have vf := val_upd hw (mlit "f") fm
  let u := UPDATE (mlit "f",Fun A B) f w
  have changeV (t : term) (ot : term_ok S t)
      (h : CLOSED (Abs g t)) :
      termsem_ext0 mem d z v iSig t = termsem_ext0 mem d z u iSig t :=
    termsem_frees mem _ _ _ _ _ _ ⟨term_ok_welltyped _ _ ot,fun n a m => by
      have hne : g = Var n a := Classical.byContradiction fun hn => h n a (by rw [VFREE_IN]; exact ⟨hn,m⟩)
      cases hne; simp [v,u,UPDATE]⟩
  have tq := bs.2.2.2.2.2.2.2.1
  have qi := bi.2.2.2.2.1 Ind gi
  have qe := bi.2.2.2.2.2.1 Ind gi
  have body {n a t} (h : term_ok S (objForall n a t)) : term_ok S t := by
    rw [objForall,term_ok] at h
    have ht := h.2.1; rw [term_ok] at ht
    obtain ⟨_,_,_,_,h⟩ := ht; exact h
  have oa : type_ok (tysof S) A := by rw [A,type_ok]; trivial
  have ob : type_ok (tysof S) B := by rw [B,type_ok]; trivial
  have qa : is_forall_interpretation mem (G mem d z) (D mem d) (TYPE_SUBSTf iSig A) := by rw [A,TYPE_SUBSTf]; exact qi
  have qb : is_forall_interpretation mem (G mem d z) (D mem d) (TYPE_SUBSTf iSig B) := by rw [B,TYPE_SUBSTf]; exact qi
  have qx : is_exists_interpretation mem (G mem d z) (D mem d) (TYPE_SUBSTf iSig A) := by rw [A,TYPE_SUBSTf]; exact qe
  constructor
  · rw [changeV _ ok₁ cl₁]
    have ok' := body ok₁
    have ok'' := body ok'
    have oi := ok''
    simp only [objImplies,term_ok.eq_3] at oi
    refine (termsem_forall mem hs _ _ _ _ _ (mlit "x1") A _
      ⟨fi,vf,ng,ok,oa,ok',rfl,tq,qa⟩).trans ((boolean_eq_true mem hs _).mpr ?_)
    intro a ha
    have va := val_upd vf (mlit "x1") ha
    refine (termsem_forall mem hs _ _ _ _ _ (mlit "x2") A _
      ⟨fi,va,ng,ok,oa,ok'',rfl,tq,qa⟩).trans ((boolean_eq_true mem hs _).mpr ?_)
    intro b hb
    have vb := val_upd va (mlit "x2") hb
    have oe (s t : term) (h : term_ok S (equation s t)) := sem_eq hs bs.1 fi ng ok vb h
    have o1 : term_ok S (equation (Comb g x1) (Comb g x2)) := oi.1.2.1
    have o2 : term_ok S (equation x1 x2) := oi.2.1
    refine (termsem_implies mem hs _ _ _ _ _ _ _
      ⟨fi,vb,ng,ok,o1,o2,rfl,rfl,bs.2.2.2.1,bi.2.2.2.1⟩).trans ((boolean_eq_true mem hs _).mpr ?_)
    change termsem_ext0 _ _ _ _ _ _ = _ → termsem_ext0 _ _ _ _ _ _ = _
    rw [oe _ _ o1,oe _ _ o2,boolean_eq_true mem hs,boolean_eq_true mem hs]
    simp (config := {decide := true}) [termsem_ext0,termsem0,UPDATE,mlit]
    rw [A,TYPE_SUBSTf] at ha hb
    exact inj a b ha hb
  · rw [changeV _ ok₂ cl₂]
    have ok' := body ok₂
    have oe : term_ok S (equation y (Comb g x)) := by
      change term_ok S (Comb _ _) at ok'
      rw [term_ok] at ok'
      have ht := ok'.2.1; rw [term_ok] at ht
      obtain ⟨_,_,_,_,h⟩ := ht; exact h
    intro bad
    obtain ⟨a,ha,na⟩ := sur
    have q := termsem_forall mem hs _ _ _ _ _ (mlit "y") B _ ⟨fi,vf,ng,ok,ob,ok',rfl,tq,qb⟩
    have ma : mem a (D mem d (TYPE_SUBSTf iSig B)) := by rw [B,TYPE_SUBSTf]; exact ha
    have ex := (boolean_eq_true mem hs _).mp (q.symm.trans bad) a ma
    have va := val_upd vf (mlit "y") ma
    have q' := termsem_exists mem hs _ _ _ _ _ (mlit "x") A _ ⟨fi,va,ng,ok,oa,oe,rfl,tq,qx⟩
    obtain ⟨b,hb,h⟩ := (boolean_eq_true mem hs _).mp (q'.symm.trans ex)
    have eq := (boolean_eq_true mem hs _).mp ((sem_eq hs bs.1 fi ng ok (val_upd va (mlit "x") hb) oe).symm.trans h)
    rw [A,TYPE_SUBSTf] at hb
    apply na b hb
    simpa (config := {decide := true}) [termsem_ext0,x,y,g,termsem0,UPDATE,mlit] using eq

theorem closed_def {c : List update} {n : mlstring} {t : term}
    (e : extends_init c) (m : ConstDef n t ∈ c) : CLOSED t := by
  obtain ⟨l,b,rfl⟩ := List.append_of_mem m
  cases extends_init_APPEND_CONS_updates _ _ _ e with
  | new_specification _ k _ _ => exact (ev_iff.mp k t (.head _)).1

theorem sf_ind (s : SigmaTy) : TYPE_SUBSTf s Ind = Ind := by simp [Ind,TYPE_SUBSTf]

theorem inf_fresh {c : List update} {d : Delta U} {z : valuation U} (hs : is_set_theory mem)
    (e : extends_init c) (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) d z)
    (hw : models_ConstSpec_witnesses mem d z c)
    (bs : is_bool_sig (ctxt_sigof c)) (bi : is_bool_interpretation_ext mem (ctxt_sigof c) d z)
    (gi : Ind ∈ ground_types (ctxt_sigof c)) (inf : is_infinite mem (D mem d Ind))
    (m₁ : ConstDef (mlit "ONE_ONE") (Abs g injBody) ∈ c)
    (m₂ : ConstDef (mlit "ONTO") (Abs g surBody) ∈ c)
    (ot : term_ok (ctxt_sigof c) infAx) :
    satAx mem (ctxt_sigof c) d z infAx := by
  intro s ng ok _ _ v hv _ _ _
  have he := (extends_init_NIL_orth_ctxt _ e).1
  have h₁ := (extends_update_ok_ConstSpec _ _ _ _ (mlit "ONE_ONE") (Abs g injBody) ⟨he,m₁,.head _⟩).1
  have h₂ := (extends_update_ok_ConstSpec _ _ _ _ (mlit "ONTO") (Abs g surBody) ⟨he,m₂,.head _⟩).1
  have body {t} (h : term_ok (ctxt_sigof c) (Abs g t)) : term_ok (ctxt_sigof c) t := by
    rw [term_ok] at h; obtain ⟨_,_,_,_,h⟩ := h; exact h
  have dv₁ := def_eval e hw m₁ (by simp [mlit]; decide) gi
  have dv₂ := def_eval e hw m₂ (by simp [mlit]; decide) gi
  have gt := ground_fn bs.1 gi gi
  obtain ⟨f,mf,inj,sur⟩ := infinite_map hs inf
  obtain ⟨p,q⟩ := body_eval hs bs bi gi fi mf inj sur (closed_def e m₁) (closed_def e m₂) (body h₁) (body h₂)
  have val (n : mlstring) (t : term) (ty : typeof t = Bty) (cl : CLOSED (Abs g t))
      (ot' : term_ok (ctxt_sigof c) (Abs g t))
      (dv : G mem d z (n,TYPE_SUBSTf iSig (typeof (Abs g t))) =
        termsem_ext0 mem d z (empty_valuation mem) iSig (Abs g t)) :
      termsem_ext0 mem d z (UPDATE (mlit "f",ii) f v) s (Comb (Const n (Fun ii Bty)) h) =
        termsem_ext0 mem d z (UPDATE (mlit "f",Fun A B) f (empty_valuation mem)) iSig t := by
    have ta : typeof (Abs g t) = Fun (Fun A B) Bty := by rw [g,typeof,ty]; rfl
    rw [ta,sf_fun,sf_fun,A,B,TYPE_SUBSTf,TYPE_SUBSTf,sf_bool] at dv
    have fs : TYPE_SUBSTf s (Fun ii Bty) = Fun ii Bty := by rw [sf_fun,sf_bool,ii,sf_fun,sf_ind]
    have norm : TYPE_SUBSTf iSig (Fun A B) = ii := by rw [sf_fun,A,B,TYPE_SUBSTf,TYPE_SUBSTf]
    change apply mem (G mem d z (n,TYPE_SUBSTf s (Fun ii Bty))) (UPDATE (mlit "f",ii) f v (mlit "f",ii)) = _
    rw [fs,UPDATE,if_pos rfl]
    change G mem d z (n,Fun ii Bty) = _ at dv
    rw [dv]
    have mm : mem f (D mem d ii) := by rw [ii,dfun]; exact mf
    have eq : termsem_ext0 mem d z (empty_valuation mem) iSig (Abs g t) =
        abstract mem (D mem d ii) (two mem) (fun x =>
          termsem_ext0 mem d z (UPDATE (mlit "f",Fun A B) x (empty_valuation mem)) iSig t) := by
      simp only [termsem_ext0,termsem0,ty,norm,sf_bool,show ext_type_frag_builtins0 mem d Bty = two mem from dbool d]
    rw [eq]
    have mt := termsem_in_type_ext2 mem _ _ _ (UPDATE (mlit "f",Fun A B) f (empty_valuation mem)) iSig t _
      ⟨hs,total_fragment_is_fragment _,fi,terms_of_frag_uninst_term_ok _ _ _ ⟨body ot',fun _ => gi.1,fun _ => gi.2⟩,
        fun a b hx => by
          have eqg : g = Var a b := Classical.byContradiction fun hn => cl a b (by rw [VFREE_IN]; exact ⟨hn,hx⟩)
          cases eqg; rw [UPDATE,if_pos rfl,norm]; exact mm⟩
    rw [ty,sf_bool,Bty,ext_type_frag_builtins_Bool] at mt
    exact apply_abstract mem hs _ _ _ _ ⟨mm,mt⟩
  have hv' := (valuates_frag_builtins mem _ _ _ _).mp hv
  have ot' : term_ok (ctxt_sigof c) (objAnd (One_One h) (objNot (Onto h))) := by
    rw [infAx,Exh,objExists,term_ok] at ot
    have k := ot.2.1; rw [term_ok] at k; obtain ⟨_,_,_,_,k⟩ := k; exact k
  have es : TYPE_SUBSTf s ii = ii := by rw [ii,sf_fun,sf_ind]
  have qi := bi.2.2.2.2.2.1 ii gt
  rw [←es] at qi
  refine (termsem_exists mem hs _ _ _ _ _ (mlit "f") ii _
    ⟨fi,hv',ng,ok,gt.2,ot',rfl,bs.2.2.2.2.2.2.2.1,qi⟩).trans ((boolean_eq_true mem hs _).mpr ?_)
  have fm : mem f (D mem d (TYPE_SUBSTf s ii)) := by rw [es,ii,dfun]; exact mf
  refine ⟨f,fm,?_⟩
  have vf := val_upd hv' (mlit "f") fm
  simp only [objAnd,term_ok.eq_3] at ot'
  refine (termsem_and mem hs _ _ _ _ _ (One_One h) (objNot (Onto h))
    ⟨fi,vf,ng,ok,ot'.1.2.1,ot'.2.1,rfl,rfl,bs.2.2.2.2.1,bi.2.2.1⟩).trans
      ((boolean_eq_true mem hs _).mpr ⟨(val _ injBody rfl (closed_def e m₁) h₁ dv₁).trans p,?_⟩)
  have nn := ot'.2.1
  refine (termsem_not mem hs _ _ _ _ _ (Onto h) ()
    ⟨fi,vf,ng,ok,nn.2.1,rfl,bs.2.2.2.2.2.2.1,bi.2.2.2.2.2.2.2.2⟩).trans
    ((boolean_eq_true mem hs _).mpr (fun bad => q ((val _ surBody rfl (closed_def e m₂) h₂ dv₂).symm.trans bad)))

theorem inf_sat {c l b : List update} {i : U} {d : Delta U} {z : valuation U}
    (hs : is_set_theory mem) (e : extends_init c)
    (eq : c = l ++ mk_infinity_ctxt (mk_select_ctxt (mk_bool_ctxt b))) (hi : is_infinite mem i)
    (tl : extends_init (TL c)) (hm : models mem d z (thyof (TL c)))
    (fi : is_frag_interpretation mem (total_fragment (ctxt_sigof c)) (dExt mem i c d z) (zExt mem i c d z))
    (hw : models_ConstSpec_witnesses mem (dExt mem i c d z) (zExt mem i c d z) c)
    (old : ∀ q, MEM q (axiom_list (mk_bool_ctxt b)) → satAx mem (ctxt_sigof c) (dExt mem i c d z) (zExt mem i c d z) q) :
    satAx mem (ctxt_sigof c) (dExt mem i c d z) (zExt mem i c d z) infAx := by
  let l' := l ++ mk_infinity_ctxt (mk_select_ctxt [])
  have eq' : c = l' ++ mk_bool_ctxt b := by rw [eq]; simp only [l',List.append_assoc]; rfl
  obtain ⟨bs,bi⟩ := bool_env hs e eq' fi old
  have mi : NewType (mlit "ind") 0 ∈ c := by rw [eq]; exact List.mem_append_right l (.tail _ (.head _))
  have ma : NewAxiom infAx ∈ c := by rw [eq]; exact List.mem_append_right l (.head _)
  have ot := ((extends_theory_ok _ _ e init_theory_ok).2.1 infAx (ax_mem ma (.head _))).1
  obtain ⟨he,ho⟩ := extends_init_NIL_orth_ctxt _ e
  by_cases neg : NotKept c (Ind ∈ (restFrag c).1)
  · have gt : Ind ∈ ground_types (ctxt_sigof c) := by
      refine ⟨by simp [Ind,tyvars,FOLDR],?_⟩
      rw [Ind,type_ok]
      exact ⟨(lookup_eq _ _).trans (lookup_of_mem ((extends_ALL_DISTINCT _ _ he).1 trivial)
        ((mem_flat_map _ _ _).mpr ⟨_,mi,.head _⟩)),trivial⟩
    have nb : Ind ∈ nonbuiltin_types := by
      change ¬is_builtin_type Ind
      simp (config := {decide := true}) [is_builtin_type,mlit]
    have alt := ext_eqs.1 mem i c Ind d z ⟨hs,e,gt,nb,fun hc => extends_init_NOT_NULL c e (hc ▸ trivial)⟩
    rw [if_neg (not_not.mpr (extends_init_ctxt_terminating _ e)),if_neg (not_not.mpr ho),if_neg neg,
      Ind,NewType_no_type_match _ _ _ _ ⟨he,mi⟩] at alt
    simp only [if_true] at alt
    apply inf_fresh hs e fi hw bs bi gt _ _ _ ot
    · have eqi : D mem (dExt mem i c d z) Ind = i :=
        (ext_type_frag_builtins_nonbuiltin mem _ _ nb).trans alt
      rw [eqi]; exact hi
    · rw [eq]; exact List.mem_append_right l (.tail _ (.tail _ (.tail _ (.head _))))
    · rw [eq]; exact List.mem_append_right l (.tail _ (.tail _ (.head _)))
  · obtain ⟨ka,na⟩ := Classical.byContradiction neg
    have mt : NewAxiom infAx ∈ TL c := by
      cases c with
      | nil => contradiction
      | cons u c => exact (List.mem_cons.mp ma).resolve_left (Ne.symm (na _))
    have non : ¬NULL l := by
      intro h; cases l with
      | nil => exact na infAx (by rw [eq]; rfl)
      | cons => contradiction
    have non' : ¬NULL l' := by cases l <;> simp [l',mk_infinity_ctxt,NULL]
    have ki : Ind ∈ types_of_frag (restFrag c) := .inj ka
    have kf : ii ∈ types_of_frag (restFrag c) := .fn ki ki
    have mx := MEM_Exists_indep_frag l' b ii ⟨eq' ▸ e,eq' ▸ kf,non'⟩
    have md := MEM_And_indep_frag l' b ⟨eq' ▸ e,non'⟩
    have mn := MEM_Not_indep_frag l' b ⟨eq' ▸ e,non'⟩
    rw [←eq',show typeof ExistsDef = typeof ForallDef from rfl,qtype] at mx
    rw [←eq'] at md mn
    have mo := MEM_ONTO_indep_frag l b Ind Ind ⟨eq ▸ e,non,eq ▸ ki,eq ▸ ki⟩
    have me := MEM_ONE_ONE_indep_frag l b Ind Ind ⟨eq ▸ e,non,eq ▸ ki,eq ▸ ki⟩
    have q : TYPE_SUBST [(Ind,B),(Ind,A)] (Fun (Fun A B) Bty) = Fun ii Bty := by
      simp [substFun,TYPE_SUBST_Bool,TYPE_SUBST,REV_ASSOCD,A,B,ii,Bty,show mlit "B" ≠ mlit "A" by simp [mlit]; decide]
    rw [←eq,q] at mo me
    intro s ng _ _ _ v hv _ _ _
    have hv' := (valuates_frag_builtins mem _ _ _ _).mp hv
    apply sat_old hs e na (extends_theory_ok _ _ tl init_theory_ok) hm (ax_mem mt (.head _)) ng hv'
    have si : TYPE_SUBSTf s ii = ii := by rw [ii,sf_fun,sf_ind]
    have vh : h ∈ terms_of_frag_uninst (restFrag c) s := frag_var e (by rw [si]; exact kf)
    apply frag_app e ot
    · intro _
      apply frag_const e
      change (mlit "?",TYPE_SUBSTf s (Fun (Fun ii Bty) Bty)) ∈ _
      rw [sf_fun,sf_fun,sf_bool,si]; exact mx
    intro oh
    refine terms_of_frag_uninst_absI _ _ _ _ _ ⟨indep_frag_upd_is_frag' c () e,vh,?_,term_ok_welltyped _ _ oh⟩
    rw [term_ok] at oh
    obtain ⟨_,_,_,_,oh⟩ := oh
    refine frag_app e oh (fun h₁ => frag_app e h₁ (fun _ => frag_const e ?_)
       (fun h₂ => frag_app e h₂ (fun _ => frag_const e ?_) (fun _ => vh)))
       (fun h₁ => frag_app e h₁ (fun _ => frag_const e ?_)
       (fun h₂ => frag_app e h₂ (fun _ => frag_const e ?_) (fun _ => vh)))
    · change (mlit "/\\",TYPE_SUBSTf s (Fun Bty (Fun Bty Bty))) ∈ _
      rw [sf_fun,sf_fun,sf_bool]; exact md
    · change (mlit "ONE_ONE",TYPE_SUBSTf s (Fun ii Bty)) ∈ _
      rw [sf_fun,sf_bool,si]; exact me
    · change (mlit "~",TYPE_SUBSTf s (Fun Bty Bty)) ∈ _
      rw [sf_fun,sf_bool]; exact mn
    · change (mlit "ONTO",TYPE_SUBSTf s (Fun ii Bty)) ∈ _
      rw [sf_fun,sf_bool,si]; exact mo

theorem tail_ok {c b l : List update} {u : update} (e : extends_init c) (eq : c = l ++ u::b)
    (eb : extends_init b) : extends_init (TL c) ∧ updates (HD c) (TL c) := by
  have up : updates (HD c) (TL c) := by
    subst c
    cases l <;> exact extends_NIL_CONS_updates _ _ (extends_init_NIL_orth_ctxt _ e).1
  refine ⟨?_,up⟩
  have ne : c ≠ init_ctxt := by
    have h := extends_init_LENGTH b eb
    intro hc
    rw [hc] at eq
    have h' := congrArg List.length eq
    simp only [LENGTH,init_ctxt,List.length_append,List.length_cons,List.length_nil] at h h'
    omega
  cases e with
  | refl => contradiction
  | step _ _ _ k h => obtain ⟨_,rfl,_⟩ := k; exact h

end Aux.M14PartB

namespace holModelConservativity
open HOL mlstring holSyntaxLib overloading_holSyntax overloading_holSyntaxExtra setSpec overloading_holSemantics overloading_holExtension _root_.Aux.M14PartB
variable {U : Type} [Nonempty U] (mem : U → U → Prop)

/- HOL4: Theorem interpretation_models_axioms_lemma:
  is_set_theory ^mem ⇒
  ∀ctxt1 upd ctxt2 p Δ Γ.
    upd updates ctxt2 /\ theory_ok(thyof(ctxt1 ++ upd::ctxt2)) /\
    is_frag_interpretation (total_fragment (sigof (ctxt1 ++ upd::ctxt2)))
      (type_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ)
      (UNCURRY (term_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ)) /\
    is_sig_fragment (sigof (ctxt1 ++ upd::ctxt2)) (total_fragment (sigof (ctxt1 ++ upd::ctxt2))) /\
    ctxt2 extends init_ctxt /\
    ctxt1 ++ upd::ctxt2 extends init_ctxt /\
    is_std_sig (sigof(ctxt1 ++ upd::ctxt2)) /\
    is_std_sig (sigof(ctxt2)) /\
    inhabited ind /\
    (∀p. MEM (NewAxiom p) (upd::ctxt2) ⇒
          MEM (NewAxiom p) ctxt2 \/
          admissible_axiom mem ind upd ctxt2
    ) /\
    orth_ctxt (ctxt1 ++ upd::ctxt2) /\
    terminating (subst_clos (dependency (ctxt1 ++ upd::ctxt2))) /\
    (∀p. MEM p (axiom_list ctxt2) ==>
          satisfies_t (sigof (ctxt1 ++ upd::ctxt2))
          (ext_type_frag_builtins (type_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ))
          [HOL4 proof text removed]
             (ext_type_frag_builtins (type_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ))
             (UNCURRY (term_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ))) ([],p)) /\
    models Δ Γ (thyof(TL((ctxt1 ++ upd::ctxt2)))) ∧
    models_ConstSpec_witnesses Δ Γ (TL((ctxt1 ++ upd::ctxt2))) ∧
    MEM p (axioms_of_upd upd)
    ==>
    satisfies_t (sigof (ctxt1 ++ upd::ctxt2))
          (ext_type_frag_builtins (type_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ))
          [HOL4 proof text removed]
             (ext_type_frag_builtins (type_interpretation_ext_of ind  (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ))
             (UNCURRY (term_interpretation_ext_of ind (HD (ctxt1 ++ upd::ctxt2)) (TL (ctxt1 ++ upd::ctxt2)) Δ Γ))) ([],p) -/
theorem interpretation_models_axioms_lemma (ind : U) :
    is_set_theory mem →
    ∀ (ctxt1 : List update) upd (ctxt2 : List update) p (Δ : Delta U) (Γ : valuation U),
      let c := ctxt1 ++ (upd :: ctxt2)
      let sg := ctxt_sigof c
      let δ := type_interpretation_ext_of mem ind (HD c) (TL c) Δ Γ
      let γ := UNCURRY (term_interpretation_ext_of mem ind (HD c) (TL c) Δ Γ)
      let δ' := ext_type_frag_builtins mem δ
      let γ' := ext_term_frag_builtins mem δ' γ
      updates upd ctxt2 ∧ theory_ok (thyof c) ∧
      is_frag_interpretation mem (total_fragment sg) δ γ ∧
      is_sig_fragment sg (total_fragment sg) ∧
      «extends» ctxt2 init_ctxt ∧ «extends» c init_ctxt ∧
      is_std_sig sg ∧ is_std_sig (ctxt_sigof ctxt2) ∧ inhabited mem ind ∧
      (∀ q, MEM (NewAxiom q) (upd :: ctxt2) →
        MEM (NewAxiom q) ctxt2 ∨ admissible_axiom mem ind upd ctxt2) ∧
      orth_ctxt c ∧ terminating (subst_clos (dependency c)) ∧
      (∀ q, MEM q (axiom_list ctxt2) → satisfies_t mem sg δ' γ' ([], q)) ∧
      models mem Δ Γ (thyof (TL c)) ∧
      models_ConstSpec_witnesses mem Δ Γ (TL c) ∧ MEM p (axioms_of_upd upd) →
        satisfies_t mem sg δ' γ' ([], p) := by
  intro hs l u b t d z
  dsimp only
  generalize eq : l ++ u::b = c
  rintro ⟨up,th,fi,_,eb,e,st,_,hi,adm,ho,ht,old,hm,hw,k⟩
  have m : u ∈ c := by rw [←eq]; exact List.mem_append_right l (.head _)
  have ex : «extends» c b := by
    have he := (extends_init_NIL_orth_ctxt _ e).1
    rw [←eq,show l ++ u::b = (l ++ [u]) ++ b by simp] at he ⊢
    exact extends_NIL_APPEND_extends _ _ he
  obtain ⟨tl,hd⟩ := tail_ok e eq.symm eb
  have hw' : models_ConstSpec_witnesses mem (dExt mem ind c d z) (zExt mem ind c d z) c := by
    have h := models_ConstSpec_witnesses_model_ext mem (HD c) ind d z hs (TL c)
    have head : HD c :: TL c = c := by cases c <;> first | contradiction | rfl
    rw [head] at h
    exact h ⟨ho,ht,(extends_init_NIL_orth_ctxt _ tl).1,tl,hi,hd,hm.1,hw⟩
  cases u with
  | NewType | NewConst => contradiction
  | ConstSpec o ls p =>
    obtain rfl := List.mem_singleton.mp (show t ∈ [_] from k)
    exact spec_sat ex eb e m up hs fi hw' old
  | TypeDefn => exact td_sat hs e ex m up tl hm fi old k
  | NewAxiom q =>
    obtain rfl := List.mem_singleton.mp (show t ∈ [q] from k)
    rcases adm t (.head _) with prev|h
    · exact old t (ax_mem prev (.head _))
    rcases h with h|⟨b',h⟩|⟨b',h,hInf⟩
    · have heq : t = etaAx := update.NewAxiom.inj (List.cons.inj h).1
      subst t
      exact eta_sat hs st fi (th.2.1 _ (ax_mem m k)).1
    · have heq : t = selAx := update.NewAxiom.inj (List.cons.inj h).1
      subst t
      apply sel_sat hs e (eq.symm.trans (congrArg (l ++ ·) h)) tl hm fi
      intro q hq
      apply old
      rw [(List.cons.inj h).2]
      exact List.mem_append_right _ hq
    · have heq : t = infAx := update.NewAxiom.inj (List.cons.inj h).1
      subst t
      apply inf_sat hs e (eq.symm.trans (congrArg (l ++ ·) h)) hInf tl hm fi hw'
      intro q hq
      apply old
      rw [(List.cons.inj h).2]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ hq))))

/- HOL4: Theorem interpretation_is_model:
  is_set_theory ^mem ⇒
    ∀upd ctxt Δ Γ. ctxt extends init_ctxt ∧ inhabited ind ∧ upd updates ctxt
            ∧ (axioms_admissible mem ind (upd::ctxt))
            ∧ (models Δ Γ (thyof ctxt))
            ∧ models_ConstSpec_witnesses Δ Γ ctxt
    ⇒
        models (type_interpretation_ext_of ind upd ctxt Δ Γ) (UNCURRY (term_interpretation_ext_of ind upd ctxt Δ Γ))
               (thyof ((upd::ctxt))) -/
theorem interpretation_is_model (ind : U) :
    is_set_theory mem →
      ∀ upd ctxt Δ Γ, «extends» ctxt init_ctxt ∧ inhabited mem ind ∧ updates upd ctxt ∧
        axioms_admissible mem ind (upd :: ctxt) ∧ models mem Δ Γ (thyof ctxt) ∧
        models_ConstSpec_witnesses mem Δ Γ ctxt →
          models mem (type_interpretation_ext_of mem ind upd ctxt Δ Γ)
            (UNCURRY (term_interpretation_ext_of mem ind upd ctxt Δ Γ))
            (thyof (upd :: ctxt)) := by
  rintro hs u c d g ⟨he,hi,hu,ha,hm,hw⟩
  have e : extends_init (u::c) := .step _ _ _ ⟨_,rfl,hu⟩ he
  have ht := extends_init_ctxt_terminating _ e
  have ho := (extends_init_NIL_orth_ctxt _ e).2
  have th := extends_theory_ok _ _ e init_theory_ok
  have fi := interpretation_is_total_frag_interpretation mem u ind d g hs c
    ⟨ho,ht,(extends_init_NIL_orth_ctxt _ he).1,he,hi,hu,hm.1⟩
  refine ⟨fi,?_⟩
  let sat := fun p => satisfies_t mem (ctxt_sigof (u::c))
    (ext_type_frag_builtins mem (type_interpretation_ext_of mem ind u c d g))
    (ext_term_frag_builtins mem (ext_type_frag_builtins mem (type_interpretation_ext_of mem ind u c d g))
      (UNCURRY (term_interpretation_ext_of mem ind u c d g))) ([],p)
  have aux (l : List update) (el : extends_init l) (a : List update) (eq : u::c = a ++ l) :
      ∀ p, MEM p (axiom_list l) → sat p := by
    unfold extends_init at el
    generalize ez : init_ctxt = z at el
    induction el generalizing a with
    | refl =>
      subst_vars
      intro p m
      simp [MEM,init_ctxt,axiom_list,MAP,FLAT,axioms_of_upd,conexts_of_upd,axexts_of_upd] at m
    | step _ l _ k h ih =>
      obtain ⟨v,rfl,hv⟩ := k
      subst_vars
      have prev := ih (a ++ [v]) (by simp [eq]) rfl
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · have adm (q : term) (m : MEM (NewAxiom q) (v::l)) :
            MEM (NewAxiom q) l ∨ admissible_axiom mem ind v l := by
          rcases List.mem_cons.mp m with rfl|m
          · exact .inr (ha a q l eq)
          · exact .inl m
        have goal := interpretation_models_axioms_lemma mem ind hs a v l p d g
        dsimp only at goal
        rw [←eq] at goal
        exact goal ⟨hv,th,fi,total_fragment_is_fragment _,h,e,th.2.2,
          extends_init_ctxt_is_std_sig _ h,hi,adm,ho,ht,prev,hm,hw,hp⟩
      · exact prev _ hp
  exact aux _ e [] rfl

end holModelConservativity
