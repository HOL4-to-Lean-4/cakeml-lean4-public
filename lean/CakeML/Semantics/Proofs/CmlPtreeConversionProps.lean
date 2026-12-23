import CakeML.Semantics.CmlPtreeConversion
import CakeML.Semantics.Proofs.GramProps

noncomputable section
open Classical
namespace cmlPtreeConversionProps
open HOL ast tokens gram grammar mlstring «namespace»
variable {α : Type} [Nonempty α]

/- HOL4: Definition user_expressible_tyname_def:
  (user_expressible_tyname _ ⇔ T)
End -/
def user_expressible_tyname {β : Type} (_ : β) : Prop := True

/- HOL4: Overload ND[local] = “λn. Nd (mkNT n, ARB)” -/
abbrev ND {τ : Type} (n : MMLnonT) (ts : List (parsetree τ MMLnonT α)) := Nd (mkNT n,ARB) ts

/- HOL4: Overload LF[local] = “λt. Lf (TOK t, ARB)” -/
abbrev LF {τ ν : Type} (t : τ) : parsetree τ ν α := Lf (TOK t,ARB)

/- HOL4: Definition id_to_path_def:
  id_to_path (Short n) = (End,n) ∧
  id_to_path (Long s t) =
    let (p,n) = id_to_path t in
      (Mod s p,n)
End -/
def id_to_path {β : Type} : «namespace».id mlstring β → path × β
  | .Short n => (.End,n)
  | .Long s t => let (p,n) := id_to_path t; (.Mod s p,n)

/- HOL4: Definition tyname_to_AST_def:
  tyname_to_AST (Short n) = ND nTyOp [ND nUQTyOp [LF (AlphaT n)]] ∧
  tyname_to_AST other = let (p,n) = id_to_path other in
                          ND nTyOp [LF (LongidT p n)]
End -/
def tyname_to_AST : «namespace».id mlstring mlstring → parsetree token MMLnonT α
  | .Short n => ND nTyOp [ND nUQTyOp [LF (AlphaT n)]]
  | x => let (p,n) := id_to_path x; ND nTyOp [LF (LongidT p n)]

/- HOL4: Definition user_expressible_type_def:
  (user_expressible_type (Atvar _) ⇔ T) ∧
  (user_expressible_type (Atapp tys tycon) ⇔
     EVERY user_expressible_type tys ∧
     user_expressible_tyname tycon) ∧
  (user_expressible_type (Attup tys) ⇔
     EVERY user_expressible_type tys ∧ 2 ≤ LENGTH tys) ∧
  (user_expressible_type (Atfun dty rty) ⇔
     user_expressible_type dty ∧ user_expressible_type rty)
End -/
def user_expressible_type : ast_t → Prop
  | .Atvar _ => True
  | .Atapp tys ty => (∀ t ∈ tys, user_expressible_type t) ∧ user_expressible_tyname ty
  | .Attup tys => (∀ t ∈ tys, user_expressible_type t) ∧ 2 ≤ tys.length
  | .Atfun a b => user_expressible_type a ∧ user_expressible_type b
termination_by t => sizeOf t
decreasing_by all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem (by assumption); simp_all; omega

/- HOL4: Type PT = “:(token,MMLnonT,α) parsetree” -/
abbrev PT (β : Type) := parsetree token MMLnonT β
local instance : Nonempty (PT α) := ⟨LF LparT⟩

/- HOL4: Definition type_to_AST_def:
  type_to_AST (Atvar s) (* : (token,MMLnonT,unit) parsetree *) =
    ND nType [ND nPType [ND nDType [ND nTbase [LF (TyvarT s)]]]] ∧
  (type_to_AST (Atfun dty rty) =
   ND nType [
     ND nPType [ND nDType [ND nTbase [LF LparT; type_to_AST dty; LF RparT]]];
     LF ArrowT;
     ND nType [
       ND nPType [ND nDType [ND nTbase [LF LparT; type_to_AST rty; LF RparT]]]
     ]
   ]) ∧
  (type_to_AST (Atapp tys id) =
     let
       tyop = tyname_to_AST id
     in
       case tys of
           [] => ND nType [ND nPType [ND nDType [ND nTbase [tyop]]]]
         | [ty] =>
           ND nType [
             ND nPType [
               ND nDType [
                 ND nDType [ND nTbase [LF LparT; type_to_AST ty; LF RparT]];
                 tyop
               ]
             ]
           ]
         | ty1::tyrest =>
           ND nType [
             ND nPType [
               ND nDType [
                 ND nTbase [
                   LF LparT;
                   ND nTypeList2 [
                     type_to_AST ty1; LF CommaT;
                     typel_to_AST tyrest
                   ];
                   LF RparT;
                   tyop
                 ]
               ]
             ]
           ]) ∧
  (type_to_AST (Attup tys) = ND nType [typel_to_AST_PType tys]) ∧

  typel_to_AST [] = ARB ∧
  typel_to_AST [ty] = ND nTypeList1 [type_to_AST ty] ∧
  typel_to_AST (ty1::tyrest) = ND nTypeList1 [type_to_AST ty1; LF CommaT;
                                              typel_to_AST tyrest] ∧

  typel_to_AST_PType [] = ARB ∧
  typel_to_AST_PType [ty] =
    ND nPType [ND nDType [ND nTbase [LF LparT; type_to_AST ty; LF RparT]]] ∧
  typel_to_AST_PType (ty::tys) =
    ND nPType [ND nDType [ND nTbase [LF LparT; type_to_AST ty; LF RparT]];
               LF StarT;
               typel_to_AST_PType tys]
End -/
mutual
def type_to_AST : ast_t → PT α
  | .Atvar s => ND nType [ND nPType [ND nDType [ND nTbase [LF (TyvarT s)]]]]
  | .Atfun a b => ND nType [ND nPType [ND nDType [ND nTbase [LF LparT,type_to_AST a,LF RparT]]],
      LF ArrowT,ND nType [ND nPType [ND nDType [ND nTbase [LF LparT,type_to_AST b,LF RparT]]]]]
  | .Atapp [] n => ND nType [ND nPType [ND nDType [ND nTbase [tyname_to_AST n]]]]
  | .Atapp [t] n => ND nType [ND nPType [ND nDType [ND nDType [ND nTbase [LF LparT,type_to_AST t,LF RparT]],tyname_to_AST n]]]
  | .Atapp (t::ts) n => ND nType [ND nPType [ND nDType [ND nTbase [LF LparT,
      ND nTypeList2 [type_to_AST t,LF CommaT,typel_to_AST ts],LF RparT,tyname_to_AST n]]]]
  | .Attup ts => ND nType [typel_to_AST_PType ts]
def typel_to_AST : List ast_t → PT α
  | [] => ARB
  | [t] => ND nTypeList1 [type_to_AST t]
  | t::ts => ND nTypeList1 [type_to_AST t,LF CommaT,typel_to_AST ts]
def typel_to_AST_PType : List ast_t → PT α
  | [] => ARB
  | [t] => ND nPType [ND nDType [ND nTbase [LF LparT,type_to_AST t,LF RparT]]]
  | t::ts => ND nPType [ND nDType [ND nTbase [LF LparT,type_to_AST t,LF RparT]],LF StarT,typel_to_AST_PType ts]
end

open cmlPtreeConversion tokenUtils

/- HOL4: ∀i p n. id_to_path i = (p,n) ⇒ Long_Short p n = i -/
theorem id_to_path_Long_Short :
    ∀ i p n, id_to_path i = (p,n) → Long_Short p n = i := by
  intro i
  induction i with
  | Short => simp [id_to_path,Long_Short]
  | Long s i ih =>
    intro p n h
    simp only [id_to_path, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact congrArg (Long s) (ih _ _ rfl)

/- HOL4: ∀id. user_expressible_tyname id ⇒
        ptree_Tyop (tyname_to_AST id) = SOME id -/
theorem tyname_inverted :
    ∀ id, user_expressible_tyname id →
            ptree_Tyop (tyname_to_AST id : PT α) = some id := by
  intro i _
  cases i with
  | Short s => simp [tyname_to_AST,ND,LF,ptree_Tyop,ptree_UQTyop,destLf,tokenUtils.destTOK,destAlphaT,destSymbolT,OPTION_CHOICE,OPTION_BIND]
  | Long s i =>
    simp [tyname_to_AST,ND,LF,ptree_Tyop,destLf,tokenUtils.destTOK,destLongidT,OPTION_CHOICE,OPTION_BIND]
    exact id_to_path_Long_Short _ _ _ rfl

end cmlPtreeConversionProps
namespace Aux.M8PartD
open HOL ast tokens gram grammar cmlPtreeConversionProps
variable {α : Type}

theorem fringe_tokens (ts : List (symbol token MMLnonT)) :
    (∃ xs, MAP TK xs = ts) ↔ ∀ t ∈ ts, isTOK t := by
  constructor
  · rintro ⟨xs,rfl⟩ t h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact True.intro
  · induction ts with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons t ts ih =>
      intro h
      obtain ⟨xs,rfl⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      have ht := h t (by simp)
      cases t with
      | TOK x => exact ⟨x::xs,rfl⟩
      | NT => contradiction

theorem production {p : PT α} {n : MMLnonT} {xs}
    (h : valid_ptree cmlG p ∧ ptree_head p = NN n ∧ MAP TK xs = ptree_fringe p) :
    ∃ l cs, p = Nd (mkNT n,l) cs ∧
      IN (MAP ptree_head cs) (FAPPLY cmlG.rules (mkNT n)) ∧
      ∀ q ∈ cs, valid_ptree cmlG q ∧ ∃ ys, MAP TK ys = ptree_fringe q := by
  obtain ⟨hv,hh,hf⟩ := h
  have hs := (fringe_tokens _).mp ⟨xs,hf⟩
  rcases p with ⟨⟨t,l⟩⟩|⟨⟨t,l⟩,cs⟩
  · simp only [ptree_head] at hh
    subst t
    exact False.elim (hs (NN n) (by rw [ptree_fringe]; exact List.Mem.head _))
  · simp only [ptree_head,NN,symbol.NT.injEq] at hh
    subst t
    rw [valid_ptree] at hv
    refine ⟨l,cs,rfl,hv.2.1,fun q hq => ⟨hv.2.2 q hq,(fringe_tokens _).mpr ?_⟩⟩
    rw [ptree_fringe] at hs
    intro u hu
    apply hs
    clear hs hv hf
    induction cs with
    | nil => contradiction
    | cons a cs ih =>
      rw [MAP,List.map_cons,FLAT,List.mem_append]
      rcases List.mem_cons.mp hq with rfl|hm
      · exact .inl hu
      · exact .inr (ih hm)

end Aux.M8PartD
namespace cmlPtreeConversionProps
open HOL ast tokens gram grammar mlstring «namespace» cmlPtreeConversion tokenUtils Aux.M8PartD
variable {α : Type} [Nonempty α]

/- HOL4: ∀id. user_expressible_tyname id ⇒
          valid_ptree cmlG (tyname_to_AST id) ∧
          ptree_head (tyname_to_AST id) = NN nTyOp -/
theorem tyname_validptree {β : Type} [Nonempty β] :
    ∀ id, user_expressible_tyname id →
              valid_ptree cmlG (tyname_to_AST id : PT α) ∧
              ptree_head (tyname_to_AST id : PT β) = NN nTyOp := by
  intro i _
  cases i <;> constructor
  · simp [tyname_to_AST,ND,LF,valid_ptree,IN,gramProps.cmlG_FDOM,LIST_TO_SET,
      gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.1,gramProps.cmlG_applied.2.1,INSERT,UNION,MAP,ptree_head,NN,TK]
  · rfl
  · simp [tyname_to_AST,ND,LF,valid_ptree,IN,gramProps.cmlG_FDOM,LIST_TO_SET,
      gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.1,INSERT,MAP,ptree_head,NN,TK]
  · rfl

/- HOL4: ∀i. user_expressible_tyname i ⇒ destTyvarPT (tyname_to_AST i) = NONE -/
theorem destTyvarPT_tyname_to_AST :
    ∀ i, user_expressible_tyname i → destTyvarPT (tyname_to_AST i : PT α) = none := by
  intro i _; cases i <;> rfl

/- HOL4: (∀ty.
     user_expressible_type ty ⇒
       ptree_Type nType (type_to_AST ty : α PT) = SOME ty ∧
       valid_ptree cmlG (type_to_AST ty : α PT) ∧
       ptree_head (type_to_AST ty : α PT) = NN nType) ∧
   (∀tys.
     EVERY user_expressible_type tys ∧ tys ≠ [] ⇒
       ptree_TypeList1 (typel_to_AST tys : α PT) = SOME tys ∧
       valid_ptree cmlG (typel_to_AST tys : α PT) ∧
       ptree_head (typel_to_AST tys : α PT) = NN nTypeList1) ∧
   (∀tys.
     EVERY user_expressible_type tys ∧ tys ≠ [] ⇒
       ptree_PType (typel_to_AST_PType tys : α PT) = SOME tys ∧
       valid_ptree cmlG (typel_to_AST_PType tys : α PT) ∧
       ptree_head (typel_to_AST_PType tys : α PT) = NN nPType) -/
set_option maxHeartbeats 5000000 in
theorem types_inverted :
    (∀ ty,
         user_expressible_type ty →
           ptree_Type nType (type_to_AST ty : PT α) = some ty ∧
           valid_ptree cmlG (type_to_AST ty : PT α) ∧
           ptree_head (type_to_AST ty : PT α) = NN nType) ∧
       (∀ tys,
         EVERY user_expressible_type tys ∧ tys ≠ [] →
           ptree_TypeList1 (typel_to_AST tys : PT α) = some tys ∧
           valid_ptree cmlG (typel_to_AST tys : PT α) ∧
           ptree_head (typel_to_AST tys : PT α) = NN nTypeList1) ∧
       (∀ tys,
         EVERY user_expressible_type tys ∧ tys ≠ [] →
           ptree_PType (typel_to_AST_PType tys : PT α) = some tys ∧
           valid_ptree cmlG (typel_to_AST_PType tys : PT α) ∧
           ptree_head (typel_to_AST_PType tys : PT α) = NN nPType) := by
  have every (ts : List ast_t) (h : ∀ t ∈ ts, user_expressible_type t) : EVERY user_expressible_type ts := by
    induction ts with
    | nil => trivial
    | cons x xs ih => exact ⟨h _ (by simp),ih (fun u hu => h u (by simp [hu]))⟩
  rw [and_comm (b := (∀ tys, EVERY user_expressible_type tys ∧ tys ≠ [] →
           ptree_PType (typel_to_AST_PType tys : PT α) = some tys ∧
           valid_ptree cmlG (typel_to_AST_PType tys : PT α) ∧
           ptree_head (typel_to_AST_PType tys : PT α) = NN nPType))]
  apply type_to_AST.mutual_induct
  case case7 => simp
  case case10 => simp
  case' case1 => intro s _
  case' case2 =>
    rintro a b ha hb h
    rw [user_expressible_type] at h
    obtain ⟨ea,va,pa⟩ := ha h.1
    obtain ⟨eb,vb,pb⟩ := hb h.2
  case' case3 =>
    intro n _
    have en := tyname_inverted (α := α) n trivial
    obtain ⟨vn,pn⟩ := tyname_validptree (α := α) (β := α) n trivial
  case' case4 =>
    intro t n ht h
    rw [user_expressible_type] at h
    obtain ⟨et,vt,pt⟩ := ht (h.1 _ (by simp))
    have en := tyname_inverted (α := α) n trivial
    obtain ⟨vn,pn⟩ := tyname_validptree (α := α) (β := α) n trivial
  case' case5 =>
    intro t ts n ne ht hs h
    rw [user_expressible_type] at h
    obtain ⟨et,vt,pt⟩ := ht (h.1 _ (by simp))
    obtain ⟨es,vs,ps⟩ := hs ⟨every _ (fun u hu => h.1 u (by simp [hu])),ne⟩
    have en := tyname_inverted (α := α) n trivial
    obtain ⟨vn,pn⟩ := tyname_validptree (α := α) (β := α) n trivial
    rw [type_to_AST.eq_5 _ _ _ ne]
  case' case6 =>
    intro ts hs h
    rw [user_expressible_type] at h
    obtain ⟨es,vs,ps⟩ := hs ⟨every _ h.1,by intro he; simp [he] at h⟩
    have tup : tuplify ts = some (Attup ts) := by
      rcases ts with _|⟨_,_|⟨_,_⟩⟩ <;> first | rfl | simp at h
  case' case8 | case11 =>
    rintro t ht ⟨h,_⟩
    obtain ⟨et,vt,pt⟩ := ht h.1
  case' case9 | case12 =>
    rintro t ts ne ht hs ⟨h,_⟩
    obtain ⟨et,vt,pt⟩ := ht h.1
    obtain ⟨es,vs,ps⟩ := hs ⟨h.2,ne⟩
    first | rw [typel_to_AST.eq_3 _ _ ne] | rw [typel_to_AST_PType.eq_3 _ _ ne]
  all_goals
    try have dn := destTyvarPT_tyname_to_AST (α := α) n trivial
    try simp [ptree_head,NN,tuplify,destTyvarPT] at *
    simp [type_to_AST,typel_to_AST,typel_to_AST_PType,ND,LF,ptree_Type,
      ptree_PType,ptree_TypeList1,ptree_Typelist2,destTyvarPT_tyname_to_AST,
      user_expressible_tyname,destTyvarPT,OPTION_BIND,OPTION_MAP,OPTION_CHOICE,
      OPTION_IGNORE_BIND,OPTION_GUARD,tokcheck,destLf,tokenUtils.destTOK,tuplify,
      valid_ptree,ptree_head,MAP,gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.1,
      gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      gramProps.cmlG_applied.2.2.2.2.2.2.1,
      gramProps.cmlG_applied.2.2.2.2.2.1,
      IN,gramProps.cmlG_FDOM,UNION,LIST_TO_SET,NN,TK, *]

/- HOL4: INJ type_to_AST
       { t | user_expressible_type t }
       { ast | valid_ptree cmlG ast ∧ ptree_head ast = NN nType } -/
theorem type_to_AST_injection :
    INJ (type_to_AST (α := α)) user_expressible_type
      (fun pt => valid_ptree cmlG pt ∧ ptree_head pt = NN nType) := by
  have f := (types_inverted (α := α)).1
  refine ⟨fun t h => (f t h).2,?_⟩
  intro x y hx hy eq
  have h := (f x hx).1
  rw [eq,(f y hy).1] at h
  exact (Option.some.inj h).symm

/- HOL4: ∀t. user_expressible_type t ⇒
       ∃pt. valid_ptree cmlG pt ∧ ptree_head pt = NN nType ∧
            ptree_Type nType pt = SOME t -/
theorem ptree_Type_surjection :
    ∀ t, user_expressible_type t →
           ∃ pt : PT α, valid_ptree cmlG pt ∧ ptree_head pt = NN nType ∧
                ptree_Type nType pt = some t := by
  intro t ht
  obtain ⟨a,b,c⟩ := (types_inverted (α := α)).1 t ht
  exact ⟨_, b,c,a⟩

/- HOL4: (ptree_head pt = TOK sym ⇔ ?l. pt = Lf (TOK sym,l)) ∧
    (TOK sym = ptree_head pt ⇔ ?l. pt = Lf (TOK sym,l)) -/
theorem ptree_head_TOK {β γ : Type} [Nonempty β] [Nonempty γ] :
    ∀ (pt : parsetree α β γ) sym,
    (ptree_head pt = TOK sym ↔ ∃ l, pt = Lf (TOK sym,l)) ∧
        (TOK sym = ptree_head pt ↔ ∃ l, pt = Lf (TOK sym,l)) := by
  rintro (⟨⟨t,l⟩⟩|⟨⟨n,l⟩,cs⟩) sym <;> simp [ptree_head,eq_comm]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nUQTyOp) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃utyop. ptree_UQTyop pt = SOME utyop -/
theorem UQTyOp_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nUQTyOp) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ utyop, ptree_UQTyop pt = some utyop := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.1] at r
  simp only [IN, UNION, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩ | ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩
  all_goals
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_UQTyop,destLf,tokenUtils.destTOK,destAlphaT,destSymbolT,
      OPTION_BIND,OPTION_CHOICE]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTyOp) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃tyop. ptree_Tyop pt = SOME tyop ∧ user_expressible_tyname tyop -/
theorem TyOp_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTyOp) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ tyop, ptree_Tyop pt = some tyop ∧ user_expressible_tyname tyop := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, INSERT, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨q,_,rfl,hq,rfl⟩ | ⟨path,m,⟨q,_,rfl,hq,rfl⟩,_⟩
  · obtain ⟨vq,ys,fy⟩ := v q (by simp)
    obtain ⟨z,hz⟩ := UQTyOp_OK q ys ⟨vq,hq,fy⟩
    obtain ⟨_,_,rfl,_⟩ := production (n := nUQTyOp) (p := q) (xs := ys) ⟨vq,hq,fy⟩
    simp [ptree_Tyop,hz,OPTION_BIND,OPTION_CHOICE,destLf,user_expressible_tyname]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_Tyop,ptree_UQTyop,OPTION_BIND,OPTION_CHOICE,destLf,
      tokenUtils.destTOK,destLongidT,user_expressible_tyname]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTyvarN) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃tyvn. ptree_TyvarN pt = SOME tyvn -/
theorem TyvarN_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTyvarN) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ tyvn, ptree_TyvarN pt = some tyvn := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.1] at r
  simp only [IN, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩
  all_goals
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_TyvarN,destTyvarPT]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTyVarList) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃tyvnms. ptree_linfix nTyVarList CommaT ptree_TyvarN pt = SOME tyvnms -/
theorem TyVarList_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTyVarList) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ tyvnms, ptree_linfix nTyVarList CommaT ptree_TyvarN pt = some tyvnms := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  intro xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := TyvarN_OK a0 xs0 ⟨v0,h0,f0⟩
    simp [ptree_linfix,e0,OPTION_BIND]
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := ih a0 (by simp; omega) xs0 ⟨v0,h0,f0⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
    obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
    obtain ⟨z2,e2⟩ := TyvarN_OK a2 xs2 ⟨v2,h2,f2⟩
    simp [ptree_linfix,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTypeName) ∧
    MAP TOK toks = ptree_fringe pt ⇒
    ∃tn. ptree_TypeName pt = SOME tn -/
theorem TypeName_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nTypeName) ∧
        MAP TOK toks = ptree_fringe pt →
        ∃ tn, ptree_TypeName pt = some tn := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.1] at r
  simp only [IN, INSERT, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,rfl⟩⟩⟩⟩ |
    ⟨_, ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩,_⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := UQTyOp_OK a0 xs0 ⟨v0,h0,f0⟩
    simp [ptree_TypeName,e0,OPTION_BIND]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := TyVarList_OK a1 xs1 ⟨v1,h1,f1⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
    obtain ⟨v3,xs3,f3⟩ := v a3 (by simp)
    obtain ⟨z3,e3⟩ := UQTyOp_OK a3 xs3 ⟨v3,h3,f3⟩
    simp [ptree_TypeName,e3,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := UQTyOp_OK a1 xs1 ⟨v1,h1,f1⟩
    simp [ptree_TypeName,e1,destTyvarPT,OPTION_BIND]

/- HOL4: tl <> [] ⇒
   ∃t. tuplify tl = SOME t ∧
       (EVERY user_expressible_type tl ⇒ user_expressible_type t) -/
theorem tuplify_OK :
    ∀ tl,
    tl ≠ [] →
       ∃ t, tuplify tl = some t ∧
           (EVERY user_expressible_type tl → user_expressible_type t) := by
  rintro (_|⟨t,_|⟨u,ts⟩⟩) h
  · contradiction
  · exact ⟨_,rfl,fun g => g.1⟩
  · refine ⟨_,rfl,fun g => ?_⟩
    rw [user_expressible_type]
    have aux (l : List ast_t) (q : EVERY user_expressible_type l) : ∀ x ∈ l, user_expressible_type x := by
      induction l with
      | nil => simp
      | cons a b ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h'
        · exact q.1
        · exact ih q.2 x h'
    exact ⟨aux _ g, by simp⟩

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ⇒
    (N ∈ {nType; nDType; nTbase} ∧
     ptree_head pt = NT (mkNT N)
       ⇒
     ∃t. ptree_Type N pt = SOME t ∧ user_expressible_type t) ∧
    (ptree_head pt = NT (mkNT nPType) ⇒
     ∃tl. ptree_PType pt = SOME tl ∧ tl <> [] ∧
          EVERY user_expressible_type tl) ∧
    (ptree_head pt = NT (mkNT nTypeList1) ⇒
     ∃tl. ptree_TypeList1 pt = SOME tl ∧ EVERY user_expressible_type tl) ∧
    (ptree_head pt = NT (mkNT nTypeList2) ⇒
     ∃tl. ptree_Typelist2 pt = SOME tl ∧ EVERY user_expressible_type tl) -/
set_option maxHeartbeats 2000000 in
theorem Type_OK0 :
    ∀ N (pt : PT α) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt →
        (N ∈ [nType, nDType, nTbase] ∧
         ptree_head pt = NT (mkNT N)
           →
         ∃ t, ptree_Type N pt = some t ∧ user_expressible_type t) ∧
        (ptree_head pt = NT (mkNT nPType) →
         ∃ tl, ptree_PType pt = some tl ∧ tl ≠ [] ∧
              EVERY user_expressible_type tl) ∧
        (ptree_head pt = NT (mkNT nTypeList1) →
         ∃ tl, ptree_TypeList1 pt = some tl ∧ EVERY user_expressible_type tl) ∧
        (ptree_head pt = NT (mkNT nTypeList2) →
         ∃ tl, ptree_Typelist2 pt = some tl ∧ EVERY user_expressible_type tl) := by
  have allmem (l : List ast_t) (h : EVERY user_expressible_type l) : ∀ x ∈ l, user_expressible_type x := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [h.1]; exact ih h.2
  intro N p
  induction p using WellFounded.induction (show WellFounded (fun a b : PT α => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) generalizing N with
  | h p ih =>
  rintro xs ⟨hv,hf⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨hm,hh⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · obtain ⟨l,cs,rfl,r,v⟩ := production (n := nType) (p := p) (xs := xs) ⟨hv,hh,hf⟩
      rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.1] at r
      simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
        ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
      · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0,ne,u0⟩ := (ih a0 (by simp; omega) nPType xs0 ⟨v0,f0⟩).2.1 h0
        obtain ⟨ty,et,ut⟩ := tuplify_OK z0 ne
        simp [ptree_Type,e0,OPTION_BIND,et,ut u0]
      · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0,ne,u0⟩ := (ih a0 (by simp; omega) nPType xs0 ⟨v0,f0⟩).2.1 h0
        obtain ⟨ty,et,ut⟩ := tuplify_OK z0 ne
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
        obtain ⟨z2,e2,u2⟩ := (ih a2 (by simp; omega) nType xs2 ⟨v2,f2⟩).1 ⟨by simp,h2⟩
        simp [ptree_Type,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,et,ut u0,user_expressible_type,u2]
    · obtain ⟨l,cs,rfl,r,v⟩ := production (n := nDType) (p := p) (xs := xs) ⟨hv,hh,hf⟩
      rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
      simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
        ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nDType xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
        obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1,u1⟩ := TyOp_OK a1 xs1 ⟨v1,h1,f1⟩
        simp [ptree_Type,e1,e0,OPTION_BIND,user_expressible_type,u0,u1]
      · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nTbase xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
        simp [ptree_Type,e0,u0]
    · obtain ⟨l,cs,rfl,r,v⟩ := production (n := nTbase) (p := p) (xs := xs) ⟨hv,hh,hf⟩
      rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
      simp only [IN, UNION, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ((⟨_, ⟨a0,_,rfl,h0,rfl⟩,_⟩ |
        ⟨a0,_,rfl,h0,rfl⟩) |
        ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,rfl⟩⟩⟩⟩) |
        ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        simp [ptree_Type,destTyvarPT,OPTION_MAP,OPTION_CHOICE,destTyvarPT,user_expressible_type]
      · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0,u0⟩ := TyOp_OK a0 xs0 ⟨v0,h0,f0⟩
        obtain ⟨_,_,rfl,_⟩ := production (p := a0) (n := nTyOp) (xs := xs0) ⟨v0,h0,f0⟩
        simp [ptree_Type,e0,OPTION_MAP,OPTION_CHOICE,destTyvarPT,user_expressible_type,u0]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1,u1⟩ := (ih a1 (by simp; omega) nTypeList2 xs1 ⟨v1,f1⟩).2.2.2 h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        obtain ⟨v3,xs3,f3⟩ := v a3 (by simp)
        obtain ⟨z3,e3,u3⟩ := TyOp_OK a3 xs3 ⟨v3,h3,f3⟩
        simp [ptree_Type,e3,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,user_expressible_type,u3]
        exact allmem z1 u1
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1,u1⟩ := (ih a1 (by simp; omega) nType xs1 ⟨v1,f1⟩).1 ⟨by simp,h1⟩
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        simp [ptree_Type,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,u1]
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (n := nPType) (p := p) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩ |
      ⟨a0,_,rfl,h0,rfl⟩
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nDType xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
      obtain ⟨z2,e2,ne,u2⟩ := (ih a2 (by simp; omega) nPType xs2 ⟨v2,f2⟩).2.1 h2
      simp [ptree_PType,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,EVERY,u0,u2]
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nDType xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
      simp [ptree_PType,e0,OPTION_BIND,EVERY,u0]
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (n := nTypeList1) (p := p) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nType xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
      simp [ptree_TypeList1,e0,OPTION_BIND,EVERY,u0]
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nType xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
      obtain ⟨z2,e2,u2⟩ := (ih a2 (by simp; omega) nTypeList1 xs2 ⟨v2,f2⟩).2.2.1 h2
      simp [ptree_TypeList1,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,EVERY,u0,u2]
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (n := nTypeList2) (p := p) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0,u0⟩ := (ih a0 (by simp; omega) nType xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
      obtain ⟨z2,e2,u2⟩ := (ih a2 (by simp; omega) nTypeList1 xs2 ⟨v2,f2⟩).2.2.1 h2
      simp [ptree_Typelist2,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,EVERY,u0,u2]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nType ⇒
  ∃t. ptree_Type nType pt = SOME t ∧ user_expressible_type t -/
theorem Type_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nType →
      ∃ t, ptree_Type nType pt = some t ∧ user_expressible_type t := by
  rintro pt toks ⟨h,m,k⟩
  exact (Type_OK0 nType pt toks ⟨h,m⟩).1 ⟨by simp,k⟩

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nV) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃i. ptree_V pt = SOME i -/
theorem V_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nV) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ i, ptree_V pt = some i := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.1] at r
  simp only [IN, UNION, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩ | ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩
  all_goals
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_V,destLf,tokenUtils.destTOK,OPTION_BIND,destAlphaT,destSymbolT,
      OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nFQV) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃i. ptree_FQV pt = SOME i -/
theorem FQV_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nFQV) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ i, ptree_FQV pt = some i := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, INSERT, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨q,_,rfl,hq,rfl⟩ | ⟨path,m,⟨q,_,rfl,hq,rfl⟩,_⟩
  · obtain ⟨vq,ys,fy⟩ := v q (by simp)
    obtain ⟨z,hz⟩ := V_OK q ys ⟨vq,hq,fy⟩
    simp [ptree_FQV,hz,OPTION_BIND,OPTION_MAP,OPTION_CHOICE,destLf]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_FQV,ptree_V,OPTION_BIND,OPTION_MAP,OPTION_CHOICE,destLf,
      tokenUtils.destTOK,destLongidT]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nUQConstructorName) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃i. ptree_UQConstructorName pt = SOME i -/
theorem UQConstructorName_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nUQConstructorName) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ i, ptree_UQConstructorName pt = some i := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.1] at r
  simp only [IN, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩
  all_goals
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_UQConstructorName,destLf,tokenUtils.destTOK,OPTION_BIND,destAlphaT]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nConstructorName) ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃i. ptree_ConstructorName pt = SOME i -/
theorem ConstructorName_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NT (mkNT nConstructorName) ∧
        MAP TK toks = ptree_fringe pt →
        ∃ i, ptree_ConstructorName pt = some i := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, INSERT, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨q,_,rfl,hq,rfl⟩ | ⟨path,m,⟨q,_,rfl,hq,rfl⟩,_⟩
  · obtain ⟨vq,ys,fy⟩ := v q (by simp)
    obtain ⟨z,hz⟩ := UQConstructorName_OK q ys ⟨vq,hq,fy⟩
    simp [ptree_ConstructorName,hz,OPTION_BIND,OPTION_CHOICE,destLf]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_ConstructorName,ptree_UQConstructorName,OPTION_BIND,OPTION_CHOICE,destLf,
      tokenUtils.destTOK,destLongidT]

/- HOL4: N ∈ {nMultOps; nAddOps; nListOps; nRelOps; nCompOps} ∧ valid_ptree cmlG pt ∧
    MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NT (mkNT N) ⇒
    ∃opv. ptree_Op pt = SOME opv -/
theorem Ops_OK0 {β : Type} [Nonempty β] :
    ∀ N (pt : PT α) toks,
    N ∈ [nMultOps, nAddOps, nListOps, nRelOps, nCompOps] ∧ valid_ptree cmlG pt ∧
        MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NT (mkNT N) →
        ∃ opv, ptree_Op (α := β) pt = some opv := by
  rintro N p xs ⟨hm,hv,hf,hh⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nMultOps) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, INSERT, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a,_,rfl,ha,rfl⟩|⟨a,_,rfl,ha,rfl⟩|⟨a,_,rfl,ha,rfl⟩|⟨s,⟨a,_,rfl,ha,rfl⟩,hs⟩
    all_goals
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
      simp [ptree_Op,singleSymP,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,destSymbolT,
        OPTION_BIND,OPTION_IGNORE_BIND,OPTION_CHOICE,OPTION_GUARD,mkNT, *]
      <;> split <;> simp_all
  · obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nAddOps) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at r
    simp only [IN, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨s,⟨a,_,rfl,ha,rfl⟩,hs⟩
    all_goals
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
      simp [ptree_Op,singleSymP,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,destSymbolT,
        OPTION_BIND,OPTION_IGNORE_BIND,OPTION_CHOICE,OPTION_GUARD,mkNT, *]
      <;> split <;> simp_all
  · obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nListOps) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨s,⟨a,_,rfl,ha,rfl⟩,hs⟩
    all_goals
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
      simp [ptree_Op,singleSymP,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,destSymbolT,
        OPTION_BIND,OPTION_IGNORE_BIND,OPTION_CHOICE,OPTION_GUARD,mkNT, *]
      <;> split <;> simp_all
  · obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nRelOps) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, UNION, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨s,⟨a,_,rfl,ha,rfl⟩,hs⟩|⟨a,_,rfl,ha,rfl⟩
    all_goals
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
      simp [ptree_Op,singleSymP,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,destSymbolT,
        OPTION_BIND,OPTION_IGNORE_BIND,OPTION_CHOICE,OPTION_GUARD,mkNT, *]
      <;> split <;> simp_all
  · obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nCompOps) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a,_,rfl,ha,rfl⟩|⟨a,_,rfl,ha,rfl⟩
    all_goals
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
      simp [ptree_Op,singleSymP,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,destSymbolT,
        OPTION_BIND,OPTION_IGNORE_BIND,OPTION_CHOICE,OPTION_GUARD,mkNT, *]
      <;> split <;> simp_all

/- HOL4: ∀l1 l2. MAP TK l1 = MAP TK l2 ⇔ l1 = l2 -/
theorem MAP_TK11 :
    ∀ l1 l2, MAP TK l1 = MAP TK l2 ↔ l1 = l2 := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [MAP]
  | cons x xs ih =>
    intro r
    cases r <;> simp [MAP,TK] at *
    intro _; exact ih _

/- HOL4: ptree_head pt = NN nOpID ∧ MAP TK toks = ptree_fringe pt ∧
    valid_ptree cmlG pt ⇒
    ∃astv. ptree_OpID pt = SOME astv ∧
           ((∃cnm. astv = Con cnm []) ∨
            (∃v. astv = Var v)) -/
theorem OpID_OK :
    ∀ (pt : PT α) toks,
    ptree_head pt = NN nOpID ∧ MAP TK toks = ptree_fringe pt ∧
        valid_ptree cmlG pt →
        ∃ astv, ptree_OpID pt = some astv ∧
               ((∃ cnm, astv = Con cnm []) ∨
                (∃ v, astv = Var v)) := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nOpID) (xs := xs) ⟨h.2.2,h.1,h.2.1⟩
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, UNION, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with (((⟨_,s,⟨a,_,rfl,ha,rfl⟩,_⟩|⟨s,⟨a,_,rfl,ha,rfl⟩,_⟩)|⟨s,⟨a,_,rfl,ha,rfl⟩,_⟩)|⟨a,_,rfl,ha,rfl⟩)|⟨a,_,rfl,ha,rfl⟩
  all_goals obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
  all_goals try by_cases hs : explode s = HOL.lit "::"
  all_goals
    simp [ptree_OpID,destAlphaT,destSymbolT,destLongidT,OPTION_BIND,OPTION_CHOICE,
      isConstructor,isSymbolicConstructor,ifM, *]
    <;> first
      | (cases ho : oHD (explode s) <;> simp <;>
         rename_i c
         by_cases hc : isAlpha c ∧ isUpper c <;> simp [hc])
      | (split <;> simp)

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ⇒
    (N ∈ {nPattern; nPtuple; nPapp; nPbase; nPcons; nPConApp; nPas} ∧
    ptree_head pt = NT (mkNT N) ⇒
     ∃p. ptree_Pattern N pt = SOME p) ∧
    (ptree_head pt = NN nPatternList ⇒
     ∃pl. ptree_Plist pt = SOME pl ∧ pl <> []) -/
theorem Pattern_OK0 :
    ∀ N (pt : PT α) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt →
        (N ∈ [nPattern, nPtuple, nPapp, nPbase, nPcons, nPConApp, nPas] ∧
        ptree_head pt = NT (mkNT N) →
         ∃ p, ptree_Pattern N pt = some p) ∧
        (ptree_head pt = NN nPatternList →
         ∃ pl, ptree_Plist pt = some pl ∧ pl ≠ []) := by
  intro N p
  induction p using WellFounded.induction (show WellFounded (fun a b : PT α => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) generalizing N with
  | h p ih =>
  rintro xs ⟨hv,hf⟩
  have key : ∀ n, ptree_head p = NT (mkNT n) → ∃ l cs, p = Nd (mkNT n,l) cs ∧
      IN (MAP ptree_head cs) (FAPPLY cmlG.rules (mkNT n)) ∧
      (∀ q ∈ cs, ∃ ys, valid_ptree cmlG q ∧ MAP TK ys = ptree_fringe q) ∧
      (∀ q ∈ cs, ∀ M, M ∈ [nPattern, nPtuple, nPapp, nPbase, nPcons, nPConApp, nPas] →
        ptree_head q = NN M → ∃ t, ptree_Pattern M q = some t) ∧
      (∀ q ∈ cs, ptree_head q = NN nPatternList → ∃ pl, ptree_Plist q = some pl ∧ pl ≠ []) := by
    intro n hn
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := n) (xs := xs) ⟨hv,hn,hf⟩
    have lt : ∀ q ∈ cs, sizeOf q < sizeOf (Nd (mkNT n,l) cs : PT α) := by
      intro q hq
      have := List.sizeOf_lt_of_mem hq
      simp; omega
    refine ⟨l,cs,rfl,r,fun q hq => ?_,fun q hq M hM hh => ?_,fun q hq hh => ?_⟩
    · obtain ⟨a,ys,b⟩ := v q hq; exact ⟨ys,a,b⟩
    · obtain ⟨a,ys,b⟩ := v q hq; exact (ih q (lt q hq) M ys ⟨a,b⟩).1 ⟨hM,hh⟩
    · obtain ⟨a,ys,b⟩ := v q hq; exact (ih q (lt q hq) nPattern ys ⟨a,b⟩).2 hh
  refine ⟨?_,?_⟩
  · rintro ⟨hm,hh⟩
    obtain ⟨l,cs,rfl,r,v,hP,hL⟩ := key N hh
    clear ih key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- nPattern
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPas (by simp) h0
        simp [ptree_Pattern,e0]
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPas (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨ys,v2,f2⟩ := v a2 (by simp)
        obtain ⟨z2,e2,_⟩ := Type_OK a2 ys ⟨v2,f2,h2⟩
        simp [ptree_Pattern,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · -- nPtuple
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ | ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        simp [ptree_Pattern,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1,n1⟩ := hL a1 (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        rcases z1 with _|⟨x,_|⟨y,z⟩⟩
        · contradiction
        all_goals simp [ptree_Pattern,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · -- nPapp
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPConApp (by simp) h0
        obtain ⟨z1,e1⟩ := hP a1 (by simp) nPbase (by simp) h1
        simp [ptree_Pattern,e0,e1,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPbase (by simp) h0
        simp [ptree_Pattern,e0]
    · -- nPbase
      simp only [gramProps.cmlG_applied, IN, INSERT, UNION, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩ |
        ((((((⟨_,⟨a0,_,rfl,h0,rfl⟩,_⟩ | ⟨_,⟨a0,_,rfl,h0,rfl⟩,_⟩) | ⟨_,⟨a0,_,rfl,h0,rfl⟩,_⟩) |
          ⟨a0,_,rfl,h0,rfl⟩) | ⟨a0,_,rfl,h0,rfl⟩) | ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩) |
          ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩) | ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := V_OK a0 ys ⟨v0,h0,f0⟩
        simp [ptree_Pattern,e0,OPTION_BIND]
        cases ptree_Pattern nPtuple a0 <;> cases ptree_ConstructorName a0 <;> simp [OPTION_CHOICE]
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := ConstructorName_OK a0 ys ⟨v0,h0,f0⟩
        simp [ptree_Pattern,e0,OPTION_BIND]
        cases ptree_Pattern nPtuple a0 <;> simp [OPTION_CHOICE]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        simp [ptree_Pattern,ptree_ConstructorName,ptree_V,destIntT,destStringT,destCharT,tokcheck,destLf,tokenUtils.destTOK,OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        simp [ptree_Pattern,ptree_ConstructorName,ptree_V,destIntT,destStringT,destCharT,tokcheck,destLf,tokenUtils.destTOK,OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        simp [ptree_Pattern,ptree_ConstructorName,ptree_V,destIntT,destStringT,destCharT,tokcheck,destLf,tokenUtils.destTOK,OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPtuple (by simp) h0
        simp [ptree_Pattern,e0,OPTION_CHOICE]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        simp [ptree_Pattern,ptree_ConstructorName,ptree_V,destIntT,destStringT,destCharT,tokcheck,destLf,tokenUtils.destTOK,OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        simp [ptree_Pattern,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1,n1⟩ := hL a1 (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        simp [ptree_Pattern,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1,hz⟩ := OpID_OK a1 ys ⟨h1,f1,v1⟩
        rcases hz with ⟨c,rfl⟩ | ⟨w,rfl⟩
        · simp [ptree_Pattern,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND,EtoPat,NULL]
        · cases w <;> simp [ptree_Pattern,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND,EtoPat]
    · -- nPcons
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPapp (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨z2,e2⟩ := hP a2 (by simp) nPcons (by simp) h2
        simp [ptree_Pattern,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPapp (by simp) h0
        simp [ptree_Pattern,e0]
    · -- nPConApp
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := ConstructorName_OK a0 ys ⟨v0,h0,f0⟩
        simp [ptree_Pattern,e0,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPConApp (by simp) h0
        obtain ⟨z1,e1⟩ := hP a1 (by simp) nPbase (by simp) h1
        simp [ptree_Pattern,e0,e1,OPTION_BIND]
    · -- nPas
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := V_OK a0 ys ⟨v0,h0,f0⟩
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨z2,e2⟩ := hP a2 (by simp) nPcons (by simp) h2
        simp [ptree_Pattern,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPcons (by simp) h0
        simp [ptree_Pattern,e0]
  · intro hh
    obtain ⟨l,cs,rfl,r,v,hP,hL⟩ := key nPatternList hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
    · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPattern (by simp) h0
      simp [ptree_Plist,e0,OPTION_BIND]
    · obtain ⟨z0,e0⟩ := hP a0 (by simp) nPattern (by simp) h0
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨z2,e2,_⟩ := hL a2 (by simp) h2
      simp [ptree_Plist,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nPattern ⇒
  ∃p. ptree_Pattern nPattern pt = SOME p -/
theorem Pattern_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nPattern →
      ∃ p, ptree_Pattern nPattern pt = some p := by
  rintro pt toks ⟨h,m,k⟩
  exact (Pattern_OK0 nPattern pt toks ⟨h,m⟩).1 ⟨by simp,k⟩

/- HOL4: ∀l. l <> [] ⇒ ∃e. Eseq_encode l = SOME e -/
theorem Eseq_encode_OK :
    ∀ l, l ≠ [] → ∃ e, Eseq_encode l = some e := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => exact ⟨x,rfl⟩
    | cons y ys =>
      obtain ⟨e,h⟩ := ih (by simp)
      simp [Eseq_encode,h,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧
    ptree_head pt = NT (mkNT nPbaseList1) ⇒
    ∃pl. ptree_PbaseList1 pt = SOME pl ∧ 0 < LENGTH pl -/
theorem PbaseList1_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧
        ptree_head pt = NT (mkNT nPbaseList1) →
        ∃ pl, ptree_PbaseList1 pt = some pl ∧ 0 < LENGTH pl := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : PT α => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  intro xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (xs := xs) (n := nPbaseList1) ⟨h.1,h.2.2,h.2.1⟩
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := (Pattern_OK0 nPbase a0 xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
    simp [ptree_PbaseList1,e0,OPTION_MAP,OPTION_MAP2,LENGTH]
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := (Pattern_OK0 nPbase a0 xs0 ⟨v0,f0⟩).1 ⟨by simp,h0⟩
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1,_⟩ := ih a1 (by simp; omega) xs1 ⟨v1,f1,h1⟩
    simp [ptree_PbaseList1,e1,e0,OPTION_MAP,OPTION_MAP2,LENGTH]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧
   ptree_head pt = NT (mkNT nEliteral) ⇒
   ∃t. ptree_Eliteral pt = SOME t -/
theorem Eliteral_OK [Inhabited α] :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧
       ptree_head pt = NT (mkNT nEliteral) →
       ∃ t, ptree_Eliteral pt = some t := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (xs := xs) (n := nEliteral) ⟨h.1,h.2.2,h.2.1⟩
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, UNION, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with (((⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩ | ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩) | ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩) | ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩) | ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩
  all_goals
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_Eliteral,destLf,tokenUtils.destTOK,OPTION_BIND,HD,LENGTH,destIntT,destCharT,destStringT,destWordT,destFFIT,
      OPTION_CHOICE,OPTION_GUARD,OPTION_IGNORE_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nStructName ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃sl. ptree_StructName pt = SOME sl -/
theorem StructName_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nStructName ∧
        MAP TK toks = ptree_fringe pt →
        ∃ sl, ptree_StructName pt = some sl := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨m,⟨q,_,rfl,hq,rfl⟩,_⟩
  all_goals
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_StructName,destLf,tokenUtils.destTOK,OPTION_BIND,destAlphaT]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nModPath ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃path. ptree_ModPath pt = SOME path -/
theorem ModPath_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nModPath ∧
        MAP TK toks = ptree_fringe pt →
        ∃ path, ptree_ModPath pt = some path := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, INSERT, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨q,_,rfl,hq,rfl⟩ | ⟨path,m,⟨q,_,rfl,hq,rfl⟩,_⟩
  · obtain ⟨vq,ys,fy⟩ := v q (by simp)
    obtain ⟨z,hz⟩ := StructName_OK q ys ⟨vq,hq,fy⟩
    simp [ptree_ModPath,hz,OPTION_BIND,OPTION_MAP,OPTION_CHOICE,destLf]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hq
    simp [ptree_ModPath,ptree_StructName,OPTION_BIND,OPTION_MAP,OPTION_CHOICE,destLf,
      tokenUtils.destTOK,destLongidT]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ⇒
    (N ∈ {nE; nEhandle; nElogicOR; nElogicAND; nEtuple; nEmult;
          nEadd; nElistop; nErel; nEcomp; nEbefore; nEtyped; nEapp;
          nEbase} ∧
     ptree_head pt = NT (mkNT N)
       ⇒
     ∃t. ptree_Expr N pt = SOME t) ∧
    (ptree_head pt = NT (mkNT nEseq) ⇒
     ∃el. ptree_Eseq pt = SOME el ∧ el <> []) ∧
    (ptree_head pt = NT (mkNT nPEs) ⇒ ∃pes. ptree_PEs pt = SOME pes) ∧
    (ptree_head pt = NT (mkNT nElist2) ⇒
     ∃el. ptree_Exprlist nElist2 pt = SOME el) ∧
    (ptree_head pt = NT (mkNT nElist1) ⇒
     ∃el. ptree_Exprlist nElist1 pt = SOME el) ∧
    (ptree_head pt = NT (mkNT nLetDecs) ⇒ ∃lds. ptree_LetDecs pt = SOME lds) ∧
    (ptree_head pt = NT (mkNT nPE) ⇒ ∃pe. ptree_PE pt = SOME pe) ∧
    (ptree_head pt = NT (mkNT nLetDec) ⇒ ∃ld. ptree_LetDec pt = SOME ld) ∧
    (ptree_head pt = NT (mkNT nAndFDecls) ⇒
     ∃fds. ptree_AndFDecls pt = SOME fds) ∧
    (ptree_head pt = NT (mkNT nFDecl) ⇒ ∃fd. ptree_FDecl pt = SOME fd) ∧
    (ptree_head pt = NT (mkNT nPEsfx) ⇒
     ∃hp pes. ptree_PEsfx pt = SOME (hp, pes)) -/
theorem E_OK0 :
    ∀ N (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt →
        (N ∈ [nE, nEhandle, nElogicOR, nElogicAND, nEtuple, nEmult,
              nEadd, nElistop, nErel, nEcomp, nEbefore, nEtyped, nEapp,
              nEbase] ∧
         ptree_head pt = NT (mkNT N)
           →
         ∃ t, ptree_Expr N pt = some t) ∧
        (ptree_head pt = NT (mkNT nEseq) →
         ∃ el, ptree_Eseq pt = some el ∧ el ≠ []) ∧
        (ptree_head pt = NT (mkNT nPEs) → ∃ pes, ptree_PEs pt = some pes) ∧
        (ptree_head pt = NT (mkNT nElist2) →
         ∃ el, ptree_Exprlist nElist2 pt = some el) ∧
        (ptree_head pt = NT (mkNT nElist1) →
         ∃ el, ptree_Exprlist nElist1 pt = some el) ∧
        (ptree_head pt = NT (mkNT nLetDecs) → ∃ lds, ptree_LetDecs pt = some lds) ∧
        (ptree_head pt = NT (mkNT nPE) → ∃ pe, ptree_PE pt = some pe) ∧
        (ptree_head pt = NT (mkNT nLetDec) → ∃ ld, ptree_LetDec pt = some ld) ∧
        (ptree_head pt = NT (mkNT nAndFDecls) →
         ∃ fds, ptree_AndFDecls pt = some fds) ∧
        (ptree_head pt = NT (mkNT nFDecl) → ∃ fd, ptree_FDecl pt = some fd) ∧
        (ptree_head pt = NT (mkNT nPEsfx) →
         ∃ hp pes, ptree_PEsfx pt = some (hp, pes)) := by
  have notok : ∀ (q : mlptree) n, ptree_head q = NN n → OPTION_BIND (destLf q) tokenUtils.destTOK = none := by
    rintro (⟨⟨t,l⟩⟩|⟨⟨t,l⟩,cs⟩) n h
    · simp only [ptree_head] at h
      subst h
      simp [destLf,OPTION_BIND,tokenUtils.destTOK,NN]
    · simp [destLf,OPTION_BIND]
  intro N p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) generalizing N with
  | h p ih =>
  rintro xs ⟨hv,hf⟩
  have key : ∀ n, ptree_head p = NT (mkNT n) → ∃ l cs, p = Nd (mkNT n,l) cs ∧
      IN (MAP ptree_head cs) (FAPPLY cmlG.rules (mkNT n)) ∧
      (∀ q ∈ cs, ∃ ys, valid_ptree cmlG q ∧ MAP TK ys = ptree_fringe q) ∧
      (∀ q ∈ cs, ∀ M, M ∈ [nE, nEhandle, nElogicOR, nElogicAND, nEtuple, nEmult,
              nEadd, nElistop, nErel, nEcomp, nEbefore, nEtyped, nEapp, nEbase] →
        ptree_head q = NN M → ∃ t, ptree_Expr M q = some t) ∧
      (∀ q ∈ cs, ptree_head q = NN nEseq → ∃ el, ptree_Eseq q = some el ∧ el ≠ []) ∧
      (∀ q ∈ cs, ptree_head q = NN nPEs → ∃ pes, ptree_PEs q = some pes) ∧
      (∀ q ∈ cs, ptree_head q = NN nElist2 → ∃ el, ptree_Exprlist nElist2 q = some el) ∧
      (∀ q ∈ cs, ptree_head q = NN nElist1 → ∃ el, ptree_Exprlist nElist1 q = some el) ∧
      (∀ q ∈ cs, ptree_head q = NN nLetDecs → ∃ lds, ptree_LetDecs q = some lds) ∧
      (∀ q ∈ cs, ptree_head q = NN nPE → ∃ pe, ptree_PE q = some pe) ∧
      (∀ q ∈ cs, ptree_head q = NN nLetDec → ∃ ld, ptree_LetDec q = some ld) ∧
      (∀ q ∈ cs, ptree_head q = NN nAndFDecls → ∃ fds, ptree_AndFDecls q = some fds) ∧
      (∀ q ∈ cs, ptree_head q = NN nFDecl → ∃ fd, ptree_FDecl q = some fd) ∧
      (∀ q ∈ cs, ptree_head q = NN nPEsfx → ∃ hp pes, ptree_PEsfx q = some (hp, pes)) := by
    intro n hn
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := n) (xs := xs) ⟨hv,hn,hf⟩
    have use : ∀ q ∈ cs, ∃ ys, valid_ptree cmlG q ∧ MAP TK ys = ptree_fringe q := fun q hq => by
      obtain ⟨a,ys,b⟩ := v q hq; exact ⟨ys,a,b⟩
    have lt : ∀ q ∈ cs, sizeOf q < sizeOf (Nd (mkNT n,l) cs : mlptree) := by
      intro q hq
      have := List.sizeOf_lt_of_mem hq
      simp; omega
    have get := fun (q : mlptree) (hq : q ∈ cs) (M : MMLnonT) =>
      ih q (lt q hq) M _ (use q hq).choose_spec
    refine ⟨l,cs,rfl,r,use,fun q hq M hM hh => (get q hq M).1 ⟨hM,hh⟩,
      fun q hq => (get q hq nE).2.1, fun q hq => (get q hq nE).2.2.1,
      fun q hq => (get q hq nE).2.2.2.1, fun q hq => (get q hq nE).2.2.2.2.1,
      fun q hq => (get q hq nE).2.2.2.2.2.1, fun q hq => (get q hq nE).2.2.2.2.2.2.1,
      fun q hq => (get q hq nE).2.2.2.2.2.2.2.1, fun q hq => (get q hq nE).2.2.2.2.2.2.2.2.1,
      fun q hq => (get q hq nE).2.2.2.2.2.2.2.2.2.1, fun q hq => (get q hq nE).2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨hm,hh⟩
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key N hh
    clear ih key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · -- nE
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,a4,_,rfl,h4,a5,_,rfl,h5,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1⟩ := hE a1 (by simp) nE (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        obtain ⟨z3,e3⟩ := hE a3 (by simp) nE (by simp) h3
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h4
        obtain ⟨z5,e5⟩ := hE a5 (by simp) nE (by simp) h5
        simp [ptree_Expr,e1,e3,e5,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1⟩ := hE a1 (by simp) nE (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        obtain ⟨z3,e3⟩ := hPEs a3 (by simp) h3
        simp [ptree_Expr,e1,e3,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1⟩ := Pattern_OK a1 ys ⟨v1,f1,h1⟩
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        obtain ⟨z3,e3⟩ := hE a3 (by simp) nE (by simp) h3
        simp [ptree_Expr,e1,e3,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1⟩ := hE a1 (by simp) nE (by simp) h1
        simp [ptree_Expr,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEhandle (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEhandle
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nElogicOR (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nElogicOR (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨z2,e2⟩ := hPEs a2 (by simp) h2
        simp [ptree_Expr,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · -- nElogicOR
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nElogicOR (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nElogicAND (by simp) h2
        simp [ptree_Expr,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nElogicAND (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nElogicAND
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nElogicAND (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nEtyped (by simp) h2
        simp [ptree_Expr,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEtyped (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEtuple
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hL2 a1 (by simp) h1
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      simp [ptree_Expr,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · -- nEmult
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEmult (by simp) h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1⟩ := Ops_OK0 (β := modN) nMultOps a1 ys ⟨by simp,v1,f1,h1⟩
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nEapp (by simp) h2
        simp [ptree_Expr,e0,e1,e2,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEapp (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEadd
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEadd (by simp) h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1⟩ := Ops_OK0 (β := modN) nAddOps a1 ys ⟨by simp,v1,f1,h1⟩
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nEmult (by simp) h2
        simp [ptree_Expr,e0,e1,e2,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEmult (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nElistop
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEadd (by simp) h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1⟩ := Ops_OK0 (β := modN) nListOps a1 ys ⟨by simp,v1,f1,h1⟩
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nElistop (by simp) h2
        simp [ptree_Expr,e0,e1,e2,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEadd (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nErel
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nErel (by simp) h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1⟩ := Ops_OK0 (β := modN) nRelOps a1 ys ⟨by simp,v1,f1,h1⟩
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nElistop (by simp) h2
        simp [ptree_Expr,e0,e1,e2,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nElistop (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEcomp
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEcomp (by simp) h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1⟩ := Ops_OK0 (β := modN) nCompOps a1 ys ⟨by simp,v1,f1,h1⟩
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nErel (by simp) h2
        simp [ptree_Expr,e0,e1,e2,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nErel (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEbefore
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEbefore (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨z2,e2⟩ := hE a2 (by simp) nEcomp (by simp) h2
        simp [ptree_Expr,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEcomp (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEtyped
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEbefore (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEbefore (by simp) h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        obtain ⟨ys,v2,f2⟩ := v a2 (by simp)
        obtain ⟨z2,e2,_⟩ := Type_OK a2 ys ⟨v2,f2,h2⟩
        simp [ptree_Expr,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · -- nEapp
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEapp (by simp) h0
        obtain ⟨z1,e1⟩ := hE a1 (by simp) nEbase (by simp) h1
        simp [ptree_Expr,e0,e1,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEbase (by simp) h0
        simp [ptree_Expr,e0,OPTION_BIND]
    · -- nEbase
      simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
      rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,a4,_,rfl,h4,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ |
        ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1,n1⟩ := hSeq a1 (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        obtain ⟨w,ew⟩ := Eseq_encode_OK z1 n1
        simp [ptree_Expr,e1,ew,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨z0,e0⟩ := hE a0 (by simp) nEtuple (by simp) h0
        simp [ptree_Expr,e0]
        cases ptree_Eliteral a0 <;> cases ptree_FQV a0 <;> cases ptree_ConstructorName a0 <;> simp [OPTION_BIND,OPTION_CHOICE]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        simp [ptree_Expr,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND]
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := FQV_OK a0 ys ⟨v0,h0,f0⟩
        simp [ptree_Expr,e0]
        cases ptree_Eliteral a0 <;> simp [OPTION_BIND,OPTION_CHOICE]
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := ConstructorName_OK a0 ys ⟨v0,h0,f0⟩
        simp [ptree_Expr,e0]
        cases ptree_Eliteral a0 <;> cases ptree_FQV a0 <;> simp [OPTION_BIND,OPTION_CHOICE]
      · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
        obtain ⟨z0,e0⟩ := Eliteral_OK a0 ys ⟨v0,f0,h0⟩
        simp [ptree_Expr,e0,OPTION_BIND,OPTION_CHOICE]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1⟩ := hLDs a1 (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        obtain ⟨z3,e3,n3⟩ := hSeq a3 (by simp) h3
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h4
        obtain ⟨w,ew⟩ := Eseq_encode_OK z3 n3
        simp [ptree_Expr,e1,e3,ew,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
        simp [ptree_Expr,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨z1,e1⟩ := hL1 a1 (by simp) h1
        obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
        simp [ptree_Expr,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
        obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
        obtain ⟨z1,e1,_⟩ := OpID_OK a1 ys ⟨h1,f1,v1⟩
        simp [ptree_Expr,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND]
  · -- nEseq
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nEseq hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩ | ⟨a0,_,rfl,h0,rfl⟩
    · obtain ⟨z0,e0⟩ := hE a0 (by simp) nE (by simp) h0
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨z2,e2,_⟩ := hSeq a2 (by simp) h2
      simp [ptree_Eseq,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · obtain ⟨z0,e0⟩ := hE a0 (by simp) nE (by simp) h0
      simp [ptree_Eseq,e0,OPTION_BIND]
  · -- nPEs
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nPEs hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
    obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := Pattern_OK a0 ys ⟨v0,f0,h0⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
    obtain ⟨⟨z2,z2'⟩,e2⟩ := hPE a2 (by simp) h2
    simp [ptree_PEs,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · -- nElist2
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nElist2 hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
    obtain ⟨z0,e0⟩ := hE a0 (by simp) nE (by simp) h0
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
    obtain ⟨z2,e2⟩ := hL1 a2 (by simp) h2
    simp [ptree_Exprlist,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · -- nElist1
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nElist1 hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
    · obtain ⟨z0,e0⟩ := hE a0 (by simp) nE (by simp) h0
      simp [ptree_Exprlist,e0,OPTION_BIND]
    · obtain ⟨z0,e0⟩ := hE a0 (by simp) nE (by simp) h0
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨z2,e2⟩ := hL1 a2 (by simp) h2
      simp [ptree_Exprlist,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · -- nLetDecs
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nLetDecs hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | rfl
    · have n0 := notok a0 _ h0
      obtain ⟨z0,e0⟩ := hLD a0 (by simp) h0
      obtain ⟨z1,e1⟩ := hLDs a1 (by simp) h1
      simp only [ptree_LetDecs,tokcheck,n0]
      simp [e0,e1,OPTION_BIND]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hLDs a1 (by simp) h1
      simp [ptree_LetDecs,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND]
    · simp [ptree_LetDecs]
  · -- nPE
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nPE hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,rfl⟩ |
      ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,a4,_,rfl,h4,a5,_,rfl,h5,rfl⟩ |
      ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,rfl⟩ |
      ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hE a1 (by simp) nE (by simp) h1
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨z3,e3⟩ := hPEs a3 (by simp) h3
      simp [ptree_PE,e1,e3,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hE a1 (by simp) nE (by simp) h1
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨z3,e3⟩ := hE a3 (by simp) nE (by simp) h3
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h4
      obtain ⟨⟨z5,z5'⟩,e5⟩ := hPE a5 (by simp) h5
      simp [ptree_PE,e1,e3,e5,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := Pattern_OK a1 ys ⟨v1,f1,h1⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨z3,e3⟩ := hE a3 (by simp) nE (by simp) h3
      simp [ptree_PE,e1,e3,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨⟨z1,z1'⟩,e1⟩ := hPE a1 (by simp) h1
      simp [ptree_PE,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
    · have n0 := notok a0 _ h0
      obtain ⟨z0,e0⟩ := hE a0 (by simp) nElogicOR (by simp) h0
      obtain ⟨hp,pes,e1⟩ := hSfx a1 (by simp) h1
      simp only [ptree_PE,tokcheck,n0]
      simp [e0,e1,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
  · -- nLetDec
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nLetDec hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,rfl⟩ |
      ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := Pattern_OK a1 ys ⟨v1,f1,h1⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨z3,e3⟩ := hE a3 (by simp) nE (by simp) h3
      simp [ptree_LetDec,e1,e3,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hAF a1 (by simp) h1
      simp [ptree_LetDec,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨ys,v1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := ModPath_OK a1 ys ⟨v1,h1,f1⟩
      simp [ptree_LetDec,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]
  · -- nAndFDecls
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nAndFDecls hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,rfl⟩
    · obtain ⟨z0,e0⟩ := hFD a0 (by simp) h0
      simp [ptree_AndFDecls,e0,OPTION_BIND]
    · obtain ⟨z0,e0⟩ := hAF a0 (by simp) h0
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨z2,e2⟩ := hFD a2 (by simp) h2
      simp [ptree_AndFDecls,e0,e2,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · -- nFDecl
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nFDecl hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,rfl⟩ |
      ⟨a0,_,rfl,h0,a1,_,rfl,h1,a2,_,rfl,h2,a3,_,rfl,h3,a4,_,rfl,h4,a5,_,rfl,h5,rfl⟩
    · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := V_OK a0 ys ⟨v0,h0,f0⟩
      obtain ⟨ys1,v1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1,n1⟩ := PbaseList1_OK a1 ys1 ⟨v1,f1,h1⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨z3,e3⟩ := hE a3 (by simp) nE (by simp) h3
      rcases z1 with _|⟨z1,zs⟩
      · simp [LENGTH] at n1
      · simp [ptree_FDecl,e0,e1,e3,oHD,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
    · obtain ⟨ys,v0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := V_OK a0 ys ⟨v0,h0,f0⟩
      obtain ⟨ys1,v1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1,n1⟩ := PbaseList1_OK a1 ys1 ⟨v1,f1,h1⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨ys3,v3,f3⟩ := v a3 (by simp)
      obtain ⟨z3,e3,_⟩ := Type_OK a3 ys3 ⟨v3,f3,h3⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h4
      obtain ⟨z5,e5⟩ := hE a5 (by simp) nE (by simp) h5
      rcases z1 with _|⟨z1,zs⟩
      · simp [LENGTH] at n1
      · simp [ptree_FDecl,e0,e1,e3,e5,oHD,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · -- nPEsfx
    intro hh
    obtain ⟨l,cs,rfl,r,v,hE,hSeq,hPEs,hL2,hL1,hLDs,hPE,hLD,hAF,hFD,hSfx⟩ := key nPEsfx hh
    clear ih key
    simp only [gramProps.cmlG_applied, IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with rfl | ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩ | ⟨a0,_,rfl,h0,a1,_,rfl,h1,rfl⟩
    · exact ⟨False,[],by simp [ptree_PEsfx]⟩
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hPEs a1 (by simp) h1
      exact ⟨True,z1,by simp [ptree_PEsfx,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]⟩
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨z1,e1⟩ := hPEs a1 (by simp) h1
      exact ⟨False,z1,by simp [ptree_PEsfx,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,OPTION_CHOICE]⟩

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nE ⇒ ∃t. ptree_Expr nE pt = SOME t -/
theorem E_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nE → ∃ t, ptree_Expr nE pt = some t := by
  rintro pt toks ⟨h,m,k⟩
  exact (E_OK0 nE pt toks ⟨h,m⟩).1 ⟨by simp,k⟩

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nAndFDecls ⇒
  ∃fds. ptree_AndFDecls pt = SOME fds -/
theorem AndFDecls_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ∧ ptree_head pt = NN nAndFDecls →
      ∃ fds, ptree_AndFDecls pt = some fds := by
  rintro pt toks ⟨h,m,k⟩
  exact (E_OK0 nE pt toks ⟨h,m⟩).2.2.2.2.2.2.2.2.1 k

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nPTbase ∧
   MAP TK toks = ptree_fringe pt ⇒
   ∃ty. ptree_PTbase pt = SOME ty -/
theorem PTbase_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nPTbase ∧
       MAP TK toks = ptree_fringe pt →
       ∃ ty, ptree_PTbase pt = some ty := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, UNION, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with (⟨m,⟨a,_,rfl,ha,rfl⟩,_⟩ | ⟨a,_,rfl,ha,rfl⟩) |
    ⟨a,_,rfl,ha,b,_,rfl,hb,c,_,rfl,hc,rfl⟩
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
    simp [ptree_PTbase,destTyvarPT,OPTION_MAP,OPTION_CHOICE]
  · obtain ⟨va,ys,fa⟩ := v a (by simp)
    obtain ⟨z,hz,_⟩ := TyOp_OK a ys ⟨va,ha,fa⟩
    simp [ptree_PTbase,hz]
    cases destTyvarPT a <;> simp [OPTION_MAP,OPTION_CHOICE]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ha
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp hc
    obtain ⟨vb,ys,fb⟩ := v b (by simp)
    obtain ⟨z,hz,_⟩ := Type_OK b ys ⟨vb,fb,hb⟩
    simp [ptree_PTbase,hz,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND,OPTION_IGNORE_BIND,OPTION_GUARD]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nTbaseList ∧
   MAP TK toks = ptree_fringe pt ⇒
   ∃tys. ptree_TbaseList pt = SOME tys -/
theorem TbaseList_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nTbaseList ∧
       MAP TK toks = ptree_fringe pt →
       ∃ tys, ptree_TbaseList pt = some tys := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : PT α => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  intro xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with rfl |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
  · simp [ptree_TbaseList]
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := PTbase_OK a0 xs0 ⟨v0,h0,f0⟩
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := ih a1 (by simp; omega) xs1 ⟨v1,h1,f1⟩
    simp [ptree_TbaseList,e1,e0,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nDconstructor ∧
  MAP TK toks = ptree_fringe pt
   ⇒
  ∃dc. ptree_Dconstructor pt = SOME dc -/
theorem Dconstructor_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nDconstructor ∧
      MAP TK toks = ptree_fringe pt
       →
      ∃ dc, ptree_Dconstructor pt = some dc := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := UQConstructorName_OK a0 xs0 ⟨v0,h0,f0⟩
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := TbaseList_OK a1 xs1 ⟨v1,h1,f1⟩
    simp [ptree_Dconstructor,e1,e0,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nDtypeCons ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃dtc. ptree_linfix nDtypeCons BarT ptree_Dconstructor pt = SOME dtc -/
theorem DtypeCons_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nDtypeCons ∧
        MAP TK toks = ptree_fringe pt →
        ∃ dtc, ptree_linfix nDtypeCons BarT ptree_Dconstructor pt = some dtc := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  intro xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := Dconstructor_OK a0 xs0 ⟨v0,h0,f0⟩
    simp [ptree_linfix,e0,OPTION_BIND]
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := ih a0 (by simp; omega) xs0 ⟨v0,h0,f0⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
    obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
    obtain ⟨z2,e2⟩ := Dconstructor_OK a2 xs2 ⟨v2,h2,f2⟩
    simp [ptree_linfix,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nDtypeDecl ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃dtd. ptree_DtypeDecl pt = SOME dtd -/
theorem DtypeDecl_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nDtypeDecl ∧
        MAP TK toks = ptree_fringe pt →
        ∃ dtd, ptree_DtypeDecl pt = some dtd := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := TypeName_OK a0 xs0 ⟨v0,h0,f0⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
    obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
    obtain ⟨z2,e2⟩ := DtypeCons_OK a2 xs2 ⟨v2,h2,f2⟩
    simp [ptree_DtypeDecl,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nDtypeDecls ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃td. ptree_linfix nDtypeDecls AndT ptree_DtypeDecl pt = SOME td -/
theorem DtypeDecls_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nDtypeDecls ∧
        MAP TK toks = ptree_fringe pt →
        ∃ td, ptree_linfix nDtypeDecls AndT ptree_DtypeDecl pt = some td := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  intro xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,rfl⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := DtypeDecl_OK a0 xs0 ⟨v0,h0,f0⟩
    simp [ptree_linfix,e0,OPTION_BIND]
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := ih a0 (by simp; omega) xs0 ⟨v0,h0,f0⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
    obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
    obtain ⟨z2,e2⟩ := DtypeDecl_OK a2 xs2 ⟨v2,h2,f2⟩
    simp [ptree_linfix,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nTypeDec ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃td. ptree_TypeDec pt = SOME td -/
theorem TypeDec_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nTypeDec ∧
        MAP TK toks = ptree_fringe pt →
        ∃ td, ptree_TypeDec pt = some td := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := DtypeDecls_OK a1 xs1 ⟨v1,h1,f1⟩
    simp [ptree_TypeDec,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nTypeAbbrevDec ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃td. ptree_TypeAbbrevDec pt = SOME td -/
theorem TypeAbbrevDec_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nTypeAbbrevDec ∧
        MAP TK toks = ptree_fringe pt →
        ∃ td, ptree_TypeAbbrevDec pt = some td := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,rfl⟩⟩⟩⟩
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := TypeName_OK a1 xs1 ⟨v1,h1,f1⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
    obtain ⟨v3,xs3,f3⟩ := v a3 (by simp)
    obtain ⟨z3,e3,_⟩ := Type_OK a3 xs3 ⟨v3,f3,h3⟩
    simp [ptree_TypeAbbrevDec,e3,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nOptTypEqn ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃typopt. ptree_OptTypEqn pt = SOME typopt -/
theorem OptTypEqn_OK :
    ∀ (pt : PT α) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nOptTypEqn ∧
        MAP TK toks = ptree_fringe pt →
        ∃ typopt, ptree_OptTypEqn pt = some typopt := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
    rfl
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1,_⟩ := Type_OK a1 xs1 ⟨v1,f1,h1⟩
    simp [ptree_OptTypEqn,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · simp [ptree_OptTypEqn]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nSpecLine ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃sl. ptree_SpecLine pt = SOME sl -/
theorem SpecLine_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nSpecLine ∧
        MAP TK toks = ptree_fringe pt →
        ∃ sl, ptree_SpecLine pt = some sl := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,rfl⟩⟩⟩⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
    ⟨a0,_,rfl,h0,rfl⟩
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := V_OK a1 xs1 ⟨v1,h1,f1⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
    obtain ⟨v3,xs3,f3⟩ := v a3 (by simp)
    obtain ⟨z3,e3,_⟩ := Type_OK a3 xs3 ⟨v3,f3,h3⟩
    simp [ptree_SpecLine,e3,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := TypeName_OK a1 xs1 ⟨v1,h1,f1⟩
    obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
    obtain ⟨z2,e2⟩ := OptTypEqn_OK a2 xs2 ⟨v2,h2,f2⟩
    simp [ptree_SpecLine,e2,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := Dconstructor_OK a1 xs1 ⟨v1,h1,f1⟩
    simp [ptree_SpecLine,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := TypeDec_OK a0 xs0 ⟨v0,h0,f0⟩
    simp [ptree_SpecLine,e0,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nSpecLineList ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃sl. ptree_SpeclineList pt = SOME sl -/
theorem SpecLineList_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nSpecLineList ∧
        MAP TK toks = ptree_fringe pt →
        ∃ sl, ptree_SpeclineList pt = some sl := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  intro xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
    ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
    rfl
  · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
    obtain ⟨z0,e0⟩ := SpecLine_OK a0 xs0 ⟨v0,h0,f0⟩
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := ih a1 (by simp; omega) xs1 ⟨v1,h1,f1⟩
    simp [ptree_SpeclineList,e1,e0,OPTION_BIND]
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := ih a1 (by simp; omega) xs1 ⟨v1,h1,f1⟩
    simp [ptree_SpeclineList,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_BIND]
  · simp [ptree_SpeclineList]

/- HOL4: valid_ptree cmlG pt ∧ ptree_head pt = NN nSignatureValue ∧
    MAP TK toks = ptree_fringe pt ⇒
    ∃sv. ptree_SignatureValue pt = SOME sv -/
theorem SignatureValue_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ ptree_head pt = NN nSignatureValue ∧
        MAP TK toks = ptree_fringe pt →
        ∃ sv, ptree_SignatureValue pt = some sv := by
  intro p xs h
  obtain ⟨l,cs,rfl,r,v⟩ := production h
  rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
  simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
  rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩
  · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
    obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
    obtain ⟨z1,e1⟩ := SpecLineList_OK a1 xs1 ⟨v1,h1,f1⟩
    obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
    simp [ptree_SignatureValue,e1,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ⇒
     (ptree_head pt = NN nDecl ⇒ ∃d. ptree_Decl pt = SOME d) ∧
     (ptree_head pt = NN nDecls ⇒ ∃d. ptree_Decls pt = SOME d) ∧
     (ptree_head pt = NN nStructure ⇒ ∃d. ptree_Structure pt = SOME d) -/
set_option maxHeartbeats 2000000 in
theorem Decl_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt →
         (ptree_head pt = NN nDecl → ∃ d, ptree_Decl pt = some d) ∧
         (ptree_head pt = NN nDecls → ∃ d, ptree_Decls pt = some d) ∧
         (ptree_head pt = NN nStructure → ∃ d, ptree_Structure pt = some d) := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  rintro xs ⟨hv,hf⟩
  refine ⟨?_,?_,?_⟩
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nDecl) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,rfl⟩⟩⟩⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      ⟨a0,_,rfl,h0,rfl⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      ⟨a0,_,rfl,h0,rfl⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,⟨a4,_,rfl,h4,rfl⟩⟩⟩⟩⟩ |
      ⟨a0,_,rfl,h0,rfl⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := Pattern_OK a1 xs1 ⟨v1,f1,h1⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨v3,xs3,f3⟩ := v a3 (by simp)
      obtain ⟨z3,e3⟩ := E_OK a3 xs3 ⟨v3,f3,h3⟩
      simp [ptree_Decl,e3,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := AndFDecls_OK a1 xs1 ⟨v1,f1,h1⟩
      simp [ptree_Decl,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := TypeDec_OK a0 xs0 ⟨v0,h0,f0⟩
      simp [ptree_Decl,e0,OPTION_BIND,OPTION_CHOICE]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := Dconstructor_OK a1 xs1 ⟨v1,h1,f1⟩
      simp [ptree_Decl,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := TypeAbbrevDec_OK a0 xs0 ⟨v0,h0,f0⟩
      cases ht : ptree_TypeDec a0 <;> simp [ptree_Decl,e0,ht,OPTION_BIND,OPTION_CHOICE]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).2.1 h1
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h2
      obtain ⟨v3,xs3,f3⟩ := v a3 (by simp)
      obtain ⟨z3,e3⟩ := (ih a3 (by simp; omega) xs3 ⟨v3,f3⟩).2.1 h3
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h4
      simp [ptree_Decl,e3,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := (ih a0 (by simp; omega) xs0 ⟨v0,f0⟩).2.2 h0
      simp [ptree_Decl,e0,OPTION_BIND]
      <;> repeat' first | simp [OPTION_CHOICE] | split
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := ModPath_OK a1 xs1 ⟨v1,h1,f1⟩
      simp [ptree_Decl,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nDecls) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      rfl
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := (ih a0 (by simp; omega) xs0 ⟨v0,f0⟩).1 h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).2.1 h1
      obtain ⟨_,_,rfl,_⟩ := production (p := a0) (xs := xs0) (n := nDecl) ⟨v0,h0,f0⟩
      simp [ptree_Decls,e1,e0,OPTION_BIND,tokcheck,destLf]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).2.1 h1
      simp [ptree_Decls,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · simp [ptree_Decls]
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nStructure) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,⟨a3,_,rfl,h3,⟨a4,_,rfl,h4,⟨a5,_,rfl,h5,⟨a6,_,rfl,h6,rfl⟩⟩⟩⟩⟩⟩⟩
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := StructName_OK a1 xs1 ⟨v1,h1,f1⟩
      obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h3
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h4
      obtain ⟨v5,xs5,f5⟩ := v a5 (by simp)
      obtain ⟨z5,e5⟩ := (ih a5 (by simp; omega) xs5 ⟨v5,f5⟩).2.1 h5
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h6
      obtain ⟨l',as,rfl,ra,va⟩ := production (p := a2) (xs := xs2) (n := nOptionalSignatureAscription) ⟨v2,h2,f2⟩
      rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at ra
      simp only [IN,LIST_TO_SET,List.mem_cons,List.not_mem_nil,or_false,MAP,List.map_eq_cons_iff,List.map_eq_nil_iff] at ra
      rcases ra with ⟨t,_,rfl,ht,s,_,rfl,hs,rfl⟩|rfl
      · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp ht
        obtain ⟨vs,ys,fs⟩ := va s (by simp)
        obtain ⟨z,ez⟩ := SignatureValue_OK s ys ⟨vs,hs,fs⟩
        simp [ptree_Structure,e1,e5,ez,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]
      · simp [ptree_Structure,e1,e5,tokcheckl,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND]

/- HOL4: valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt ⇒
    (ptree_head pt = NN nTopLevelDecs ⇒ ∃ts. ptree_TopLevelDecs pt = SOME ts) ∧
    (ptree_head pt = NN nNonETopLevelDecs ⇒
     ∃ts. ptree_NonETopLevelDecs pt = SOME ts) -/
theorem TopLevelDecs_OK :
    ∀ (pt : mlptree) toks,
    valid_ptree cmlG pt ∧ MAP TK toks = ptree_fringe pt →
        (ptree_head pt = NN nTopLevelDecs → ∃ ts, ptree_TopLevelDecs pt = some ts) ∧
        (ptree_head pt = NN nNonETopLevelDecs →
         ∃ ts, ptree_NonETopLevelDecs pt = some ts) := by
  intro p
  induction p using WellFounded.induction (show WellFounded (fun a b : mlptree => sizeOf a < sizeOf b) from (_root_.measure sizeOf).wf) with
  | h p ih =>
  rintro xs ⟨hv,hf⟩
  refine ⟨?_,?_⟩
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nTopLevelDecs) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,⟨a2,_,rfl,h2,rfl⟩⟩⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      rfl
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := E_OK a0 xs0 ⟨v0,f0,h0⟩
      obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h1
      obtain ⟨v2,xs2,f2⟩ := v a2 (by simp)
      obtain ⟨z2,e2⟩ := (ih a2 (by simp; omega) xs2 ⟨v2,f2⟩).1 h2
      simp [ptree_TopLevelDecs,e2,e0,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheck,destLf]
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := (Decl_OK a0 xs0 ⟨v0,f0⟩).1 h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).2 h1
      obtain ⟨_,_,rfl,_⟩ := production (p := a0) (xs := xs0) (n := nDecl) ⟨v0,h0,f0⟩
      simp [ptree_TopLevelDecs,e1,e0,OPTION_BIND,tokcheck,destLf]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).1 h1
      simp [ptree_TopLevelDecs,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · simp [ptree_TopLevelDecs]
  · intro hh
    obtain ⟨l,cs,rfl,r,v⟩ := production (p := p) (n := nNonETopLevelDecs) (xs := xs) ⟨hv,hh,hf⟩
    rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at r
    simp only [IN, LIST_TO_SET, List.mem_cons, List.not_mem_nil, or_false, MAP, List.map_eq_cons_iff, List.map_eq_nil_iff] at r
    rcases r with ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      ⟨a0,_,rfl,h0,⟨a1,_,rfl,h1,rfl⟩⟩ |
      rfl
    · obtain ⟨v0,xs0,f0⟩ := v a0 (by simp)
      obtain ⟨z0,e0⟩ := (Decl_OK a0 xs0 ⟨v0,f0⟩).1 h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).2 h1
      obtain ⟨_,_,rfl,_⟩ := production (p := a0) (xs := xs0) (n := nDecl) ⟨v0,h0,f0⟩
      simp [ptree_NonETopLevelDecs,e1,e0,OPTION_BIND,tokcheck,destLf]
    · obtain ⟨_,rfl⟩ := (ptree_head_TOK _ _).1.mp h0
      obtain ⟨v1,xs1,f1⟩ := v a1 (by simp)
      obtain ⟨z1,e1⟩ := (ih a1 (by simp; omega) xs1 ⟨v1,f1⟩).1 h1
      simp [ptree_NonETopLevelDecs,e1,tokcheck,destLf,tokenUtils.destTOK,OPTION_GUARD,OPTION_IGNORE_BIND,OPTION_BIND,tokcheckl,OPTION_CHOICE]
    · simp [ptree_NonETopLevelDecs]

end cmlPtreeConversionProps
