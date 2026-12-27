import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace parserProg
open HOL
open cmlPEG (cmlPEG)
open gram (MMLnonT)
open grammar (parsetree)
open location (locs)
open peg (peg pegsym)
open pegexec (EV Looped appf1 evalcase kont)
open tokens (token)

/- HOL4: ∀n fk k tf3 errs eo r i.
    peg_cml_rules n fk k tf3 errs eo r i =
    case FLOOKUP cmlPEG.rules n of NONE => Looped | SOME x => pegexec$EV x i r eo errs (appf1 tf3 k) fk -/
def peg_cml_rules (n : MMLnonT ⊕ Nat) (fk : kont token MMLnonT (List (parsetree token MMLnonT locs)) (List char)) (k : kont token MMLnonT (List (parsetree token MMLnonT locs)) (List char)) (tf3 : List (parsetree token MMLnonT locs) → List (parsetree token MMLnonT locs)) (errs : List (locs × List char)) (eo : Option (locs × List char)) (r : List (Option (List (parsetree token MMLnonT locs)))) (i : List (token × locs)) : evalcase token MMLnonT (List (parsetree token MMLnonT locs)) (List char) :=
  match FLOOKUP (peg.rules cmlPEG) n with
  | none => Looped
  | some x => EV x i r eo errs (appf1 tf3 k) fk

end parserProg

namespace parserProg
open HOL
open peg (pegsym)

/-- HOL4's types are never empty; Lean needs this for `FAPPLY`. -/
instance {α β γ ε : Type} [Nonempty γ] : Nonempty (pegsym α β γ ε) := ⟨.empty (Classical.choice inferInstance)⟩

end parserProg

namespace parserProg
open HOL
open ast (Dtype ast_t dec)
open cmlPEG (pnt)
open cmlPtreeConversion (ptree_Decl ptree_Decls ptree_SignatureValue ptree_StructName ptree_TypeAbbrevDec ptree_TypeDec to_locs tokcheck tokcheckl)
open gram (MMLnonT nDecl nDecls nOptionalSignatureAscription nStructure nTopLevelDecs)
open grammar (Nd parsetree symbol)
open location (EOFpt Locs locn locsle)
open mlstring (mlstring)
open peg (Failure MAXerr Success optmax pegresult pegsym sloc)
open pegexec (AP EV Looped Result addErr appf1 appf2 cmpEO cmpErrs done dropErr evalcase failed kont ksym listsym poplist poplistval restoreEO returnTo)
open tokens (EndT EqualsT InT LocalT SealT SemicolonT StructT StructureT token)

/- HOL4: ∀v1. validaddsym_side v1 ⇔ (v1 = "" ∨ HD v1 ≠ #"+" ∧ HD v1 ≠ #"-" ∧ HD v1 ≠ #"^") ∧ 2 ≤ STRLEN v1 ⇒ v1 ≠ "" -/
def validaddsym_side (v1 : List char) : Prop :=
  (v1 = [] ∨ ¬HD v1 = CHR 43 ∧ ¬HD v1 = CHR 45 ∧ ¬HD v1 = CHR 94) ∧ 2 ≤ LENGTH v1 → ¬v1 = []


/- HOL4: ∀v113.
    cml_parse_ntopleveldecs_side v113 ⇔
    IS_SOME
      (OWHILE
         (λv14.
            case v14 of
              pegexec$EV v7 v6 v5 v4 v3 v2 v1 => T
            | pegexec$AP v12 v11 v10 v9 v8 => T
            | Result v13 => F
            | Looped => T)
         (λv111.
            evalcase_CASE v111
              (λv48 v47 v46 v45 v44 v43 v42.
                 case v48 of
                   empty v15 => pegexec$AP v43 v47 (SOME v15::v46) v45 v44
                 | any v19 =>
                   (case v47 of
                      [] =>
                        (let
                           v16 = (Locs EOFpt EOFpt,"Didn't expect an EOF")
                         in
                           pegexec$AP v42 v47 v46 (optmax MAXerr v45 (SOME v16)) (v16::v44))
                    | v18::v17 => pegexec$AP v43 v17 (SOME (v19 v18)::v46) v45 v44)
                 | tok v25 v24 =>
                   (case v47 of
                      [] =>
                        (let
                           v20 = (Locs EOFpt EOFpt,"Failed to see expected token; saw EOF instead")
                         in
                           pegexec$AP v42 v47 v46 (optmax MAXerr v45 (SOME v20)) (v20::v44))
                    | v23::v22 =>
                      if v25 (FST v23) then pegexec$AP v43 v22 (SOME (v24 v23)::v46) v45 v44
                      else
                        (let
                           v21 = (sloc v47,"Failed to see expected token")
                         in
                           pegexec$AP v42 v47 v46 (optmax MAXerr v45 (SOME v21)) (v21::v44)))
                 | nt v27 v26 => peg_cml_rules v27 v42 v43 v26 v44 v45 v46 v47
                 | seq v30 v29 v28 =>
                   pegexec$EV v30 v47 v46 v45 v44
                     (restoreEO v45 (ksym v29 (appf2 v28 v43) (cmpEO v45 (returnTo v47 v46 v42)))) v42
                 | choice v35 v34 v33 =>
                   pegexec$EV v35 v47 v46 v45 v44 (appf1 (v33 ∘ INL) v43)
                     (returnTo v47 v46 (ksym v34 (dropErr (appf1 (v33 ∘ INR) v43)) (cmpErrs v42)))
                 | rpt v37 v36 =>
                   pegexec$EV v37 v47 (NONE::v46) v45 v44 (restoreEO v45 (listsym v37 v36 v43)) (poplist v36 v43)
                 | not v39 v38 =>
                   pegexec$EV v39 v47 v46 v45 v44
                     (restoreEO v45 (returnTo v47 v46 (addErr (sloc v47) "Not combinator failed" v42)))
                     (restoreEO v45 (returnTo v47 (SOME v38::v46) (dropErr v43)))
                 | error v41 =>
                   (let v40 = (sloc v47,v41) in pegexec$AP v42 v47 v46 (optmax MAXerr v45 (SOME v40)) (v40::v44)))
              (λv109 v108 v107 v106 v105.
                 kont_CASE v109 (λv51. pegexec$EV v51 v108 v107 v106 v105)
                   (λv56 v55.
                      case v107 of
                        [] => Looped
                      | NONE::v53 => Looped
                      | SOME v52::v53 => pegexec$AP v55 v108 (SOME (v56 v52)::v53) v106 v105)
                   (λv64 v63.
                      case v107 of
                        [] => Looped
                      | [v62] => Looped
                      | v62::NONE::v59 => Looped
                      | NONE::SOME v58::v59 => Looped
                      | SOME v57::SOME v58::v59 => pegexec$AP v63 v108 (SOME (v64 v58 v57)::v59) v106 v105)
                   (λv67. list_CASE v105 Looped (λv66. pegexec$AP v67 v108 v107 v106))
                   (λv70 v69 v68. pegexec$AP v68 v108 v107 (optmax MAXerr v106 (SOME (v70,v69))) ((v70,v69)::v105))
                   (λv79.
                      case v105 of
                        [] => Looped
                      | [v78] => Looped
                      | (v72,v71)::(v74,v73)::v75 =>
                        pegexec$AP v79 v108 v107 v106 ((if locsle v74 v72 then (v72,v71) else (v74,v73))::v75))
                   (λv85 v84.
                      case v105 of
                        [] => Looped
                      | (v81,v80)::v82 => pegexec$AP v84 v108 v107 (optmax MAXerr v85 (SOME (v81,v80))) ((v81,v80)::v82))
                   (λv88 v87 v86. pegexec$AP v86 v88 v87 v106 v105) (λv90 v89. pegexec$AP v89 v108 v107 v90 v105)
                   (λv94 v93. list_CASE v105 Looped (λv92. pegexec$AP v93 v108 (poplistval v94 v107) v106))
                   (λv97 v96 v95.
                      pegexec$EV v97 v108 v107 v106 v105 (restoreEO v106 (listsym v97 v96 v95)) (poplist v96 v95))
                   (case v107 of [] => Looped | NONE::v99 => Looped | SOME v98::v99 => Result (Success v108 v98 v106))
                   (case v105 of [] => Looped | (v102,v101)::v103 => Result (Failure v102 v101))) Result Looped)
         (pegexec$EV (pnt nTopLevelDecs) v113 [] NONE [] done failed)) -/
def cml_parse_ntopleveldecs_side (v113 : List (token × location.locs)) : Prop :=
  IS_SOME
    (OWHILE
      (fun v14 =>
        match v14 with
        | .Result _ => False
        | _ => True)
      (fun v111 =>
        match v111 with
        | .EV v48 v47 v46 v45 v44 v43 v42 =>
          (match v48 with
          | .empty v15 => AP v43 v47 (some v15 :: v46) v45 v44
          | .any v19 =>
            (match v47 with
            | [] =>
              let v16 := (Locs EOFpt EOFpt, lit "Didn't expect an EOF");
              AP v42 v47 v46 (optmax MAXerr v45 (some v16)) (v16 :: v44)
            | v18 :: v17 => AP v43 v17 (some (v19 v18) :: v46) v45 v44)
          | .tok v25 v24 =>
            (match v47 with
            | [] =>
              let v20 := (Locs EOFpt EOFpt, lit "Failed to see expected token; saw EOF instead");
              AP v42 v47 v46 (optmax MAXerr v45 (some v20)) (v20 :: v44)
            | v23 :: v22 =>
              if v25 (Prod.fst v23) then AP v43 v22 (some (v24 v23) :: v46) v45 v44
              else
                let v21 := (sloc v47, lit "Failed to see expected token");
                AP v42 v47 v46 (optmax MAXerr v45 (some v21)) (v21 :: v44))
          | .nt v27 v26 => peg_cml_rules v27 v42 v43 v26 v44 v45 v46 v47
          | .seq v30 v29 v28 =>
            EV v30 v47 v46 v45 v44 (restoreEO v45 (ksym v29 (appf2 v28 v43) (cmpEO v45 (returnTo v47 v46 v42)))) v42
          | .choice v35 v34 v33 =>
            EV v35 v47 v46 v45 v44 (appf1 (v33 ∘ Sum.inl) v43)
              (returnTo v47 v46 (ksym v34 (dropErr (appf1 (v33 ∘ Sum.inr) v43)) (cmpErrs v42)))
          | .rpt v37 v36 => EV v37 v47 (none :: v46) v45 v44 (restoreEO v45 (listsym v37 v36 v43)) (poplist v36 v43)
          | .not v39 v38 =>
            EV v39 v47 v46 v45 v44
              (restoreEO v45 (returnTo v47 v46 (addErr (sloc v47) (lit "Not combinator failed") v42)))
              (restoreEO v45 (returnTo v47 (some v38 :: v46) (dropErr v43)))
          | .error v41 =>
            let v40 := (sloc v47, v41);
            AP v42 v47 v46 (optmax MAXerr v45 (some v40)) (v40 :: v44))
        | .AP v109 v108 v107 v106 v105 =>
          (match v109 with
          | .ksym v51 a a_1 => EV v51 v108 v107 v106 v105 a a_1
          | .appf1 v56 v55 =>
            (match v107 with
            | [] => Looped
            | v54 :: v53 =>
              match v54 with
              | none => Looped
              | some v52 => AP v55 v108 (some (v56 v52) :: v53) v106 v105)
          | .appf2 v64 v63 =>
            (match v107 with
            | [] => Looped
            | v62 :: v61 =>
              match v61 with
              | [] => Looped
              | v60 :: v59 =>
                match v60 with
                | none => Looped
                | some v58 =>
                  match v62 with
                  | none => Looped
                  | some v57 => AP v63 v108 (some (v64 v58 v57) :: v59) v106 v105)
          | .dropErr v67 =>
            (match v105 with
            | [] => Looped
            | _ :: a => AP v67 v108 v107 v106 a)
          | .addErr v70 v69 v68 => AP v68 v108 v107 (optmax MAXerr v106 (some (v70, v69))) ((v70, v69) :: v105)
          | .cmpErrs v79 =>
            (match v105 with
            | [] => Looped
            | v78 :: v77 =>
              match v77 with
              | [] => Looped
              | v76 :: v75 =>
                match v76 with
                | (v74, v73) =>
                  match v78 with
                  | (v72, v71) => AP v79 v108 v107 v106 ((if locsle v74 v72 then (v72, v71) else (v74, v73)) :: v75))
          | .cmpEO v85 v84 =>
            (match v105 with
            | [] => Looped
            | v83 :: v82 =>
              match v83 with
              | (v81, v80) => AP v84 v108 v107 (optmax MAXerr v85 (some (v81, v80))) ((v81, v80) :: v82))
          | .returnTo v88 v87 v86 => AP v86 v88 v87 v106 v105
          | .restoreEO v90 v89 => AP v89 v108 v107 v90 v105
          | .poplist v94 v93 =>
            (match v105 with
            | [] => Looped
            | _ :: a => AP v93 v108 (poplistval v94 v107) v106 a)
          | .listsym v97 v96 v95 => EV v97 v108 v107 v106 v105 (restoreEO v106 (listsym v97 v96 v95)) (poplist v96 v95)
          | .done =>
            (match v107 with
            | [] => Looped
            | v100 :: _ =>
              match v100 with
              | none => Looped
              | some v98 => Result (Success v108 v98 v106))
          | .failed =>
            match v105 with
            | [] => Looped
            | v104 :: _ =>
              match v104 with
              | (v102, v101) => Result (Failure v102 v101))
        | .Result a => Result a
        | .Looped => Looped)
      (EV (pnt nTopLevelDecs) v113 [] none [] done failed))

end parserProg

namespace parserProg
open HOL
open ast (Dtype ast_t dec)
open cmlPtreeConversion (ptree_Decl ptree_Decls ptree_SignatureValue ptree_StructName ptree_TypeAbbrevDec ptree_TypeDec to_locs tokcheck tokcheckl)
open gram (MMLnonT nDecl nDecls nOptionalSignatureAscription nStructure)
open grammar (Nd parsetree symbol)
open mlstring (mlstring)
open tokens (EndT EqualsT InT LocalT SealT SemicolonT StructT StructureT token)

/- HOL4: ptree_decl_ind ⇔
  ∀P0 P1 P2.
    (∀v37.
       (∀x17_v36_ x16_v35_.
          v37 = Nd x17_v36_ x16_v35_ ⇒
          ∀x15_v34_ x14_v33_.
            x17_v36_ = (x15_v34_,x14_v33_) ⇒
            x15_v34_ = mkNT nDecl ⇒
            ∀x13_v32_ x12_v31_.
              x16_v35_ = x13_v32_::x12_v31_ ⇒
              ∀x11_v30_ x10_v29_.
                (x12_v31_ = [] ⇒
                 option_CASE
                   (case ptree_TypeDec x13_v32_ of NONE => NONE | SOME x1_v2_ => SOME (Dtype (to_locs x14_v33_) x1_v2_))
                   (ptree_TypeAbbrevDec x13_v32_) SOME = NONE ⇒
                 P2 x13_v32_) ∧
                (x12_v31_ = x11_v30_::x10_v29_ ⇒
                 ∀x9_v28_ x8_v27_.
                   x10_v29_ = x9_v28_::x8_v27_ ⇒
                   ∀x7_v26_ x6_v25_.
                     x8_v27_ = x7_v26_::x6_v25_ ⇒
                     ∀x5_v24_ x4_v23_.
                       x6_v25_ = x5_v24_::x4_v23_ ⇒
                       x4_v23_ = [] ⇒
                       ∀x3_v20_.
                         tokcheckl [x13_v32_; x9_v28_; x5_v24_] [LocalT; InT; EndT] ∧ () = x3_v20_ ⇒
                         ∀x2_v19_. P1 x11_v30_ ∧ (ptree_Decls x11_v30_ = SOME x2_v19_ ⇒ P1 x7_v26_))) ⇒
       P0 v37) ∧
    (∀v14.
       (∀x9_v13_ x8_v12_.
          v14 = Nd x9_v13_ x8_v12_ ⇒
          ∀x7_v11_ x6_v10_.
            x9_v13_ = (x7_v11_,x6_v10_) ⇒
            x7_v11_ = mkNT nDecls ⇒
            ∀x5_v9_ x4_v8_.
              x8_v12_ = x5_v9_::x4_v8_ ⇒
              ∀x3_v7_ x2_v6_.
                x4_v8_ = x3_v7_::x2_v6_ ⇒
                x2_v6_ = [] ⇒
                (tokcheck x5_v9_ SemicolonT ⇒ P1 x3_v7_) ∧
                (¬tokcheck x5_v9_ SemicolonT ⇒ ∀x1_v3_. P0 x5_v9_ ∧ (ptree_Decl x5_v9_ = SOME x1_v3_ ⇒ P1 x3_v7_))) ⇒
       P1 v14) ∧
    (∀v37.
       (∀x32_v36_ x31_v35_.
          v37 = Nd x32_v36_ x31_v35_ ⇒
          ∀x30_v34_ x29_v33_.
            x32_v36_ = (x30_v34_,x29_v33_) ⇒
            x30_v34_ = mkNT nStructure ⇒
            ∀x28_v32_ x27_v31_.
              x31_v35_ = x28_v32_::x27_v31_ ⇒
              ∀x26_v30_ x25_v29_.
                x27_v31_ = x26_v30_::x25_v29_ ⇒
                ∀x24_v28_ x23_v27_.
                  x25_v29_ = x24_v28_::x23_v27_ ⇒
                  ∀x22_v26_ x21_v25_.
                    x23_v27_ = x22_v26_::x21_v25_ ⇒
                    ∀x20_v24_ x19_v23_.
                      x21_v25_ = x20_v24_::x19_v23_ ⇒
                      ∀x18_v22_ x17_v21_.
                        x19_v23_ = x18_v22_::x17_v21_ ⇒
                        ∀x16_v20_ x15_v19_.
                          x17_v21_ = x16_v20_::x15_v19_ ⇒
                          x15_v19_ = [] ⇒
                          ∀x14_v16_.
                            tokcheckl [x20_v24_; x28_v32_; x22_v26_; x16_v20_] [StructT; StructureT; EqualsT; EndT] ∧
                            () = x14_v16_ ⇒
                            ∀x13_v15_.
                              ptree_StructName x26_v30_ = SOME x13_v15_ ⇒
                              ∀x12_v14_.
                                (case x24_v28_ of
                                   Lf x1_v2_ => NONE
                                 | Nd x11_v12_ x10_v11_ =>
                                   if FST x11_v12_ ≠ mkNT nOptionalSignatureAscription then NONE
                                   else
                                     case x10_v11_ of
                                       [] => SOME NONE
                                     | [x9_v10_] => NONE
                                     | [x9_v10_; x7_v8_] =>
                                       (case if tokcheck x9_v10_ SealT then SOME () else NONE of
                                          NONE => NONE
                                        | SOME x3_v4_ =>
                                          case ptree_SignatureValue x7_v8_ of
                                            NONE => NONE
                                          | SOME x2_v3_ => SOME (SOME ()))
                                     | x9_v10_::x7_v8_::x5_v6_::x4_v5_ => NONE) = SOME x12_v14_ ⇒
                                P1 x18_v22_) ⇒
       P2 v37) ⇒
    (∀v37. P0 v37) ∧ (∀v14. P1 v14) ∧ ∀v37. P2 v37 -/
def ptree_decl_ind : Prop :=
  ∀ (P0 P1 P2 : parsetree token MMLnonT location.locs → Prop),
    ((∀ (v37 : parsetree token MMLnonT location.locs),
          (∀ (x17_v36_ : (MMLnonT ⊕ Nat) × location.locs) (x16_v35_ : List (parsetree token MMLnonT location.locs)),
              v37 = Nd x17_v36_ x16_v35_ →
                ∀ (x15_v34_ : MMLnonT ⊕ Nat) (x14_v33_ : location.locs),
                  x17_v36_ = (x15_v34_, x14_v33_) →
                    x15_v34_ = Sum.inl nDecl →
                      ∀ (x13_v32_ : parsetree token MMLnonT location.locs)
                        (x12_v31_ : List (parsetree token MMLnonT location.locs)),
                        x16_v35_ = x13_v32_ :: x12_v31_ →
                          ∀ (x11_v30_ : parsetree token MMLnonT location.locs)
                            (x10_v29_ : List (parsetree token MMLnonT location.locs)),
                            (x12_v31_ = [] →
                                (match
                                      match ptree_TypeDec x13_v32_ with
                                      | none => none
                                      | some x1_v2_ => some (Dtype (to_locs x14_v33_) x1_v2_) with
                                    | none => ptree_TypeAbbrevDec x13_v32_
                                    | some val => some val) =
                                    none →
                                  P2 x13_v32_) ∧
                              (x12_v31_ = x11_v30_ :: x10_v29_ →
                                ∀ (x9_v28_ : parsetree token MMLnonT location.locs)
                                  (x8_v27_ : List (parsetree token MMLnonT location.locs)),
                                  x10_v29_ = x9_v28_ :: x8_v27_ →
                                    ∀ (x7_v26_ : parsetree token MMLnonT location.locs)
                                      (x6_v25_ : List (parsetree token MMLnonT location.locs)),
                                      x8_v27_ = x7_v26_ :: x6_v25_ →
                                        ∀ (x5_v24_ : parsetree token MMLnonT location.locs)
                                          (x4_v23_ : List (parsetree token MMLnonT location.locs)),
                                          x6_v25_ = x5_v24_ :: x4_v23_ →
                                            x4_v23_ = [] →
                                              ∀ (x3_v20_ : Unit),
                                                tokcheckl [x13_v32_, x9_v28_, x5_v24_] [LocalT, InT, EndT] ∧
                                                    () = x3_v20_ →
                                                  ∀ (x2_v19_ : List dec),
                                                    P1 x11_v30_ ∧ (ptree_Decls x11_v30_ = some x2_v19_ → P1 x7_v26_))) →
            P0 v37) ∧
        (∀ (v14 : parsetree token MMLnonT location.locs),
            (∀ (x9_v13_ : (MMLnonT ⊕ Nat) × location.locs) (x8_v12_ : List (parsetree token MMLnonT location.locs)),
                v14 = Nd x9_v13_ x8_v12_ →
                  ∀ (x7_v11_ : MMLnonT ⊕ Nat) (x6_v10_ : location.locs),
                    x9_v13_ = (x7_v11_, x6_v10_) →
                      x7_v11_ = Sum.inl nDecls →
                        ∀ (x5_v9_ : parsetree token MMLnonT location.locs)
                          (x4_v8_ : List (parsetree token MMLnonT location.locs)),
                          x8_v12_ = x5_v9_ :: x4_v8_ →
                            ∀ (x3_v7_ : parsetree token MMLnonT location.locs)
                              (x2_v6_ : List (parsetree token MMLnonT location.locs)),
                              x4_v8_ = x3_v7_ :: x2_v6_ →
                                x2_v6_ = [] →
                                  (tokcheck x5_v9_ SemicolonT → P1 x3_v7_) ∧
                                    (¬tokcheck x5_v9_ SemicolonT →
                                      ∀ (x1_v3_ : dec), P0 x5_v9_ ∧ (ptree_Decl x5_v9_ = some x1_v3_ → P1 x3_v7_))) →
              P1 v14) ∧
          ∀ (v37 : parsetree token MMLnonT location.locs),
            (∀ (x32_v36_ : (MMLnonT ⊕ Nat) × location.locs) (x31_v35_ : List (parsetree token MMLnonT location.locs)),
                v37 = Nd x32_v36_ x31_v35_ →
                  ∀ (x30_v34_ : MMLnonT ⊕ Nat) (x29_v33_ : location.locs),
                    x32_v36_ = (x30_v34_, x29_v33_) →
                      x30_v34_ = Sum.inl nStructure →
                        ∀ (x28_v32_ : parsetree token MMLnonT location.locs)
                          (x27_v31_ : List (parsetree token MMLnonT location.locs)),
                          x31_v35_ = x28_v32_ :: x27_v31_ →
                            ∀ (x26_v30_ : parsetree token MMLnonT location.locs)
                              (x25_v29_ : List (parsetree token MMLnonT location.locs)),
                              x27_v31_ = x26_v30_ :: x25_v29_ →
                                ∀ (x24_v28_ : parsetree token MMLnonT location.locs)
                                  (x23_v27_ : List (parsetree token MMLnonT location.locs)),
                                  x25_v29_ = x24_v28_ :: x23_v27_ →
                                    ∀ (x22_v26_ : parsetree token MMLnonT location.locs)
                                      (x21_v25_ : List (parsetree token MMLnonT location.locs)),
                                      x23_v27_ = x22_v26_ :: x21_v25_ →
                                        ∀ (x20_v24_ : parsetree token MMLnonT location.locs)
                                          (x19_v23_ : List (parsetree token MMLnonT location.locs)),
                                          x21_v25_ = x20_v24_ :: x19_v23_ →
                                            ∀ (x18_v22_ : parsetree token MMLnonT location.locs)
                                              (x17_v21_ : List (parsetree token MMLnonT location.locs)),
                                              x19_v23_ = x18_v22_ :: x17_v21_ →
                                                ∀ (x16_v20_ : parsetree token MMLnonT location.locs)
                                                  (x15_v19_ : List (parsetree token MMLnonT location.locs)),
                                                  x17_v21_ = x16_v20_ :: x15_v19_ →
                                                    x15_v19_ = [] →
                                                      ∀ (x14_v16_ : Unit),
                                                        tokcheckl [x20_v24_, x28_v32_, x22_v26_, x16_v20_]
                                                              [StructT, StructureT, EqualsT, EndT] ∧
                                                            () = x14_v16_ →
                                                          ∀ (x13_v15_ : mlstring),
                                                            ptree_StructName x26_v30_ = some x13_v15_ →
                                                              ∀ (x12_v14_ : Option Unit),
                                                                (match x24_v28_ with
                                                                    | .Lf _ => none
                                                                    | .Nd x11_v12_ x10_v11_ =>
                                                                      if
                                                                          ¬Prod.fst x11_v12_ =
                                                                              Sum.inl nOptionalSignatureAscription then
                                                                        none
                                                                      else
                                                                        match x10_v11_ with
                                                                        | [] => some none
                                                                        | x9_v10_ :: x8_v9_ =>
                                                                          match x8_v9_ with
                                                                          | [] => none
                                                                          | x7_v8_ :: x6_v7_ =>
                                                                            match x6_v7_ with
                                                                            | [] =>
                                                                              (match
                                                                                if tokcheck x9_v10_ SealT then
                                                                                  some ()
                                                                                else none with
                                                                              | none => none
                                                                              | some _ =>
                                                                                match ptree_SignatureValue x7_v8_ with
                                                                                | none => none
                                                                                | some _ => some (some ()))
                                                                            | _ :: _ => none) =
                                                                    some x12_v14_ →
                                                                  P1 x18_v22_) →
              P2 v37) →
      (∀ (v37 : parsetree token MMLnonT location.locs), P0 v37) ∧
        (∀ (v14 : parsetree token MMLnonT location.locs), P1 v14) ∧
          ∀ (v37 : parsetree token MMLnonT location.locs), P2 v37

end parserProg

namespace parserProg
open HOL
open ast (Pref ast_t dec pat)
open cmlPEG (mktokLf tokeq)
open cmlPtreeConversion (maybe_handleRef ptree_Decls ptree_Structure)
open gram (MMLnonT)
open grammar (Lf Nd parsetree symbol)
open location (locs)
open mlstring (implode mlstring strlen)
open peg (peg pegsym tok)
open pegexec (EV Looped appf1 evalcase kont)
open tokens (token)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  split <;> simp_all

/- HOL4: ∀x. validaddsym_side x ⇔ T -/
theorem validaddsym_side_lemma (x : List char) : validaddsym_side x = True := by
  apply eq_true
  unfold validaddsym_side LENGTH
  rintro ⟨_, h⟩ rfl
  simp at h

/- HOL4: x ≠ «» ⇒ 0 < strlen x -/
theorem not_mlstring_emp (x : mlstring) : ¬x = implode [] → 0 < strlen x := by
  rcases x with ⟨l⟩
  cases l <;> simp [strlen, LENGTH]

/- HOL4: ∀b x. OPTION_IGNORE_BIND (assert b) x = if b then x else NONE -/
theorem monad_unitbind_assert {α : Type} (b : Prop) (x : Option α) :
    OPTION_IGNORE_BIND (OPTION_GUARD b) x = if b then x else none := by
  by_cases h : b <;> simp [OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND, h]

/- HOL4: ∀x y. monad_bind x y = case x of NONE => NONE | SOME i => y i -/
theorem OPTION_BIND_THM {α β : Type} (x : Option α) (y : α → Option β) :
    OPTION_BIND x y =
      match x with
      | none => none
      | some i => y i := by
  cases x <;> rfl

/- HOL4: ∀p. maybe_handleRef p =
      case p of
        Pany => p
      | Pvar v9 => p
      | Plit v10 => p
      | Pcon v11 [] => p
      | Pcon NONE (pat::v21) => p
      | Pcon (SOME (Short «Ref»)) [pat] => Pref pat
      | Pcon (SOME (Short n)) [pat] => p
      | Pcon (SOME (Short n)) (pat::v32::v33) => p
      | Pcon (SOME (Long v28 v29)) (pat::v21) => p
      | Pref v13 => p
      | Pas v14 v15 => p
      | Ptannot v16 v17 => p -/
theorem maybe_handleRef_eq (p : pat) :
    maybe_handleRef p =
      match p with
      | .Pcon v11 v12 =>
        (match v12 with
        | [] => p
        | pat :: v21 =>
          match v11 with
          | none => p
          | some v23 =>
            match v23 with
            | .Short n =>
              (match v21 with
              | [] => if n = implode (lit "Ref") then Pref pat else p
              | _ :: _ => p)
            | .Long _ _ => p)
      | _ => p := by
  cases p <;> try rfl
  rename_i id ps
  rcases id with _ | (⟨s⟩ | ⟨m,n⟩) <;> rcases ps with _ | ⟨p, _ | ⟨q, l⟩⟩ <;> rfl

/- HOL4: ptree_Decls x = case x of Lf t => ptree_Decls (Lf t) | Nd (a1,a2) b => ptree_Decls (Nd (a1,a2) b) -/
theorem ptree_Decls (x : parsetree token MMLnonT locs) :
    ptree_Decls x =
      match x with
      | .Lf t => ptree_Decls (Lf t)
      | .Nd v1 b =>
        match v1 with
        | (a1, a2) => ptree_Decls (Nd (a1, a2) b) := by
  cases x <;> rfl

/- HOL4: ptree_Structure x = case x of Lf t => ptree_Structure (Lf t) | Nd (a1,a2) b => ptree_Structure (Nd (a1,a2) b) -/
theorem ptree_Structure (x : parsetree token MMLnonT locs) :
    ptree_Structure x =
      match x with
      | .Lf t => ptree_Structure (Lf t)
      | .Nd v1 b =>
        match v1 with
        | (a1, a2) => ptree_Structure (Nd (a1, a2) b) := by
  cases x <;> rfl

/- HOL4: ptree_decl_ind -/
theorem ind_lemma : ptree_decl_ind := by
  intro P Q R h
  obtain ⟨hp,hq,hr⟩ := h
  have all : ∀ x, P x ∧ Q x ∧ R x := by
    intro x
    induction x using (_root_.measure (fun t : parsetree token MMLnonT locs => sizeOf t)).wf.induction with
    | h x ih =>
      refine ⟨hp x ?_, hq x ?_, hr x ?_⟩
      all_goals
        repeat' first | intro _ | apply And.intro
      all_goals
        first | refine (ih _ ?_).1 | refine (ih _ ?_).2.1 | refine (ih _ ?_).2.2
        subst_vars
        change sizeOf _ < sizeOf _
        simp
        omega
  exact ⟨fun x => (all x).1, fun x => (all x).2.1, fun x => (all x).2.2⟩

/- HOL4: (if n ∈ FDOM G.rules then pegexec$EV G.rules⟨n⟩ i r eo errs (appf1 tf3 k) fk else Looped) =
  case FLOOKUP G.rules n of NONE => Looped | SOME x => pegexec$EV x i r eo errs (appf1 tf3 k) fk -/
theorem INTRO_FLOOKUP {α β γ δ : Type} [Nonempty γ] (n : β ⊕ Nat) (G : peg α β γ δ) (i : List (α × locs)) (r : List (Option γ)) (eo : Option (locs × δ)) (errs : List (locs × δ)) (tf3 : γ → γ) (k : kont α β γ δ) (fk : kont α β γ δ) :
    (if IN n (FDOM (peg.rules G)) then EV (FAPPLY (peg.rules G) n) i r eo errs (appf1 tf3 k) fk else Looped) =
      match FLOOKUP (peg.rules G) n with
      | none => Looped
      | some x => EV x i r eo errs (appf1 tf3 k) fk := by
  simp only [IN, FDOM, FAPPLY, FLOOKUP]
  cases (peg.rules G).look n <;> simp

/- HOL4: option_CASE (FLOOKUP FEMPTY n) f h = f ∧
  option_CASE (FLOOKUP m⟨a ↦ b⟩ n) f h = if n = a then h b else option_CASE (FLOOKUP m n) f h -/
theorem option_CASE_FLOOKUP_SIMP {α β γ : Type} (n : γ) (f : α) (h : β → α) (m : fmap γ β) (a : γ) (b : β) :
    (match FLOOKUP FEMPTY n with
        | none => f
        | some x => h x) =
        f ∧
      (match FLOOKUP (FUPDATE m (a, b)) n with
        | none => f
        | some x => h x) =
        if n = a then h b
        else
          match FLOOKUP m n with
          | none => f
          | some x => h x := by
  by_cases e : n = a <;> simp [FLOOKUP, FEMPTY, FUPDATE, e]

/- HOL4: tokeq t = tok (λx. t = x) mktokLf -/
theorem tokeq_eta {β α : Type} (t : token) :
    Eq (α := pegsym token α (List (parsetree token MMLnonT locs)) β) (tokeq t) (tok (fun x => t = x) mktokLf) := by
  rfl

/- HOL4: ∀x. cml_parse_ntopleveldecs_side x ⇔ T -/
theorem cml_parse_ntopleveldecs_side_lemma (x : List (token × locs)) : cml_parse_ntopleveldecs_side x = True := by
  obtain ⟨r, hr⟩ := cmlPEG.coreloop_TopLevelDecs_total x
  apply eq_true
  unfold cml_parse_ntopleveldecs_side
  refine Eq.mpr (congrArg IS_SOME (Eq.trans ?_ hr)) True.intro
  unfold pegexec.coreloop
  congr 1
  · funext s
    cases s <;> rfl
  funext s
  cases s with
  | EV p i =>
    cases p <;> try rfl
    case nt n f =>
      simp only [peg_cml_rules, pegexec.coreloop.step]
      cases FLOOKUP (peg.rules cmlPEG.cmlPEG) n <;> rfl
    all_goals cases i <;> rfl
  | AP k i vs eo es =>
    cases k <;> try rfl
    all_goals
      first
      | solve | rcases es with _ | ⟨⟨_,_⟩, _ | ⟨⟨_,_⟩,_⟩⟩ <;> rfl
      | rcases vs with _ | ⟨_ | _, _ | ⟨_ | _,_⟩⟩ <;> rfl
  | _ => rfl

end parserProg
