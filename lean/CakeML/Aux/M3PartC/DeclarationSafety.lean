import CakeML.Semantics.AltSemantics.BigStep

namespace Aux.M3PartC
open HOL ast bigStep semanticPrimitives smallStep

section
variable {φ : Type}
def exp_outcomes (φ : Type) := ∀ env (s : state φ) e,
  (∃ r, bigStep.evaluate False env s e r) ∨ e_diverges env (s.refs,s.ffi,s.ptr_eq_oracle) e

mutual
theorem declaration_cases (expCases : exp_outcomes φ) (d : dec) (env) (s : state φ) :
    (∃ r, evaluate_dec False env s d r) ∨ dec_diverges env s d := by
  classical
  cases d with
  | Dlet l p e =>
    by_cases ok : ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e
    · rcases expCases env s e with ⟨⟨sf,v | err⟩,he⟩ | hd
      · cases hm : pmatch env.c sf.refs p v [] with
        | Match bs => exact .inl ⟨_,.letVal he ok.1 ok.2 hm⟩
        | No_match => exact .inl ⟨_,.letNoMatch he ok.1 ok.2 hm⟩
        | Match_type_error => exact .inl ⟨_,.letTypeError he ok.1 ok.2 hm⟩
      · exact .inl ⟨_,.letErr he ok.1 ok.2⟩
      · exact .inr (.letDecl ok.1 ok.2 hd)
    · exact .inl ⟨_,.letBad ok⟩
  | Dletrec l fs =>
    by_cases ok : ALL_DISTINCT (MAP (fun (x,_,_) => x) fs) ∧ EVERY (fun (_,_,e) => check_exp_constructors env.c e) fs
    · exact .inl ⟨_,.letrec ok.1 ok.2⟩
    · exact .inl ⟨_,.letrecBad ok⟩
  | Dtype l ts =>
    by_cases ok : EVERY check_dup_ctors ts
    · exact .inl ⟨_,.typeDecl ok⟩
    · exact .inl ⟨_,.typeBad ok⟩
  | Dtabbrev => exact .inl ⟨_,.typeAbbrev⟩
  | Dexn => exact .inl ⟨_,.exn⟩
  | Denv n =>
    cases he : declare_env s.eval_state env with
    | none => exact .inl ⟨_,.envBad he⟩
    | some v => rcases v with ⟨_,_⟩; exact .inl ⟨_,.envDecl he⟩
  | Dopen l path =>
    cases he : open_dec_env path env with
    | none => exact .inl ⟨_,.openMissing he⟩
    | some v => exact .inl ⟨_,.opened he⟩
  | Dmod mn ds =>
    rcases declaration_list_cases expCases ds env s with ⟨⟨sf,r | err⟩,h⟩ | hd
    · exact .inl ⟨_,.modVal h⟩
    · exact .inl ⟨_,.modErr h⟩
    · exact .inr (.modDecl hd)
  | Dlocal ds body =>
    rcases declaration_list_cases expCases ds env s with ⟨⟨sf,r | err⟩,h⟩ | hd
    · rcases declaration_list_cases expCases body (extend_dec_env r env) sf with ⟨r',hb⟩ | hd
      · exact .inl ⟨_,.localVal h hb⟩
      · exact .inr (.localBody h hd)
    · exact .inl ⟨_,.localErr h⟩
    · exact .inr (.localDecls hd)
termination_by sizeOf d

theorem declaration_list_cases (expCases : exp_outcomes φ) (ds : List dec) (env) (s : state φ) :
    (∃ r, evaluate_decs False env s ds r) ∨ decs_diverges env s ds := by
  cases ds with
  | nil => exact .inl ⟨_,.nil⟩
  | cons d ds =>
    rcases declaration_cases expCases d env s with ⟨⟨sf,r | err⟩,h⟩ | hd
    · rcases declaration_list_cases expCases ds (extend_dec_env r env) sf with ⟨⟨_,_⟩,ht⟩ | hd
      · exact .inl ⟨_,.cons h ht⟩
      · exact .inr (.tail h hd)
    · exact .inl ⟨_,.headError h⟩
    · exact .inr (.head hd)
termination_by sizeOf ds
end
end
end Aux.M3PartC
