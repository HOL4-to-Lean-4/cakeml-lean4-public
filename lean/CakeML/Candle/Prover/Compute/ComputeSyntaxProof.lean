import CakeML.Candle.Prover.Compute.ComputeSyntax
import CakeML.Aux.M15PartF.Basic

noncomputable section
open Classical
namespace compute_syntaxProof
open HOL mlstring holSyntax compute_syntax

set_option maxHeartbeats 1500000

/- HOL4: Definition bool_thy_ok_def:
  bool_thy_ok thy ⇔
    theory_ok thy ∧
    
    (thy,[]) |- _COND _TRUE _M _N === _M ∧
    (thy,[]) |- _COND _FALSE _M _N === _N ∧
    (thy,[]) |- _IF _TRUE _X _Y === _X ∧
    (thy,[]) |- _IF _FALSE _X _Y === _Y -/
def bool_thy_ok (thy : holSyntax.thy) :=
  theory_ok thy ∧
  proves (thy,[]) (_COND _TRUE _M _N === _M) ∧
  proves (thy,[]) (_COND _FALSE _M _N === _N) ∧
  proves (thy,[]) (_IF _TRUE _X _Y === _X) ∧
  proves (thy,[]) (_IF _FALSE _X _Y === _Y)

/- HOL4: Definition numeral_thy_ok_def:
  numeral_thy_ok thy ⇔
    bool_thy_ok thy ∧
    
    (thy,[]) |- _NUMERAL _N === _N ∧
    
    (thy,[]) |- _BIT0 _N === _ADD _N _N ∧
    (thy,[]) |- _BIT1 _N === _SUC (_ADD _N _N) ∧
    
    (thy,[]) |- _ADD (_NUMERAL _0) _N === _N ∧
    (thy,[]) |- _ADD (_SUC _M) _N === _SUC (_ADD _M _N) ∧
    
    (thy,[]) |- _SUB (_NUMERAL _0) _N === _NUMERAL _0 ∧
    (thy,[]) |- _SUB _M (_NUMERAL _0) === _M ∧
    (thy,[]) |- _SUB (_SUC _M) (_SUC _N) === _SUB _M _N ∧
    
    (thy,[]) |- _MUL (_NUMERAL _0) _N === _NUMERAL _0 ∧
    (thy,[]) |- _MUL (_SUC _M) _N === _ADD _N (_MUL _M _N) ∧
    
    (thy,[]) |- _DIV _M _N ===
                _COND (_N === _NUMERAL _0) (_NUMERAL _0)
                      (_COND (_LESS _M _N) (_NUMERAL _0)
                             (_SUC (_DIV (_SUB _M _N) _N))) ∧
    (thy,[]) |- _MOD _M _N ===
                _COND (_N === _NUMERAL _0) _M
                      (_COND (_LESS _M _N) _M
                             (_MOD (_SUB _M _N) _N)) ∧
    
    (thy,[]) |- _LESS _M (_NUMERAL _0) === _FALSE ∧
    (thy,[]) |- _LESS (_NUMERAL _0) (_SUC _N) === _TRUE ∧
    (thy,[]) |- _LESS (_SUC _M) (_SUC _N) === _LESS _M _N ∧
    
    (thy,[]) |- (_NUMERAL _0 === _NUMERAL _0) === _TRUE ∧
    (thy,[]) |- (_NUMERAL _0 === _SUC _N) === _FALSE ∧
    (thy,[]) |- (_SUC _M === _NUMERAL _0) === _FALSE ∧
    (thy,[]) |- (_SUC _M === _SUC _N) === (_M === _N) -/
def numeral_thy_ok (thy : holSyntax.thy) :=
  bool_thy_ok thy ∧
  proves (thy,[]) (_NUMERAL _N === _N) ∧
  proves (thy,[]) (_BIT0 _N === _ADD _N _N) ∧
  proves (thy,[]) (_BIT1 _N === _SUC (_ADD _N _N)) ∧
  proves (thy,[]) (_ADD (_NUMERAL _0) _N === _N) ∧
  proves (thy,[]) (_ADD (_SUC _M) _N === _SUC (_ADD _M _N)) ∧
  proves (thy,[]) (_SUB (_NUMERAL _0) _N === _NUMERAL _0) ∧
  proves (thy,[]) (_SUB _M (_NUMERAL _0) === _M) ∧
  proves (thy,[]) (_SUB (_SUC _M) (_SUC _N) === _SUB _M _N) ∧
  proves (thy,[]) (_MUL (_NUMERAL _0) _N === _NUMERAL _0) ∧
  proves (thy,[]) (_MUL (_SUC _M) _N === _ADD _N (_MUL _M _N)) ∧
  proves (thy,[]) (_DIV _M _N === _COND (_N === _NUMERAL _0) (_NUMERAL _0) (_COND (_LESS _M _N) (_NUMERAL _0) (_SUC (_DIV (_SUB _M _N) _N)))) ∧
  proves (thy,[]) (_MOD _M _N === _COND (_N === _NUMERAL _0) _M (_COND (_LESS _M _N) _M (_MOD (_SUB _M _N) _N))) ∧
  proves (thy,[]) (_LESS _M (_NUMERAL _0) === _FALSE) ∧
  proves (thy,[]) (_LESS (_NUMERAL _0) (_SUC _N) === _TRUE) ∧
  proves (thy,[]) (_LESS (_SUC _M) (_SUC _N) === _LESS _M _N) ∧
  proves (thy,[]) ((_NUMERAL _0 === _NUMERAL _0) === _TRUE) ∧
  proves (thy,[]) ((_NUMERAL _0 === _SUC _N) === _FALSE) ∧
  proves (thy,[]) ((_SUC _M === _NUMERAL _0) === _FALSE) ∧
  proves (thy,[]) ((_SUC _M === _SUC _N) === (_M === _N))

/- HOL4: Definition cexp_consts_def:
  cexp_consts (Num n) = {} ∧
  cexp_consts (Var s) = {} ∧
  cexp_consts (Pair p q) = cexp_consts p ∪ cexp_consts q ∧
  cexp_consts (Uop uop p) = cexp_consts p ∧
  cexp_consts (Binop bop p q) = cexp_consts p ∪ cexp_consts q ∧
  cexp_consts (If p q r) =  cexp_consts p ∪ cexp_consts q ∪ cexp_consts r ∧
  cexp_consts (Let s p q) = cexp_consts p ∪ cexp_consts q ∧
  cexp_consts (App s cs) = {s, LENGTH cs} ∪ BIGUNION (set (MAP cexp_consts cs)) -/
def cexp_consts : compute_exp → set (mlstring × Nat)
  | .Num _ => fun _ => False
  | .Var s => fun x => False
  | .Pair p q | .Binop _ p q => UNION (cexp_consts p) (cexp_consts q)
  | .Uop _ p => cexp_consts p
  | .If p q r => UNION (UNION (cexp_consts p) (cexp_consts q)) (cexp_consts r)
  | .Let s p q => UNION (cexp_consts p) (cexp_consts q)
  | .App s cs => UNION (fun x => x = (s,cs.length)) (BIGUNION (LIST_TO_SET (cs.map cexp_consts)))

/- HOL4: Definition cexp_vars_def:
  cexp_vars (Num n) = {} ∧
  cexp_vars (Var s) = {s} ∧
  cexp_vars (Pair p q) = cexp_vars p ∪ cexp_vars q ∧
  cexp_vars (Uop uop p) = cexp_vars p ∧
  cexp_vars (Binop bop p q) = cexp_vars p ∪ cexp_vars q ∧
  cexp_vars (If p q r) =  cexp_vars p ∪ cexp_vars q ∪ cexp_vars r ∧
  cexp_vars (Let s p q) = cexp_vars p ∪ (cexp_vars q DIFF {s}) ∧
  cexp_vars (App s cs) = BIGUNION (set (MAP cexp_vars cs)) -/
def cexp_vars : compute_exp → set mlstring
  | .Num _ => fun _ => False
  | .Var s => fun x => x = s
  | .Pair p q | .Binop _ p q => UNION (cexp_vars p) (cexp_vars q)
  | .Uop _ p => cexp_vars p
  | .If p q r => UNION (UNION (cexp_vars p) (cexp_vars q)) (cexp_vars r)
  | .Let s p q => UNION (cexp_vars p) (DIFF (cexp_vars q) (fun x => x = s))
  | .App s cs => BIGUNION (LIST_TO_SET (cs.map cexp_vars))

/- HOL4: Definition compute_thy_ok_def:
  compute_thy_ok thy ⇔
    numeral_thy_ok thy ∧
    
    (thy,[]) |- _CEXP_ADD (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                _CEXP_NUM (_ADD _M _N) ∧
    (thy,[]) |- _CEXP_ADD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM _M ∧
    (thy,[]) |- _CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                _CEXP_NUM _N ∧
    (thy,[]) |- _CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_SUB (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                _CEXP_NUM (_SUB _M _N) ∧
    (thy,[]) |- _CEXP_SUB (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM _M ∧
    (thy,[]) |- _CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_MUL (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                _CEXP_NUM (_MUL _M _N) ∧
    (thy,[]) |- _CEXP_MUL (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_DIV (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                _CEXP_NUM (_DIV _M _N) ∧
    (thy,[]) |- _CEXP_DIV (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_MOD (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                _CEXP_NUM (_MOD _M _N) ∧
    (thy,[]) |- _CEXP_MOD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM _M ∧
    (thy,[]) |- _CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_LESS (_CEXP_NUM _M) (_CEXP_NUM _N) ===
                _CEXP_NUM (_COND (_LESS _M _N) (_SUC (_NUMERAL _0))
                                               (_NUMERAL _0)) ∧
    (thy,[]) |- _CEXP_LESS (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_IF (_CEXP_NUM (_SUC _M)) _P1 _Q1 === _P1 ∧
    (thy,[]) |- _CEXP_IF (_CEXP_PAIR _P2 _Q2) _P1 _Q1 === _Q1 ∧
    (thy,[]) |- _CEXP_IF (_CEXP_NUM (_NUMERAL _0)) _P1 _Q1 === _Q1 ∧
    
    (thy,[]) |- _CEXP_FST (_CEXP_PAIR _P1 _Q1) === _P1 ∧
    (thy,[]) |- _CEXP_FST (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0) ∧
    (thy,[]) |- _CEXP_SND (_CEXP_PAIR _P1 _Q1) === _Q1 ∧
    (thy,[]) |- _CEXP_SND (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_ISPAIR (_CEXP_PAIR _P1 _Q1) ===
                _CEXP_NUM (_SUC (_NUMERAL _0)) ∧
    (thy,[]) |- _CEXP_ISPAIR (_CEXP_NUM _M) ===
                _CEXP_NUM (_NUMERAL _0) ∧
    
    (thy,[]) |- _CEXP_EQ _P1 _Q1 ===
                _CEXP_NUM (_COND (_P1 === _Q1)(_SUC (_NUMERAL _0))
                                              (_NUMERAL _0)) ∧
    (thy,[]) |- (_CEXP_PAIR _P1 _Q1 === _CEXP_PAIR _P2 _Q2) ===
                (_IF (_P1 === _P2) (_Q1 === _Q2) _FALSE) ∧
    (thy,[]) |- (_CEXP_NUM _M === _CEXP_NUM _N) === (_M === _N) ∧
    (thy,[]) |- (_CEXP_NUM _M === _CEXP_PAIR _P1 _Q1) === _FALSE ∧
    (thy,[]) |- (_CEXP_PAIR _P1 _Q1 === _CEXP_NUM _N) === _FALSE ∧
    
    (thy,[]) |- _LET _F _P1 === Comb _F _P1 -/
def compute_thy_ok (thy : holSyntax.thy) :=
  numeral_thy_ok thy ∧
  proves (thy,[]) (_CEXP_ADD (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_ADD _M _N)) ∧
  proves (thy,[]) (_CEXP_ADD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M) ∧
  proves (thy,[]) (_CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM _N) ∧
  proves (thy,[]) (_CEXP_ADD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_SUB (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_SUB _M _N)) ∧
  proves (thy,[]) (_CEXP_SUB (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M) ∧
  proves (thy,[]) (_CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_SUB (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_MUL (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_MUL _M _N)) ∧
  proves (thy,[]) (_CEXP_MUL (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_MUL (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_DIV (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_DIV _M _N)) ∧
  proves (thy,[]) (_CEXP_DIV (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_DIV (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_MOD (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_MOD _M _N)) ∧
  proves (thy,[]) (_CEXP_MOD (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM _M) ∧
  proves (thy,[]) (_CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_MOD (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_LESS (_CEXP_NUM _M) (_CEXP_NUM _N) === _CEXP_NUM (_COND (_LESS _M _N) (_SUC (_NUMERAL _0)) (_NUMERAL _0))) ∧
  proves (thy,[]) (_CEXP_LESS (_CEXP_NUM _M) (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_NUM _N) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_LESS (_CEXP_PAIR _P1 _Q1) (_CEXP_PAIR _P2 _Q2) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_IF (_CEXP_NUM (_SUC _M)) _P1 _Q1 === _P1) ∧
  proves (thy,[]) (_CEXP_IF (_CEXP_PAIR _P2 _Q2) _P1 _Q1 === _Q1) ∧
  proves (thy,[]) (_CEXP_IF (_CEXP_NUM (_NUMERAL _0)) _P1 _Q1 === _Q1) ∧
  proves (thy,[]) (_CEXP_FST (_CEXP_PAIR _P1 _Q1) === _P1) ∧
  proves (thy,[]) (_CEXP_FST (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_SND (_CEXP_PAIR _P1 _Q1) === _Q1) ∧
  proves (thy,[]) (_CEXP_SND (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_ISPAIR (_CEXP_PAIR _P1 _Q1) === _CEXP_NUM (_SUC (_NUMERAL _0))) ∧
  proves (thy,[]) (_CEXP_ISPAIR (_CEXP_NUM _M) === _CEXP_NUM (_NUMERAL _0)) ∧
  proves (thy,[]) (_CEXP_EQ _P1 _Q1 === _CEXP_NUM (_COND (_P1 === _Q1) (_SUC (_NUMERAL _0)) (_NUMERAL _0))) ∧
  proves (thy,[]) ((_CEXP_PAIR _P1 _Q1 === _CEXP_PAIR _P2 _Q2) === (_IF (_P1 === _P2) (_Q1 === _Q2) _FALSE)) ∧
  proves (thy,[]) ((_CEXP_NUM _M === _CEXP_NUM _N) === (_M === _N)) ∧
  proves (thy,[]) ((_CEXP_NUM _M === _CEXP_PAIR _P1 _Q1) === _FALSE) ∧
  proves (thy,[]) ((_CEXP_PAIR _P1 _Q1 === _CEXP_NUM _N) === _FALSE) ∧
  proves (thy,[]) (_LET _F _P1 === Comb _F _P1)

/- HOL4: (thy,[]) |- a === b ∧
  (thy,[]) |- b === c ⇒
    (thy,[]) |- a === c -/
theorem trans_equation_simple (thy : holSyntax.thy) (a b c : term) :
    proves (thy,[]) (a === b) ∧ proves (thy,[]) (b === c) → proves (thy,[]) (a === c) := by
  intro h
  simpa [term_union, term_remove] using
    (holSyntaxExtra.trans_equation thy [] [] a b b c h.2 h.1 (holSyntaxExtra.ACONV_REFL _))

/- HOL4: ∀l1 l2 r1 r2 thy rty.
    (thy,[]) |- l1 === r1 ∧ (thy,[]) |- l2 === r2 ∧ welltyped l1 ∧ welltyped l2 ∧ typeof l1 = Fun (typeof l2) rty ⇒
    (thy,[]) |- Comb l1 l2 === Comb r1 r2 -/
theorem MK_COMB_simple :
    ∀ (l1 l2 r1 r2 : term) (thy : holSyntax.thy) (rty : type),
      proves (thy,[]) (l1 === r1) ∧
      proves (thy,[]) (l2 === r2) ∧ welltyped l1 ∧ welltyped l2 ∧ typeof l1 = Fun (typeof l2) rty →
      proves (thy,[]) (Comb l1 l2 === Comb r1 r2) := by
  rintro l1 l2 r1 r2 thy rty ⟨h1,h2,w1,w2,ht⟩
  simpa [term_union, term_remove] using
    (proves.MK_COMB h1 h2 ((holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 _ _).mpr ⟨w1,w2,rty,ht⟩))

/- HOL4: (thy,[]) |- x === y ∧
  (thy,[]) |- Comb (Comb f x) r === z ⇒
    (thy,[]) |- Comb (Comb f y) r === z -/
theorem replaceL1 (thy : holSyntax.thy) (x y f r z : term) :
    proves (thy,[]) (x === y) ∧
      proves (thy,[]) (Comb (Comb f x) r === z) →
      proves (thy,[]) (Comb (Comb f y) r === z) := by
  rintro ⟨hxy, hp⟩
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxy
  have qf := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at qf
  have qfL := qf.1.2.1
  rw [term_ok] at qfL
  have qfx := qfL.1
  try rw [term_ok] at qfx
  have wparent : welltyped (Comb (Comb f x) r) := holSyntaxExtra.term_ok_welltyped _ _ qfL
  have wfx : welltyped (Comb f x) := (holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 _ _).mp wparent |>.1
  have efx : proves (thy,[]) (Comb f x === Comb f y) := by
    simpa [term_union] using proves.MK_COMB (proves.REFL thok qfx.1) hxy wfx
  have eapp : proves (thy,[]) (Comb (Comb f x) r === Comb (Comb f y) r) := by
    simpa [term_union] using proves.MK_COMB efx (proves.REFL thok qfL.2.1) wparent
  simpa [term_union] using holSyntaxExtra.trans_equation _ _ _ _ _ _ _ hp
    (holSyntaxExtra.sym_equation _ _ _ eapp) (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- x === y ∧
  (thy,[]) |- Comb f x === z ⇒
    (thy,[]) |- Comb f y === z -/
theorem replaceL2 (thy : holSyntax.thy) (x y f z : term) :
    proves (thy,[]) (x === y) ∧
      proves (thy,[]) (Comb f x === z) →
      proves (thy,[]) (Comb f y === z) := by
  rintro ⟨hxy, hp⟩
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxy
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have qL0 := q.1.2.1
  have wfx : welltyped (Comb f x) := holSyntaxExtra.term_ok_welltyped _ _ qL0
  have qL := qL0
  rw [term_ok] at qL
  have hf : term_ok (sigof thy) f := by first | exact qL.1 | exact qL.1.1
  have efx : proves (thy,[]) (Comb f x === Comb f y) := by
    simpa [term_union] using proves.MK_COMB (proves.REFL thok hf) hxy wfx
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] (Comb f y) (Comb f x) (Comb f x) z hp
    (holSyntaxExtra.sym_equation _ _ _ efx) (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- x === y ∧
  (thy,[]) |- Comb (Comb (Comb f x) s) t === z ⇒
    (thy,[]) |- Comb (Comb (Comb f y) s) t === z -/
theorem replaceL3 (thy : holSyntax.thy) (x y f s t z : term) :
    proves (thy,[]) (x === y) ∧
      proves (thy,[]) (Comb (Comb (Comb f x) s) t === z) →
      proves (thy,[]) (Comb (Comb (Comb f y) s) t === z) := by
  rintro ⟨hxy, hp⟩
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxy
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have qOuter0 := q.1.2.1
  have wtOuter : welltyped (Comb (Comb (Comb f x) s) t) := holSyntaxExtra.term_ok_welltyped _ _ qOuter0
  have qOuter := qOuter0
  rw [term_ok] at qOuter
  have qA0 := qOuter.1
  have wA : welltyped (Comb (Comb f x) s) := holSyntaxExtra.term_ok_welltyped _ _ qA0
  have qA := qA0
  rw [term_ok] at qA
  have qfx0 := qA.1
  have wfx : welltyped (Comb f x) := holSyntaxExtra.term_ok_welltyped _ _ qfx0
  have qfx := qfx0
  rw [term_ok] at qfx
  have hf : term_ok (sigof thy) f := by first | exact qfx.1 | exact qfx
  have hs : term_ok (sigof thy) s := by first | exact qA.2.1 | exact qOuter.2.1
  have et1 : proves (thy,[]) (Comb f x === Comb f y) := by
    simpa [term_union] using proves.MK_COMB (proves.REFL thok hf) hxy wfx
  have et2 : proves (thy,[]) (Comb (Comb f x) s === Comb (Comb f y) s) := by
    simpa [term_union] using proves.MK_COMB et1 (proves.REFL thok hs) wA
  have et3 : proves (thy,[]) (Comb (Comb (Comb f x) s) t === Comb (Comb (Comb f y) s) t) := by
    have ht : term_ok (sigof thy) t := qOuter.2.1
    simpa [term_union] using proves.MK_COMB et2 (proves.REFL thok ht) wtOuter
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] (Comb (Comb (Comb f y) s) t)
    (Comb (Comb (Comb f x) s) t) (Comb (Comb (Comb f x) s) t) z hp
    (holSyntaxExtra.sym_equation _ _ _ et3) (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- (x === x') ∧
  (thy,[]) |- (x === y) === r ⇒
    (thy,[]) |- (x' === y) === r -/
theorem replaceL_eq1 (thy : holSyntax.thy) (x x' y r : term) :
    proves (thy,[]) (x === x') ∧
      proves (thy,[]) ((x === y) === r) →
      proves (thy,[]) ((x' === y) === r) := by
  rintro ⟨hxx, hp⟩
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have hxy : term_ok (sigof thy) (x === y) := q.1.2.1
  have wxy : welltyped (x === y) := holSyntaxExtra.term_ok_welltyped _ _ hxy
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxx
  have hxxok := (holSyntaxExtra.proves_term_ok _ _ hxx).2.1.1
  have htypes : typeof x' = typeof x :=
    ((holSyntaxExtra.term_ok_equation _ _ _ thok.2.2).mp hxxok).2.2
  have hxy' := hxy
  rw [equation, term_ok, term_ok] at hxy'
  have hEq : term_ok (sigof thy) (holSyntax.Equal (typeof x)) := hxy'.1.1
  have hfun : proves (thy,[]) (Comb (holSyntax.Equal (typeof x)) x ===
      Comb (holSyntax.Equal (typeof x)) x') := by
    simpa [term_union] using proves.MK_COMB (proves.REFL thok hEq) hxx
      hxy'.1.2.2
  have he : proves (thy,[]) ((x === y) === (x' === y)) := by
    simpa [equation, term_union, htypes] using proves.MK_COMB hfun
      (proves.REFL thok hxy'.2.1) wxy
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] (x' === y) (x === y) (x === y) r
    hp (holSyntaxExtra.sym_equation _ _ _ he) (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- (x === x') ∧
  (thy,[]) |- (y === x) === r ⇒
    (thy,[]) |- (y === x') === r -/
theorem replaceL_eq2 (thy : holSyntax.thy) (x x' y r : term) :
    proves (thy,[]) (x === x') ∧
      proves (thy,[]) ((y === x) === r) →
      proves (thy,[]) ((y === x') === r) := by
  rintro ⟨hxx, hp⟩
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have hyx : term_ok (sigof thy) (y === x) := q.1.2.1
  have wyx : welltyped (y === x) := holSyntaxExtra.term_ok_welltyped _ _ hyx
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxx
  have hyx' := hyx
  rw [equation, term_ok, term_ok] at hyx'
  have hEq : term_ok (sigof thy) (holSyntax.Equal (typeof y)) := hyx'.1.1
  have hfun : proves (thy,[]) (Comb (holSyntax.Equal (typeof y)) y ===
      Comb (holSyntax.Equal (typeof y)) y) := proves.REFL thok hyx'.1
  have he : proves (thy,[]) ((y === x) === (y === x')) := by
    simpa [equation, term_union] using proves.MK_COMB hfun hxx
      wyx
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] (y === x') (y === x) (y === x) r
    hp (holSyntaxExtra.sym_equation _ _ _ he) (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- x === y ∧ (thy,[]) |- Comb (Comb f x) r === z ⇒ (thy,[]) |- z === Comb (Comb f y) r -/
theorem replaceR1 (thy : holSyntax.thy) (x y f r z : term) :
    proves (thy,[]) (x === y) ∧
      proves (thy,[]) (Comb (Comb f x) r === z) →
      proves (thy,[]) (z === Comb (Comb f y) r) := by
  rintro ⟨hxy, hp⟩
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxy
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have qOuter0 := q.1.2.1
  have wtOuter : welltyped (Comb (Comb f x) r) := holSyntaxExtra.term_ok_welltyped _ _ qOuter0
  have qOuter := qOuter0
  rw [term_ok] at qOuter
  have qfx0 := qOuter.1
  have wfx : welltyped (Comb f x) := holSyntaxExtra.term_ok_welltyped _ _ qfx0
  have qfx := qfx0
  rw [term_ok] at qfx
  have hf : term_ok (sigof thy) f := by first | exact qfx.1 | exact qfx
  have et : proves (thy,[]) (Comb f x === Comb f y) := by
    simpa [term_union] using proves.MK_COMB (proves.REFL thok hf) hxy wfx
  have eapp : proves (thy,[]) (Comb (Comb f x) r === Comb (Comb f y) r) := by
    have hr : term_ok (sigof thy) r := qOuter.2.1
    simpa [term_union] using proves.MK_COMB et (proves.REFL thok hr) wtOuter
  have hps : proves (thy,[]) (z === Comb (Comb f x) r) := holSyntaxExtra.sym_equation _ _ _ hp
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] z (Comb (Comb f x) r)
    (Comb (Comb f x) r) (Comb (Comb f y) r)
    eapp hps (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- x === y ∧ (thy,[]) |- Comb f x === z ⇒ (thy,[]) |- z === Comb f y -/
theorem replaceR2 (thy : holSyntax.thy) (x y f z : term) :
    proves (thy,[]) (x === y) ∧
      proves (thy,[]) (Comb f x === z) →
      proves (thy,[]) (z === Comb f y) := by
  rintro ⟨hxy, hp⟩
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxy
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have qL0 := q.1.2.1
  have wfx : welltyped (Comb f x) := holSyntaxExtra.term_ok_welltyped _ _ qL0
  have qL := qL0
  rw [term_ok] at qL
  have hf : term_ok (sigof thy) f := by first | exact qL.1 | exact qL.1.1
  have efx : proves (thy,[]) (Comb f x === Comb f y) := by
    simpa [term_union] using proves.MK_COMB (proves.REFL thok hf) hxy wfx
  have hps : proves (thy,[]) (z === Comb f x) := holSyntaxExtra.sym_equation _ _ _ hp
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] z (Comb f x) (Comb f x) (Comb f y)
    efx hps (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- x === y ∧ (thy,[]) |- Comb (Comb (Comb f x) s) t === z ⇒ (thy,[]) |- z === Comb (Comb (Comb f y) s) t -/
theorem replaceR3 (thy : holSyntax.thy) (x y f s t z : term) :
    proves (thy,[]) (x === y) ∧
      proves (thy,[]) (Comb (Comb (Comb f x) s) t === z) →
      proves (thy,[]) (z === Comb (Comb (Comb f y) s) t) := by
  rintro ⟨hxy, hp⟩
  have thok := holSyntaxExtra.proves_theory_ok _ _ hxy
  have q := (holSyntaxExtra.proves_term_ok _ _ hp).2.1.1
  rw [equation, term_ok] at q
  have qOuter0 := q.1.2.1
  have wtOuter : welltyped (Comb (Comb (Comb f x) s) t) := holSyntaxExtra.term_ok_welltyped _ _ qOuter0
  have qOuter := qOuter0
  rw [term_ok] at qOuter
  have qA0 := qOuter.1
  have wA : welltyped (Comb (Comb f x) s) := holSyntaxExtra.term_ok_welltyped _ _ qA0
  have qA := qA0
  rw [term_ok] at qA
  have qfx0 := qA.1
  have wfx : welltyped (Comb f x) := holSyntaxExtra.term_ok_welltyped _ _ qfx0
  have qfx := qfx0
  rw [term_ok] at qfx
  have hf : term_ok (sigof thy) f := by first | exact qfx.1 | exact qfx
  have hs : term_ok (sigof thy) s := by first | exact qA.2.1 | exact qOuter.2.1
  have et1 : proves (thy,[]) (Comb f x === Comb f y) := by simpa [term_union] using proves.MK_COMB (proves.REFL thok hf) hxy wfx
  have et2 : proves (thy,[]) (Comb (Comb f x) s === Comb (Comb f y) s) := by simpa [term_union] using proves.MK_COMB et1 (proves.REFL thok hs) wA
  have et : proves (thy,[]) (Comb (Comb (Comb f x) s) t === Comb (Comb (Comb f y) s) t) := by
    have ht : term_ok (sigof thy) t := qOuter.2.1
    simpa [term_union] using proves.MK_COMB et2 (proves.REFL thok ht) wtOuter
  have hps : proves (thy,[]) (z === Comb (Comb (Comb f x) s) t) := holSyntaxExtra.sym_equation _ _ _ hp
  simpa [term_union] using holSyntaxExtra.trans_equation thy [] [] z (Comb (Comb (Comb f x) s) t)
    (Comb (Comb (Comb f x) s) t) (Comb (Comb (Comb f y) s) t)
    et hps (holSyntaxExtra.ACONV_REFL _)

/- HOL4: (thy,[]) |- x === x' ∧ (thy,[]) |- (x === y) === r ⇒ (thy,[]) |- r === x' === y -/
theorem replaceR_eq1 (thy : holSyntax.thy) (x x' y r : term) :
    proves (thy,[]) (x === x') ∧
      proves (thy,[]) ((x === y) === r) →
      proves (thy,[]) (r === (x' === y)) := by
  rintro ⟨hxx, hp⟩
  have h := replaceL_eq1 thy x x' y r ⟨hxx, hp⟩
  exact holSyntaxExtra.sym_equation _ _ _ h

/- HOL4: (thy,[]) |- x === x' ∧ (thy,[]) |- (y === x) === r ⇒ (thy,[]) |- r === y === x' -/
theorem replaceR_eq2 (thy : holSyntax.thy) (x x' y r : term) :
    proves (thy,[]) (x === x') ∧
      proves (thy,[]) ((y === x) === r) →
      proves (thy,[]) (r === (y === x')) := by
  rintro ⟨hxx, hp⟩
  have h := replaceL_eq2 thy x x' y r ⟨hxx, hp⟩
  exact holSyntaxExtra.sym_equation _ _ _ h

/- HOL4: (thy,[]) |- a ∧ (thy,[]) |- b ⇒ (thy,[]) |- a === b -/
theorem DEDUCT_ANTISYM_simple (thy : holSyntax.thy) (a b : term) :
    proves (thy,[]) (a) ∧ proves (thy,[]) (b) → proves (thy,[]) (a === b) := by
  intro h
  simpa [term_union, term_remove] using proves.DEDUCT_ANTISYM h.1 h.2

namespace Aux.M15PartD

open HOL mlstring holSyntax compute_syntax

theorem mlit_m_ne_n : mlit "m" ≠ mlit "n" := by
  intro h
  cases h

theorem mlit_n_ne_m : mlit "n" ≠ mlit "m" := by
  intro h
  cases h

theorem mlit_x_ne_y : mlit "x" ≠ mlit "y" := by
  intro h
  cases h

theorem mlit_y_ne_x : mlit "y" ≠ mlit "x" := by
  intro h
  cases h

theorem typeof_has_type : ∀ (t : term) (ty : type), has_type t ty → typeof t = ty := by
  intro t ty h
  induction h with
  | var => rfl
  | const => rfl
  | comb hf ha ihf iha => simp [typeof, ihf, iha, codomain]
  | abs h ih => simp [typeof, ih, codomain]

theorem inst_num (thy : holSyntax.thy) (n : term) (c : term)
    (h : term_ok (sigof thy) n) (hnt : has_type n NumTy)
    (p : proves (thy,[]) c) : proves (thy,[]) (VSUBST [(n, _N)] c) := by
  have hi := proves.INST (th:=thy) (h:=[]) (c:=c) (ilist := [(n, _N)])
    (by
      intro s s' hm
      simp [MEM] at hm
      rcases hm with ⟨rfl,rfl⟩
      exact ⟨_,_,rfl,hnt,h⟩) p
  simpa [term_image] using hi

theorem inst_num_m (thy : holSyntax.thy) (m : term) (c : term)
    (h : term_ok (sigof thy) m) (hmt : has_type m NumTy)
    (p : proves (thy,[]) c) : proves (thy,[]) (VSUBST [(m, _M)] c) := by
  have hi := proves.INST (th:=thy) (h:=[]) (c:=c) (ilist := [(m, _M)])
    (by
      intro s s' hm
      simp [MEM] at hm
      rcases hm with ⟨rfl,rfl⟩
      exact ⟨_,_,rfl,hmt,h⟩) p
  simpa [term_image] using hi

theorem inst_num2 (thy : holSyntax.thy) (m n : term) (c : term)
    (hm : term_ok (sigof thy) m) (hmt : has_type m NumTy)
    (hn : term_ok (sigof thy) n) (hnt : has_type n NumTy)
    (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(m, _M), (n, _N)] c) := by
  have hi := proves.INST (th:=thy) (h:=[]) (c:=c)
    (ilist := [(m, _M), (n, _N)])
    (by
      intro s s' hmemb
      simp [MEM] at hmemb
      rcases hmemb with hmemb | hmemb
      · rcases hmemb with ⟨hs', hs⟩
        subst s
        subst s'
        exact ⟨_,_,rfl,hmt,hm⟩
      · rcases hmemb with ⟨hs', hs⟩
        subst s
        subst s'
        exact ⟨_,_,rfl,hnt,hn⟩) p
  simpa [term_image] using hi

theorem inst_bool2 (thy : holSyntax.thy) (x y : term) (c : term)
    (hx : term_ok (sigof thy) x) (hxt : has_type x holSyntax.Bool)
    (hy : term_ok (sigof thy) y) (hyt : has_type y holSyntax.Bool)
    (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(x, _X), (y, _Y)] c) := by
  have hi := proves.INST (th:=thy) (h:=[]) (c:=c)
    (ilist := [(x, _X), (y, _Y)])
    (by
      intro s s' hmemb
      simp [MEM] at hmemb
      rcases hmemb with hmemb | hmemb
      · rcases hmemb with ⟨hs', hs⟩
        subst s
        subst s'
        exact ⟨_,_,rfl,hxt,hx⟩
      · rcases hmemb with ⟨hs', hs⟩
        subst s
        subst s'
        exact ⟨_,_,rfl,hyt,hy⟩) p
  simpa [term_image] using hi

end Aux.M15PartD

/- HOL4: bool_thy_ok thy ⇒
    term_ok (sigof thy) _TRUE ∧
    term_ok (sigof thy) _FALSE ∧
    term_ok (sigof thy) _COND_TM ∧
    term_ok (sigof thy) _IF_TM -/
theorem bool_thy_ok_terms_ok (thy : holSyntax.thy) :
    bool_thy_ok thy →
      term_ok (sigof thy) _TRUE ∧
      term_ok (sigof thy) _FALSE ∧
      term_ok (sigof thy) _COND_TM ∧
      term_ok (sigof thy) _IF_TM := by
  intro h
  have hc := (holSyntaxExtra.proves_term_ok _ _ h.2.1).2.1
  rw [equation, term_ok] at hc
  have ht := hc.1.1.2.1
  simp [term_ok] at ht
  have hcf := (holSyntaxExtra.proves_term_ok _ _ h.2.2.1).2.1
  rw [equation, term_ok] at hcf
  have hf := hcf.1.1.2.1
  simp [term_ok] at hf
  have hi := (holSyntaxExtra.proves_term_ok _ _ h.2.2.2.1).2.1
  rw [equation, term_ok] at hi
  have hit := hi.1.1.2.1
  simp [term_ok] at hit
  have hif := (holSyntaxExtra.proves_term_ok _ _ h.2.2.2.2).2.1
  rw [equation, term_ok] at hif
  have hift := hif.1.1.2.1
  simp [term_ok] at hift
  exact ⟨ht.1.1.2.1, hf.1.1.2.1, ht.1.1.1, hit.1.1.1⟩

/- HOL4: bool_thy_ok thy ⇒ theory_ok thy -/
theorem bool_thy_ok_theory_ok (thy : holSyntax.thy) :
    bool_thy_ok thy → theory_ok thy := by
  intro h
  exact h.1

/- HOL4: numeral_thy_ok thy ⇒ theory_ok thy -/
theorem numeral_thy_ok_theory_ok (thy : holSyntax.thy) :
    numeral_thy_ok thy → theory_ok thy := by
  intro h
  exact h.1.1

/- HOL4: numeral_thy_ok thy ⇒ bool_thy_ok thy -/
theorem numeral_thy_ok_bool_thy_ok (thy : holSyntax.thy) :
    numeral_thy_ok thy → bool_thy_ok thy := by
  intro h
  exact h.1

/- HOL4: numeral_thy_ok thy ⇒
    term_ok (sigof thy) _TRUE ∧
    term_ok (sigof thy) _FALSE ∧
    term_ok (sigof thy) _COND_TM ∧
    term_ok (sigof thy) _IF_TM ∧
    term_ok (sigof thy) _ADD_TM ∧
    term_ok (sigof thy) _SUB_TM ∧
    term_ok (sigof thy) _MUL_TM ∧
    term_ok (sigof thy) _DIV_TM ∧
    term_ok (sigof thy) _MOD_TM ∧
    term_ok (sigof thy) _LESS_TM ∧
    term_ok (sigof thy) _0 ∧
    term_ok (sigof thy) _SUC_TM ∧
    term_ok (sigof thy) _BIT0_TM ∧
    term_ok (sigof thy) _BIT1_TM ∧
    term_ok (sigof thy) _NUMERAL_TM -/
theorem numeral_thy_ok_terms_ok (thy : holSyntax.thy) :
    numeral_thy_ok thy →
      term_ok (sigof thy) _TRUE ∧
      term_ok (sigof thy) _FALSE ∧
      term_ok (sigof thy) _COND_TM ∧
      term_ok (sigof thy) _IF_TM ∧
      term_ok (sigof thy) _ADD_TM ∧
      term_ok (sigof thy) _SUB_TM ∧
      term_ok (sigof thy) _MUL_TM ∧
      term_ok (sigof thy) _DIV_TM ∧
      term_ok (sigof thy) _MOD_TM ∧
      term_ok (sigof thy) _LESS_TM ∧
      term_ok (sigof thy) _0 ∧
      term_ok (sigof thy) _SUC_TM ∧
      term_ok (sigof thy) _BIT0_TM ∧
      term_ok (sigof thy) _BIT1_TM ∧
      term_ok (sigof thy) _NUMERAL_TM := by
  intro h
  rcases h with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  have hbok := bool_thy_ok_terms_ok thy hb
  rcases hbok with ⟨htrue, hfalse, hcond, hif⟩
  have hnum := (holSyntaxExtra.proves_term_ok _ _ hnum).2.1.1
  have hbit0 := (holSyntaxExtra.proves_term_ok _ _ hbit0).2.1.1
  have hbit1 := (holSyntaxExtra.proves_term_ok _ _ hbit1).2.1.1
  have hadd0 := (holSyntaxExtra.proves_term_ok _ _ hadd0).2.1.1
  have hadds := (holSyntaxExtra.proves_term_ok _ _ hadds).2.1.1
  have hsub0 := (holSyntaxExtra.proves_term_ok _ _ hsub0).2.1.1
  have hsubz := (holSyntaxExtra.proves_term_ok _ _ hsubz).2.1.1
  have hsubs := (holSyntaxExtra.proves_term_ok _ _ hsubs).2.1.1
  have hmul0 := (holSyntaxExtra.proves_term_ok _ _ hmul0).2.1.1
  have hmuls := (holSyntaxExtra.proves_term_ok _ _ hmuls).2.1.1
  have hdiv := (holSyntaxExtra.proves_term_ok _ _ hdiv).2.1.1
  have hmod := (holSyntaxExtra.proves_term_ok _ _ hmod).2.1.1
  have hless0 := (holSyntaxExtra.proves_term_ok _ _ hless0).2.1.1
  have hlesss := (holSyntaxExtra.proves_term_ok _ _ hlesss).2.1.1
  have hlessss := (holSyntaxExtra.proves_term_ok _ _ hlessss).2.1.1
  have heq0 := (holSyntaxExtra.proves_term_ok _ _ heq0).2.1.1
  have heq01 := (holSyntaxExtra.proves_term_ok _ _ heq01).2.1.1
  have heq10 := (holSyntaxExtra.proves_term_ok _ _ heq10).2.1.1
  have heqss := (holSyntaxExtra.proves_term_ok _ _ heqss).2.1.1
  have comb_left {sg : holSyntax.sig} {a b : term} (q : term_ok sg (Comb a b)) : term_ok sg a := q.1
  have comb_right {sg : holSyntax.sig} {a b : term} (q : term_ok sg (Comb a b)) : term_ok sg b := q.2.1
  have hnumtm : term_ok (sigof thy) _NUMERAL_TM := by
    simpa using (comb_left (comb_right (comb_left hnum)))
  have hbit0tm : term_ok (sigof thy) _BIT0_TM := by
    simpa using (comb_left (comb_right (comb_left hbit0)))
  have hbit1tm : term_ok (sigof thy) _BIT1_TM := by
    simpa using (comb_left (comb_right (comb_left hbit1)))
  have haddtm : term_ok (sigof thy) _ADD_TM := by
    simpa using (comb_left (comb_left (comb_right hbit0)))
  have hsuctm : term_ok (sigof thy) _SUC_TM := by
    simpa using (comb_left (comb_right hbit1))
  have hadd0lhs : term_ok (sigof thy) (_ADD (_NUMERAL _0) _N) := by
    simpa using (comb_right (comb_left hadd0))
  have hnum0 : term_ok (sigof thy) (_NUMERAL _0) := by
    simpa using (comb_right (comb_left hadd0lhs))
  have h0 : term_ok (sigof thy) _0 := by
    simpa using (comb_right hnum0)
  have hsubtm : term_ok (sigof thy) _SUB_TM := by
    simpa using (comb_left (comb_left (comb_right (comb_left hsub0))))
  have hmultm : term_ok (sigof thy) _MUL_TM := by
    simpa using (comb_left (comb_left (comb_right (comb_left hmul0))))
  have hdivtm : term_ok (sigof thy) _DIV_TM := by
    simpa using (comb_left (comb_left (comb_right (comb_left hdiv))))
  have hmodtm : term_ok (sigof thy) _MOD_TM := by
    simpa using (comb_left (comb_left (comb_right (comb_left hmod))))
  have hlesstm : term_ok (sigof thy) _LESS_TM := by
    simpa using (comb_left (comb_left (comb_right (comb_left hless0))))
  exact ⟨htrue, hfalse, hcond, hif, haddtm, hsubtm, hmultm, hdivtm,
    hmodtm, hlesstm, h0, hsuctm, hbit0tm, hbit1tm, hnumtm⟩

/- HOL4: numeral_thy_ok thy ⇒
    term_ok (sigof thy) (_NUMERAL N) = (term_ok (sigof thy) N ∧
                                        N has_type Num) -/
theorem term_ok_NUMERAL (thy : holSyntax.thy) (N : term) :
    numeral_thy_ok thy →
      (term_ok (sigof thy) (_NUMERAL N) ↔ term_ok (sigof thy) N ∧ has_type N NumTy) := by
  intro h
  have hk := numeral_thy_ok_terms_ok thy h
  rcases hk with ⟨ht,hf,hc,hi,ha,hs,hm,hd,hmod,hl,h0,hsuc,hb0,hb1,hnum⟩
  rw [term_ok]
  constructor
  · rintro ⟨_, hN, w⟩
    have hw := (holSyntaxExtra.WELLTYPED _).mp w
    cases hw with
    | comb hc hn =>
      cases hc
      exact ⟨hN, hn⟩
  · rintro ⟨hN, hn⟩
    exact ⟨hnum, hN, (holSyntaxExtra.WELLTYPED _).mpr (has_type.comb has_type.const hn)⟩

/- HOL4: _NUMERAL N has_type Num ⇔ N has_type Num -/
theorem NUMERAL_has_type (N : term) :
    has_type (_NUMERAL N) NumTy ↔ has_type N NumTy := by
  constructor
  · intro h
    cases h with
    | comb hs hN =>
      cases hs
      exact hN
  · intro h
    exact has_type.comb has_type.const h

/- HOL4: _0 has_type Num -/
theorem has_type_0 :
    has_type _0 NumTy := by exact has_type.const

/- HOL4: numeral_thy_ok thy ⇒
    term_ok (sigof thy) (_SUC N) = (term_ok (sigof thy) N ∧ N has_type Num) -/
theorem term_ok_SUC (thy : holSyntax.thy) (N : term) :
    numeral_thy_ok thy →
      (term_ok (sigof thy) (_SUC N) ↔ term_ok (sigof thy) N ∧ has_type N NumTy) := by
  intro h
  have hk := numeral_thy_ok_terms_ok thy h
  rcases hk with ⟨ht,hf,hc,hi,ha,hs,hm,hd,hmod,hl,h0,hsuc,hb0,hb1,hnum⟩
  rw [term_ok]
  constructor
  · rintro ⟨_, hN, w⟩
    have hw := (holSyntaxExtra.WELLTYPED _).mp w
    cases hw with
    | comb hc hn =>
      cases hc
      exact ⟨hN, hn⟩
  · rintro ⟨hN, hn⟩
    exact ⟨hsuc, hN, (holSyntaxExtra.WELLTYPED _).mpr (has_type.comb has_type.const hn)⟩

/- HOL4: _SUC N has_type Num ⇔ N has_type Num -/
theorem SUC_has_type (N : term) :
    has_type (_SUC N) NumTy ↔ has_type N NumTy := by
  constructor
  · intro h
    cases h with
    | comb hs hN =>
      cases hs
      exact hN
  · intro h
    exact has_type.comb has_type.const h

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) n ∧ n has_type Num ⇒
    (thy,[]) |- _NUMERAL n === n -/
theorem NUMERAL_eqn (thy : holSyntax.thy) (n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) n ∧
      has_type n NumTy →
      proves (thy,[]) (_NUMERAL n === n) := by
  rintro ⟨hthy, hn, hnt⟩
  have hp := Aux.M15PartD.inst_num thy n _ hn hnt hthy.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) n ∧ n has_type Num ⇒
    (thy,[]) |- _BIT0 n === _ADD n n -/
theorem BIT0_eqn (thy : holSyntax.thy) (n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) n ∧
      has_type n NumTy →
      proves (thy,[]) (_BIT0 n === _ADD n n) := by
  rintro ⟨hthy, hn, hnt⟩
  have hp := Aux.M15PartD.inst_num thy n _ hn hnt hthy.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) n ∧ n has_type Num ⇒
    (thy,[]) |- _BIT1 n === _SUC (_ADD n n) -/
theorem BIT1_eqn (thy : holSyntax.thy) (n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) n ∧
      has_type n NumTy →
      proves (thy,[]) (_BIT1 n === _SUC (_ADD n n)) := by
  rintro ⟨hthy, hn, hnt⟩
  have hp := Aux.M15PartD.inst_num thy n _ hn hnt hthy.2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _ADD (_NUMERAL _0) n === n ∧
    (thy,[]) |- _ADD (_SUC m) n === _SUC (_ADD m n) -/
theorem ADD_eqn (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_ADD (_NUMERAL _0) n === n) ∧
      proves (thy,[]) (_ADD (_SUC m) n === _SUC (_ADD m n)) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  constructor
  · have hp := Aux.M15PartD.inst_num thy n _ hn hnt hadd0
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp
  · have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hadds
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
      Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _SUB (_NUMERAL _0) n === _NUMERAL _0 ∧
    (thy,[]) |- _SUB m (_NUMERAL _0) === m ∧
    (thy,[]) |- _SUB (_SUC m) (_SUC n) === _SUB m n -/
theorem SUB_eqn (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_SUB (_NUMERAL _0) n === _NUMERAL _0) ∧
      proves (thy,[]) (_SUB m (_NUMERAL _0) === m) ∧
      proves (thy,[]) (_SUB (_SUC m) (_SUC n) === _SUB m n) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  constructor
  · have hp := Aux.M15PartD.inst_num thy n _ hn hnt hsub0
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp
  · constructor
    · have hp := Aux.M15PartD.inst_num_m thy m _ hm hmt hsubz
      simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp
    · have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hsubs
      simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
        Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _MUL (_NUMERAL _0) n === _NUMERAL _0 ∧
    (thy,[]) |- _MUL (_SUC m) n === _ADD n (_MUL m n) -/
theorem MUL_eqn (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_MUL (_NUMERAL _0) n === _NUMERAL _0) ∧
      proves (thy,[]) (_MUL (_SUC m) n === _ADD n (_MUL m n)) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  constructor
  · have hp := Aux.M15PartD.inst_num thy n _ hn hnt hmul0
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp
  · have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hmuls
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
      Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _LESS m (_NUMERAL _0) === _FALSE ∧
    (thy,[]) |- _LESS (_NUMERAL _0) (_SUC n) === _TRUE ∧
    (thy,[]) |- _LESS (_SUC m) (_SUC n) === _LESS m n -/
theorem LESS_eqn (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_LESS m (_NUMERAL _0) === _FALSE) ∧
      proves (thy,[]) (_LESS (_NUMERAL _0) (_SUC n) === _TRUE) ∧
      proves (thy,[]) (_LESS (_SUC m) (_SUC n) === _LESS m n) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  constructor
  · have hp := Aux.M15PartD.inst_num_m thy m _ hm hmt hless0
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp
  · constructor
    · have hp := Aux.M15PartD.inst_num thy n _ hn hnt hlesss
      simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp
    · have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hlessss
      simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
        Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- (_NUMERAL _0 === _NUMERAL _0) === _TRUE -/
theorem EQ_eqn1 (thy : holSyntax.thy) :
    numeral_thy_ok thy → proves (thy,[]) ((_NUMERAL _0 === _NUMERAL _0) === _TRUE) := by
  intro h
  rcases h with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  exact heq0

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) n ∧ n has_type Num ⇒
    (thy,[]) |- (_NUMERAL _0 === _SUC n) === _FALSE -/
theorem EQ_eqn2 (thy : holSyntax.thy) (n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) n ∧
      has_type n NumTy →
      proves (thy,[]) ((_NUMERAL _0 === _SUC n) === _FALSE) := by
  rintro ⟨hthy, hn, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  have hp := Aux.M15PartD.inst_num thy n _ hn hnt heq01
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- (_SUC m === _NUMERAL _0) === _FALSE -/
theorem EQ_eqn3 (thy : holSyntax.thy) (m : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) ((_SUC m === _NUMERAL _0) === _FALSE) := by
  rintro ⟨hthy, hm, hmt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  have hp := Aux.M15PartD.inst_num_m thy m _ hm hmt heq10
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- (_SUC m === _SUC n) === (m === n) -/
theorem EQ_eqn4 (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) ((_SUC m === _SUC n) === (m === n)) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  have htm := Aux.M15PartD.typeof_has_type m NumTy hmt
  have htn := Aux.M15PartD.typeof_has_type n NumTy hnt
  have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt heqss
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
    htm, htn, Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: bool_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _COND _TRUE m n === m ∧
    (thy,[]) |- _COND _FALSE m n === n -/
theorem COND_eqn (thy : holSyntax.thy) (m n : term) :
    bool_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_COND _TRUE m n === m) ∧
      proves (thy,[]) (_COND _FALSE m n === n) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  have hcondT := hthy.2.1
  have hcondF := hthy.2.2.1
  constructor
  · have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hcondT
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
      Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp
  · have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hcondF
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
      Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: bool_thy_ok thy ∧
  term_ok (sigof thy) x ∧ term_ok (sigof thy) y ∧
  x has_type Bool ∧ y has_type Bool ⇒
    (thy,[]) |- _IF _TRUE x y === x ∧
    (thy,[]) |- _IF _FALSE x y === y -/
theorem IF_eqn (thy : holSyntax.thy) (x y : term) :
    bool_thy_ok thy ∧
      term_ok (sigof thy) x ∧ term_ok (sigof thy) y ∧
      has_type x holSyntax.Bool ∧ has_type y holSyntax.Bool →
      proves (thy,[]) (_IF _TRUE x y === x) ∧
      proves (thy,[]) (_IF _FALSE x y === y) := by
  rintro ⟨hthy, hx, hy, hxt, hyt⟩
  have hifT := hthy.2.2.2.1
  have hifF := hthy.2.2.2.2
  constructor
  · have hp := Aux.M15PartD.inst_bool2 thy x y _ hx hxt hy hyt hifT
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
      Aux.M15PartD.mlit_x_ne_y, Aux.M15PartD.mlit_y_ne_x] using hp
  · have hp := Aux.M15PartD.inst_bool2 thy x y _ hx hxt hy hyt hifF
    simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
      Aux.M15PartD.mlit_x_ne_y, Aux.M15PartD.mlit_y_ne_x] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _DIV m n ===
                _COND (n === _NUMERAL _0) (_NUMERAL _0)
                      (_COND (_LESS m n) (_NUMERAL _0)
                             (_SUC (_DIV (_SUB m n) n))) -/
theorem DIV_eqn (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
        proves (thy,[]) (_DIV m n ===
        _COND (n === _NUMERAL _0) (_NUMERAL _0) (_COND (_LESS m n) (_NUMERAL _0) (_SUC (_DIV (_SUB m n) n)))) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hdiv
  have htm := Aux.M15PartD.typeof_has_type m NumTy hmt
  have htn := Aux.M15PartD.typeof_has_type n NumTy hnt
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
    htm, htn,
    Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _MOD m n ===
                _COND (n === _NUMERAL _0) m
                      (_COND (_LESS m n) m
                             (_MOD (_SUB m n) n)) -/
theorem MOD_eqn (thy : holSyntax.thy) (m n : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
        proves (thy,[]) (_MOD m n ===
        _COND (n === _NUMERAL _0) m (_COND (_LESS m n) m (_MOD (_SUB m n) n))) := by
  rintro ⟨hthy, hm, hn, hmt, hnt⟩
  rcases hthy with ⟨hb, hnum, hbit0, hbit1, hadd0, hadds, hsub0, hsubz,
    hsubs, hmul0, hmuls, hdiv, hmod, hless0, hlesss, hlessss,
    heq0, heq01, heq10, heqss⟩
  have hp := Aux.M15PartD.inst_num2 thy m n _ hm hmt hn hnt hmod
  have htm := Aux.M15PartD.typeof_has_type m NumTy hmt
  have htn := Aux.M15PartD.typeof_has_type n NumTy hnt
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof,
    htm, htn,
    Aux.M15PartD.mlit_m_ne_n, Aux.M15PartD.mlit_n_ne_m] using hp

/- HOL4: _COND p m n has_type Num ⇔
  p has_type Bool ∧ m has_type Num ∧ n has_type Num -/
theorem COND_has_type (p m n : term) :
    has_type (_COND p m n) NumTy ↔ has_type p holSyntax.Bool ∧ has_type m NumTy ∧ has_type n NumTy := by
  constructor
  · intro h
    cases h with
    | comb h1 hn =>
      cases h1 with
      | comb h2 hm =>
        cases h2 with
        | comb hc hp =>
          cases hc
          exact ⟨hp, hm, hn⟩
  · rintro ⟨hp, hm, hn⟩
    exact has_type.comb (has_type.comb (has_type.comb has_type.const hp) hm) hn

/- HOL4: _LESS m n has_type Bool ⇔ m has_type Num ∧ n has_type Num -/
theorem LESS_has_type (m n : term) :
    has_type (_LESS m n) holSyntax.Bool ↔ has_type m NumTy ∧ has_type n NumTy := by
  constructor
  · intro h
    cases h with
    | comb h1 hn =>
      cases h1 with
      | comb hc hm =>
        cases hc
        exact ⟨hm, hn⟩
  · rintro ⟨hm, hn⟩
    exact has_type.comb (has_type.comb has_type.const hm) hn

/- HOL4: _SUB m n has_type Num ⇔ m has_type Num ∧ n has_type Num -/
theorem SUB_has_type (m n : term) :
    has_type (_SUB m n) NumTy ↔ has_type m NumTy ∧ has_type n NumTy := by
  constructor
  · intro h
    cases h with
    | comb h1 hn =>
      cases h1 with
      | comb hc hm =>
        cases hc
        exact ⟨hm, hn⟩
  · rintro ⟨hm, hn⟩
    exact has_type.comb (has_type.comb has_type.const hm) hn

/- HOL4: _MOD m n has_type Num ⇔ m has_type Num ∧ n has_type Num -/
theorem MOD_has_type (m n : term) :
    has_type (_MOD m n) NumTy ↔ has_type m NumTy ∧ has_type n NumTy := by
  constructor
  · intro h
    cases h with
    | comb h1 hn =>
      cases h1 with
      | comb hc hm =>
        cases hc
        exact ⟨hm, hn⟩
  · rintro ⟨hm, hn⟩
    exact has_type.comb (has_type.comb has_type.const hm) hn

/- HOL4: _DIV m n has_type Num ⇔ m has_type Num ∧ n has_type Num -/
theorem DIV_has_type (m n : term) :
    has_type (_DIV m n) NumTy ↔ has_type m NumTy ∧ has_type n NumTy := by
  constructor
  · intro h
    cases h with
    | comb h1 hn =>
      cases h1 with
      | comb hc hm =>
        cases hc
        exact ⟨hm, hn⟩
  · rintro ⟨hm, hn⟩
    exact has_type.comb (has_type.comb has_type.const hm) hn

open _root_.Aux.M15PartF (TEq b2t_true b2t_false b2t_type) in
theorem _root_.Aux.M15PartF.condT {thy : holSyntax.thy} {p a b : term} (h : bool_thy_ok thy)
    (hp : TEq thy holSyntax.Bool p _TRUE) (ha : TEq thy NumTy a a) (hb : TEq thy NumTy b b) :
    TEq thy NumTy (_COND p a b) a :=
  (((TEq.app (.refl h.1 (bool_thy_ok_terms_ok thy h).2.2.1 .const) hp).app ha).app hb).trans
    (.ofr (COND_eqn thy a b ⟨h, ha.okl, hb.okl, ha.hty, hb.hty⟩).1 ha.hty)

open _root_.Aux.M15PartF (TEq b2t_true b2t_false b2t_type) in
theorem _root_.Aux.M15PartF.condF {thy : holSyntax.thy} {p a b : term} (h : bool_thy_ok thy)
    (hp : TEq thy holSyntax.Bool p _FALSE) (ha : TEq thy NumTy a a) (hb : TEq thy NumTy b b) :
    TEq thy NumTy (_COND p a b) b :=
  (((TEq.app (.refl h.1 (bool_thy_ok_terms_ok thy h).2.2.1 .const) hp).app ha).app hb).trans
    (.ofr (COND_eqn thy a b ⟨h, ha.okl, hb.okl, ha.hty, hb.hty⟩).2 hb.hty)

open _root_.Aux.M15PartF (TEq b2t_true b2t_false b2t_type) in
theorem _root_.Aux.M15PartF.ifT {thy : holSyntax.thy} {p a b : term} (h : bool_thy_ok thy)
    (hp : TEq thy holSyntax.Bool p _TRUE) (ha : TEq thy holSyntax.Bool a a)
    (hb : TEq thy holSyntax.Bool b b) : TEq thy holSyntax.Bool (_IF p a b) a :=
  (((TEq.app (.refl h.1 (bool_thy_ok_terms_ok thy h).2.2.2 .const) hp).app ha).app hb).trans
    (.ofr (IF_eqn thy a b ⟨h, ha.okl, hb.okl, ha.hty, hb.hty⟩).1 ha.hty)

open _root_.Aux.M15PartF (TEq b2t_true b2t_false b2t_type) in
theorem _root_.Aux.M15PartF.ifF {thy : holSyntax.thy} {p a b : term} (h : bool_thy_ok thy)
    (hp : TEq thy holSyntax.Bool p _FALSE) (ha : TEq thy holSyntax.Bool a a)
    (hb : TEq thy holSyntax.Bool b b) : TEq thy holSyntax.Bool (_IF p a b) b :=
  (((TEq.app (.refl h.1 (bool_thy_ok_terms_ok thy h).2.2.2 .const) hp).app ha).app hb).trans
    (.ofr (IF_eqn thy a b ⟨h, ha.okl, hb.okl, ha.hty, hb.hty⟩).2 hb.hty)

open _root_.Aux.M15PartF (TEq b2t_true b2t_false b2t_type) in
/-- Reflexivity of the numeral constants. -/
theorem _root_.Aux.M15PartF.numC {thy : holSyntax.thy} (h : numeral_thy_ok thy) :
    (TEq thy (Fun NumTy (Fun NumTy NumTy)) _ADD_TM _ADD_TM ∧
     TEq thy (Fun NumTy (Fun NumTy NumTy)) _SUB_TM _SUB_TM ∧
     TEq thy (Fun NumTy (Fun NumTy NumTy)) _MUL_TM _MUL_TM ∧
     TEq thy (Fun NumTy (Fun NumTy NumTy)) _DIV_TM _DIV_TM ∧
     TEq thy (Fun NumTy (Fun NumTy NumTy)) _MOD_TM _MOD_TM) ∧
    TEq thy (Fun NumTy (Fun NumTy holSyntax.Bool)) _LESS_TM _LESS_TM ∧
    TEq thy NumTy _0 _0 ∧
    (TEq thy (Fun NumTy NumTy) _SUC_TM _SUC_TM ∧
     TEq thy (Fun NumTy NumTy) _BIT0_TM _BIT0_TM ∧
     TEq thy (Fun NumTy NumTy) _BIT1_TM _BIT1_TM) ∧
    TEq thy NumTy (_NUMERAL _0) _0 := by
  have t := h.1.1
  rcases numeral_thy_ok_terms_ok thy h with ⟨ht,hf,hc,hi,ha,hs,hm,hd,hmod,hl,h0,hsuc,hb0,hb1,hnum⟩
  exact ⟨⟨.refl t ha .const, .refl t hs .const, .refl t hm .const, .refl t hd .const,
    .refl t hmod .const⟩, .refl t hl .const, .refl t h0 .const,
    ⟨.refl t hsuc .const, .refl t hb0 .const, .refl t hb1 .const⟩,
    .ofr (NUMERAL_eqn thy _0 ⟨h, h0, .const⟩) .const⟩

open _root_.Aux.M15PartF (TEq condT condF numC) in
theorem _root_.Aux.M15PartF.mod0 {thy : holSyntax.thy} {m : term} (h : numeral_thy_ok thy)
    (hm : TEq thy NumTy m m) : TEq thy NumTy (_MOD m (_NUMERAL _0)) m := by
  obtain ⟨⟨-, hs, -, -, hd⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
  have z := hz.trans hz.symm
  have k : TEq thy NumTy (_COND (_LESS m (_NUMERAL _0)) m (_MOD (_SUB m (_NUMERAL _0)) (_NUMERAL _0))) _ :=
    ((TEq.app (.refl h.1.1 (bool_thy_ok_terms_ok thy h.1).2.2.1 .const) ((hl.app hm).app z)).app hm).app
      ((hd.app ((hs.app hm).app z)).app z)
  exact (TEq.ofr (MOD_eqn thy m _ ⟨h, hm.okl, z.okl, hm.hty, z.hty⟩)
    (.comb (.comb (.comb .const (.comb (.comb .const z.hty) z.hty)) hm.hty) k.hty)).trans
    (condT h.1 (.ofr (EQ_eqn1 thy h) .const) hm (k.trans k.symm))

open _root_.Aux.M15PartF (TEq condT condF numC) in
theorem _root_.Aux.M15PartF.div0 {thy : holSyntax.thy} {m : term} (h : numeral_thy_ok thy)
    (hm : TEq thy NumTy m m) : TEq thy NumTy (_DIV m (_NUMERAL _0)) (_NUMERAL _0) := by
  obtain ⟨⟨-, hs, -, hd, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
  have z := hz.trans hz.symm
  have k : TEq thy NumTy (_COND (_LESS m (_NUMERAL _0)) (_NUMERAL _0)
      (_SUC (_DIV (_SUB m (_NUMERAL _0)) (_NUMERAL _0)))) _ :=
    ((TEq.app (.refl h.1.1 (bool_thy_ok_terms_ok thy h.1).2.2.1 .const) ((hl.app hm).app z)).app z).app
      (hsuc.app ((hd.app ((hs.app hm).app z)).app z))
  exact (TEq.ofr (DIV_eqn thy m _ ⟨h, hm.okl, z.okl, hm.hty, z.hty⟩)
    (.comb (.comb (.comb .const (.comb (.comb .const z.hty) z.hty)) z.hty) k.hty)).trans
    (condT h.1 (.ofr (EQ_eqn1 thy h) .const) z (k.trans k.symm))

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- _MOD m (_NUMERAL _0) === m -/
theorem MOD_eqn1 (thy : holSyntax.thy) (m : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) (_MOD m (_NUMERAL _0) === m) := by
  rintro ⟨h, hm, tm⟩
  exact (Aux.M15PartF.mod0 h (.refl h.1.1 hm tm)).prf

/- HOL4: numeral_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- _DIV m (_NUMERAL _0) === _NUMERAL _0 -/
theorem DIV_eqn1 (thy : holSyntax.thy) (m : term) :
    numeral_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) (_DIV m (_NUMERAL _0) === _NUMERAL _0) := by
  rintro ⟨h, hm, tm⟩
  exact (Aux.M15PartF.div0 h (.refl h.1.1 hm tm)).prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- _BIT0 _0 === _0 -/
theorem BIT0_0 (thy : holSyntax.thy) :
    numeral_thy_ok thy → proves (thy,[]) (_BIT0 _0 === _0) := by
  intro h
  rcases numeral_thy_ok_terms_ok thy h with ⟨ht,hf,hc,hi,ha,hs,hm,hd,hmod,hl,h0,hsuc,hb0,hb1,hnum⟩
  have hb := BIT0_eqn thy _0 ⟨h, h0, has_type_0⟩
  have hn := NUMERAL_eqn thy _0 ⟨h, h0, has_type_0⟩
  have ha := ADD_eqn thy _0 _0 ⟨h, h0, h0, has_type_0, has_type_0⟩ |>.1
  have hac : proves (thy,[]) (_ADD _0 _0 === _0) := by
    simpa using replaceL1 thy (_NUMERAL _0) _0 _ADD_TM _0 _0 ⟨hn, ha⟩
  exact trans_equation_simple thy _ (_ADD _0 _0) _ ⟨hb, hac⟩

/- HOL4: typeof (num2term n) = Num -/
theorem num2term_typeof (n : Nat) :
    typeof (num2term n) = NumTy := by
  induction n with
  | zero => rfl
  | succ n ih => simp [num2term, typeof, ih, codomain]

/- HOL4: num2term n has_type Num -/
theorem num2term_has_type (n : Nat) :
    has_type (num2term n) NumTy := by
  induction n with
  | zero => exact has_type.const
  | succ n ih => exact has_type.comb has_type.const ih

/- HOL4: welltyped (num2term n) -/
theorem num2term_welltyped (n : Nat) :
    welltyped (num2term n) := by
  exact ⟨NumTy, num2term_has_type n⟩

/- HOL4: numeral_thy_ok thy ⇒ term_ok (sigof thy) (num2term n) -/
theorem num2term_term_ok (thy : holSyntax.thy) (n : Nat) :
    numeral_thy_ok thy → term_ok (sigof thy) (num2term n) := by
  intro h
  rcases numeral_thy_ok_terms_ok thy h with ⟨ht,hf,hc,hi,ha,hs,hm,hd,hmod,hl,h0,hsuc,hb0,hb1,hnum⟩
  induction n with
  | zero => simpa [num2term] using h0
  | succ n ih =>
    rw [num2term]
    exact (term_ok_SUC thy (num2term n) h).mpr ⟨ih, num2term_has_type n⟩

/- HOL4: ∀n. VSUBST is (num2term n) = num2term n -/
theorem num2term_VSUBST («is» : List (term × term)) :
    ∀ n : Nat, VSUBST «is» (num2term n) = num2term n := by
  intro n
  induction n with
  | zero => simp [num2term, VSUBST]
  | succ n ih => simp [num2term, VSUBST, ih]

/- HOL4: ∀n. typeof (num2bit n) = Num -/
theorem num2bit_typeof :
    ∀ n : Nat, typeof (num2bit n) = NumTy := by
  let rec go (n : Nat) : typeof (num2bit n) = NumTy := by
    by_cases h0 : n = 0
    · simp [num2bit, h0, typeof]
    · rw [num2bit, if_neg h0]
      split <;> simp [typeof, codomain, go (n / 2)]
  exact go

/- HOL4: ∀n. num2bit n has_type Num -/
theorem num2bit_has_type :
    ∀ n : Nat, has_type (num2bit n) NumTy := by
  let rec go (n : Nat) : has_type (num2bit n) NumTy := by
    by_cases h0 : n = 0
    · rw [num2bit, if_pos h0]
      exact has_type.const
    · rw [num2bit, if_neg h0]
      split
      · exact has_type.comb has_type.const (go (n / 2))
      · exact has_type.comb has_type.const (go (n / 2))
  exact go

/- HOL4: ∀n. welltyped (num2bit n) -/
theorem num2bit_welltyped :
    ∀ n : Nat, welltyped (num2bit n) := by
  intro n
  exact ⟨NumTy, num2bit_has_type n⟩

/- HOL4: numeral_thy_ok thy ⇒ term_ok (sigof thy) (num2bit n) -/
theorem num2bit_term_ok (thy : holSyntax.thy) (n : Nat) :
    numeral_thy_ok thy → term_ok (sigof thy) (num2bit n) := by
  intro h
  rcases numeral_thy_ok_terms_ok thy h with ⟨ht,hf,hc,hi,ha,hs,hm,hd,hmod,hl,h0,hsuc,hb0,hb1,hnum⟩
  let rec go (n : Nat) : term_ok (sigof thy) (num2bit n) := by
    by_cases h0n : n = 0
    · simp [num2bit, h0n]
      exact h0
    · rw [num2bit, if_neg h0n]
      split
      · rw [term_ok]
        exact ⟨hb0, go (n / 2), (holSyntaxExtra.WELLTYPED _).mpr
          (has_type.comb has_type.const (num2bit_has_type (n / 2)))⟩
      · rw [term_ok]
        exact ⟨hb1, go (n / 2), (holSyntaxExtra.WELLTYPED _).mpr
          (has_type.comb has_type.const (num2bit_has_type (n / 2)))⟩
  exact go n

/- HOL4: ∀n. VSUBST is (num2bit n) = num2bit n -/
theorem num2bit_VSUBST («is» : List (term × term)) :
    ∀ n : Nat, VSUBST «is» (num2bit n) = num2bit n := by
  let rec go (n : Nat) : VSUBST «is» (num2bit n) = num2bit n := by
    by_cases h : n = 0
    · simp [num2bit, h, VSUBST]
    · rw [num2bit, if_neg h]
      simp only [VSUBST]
      split <;> simp [go (n / 2), VSUBST]
  exact go

open _root_.Aux.M15PartF (TEq) in
theorem _root_.Aux.M15PartF.numT {thy : holSyntax.thy} (h : numeral_thy_ok thy) (n : Nat) :
    TEq thy NumTy (num2term n) (num2term n) :=
  .refl h.1.1 (num2term_term_ok thy n h) (num2term_has_type n)

open _root_.Aux.M15PartF (TEq numC numT) in
theorem _root_.Aux.M15PartF.addT {thy : holSyntax.thy} (h : numeral_thy_ok thy) (n : Nat) :
    ∀ m, TEq thy NumTy (_ADD (num2term m) (num2term n)) (num2term (m + n))
  | 0 => by
    obtain ⟨⟨ha, -, -, -, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
    have k := (ADD_eqn thy _0 (num2term n) ⟨h, h0.okl, (numT h n).okl, h0.hty, (numT h n).hty⟩).1
    rw [Nat.zero_add]
    exact ((ha.app hz.symm).app (numT h n)).trans (.ofr k (numT h n).hty)
  | m+1 => by
    obtain ⟨⟨ha, -, -, -, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
    have ih := addT h n m
    have k := (ADD_eqn thy (num2term m) (num2term n)
      ⟨h, (numT h m).okl, (numT h n).okl, (numT h m).hty, (numT h n).hty⟩).2
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact (TEq.ofr k (hsuc.app ih).hty).trans (hsuc.app ih)

open _root_.Aux.M15PartF (TEq numC numT) in
theorem _root_.Aux.M15PartF.subT {thy : holSyntax.thy} (h : numeral_thy_ok thy) :
    ∀ m n, TEq thy NumTy (_SUB (num2term m) (num2term n)) (num2term (m - n))
  | 0, n => by
    obtain ⟨⟨-, ha, -, -, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
    have k := (SUB_eqn thy _0 (num2term n) ⟨h, h0.okl, (numT h n).okl, h0.hty, (numT h n).hty⟩).1
    rw [Nat.zero_sub]
    exact (((ha.app hz.symm).app (numT h n)).trans (.ofr k hz.hty)).trans hz
  | m+1, 0 => by
    obtain ⟨⟨-, ha, -, -, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
    have hm := numT h (m+1)
    have k := (SUB_eqn thy (num2term (m+1)) _0 ⟨h, hm.okl, h0.okl, hm.hty, h0.hty⟩).2.1
    exact ((ha.app hm).app hz.symm).trans (.ofr k hm.hty)
  | m+1, n+1 => by
    have ih := subT h m n
    have k := (SUB_eqn thy (num2term m) (num2term n)
      ⟨h, (numT h m).okl, (numT h n).okl, (numT h m).hty, (numT h n).hty⟩).2.2
    rw [Nat.add_sub_add_right]
    exact (TEq.ofr k ih.hty).trans ih

open _root_.Aux.M15PartF (TEq numC numT addT) in
theorem _root_.Aux.M15PartF.mulT {thy : holSyntax.thy} (h : numeral_thy_ok thy) (n : Nat) :
    ∀ m, TEq thy NumTy (_MUL (num2term m) (num2term n)) (num2term (m * n))
  | 0 => by
    obtain ⟨⟨-, -, ha, -, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
    have k := (MUL_eqn thy _0 (num2term n) ⟨h, h0.okl, (numT h n).okl, h0.hty, (numT h n).hty⟩).1
    rw [Nat.zero_mul]
    exact (((ha.app hz.symm).app (numT h n)).trans (.ofr k hz.hty)).trans hz
  | m+1 => by
    obtain ⟨⟨ha, -, -, -, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
    have ih := (ha.app (numT h n)).app (mulT h n m)
    have k := (MUL_eqn thy (num2term m) (num2term n)
      ⟨h, (numT h m).okl, (numT h n).okl, (numT h m).hty, (numT h n).hty⟩).2
    rw [show (m + 1) * n = n + m * n by rw [Nat.succ_mul, Nat.add_comm]]
    exact ((TEq.ofr k ih.hty).trans ih).trans (addT h (m * n) n)

open _root_.Aux.M15PartF (TEq numC numT b2t_true b2t_false) in
theorem _root_.Aux.M15PartF.lessT {thy : holSyntax.thy} (h : numeral_thy_ok thy) :
    ∀ m n, TEq thy holSyntax.Bool (_LESS (num2term m) (num2term n)) (bool2term (m < n))
  | m, 0 => by
    obtain ⟨-, hl, h0, -, hz⟩ := numC h
    have hm := numT h m
    have k := (LESS_eqn thy (num2term m) _0 ⟨h, hm.okl, h0.okl, hm.hty, h0.hty⟩).1
    rw [b2t_false (Nat.not_lt_zero m)]
    exact ((hl.app hm).app hz.symm).trans (.ofr k .const)
  | 0, n+1 => by
    obtain ⟨-, hl, h0, -, hz⟩ := numC h
    have hn := numT h n
    have k := (LESS_eqn thy _0 (num2term n) ⟨h, h0.okl, hn.okl, h0.hty, hn.hty⟩).2.1
    rw [b2t_true (Nat.succ_pos n)]
    exact ((hl.app hz.symm).app (numT h (n+1))).trans (.ofr k .const)
  | m+1, n+1 => by
    have ih := lessT h m n
    have k := (LESS_eqn thy (num2term m) (num2term n)
      ⟨h, (numT h m).okl, (numT h n).okl, (numT h m).hty, (numT h n).hty⟩).2.2
    rw [show (m + 1 < n + 1) = (m < n) from propext Nat.succ_lt_succ_iff]
    exact (TEq.ofr k ih.hty).trans ih

open _root_.Aux.M15PartF (TEq numC numT b2t_true b2t_false) in
theorem _root_.Aux.M15PartF.eqT {thy : holSyntax.thy} (h : numeral_thy_ok thy) :
    ∀ m n, TEq thy holSyntax.Bool (num2term m === num2term n) (bool2term (m = n))
  | 0, 0 => by
    obtain ⟨-, hl, h0, -, hz⟩ := numC h
    rw [b2t_true (rfl : 0 = 0)]
    exact (hz.symm.eq hz.symm).trans (.ofr (EQ_eqn1 thy h) .const)
  | 0, n+1 => by
    obtain ⟨-, hl, h0, -, hz⟩ := numC h
    have hn := numT h n
    rw [b2t_false (by omega : ¬ 0 = n + 1)]
    exact (hz.symm.eq (numT h (n+1))).trans (.ofr (EQ_eqn2 thy _ ⟨h, hn.okl, hn.hty⟩) .const)
  | m+1, 0 => by
    obtain ⟨-, hl, h0, -, hz⟩ := numC h
    have hn := numT h m
    rw [b2t_false (by omega : ¬ m + 1 = 0)]
    exact ((numT h (m+1)).eq hz.symm).trans (.ofr (EQ_eqn3 thy _ ⟨h, hn.okl, hn.hty⟩) .const)
  | m+1, n+1 => by
    have ih := eqT h m n
    have k := EQ_eqn4 thy (num2term m) (num2term n)
      ⟨h, (numT h m).okl, (numT h n).okl, (numT h m).hty, (numT h n).hty⟩
    rw [show (m + 1 = n + 1) = (m = n) from propext Nat.succ_inj]
    exact (TEq.ofr k ih.hty).trans ih

open _root_.Aux.M15PartF (TEq numC numT condT condF subT lessT eqT div0 b2t_true b2t_false) in
theorem _root_.Aux.M15PartF.divT {thy : holSyntax.thy} (h : numeral_thy_ok thy) (n : Nat) (m : Nat) :
    TEq thy NumTy (_DIV (num2term m) (num2term n)) (num2term (SAFEDIV m n)) := by
  obtain ⟨⟨-, hs, -, hd, -⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
  have z := hz.trans hz.symm
  have hc : TEq thy _ _COND_TM _COND_TM := .refl h.1.1 (bool_thy_ok_terms_ok thy h.1).2.2.1 .const
  by_cases hn : n = 0
  · subst hn
    exact (((hd.app (numT h m)).app hz.symm).trans (div0 h (numT h m))).trans hz
  · induction m using Nat.strongRecOn with
    | _ m ih =>
      have tm := numT h m
      have tn := numT h n
      have e0 : TEq thy holSyntax.Bool (num2term n === _NUMERAL _0) _FALSE := by
        have := (tn.eq hz).trans (eqT h n 0)
        rwa [b2t_false hn] at this
      have r := hsuc.app ((hd.app ((hs.app tm).app tn)).app tn)
      have c := ((hc.app ((hl.app tm).app tn)).app z).app r
      have start := (TEq.ofr (DIV_eqn thy _ _ ⟨h, tm.okl, tn.okl, tm.hty, tn.hty⟩)
        (.comb (.comb (.comb .const e0.hty) z.hty) c.hty)).trans (condF h.1 e0 z c)
      refine start.trans ?_
      have l := lessT h m n
      by_cases hlt : m < n
      · rw [b2t_true hlt] at l
        rw [SAFEDIV, if_neg hn, Nat.div_eq_of_lt hlt]
        exact (condT h.1 l z r).trans hz
      · rw [b2t_false hlt] at l
        refine (condF h.1 l z r).trans ?_
        have i := ih (m - n) (by omega)
        have e : SAFEDIV m n = SAFEDIV (m - n) n + 1 := by
          rw [SAFEDIV, SAFEDIV, if_neg hn, if_neg hn, Nat.div_eq_sub_div (by omega) (by omega)]
        rw [e]
        exact hsuc.app (((hd.app (subT h m n)).app tn).trans i)

open _root_.Aux.M15PartF (TEq numC numT condT condF subT lessT eqT mod0 b2t_true b2t_false) in
theorem _root_.Aux.M15PartF.modT {thy : holSyntax.thy} (h : numeral_thy_ok thy) (n : Nat) (m : Nat) :
    TEq thy NumTy (_MOD (num2term m) (num2term n)) (num2term (SAFEMOD m n)) := by
  obtain ⟨⟨-, hs, -, -, hd⟩, hl, h0, ⟨hsuc, -, -⟩, hz⟩ := numC h
  have hc : TEq thy _ _COND_TM _COND_TM := .refl h.1.1 (bool_thy_ok_terms_ok thy h.1).2.2.1 .const
  by_cases hn : n = 0
  · subst hn
    exact ((hd.app (numT h m)).app hz.symm).trans (mod0 h (numT h m))
  · induction m using Nat.strongRecOn with
    | _ m ih =>
      have tm := numT h m
      have tn := numT h n
      have e0 : TEq thy holSyntax.Bool (num2term n === _NUMERAL _0) _FALSE := by
        have := (tn.eq hz).trans (eqT h n 0)
        rwa [b2t_false hn] at this
      have r := (hd.app ((hs.app tm).app tn)).app tn
      have c := ((hc.app ((hl.app tm).app tn)).app tm).app r
      have start := (TEq.ofr (MOD_eqn thy _ _ ⟨h, tm.okl, tn.okl, tm.hty, tn.hty⟩)
        (.comb (.comb (.comb .const e0.hty) tm.hty) c.hty)).trans (condF h.1 e0 tm c)
      refine start.trans ?_
      have l := lessT h m n
      by_cases hlt : m < n
      · rw [b2t_true hlt] at l
        rw [SAFEMOD, if_neg hn, Nat.mod_eq_of_lt hlt]
        exact condT h.1 l tm r
      · rw [b2t_false hlt] at l
        refine (condF h.1 l tm r).trans ?_
        have i := ih (m - n) (by omega)
        have e : SAFEMOD m n = SAFEMOD (m - n) n := by
          rw [SAFEMOD, SAFEMOD, if_neg hn, if_neg hn, Nat.mod_eq_sub_mod (by omega)]
        rw [e]
        exact ((hd.app (subT h m n)).app tn).trans i

open _root_.Aux.M15PartF (TEq numC numT addT) in
theorem _root_.Aux.M15PartF.bitT {thy : holSyntax.thy} (h : numeral_thy_ok thy) (n : Nat) :
    TEq thy NumTy (num2bit n) (num2term n) := by
  obtain ⟨⟨ha, -, -, -, -⟩, hl, h0, ⟨hsuc, hb0, hb1⟩, hz⟩ := numC h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [num2bit]
    by_cases hn : n = 0
    · subst hn
      exact h0
    · rw [if_neg hn]
      have i := ih (n / 2) (by omega)
      have t := numT h (n / 2)
      have d := addT h (n / 2) (n / 2)
      by_cases hm : n % 2 = 0
      · rw [if_pos hm]
        rw [show n / 2 + n / 2 = n by omega] at d
        exact ((hb0.app i).trans (.ofr (BIT0_eqn thy _ ⟨h, t.okl, t.hty⟩) d.hty)).trans d
      · rw [if_neg hm]
        have d' := hsuc.app d
        have e : num2term n = _SUC (num2term (n / 2 + n / 2)) := by
          rw [show n = (n / 2 + n / 2) + 1 by omega, num2term]
          congr 2; omega
        rw [e]
        exact ((hb1.app i).trans (.ofr (BIT1_eqn thy _ ⟨h, t.okl, t.hty⟩) d'.hty)).trans d'

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2term (m + n) === _ADD (num2term m) (num2term n) -/
theorem num2term_ADD (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2term (m + n) === _ADD (num2term m) (num2term n)) := by
  intro h; exact (Aux.M15PartF.addT h n m).symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _ADD (num2term m) (num2term n) === num2term (m + n) -/
theorem ADD_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_ADD (num2term m) (num2term n) === num2term (m + n)) := by
  intro h; exact (Aux.M15PartF.addT h n m).prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2term (m - n) === _SUB (num2term m) (num2term n) -/
theorem num2term_SUB (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2term (m - n) === _SUB (num2term m) (num2term n)) := by
  intro h; exact (Aux.M15PartF.subT h m n).symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _SUB (num2term m) (num2term n) === num2term (m − n) -/
theorem SUB_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_SUB (num2term m) (num2term n) === num2term (m - n)) := by
  intro h; exact (Aux.M15PartF.subT h m n).prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2term (m * n) === _MUL (num2term m) (num2term n) -/
theorem num2term_MUL (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2term (m * n) === _MUL (num2term m) (num2term n)) := by
  intro h; exact (Aux.M15PartF.mulT h n m).symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _MUL (num2term m) (num2term n) === num2term (m * n) -/
theorem MUL_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_MUL (num2term m) (num2term n) === num2term (m * n)) := by
  intro h; exact (Aux.M15PartF.mulT h n m).prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- bool2term (m < n) === _LESS (num2term m) (num2term n) -/
theorem bool2term_LESS_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (bool2term (m < n) === _LESS (num2term m) (num2term n)) := by
  intro h; exact (Aux.M15PartF.lessT h m n).symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _LESS (num2term m) (num2term n) === bool2term (m < n) -/
theorem LESS_bool2term_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_LESS (num2term m) (num2term n) === bool2term (m < n)) := by
  intro h; exact (Aux.M15PartF.lessT h m n).prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- bool2term (m = n) === (num2term m === num2term n) -/
theorem bool2term_EQ_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (bool2term (m = n) === (num2term m === num2term n)) := by
  intro h; exact (Aux.M15PartF.eqT h m n).symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- (num2term m === num2term n) === bool2term (m = n) -/
theorem EQ_bool2term_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) ((num2term m === num2term n) === bool2term (m = n)) := by
  intro h; exact (Aux.M15PartF.eqT h m n).prf

/- HOL4: ∀m n. 0 < n ∧ n ≤ m ⇒ SUC ((m - n) DIV n) = m DIV n -/
theorem SUB_DIV :
    ∀ m n : Nat, 0 < n ∧ n ≤ m → Nat.succ ((m - n) / n) = m / n := by
  intro m n h
  have hd := Nat.sub_mul_div m n 1
  simp only [Nat.mul_one] at hd
  rw [hd]
  have hp : 0 < m / n := (Nat.div_pos_iff).2 ⟨h.1, h.2⟩
  omega

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |-_DIV (num2term m) (num2term n) === num2term (m SAFEDIV n) -/
theorem DIV_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_DIV (num2term m) (num2term n) === num2term (SAFEDIV m n)) := by
  intro h; exact (Aux.M15PartF.divT h n m).prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- num2term (m SAFEDIV n) === _DIV (num2term m) (num2term n) -/
theorem num2term_DIV (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2term (SAFEDIV m n) === _DIV (num2term m) (num2term n)) := by
  intro h; exact (Aux.M15PartF.divT h n m).symm.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |-_MOD (num2term m) (num2term n) === num2term (m SAFEMOD n) -/
theorem MOD_num2term (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_MOD (num2term m) (num2term n) === num2term (SAFEMOD m n)) := by
  intro h; exact (Aux.M15PartF.modT h n m).prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- num2term (m SAFEMOD n) === _MOD (num2term m) (num2term n) -/
theorem num2term_MOD (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2term (SAFEMOD m n) === _MOD (num2term m) (num2term n)) := by
  intro h; exact (Aux.M15PartF.modT h n m).symm.prf

/- HOL4: numeral_thy_ok thy ⇒
    ∀n. (thy,[]) |- num2bit n === num2term n -/
theorem num2bit_num2term (thy : holSyntax.thy) :
    numeral_thy_ok thy → ∀ n : Nat, proves (thy,[]) (num2bit n === num2term n) := by
  intro h n; exact (Aux.M15PartF.bitT h n).prf

open _root_.Aux.M15PartF (TEq numC addT subT mulT divT modT lessT eqT bitT) in
/-- The operations on binary numerals. -/
theorem _root_.Aux.M15PartF.bitOps {thy : holSyntax.thy} (h : numeral_thy_ok thy) (m n : Nat) :
    (TEq thy NumTy (_ADD (num2bit m) (num2bit n)) (num2bit (m + n)) ∧
     TEq thy NumTy (_SUB (num2bit m) (num2bit n)) (num2bit (m - n)) ∧
     TEq thy NumTy (_MUL (num2bit m) (num2bit n)) (num2bit (m * n)) ∧
     TEq thy NumTy (_DIV (num2bit m) (num2bit n)) (num2bit (SAFEDIV m n)) ∧
     TEq thy NumTy (_MOD (num2bit m) (num2bit n)) (num2bit (SAFEMOD m n))) ∧
    TEq thy holSyntax.Bool (_LESS (num2bit m) (num2bit n)) (bool2term (m < n)) ∧
    TEq thy holSyntax.Bool (num2bit m === num2bit n) (bool2term (m = n)) := by
  obtain ⟨⟨ha, hs, hm, hd, hmod⟩, hl, -, -, -⟩ := numC h
  have bm := bitT h m
  have bn := bitT h n
  exact ⟨⟨(((ha.app bm).app bn).trans (addT h n m)).trans (bitT h _).symm,
    (((hs.app bm).app bn).trans (subT h m n)).trans (bitT h _).symm,
    (((hm.app bm).app bn).trans (mulT h n m)).trans (bitT h _).symm,
    (((hd.app bm).app bn).trans (divT h n m)).trans (bitT h _).symm,
    (((hmod.app bm).app bn).trans (modT h n m)).trans (bitT h _).symm⟩,
    ((hl.app bm).app bn).trans (lessT h m n), (bm.eq bn).trans (eqT h m n)⟩

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2bit (m + n) === _ADD (num2bit m) (num2bit n) -/
theorem num2bit_ADD (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (num2bit (m + n) === _ADD (num2bit m) (num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.1.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _ADD (num2bit m) (num2bit n) === num2bit (m + n) -/
theorem ADD_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (_ADD (num2bit m) (num2bit n) === num2bit (m + n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.1.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2bit (m - n) === _SUB (num2bit m) (num2bit n) -/
theorem num2bit_SUB (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (num2bit (m - n) === _SUB (num2bit m) (num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.1.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _SUB (num2bit m) (num2bit n) === num2bit (m − n) -/
theorem SUB_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (_SUB (num2bit m) (num2bit n) === num2bit (m - n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.1.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2bit (m * n) === _MUL (num2bit m) (num2bit n) -/
theorem num2bit_MUL (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (num2bit (m * n) === _MUL (num2bit m) (num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.2.1.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _MUL (num2bit m) (num2bit n) === num2bit (m * n) -/
theorem MUL_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (_MUL (num2bit m) (num2bit n) === num2bit (m * n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.2.1.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2bit (m SAFEDIV n) === _DIV (num2bit m) (num2bit n) -/
theorem num2bit_DIV (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2bit (SAFEDIV m n) === _DIV (num2bit m) (num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.2.2.1.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _DIV (num2bit m) (num2bit n) === num2bit (m SAFEDIV n) -/
theorem DIV_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_DIV (num2bit m) (num2bit n) === num2bit (SAFEDIV m n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.2.2.1.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- num2bit (m SAFEMOD n) === _MOD (num2bit m) (num2bit n) -/
theorem num2bit_MOD (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (num2bit (SAFEMOD m n) === _MOD (num2bit m) (num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.2.2.2.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _MOD (num2bit m) (num2bit n) === num2bit (m SAFEMOD n) -/
theorem MOD_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_MOD (num2bit m) (num2bit n) === num2bit (SAFEMOD m n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).1.2.2.2.2.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- bool2term (m < n) === _LESS (num2bit m) (num2bit n) -/
theorem bool2term_LESS_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (bool2term (m < n) === _LESS (num2bit m) (num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).2.1.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- _LESS (num2bit m) (num2bit n) === bool2term (m < n) -/
theorem LESS_bool2term_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy →
      proves (thy,[]) (_LESS (num2bit m) (num2bit n) === bool2term (m < n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).2.1.prf

/- HOL4: numeral_thy_ok thy ⇒
    (thy,[]) |- bool2term (m = n) === (num2bit m === num2bit n) -/
theorem bool2term_EQ_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) (bool2term (m = n) === (num2bit m === num2bit n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).2.2.symm.prf

/- HOL4: numeral_thy_ok thy ⇒ (thy,[]) |- (num2bit m === num2bit n) === bool2term (m = n) -/
theorem EQ_bool2term_num2bit (thy : holSyntax.thy) (m n : Nat) :
    numeral_thy_ok thy → proves (thy,[]) ((num2bit m === num2bit n) === bool2term (m = n)) := by
  intro h; exact (Aux.M15PartF.bitOps h m n).2.2.prf

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) f ∧ term_ok (sigof thy) p1 ∧
  f has_type (Fun Cexp Cexp) ∧ p1 has_type Cexp ⇒
    (thy,[]) |- _LET f p1 === Comb f p1 -/
theorem LET_eqn (thy : holSyntax.thy) (f p1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) f ∧ term_ok (sigof thy) p1 ∧
      has_type f (Fun Cexp Cexp) ∧ has_type p1 Cexp →
      proves (thy,[]) (_LET f p1 === Comb f p1) := by
  rintro ⟨h, hf, hp, tf, tp⟩
  have k := Aux.M15PartF.instFP hf hp tf tp
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8
      (Aux.M15PartF.drop8 h.2))))).2.2
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_IF (_CEXP_NUM (_SUC m)) p1 q1 === p1 -/
theorem CEXP_IF_eqn1 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_IF (_CEXP_NUM (_SUC m)) p1 q1 === p1) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_IF (_CEXP_PAIR p2 q2) p1 q1 === q1 -/
theorem CEXP_IF_eqn2 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_IF (_CEXP_PAIR p2 q2) p1 q1 === q1) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq'
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_IF (_CEXP_NUM (_NUMERAL _0)) p1 q1 === q1 -/
theorem CEXP_IF_eqn3 (thy : holSyntax.thy) (p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_IF (_CEXP_NUM (_NUMERAL _0)) p1 q1 === q1) := by
  rintro ⟨h, hp, hq, tp, tq⟩
  have k := Aux.M15PartF.instPQ hp hq tp tq
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _CEXP_ADD (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_ADD m n) -/
theorem CEXP_ADD_eqn1 (thy : holSyntax.thy) (m n : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_CEXP_ADD (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_ADD m n)) := by
  rintro ⟨h, hm, hn, tm, tn⟩
  have k := Aux.M15PartF.instMN hm hn tm tn h.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_ADD (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM m -/
theorem CEXP_ADD_eqn2 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_ADD (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM m) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq h.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  n has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_ADD (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM n -/
theorem CEXP_ADD_eqn3 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type n NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_ADD (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM n) := by
  rintro ⟨h, hn, hp, hq, tn, tp, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq h.2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_ADD (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_ADD_eqn4 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_ADD (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq' h.2.2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _CEXP_SUB (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_SUB m n) -/
theorem CEXP_SUB_eqn1 (thy : holSyntax.thy) (m n : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_CEXP_SUB (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_SUB m n)) := by
  rintro ⟨h, hm, hn, tm, tn⟩
  have k := Aux.M15PartF.instMN hm hn tm tn (Aux.M15PartF.drop4 h.2).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_SUB (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM m -/
theorem CEXP_SUB_eqn2 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_SUB (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM m) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq (Aux.M15PartF.drop4 h.2).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  n has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_SUB (_CEXP_PAIR p1 q1) (_CEXP_NUM n) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_SUB_eqn3 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type n NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_SUB (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hn, hp, hq, tn, tp, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq (Aux.M15PartF.drop4 h.2).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_SUB (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_SUB_eqn4 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_SUB (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq' (Aux.M15PartF.drop4 h.2).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _CEXP_MUL (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_MUL m n) -/
theorem CEXP_MUL_eqn1 (thy : holSyntax.thy) (m n : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_CEXP_MUL (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_MUL m n)) := by
  rintro ⟨h, hm, hn, tm, tn⟩
  have k := Aux.M15PartF.instMN hm hn tm tn (Aux.M15PartF.drop8 h.2).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_MUL (_CEXP_NUM m) (_CEXP_PAIR p1 q1) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_MUL_eqn2 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_MUL (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq (Aux.M15PartF.drop8 h.2).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  n has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_MUL (_CEXP_PAIR p1 q1) (_CEXP_NUM n) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_MUL_eqn3 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type n NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_MUL (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hn, hp, hq, tn, tp, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq (Aux.M15PartF.drop8 h.2).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_MUL (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_MUL_eqn4 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_MUL (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq' (Aux.M15PartF.drop8 h.2).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _CEXP_DIV (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_DIV m n) -/
theorem CEXP_DIV_eqn1 (thy : holSyntax.thy) (m n : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_CEXP_DIV (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_DIV m n)) := by
  rintro ⟨h, hm, hn, tm, tn⟩
  have k := Aux.M15PartF.instMN hm hn tm tn (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 h.2)).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_DIV (_CEXP_NUM m) (_CEXP_PAIR p1 q1) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_DIV_eqn2 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_DIV (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 h.2)).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  n has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_DIV (_CEXP_PAIR p1 q1) (_CEXP_NUM n) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_DIV_eqn3 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type n NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_DIV (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hn, hp, hq, tn, tp, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 h.2)).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_DIV (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_DIV_eqn4 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_DIV (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq'
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 h.2)).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _CEXP_MOD (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_MOD m n) -/
theorem CEXP_MOD_eqn1 (thy : holSyntax.thy) (m n : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_CEXP_MOD (_CEXP_NUM m) (_CEXP_NUM n) === _CEXP_NUM (_MOD m n)) := by
  rintro ⟨h, hm, hn, tm, tn⟩
  have k := Aux.M15PartF.instMN hm hn tm tn (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_MOD (_CEXP_NUM m) (_CEXP_PAIR p1 q1) ===
                _CEXP_NUM m -/
theorem CEXP_MOD_eqn2 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_MOD (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM m) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  n has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_MOD (_CEXP_PAIR p1 q1) (_CEXP_NUM n) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_MOD_eqn3 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type n NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_MOD (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hn, hp, hq, tn, tp, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_MOD (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_MOD_eqn4 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_MOD (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq'
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
  m has_type Num ∧ n has_type Num ⇒
    (thy,[]) |- _CEXP_LESS (_CEXP_NUM m) (_CEXP_NUM n) ===
                _CEXP_NUM (_COND (_LESS m n) (_SUC (_NUMERAL _0))
                                             (_NUMERAL _0)) -/
theorem CEXP_LESS_eqn1 (thy : holSyntax.thy) (m n : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) n ∧
      has_type m NumTy ∧ has_type n NumTy →
      proves (thy,[]) (_CEXP_LESS (_CEXP_NUM m) (_CEXP_NUM n) ===
        _CEXP_NUM (_COND (_LESS m n) (_SUC (_NUMERAL _0)) (_NUMERAL _0))) := by
  rintro ⟨h, hm, hn, tm, tn⟩
  have k := Aux.M15PartF.instMN hm hn tm tn
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  m has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_LESS (_CEXP_NUM m) (_CEXP_PAIR p1 q1) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_LESS_eqn2 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type m NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_LESS (_CEXP_NUM m) (_CEXP_PAIR p1 q1) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hm, hp, hq, tm, tp, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  n has_type Num ∧ p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_LESS (_CEXP_PAIR p1 q1) (_CEXP_NUM n) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_LESS_eqn3 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧ term_ok (sigof thy) p1 ∧
      term_ok (sigof thy) q1 ∧
      has_type n NumTy ∧ has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_LESS (_CEXP_PAIR p1 q1) (_CEXP_NUM n) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hn, hp, hq, tn, tp, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ∧
  p2 has_type Cexp ∧ q2 has_type Cexp ⇒
    (thy,[]) |- _CEXP_LESS (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) ===
                _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_LESS_eqn4 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      term_ok (sigof thy) p2 ∧ term_ok (sigof thy) q2 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp ∧ has_type p2 Cexp ∧ has_type q2 Cexp →
      proves (thy,[]) (_CEXP_LESS (_CEXP_PAIR p1 q1) (_CEXP_PAIR p2 q2) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hp, hq, hp', hq', tp, tq, tp', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq'
    (Aux.M15PartF.drop4 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_FST (_CEXP_PAIR p1 q1) === p1 -/
theorem CEXP_FST_eqn1 (thy : holSyntax.thy) (p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_FST (_CEXP_PAIR p1 q1) === p1) := by
  rintro ⟨h, hp, hq, tp, tq⟩
  have k := Aux.M15PartF.instPQ hp hq tp tq
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- _CEXP_FST (_CEXP_NUM m) === _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_FST_eqn2 (thy : holSyntax.thy) (m : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) (_CEXP_FST (_CEXP_NUM m) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hm, tm⟩
  have k := Aux.M15PartF.instM hm tm (Aux.M15PartF.drop4
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_SND (_CEXP_PAIR p1 q1) === q1 -/
theorem CEXP_SND_eqn1 (thy : holSyntax.thy) (p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_SND (_CEXP_PAIR p1 q1) === q1) := by
  rintro ⟨h, hp, hq, tp, tq⟩
  have k := Aux.M15PartF.instPQ hp hq tp tq (Aux.M15PartF.drop4
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- _CEXP_SND (_CEXP_NUM m) === _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_SND_eqn2 (thy : holSyntax.thy) (m : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) (_CEXP_SND (_CEXP_NUM m) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hm, tm⟩
  have k := Aux.M15PartF.instM hm tm (Aux.M15PartF.drop4
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
  p1 has_type Cexp ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_ISPAIR (_CEXP_PAIR p1 q1) ===
                _CEXP_NUM (_SUC (_NUMERAL _0)) -/
theorem CEXP_ISPAIR_eqn1 (thy : holSyntax.thy) (p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧ term_ok (sigof thy) q1 ∧
      has_type p1 Cexp ∧ has_type q1 Cexp →
      proves (thy,[]) (_CEXP_ISPAIR (_CEXP_PAIR p1 q1) === _CEXP_NUM (_SUC (_NUMERAL _0))) := by
  rintro ⟨h, hp, hq, tp, tq⟩
  have k := Aux.M15PartF.instPQ hp hq tp tq (Aux.M15PartF.drop4
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).2.2.2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- _CEXP_ISPAIR (_CEXP_NUM m) === _CEXP_NUM (_NUMERAL _0) -/
theorem CEXP_ISPAIR_eqn2 (thy : holSyntax.thy) (m : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) (_CEXP_ISPAIR (_CEXP_NUM m) === _CEXP_NUM (_NUMERAL _0)) := by
  rintro ⟨h, hm, tm⟩
  have k := Aux.M15PartF.instM hm tm (Aux.M15PartF.drop8
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ p1 has_type Cexp ∧
  term_ok (sigof thy) q1 ∧ q1 has_type Cexp ⇒
    (thy,[]) |- _CEXP_EQ p1 q1 ===
                _CEXP_NUM (_COND (p1 === q1)(_SUC (_NUMERAL _0))
                                            (_NUMERAL _0)) -/
theorem CEXP_EQ_eqn1 (thy : holSyntax.thy) (p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧
      has_type p1 Cexp ∧
      term_ok (sigof thy) q1 ∧
      has_type q1 Cexp →
      proves (thy,[]) (_CEXP_EQ p1 q1 ===
        _CEXP_NUM (_COND (p1 === q1) (_SUC (_NUMERAL _0)) (_NUMERAL _0))) := by
  rintro ⟨h, hp, tp, hq, tq⟩
  have k := Aux.M15PartF.instPQ hp hq tp tq (Aux.M15PartF.drop8
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).2.1
  have e1 := Aux.M15PartD.typeof_has_type _ _ tp
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, e1, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) p1 ∧ p1 has_type Cexp ∧
  term_ok (sigof thy) q1 ∧ q1 has_type Cexp ∧
  term_ok (sigof thy) p2 ∧ p2 has_type Cexp ∧
  term_ok (sigof thy) q2 ∧ q2 has_type Cexp ⇒
    (thy,[]) |- (_CEXP_PAIR p1 q1 === _CEXP_PAIR p2 q2) ===
                (_IF (p1 === p2) (q1 === q2) _FALSE) -/
theorem CEXP_EQ_eqn2 (thy : holSyntax.thy) (p1 q1 p2 q2 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) p1 ∧
      has_type p1 Cexp ∧
      term_ok (sigof thy) q1 ∧
      has_type q1 Cexp ∧
      term_ok (sigof thy) p2 ∧
      has_type p2 Cexp ∧
      term_ok (sigof thy) q2 ∧
      has_type q2 Cexp →
      proves (thy,[]) ((_CEXP_PAIR p1 q1 === _CEXP_PAIR p2 q2) === _IF (p1 === p2) (q1 === q2) _FALSE) := by
  rintro ⟨h, hp, tp, hq, tq, hp', tp', hq', tq'⟩
  have k := Aux.M15PartF.instPP hp hq hp' hq' tp tq tp' tq'
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).2.2.1
  have e1 := Aux.M15PartD.typeof_has_type _ _ tp
  have e2 := Aux.M15PartD.typeof_has_type _ _ tq
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, e1, e2, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ n has_type Num ∧
  term_ok (sigof thy) m ∧ m has_type Num ⇒
    (thy,[]) |- (_CEXP_NUM m === _CEXP_NUM n) === (m === n) -/
theorem CEXP_EQ_eqn3 (thy : holSyntax.thy) (n m : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧
      has_type n NumTy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy →
      proves (thy,[]) ((_CEXP_NUM m === _CEXP_NUM n) === (m === n)) := by
  rintro ⟨h, hn, tn, hm, tm⟩
  have k := Aux.M15PartF.instMN hm hn tm tn (Aux.M15PartF.drop8
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2)))).2.2.2.1
  have e1 := Aux.M15PartD.typeof_has_type _ _ tm
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, e1, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) m ∧ m has_type Num ∧
  term_ok (sigof thy) p1 ∧ p1 has_type Cexp ∧
  term_ok (sigof thy) q1 ∧ q1 has_type Cexp ⇒
    (thy,[]) |- (_CEXP_NUM m === _CEXP_PAIR p1 q1) === _FALSE -/
theorem CEXP_EQ_eqn4 (thy : holSyntax.thy) (m p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) m ∧
      has_type m NumTy ∧
      term_ok (sigof thy) p1 ∧
      has_type p1 Cexp ∧
      term_ok (sigof thy) q1 ∧
      has_type q1 Cexp →
      proves (thy,[]) ((_CEXP_NUM m === _CEXP_PAIR p1 q1) === _FALSE) := by
  rintro ⟨h, hm, tm, hp, tp, hq, tq⟩
  have k := Aux.M15PartF.instMP hm hp hq tm tp tq (Aux.M15PartF.drop4 (Aux.M15PartF.drop8
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))))).1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ∧
  term_ok (sigof thy) n ∧ n has_type Num ∧
  term_ok (sigof thy) p1 ∧ p1 has_type Cexp ∧
  term_ok (sigof thy) q1 ∧ q1 has_type Cexp ⇒
    (thy,[]) |- (_CEXP_PAIR p1 q1 === _CEXP_NUM n) === _FALSE -/
theorem CEXP_EQ_eqn5 (thy : holSyntax.thy) (n p1 q1 : term) :
    compute_thy_ok thy ∧
      term_ok (sigof thy) n ∧
      has_type n NumTy ∧
      term_ok (sigof thy) p1 ∧
      has_type p1 Cexp ∧
      term_ok (sigof thy) q1 ∧
      has_type q1 Cexp →
      proves (thy,[]) ((_CEXP_PAIR p1 q1 === _CEXP_NUM n) === _FALSE) := by
  rintro ⟨h, hn, tn, hp, tp, hq, tq⟩
  have k := Aux.M15PartF.instNP hn hp hq tn tp tq (Aux.M15PartF.drop4 (Aux.M15PartF.drop8
    (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 (Aux.M15PartF.drop8 h.2))))).2.1
  simpa [VSUBST, holSyntaxLib.REV_ASSOCD, equation, typeof, Aux.M15PartF.names] using k

/- HOL4: compute_thy_ok thy ⇒
    (* bools *)
    term_ok (sigof thy) _TRUE ∧
    term_ok (sigof thy) _FALSE ∧
    term_ok (sigof thy) _COND_TM ∧
    term_ok (sigof thy) _IF_TM ∧
    (* nums *)
    term_ok (sigof thy) _ADD_TM ∧
    term_ok (sigof thy) _SUB_TM ∧
    term_ok (sigof thy) _MUL_TM ∧
    term_ok (sigof thy) _DIV_TM ∧
    term_ok (sigof thy) _MOD_TM ∧
    term_ok (sigof thy) _LESS_TM ∧
    term_ok (sigof thy) _0 ∧
    term_ok (sigof thy) _SUC_TM ∧
    term_ok (sigof thy) _BIT0_TM ∧
    term_ok (sigof thy) _BIT1_TM ∧
    term_ok (sigof thy) _NUMERAL_TM ∧
    (* cexps *)
    term_ok (sigof thy) _CEXP_ADD_TM ∧
    term_ok (sigof thy) _CEXP_SUB_TM ∧
    term_ok (sigof thy) _CEXP_MUL_TM ∧
    term_ok (sigof thy) _CEXP_DIV_TM ∧
    term_ok (sigof thy) _CEXP_MOD_TM ∧
    term_ok (sigof thy) _CEXP_LESS_TM ∧
    term_ok (sigof thy) _CEXP_NUM_TM ∧
    term_ok (sigof thy) _CEXP_IF_TM ∧
    term_ok (sigof thy) _CEXP_PAIR_TM ∧
    term_ok (sigof thy) _CEXP_FST_TM ∧
    term_ok (sigof thy) _CEXP_SND_TM ∧
    term_ok (sigof thy) _CEXP_ISPAIR_TM ∧
    term_ok (sigof thy) _CEXP_EQ_TM ∧
    (* let *)
    term_ok (sigof thy) _LET_TM ∧
    (* types *)
    type_ok (tysof thy) Cexp -/
theorem compute_thy_ok_terms_ok (thy : holSyntax.thy) :
    compute_thy_ok thy →
      term_ok (sigof thy) _TRUE ∧
      term_ok (sigof thy) _FALSE ∧
      term_ok (sigof thy) _COND_TM ∧
      term_ok (sigof thy) _IF_TM ∧
      term_ok (sigof thy) _ADD_TM ∧
      term_ok (sigof thy) _SUB_TM ∧
      term_ok (sigof thy) _MUL_TM ∧
      term_ok (sigof thy) _DIV_TM ∧
      term_ok (sigof thy) _MOD_TM ∧
      term_ok (sigof thy) _LESS_TM ∧
      term_ok (sigof thy) _0 ∧
      term_ok (sigof thy) _SUC_TM ∧
      term_ok (sigof thy) _BIT0_TM ∧
      term_ok (sigof thy) _BIT1_TM ∧
      term_ok (sigof thy) _NUMERAL_TM ∧
      term_ok (sigof thy) _CEXP_ADD_TM ∧
      term_ok (sigof thy) _CEXP_SUB_TM ∧
      term_ok (sigof thy) _CEXP_MUL_TM ∧
      term_ok (sigof thy) _CEXP_DIV_TM ∧
      term_ok (sigof thy) _CEXP_MOD_TM ∧
      term_ok (sigof thy) _CEXP_LESS_TM ∧
      term_ok (sigof thy) _CEXP_NUM_TM ∧
      term_ok (sigof thy) _CEXP_IF_TM ∧
      term_ok (sigof thy) _CEXP_PAIR_TM ∧
      term_ok (sigof thy) _CEXP_FST_TM ∧
      term_ok (sigof thy) _CEXP_SND_TM ∧
      term_ok (sigof thy) _CEXP_ISPAIR_TM ∧
      term_ok (sigof thy) _CEXP_EQ_TM ∧
      term_ok (sigof thy) _LET_TM ∧
      type_ok (thy_tysof thy) Cexp := by
  intro h
  have hn := numeral_thy_ok_terms_ok thy h.1
  have hd {a b : term} (k : proves (thy,[]) (a === b)) : term_ok (sigof thy) a :=
    (Aux.M15PartF.eq_ok k).1
  have un {a b : term} (k : term_ok (sigof thy) (Comb a b)) : term_ok (sigof thy) a := k.1
  have ar {a b : term} (k : term_ok (sigof thy) (Comb a b)) : term_ok (sigof thy) b := k.2.1
  have s2 := Aux.M15PartF.drop4 h.2
  have s3 := Aux.M15PartF.drop4 s2
  have s4 := Aux.M15PartF.drop4 s3
  have s5 := Aux.M15PartF.drop4 s4
  have s6 := Aux.M15PartF.drop4 s5
  have s7 := Aux.M15PartF.drop4 s6
  have s8 := Aux.M15PartF.drop4 s7
  have s9 := Aux.M15PartF.drop4 s8
  have s10 := Aux.M15PartF.drop4 s9
  have add := hd h.2.2.1
  have fst := hd s7.2.2.2.1
  rcases hn with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
    un (un add), un (un (hd s2.1)), un (un (hd s3.1)), un (un (hd s4.1)), un (un (hd s5.1)),
    un (un (hd s6.1)), un (ar (un add)), un (un (un (hd s7.1))), un (un (ar add)),
    un fst, un (hd s8.2.1), un (hd s8.2.2.2.1), un (un (hd s9.2.1)), un (un (hd s10.2.2)),
    ar (hd s10.2.2)⟩

/- HOL4: compute_thy_ok thy ⇒ theory_ok thy -/
theorem compute_thy_ok_theory_ok (thy : holSyntax.thy) :
    compute_thy_ok thy → theory_ok thy := by
  intro h
  exact h.1.1.1

/- HOL4: compute_thy_ok thy ⇒ numeral_thy_ok thy -/
theorem compute_thy_ok_numeral_thy_ok (thy : holSyntax.thy) :
    compute_thy_ok thy → numeral_thy_ok thy := by
  intro h
  exact h.1

/- HOL4: compute_thy_ok thy ⇒ bool_thy_ok thy -/
theorem compute_thy_ok_bool_thy_ok (thy : holSyntax.thy) :
    compute_thy_ok thy → bool_thy_ok thy := by
  intro h
  exact h.1.1

/- HOL4: ∀cv. typeof (cexp2term cv) = Cexp -/
theorem cexp2term_typeof :
    ∀ cv : compute_exp, typeof (cexp2term cv) = Cexp := by
  exact fun cv => holSyntaxExtra.WELLTYPED_LEMMA _ _ (Aux.M15PartF.cexp_type cv)

/- HOL4: ∀cv. cexp2term cv has_type Cexp -/
theorem cexp2term_has_type :
    ∀ cv : compute_exp, has_type (cexp2term cv) Cexp := by
  exact Aux.M15PartF.cexp_type

/- HOL4: ∀cv. welltyped (cexp2term cv) -/
theorem cexp2term_welltyped :
    ∀ cv : compute_exp, welltyped (cexp2term cv) := by
  intro cv
  exact ⟨Cexp, cexp2term_has_type cv⟩

/- HOL4: compute_thy_ok thy ⇒
    typeof tm1 = Cexp ∧ typeof tm2 = Cexp ∧
    term_ok (sigof thy) tm1 ∧ term_ok (sigof thy) tm2 ⇒
      term_ok (sigof thy) (bop2term bop tm1 tm2) -/
theorem bop2term_term_ok (thy : holSyntax.thy) (bop : binop) (tm1 tm2 : term) :
    compute_thy_ok thy →
      typeof tm1 = Cexp ∧ typeof tm2 = Cexp ∧
      term_ok (sigof thy) tm1 ∧
      term_ok (sigof thy) tm2 →
      term_ok (sigof thy) (bop2term bop tm1 tm2) := by
  intro h ⟨ht1, ht2, hk1, hk2⟩
  have hc := compute_thy_ok_terms_ok thy h
  rcases hc with ⟨htrue, hfalse, hcond, hif, hadd, hsub, hmul, hdiv, hmod, hless,
    h0, hsuc, hbit0, hbit1, hnum, hcadd, hcsub, hcmul, hcdiv, hcmod, hcless,
    hcnum, hcif, hcpair, hcfst, hcsnd, hcis, heq, hlet, hcCexp⟩
  have ht1' : has_type tm1 Cexp := by
    rw [← ht1]
    exact (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ hk1)
  have ht2' : has_type tm2 Cexp := by
    rw [← ht2]
    exact (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ hk2)
  have mkbin (op : term) (hop : term_ok (sigof thy) op)
      (hopty : has_type op (Fun Cexp (Fun Cexp Cexp))) :
      term_ok (sigof thy) (Comb (Comb op tm1) tm2) := by
    have hfirstty : has_type (Comb op tm1) (Fun Cexp Cexp) :=
      has_type.comb hopty ht1'
    have hfirst : welltyped (Comb op tm1) := ⟨_, hfirstty⟩
    have hlastty : has_type (Comb (Comb op tm1) tm2) Cexp :=
      has_type.comb hfirstty ht2'
    have hlast : welltyped (Comb (Comb op tm1) tm2) := by
      exact ⟨_, hlastty⟩
    rw [term_ok]
    exact ⟨⟨hop, hk1, hfirst⟩, hk2, hlast⟩
  cases bop with
  | Add => simpa [bop2term] using mkbin _ hcadd has_type.const
  | Sub => simpa [bop2term] using mkbin _ hcsub has_type.const
  | Mul => simpa [bop2term] using mkbin _ hcmul has_type.const
  | Div => simpa [bop2term] using mkbin _ hcdiv has_type.const
  | Mod => simpa [bop2term] using mkbin _ hcmod has_type.const
  | Less => simpa [bop2term] using mkbin _ hcless has_type.const
  | Eq => simpa [bop2term] using mkbin _ heq has_type.const

/- HOL4: compute_thy_ok thy ⇒
    typeof tm = Cexp ∧
    term_ok (sigof thy) tm ⇒
      term_ok (sigof thy) (uop2term uop tm) -/
theorem uop2term_term_ok (thy : holSyntax.thy) (uop : compute_syntax.uop) (tm : term) :
    compute_thy_ok thy →
      typeof tm = Cexp ∧
      term_ok (sigof thy) tm →
      term_ok (sigof thy) (uop2term uop tm) := by
  intro h ⟨ht, hk⟩
  have hc := compute_thy_ok_terms_ok thy h
  rcases hc with ⟨htrue, hfalse, hcond, hif, hadd, hsub, hmul, hdiv, hmod, hless,
    h0, hsuc, hbit0, hbit1, hnum, hcadd, hcsub, hcmul, hcdiv, hcmod, hcless,
    hcnum, hcif, hcpair, hfst, hsnd, hispair, heq, hlet, hcCexp⟩
  have ht' : has_type tm Cexp := by
    rw [← ht]
    exact (holSyntaxExtra.WELLTYPED _).mp (holSyntaxExtra.term_ok_welltyped _ _ hk)
  have mkuop (op : term) (hop : term_ok (sigof thy) op)
      (hopty : has_type op (Fun Cexp Cexp)) :
      term_ok (sigof thy) (Comb op tm) := by
    have hty : has_type (Comb op tm) Cexp := has_type.comb hopty ht'
    have hwt : welltyped (Comb op tm) := ⟨_, hty⟩
    rw [term_ok]
    exact ⟨hop, hk, hwt⟩
  cases uop with
  | Fst => simpa [uop2term] using mkuop _ hfst has_type.const
  | Snd => simpa [uop2term] using mkuop _ hsnd has_type.const
  | Ispair => simpa [uop2term] using mkuop _ hispair has_type.const

/- HOL4: compute_thy_ok thy ⇒
    ∀cv.
      (∀c n.
        (c,n) ∈ cexp_consts cv ⇒
          term_ok (sigof thy) (Const c (app_type n))) ⇒
        term_ok (sigof thy) (cexp2term cv) -/
theorem cexp2term_term_ok (thy : holSyntax.thy) :
    compute_thy_ok thy → ∀ cv : compute_exp,
      (∀ (c : mlstring) (n : Nat), (c,n) ∈ cexp_consts cv →
        term_ok (sigof thy) (Const c (app_type n))) →
      term_ok (sigof thy) (cexp2term cv) := by
  intro h
  have hc := compute_thy_ok_terms_ok thy h
  rcases hc with ⟨htrue, hfalse, hcond, hif, hadd, hsub, hmul, hdiv, hmod, hless,
    h0, hsuc, hbit0, hbit1, hnum, hcadd, hcsub, hcmul, hcdiv, hcmod, hcless,
    hcnum, hcif, hcpair, hcfst, hcsnd, hcis, heq, hlet, hcCexp⟩
  have ap {f a : term} {s t : type} (hf : term_ok (sigof thy) f) (tf : has_type f (Fun s t))
      (ha : term_ok (sigof thy) a) (ta : has_type a s) : term_ok (sigof thy) (Comb f a) :=
    ⟨hf, ha, _, .comb tf ta⟩
  let rec go (cv : compute_exp) (hk : ∀ (c : mlstring) (n : Nat), (c,n) ∈ cexp_consts cv →
        term_ok (sigof thy) (Const c (app_type n))) : term_ok (sigof thy) (cexp2term cv) := by
    cases cv with
    | Pair p q =>
      have ip := go p (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inl hm))
      have iq := go q (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inr hm))
      rw [cexp2term]
      exact ap (ap hcpair .const ip (cexp2term_has_type p)) (.comb .const (cexp2term_has_type p))
        iq (cexp2term_has_type q)
    | Num n =>
      rw [cexp2term]
      exact ap hcnum .const (ap hnum .const (num2bit_term_ok thy n h.1) (num2bit_has_type n))
        (.comb .const (num2bit_has_type n))
    | Var s => rw [cexp2term]; exact hcCexp
    | App s cs =>
      have ih : ∀ c ∈ cs, term_ok (sigof thy) (cexp2term c) := fun a ha =>
        go a (fun c n hm => hk c n (by
          rw [cexp_consts]
          exact Or.inr ⟨cexp_consts a, List.mem_map_of_mem ha, hm⟩))
      have hs := hk s cs.length (by rw [cexp_consts]; exact Or.inl rfl)
      rw [cexp2term]
      refine Aux.M15PartF.foldl_ok _ _ _ (by rw [List.length_map]; exact .const) hs ?_
      intro a ha
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact ⟨cexp2term_has_type c, ih c hc⟩
    | If p q r =>
      have ip := go p (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inl (Or.inl hm)))
      have iq := go q (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inl (Or.inr hm)))
      have ir := go r (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inr hm))
      rw [cexp2term]
      have tp := cexp2term_has_type p
      have tq := cexp2term_has_type q
      exact ap (ap (ap hcif .const ip tp) (.comb .const tp) iq tq) (.comb (.comb .const tp) tq)
        ir (cexp2term_has_type r)
    | Let s p q =>
      have ip := go p (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inl hm))
      have iq := go q (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inr hm))
      rw [cexp2term]
      have tq := cexp2term_has_type q
      exact ap (ap hlet .const ⟨_, _, rfl, hcCexp, iq⟩ (.abs tq)) (.comb .const (.abs tq))
        ip (cexp2term_has_type p)
    | Uop u p =>
      have ip := go p (fun c n hm => hk c n (by rw [cexp_consts]; exact hm))
      rw [cexp2term]
      exact uop2term_term_ok thy u _ h ⟨cexp2term_typeof p, ip⟩
    | Binop b p q =>
      have ip := go p (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inl hm))
      have iq := go q (fun c n hm => hk c n (by rw [cexp_consts]; exact Or.inr hm))
      rw [cexp2term]
      exact bop2term_term_ok thy b _ _ h ⟨cexp2term_typeof p, cexp2term_typeof q, ip, iq⟩
  exact go

/- HOL4: bool_thy_ok thy ⇒
    term_ok (sigof thy) (bool2term b) -/
theorem bool2term_term_ok (thy : holSyntax.thy) (b : Prop) :
    bool_thy_ok thy → term_ok (sigof thy) (bool2term b) := by
  intro h
  have ht := (bool_thy_ok_terms_ok thy h).1
  have hf := (bool_thy_ok_terms_ok thy h).2.1
  by_cases hb : b
  · simp [bool2term, hb, ht]
  · simp [bool2term, hb, hf]

/- HOL4: ∀v. cexp_value v ⇒ cexp_consts v = {} -/
theorem cexp_value_no_consts :
    ∀ v : compute_exp, cexp_value v → cexp_consts v = EMPTY := by
  let rec go (v : compute_exp) : cexp_value v → cexp_consts v = EMPTY := by
    cases v with
    | Num n => intro h; funext x; simp [cexp_consts, EMPTY]
    | Pair p q =>
      intro h
      rw [cexp_consts, go p h.1, go q h.2]
      funext x
      simp [UNION, EMPTY]
    | Var s => simp [cexp_value]
    | App s cs => simp [cexp_value]
    | If p q r => simp [cexp_value]
    | Let s p q => simp [cexp_value]
    | Uop u p => simp [cexp_value]
    | Binop b p q => simp [cexp_value]
  exact go

open _root_.Aux.M15PartF (TEq) in
theorem _root_.Aux.M15PartF.valT {thy : holSyntax.thy} (h : compute_thy_ok thy) (p : compute_exp)
    (hp : cexp_value p) : TEq thy Cexp (cexp2term p) (cexp2term p) :=
  .refl h.1.1.1 (cexp2term_term_ok thy h p (fun c n hm => by
    rw [cexp_value_no_consts p hp] at hm; exact hm.elim)) (cexp2term_has_type p)

open _root_.Aux.M15PartF (TEq valT ifT ifF bitOps b2t_true b2t_false b2t_type) in
/-- Equality of values is decided by the theory. -/
theorem _root_.Aux.M15PartF.valEq {thy : holSyntax.thy} (h : compute_thy_ok thy) :
    ∀ p q : compute_exp, cexp_value p → cexp_value q →
      TEq thy holSyntax.Bool (cexp2term p === cexp2term q) (bool2term (p = q))
  | .Num m, .Num n, _, _ => by
    have hb := h.1.1
    have bt (k : Nat) := num2bit_term_ok thy k h.1
    have nk (k : Nat) : TEq thy NumTy (_NUMERAL (num2bit k)) (num2bit k) :=
      .ofr (NUMERAL_eqn thy _ ⟨h.1, bt k, num2bit_has_type k⟩) (num2bit_has_type k)
    have e := ((nk m).eq (nk n)).trans (bitOps h.1 m n).2.2
    have k := CEXP_EQ_eqn3 thy (_NUMERAL (num2bit n)) (_NUMERAL (num2bit m))
      ⟨h, (nk n).okl, (nk n).hty, (nk m).okl, (nk m).hty⟩
    rw [cexp2term, cexp2term,
      show (compute_exp.Num m = compute_exp.Num n) = (m = n) by simp]
    exact (TEq.ofr k e.hty).trans e
  | .Num m, .Pair p q, _, hv => by
    have k := CEXP_EQ_eqn4 thy (_NUMERAL (num2bit m)) (cexp2term p) (cexp2term q)
      ⟨h, (term_ok_NUMERAL thy _ h.1).2 ⟨num2bit_term_ok thy m h.1, num2bit_has_type m⟩,
        .comb .const (num2bit_has_type m), (valT h p hv.1).okl, (valT h p hv.1).hty,
        (valT h q hv.2).okl, (valT h q hv.2).hty⟩
    rw [cexp2term, cexp2term, b2t_false (by simp)]
    exact .ofr k .const
  | .Pair p q, .Num n, hv, _ => by
    have k := CEXP_EQ_eqn5 thy (_NUMERAL (num2bit n)) (cexp2term p) (cexp2term q)
      ⟨h, (term_ok_NUMERAL thy _ h.1).2 ⟨num2bit_term_ok thy n h.1, num2bit_has_type n⟩,
        .comb .const (num2bit_has_type n), (valT h p hv.1).okl, (valT h p hv.1).hty,
        (valT h q hv.2).okl, (valT h q hv.2).hty⟩
    rw [cexp2term, cexp2term, b2t_false (by simp)]
    exact .ofr k .const
  | .Pair p q, .Pair p' q', hv, hv' => by
    have a := valT h p hv.1
    have b := valT h q hv.2
    have a' := valT h p' hv'.1
    have b' := valT h q' hv'.2
    have k := CEXP_EQ_eqn2 thy (cexp2term p) (cexp2term q) (cexp2term p') (cexp2term q')
      ⟨h, a.okl, a.hty, b.okl, b.hty, a'.okl, a'.hty, b'.okl, b'.hty⟩
    have e1 := valEq h p p' hv.1 hv'.1
    have e2 := valEq h q q' hv.2 hv'.2
    have f : TEq thy holSyntax.Bool _FALSE _FALSE :=
      .refl h.1.1.1 (bool_thy_ok_terms_ok thy h.1.1).2.1 .const
    have r2 := e2.trans e2.symm
    have s : TEq thy holSyntax.Bool _ _ :=
      TEq.ofr k (.comb (.comb (.comb .const e1.hty) e2.hty) .const)
    rw [cexp2term, cexp2term]
    refine s.trans ?_
    by_cases hpp : p = p'
    · rw [b2t_true hpp] at e1
      have := (ifT h.1.1 e1 r2 f).trans e2
      rwa [show (compute_exp.Pair p q = compute_exp.Pair p' q') = (q = q') by simp [hpp]]
    · rw [b2t_false hpp] at e1
      rw [b2t_false (by simp [hpp])]
      exact ifF h.1.1 e1 r2 f

/- HOL4: compute_thy_ok thy ⇒
    cexp_value p ∧ cexp_value q ⇒
    (thy,[]) |- bool2term (p = q) === (cexp2term p === cexp2term q) -/
theorem bool2term_EQ_cexpterm (thy : holSyntax.thy) (p q : compute_exp) :
    compute_thy_ok thy →
      cexp_value p ∧ cexp_value q →
      proves (thy,[]) (bool2term (p = q) === (cexp2term p === cexp2term q)) := by
  intro h ⟨hp, hq⟩; exact (Aux.M15PartF.valEq h p q hp hq).symm.prf

/- HOL4: compute_thy_ok thy ⇒
    cexp_value p ∧ cexp_value q ⇒
    (thy,[]) |- (cexp2term p === cexp2term q) === bool2term (p = q) -/
theorem EQ_bool2term_cexpterm (thy : holSyntax.thy) (p q : compute_exp) :
    compute_thy_ok thy →
      cexp_value p ∧ cexp_value q →
      proves (thy,[]) ((cexp2term p === cexp2term q) === bool2term (p = q)) := by
  intro h ⟨hp, hq⟩; exact (Aux.M15PartF.valEq h p q hp hq).prf

end compute_syntaxProof
