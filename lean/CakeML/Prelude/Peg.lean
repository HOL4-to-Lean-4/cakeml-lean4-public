import CakeML.Prelude.Grammar
import CakeML.Prelude.FiniteMap

noncomputable section
open Classical
namespace peg
open HOL location

/- HOL4: pegsym =
    empty 'c
  | any  ('a # locs -> 'c)
  | tok ('a -> bool) ('a # locs -> 'c)
  | nt ('b inf) ('c -> 'c)
  | seq pegsym pegsym ('c  -> 'c -> 'c)
  | choice pegsym pegsym ('c + 'c -> 'c)
  | rpt pegsym ('c list -> 'c)
  | not pegsym 'c
  | error 'e -/
inductive pegsym (α β γ ε : Type) where
  | empty : γ → pegsym α β γ ε
  | any : (α × locs → γ) → pegsym α β γ ε
  | tok : (α → Prop) → (α × locs → γ) → pegsym α β γ ε
  | nt : grammar.inf β → (γ → γ) → pegsym α β γ ε
  | seq : pegsym α β γ ε → pegsym α β γ ε → (γ → γ → γ) → pegsym α β γ ε
  | choice : pegsym α β γ ε → pegsym α β γ ε → (Sum γ γ → γ) → pegsym α β γ ε
  | rpt : pegsym α β γ ε → (List γ → γ) → pegsym α β γ ε
  | not : pegsym α β γ ε → γ → pegsym α β γ ε
  | error : ε → pegsym α β γ ε
  deriving Inhabited

export pegsym (empty any tok nt seq choice rpt not error)

/- HOL4: peg = <| start : ('a,'b,'c,'e) pegsym ;
           anyEOF : 'e ;
           tokFALSE : 'e ; tokEOF : 'e;
           notFAIL : 'e;
           rules : 'b inf |-> ('a,'b,'c,'e) pegsym |> -/
structure peg (α β γ ε : Type) where
  start : pegsym α β γ ε
  anyEOF : ε
  tokFALSE : ε
  tokEOF : ε
  notFAIL : ε
  rules : fmap (grammar.inf β) (pegsym α β γ ε)

/- HOL4: pegresult = Success 'a 'c ((locs # 'e) option)
            | Failure locs 'e -/
inductive pegresult (α γ ε : Type) where
  | Success : α → γ → Option (locs × ε) → pegresult α γ ε
  | Failure : locs → ε → pegresult α γ ε
  deriving Inhabited

export pegresult (Success Failure)

/- HOL4: isSuccess (Success _ _ _) = T ∧
  isSuccess (Failure _ _) = F -/
def isSuccess : pegresult α γ ε → Prop
  | .Success .. => True
  | .Failure .. => False

/- HOL4: isFailure (Success _ _ _) = F ∧
  isFailure (Failure _ _) = T -/
def isFailure : pegresult α γ ε → Prop
  | .Success .. => False
  | .Failure .. => True

/- HOL4: resultmap f (Success a c eo) = Success a (f c) eo ∧
  resultmap f (Failure fl fe) = Failure fl fe -/
def resultmap (f : γ → δ) : pegresult α γ ε → pegresult α δ ε
  | .Success i v eo => .Success i (f v) eo
  | .Failure l e => .Failure l e

/- HOL4: MAXerr (fl1, fe1) (fl2, fe2) =
  if locsle fl1 fl2 then (fl2, fe2) else (fl1,fe1) -/
def MAXerr (a b : locs × ε) := if locsle a.1 b.1 then b else a

/- HOL4: optmax f NONE NONE = NONE ∧
  optmax f NONE (SOME x) = SOME x ∧
  optmax f (SOME x) NONE = SOME x ∧
  optmax f (SOME x) (SOME y) = SOME (f x y) -/
def optmax (f : α → α → α) : Option α → Option α → Option α
  | none, x => x
  | x, none => x
  | some x, some y => some (f x y)

/- HOL4: EOF = Locs EOFpt EOFpt -/
abbrev EOF := Locs EOFpt EOFpt

/- HOL4: sloc [] = EOF ∧
  sloc (h::t) = SND h -/
def sloc : List (α × locs) → locs
  | [] => EOF
  | x :: _ => x.2

/- HOL4: [~empty:]
  (∀s c. peg_eval G (s, empty c) (Success s c NONE))
[~nt:]
  (∀n s f res.
       n ∈ FDOM G.rules ∧ peg_eval G (s, G.rules ' n) res ⇒
       peg_eval G (s, nt n f) (resultmap f res))
[~any_success:]
  (∀h t f. peg_eval G (h::t, any f) (Success t (f h) NONE))
[~any_failure:]
  (∀f. peg_eval G ([], any f) (Failure EOF G.anyEOF))
[~tok_success:]
  (∀e t P f.
     P (FST e) ⇒ peg_eval G (e::t, tok P f) (Success t (f e) NONE))
[~tok_failureF:]
  (∀h t P f.
     ¬P (FST h) ⇒
     peg_eval G (h::t, tok P f) (Failure (SND h) G.tokFALSE))
[~tok_failureEOF:]
  (∀P f. peg_eval G ([], tok P f) (Failure EOF G.tokEOF))
[~not_success:]
  (∀e s c fr.
     peg_eval G (s, e) fr ∧ isFailure fr ⇒
     peg_eval G (s, not e c) (Success s c NONE))
[~not_failure:]
  (∀e s r c.
     peg_eval G (s, e) r ∧ isSuccess r ⇒
     peg_eval G (s, not e c) (Failure (sloc s) G.notFAIL))
[~seq_fail1:]
  (∀e1 e2 s f fl fe.
     peg_eval G (s, e1) (Failure fl fe) ⇒
     peg_eval G (s, seq e1 e2 f) (Failure fl fe))
[~seq_fail2:]
  (∀e1 e2 f s0 eo s1 c1 fl fe.
     peg_eval G (s0, e1) (Success s1 c1 eo) ∧
     peg_eval G (s1, e2) (Failure fl fe) ⇒
     peg_eval G (s0, seq e1 e2 f) (Failure fl fe))
[~seq_success:]
  (∀e1 e2 s0 s1 s2 c1 c2 f eo1 eo2.
     peg_eval G (s0, e1) (Success s1 c1 eo1) ∧
     peg_eval G (s1, e2) (Success s2 c2 eo2) ⇒
     peg_eval G (s0, seq e1 e2 f) (Success s2 (f c1 c2) eo2))
[~choice_fail:]
  (∀e1 e2 s f fl1 fe1 fl2 fe2.
     peg_eval G (s, e1) (Failure fl1 fe1) ∧
     peg_eval G (s, e2) (Failure fl2 fe2) ⇒
     peg_eval G (s, choice e1 e2 f)
              (UNCURRY Failure (MAXerr (fl1,fe1) (fl2,fe2))))
[~choice_success1:]
  (∀e1 e2 s0 f s r eo.
     peg_eval G (s0, e1) (Success s r eo) ⇒
     peg_eval G (s0, choice e1 e2 f) (Success s (f (INL r)) eo))
[~choice_success2:]
  (∀e1 e2 s0 s r eo f fl fe.
     peg_eval G (s0, e1) (Failure fl fe) ∧
     peg_eval G (s0, e2) (Success s r eo) ⇒
     peg_eval G (s0, choice e1 e2 f)
              (Success s (f (INR r)) (optmax MAXerr (SOME (fl,fe)) eo)))
[~error:]
  (∀e s. peg_eval G (s, error e) (Failure (sloc s) e))
[~rpt:]
  (∀e f s s1 list err.
     peg_eval_list G (s, e) (s1,list,err) ⇒
     peg_eval G (s, rpt e f) (Success s1 (f list) (SOME err)))
[~list_nil:]
  (∀e s fl fe. peg_eval G (s, e) (Failure fl fe) ⇒
               peg_eval_list G (s, e) (s,[],(fl,fe)))
[~list_cons:]
  (∀e eo0 eo s0 s1 s2 c cs.
     peg_eval G (s0, e) (Success s1 c eo0) ∧
     peg_eval_list G (s1, e) (s2,cs,eo) ⇒
     peg_eval_list G (s0, e) (s2,c::cs,eo)) -/
mutual
inductive peg_eval (G : peg α β γ ε) :
    List (α × locs) × pegsym α β γ ε → pegresult (List (α × locs)) γ ε → Prop where
  | empty {s c} : peg_eval G (s, .empty c) (.Success s c none)
  | nt {n s f e res} : FLOOKUP G.rules n = some e → peg_eval G (s, e) res →
      peg_eval G (s, .nt n f) (resultmap f res)
  | any_success {h t f} : peg_eval G (h :: t, .any f) (.Success t (f h) none)
  | any_failure {f} : peg_eval G ([], .any f) (.Failure EOF G.anyEOF)
  | tok_success {h t p f} : p h.1 → peg_eval G (h :: t, .tok p f) (.Success t (f h) none)
  | tok_failureF {h t p f} : ¬ p h.1 → peg_eval G (h :: t, .tok p f) (.Failure h.2 G.tokFALSE)
  | tok_failureEOF {p f} : peg_eval G ([], .tok p f) (.Failure EOF G.tokEOF)
  | not_success {e s c r} : peg_eval G (s, e) r → isFailure r → peg_eval G (s, .not e c) (.Success s c none)
  | not_failure {e s c r} : peg_eval G (s, e) r → isSuccess r → peg_eval G (s, .not e c) (.Failure (sloc s) G.notFAIL)
  | seq_fail1 {a b s f l err} : peg_eval G (s, a) (.Failure l err) → peg_eval G (s, .seq a b f) (.Failure l err)
  | seq_fail2 {a b s i v eo f l err} : peg_eval G (s, a) (.Success i v eo) → peg_eval G (i, b) (.Failure l err) →
      peg_eval G (s, .seq a b f) (.Failure l err)
  | seq_success {a b s i j x y eo1 eo2 f} : peg_eval G (s, a) (.Success i x eo1) →
      peg_eval G (i, b) (.Success j y eo2) → peg_eval G (s, .seq a b f) (.Success j (f x y) eo2)
  | choice_fail {a b s l1 e1 l2 e2 f} : peg_eval G (s, a) (.Failure l1 e1) → peg_eval G (s, b) (.Failure l2 e2) →
      peg_eval G (s, .choice a b f) (let err := MAXerr (l1, e1) (l2, e2); Failure err.1 err.2)
  | choice_success1 {a b s i v eo f} : peg_eval G (s, a) (.Success i v eo) →
      peg_eval G (s, .choice a b f) (.Success i (f (.inl v)) eo)
  | choice_success2 {a b s i l e v eo f} : peg_eval G (s, a) (.Failure l e) → peg_eval G (s, b) (.Success i v eo) →
      peg_eval G (s, .choice a b f) (.Success i (f (.inr v)) (optmax MAXerr (some (l, e)) eo))
  | error {s err} : peg_eval G (s, .error err) (.Failure (sloc s) err)
  | rpt {e s i vs err f} : peg_eval_list G (s, e) (i, vs, err) → peg_eval G (s, .rpt e f) (.Success i (f vs) (some err))

/- HOL4: peg_eval G (s, e) (Failure fl fe) ⇒ peg_eval_list G (s, e) (s,[],(fl,fe)) -/
inductive peg_eval_list (G : peg α β γ ε) :
    List (α × locs) × pegsym α β γ ε → List (α × locs) × List γ × (locs × ε) → Prop where
  | nil {e s fl fe} : peg_eval G (s, e) (.Failure fl fe) → peg_eval_list G (s, e) (s, [], (fl, fe))
  | cons {e s i j c cs err eo} : peg_eval G (s, e) (.Success i c eo) → peg_eval_list G (i, e) (j, cs, err) →
      peg_eval_list G (s, e) (j, c :: cs, err)
end

/- HOL4: (∀c. peg0 G (empty c)) ∧
  (∀f. peggt0 G (any f)) ∧
  (∀f. pegfail G (any f)) ∧
  (∀t f. peggt0 G (tok t f)) ∧
  (∀t f. pegfail G (tok t f)) ∧
  (∀e f. pegfail G e ⇒ peg0 G (rpt e f)) ∧
  (∀e f. peggt0 G e ⇒ peggt0 G (rpt e f)) ∧
  (∀n f. n ∈ FDOM G.rules ∧ peg0 G (G.rules ' n) ⇒
         peg0 G (nt n f)) ∧
  (∀n f. n ∈ FDOM G.rules ∧ peggt0 G (G.rules ' n) ⇒
         peggt0 G (nt n f)) ∧
  (∀n f. n ∈ FDOM G.rules ∧ pegfail G (G.rules ' n) ⇒
         pegfail G (nt n f)) ∧
  (∀e1 e2 f. pegfail G e1 ∨ (peg0 G e1 ∧ pegfail G e2) ∨
             (peggt0 G e1 ∧ pegfail G e2) ⇒
             pegfail G (seq e1 e2 f)) ∧
  (∀e1 e2 f. peggt0 G e1 ∧ (peg0 G e2 ∨ peggt0 G e2) ∨
             (peg0 G e1 ∨ peggt0 G e1) ∧ peggt0 G e2 ⇒
             peggt0 G (seq e1 e2 f)) ∧
  (∀e1 e2 f. peg0 G e1 ∧ peg0 G e2 ⇒ peg0 G (seq e1 e2 f)) ∧
  (∀e1 e2 f. peg0 G e1 ∨ (pegfail G e1 ∧ peg0 G e2) ⇒
             peg0 G (choice e1 e2 f)) ∧
  (∀e1 e2 f. pegfail G e1 ∧ pegfail G e2 ⇒ pegfail G (choice e1 e2 f)) ∧
  (∀e1 e2 f. peggt0 G e1 ∨ (pegfail G e1 ∧ peggt0 G e2) ⇒
             peggt0 G (choice e1 e2 f)) ∧
  (∀e c. pegfail G e ⇒ peg0 G (not e c)) ∧
  (∀e c. peg0 G e ∨ peggt0 G e ⇒ pegfail G (not e c)) ∧
  (∀e. pegfail G (error e)) -/
mutual
inductive peg0 (G : peg α β γ ε) : pegsym α β γ ε → Prop where
  | empty {c} : peg0 G (.empty c)
  | rpt {e f} : pegfail G e → peg0 G (.rpt e f)
  | nt {n f e} : FLOOKUP G.rules n = some e → peg0 G e → peg0 G (.nt n f)
  | seq {a b f} : peg0 G a → peg0 G b → peg0 G (.seq a b f)
  | choiceL {a b f} : peg0 G a → peg0 G (.choice a b f)
  | choiceR {a b f} : pegfail G a → peg0 G b → peg0 G (.choice a b f)
  | not {e c} : pegfail G e → peg0 G (.not e c)

/- HOL4: ∀f. peggt0 G (any f) -/
inductive peggt0 (G : peg α β γ ε) : pegsym α β γ ε → Prop where
  | any {f} : peggt0 G (.any f)
  | tok {p f} : peggt0 G (.tok p f)
  | rpt {e f} : peggt0 G e → peggt0 G (.rpt e f)
  | nt {n f e} : FLOOKUP G.rules n = some e → peggt0 G e → peggt0 G (.nt n f)
  | seqL {a b f} : peggt0 G a → peg0 G b → peggt0 G (.seq a b f)
  | seqR {a b f} : peg0 G a → peggt0 G b → peggt0 G (.seq a b f)
  | seqBoth {a b f} : peggt0 G a → peggt0 G b → peggt0 G (.seq a b f)
  | choiceL {a b f} : peggt0 G a → peggt0 G (.choice a b f)
  | choiceR {a b f} : pegfail G a → peggt0 G b → peggt0 G (.choice a b f)

/- HOL4: ∀e. pegfail G (error e) -/
inductive pegfail (G : peg α β γ ε) : pegsym α β γ ε → Prop where
  | any {f} : pegfail G (.any f)
  | tok {p f} : pegfail G (.tok p f)
  | nt {n f e} : FLOOKUP G.rules n = some e → pegfail G e → pegfail G (.nt n f)
  | seqL {a b f} : pegfail G a → pegfail G (.seq a b f)
  | seqR0 {a b f} : peg0 G a → pegfail G b → pegfail G (.seq a b f)
  | seqRgt {a b f} : peggt0 G a → pegfail G b → pegfail G (.seq a b f)
  | choice {a b f} : pegfail G a → pegfail G b → pegfail G (.choice a b f)
  | not0 {e c} : peg0 G e → pegfail G (.not e c)
  | notGt {e c} : peggt0 G e → pegfail G (.not e c)
  | error {err} : pegfail G (.error err)
end

/- HOL4: (∀n f. n ∈ FDOM G.rules ∧ wfpeg G (G.rules ' n) ⇒ wfpeg G (nt n f))
[~_empty[simp]:]
  (∀c. wfpeg G (empty c))
[~_any[simp]:]
  (∀f. wfpeg G (any f))
[~tok[simp]:]
  (∀t f. wfpeg G (tok t f))
[~_error[simp]:]
  (∀e. wfpeg G (error e)) ∧
  (∀e c. wfpeg G e ⇒ wfpeg G (not e c)) ∧
  (∀e1 e2 f. wfpeg G e1 ∧ (peg0 G e1 ⇒ wfpeg G e2) ⇒
             wfpeg G (seq e1 e2 f)) ∧
  (∀e1 e2 f. wfpeg G e1 ∧ wfpeg G e2 ⇒ wfpeg G (choice e1 e2 f)) ∧
  (∀e f. wfpeg G e ∧ ¬peg0 G e ⇒ wfpeg G (rpt e f)) -/
inductive wfpeg (G : peg α β γ ε) : pegsym α β γ ε → Prop where
  | nt {n f e} : FLOOKUP G.rules n = some e → wfpeg G e → wfpeg G (.nt n f)
  | empty {c} : wfpeg G (.empty c)
  | any {f} : wfpeg G (.any f)
  | tok {p f} : wfpeg G (.tok p f)
  | error {e} : wfpeg G (.error e)
  | not {e c} : wfpeg G e → wfpeg G (.not e c)
  | seq {a b f} : wfpeg G a → (peg0 G a → wfpeg G b) → wfpeg G (.seq a b f)
  | choice {a b f} : wfpeg G a → wfpeg G b → wfpeg G (.choice a b f)
  | rpt {e f} : wfpeg G e → ¬ peg0 G e → wfpeg G (.rpt e f)

/- HOL4: (subexprs (any f1) = { any f1 }) ∧
  (subexprs (empty c) = { empty c }) ∧
  (subexprs (tok t f2) = { tok t f2 }) ∧
  (subexprs (error e) = { error e }) ∧
  (subexprs (nt s f) = { nt s f }) ∧
  (subexprs (not e c) = not e c INSERT subexprs e) ∧
  (subexprs (seq e1 e2 f3) = seq e1 e2 f3 INSERT subexprs e1 ∪ subexprs e2) ∧
  (subexprs (choice e1 e2 f4) =
    choice e1 e2 f4 INSERT subexprs e1 ∪ subexprs e2) ∧
  (subexprs (rpt e f5) = rpt e f5 INSERT subexprs e) -/
def subexprs : pegsym α β γ ε → set (pegsym α β γ ε)
  | s@(.not e _) | s@(.rpt e _) => INSERT s (subexprs e)
  | s@(.seq a b _) | s@(.choice a b _) => INSERT s (UNION (subexprs a) (subexprs b))
  | s => INSERT s EMPTY

/- HOL4: Gexprs G = BIGUNION (IMAGE subexprs (G.start INSERT FRANGE G.rules)) -/
def Gexprs (G : peg α β γ ε) : set (pegsym α β γ ε) :=
  BIGUNION (IMAGE subexprs (INSERT G.start (fun e => ∃ k, FLOOKUP G.rules k = some e)))

/- HOL4: wfG G ⇔ ∀e. e ∈ Gexprs G ⇒ wfpeg G e -/
def wfG (G : peg α β γ ε) := ∀ e, Gexprs G e → wfpeg G e

end peg
