import CakeML.Prelude.Peg

noncomputable section
open Classical HOL location peg

/- HOL4: While$OWHILE G f s = if ?n. ~ G (FUNPOW f n s) then
  SOME (FUNPOW f (LEAST n. ~ G (FUNPOW f n s)) s) else NONE -/
def HOL.OWHILE (G : α → Prop) (f : α → α) (s : α) : Option α :=
  (OLEAST (fun n => ¬ G (FUNPOW f n s))).map (fun n => FUNPOW f n s)

namespace pegexec
/- HOL4: kont =
    ksym (('atok,'bnt,'cvalue,'err) pegsym) kont kont
  | appf1 ('cvalue -> 'cvalue) kont
  | appf2 ('cvalue -> 'cvalue -> 'cvalue) kont
  | dropErr kont
  | addErr locs 'err kont
  | cmpErrs kont
  | cmpEO ((locs # 'err) option) kont
  | returnTo (('atok#locs) list) ('cvalue option list) kont
  | restoreEO ((locs # 'err) option) kont
  | poplist ('cvalue list -> 'cvalue) kont
  | listsym (('atok,'bnt,'cvalue,'err) pegsym)
            ('cvalue list -> 'cvalue)
            kont
  | done
  | failed -/
inductive kont (α β γ ε : Type) where
  | ksym : pegsym α β γ ε → kont α β γ ε → kont α β γ ε → kont α β γ ε
  | appf1 : (γ → γ) → kont α β γ ε → kont α β γ ε
  | appf2 : (γ → γ → γ) → kont α β γ ε → kont α β γ ε
  | dropErr : kont α β γ ε → kont α β γ ε
  | addErr : locs → ε → kont α β γ ε → kont α β γ ε
  | cmpErrs : kont α β γ ε → kont α β γ ε
  | cmpEO : Option (locs × ε) → kont α β γ ε → kont α β γ ε
  | returnTo : List (α × locs) → List (Option γ) → kont α β γ ε → kont α β γ ε
  | restoreEO : Option (locs × ε) → kont α β γ ε → kont α β γ ε
  | poplist : (List γ → γ) → kont α β γ ε → kont α β γ ε
  | listsym : pegsym α β γ ε → (List γ → γ) → kont α β γ ε → kont α β γ ε
  | done | failed

export kont (ksym appf1 appf2 dropErr addErr cmpErrs cmpEO returnTo restoreEO poplist listsym done failed)

/- HOL4: poplist_aux acc (SOME h::t) = poplist_aux (h::acc) t ∧
  poplist_aux acc (NONE::t) = (acc,t) ∧
  poplist_aux acc [] = (acc,[])  -/
def poplist_aux (acc : List α) : List (Option α) → List α × List (Option α)
  | some h :: t => poplist_aux (h :: acc) t
  | none :: t => (acc, t)
  | [] => (acc, [])

/- HOL4: poplistval f l = let (values,rest) = poplist_aux [] l
                   in
                     SOME(f values) :: rest -/
def poplistval (f : List α → α) (l : List (Option α)) :=
  let (values, rest) := poplist_aux [] l
  some (f values) :: rest

/- HOL4: evalcase = EV (('atok,'bnt,'cvalue,'err) pegsym)
                (('atok#locs) list)
                ('cvalue option list)
                ((locs # 'err) option)
                ((locs # 'err) list)
                (('atok,'bnt,'cvalue,'err) kont)
                (('atok,'bnt,'cvalue,'err) kont)
           | AP (('atok,'bnt,'cvalue,'err) kont)
                (('atok#locs) list)
                ('cvalue option list)
                ((locs # 'err) option)
                ((locs # 'err) list)
           | Result ((('atok # locs)list, 'cvalue, 'err) pegresult)
           | Looped -/
inductive evalcase (α β γ ε : Type) where
  | EV : pegsym α β γ ε → List (α × locs) → List (Option γ) → Option (locs × ε) →
      List (locs × ε) → kont α β γ ε → kont α β γ ε → evalcase α β γ ε
  | AP : kont α β γ ε → List (α × locs) → List (Option γ) → Option (locs × ε) →
      List (locs × ε) → evalcase α β γ ε
  | Result : pegresult (List (α × locs)) γ ε → evalcase α β γ ε
  | Looped

export evalcase (EV AP Result Looped)

/- HOL4: Overload OME[local] = “optmax MAXerr” -/
abbrev OME {ε : Type} : Option (locs × ε) → Option (locs × ε) → Option (locs × ε) :=
  optmax MAXerr

/- HOL4: coreloop G =
   OWHILE (λs. case s of Result _ => F
                       | _ => T)
          (λs. case s of
                   EV (empty v) i r eo errs k fk => AP k i (SOME v::r) eo errs
                 | EV (any tf) i r eo errs k fk =>
                   (case i of
                        [] => let err = (EOF, G.anyEOF)
                              in
                                AP fk i r (OME eo (SOME err)) (err::errs)
                      | h::t => AP k t (SOME (tf h) :: r) eo errs)
                 | EV (tok P tf2) i r eo errs k fk =>
                   (case i of
                        [] => let err = (EOF, G.tokEOF)
                              in
                                AP fk i r (OME eo (SOME err)) (err::errs)
                      | h::t => if P (FST h) then
                                  AP k t (SOME (tf2 h)::r) eo errs
                                else let err = (sloc i, G.tokFALSE)
                                     in AP fk i r (OME eo (SOME err))
                                           (err::errs))
                 | EV (nt n tf3) i r eo errs k fk =>
                   if n ∈ FDOM G.rules then
                     EV (G.rules ' n) i r eo errs (appf1 tf3 k) fk
                   else
                     Looped
                 | EV (seq e1 e2 f) i r eo errs k fk =>
                     EV e1 i r eo errs
                        (restoreEO eo
                         (ksym e2
                          (appf2 f k)
                          (cmpEO eo $ returnTo i r fk)))
                        fk
                 | EV (choice e1 e2 cf) i r eo errs k fk =>
                     EV e1 i r eo errs
                        (appf1 (cf o INL) k)
                        (returnTo i r
                         (ksym e2
                          (dropErr (appf1 (cf o INR) k))
                          (cmpErrs fk)))
                 | EV (rpt e lf) i r eo errs k fk =>
                     EV e i (NONE::r) eo errs
                        (restoreEO eo $ listsym e lf k)
                        (poplist lf k)
                 | EV (not e v) i r eo errs k fk =>
                     EV e i r eo errs
                        (restoreEO eo $
                           returnTo i r (addErr (sloc i) G.notFAIL fk))
                        (restoreEO eo $ returnTo i (SOME v::r) (dropErr k))
                 | EV (error err) i r eo errs k fk =>
                     let err = (sloc i, err)
                     in
                       AP fk i r (OME eo (SOME err)) (err :: errs)
                 | AP done i [] _ _ => Looped
                 | AP done i (NONE :: t) _ _ => Looped
                 | AP done i (SOME rv :: _) eo _ => Result (Success i rv eo)
                 | AP failed i r _ [] => Looped
                 | AP failed i r _ ((l,e)::_) => Result (Failure l e)
                 | AP (dropErr _) i r _ [] => Looped
                 | AP (dropErr k) i r eo (_ :: t) => AP k i r eo t
                 | AP (addErr l e k) i r eo errs =>
                     AP k i r (OME eo (SOME (l,e))) ((l,e)::errs)
                 | AP (cmpErrs k) i r _ [] => Looped
                 | AP (cmpErrs k) i r _ [_] => Looped
                 | AP (cmpErrs k) i r eo ((l2,er2)::(l1,er1)::rest) =>
                     AP k i r eo
                        ((if locsle l1 l2 then (l2,er2) else (l1,er1)) :: rest)
                 | AP (cmpEO eo1 k) i r eo2 [] => Looped
                 | AP (cmpEO eo1 k) i r eo2 ((l,err)::rest) =>
                     AP k i r (OME eo1 (SOME (l,err))) ((l,err)::rest)
                 | AP (ksym e k fk) i r eo errs => EV e i r eo errs k fk
                 | AP (appf1 f1 k) i (SOME v :: r) eo errs =>
                     AP k i (SOME (f1 v) :: r) eo errs
                 | AP (appf1 _ _) _ _ _ _ => Looped
                 | AP (appf2 f2 k) i (SOME v1 :: SOME v2 :: r) eo errs =>
                     AP k i (SOME (f2 v2 v1) :: r) eo errs
                 | AP (appf2 _ _) _ _ _ _ => Looped
                 | AP (returnTo i r k) i' r' eo errs => AP k i r eo errs
                 | AP (restoreEO eo k) i r eo' errs => AP k i r eo errs
                 | AP (listsym e f k) i r eo errs =>
                     EV e i r eo errs (restoreEO eo $ listsym e f k) (poplist f k)
                 | AP (poplist f k) i r eo [] => Looped
                 | AP (poplist f k) i r eo (e :: errs) =>
                     AP k i (poplistval f r) eo errs
                 | Result r => Result r
                 | Looped => Looped) -/
def coreloop (G : peg.peg α β γ ε) : evalcase α β γ ε → Option (evalcase α β γ ε) :=
  OWHILE (fun | .Result _ => False | _ => True) step
where
  step : evalcase α β γ ε → evalcase α β γ ε
    | .EV (.empty v) i r eo errs k _ => .AP k i (some v :: r) eo errs
    | .EV (.any _) [] r eo errs _ fk =>
      let err := (EOF, G.anyEOF)
      .AP fk [] r (OME eo (some err)) (err :: errs)
    | .EV (.any f) (h :: t) r eo errs k _ => .AP k t (some (f h) :: r) eo errs
    | .EV (.tok _ _) [] r eo errs _ fk =>
      let err := (EOF, G.tokEOF)
      .AP fk [] r (OME eo (some err)) (err :: errs)
    | .EV (.tok p f) (h :: t) r eo errs k fk =>
      if p h.1 then .AP k t (some (f h) :: r) eo errs
      else
        let err := (h.2, G.tokFALSE)
        .AP fk (h :: t) r (OME eo (some err)) (err :: errs)
    | .EV (.nt n f) i r eo errs k fk =>
      match FLOOKUP G.rules n with
      | some e => .EV e i r eo errs (.appf1 f k) fk
      | none => .Looped
    | .EV (.seq e1 e2 f) i r eo errs k fk =>
      .EV e1 i r eo errs (.restoreEO eo (.ksym e2 (.appf2 f k) (.cmpEO eo (.returnTo i r fk)))) fk
    | .EV (.choice e1 e2 f) i r eo errs k fk =>
      .EV e1 i r eo errs (.appf1 (f ∘ Sum.inl) k)
        (.returnTo i r (.ksym e2 (.dropErr (.appf1 (f ∘ Sum.inr) k)) (.cmpErrs fk)))
    | .EV (.rpt e f) i r eo errs k _ =>
      .EV e i (none :: r) eo errs (.restoreEO eo (.listsym e f k)) (.poplist f k)
    | .EV (.not e v) i r eo errs k fk =>
      .EV e i r eo errs (.restoreEO eo (.returnTo i r (.addErr (sloc i) G.notFAIL fk)))
        (.restoreEO eo (.returnTo i (some v :: r) (.dropErr k)))
    | .EV (.error e) i r eo errs _ fk =>
      let err := (sloc i, e)
      .AP fk i r (OME eo (some err)) (err :: errs)
    | .AP .done i (some v :: _) eo _ => .Result (.Success i v eo)
    | .AP .failed _ _ _ ((l, e) :: _) => .Result (.Failure l e)
    | .AP (.dropErr k) i r eo (_ :: errs) => .AP k i r eo errs
    | .AP (.addErr l e k) i r eo errs => .AP k i r (OME eo (some (l, e))) ((l, e) :: errs)
    | .AP (.cmpErrs k) i r eo (e2 :: e1 :: rest) => .AP k i r eo (MAXerr e1 e2 :: rest)
    | .AP (.cmpEO eo k) i r _ (e :: rest) => .AP k i r (OME eo (some e)) (e :: rest)
    | .AP (.ksym e k fk) i r eo errs => .EV e i r eo errs k fk
    | .AP (.appf1 f k) i (some v :: r) eo errs => .AP k i (some (f v) :: r) eo errs
    | .AP (.appf2 f k) i (some v1 :: some v2 :: r) eo errs => .AP k i (some (f v2 v1) :: r) eo errs
    | .AP (.returnTo i r k) _ _ eo errs => .AP k i r eo errs
    | .AP (.restoreEO eo k) i r _ errs => .AP k i r eo errs
    | .AP (.listsym e f k) i r eo errs => .EV e i r eo errs (.restoreEO eo (.listsym e f k)) (.poplist f k)
    | .AP (.poplist f k) i r eo (_ :: errs) => .AP k i (poplistval f r) eo errs
    | .AP .. => .Looped
    | .Result r => .Result r
    | .Looped => .Looped

/- HOL4: peg_exec (G:('atok,'bnt,'cvalue,'err)peg) e i r eo errs k fk =
    case coreloop G (EV e i r eo errs k fk) of
        SOME r => r
      | NONE => Looped -/
def peg_exec (G : peg.peg α β γ ε) (e : pegsym α β γ ε) (i : List (α × locs))
    (r : List (Option γ)) (eo : Option (locs × ε)) (errs : List (locs × ε)) (k fk : kont α β γ ε) :=
  (coreloop G (.EV e i r eo errs k fk)).getD .Looped

/- HOL4: applykont G k i r eo errs =
  case coreloop G (AP k i r eo errs) of
    SOME r => r
  | NONE => Looped -/
def applykont (G : peg.peg α β γ ε) (k : kont α β γ ε) (i : List (α × locs))
    (r : List (Option γ)) (eo : Option (locs × ε)) (errs : List (locs × ε)) :=
  (coreloop G (.AP k i r eo errs)).getD .Looped

end pegexec
