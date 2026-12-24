import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.PatternMatching.PatternSemantics
import CakeML.Compiler.Backend.PatternMatching.PatternExh

/-! Translation of CakeML `compiler/backend/pattern_matching/pattern_compScript.sml`: a pattern compiler
that turns pattern rows into an if-then-else decision tree. -/

open Classical
noncomputable section
namespace pattern_comp
open HOL pattern_common pattern_semantics pattern_exh

/- HOL4: is_const_row (Cons _ pats, x) = NULL pats /\
  is_const_row _ = F -/
def is_const_row {α : Type} : pat × α → Prop
  | (.Cons _ pats, _) => NULL pats
  | _ => False

/- HOL4: is_Any Any = T /\
  is_Any (Or p1 p2) = (is_Any p1 \/ is_Any p2) /\
  is_Any _ = F -/
def is_Any : pat → Prop
  | .Any => _root_.True
  | .Or p1 p2 => is_Any p1 ∨ is_Any p2
  | _ => False

/- HOL4: is_Or_row (Or p1 p2,_) = T /\
  is_Or_row _ = F -/
def is_Or_row {α : Type} : pat × α → Prop
  | (.Or _ _, _) => _root_.True
  | _ => False

/- HOL4: take_until_Any [] = [] /\
  take_until_Any ((p,x)::xs) =
    if is_Any p then [(p,x)] else (p,x)::take_until_Any xs -/
def take_until_Any {α : Type} : List (pat × α) → List (pat × α)
  | [] => []
  | (p, x) :: xs => if is_Any p then [(p, x)] else (p, x) :: take_until_Any xs

/- HOL4: move_const_up rows =
    let new_rows = take_until_Any rows in
      if 5 <= LENGTH new_rows \/ EXISTS is_Or_row new_rows then
        new_rows (* long pattern rows should not be changed *)
      else
        FILTER is_const_row new_rows ++
        FILTER (\x. ~is_const_row x) new_rows -/
def move_const_up {α : Type} (rows : List (pat × α)) : List (pat × α) :=
  let new_rows := take_until_Any rows
  if 5 ≤ LENGTH new_rows ∨ EXISTS is_Or_row new_rows then new_rows
  else FILTER is_const_row new_rows ++ FILTER (fun x => ¬ is_const_row x) new_rows

/- HOL4: !p. is_Any p ==> pmatch refs p v <> PMatchFailure -/
theorem is_Any_pmatch {refs : fmap Nat term} {v : term} :
    ∀ p : pat, is_Any p → pmatch refs p v ≠ PMatchFailure := by
  intro p
  induction p using pat.rec (motive_2 := fun _ => _root_.True) <;> simp [is_Any]
  · simp [pmatch]
  · rename_i a b ha hb
    rw [pmatch]
    cases h : pmatch refs a v <;> cases h' : pmatch refs b v <;> simp_all

/- HOL4: !rows.
    match refs rows v <> NONE ==>
    match refs (take_until_Any rows) v = match refs rows v -/
theorem match_take_until_Any {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × Nat),
      «match» refs rows v ≠ none →
      «match» refs (take_until_Any rows) v = «match» refs rows v := by
  intro rows
  induction rows with
  | nil => simp [take_until_Any]
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    rw [take_until_Any, «match»]
    have ha := is_Any_pmatch (refs := refs) (v := v) p
    by_cases ht : is_Any p <;> cases h : pmatch refs p v <;>
      cases he : «match» refs xs v <;> simp_all [«match»]

/- HOL4: !xs ys refs v.
    match refs (xs ++ ys) v =
    case match refs xs v of
    | NONE => NONE
    | SOME (MatchSuccess e) => if match refs ys v <> NONE
                               then SOME (MatchSuccess e) else NONE
    | SOME _ => match refs ys v -/
theorem match_append :
    ∀ (xs ys : List (pat × Nat)) (refs : fmap Nat term) (v : term),
      «match» refs (xs ++ ys) v =
        (match «match» refs xs v with
          | none => none
          | some (.MatchSuccess e) =>
              if «match» refs ys v ≠ none then some (MatchSuccess e) else none
          | some _ => «match» refs ys v) := by
  intro xs ys refs v
  induction xs with
  | nil => simp [«match»]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.cons_append, «match», ih]
    cases «match» refs xs v with
    | none => cases pmatch refs p v <;> rfl
    | some r => cases r <;> cases pmatch refs p v <;> cases «match» refs ys v <;> simp

/- HOL4: (case x of PMatchSuccess => NONE
           | PMatchFailure => NONE
           | PTypeFailure => K NONE NONE) = NONE -/
theorem pmatchResult_case_NONE {α β : Type} {x : pmatchResult} :
    (match x with
      | .PMatchSuccess => none
      | .PMatchFailure => none
      | .PTypeFailure => K (none : Option α) (none : Option β)) = none := by
  cases x <;> rfl

/- HOL4: (case x of PMatchSuccess => NONE | PMatchFailure => NONE | PTypeFailure => NONE) = NONE

The second theorem of this name in the script (line 92), which replaces the first one in the saved theory. The
statement is the saved one, `K NONE NONE` rewritten to `NONE`. -/
theorem pmatchResult_case_NONE_second {α : Type} {x : pmatchResult} :
    (match x with
      | .PMatchSuccess => (none : Option α)
      | .PMatchFailure => none
      | .PTypeFailure => none) = none := by
  cases x <;> rfl

/- HOL4: (∀t. v ≠ Term t []) /\ is_const_row (p_1,p_2) /\
  pmatch refs p_1 v <> PTypeFailure ==>
  pmatch refs p_1 v = PMatchFailure -/
theorem is_const_row_lemma {α : Type} {refs : fmap Nat term} {v : term} {p_1 : pat} {p_2 : α} :
    (∀ t : Option tag, v ≠ Term t []) ∧ is_const_row (p_1, p_2) ∧
      pmatch refs p_1 v ≠ PTypeFailure →
    pmatch refs p_1 v = PMatchFailure := by
  rintro ⟨hv,h,hm⟩
  cases p_1 <;> simp [is_const_row] at h
  rename_i c ps
  cases ps <;> simp [NULL] at h
  cases v <;> simp [pmatch] at hm ⊢
  rename_i t xs
  cases xs
  · exact (hv t rfl).elim
  cases c <;> cases t <;> simp [pmatch, pmatch_list, LENGTH] at hm ⊢ <;> assumption

/- HOL4: ~is_const_row (p,x) /\ ~is_Or_row (p,x) /\ ~is_Any p ==>
  pmatch refs p (Term t []) ≠ PMatchSuccess -/
theorem not_is_const_row {α : Type} {refs : fmap Nat term} {p : pat} {x : α} {t : Option tag} :
    ¬ is_const_row (p, x) ∧ ¬ is_Or_row (p, x) ∧ ¬ is_Any p →
    pmatch refs p (Term t []) ≠ PMatchSuccess := by
  cases p <;> simp [is_const_row, is_Or_row, is_Any, pmatch]
  rename_i c ps
  cases ps <;> cases c <;> cases t <;> simp [NULL, pmatch, pmatch_list, LENGTH] <;> split <;> simp

/- HOL4: !rows. EVERY (\(x,y). ~is_Any x) (TL (REVERSE (take_until_Any (rows :(pat # num) list)))) -/
theorem EVERY_take_until_Any :
    ∀ rows : List (pat × Nat),
      EVERY (fun (x, _) => ¬ is_Any x) (TL (REVERSE (take_until_Any rows))) := by
  intro rows
  induction rows with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    rw [take_until_Any]
    split
    · trivial
    · simp only [REVERSE, List.reverse_cons] at *
      generalize (take_until_Any xs).reverse = l at *
      cases l with
      | nil => trivial
      | cons b l =>
        simp only [List.cons_append, TL] at *
        clear b
        induction l <;> simp_all [EVERY]

/- HOL4: !xs. match refs xs v ≠ NONE ==>
       match refs (FILTER P xs) v ≠ NONE -/
theorem matdch_FILTER_NOT_NONE {refs : fmap Nat term} {v : term} {P : pat × Nat → Prop} :
    ∀ xs : List (pat × Nat),
      «match» refs xs v ≠ none → «match» refs (FILTER P xs) v ≠ none := by
  intro xs
  induction xs with
  | nil => simp [FILTER, «match»]
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    rw [FILTER, «match»]
    by_cases ht : P (p,x) <;> cases hp : pmatch refs p v <;>
      cases h : «match» refs xs v <;> cases he : «match» refs (FILTER P xs) v <;> simp_all [«match»]

/- HOL4: match refs rows v <> NONE ==>
  match refs (move_const_up rows) v = match refs rows v -/
theorem match_move_const_up {refs : fmap Nat term} {rows : List (pat × Nat)} {v : term} :
    «match» refs rows v ≠ none →
    «match» refs (move_const_up rows) v = «match» refs rows v := by
  intro h
  unfold move_const_up
  dsimp only
  rw [← match_take_until_Any _ h]
  split
  · rfl
  rename_i he
  have decomp (p : pat) (x : Nat) (xs : List (pat × Nat))
      (hm : «match» refs ((p,x)::xs) v ≠ none) :
      pmatch refs p v ≠ PTypeFailure ∧ «match» refs xs v ≠ none := by
    rw [«match»] at hm
    cases hp : pmatch refs p v <;> cases hx : «match» refs xs v <;> simp_all
  have miss (hv : ∀ t, v ≠ Term t []) (xs : List (pat × Nat))
      (hm : «match» refs xs v ≠ none) :
      «match» refs (FILTER is_const_row xs) v = some MatchFailure := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨p,x⟩ := a
      obtain ⟨hp,hx⟩ := decomp p x xs hm
      by_cases hc : is_const_row (p,x)
      · simp [FILTER, hc, «match», is_const_row_lemma ⟨hv,hc,hp⟩, ih hx]
      · simp [FILTER, hc, ih hx]
  replace he : ¬ EXISTS is_Or_row (take_until_Any rows) := fun ho => he (Or.inr ho)
  induction rows with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    obtain ⟨hp,hx⟩ := decomp p x xs h
    by_cases ha : is_Any p
    · by_cases hc : is_const_row (p,x) <;> simp [take_until_Any, ha, FILTER, hc]
    simp only [take_until_Any, if_neg ha, EXISTS, not_or] at he ⊢
    specialize ih hx he.2
    by_cases hc : is_const_row (p,x)
    · simp [FILTER, hc, «match», ih]
    simp only [FILTER, if_neg hc, if_pos (show ¬ is_const_row (p,x) from hc)]
    cases hm : pmatch refs p v with
    | PTypeFailure => contradiction
    | PMatchFailure =>
      simp only [«match», hm]
      rw [← ih, match_append, match_append, «match», hm]
    | PMatchSuccess =>
      have hv : ∀ t, v ≠ Term t [] := by
        rintro t rfl
        exact not_is_const_row ⟨hc,he.1,ha⟩ hm
      rw [match_append, miss hv _ (by rwa [match_take_until_Any _ hx]), «match», «match», hm]
      have hn : «match» refs (take_until_Any xs) v ≠ none := by rwa [match_take_until_Any _ hx]
      have hf := matdch_FILTER_NOT_NONE (P := fun a => ¬ is_const_row a) _ hn
      cases hk : «match» refs (take_until_Any xs) v <;>
        cases hj : «match» refs (FILTER (fun a => ¬ is_const_row a) (take_until_Any xs)) v <;> simp_all

/- HOL4: !ps vs. pmatch_list refs ps vs ≠ PTypeFailure ==> LENGTH vs = LENGTH ps -/
theorem pmatch_list_LENGTH {refs : fmap Nat term} :
    ∀ (ps : List pat) (vs : List term),
      pmatch_list refs ps vs ≠ PTypeFailure → LENGTH vs = LENGTH ps := by
  intro ps
  induction ps with
  | nil => intro vs; cases vs <;> simp [pmatch_list]
  | cons p ps ih =>
    intro vs
    cases vs with
    | nil => simp [pmatch_list]
    | cons t ts =>
      specialize ih ts
      rw [pmatch_list]
      cases pmatch refs p t <;> cases h : pmatch_list refs ps ts <;> simp_all [LENGTH]

/- HOL4: insert_Any [] = [] /\
  insert_Any [(p,x)] = [(Any,x)] /\
  insert_Any (x::xs) = x :: insert_Any xs -/
def insert_Any {α : Type} : List (pat × α) → List (pat × α)
  | [] => []
  | [(_, x)] => [(Any, x)]
  | x :: xs => x :: insert_Any xs

/- HOL4: !rows.
    match refs rows v <> NONE ==>
    match refs (insert_Any rows) v <> NONE /\
    (match refs rows v <> SOME MatchFailure ==>
     match refs (insert_Any rows) v = match refs rows v) -/
theorem match_insert_Any {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × Nat),
      «match» refs rows v ≠ none →
      «match» refs (insert_Any rows) v ≠ none ∧
      («match» refs rows v ≠ some MatchFailure →
        «match» refs (insert_Any rows) v = «match» refs rows v) := by
  intro rows
  induction rows with
  | nil => simp [«match», insert_Any]
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    cases xs with
    | nil => cases h : pmatch refs p v <;> simp [insert_Any, «match», pmatch, h]
    | cons b xs =>
      rw [insert_Any] <;> try simp
      generalize b :: xs = ys at *
      simp only [«match»]
      cases pmatch refs p v <;> cases h : «match» refs ys v <;>
        cases he : «match» refs (insert_Any ys) v <;> simp_all

/- HOL4: is_True True = T /\
  is_True _ = F -/
def is_True : dGuard → Prop
  | .True => _root_.True
  | _ => False

/- HOL4: mk_Disj p q = if is_True p \/ is_True q then True else Disj p q -/
def mk_Disj (p q : dGuard) : dGuard := if is_True p ∨ is_True q then .True else Disj p q

/- HOL4: mk_Conj p q =
    if is_True p then q else
    if is_True q then p else Conj p q -/
def mk_Conj (p q : dGuard) : dGuard :=
  if is_True p then q else
  if is_True q then p else Conj p q

/- HOL4: mk_If g p q = if is_True g then p else If g p q -/
def mk_If (g : dGuard) (p q : dTree) : dTree := if is_True g then p else .If g p q

/- HOL4: get_pos [] = EmptyPos /\
  get_pos (n::ns) = Pos n (get_pos ns) -/
def get_pos : List Nat → position
  | [] => EmptyPos
  | n :: ns => Pos n (get_pos ns)

/- HOL4: pat_to_guard l Any = True /\
  pat_to_guard l (Lit r) = PosTest (get_pos (REVERSE l)) (LitEq r) /\
  pat_to_guard l (Cons NONE pats) = pats_to_guard l 0 pats /\
  pat_to_guard l (Cons (SOME (t,_)) pats) =
    mk_Conj (PosTest (get_pos (REVERSE l))
      (TagLenEq t (LENGTH pats))) (pats_to_guard l 0 pats) /\
  pat_to_guard l (Or p1 p2) = mk_Disj (pat_to_guard l p1) (pat_to_guard l p2) /\
  pat_to_guard l (Ref p) = pat_to_guard (0::l) p /\
  pats_to_guard l k [] = True /\
  pats_to_guard l k [p] = pat_to_guard (k::l) p /\
  pats_to_guard l k (p::ps) = mk_Conj (pat_to_guard (k::l) p) (pats_to_guard l (k+1) ps) -/
mutual
def pat_to_guard : List Nat → pat → dGuard
  | _, .Any => .True
  | l, .Lit r => PosTest (get_pos (REVERSE l)) (LitEq r)
  | l, .Cons none pats => pats_to_guard l 0 pats
  | l, .Cons (some (t, _)) pats =>
      mk_Conj (PosTest (get_pos (REVERSE l)) (TagLenEq t (LENGTH pats))) (pats_to_guard l 0 pats)
  | l, .Or p1 p2 => mk_Disj (pat_to_guard l p1) (pat_to_guard l p2)
  | l, .Ref p => pat_to_guard (0 :: l) p

def pats_to_guard : List Nat → Nat → List pat → dGuard
  | _, _, [] => .True
  | l, k, [p] => pat_to_guard (k :: l) p
  | l, k, p :: ps => mk_Conj (pat_to_guard (k :: l) p) (pats_to_guard l (k + 1) ps)
end

/- HOL4: pats_to_code [] = Fail /\
  pats_to_code ((p,x)::rows) =
    mk_If (pat_to_guard [] p) (Leaf x) (pats_to_code rows) -/
def pats_to_code : List (pat × Nat) → dTree
  | [] => Fail
  | (p, x) :: rows => mk_If (pat_to_guard [] p) (Leaf x) (pats_to_code rows)

/- HOL4: walk [] x refs = SOME x /\
  walk (n::ns) x refs =
    (case x of
     | (Term t xs) => (if n < LENGTH xs then walk ns (EL n xs) refs else NONE)
     | (RefPtr p) => (if n <> 0 then NONE else
                      case FLOOKUP refs p of SOME y => walk ns y refs | _ => NONE)
     | _ => NONE) -/
def walk : List Nat → term → fmap Nat term → Option term
  | [], x, _ => some x
  | n :: ns, x, refs =>
      match x with
      | .Term _ xs => if n < LENGTH xs then walk ns (EL n xs) refs else none
      | .RefPtr p =>
          if n ≠ 0 then none else
            match FLOOKUP refs p with
            | some y => walk ns y refs
            | none => none
      | _ => none

/- HOL4: walk_list ns x refs =
    case walk ns x refs of SOME (Term _ vs) => SOME vs | _ => NONE -/
def walk_list (ns : List Nat) (x : term) (refs : fmap Nat term) : Option (List term) :=
  match walk ns x refs with
  | some (.Term _ vs) => some vs
  | _ => none

/- HOL4: !n xs.
    n < LENGTH xs ==>
    app_pos refs (Pos n x) (Term t xs) = app_pos refs x (EL n xs) -/
theorem app_pos_Pos {refs : fmap Nat term} {x : position} {t : Option tag} :
    ∀ (n : Nat) (xs : List term),
      n < LENGTH xs →
      app_pos refs (Pos n x) (Term t xs) = app_pos refs x (EL n xs) := by
  intro n
  induction n with
  | zero => intro xs; cases xs <;> simp [LENGTH, app_pos, EL, HD]
  | succ n ih => intro xs; cases xs <;> simp [LENGTH, app_pos, EL, TL] <;> exact ih _

/- HOL4: !l v refs x.
    walk l v refs = SOME x ==>
    app_pos refs (get_pos l) v = SOME x -/
theorem walk_thm :
    ∀ (l : List Nat) (v : term) (refs : fmap Nat term) (x : term),
      walk l v refs = some x → app_pos refs (get_pos l) v = some x := by
  intro l
  induction l with
  | nil => simp [walk, get_pos, app_pos]
  | cons n ns ih =>
    intro v refs x h
    rw [get_pos]
    cases v <;> simp only [walk] at h
    · split at h
      · rw [app_pos_Pos n _ (by assumption)]
        exact ih _ _ _ h
      · contradiction
    · contradiction
    · split at h
      · contradiction
      · rename_i hn
        simp at hn
        subst n
        rw [app_pos]
        split at h <;> simp_all
    · contradiction

/- HOL4: !xs ys v refs.
    walk (xs ++ ys) v refs =
    case walk xs v refs of
    | NONE => NONE
    | SOME v => walk ys v refs -/
theorem walk_append :
    ∀ (xs ys : List Nat) (v : term) (refs : fmap Nat term),
      walk (xs ++ ys) v refs =
        (match walk xs v refs with
          | none => none
          | some v => walk ys v refs) := by
  intro xs
  induction xs with
  | nil => simp [walk]
  | cons n xs ih =>
    intro ys v refs
    cases v <;> simp only [List.cons_append, walk] <;>
      repeat' first | apply ih | rfl | split | contradiction

/- HOL4: is_True t <=> t = True -/
theorem is_True_thm {t : dGuard} : is_True t ↔ t = .True := by
  cases t <;> simp [is_True]

/- HOL4: dt_eval_guard refs v (mk_Conj p q) =
  dt_eval_guard refs v (Conj p q) -/
theorem dt_eval_guard_mk_Conj {refs : fmap Nat term} {v : term} {p q : dGuard} :
    dt_eval_guard refs v (mk_Conj p q) = dt_eval_guard refs v (Conj p q) := by
  by_cases hp : p = .True
  · simp [hp, mk_Conj, is_True_thm, dt_eval_guard]
  by_cases hq : q = .True
  · simp [hp, hq, mk_Conj, is_True_thm, dt_eval_guard]
    cases dt_eval_guard refs v p with
    | none => rfl
    | some b => by_cases h : b <;> simp [h]
  simp [hp, hq, mk_Conj, is_True_thm]

/- HOL4: (!l p x.
    pmatch refs p x <> PTypeFailure /\
    walk (REVERSE l) v refs = SOME x ==>
    dt_eval_guard refs v (pat_to_guard l p) =
      SOME (pmatch refs p x = PMatchSuccess)) /\
  (!l k ps xs ys.
    pmatch_list refs ps xs <> PTypeFailure /\ LENGTH ys = k /\
    walk_list (REVERSE l) v refs = SOME (ys ++ xs) /\ LENGTH xs = LENGTH ps ==>
    dt_eval_guard refs v (pats_to_guard l k ps) =
      SOME (pmatch_list refs ps xs = PMatchSuccess)) -/
theorem dt_eval_guard_pat_to_guard {refs : fmap Nat term} {v : term} :
    (∀ (l : List Nat) (p : pat) (x : term),
      pmatch refs p x ≠ PTypeFailure ∧ walk (REVERSE l) v refs = some x →
      dt_eval_guard refs v (pat_to_guard l p) = some (pmatch refs p x = PMatchSuccess)) ∧
    (∀ (l : List Nat) (k : Nat) (ps : List pat) (xs ys : List term),
      pmatch_list refs ps xs ≠ PTypeFailure ∧ LENGTH ys = k ∧
      walk_list (REVERSE l) v refs = some (ys ++ xs) ∧ LENGTH xs = LENGTH ps →
      dt_eval_guard refs v (pats_to_guard l k ps) =
        some (pmatch_list refs ps xs = PMatchSuccess)) := by
  let P := fun p => ∀ l x, pmatch refs p x ≠ PTypeFailure →
    walk (REVERSE l) v refs = some x →
    dt_eval_guard refs v (pat_to_guard l p) = some (pmatch refs p x = PMatchSuccess)
  let Q := fun ps => ∀ l k xs ys,
    pmatch_list refs ps xs ≠ PTypeFailure ∧ LENGTH ys = k ∧
    walk_list (REVERSE l) v refs = some (ys ++ xs) ∧ LENGTH xs = LENGTH ps →
    dt_eval_guard refs v (pats_to_guard l k ps) = some (pmatch_list refs ps xs = PMatchSuccess)
  have nilQ : Q [] := by
    intro l k xs ys h
    cases xs <;> simp_all [LENGTH, pats_to_guard, dt_eval_guard, pmatch_list]
  have step : ∀ p ps, P p → Q ps → Q (p::ps) := by
      rintro p ps hp ih l k xs ys ⟨hm,hk,hw,hlen⟩
      cases xs with
      | nil => simp [LENGTH] at hlen
      | cons x xs =>
        subst k
        have hw' : walk (REVERSE (LENGTH ys :: l)) v refs = some x := by
          unfold walk_list at hw
          split at hw <;> try contradiction
          rename_i t vs he
          injection hw with e
          subst vs
          have el : EL (LENGTH ys) (ys ++ x :: xs) = x := by
            clear he
            induction ys <;> simp_all [EL, LENGTH, TL, HD]
          simp [REVERSE, LENGTH] at he el
          simp [REVERSE, walk_append, he, walk, el, LENGTH]
        have hh : pmatch refs p x ≠ PTypeFailure ∧ pmatch_list refs ps xs ≠ PTypeFailure := by
          rw [pmatch_list] at hm
          cases he : pmatch refs p x <;> cases he' : pmatch_list refs ps xs <;> simp_all
        have eh := hp _ x hh.1 hw'
        have et := ih l (LENGTH ys + 1) xs (ys ++ [x]) ⟨hh.2, by simp [LENGTH], by simpa using hw, by simpa [LENGTH] using hlen⟩
        cases ps with
        | nil =>
          cases xs <;> simp_all [pats_to_guard, pmatch_list, LENGTH] <;>
            cases he : pmatch refs p x <;> simp_all
        | cons q ps =>
          rw [pats_to_guard, dt_eval_guard_mk_Conj, dt_eval_guard, eh, et, pmatch_list] <;> try simp
          cases he : pmatch refs p x <;> cases he' : pmatch_list refs (q::ps) xs <;> simp_all
  suffices allP : ∀ p, P p by
    refine ⟨fun l p x h => allP p l x h.1 h.2, ?_⟩
    intro l k ps
    suffices Q ps from this l k
    induction ps with
    | nil => exact nilQ
    | cons p ps ih => exact step p ps (allP p) ih
  intro p
  induction p using pat.rec (motive_2 := Q) with
  | nil => exact nilQ
  | cons p ps hp ih => exact step p ps hp ih
  | Any => intro l x _ _; simp [pmatch, pat_to_guard, dt_eval_guard]
  | Lit r =>
    intro l x hm hw
    rw [pat_to_guard, dt_eval_guard, walk_thm _ _ _ _ hw]
    cases x <;> simp [pmatch, dt_test] at hm ⊢
    simp [hm.1]
  | Ref p ih =>
    intro l x hm hw
    cases x <;> simp only [pmatch] at hm <;> try contradiction
    rename_i r
    cases he : FLOOKUP refs r with
    | none => simp [he] at hm
    | some y =>
      simp only [he] at hm
      simp only [pat_to_guard, pmatch, he]
      apply ih _ y hm
      simp [REVERSE] at hw
      simp [REVERSE, walk_append, hw, walk, he]
  | Or p q ih jh =>
    intro l x hm hw
    rw [pmatch] at hm ⊢
    have h : pmatch refs p x ≠ PTypeFailure ∧ pmatch refs q x ≠ PTypeFailure := by
      cases e : pmatch refs p x <;> cases f : pmatch refs q x <;> simp_all
    have a := ih l x h.1 hw
    have b := jh l x h.2 hw
    rw [pat_to_guard, mk_Disj, is_True_thm, is_True_thm]
    cases e : pmatch refs p x <;> cases f : pmatch refs q x <;> split <;>
      simp_all [dt_eval_guard] <;> rcases ‹_ ∨ _› with h|h <;> simp_all [dt_eval_guard]
  | Cons c ps ih =>
    intro l x hm hw
    cases x <;> try simp [pmatch] at hm
    rename_i t xs
    have hh : walk_list (REVERSE l) v refs = some ([] ++ xs) := by simp [walk_list, hw]
    cases c <;> cases t <;> simp only [pmatch, pat_to_guard] at hm ⊢ <;> try contradiction
    · exact ih l 0 xs [] ⟨hm,rfl,hh,pmatch_list_LENGTH _ _ hm⟩
    · rw [dt_eval_guard_mk_Conj, dt_eval_guard, dt_eval_guard, walk_thm _ _ _ _ hw]
      simp only [dt_test]
      split <;> simp_all
      all_goals first | apply ih l 0 xs [] ; exact ⟨hm,rfl,hh,pmatch_list_LENGTH _ _ hm⟩ | split at hm <;> simp_all

/- HOL4: dt_eval refs v (mk_If g p q) = dt_eval refs v (If g p q) -/
theorem mk_If_thm {refs : fmap Nat term} {v : term} {g : dGuard} {p q : dTree} :
    dt_eval refs v (mk_If g p q) = dt_eval refs v (.If g p q) := by
  by_cases h : g = .True <;> simp [h, mk_If, is_True_thm, dt_eval, dt_eval_guard]

/- HOL4: !rows.
    match refs rows v <> NONE ==>
    dt_eval refs v (pats_to_code rows) = match refs rows v -/
theorem pat_to_code_thm {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × Nat),
      «match» refs rows v ≠ none →
      dt_eval refs v (pats_to_code rows) = «match» refs rows v := by
  intro rows
  induction rows with
  | nil => simp [«match», pats_to_code, dt_eval]
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    intro h
    rw [«match»] at h ⊢
    have hp : pmatch refs p v ≠ PTypeFailure := by intro he; simp [he] at h
    rw [pats_to_code, mk_If_thm, dt_eval, dt_eval_guard_pat_to_guard.1 [] p v ⟨hp, rfl⟩]
    cases he : pmatch refs p v <;> cases hm : «match» refs xs v <;> simp_all [dt_eval]

/- HOL4: comp rows =
    let rows0 = move_const_up rows in
    let rows1 = (if exh_rows rows0 then insert_Any rows0 else rows0) in
      pats_to_code rows1 -/
def comp (rows : List (pat × Nat)) : dTree :=
  let rows0 := move_const_up rows
  let rows1 := if exh_rows rows0 then insert_Any rows0 else rows0
  pats_to_code rows1

/- HOL4: match refs rows v <> NONE ==>
  dt_eval refs v (comp rows) = match refs rows v -/
theorem comp_thm {refs : fmap Nat term} {rows : List (pat × Nat)} {v : term} :
    «match» refs rows v ≠ none →
    dt_eval refs v (comp rows) = «match» refs rows v := by
  intro h
  have e := match_move_const_up h
  have h' : «match» refs (move_const_up rows) v ≠ none := e.symm ▸ h
  unfold comp
  dsimp only
  split
  · rename_i hx
    obtain ⟨h₁,h₂⟩ := match_insert_Any _ h'
    exact (pat_to_code_thm _ h₁).trans ((h₂ (exh_rows_thm ⟨h',hx⟩)).trans e)
  · exact (pat_to_code_thm _ h').trans e

end pattern_comp
