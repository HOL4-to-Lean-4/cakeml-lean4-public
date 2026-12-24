import CakeML.Compiler.Backend.PatternMatching.PatternSemantics

/-! Translation of CakeML `compiler/backend/pattern_matching/pattern_exhScript.sml`: the exhaustiveness
checker for pattern matrices. The lemmas in `pattern_exh.Aux` only justify the recursion. -/

open Classical
noncomputable section
namespace pattern_exh
open HOL pattern_common pattern_semantics

/- HOL4: ctor = TagC num num   (* tag and arity of a Term (SOME tag) *)
       | TupC num       (* arity of a Term NONE               *)
       | RefC           (* a RefPtr                           *) -/
inductive ctor where
  | TagC : Nat → Nat → ctor
  | TupC : Nat → ctor
  | RefC
  deriving Inhabited
export ctor (TagC TupC RefC)

/- HOL4: ctor_arity (TagC t a) = a /\
  ctor_arity (TupC a) = a /\
  ctor_arity RefC = 1 -/
def ctor_arity : ctor → Nat
  | .TagC _ a => a
  | .TupC a => a
  | .RefC => 1

/- HOL4: anys 0 = [] /\
  anys (SUC n) = Any :: anys n -/
def anys : Nat → List pat
  | 0 => []
  | n + 1 => Any :: anys n

/- HOL4: add_head x [] = [] /\
  add_head x (ys::yss) = (x::ys) :: add_head x yss -/
def add_head {α : Type} (x : α) : List (List α) → List (List α)
  | [] => []
  | ys :: yss => (x :: ys) :: add_head x yss

/- HOL4: mk_prods [] ys = [] /\
  mk_prods (x::xs) ys = add_head x ys ++ mk_prods xs ys -/
def mk_prods {α : Type} : List α → List (List α) → List (List α)
  | [], _ => []
  | x :: xs, ys => add_head x ys ++ mk_prods xs ys

/- HOL4: mk_refs [] = [] /\
  mk_refs (p::ps) = Ref p :: mk_refs ps -/
def mk_refs : List pat → List pat
  | [] => []
  | p :: ps => Ref p :: mk_refs ps

/- HOL4: mk_conses t [] = [] /\
  mk_conses t (ps::pss) = Cons t ps :: mk_conses t pss -/
def mk_conses (t : Option (Nat × Option (List (Nat × Nat)))) : List (List pat) → List pat
  | [] => []
  | ps :: pss => Cons t ps :: mk_conses t pss

/- HOL4: expand Any = [Any] /\
  expand (Lit l) = [Lit l] /\
  expand (Or p q) = expand p ++ expand q /\
  expand (Ref p) = mk_refs (expand p) /\
  expand (Cons t ps) = mk_conses t (expand_list ps) /\
  expand_list [] = [[]] /\
  expand_list (p::ps) = mk_prods (expand p) (expand_list ps) -/
mutual
def expand : pat → List pat
  | .Any => [Any]
  | .Lit l => [Lit l]
  | .Or p q => expand p ++ expand q
  | .Ref p => mk_refs (expand p)
  | .Cons t ps => mk_conses t (expand_list ps)

def expand_list : List pat → List (List pat)
  | [] => [[]]
  | p :: ps => mk_prods (expand p) (expand_list ps)
end

/- HOL4: mk_rows [] = [] /\
  mk_rows (p::ps) = [p] :: mk_rows ps -/
def mk_rows {α : Type} : List α → List (List α)
  | [] => []
  | p :: ps => [p] :: mk_rows ps

/- HOL4: or_rows [] = [] /\
  or_rows ((p,e)::rows) = mk_rows (expand p) ++ or_rows rows -/
def or_rows {α : Type} : List (pat × α) → List (List pat)
  | [] => []
  | (p, _) :: rows => mk_rows (expand p) ++ or_rows rows

/- HOL4: tag_ctors [] = [] /\
  tag_ctors ((t,a)::sibs) = TagC t a :: tag_ctors sibs -/
def tag_ctors : List (Nat × Nat) → List ctor
  | [] => []
  | (t, a) :: sibs => TagC t a :: tag_ctors sibs

/- HOL4: ctor_nub [] = [] /\
  ctor_nub (x::xs) = if MEM x xs then ctor_nub xs else x :: ctor_nub xs -/
def ctor_nub {α : Type} : List α → List α
  | [] => []
  | x :: xs => if MEM x xs then ctor_nub xs else x :: ctor_nub xs

/- HOL4: ctors_of Any = NONE /\
  ctors_of (Lit _) = NONE /\
  ctors_of (Or _ _) = NONE /\
  ctors_of (Ref _) = SOME [RefC] /\
  ctors_of (Cons NONE qs) = SOME [TupC (LENGTH qs)] /\
  ctors_of (Cons (SOME (t,NONE)) qs) = NONE /\
  ctors_of (Cons (SOME (t,SOME sibs)) qs) =
    SOME (ctor_nub (TagC t (LENGTH qs) :: tag_ctors sibs)) -/
def ctors_of : pat → Option (List ctor)
  | .Any => none
  | .Lit _ => none
  | .Or _ _ => none
  | .Ref _ => some [RefC]
  | .Cons none qs => some [TupC (LENGTH qs)]
  | .Cons (some (_, none)) _ => none
  | .Cons (some (t, some sibs)) qs => some (ctor_nub (TagC t (LENGTH qs) :: tag_ctors sibs))

/- HOL4: ctor_keep [] ys = [] /\
  ctor_keep (x::xs) ys =
    if MEM x ys then x :: ctor_keep xs ys else ctor_keep xs ys -/
def ctor_keep {α : Type} : List α → List α → List α
  | [], _ => []
  | x :: xs, ys => if MEM x ys then x :: ctor_keep xs ys else ctor_keep xs ys

/- HOL4: ctor_inter NONE ys = ys /\
  ctor_inter xs NONE = xs /\
  ctor_inter (SOME xs) (SOME ys) = SOME (ctor_keep xs ys) -/
def ctor_inter {α : Type} : Option (List α) → Option (List α) → Option (List α)
  | none, ys => ys
  | xs, none => xs
  | some xs, some ys => some (ctor_keep xs ys)

/- HOL4: col_ctors [] = NONE /\
  col_ctors ([]::rows) = col_ctors rows /\
  col_ctors ((p::_)::rows) = ctor_inter (ctors_of p) (col_ctors rows) -/
def col_ctors : List (List pat) → Option (List ctor)
  | [] => none
  | [] :: rows => col_ctors rows
  | (p :: _) :: rows => ctor_inter (ctors_of p) (col_ctors rows)

/- HOL4: spec_row c [] = [] /\
  spec_row c (Any::rest) = [anys (ctor_arity c) ++ rest] /\
  spec_row c ((Cons NONE qs)::rest) =
    (if c = TupC (LENGTH qs) then [qs ++ rest] else []) /\
  spec_row c ((Cons (SOME ts) qs)::rest) =
    (if c = TagC (FST ts) (LENGTH qs) then [qs ++ rest] else []) /\
  spec_row c ((Ref q)::rest) = (if c = RefC then [q::rest] else []) /\
  spec_row c ((Lit l)::rest) = [] /\
  spec_row c ((Or p q)::rest) = [] -/
def spec_row (c : ctor) : List pat → List (List pat)
  | [] => []
  | .Any :: rest => [anys (ctor_arity c) ++ rest]
  | .Cons none qs :: rest => if c = TupC (LENGTH qs) then [qs ++ rest] else []
  | .Cons (some ts) qs :: rest => if c = TagC ts.1 (LENGTH qs) then [qs ++ rest] else []
  | .Ref q :: rest => if c = RefC then [q :: rest] else []
  | .Lit _ :: _ => []
  | .Or _ _ :: _ => []

/- HOL4: spec_mat c [] = [] /\
  spec_mat c (r::rows) = spec_row c r ++ spec_mat c rows -/
def spec_mat (c : ctor) : List (List pat) → List (List pat)
  | [] => []
  | r :: rows => spec_row c r ++ spec_mat c rows

/- HOL4: spec_mats [] rows = [] /\
  spec_mats (c::cs) rows = spec_mat c rows :: spec_mats cs rows -/
def spec_mats : List ctor → List (List pat) → List (List (List pat))
  | [], _ => []
  | c :: cs, rows => spec_mat c rows :: spec_mats cs rows

/- HOL4: default_row (Any::rest) = [rest] /\
  default_row _ = [] -/
def default_row : List pat → List (List pat)
  | .Any :: rest => [rest]
  | _ => []

/- HOL4: default_mat [] = [] /\
  default_mat (r::rows) = default_row r ++ default_mat rows -/
def default_mat : List (List pat) → List (List pat)
  | [] => []
  | r :: rows => default_row r ++ default_mat rows

/- HOL4: pat_weight Any = (0:num) /\
  pat_weight (Lit l) = 0 /\
  pat_weight (Or p q) = 1 + pat_weight p + pat_weight q /\
  pat_weight (Ref p) = 1 + pat_weight p /\
  pat_weight (Cons t ps) = 1 + pats_weight ps /\
  pats_weight [] = 0 /\
  pats_weight (p::ps) = pat_weight p + pats_weight ps -/
mutual
def pat_weight : pat → Nat
  | .Any => 0
  | .Lit _ => 0
  | .Or p q => 1 + pat_weight p + pat_weight q
  | .Ref p => 1 + pat_weight p
  | .Cons _ ps => 1 + pats_weight ps

def pats_weight : List pat → Nat
  | [] => 0
  | p :: ps => pat_weight p + pats_weight ps
end

/- HOL4: mat_weight [] = 0 /\
  mat_weight (r::rows) = pats_weight r + mat_weight rows -/
def mat_weight : List (List pat) → Nat
  | [] => 0
  | r :: rows => pats_weight r + mat_weight rows

/- HOL4: mat_len [] = 0 /\
  mat_len (r::rows) = LENGTH r + mat_len rows -/
def mat_len {α : Type} : List (List α) → Nat
  | [] => 0
  | r :: rows => LENGTH r + mat_len rows

/- HOL4: mats_weight [] = 0 /\
  mats_weight (m::ms) = MAX (mat_weight m) (mats_weight ms) -/
def mats_weight : List (List (List pat)) → Nat
  | [] => 0
  | m :: ms => MAX (mat_weight m) (mats_weight ms)

/- HOL4: mats_len [] = 0 /\
  mats_len (m::ms) = MAX (mat_len m) (mats_len ms) -/
def mats_len {α : Type} : List (List (List α)) → Nat
  | [] => 0
  | m :: ms => MAX (mat_len m) (mats_len ms)

namespace Aux

theorem weight_append (xs ys : List pat) :
    pats_weight (xs ++ ys) = pats_weight xs + pats_weight ys := by
  induction xs with
  | nil => simp [pats_weight]
  | cons x xs ih => simp [pats_weight, ih, Nat.add_assoc]

theorem weight_anys (n : Nat) : pats_weight (anys n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [anys, pats_weight, pat_weight, ih]

theorem mweight_append (xs ys : List (List pat)) :
    mat_weight (xs ++ ys) = mat_weight xs + mat_weight ys := by
  induction xs with
  | nil => simp [mat_weight]
  | cons x xs ih => simp [mat_weight, ih, Nat.add_assoc]

theorem mlen_append (xs ys : List (List pat)) : mat_len (xs ++ ys) = mat_len xs + mat_len ys := by
  induction xs with
  | nil => simp [mat_len]
  | cons x xs ih => simp [mat_len, ih, Nat.add_assoc]

theorem row_le (c : ctor) (r : List pat) : mat_weight (spec_row c r) ≤ pats_weight r := by
  cases r with
  | nil => simp [spec_row, mat_weight]
  | cons p rest =>
    cases p with
    | Any => simp [spec_row, mat_weight, weight_append, weight_anys, pats_weight, pat_weight]
    | Cons t qs =>
      cases t <;> simp only [spec_row] <;> split <;>
        simp [mat_weight, weight_append, pats_weight, pat_weight] <;> omega
    | Or p q => simp [spec_row, mat_weight]
    | Lit l => simp [spec_row, mat_weight]
    | Ref q =>
      simp only [spec_row]
      split <;> simp [mat_weight, pats_weight, pat_weight]

theorem mat_le (c : ctor) (rows : List (List pat)) : mat_weight (spec_mat c rows) ≤ mat_weight rows := by
  induction rows with
  | nil => simp [spec_mat]
  | cons r rows ih =>
    have := row_le c r
    simp only [spec_mat, mweight_append, mat_weight]
    omega

theorem row_lt (c : ctor) (p : pat) (r : List pat) (h : ctors_of p ≠ none) :
    mat_weight (spec_row c (p :: r)) < pats_weight (p :: r) := by
  cases p with
  | Any => simp [ctors_of] at h
  | Or p q => simp [ctors_of] at h
  | Lit l => simp [ctors_of] at h
  | Cons t qs =>
    cases t <;> simp only [spec_row] <;> split <;>
      simp [mat_weight, weight_append, pats_weight, pat_weight] <;> omega
  | Ref q =>
    simp only [spec_row]
    split <;> simp [mat_weight, pats_weight, pat_weight] <;> omega

theorem mat_lt (c : ctor) (rows : List (List pat)) (h : col_ctors rows ≠ none) :
    mat_weight (spec_mat c rows) < mat_weight rows := by
  induction rows with
  | nil => simp [col_ctors] at h
  | cons r rows ih =>
    simp only [spec_mat, mweight_append, mat_weight]
    have h1 := row_le c r
    have h2 := mat_le c rows
    cases r with
    | nil =>
      have := ih (by simpa [col_ctors] using h)
      omega
    | cons p qs =>
      by_cases hp : ctors_of p = none
      · have := ih (by simpa [col_ctors, hp, ctor_inter] using h)
        omega
      · have := row_lt c p qs hp
        omega

theorem mats_lt (cs : List ctor) (rows : List (List pat)) (h : col_ctors rows ≠ none) :
    mats_weight (spec_mats cs rows) < mat_weight rows := by
  induction cs with
  | nil =>
    have := mat_lt .RefC rows h
    simp only [spec_mats, mats_weight]
    omega
  | cons c cs ih =>
    have := mat_lt c rows h
    simp only [spec_mats, mats_weight, MAX]
    split <;> omega

theorem drow_le (r : List pat) :
    mat_weight (default_row r) ≤ pats_weight r ∧ mat_len (default_row r) ≤ LENGTH r ∧
      (¬ NULL r → mat_len (default_row r) < LENGTH r) := by
  cases r with
  | nil => simp [default_row, mat_weight, mat_len, NULL]
  | cons p rest =>
    cases p <;> simp [default_row, mat_weight, mat_len, pats_weight]

theorem dmat_le (rows : List (List pat)) :
    mat_weight (default_mat rows) ≤ mat_weight rows ∧ mat_len (default_mat rows) ≤ mat_len rows := by
  induction rows with
  | nil => simp [default_mat]
  | cons r rows ih =>
    have := drow_le r
    simp only [default_mat, mweight_append, mlen_append, mat_weight, mat_len]
    omega

theorem dmat_lt (r : List pat) (rows : List (List pat)) (h : ¬ NULL r) :
    mat_len (default_mat (r :: rows)) < mat_len (r :: rows) := by
  have h1 := (drow_le r).2.2 h
  have h2 := dmat_le rows
  simp only [default_mat, mlen_append, mat_len]
  omega

theorem lex_default (r : List pat) (rows : List (List pat)) (h : ¬ NULL r) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      (mat_weight (default_mat (r :: rows)), mat_len (default_mat (r :: rows)), 0)
      (mat_weight (r :: rows), mat_len (r :: rows), 0) := by
  have h1 := (dmat_le (r :: rows)).1
  rcases Nat.lt_or_eq_of_le h1 with h1 | h1
  · exact .left _ _ h1
  · rw [h1]; exact .right _ (.left _ _ (dmat_lt r rows h))

theorem lex_max {a b c d n m : Nat} (h : n < m) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, c, n) (MAX a b, MAX c d, m) := by
  have h1 : a ≤ MAX a b := by unfold MAX; split <;> omega
  have h2 : c ≤ MAX c d := by unfold MAX; split <;> omega
  rcases Nat.lt_or_eq_of_le h1 with h1 | h1
  · exact .left _ _ h1
  · rw [← h1]
    rcases Nat.lt_or_eq_of_le h2 with h2 | h2
    · exact .right _ (.left _ _ h2)
    · rw [← h2]; exact .right _ (.right _ h)

theorem max_comm (a b : Nat) : MAX a b = MAX b a := by unfold MAX; split <;> split <;> omega

end Aux

/- HOL4: exh_matrix [] = F /\
  exh_matrix (r::rows) =
    (if NULL r then T else
       case col_ctors (r::rows) of
       | NONE => exh_matrix (default_mat (r::rows))
       | SOME cs => exh_mats (spec_mats cs (r::rows))) /\
  exh_mats [] = T /\
  exh_mats (m::ms) = (exh_matrix m /\ exh_mats ms) -/
mutual
def exh_matrix : List (List pat) → Prop
  | [] => False
  | r :: rows =>
      if _ : NULL r then _root_.True else
        match _ : col_ctors (r :: rows) with
        | none => exh_matrix (default_mat (r :: rows))
        | some cs => exh_mats (spec_mats cs (r :: rows))
termination_by rows => (mat_weight rows, mat_len rows, 0)
decreasing_by
  · exact Aux.lex_default r rows (by assumption)
  · exact .left _ _ (Aux.mats_lt cs (r :: rows) (by simp [*]))

def exh_mats : List (List (List pat)) → Prop
  | [] => _root_.True
  | m :: ms => exh_matrix m ∧ exh_mats ms
termination_by ms => (mats_weight ms, mats_len ms, LENGTH ms + 1)
decreasing_by
  · exact Aux.lex_max (by simp)
  · simp only [mats_weight, mats_len]
    rw [Aux.max_comm (mat_weight m), Aux.max_comm (mat_len m)]
    exact Aux.lex_max (by simp)
end

/- HOL4: exh_rows rows = exh_matrix (or_rows rows) -/
def exh_rows {α : Type} (rows : List (pat × α)) : Prop := exh_matrix (or_rows rows)

/- HOL4: exh_steps [] = (1:num) /\
  exh_steps (r::rows) =
    (if NULL r then 1 else
       case col_ctors (r::rows) of
       | NONE => 1 + exh_steps (default_mat (r::rows))
       | SOME cs => 1 + exh_steps_list (spec_mats cs (r::rows))) /\
  exh_steps_list [] = 0 /\
  exh_steps_list (m::ms) = exh_steps m + exh_steps_list ms -/
mutual
def exh_steps : List (List pat) → Nat
  | [] => 1
  | r :: rows =>
      if _ : NULL r then 1 else
        match _ : col_ctors (r :: rows) with
        | none => 1 + exh_steps (default_mat (r :: rows))
        | some cs => 1 + exh_steps_list (spec_mats cs (r :: rows))
termination_by rows => (mat_weight rows, mat_len rows, 0)
decreasing_by
  · exact Aux.lex_default r rows (by assumption)
  · exact .left _ _ (Aux.mats_lt cs (r :: rows) (by simp [*]))

def exh_steps_list : List (List (List pat)) → Nat
  | [] => 0
  | m :: ms => exh_steps m + exh_steps_list ms
termination_by ms => (mats_weight ms, mats_len ms, LENGTH ms + 1)
decreasing_by
  · exact Aux.lex_max (by simp)
  · simp only [mats_weight, mats_len]
    rw [Aux.max_comm (mat_weight m), Aux.max_comm (mat_len m)]
    exact Aux.lex_max (by simp)
end

theorem Aux.steps_append (xs ys : List (List (List pat))) :
    exh_steps_list (xs ++ ys) = exh_steps_list xs + exh_steps_list ys := by
  induction xs with
  | nil => simp [exh_steps_list]
  | cons x xs ih => simp [exh_steps_list, ih, Nat.add_assoc]

/- HOL4: exh_all [] = T /\
  exh_all ([]::ms) = F /\
  exh_all ((r::rows)::ms) =
    (if NULL r then exh_all ms else
       case col_ctors (r::rows) of
       | NONE => exh_all (default_mat (r::rows) :: ms)
       | SOME cs => exh_all (spec_mats cs (r::rows) ++ ms)) -/
def exh_all : List (List (List pat)) → Prop
  | [] => _root_.True
  | [] :: _ => False
  | (r :: rows) :: ms =>
      if _ : NULL r then exh_all ms else
        match _ : col_ctors (r :: rows) with
        | none => exh_all (default_mat (r :: rows) :: ms)
        | some cs => exh_all (spec_mats cs (r :: rows) ++ ms)
termination_by ms => exh_steps_list ms
decreasing_by
  all_goals simp only [Aux.steps_append, exh_steps_list]
  all_goals rw [exh_steps]
  · simp [*]
  · rename_i h1 h2
    rw [dif_neg h1]
    split <;> simp_all <;> omega
  · rename_i h1 h2
    rw [dif_neg h1]
    split <;> simp_all <;> omega

/- HOL4: pand PMatchSuccess y = y /\
  pand PMatchFailure y = (if y = PTypeFailure then PTypeFailure
                          else PMatchFailure) /\
  pand PTypeFailure y = PTypeFailure -/
def pand : pmatchResult → pmatchResult → pmatchResult
  | .PMatchSuccess, y => y
  | .PMatchFailure, y => if y = PTypeFailure then PTypeFailure else PMatchFailure
  | .PTypeFailure, _ => PTypeFailure

/- HOL4: dest_val refs (Term (SOME t) vs) = SOME (TagC t (LENGTH vs), vs) /\
  dest_val refs (Term NONE vs) = SOME (TupC (LENGTH vs), vs) /\
  dest_val refs (RefPtr r) = (case FLOOKUP refs r of
                              | NONE => NONE
                              | SOME w => SOME (RefC,[w])) /\
  dest_val refs (Litv l) = NONE /\
  dest_val refs Other = NONE -/
def dest_val (refs : fmap Nat term) : term → Option (ctor × List term)
  | .Term (some t) vs => some (TagC t (LENGTH vs), vs)
  | .Term none vs => some (TupC (LENGTH vs), vs)
  | .RefPtr r =>
      match FLOOKUP refs r with
      | none => none
      | some w => some (RefC, [w])
  | .Litv _ => none
  | .Other => none

/-! Theorem statements, in the order of the HOL4 script. -/

/- HOL4: !xs ys. pats_weight (xs ++ ys) = pats_weight xs + pats_weight ys -/
theorem pats_weight_append :
    ∀ xs ys : List pat, pats_weight (xs ++ ys) = pats_weight xs + pats_weight ys := by exact Aux.weight_append

/- HOL4: !n. pats_weight (anys n) = 0 -/
theorem pats_weight_anys : ∀ n : Nat, pats_weight (anys n) = 0 := by exact Aux.weight_anys

/- HOL4: !xs ys. mat_weight (xs ++ ys) = mat_weight xs + mat_weight ys -/
theorem mat_weight_append :
    ∀ xs ys : List (List pat), mat_weight (xs ++ ys) = mat_weight xs + mat_weight ys := by exact Aux.mweight_append

/- HOL4: !xs ys. mat_len (xs ++ ys) = mat_len xs + mat_len ys -/
theorem mat_len_append {α : Type} :
    ∀ xs ys : List (List α), mat_len (xs ++ ys) = mat_len xs + mat_len ys := by
  intro xs ys
  induction xs <;> simp [mat_len, *, Nat.add_assoc]

/- HOL4: !c r. mat_weight (spec_row c r) <= pats_weight r -/
theorem mat_weight_spec_row :
    ∀ (c : ctor) (r : List pat), mat_weight (spec_row c r) ≤ pats_weight r := by exact Aux.row_le

/- HOL4: !c rows. mat_weight (spec_mat c rows) <= mat_weight rows -/
theorem mat_weight_spec_mat :
    ∀ (c : ctor) (rows : List (List pat)),
      mat_weight (spec_mat c rows) ≤ mat_weight rows := by exact Aux.mat_le

/- HOL4: !c p r. ctors_of p <> NONE ==>
          mat_weight (spec_row c (p::r)) < pats_weight (p::r) -/
theorem mat_weight_spec_row_less :
    ∀ (c : ctor) (p : pat) (r : List pat), ctors_of p ≠ none →
      mat_weight (spec_row c (p :: r)) < pats_weight (p :: r) := by exact Aux.row_lt

/- HOL4: !c rows cs. col_ctors rows = SOME cs ==>
              mat_weight (spec_mat c rows) < mat_weight rows -/
theorem mat_weight_spec_mat_less :
    ∀ (c : ctor) (rows : List (List pat)) (cs : List ctor), col_ctors rows = some cs →
      mat_weight (spec_mat c rows) < mat_weight rows := by
  intro c rows cs h
  exact Aux.mat_lt c rows (by simp [h])

/- HOL4: !rows. mat_weight (default_mat rows) <= mat_weight rows -/
theorem mat_weight_default_mat :
    ∀ rows : List (List pat), mat_weight (default_mat rows) ≤ mat_weight rows := by exact fun rows => (Aux.dmat_le rows).1

/- HOL4: !rows. mat_len (default_mat rows) <= mat_len rows -/
theorem mat_len_default_mat :
    ∀ rows : List (List pat), mat_len (default_mat rows) ≤ mat_len rows := by exact fun rows => (Aux.dmat_le rows).2

/- HOL4: !cs rows ds.
    col_ctors rows = SOME ds ==>
    mats_weight (spec_mats cs rows) < mat_weight rows -/
theorem mats_weight_spec_mats :
    ∀ (cs : List ctor) (rows : List (List pat)) (ds : List ctor),
      col_ctors rows = some ds →
      mats_weight (spec_mats cs rows) < mat_weight rows := by
  intro cs rows ds h
  exact Aux.mats_lt cs rows (by simp [h])

/- HOL4: !r rows. r <> [] ==>
           mat_len (default_mat (r::rows)) < mat_len (r::rows) -/
theorem mat_len_default_mat_less :
    ∀ (r : List pat) (rows : List (List pat)), r ≠ [] →
      mat_len (default_mat (r :: rows)) < mat_len (r :: rows) := by
  intro r rows h
  exact Aux.dmat_lt r rows (by cases r <;> simp_all [NULL])

/- HOL4: !xs ys. exh_steps_list (xs ++ ys) = exh_steps_list xs + exh_steps_list ys -/
theorem exh_steps_list_append :
    ∀ xs ys : List (List (List pat)),
      exh_steps_list (xs ++ ys) = exh_steps_list xs + exh_steps_list ys := by exact Aux.steps_append

/- HOL4: !xs ys. exh_mats (xs ++ ys) <=> exh_mats xs /\ exh_mats ys -/
theorem exh_mats_append :
    ∀ xs ys : List (List (List pat)),
      exh_mats (xs ++ ys) ↔ exh_mats xs ∧ exh_mats ys := by
  intro xs ys
  induction xs <;> simp [exh_mats, *, and_assoc]

/- HOL4: !ms. exh_all ms <=> exh_mats ms -/
theorem exh_all_thm : ∀ ms : List (List (List pat)), exh_all ms ↔ exh_mats ms := by
  intro ms
  induction ms using exh_all.induct with
  | case1 => simp [exh_all, exh_mats]
  | case2 => simp [exh_all, exh_mats, exh_matrix]
  | case3 r rows ms h ih => simp [exh_all, exh_mats, exh_matrix, h, ih]
  | case4 r rows ms h e ih =>
    rw [exh_all, exh_mats, exh_matrix, dif_neg h, dif_neg h]
    split <;> simp_all [exh_mats]
  | case5 r rows ms h cs e ih =>
    rw [exh_all, exh_mats, exh_matrix, dif_neg h, dif_neg h]
    split <;> simp_all [exh_mats_append]

/- HOL4: exh_rows rows <=> exh_all [or_rows rows] -/
theorem exh_rows_eq {α : Type} {rows : List (pat × α)} :
    exh_rows rows ↔ exh_all [or_rows rows] := by simp [exh_all_thm, exh_mats, exh_rows]

/- HOL4: pand PMatchSuccess y = y /\
  pand x PMatchSuccess = x /\
  pand PTypeFailure y = PTypeFailure /\
  pand x PTypeFailure = PTypeFailure -/
theorem pand_simps {x y : pmatchResult} :
    pand PMatchSuccess y = y ∧
    pand x PMatchSuccess = x ∧
    pand PTypeFailure y = PTypeFailure ∧
    pand x PTypeFailure = PTypeFailure := by cases x <;> cases y <;> simp [pand]

/- HOL4: (pand x y = PTypeFailure) <=> x = PTypeFailure \/ y = PTypeFailure -/
theorem pand_eq_PTypeFailure {x y : pmatchResult} :
    pand x y = PTypeFailure ↔ x = PTypeFailure ∨ y = PTypeFailure := by cases x <;> cases y <;> simp [pand]

/- HOL4: (pand x y = PMatchSuccess) <=> x = PMatchSuccess /\ y = PMatchSuccess -/
theorem pand_eq_PMatchSuccess {x y : pmatchResult} :
    pand x y = PMatchSuccess ↔ x = PMatchSuccess ∧ y = PMatchSuccess := by cases x <;> cases y <;> simp [pand]

/- HOL4: pand (pand x y) z = pand x (pand y z) -/
theorem pand_assoc {x y z : pmatchResult} : pand (pand x y) z = pand x (pand y z) := by cases x <;> cases y <;> cases z <;> simp [pand]

/- HOL4: pmatch refs Any v = PMatchSuccess -/
theorem pmatch_Any {refs : fmap Nat term} {v : term} :
    pmatch refs Any v = PMatchSuccess := by simp [pmatch]

/- HOL4: pmatch_list refs [] [] = PMatchSuccess /\
  pmatch_list refs [] (v::vs) = PTypeFailure /\
  pmatch_list refs (p::ps) [] = PTypeFailure -/
theorem pmatch_list_nil {refs : fmap Nat term} {v : term} {vs : List term} {p : pat}
    {ps : List pat} :
    pmatch_list refs [] [] = PMatchSuccess ∧
    pmatch_list refs [] (v :: vs) = PTypeFailure ∧
    pmatch_list refs (p :: ps) [] = PTypeFailure := by simp [pmatch_list]

/- HOL4: pmatch_list refs (p::ps) (v::vs) =
  pand (pmatch refs p v) (pmatch_list refs ps vs) -/
theorem pmatch_list_cons {refs : fmap Nat term} {v : term} {vs : List term} {p : pat}
    {ps : List pat} :
    pmatch_list refs (p :: ps) (v :: vs) =
      pand (pmatch refs p v) (pmatch_list refs ps vs) := by
  rw [pmatch_list]
  cases pmatch refs p v <;> cases pmatch_list refs ps vs <;> simp [pand]

/- HOL4: !ps vs. pmatch_list refs ps vs <> PTypeFailure ==> LENGTH ps = LENGTH vs -/
theorem pmatch_list_LENGTH {refs : fmap Nat term} :
    ∀ (ps : List pat) (vs : List term),
      pmatch_list refs ps vs ≠ PTypeFailure → LENGTH ps = LENGTH vs := by
  intro ps
  induction ps with
  | nil => intro vs; cases vs <;> simp [pmatch_list]
  | cons p ps ih =>
    intro vs
    cases vs with
    | nil => simp [pmatch_list]
    | cons v vs =>
      simp only [pmatch_list_cons, ne_eq, pand_eq_PTypeFailure, not_or, List.length_cons]
      exact fun h => congrArg Nat.succ (ih vs h.2)

/- HOL4: !ps us qs ws refs.
    LENGTH ps = LENGTH us ==>
    pmatch_list refs (ps ++ qs) (us ++ ws) =
    pand (pmatch_list refs ps us) (pmatch_list refs qs ws) -/
theorem pmatch_list_append :
    ∀ (ps : List pat) (us : List term) (qs : List pat) (ws : List term) (refs : fmap Nat term),
      LENGTH ps = LENGTH us →
      pmatch_list refs (ps ++ qs) (us ++ ws) =
        pand (pmatch_list refs ps us) (pmatch_list refs qs ws) := by
  intro ps
  induction ps with
  | nil => intro us; cases us <;> simp [pmatch_list, pand]
  | cons p ps ih =>
    intro us qs ws refs h
    cases us with
    | nil => simp at h
    | cons u us =>
      simp at h
      simp only [List.cons_append, pmatch_list_cons, ih us qs ws refs h, pand_assoc]

/- HOL4: !n. LENGTH (anys n) = n -/
theorem LENGTH_anys : ∀ n : Nat, LENGTH (anys n) = n := by
  intro n
  induction n <;> simp [anys, *]

/- HOL4: !n as refs.
    pmatch_list refs (anys n) as =
    (if LENGTH as = n then PMatchSuccess else PTypeFailure) -/
theorem pmatch_list_anys :
    ∀ (n : Nat) (as' : List term) (refs : fmap Nat term),
      pmatch_list refs (anys n) as' =
        (if LENGTH as' = n then PMatchSuccess else PTypeFailure) := by
  intro n
  induction n <;> intro xs refs <;> cases xs <;>
    simp [anys, pmatch_list_cons, pmatch_Any, *, pand, pmatch_list]

/- HOL4: !l x. MEM x (ctor_nub l) <=> MEM x l -/
theorem MEM_ctor_nub {α : Type} :
    ∀ (l : List α) (x : α), MEM x (ctor_nub l) ↔ MEM x l := by
  intro l x
  induction l with
  | nil => simp [ctor_nub]
  | cons a l ih =>
    rw [ctor_nub]
    split <;> simp_all [MEM] <;> grind

/- HOL4: !xs ys x. MEM x (ctor_keep xs ys) <=> MEM x xs /\ MEM x ys -/
theorem MEM_ctor_keep {α : Type} :
    ∀ (xs ys : List α) (x : α), MEM x (ctor_keep xs ys) ↔ MEM x xs ∧ MEM x ys := by
  intro xs ys x
  induction xs with
  | nil => simp [ctor_keep]
  | cons a xs ih =>
    rw [ctor_keep]
    split <;> simp_all [MEM] <;> grind

/- HOL4: !sibs t a. MEM (TagC t a) (tag_ctors sibs) <=> MEM (t,a) sibs -/
theorem MEM_tag_ctors :
    ∀ (sibs : List (Nat × Nat)) (t a : Nat),
      MEM (TagC t a) (tag_ctors sibs) ↔ MEM (t, a) sibs := by
  intro sibs t a
  induction sibs with
  | nil => simp [tag_ctors]
  | cons s l ih => cases s; simp_all [tag_ctors, MEM]

/- HOL4: !cs c rows. MEM c cs ==> MEM (spec_mat c rows) (spec_mats cs rows) -/
theorem MEM_spec_mats :
    ∀ (cs : List ctor) (c : ctor) (rows : List (List pat)),
      MEM c cs → MEM (spec_mat c rows) (spec_mats cs rows) := by
  intro cs c rows
  induction cs <;> simp_all [spec_mats, MEM] <;> grind

/- HOL4: !yss x ys. MEM ys (add_head x yss) <=> ?zs. MEM zs yss /\ ys = x::zs -/
theorem MEM_add_head {α : Type} :
    ∀ (yss : List (List α)) (x : α) (ys : List α),
      MEM ys (add_head x yss) ↔ ∃ zs, MEM zs yss ∧ ys = x :: zs := by
  intro xs t q
  induction xs <;> simp_all [add_head, MEM, or_and_right, exists_or]

/- HOL4: !xs yss zs. MEM zs (mk_prods xs yss) <=>
              ?x ys. MEM x xs /\ MEM ys yss /\ zs = x::ys -/
theorem MEM_mk_prods {α : Type} :
    ∀ (xs : List α) (yss : List (List α)) (zs : List α),
      MEM zs (mk_prods xs yss) ↔ ∃ x ys, MEM x xs ∧ MEM ys yss ∧ zs = x :: ys := by
  intro xs yss zs
  induction xs with
  | nil => simp [mk_prods]
  | cons a xs ih =>
    rw [mk_prods]
    have ha := MEM_add_head yss a zs
    simp only [MEM, List.mem_append, List.mem_cons] at ha ih ⊢
    rw [ha, ih]
    grind

/- HOL4: !ps q. MEM q (mk_refs ps) <=> ?p. MEM p ps /\ q = Ref p -/
theorem MEM_mk_refs :
    ∀ (ps : List pat) (q : pat), MEM q (mk_refs ps) ↔ ∃ p, MEM p ps ∧ q = Ref p := by
  intro xs q
  induction xs <;> simp_all [mk_refs, MEM, or_and_right, exists_or]

/- HOL4: !pss t q. MEM q (mk_conses t pss) <=> ?ps. MEM ps pss /\ q = Cons t ps -/
theorem MEM_mk_conses :
    ∀ (pss : List (List pat)) (t : Option (Nat × Option (List (Nat × Nat)))) (q : pat),
      MEM q (mk_conses t pss) ↔ ∃ ps, MEM ps pss ∧ q = Cons t ps := by
  intro xs t q
  induction xs <;> simp_all [mk_conses, MEM, or_and_right, exists_or]

/- HOL4: !ps r. MEM r (mk_rows ps) <=> ?p. MEM p ps /\ r = [p] -/
theorem MEM_mk_rows {α : Type} :
    ∀ (ps : List α) (r : List α), MEM r (mk_rows ps) ↔ ∃ p, MEM p ps ∧ r = [p] := by
  intro xs q
  induction xs <;> simp_all [mk_rows, MEM, or_and_right, exists_or]

/- HOL4: !ps qs. MEM qs (expand_list ps) ==> LENGTH qs = LENGTH ps -/
theorem LENGTH_expand_list :
    ∀ ps qs : List pat, MEM qs (expand_list ps) → LENGTH qs = LENGTH ps := by
  intro ps
  induction ps with
  | nil => simp [expand_list, MEM]
  | cons p ps ih =>
    intro qs h
    rw [expand_list, MEM_mk_prods] at h
    obtain ⟨q, qs, _, h, rfl⟩ := h
    simp [ih qs h]

/- HOL4: (!p q refs v.
     MEM q (expand p) /\ pmatch refs p v <> PTypeFailure ==>
     pmatch refs q v <> PTypeFailure /\
     (pmatch refs q v = PMatchSuccess ==> pmatch refs p v = PMatchSuccess)) /\
  (!ps qs refs vs.
     MEM qs (expand_list ps) /\ pmatch_list refs ps vs <> PTypeFailure ==>
     pmatch_list refs qs vs <> PTypeFailure /\
     (pmatch_list refs qs vs = PMatchSuccess ==>
      pmatch_list refs ps vs = PMatchSuccess)) -/
theorem expand_thm :
    (∀ (p q : pat) (refs : fmap Nat term) (v : term),
      MEM q (expand p) ∧ pmatch refs p v ≠ PTypeFailure →
      pmatch refs q v ≠ PTypeFailure ∧
      (pmatch refs q v = PMatchSuccess → pmatch refs p v = PMatchSuccess)) ∧
    (∀ (ps qs : List pat) (refs : fmap Nat term) (vs : List term),
      MEM qs (expand_list ps) ∧ pmatch_list refs ps vs ≠ PTypeFailure →
      pmatch_list refs qs vs ≠ PTypeFailure ∧
      (pmatch_list refs qs vs = PMatchSuccess →
        pmatch_list refs ps vs = PMatchSuccess)) := by
  apply expand.mutual_induct
  · simp [expand, MEM]; grind
  · simp [expand, MEM]; grind
  · rintro p q hp hq r refs v ⟨hm, ht⟩
    rw [expand] at hm
    rw [pmatch] at ht ⊢
    rcases List.mem_append.mp hm with h | h
    · have hn : pmatch refs p v ≠ PTypeFailure := by intro e; simp [e] at ht
      obtain ⟨h1,h2⟩ := hp r refs v ⟨h, hn⟩
      exact ⟨h1, fun hs => by
        rw [h2 hs] at ht ⊢
        cases he : pmatch refs q v <;> first | rfl | simp [he] at ht⟩
    · have hn : pmatch refs q v ≠ PTypeFailure := by
        intro e
        rw [e] at ht
        cases he : pmatch refs p v <;> simp [he] at ht
      obtain ⟨h1,h2⟩ := hq r refs v ⟨h, hn⟩
      exact ⟨h1, fun hs => by
        rw [h2 hs] at ht ⊢
        cases he : pmatch refs p v <;> first | rfl | simp [he] at ht⟩
  · rintro p ih r refs v ⟨hm, ht⟩
    rw [expand, MEM_mk_refs] at hm
    obtain ⟨q,h,rfl⟩ := hm
    cases v <;> simp [pmatch] at ht ⊢
    split at ht <;> simp_all only [ne_eq, not_true_eq_false]
    exact ih q refs _ ⟨h, ht⟩
  · rintro t ps ih r refs v ⟨hm, ht⟩
    rw [expand, MEM_mk_conses] at hm
    obtain ⟨qs,h,rfl⟩ := hm
    have len := LENGTH_expand_list ps qs h
    rcases t with _ | ⟨t,s⟩ <;> cases v <;> simp [pmatch] at ht ⊢
    all_goals rename_i tag vs; cases tag <;> simp [pmatch, len] at ht ⊢
    · exact ih qs refs vs ⟨h, ht⟩
    · split
      · rename_i he
        rw [if_pos he] at ht
        exact ih qs refs vs ⟨h, ht⟩
      · rename_i he
        rw [if_neg he] at ht
        split at ht <;> simp_all
  · simp [expand_list, MEM]; grind
  · rintro p ps hp hps qs refs vs ⟨hm,ht⟩
    rw [expand_list, MEM_mk_prods] at hm
    obtain ⟨q,qs,hq,hqs,rfl⟩ := hm
    cases vs with
    | nil => simp [pmatch_list] at ht
    | cons v vs =>
      simp only [pmatch_list_cons, ne_eq, pand_eq_PTypeFailure, not_or,
        pand_eq_PMatchSuccess] at ht ⊢
      obtain ⟨a,b⟩ := hp q refs v ⟨hq,ht.1⟩
      obtain ⟨c,d⟩ := hps qs refs vs ⟨hqs,ht.2⟩
      exact ⟨⟨a,c⟩, fun h => ⟨b h.1, d h.2⟩⟩

/- HOL4: dest_val refs v = SOME (c,as) <=>
  (?t. v = Term (SOME t) as /\ c = TagC t (LENGTH as)) \/
  (v = Term NONE as /\ c = TupC (LENGTH as)) \/
  (?r w. v = RefPtr r /\ FLOOKUP refs r = SOME w /\ as = [w] /\ c = RefC) -/
theorem dest_val_eq_SOME {refs : fmap Nat term} {v : term} {c : ctor} {as' : List term} :
    dest_val refs v = some (c, as') ↔
      (∃ t, v = Term (some t) as' ∧ c = TagC t (LENGTH as')) ∨
      (v = Term none as' ∧ c = TupC (LENGTH as')) ∨
      (∃ r w, v = RefPtr r ∧ FLOOKUP refs r = some w ∧ as' = [w] ∧ c = RefC) := by
  cases v with
  | Term t vs => cases t <;> simp [dest_val] <;> grind
  | RefPtr r => cases h : FLOOKUP refs r <;> simp [dest_val, h] <;> grind
  | _ => simp [dest_val]

/- HOL4: dest_val refs v = SOME (c,as) ==> LENGTH as = ctor_arity c -/
theorem LENGTH_dest_val {refs : fmap Nat term} {v : term} {c : ctor} {as' : List term} :
    dest_val refs v = some (c, as') → LENGTH as' = ctor_arity c := by
  rw [dest_val_eq_SOME]
  rintro (⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,_,_,rfl,rfl⟩) <;> rfl

/- HOL4: ctors_of p = SOME xs /\ pmatch refs p v <> PTypeFailure ==>
  ?c as. dest_val refs v = SOME (c,as) /\ MEM c xs -/
theorem ctors_of_thm {p : pat} {xs : List ctor} {refs : fmap Nat term} {v : term} :
    ctors_of p = some xs ∧ pmatch refs p v ≠ PTypeFailure →
    ∃ c as', dest_val refs v = some (c, as') ∧ MEM c xs := by
  rintro ⟨hc,ht⟩
  cases p with
  | Ref p =>
    simp [ctors_of] at hc
    subst xs
    cases v <;> simp [pmatch] at ht
    rename_i r
    cases h : FLOOKUP refs r <;> simp [h, dest_val, MEM] at ht ⊢
  | Cons t ps =>
    rcases t with _ | ⟨t, _ | sibs⟩ <;> simp [ctors_of] at hc
    all_goals
      subst xs
      cases v <;> simp [pmatch] at ht
      rename_i tag vs
      cases tag <;> simp [pmatch] at ht
    · exact ⟨_,vs,rfl,by simp [MEM, pmatch_list_LENGTH ps vs ht]⟩
    · refine ⟨_,vs,rfl,?_⟩
      rw [MEM_ctor_nub]
      apply List.mem_cons.mpr
      split at ht
      · left; simp [*]
      · right; apply (MEM_tag_ctors ..).mpr; simpa [is_sibling] using ht
  | _ => simp [ctors_of] at hc

/- HOL4: !M cs refs v vs.
    col_ctors M = SOME cs /\
    EVERY (\r. pmatch_list refs r (v::vs) <> PTypeFailure) M ==>
    ?c as. dest_val refs v = SOME (c,as) /\ MEM c cs -/
theorem col_ctors_thm :
    ∀ (M : List (List pat)) (cs : List ctor) (refs : fmap Nat term) (v : term) (vs : List term),
      col_ctors M = some cs ∧
      EVERY (fun r => pmatch_list refs r (v :: vs) ≠ PTypeFailure) M →
      ∃ c as', dest_val refs v = some (c, as') ∧ MEM c cs := by
  intro M
  induction M with
  | nil => simp [col_ctors]
  | cons r rows ih =>
    rintro cs refs v vs ⟨hc,ht⟩
    cases r with
    | nil => simp [EVERY, pmatch_list] at ht
    | cons p ps =>
      simp only [EVERY, pmatch_list_cons, ne_eq, pand_eq_PTypeFailure, not_or] at ht
      rw [col_ctors] at hc
      cases hp : ctors_of p with
      | none =>
        rw [hp, ctor_inter] at hc
        exact ih cs refs v vs ⟨hc,ht.2⟩
      | some xs =>
        obtain ⟨c,args,hd,hm⟩ := ctors_of_thm ⟨hp,ht.1.1⟩
        refine ⟨c,args,hd,?_⟩
        cases hr : col_ctors rows with
        | none => simp [hp,hr,ctor_inter] at hc; exact hc ▸ hm
        | some ys =>
          obtain ⟨d,bs,he,hn⟩ := ih ys refs v vs ⟨hr,ht.2⟩
          rw [hd] at he
          cases he
          simp [hp,hr,ctor_inter] at hc
          subst cs
          exact (MEM_ctor_keep ..).mpr ⟨hm,hn⟩

/- HOL4: !c r row refs v vs as.
    dest_val refs v = SOME (c,as) /\ MEM row (spec_row c r) ==>
    pmatch_list refs row (as ++ vs) = pmatch_list refs r (v::vs) -/
theorem spec_row_thm :
    ∀ (c : ctor) (r row : List pat) (refs : fmap Nat term) (v : term) (vs as' : List term),
      dest_val refs v = some (c, as') ∧ MEM row (spec_row c r) →
      pmatch_list refs row (as' ++ vs) = pmatch_list refs r (v :: vs) := by
  rintro c r row refs v vs args ⟨hd,hm⟩
  have len := LENGTH_dest_val hd
  cases r with
  | nil => simp [spec_row] at hm
  | cons p ps =>
    rw [pmatch_list_cons]
    cases p with
    | Any =>
      simp [spec_row, MEM] at hm
      subst row
      rw [pmatch_list_append _ _ _ _ _ ((LENGTH_anys _).trans len.symm),
        pmatch_list_anys, if_pos len, pmatch_Any]
    | Ref q =>
      rw [spec_row] at hm
      split at hm <;> simp [MEM] at hm
      subst row
      subst c
      rw [dest_val_eq_SOME] at hd
      simp at hd
      obtain ⟨r,rfl,w,h,rfl⟩ := hd
      simp [pmatch_list_cons, pmatch,h]
    | Cons t qs =>
      rcases t with _ | ⟨t,s⟩ <;> rw [spec_row] at hm <;>
        split at hm <;> simp [MEM] at hm
      all_goals
        subst row
        subst c
        simp [ctor_arity] at len
        rw [pmatch_list_append _ _ _ _ _ len.symm]
        rw [dest_val_eq_SOME] at hd
        simp [len] at hd
        obtain rfl := hd
        simp [pmatch,len]
    | _ => simp [spec_row] at hm

/- HOL4: !M c as refs v vs row.
    dest_val refs v = SOME (c,as) /\ MEM row (spec_mat c M) ==>
    ?r. MEM r M /\
        pmatch_list refs row (as ++ vs) = pmatch_list refs r (v::vs) -/
theorem spec_mat_MEM :
    ∀ (M : List (List pat)) (c : ctor) (as' : List term) (refs : fmap Nat term) (v : term)
      (vs : List term) (row : List pat),
      dest_val refs v = some (c, as') ∧ MEM row (spec_mat c M) →
      ∃ r, MEM r M ∧
        pmatch_list refs row (as' ++ vs) = pmatch_list refs r (v :: vs) := by
  intro M c args refs v vs row
  induction M with
  | nil => simp [spec_mat]
  | cons r M ih =>
    rintro ⟨hd,hm⟩
    rw [spec_mat] at hm
    rcases List.mem_append.mp hm with h | h
    · exact ⟨r, List.mem_cons_self, spec_row_thm _ _ _ _ _ _ _ ⟨hd,h⟩⟩
    · obtain ⟨r',hr,he⟩ := ih ⟨hd,h⟩
      exact ⟨r', List.mem_cons_of_mem _ hr, he⟩

/- HOL4: !r row refs v vs.
    MEM row (default_row r) ==>
    pmatch_list refs row vs = pmatch_list refs r (v::vs) -/
theorem default_row_thm :
    ∀ (r row : List pat) (refs : fmap Nat term) (v : term) (vs : List term),
      MEM row (default_row r) →
      pmatch_list refs row vs = pmatch_list refs r (v :: vs) := by
  intro r row refs v vs h
  cases r with
  | nil => simp [default_row] at h
  | cons p ps =>
    cases p <;> simp [default_row,MEM] at h
    subst row
    rw [pmatch_list_cons,pmatch_Any,pand]

/- HOL4: !M refs v vs row.
    MEM row (default_mat M) ==>
    ?r. MEM r M /\ pmatch_list refs row vs = pmatch_list refs r (v::vs) -/
theorem default_mat_MEM :
    ∀ (M : List (List pat)) (refs : fmap Nat term) (v : term) (vs : List term) (row : List pat),
      MEM row (default_mat M) →
      ∃ r, MEM r M ∧ pmatch_list refs row vs = pmatch_list refs r (v :: vs) := by
  intro M refs v vs row
  induction M with
  | nil => simp [default_mat]
  | cons r M ih =>
    intro hm
    rw [default_mat] at hm
    rcases List.mem_append.mp hm with h | h
    · exact ⟨r, List.mem_cons_self, default_row_thm _ _ _ _ _ h⟩
    · obtain ⟨r',hr,he⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem _ hr, he⟩

end pattern_exh

namespace Aux.M9PartC
open HOL

theorem every_mem {α : Type} {P : α → Prop} {xs : List α} :
    EVERY P xs ↔ ∀ x, MEM x xs → P x := by
  induction xs <;> simp_all [MEM, EVERY]

theorem exists_mem {α : Type} {P : α → Prop} {xs : List α} :
    EXISTS P xs ↔ ∃ x, MEM x xs ∧ P x := by
  induction xs <;> simp_all [MEM, EXISTS, or_and_right, exists_or]

end Aux.M9PartC

namespace pattern_exh
open HOL pattern_common pattern_semantics Aux.M9PartC

/- HOL4: (!M refs vs.
     exh_matrix M /\ EVERY (\r. pmatch_list refs r vs <> PTypeFailure) M ==>
     EXISTS (\r. pmatch_list refs r vs = PMatchSuccess) M) /\
  (!ms m refs vs.
     exh_mats ms /\ MEM m ms /\
     EVERY (\r. pmatch_list refs r vs <> PTypeFailure) m ==>
     EXISTS (\r. pmatch_list refs r vs = PMatchSuccess) m) -/
theorem exh_matrix_thm :
    (∀ (M : List (List pat)) (refs : fmap Nat term) (vs : List term),
      exh_matrix M ∧ EVERY (fun r => pmatch_list refs r vs ≠ PTypeFailure) M →
      EXISTS (fun r => pmatch_list refs r vs = PMatchSuccess) M) ∧
    (∀ (ms : List (List (List pat))) (m : List (List pat)) (refs : fmap Nat term)
      (vs : List term),
      exh_mats ms ∧ MEM m ms ∧
      EVERY (fun r => pmatch_list refs r vs ≠ PTypeFailure) m →
      EXISTS (fun r => pmatch_list refs r vs = PMatchSuccess) m) := by
  apply exh_matrix.mutual_induct
  · simp [exh_matrix]
  · rintro r rows hn refs vs ⟨_,ht⟩
    cases r <;> cases vs <;> simp_all [NULL,EVERY,EXISTS,pmatch_list]
  · rintro r rows hn hc ih refs vs ⟨he,ht⟩
    rw [exh_matrix,dif_neg hn] at he
    split at he
    case h_2 => grind
    cases vs with
    | nil => cases r <;> simp_all [EVERY,NULL,pmatch_list]
    | cons v vs =>
      rw [every_mem] at ht
      have hd := default_mat_MEM (r :: rows) refs v vs
      have ha := ih refs vs ⟨he, every_mem.mpr (by
        intro row h
        obtain ⟨x,hx,e⟩ := hd row h
        rw [e]; exact ht x hx)⟩
      obtain ⟨row,h,hs⟩ := exists_mem.mp ha
      obtain ⟨x,hx,e⟩ := hd row h
      exact exists_mem.mpr ⟨x,hx,e.symm.trans hs⟩
  · rintro r rows hn cs hc ih refs vs ⟨he,ht⟩
    rw [exh_matrix,dif_neg hn] at he
    split at he
    · grind
    rename_i ds hds
    rw [hc] at hds
    cases hds
    cases vs with
    | nil => cases r <;> simp_all [EVERY,NULL,pmatch_list]
    | cons v vs =>
      obtain ⟨c,args,hd,hm⟩ := col_ctors_thm _ _ _ _ _ ⟨hc,ht⟩
      rw [every_mem] at ht
      have hspec := spec_mat_MEM (r :: rows) c args refs v vs
      have ha := ih _ refs (args ++ vs) ⟨he, MEM_spec_mats _ _ _ hm, every_mem.mpr (by
        intro row h
        obtain ⟨x,hx,e⟩ := hspec row ⟨hd,h⟩
        rw [e]; exact ht x hx)⟩
      obtain ⟨row,h,hs⟩ := exists_mem.mp ha
      obtain ⟨x,hx,e⟩ := hspec row ⟨hd,h⟩
      exact exists_mem.mpr ⟨x,hx,e.symm.trans hs⟩
  · simp [MEM]
  · rintro m ms ih ihs n refs vs ⟨he,hm,ht⟩
    rw [exh_mats] at he
    rcases List.mem_cons.mp hm with rfl | h
    · exact ih refs vs ⟨he.1,ht⟩
    · exact ihs n refs vs ⟨he.2,h,ht⟩

/- HOL4: !rows. match refs rows v <> NONE ==>
         EVERY (\ (p,e). pmatch refs p v <> PTypeFailure) rows -/
theorem match_no_PTypeFailure {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × Nat), «match» refs rows v ≠ none →
      EVERY (fun (p, _) => pmatch refs p v ≠ PTypeFailure) rows := by
  intro rows
  induction rows with
  | nil => simp [EVERY]
  | cons x rows ih =>
    obtain ⟨p,e⟩ := x
    cases hp : pmatch refs p v <;> cases hm : «match» refs rows v <;>
      simp_all [«match», EVERY]

/- HOL4: !rows. match refs rows v <> NONE /\
         EXISTS (\ (p,e). pmatch refs p v = PMatchSuccess) rows ==>
         match refs rows v <> SOME MatchFailure -/
theorem match_EXISTS {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × Nat), «match» refs rows v ≠ none ∧
      EXISTS (fun (p, _) => pmatch refs p v = PMatchSuccess) rows →
      «match» refs rows v ≠ some MatchFailure := by
  intro rows
  induction rows with
  | nil => simp [EXISTS]
  | cons x rows ih =>
    obtain ⟨p,e⟩ := x
    cases hp : pmatch refs p v <;> cases hm : «match» refs rows v <;>
      simp_all [«match», EXISTS]

/- HOL4: !rows. EVERY (\ (p,e). pmatch refs p v <> PTypeFailure) rows ==>
         EVERY (\r. pmatch_list refs r [v] <> PTypeFailure) (or_rows rows) -/
theorem or_rows_ok {α : Type} {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × α), EVERY (fun (p, _) => pmatch refs p v ≠ PTypeFailure) rows →
      EVERY (fun r => pmatch_list refs r [v] ≠ PTypeFailure) (or_rows rows) := by
  intro rows
  induction rows with
  | nil => simp [or_rows,EVERY]
  | cons x rows ih =>
    obtain ⟨p,e⟩ := x
    rw [EVERY,or_rows,every_mem (xs := _ ++ _)]
    rintro ⟨hp,hs⟩ row hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨q,hq,rfl⟩ := (MEM_mk_rows ..).mp h
      rw [pmatch_list_cons,pmatch_list, (pand_simps (y := PMatchSuccess)).2.1]
      exact (expand_thm.1 p q refs v ⟨hq,hp⟩).1
    · exact every_mem.mp (ih hs) row h

/- HOL4: !rows. EVERY (\ (p,e). pmatch refs p v <> PTypeFailure) rows /\
         EXISTS (\r. pmatch_list refs r [v] = PMatchSuccess) (or_rows rows) ==>
         EXISTS (\ (p,e). pmatch refs p v = PMatchSuccess) rows -/
theorem or_rows_hit {α : Type} {refs : fmap Nat term} {v : term} :
    ∀ rows : List (pat × α), EVERY (fun (p, _) => pmatch refs p v ≠ PTypeFailure) rows ∧
      EXISTS (fun r => pmatch_list refs r [v] = PMatchSuccess) (or_rows rows) →
      EXISTS (fun (p, _) => pmatch refs p v = PMatchSuccess) rows := by
  intro rows
  induction rows with
  | nil => simp [or_rows,EXISTS]
  | cons x rows ih =>
    obtain ⟨p,e⟩ := x
    rw [EVERY,or_rows,exists_mem,EXISTS]
    rintro ⟨⟨hp,hs⟩, row,hm,hit⟩
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨q,hq,rfl⟩ := (MEM_mk_rows ..).mp h
      rw [pmatch_list_cons, pand_eq_PMatchSuccess] at hit
      exact Or.inl ((expand_thm.1 p q refs v ⟨hq,hp⟩).2 hit.1)
    · exact Or.inr (ih ⟨hs,exists_mem.mpr ⟨row,h,hit⟩⟩)

/- HOL4: match refs rows v <> NONE /\ exh_rows rows ==>
  match refs rows v <> SOME MatchFailure -/
theorem exh_rows_thm {refs : fmap Nat term} {rows : List (pat × Nat)} {v : term} :
    «match» refs rows v ≠ none ∧ exh_rows rows →
    «match» refs rows v ≠ some MatchFailure := by
  rintro ⟨hm,he⟩
  have ht := match_no_PTypeFailure rows hm
  have hit := exh_matrix_thm.1 (or_rows rows) refs [v] ⟨he, or_rows_ok rows ht⟩
  exact match_EXISTS rows ⟨hm,or_rows_hit rows ⟨ht, hit⟩⟩

end pattern_exh
