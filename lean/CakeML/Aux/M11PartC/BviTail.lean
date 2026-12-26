import CakeML.Compiler.Backend.BviTailrec
import CakeML.Aux.M11PartC.BviEval
import CakeML.Aux.M11PartC.BviLabels
import CakeML.Aux.PartA.Spt

open Classical
noncomputable section
namespace Aux.M11PartC.BviTail
open HOL bvi bvi_tailrec backend_common

theorem from_to (opr : assoc_op) : from_op (to_op opr) = opr := by
  cases opr <;> simp [from_op, to_op]

theorem to_from {op : closLang.op} (h : from_op op ≠ .Noop) : op = to_op (from_op op) := by
  unfold from_op at h ⊢
  split
  · assumption
  · split
    · assumption
    · split
      · assumption
      · rename_i h1 h2 h3
        simp [h1, h2, h3] at h

theorem scan_nil (ts : List v_ty) (loc : Nat) : scan_expr_list ts loc [] = [] := by
  rw [scan_expr_list]

theorem scan_cons (ts : List v_ty) (loc : Nat) (x : bvi.exp) (xs : List bvi.exp) :
    scan_expr_list ts loc (x::xs) =
      scan_expr_sing ts loc x :: scan_expr_list (scan_expr_sing ts loc x).1 loc xs := by
  rw [scan_expr_list]

theorem scan_one (ts : List v_ty) (loc : Nat) (x : bvi.exp) :
    scan_expr ts loc [x] = [scan_expr_sing ts loc x] := by
  rw [scan_expr, scan_cons, scan_nil]

theorem scan_len(loc : Nat) (xs : List bvi.exp) : ∀ ts, (scan_expr_list ts loc xs).length = xs.length := by
  induction xs with
  | nil => intro ts; rw [scan_nil]; rfl
  | cons x xs ih => intro ts; rw [scan_cons]; simp [ih]

/-- the context after a list of expressions -/
def ctxAfter (ts : List v_ty) (ys : List scan_result) : List v_ty :=
  match LAST1 ys with | some c => c.1 | none => ts

theorem ctx_nil (ts : List v_ty) : ctxAfter ts [] = ts := rfl

theorem ctx_cons (ts : List v_ty) (y : scan_result) (ys : List scan_result) :
    ctxAfter ts (y::ys) = ctxAfter y.1 ys := by
  induction ys generalizing ts y with
  | nil => rfl
  | cons z zs ih =>
    have h1 := ih ts z
    have h2 := ih y.1 z
    rw [h2, ← h1]
    rfl

theorem scan_Var (ts : List v_ty) (loc n : Nat) :
    scan_expr_sing ts loc (.Var n) = (ts, (ts[n]?).getD .Any, False, none) := by
  rw [scan_expr_sing]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl

theorem scan_Force (ts : List v_ty) (loc l n : Nat) :
    scan_expr_sing ts loc (.Force l n) = (ts, (ts[n]?).getD .Any, False, none) := by
  rw [scan_expr_sing]
  split
  · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl

def pickOp (a b : Option assoc_op) : Option assoc_op := match a with | none => b | some _ => a

def ifTy (ty1 ty2 : v_ty) : Option assoc_op → v_ty
  | none => decide_ty ty1 ty2
  | some opr => decide_ty ty1 (decide_ty ty2 (op_type opr))

theorem scan_If (ts : List v_ty) (loc : Nat) (a b c : bvi.exp) :
    scan_expr_sing ts loc (.If a b c) =
      let q1 := scan_expr_sing ts loc a
      let q2 := scan_expr_sing q1.1 loc b
      let q3 := scan_expr_sing q1.1 loc c
      (HOL.MAP2 decide_ty q2.1 q3.1, ifTy q2.2.1 q3.2.1 (pickOp q2.2.2.2 q3.2.2.2),
        q3.2.2.2.isSome = true, pickOp q2.2.2.2 q3.2.2.2) := by
  rw [scan_expr_sing]
  simp only
  rcases (scan_expr_sing (scan_expr_sing ts loc a).1 loc b).2.2.2 with _|_ <;>
    rcases (scan_expr_sing (scan_expr_sing ts loc a).1 loc c).2.2.2 with _|_ <;> rfl

theorem scan_Let (ts : List v_ty) (loc : Nat) (xs : List bvi.exp) (x : bvi.exp) :
    scan_expr_sing ts loc (.Let xs x) =
      let ys := scan_expr_list ts loc xs
      let q := scan_expr_sing (ys.map (fun q => q.2.1) ++ ctxAfter ts ys) loc x
      (q.1.drop ys.length, q.2.1, False, q.2.2.2) := by
  rw [scan_expr_sing]; rfl

theorem scan_Tick (ts : List v_ty) (loc : Nat) (x : bvi.exp) :
    scan_expr_sing ts loc (.Tick x) = scan_expr_sing ts loc x := by rw [scan_expr_sing]
theorem scan_Raise (ts : List v_ty) (loc : Nat) (x : bvi.exp) :
    scan_expr_sing ts loc (.Raise x) = (ts,.Any,False,none) := by rw [scan_expr_sing]
theorem scan_Call (ts : List v_ty) (loc t : Nat) (d xs h) :
    scan_expr_sing ts loc (.Call t d xs h) = (ts,.Any,False,none) := by rw [scan_expr_sing]
theorem scan_Return (ts : List v_ty) (loc : Nat) (xs) :
    scan_expr_sing ts loc (.Return xs) = (ts,.Any,False,none) := by rw [scan_expr_sing]
theorem scan_LetCall (ts : List v_ty) (loc r t d : Nat) (xs y) :
    scan_expr_sing ts loc (.LetCall r t d xs y) = (ts,.Any,False,none) := by rw [scan_expr_sing]

theorem scan_Op_check (ts : List v_ty) (loc : Nat) (op : closLang.op) (xs : List bvi.exp)
    (h1 : from_op op ≠ .Noop) (h2 : (check_op ts (from_op op) loc (.Op op xs)).isSome) :
    scan_expr_sing ts loc (.Op op xs) = (ts,op_type (from_op op),False,some (from_op op)) := by
  rw [scan_expr_sing]
  simp only
  cases h : from_op op <;> rw [h] at h1 h2
  · simp [h2]
  · simp [h2]
  · simp [h2]
  · exact absurd rfl h1

/-- the possible results of scanning an operation that is not of the recursive form -/
theorem scan_Op_other (ts : List v_ty) (loc : Nat) (op : closLang.op) (xs : List bvi.exp)
    (h2 : ¬(from_op op ≠ .Noop ∧ (check_op ts (from_op op) loc (.Op op xs)).isSome)) :
    scan_expr_sing ts loc (.Op op xs) = (ts,.Any,False,none) ∨
    (scan_expr_sing ts loc (.Op op xs) = (ts,.Int,False,none) ∧ is_const op) ∨
    (scan_expr_sing ts loc (.Op op xs) = (ts,.List,False,none) ∧ op = .BlockOp (.Cons 0) ∧ xs = []) ∨
    (∃ x y, xs = [x,y] ∧ arg_ty op = .Int ∧ from_op op = .Noop ∧ ¬is_const op ∧
      scan_expr_sing ts loc (.Op op xs) = (update_context .Int ts x y,.Any,False,none)) ∨
    (∃ x y, xs = [x,y] ∧ from_op op ≠ .Noop ∧ term_ok ts (op_type (from_op op)) (.Op op xs) ∧
      scan_expr_sing ts loc (.Op op xs) =
        (update_context (op_type (from_op op)) ts x y,op_type (from_op op),False,none)) := by
  have hb : ∀ q : bvi.exp × bvi.exp, get_bin_args (.Op op xs) = some q → xs = [q.1,q.2] := by
    intro q hq
    rcases xs with _|⟨a,_|⟨b,_|⟨c,xs⟩⟩⟩ <;> simp only [get_bin_args] at hq <;> cases hq
    rfl
  rw [scan_expr_sing]
  by_cases hn : from_op op = .Noop
  · rw [hn]
    simp only
    split
    · rename_i ha
      split
      · split
        · rename_i hc; exact Or.inr (Or.inl ⟨rfl, hc⟩)
        · exact Or.inl rfl
      · rename_i x y hq
        split
        · rename_i hc
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, hb _ hq, ha, trivial, hc, rfl⟩)))
        · exact Or.inl rfl
    · split
      · rename_i hc; exact Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))
      · exact Or.inl rfl
  · have hc : ¬ (check_op ts (from_op op) loc (.Op op xs)).isSome = true := fun hc => h2 ⟨hn, hc⟩
    cases h : from_op op <;> rw [h] at hn hc
    all_goals try exact absurd rfl hn
    all_goals
      simp only [hc, Bool.false_eq_true, if_false]
      split
      · rename_i ht
        split
        · exact Or.inl rfl
        · rename_i x y hq
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, hb _ hq, hn, ht, rfl⟩)))
      · exact Or.inl rfl

theorem opbin_iff (opr : assoc_op) (e a b : bvi.exp) :
    opbinargs opr e = some (a,b) ↔ opr ≠ .Noop ∧ e = .Op (to_op opr) [a,b] := by
  have hb : ∀ op xs, get_bin_args (.Op op xs) = some (a,b) ↔ xs = [a,b] := by
    intro op xs
    rcases xs with _|⟨x,_|⟨y,_|⟨c,xs⟩⟩⟩ <;> simp [get_bin_args]
  rw [opbinargs]
  cases e with
  | Op op xs =>
    cases opr <;> simp only [op_eq, to_op]
    all_goals (split <;> simp_all)
  | _ => cases opr <;> simp [op_eq, get_bin_args]

theorem is_rec_iff (loc : Nat) (x : bvi.exp) :
    is_rec loc x ↔ ∃ t args, x = .Call t (some loc) args none := by
  cases x with
  | Call t d xs h => cases d <;> cases h <;> simp [is_rec, eq_comm]
  | _ => simp [is_rec]

theorem term_ok_not_rec (ts : List v_ty) (ty : v_ty) (loc : Nat) (x : bvi.exp) (h : is_rec loc x) :
    ¬ term_ok ts ty x := by
  obtain ⟨t, args, rfl⟩ := (is_rec_iff _ _).1 h
  cases ty <;> simp [term_ok, term_ok_int, term_ok_any]

theorem check_some {ts : List v_ty} {opr : assoc_op} {loc : Nat} {e e2 : bvi.exp}
    (h : check_op ts opr loc e = some e2) : opr ≠ .Noop ∧ ∃ x y, is_rec loc x ∧ term_ok ts (op_type opr) y ∧
      e2 = .Op (to_op opr) [y,x] ∧ (e = .Op (to_op opr) [x,y] ∧ opr ≠ .Append ∨ e = .Op (to_op opr) [y,x]) := by
  rw [check_op] at h
  split at h
  · cases h
  · rename_i y x hq
    split at h
    · rename_i hc
      obtain ⟨hn, hs⟩ := (opbin_iff _ _ _ _).1 hq
      cases h
      refine ⟨hn, x, y, hc.1, hc.2, rfl, ?_⟩
      have key : ∀ e : bvi.exp, opr ≠ .Append →
          (match opbinargs opr e with
            | none => e | some (l,r) => if is_rec loc l then apply_op opr r l else e) = .Op (to_op opr) [y,x] →
          (e = .Op (to_op opr) [x,y] ∧ opr ≠ .Append ∨ e = .Op (to_op opr) [y,x]) := by
        intro e ha he
        split at he
        · exact Or.inr he
        · rename_i l r hlr
          split at he
          · simp only [apply_op, bvi.exp.Op.injEq, List.cons.injEq, and_true, true_and] at he
            obtain ⟨rfl, rfl⟩ := he
            exact Or.inl ⟨((opbin_iff _ _ _ _).1 hlr).2, ha⟩
          · exact Or.inr he
      cases opr with
      | Append => rw [try_swap] at hs; exact Or.inr hs
      | Noop => exact absurd rfl hn
      | Plus =>
        rw [try_swap] at hs
        · exact key e (by simp) hs
        · simp
      | Times =>
        rw [try_swap] at hs
        · exact key e (by simp) hs
        · simp
    · cases h

theorem check_not_Op (ts : List v_ty) (opr : assoc_op) (loc : Nat) (e : bvi.exp)
    (h : ∀ op xs, e ≠ .Op op xs) : check_op ts opr loc e = none := by
  cases hc : check_op ts opr loc e with
  | none => rfl
  | some e2 =>
    obtain ⟨_, x, y, _, _, _, h1 | h1⟩ := check_some hc
    · exact absurd h1.1 (h _ _)
    · exact absurd h1 (h _ _)

theorem check_from {ts : List v_ty} {opr : assoc_op} {loc : Nat} {op : closLang.op} {xs : List bvi.exp}
    (h : (check_op ts opr loc (.Op op xs)).isSome) : opr ≠ .Noop ∧ op = to_op opr ∧ from_op op = opr := by
  obtain ⟨e2, he⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hn, x, y, _, _, _, h1 | h1⟩ := check_some he
  · have := h1.1; cases this; exact ⟨hn, rfl, from_to _⟩
  · cases h1; exact ⟨hn, rfl, from_to _⟩

/-! rewrite -/

theorem rw_Var (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (k : Nat) :
    rewrite loc n op acc ts (.Var k) = (False,.Var k) := by rw [rewrite]
theorem rw_Force (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (l k : Nat) :
    rewrite loc n op acc ts (.Force l k) = (False,.Force l k) := by rw [rewrite]
theorem rw_Tick (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (x : bvi.exp) :
    rewrite loc n op acc ts (.Tick x) =
      ((rewrite loc n op acc ts x).1,.Tick (rewrite loc n op acc ts x).2) := by rw [rewrite]
theorem rw_If (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (a b c : bvi.exp) :
    rewrite loc n op acc ts (.If a b c) =
      let t1 := (scan_expr_sing ts loc a).1
      let q2 := rewrite loc n op acc t1 b
      let q3 := rewrite loc n op acc t1 c
      (q2.1 ∨ q3.1, .If a (if q2.1 then q2.2 else apply_op op (.Var acc) b)
        (if q3.1 then q3.2 else apply_op op (.Var acc) c)) := by rw [rewrite]
theorem rw_Let (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (xs : List bvi.exp) (x : bvi.exp) :
    rewrite loc n op acc ts (.Let xs x) =
      let ys := scan_expr_list ts loc xs
      let q := rewrite loc n op (acc + xs.length) (ys.map (fun q => q.2.1) ++ ctxAfter ts ys) x
      (q.1,.Let xs q.2) := by
  rw [rewrite]
  simp only [scan_expr, ctxAfter]
  cases LAST1 (scan_expr_list ts loc xs) <;> rfl

theorem rw_dflt (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (e : bvi.exp)
    (h : (∃ x, e = .Raise x) ∨ (∃ t d xs h, e = .Call t d xs h) ∨ (∃ r t d xs y, e = .LetCall r t d xs y) ∨
      (∃ xs, e = .Return xs)) :
    rewrite loc n op acc ts e = (False,apply_op op (.Var acc) e) := by
  rcases h with ⟨x, rfl⟩ | ⟨t, d, xs, h, rfl⟩ | ⟨r, t, d, xs, y, rfl⟩ | ⟨xs, rfl⟩ <;>
    rw [rewrite, check_not_Op _ _ _ _ (by simp)] <;> simp

theorem rw_Op_none (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (o : closLang.op) (xs : List bvi.exp)
    (h : ¬ (check_op ts op loc (.Op o xs)).isSome) :
    rewrite loc n op acc ts (.Op o xs) = (False,apply_op op (.Var acc) (.Op o xs)) := by
  have : check_op ts op loc (.Op o xs) = none := by simpa using h
  rw [rewrite, this] <;> simp

theorem rw_Op_some (loc n : Nat) (op : assoc_op) (acc : Nat) (ts : List v_ty) (o : closLang.op) (xs : List bvi.exp)
    (h : (check_op ts op loc (.Op o xs)).isSome) :
    op ≠ .Noop ∧ o = to_op op ∧ ∃ t args y, term_ok ts (op_type op) y ∧
      (xs = [.Call t (some loc) args none,y] ∧ op ≠ .Append ∨ xs = [y,.Call t (some loc) args none]) ∧
      rewrite loc n op acc ts (.Op o xs) =
        (True,.Call t (some n) (args ++ [apply_op op (.Var acc) y]) none) := by
  obtain ⟨e2, he⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hn, x, y, hx, hy, rfl, h1⟩ := check_some he
  obtain ⟨t, args, rfl⟩ := (is_rec_iff _ _).1 hx
  refine ⟨hn, (check_from h).2.1, t, args, y, hy, ?_, ?_⟩
  · rcases h1 with ⟨h1, h2⟩ | h1
    · cases h1; exact Or.inl ⟨rfl, h2⟩
    · cases h1; exact Or.inr rfl
  · have : opbinargs op (.Op (to_op op) [y,.Call t (some loc) args none]) =
        some (y,.Call t (some loc) args none) := (opbin_iff _ _ _ _).2 ⟨hn, rfl⟩
    rw [rewrite, he] <;> simp [this, args_from, push_call]

/-! facts on `scan_expr_sing` -/

theorem try_len (ty : v_ty) (i : Option Nat) (ts : List v_ty) : (try_update ty i ts).length = ts.length := by
  cases i with
  | none => rfl
  | some n =>
    simp only [try_update]
    split
    · split
      · simp; omega
      · rfl
    · rfl

theorem upd_len (ty : v_ty) (ts : List v_ty) (x y : bvi.exp) : (update_context ty ts x y).length = ts.length := by
  rw [update_context, try_len, try_len]

theorem map2_len {α β γ : Type} (f : α → β → γ) : ∀ (a : List α) (b : List β), a.length = b.length →
    (HOL.MAP2 f a b).length = a.length
  | [], [], _ => rfl
  | a::as, b::bs, h => by
    simp only [HOL.MAP2, List.length_cons]; rw [map2_len f as bs (by simpa using h)]

theorem scan_inv (loc : Nat) :
    (∀ x ts, (scan_expr_sing ts loc x).1.length = ts.length ∧
      ∀ op, (scan_expr_sing ts loc x).2.2.2 = some op →
        op ≠ .Noop ∧ ((scan_expr_sing ts loc x).2.1 ≠ .Any → op_type op = (scan_expr_sing ts loc x).2.1)) ∧
    (∀ xs ts, (ctxAfter ts (scan_expr_list ts loc xs)).length = ts.length ∧
      ∀ q ∈ scan_expr_list ts loc xs, q.1.length = ts.length ∧
        ∀ op, q.2.2.2 = some op → op ≠ .Noop ∧ (q.2.1 ≠ .Any → op_type op = q.2.1)) := by
  apply bvi_ind _ _ (fun _ => True)
  · intro n ts; rw [scan_Var]; simp
  · intro a b c ha hb hc ts
    rw [scan_If]
    simp only
    have h1 := ha ts
    have h2 := hb (scan_expr_sing ts loc a).1
    have h3 := hc (scan_expr_sing ts loc a).1
    refine ⟨by rw [map2_len _ _ _ (by rw [h2.1, h3.1]), h2.1, h1.1], ?_⟩
    intro op hop
    rw [hop]
    refine ⟨?_, ?_⟩
    · unfold pickOp at hop
      split at hop
      · exact (h3.2 op hop).1
      · exact (h2.2 op hop).1
    · simp only [ifTy]
      intro h
      revert h
      cases (scan_expr_sing (scan_expr_sing ts loc a).1 loc b).2.1 <;>
        cases (scan_expr_sing (scan_expr_sing ts loc a).1 loc c).2.1 <;> cases op_type op <;> simp [decide_ty]
  · intro xs x hxs hx ts
    rw [scan_Let]
    simp only
    have h1 := hxs ts
    have h2 := hx ((scan_expr_list ts loc xs).map (fun q => q.2.1) ++ ctxAfter ts (scan_expr_list ts loc xs))
    refine ⟨?_, h2.2⟩
    rw [List.length_drop, h2.1, List.length_append, h1.1, List.length_map]; omega
  · intro x _ ts; rw [scan_Raise]; simp
  · intro x hx ts; rw [scan_Tick]; exact hx ts
  · intro t d xs h _ _ ts; rw [scan_Call]; simp
  · intro l n ts; rw [scan_Force]; simp
  · intro op xs _ ts
    by_cases h : from_op op ≠ .Noop ∧ (check_op ts (from_op op) loc (.Op op xs)).isSome
    · rw [scan_Op_check ts loc op xs h.1 h.2]
      refine ⟨rfl, ?_⟩
      intro op1 h1; cases h1
      exact ⟨h.1, fun _ => rfl⟩
    · rcases scan_Op_other ts loc op xs h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, y, _, _, _, _, h1⟩ | ⟨x, y, _, _, _, h1⟩ <;>
        rw [h1] <;> simp [upd_len]
  · intro r t d xs y _ _ ts; rw [scan_LetCall]; simp
  · intro xs _ ts; rw [scan_Return]; simp
  · intro ts; rw [scan_nil]; simp [ctx_nil]
  · intro x xs hx hxs ts
    rw [scan_cons, ctx_cons]
    have h1 := hx ts
    have h2 := hxs (scan_expr_sing ts loc x).1
    refine ⟨by rw [h2.1, h1.1], ?_⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1
    · have := h2.2 q hq
      rw [h1.1] at this
      exact this
  · trivial
  · intros; trivial

/-- `rewrite` succeeds exactly when the scan finds the operation -/
theorem rewrite_scan (loc n : Nat) (op : assoc_op) : ∀ x acc ts,
    ((scan_expr_sing ts loc x).2.2.2 = none → ¬(rewrite loc n op acc ts x).1) ∧
    ((scan_expr_sing ts loc x).2.2.2 = some op → (rewrite loc n op acc ts x).1) := by
  refine (bvi_ind (fun x => ∀ acc ts,
    ((scan_expr_sing ts loc x).2.2.2 = none → ¬(rewrite loc n op acc ts x).1) ∧
    ((scan_expr_sing ts loc x).2.2.2 = some op → (rewrite loc n op acc ts x).1))
    (fun _ => True) (fun _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro k acc ts; rw [scan_Var, rw_Var]; simp
  · intro a b c _ hb hc acc ts
    rw [scan_If, rw_If]
    simp only
    have h2 := hb acc (scan_expr_sing ts loc a).1
    have h3 := hc acc (scan_expr_sing ts loc a).1
    rcases h4 : (scan_expr_sing (scan_expr_sing ts loc a).1 loc b).2.2.2 with _|o1
    · simp only [pickOp]
      exact ⟨fun h => by simp [h2.1 h4, h3.1 h], fun h => Or.inr (h3.2 h)⟩
    · simp only [pickOp]
      exact ⟨fun h => (by cases h), fun h => Or.inl (h2.2 (by rw [h4, h]))⟩
  · intro xs x _ hx acc ts
    rw [scan_Let, rw_Let]
    exact hx _ _
  · intro x _ acc ts; rw [scan_Raise, rw_dflt _ _ _ _ _ _ (Or.inl ⟨x, rfl⟩)]; simp
  · intro x hx acc ts; rw [scan_Tick, rw_Tick]; exact hx _ _
  · intro t d xs h _ _ acc ts; rw [scan_Call, rw_dflt _ _ _ _ _ _ (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))]; simp
  · intro l k acc ts; rw [scan_Force, rw_Force]; simp
  · intro o xs _ acc ts
    by_cases h : from_op o ≠ .Noop ∧ (check_op ts (from_op o) loc (.Op o xs)).isSome
    · rw [scan_Op_check ts loc o xs h.1 h.2]
      refine ⟨fun h => (by cases h), ?_⟩
      intro h1
      simp only [Option.some.injEq] at h1
      rw [h1] at h
      obtain ⟨_, _, _, _, _, _, _, h3⟩ := rw_Op_some loc n op acc ts o xs h.2
      rw [h3]; trivial
    · have h1 : (scan_expr_sing ts loc (.Op o xs)).2.2.2 = none := by
        rcases scan_Op_other ts loc o xs h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, y, _, _, _, _, h1⟩ | ⟨x, y, _, _, _, h1⟩ <;>
          rw [h1]
      rw [h1]
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      have h2 : ¬ (check_op ts op loc (.Op o xs)).isSome := by
        intro h2
        obtain ⟨h3, h4, h5⟩ := check_from h2
        exact h (by rw [h5]; exact ⟨h3, h2⟩)
      rw [rw_Op_none _ _ _ _ _ _ _ h2]; simp
  · intro r t d xs y _ _ acc ts
    rw [scan_LetCall, rw_dflt _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))]; simp
  · intro xs _ acc ts; rw [scan_Return, rw_dflt _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))]; simp
  all_goals intros; trivial

end Aux.M11PartC.BviTail
