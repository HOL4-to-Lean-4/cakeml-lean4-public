import CakeML.Aux.M11PartC.BviTail

/-! Typed values: `try_update`, `v_to_list`, the operations of the accumulator, `term_ok` -/

open Classical
noncomputable section
namespace Aux.M11PartC.BviTail
open HOL bvi bvi_tailrec backend_common
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open Aux.M11PartC.BviEv
local notation "evaluate" => bviSem.evaluate

variable {κ φ : Type}

theorem try_get (ty : v_ty) (m n : Nat) (ts : List v_ty) (h : n < ts.length) :
    (try_update ty (some m) ts)[n]? = if n = m ∧ ts[n]? = some .Any then some ty else ts[n]? := by
  simp only [try_update]
  split
  · rename_i hm
    split
    · rename_i ha
      have h1 : ts.take m ++ [ty] ++ ts.drop (m+1) = ts.set m ty := by
        rw [List.set_eq_take_append_cons_drop, if_pos hm]; simp
      rw [h1, List.getElem?_set]
      by_cases hnm : m = n
      · subst hnm; simp [hm, ha]
      · rw [if_neg hnm, if_neg (fun h => hnm h.1.symm)]
    · rename_i ha
      rw [if_neg]
      rintro ⟨rfl, h2⟩
      rw [List.getElem?_eq_getElem h, Option.some.injEq] at h2
      exact ha h2
  · rename_i hm
    rw [if_neg]
    rintro ⟨rfl, _⟩
    exact hm h

theorem vtl_nil (t : Nat) : bvlSem.v_to_list (.Block t []) = if t = nil_tag then some [] else none := by
  rw [bvlSem.v_to_list]
theorem vtl_cons (t : Nat) (h bt : bvlSem.v) : bvlSem.v_to_list (.Block t [h,bt]) =
    if t = cons_tag then (match bvlSem.v_to_list bt with | some t => some (h :: t) | none => none) else none := by
  rw [bvlSem.v_to_list]; rfl

theorem shape_int {ts : List v_ty} {e : bvi.exp} (h : term_ok_int ts e) :
    (∃ n, e = .Var n) ∨ ∃ op xs, e = .Op op xs := by
  cases e <;> simp [term_ok_int] at h ⊢

theorem shape_any {ts : List v_ty} {l : Prop} {e : bvi.exp} (h : term_ok_any ts l e) :
    (∃ n, e = .Var n) ∨ ∃ op xs, e = .Op op xs := by
  cases e <;> simp [term_ok_any] at h ⊢

/-- induction for statements that only concern variables and operations -/
theorem vo_ind (P : bvi.exp → Prop) (hv : ∀ n, P (.Var n)) (ho : ∀ op xs, (∀ x ∈ xs, P x) → P (.Op op xs))
    (hx : ∀ e, ¬((∃ n, e = .Var n) ∨ ∃ op xs, e = .Op op xs) → P e) : ∀ e, P e := by
  refine (bvi_ind P (fun xs => ∀ x ∈ xs, P x) (fun _ => True) hv ?_ ?_ ?_ ?_ ?_ ?_ ho ?_ ?_ ?_ ?_ ?_ ?_).1
  case refine_10 =>
    intro x xs hx hxs e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hx
    · exact hxs e he
  case refine_9 => simp
  all_goals (intros; first | trivial | exact hx _ (by simp))

theorem ltv_vtl (xs : List bvlSem.v) : bvlSem.v_to_list (bvlSem.list_to_v xs) = some xs := by
  induction xs with
  | nil => rw [bvlSem.list_to_v, vtl_nil, if_pos rfl]
  | cons x xs ih => rw [bvlSem.list_to_v, vtl_cons, if_pos rfl, ih]

theorem list_to_v_imp : ∀ (xs : List bvlSem.v) (x : bvlSem.v), bvlSem.v_to_list x = some xs →
    bvlSem.list_to_v xs = x := by
  intro xs
  induction xs with
  | nil =>
    intro x h
    unfold bvlSem.v_to_list at h
    split at h
    · split at h
      · rename_i ht; rw [bvlSem.list_to_v, ht]
      · cases h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  | cons y ys ih =>
    intro x h
    unfold bvlSem.v_to_list at h
    split at h
    · split at h <;> cases h
    · split at h
      · rename_i ht
        split at h
        · rename_i zs hz
          cases h
          rw [bvlSem.list_to_v, ih _ hz, ht]
        · cases h
      · cases h
    · cases h

/-! the operations -/

theorem bvbv (s : bviSem.state κ φ) : bviSem.bvl_to_bvi (bviSem.bvi_to_bvl s) s = s := rfl

theorem int_app (i : closLang.int_op) (hc : ∀ k, i ≠ .Const k) (hs : ∀ o, i ≠ .Smallnum o)
    (hn : ∀ b, i ≠ .IsSmallnum b) (vs : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.do_app (.IntOp i) vs s =
      match bvlSem.do_int_app i vs with
      | some r => Rval (r,s) | none => Rerr (Rabort Rtype_error) := by
  have h1 : bviSem.do_app_aux (.IntOp i) vs s = some none := by
    cases i <;> first | rfl | exact absurd rfl (hc _) | exact absurd rfl (hs _) | exact absurd rfl (hn _)
  have h2 : bvlSem.do_app (.IntOp i) vs (bviSem.bvi_to_bvl s) =
      match bvlSem.do_int_app i vs with
      | some r => Rval (r,bviSem.bvi_to_bvl s) | none => Rerr (Rabort Rtype_error) := by
    cases i <;> first | rfl | exact absurd rfl (hs _)
  rw [bviSem.do_app, if_neg (by simp), h1]
  simp only [h2]
  cases bvlSem.do_int_app i vs <;> rfl

theorem append_app (x y : bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.do_app (.BlockOp .ListAppend) [x,y] s =
      match bvlSem.v_to_list x, bvlSem.v_to_list y with
      | some xs, some ys => Rval (bvlSem.list_to_v (xs ++ ys),s) | _, _ => Rerr (Rabort Rtype_error) := by
  rw [bviSem.do_app, if_neg (by simp)]
  simp only [bviSem.do_app_aux, bvlSem.do_app]
  cases bvlSem.v_to_list x <;> cases bvlSem.v_to_list y <;> rfl

theorem cons_app (tag : Nat) (xs : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.do_app (.BlockOp (.Cons tag)) xs s = Rval (.Block tag xs,s) := by
  rw [bviSem.do_app, if_neg (by simp)]
  rfl

/-- a value of a type -/
def tyOk (t : v_ty) (v : bvlSem.v) : Prop :=
  (t = .Int → ∃ k, v = .Number k) ∧ (t = .List → ∃ ys, bvlSem.v_to_list v = some ys)

/-- the values of an environment have the given types -/
def tyR (env : List bvlSem.v) (ts : List v_ty) : Prop :=
  env.length = ts.length ∧ ∀ (i : Nat) v t, env[i]? = some v → ts[i]? = some t → tyOk t v

theorem tyR_iff (env : List bvlSem.v) (ts : List v_ty) :
    HOL.LIST_REL (fun v t => (t = .Int → ∃ k, v = .Number k) ∧
      (t = .List → ∃ ys, bvlSem.v_to_list v = some ys)) env ts ↔ tyR env ts := by
  rw [_root_.Aux.LIST_REL_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro i v t hv ht
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hv
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    exact h2 i hi
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro i hi
    exact h2 i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (h1 ▸ hi))

theorem tyOk_Any (v : bvlSem.v) : tyOk .Any v := ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem arith_val (op : closLang.op) (h : is_arith op) (a b : Int) :
    ∃ k, ∀ s : bviSem.state κ φ, bviSem.do_app op [.Number a,.Number b] s = Rval (.Number k,s) := by
  unfold is_arith at h
  split at h
  · exact ⟨_, fun s => int_app .Add (by simp) (by simp) (by simp) _ s⟩
  · exact ⟨_, fun s => int_app .Sub (by simp) (by simp) (by simp) _ s⟩
  · exact ⟨_, fun s => int_app .Mult (by simp) (by simp) (by simp) _ s⟩
  · cases h

theorem rel_val (op : closLang.op) (h : is_rel op) (a b : Int) :
    ∃ v, ∀ s : bviSem.state κ φ, bviSem.do_app op [.Number a,.Number b] s = Rval (v,s) := by
  unfold is_rel at h
  split at h
  · exact ⟨_, fun s => int_app .Less (by simp) (by simp) (by simp) _ s⟩
  · exact ⟨_, fun s => int_app .LessEq (by simp) (by simp) (by simp) _ s⟩
  · exact ⟨_, fun s => int_app .Greater (by simp) (by simp) (by simp) _ s⟩
  · exact ⟨_, fun s => int_app .GreaterEq (by simp) (by simp) (by simp) _ s⟩
  · cases h

theorem const_val (op : closLang.op) (h : is_const op) (env : List bvlSem.v) :
    ∃ k, ∀ s : bviSem.state κ φ, evaluate ([.Op op []],env,s) = (Rval [.Number k],s) := by
  unfold is_const at h
  split at h
  · exact ⟨_, fun s => ev_Const _ h env s⟩
  · cases h

theorem ev_bin (op : closLang.op) (x y : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Op op [x,y]],env,s) =
      match evaluate ([x],env,s) with
      | (.Rval vs,s1) =>
        (match evaluate ([y],env,s1) with
          | (.Rval ws,s2) =>
            (match bviSem.do_app op [HD ws,HD vs] s2 with
              | .Rerr err => (Rerr err,s2) | .Rval (x,s) => (Rval [x],s))
          | (.Rerr e,s2) => (Rerr e,s2))
      | (.Rerr e,s1) => (Rerr e,s1) := by
  rw [ev_Op, ev_cons2]
  rcases evaluate ([x],env,s) with ⟨vs|_,s1⟩ <;> simp only
  rcases h : evaluate ([y],env,s1) with ⟨ws|_,s2⟩ <;> simp only
  obtain ⟨w, rfl⟩ := ev_one h
  rfl

theorem bin_val (op : closLang.op) (x y : bvi.exp) (env : List bvlSem.v) (a b : bvlSem.v)
    (hx : ∀ s : bviSem.state κ φ, evaluate ([x],env,s) = (Rval [a],s))
    (hy : ∀ s : bviSem.state κ φ, evaluate ([y],env,s) = (Rval [b],s)) (s : bviSem.state κ φ) :
    evaluate ([.Op op [x,y]],env,s) =
      match bviSem.do_app op [b,a] s with
      | .Rerr err => (Rerr err,s) | .Rval (x,s) => (Rval [x],s) := by
  rw [ev_bin, hx]; simp only; rw [hy]; rfl

/-- a well formed term of type int gives a number and does not read the state -/
theorem int_val : ∀ e : bvi.exp, ∀ ts env, term_ok_int ts e → tyR env ts →
    ∃ k, ∀ s : bviSem.state κ φ, evaluate ([e],env,s) = (Rval [.Number k],s) := by
  apply vo_ind
  case hx => intro e he ts env h _; exact absurd (shape_int h) he
  case hv =>
    intro n ts env h ht
    simp only [term_ok_int] at h
    have hn : n < env.length := by rw [ht.1]; exact h.1
    obtain ⟨k, hk⟩ := (ht.2 n _ _ (List.getElem?_eq_getElem hn) h.2).1 rfl
    refine ⟨k, fun s => ?_⟩
    rw [ev_Var, List.getElem?_eq_getElem hn, hk]
  case ho =>
    intro op xs hxs ts env h ht
    rcases xs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩ <;> simp only [term_ok_int] at h
    · exact const_val op h env
    · obtain ⟨a, ha⟩ := hxs x (by simp) ts env h.2.1 ht
      obtain ⟨b, hb⟩ := hxs y (by simp) ts env h.2.2 ht
      obtain ⟨k, hk⟩ := arith_val (κ := κ) (φ := φ) op h.1 b a
      exact ⟨k, fun s => by rw [bin_val op x y env _ _ ha hb, hk]⟩

/-- a well formed term gives a value and does not read the state -/
theorem any_val : ∀ e : bvi.exp, ∀ ts env (l : Prop), term_ok_any ts l e → tyR env ts →
    ∃ v, (∀ s : bviSem.state κ φ, evaluate ([e],env,s) = (Rval [v],s)) ∧
      (l → ∃ ys, bvlSem.v_to_list v = some ys) := by
  apply vo_ind
  case hx => intro e he ts env l h _; exact absurd (shape_any h) he
  case hv =>
    intro n ts env l h ht
    simp only [term_ok_any] at h
    have hn : n < env.length := by
      rw [ht.1]; split at h
      · exact h
      · exact h.1
    refine ⟨env[n], fun s => ?_, ?_⟩
    · rw [ev_Var, List.getElem?_eq_getElem hn]
    · intro hl
      rw [if_neg (not_not_intro hl)] at h
      exact (ht.2 n _ _ (List.getElem?_eq_getElem hn) h.2).2 rfl
  case ho =>
    intro op xs hxs ts env l h ht
    rcases xs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩ <;> simp only [term_ok_any] at h
    · split at h
      · subst h
        refine ⟨.Block 0 [], fun s => ?_, fun _ => ⟨[], by rw [vtl_nil]; rfl⟩⟩
        rw [ev_Op, ev_nil]; simp only [List.reverse_nil, cons_app]
      · rename_i hl
        obtain ⟨k, hk⟩ := const_val (κ := κ) (φ := φ) op h env
        exact ⟨_, hk, fun h => absurd h hl⟩
    · split at h
      · rename_i ho
        subst ho
        obtain ⟨a, ha, ha2⟩ := hxs x (by simp) ts env True h.1 ht
        obtain ⟨b, hb, hb2⟩ := hxs y (by simp) ts env True h.2 ht
        obtain ⟨as, ha2⟩ := ha2 trivial
        obtain ⟨bs, hb2⟩ := hb2 trivial
        refine ⟨_, fun s => ?_, fun _ => ⟨_, ltv_vtl (bs ++ as)⟩⟩
        rw [bin_val _ x y env _ _ ha hb, append_app, ha2, hb2]
      · split at h
        · rename_i hc
          obtain ⟨a, ha⟩ := int_val (κ := κ) (φ := φ) x ts env h.1 ht
          obtain ⟨b, hb⟩ := int_val (κ := κ) (φ := φ) y ts env h.2 ht
          obtain ⟨k, hk⟩ := arith_val (κ := κ) (φ := φ) op hc.2 b a
          exact ⟨_, fun s => by rw [bin_val op x y env _ _ ha hb, hk], fun h => absurd h hc.1⟩
        · split at h
          · rename_i hc
            obtain ⟨a, ha⟩ := int_val (κ := κ) (φ := φ) x ts env h.1 ht
            obtain ⟨b, hb⟩ := int_val (κ := κ) (φ := φ) y ts env h.2 ht
            obtain ⟨k, hk⟩ := rel_val (κ := κ) (φ := φ) op hc.2 b a
            exact ⟨_, fun s => by rw [bin_val op x y env _ _ ha hb, hk], fun h => absurd h hc.1⟩
          · split at h
            · rename_i ho
              subst ho
              obtain ⟨a, ha, ha2⟩ := hxs x (by simp) ts env True h.1 ht
              obtain ⟨b, hb, _⟩ := hxs y (by simp) ts env False h.2 ht
              obtain ⟨as, ha2⟩ := ha2 trivial
              refine ⟨.Block 0 [b,a], fun s => ?_, fun _ => ⟨b :: as, ?_⟩⟩
              · rw [bin_val _ x y env _ _ ha hb, cons_app]
              · rw [vtl_cons, ha2, if_pos (show 0 = cons_tag from rfl)]
            · cases h

theorem ok_val (e : bvi.exp) (ts env) (ty : v_ty) (h : term_ok ts ty e) (ht : tyR env ts) :
    ∃ v, (∀ s : bviSem.state κ φ, evaluate ([e],env,s) = (Rval [v],s)) ∧ tyOk ty v := by
  cases ty with
  | Int =>
    obtain ⟨k, hk⟩ := int_val (κ := κ) (φ := φ) e ts env h ht
    exact ⟨_, hk, fun _ => ⟨k, rfl⟩, fun h => by cases h⟩
  | List =>
    obtain ⟨v, hk, hv⟩ := any_val (κ := κ) (φ := φ) e ts env True h ht
    exact ⟨_, hk, fun h => (by cases h), fun _ => hv trivial⟩
  | Any =>
    obtain ⟨v, hk, hv⟩ := any_val (κ := κ) (φ := φ) e ts env False h ht
    exact ⟨_, hk, tyOk_Any _⟩

/-! extension of the context -/

theorem get_ext (ts extra : List v_ty) (i : Nat) (t : v_ty) (h : ts[i]? = some t) : (ts ++ extra)[i]? = some t := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem?_append_left hi, h]

theorem int_ext (ts extra : List v_ty) : ∀ e : bvi.exp, term_ok_int ts e → term_ok_int (ts ++ extra) e := by
  apply vo_ind
  case hx => intro e he h; exact absurd (shape_int h) he
  case hv =>
    intro n h
    simp only [term_ok_int] at h ⊢
    exact ⟨by rw [List.length_append]; omega, get_ext _ _ _ _ h.2⟩
  case ho =>
    intro op xs hxs h
    rcases xs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩ <;> simp only [term_ok_int] at h ⊢
    · exact h
    · exact ⟨h.1, hxs x (by simp) h.2.1, hxs y (by simp) h.2.2⟩

theorem any_ext (ts extra : List v_ty) : ∀ e : bvi.exp, ∀ l, term_ok_any ts l e → term_ok_any (ts ++ extra) l e := by
  apply vo_ind
  case hx => intro e he l h; exact absurd (shape_any h) he
  case hv =>
    intro n l h
    simp only [term_ok_any] at h ⊢
    split at h
    · rename_i hl; rw [if_pos hl, List.length_append]; omega
    · rename_i hl; rw [if_neg hl, List.length_append]; exact ⟨by omega, get_ext _ _ _ _ h.2⟩
  case ho =>
    intro op xs hxs l h
    rcases xs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩ <;> simp only [term_ok_any] at h ⊢
    · exact h
    · split
      · rename_i ho; rw [if_pos ho] at h
        exact ⟨hxs x (by simp) _ h.1, hxs y (by simp) _ h.2⟩
      · rename_i ho; rw [if_neg ho] at h
        split
        · rename_i ho; rw [if_pos ho] at h
          exact ⟨int_ext _ _ _ h.1, int_ext _ _ _ h.2⟩
        · rename_i ho; rw [if_neg ho] at h
          split
          · rename_i ho; rw [if_pos ho] at h
            exact ⟨int_ext _ _ _ h.1, int_ext _ _ _ h.2⟩
          · rename_i ho; rw [if_neg ho] at h
            split
            · rename_i ho; rw [if_pos ho] at h
              exact ⟨hxs x (by simp) _ h.1, hxs y (by simp) _ h.2⟩
            · rename_i ho; rw [if_neg ho] at h; exact h

theorem ok_ext (ts extra : List v_ty) (ty : v_ty) (e : bvi.exp) (h : term_ok ts ty e) :
    term_ok (ts ++ extra) ty e := by
  cases ty with
  | Int => exact int_ext _ _ _ h
  | List => exact any_ext _ _ _ _ h
  | Any => exact any_ext _ _ _ _ h

end Aux.M11PartC.BviTail
