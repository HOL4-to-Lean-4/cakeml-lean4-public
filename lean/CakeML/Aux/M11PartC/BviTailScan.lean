import CakeML.Aux.M11PartC.BviTailTy

/-! `scan_expr_sing` computes correct types -/

open Classical
noncomputable section
namespace Aux.M11PartC.BviTail
open HOL bvi bvi_tailrec backend_common
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open Aux.M11PartC.BviEv
local notation "evaluate" => bviSem.evaluate

variable {κ φ : Type}

/-! inversion of the operations -/

theorem int_inv (i : closLang.int_op) (hc : ∀ k, i ≠ .Const k) (hs : ∀ o, i ≠ .Smallnum o)
    (hn : ∀ b, i ≠ .IsSmallnum b) (vs : List bvlSem.v) (s t : bviSem.state κ φ) (r : bvlSem.v)
    (h : bviSem.do_app (.IntOp i) vs s = Rval (r,t)) :
    t = s ∧ bvlSem.do_int_app i vs = some r ∧ ∀ v ∈ vs, ∃ k, v = .Number k := by
  rw [int_app i hc hs hn] at h
  split at h
  · rename_i r2 hr
    cases h
    refine ⟨rfl, hr, ?_⟩
    unfold bvlSem.do_int_app at hr
    split at hr
    · exact absurd rfl (hc _)
    all_goals first | (cases hr; done) | exact absurd rfl (hs _) | (intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact ⟨_, rfl⟩)
  · cases h

theorem num_ok (k : Int) : tyOk .Int (.Number k) := ⟨fun _ => ⟨k, rfl⟩, fun h => (by cases h)⟩

theorem op_inv (opr : assoc_op) (vs : List bvlSem.v) (s t : bviSem.state κ φ) (r : bvlSem.v)
    (h : bviSem.do_app (to_op opr) vs s = Rval (r,t)) :
    t = s ∧ tyOk (op_type opr) r ∧ ∀ v ∈ vs, tyOk (op_type opr) v := by
  cases opr with
  | Plus =>
    obtain ⟨h1, h2, h3⟩ := int_inv .Add (by simp) (by simp) (by simp) vs s t r h
    refine ⟨h1, ?_, fun v hv => ?_⟩
    · unfold bvlSem.do_int_app at h2; split at h2 <;> first | contradiction | (cases h2; exact num_ok _)
    · obtain ⟨k, rfl⟩ := h3 v hv; exact num_ok k
  | Times =>
    obtain ⟨h1, h2, h3⟩ := int_inv .Mult (by simp) (by simp) (by simp) vs s t r h
    refine ⟨h1, ?_, fun v hv => ?_⟩
    · unfold bvlSem.do_int_app at h2; split at h2 <;> first | contradiction | (cases h2; exact num_ok _)
    · obtain ⟨k, rfl⟩ := h3 v hv; exact num_ok k
  | Noop =>
    obtain ⟨h1, h2, h3⟩ := int_inv .Mod (by simp) (by simp) (by simp) vs s t r h
    exact ⟨h1, tyOk_Any _, fun v _ => tyOk_Any _⟩
  | Append =>
    have h0 : ∀ vs, (∀ x y, vs ≠ [x,y]) →
        bviSem.do_app (.BlockOp .ListAppend) vs s = Rerr (Rabort Rtype_error) := by
      intro vs hv
      rw [bviSem.do_app, if_neg (by simp)]
      rcases vs with _|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩
      · rfl
      · rfl
      · exact absurd rfl (hv x y)
      · rfl
    by_cases hv : ∃ x y, vs = [x,y]
    · obtain ⟨x, y, rfl⟩ := hv
      simp only [to_op, append_app] at h
      split at h
      · rename_i xs ys hx hy
        cases h
        refine ⟨rfl, ⟨fun h => (by cases h), fun _ => ⟨_, ltv_vtl _⟩⟩, ?_⟩
        intro v hv
        simp at hv
        rcases hv with rfl | rfl
        · exact ⟨fun h => (by cases h), fun _ => ⟨_, hx⟩⟩
        · exact ⟨fun h => (by cases h), fun _ => ⟨_, hy⟩⟩
      · cases h
    · simp only [to_op] at h
      rw [h0 vs (fun x y hxy => hv ⟨x, y, hxy⟩)] at h
      cases h

theorem arg_inv (op : closLang.op) (ha : arg_ty op = .Int) (hc : ¬is_const op) (vs : List bvlSem.v)
    (s t : bviSem.state κ φ) (r : bvlSem.v)
    (h : bviSem.do_app op vs s = Rval (r,t)) : ∀ v ∈ vs, tyOk .Int v := by
  have key : ∃ i, op = .IntOp i ∧ (∀ k, i ≠ .Const k) ∧ (∀ o, i ≠ .Smallnum o) ∧ (∀ b, i ≠ .IsSmallnum b) := by
    cases op with
    | IntOp i =>
      refine ⟨i, rfl, ?_⟩
      cases i <;> simp [arg_ty, is_const] at ha hc ⊢
      exact hc ha
    | BlockOp b => cases b <;> simp [arg_ty] at ha
    | _ => simp [arg_ty] at ha
  obtain ⟨i, rfl, h1, h2, h3⟩ := key
  obtain ⟨_, _, h4⟩ := int_inv i h1 h2 h3 vs s t r h
  intro v hv
  obtain ⟨k, rfl⟩ := h4 v hv
  exact num_ok k

/-! contexts -/

theorem try_tyR (env : List bvlSem.v) (ts : List v_ty) (ty : v_ty) (i : Option Nat) (h : tyR env ts)
    (hi : ∀ m v, i = some m → env[m]? = some v → tyOk ty v) : tyR env (try_update ty i ts) := by
  cases i with
  | none => exact h
  | some m =>
    refine ⟨by rw [try_len]; exact h.1, ?_⟩
    intro n v t hv ht
    have hn : n < ts.length := by
      obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.1 ht
      rwa [try_len] at hn
    rw [try_get ty m n ts hn] at ht
    split at ht
    · rename_i hc
      cases ht
      exact hi m v rfl (hc.1 ▸ hv)
    · exact h.2 n v t hv ht

theorem index_val (x : bvi.exp) (m : Nat) (env : List bvlSem.v) (s t : bviSem.state κ φ) (vs : List bvlSem.v)
    (v : bvlSem.v) (h : evaluate ([x],env,s) = (Rval vs,t)) (hi : index_of x = some m) (hv : env[m]? = some v) :
    HD vs = v := by
  cases x <;> simp only [index_of] at hi <;> cases hi
  rw [ev_Var, hv] at h
  cases h; rfl

theorem upd_tyR (env : List bvlSem.v) (ts : List v_ty) (ty : v_ty) (x y : bvi.exp) (h : tyR env ts)
    (s1 t1 s2 t2 : bviSem.state κ φ) (vs ws : List bvlSem.v)
    (hx : evaluate ([x],env,s1) = (Rval vs,t1)) (hy : evaluate ([y],env,s2) = (Rval ws,t2))
    (h1 : tyOk ty (HD vs)) (h2 : tyOk ty (HD ws)) : tyR env (update_context ty ts x y) := by
  refine try_tyR _ _ _ _ (try_tyR _ _ _ _ h ?_) ?_
  · intro m v hm hv; rw [← index_val x m env _ _ _ v hx hm hv]; exact h1
  · intro m v hm hv; rw [← index_val y m env _ _ _ v hy hm hv]; exact h2

theorem dec_ok (t1 t2 : v_ty) (v : bvlSem.v) (h : tyOk t1 v ∨ tyOk t2 v) : tyOk (decide_ty t1 t2) v := by
  cases t1 <;> cases t2 <;> first | exact tyOk_Any _ | exact h.elim id id

theorem map2_get {α β γ : Type} (f : α → β → γ) : ∀ (a : List α) (b : List β) (i : Nat) (x : α) (y : β),
    a[i]? = some x → b[i]? = some y → (HOL.MAP2 f a b)[i]? = some (f x y)
  | [], _, i, x, y, h1, _ => by simp at h1
  | _::_, [], i, x, y, _, h2 => by simp at h2
  | a::as, b::bs, i, x, y, h1, h2 => by
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at h1 h2
      simp only [HOL.MAP2, List.getElem?_cons_succ]
      exact map2_get f as bs i x y h1 h2

theorem map2_tyR (env : List bvlSem.v) (a b : List v_ty) (hl : a.length = b.length)
    (h : tyR env a ∨ tyR env b) : tyR env (HOL.MAP2 decide_ty a b) := by
  have he : env.length = a.length := by rcases h with h | h <;> have := h.1 <;> omega
  refine ⟨by rw [map2_len _ _ _ hl, he], ?_⟩
  intro i v t hv ht
  have hi : i < a.length := by
    obtain ⟨hn, _⟩ := List.getElem?_eq_some_iff.1 hv; omega
  have ha := List.getElem?_eq_getElem hi
  have hb := List.getElem?_eq_getElem (show i < b.length by omega)
  rw [map2_get decide_ty a b i _ _ ha hb] at ht
  cases ht
  apply dec_ok
  rcases h with h | h
  · exact Or.inl (h.2 i v _ hv ha)
  · exact Or.inr (h.2 i v _ hv hb)

theorem app_tyR (e1 e2 : List bvlSem.v) (t1 t2 : List v_ty) (h1 : tyR e1 t1) (h2 : tyR e2 t2) :
    tyR (e1 ++ e2) (t1 ++ t2) := by
  have hl := h1.1
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  intro i v t hv ht
  by_cases hi : i < e1.length
  · rw [List.getElem?_append_left hi] at hv
    rw [List.getElem?_append_left (by omega)] at ht
    exact h1.2 i v t hv ht
  · rw [List.getElem?_append_right (by omega)] at hv
    rw [List.getElem?_append_right (by omega), ← hl] at ht
    exact h2.2 _ v t hv ht

theorem drop_tyR (e1 e2 : List bvlSem.v) (ts : List v_ty) (n : Nat) (hn : n = e1.length)
    (h : tyR (e1 ++ e2) ts) : tyR e2 (ts.drop n) := by
  have hl := h.1
  rw [List.length_append] at hl
  refine ⟨by rw [List.length_drop]; omega, ?_⟩
  intro i v t hv ht
  rw [List.getElem?_drop] at ht
  refine h.2 (n + i) v t ?_ ht
  rw [List.getElem?_append_right (by omega)]
  rw [← hv]; congr 1; omega

theorem cons_tyR (v : bvlSem.v) (env : List bvlSem.v) (t : v_ty) (ts : List v_ty) (h : tyOk t v)
    (h2 : tyR env ts) : tyR (v::env) (t::ts) := by
  refine ⟨by simp [h2.1], ?_⟩
  intro i w u hv ht
  cases i with
  | zero => simp at hv ht; subst hv; subst ht; exact h
  | succ i => simp only [List.getElem?_cons_succ] at hv ht; exact h2.2 i w u hv ht

theorem force_ok (l : Nat) (w v : bvlSem.v) (t : v_ty) (s s1 : bviSem.state κ φ) (h : tyOk t w)
    (he : forceResI l w s = (Rval [v],s1)) : t = .Any := by
  cases t with
  | Any => rfl
  | Int =>
    obtain ⟨k, rfl⟩ := h.1 rfl
    simp only [forceResI, bviSem.dest_thunk] at he; cases he
  | List =>
    obtain ⟨ys, hy⟩ := h.2 rfl
    cases w with
    | RefPtr b p => simp [bvlSem.v_to_list] at hy
    | _ => simp only [forceResI, bviSem.dest_thunk] at he; cases he

theorem scan_ty (loc : Nat) :
    (∀ x ts env (s t : bviSem.state κ φ) v, tyR env ts → evaluate ([x],env,s) = (Rval [v],t) →
      tyR env (scan_expr_sing ts loc x).1 ∧ tyOk (scan_expr_sing ts loc x).2.1 v) ∧
    (∀ xs ts env (s t : bviSem.state κ φ) vs, tyR env ts → evaluate (xs,env,s) = (Rval vs,t) →
      tyR env (ctxAfter ts (scan_expr_list ts loc xs)) ∧
      tyR vs ((scan_expr_list ts loc xs).map (fun q => q.2.1)) ∧
      ∀ q ∈ scan_expr_list ts loc xs, tyR env q.1) := by
  apply bvi_ind _ _ (fun _ => True)
  case hvar =>
    intro n ts env s t v ht he
    rw [scan_Var]
    refine ⟨ht, ?_⟩
    rw [ev_Var] at he
    split at he
    · rename_i w hw
      cases he
      cases hn : ts[n]? with
      | none => exact tyOk_Any _
      | some u => exact ht.2 n _ _ hw hn
    · cases he
  case hif =>
    intro a b c ha hb hc ts env s t v ht he
    rw [ev_If] at he
    rw [scan_If]
    simp only
    rcases h1 : evaluate ([a],env,s) with ⟨vs|_,s1⟩ <;> rw [h1] at he <;> simp only at he
    · obtain ⟨w, rfl⟩ := ev_one h1
      have hta := (ha ts env s s1 w ht h1).1
      have hl : (scan_expr_sing (scan_expr_sing ts loc a).1 loc b).1.length =
          (scan_expr_sing (scan_expr_sing ts loc a).1 loc c).1.length := by
        rw [((scan_inv loc).1 b _).1, ((scan_inv loc).1 c _).1]
      split at he
      · obtain ⟨h2, h3⟩ := hb _ env s1 t v hta he
        refine ⟨map2_tyR _ _ _ hl (Or.inl h2), ?_⟩
        unfold ifTy; split <;> exact dec_ok _ _ _ (Or.inl h3)
      · split at he
        · obtain ⟨h2, h3⟩ := hc _ env s1 t v hta he
          refine ⟨map2_tyR _ _ _ hl (Or.inr h2), ?_⟩
          unfold ifTy; split
          · exact dec_ok _ _ _ (Or.inr h3)
          · exact dec_ok _ _ _ (Or.inr (dec_ok _ _ _ (Or.inl h3)))
        · cases he
    · cases he
  case hlet =>
    intro xs x hxs hx ts env s t v ht he
    rw [ev_Let] at he
    rw [scan_Let]
    simp only
    rcases h1 : evaluate (xs,env,s) with ⟨vs|_,s1⟩ <;> rw [h1] at he <;> simp only at he
    · obtain ⟨h2, h3, _⟩ := hxs ts env s s1 vs ht h1
      obtain ⟨h4, h5⟩ := hx _ (vs ++ env) s1 t v (app_tyR _ _ _ _ h3 h2) he
      refine ⟨drop_tyR vs env _ _ ?_ h4, h5⟩
      have := h3.1; rw [List.length_map] at this; exact this.symm
    · cases he
  case hraise =>
    intro x _ ts env s t v ht he
    rw [scan_Raise]; exact ⟨ht, tyOk_Any _⟩
  case htick =>
    intro x hx ts env s t v ht he
    rw [scan_Tick]
    rw [ev_Tick] at he
    split at he
    · cases he
    · exact hx ts env _ t v ht he
  case hcall =>
    intro _ _ _ _ _ _ ts env s t v ht he
    rw [scan_Call]; exact ⟨ht, tyOk_Any _⟩
  case hforce =>
    intro l n ts env s t v ht he
    rw [scan_Force]
    refine ⟨ht, ?_⟩
    rw [ev_Force] at he
    split at he
    · rename_i w hw
      cases hn : ts[n]? with
      | none => exact tyOk_Any _
      | some u =>
        have := force_ok l w v u s t (ht.2 n _ _ hw hn) he
        subst this; exact tyOk_Any _
    · cases he
  case hop =>
    intro op xs hxs ts env s t v ht he
    have he0 := he
    rw [ev_Op] at he
    rcases h1 : evaluate (xs,env,s) with ⟨vs|_,s1⟩ <;> rw [h1] at he <;> simp only at he
    rotate_left
    · cases he
    rcases h2 : bviSem.do_app op vs.reverse s1 with ⟨r,s2⟩|_ <;> rw [h2] at he <;> simp only at he
    rotate_left
    · cases he
    cases he
    -- the results of the two arguments
    have hbin : ∀ x y, xs = [x,y] → ∃ (a b : bvlSem.v) (u : bviSem.state κ φ), vs = [a,b] ∧
        evaluate ([x],env,s) = (Rval [a],u) ∧ evaluate ([y],env,u) = (Rval [b],s1) := by
      intro x y hxy
      subst hxy
      rw [ev_cons2] at h1
      rcases h3 : evaluate ([x],env,s) with ⟨as|_,u⟩ <;> rw [h3] at h1 <;> simp only at h1
      · rcases h4 : evaluate ([y],env,u) with ⟨bs|_,u2⟩ <;> rw [h4] at h1 <;> simp only at h1
        · obtain ⟨a, rfl⟩ := ev_one h3
          obtain ⟨b, rfl⟩ := ev_one h4
          cases h1
          exact ⟨a, b, u, rfl, rfl, h4⟩
        · cases h1
      · cases h1
    by_cases hc : from_op op ≠ .Noop ∧ (check_op ts (from_op op) loc (.Op op xs)).isSome
    · rw [scan_Op_check ts loc op xs hc.1 hc.2]
      rw [to_from hc.1] at h2
      exact ⟨ht, (op_inv _ _ _ _ _ h2).2.1⟩
    · rcases scan_Op_other ts loc op xs hc with h3 | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨x, y, hxy, h4, _, h5, h3⟩ |
        ⟨x, y, hxy, h4, h5, h3⟩ <;> rw [h3]
      · exact ⟨ht, tyOk_Any _⟩
      · refine ⟨ht, ?_⟩
        unfold is_const at h4
        split at h4
        · rename_i i
          rw [bviSem.do_app, if_neg (by simp)] at h2
          simp only [bviSem.do_app_aux] at h2
          by_cases hq : small_enough_int i ∧ vs.reverse = []
          · rw [if_pos hq] at h2; cases h2; exact num_ok _
          · rw [if_neg hq] at h2; cases h2
        · cases h4
      · subst h4 h5
        refine ⟨ht, ?_⟩
        rw [ev_nil] at h1; cases h1
        rw [List.reverse_nil, cons_app] at h2; cases h2
        exact ⟨fun h => (by cases h), fun _ => ⟨[], by rw [vtl_nil]; rfl⟩⟩
      · obtain ⟨a, b, u, rfl, h6, h7⟩ := hbin x y hxy
        have h8 := arg_inv op h4 h5 _ _ _ _ h2
        refine ⟨?_, tyOk_Any _⟩
        exact upd_tyR env ts .Int x y ht s u u s1 [a] [b] h6 h7 (h8 a (by simp)) (h8 b (by simp))
      · obtain ⟨a, b, u, rfl, h6, h7⟩ := hbin x y hxy
        rw [to_from h4] at h2
        have h8 := op_inv _ _ _ _ _ h2
        refine ⟨?_, h8.2.1⟩
        exact upd_tyR env ts _ x y ht s u u s1 [a] [b] h6 h7 (h8.2.2 a (by simp)) (h8.2.2 b (by simp))
  case hletcall =>
    intro _ _ _ _ _ _ _ ts env s t v ht he
    rw [scan_LetCall]; exact ⟨ht, tyOk_Any _⟩
  case hret =>
    intro _ _ ts env s t v ht he
    rw [scan_Return]; exact ⟨ht, tyOk_Any _⟩
  case hnil =>
    intro ts env s t vs ht he
    rw [ev_nil] at he; cases he
    rw [scan_nil]
    exact ⟨ht, ⟨rfl, by intro i v t hv; simp at hv⟩, by simp⟩
  case hcons =>
    intro x xs hx hxs ts env s t vs ht he
    rw [ev_cons] at he
    rcases h1 : evaluate ([x],env,s) with ⟨as|_,s1⟩ <;> rw [h1] at he <;> simp only at he
    · rcases h2 : evaluate (xs,env,s1) with ⟨bs|_,s2⟩ <;> rw [h2] at he <;> simp only at he
      · cases he
        obtain ⟨a, rfl⟩ := ev_one h1
        obtain ⟨h3, h4⟩ := hx ts env s s1 a ht h1
        obtain ⟨h5, h6, h7⟩ := hxs _ env s1 _ bs h3 h2
        rw [scan_cons, ctx_cons]
        refine ⟨h5, cons_tyR _ _ _ _ h4 h6, ?_⟩
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact h3
        · exact h7 q hq
      · cases he
    · cases he
  case hnone => trivial
  case hsome => intros; trivial

end Aux.M11PartC.BviTail
