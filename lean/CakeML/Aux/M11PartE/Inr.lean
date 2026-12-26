import CakeML.Aux.M11PartE.Effect
import CakeML.Aux.M11PartE.Inl

open Classical HOL bvi_tmc
open semanticPrimitives (Rval Rerr)
noncomputable section
namespace Aux.M11PartE

def bind_result {κ φ : Type} (x : bviSem.bvi_result × bviSem.state κ φ)
    (k : List bvlSem.v → bviSem.state κ φ → bviSem.bvi_result × bviSem.state κ φ) :=
  match x with
  | (Rval vs, s) => k vs s
  | (Rerr er, s) => (Rerr er, s)

theorem cons_eval {κ φ : Type} (tag : Nat) (es : List bvi.exp)
    (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([bvi.exp.Op (.BlockOp (.Cons tag)) es], env, s) =
      bind_result (bviSem.evaluate (es, env, s))
        (fun vs t => (Rval [.Block tag vs.reverse], t)) := by
  rw [bviSem.evaluate_def.2.2.2.2.2.2.2.1]
  cases he : bviSem.evaluate (es, env, s) with
  | mk r t =>
    cases r <;> simp [bind_result, bviSem.do_app, bviSem.do_app_aux,
      bvlSem.bvl_do_app_Cons, bviSem.bvi_to_bvl, bviSem.bvl_to_bvi]

theorem vars_append {κ φ : Type} (ns : List Nat) (env extra : List bvlSem.v)
    (s : bviSem.state κ φ) (hw : wf_vars env.length ns) :
    bviSem.evaluate (ns.map bvi.exp.Var, env ++ extra, s) =
      (Rval (ns.map (fun i => EL i env)), s) := by
  have hw' : wf_vars (env ++ extra).length ns := by
    intro i hi
    have := hw i hi
    simp; omega
  rw [eval_vars, if_pos hw']
  congr 2
  apply List.map_congr_left
  exact fun i hi => el_append_left env extra i (hw i hi)

theorem vars_shift {κ φ : Type} (ns : List Nat) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (bs : List bvlSem.v) :
    bviSem.evaluate ((shift_vars bs.length ns).map bvi.exp.Var, bs ++ env, s) =
      bviSem.evaluate (ns.map bvi.exp.Var, env, s) := by
  have hw : wf_vars (bs ++ env).length (shift_vars bs.length ns) ↔ wf_vars env.length ns := by
    rw [shift_vars_map]
    constructor
    · intro h i hi
      have := h (i + bs.length) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      simp only [List.length_append] at this
      omega
    · intro h i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have := h j hj
      simp only [List.length_append]
      omega
  have hm : (shift_vars bs.length ns).map (fun n => EL n (bs ++ env)) = ns.map (fun n => EL n env) := by
    simp [shift_vars_map, List.map_map, el_append_right]
  rw [eval_vars, eval_vars]
  simp only [hw, hm]

theorem cb_shift {κ φ : Type} (cb : call_block) (loc : Nat) (env : List bvlSem.v)
    (s : bviSem.state κ φ) (bs : List bvlSem.v) :
    bviSem.evaluate ([cb_to_bvi loc (shift_cb bs.length cb)], bs ++ env, s) =
      bviSem.evaluate ([cb_to_bvi loc cb], env, s) := by
  induction cb generalizing env s bs with
  | RCall ts args =>
    simp only [shift_cb, cb_to_bvi]
    conv => lhs; rw [bviSem.evaluate]
    conv => rhs; rw [bviSem.evaluate]
    rw [vars_shift]
    simp
  | CallBlock tag left child right ih =>
    have hl : ∀ t : bviSem.state κ φ,
        bviSem.evaluate ((shift_vars bs.length left).map bvi.exp.Var ++
          [cb_to_bvi loc (shift_cb bs.length child)], bs ++ env, t) =
        bviSem.evaluate (left.map bvi.exp.Var ++ [cb_to_bvi loc child], env, t) := by
      intro t
      exact eval_append_congr _ _ _ _ _ _ (fun u => vars_shift left env u bs)
        (fun u => ih env u bs) t
    have ha := eval_append_congr _ _
      ((shift_vars bs.length right).map bvi.exp.Var) (right.map bvi.exp.Var) _ _ hl
      (fun u => vars_shift right env u bs) s
    simp only [shift_cb, cb_to_bvi]
    rw [cons_eval, cons_eval, ha]

def block_args (loc : Nat) (left : List Nat) (child : call_block) (right : List Nat) :=
  left.map bvi.exp.Var ++ [cb_to_bvi loc child] ++ right.map bvi.exp.Var

theorem args_shift {κ φ : Type} (loc : Nat) (left right : List Nat) (child : call_block)
    (env : List bvlSem.v) (s : bviSem.state κ φ) (bs : List bvlSem.v) :
    bviSem.evaluate (block_args loc (shift_vars bs.length left) (shift_cb bs.length child)
      (shift_vars bs.length right), bs ++ env, s) =
    bviSem.evaluate (block_args loc left child right, env, s) := by
  apply eval_append_congr _ _ _ _ _ _
    (fun t => eval_append_congr _ _ _ _ _ _
      (fun u => vars_shift left env u bs) (fun u => cb_shift child loc env u bs) t)
    (fun u => vars_shift right env u bs)

mutual
theorem extract_sing_eval {κ φ : Type} (n loc tag : Nat) (e : bvi.exp)
    (bs : List bvi.exp) (cb : call_block)
    (h : bvi_to_cb_aux_sing n loc tag e = some (bs, .inr cb)) :
    ∃ child, cb = .CallBlock tag [] child [] ∧
      ∀ (env : List bvlSem.v), n ≤ env.length → ∀ (s : bviSem.state κ φ) extras,
        bviSem.evaluate ([e], env, s) = bind_result (bviSem.evaluate (bs, env, s))
          (fun vs u => bviSem.evaluate ([cb_to_bvi loc child], vs ++ extras, u)) := by
  cases e <;> simp only [bvi_to_cb_aux_sing] at h
  case Call ts dest args handler =>
    split at h
    · next bs' cb' hc =>
      cases h
      simp only [call_to_cb] at hc
      split at hc
      · next hp =>
        rcases hp with ⟨rfl, rfl⟩
        cases hc
        refine ⟨_, rfl, ?_⟩
        intro env hn s extras
        rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
        simp only [reduceCtorEq, false_and, if_false]
        cases he : bviSem.evaluate (bs, env, s) with
        | mk r t =>
          cases r with
          | Rerr er => rfl
          | Rval vs =>
            have hl := bviProps.evaluate_IMP_LENGTH bs env vs s t he
            have hb := bind_values bs [] vs hl.symm
            simp only [List.nil_append, List.length_nil] at hb
            have hv := vars_append (bind 0 bs).1 vs extras t hb.1
            rw [hb.2] at hv
            simp only [bind_result, cb_to_bvi]
            rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1, hv]
            rfl
      · contradiction
    · contradiction
  case Op op args =>
    split at h
    · next tag' hop =>
      have hop' : op = .BlockOp (.Cons tag') := by
        cases op <;> simp only [dest_Cons] at hop
        all_goals try contradiction
        rename_i bop
        cases bop <;> simp_all
      subst op
      split at h
      · contradiction
      · split at h <;> simp at h
      · next bs' cb' ha =>
        obtain ⟨left, child, right, rfl, he⟩ := extracts_eval (κ := κ) (φ := φ) n loc tag' args bs' cb' ha
        cases h
        refine ⟨_, rfl, ?_⟩
        intro env hn s extras
        rw [cons_eval, he env hn s extras]
        cases hb : bviSem.evaluate (bs, env, s) with
        | mk r t =>
          cases r with
          | Rerr er => rfl
          | Rval vs =>
            simp only [bind_result, cb_to_bvi]
            rw [cons_eval]
            rfl
    · split at h <;> simp at h
  all_goals split at h <;> simp at h
termination_by sizeOf e

theorem extracts_eval {κ φ : Type} (n loc tag : Nat) (es bs : List bvi.exp)
    (cb : call_block) (h : bvi_to_cb_aux n loc tag es = some (bs, .inr cb)) :
    ∃ left child right, cb = .CallBlock tag left child right ∧
      ∀ (env : List bvlSem.v), n ≤ env.length → ∀ (s : bviSem.state κ φ) extras,
        bviSem.evaluate (es, env, s) = bind_result (bviSem.evaluate (bs, env, s))
          (fun vs u => bviSem.evaluate (block_args loc left child right, vs ++ extras, u)) := by
  cases es with
  | nil => simp [bvi_to_cb_aux] at h
  | cons e es =>
    cases es with
    | nil =>
      obtain ⟨child, rfl, he⟩ := extract_sing_eval (κ := κ) (φ := φ) n loc tag e bs cb h
      exact ⟨[], child, [], rfl, by simpa [block_args] using he⟩
    | cons e2 es =>
      simp only [bvi_to_cb_aux] at h
      split at h
      · contradiction
      · next bs2 vs2 ht =>
        obtain ⟨rfl, rfl, hp⟩ := extracts_inl n loc tag (e2 :: es) bs2 vs2 ht
        split at h
        · contradiction
        · split at h <;> simp at h
        · next bs1 tag' child hs =>
          obtain ⟨child', hshape, he⟩ := extract_sing_eval (κ := κ) (φ := φ) n loc tag e bs1
            (.CallBlock tag' [] child []) hs
          cases hshape
          cases h
          refine ⟨[], child, shift_vars bs1.length (bind 0 (e2 :: es)).1, rfl, ?_⟩
          intro env hn s extras
          obtain ⟨ws, hwlen, hw⟩ := pures_eval (κ := κ) (φ := φ) n (e2 :: es) hp env hn
          have hb := bind_values (e2 :: es) [] ws hwlen.symm
          simp only [List.nil_append, List.length_nil] at hb
          rw [bviProps.evaluate_CONS, he env hn s (ws ++ extras), bviProps.evaluate_APPEND]
          cases hs1 : bviSem.evaluate (bs1, env, s) with
          | mk r t =>
            cases r with
            | Rerr er => rfl
            | Rval vs =>
              have hl := bviProps.evaluate_IMP_LENGTH bs1 env vs s t hs1
              dsimp only [bind_result]
              rw [hw]
              simp only [block_args, List.map_nil, List.nil_append,
                List.singleton_append, List.append_assoc]
              have hv : ∀ u : bviSem.state κ φ,
                  bviSem.evaluate ((shift_vars bs1.length (bind 0 (e2 :: es)).1).map bvi.exp.Var,
                    vs ++ (ws ++ extras), u) = (Rval ws, u) := by
                intro u
                rw [hl]
                rw [vars_shift]
                have hv := vars_append (bind 0 (e2 :: es)).1 ws extras u hb.1
                simpa only [hb.2] using hv
              conv => rhs; rw [bviProps.evaluate_CONS]
              cases hc : bviSem.evaluate ([cb_to_bvi loc child], vs ++ (ws ++ extras), t) with
              | mk rc tc =>
                cases rc with
                | Rerr er => rfl
                | Rval zs =>
                  dsimp only
                  rw [hw, hv]
        · contradiction
      · next bs2 cb2 ht =>
        obtain ⟨left, child, right, rfl, he⟩ := extracts_eval (κ := κ) (φ := φ) n loc tag
          (e2 :: es) bs2 cb2 ht
        simp only [shift_cb] at h
        cases h
        refine ⟨0 :: shift_vars 1 left, shift_cb 1 child, shift_vars 1 right, rfl, ?_⟩
        intro env hn s extras
        rw [bviProps.evaluate_CONS]
        cases hh : bviSem.evaluate ([e], env, s) with
        | mk r t =>
          cases r with
          | Rerr er => simp [bviProps.evaluate_CONS, hh, bind_result]
          | Rval vs =>
            obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP e env vs s t hh
            dsimp only
            rw [he env hn t extras]
            conv => rhs; rw [bviProps.evaluate_CONS, hh]
            dsimp only
            cases hb : bviSem.evaluate (bs2, env, t) with
            | mk r u =>
              cases r with
              | Rerr er => rfl
              | Rval ws =>
                simp only [bind_result, block_args, List.map_cons, List.cons_append,
                  List.append_assoc]
                rw [bviProps.evaluate_CONS]
                simp only [HD]
                have hv : bviSem.evaluate ([bvi.exp.Var 0], v :: (ws ++ extras), u) =
                    (Rval [v], u) := by simp [bviSem.evaluate, EL, HD]
                rw [hv]
                dsimp only
                have ha := args_shift loc left right child (ws ++ extras) u [v]
                simp only [List.length_singleton, List.singleton_append, block_args,
                  List.append_assoc] at ha
                simp only [List.nil_append]
                rw [ha]
termination_by sizeOf es
end

theorem cons_extract_eval {κ φ : Type} (n loc tag : Nat) (es bs : List bvi.exp)
    (cb : call_block) (h : bvi_to_cb_aux n loc tag es = some (bs, .inr cb))
    (env : List bvlSem.v) (hn : n ≤ env.length) (s : bviSem.state κ φ)
    (extras : List bvlSem.v) :
    bviSem.evaluate ([bvi.exp.Op (.BlockOp (.Cons tag)) es], env, s) =
      bind_result (bviSem.evaluate (bs, env, s))
        (fun vs u => bviSem.evaluate ([cb_to_bvi loc cb], vs ++ extras, u)) := by
  obtain ⟨left, child, right, rfl, he⟩ := extracts_eval (κ := κ) (φ := φ) n loc tag es bs cb h
  rw [cons_eval, he env hn s extras]
  cases hb : bviSem.evaluate (bs, env, s) with
  | mk r u =>
    cases r with
    | Rerr er => rfl
    | Rval vs =>
      dsimp only [bind_result, cb_to_bvi]
      rw [cons_eval]
      rfl

theorem extract_result {κ φ : Type} (n loc tag : Nat) (args bs : List bvi.exp)
    (cb : call_block) (env : List bvlSem.v) (s t : bviSem.state κ φ) (r : bviSem.bvi_result)
    (hc : bvi_to_cb_aux n loc tag args = some (bs, .inr cb))
    (he : bviSem.evaluate ([bvi.exp.Op (.BlockOp (.Cons tag)) args], env, s) = (r, t))
    (hn : n ≤ env.length) :
    ∃ a u, bviSem.evaluate (bs, env, s) = (a, u) ∧
      (∀ vs, a = Rval vs → bviSem.evaluate ([cb_to_bvi loc cb], vs, u) = (r, t) ∧
        ∀ extras, bviSem.evaluate ([cb_to_bvi loc cb], vs ++ extras, u) = (r, t)) ∧
      (∀ er, a = Rerr er → (a, u) = (r, t)) := by
  have hh := cons_extract_eval (κ := κ) (φ := φ) n loc tag args bs cb hc env hn s
  cases hb : bviSem.evaluate (bs, env, s) with
  | mk a u =>
    refine ⟨a, u, rfl, ?_, ?_⟩
    · intro vs hv
      subst a
      have hh' : ∀ extras, bviSem.evaluate ([cb_to_bvi loc cb], vs ++ extras, u) = (r, t) := by
        intro extras
        have hx := hh extras
        rw [hb] at hx
        exact hx.symm.trans he
      exact ⟨by simpa using hh' [], hh'⟩
    · intro er hv
      subst a
      have hx := hh []
      rw [hb] at hx
      exact hx.symm.trans he

end Aux.M11PartE
