import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Aux.M17PartN.Apply
import CakeML.Aux.M17PartO.Evaluation
import CakeML.Aux.M17PartP.Trees
import CakeML.Aux.M17PartP.Clear
import CakeML.Aux.M17PartP.Space
import CakeML.Aux.M17PartP.Simulation
import CakeML.Aux.M17PartP.Oracle
import CakeML.Aux.M17PartQ.Oracle
import CakeML.Aux.M17PartQ.Semantics
import CakeML.Aux.M17PartR.Sim
import CakeML.Aux.M17PartY.Simulation

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dataProps
open HOL
open asm (arch_width)
open ast (thunk_mode)
open backend_common (is_exn_tag metadata)
open bvlSem (ref)
open closLang (assign_get_code_label op)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick prog)
open dataSem (arch_size bignum_size get_var limits size_of_stack_frame small_num stack state v)
open ffi (ffi_state)
open sptree (delete lookup)

/- HOL4: (∀refs lims. approx_of lims [] refs = 0) ∧
  (∀ys y x refs lims. approx_of lims (x::y::ys) refs = approx_of lims [x] refs + approx_of lims (y::ys) refs) ∧
  (∀v0 refs lims. approx_of lims [Word64 v0] refs = 3) ∧
  (∀refs lims i.
     approx_of lims [Number i] refs = if small_num lims.arch_64_bit i then 0 else bignum_size lims.arch_64_bit i) ∧
  (∀v1 refs lims. approx_of lims [CodePtr v1] refs = 0) ∧
  (∀v2 refs r lims.
     approx_of lims [RefPtr v2 r] refs =
     case lookup r refs of
       NONE => 0
     | SOME (ValueArray vs) => approx_of lims vs (delete r refs) + LENGTH vs + 1
     | SOME (ByteArray v3 bs) => LENGTH bs DIV (arch_size lims DIV 8) + 2
     | SOME (Thunk v5 v) => approx_of lims [v] (delete r refs) + 2
     | SOME (MutBlock tg fin ls c rs) => approx_of lims (ls ++ [c] ++ rs) (delete r refs) + LENGTH ls + LENGTH rs + 2) ∧
  (∀ts tag refs lims. approx_of lims [Block ts tag []] refs = if is_exn_tag tag then 1 else 0) ∧
  ∀v22 v21 ts tag refs lims.
    approx_of lims [Block ts tag (v21::v22)] refs = approx_of lims (v21::v22) refs + LENGTH (v21::v22) + 1 -/
def approx_of : limits → List v → spt (ref v) → Nat
  | lims, [], refs => 0
  | lims, x :: y :: ys, refs => approx_of lims [x] refs + approx_of lims (y :: ys) refs
  | lims, [v.Word64 v0], refs => 3
  | lims, [v.Number i], refs =>
    if small_num (limits.arch_64_bit lims) i then 0 else bignum_size (limits.arch_64_bit lims) i
  | lims, [v.CodePtr v1], refs => 0
  | lims, [v.RefPtr v2 r], refs =>
    match _h : lookup r refs with
    | none => 0
    | some (.ValueArray vs) => approx_of lims vs (delete r refs) + LENGTH vs + (1 : Nat)
    | some (.ByteArray _ bs) => LENGTH bs / (arch_size lims / (8 : Nat)) + (2 : Nat)
    | some (.Thunk _ v) => approx_of lims [v] (delete r refs) + (2 : Nat)
    | some (.MutBlock _ _ ls c rs) =>
      approx_of lims (APPEND (APPEND ls [c]) rs) (delete r refs) + LENGTH ls + LENGTH rs + (2 : Nat)
  | lims, [v.Block ts tag []], refs => if is_exn_tag tag then 1 else 0
  | lims, [v.Block ts tag (v21 :: v22)], refs =>
    approx_of lims (v21 :: v22) refs + LENGTH (v21 :: v22) + (1 : Nat)
  termination_by _ vs refs => (sptree.size refs, sizeOf vs)
  decreasing_by
    all_goals first
      | exact Prod.Lex.left _ _ ((word_depth.Aux.size_delete_bounds _ _).2 _ (by assumption))
      | (apply Prod.Lex.right; simp; done)
      | (apply Prod.Lex.right; simp; omega)
      | (apply Prod.Lex.right; cases ys <;> simp <;> omega)

/- HOL4: ∀env corr t. var_corr env corr t ⇔ LIST_REL (λv x. get_var v t = SOME x) corr env -/
def var_corr {α : Type} (env : List α) (corr : List Nat) (t : spt α) : Prop :=
  LIST_REL (fun v x => get_var v t = some x) corr env

/- HOL4: ∀x y. same_stack_size x y ⇔ size_of_stack_frame x = size_of_stack_frame y -/
def same_stack_size (x : stack) (y : stack) : Prop := size_of_stack_frame x = size_of_stack_frame y

/- HOL4: ∀l1 l2. locals_ok l1 l2 ⇔ ∀v x. lookup v l1 = SOME x ⇒ lookup v l2 = SOME x -/
def locals_ok {α : Type} (l1 : spt α) (l2 : spt α) : Prop :=
  ∀ (v : Nat) (x : α), lookup v l1 = some x → lookup v l2 = some x

/- HOL4: (∀r h d a.
     get_code_labels (Call r d a h) =
     (case d of NONE => ∅ | SOME x => {x}) ∪ case h of NONE => ∅ | SOME (n,p) => get_code_labels p) ∧
  (∀v1 v0 loc. get_code_labels (Force v0 loc v1) = {loc}) ∧
  (∀p2 p1. get_code_labels (Seq p1 p2) = get_code_labels p1 ∪ get_code_labels p2) ∧
  (∀v2 p2 p1. get_code_labels (If v2 p1 p2) = get_code_labels p1 ∪ get_code_labels p2) ∧
  (∀v5 v4 v3 op. get_code_labels (Assign v3 op v4 v5) = assign_get_code_label op) ∧ get_code_labels Skip = ∅ ∧
  (∀v7 v. get_code_labels (Move v v7) = ∅) ∧ (∀v22 v21. get_code_labels (MakeSpace v21 v22) = ∅) ∧
  (∀v23. get_code_labels (Raise v23) = ∅) ∧ (∀v24. get_code_labels (Return v24) = ∅) ∧ get_code_labels Tick = ∅ -/
def get_code_labels : prog → Nat → Prop
  | Call r d a h =>
    UNION
      (match d with
      | none => EMPTY
      | some x => INSERT x EMPTY)
      (match h with
      | none => EMPTY
      | some v1 =>
        match v1 with
        | (_, p) => get_code_labels p)
  | Force v0 loc v1 => INSERT loc EMPTY
  | dataLang.Seq p1 p2 => UNION (get_code_labels p1) (get_code_labels p2)
  | If v2 p1 p2 => UNION (get_code_labels p1) (get_code_labels p2)
  | Assign v3 op v4 v5 => assign_get_code_label op
  | Skip => EMPTY
  | Move v v7 => EMPTY
  | MakeSpace v21 v22 => EMPTY
  | Raise v23 => EMPTY
  | Return v24 => EMPTY
  | Tick => EMPTY

/- HOL4: ∀p elabs.
    good_code_labels p elabs ⇔ BIGUNION (set (MAP (λ(n,m,pp,md). get_code_labels pp) p)) ⊆ set (MAP FST p) ∪ elabs -/
def good_code_labels {α β : Type} (p : List (Nat × α × prog × β)) (elabs : Nat → Prop) : Prop :=
  SUBSET (BIGUNION (LIST_TO_SET (MAP (fun (_, (_, (pp, _))) => get_code_labels pp) p)))
    (UNION (LIST_TO_SET (MAP Prod.fst p)) elabs)

/- HOL4: zero_limits = <|heap_limit := 0; length_limit := 0; stack_limit := 0|> -/
def zero_limits : limits := { (ARB : limits) with heap_limit := 0, length_limit := 0, stack_limit := 0 }

/- HOL4: (stack_frame_size_rel (Exc opt spt num) (Exc opt' spt' num') ⇔ spt = spt' ∧ num = num') ∧
  (stack_frame_size_rel (Env opt spt) (Env opt' spt') ⇔ spt = spt') ∧
  (stack_frame_size_rel (Env v3 v4) (Exc v15 v16 v17) ⇔ F) ∧ (stack_frame_size_rel (Exc v5 v6 v7) (Env v23 v24) ⇔ F) -/
def stack_frame_size_rel : stack → stack → Prop
  | stack.Exc opt spt num, stack.Exc opt' spt' num' => spt = spt' ∧ num = num'
  | stack.Env opt spt, stack.Env opt' spt' => spt = spt'
  | stack.Env v3 v4, stack.Exc v15 v16 v17 => False
  | stack.Exc v5 v6 v7, stack.Env v23 v24 => False

/- HOL4: ∀s t.
    cc_co_only_diff s t ⇔
    s.locals = t.locals ∧ s.locals_size = t.locals_size ∧ s.stack = t.stack ∧ s.stack_max = t.stack_max ∧
    s.stack_frame_sizes = t.stack_frame_sizes ∧ s.global = t.global ∧ s.handler = t.handler ∧ s.refs = t.refs ∧
    s.clock = t.clock ∧ s.arch_width = t.arch_width ∧ s.code = t.code ∧ s.ffi = t.ffi ∧ s.space = t.space ∧
    s.tstamps = t.tstamps ∧ s.limits = t.limits ∧ (s.safe_for_space ⇔ t.safe_for_space) ∧
    s.peak_heap_length = t.peak_heap_length ∧ s.ptr_eq_oracle = t.ptr_eq_oracle -/
def cc_co_only_diff {α β ffi : Type} (s : state α ffi) (t : state β ffi) : Prop :=
  state.locals s = state.locals t ∧
    state.locals_size s = state.locals_size t ∧
      state.stack s = state.stack t ∧
        state.stack_max s = state.stack_max t ∧
          state.stack_frame_sizes s = state.stack_frame_sizes t ∧
            state.global s = state.global t ∧
              state.handler s = state.handler t ∧
                state.refs s = state.refs t ∧
                  state.clock s = state.clock t ∧
                    state.arch_width s = state.arch_width t ∧
                      state.code s = state.code t ∧
                        state.ffi s = state.ffi t ∧
                          state.space s = state.space t ∧
                            state.tstamps s = state.tstamps t ∧
                              state.limits s = state.limits t ∧
                                state.safe_for_space s = state.safe_for_space t ∧
                                  state.peak_heap_length s = state.peak_heap_length t ∧
                                    state.ptr_eq_oracle s = state.ptr_eq_oracle t

end dataProps

namespace dataProps
open HOL
open asm (arch_width)
open backendProps (option_le)
open backend_common (cons_tag metadata nil_tag)
open bvlSem (ref)
open closLang (BlockOp FFI GreaterEq Install IntOp PtrEqual block_op int_op op)
open dataLang (Skip mk_ticks op_requires_names op_space_reset prog)
open dataSem (Boolv add_space allowed_op call_env consume_space cut_env cut_state cut_state_opt dec_clock do_app do_app_aux do_space do_stack evaluate evaluate_peak evaluate_safe find_code get_var get_vars initial_state jump_exc lim_safe limits no_thunks_in_refs pop_env push_env semantics set_var set_vars size_of size_of_heap size_of_heap_args size_of_stack space_consumed stack stack_consumed state v v_to_list)
open data_space (op_space_req)
open ffi (Diverge Resource_limit_hit Terminate behaviour ffi_state final_event io_event outcome)
open misc (the)
open mlstring (mlstring)
open semanticPrimitives (Rabort Rerr Rffi_error Rraise Rtimeout_error Rtype_error Rval abort error_result result)
open semanticPrimitivesProps (map_result)
open semanticsProps (implements)
open sptree (domain fromAList fromList insert lookup)

/- HOL4: option_CASE (OPTION_MAP f a) e g = option_CASE a e (g ∘ f) -/
theorem OPTION_CASE_OPTION_MAP {γ β α : Type} (f : γ → β) (a : Option γ) (e : α) (g : β → α) :
    (match OPTION_MAP f a with
      | none => e
      | some x => g x) =
      match a with
      | none => e
      | some a => (g ∘ f) a := by
  cases a <;> rfl

/- HOL4: ∀lims xs refs seen n1 refs1 seen1. size_of lims xs refs seen = (n1,refs1,seen1) ⇒ n1 ≤ approx_of lims xs refs -/
theorem size_of_approx_of (lims : limits) (xs : List v) (refs : spt (ref v)) (seen : spt Unit) (n1 : Nat) (refs1 : spt (ref v)) (seen1 : spt Unit) :
    size_of lims xs refs seen = (n1, refs1, seen1) → n1 ≤ approx_of lims xs refs := by
  have bound : ∀ (vs : List v) (big small : spt (ref v)) (sn : spt Unit),
      (∀ k a, lookup k small = some a → lookup k big = some a) →
      (size_of lims vs small sn).1 ≤ approx_of lims vs big ∧
      ∀ k a, lookup k (size_of lims vs small sn).2.1 = some a → lookup k big = some a := by
    intro vs big
    induction lims, vs, big using approx_of.induct
    all_goals intro small sn sub
    case case2 l x y ys big ihx iht =>
      have ht := iht small sn sub
      have hx := ihx _ (size_of l (y :: ys) small sn).2.2 ht.2
      have hc : dataSem.check_res small (size_of l (y :: ys) small sn) =
          size_of l (y :: ys) small sn := by
        have hs := dataSem.size_of_size l (y :: ys) small sn
        generalize size_of l (y :: ys) small sn = t at *
        rcases t with ⟨n, r, u⟩
        exact if_pos hs
      rw [size_of, approx_of]
      simp only [hc]
      rw [Nat.add_comm (approx_of l [x] big)]
      exact ⟨Nat.add_le_add ht.1 hx.1, hx.2⟩
    all_goals rw [size_of, approx_of]
    all_goals try exact ⟨Nat.le_refl _, sub⟩
    all_goals try
      rename_i l ts tag a as big ih
      split
      · exact ⟨Nat.zero_le _, sub⟩
      · have hb := ih small (insert ts () sn) sub
        exact ⟨Nat.add_le_add (Nat.add_le_add hb.1 (Nat.le_refl _)) (Nat.le_refl _), hb.2⟩
    all_goals
      have del : ∀ r k a, lookup k (sptree.delete r small) = some a → lookup k small = some a := by
        intro r k a
        rw [Aux.lookup_delete]
        split <;> simp
    case case7 l b r big h =>
      cases hs : lookup r small with
      | none => exact ⟨Nat.zero_le _, sub⟩
      | some a => exact absurd (sub r a hs) (by simp [h])
    case case8 l b r big vs h ih | case9 l b r big a bs h |
        case10 l b r big a w h ih | case11 l b r big a b' ls c rs h ih =>
      cases hs : lookup r small with
      | none => exact ⟨Nat.zero_le _, sub⟩
      | some obj =>
        have eq := Option.some.inj ((sub r obj hs).symm.trans h)
        subst obj
        generalize lookup r big = entry at h ⊢
        subst entry
        have ds : ∀ k a, lookup k (sptree.delete r small) = some a →
            lookup k (sptree.delete r big) = some a := by
          intro k a
          rw [Aux.lookup_delete, Aux.lookup_delete]
          split
          · exact id
          · exact sub k a
        first
        | exact ⟨Nat.le_refl _, fun k a hk => sub k a (del r k a hk)⟩
        | have hi := ih _ sn ds
          constructor
          · repeat' first | exact hi.1 | apply Nat.add_le_add | exact Nat.le_refl _
          · intro k a hk
            have hd := hi.2 k a hk
            rw [Aux.lookup_delete] at hd
            split at hd <;> simp_all only [reduceCtorEq]
  intro h
  have b := (bound xs refs refs seen (fun _ _ h => h)).1
  rwa [h] at b

/- HOL4: OPTION_MAP2 $+ x (SOME 0) = x -/
theorem OPTION_MAP2_ADD_SOME_0 (x : Option Nat) : OPTION_MAP2 HAdd.hAdd x (some 0) = x := by
  cases x <;> rfl

/- HOL4: OPTION_MAP2 MAX (OPTION_MAP2 MAX x y) y = OPTION_MAP2 MAX x y -/
theorem OPTION_MAP2_MAX_CANCEL (x : Option Nat) (y : Option Nat) :
    OPTION_MAP2 MAX (OPTION_MAP2 MAX x y) y = OPTION_MAP2 MAX x y := by
  cases x <;> cases y <;> simp [OPTION_MAP2, MAX]
  split <;> simp_all <;> omega

/- HOL4: OPTION_MAP2 f NONE y = NONE ∧ OPTION_MAP2 f x NONE = NONE -/
theorem OPTION_MAP2_NONE {α β γ : Type} (f : β → γ → α) (y : Option γ) (x : Option β) :
    OPTION_MAP2 f none y = none ∧ OPTION_MAP2 f x none = none := by
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

/- HOL4: the x NONE = x -/
theorem the_NONE {α : Type} (x : α) : the x none = x := by
  rfl

/- HOL4: (initial_state f c co cc pe aw ts l ss k).clock = k ∧ (initial_state f c co cc pe aw ts l ss k).arch_width = aw ∧
  isEmpty (initial_state f c co cc pe aw ts l ss k).locals ∧ (initial_state f c co cc pe aw ts l ss k).code = c ∧
  (initial_state f c co cc pe aw ts l ss k).ffi = f ∧ (initial_state f c co cc pe aw ts l ss k).compile_oracle = co ∧
  (initial_state f c co cc pe aw ts l ss k).compile = cc ∧ (initial_state f c co cc pe aw ts l ss k).stack = [] ∧
  (initial_state f c co cc pe aw ts l ss k).peak_heap_length = 0 -/
theorem initial_state_simp {α β : Type} [Nonempty α] [Nonempty β] (f : ffi_state β) (c : spt (Nat × prog × metadata)) (co : Nat → α × List (Nat × Nat × prog × metadata)) (cc : α → List (Nat × Nat × prog × metadata) → Option (mlstring × List (word (Fin 64)) × α)) (pe : Nat → Nat → Prop) (aw : arch_width) (ts : Prop) (l : limits) (ss : spt Nat) (k : Nat) :
    state.clock (initial_state f c co cc pe aw ts l ss k) = k ∧
      state.arch_width (initial_state f c co cc pe aw ts l ss k) = aw ∧
        state.locals (initial_state f c co cc pe aw ts l ss k) = LN ∧
          state.code (initial_state f c co cc pe aw ts l ss k) = c ∧
            state.ffi (initial_state f c co cc pe aw ts l ss k) = f ∧
              state.compile_oracle (initial_state f c co cc pe aw ts l ss k) = co ∧
                state.compile (initial_state f c co cc pe aw ts l ss k) = cc ∧
                  state.stack (initial_state f c co cc pe aw ts l ss k) = [] ∧
                    state.peak_heap_length (initial_state f c co cc pe aw ts l ss k) = 0 := by
  repeat' first | constructor | rfl

/- HOL4: initial_state f c co cc pe aw ts l ss k with clock := k' = initial_state f c co cc pe aw ts l ss k' ∧
  initial_state f c co cc pe aw ts l ss k with stack := [] = initial_state f c co cc pe aw ts l ss k ∧
  initial_state f c co cc pe aw ts l ss k with locals := LN = initial_state f c co cc pe aw ts l ss k -/
theorem initial_state_with_simp {α β : Type} [Nonempty α] [Nonempty β] (k' : Nat) (f : ffi_state β) (c : spt (Nat × prog × metadata)) (co : Nat → α × List (Nat × Nat × prog × metadata)) (cc : α → List (Nat × Nat × prog × metadata) → Option (mlstring × List (word (Fin 64)) × α)) (pe : Nat → Nat → Prop) (aw : arch_width) (ts : Prop) (l : limits) (ss : spt Nat) (k : Nat) :
    { initial_state f c co cc pe aw ts l ss k with clock := k' } = initial_state f c co cc pe aw ts l ss k' ∧
      { initial_state f c co cc pe aw ts l ss k with stack := [] } = initial_state f c co cc pe aw ts l ss k ∧
        { initial_state f c co cc pe aw ts l ss k with locals := LN } = initial_state f c co cc pe aw ts l ss k := by
  exact ⟨rfl, rfl, rfl⟩

/- HOL4: (do_stack op vs s).locals = s.locals ∧ (do_stack op vs s).locals_size = s.locals_size ∧
  (do_stack op vs s).stack = s.stack ∧ (do_stack op vs s).stack_frame_sizes = s.stack_frame_sizes ∧
  (do_stack op vs s).global = s.global ∧ (do_stack op vs s).handler = s.handler ∧ (do_stack op vs s).refs = s.refs ∧
  (do_stack op vs s).compile = s.compile ∧ (do_stack op vs s).clock = s.clock ∧ (do_stack op vs s).code = s.code ∧
  (do_stack op vs s).ffi = s.ffi ∧ (do_stack op vs s).space = s.space ∧ (do_stack op vs s).tstamps = s.tstamps ∧
  (do_stack op vs s).limits = s.limits ∧ (do_stack op vs s).peak_heap_length = s.peak_heap_length ∧
  (do_stack op vs s).compile_oracle = s.compile_oracle ∧ (do_stack op vs s).ptr_eq_oracle = s.ptr_eq_oracle -/
theorem do_stack_const {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) :
    state.locals (do_stack op vs s) = state.locals s ∧
      state.locals_size (do_stack op vs s) = state.locals_size s ∧
        state.stack (do_stack op vs s) = state.stack s ∧
          state.stack_frame_sizes (do_stack op vs s) = state.stack_frame_sizes s ∧
            state.global (do_stack op vs s) = state.global s ∧
              state.handler (do_stack op vs s) = state.handler s ∧
                state.refs (do_stack op vs s) = state.refs s ∧
                  state.compile (do_stack op vs s) = state.compile s ∧
                    state.clock (do_stack op vs s) = state.clock s ∧
                      state.code (do_stack op vs s) = state.code s ∧
                        state.ffi (do_stack op vs s) = state.ffi s ∧
                          state.space (do_stack op vs s) = state.space s ∧
                            state.tstamps (do_stack op vs s) = state.tstamps s ∧
                              state.limits (do_stack op vs s) = state.limits s ∧
                                state.peak_heap_length (do_stack op vs s) = state.peak_heap_length s ∧
                                  state.compile_oracle (do_stack op vs s) = state.compile_oracle s ∧
                                    state.ptr_eq_oracle (do_stack op vs s) = state.ptr_eq_oracle s := by
  repeat' first | constructor | rfl

/- HOL4: Boolv b1 = Boolv b2 ⇔ (b1 ⇔ b2) -/
theorem Boolv_11 (b1 : Prop) (b2 : Prop) : (Boolv b1 = Boolv b2) = (b1 = b2) := by
  by_cases h₁ : b1 <;> by_cases h₂ : b2 <;>
    simp [Boolv, backend_common.bool_to_tag, backend_common.true_tag, backend_common.false_tag, h₁, h₂]

/- HOL4: s with locals := s.locals = s -/
theorem with_same_locals {α β : Type} (s : state α β) : { s with locals := state.locals s } = s := by
  rfl

/- HOL4: ∀vs a t2. var_corr a vs t2 ⇒ get_vars vs t2 = SOME a -/
theorem get_vars_thm {α : Type} (vs : List Nat) (a : List α) (t2 : spt α) :
    var_corr a vs t2 → get_vars vs t2 = some a := by
  unfold var_corr
  induction vs generalizing a with
  | nil => cases a <;> simp [LIST_REL, get_vars]
  | cons v vs ih =>
    cases a with
    | nil => simp [LIST_REL]
    | cons x xs =>
      simp only [LIST_REL]
      rintro ⟨hv, ht⟩
      simp [get_vars, hv, ih xs ht]

/- HOL4: ∀l1 l2 s.
    get_vars (l1 ++ l2) s = OPTION_BIND (get_vars l1 s) (λy1. OPTION_BIND (get_vars l2 s) (λy2. SOME (y1 ++ y2))) -/
theorem get_vars_append {α : Type} (l1 : List Nat) (l2 : List Nat) (s : spt α) :
    get_vars (APPEND l1 l2) s =
      OPTION_BIND (get_vars l1 s) fun y1 => OPTION_BIND (get_vars l2 s) fun y2 => some (APPEND y1 y2) := by
  induction l1 with
  | nil => cases h : get_vars l2 s <;> simp [APPEND, get_vars, h, OPTION_BIND]
  | cons a l ih =>
    rw [show APPEND (a :: l) l2 = a :: APPEND l l2 from rfl, get_vars, ih, get_vars]
    cases get_var a s <;> cases get_vars l s <;> cases get_vars l2 s <;> rfl

/- HOL4: ∀ls s ys. get_vars ls s = SOME ys ⇒ get_vars (REVERSE ls) s = SOME (REVERSE ys) -/
theorem get_vars_reverse {α : Type} (ls : List Nat) (s : spt α) (ys : List α) :
    get_vars ls s = some ys → get_vars (REVERSE ls) s = some (REVERSE ys) := by
  induction ls generalizing ys with
  | nil => simp [get_vars]
  | cons a l ih =>
    rw [get_vars]
    cases ha : get_var a s <;> cases ht : get_vars l s <;> simp only [Option.some.injEq, reduceCtorEq, false_implies]
    rintro rfl
    rw [show REVERSE (a :: l) = APPEND (REVERSE l) [a] from List.reverse_cons,
      get_vars_append, ih _ ht]
    simp [OPTION_BIND, get_vars, ha, REVERSE, APPEND]

/- HOL4: ∀args s1 s2. EVERY (λa. lookup a s1 = lookup a s2) args ⇒ get_vars args s1 = get_vars args s2 -/
theorem EVERY_get_vars {α : Type} (args : List Nat) (s1 : spt α) (s2 : spt α) :
    EVERY (fun a => lookup a s1 = lookup a s2) args → get_vars args s1 = get_vars args s2 := by
  induction args with
  | nil => simp [get_vars]
  | cons a l ih =>
    rw [EVERY]
    rintro ⟨h, ht⟩
    simp only [get_vars, get_var, h, ih ht]

/- HOL4: ∀args x s vs. MEM x args ∧ get_vars args s = SOME vs ⇒ x ∈ domain s -/
theorem get_vars_IMP_domain {α : Type} (args : List Nat) (x : Nat) (s : spt α) (vs : List α) :
    MEM x args ∧ get_vars args s = some vs → IN x (domain s) := by
  induction args generalizing vs with
  | nil => simp [MEM]
  | cons a l ih =>
    rintro ⟨hm, h⟩
    rw [get_vars, get_var] at h
    cases ha : lookup a s <;> cases ht : get_vars l s <;> simp [ha, ht] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (Aux.domain_iff s _).mpr ⟨_, ha⟩
    · exact ih _ ⟨hm, ht⟩

/- HOL4: cut_state_opt x (y with stack := z) = OPTION_MAP (λs. s with stack := z) (cut_state_opt x y) ∧
  cut_state_opt x (y with clock := k) = OPTION_MAP (λs. s with clock := k) (cut_state_opt x y) ∧
  cut_state_opt x (y with locals_size := lsz) = OPTION_MAP (λs. s with locals_size := lsz) (cut_state_opt x y) ∧
  cut_state_opt x (y with ptr_eq_oracle := pe) = OPTION_MAP (λs. s with ptr_eq_oracle := pe) (cut_state_opt x y) -/
theorem cut_state_opt_with_const {α β : Type} (x : Option (spt Unit)) (z : List stack) (y : state α β) (k : Nat) (lsz : Option Nat) (pe : Nat → Nat → Prop) :
    cut_state_opt x { y with stack := z } = OPTION_MAP (fun s => { s with stack := z }) (cut_state_opt x y) ∧
      cut_state_opt x { y with clock := k } = OPTION_MAP (fun s => { s with clock := k }) (cut_state_opt x y) ∧
        cut_state_opt x { y with locals_size := lsz } =
            OPTION_MAP (fun s => { s with locals_size := lsz }) (cut_state_opt x y) ∧
          cut_state_opt x { y with ptr_eq_oracle := pe } =
            OPTION_MAP (fun s => { s with ptr_eq_oracle := pe }) (cut_state_opt x y) := by
  cases x with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some names =>
    simp only [cut_state_opt, cut_state]
    cases cut_env names y.locals <;> exact ⟨rfl, rfl, rfl, rfl⟩

/- HOL4: ∃sf hp.
    consume_space k (add_space (t with locals := env1) k) =
    SOME (t with <|locals := env1; space := 0; safe_for_space := sf; peak_heap_length := hp|>) -/
theorem consume_space_add_space {α β : Type} (k : Nat) (env1 : spt v) (t : state α β) :
    ∃ sf hp,
      consume_space k (add_space { t with locals := env1 } k) =
        some { t with locals := env1, space := 0, safe_for_space := sf, peak_heap_length := hp } := by
  simp only [consume_space, add_space, Nat.lt_irrefl, if_false, Nat.sub_self]
  exact ⟨_, _, rfl⟩

/- HOL4: consume_space x (y with stack := z) = OPTION_MAP (λs. s with stack := z) (consume_space x y) -/
theorem consume_space_with_stack {β α : Type} (x : Nat) (z : List stack) (y : state α β) :
    consume_space x { y with stack := z } = OPTION_MAP (fun s => { s with stack := z }) (consume_space x y) := by
  simp only [consume_space]
  split <;> rfl

/- HOL4: consume_space x (y with locals := z) = OPTION_MAP (λs. s with locals := z) (consume_space x y) -/
theorem consume_space_with_locals {β α : Type} (x : Nat) (z : spt v) (y : state α β) :
    consume_space x { y with locals := z } = OPTION_MAP (fun s => { s with locals := z }) (consume_space x y) := by
  simp only [consume_space]
  split <;> rfl

/- HOL4: do_app op vs (s with stack := z) =
  map_result
    (λ(x,y).
       (x,
        y with
        <|stack := z; safe_for_space := do_app_safe op vs (s with stack := z); stack_max := (do_stack op vs (s with stack := z)).stack_max;
          peak_heap_length := do_app_peak op vs (s with stack := z)|>)) I (do_app op vs s) -/
theorem do_app_with_stack {β α : Type} (op : closLang.op) (vs : List v) (z : List stack) (s : state α β) :
    do_app op vs { s with stack := z } =
      map_result
        (fun (x, y) =>
          (x,
            { y with
              stack := z, stack_max := state.stack_max (do_stack op vs { s with stack := z }),
              safe_for_space :=
                if allowed_op op (LENGTH vs) then
                  (if op_space_reset op then
                      state.safe_for_space { s with stack := z } ∧
                        no_thunks_in_refs (state.refs { s with stack := z }) ∧
                          size_of_heap_args vs { s with stack := z } + space_consumed { s with stack := z } op vs ≤
                            limits.heap_limit (state.limits { s with stack := z })
                    else state.safe_for_space { s with stack := z }) ∧
                    lim_safe (state.limits { s with stack := z }) op vs ∧
                      the False
                        (OPTION_MAP (GT.gt (limits.stack_limit (state.limits { s with stack := z })))
                          (OPTION_MAP2 HAdd.hAdd
                            (stack_consumed (state.stack_frame_sizes { s with stack := z })
                              (state.limits { s with stack := z }) op vs)
                            (OPTION_MAP2 HAdd.hAdd (size_of_stack (state.stack { s with stack := z }))
                              (state.locals_size { s with stack := z }))))
                else False,
              peak_heap_length :=
                if op = Install then state.peak_heap_length { s with stack := z }
                else
                  if IN op (LIST_TO_SET [IntOp closLang.Greater, IntOp GreaterEq]) then
                    state.peak_heap_length { s with stack := z }
                  else
                    if op_space_reset op then
                      MAX (state.peak_heap_length { s with stack := z })
                        (size_of_heap_args vs { s with stack := z } + space_consumed { s with stack := z } op vs)
                    else state.peak_heap_length { s with stack := z } }))
        I (do_app op vs s) := by
  refine Aux.M17PartN.appMap op vs s { s with stack := z }
    (fun u => { Aux.M17PartN.post op vs { s with stack := z } u with locals := u.locals, locals_size := u.locals_size }) ?_
  rintro u ⟨_, _, hl, _, _, hz⟩
  simp only [Aux.M17PartN.post, Aux.M17PartN.frame, hl, hz]

/- HOL4: do_app op vs (s with <|locals_size := lsz; stack := z|>) =
  map_result
    (λ(x,y).
       (x,
        y with
        <|stack := z; locals_size := lsz; safe_for_space := do_app_safe op vs (s with <|locals_size := lsz; stack := z|>);
          stack_max := (do_stack op vs (s with <|locals_size := lsz; stack := z|>)).stack_max;
          peak_heap_length := do_app_peak op vs (s with <|locals_size := lsz; stack := z|>)|>)) I (do_app op vs s) -/
theorem do_app_with_stack_and_locals {β α : Type} (op : closLang.op) (vs : List v) (lsz : Option Nat) (z : List stack) (s : state α β) :
    do_app op vs { s with locals_size := lsz, stack := z } =
      map_result
        (fun (x, y) =>
          (x,
            { y with
              locals_size := lsz, stack := z,
              stack_max := state.stack_max (do_stack op vs { s with locals_size := lsz, stack := z }),
              safe_for_space :=
                if allowed_op op (LENGTH vs) then
                  (if op_space_reset op then
                      state.safe_for_space { s with locals_size := lsz, stack := z } ∧
                        no_thunks_in_refs (state.refs { s with locals_size := lsz, stack := z }) ∧
                          size_of_heap_args vs { s with locals_size := lsz, stack := z } +
                              space_consumed { s with locals_size := lsz, stack := z } op vs ≤
                            limits.heap_limit (state.limits { s with locals_size := lsz, stack := z })
                    else state.safe_for_space { s with locals_size := lsz, stack := z }) ∧
                    lim_safe (state.limits { s with locals_size := lsz, stack := z }) op vs ∧
                      the False
                        (OPTION_MAP (GT.gt (limits.stack_limit (state.limits { s with locals_size := lsz, stack := z })))
                          (OPTION_MAP2 HAdd.hAdd
                            (stack_consumed (state.stack_frame_sizes { s with locals_size := lsz, stack := z })
                              (state.limits { s with locals_size := lsz, stack := z }) op vs)
                            (OPTION_MAP2 HAdd.hAdd (size_of_stack (state.stack { s with locals_size := lsz, stack := z }))
                              (state.locals_size { s with locals_size := lsz, stack := z }))))
                else False,
              peak_heap_length :=
                if op = Install then state.peak_heap_length { s with locals_size := lsz, stack := z }
                else
                  if IN op (LIST_TO_SET [IntOp closLang.Greater, IntOp GreaterEq]) then
                    state.peak_heap_length { s with locals_size := lsz, stack := z }
                  else
                    if op_space_reset op then
                      MAX (state.peak_heap_length { s with locals_size := lsz, stack := z })
                        (size_of_heap_args vs { s with locals_size := lsz, stack := z } +
                          space_consumed { s with locals_size := lsz, stack := z } op vs)
                    else state.peak_heap_length { s with locals_size := lsz, stack := z } }))
        I (do_app op vs s) := by
  refine Aux.M17PartN.appMap op vs s { s with locals_size := lsz, stack := z }
    (fun u => { Aux.M17PartN.post op vs { s with locals_size := lsz, stack := z } u with locals := u.locals }) ?_
  rintro u ⟨_, _, hl, _, _, _⟩
  simp only [Aux.M17PartN.post, Aux.M17PartN.frame, hl]

/- HOL4: do_app_aux op vs (s with space := z) = map_result (λ(x,y). (x,y with space := z)) I (do_app_aux op vs s) -/
theorem do_app_aux_with_space {α β : Type} (op : closLang.op) (vs : List v) (z : Nat) (s : state α β) :
    do_app_aux op vs { s with space := z } = map_result (fun (x, y) => (x, { y with space := z })) I (do_app_aux op vs s) := by
  refine Aux.M17PartN.auxMap op vs s { s with space := z }
    (fun u => { u with space := z }) ?_
  rintro u ⟨hs, _, hl, _, _, hz, hm, hp, hh⟩
  simp only [Aux.M17PartN.patch, id, hs, hl, hz, hm, hh]

/- HOL4: do_app_aux op vs (s with locals := z) = map_result (λ(x,y). (x,y with locals := z)) I (do_app_aux op vs s) -/
theorem do_app_aux_with_locals {α β : Type} (op : closLang.op) (vs : List v) (z : spt v) (s : state α β) :
    do_app_aux op vs { s with locals := z } =
      map_result (fun (x, y) => (x, { y with locals := z })) I (do_app_aux op vs s) := by
  refine Aux.M17PartN.auxMap op vs s { s with locals := z }
    (fun u => { u with locals := z }) ?_
  rintro u ⟨hs, _, hl, _, _, hz, hm, hp, hh⟩
  simp only [Aux.M17PartN.patch, id, hs, hz, hm, hp, hh]

/- HOL4: do_app op vs (s with locals := z) =
  map_result
    (λ(x,y).
       (x,
        y with
        <|locals := z; safe_for_space := do_app_safe op vs (s with locals := z);
          stack_max := (do_stack op vs (s with locals := z)).stack_max;
          peak_heap_length := do_app_peak op vs (s with locals := z)|>)) I (do_app op vs s) -/
theorem do_app_with_locals {α β : Type} (op : closLang.op) (vs : List v) (z : spt v) (s : state α β) :
    do_app op vs { s with locals := z } =
      map_result
        (fun (x, y) =>
          (x,
            { y with
              locals := z, stack_max := state.stack_max (do_stack op vs { s with locals := z }),
              safe_for_space :=
                if allowed_op op (LENGTH vs) then
                  (if op_space_reset op then
                      state.safe_for_space { s with locals := z } ∧
                        no_thunks_in_refs (state.refs { s with locals := z }) ∧
                          size_of_heap_args vs { s with locals := z } + space_consumed { s with locals := z } op vs ≤
                            limits.heap_limit (state.limits { s with locals := z })
                    else state.safe_for_space { s with locals := z }) ∧
                    lim_safe (state.limits { s with locals := z }) op vs ∧
                      the False
                        (OPTION_MAP (GT.gt (limits.stack_limit (state.limits { s with locals := z })))
                          (OPTION_MAP2 HAdd.hAdd
                            (stack_consumed (state.stack_frame_sizes { s with locals := z })
                              (state.limits { s with locals := z }) op vs)
                            (OPTION_MAP2 HAdd.hAdd (size_of_stack (state.stack { s with locals := z }))
                              (state.locals_size { s with locals := z }))))
                else False,
              peak_heap_length :=
                if op = Install then state.peak_heap_length { s with locals := z }
                else
                  if IN op (LIST_TO_SET [IntOp closLang.Greater, IntOp GreaterEq]) then
                    state.peak_heap_length { s with locals := z }
                  else
                    if op_space_reset op then
                      MAX (state.peak_heap_length { s with locals := z })
                        (size_of_heap_args vs { s with locals := z } + space_consumed { s with locals := z } op vs)
                    else state.peak_heap_length { s with locals := z } }))
        I (do_app op vs s) := by
  refine Aux.M17PartN.appMap op vs s { s with locals := z }
    (fun u => { Aux.M17PartN.post op vs { s with locals := z } u with stack := u.stack, locals_size := u.locals_size }) ?_
  rintro u ⟨hs, _, _, _, _, hz⟩
  simp only [Aux.M17PartN.post, Aux.M17PartN.frame, hs, hz]

/- HOL4: do_app_aux op vs s = Rerr e ⇒ e = Rabort Rtype_error ∨ ∃i x. op = FFI i ∧ e = Rabort (Rffi_error x) -/
theorem do_app_aux_err {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) :
    do_app_aux op vs s = Rerr e → e = Rabort Rtype_error ∨ ∃ i x, op = FFI i ∧ e = Rabort (Rffi_error x) := by
  intro h
  have he := Aux.M17PartN.auxSpec op vs s s id (Or.inl rfl)
  rw [h] at he
  exact he.1

/- HOL4: do_app_aux op vs x = Rval (y,z) ⇒
  z.stack = x.stack ∧ z.handler = x.handler ∧ z.locals = x.locals ∧ z.clock = x.clock ∧ z.compile = x.compile -/
theorem do_app_aux_const {α β : Type} (op : closLang.op) (vs : List v) (x : state α β) (y : v) (z : state α β) :
    do_app_aux op vs x = Rval (y, z) →
      state.stack z = state.stack x ∧
        state.handler z = state.handler x ∧
          state.locals z = state.locals x ∧ state.clock z = state.clock x ∧ state.compile z = state.compile x := by
  intro h
  have hc := Aux.M17PartN.auxSpec op vs x x id (Or.inl rfl)
  rw [h] at hc
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, _⟩, _⟩ := hc
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/- HOL4: do_app op vs s = Rerr e ⇒ e = Rabort Rtype_error ∨ ∃i x. op = FFI i ∧ e = Rabort (Rffi_error x) -/
theorem do_app_err {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) :
    do_app op vs s = Rerr e → e = Rabort Rtype_error ∨ ∃ i x, op = FFI i ∧ e = Rabort (Rffi_error x) := by
  intro h
  have he := Aux.M17PartN.runSpec op vs s s
  rw [h] at he
  exact he.1

/- HOL4: do_app op vs x = Rval (y,z) ⇒
  z.stack = x.stack ∧ z.handler = x.handler ∧ z.locals = x.locals ∧ z.clock = x.clock ∧ z.compile = x.compile -/
theorem do_app_const {α β : Type} (op : closLang.op) (vs : List v) (x : state α β) (y : v) (z : state α β) :
    do_app op vs x = Rval (y, z) →
      state.stack z = state.stack x ∧
        state.handler z = state.handler x ∧
          state.locals z = state.locals x ∧ state.clock z = state.clock x ∧ state.compile z = state.compile x := by
  intro h
  have hc := Aux.M17PartN.runSpec op vs x x
  rw [h] at hc
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, _⟩, _⟩ := hc
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/- HOL4: do_app op x s = Rval (q,r) ⇒
  do_app op x (s with locals := extra) =
  Rval
    (q,
     r with
     <|locals := extra; safe_for_space := do_app_safe op x (s with locals := extra);
       stack_max := (do_stack op x (s with locals := extra)).stack_max;
       peak_heap_length := do_app_peak op x (s with locals := extra)|>) -/
theorem do_app_locals {α β : Type} (op : closLang.op) (x : List v) (s : state α β) (q : v) (r : state α β) (extra : spt v) :
    do_app op x s = Rval (q, r) →
      do_app op x { s with locals := extra } =
        Rval
          (q,
            { r with
              locals := extra, stack_max := state.stack_max (do_stack op x { s with locals := extra }),
              safe_for_space :=
                if allowed_op op (LENGTH x) then
                  (if op_space_reset op then
                      state.safe_for_space { s with locals := extra } ∧
                        no_thunks_in_refs (state.refs { s with locals := extra }) ∧
                          size_of_heap_args x { s with locals := extra } +
                              space_consumed { s with locals := extra } op x ≤
                            limits.heap_limit (state.limits { s with locals := extra })
                    else state.safe_for_space { s with locals := extra }) ∧
                    lim_safe (state.limits { s with locals := extra }) op x ∧
                      the False
                        (OPTION_MAP (GT.gt (limits.stack_limit (state.limits { s with locals := extra })))
                          (OPTION_MAP2 HAdd.hAdd
                            (stack_consumed (state.stack_frame_sizes { s with locals := extra })
                              (state.limits { s with locals := extra }) op x)
                            (OPTION_MAP2 HAdd.hAdd (size_of_stack (state.stack { s with locals := extra }))
                              (state.locals_size { s with locals := extra }))))
                else False,
              peak_heap_length :=
                if op = Install then state.peak_heap_length { s with locals := extra }
                else
                  if IN op (LIST_TO_SET [IntOp closLang.Greater, IntOp GreaterEq]) then
                    state.peak_heap_length { s with locals := extra }
                  else
                    if op_space_reset op then
                      MAX (state.peak_heap_length { s with locals := extra })
                        (size_of_heap_args x { s with locals := extra } + space_consumed { s with locals := extra } op x)
                    else state.peak_heap_length { s with locals := extra } }) := by
  intro h
  rw [do_app_with_locals, h]
  rfl

/- HOL4: do_space op vs s =
  if op_space_reset op then
    SOME (s with <|space := 0; safe_for_space := do_space_safe op vs s; peak_heap_length := do_space_peak op vs s|>)
  else consume_space (op_space_req op (LENGTH vs)) s -/
theorem do_space_alt {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) :
    do_space op vs s =
      if op_space_reset op then
        some
          { s with
            space := 0,
            safe_for_space :=
              if op_space_reset op then
                state.safe_for_space s ∧
                  no_thunks_in_refs (state.refs s) ∧
                    size_of_heap_args vs s + space_consumed s op vs ≤ limits.heap_limit (state.limits s)
              else state.safe_for_space s,
            peak_heap_length :=
              if op_space_reset op then MAX (state.peak_heap_length s) (size_of_heap_args vs s + space_consumed s op vs)
              else state.peak_heap_length s }
      else consume_space (op_space_req op (LENGTH vs)) s := by
  unfold do_space
  split
  · rfl
  · split
    · rename_i h
      simp [h, consume_space]
    · rfl

/- HOL4: evaluate (Seq c Skip,s) = evaluate (c,s) -/
theorem Seq_Skip {α β : Type} (c : prog) (s : state α β) :
    evaluate (dataLang.Seq c Skip, s) = evaluate (c, s) := by
  rw [evaluate, dataSem.evaluateAux_fix_clock]
  rcases evaluate (c, s) with ⟨_ | r, t⟩ <;> simp [evaluate]

/- HOL4: ∀c s. evaluate_safe c s ⇔ (SND (evaluate (c,s))).safe_for_space -/
theorem evaluate_safe_alt {α β : Type} (c : prog) (s : state α β) :
    evaluate_safe c s = state.safe_for_space (Prod.snd (evaluate (c, s))) := by
  rfl

/- HOL4: ∀c s. evaluate_peak c s = (SND (evaluate (c,s))).peak_heap_length -/
theorem evaluate_peak_alt {α β : Type} (c : prog) (s : state α β) :
    evaluate_peak c s = state.peak_heap_length (Prod.snd (evaluate (c, s))) := by
  rfl

/- HOL4: ∀s safe. size_of_heap (s with safe_for_space := safe) = size_of_heap s -/
theorem size_of_heap_with_safe {α β : Type} (s : state α β) (safe : Prop) :
    size_of_heap { s with safe_for_space := safe } = size_of_heap s := by
  rfl

/- HOL4: ∀op vs s q s' safe peak.
    do_app_aux op vs s = Rval (q,s') ⇒
    ∃safe' peak'.
      do_app_aux op vs (s with <|safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_aux_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (safe : Prop) (peak : Nat) :
    do_app_aux op vs s = Rval (q, s') →
      ∃ safe' peak',
        do_app_aux op vs { s with safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with safe_for_space := safe', peak_heap_length := peak' }) := by
  intro h
  obtain ⟨hl, hm, hs, hf, hi, hp⟩ := Aux.M17PartO.aux_frame op vs s q s' h
  obtain ⟨newSafe, hx⟩ := Aux.M17PartO.aux_success op vs s q s'
    s.locals_size s.stack_max s.stack s.stack_frame_sizes s.limits safe peak h
  exact ⟨newSafe, peak, by simpa only [hl, hm, hs, hf, hi] using hx⟩

/- HOL4: ∀op vs s q s' safe peak.
    do_app op vs s = Rval (q,s') ⇒
    ∃new_safe new_peak.
      do_app op vs (s with <|safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|safe_for_space := new_safe; peak_heap_length := new_peak|>) -/
theorem do_app_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ new_safe new_peak,
        do_app op vs { s with safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with safe_for_space := new_safe, peak_heap_length := new_peak }) := by
  intro h
  obtain ⟨hl, hs, hf, hi, hm⟩ := Aux.M17PartO.app_frame op vs s q s' h
  obtain ⟨newSafe, newPeak, newMax, hx⟩ := Aux.M17PartO.app_success op vs s q s'
    s.locals_size s.stack_max s.stack s.stack_frame_sizes s.limits safe peak h
  have hm' := (Aux.M17PartO.app_frame op vs _ q _ hx).2.2.2.2
  change newMax = Aux.M17PartO.app_max op vs s at hm'
  have he : newMax = s'.stack_max := hm'.trans hm.symm
  exact ⟨newSafe, newPeak, by simpa only [Aux.M17PartO.edit, hl, hs, hf, hi, he] using hx⟩

/- HOL4: ∀op vs s e safe peak.
    do_app op vs s = Rerr e ⇒ do_app op vs (s with <|safe_for_space := safe; peak_heap_length := peak|>) = Rerr e -/
theorem do_app_err_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rerr e → do_app op vs { s with safe_for_space := safe, peak_heap_length := peak } = Rerr e := by
  intro h
  exact Aux.M17PartO.app_error op vs s e s.locals_size s.stack_max s.stack
    s.stack_frame_sizes s.limits safe peak h

/- HOL4: ∀op vs s q s' lss smx safe peak.
    do_app op vs s = Rval (q,s') ⇒
    ∃safe' peak' lss' smx'.
      do_app op vs (s with <|locals_size := lss; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|locals_size := lss'; stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_lss_sm_safe_peak_swap_aux {β α : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lss : Option Nat) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ safe' peak' lss' smx',
        do_app op vs { s with locals_size := lss, stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with locals_size := lss', stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  intro h
  obtain ⟨hl, hs, hf, hi, hm⟩ := Aux.M17PartO.app_frame op vs s q s' h
  obtain ⟨newSafe, newPeak, newMax, hx⟩ := Aux.M17PartO.app_success op vs s q s'
    lss smx s.stack s.stack_frame_sizes s.limits safe peak h
  exact ⟨newSafe, newPeak, lss, newMax,
    by simpa only [Aux.M17PartO.edit, hs, hf, hi] using hx⟩

/- HOL4: ∀op vs s q s' lss smx safe peak.
    do_app op vs s = Rval (q,s') ⇒
    ∃safe' peak' lss' smx'.
      do_app op vs (s with <|locals_size := lss; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|locals_size := lss'; stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_lss_sm_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lss : Option Nat) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ safe' peak' lss' smx',
        do_app op vs { s with locals_size := lss, stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with locals_size := lss', stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  exact do_app_lss_sm_safe_peak_swap_aux op vs s q s' lss smx safe peak

/- HOL4: ∀op vs s q s' smx safe peak.
    do_app op vs s = Rval (q,s') ⇒
    ∃safe' peak' smx'.
      do_app op vs (s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_sm_safe_peak_swap_aux {β α : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ safe' peak' smx',
        do_app op vs { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  intro h
  obtain ⟨hl, hs, hf, hi, hm⟩ := Aux.M17PartO.app_frame op vs s q s' h
  obtain ⟨newSafe, newPeak, newMax, hx⟩ := Aux.M17PartO.app_success op vs s q s'
    s.locals_size smx s.stack s.stack_frame_sizes s.limits safe peak h
  exact ⟨newSafe, newPeak, newMax,
    by simpa only [Aux.M17PartO.edit, hl, hs, hf, hi] using hx⟩

/- HOL4: ∀op vs s q s' smx safe peak.
    do_app op vs s = Rval (q,s') ⇒
    ∃safe' peak' smx'.
      do_app op vs (s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_sm_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ safe' peak' smx',
        do_app op vs { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  exact do_app_sm_safe_peak_swap_aux op vs s q s' smx safe peak

/- HOL4: ∀op vs s q s' smx safe peak.
    do_app_aux op vs s = Rval (q,s') ⇒
    ∃safe' peak' smx'.
      do_app_aux op vs (s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_aux_sm_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app_aux op vs s = Rval (q, s') →
      ∃ safe' peak' smx',
        do_app_aux op vs { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  intro h
  obtain ⟨hl, hm, hs, hf, hi, hp⟩ := Aux.M17PartO.aux_frame op vs s q s' h
  obtain ⟨newSafe, hx⟩ := Aux.M17PartO.aux_success op vs s q s'
    s.locals_size smx s.stack s.stack_frame_sizes s.limits safe peak h
  exact ⟨newSafe, peak, smx, by simpa only [hl, hs, hf, hi] using hx⟩

/- HOL4: ∀op vs s q s' lss smx safe peak.
    do_app_aux op vs s = Rval (q,s') ⇒
    ∃safe' peak' lss' smx'.
      do_app_aux op vs
        (s with <|locals_size := lss; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      Rval (q,s' with <|locals_size := lss'; stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem do_app_aux_lss_sm_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lss : Option Nat) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app_aux op vs s = Rval (q, s') →
      ∃ safe' peak' lss' smx',
        do_app_aux op vs
            { s with locals_size := lss, stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
          Rval (q, { s' with locals_size := lss', stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  intro h
  obtain ⟨hl, hm, hs, hf, hi, hp⟩ := Aux.M17PartO.aux_frame op vs s q s' h
  obtain ⟨newSafe, hx⟩ := Aux.M17PartO.aux_success op vs s q s'
    lss smx s.stack s.stack_frame_sizes s.limits safe peak h
  exact ⟨newSafe, peak, lss, smx, by simpa only [hs, hf, hi] using hx⟩

/- HOL4: ∀op vs s e lss smx safe peak.
    do_app op vs s = Rerr e ⇒
    do_app op vs (s with <|locals_size := lss; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
    Rerr e -/
theorem do_app_err_lss_sm_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) (lss : Option Nat) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rerr e →
      do_app op vs { s with locals_size := lss, stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
        Rerr e := by
  intro h
  exact Aux.M17PartO.app_error op vs s e lss smx s.stack
    s.stack_frame_sizes s.limits safe peak h

/- HOL4: ∀op vs s e smx safe peak.
    do_app op vs s = Rerr e ⇒
    do_app op vs (s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) = Rerr e -/
theorem do_app_err_sm_safe_peak_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    do_app op vs s = Rerr e →
      do_app op vs { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak } = Rerr e := by
  intro h
  exact Aux.M17PartO.app_error op vs s e s.locals_size smx s.stack
    s.stack_frame_sizes s.limits safe peak h

/- HOL4: ∀op vs s q s' lss stk stfrm.
    do_app op vs s = Rval (q,s') ⇒
    ∃ss pk smx.
      do_app op vs (s with <|locals_size := lss; stack := stk; stack_frame_sizes := stfrm|>) =
      Rval
        (q,
         s' with
         <|locals_size := lss; stack := stk; stack_frame_sizes := if op = Install then LN else stfrm; stack_max := smx; safe_for_space := ss;
           peak_heap_length := pk|>) -/
theorem do_app_lss_stk_stfrm_swap_aux {β α : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lss : Option Nat) (stk : List stack) (stfrm : spt Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ ss pk smx,
        do_app op vs { s with locals_size := lss, stack := stk, stack_frame_sizes := stfrm } =
          Rval
            (q,
              { s' with
                locals_size := lss, stack := stk, stack_max := smx,
                stack_frame_sizes := if op = Install then LN else stfrm, safe_for_space := ss, peak_heap_length := pk }) := by
  intro h
  obtain ⟨hl, hs, hf, hi, hm⟩ := Aux.M17PartO.app_frame op vs s q s' h
  obtain ⟨newSafe, newPeak, newMax, hx⟩ := Aux.M17PartO.app_success op vs s q s'
    lss s.stack_max stk stfrm s.limits s.safe_for_space s.peak_heap_length h
  exact ⟨newSafe, newPeak, newMax, by simpa only [Aux.M17PartO.edit, hi] using hx⟩

/- HOL4: ∀op vs s q s' lss stk stfrm.
    do_app op vs s = Rval (q,s') ⇒
    ∃ss pk smx.
      do_app op vs (s with <|locals_size := lss; stack := stk; stack_frame_sizes := stfrm|>) =
      Rval
        (q,
         s' with
         <|locals_size := lss; stack := stk; stack_frame_sizes := if op = Install then LN else stfrm; stack_max := smx;
           safe_for_space := ss; peak_heap_length := pk|>) -/
theorem do_app_lss_stk_stfrm_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lss : Option Nat) (stk : List stack) (stfrm : spt Nat) :
    do_app op vs s = Rval (q, s') →
      ∃ ss pk smx,
        do_app op vs { s with locals_size := lss, stack := stk, stack_frame_sizes := stfrm } =
          Rval
            (q,
              { s' with
                locals_size := lss, stack := stk, stack_max := smx,
                stack_frame_sizes := if op = Install then LN else stfrm, safe_for_space := ss, peak_heap_length := pk }) := by
  exact do_app_lss_stk_stfrm_swap_aux op vs s q s' lss stk stfrm

/- HOL4: ∀op vs s lss stk stfrm.
    do_app op vs s = Rerr e ⇒
    do_app op vs (s with <|locals_size := lss; stack := stk; stack_frame_sizes := stfrm|>) = Rerr e -/
theorem do_app_err_lss_stk_stfrm_swap {α β : Type} (e : error_result v) (op : closLang.op) (vs : List v) (s : state α β) (lss : Option Nat) (stk : List stack) (stfrm : spt Nat) :
    do_app op vs s = Rerr e →
      do_app op vs { s with locals_size := lss, stack := stk, stack_frame_sizes := stfrm } = Rerr e := by
  intro h
  exact Aux.M17PartO.app_error op vs s e lss s.stack_max stk stfrm
    s.limits s.safe_for_space s.peak_heap_length h

/- HOL4: ∀op vs s q s' lim.
    do_app op vs s = Rval (q,s') ⇒
    ∃safe peak smx. do_app op vs (s with limits := lim) = Rval (q,s' with <|limits := lim; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) -/
theorem do_app_lim_swap_aux {β α : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lim : limits) :
    do_app op vs s = Rval (q, s') →
      ∃ safe peak smx,
        do_app op vs { s with limits := lim } =
          Rval (q, { s' with stack_max := smx, limits := lim, safe_for_space := safe, peak_heap_length := peak }) := by
  intro h
  obtain ⟨hl, hs, hf, hi, hm⟩ := Aux.M17PartO.app_frame op vs s q s' h
  obtain ⟨newSafe, newPeak, newMax, hx⟩ := Aux.M17PartO.app_success op vs s q s'
    s.locals_size s.stack_max s.stack s.stack_frame_sizes lim s.safe_for_space s.peak_heap_length h
  exact ⟨newSafe, newPeak, newMax,
    by simpa only [Aux.M17PartO.edit, hl, hs, hf] using hx⟩

/- HOL4: ∀op vs s q s' lim.
    do_app op vs s = Rval (q,s') ⇒
    ∃safe peak smx.
      do_app op vs (s with limits := lim) =
      Rval (q,s' with <|limits := lim; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) -/
theorem do_app_lim_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (lim : limits) :
    do_app op vs s = Rval (q, s') →
      ∃ safe peak smx,
        do_app op vs { s with limits := lim } =
          Rval (q, { s' with stack_max := smx, limits := lim, safe_for_space := safe, peak_heap_length := peak }) := by
  exact do_app_lim_swap_aux op vs s q s' lim

/- HOL4: ∀op vs s e lim. do_app op vs s = Rerr e ⇒ do_app op vs (s with limits := lim) = Rerr e -/
theorem do_app_err_lim_swap {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) (lim : limits) :
    do_app op vs s = Rerr e → do_app op vs { s with limits := lim } = Rerr e := by
  intro h
  exact Aux.M17PartO.app_error op vs s e s.locals_size s.stack_max s.stack
    s.stack_frame_sizes lim s.safe_for_space s.peak_heap_length h

/- HOL4: size_of_stack (Env n l::stack) = OPTION_MAP2 $+ n (size_of_stack stack) ∧
  size_of_stack (Exc n v1 v2::stack) = OPTION_MAP2 $+ (OPTION_MAP ($+ 3) n) (size_of_stack stack) ∧
  size_of_stack [] = SOME 1 -/
theorem size_of_stack_eq (n : Option Nat) (l : spt v) (stack : List dataSem.stack) (v1 : spt v) (v2 : Nat) :
    size_of_stack (dataSem.stack.Env n l :: stack) = OPTION_MAP2 HAdd.hAdd n (size_of_stack stack) ∧
      size_of_stack (dataSem.stack.Exc n v1 v2 :: stack) =
          OPTION_MAP2 HAdd.hAdd (OPTION_MAP (HAdd.hAdd 3) n) (size_of_stack stack) ∧
        size_of_stack [] = some 1 := by
  exact ⟨rfl, rfl, rfl⟩

/- HOL4: cut_state_opt names_opt (s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
  OPTION_MAP (λt. t with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) (cut_state_opt names_opt s) -/
theorem cut_state_opt_with_swap {β α : Type} (names_opt : Option (spt Unit)) (smx : Option Nat) (safe : Prop) (peak : Nat) (s : state α β) :
    cut_state_opt names_opt { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
      OPTION_MAP (fun t => { t with stack_max := smx, safe_for_space := safe, peak_heap_length := peak })
        (cut_state_opt names_opt s) := by
  cases names_opt with
  | none => rfl
  | some names =>
    simp only [cut_state_opt]
    unfold cut_state
    cases cut_env names s.locals <;> rfl

/- HOL4: cut_state_opt names_opt s = SOME s2 ⇒ s2.stack_max = s.stack_max -/
theorem cut_state_opt_stack_max {β α : Type} (names_opt : Option (spt Unit)) (s : state α β) (s2 : state α β) :
    cut_state_opt names_opt s = some s2 → state.stack_max s2 = state.stack_max s := by
  cases names_opt with
  | none => intro h; cases h; rfl
  | some names =>
    simp only [cut_state_opt]
    unfold cut_state
    cases cut_env names s.locals <;> intro h <;> cases h
    rfl

/- HOL4: cut_state_opt names_opt s = SOME s2 ⇒
  s2 with <|stack_max := s.stack_max; safe_for_space := safe; peak_heap_length := peak|> = s2 with <|safe_for_space := safe; peak_heap_length := peak|> -/
theorem cut_state_opt_swap_input {β α : Type} (names_opt : Option (spt Unit)) (s : state α β) (s2 : state α β) (safe : Prop) (peak : Nat) :
    cut_state_opt names_opt s = some s2 →
      { s2 with stack_max := state.stack_max s, safe_for_space := safe, peak_heap_length := peak } =
        { s2 with safe_for_space := safe, peak_heap_length := peak } := by
  intro h
  rw [← cut_state_opt_stack_max names_opt s s2 h]

/- HOL4: ∀c s r s' fl smx safe peak.
    evaluate (c,s) = (r,s') ⇒
    if fl then
      (let
         s0 = s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>
       in
         ∃smx safe peak. evaluate (c,s0) = (r,s' with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>))
    else
      (let
         s0 = s with <|stack_max := s.stack_max; safe_for_space := safe; peak_heap_length := peak|>
       in
         ∃smx safe peak. evaluate (c,s0) = (r,s' with <|stack_max := s'.stack_max; safe_for_space := safe; peak_heap_length := peak|>)) -/
theorem evaluate_fl_smx_safe_peak_swap_aux {γ β α : Type} [Nonempty γ] (c : prog) (s : state α β) (r : Option (result (List v) v)) (s' : state α β) (fl : Prop) (smx : Option Nat) (safe : Prop) (peak : Nat) :
    evaluate (c, s) = (r, s') →
      if fl then
        let s0 := { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak };
        ∃ (smx : Option Nat),
          ∃ (safe : Prop),
            ∃ (peak : Nat),
              evaluate (c, s0) = (r, { s' with stack_max := smx, safe_for_space := safe, peak_heap_length := peak })
      else
        let s0 := { s with stack_max := state.stack_max s, safe_for_space := safe, peak_heap_length := peak };
        ∃ (smx : γ),
          ∃ (safe : Prop),
            ∃ (peak : Nat),
              evaluate (c, s0) =
                (r, { s' with stack_max := state.stack_max s', safe_for_space := safe, peak_heap_length := peak }) := by
  intro he
  split
  · have hr : Aux.M17PartO.Rel true s
        {s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak} :=
      ⟨smx, safe, peak, rfl⟩
    have ho := Aux.M17PartO.eval_rel true c s _ hr
    rw [he] at ho
    obtain ⟨hv, m, b, p, hs⟩ := ho
    exact ⟨m, b, p, Prod.ext hv.symm hs⟩
  · have hr : Aux.M17PartO.Rel false s
        {s with stack_max := s.stack_max, safe_for_space := safe, peak_heap_length := peak} :=
      ⟨smx, safe, peak, rfl⟩
    have ho := Aux.M17PartO.eval_rel false c s _ hr
    rw [he] at ho
    obtain ⟨hv, m, b, p, hs⟩ := ho
    exact ⟨Classical.choice (inferInstance : Nonempty γ), b, p, Prod.ext hv.symm hs⟩

/- HOL4: ∀smx safe s' s r peak c.
    evaluate (c,s) = (r,s') ⇒
    (let
       s0 = s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>
     in
       ∃smx safe peak.
         evaluate (c,s0) = (r,s' with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>)) -/
theorem evaluate_smx_safe_peak_swap_aux {α β : Type} (smx : Option Nat) (safe : Prop) (s' : state α β) (s : state α β) (r : Option (result (List v) v)) (peak : Nat) (c : prog) :
    evaluate (c, s) = (r, s') →
      let s0 := { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak };
      ∃ smx safe peak,
        evaluate (c, s0) = (r, { s' with stack_max := smx, safe_for_space := safe, peak_heap_length := peak }) := by
  intro h
  simpa only [ite_true] using
    (evaluate_fl_smx_safe_peak_swap_aux (γ := Unit) c s r s' True smx safe peak h)

/- HOL4: ∀smx safe s' s r peak c.
    evaluate (c,s) = (r,s') ⇒
    ∃smx' safe' peak'.
      evaluate (c,s with <|stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) =
      (r,s' with <|stack_max := smx'; safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem evaluate_smx_safe_peak_swap {α β : Type} (smx : Option Nat) (safe : Prop) (s' : state α β) (s : state α β) (r : Option (result (List v) v)) (peak : Nat) (c : prog) :
    evaluate (c, s) = (r, s') →
      ∃ smx' safe' peak',
        evaluate (c, { s with stack_max := smx, safe_for_space := safe, peak_heap_length := peak }) =
          (r, { s' with stack_max := smx', safe_for_space := safe', peak_heap_length := peak' }) := by
  exact evaluate_smx_safe_peak_swap_aux smx safe s' s r peak c

/- HOL4: ∀safe s' s r peak c.
    evaluate (c,s) = (r,s') ⇒
    (let
       s0 = s with <|stack_max := s.stack_max; safe_for_space := safe; peak_heap_length := peak|>
     in
       ∃safe peak.
         evaluate (c,s0) = (r,s' with <|stack_max := s'.stack_max; safe_for_space := safe; peak_heap_length := peak|>)) -/
theorem evaluate_safe_peak_swap_aux {α β : Type} (safe : Prop) (s' : state α β) (s : state α β) (r : Option (result (List v) v)) (peak : Nat) (c : prog) :
    evaluate (c, s) = (r, s') →
      let s0 := { s with stack_max := state.stack_max s, safe_for_space := safe, peak_heap_length := peak };
      ∃ safe peak,
        evaluate (c, s0) =
          (r, { s' with stack_max := state.stack_max s', safe_for_space := safe, peak_heap_length := peak }) := by
  intro h
  have hs := evaluate_fl_smx_safe_peak_swap_aux (γ := Unit) c s r s' False s.stack_max safe peak h
  simp only [ite_false] at hs
  obtain ⟨_, hs⟩ := hs
  exact hs

/- HOL4: ∀safe s' s r peak c.
    evaluate (c,s) = (r,s') ⇒
    ∃safe' peak'.
      evaluate (c,s with <|safe_for_space := safe; peak_heap_length := peak|>) =
      (r,s' with <|safe_for_space := safe'; peak_heap_length := peak'|>) -/
theorem evaluate_safe_peak_swap {α β : Type} (safe : Prop) (s' : state α β) (s : state α β) (r : Option (result (List v) v)) (peak : Nat) (c : prog) :
    evaluate (c, s) = (r, s') →
      ∃ safe' peak',
        evaluate (c, { s with safe_for_space := safe, peak_heap_length := peak }) =
          (r, { s' with safe_for_space := safe', peak_heap_length := peak' }) := by
  exact evaluate_safe_peak_swap_aux safe s' s r peak c

/- HOL4: ∀xs ys. LIST_REL same_stack_size xs ys ⇒ size_of_stack xs = size_of_stack ys -/
theorem same_stack_size_size_of_stack (xs : List stack) (ys : List stack) :
    LIST_REL same_stack_size xs ys → size_of_stack xs = size_of_stack ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      intro h
      change same_stack_size x y ∧ LIST_REL same_stack_size xs ys at h
      change OPTION_MAP2 _ (dataSem.size_of_stack_frame x) (size_of_stack xs) =
        OPTION_MAP2 _ (dataSem.size_of_stack_frame y) (size_of_stack ys)
      rw [h.1, ih ys h.2]

/- HOL4: s with peak_heap_length := s.peak_heap_length = s ∧ s with safe_for_space := s.safe_for_space = s ∧
  s with stack_max := s.stack_max = s ∧ s with locals_size := s.locals_size = s ∧
  s with <|stack := s.stack; stack_max := smnew; clock := clock; safe_for_space := ssnew|> =
  s with <|stack_max := smnew; clock := clock; safe_for_space := ssnew|> ∧
  s with <|handler := s.handler; safe_for_space := ssnew; peak_heap_length := plnnew|> =
  s with <|safe_for_space := ssnew; peak_heap_length := plnnew|> -/
theorem s_peak_heap {α β : Type} (s : state α β) (smnew : Option Nat) (clock : Nat) (ssnew : Prop) (plnnew : Nat) :
    { s with peak_heap_length := state.peak_heap_length s } = s ∧
      { s with safe_for_space := state.safe_for_space s } = s ∧
        { s with stack_max := state.stack_max s } = s ∧
          { s with locals_size := state.locals_size s } = s ∧
            { s with stack := state.stack s, stack_max := smnew, clock := clock, safe_for_space := ssnew } =
                { s with stack_max := smnew, clock := clock, safe_for_space := ssnew } ∧
              { s with handler := state.handler s, safe_for_space := ssnew, peak_heap_length := plnnew } =
                { s with safe_for_space := ssnew, peak_heap_length := plnnew } := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: ∀c s.
    case evaluate (c,s) of
      (NONE,s1) =>
        s1.stack = s.stack ∧ s1.handler = s.handler ∧
        ∀xs lsz.
          LENGTH s.stack = LENGTH xs ⇒
          ∃lss sfs smx phl.
            evaluate (c,s with <|stack := xs; locals_size := lsz|>) =
            (NONE,
             s1 with
             <|locals_size := lss; stack := xs; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rval v6),s1) =>
      s1.stack = s.stack ∧ s1.handler = s.handler ∧
      ∀xs lsz.
        LENGTH s.stack = LENGTH xs ⇒
        ∃lss sfs smx phl.
          evaluate (c,s with <|stack := xs; locals_size := lsz|>) =
          (SOME (Rval v6),
           s1 with <|locals_size := lss; stack := xs; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rerr (Rraise t)),s1) =>
      ∃s2.
        jump_exc s = SOME s2 ∧ s2.locals = s1.locals ∧ s2.stack = s1.stack ∧ s2.handler = s1.handler ∧
        ∀xs s7 lsz.
          jump_exc (s with <|stack := xs; locals_size := lsz|>) = SOME s7 ∧ LENGTH s.stack = LENGTH xs ⇒
          ∃lss sfs smx phl.
            evaluate (c,s with <|stack := xs; locals_size := lsz|>) =
            (SOME (Rerr (Rraise t)),
             s1 with
             <|stack := s7.stack; handler := s7.handler; locals := s7.locals; locals_size := lss; safe_for_space := sfs;
               stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rerr (Rabort Rtype_error)),s1) => T
    | (SOME (Rerr (Rabort Rtimeout_error)),s1) =>
      s1.stack = [] ∧
      ∀xs lsz.
        LENGTH s.stack = LENGTH xs ⇒
        ∃lss sfs smx phl.
          evaluate (c,s with <|stack := xs; locals_size := lsz|>) =
          (SOME (Rerr (Rabort Rtimeout_error)),
           s1 with <|locals_size := lss; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rerr (Rabort (Rffi_error v14))),s1) =>
      s1.stack = [] ∧
      ∀xs lsz.
        LENGTH s.stack = LENGTH xs ⇒
        ∃lss sfs smx phl.
          evaluate (c,s with <|stack := xs; locals_size := lsz|>) =
          (SOME (Rerr (Rabort (Rffi_error v14))),
           s1 with <|locals_size := lss; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>) -/
theorem evaluate_stack_and_locals_swap {γ ffi : Type} (c : prog) (s : state γ ffi) :
    match evaluate (c, s) with
    | (v, s1) =>
      match v with
      | none =>
        state.stack s1 = state.stack s ∧
          state.handler s1 = state.handler s ∧
            ∀ (xs : List stack) (lsz : Option Nat),
              LENGTH (state.stack s) = LENGTH xs →
                ∃ lss sfs smx phl,
                  evaluate (c, { s with locals_size := lsz, stack := xs }) =
                    (none,
                      { s1 with
                        locals_size := lss, stack := xs, stack_max := smx, safe_for_space := sfs,
                        peak_heap_length := phl })
      | some v3 =>
        match v3 with
        | .Rval v6 =>
          state.stack s1 = state.stack s ∧
            state.handler s1 = state.handler s ∧
              ∀ (xs : List stack) (lsz : Option Nat),
                LENGTH (state.stack s) = LENGTH xs →
                  ∃ lss sfs smx phl,
                    evaluate (c, { s with locals_size := lsz, stack := xs }) =
                      (some (Rval v6),
                        { s1 with
                          locals_size := lss, stack := xs, stack_max := smx, safe_for_space := sfs,
                          peak_heap_length := phl })
        | .Rerr v7 =>
          match v7 with
          | .Rraise t =>
            ∃ s2,
              jump_exc s = some s2 ∧
                state.locals s2 = state.locals s1 ∧
                  state.stack s2 = state.stack s1 ∧
                    state.handler s2 = state.handler s1 ∧
                      ∀ (xs : List stack) (s7 : state γ ffi) (lsz : Option Nat),
                        jump_exc { s with locals_size := lsz, stack := xs } = some s7 ∧
                            LENGTH (state.stack s) = LENGTH xs →
                          ∃ lss sfs smx phl,
                            evaluate (c, { s with locals_size := lsz, stack := xs }) =
                              (some (Rerr (Rraise t)),
                                { s1 with
                                  locals := state.locals s7, locals_size := lss, stack := state.stack s7,
                                  stack_max := smx, handler := state.handler s7, safe_for_space := sfs,
                                  peak_heap_length := phl })
          | .Rabort v11 =>
            match v11 with
            | .Rtype_error => True
            | .Rtimeout_error =>
              state.stack s1 = [] ∧
                ∀ (xs : List stack) (lsz : Option Nat),
                  LENGTH (state.stack s) = LENGTH xs →
                    ∃ lss sfs smx phl,
                      evaluate (c, { s with locals_size := lsz, stack := xs }) =
                        (some (Rerr (Rabort Rtimeout_error)),
                          { s1 with
                            locals_size := lss, stack_max := smx, safe_for_space := sfs,
                            peak_heap_length := phl })
            | .Rffi_error v14 =>
              state.stack s1 = [] ∧
                ∀ (xs : List stack) (lsz : Option Nat),
                  LENGTH (state.stack s) = LENGTH xs →
                    ∃ lss sfs smx phl,
                      evaluate (c, { s with locals_size := lsz, stack := xs }) =
                        (some (Rerr (Rabort (Rffi_error v14))),
                          { s1 with
                            locals_size := lss, stack_max := smx, safe_for_space := sfs,
                            peak_heap_length := phl }) := by
  generalize he : evaluate (c, s) = out
  rcases out with ⟨_ | (vs | (z | a)), u⟩
  · exact Aux.M17PartY.normal he (.inl rfl)
  · exact Aux.M17PartY.normal he (.inr ⟨vs, rfl⟩)
  · exact Aux.M17PartY.exception he
  · cases a with
    | Rtype_error => exact True.intro
    | Rtimeout_error | Rffi_error _ => exact Aux.M17PartY.aborted he (by intro h; cases h)

/- HOL4: ∀c s.
    case evaluate (c,s) of
      (NONE,s1) =>
        s1.stack = s.stack ∧ s1.handler = s.handler ∧
        ∀xs.
          LENGTH s.stack = LENGTH xs ⇒
          ∃lss sfs smx phl.
            evaluate (c,s with stack := xs) =
            (NONE,
             s1 with
             <|locals_size := lss; stack := xs; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rval v6),s1) =>
      s1.stack = s.stack ∧ s1.handler = s.handler ∧
      ∀xs.
        LENGTH s.stack = LENGTH xs ⇒
        ∃lss sfs smx phl.
          evaluate (c,s with stack := xs) =
          (SOME (Rval v6),
           s1 with <|locals_size := lss; stack := xs; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rerr (Rraise t)),s1) =>
      ∃s2.
        jump_exc s = SOME s2 ∧ s2.locals = s1.locals ∧ s2.stack = s1.stack ∧ s2.handler = s1.handler ∧
        ∀xs s7.
          jump_exc (s with stack := xs) = SOME s7 ∧ LENGTH s.stack = LENGTH xs ⇒
          ∃lss sfs smx phl.
            evaluate (c,s with stack := xs) =
            (SOME (Rerr (Rraise t)),
             s1 with
             <|stack := s7.stack; handler := s7.handler; locals := s7.locals; locals_size := lss; safe_for_space := sfs;
               stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rerr (Rabort Rtype_error)),s1) => T
    | (SOME (Rerr (Rabort Rtimeout_error)),s1) =>
      s1.stack = [] ∧
      ∀xs.
        LENGTH s.stack = LENGTH xs ⇒
        ∃lss sfs smx phl.
          evaluate (c,s with stack := xs) =
          (SOME (Rerr (Rabort Rtimeout_error)),
           s1 with <|locals_size := lss; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>)
    | (SOME (Rerr (Rabort (Rffi_error v14))),s1) =>
      s1.stack = [] ∧
      ∀xs.
        LENGTH s.stack = LENGTH xs ⇒
        ∃lss sfs smx phl.
          evaluate (c,s with stack := xs) =
          (SOME (Rerr (Rabort (Rffi_error v14))),
           s1 with <|locals_size := lss; safe_for_space := sfs; stack_max := smx; peak_heap_length := phl|>) -/
theorem evaluate_stack_swap {γ ffi : Type} (c : prog) (s : state γ ffi) :
    match evaluate (c, s) with
    | (v, s1) =>
      match v with
      | none =>
        state.stack s1 = state.stack s ∧
          state.handler s1 = state.handler s ∧
            ∀ (xs : List stack),
              LENGTH (state.stack s) = LENGTH xs →
                ∃ lss sfs smx phl,
                  evaluate (c, { s with stack := xs }) =
                    (none,
                      { s1 with
                        locals_size := lss, stack := xs, stack_max := smx, safe_for_space := sfs,
                        peak_heap_length := phl })
      | some v3 =>
        match v3 with
        | .Rval v6 =>
          state.stack s1 = state.stack s ∧
            state.handler s1 = state.handler s ∧
              ∀ (xs : List stack),
                LENGTH (state.stack s) = LENGTH xs →
                  ∃ lss sfs smx phl,
                    evaluate (c, { s with stack := xs }) =
                      (some (Rval v6),
                        { s1 with
                          locals_size := lss, stack := xs, stack_max := smx, safe_for_space := sfs,
                          peak_heap_length := phl })
        | .Rerr v7 =>
          match v7 with
          | .Rraise t =>
            ∃ s2,
              jump_exc s = some s2 ∧
                state.locals s2 = state.locals s1 ∧
                  state.stack s2 = state.stack s1 ∧
                    state.handler s2 = state.handler s1 ∧
                      ∀ (xs : List stack) (s7 : state γ ffi),
                        jump_exc { s with stack := xs } = some s7 ∧ LENGTH (state.stack s) = LENGTH xs →
                          ∃ lss sfs smx phl,
                            evaluate (c, { s with stack := xs }) =
                              (some (Rerr (Rraise t)),
                                { s1 with
                                  locals := state.locals s7, locals_size := lss, stack := state.stack s7,
                                  stack_max := smx, handler := state.handler s7, safe_for_space := sfs,
                                  peak_heap_length := phl })
          | .Rabort v11 =>
            match v11 with
            | .Rtype_error => True
            | .Rtimeout_error =>
              state.stack s1 = [] ∧
                ∀ (xs : List stack),
                  LENGTH (state.stack s) = LENGTH xs →
                    ∃ lss sfs smx phl,
                      evaluate (c, { s with stack := xs }) =
                        (some (Rerr (Rabort Rtimeout_error)),
                          { s1 with
                            locals_size := lss, stack_max := smx, safe_for_space := sfs,
                            peak_heap_length := phl })
            | .Rffi_error v14 =>
              state.stack s1 = [] ∧
                ∀ (xs : List stack),
                  LENGTH (state.stack s) = LENGTH xs →
                    ∃ lss sfs smx phl,
                      evaluate (c, { s with stack := xs }) =
                        (some (Rerr (Rabort (Rffi_error v14))),
                          { s1 with
                            locals_size := lss, stack_max := smx, safe_for_space := sfs,
                            peak_heap_length := phl }) := by
  have h := evaluate_stack_and_locals_swap c s
  rcases he : evaluate (c, s) with ⟨_ | (vs | (x | (_ | _ | _))), t⟩ <;>
    rw [he] at h <;> dsimp only at h ⊢
  all_goals first
    | exact ⟨h.1, h.2.1, fun xs => h.2.2 xs s.locals_size⟩
    | exact ⟨h.1, fun xs => h.2 xs s.locals_size⟩
    | exact True.intro
    | obtain ⟨u, hj, hl, hs, hh, hx⟩ := h
      exact ⟨u, hj, hl, hs, hh, fun xs y => hx xs y s.locals_size⟩

/- HOL4: ∀c s.
    case evaluate (c,s) of
      (NONE,s1) => s1.stack = s.stack ∧ s1.handler = s.handler
    | (SOME (Rval v6),s1) => s1.stack = s.stack ∧ s1.handler = s.handler
    | (SOME (Rerr (Rraise v12)),s1) =>
      ∃s2. jump_exc s = SOME s2 ∧ s2.locals = s1.locals ∧ s2.stack = s1.stack ∧ s2.handler = s1.handler
    | (SOME (Rerr (Rabort Rtype_error)),s1) => T
    | (SOME (Rerr (Rabort Rtimeout_error)),s1) => s1.stack = []
    | (SOME (Rerr (Rabort (Rffi_error v17))),s1) => s1.stack = [] -/
theorem evaluate_stack {γ ffi : Type} (c : prog) (s : state γ ffi) :
    match evaluate (c, s) with
    | (v, s1) =>
      match v with
      | none => state.stack s1 = state.stack s ∧ state.handler s1 = state.handler s
      | some v3 =>
        match v3 with
        | .Rval _ => state.stack s1 = state.stack s ∧ state.handler s1 = state.handler s
        | .Rerr v7 =>
          match v7 with
          | .Rraise _ =>
            ∃ s2,
              jump_exc s = some s2 ∧
                state.locals s2 = state.locals s1 ∧ state.stack s2 = state.stack s1 ∧ state.handler s2 = state.handler s1
          | .Rabort v13 =>
            match v13 with
            | .Rtype_error => True
            | _ => state.stack s1 = [] := by
  have h := evaluate_stack_swap c s
  rcases he : evaluate (c, s) with ⟨_ | (vs | (x | (_ | _ | _))), t⟩ <;>
    rw [he] at h <;> dsimp only at h ⊢
  all_goals first
    | exact ⟨h.1, h.2.1⟩
    | exact h.1
    | exact True.intro
    | obtain ⟨u, hj, hl, hs, hh, _⟩ := h
      exact ⟨u, hj, hl, hs, hh⟩

/- HOL4: evaluate (c,s) = (NONE,u1) ∧ jump_exc u1 = SOME x ⇒
  jump_exc s =
  SOME (s with <|stack := x.stack; handler := x.handler; locals := x.locals; locals_size := x.locals_size|>) -/
theorem evaluate_NONE_jump_exc {γ ffi : Type} (c : prog) (s : state γ ffi) (u1 : state γ ffi) (x : state γ ffi) :
    evaluate (c, s) = (none, u1) ∧ jump_exc u1 = some x →
      jump_exc s =
        some
          { s with
            locals := state.locals x, locals_size := state.locals_size x, stack := state.stack x,
            handler := state.handler x } := by
  rintro ⟨he, hj⟩
  have h := evaluate_stack c s
  rw [he] at h
  dsimp only at h
  unfold jump_exc at hj ⊢
  rw [h.1, h.2] at hj
  split at hj <;> simp_all only [if_pos, reduceCtorEq]
  split at hj <;> try contradiction
  split at hj <;> try contradiction
  cases hj
  rfl

/- HOL4: evaluate (c,s) = (NONE,u1) ∧ jump_exc s = SOME x ⇒
  jump_exc u1 =
  SOME (u1 with <|stack := x.stack; handler := x.handler; locals := x.locals; locals_size := x.locals_size|>) -/
theorem evaluate_NONE_jump_exc_ALT {γ ffi : Type} (c : prog) (s : state γ ffi) (u1 : state γ ffi) (x : state γ ffi) :
    evaluate (c, s) = (none, u1) ∧ jump_exc s = some x →
      jump_exc u1 =
        some
          { u1 with
            locals := state.locals x, locals_size := state.locals_size x, stack := state.stack x,
            handler := state.handler x } := by
  rintro ⟨he, hj⟩
  have h := evaluate_stack c s
  rw [he] at h
  dsimp only at h
  unfold jump_exc at hj ⊢
  rw [h.1, h.2]
  split at hj <;> simp_all only [if_pos, reduceCtorEq]
  split at hj <;> try contradiction
  split at hj <;> try contradiction
  cases hj
  rfl

/- HOL4: ∀c s.
    FST (evaluate (c,s)) ≠ NONE ∧ FST (evaluate (c,s)) ≠ SOME (Rerr (Rabort Rtype_error)) ⇒
    isEmpty (SND (evaluate (c,s))).locals ∨ ∃t. FST (evaluate (c,s)) = SOME (Rerr (Rraise t)) -/
theorem evaluate_locals_LN_lemma {ffi γ : Type} (c : prog) (s : state γ ffi) :
    ¬Prod.fst (evaluate (c, s)) = none ∧ ¬Prod.fst (evaluate (c, s)) = some (Rerr (Rabort Rtype_error)) →
      state.locals (Prod.snd (evaluate (c, s))) = LN ∨ ∃ t, Prod.fst (evaluate (c, s)) = some (Rerr (Rraise t)) := by
  exact Aux.M17PartP.cleared c s

/- HOL4: ∀c s res t.
    evaluate (c,s) = (res,t) ∧ res ≠ NONE ∧ res ≠ SOME (Rerr (Rabort Rtype_error)) ⇒
    isEmpty t.locals ∨ ∃t. res = SOME (Rerr (Rraise t)) -/
theorem evaluate_locals_LN {γ ffi : Type} (c : prog) (s : state γ ffi) (res : Option (result (List v) v)) (t : state γ ffi) :
    evaluate (c, s) = (res, t) ∧ ¬res = none ∧ ¬res = some (Rerr (Rabort Rtype_error)) →
      state.locals t = LN ∨ ∃ t, res = some (Rerr (Rraise t)) := by
  rintro ⟨he, h⟩
  have hl := evaluate_locals_LN_lemma c s
  rw [he] at hl
  exact hl h

/- HOL4: locals_ok l1 l2 ⇒ domain l1 ⊆ domain l2 -/
theorem locals_ok_IMP {α : Type} (l1 : spt α) (l2 : spt α) :
    locals_ok l1 l2 → SUBSET (domain l1) (domain l2) := by
  intro h k hk
  obtain ⟨x, hx⟩ := (Aux.domain_iff l1 k).mp hk
  exact (Aux.domain_iff l2 k).mpr ⟨x, h k x hx⟩

/- HOL4: ∀l. locals_ok l l -/
theorem locals_ok_refl {α : Type} (l : spt α) : locals_ok l l := by
  exact fun _ _ h => h

/- HOL4: locals_ok l1 l2 ∧ cut_env names l1 = SOME x ⇒ cut_env names l2 = SOME x -/
theorem locals_ok_cut_env {α : Type} (l1 : spt α) (l2 : spt α) (names : spt Unit) (x : spt α) :
    locals_ok l1 l2 ∧ cut_env names l1 = some x → cut_env names l2 = some x := by
  rintro ⟨h, hc⟩
  unfold cut_env at hc ⊢
  split at hc <;> try contradiction
  rename_i hs
  have hs' : SUBSET (domain names) (domain l2) := fun k hk => locals_ok_IMP l1 l2 h k (hs k hk)
  rw [if_pos hs']
  cases hc
  apply congrArg some
  apply Aux.M17PartP.canonical
  intro k
  rw [Aux.lookup_inter, Aux.lookup_inter]
  cases hn : lookup k names with
  | none => rfl
  | some u =>
    obtain ⟨a, ha⟩ := (Aux.domain_iff l1 k).mp (hs k ((Aux.domain_iff names k).mpr ⟨u, hn⟩))
    exact (h k a ha).trans ha.symm

/- HOL4: locals_ok s l ∧ get_var x s = SOME w ⇒ get_var x l = SOME w -/
theorem locals_ok_get_var {α : Type} (s : spt α) (l : spt α) (x : Nat) (w : α) :
    locals_ok s l ∧ get_var x s = some w → get_var x l = some w := by
  exact fun ⟨h, hx⟩ => h x w hx

/- HOL4: ∀x w. locals_ok s l ∧ get_vars x s = SOME w ⇒ get_vars x l = SOME w -/
theorem locals_ok_get_vars {α : Type} (s : spt α) (l : spt α) (x : List Nat) (w : List α) :
    locals_ok s l ∧ get_vars x s = some w → get_vars x l = some w := by
  rintro ⟨h, hx⟩
  induction x generalizing w with
  | nil => exact hx
  | cons k ks ih =>
    rw [get_vars] at hx ⊢
    split at hx <;> try contradiction
    rename_i a ha
    rw [locals_ok_get_var _ _ _ _ ⟨h, ha⟩]
    split at hx <;> try contradiction
    rename_i as has
    rw [ih _ has]
    exact hx

/- HOL4: locals_ok a b ⇒ locals_ok (insert k v a) (insert k v b) -/
theorem locals_ok_insert {α : Type} (a : spt α) (b : spt α) (k : Nat) (v : α) :
    locals_ok a b → locals_ok (sptree.insert k v a) (sptree.insert k v b) := by
  intro h i x
  rw [Aux.lookup_insert, Aux.lookup_insert]
  split
  · exact id
  · exact h i x

/- HOL4: locals_ok s.locals l ∧ cut_state_opt names_opt s = SOME s1 ⇒
  ∃l'. cut_state_opt names_opt (s with locals := l) = SOME (s1 with locals := l') ∧ locals_ok s1.locals l' -/
theorem cut_state_opt_locals_ok {β α : Type} (s : state α β) (l : spt v) (names_opt : Option (spt Unit)) (s1 : state α β) :
    locals_ok (state.locals s) l ∧ cut_state_opt names_opt s = some s1 →
      ∃ l',
        cut_state_opt names_opt { s with locals := l } = some { s1 with locals := l' } ∧ locals_ok (state.locals s1) l' := by
  rintro ⟨h, hc⟩
  cases names_opt with
  | none =>
    change some s = some s1 at hc
    cases hc
    exact ⟨l, rfl, h⟩
  | some names =>
    change cut_state names s = some s1 at hc
    unfold cut_state at hc
    split at hc <;> try contradiction
    rename_i env he
    cases hc
    refine ⟨env, ?_, locals_ok_refl _⟩
    simp only [cut_state_opt, cut_state, locals_ok_cut_env _ _ _ _ ⟨h, he⟩]

/- HOL4: ∀c s res s2 vars l.
    res ≠ SOME (Rerr (Rabort Rtype_error)) ∧ evaluate (c,s) = (res,s2) ∧ locals_ok s.locals l ⇒
    ∃w safe peak sm.
      evaluate (c,s with locals := l) =
      (res,
       if res = NONE then s2 with <|locals := w; safe_for_space := safe; stack_max := sm; peak_heap_length := peak|>
       else s2 with <|safe_for_space := safe; stack_max := sm; peak_heap_length := peak|>) ∧ locals_ok s2.locals w -/
theorem evaluate_locals {α β γ : Type} (c : prog) (s : state α β) (res : Option (result (List v) v)) (s2 : state α β) (vars : γ) (l : spt v) :
    ¬res = some (Rerr (Rabort Rtype_error)) ∧ evaluate (c, s) = (res, s2) ∧ locals_ok (state.locals s) l →
      ∃ w safe peak sm,
        evaluate (c, { s with locals := l }) =
            (res,
              if res = none then
                { s2 with locals := w, stack_max := sm, safe_for_space := safe, peak_heap_length := peak }
              else { s2 with stack_max := sm, safe_for_space := safe, peak_heap_length := peak }) ∧
          locals_ok (state.locals s2) w := by
  rintro ⟨hn, he, hl⟩
  suffices ∀ p (t : state α β) m, locals_ok t.locals m →
      Aux.M17PartP.Sim locals_ok (evaluate (p,t)) (evaluate (p,{t with locals := m})) by
    have hs := this c s l hl
    rw [he] at hs
    exact hs hn
  clear hn he hl
  intro p
  induction hp : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
  subst n
  intro t m hm
  have get : ∀ i x, get_var i t.locals = some x → get_var i m = some x :=
    fun i x h => locals_ok_get_var _ _ i x ⟨hm,h⟩
  have gets : ∀ is xs, get_vars is t.locals = some xs → get_vars is m = some xs :=
    fun is xs h => locals_ok_get_vars _ _ is xs ⟨hm,h⟩
  have cut : ∀ ns env, cut_env ns t.locals = some env → cut_env ns m = some env :=
    fun ns env h => locals_ok_cut_env _ _ ns env ⟨hm,h⟩
  cases p with
  | Call ret dest args handler =>
    exact Aux.M17PartP.same locals_ok_refl _ _
      (Aux.M17PartP.call_eq t m cut ret dest args handler (gets args))
  | Force ret loc src =>
    exact Aux.M17PartP.same locals_ok_refl _ _
      (Aux.M17PartP.force_eq t m cut ret loc src (get src))
  | Seq a b =>
    rw [evaluate, evaluate, dataSem.evaluateAux_fix_clock, dataSem.evaluateAux_fix_clock]
    have ha := ih _ (by simp; omega : sizeOf a < _) a rfl t m hm
    have hb := ih _ (by simp; omega : sizeOf b < _) b rfl
    have hs := Aux.M17PartP.seqSim _ _ b ha (by
      intro u w h uw
      exact Aux.M17PartP.simStats b u w (hb u w.locals h) uw
        (fun x y r sm safe peak => evaluate_smx_safe_peak_swap sm safe y x r peak b))
    generalize evaluate (a,t) = x at hs ⊢
    generalize evaluate (a,{t with locals := m}) = y at hs ⊢
    cases x; cases y; exact hs
  | If i a b =>
    rw [evaluate, evaluate]
    dsimp only
    cases h : get_var i t.locals with
    | none => exact Aux.M17PartP.bad _ _
    | some x =>
      rw [get i x h]
      dsimp only
      split
      · exact ih _ (by simp; omega : sizeOf a < _) a rfl t m hm
      · split
        · exact ih _ (by simp; omega : sizeOf b < _) b rfl t m hm
        · exact Aux.M17PartP.bad _ _
  | Skip =>
    rw [evaluate, evaluate]
    exact Aux.M17PartP.nextState hm rfl
  | Move dest src =>
    rw [evaluate, evaluate]
    dsimp only
    cases h : get_var src t.locals with
    | none => exact Aux.M17PartP.bad _ _
    | some x =>
      rw [get src x h]
      apply Aux.M17PartP.nextState
      · exact locals_ok_insert _ _ _ _ hm
      · rfl
  | Tick =>
    rw [evaluate, evaluate]
    dsimp only
    split
    · apply Aux.M17PartP.same locals_ok_refl
      intro _
      rfl
    · apply Aux.M17PartP.nextState
      · exact hm
      · rfl
  | MakeSpace k names =>
    rw [evaluate, evaluate]
    dsimp only
    cases h : cut_env names t.locals with
    | none => exact Aux.M17PartP.bad _ _
    | some env =>
      rw [cut _ _ h]
      apply Aux.M17PartP.same locals_ok_refl
      intro _
      rfl
  | Raise i =>
    rw [evaluate, evaluate]
    dsimp only
    cases h : get_var i t.locals with
    | none => exact Aux.M17PartP.bad _ _
    | some x =>
      rw [get _ _ h]
      dsimp only
      cases hj : jump_exc t with
      | none => exact Aux.M17PartP.bad _ _
      | some u =>
        rw [Aux.M17PartP.jump_same t m u hj]
        exact Aux.M17PartP.same locals_ok_refl _ _ (fun _ => rfl)
  | Return ns =>
    rw [evaluate, evaluate]
    dsimp only
    cases h : get_vars ns t.locals with
    | none => exact Aux.M17PartP.bad _ _
    | some xs =>
      rw [gets _ _ h]
      exact Aux.M17PartP.same locals_ok_refl _ _ (fun _ => rfl)
  | Assign dest op args names =>
    rw [evaluate, evaluate]
    dsimp only
    split
    · exact Aux.M17PartP.bad _ _
    cases h : get_vars args t.locals with
    | none => exact Aux.M17PartP.bad _ _
    | some xs =>
      rw [gets _ _ h]
      dsimp only
      cases hc : cut_state_opt names t with
      | none => exact Aux.M17PartP.bad _ _
      | some u =>
        obtain ⟨l', hc', hl'⟩ := cut_state_opt_locals_ok _ _ _ _ ⟨hm,hc⟩
        rw [hc']
        dsimp only
        cases ha : do_app op xs u with
        | Rerr e =>
          have herr : do_app op xs {u with locals := l'} = Rerr e := by
            rw [do_app_with_locals, ha]
            cases e <;> rfl
          rw [herr]
          exact Aux.M17PartP.same locals_ok_refl _ _ (fun _ => rfl)
        | Rval pair =>
          obtain ⟨x,w⟩ := pair
          rw [do_app_locals _ _ _ _ _ l' ha]
          have hw := (do_app_const _ _ _ _ _ ha).2.2.1
          apply Aux.M17PartP.nextState
          · apply locals_ok_insert
            change locals_ok w.locals l'
            rw [hw]
            exact hl'
          · rfl

/- HOL4: ∀n s. FUNPOW dec_clock n s = s with clock := s.clock − n -/
theorem funpow_dec_clock_clock {α β : Type} (n : Nat) (s : state α β) :
    FUNPOW dec_clock n s = { s with clock := state.clock s - n } := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [FUNPOW, ih]
    simp only [dec_clock, Nat.sub_sub, Nat.add_comm 1]

/- HOL4: ∀p s n.
    evaluate (mk_ticks n p,s) =
    if s.clock < n then
      (SOME (Rerr (Rabort Rtimeout_error)),
       s with <|clock := 0; locals := fromList []; stack := []; locals_size := SOME 0|>)
    else evaluate (p,FUNPOW dec_clock n s) -/
theorem evaluate_mk_ticks {α β : Type} (p : prog) (s : state α β) (n : Nat) :
    evaluate (mk_ticks n p, s) =
      if state.clock s < n then
        (some (Rerr (Rabort Rtimeout_error)),
          { s with locals := fromList [], locals_size := some 0, stack := [], clock := 0 })
      else evaluate (p, FUNPOW dec_clock n s) := by
  unfold mk_ticks
  induction n generalizing s with
  | zero => simp [FUNPOW]
  | succ n ih =>
    have step : ∀ q, FUNPOW (dataLang.Seq dataLang.Tick) (n+1) q =
        dataLang.Seq dataLang.Tick (FUNPOW (dataLang.Seq dataLang.Tick) n q) := by
      clear ih
      induction n with
      | zero => intro q; rfl
      | succ n ih => intro q; exact ih _
    rw [step, evaluate, dataSem.evaluateAux_fix_clock, evaluate]
    conv => rhs; arg 3; arg 1; arg 2; rw [FUNPOW]
    by_cases h : s.clock = 0
    · rw [if_pos h, if_pos (by omega)]
      simp [dataSem.flush_state, h, fromList]
    · rw [if_neg h]
      dsimp only
      rw [if_pos rfl, ih]
      have hlt : (dec_clock s).clock < n ↔ s.clock < n + 1 := by
        simp only [dec_clock]
        omega
      split <;> split <;> first | rfl | omega

/- HOL4: (FUNPOW dec_clock n t).code = t.code ∧ (FUNPOW dec_clock n t).stack = t.stack ∧
  (FUNPOW dec_clock n t).handler = t.handler ∧ (FUNPOW dec_clock n t).refs = t.refs ∧
  (FUNPOW dec_clock n t).ffi = t.ffi ∧ ((FUNPOW dec_clock n t).safe_for_space ⇔ t.safe_for_space) ∧
  (FUNPOW dec_clock n t).global = t.global ∧ (FUNPOW dec_clock n t).locals = t.locals ∧
  (FUNPOW dec_clock n t).compile = t.compile ∧ (FUNPOW dec_clock n t).compile_oracle = t.compile_oracle ∧
  (FUNPOW dec_clock n t).peak_heap_length = t.peak_heap_length ∧
  (FUNPOW dec_clock n t).stack_frame_sizes = t.stack_frame_sizes ∧ (FUNPOW dec_clock n t).locals_size = t.locals_size ∧
  (FUNPOW dec_clock n t).ptr_eq_oracle = t.ptr_eq_oracle ∧ (FUNPOW dec_clock n t).clock = t.clock − n -/
theorem FUNPOW_dec_clock_code {α β : Type} (n : Nat) (t : state α β) :
    state.code (FUNPOW dec_clock n t) = state.code t ∧
      state.stack (FUNPOW dec_clock n t) = state.stack t ∧
        state.handler (FUNPOW dec_clock n t) = state.handler t ∧
          state.refs (FUNPOW dec_clock n t) = state.refs t ∧
            state.ffi (FUNPOW dec_clock n t) = state.ffi t ∧
              state.safe_for_space (FUNPOW dec_clock n t) = state.safe_for_space t ∧
                state.global (FUNPOW dec_clock n t) = state.global t ∧
                  state.locals (FUNPOW dec_clock n t) = state.locals t ∧
                    state.compile (FUNPOW dec_clock n t) = state.compile t ∧
                      state.compile_oracle (FUNPOW dec_clock n t) = state.compile_oracle t ∧
                        state.peak_heap_length (FUNPOW dec_clock n t) = state.peak_heap_length t ∧
                          state.stack_frame_sizes (FUNPOW dec_clock n t) = state.stack_frame_sizes t ∧
                            state.locals_size (FUNPOW dec_clock n t) = state.locals_size t ∧
                              state.ptr_eq_oracle (FUNPOW dec_clock n t) = state.ptr_eq_oracle t ∧
                                state.clock (FUNPOW dec_clock n t) = state.clock t - n := by
  rw [funpow_dec_clock_clock]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: (jump_exc (t with locals := x) = NONE ⇔ jump_exc t = NONE) ∧
  (jump_exc (t with clock := c) = NONE ⇔ jump_exc t = NONE) ∧
  (jump_exc (t with stack_max := sm) = NONE ⇔ jump_exc t = NONE) ∧
  (jump_exc (t with locals_size := ls) = NONE ⇔ jump_exc t = NONE) ∧
  (jump_exc (t with safe_for_space := safe) = NONE ⇔ jump_exc t = NONE) -/
theorem jump_exc_NONE {α β : Type} (x : spt v) (t : state α β) (c : Nat) (sm : Option Nat) (ls : Option Nat) (safe : Prop) :
    (jump_exc { t with locals := x } = none) = (jump_exc t = none) ∧
      (jump_exc { t with clock := c } = none) = (jump_exc t = none) ∧
        (jump_exc { t with stack_max := sm } = none) = (jump_exc t = none) ∧
          (jump_exc { t with locals_size := ls } = none) = (jump_exc t = none) ∧
            (jump_exc { t with safe_for_space := safe } = none) = (jump_exc t = none) := by
  unfold jump_exc
  dsimp only
  split
  · cases LASTN (t.handler + 1) t.stack with
    | nil => simp
    | cons a as => cases a <;> simp
  · simp

/- HOL4: jump_exc s = SOME t ⇒
  s.handler < LENGTH s.stack ∧
  ∃n e ls xs.
    LASTN (s.handler + 1) s.stack = Exc ls e n::xs ∧
    t = s with <|handler := n; locals_size := ls; locals := e; stack := xs|> -/
theorem jump_exc_IMP {α β : Type} (s : state α β) (t : state α β) :
    jump_exc s = some t →
      state.handler s < LENGTH (state.stack s) ∧
        ∃ n e ls xs,
          LASTN (state.handler s + 1) (state.stack s) = stack.Exc ls e n :: xs ∧
            t = { s with locals := e, locals_size := ls, stack := xs, handler := n } := by
  unfold jump_exc
  split <;> try simp
  split <;> try simp
  split <;> try simp
  intro h
  cases h
  exact ⟨by assumption, _, _, _, _, by assumption, rfl⟩

/- HOL4: do_app op vs s = Rerr e ⇒ e = Rabort Rtype_error ∨ ∃i x. op = FFI i ∧ e = Rabort (Rffi_error x) -/
theorem do_app_Rerr {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (e : error_result v) :
    do_app op vs s = Rerr e → e = Rabort Rtype_error ∨ ∃ i x, op = FFI i ∧ e = Rabort (Rffi_error x) := by
  exact do_app_err op vs s e

/- HOL4: ∀s z f. size_of_heap (s with <|clock := z; ptr_eq_oracle := f|>) = size_of_heap s -/
theorem size_of_heap_with_clock_ptr_eq_oracle {β α : Type} (s : state α β) (z : Nat) (f : Nat → Nat → Prop) :
    size_of_heap { s with clock := z, ptr_eq_oracle := f } = size_of_heap s := by
  rfl

/- HOL4: ∀s z f a. size_of_heap_args a (s with <|clock := z; ptr_eq_oracle := f|>) = size_of_heap_args a s -/
theorem size_of_heap_args_with_clock_ptr_eq_oracle {β α : Type} (s : state α β) (z : Nat) (f : Nat → Nat → Prop) (a : List v) :
    size_of_heap_args a { s with clock := z, ptr_eq_oracle := f } = size_of_heap_args a s := by
  rfl

/- HOL4: ∀s op vs. space_consumed (s with <|clock := z; ptr_eq_oracle := f|>) op vs = space_consumed s op vs -/
theorem space_consumed_with_clock_ptr_eq_oracle {β α : Type} (z : Nat) (f : Nat → Nat → Prop) (s : state α β) (op : closLang.op) (vs : List v) :
    space_consumed { s with clock := z, ptr_eq_oracle := f } op vs = space_consumed s op vs := by
  exact Aux.M17PartP.space z f s op vs

/- HOL4: s with ptr_eq_oracle := f = s with <|clock := s.clock; ptr_eq_oracle := f|> -/
theorem with_ptr_eq_oracle_clock {β α : Type} (f : Nat → Nat → Prop) (s : state α β) :
    { s with ptr_eq_oracle := f } = { s with clock := state.clock s, ptr_eq_oracle := f } := by
  rfl

/- HOL4: ∀s z. size_of_heap (s with clock := z) = size_of_heap s -/
theorem size_of_heap_with_clock {α β : Type} (s : state α β) (z : Nat) :
    size_of_heap { s with clock := z } = size_of_heap s := by
  rfl

/- HOL4: ∀s z a. size_of_heap_args a (s with clock := z) = size_of_heap_args a s -/
theorem size_of_heap_args_with_clock {α β : Type} (s : state α β) (z : Nat) (a : List v) :
    size_of_heap_args a { s with clock := z } = size_of_heap_args a s := by
  rfl

/- HOL4: ∀s op vs. space_consumed (s with clock := z) op vs = space_consumed s op vs -/
theorem space_consumed_with_clock {α β : Type} (z : Nat) (s : state α β) (op : closLang.op) (vs : List v) :
    space_consumed { s with clock := z } op vs = space_consumed s op vs := by
  exact space_consumed_with_clock_ptr_eq_oracle z s.ptr_eq_oracle s op vs

/- HOL4: ∀s f. size_of_heap (s with ptr_eq_oracle := f) = size_of_heap s -/
theorem size_of_heap_with_ptr_eq_oracle {α β : Type} (s : state α β) (f : Nat → Nat → Prop) :
    size_of_heap { s with ptr_eq_oracle := f } = size_of_heap s := by
  rfl

/- HOL4: ∀s f a. size_of_heap_args a (s with ptr_eq_oracle := f) = size_of_heap_args a s -/
theorem size_of_heap_args_with_ptr_eq_oracle {α β : Type} (s : state α β) (f : Nat → Nat → Prop) (a : List v) :
    size_of_heap_args a { s with ptr_eq_oracle := f } = size_of_heap_args a s := by
  rfl

/- HOL4: ∀s op vs. space_consumed (s with ptr_eq_oracle := f) op vs = space_consumed s op vs -/
theorem space_consumed_with_ptr_eq_oracle {α β : Type} (f : Nat → Nat → Prop) (s : state α β) (op : closLang.op) (vs : List v) :
    space_consumed { s with ptr_eq_oracle := f } op vs = space_consumed s op vs := by
  exact space_consumed_with_clock_ptr_eq_oracle s.clock f s op vs

/- HOL4: op ≠ BlockOp PtrEqual ∧ op ≠ Install ⇒
  do_app op vs (s with <|clock := z; ptr_eq_oracle := f|>) = map_result (λ(x,y). (x,y with <|clock := z; ptr_eq_oracle := f|>)) I (do_app op vs s) -/
theorem do_app_with_clock_ptr_eq_oracle {β α : Type} (op : closLang.op) (vs : List v) (z : Nat) (f : Nat → Nat → Prop) (s : state α β) :
    ¬op = BlockOp PtrEqual ∧ ¬op = Install →
      do_app op vs { s with clock := z, ptr_eq_oracle := f } =
        map_result (fun (x, y) => (x, { y with clock := z, ptr_eq_oracle := f })) I (do_app op vs s) := by
  exact fun ⟨hp, hi⟩ => Aux.M17PartP.app op vs z f s hp hi

/- HOL4: op ≠ BlockOp PtrEqual ∧ op ≠ Install ⇒
  do_app op vs (s with ptr_eq_oracle := f) = map_result (λ(x,y). (x,y with ptr_eq_oracle := f)) I (do_app op vs s) -/
theorem do_app_with_ptr_eq_oracle {α β : Type} (op : closLang.op) (vs : List v) (f : Nat → Nat → Prop) (s : state α β) :
    ¬op = BlockOp PtrEqual ∧ ¬op = Install →
      do_app op vs { s with ptr_eq_oracle := f } =
        map_result (fun (x, y) => (x, { y with ptr_eq_oracle := f })) I (do_app op vs s) := by
  intro h
  rw [with_ptr_eq_oracle_clock, do_app_with_clock_ptr_eq_oracle op vs s.clock f s h]
  cases he : do_app op vs s with
  | Rerr e => rfl
  | Rval p =>
    obtain ⟨x,t⟩ := p
    have ht : t.clock = s.clock := dataSem.evaluateAux_do_app_clock op vs s _ he
    rw [← ht]
    rfl

/- HOL4: op ≠ BlockOp PtrEqual ∧ op ≠ Install ∧ do_app op vs s = Rval (v,s1) ⇒ s1.ptr_eq_oracle = s.ptr_eq_oracle -/
theorem do_app_ptr_eq_oracle {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (v : dataSem.v) (s1 : state α β) :
    ¬op = BlockOp PtrEqual ∧ ¬op = Install ∧ do_app op vs s = Rval (v, s1) →
      state.ptr_eq_oracle s1 = state.ptr_eq_oracle s := by
  rintro ⟨hp, hi, h⟩
  exact Aux.M17PartQ.app_oracle op vs s hp hi (v,s1) h

/- HOL4: do_app op vs (s with clock := z) = map_result (λ(x,y). (x,y with clock := z)) I (do_app op vs s) -/
theorem do_app_with_clock {α β : Type} (op : closLang.op) (vs : List v) (z : Nat) (s : state α β) :
    do_app op vs { s with clock := z } = map_result (fun (x, y) => (x, { y with clock := z })) I (do_app op vs s) := by
  rw [Aux.M17PartQ.app_clock]
  cases do_app op vs s with
  | Rval r => rfl
  | Rerr e => cases e <;> rfl

/- HOL4: do_app op args s1 = Rval (res,s2) ⇒ do_app op args (s1 with clock := ck) = Rval (res,s2 with clock := ck) -/
theorem do_app_change_clock {α β : Type} (op : closLang.op) (args : List v) (s1 : state α β) (res : v) (s2 : state α β) (ck : Nat) :
    do_app op args s1 = Rval (res, s2) → do_app op args { s1 with clock := ck } = Rval (res, { s2 with clock := ck }) := by
  intro h
  rw [do_app_with_clock, h]
  simp [semanticPrimitivesProps.map_result]

/- HOL4: do_app op args s1 = Rerr e ⇒ do_app op args (s1 with clock := ck) = Rerr e -/
theorem do_app_change_clock_err {α β : Type} (op : closLang.op) (args : List v) (s1 : state α β) (e : error_result v) (ck : Nat) :
    do_app op args s1 = Rerr e → do_app op args { s1 with clock := ck } = Rerr e := by
  intro h
  rw [do_app_with_clock, h]
  change Rerr (semanticPrimitivesProps.map_error_result I e) = Rerr e
  rw [semanticPrimitivesProps.map_error_result_I]

/- HOL4: cut_state names s = SOME y ⇔ ∃z. cut_env names s.locals = SOME z ∧ y = s with locals := z -/
theorem cut_state_eq_some {α β : Type} (names : spt Unit) (s : state α β) (y : state α β) :
    (cut_state names s = some y) = ∃ z, cut_env names (state.locals s) = some z ∧ y = { s with locals := z } := by
  cases h : cut_env names (state.locals s) <;> simp [cut_state, h, eq_comm]

/- HOL4: (set_var x y z).ffi = z.ffi ∧ (set_var x y z).clock = z.clock ∧ (set_var x y z).ptr_eq_oracle = z.ptr_eq_oracle -/
theorem set_var_const {α β : Type} (x : Nat) (y : v) (z : state β α) :
    state.ffi (set_var x y z) = state.ffi z ∧
      state.clock (set_var x y z) = state.clock z ∧ state.ptr_eq_oracle (set_var x y z) = state.ptr_eq_oracle z := by
  simp [set_var]

/- HOL4: set_var x y (z with clock := k) = set_var x y z with clock := k -/
theorem set_var_with_const {α β : Type} (x : Nat) (y : v) (k : Nat) (z : state α β) :
    set_var x y { z with clock := k } = { set_var x y z with clock := k } := by
  simp [set_var]

/- HOL4: (set_vars xs ys z).ffi = z.ffi ∧ (set_vars xs ys z).clock = z.clock ∧
  (set_vars xs ys z).ptr_eq_oracle = z.ptr_eq_oracle -/
theorem set_vars_const {α β : Type} (xs : List Nat) (ys : List v) (z : state β α) :
    state.ffi (set_vars xs ys z) = state.ffi z ∧
      state.clock (set_vars xs ys z) = state.clock z ∧ state.ptr_eq_oracle (set_vars xs ys z) = state.ptr_eq_oracle z := by
  simp [set_vars]

/- HOL4: set_vars xs ys (z with clock := k) = set_vars xs ys z with clock := k -/
theorem set_vars_with_const {α β : Type} (xs : List Nat) (ys : List v) (k : Nat) (z : state α β) :
    set_vars xs ys { z with clock := k } = { set_vars xs ys z with clock := k } := by
  simp [set_vars]

/- HOL4: (call_env x s y).ffi = y.ffi ∧ (call_env x s y).clock = y.clock ∧ (call_env x s y).ptr_eq_oracle = y.ptr_eq_oracle -/
theorem call_env_const {α β : Type} (x : List v) (s : Option Nat) (y : state β α) :
    state.ffi (call_env x s y) = state.ffi y ∧
      state.clock (call_env x s y) = state.clock y ∧ state.ptr_eq_oracle (call_env x s y) = state.ptr_eq_oracle y := by
  simp [call_env]

/- HOL4: call_env x s (y with clock := z) = call_env x s y with clock := z -/
theorem call_env_with_const {α β : Type} (x : List v) (s : Option Nat) (z : Nat) (y : state α β) :
    call_env x s { y with clock := z } = { call_env x s y with clock := z } := by
  simp [call_env]

/- HOL4: (push_env x y z).ffi = z.ffi ∧ (push_env x y z).clock = z.clock ∧ (push_env x y z).code = z.code ∧
  (push_env x y z).compile_oracle = z.compile_oracle ∧ (push_env x y z).compile = z.compile ∧
  (push_env x y z).refs = z.refs ∧ (push_env x y z).global = z.global ∧ (push_env x y z).ptr_eq_oracle = z.ptr_eq_oracle -/
theorem push_env_const {α β : Type} (x : spt v) (y : Prop) (z : state β α) :
    state.ffi (push_env x y z) = state.ffi z ∧
      state.clock (push_env x y z) = state.clock z ∧
        state.code (push_env x y z) = state.code z ∧
          state.compile_oracle (push_env x y z) = state.compile_oracle z ∧
            state.compile (push_env x y z) = state.compile z ∧
              state.refs (push_env x y z) = state.refs z ∧
                state.global (push_env x y z) = state.global z ∧
                  state.ptr_eq_oracle (push_env x y z) = state.ptr_eq_oracle z := by
  by_cases hy : y <;> simp [push_env, hy]

/- HOL4: push_env x y (z with clock := k) = push_env x y z with clock := k -/
theorem push_env_with_const {α β : Type} (x : spt v) (y : Prop) (k : Nat) (z : state α β) :
    push_env x y { z with clock := k } = { push_env x y z with clock := k } := by
  by_cases hy : y <;> simp [push_env, hy]

/- HOL4: pop_env (z with clock := k) = OPTION_MAP (λz. z with clock := k) (pop_env z) -/
theorem pop_env_with_const {α β : Type} (k : Nat) (z : state α β) :
    pop_env { z with clock := k } = OPTION_MAP (fun z => { z with clock := k }) (pop_env z) := by
  cases hs : state.stack z with
    | nil => simp [pop_env, hs, OPTION_MAP]
    | cons head tail => cases head <;> simp [pop_env, hs, OPTION_MAP]

/- HOL4: pop_env a = SOME b ⇒ b.ffi = a.ffi ∧ b.clock = a.clock ∧ b.stack_max = a.stack_max ∧ b.ptr_eq_oracle = a.ptr_eq_oracle -/
theorem pop_env_const {α β : Type} (a : state α β) (b : state α β) :
    pop_env a = some b →
      state.ffi b = state.ffi a ∧
        state.clock b = state.clock a ∧
          state.stack_max b = state.stack_max a ∧ state.ptr_eq_oracle b = state.ptr_eq_oracle a := by
  intro h
  cases hs : state.stack a with
  | nil => simp [pop_env, hs] at h
  | cons head tail =>
    cases head with
    | Env ss e =>
      simp [pop_env, hs] at h
      cases h
      simp
    | Exc ss e n =>
      simp [pop_env, hs] at h
      cases h
      simp

/- HOL4: cut_state names s = NONE ⇔ cut_env names s.locals = NONE -/
theorem cut_state_eq_none {α β : Type} (names : spt Unit) (s : state α β) :
    (cut_state names s = none) = (cut_env names (state.locals s) = none) := by
  cases h : cut_env names (state.locals s) <;> simp [cut_state, h]

/- HOL4: s with clock := s.clock = s -/
theorem with_same_clock {γ ffi : Type} (s : state γ ffi) : { s with clock := state.clock s } = s := by
  cases s <;> rfl

/- HOL4: ∀exps s1 res s2.
    evaluate (exps,s1) = (res,s2) ∧ res ≠ SOME (Rerr (Rabort Rtimeout_error)) ⇒
    ∀ck. evaluate (exps,s1 with clock := s1.clock + ck) = (res,s2 with clock := s2.clock + ck) -/
theorem evaluate_add_clock {α β : Type} (exps : prog) (s1 : state α β) (res : Option (result (List v) v)) (s2 : state α β) :
    evaluate (exps, s1) = (res, s2) ∧ ¬res = some (Rerr (Rabort Rtimeout_error)) →
      ∀ (ck : Nat),
        evaluate (exps, { s1 with clock := state.clock s1 + ck }) = (res, { s2 with clock := state.clock s2 + ck }) := by
  rintro ⟨h, hn⟩ ck
  have sim := Aux.M17PartQ.eval_sim exps s1 ck
  rw [h] at sim
  exact sim.finish hn

/- HOL4: cut_state_opt x y = SOME z ⇒ z.ffi = y.ffi ∧ z.global = y.global ∧ z.ptr_eq_oracle = y.ptr_eq_oracle -/
theorem cut_state_opt_const {α β : Type} (x : Option (spt Unit)) (y : state α β) (z : state α β) :
    cut_state_opt x y = some z →
      state.ffi z = state.ffi y ∧ state.global z = state.global y ∧ state.ptr_eq_oracle z = state.ptr_eq_oracle y := by
  cases x with
  | none =>
    intro h
    simp [cut_state_opt] at h
    cases h
    simp
  | some names =>
    intro h
    obtain ⟨env, henv, rfl⟩ := (cut_state_eq_some names y z).mp (by simpa [cut_state_opt] using h)
    simp [cut_state]

/- HOL4: do_app x y z = Rval (a,b) ⇒ z.ffi.io_events ≼ b.ffi.io_events -/
theorem do_app_io_events_mono {α β : Type} (x : op) (y : List v) (z : state α β) (a : v) (b : state α β) :
    do_app x y z = Rval (a, b) → isPREFIX (ffi_state.io_events (state.ffi z)) (ffi_state.io_events (state.ffi b)) := by
  exact Aux.M17PartQ.app_events x y z (a,b)

/- HOL4: (dec_clock s).ffi = s.ffi ∧ (dec_clock s).code = s.code ∧ (dec_clock s).compile_oracle = s.compile_oracle ∧
  (dec_clock s).compile = s.compile ∧ (dec_clock s).refs = s.refs ∧ (dec_clock s).global = s.global ∧
  (dec_clock s).ptr_eq_oracle = s.ptr_eq_oracle -/
theorem dec_clock_const {α β : Type} (s : state β α) :
    state.ffi (dec_clock s) = state.ffi s ∧
      state.code (dec_clock s) = state.code s ∧
        state.compile_oracle (dec_clock s) = state.compile_oracle s ∧
          state.compile (dec_clock s) = state.compile s ∧
            state.refs (dec_clock s) = state.refs s ∧
              state.global (dec_clock s) = state.global s ∧ state.ptr_eq_oracle (dec_clock s) = state.ptr_eq_oracle s := by
  simp [dec_clock]

/- HOL4: (add_space s k).ffi = s.ffi ∧ (add_space s k).ptr_eq_oracle = s.ptr_eq_oracle -/
theorem add_space_const {α β : Type} (s : state β α) (k : Nat) :
    state.ffi (add_space s k) = state.ffi s ∧ state.ptr_eq_oracle (add_space s k) = state.ptr_eq_oracle s := by
  simp [add_space]

/- HOL4: ∀exps s1 res s2. evaluate (exps,s1) = (res,s2) ⇒ s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_io_events_mono {α β : Type} (exps : prog) (s1 : state α β) (res : Option (result (List v) v)) (s2 : state α β) :
    evaluate (exps, s1) = (res, s2) → isPREFIX (ffi_state.io_events (state.ffi s1)) (ffi_state.io_events (state.ffi s2)) := by
  intro h
  have g := Aux.M17PartQ.eval_events exps s1
  rw [h] at g
  exact g

/- HOL4: (s with clock := y).ffi = s.ffi -/
theorem with_clock_ffi {γ ffi : Type} (y : Nat) (s : state γ ffi) :
    state.ffi { s with clock := y } = state.ffi s := by
  rfl

/- HOL4: jump_exc (s with clock := k) = OPTION_MAP (λs. s with clock := k) (jump_exc s) -/
theorem jump_exc_with_const {α β : Type} (k : Nat) (s : state α β) :
    jump_exc { s with clock := k } = OPTION_MAP (fun s => { s with clock := k }) (jump_exc s) := by
  by_cases h : state.handler s < LENGTH (state.stack s)
  · rw [jump_exc, if_pos h]
    cases hl : LASTN (state.handler s + 1) (state.stack s) with
    | nil =>
      have hj : jump_exc s = none := by simp [jump_exc, h, hl]
      rw [hj]
      rfl
    | cons head tail =>
      cases head with
      | Env ss e =>
        have hj : jump_exc s = none := by simp [jump_exc, h, hl]
        rw [hj]
        rfl
      | Exc ss e n =>
        have hj : jump_exc s = some { s with locals := e, locals_size := ss, stack := tail, handler := n } := by
          simp [jump_exc, h, hl]
        rw [hj]
        rfl
  · simp [jump_exc, h, OPTION_MAP]

/- HOL4: ∀exps s extra.
    (SND (evaluate (exps,s))).ffi.io_events ≼ (SND (evaluate (exps,s with clock := s.clock + extra))).ffi.io_events -/
theorem evaluate_add_clock_io_events_mono {α β : Type} (exps : prog) (s : state α β) (extra : Nat) :
    isPREFIX (ffi_state.io_events (state.ffi (Prod.snd (evaluate (exps, s)))))
      (ffi_state.io_events (state.ffi (Prod.snd (evaluate (exps, { s with clock := state.clock s + extra }))))) := by
  exact (Aux.M17PartQ.eval_sim exps s extra).events

/- HOL4: semantics ffi prog co cc pe aw lim ss start = Diverge l ⇒ LPREFIX (fromList ffi.io_events) l -/
theorem semantics_Div_IMP_LPREFIX {α β : Type} [Nonempty α] [Nonempty β] (ffi : ffi_state α) (prog : spt (Nat × dataLang.prog × metadata)) (co : Nat → β × List (Nat × Nat × dataLang.prog × metadata)) (cc : β → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × β)) (pe : Nat → Nat → Prop) (aw : arch_width) (lim : limits) (ss : spt Nat) (start : Nat) (l : llist io_event) :
    semantics ffi prog co cc pe aw lim ss start = Diverge l → LPREFIX (llist.fromList (ffi_state.io_events ffi)) l := by
  intro h
  have g := Aux.M17PartQ.sem_prefix ffi prog co cc pe aw lim ss start
  rw [h] at g
  exact g

/- HOL4: semantics ffi prog co cc pe aw lim ss start = Terminate tt l ⇒ ffi.io_events ≼ l -/
theorem semantics_Term_IMP_PREFIX {α β : Type} [Nonempty α] [Nonempty β] (ffi : ffi_state α) (prog : spt (Nat × dataLang.prog × metadata)) (co : Nat → β × List (Nat × Nat × dataLang.prog × metadata)) (cc : β → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × β)) (pe : Nat → Nat → Prop) (aw : arch_width) (lim : limits) (ss : spt Nat) (start : Nat) (tt : outcome) (l : List io_event) :
    semantics ffi prog co cc pe aw lim ss start = Terminate tt l → isPREFIX (ffi_state.io_events ffi) l := by
  intro h
  have g := Aux.M17PartQ.sem_prefix ffi prog co cc pe aw lim ss start
  rw [h] at g
  exact g

/- HOL4: implements {Terminate Resource_limit_hit ffi.io_events} {semantics ffi (fromAList prog) co cc pe aw lim ss start} -/
theorem Resource_limit_hit_implements_semantics {α β : Type} [Nonempty α] [Nonempty β] (ffi : ffi_state α) (prog : List (Nat × Nat × dataLang.prog × metadata)) (co : Nat → β × List (Nat × Nat × dataLang.prog × metadata)) (cc : β → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × β)) (pe : Nat → Nat → Prop) (aw : arch_width) (lim : limits) (ss : spt Nat) (start : Nat) :
    implements (INSERT (Terminate Resource_limit_hit (ffi_state.io_events ffi)) EMPTY)
      (INSERT (semantics ffi (fromAList prog) co cc pe aw lim ss start) EMPTY) := by
  exact Aux.M17PartQ.resource_prefix
    (Aux.M17PartQ.sem_prefix ffi (fromAList prog) co cc pe aw lim ss start)

/- HOL4: ∀n m. get_code_labels (mk_ticks n m) ⊆ get_code_labels m -/
theorem get_code_labels_mk_ticks (n : Nat) (m : prog) :
    SUBSET (get_code_labels (mk_ticks n m)) (get_code_labels m) := by
  have htick : ∀ p : prog, SUBSET (get_code_labels (dataLang.Seq dataLang.Tick p)) (get_code_labels p) := by
    intro p x hx
    have hx' : UNION EMPTY (get_code_labels p) x := by simpa [get_code_labels] using hx
    simpa [UNION, EMPTY] using hx'
  induction n generalizing m with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x hx
    apply htick m x
    apply ih (dataLang.Seq dataLang.Tick m) x
    simpa [mk_ticks, FUNPOW] using hx

/- HOL4: ∀v. v_to_list v = SOME [] ⇔ ∃ts. v = Block ts nil_tag [] -/
theorem v_to_list_SOME_NIL_IFF (v : dataSem.v) :
    (v_to_list v = some []) = ∃ ts, v = dataSem.v.Block ts nil_tag [] := by
  cases v with
  | Number n => simp [v_to_list]
  | Word64 w => simp [v_to_list]
  | CodePtr p => simp [v_to_list]
  | RefPtr r p => simp [v_to_list]
  | Block ts tag xs =>
    cases xs with
    | nil => simp [v_to_list]
    | cons h xs => cases xs with
      | nil => simp [v_to_list]
      | cons h' xs =>
        cases xs with
        | nil =>
          simp only [v_to_list] 
          split <;> simp
          cases hv : v_to_list h' <;> simp [hv]
        | cons a rest => simp [v_to_list]

/- HOL4: ∀v x xs ts. v_to_list v = SOME (x::xs) ⇒ ∃ts' ys. v = Block ts' cons_tag [x; ys] ∧ v_to_list ys = SOME xs -/
theorem v_to_list_SOME_CONS_IMP {α : Type} (v : dataSem.v) (x : dataSem.v) (xs : List dataSem.v) (ts : α) :
    v_to_list v = some (x :: xs) → ∃ ts' ys, v = dataSem.v.Block ts' cons_tag [x, ys] ∧ v_to_list ys = some xs := by
  intro h
  cases v with
  | Number n => simp [v_to_list] at h
  | Word64 w => simp [v_to_list] at h
  | CodePtr p => simp [v_to_list] at h
  | RefPtr r p => simp [v_to_list] at h
  | Block t tag l =>
    cases l with
    | nil => simp [v_to_list] at h
    | cons hd tl =>
      cases tl with
      | nil => simp [v_to_list] at h
      | cons bt rest =>
        cases rest with
        | nil =>
          by_cases ht : tag = cons_tag
          · cases hv : v_to_list bt with
            | none => simp [v_to_list, ht, hv] at h
            | some ys =>
              simp [v_to_list, ht, hv] at h
              rcases h with ⟨hhd, hys⟩
              subst hhd
              subst hys
              subst tag
              exact ⟨t, bt, by rfl, hv⟩
          · simp [v_to_list, ht] at h
        | cons a rest => simp [v_to_list] at h

/- HOL4: do_app op xs s = Rval (r,s1) ∧ s1.safe_for_space ⇒ s.safe_for_space -/
theorem do_app_safe_for_space_mono {α β : Type} (op : closLang.op) (xs : List v) (s : state α β) (r : v) (s1 : state α β) :
    do_app op xs s = Rval (r, s1) ∧ state.safe_for_space s1 → state.safe_for_space s := by
  rintro ⟨h, hs⟩
  exact (Aux.M17PartR.app_growth _ _ _ _ h).1.safe hs

/- HOL4: ∀prog s res s1. evaluate (prog,s) = (res,s1) ∧ s1.safe_for_space ⇒ s.safe_for_space -/
theorem evaluate_safe_for_space_mono {γ ffi : Type} (prog : dataLang.prog) (s : state γ ffi) (res : Option (result (List v) v)) (s1 : state γ ffi) :
    evaluate (prog, s) = (res, s1) ∧ state.safe_for_space s1 → state.safe_for_space s := by
  rintro ⟨h, hs⟩
  have g := Aux.M17PartR.eval_growth prog s
  rw [h] at g
  exact g.safe hs

/- HOL4: cut_state_opt names_opt (s with limits := lim) = OPTION_MAP (λt. t with limits := lim) (cut_state_opt names_opt s) -/
theorem cut_state_opt_with_lim {β α : Type} (names_opt : Option (spt Unit)) (lim : limits) (s : state α β) :
    cut_state_opt names_opt { s with limits := lim } =
      OPTION_MAP (fun t => { t with limits := lim }) (cut_state_opt names_opt s) := by
  cases names_opt with
  | none => rfl
  | some ns => simp only [cut_state_opt, cut_state]; split <;> rfl

/- HOL4: ∀c s r s' limits.
    evaluate (c,s) = (r,s') ⇒
    ∃smx safe peak.
      evaluate (c,s with limits := limits) =
      (r,s' with <|limits := limits; stack_max := smx; safe_for_space := safe; peak_heap_length := peak|>) -/
theorem evaluate_swap_limits {α β : Type} (c : prog) (s : state α β) (r : Option (result (List v) v)) (s' : state α β) (limits : dataSem.limits) :
    evaluate (c, s) = (r, s') →
      ∃ smx safe peak,
        evaluate (c, { s with limits := limits }) =
          (r, { s' with stack_max := smx, limits := limits, safe_for_space := safe, peak_heap_length := peak }) := by
  intro he
  have h := Aux.M17PartR.eval_sim c
    (Aux.M17PartR.Rel.limit s limits s.stack_max s.safe_for_space s.peak_heap_length)
  rw [he] at h
  obtain ⟨e,k⟩ := h (fun h => False.elim h)
  generalize evaluate (c, {s with limits := limits}) = y at *
  rcases y with ⟨r',t⟩
  change r = r' at e
  subst r'
  change Aux.M17PartR.Rel (.limit limits) s' t at k
  cases k
  exact ⟨_,_,_,rfl⟩

/- HOL4: ∀c s r s'. FST (evaluate (c,s)) = FST (evaluate (c,s with limits := zero_limits)) -/
theorem evaluate_zero_limits_FST {δ γ β α : Type} (c : prog) (s : state α β) (r : γ) (s' : δ) :
    Prod.fst (evaluate (c, s)) = Prod.fst (evaluate (c, { s with limits := zero_limits })) := by
  obtain ⟨_,_,_,h⟩ := evaluate_swap_limits c s _ _ zero_limits rfl
  rw [h]

/- HOL4: ∀c s r s'. (SND (evaluate (c,s))).ffi = (SND (evaluate (c,s with limits := zero_limits))).ffi -/
theorem evaluate_zero_limits_ffi {δ γ β α : Type} (c : prog) (s : state α β) (r : γ) (s' : δ) :
    state.ffi (Prod.snd (evaluate (c, s))) = state.ffi (Prod.snd (evaluate (c, { s with limits := zero_limits }))) := by
  obtain ⟨_,_,_,h⟩ := evaluate_swap_limits c s _ _ zero_limits rfl
  rw [h]

/- HOL4: find_code dest x code sizes = foo ⇒
  ∃other_size. find_code dest x code other_sizes = OPTION_MAP (λ(args,exp,size). (args,exp,other_size)) foo -/
theorem find_code_upto_size {α β γ δ : Type} (dest : Option Nat) (x : List v) (code : spt (Nat × α × γ)) (sizes : spt β) (foo : Option (List v × α × Option β)) (other_sizes : spt δ) :
    find_code dest x code sizes = foo →
      ∃ other_size, find_code dest x code other_sizes = OPTION_MAP (fun (args, (exp, _)) => (args, exp, other_size)) foo := by
  rintro rfl
  cases dest <;> simp only [find_code] <;>
    (repeat' split) <;> first | exact ⟨none, rfl⟩ | exact ⟨_, rfl⟩

/- HOL4: ∀op vs s q s'. do_app op vs s = Rval (q,s') ⇒ s.stack = s'.stack -/
theorem do_app_stack_eq {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) :
    do_app op vs s = Rval (q, s') → state.stack s = state.stack s' := by
  intro h
  exact (Aux.M17PartR.app_growth _ _ _ _ h).2.symm

/- HOL4: ∀op vs s q s' stk.
    do_app op vs s = Rval (q,s') ∧ LIST_REL stack_frame_size_rel s.stack stk ⇒
    LIST_REL stack_frame_size_rel s'.stack stk -/
theorem do_app_stack_frame_size_rel {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) (q : v) (s' : state α β) (stk : List stack) :
    do_app op vs s = Rval (q, s') ∧ LIST_REL stack_frame_size_rel (state.stack s) stk →
      LIST_REL stack_frame_size_rel (state.stack s') stk := by
  rintro ⟨h, hs⟩
  rwa [← do_app_stack_eq _ _ _ _ _ h]

/- HOL4: cut_state_opt names_opt (s with <|locals_size := lsz; stack := xs; stack_frame_sizes := sfs|>) =
  OPTION_MAP (λt. t with <|locals_size := lsz; stack := xs; stack_frame_sizes := sfs|>) (cut_state_opt names_opt s) -/
theorem cut_state_opt_with_sfs {β α : Type} (names_opt : Option (spt Unit)) (lsz : Option Nat) (xs : List stack) (sfs : spt Nat) (s : state α β) :
    cut_state_opt names_opt { s with locals_size := lsz, stack := xs, stack_frame_sizes := sfs } =
      OPTION_MAP (fun t => { t with locals_size := lsz, stack := xs, stack_frame_sizes := sfs })
        (cut_state_opt names_opt s) := by
  cases names_opt with
  | none => rfl
  | some ns => simp only [cut_state_opt, cut_state]; split <;> rfl

/- HOL4: cut_state_opt names_opt s = SOME s1 ⇒ s1.stack = s.stack -/
theorem cut_state_opt_stack {β α : Type} (names_opt : Option (spt Unit)) (s : state α β) (s1 : state α β) :
    cut_state_opt names_opt s = some s1 → state.stack s1 = state.stack s := by
  unfold cut_state_opt cut_state
  (repeat' split) <;> intro h <;> cases h <;> rfl

/- HOL4: ∀c s r s' xs lsz sfs.
    evaluate (c,s) = (r,s') ∧ LIST_REL stack_frame_size_rel s.stack xs ⇒
    (let
       s0 = s with <|locals_size := lsz; stack := xs; stack_frame_sizes := sfs|>
     in
       ∃xs lsz smx safe peak sfs'.
         evaluate (c,s0) =
         (r,s' with <|locals_size := lsz; safe_for_space := safe; stack := xs; stack_frame_sizes := sfs'; stack_max := smx; peak_heap_length := peak|>) ∧
         LIST_REL stack_frame_size_rel s'.stack xs) -/
theorem evaluate_swap_stack_frame_sizes_aux {β α : Type} (c : prog) (s : state α β) (r : Option (result (List v) v)) (s' : state α β) (xs : List stack) (lsz : Option Nat) (sfs : spt Nat) :
    evaluate (c, s) = (r, s') ∧ LIST_REL stack_frame_size_rel (state.stack s) xs →
      let s0 := { s with locals_size := lsz, stack := xs, stack_frame_sizes := sfs };
      ∃ xs lsz smx safe peak sfs',
        evaluate (c, s0) =
            (r,
              { s' with
                locals_size := lsz, stack := xs, stack_max := smx, stack_frame_sizes := sfs',
                safe_for_space := safe, peak_heap_length := peak }) ∧
          LIST_REL stack_frame_size_rel (state.stack s') xs := by
  rintro ⟨he,hr⟩
  have ef : stack_frame_size_rel = Aux.M17PartR.Frame :=
    Aux.M17PartR.frame_transfer _ (by intro a b; cases a <;> cases b <;> rfl)
  rw [ef] at hr ⊢
  dsimp only
  have h := Aux.M17PartR.eval_sim c
    (Aux.M17PartR.Rel.sizes s lsz xs s.stack_max sfs s.safe_for_space s.peak_heap_length hr)
  rw [he] at h
  obtain ⟨e,k⟩ := h (fun h => False.elim h)
  generalize evaluate (c, {s with locals_size := lsz, stack := xs, stack_frame_sizes := sfs}) = y at *
  rcases y with ⟨r',t⟩
  change r = r' at e
  subst r'
  change Aux.M17PartR.Rel .sizes s' t at k
  cases k
  exact ⟨_,_,_,_,_,_,rfl,by assumption⟩

/- HOL4: ∀c s r s' lss.
    evaluate (c,s) = (r,s') ⇒
    ∃xs lsz sfs smx safe peak.
      evaluate (c,s with locals_size := lss) =
      (r,
       s' with
       <|locals_size := lsz; safe_for_space := safe; stack := xs; stack_frame_sizes := sfs; stack_max := smx;
         peak_heap_length := peak|>) ∧ LIST_REL stack_frame_size_rel s'.stack xs -/
theorem evaluate_swap_local_sizes {α β : Type} (c : prog) (s : state α β) (r : Option (result (List v) v)) (s' : state α β) (lss : Option Nat) :
    evaluate (c, s) = (r, s') →
      ∃ xs lsz sfs smx safe peak,
        evaluate (c, { s with locals_size := lss }) =
            (r,
              { s' with
                locals_size := lsz, stack := xs, stack_max := smx, stack_frame_sizes := sfs,
                safe_for_space := safe, peak_heap_length := peak }) ∧
          LIST_REL stack_frame_size_rel (state.stack s') xs := by
  intro h
  have ef : stack_frame_size_rel = Aux.M17PartR.Frame :=
    Aux.M17PartR.frame_transfer _ (by intro a b; cases a <;> cases b <;> rfl)
  have hr : LIST_REL stack_frame_size_rel s.stack s.stack := by
    rw [ef]
    exact Aux.M17PartR.frames_refl _
  obtain ⟨x,l,m,b,p,f,g⟩ := evaluate_swap_stack_frame_sizes_aux c s r s' s.stack lss s.stack_frame_sizes ⟨h,hr⟩
  exact ⟨x,l,f,m,b,p,g⟩

/- HOL4: ∀c s r s' sfs.
    evaluate (c,s) = (r,s') ⇒
    ∃xs lsz smx safe peak sfs'.
      evaluate (c,s with stack_frame_sizes := sfs) =
      (r,
       s' with
       <|locals_size := lsz; safe_for_space := safe; stack := xs; stack_frame_sizes := sfs'; stack_max := smx;
         peak_heap_length := peak|>) ∧ LIST_REL stack_frame_size_rel s'.stack xs -/
theorem evaluate_swap_stack_frame_sizes {α β : Type} (c : prog) (s : state α β) (r : Option (result (List v) v)) (s' : state α β) (sfs : spt Nat) :
    evaluate (c, s) = (r, s') →
      ∃ xs lsz smx safe peak sfs',
        evaluate (c, { s with stack_frame_sizes := sfs }) =
            (r,
              { s' with
                locals_size := lsz, stack := xs, stack_max := smx, stack_frame_sizes := sfs',
                safe_for_space := safe, peak_heap_length := peak }) ∧
          LIST_REL stack_frame_size_rel (state.stack s') xs := by
  intro h
  have ef : stack_frame_size_rel = Aux.M17PartR.Frame :=
    Aux.M17PartR.frame_transfer _ (by intro a b; cases a <;> cases b <;> rfl)
  have hr : LIST_REL stack_frame_size_rel s.stack s.stack := by
    rw [ef]
    exact Aux.M17PartR.frames_refl _
  exact evaluate_swap_stack_frame_sizes_aux c s r s' s.stack s.locals_size sfs ⟨h,hr⟩

/- HOL4: ∀c s r s'. FST (evaluate (c,s)) = FST (evaluate (c,s with stack_frame_sizes := LN)) -/
theorem evaluate_stack_frame_sizes_FST {δ γ β α : Type} (c : prog) (s : state α β) (r : γ) (s' : δ) :
    Prod.fst (evaluate (c, s)) = Prod.fst (evaluate (c, { s with stack_frame_sizes := LN })) := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := evaluate_swap_stack_frame_sizes c s _ _ LN rfl
  rw [h]

/- HOL4: ∀c s r s'. (SND (evaluate (c,s))).ffi = (SND (evaluate (c,s with stack_frame_sizes := LN))).ffi -/
theorem evaluate_stack_frame_sizes_ffi {δ γ β α : Type} (c : prog) (s : state α β) (r : γ) (s' : δ) :
    state.ffi (Prod.snd (evaluate (c, s))) = state.ffi (Prod.snd (evaluate (c, { s with stack_frame_sizes := LN }))) := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := evaluate_swap_stack_frame_sizes c s _ _ LN rfl
  rw [h]

/- HOL4: semantics ffi code co cc pe aw lim ss start = semantics ffi code co cc pe aw zero_limits LN start -/
theorem semantics_zero_limits {α β : Type} [Nonempty α] [Nonempty β] (ffi : ffi_state α) (code : spt (Nat × prog × metadata)) (co : Nat → β × List (Nat × Nat × prog × metadata)) (cc : β → List (Nat × Nat × prog × metadata) → Option (mlstring × List (word (Fin 64)) × β)) (pe : Nat → Nat → Prop) (aw : arch_width) (lim : limits) (ss : spt Nat) (start : Nat) :
    semantics ffi code co cc pe aw lim ss start = semantics ffi code co cc pe aw zero_limits LN start := by
  let p := dataLang.Call none (some start) [] none
  let init := initial_state ffi code co cc pe aw True
  have hres (k : Nat) :
      (evaluate (p,init lim ss k)).1 = (evaluate (p,init zero_limits LN k)).1 :=
    (evaluate_zero_limits_FST p (init lim ss k) () ()).trans
      (evaluate_stack_frame_sizes_FST p (init zero_limits ss k) () ())
  have hffi (k : Nat) :
      (evaluate (p,init lim ss k)).2.ffi = (evaluate (p,init zero_limits LN k)).2.ffi :=
    (evaluate_zero_limits_ffi p (init lim ss k) () ()).trans
      (evaluate_stack_frame_sizes_ffi p (init zero_limits ss k) () ())
  dsimp only [p, init] at hres hffi
  unfold semantics
  simp only [Aux.M17PartR.observe, hres, hffi]

/- HOL4: do_app op xs s1 = Rval (v,s2) ⇒ option_le s1.stack_max s2.stack_max -/
theorem do_app_stack_max {α β : Type} (op : closLang.op) (xs : List v) (s1 : state α β) (v : dataSem.v) (s2 : state α β) :
    do_app op xs s1 = Rval (v, s2) → option_le (state.stack_max s1) (state.stack_max s2) := by
  intro h
  exact (Aux.M17PartR.app_growth _ _ _ _ h).1.mono

/- HOL4: ∀c2 s res s1. evaluate (c2,s) = (res,s1) ⇒ option_le s.stack_max s1.stack_max -/
theorem evaluate_option_le_stack_max {α β : Type} (c2 : prog) (s : state α β) (res : Option (result (List v) v)) (s1 : state α β) :
    evaluate (c2, s) = (res, s1) → option_le (state.stack_max s) (state.stack_max s1) := by
  intro h
  have g := Aux.M17PartR.eval_growth c2 s
  rw [h] at g
  exact g.mono

/- HOL4: do_app op vs s = Rval (v,s1) ∧ s1.safe_for_space ∧ cc_co_only_diff s t ⇒
  ∃t1. do_app op vs t = Rval (v,t1) ∧ cc_co_only_diff s1 t1 -/
theorem do_app_cc_co_only_diff_rval {α β γ : Type} (op : closLang.op) (vs : List v) (s : state α β) (v : dataSem.v) (s1 : state α β) (t : state γ β) :
    do_app op vs s = Rval (v, s1) ∧ state.safe_for_space s1 ∧ cc_co_only_diff s t →
      ∃ t1, do_app op vs t = Rval (v, t1) ∧ cc_co_only_diff s1 t1 := by
  rintro ⟨h,hs,hc⟩
  refine ⟨Aux.M17PartR.recode s1 t, ?_, ?_⟩
  · have e := Aux.M17PartR.app_recode op vs s t (Aux.M17PartR.app_not_install h hs)
    rw [h, ← Aux.M17PartR.recode_eq (s := s) (t := t) hc] at e
    exact e
  · simp only [cc_co_only_diff, Aux.M17PartR.recode, and_self]

/- HOL4: do_app op vs s = Rerr r ∧ op ≠ Install ∧ cc_co_only_diff s t ⇒ do_app op vs t = Rerr r -/
theorem do_app_cc_co_only_diff_rerr {α β γ : Type} (op : closLang.op) (vs : List v) (s : state α β) (r : error_result v) (t : state γ β) :
    do_app op vs s = Rerr r ∧ ¬op = Install ∧ cc_co_only_diff s t → do_app op vs t = Rerr r := by
  rintro ⟨h,hn,hc⟩
  have e := Aux.M17PartR.app_recode op vs s t hn
  rw [h, ← Aux.M17PartR.recode_eq (s := s) (t := t) hc] at e
  exact e

/- HOL4: pop_env s2 = SOME s1 ⇒ (s1.safe_for_space ⇔ s2.safe_for_space) -/
theorem pop_env_safe_for_space {α β : Type} (s2 : state α β) (s1 : state α β) :
    pop_env s2 = some s1 → state.safe_for_space s1 = state.safe_for_space s2 := by
  unfold pop_env
  (repeat' split) <;> intro h <;> cases h <;> rfl

/- HOL4: cc_co_only_diff s2 t2 ∧ pop_env s2 = SOME s1 ⇒ ∃t1. pop_env t2 = SOME t1 ∧ cc_co_only_diff s1 t1 -/
theorem pop_env_cc_co_only_diff {α β γ : Type} (s2 : state α β) (t2 : state γ β) (s1 : state α β) :
    cc_co_only_diff s2 t2 ∧ pop_env s2 = some s1 → ∃ t1, pop_env t2 = some t1 ∧ cc_co_only_diff s1 t1 := by
  rintro ⟨h, he⟩
  unfold pop_env at *
  rw [← h.2.2.1]
  unfold cc_co_only_diff at *
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u⟩ := h
  (repeat' split at he) <;> cases he <;>
    refine ⟨_, rfl, ?_⟩ <;> simp only [d,e,f,g,i,j,k,l,m,n,o,p,q,r,u,and_self]

/- HOL4: cc_co_only_diff s t ⇒
  cc_co_only_diff (call_env args1 ss (push_env x'' b (dec_clock s))) (call_env args1 ss (push_env x'' b (dec_clock t))) -/
theorem cc_co_only_diff_call_env {α β γ : Type} (s : state α β) (t : state γ β) (args1 : List v) (ss : Option Nat) (x'' : spt v) (b : Prop) :
    cc_co_only_diff s t →
      cc_co_only_diff (call_env args1 ss (push_env x'' b (dec_clock s)))
        (call_env args1 ss (push_env x'' b (dec_clock t))) := by
  intro h
  unfold cc_co_only_diff at *
  obtain ⟨a,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u,w⟩ := h
  unfold call_env push_env dec_clock
  split <;> simp only [c,d,e,f,g,i,j,k,l,m,n,o,p,q,r,u,w,and_self]

/- HOL4: t.locals = s.locals ⇒ cut_state_opt names_opt t = OPTION_MAP (λu. t with locals := u.locals) (cut_state_opt names_opt s) -/
theorem cut_state_opt_cc_co_full {α ffi β : Type} (t : state β ffi) (s : state α ffi) (names_opt : Option (spt Unit)) :
    state.locals t = state.locals s →
      cut_state_opt names_opt t = OPTION_MAP (fun u => { t with locals := state.locals u }) (cut_state_opt names_opt s) := by
  intro h
  cases names_opt with
  | none => simp [cut_state_opt, OPTION_MAP, ← h]
  | some ns => simp only [cut_state_opt, cut_state, h]; split <;> rfl

/- HOL4: cc_co_only_diff s t ∧ cut_state_opt names_opt s = SOME s1 ⇒ ∃t1. cut_state_opt names_opt t = SOME t1 ∧ cc_co_only_diff s1 t1 -/
theorem cut_cc_co {β ffi α : Type} (s : state α ffi) (t : state β ffi) (names_opt : Option (spt Unit)) (s1 : state α ffi) :
    cc_co_only_diff s t ∧ cut_state_opt names_opt s = some s1 →
      ∃ t1, cut_state_opt names_opt t = some t1 ∧ cc_co_only_diff s1 t1 := by
  rintro ⟨h, he⟩
  rw [cut_state_opt_cc_co_full t s names_opt h.1.symm, he]
  refine ⟨_, rfl, ?_⟩
  unfold cut_state_opt cut_state at he
  (repeat' split at he) <;> cases he <;> exact ⟨rfl, h.2⟩

/- HOL4: ∀prog s res s1 t.
    evaluate (prog,s) = (res,s1) ∧ s1.safe_for_space ∧ cc_co_only_diff s t ⇒
    ∃t1. evaluate (prog,t) = (res,t1) ∧ cc_co_only_diff s1 t1 -/
theorem evaluate_cc_co_only_diff {α β ffi : Type} (prog : dataLang.prog) (s : state α ffi) (res : Option (result (List v) v)) (s1 : state α ffi) (t : state β ffi) :
    evaluate (prog, s) = (res, s1) ∧ state.safe_for_space s1 ∧ cc_co_only_diff s t →
      ∃ t1, evaluate (prog, t) = (res, t1) ∧ cc_co_only_diff s1 t1 := by
  rintro ⟨h,hs,hc⟩
  have hr := Aux.M17PartR.Rel.compiler s t
  rw [← Aux.M17PartR.recode_eq (s := s) (t := t) hc] at hr
  have he := Aux.M17PartR.eval_sim prog hr
  rw [h] at he
  generalize evaluate (prog,t) = y at *
  rcases y with ⟨r,w⟩
  obtain ⟨e,k⟩ := he (fun _ => hs)
  change res = r at e
  subst r
  change Aux.M17PartR.Rel (.compiler t) s1 w at k
  cases k
  exact ⟨_, rfl, by simp only [cc_co_only_diff, Aux.M17PartR.recode, and_self]⟩

/- HOL4: ∀c2 s res s1. evaluate (c2,s) = (res,s1) ⇒ s1.limits.stack_limit = s.limits.stack_limit -/
theorem evaluate_stack_limit {α β : Type} (c2 : prog) (s : state α β) (res : Option (result (List v) v)) (s1 : state α β) :
    evaluate (c2, s) = (res, s1) → limits.stack_limit (state.limits s1) = limits.stack_limit (state.limits s) := by
  intro h
  have g := Aux.M17PartR.eval_growth c2 s
  rw [h] at g
  exact congrArg limits.stack_limit g.lim

/- HOL4: the F (OPTION_MAP ($> n) m) ⇒ option_le m (SOME n) -/
theorem the_le_IMP_option_le (n : Nat) (m : Option Nat) :
    the False (OPTION_MAP (GT.gt n) m) → option_le m (some n) := by
  cases m with
  | none => exact False.elim
  | some x => exact Nat.le_of_lt

/- HOL4: do_app op xs s = Rval (res,s1) ∧ s1.safe_for_space ∧ option_le s.stack_max (SOME s.limits.stack_limit) ⇒
  option_le s1.stack_max (SOME s1.limits.stack_limit) -/
theorem do_app_stack_max_le_stack_limit {α β : Type} (op : closLang.op) (xs : List v) (s : state α β) (res : v) (s1 : state α β) :
    do_app op xs s = Rval (res, s1) ∧
        state.safe_for_space s1 ∧ option_le (state.stack_max s) (some (limits.stack_limit (state.limits s))) →
      option_le (state.stack_max s1) (some (limits.stack_limit (state.limits s1))) := by
  rintro ⟨h, hs, hb⟩
  exact (Aux.M17PartR.app_growth _ _ _ _ h).1.bound hs hb

/- HOL4: ∀prog s res s1.
    evaluate (prog,s) = (res,s1) ∧ s1.safe_for_space ∧ option_le s.stack_max (SOME s.limits.stack_limit) ⇒
    option_le s1.stack_max (SOME s1.limits.stack_limit) -/
theorem evaluate_stack_max_le_stack_limit {α β : Type} (prog : dataLang.prog) (s : state α β) (res : Option (result (List v) v)) (s1 : state α β) :
    evaluate (prog, s) = (res, s1) ∧
        state.safe_for_space s1 ∧ option_le (state.stack_max s) (some (limits.stack_limit (state.limits s))) →
      option_le (state.stack_max s1) (some (limits.stack_limit (state.limits s1))) := by
  rintro ⟨h, hs, hb⟩
  have g := Aux.M17PartR.eval_growth prog s
  rw [h] at g
  exact g.bound hs hb

/- HOL4: (op_space_reset (BlockOp PtrEqual) ⇔ F) ∧ (op_requires_names (BlockOp PtrEqual) ⇔ F) ∧
  space_consumed s (BlockOp PtrEqual) vs = 0 ∧ stack_consumed sfs lims (BlockOp PtrEqual) vs = SOME 0 ∧
  lim_safe lims (BlockOp PtrEqual) vs -/
theorem PtrEqual_cost_facts {α β : Type} (s : state α β) (vs : List v) (sfs : spt Nat) (lims : limits) :
    op_space_reset (BlockOp PtrEqual) = False ∧
      op_requires_names (BlockOp PtrEqual) = False ∧
        space_consumed s (BlockOp PtrEqual) vs = 0 ∧
          stack_consumed sfs lims (BlockOp PtrEqual) vs = some 0 ∧ lim_safe lims (BlockOp PtrEqual) vs := by
  refine ⟨rfl, by simp [op_requires_names, op_space_reset], ?_, ?_, trivial⟩
  · delta space_consumed dataSem.space_consumed.match_1
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> try rfl
    · cases c <;> rfl
    cases c <;> cases a <;> try rfl
    all_goals cases d <;> try rfl
    all_goals cases b <;> rfl
  change (if allowed_op (BlockOp PtrEqual) (LENGTH vs) then some 0 else none) = some 0
  rw [if_pos (by simp [allowed_op])]

end dataProps
