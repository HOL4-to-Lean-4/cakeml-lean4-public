import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Misc.Misc
import CakeML.Aux.M11PartC.BviSize

open Classical
noncomputable section
namespace bvi_tmc
open HOL bvi closLang backend_common misc

/- HOL4: pure_op (Label _) _ = F, pure_op (FFI _) _ = F,
  pure_op (IntOp (Const n)) [] = small_enough_int n, pure_op (IntOp _) _ = F,
  pure_op (WordOp _) _ = F, pure_op (BlockOp (Cons _)) _ = T,
  pure_op (BlockOp _) _ = F, pure_op (GlobOp _) _ = F,
  pure_op (MemOp _) _ = F, pure_op Install _ = F, pure_op (ThunkOp _) _ = F -/
def pure_op {α : Type} : closLang.op → List α → Prop
  | .IntOp (.Const n), [] => small_enough_int n
  | .BlockOp (.Cons _), _ => True
  | _, _ => False

/- HOL4: pure_exp and pure_exps mutually recursively classify expressions whose
  operations are pure and whose variables are in scope. -/
mutual
  /- HOL4: pure_exp n (Var v) = (v < n) ∧ pure_exp n (Let es e) = (pure_exp n e ∧ pure_exps n es) ... -/
  def pure_exp (n : Nat) : bvi.exp → Prop
    | .Var v => v < n
    | .If _ _ _ => False
    | .Let es e => pure_exp n e ∧ pure_exps n es
    | .Raise _ | .Tick _ | .Call _ _ _ _ | .Force _ _ | .LetCall _ _ _ _ _ | .Return _ => False
    | .Op op args => pure_op op args ∧ pure_exps n args
  /- HOL4: pure_exps n [] = T ∧ pure_exps n (h::t) = (pure_exp n h ∧ pure_exps n t) -/
  def pure_exps (n : Nat) : List bvi.exp → Prop
    | [] => True
    | h :: t => pure_exp n h ∧ pure_exps n t
end

/- HOL4: dest_Cons (BlockOp (Cons block_tag)) = SOME block_tag ∧ dest_Cons _ = NONE -/
def dest_Cons : closLang.op → Option Nat
  | .BlockOp (.Cons n) => some n
  | _ => none

/- HOL4: call_block = CallBlock num (num list) call_block (num list) | RCall num (num list) -/
inductive call_block
  | CallBlock : Nat → List Nat → call_block → List Nat → call_block
  | RCall : Nat → List Nat → call_block
  deriving Inhabited

export call_block (CallBlock RCall)

/- HOL4: call_block_CONS is the datatype representation constructor for call_block -/
opaque call_block_CONS : (Nat × List Nat × call_block × List Nat) ⊕ (Nat × List Nat) → call_block

/- HOL4: call_block_CASE (CallBlock tag left child right) f f0 =
  f tag left child right ∧ call_block_CASE (RCall ts args) f f0 = f0 ts args -/
def call_block_CASE {α : Type} (x : call_block)
    (f : Nat → List Nat → call_block → List Nat → α)
    (f0 : Nat → List Nat → α) : α :=
  match x with
  | .CallBlock tag left child right => f tag left child right
  | .RCall ts args => f0 ts args

/- HOL4: call_block_size (CallBlock tag left child right) =
  1 + (tag + list_size (λx. x) left + (call_block_size child + list_size (λx. x) right)) ∧
  call_block_size (RCall ts args) = 1 + (ts + list_size (λx. x) args) -/
def call_block_size : call_block → Nat
  | .CallBlock tag left child right => 1 + (tag + HOL.list_size id left + (call_block_size child + HOL.list_size id right))
  | .RCall ts args => 1 + (ts + HOL.list_size id args)
termination_by cb => sizeOf cb
decreasing_by simp_wf <;> omega

/- HOL4: bind (n:num) [] = ([],n) ∧ bind n (_::t) = case bind (n+1) t of (vs,n') => (n::vs,n') -/
def bind : Nat → List α → List Nat × Nat
  | n, [] => ([], n)
  | n, _ :: t => let r := bind (n + 1) t; (n :: r.1, r.2)
termination_by _ xs => sizeOf xs
decreasing_by simp_wf

/- HOL4: shift_vars n [] = [] ∧ shift_vars n (h::t) = h+n :: shift_vars n t -/
def shift_vars (n : Nat) : List Nat → List Nat
  | [] => []
  | h :: t => (h + n) :: shift_vars n t

/- HOL4: shift_cb n (RCall ts args) = RCall ts (shift_vars n args) ∧
  shift_cb n (CallBlock tag l c r) = CallBlock tag (shift_vars n l) (shift_cb n c) (shift_vars n r) -/
def shift_cb (n : Nat) : call_block → call_block
  | .RCall ts args => .RCall ts (shift_vars n args)
  | .CallBlock tag l c r => .CallBlock tag (shift_vars n l) (shift_cb n c) (shift_vars n r)

/- HOL4: call_to_cb loc call_ts call_loc call_args call_h =
  if call_loc = SOME loc ∧ call_h = NONE then case bind 0 call_args of (vs,_) =>
  SOME (call_args,RCall call_ts vs) else NONE -/
def call_to_cb {α β γ : Type} (loc : γ) (call_ts : Nat) (call_loc : Option γ)
    (call_args : List α) (call_h : Option β) : Option (List α × call_block) :=
  if call_loc = some loc ∧ call_h = none then
    let r := bind 0 call_args
    some (call_args, .RCall call_ts r.1)
  else none

/- HOL4: bvi_to_cb_aux_sing and bvi_to_cb_aux mutually recursively inspect constructor arguments. -/
mutual
  def bvi_to_cb_aux_sing (n loc tag : Nat) (e : bvi.exp) :
      Option (List bvi.exp × (List Nat ⊕ call_block)) :=
    match e with
    | .Call t loc' args h =>
        match call_to_cb loc t loc' args h with
        | some (bs, cb) => some (bs, Sum.inr (.CallBlock tag [] cb []))
        | none => none
    | .Op op args =>
        match dest_Cons op with
        | some tag' =>
            match bvi_to_cb_aux n loc tag' args with
            | none => none
            | some (bs, Sum.inl _) =>
                if pure_exp n (.Op op args) then some ([.Op op args], Sum.inl [0]) else none
            | some (bs, Sum.inr cb) => some (bs, Sum.inr (.CallBlock tag [] cb []))
        | none => if pure_exp n (.Op op args) then some ([.Op op args], Sum.inl [0]) else none
    | _ => if pure_exp n e then some ([e], Sum.inl [0]) else none
  def bvi_to_cb_aux (n loc tag : Nat) : List bvi.exp →
      Option (List bvi.exp × (List Nat ⊕ call_block))
    | [] => some ([], Sum.inl [])
    | [e] => bvi_to_cb_aux_sing n loc tag e
    | h :: t =>
        match bvi_to_cb_aux n loc tag t with
        | none => none
        | some (bs2, Sum.inl vs2) =>
            match bvi_to_cb_aux_sing n loc tag h with
            | none => none
            | some (bs1, Sum.inl vs1) =>
                if small_enough_int (Int.ofNat (vs1.length + vs2.length)) then
                  let vs2' := shift_vars bs1.length vs2
                  some (bs1 ++ bs2, Sum.inl (vs1 ++ vs2'))
                else none
            | some (bs1, Sum.inr (.CallBlock _ [] child [])) =>
                let vs2' := shift_vars bs1.length vs2
                some (bs1 ++ bs2, Sum.inr (.CallBlock tag [] child vs2'))
            | _ => none
        | some (bs2, Sum.inr cb) =>
            match shift_cb 1 cb with
            | .CallBlock _ l child r => some (h :: bs2, Sum.inr (.CallBlock tag (0 :: l) child r))
            | .RCall _ _ => none
end

/- HOL4: wf_vars n vs ⇔ EVERY (λv. v < n) vs -/
def wf_vars (n : Nat) (vs : List Nat) : Prop := ∀ v ∈ vs, v < n

/- HOL4: wf_cb n (RCall ts args) ⇔ wf_vars n args ∧
  wf_cb n (CallBlock tag left child right) ⇔ wf_vars n left ∧ wf_cb n child ∧ wf_vars n right ∧ small_enough_int (&LENGTH right) -/
def wf_cb : Nat → call_block → Prop
  | n, .RCall _ args => wf_vars n args
  | n, .CallBlock _ left child right =>
      wf_vars n left ∧ wf_cb n child ∧ wf_vars n right ∧ small_enough_int (Int.ofNat right.length)

/- HOL4: bvi_to_cb n loc (Call ...) = call_to_cb ...; bvi_to_cb n loc (Op ...) = ...; bvi_to_cb _ _ _ = NONE -/
def bvi_to_cb (n loc : Nat) : bvi.exp → Option (List bvi.exp × call_block)
  | .Call ts call_loc args h => call_to_cb loc ts call_loc args h
  | .Op op xs =>
      match dest_Cons op with
      | none => none
      | some tag =>
          match bvi_to_cb_aux n loc tag xs with
          | some (bs, Sum.inr cb) => some (bs, cb)
          | _ => none
  | _ => none

/- HOL4: subst xs (Var v) = case LLOOKUP xs v of ...; subst xs (Op op es)
  = Op op applied to substs xs es; the other expression cases return NONE. substs maps subst over a list. -/
mutual
  def subst (xs : List bvi.exp) : bvi.exp → Option (bvi.exp × List Nat)
    | .Var v =>
        match LLOOKUP xs v with
        | some x => some (x, [v])
        | none => some (.Var (v - xs.length), [])
    | .Op op es =>
        match substs xs es with
        | none => none
        | some (es', us) => some (.Op op es', us)
    | _ => none
  def substs (xs : List bvi.exp) : List bvi.exp → Option (List bvi.exp × List Nat)
    | [] => some ([], [])
    | e :: es =>
        match subst xs e, substs xs es with
        | some (e', u1), some (es', u2) => some (e' :: es', u1 ++ u2)
        | _, _ => none
end

/- HOL4: inline m b folds pure head lets into their body, returning NONE when substitution fails. -/
def inline (m : Nat) : bvi.exp → Option bvi.exp
  | .Let xs b =>
      if ∀x ∈ xs, pure_exp m x then
        match inline (m + xs.length) b with
        | none => none
        | some b' =>
            match subst xs b' with
            | some (e, us) => if us.Nodup then some e else none
            | none => none
      else none
  | .Var v => some (.Var v)
  | .Op op es => some (.Op op es)
  | _ => none

/- HOL4: find_call n loc [] i = NONE ∧ find_call n loc (x::xs) i = ... -/
def find_call (n loc : Nat) : List bvi.exp → Nat → Option Nat
  | [], _ => none
  | x :: xs, i =>
      if pure_exp n x then find_call n loc xs (i + 1)
      else if (bvi_to_cb n loc x).isSome ∧ ∀y ∈ xs, pure_exp n y then some i else none

/- HOL4: float_call n loc (Let xs b) = ... and all other cases = NONE -/
def float_call (n loc : Nat) : bvi.exp → Option bvi.exp
  | .Let xs b =>
      match find_call n loc xs 0 with
      | none => none
      | some j =>
          match inline (n + xs.length) b with
          | some (.Op op es) =>
              if pure_exp (n + xs.length) (.Op op es) then
                match subst xs (.Op op es) with
                | some (e, us) => if us.Nodup ∧ j ∈ us then some e else none
                | none => none
              else none
          | _ => none
  | _ => none

/- HOL4: cb_to_bvi loc (CallBlock ...) = Op (BlockOp (Cons tag)) ... ∧ cb_to_bvi loc (RCall ...) = Call ... -/
def cb_to_bvi (loc : Nat) : call_block → bvi.exp
  | .CallBlock tag l child r => .Op (.BlockOp (.Cons tag)) (l.map bvi.exp.Var ++ [cb_to_bvi loc child] ++ r.map bvi.exp.Var)
  | .RCall ts args => .Call ts (some loc) (args.map bvi.exp.Var) none

/- HOL4: mut_cons t l r = Op (MemOp (MutCons t (LENGTH r))) ... -/
def mut_cons (t : Nat) (l r : List Nat) : bvi.exp :=
  .Op (.MemOp (.MutCons t r.length)) (l.map bvi.exp.Var ++ [.Op (.IntOp (.Const 0)) []] ++ r.map bvi.exp.Var)

/- HOL4: finalise_cons i_top_ptr = Op (MemOp FinaliseCons) [Var i_top_ptr] -/
def finalise_cons (i_top_ptr : Nat) : bvi.exp := .Op (.MemOp .FinaliseCons) [.Var i_top_ptr]

/- HOL4: fill_hole i_ptr i_idx exp = Op (MemOp UpdateCons) [exp; Var i_idx; Var i_ptr] -/
def fill_hole (i_ptr i_idx : Nat) (e : bvi.exp) : bvi.exp := .Op (.MemOp .UpdateCons) [e, .Var i_idx, .Var i_ptr]

/- HOL4: optimise_call call_ts loc_opt call_args exp_ptr exp_idx = Call call_ts (SOME loc_opt) ... -/
def optimise_call (call_ts loc_opt : Nat) (call_args : List Nat) (exp_ptr exp_idx : bvi.exp) : bvi.exp :=
  .Call call_ts (some loc_opt) (call_args.map bvi.exp.Var ++ [exp_ptr, exp_idx]) none

/- HOL4: update_cons exp_ptr exp_idx exp_val = Op (MemOp UpdateCons) [exp_val; exp_idx; exp_ptr] -/
def update_cons (exp_ptr exp_idx : bvi.exp) (exp_val : bvi.exp) : bvi.exp := .Op (.MemOp .UpdateCons) [exp_val, exp_idx, exp_ptr]

/- HOL4: cb_size (CallBlock _ _ x _) = cb_size x + 1 ∧ cb_size _ = 0n -/
def cb_size : call_block → Nat
  | .CallBlock _ _ x _ => cb_size x + 1
  | .RCall _ _ => 0

namespace Aux
theorem cb_size_shift (n : Nat) (cb : call_block) : cb_size (shift_cb n cb) = cb_size cb := by
  induction cb with
  | RCall => simp [cb_size, shift_cb]
  | CallBlock tag left child right ih => simp [cb_size, shift_cb, ih]
end Aux

/- HOL4: cb_to_bvi_worker_aux (RCall ...) = optimise_call ... ∧ cb_to_bvi_worker_aux (CallBlock ...) = nested Lets ... -/
def cb_to_bvi_worker_aux : call_block → Nat → Nat → Nat → bvi.exp
  | .RCall call_ts call_args, loc_opt, ptr, idx => optimise_call call_ts loc_opt call_args (.Var ptr) (.Op (.IntOp (.Const (Int.ofNat idx))) [])
  | .CallBlock tag left child right, loc_opt, ptr, idx =>
      .Let [mut_cons tag left right]
        (.Let [update_cons (.Var (ptr + 1)) (.Op (.IntOp (.Const (Int.ofNat idx))) []) (.Var 0)]
          (cb_to_bvi_worker_aux (shift_cb 2 child) loc_opt 1 right.length))
termination_by cb => cb_size cb
decreasing_by
  simp [Aux.cb_size_shift, cb_size]

/- HOL4: cb_to_bvi_worker_aux_alt carries the shift as an accumulator. -/
def cb_to_bvi_worker_aux_alt : Nat → call_block → Nat → Nat → Nat → bvi.exp
  | sh, .RCall call_ts call_args, loc_opt, ptr, idx => optimise_call call_ts loc_opt (shift_vars sh call_args) (.Var ptr) (.Op (.IntOp (.Const (Int.ofNat idx))) [])
  | sh, .CallBlock tag left child right, loc_opt, ptr, idx =>
      .Let [mut_cons tag (shift_vars sh left) (shift_vars sh right)]
        (.Let [update_cons (.Var (ptr + 1)) (.Op (.IntOp (.Const (Int.ofNat idx))) []) (.Var 0)]
          (cb_to_bvi_worker_aux_alt (sh + 2) child loc_opt 1 right.length))
termination_by _ cb => cb_size cb
decreasing_by
  simp [Aux.cb_size_shift, cb_size]

/- HOL4: cb_to_bvi_worker (RCall ...) = optimise_call ... ∧ cb_to_bvi_worker (CallBlock ...) = ... -/
def cb_to_bvi_worker (cb : call_block) (loc_opt ptr idx : Nat) : bvi.exp :=
  match cb with
  | .RCall ts args => optimise_call ts loc_opt args (.Var ptr) (.Var idx)
  | .CallBlock tag left child right =>
      .Let [mut_cons tag left right]
        (.Let [update_cons (.Var (ptr + 1)) (.Var (idx + 1)) (.Var 0)]
          (cb_to_bvi_worker_aux (shift_cb 2 child) loc_opt 1 right.length))

/- HOL4: cb_to_bvi_wrapper tag left child right loc_opt = nested Let wrapper -/
def cb_to_bvi_wrapper (tag : Nat) (left : List Nat) (child : call_block) (right : List Nat) (loc_opt : Nat) : bvi.exp :=
  .Let [mut_cons tag left right]
    (.Let [cb_to_bvi_worker_aux (shift_cb 1 child) loc_opt 0 right.length] (finalise_cons 1))

/- HOL4: rewrite_wrapper loc loc_opt n ... recursively rewrites eligible branches. -/
def rewrite_wrapper (loc loc_opt n : Nat) : bvi.exp → Option bvi.exp
  | .Var _ => none
  | .If xi xt xe =>
      match rewrite_wrapper loc loc_opt n xt, rewrite_wrapper loc loc_opt n xe with
      | none, none => none
      | some yt, none => some (.If xi yt xe)
      | none, some ye => some (.If xi xt ye)
      | some yt, some ye => some (.If xi yt ye)
  | .Let xs x =>
      match float_call n loc (.Let xs x) with
      | some e =>
          match bvi_to_cb n loc e with
          | some (bs, .CallBlock tag left child right) => some (.Let bs (cb_to_bvi_wrapper tag left child right loc_opt))
          | _ => none
      | none =>
          match rewrite_wrapper loc loc_opt (n + xs.length) x with
          | none => none
          | some y => some (.Let xs y)
  | .Raise _ => none
  | .Tick x => (rewrite_wrapper loc loc_opt n x).map bvi.exp.Tick
  | .Force _ _ | .Call _ _ _ _ => none
  | .Op op args =>
      match bvi_to_cb n loc (.Op op args) with
      | some (bs, .CallBlock tag left child right) => some (.Let bs (cb_to_bvi_wrapper tag left child right loc_opt))
      | _ => none
  | .LetCall _ _ _ _ _ | .Return _ => none

/- HOL4: rewrite_worker loc loc_opt i_old_ptr i_old_idx n ... recursively fills the current hole. -/
def rewrite_worker (loc loc_opt i_old_ptr i_old_idx n : Nat) : bvi.exp → bvi.exp
  | .If xi xt xe => .If xi (rewrite_worker loc loc_opt i_old_ptr i_old_idx n xt) (rewrite_worker loc loc_opt i_old_ptr i_old_idx n xe)
  | .Let xs x =>
      match float_call n loc (.Let xs x) with
      | some e =>
          match bvi_to_cb n loc e with
          | some (bs, cb) => .Let bs (cb_to_bvi_worker cb loc_opt (bs.length + i_old_ptr) (bs.length + i_old_idx))
          | none => fill_hole i_old_ptr i_old_idx e
      | none => .Let xs (rewrite_worker loc loc_opt (i_old_ptr + xs.length) (i_old_idx + xs.length) (n + xs.length) x)
  | .Raise x => .Raise x
  | .Op op args =>
      match bvi_to_cb n loc (.Op op args) with
      | some (bs, cb) => .Let bs (cb_to_bvi_worker cb loc_opt (bs.length + i_old_ptr) (bs.length + i_old_idx))
      | none => fill_hole i_old_ptr i_old_idx (.Op op args)
  | .Tick x => .Tick (rewrite_worker loc loc_opt i_old_ptr i_old_idx n x)
  | .Call ts l args h =>
      match bvi_to_cb n loc (.Call ts l args h) with
      | some (bs, cb) => .Let bs (cb_to_bvi_worker cb loc_opt (bs.length + i_old_ptr) (bs.length + i_old_idx))
      | none => fill_hole i_old_ptr i_old_idx (.Call ts l args h)
  | e => fill_hole i_old_ptr i_old_idx e

/- HOL4: compile_exp loc next arity exp = case rewrite_wrapper ... of ... -/
def compile_exp (loc next arity : Nat) (e : bvi.exp) : Option (bvi.exp × bvi.exp) :=
  match rewrite_wrapper loc next arity e with
  | none => none
  | some wrapper => some (wrapper, rewrite_worker loc next arity (arity + 1) arity e)

/- HOL4: compile_each next [] = (next,[]) and recursive NONE/SOME cases. -/
def compile_each (next : Nat) : List (Nat × Nat × bvi.exp × metadata) → Nat × List (Nat × Nat × bvi.exp × metadata)
  | [] => (next, [])
  | (loc, arity, e, md) :: xs =>
      match compile_exp loc next arity e with
      | none => let (n, ys) := compile_each next xs; (n, (loc, arity, e, md) :: ys)
      | some (wrapper, worker) =>
          let (n, ys) := compile_each (next + bvl_to_bvi_namespaces) xs
          (n, (loc, arity, wrapper, md) :: (next, arity + 2, worker, add_annotation BVI_Worker md) :: ys)

/- HOL4: compile_prog do_it next xs = if do_it then compile_each next xs else (next,xs) -/
def compile_prog (do_it : Prop) (next : Nat) (xs : List (Nat × Nat × bvi.exp × metadata)) : Nat × List (Nat × Nat × bvi.exp × metadata) :=
  if do_it then compile_each next xs else (next, xs)

/- HOL4: ∀n h. pure_exps n [h] ⇔ pure_exp n h -/
theorem pure_exps_sing : ∀ n h, pure_exps n [h] ↔ pure_exp n h := by simp [pure_exps]
/- HOL4: ∀n h t. pure_exps n [h] /\ pure_exps n t ⇔ pure_exps n (h::t) -/
theorem pure_exps_cons : ∀ n h t, pure_exps n [h] ∧ pure_exps n t ↔ pure_exps n (h::t) := by simp [pure_exps]
/- HOL4: pure_exps n [] ⇔ T ... -/
theorem pure_exps_eqns :
  (pure_exps n [] ↔ True) ∧ (pure_exps n [.Var v] ↔ v < n) ∧ (pure_exps n [.If e1 e2 e3] ↔ False) ∧
  (pure_exps n [.Let les le] ↔ pure_exps n [le] ∧ pure_exps n les) ∧ (pure_exps n [.Raise re] ↔ False) ∧
  (pure_exps n [.Tick te] ↔ False) ∧ (pure_exps n [.Call ct cd cargs ch] ↔ False) ∧ (pure_exps n [.Force fl fw] ↔ False) ∧
  (pure_exps n [.LetCall la lb lc largs lce] ↔ False) ∧ (pure_exps n [.Return res] ↔ False) ∧
  (pure_exps n [.Op oop oargs] ↔ pure_op oop oargs ∧ pure_exps n oargs) ∧
  (pure_exps n (x1::x2::xs) ↔ pure_exps n [x1] ∧ pure_exps n (x2::xs)) := by
  simp [pure_exps, pure_exp, pure_op]
/- HOL4: ∀n e. pure_exp n e ⇔ pure_exps n [e] -/
theorem pure_exp_eq : ∀ n e, pure_exp n e ↔ pure_exps n [e] := by simp [pure_exps, pure_exp]
/- HOL4: ∀n es1 es2. pure_exps n es1 /\ pure_exps n es2 ⇒ pure_exps n (es1 ++ es2) -/
theorem pure_exps_append : ∀ n es1 es2, pure_exps n es1 ∧ pure_exps n es2 → pure_exps n (es1 ++ es2) := by
  intro n es1 es2 h
  induction es1 with
  | nil => simpa [pure_exps] using h.2
  | cons a t ih =>
    simp only [List.cons_append, pure_exps]
    exact ⟨h.1.1, ih ⟨h.1.2, h.2⟩⟩
/- HOL4: ∀args n vs n'. bind n args = (vs,n') ⇒ LENGTH args = LENGTH vs -/
theorem bind_size {α : Type} : ∀ (args : List α) n vs n', bind n args = (vs,n') → args.length = vs.length := by
  intro args
  induction args with
  | nil => simp [bind]
  | cons a t ih =>
    intro n vs n' h
    have ht := ih (n + 1) (bind (n + 1) t).1 (bind (n + 1) t).2 rfl
    have hv : (bind (n + 1) t).1.length + 1 = vs.length := by
      simpa [bind] using congrArg (fun p => p.1.length) h
    simp [ht] at hv ⊢
    omega
/- HOL4: ∀ns. shift_vars 0 ns = ns -/
theorem shift_vars_zero : ∀ ns, shift_vars 0 ns = ns := by
  intro ns
  induction ns with
  | nil => rfl
  | cons h t ih => simp [shift_vars, ih]
/- HOL4: ∀l n. LENGTH (shift_vars n l) = LENGTH l -/
theorem length_shift_vars : ∀ l n, (shift_vars n l).length = l.length := by
  intro l
  induction l with
  | nil => simp [shift_vars]
  | cons h t ih => intro n; simp [shift_vars, ih]
/- HOL4: ∀l n1 n2. shift_vars n1 (shift_vars n2 l) = shift_vars (n1 + n2) l -/
theorem shift_vars_dist : ∀ l n1 n2, shift_vars n1 (shift_vars n2 l) = shift_vars (n1+n2) l := by
  intro l
  induction l with
  | nil => simp [shift_vars]
  | cons h t ih => intro n1 n2; simp [shift_vars, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
/- HOL4: ∀cb n1 n2. shift_cb n1 (shift_cb n2 cb) = shift_cb (n1 + n2) cb -/
theorem shift_cb_dist : ∀ cb n1 n2, shift_cb n1 (shift_cb n2 cb) = shift_cb (n1+n2) cb := by
  intro cb
  induction cb with
  | RCall ts args => intro n1 n2; simp [shift_cb, shift_vars_dist]
  | CallBlock tag left child right ih => intro n1 n2; simp [shift_cb, shift_vars_dist, ih]
/- HOL4: ∀n. wf_vars n [] -/
theorem wf_vars_empty : ∀ n, wf_vars n [] := by simp [wf_vars]
/- HOL4: ∀n1 n2 vs. wf_vars n1 vs /\ n1 ≤ n2 ⇒ wf_vars n2 vs -/
theorem wf_vars_expand : ∀ n1 n2 vs, wf_vars n1 vs ∧ n1 ≤ n2 → wf_vars n2 vs := by
  intro n1 n2 vs h v hv
  exact Nat.lt_of_lt_of_le (h.1 v hv) h.2
/- HOL4: ∀n1 n2 vs. wf_vars n1 vs ⇒ wf_vars (n2 + n1) (shift_vars n2 vs) -/
theorem wf_vars_shift : ∀ n1 n2 vs, wf_vars n1 vs → wf_vars (n2+n1) (shift_vars n2 vs) := by
  intro n1 n2 vs
  revert n1 n2
  induction vs with
  | nil => intro n1 n2 h v hv; cases hv
  | cons w ws ih =>
    intro n1 n2 h v hv
    simp [shift_vars] at hv
    rcases hv with rfl | hv
    · have hw := Nat.add_lt_add_right (h w (by simp)) n2
      omega
    · apply ih n1 n2 ?_ v hv
      intro x hx
      exact h x (by simp [hx])
/- HOL4: ∀n vs. wf_vars n vs ⇒ wf_vars (SUC n) (shift_vars 1 vs) -/
theorem wf_vars_shift_sing : ∀ n vs, wf_vars n vs → wf_vars (n+1) (shift_vars 1 vs) := by
  intro n vs h
  simpa [Nat.add_comm] using wf_vars_shift n 1 vs h
/- HOL4: ∀n vs1 vs2. wf_vars n vs1 /\ wf_vars n vs2 ⇒ wf_vars n (vs1 ++ vs2) -/
theorem wf_vars_append : ∀ n vs1 vs2, wf_vars n vs1 ∧ wf_vars n vs2 → wf_vars n (vs1++vs2) := by
  intro n vs1 vs2 h v hv
  apply List.mem_append.mp hv |>.elim (h.1 v) (h.2 v)
/- HOL4: ∀n v vs. v < n /\ wf_vars n vs ⇒ wf_vars n (v::vs) -/
theorem wf_vars_cons : ∀ n v vs, v < n ∧ wf_vars n vs → wf_vars n (v::vs) := by
  intro n v vs h w hw
  simp at hw
  rcases hw with rfl | hw
  · exact h.1
  · exact h.2 w hw
/- HOL4: ∀bs vs n n'. bind n bs = (vs,n') ⇒ wf_vars (n + LENGTH bs) vs -/
theorem wf_vars_bind {α : Type} : ∀ (bs : List α) vs n n', bind n bs = (vs,n') → wf_vars (n+bs.length) vs := by
  intro bs
  induction bs with
  | nil =>
    intro vs n n' h
    have hv : vs = [] := by simpa [bind] using congrArg (fun p => p.1) h
    subst vs
    exact wf_vars_empty _
  | cons a t ih =>
    intro vs n n' h
    have ht : wf_vars (n + 1 + t.length) (bind (n + 1) t).1 := by
      apply ih (bind (n + 1) t).1 (n + 1) (bind (n + 1) t).2 rfl
    have hv : n :: (bind (n + 1) t).1 = vs := by
      simpa [bind] using congrArg (fun p => p.1) h
    subst vs
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      wf_vars_cons (n + 1 + t.length) n (bind (n + 1) t).1 ⟨by omega, ht⟩
/- HOL4: ∀n1 n2 cb. wf_cb n1 cb /\ n1 ≤ n2 ⇒ wf_cb n2 cb -/
theorem wf_cb_expand : ∀ n1 n2 cb, wf_cb n1 cb ∧ n1 ≤ n2 → wf_cb n2 cb := by
  intro n1 n2 cb h
  induction cb with
  | RCall ts args =>
    exact wf_vars_expand n1 n2 args ⟨h.1, h.2⟩
  | CallBlock tag left child right ih =>
    rcases h with ⟨hcb, hn⟩
    exact ⟨wf_vars_expand n1 n2 left ⟨hcb.1, hn⟩,
      ih ⟨hcb.2.1, hn⟩,
      wf_vars_expand n1 n2 right ⟨hcb.2.2.1, hn⟩,
      hcb.2.2.2⟩
/- HOL4: ∀n cb. wf_cb n cb ⇒ wf_cb (SUC n) (shift_cb 1 cb) -/
theorem wf_cb_shift_sing : ∀ n cb, wf_cb n cb → wf_cb (n+1) (shift_cb 1 cb) := by
  intro n cb h
  induction cb with
  | RCall ts args =>
    simpa [shift_cb] using wf_vars_shift_sing n args h
  | CallBlock tag left child right ih =>
    rcases h with ⟨hl, hc, hr, hs⟩
    simp [shift_cb]
    exact ⟨wf_vars_shift_sing n left hl, ih hc, wf_vars_shift_sing n right hr,
      by simpa [length_shift_vars] using hs⟩
end bvi_tmc
namespace Aux.M11PartC
open HOL bvi closLang backend_common misc bvi_tmc

def TmcGood (n tag : Nat) (bs : List bvi.exp) : List Nat ⊕ call_block → Prop
  | .inl vs => pure_exps n bs ∧ wf_vars bs.length vs ∧ small_enough_int (Int.ofNat vs.length)
  | .inr cb => wf_cb bs.length cb ∧ ∃ l child r, cb = .CallBlock tag l child r

theorem call_to_cb_some {loc t : Nat} {l : Option Nat} {args : List bvi.exp} {h : Option bvi.exp}
    {bs : List bvi.exp} {cb : call_block} (H : call_to_cb loc t l args h = some (bs, cb)) :
    l = some loc ∧ h = none ∧ bs = args ∧ ∃ vs, cb = .RCall t vs ∧ wf_vars args.length vs := by
  unfold call_to_cb at H
  split at H
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    refine ⟨hc.1, hc.2, rfl, _, rfl, ?_⟩
    simpa using wf_vars_bind args (bind 0 args).1 0 (bind 0 args).2 rfl
  · cases H

theorem small_enough_zero : small_enough_int (Int.ofNat 0) := by simp [small_enough_int]

theorem tmc_pure_fallback {n tag : Nat} {e : bvi.exp} {bs : List bvi.exp} {s : List Nat ⊕ call_block}
    (H : (if pure_exp n e then some ([e], Sum.inl [0]) else none) = some (bs, s)) :
    TmcGood n tag bs s ∧ HOL.list_size bvi.exp_size bs ≤ bvi.exp_size e + 1 ∧
      (∀ cb, s = Sum.inr cb → ∃ child, cb = .CallBlock tag [] child []) := by
  split at H
  · rename_i hp
    simp only [Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl⟩ := H
    refine ⟨⟨by simpa [pure_exps] using hp, ?_, by simp [small_enough_int]⟩, ?_, ?_⟩
    · intro v hv; simp at hv; subst hv; simp
    · simp only [HOL.list_size]; omega
    · intro cb h; cases h
  · cases H

theorem tmc_key : ∀ k n loc,
    (∀ tag e bs s, sizeOf e < k → bvi_to_cb_aux_sing n loc tag e = some (bs, s) →
      TmcGood n tag bs s ∧ HOL.list_size bvi.exp_size bs ≤ bvi.exp_size e + 1 ∧
      (∀ cb, s = Sum.inr cb → ∃ child, cb = .CallBlock tag [] child [])) ∧
    (∀ tag args bs s, sizeOf args < k → bvi_to_cb_aux n loc tag args = some (bs, s) →
      TmcGood n tag bs s ∧ HOL.list_size bvi.exp_size bs ≤ HOL.list_size bvi.exp_size args) := by
  intro k n loc
  induction k with
  | zero => constructor <;> intros <;> omega
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro tag e bs s hs H
      cases e with
      | Call t l args h =>
        simp only [bvi_to_cb_aux_sing] at H
        split at H
        · rename_i bs' cb hc
          obtain ⟨-, -, rfl, vs, rfl, hw⟩ := call_to_cb_some hc
          simp only [Option.some.injEq, Prod.mk.injEq] at H
          obtain ⟨rfl, rfl⟩ := H
          refine ⟨⟨⟨wf_vars_empty _, hw, wf_vars_empty _, small_enough_zero⟩, _, _, _, rfl⟩, ?_, ?_⟩
          · rw [bvi_size_Call]; omega
          · intro cb h; cases h; exact ⟨_, rfl⟩
        · cases H
      | Op op args =>
        simp only [bvi_to_cb_aux_sing] at H
        simp only [bvi.exp.Op.sizeOf_spec] at hs
        split at H
        · split at H
          · cases H
          · exact tmc_pure_fallback H
          · rename_i bs' cb hc
            obtain ⟨hg, hz⟩ := ih2 _ _ _ _ (by omega) hc
            simp only [Option.some.injEq, Prod.mk.injEq] at H
            obtain ⟨rfl, rfl⟩ := H
            refine ⟨⟨⟨wf_vars_empty _, hg.1, wf_vars_empty _, small_enough_zero⟩, _, _, _, rfl⟩, ?_, ?_⟩
            · rw [bvi_size_Op]; omega
            · intro cb h; cases h; exact ⟨_, rfl⟩
        · exact tmc_pure_fallback H
      | _ =>
        simp only [bvi_to_cb_aux_sing] at H
        exact tmc_pure_fallback H
    · intro tag args bs s hs H
      cases args with
      | nil =>
        simp only [bvi_to_cb_aux, Option.some.injEq, Prod.mk.injEq] at H
        obtain ⟨rfl, rfl⟩ := H
        exact ⟨⟨by simp [pure_exps], wf_vars_empty _, small_enough_zero⟩, Nat.le_refl _⟩
      | cons e t =>
        simp only [List.cons.sizeOf_spec] at hs
        cases t with
        | nil =>
          simp only [bvi_to_cb_aux] at H
          obtain ⟨a, b, -⟩ := ih1 _ _ _ _ (by omega) H
          refine ⟨a, ?_⟩
          simp only [HOL.list_size]; omega
        | cons a t =>
          rw [bvi_to_cb_aux] at H
          · split at H
            · cases H
            · rename_i bs2 vs2 h2
              obtain ⟨⟨p2, w2, s2⟩, z2⟩ := ih2 _ _ _ _ (by omega) h2
              split at H
              · cases H
              · rename_i bs1 vs1 h1
                obtain ⟨⟨p1, w1, s1⟩, z1, -⟩ := ih1 _ _ _ _ (by omega) h1
                split at H
                · rename_i hsm
                  simp only [Option.some.injEq, Prod.mk.injEq] at H
                  obtain ⟨rfl, rfl⟩ := H
                  refine ⟨⟨pure_exps_append _ _ _ ⟨p1, p2⟩, ?_, ?_⟩, ?_⟩
                  · rw [List.length_append]
                    exact wf_vars_append _ _ _ ⟨wf_vars_expand _ _ _ ⟨w1, by omega⟩, wf_vars_shift _ _ _ w2⟩
                  · simpa [length_shift_vars] using hsm
                  · rw [list_size_append]; simp only [HOL.list_size] at z2 ⊢; omega
                · cases H
              · rename_i bs1 tg child h1
                obtain ⟨g1, z1, -⟩ := ih1 _ _ _ _ (by omega) h1
                simp only [Option.some.injEq, Prod.mk.injEq] at H
                obtain ⟨rfl, rfl⟩ := H
                refine ⟨⟨⟨wf_vars_empty _, ?_, ?_, ?_⟩, _, _, _, rfl⟩, ?_⟩
                · rw [List.length_append]
                  exact wf_cb_expand _ _ _ ⟨g1.1.2.1, by omega⟩
                · rw [List.length_append]
                  exact wf_vars_shift _ _ _ w2
                · simpa [length_shift_vars] using s2
                · rw [list_size_append]; simp only [HOL.list_size] at z2 ⊢; omega
              · cases H
            · rename_i bs2 cb h2
              obtain ⟨⟨w2, l, child, r, rfl⟩, z2⟩ := ih2 _ _ _ _ (by omega) h2
              have w3 := wf_cb_shift_sing _ _ w2
              simp only [shift_cb, Option.some.injEq, Prod.mk.injEq] at H
              simp only [shift_cb] at w3
              obtain ⟨rfl, rfl⟩ := H
              refine ⟨⟨⟨?_, w3.2.1, w3.2.2.1, w3.2.2.2⟩, _, _, _, rfl⟩, ?_⟩
              · exact wf_vars_cons _ _ _ ⟨by simp, w3.1⟩
              · simp only [HOL.list_size] at z2 ⊢; omega
          · intro h; cases h

theorem tmc_sing {n loc tag : Nat} {e : bvi.exp} {bs : List bvi.exp} {s : List Nat ⊕ call_block}
    (H : bvi_to_cb_aux_sing n loc tag e = some (bs, s)) :
    TmcGood n tag bs s ∧ HOL.list_size bvi.exp_size bs ≤ bvi.exp_size e + 1 ∧
      (∀ cb, s = Sum.inr cb → ∃ child, cb = .CallBlock tag [] child []) :=
  (tmc_key (sizeOf e + 1) n loc).1 _ _ _ _ (Nat.lt_succ_self _) H

theorem tmc_list {n loc tag : Nat} {args bs : List bvi.exp} {s : List Nat ⊕ call_block}
    (H : bvi_to_cb_aux n loc tag args = some (bs, s)) :
    TmcGood n tag bs s ∧ HOL.list_size bvi.exp_size bs ≤ HOL.list_size bvi.exp_size args :=
  (tmc_key (sizeOf args + 1) n loc).2 _ _ _ _ (Nat.lt_succ_self _) H

theorem dest_Cons_some {op : closLang.op} {t : Nat} (h : dest_Cons op = some t) :
    op = .BlockOp (.Cons t) := by
  unfold dest_Cons at h
  split at h
  · cases h; rfl
  · cases h

end Aux.M11PartC
namespace bvi_tmc
open HOL bvi closLang backend_common misc

/- HOL4: (∀n loc tag exp bs vs. bvi_to_cb_aux_sing n loc tag exp = SOME (bs,INL vs) ==> pure_exps n bs /\ wf_vars (LENGTH bs) vs /\ small_enough_int (&LENGTH vs)) /\ (∀n loc tag args bs vs. bvi_to_cb_aux n loc tag args = SOME (bs,INL vs) ==> pure_exps n bs /\ wf_vars (LENGTH bs) vs /\ small_enough_int (&LENGTH vs)) -/
theorem bvi_to_cb_aux_wf_inl_lemma :
  (∀ n loc tag exp bs vs, bvi_to_cb_aux_sing n loc tag exp = some (bs, Sum.inl vs) → pure_exps n bs ∧ wf_vars bs.length vs ∧ small_enough_int (Int.ofNat vs.length)) ∧
  (∀ n loc tag args bs vs, bvi_to_cb_aux n loc tag args = some (bs, Sum.inl vs) → pure_exps n bs ∧ wf_vars bs.length vs ∧ small_enough_int (Int.ofNat vs.length)) :=
  ⟨fun _ _ _ _ _ _ H => (_root_.Aux.M11PartC.tmc_sing H).1, fun _ _ _ _ _ _ H => (_root_.Aux.M11PartC.tmc_list H).1⟩
/- HOL4: !n loc tag args bs vs. bvi_to_cb_aux n loc tag args = SOME (bs,INL vs) ==> pure_exps n bs /\ wf_vars (LENGTH bs) vs /\ small_enough_int (&LENGTH vs) -/
theorem bvi_to_cb_aux_wf_inl : ∀ n loc tag args bs vs, bvi_to_cb_aux n loc tag args = some (bs, Sum.inl vs) → pure_exps n bs ∧ wf_vars bs.length vs ∧ small_enough_int (Int.ofNat vs.length) :=
  bvi_to_cb_aux_wf_inl_lemma.2
/- HOL4: !n loc tag arg bs cb. bvi_to_cb_aux n loc tag [arg] = SOME (bs,INR cb) ==> ?child. cb = CallBlock tag [] child [] -/
theorem bvi_to_cb_aux_sing_thm : ∀ n loc tag arg bs cb, bvi_to_cb_aux n loc tag [arg] = some (bs, Sum.inr cb) → ∃ child, cb = .CallBlock tag [] child [] := by
  intro n loc tag arg bs cb H
  simp only [bvi_to_cb_aux] at H
  exact (_root_.Aux.M11PartC.tmc_sing H).2.2 _ rfl
/- HOL4: (∀n loc tag exp bs cb. bvi_to_cb_aux_sing n loc tag exp = SOME (bs,INR cb) ==> wf_cb (LENGTH bs) cb /\ ?l child r. cb = CallBlock tag l child r) /\ (∀n loc tag args bs cb. bvi_to_cb_aux n loc tag args = SOME (bs,INR cb) ==> wf_cb (LENGTH bs) cb /\ ?l child r. cb = CallBlock tag l child r) -/
theorem bvi_to_cb_aux_wf_inr_lemma :
  (∀ n loc tag exp bs cb, bvi_to_cb_aux_sing n loc tag exp = some (bs, Sum.inr cb) → wf_cb bs.length cb ∧ ∃ l child r, cb = .CallBlock tag l child r) ∧
  (∀ n loc tag args bs cb, bvi_to_cb_aux n loc tag args = some (bs, Sum.inr cb) → wf_cb bs.length cb ∧ ∃ l child r, cb = .CallBlock tag l child r) :=
  ⟨fun _ _ _ _ _ _ H => (_root_.Aux.M11PartC.tmc_sing H).1, fun _ _ _ _ _ _ H => (_root_.Aux.M11PartC.tmc_list H).1⟩
/- HOL4: !n loc tag args bs cb. bvi_to_cb_aux n loc tag args = SOME (bs,INR cb) ==> wf_cb (LENGTH bs) cb /\ ?l child r. cb = CallBlock tag l child r -/
theorem bvi_to_cb_aux_wf_inr : ∀ n loc tag args bs cb, bvi_to_cb_aux n loc tag args = some (bs, Sum.inr cb) → wf_cb bs.length cb ∧ ∃ l child r, cb = .CallBlock tag l child r :=
  bvi_to_cb_aux_wf_inr_lemma.2
/- HOL4: !n loc x bs cb. bvi_to_cb n loc x = SOME (bs,cb) ==> wf_cb (LENGTH bs) cb -/
theorem bvi_to_cb_wf : ∀ n loc x bs cb, bvi_to_cb n loc x = some (bs,cb) → wf_cb bs.length cb := by
  intro n loc x bs cb H
  unfold bvi_to_cb at H
  split at H
  · obtain ⟨-, -, rfl, vs, rfl, hw⟩ := _root_.Aux.M11PartC.call_to_cb_some H
    exact hw
  · split at H
    · cases H
    · split at H
      · rename_i h
        cases H
        exact (_root_.Aux.M11PartC.tmc_list h).1.1
      · cases H
  · cases H
/- HOL4: !n loc x bs cb. bvi_to_cb n loc x = SOME (bs,cb) ==> (?tag args l child r. x = Op (BlockOp (Cons tag)) args /\ cb = CallBlock tag l child r) \/ (?ts args vs. x = Call ts (SOME loc) args NONE /\ cb = RCall ts vs) -/
theorem bvi_to_cb_cases : ∀ n loc x bs cb, bvi_to_cb n loc x = some (bs,cb) → (∃ tag args l child r, x = .Op (.BlockOp (.Cons tag)) args ∧ cb = .CallBlock tag l child r) ∨ ∃ ts args vs, x = .Call ts (some loc) args none ∧ cb = .RCall ts vs := by
  intro n loc x bs cb H
  unfold bvi_to_cb at H
  split at H
  · obtain ⟨rfl, rfl, rfl, vs, rfl, hw⟩ := _root_.Aux.M11PartC.call_to_cb_some H
    exact Or.inr ⟨_, _, _, rfl, rfl⟩
  · split at H
    · cases H
    · rename_i hd
      split at H
      · rename_i h
        cases H
        obtain ⟨l, c, r, rfl⟩ := (_root_.Aux.M11PartC.tmc_list h).1.2
        cases _root_.Aux.M11PartC.dest_Cons_some hd
        exact Or.inl ⟨_, _, _, _, _, rfl, rfl⟩
      · cases H
  · cases H
/- HOL4: auxiliary mutual size lemma for bvi_to_cb_aux -/
theorem bvi_to_cb_aux_size_lemma :
  (∀ n loc tag exp bs sum, bvi_to_cb_aux_sing n loc tag exp = some (bs,sum) → HOL.list_size bvi.exp_size bs ≤ bvi.exp_size exp + 1) ∧
  (∀ n loc tag args bs sum, bvi_to_cb_aux n loc tag args = some (bs,sum) → HOL.list_size bvi.exp_size bs ≤ HOL.list_size bvi.exp_size args) :=
  ⟨fun _ _ _ _ _ _ H => (_root_.Aux.M11PartC.tmc_sing H).2.1, fun _ _ _ _ _ _ H => (_root_.Aux.M11PartC.tmc_list H).2⟩
/- HOL4: !n loc tag args bs sum. bvi_to_cb_aux n loc tag args = SOME (bs,sum) ==> list_size exp_size bs <= list_size exp_size args -/
theorem bvi_to_cb_aux_size : ∀ n loc tag args bs sum, bvi_to_cb_aux n loc tag args = some (bs,sum) → HOL.list_size bvi.exp_size bs ≤ HOL.list_size bvi.exp_size args :=
  bvi_to_cb_aux_size_lemma.2
/- HOL4: !n loc x bs cb. bvi_to_cb n loc x = SOME (bs,cb) ==> list_size exp_size bs < exp_size x -/
theorem bvi_to_cb_size : ∀ n loc x bs cb, bvi_to_cb n loc x = some (bs,cb) → HOL.list_size bvi.exp_size bs < bvi.exp_size x := by
  intro n loc x bs cb H
  unfold bvi_to_cb at H
  split at H
  · obtain ⟨-, -, rfl, vs, rfl, hw⟩ := _root_.Aux.M11PartC.call_to_cb_some H
    rw [_root_.Aux.M11PartC.bvi_size_Call]; omega
  · split at H
    · cases H
    · split at H
      · rename_i h
        cases H
        have := (_root_.Aux.M11PartC.tmc_list h).2
        rw [_root_.Aux.M11PartC.bvi_size_Op]; omega
      · cases H
  · cases H
/- HOL4: !x n. cb_size (shift_cb n x) = cb_size x -/
theorem call_block_size_shift : ∀ x n, cb_size (shift_cb n x) = cb_size x := by
  intro x n
  induction x with
  | RCall ts args => simp [cb_size, shift_cb]
  | CallBlock tag left child right ih => simp [cb_size, shift_cb, ih]
/- HOL4: !x. shift_cb 0 x = x -/
theorem shift_cb_zero : ∀ x, shift_cb 0 x = x := by
  intro x
  induction x with
  | RCall ts args => simp [shift_cb, shift_vars_zero]
  | CallBlock tag left child right ih => simp [shift_cb, shift_vars_zero, ih]
/- HOL4: !cb sh loc_opt ptr idx. cb_to_bvi_worker_aux_alt sh cb loc_opt ptr idx = cb_to_bvi_worker_aux (shift_cb sh cb) loc_opt ptr idx -/
theorem cb_to_bvi_worker_aux_alt_thm : ∀ cb sh loc_opt ptr idx, cb_to_bvi_worker_aux_alt sh cb loc_opt ptr idx = cb_to_bvi_worker_aux (shift_cb sh cb) loc_opt ptr idx := by
  intro cb
  induction cb with
  | RCall ts args => intro sh loc_opt ptr idx; simp [cb_to_bvi_worker_aux_alt, cb_to_bvi_worker_aux, shift_cb, shift_vars]
  | CallBlock tag left child right ih =>
    intro sh loc_opt ptr idx
    simp [cb_to_bvi_worker_aux_alt, cb_to_bvi_worker_aux, shift_cb]
    have hs : shift_cb (sh + 2) child = shift_cb 2 (shift_cb sh child) := by
      rw [shift_cb_dist]
      congr 1
      omega
    rw [← hs]
    simp [length_shift_vars]
    exact ih (sh + 2) loc_opt 1 right.length
/- HOL4: cb_to_bvi_worker_aux cb loc_opt ptr idx = cb_to_bvi_worker_aux_alt 0 cb loc_opt ptr idx -/
theorem cb_to_bvi_worker_aux_eq : cb_to_bvi_worker_aux cb loc_opt ptr idx = cb_to_bvi_worker_aux_alt 0 cb loc_opt ptr idx := by
  symm
  have h := cb_to_bvi_worker_aux_alt_thm cb 0 loc_opt ptr idx
  rw [shift_cb_zero] at h
  exact h

end bvi_tmc
