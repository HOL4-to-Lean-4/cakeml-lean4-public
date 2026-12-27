import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Aux.M17PartS.Basic
import CakeML.Aux.M17PartT.Trees
import CakeML.Aux.M17PartT.Labels
import CakeML.Aux.M17PartZ.Dispatch
import CakeML.Aux.M17PartW.Correct

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace bvi_to_dataProof
open HOL
open asm (arch_width)
open ast (thunk_mode)
open backend_common (metadata)
open bvi (exp)
open bviSem (Exn exn_or_ret)
open bvi_to_data (compile_exp compile_prog)
open bvlSem (MutBlock ValueArray ref)
open dataLang (prog)
open ffi (ffi_state)
open mlstring (mlstring)
open semanticPrimitives (Rabort Rerr Rraise Rval abort error_result result)
open sptree (domain lookup map wf)

/- HOL4: ∀bvi_code data_code.
    code_rel bvi_code data_code ⇔
    wf bvi_code ∧ wf data_code ∧ domain bvi_code = domain data_code ∧
    ∀n exp arg_count md.
      lookup n bvi_code = SOME (arg_count,exp,md) ⇒ lookup n data_code = SOME (arg_count,compile_exp arg_count exp,md) -/
def code_rel (bvi_code : spt (Nat × exp × metadata)) (data_code : spt (Nat × prog × metadata)) : Prop :=
  wf bvi_code ∧
    wf data_code ∧
      domain bvi_code = domain data_code ∧
        ∀ (n : Nat) (exp : exp) (arg_count : Nat) (md : metadata),
          lookup n bvi_code = some (arg_count, exp, md) →
            lookup n data_code = some (arg_count, compile_exp arg_count exp, md)

/- HOL4: (∀i. data_to_bvi_v (Number i) = Number i) ∧ (∀w. data_to_bvi_v (Word64 w) = Word64 w) ∧
  (∀p. data_to_bvi_v (CodePtr p) = CodePtr p) ∧ (∀b r. data_to_bvi_v (RefPtr b r) = RefPtr b r) ∧
  ∀v0 tag l. data_to_bvi_v (Block v0 tag l) = Block tag (MAP data_to_bvi_v l) -/
def data_to_bvi_v : dataSem.v → bvlSem.v
  | dataSem.v.Number i => bvlSem.Number i
  | dataSem.v.Word64 w => bvlSem.Word64 w
  | dataSem.v.CodePtr p => bvlSem.CodePtr p
  | dataSem.v.RefPtr b r => bvlSem.RefPtr b r
  | dataSem.v.Block v0 tag l => bvlSem.Block tag (MAP data_to_bvi_v l)

/- HOL4: (∀l. data_to_bvi_ref (ValueArray l) = ValueArray (MAP data_to_bvi_v l)) ∧
  (∀b bl. data_to_bvi_ref (ByteArray b bl) = ByteArray b bl) ∧
  (∀m v. data_to_bvi_ref (Thunk m v) = Thunk m (data_to_bvi_v v)) ∧
  ∀tg fin ls c rs.
    data_to_bvi_ref (MutBlock tg fin ls c rs) =
    MutBlock tg fin (MAP data_to_bvi_v ls) (data_to_bvi_v c) (MAP data_to_bvi_v rs) -/
def data_to_bvi_ref : ref dataSem.v → ref bvlSem.v
  | ValueArray l => ValueArray (MAP data_to_bvi_v l)
  | bvlSem.ByteArray b bl => bvlSem.ByteArray b bl
  | bvlSem.Thunk m v => bvlSem.Thunk m (data_to_bvi_v v)
  | MutBlock tg fin ls c rs =>
    MutBlock tg fin (MAP data_to_bvi_v ls) (data_to_bvi_v c) (MAP data_to_bvi_v rs)

/- HOL4: ∀s t.
    state_rel s t ⇔
    s.clock = t.clock ∧ s.arch_width = t.arch_width ∧ code_rel s.code t.code ∧
    t.compile_oracle = (I ## compile_prog) ∘ s.compile_oracle ∧
    s.compile = (λcfg prog. t.compile cfg (compile_prog prog)) ∧
    (∀n. FLOOKUP s.refs n = lookup n (map data_to_bvi_ref t.refs)) ∧ s.ffi = t.ffi ∧ s.global = t.global ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {γ ffi : Type} (s : bviSem.state γ ffi) (t : dataSem.state γ ffi) : Prop :=
  bviSem.recordtype.state.seldef.clock s = dataSem.state.clock t ∧
    bviSem.recordtype.state.seldef.arch_width s = dataSem.state.arch_width t ∧
      code_rel (bviSem.recordtype.state.seldef.code s) (dataSem.state.code t) ∧
        dataSem.state.compile_oracle t = PAIR_MAP I compile_prog ∘ bviSem.recordtype.state.seldef.compile_oracle s ∧
          (bviSem.recordtype.state.seldef.compile s = fun cfg prog => dataSem.state.compile t cfg (compile_prog prog)) ∧
            (∀ (n : Nat),
                FLOOKUP (bviSem.recordtype.state.seldef.refs s) n =
                  lookup n (map data_to_bvi_ref (dataSem.state.refs t))) ∧
              bviSem.recordtype.state.seldef.ffi s = dataSem.state.ffi t ∧
                bviSem.recordtype.state.seldef.global s = dataSem.state.global t ∧
                  dataSem.state.ptr_eq_oracle t = bviSem.recordtype.state.seldef.ptr_eq_oracle s

/- HOL4: data_to_bvi_result (Rval vs) = Rval (MAP data_to_bvi_v vs) ∧
  data_to_bvi_result (Rerr (Rraise v)) = Rerr (Rraise (Exn (data_to_bvi_v v))) ∧
  data_to_bvi_result (Rerr (Rabort err)) = Rerr (Rabort err) -/
def data_to_bvi_result : result (List dataSem.v) dataSem.v → result (List bvlSem.v) exn_or_ret
  | Rval vs => Rval (MAP data_to_bvi_v vs)
  | Rerr (Rraise v) => Rerr (Rraise (Exn (data_to_bvi_v v)))
  | Rerr (Rabort err) => Rerr (Rabort err)

end bvi_to_dataProof

namespace bvi_to_dataProof
open HOL
open asm (arch_width)
open ast (Compare ForceThunk Geq Gt W8 opb test thunk_mode thunk_op word_size)
open backend_common (metadata nil_tag)
open bvi (Return Var exp)
open bviSem (Exn Ret exn_or_ret)
open bvi_to_data (compile compile_exp compile_part compile_prog iAssign optimise)
open bvlSem (MutBlock ValueArray ref)
open closLang (CopyByte FFI GreaterEq Install IntOp MemOp ThunkOp WordOp WordTest assign_get_code_label const_part int_op mem_op op word_op)
open dataLang (prog)
open dataProps (var_corr)
open dataSem (dest_Boolv do_app_aux do_stack get_vars isBool jump_exc limits push_env stack)
open ffi (Fail behaviour ffi_state final_event)
open mlstring (mlstring)
open multiword (b2n)
open semanticPrimitives (Rabort Rerr Rffi_error Rraise Rtype_error Rval abort cmp_result error_result result)
open sptree (domain fromAList inter list_insert list_to_num_set lookup map mk_wf)

/- HOL4: data_to_bvi_v Unit = Unit -/
theorem data_to_bvi_v_Unit : data_to_bvi_v dataSem.Unit = bvlSem.Unit := by
  simp [dataSem.Unit, bvlSem.Unit, data_to_bvi_v]

/- HOL4: ∀b. data_to_bvi_v (Boolv b) = Boolv b -/
theorem data_to_bvi_v_Boolv (b : Prop) : data_to_bvi_v (dataSem.Boolv b) = bvlSem.Boolv b := by
  simp [dataSem.Boolv, bvlSem.Boolv, data_to_bvi_v]

/- HOL4: ∀ts b. data_to_bvi_v (Block ts (b2n b) []) = Boolv b -/
theorem data_to_bvi_v_b2n (ts : Nat) (b : Prop) :
    data_to_bvi_v (dataSem.v.Block ts (b2n b) []) = bvlSem.Boolv b := by
  simp [data_to_bvi_v, bvlSem.Boolv, b2n, backend_common.bool_to_tag,
    backend_common.true_tag, backend_common.false_tag]

/- HOL4: (do_stack op args s).arch_width = s.arch_width -/
theorem do_stack_arch_width {β α : Type} (op : closLang.op) (args : List dataSem.v) (s : dataSem.state α β) :
    dataSem.state.arch_width (do_stack op args s) = dataSem.state.arch_width s := by
  rfl

/- HOL4: (FUNPOW dec_clock n s).arch_width = s.arch_width -/
theorem FUNPOW_dec_clock_arch_width {β α : Type} (n : Nat) (s : dataSem.state α β) :
    dataSem.state.arch_width (FUNPOW dataSem.dec_clock n s) = dataSem.state.arch_width s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [FUNPOW, ih]
    rfl

/- HOL4: (push_env env handler s).arch_width = s.arch_width -/
theorem push_env_arch_width {β α : Type} (env : spt dataSem.v) (handler : Prop) (s : dataSem.state α β) :
    dataSem.state.arch_width (push_env env handler s) = dataSem.state.arch_width s := by
  unfold push_env
  split <;> rfl

/- HOL4: state_rel r t2 ∧ find_code dest (MAP data_to_bvi_v a) r.code = SOME (args,exp) ⇒
  ∃args' ss. args = MAP data_to_bvi_v args' ∧ find_code dest a t2.code t2.stack_frame_sizes = SOME (args',compile_exp (LENGTH args') exp,ss) -/
theorem find_code_lemma {β α : Type} (r : bviSem.state α β) (t2 : dataSem.state α β) (dest : Option Nat) (a : List dataSem.v) (args : List bvlSem.v) (exp : bvi.exp) :
    state_rel r t2 ∧
        bvlSem.find_code dest (MAP data_to_bvi_v a) (bviSem.recordtype.state.seldef.code r) = some (args, exp) →
      ∃ args' ss,
        args = MAP data_to_bvi_v args' ∧
          dataSem.find_code dest a (dataSem.state.code t2) (dataSem.state.stack_frame_sizes t2) =
            some (args', compile_exp (LENGTH args') exp, ss) := by
  rintro ⟨hr, h⟩
  have hc := hr.2.2.1.2.2.2
  cases dest with
  | some p =>
    simp only [bvlSem.find_code, MAP, List.length_map] at h
    cases he : lookup p (bviSem.recordtype.state.seldef.code r) with
    | none => simp [he] at h
    | some entry =>
      obtain ⟨n, e, md⟩ := entry
      simp [he] at h
      obtain ⟨hn, rfl, rfl⟩ := h
      exact ⟨a, lookup p t2.stack_frame_sizes, rfl, by
        simp [dataSem.find_code, hc p e n md he, LENGTH, hn]⟩
  | none =>
    by_cases ha : a = []
    · simp [ha, MAP, bvlSem.find_code] at h
    simp only [bvlSem.find_code, Aux.M17PartS.last_map data_to_bvi_v a ha,
      MAP, List.map_eq_nil_iff, ha, if_false, List.length_map] at h
    cases hl : LAST a with
    | CodePtr p =>
      simp only [hl, data_to_bvi_v] at h
      cases he : lookup p (bviSem.recordtype.state.seldef.code r) with
      | none => simp [he] at h
      | some entry =>
        obtain ⟨n, e, md⟩ := entry
        simp [he] at h
        obtain ⟨hn, rfl, rfl⟩ := h
        obtain ⟨hf, hlen⟩ := Aux.M17PartS.front_map data_to_bvi_v a
        exact ⟨FRONT a, lookup p t2.stack_frame_sizes, hf, by
          simp [dataSem.find_code, ha, hl, hc p e n md he, hlen, LENGTH, hn]⟩
    | _ => simp [hl, data_to_bvi_v] at h

/- HOL4: ∀c s.
    FST (evaluate (c,s)) ≠ SOME (Rerr (Rabort Rtype_error)) ∧ FST (evaluate (c,s)) ≠ NONE ⇒
    ∃safe peak smx ls.
      evaluate (optimise c,s) =
      (I ## (λx. x with <|locals_size := ls; safe_for_space := safe; peak_heap_length := peak; stack_max := smx|>))
        (evaluate (c,s)) -/
theorem optimise_correct {α β : Type} (c : prog) (s : dataSem.state α β) :
    ¬Prod.fst (dataSem.evaluate (c, s)) = some (Rerr (Rabort Rtype_error)) ∧ ¬Prod.fst (dataSem.evaluate (c, s)) = none →
      ∃ safe peak smx ls,
        dataSem.evaluate (optimise c, s) =
          PAIR_MAP I
            (fun x => { x with locals_size := ls, stack_max := smx, safe_for_space := safe, peak_heap_length := peak })
            (dataSem.evaluate (c, s)) := by
  intro h
  obtain ⟨ls, sm, safe, peak, hl⟩ := data_liveProof.compile_correct c s h
  let d := data_simp.simp (data_live.compile c LN).1 dataLang.Skip
  have hd := (data_simpProof.simp_correct (data_live.compile c LN).1 s).trans hl
  have hr : (dataSem.evaluate (d, s)).1 = (dataSem.evaluate (c, s)).1 :=
    by unfold d; rw [hd]; rfl
  obtain ⟨safe', peak', sm', he⟩ := data_spaceProof.compile_correct d s (by
    rw [hr]
    exact h.symm)
  refine ⟨safe', peak', sm', ls, ?_⟩
  unfold optimise
  unfold d at he
  rw [he, hd]
  rfl

/- HOL4: ∀n env tail live xs. EVERY (λv. v < SND (SND (compile n env tail live xs))) (FST (SND (compile n env tail live xs))) -/
theorem compile_RANGE_lemma (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (xs : List exp) :
    EVERY (fun v => v < Prod.snd (Prod.snd (compile n env tail live xs)))
      (Prod.fst (Prod.snd (compile n env tail live xs))) := by
  fun_induction compile n env tail live xs
  all_goals repeat' split
  all_goals simp_all only [EVERY, and_true, Nat.lt_add_one, MAX]
  all_goals try split <;> omega
  case case2 n env tail live x y xs c1 v1 n1 h1 c2 vs n2 h2 ih1 ih2 =>
    obtain ⟨v, rfl⟩ := bvi_to_data.compile_SING_IMP _ _ _ _ _ _ _ _ h1
    exact Nat.lt_of_lt_of_le ih1.1 (bvi_to_data.compile_LESS_EQ _ _ _ _ _ _ _ _ h2)

/- HOL4: compile n env tail live xs = (ys,vs,k) ⇒ EVERY (λv. v < k) vs -/
theorem compile_RANGE (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (xs : List exp) (ys : prog) (vs : List Nat) (k : Nat) :
    compile n env tail live xs = (ys, vs, k) → EVERY (fun v => v < k) vs := by
  intro h
  simpa only [h] using compile_RANGE_lemma n env tail live xs

/- HOL4: compile_part = (λ(x,y). (x,(λ(a,b,md). (a,compile_exp a b,md)) y)) -/
theorem compile_part_thm {α : Type} :
    (compile_part : Nat × Nat × exp × α → Nat × Nat × prog × α) = fun (x, y) =>
      (x,
        let (a, (b, md)) := y;
        (a, compile_exp a b, md)) := by
  funext ⟨x, a, b, md⟩
  rfl

/- HOL4: ∀z b. isBool b z ⇔ Boolv b = data_to_bvi_v z -/
theorem isBool_eq (z : dataSem.v) (b : Prop) : isBool b z = (bvlSem.Boolv b = data_to_bvi_v z) := by
  cases z with
  | Block _ _ l => cases l <;> simp [isBool, bvlSem.Boolv, data_to_bvi_v]
  | _ => simp [isBool, bvlSem.Boolv, data_to_bvi_v]

/- HOL4: ∀x. v_to_list (data_to_bvi_v x) = OPTION_MAP (MAP data_to_bvi_v) (v_to_list x) -/
theorem v_to_list_eq (x : dataSem.v) :
    bvlSem.v_to_list (data_to_bvi_v x) = OPTION_MAP (MAP data_to_bvi_v) (dataSem.v_to_list x) := by
  fun_induction dataSem.v_to_list x
  all_goals simp only [data_to_bvi_v, MAP, List.map_nil, List.map_cons, bvlSem.v_to_list, OPTION_MAP]
  all_goals split <;> simp_all [OPTION_MAP]

/- HOL4: state_rel r t ⇒ smallnum_witness_length r.refs (data_to_bvi_v v) = smallnum_witness_length t.refs v -/
theorem smallnum_witness_length_eq {β α : Type} (r : bviSem.state α β) (t : dataSem.state α β) (v : dataSem.v) :
    state_rel r t →
      bvlSem.smallnum_witness_length (bviSem.recordtype.state.seldef.refs r) (data_to_bvi_v v) =
        dataSem.smallnum_witness_length (dataSem.state.refs t) v := by
  intro hr
  have href := hr.2.2.2.2.2.1
  cases v with
  | Block ts tag xs =>
    have h := v_to_list_eq (.Block ts tag xs)
    rw [data_to_bvi_v] at h
    rw [data_to_bvi_v, bvlSem.smallnum_witness_length, dataSem.smallnum_witness_length, h]
    have hm (a b : Nat) : max a b = MAX a b := by
      unfold MAX
      split
      · exact Nat.max_eq_right (by omega)
      · exact Nat.max_eq_left (by omega)
    cases dataSem.v_to_list (.Block ts tag xs) <;>
      simp only [MAP, LENGTH, List.length_map, OPTION_MAP, Option.getD, List.length_nil,
        Nat.mul_zero, hm]
  | RefPtr b p =>
    rw [data_to_bvi_v, bvlSem.smallnum_witness_length, dataSem.smallnum_witness_length,
      href, Aux.lookup_map]
    cases lookup p t.refs with
    | none => rfl
    | some a => cases a <;> simp [data_to_bvi_ref, MAP, LENGTH]
  | _ => simp [data_to_bvi_v, bvlSem.smallnum_witness_length, dataSem.smallnum_witness_length]

/- HOL4: ∀ns. MAP data_to_bvi_v (MAP (Number ∘ $& ∘ w2n) ns) = MAP (Number ∘ $& ∘ w2n) ns -/
theorem data_to_bvi_number_eq {α : Type} (ns : List (word α)) :
    MAP data_to_bvi_v (MAP (dataSem.v.Number ∘ int_of_num ∘ w2n) ns) = MAP (bvlSem.Number ∘ int_of_num ∘ w2n) ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp only [MAP, List.map_cons, Function.comp_apply, data_to_bvi_v, ih]

/- HOL4: ∀ns. MAP data_to_bvi_v (MAP Word64 ns) = MAP Word64 ns -/
theorem data_to_bvi_word_eq (ns : List (word (Fin 64))) :
    MAP data_to_bvi_v (MAP dataSem.v.Word64 ns) = MAP bvlSem.Word64 ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => simp only [MAP, List.map_cons, data_to_bvi_v, ih]

/- HOL4: ∀xs ws. MAP data_to_bvi_v (MAP Number xs) = MAP data_to_bvi_v ws ⇔ MAP Number xs = ws -/
theorem MAP_data_to_bvi_Number (xs : List Int) (ws : List dataSem.v) :
    (MAP data_to_bvi_v (MAP dataSem.v.Number xs) = MAP data_to_bvi_v ws) = (MAP dataSem.v.Number xs = ws) := by
  induction xs generalizing ws with
  | nil => simp [MAP]
  | cons x xs ih =>
    cases ws with
    | nil => simp [MAP]
    | cons y ys =>
      cases y <;> simp only [MAP, List.map_cons, List.cons.injEq, ih] <;>
        simp [data_to_bvi_v]

/- HOL4: ∀xs ws. MAP data_to_bvi_v (MAP Word64 xs) = MAP data_to_bvi_v ws ⇔ MAP Word64 xs = ws -/
theorem MAP_data_to_bvi_Word64 (xs : List (word (Fin 64))) (ws : List dataSem.v) :
    (MAP data_to_bvi_v (MAP dataSem.v.Word64 xs) = MAP data_to_bvi_v ws) = (MAP dataSem.v.Word64 xs = ws) := by
  induction xs generalizing ws with
  | nil => simp [MAP]
  | cons x xs ih =>
    cases ws with
    | nil => simp [MAP]
    | cons y ys =>
      cases y <;> simp only [MAP, List.map_cons, List.cons.injEq, ih] <;>
        simp [data_to_bvi_v]

/- HOL4: (∀n. FLOOKUP refs n = lookup n (map data_to_bvi_ref t_refs)) ⇒
  ∀x. v_to_mlstring refs (data_to_bvi_v x) = v_to_mlstring t_refs x -/
theorem v_to_mlstring_eq (refs : fmap Nat (ref bvlSem.v)) (t_refs : spt (ref dataSem.v)) :
    (∀ (n : Nat), FLOOKUP refs n = lookup n (map data_to_bvi_ref t_refs)) →
      ∀ (x : dataSem.v), bvlSem.v_to_mlstring refs (data_to_bvi_v x) = dataSem.v_to_mlstring t_refs x := by
  intro href x
  cases x with
  | RefPtr b p =>
    simp only [data_to_bvi_v, bvlSem.v_to_mlstring, dataSem.v_to_mlstring, href, Aux.lookup_map]
    cases lookup p t_refs with
    | none => rfl
    | some a => cases a <;> rfl
  | _ => simp [data_to_bvi_v, bvlSem.v_to_mlstring, dataSem.v_to_mlstring]

/- HOL4: ∀x. v_to_words (data_to_bvi_v x) = v_to_words x -/
theorem v_to_words_eq (x : dataSem.v) : bvlSem.v_to_words (data_to_bvi_v x) = dataSem.v_to_words x := by
  unfold bvlSem.v_to_words dataSem.v_to_words
  congr 1
  funext ns
  rw [v_to_list_eq, ← data_to_bvi_word_eq]
  cases dataSem.v_to_list x with
  | none => simp [OPTION_MAP]
  | some ws =>
    simp only [OPTION_MAP, Option.some.injEq]
    exact propext (eq_comm.trans ((Iff.of_eq (MAP_data_to_bvi_Word64 ns ws)).trans eq_comm))

/- HOL4: (∀b z. isBool T z ⇒ ¬isBool F z) ∧ ∀b z. isBool F z ⇒ ¬isBool T z -/
theorem isBool_simps {α β : Type} :
    (∀ (b : α) (z : dataSem.v), isBool True z → ¬isBool False z) ∧
      ∀ (b : β) (z : dataSem.v), isBool False z → ¬isBool True z := by
  have h (z : dataSem.v) (ht : isBool True z) (hf : isBool False z) : False := by
    rw [isBool_eq] at ht hf
    have he := ht.trans hf.symm
    simp [bvlSem.Boolv, backend_common.bool_to_tag, backend_common.true_tag,
      backend_common.false_tag] at he
  exact ⟨fun _ z => h z, fun _ z hf ht => h z ht hf⟩

/- HOL4: ∀vs a t2. var_corr a vs (map data_to_bvi_v t2) ⇒ ∃z. get_vars vs t2 = SOME z ∧ a = MAP data_to_bvi_v z -/
theorem get_vars_lift_thm (vs : List Nat) (a : List bvlSem.v) (t2 : spt dataSem.v) :
    var_corr a vs (map data_to_bvi_v t2) → ∃ z, get_vars vs t2 = some z ∧ a = MAP data_to_bvi_v z := by
  unfold var_corr dataSem.get_var
  induction vs generalizing a with
  | nil =>
    cases a <;> simp [LIST_REL, get_vars, MAP]
  | cons i vs ih =>
    cases a with
    | nil => simp [LIST_REL]
    | cons x xs =>
      simp only [LIST_REL]
      rw [Aux.lookup_map, Option.map_eq_some_iff]
      rintro ⟨⟨y, hy, rfl⟩, ht⟩
      obtain ⟨ys, he, rfl⟩ := ih xs ht
      exact ⟨y :: ys, by simp [get_vars, dataSem.get_var, hy, he], rfl⟩

/- HOL4: ∀t p vs z. var_corr z vs (inter p t) ⇒ var_corr z vs p -/
theorem var_corr_inter {α β : Type} (t : spt α) (p : spt β) (vs : List Nat) (z : List β) :
    var_corr z vs (inter p t) → var_corr z vs p := by
  unfold var_corr dataSem.get_var
  induction vs generalizing z with
  | nil => cases z <;> simp [LIST_REL]
  | cons i vs ih =>
    cases z with
    | nil => simp [LIST_REL]
    | cons x xs =>
      simp only [LIST_REL]
      rw [Aux.lookup_inter]
      rintro ⟨h, ht⟩
      refine ⟨?_, ih xs ht⟩
      cases he : lookup i t <;> simp [he] at h
      exact h

/- HOL4: ∀vs t z. get_vars vs (mk_wf t) = SOME z ⇔ get_vars vs t = SOME z -/
theorem get_vars_mk_wf {α : Type} (vs : List Nat) (t : spt α) (z : List α) :
    (get_vars vs (mk_wf t) = some z) = (get_vars vs t = some z) := by
  simp only [Aux.M17PartS.vars_iff, var_corr, dataSem.get_var, Aux.M17PartS.lookup_mk_wf]

/- HOL4: ∀vs p t z. get_vars vs (inter p t) = SOME z ⇒ get_vars vs p = SOME z -/
theorem get_vars_inter {α β : Type} (vs : List Nat) (p : spt α) (t : spt β) (z : List α) :
    get_vars vs (inter p t) = some z → get_vars vs p = some z := by
  rw [Aux.M17PartS.vars_iff, Aux.M17PartS.vars_iff]
  exact var_corr_inter t p vs z

/- HOL4: ∀p f vs z. var_corr z vs p ⇒ var_corr (MAP f z) vs (map f p) -/
theorem var_corr_map {α β : Type} (p : spt α) (f : α → β) (vs : List Nat) (z : List α) :
    var_corr z vs p → var_corr (MAP f z) vs (map f p) := by
  unfold var_corr dataSem.get_var
  induction vs generalizing z with
  | nil => cases z <;> simp [LIST_REL]
  | cons i vs ih =>
    cases z with
    | nil => simp [LIST_REL]
    | cons x xs =>
      rintro ⟨h, ht⟩
      exact ⟨by simp [Aux.lookup_map, h], ih xs ht⟩

/- HOL4: (∀v n i. data_to_bvi_v v = Number i ⇔ v = Number i) ∧ (∀v n w. data_to_bvi_v v = Word64 w ⇔ v = Word64 w) ∧
  (∀v n p. data_to_bvi_v v = CodePtr p ⇔ v = CodePtr p) ∧ (∀v n r b. data_to_bvi_v v = RefPtr b r ⇔ v = RefPtr b r) ∧
  ∀v n l. data_to_bvi_v v = Block n l ⇔ ∃ts l'. v = Block ts n l' ∧ l = MAP data_to_bvi_v l' -/
theorem data_to_bvi_v_eq {α β γ δ : Type} :
    (∀ (v : dataSem.v) (n : α) (i : Int), (data_to_bvi_v v = bvlSem.Number i) = (v = dataSem.v.Number i)) ∧
      (∀ (v : dataSem.v) (n : β) (w : word (Fin 64)), (data_to_bvi_v v = bvlSem.Word64 w) = (v = dataSem.v.Word64 w)) ∧
        (∀ (v : dataSem.v) (n : γ) (p : Nat), (data_to_bvi_v v = bvlSem.CodePtr p) = (v = dataSem.v.CodePtr p)) ∧
          (∀ (v : dataSem.v) (n : δ) (r : Nat) (b : Prop),
              (data_to_bvi_v v = bvlSem.RefPtr b r) = (v = dataSem.v.RefPtr b r)) ∧
            ∀ (v : dataSem.v) (n : Nat) (l : List bvlSem.v),
              (data_to_bvi_v v = bvlSem.Block n l) = ∃ ts l', v = dataSem.v.Block ts n l' ∧ l = MAP data_to_bvi_v l' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro v; cases v <;> simp [data_to_bvi_v, eq_comm, and_assoc]

/- HOL4: (∀v n i. Number i = data_to_bvi_v v ⇔ v = Number i) ∧ (∀v n w. Word64 w = data_to_bvi_v v ⇔ v = Word64 w) ∧
  (∀v n p. CodePtr p = data_to_bvi_v v ⇔ v = CodePtr p) ∧ (∀v n r b. RefPtr b r = data_to_bvi_v v ⇔ v = RefPtr b r) ∧
  ∀v n l. Block n l = data_to_bvi_v v ⇔ ∃ts l'. v = Block ts n l' ∧ l = MAP data_to_bvi_v l' -/
theorem data_to_bvi_v_eq' {α β γ δ : Type} :
    (∀ (v : dataSem.v) (n : α) (i : Int), (bvlSem.Number i = data_to_bvi_v v) = (v = dataSem.v.Number i)) ∧
      (∀ (v : dataSem.v) (n : β) (w : word (Fin 64)), (bvlSem.Word64 w = data_to_bvi_v v) = (v = dataSem.v.Word64 w)) ∧
        (∀ (v : dataSem.v) (n : γ) (p : Nat), (bvlSem.CodePtr p = data_to_bvi_v v) = (v = dataSem.v.CodePtr p)) ∧
          (∀ (v : dataSem.v) (n : δ) (r : Nat) (b : Prop),
              (bvlSem.RefPtr b r = data_to_bvi_v v) = (v = dataSem.v.RefPtr b r)) ∧
            ∀ (v : dataSem.v) (n : Nat) (l : List bvlSem.v),
              (bvlSem.Block n l = data_to_bvi_v v) = ∃ ts l', v = dataSem.v.Block ts n l' ∧ l = MAP data_to_bvi_v l' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro v; cases v <;> simp [data_to_bvi_v, eq_comm, and_assoc]

/- HOL4: (∀v fl ds. data_to_bvi_ref v = ByteArray fl ds ⇔ v = ByteArray fl ds) ∧
  (∀v l. data_to_bvi_ref v = ValueArray l ⇔ ∃l'. v = ValueArray l' ∧ l = MAP data_to_bvi_v l') ∧
  (∀v m w. data_to_bvi_ref v = Thunk m w ⇔ ∃w'. v = Thunk m w' ∧ w = data_to_bvi_v w') ∧
  ∀v tg fin ls c rs.
    data_to_bvi_ref v = MutBlock tg fin ls c rs ⇔
    ∃ls' c' rs'.
      v = MutBlock tg fin ls' c' rs' ∧ ls = MAP data_to_bvi_v ls' ∧ c = data_to_bvi_v c' ∧ rs = MAP data_to_bvi_v rs' -/
theorem data_to_bvi_ref_eq :
    (∀ (v : ref dataSem.v) (fl : Prop) (ds : List (word (Fin 8))),
        (data_to_bvi_ref v = bvlSem.ByteArray fl ds) = (v = bvlSem.ByteArray fl ds)) ∧
      (∀ (v : ref dataSem.v) (l : List bvlSem.v),
          (data_to_bvi_ref v = ValueArray l) = ∃ l', v = ValueArray l' ∧ l = MAP data_to_bvi_v l') ∧
        (∀ (v : ref dataSem.v) (m : thunk_mode) (w : bvlSem.v),
            (data_to_bvi_ref v = bvlSem.Thunk m w) = ∃ w', v = bvlSem.Thunk m w' ∧ w = data_to_bvi_v w') ∧
          ∀ (v : ref dataSem.v) (tg : Nat) (fin : Prop) (ls : List bvlSem.v) (c : bvlSem.v) (rs : List bvlSem.v),
            (data_to_bvi_ref v = MutBlock tg fin ls c rs) =
              ∃ ls' c' rs',
                v = MutBlock tg fin ls' c' rs' ∧
                  ls = MAP data_to_bvi_v ls' ∧ c = data_to_bvi_v c' ∧ rs = MAP data_to_bvi_v rs' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro v; cases v <;> simp [data_to_bvi_ref, eq_comm, and_assoc]

/- HOL4: (∀v fl ds. ByteArray fl ds = data_to_bvi_ref v ⇔ v = ByteArray fl ds) ∧
  (∀v l. ValueArray l = data_to_bvi_ref v ⇔ ∃l'. v = ValueArray l' ∧ l = MAP data_to_bvi_v l') ∧
  (∀v m w. Thunk m w = data_to_bvi_ref v ⇔ ∃w'. v = Thunk m w' ∧ w = data_to_bvi_v w') ∧
  ∀v tg fin ls c rs.
    MutBlock tg fin ls c rs = data_to_bvi_ref v ⇔
    ∃ls' c' rs'.
      v = MutBlock tg fin ls' c' rs' ∧ ls = MAP data_to_bvi_v ls' ∧ c = data_to_bvi_v c' ∧ rs = MAP data_to_bvi_v rs' -/
theorem data_to_bvi_ref_eq' :
    (∀ (v : ref dataSem.v) (fl : Prop) (ds : List (word (Fin 8))),
        (bvlSem.ByteArray fl ds = data_to_bvi_ref v) = (v = bvlSem.ByteArray fl ds)) ∧
      (∀ (v : ref dataSem.v) (l : List bvlSem.v),
          (ValueArray l = data_to_bvi_ref v) = ∃ l', v = ValueArray l' ∧ l = MAP data_to_bvi_v l') ∧
        (∀ (v : ref dataSem.v) (m : thunk_mode) (w : bvlSem.v),
            (bvlSem.Thunk m w = data_to_bvi_ref v) = ∃ w', v = bvlSem.Thunk m w' ∧ w = data_to_bvi_v w') ∧
          ∀ (v : ref dataSem.v) (tg : Nat) (fin : Prop) (ls : List bvlSem.v) (c : bvlSem.v) (rs : List bvlSem.v),
            (MutBlock tg fin ls c rs = data_to_bvi_ref v) =
              ∃ ls' c' rs',
                v = MutBlock tg fin ls' c' rs' ∧
                  ls = MAP data_to_bvi_v ls' ∧ c = data_to_bvi_v c' ∧ rs = MAP data_to_bvi_v rs' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro v; cases v <;> simp [data_to_bvi_ref, eq_comm, and_assoc]

/- HOL4: ∀x v. data_to_bvi_result x = Rerr (Rraise v) ⇔ ∃z. x = Rerr (Rraise z) ∧ Exn (data_to_bvi_v z) = v -/
theorem data_to_bvi_result_eq (x : result (List dataSem.v) dataSem.v) (v : exn_or_ret) :
    (data_to_bvi_result x = Rerr (Rraise v)) = ∃ z, x = Rerr (Rraise z) ∧ Exn (data_to_bvi_v z) = v := by
  cases x with
  | Rval => simp [data_to_bvi_result]
  | Rerr e => cases e <;> simp [data_to_bvi_result]

/- HOL4: ∀z ts. data_to_bvi_v (list_to_v ts Block_nil z) = list_to_v (MAP data_to_bvi_v z) -/
theorem data_to_bvi_v_list_to_v_Nil (z : List dataSem.v) (ts : Nat) :
    data_to_bvi_v (dataSem.list_to_v ts (dataSem.v.Block 0 nil_tag []) z) = bvlSem.list_to_v (MAP data_to_bvi_v z) := by
  induction z generalizing ts with
  | nil => simp [dataSem.list_to_v, bvlSem.list_to_v, data_to_bvi_v, MAP]
  | cons x xs ih => simp [dataSem.list_to_v, bvlSem.list_to_v, data_to_bvi_v, MAP, ih]

/- HOL4: (∀t v1 v2 r.
     (∀n. FLOOKUP r n = lookup n (map data_to_bvi_ref t)) ⇒
     do_cmp r (data_to_bvi_v v1) (data_to_bvi_v v2) = do_cmp t v1 v2) ∧
  ∀t l1 l2 r.
    (∀n. FLOOKUP r n = lookup n (map data_to_bvi_ref t)) ⇒
    do_cmp_list r (MAP data_to_bvi_v l1) (MAP data_to_bvi_v l2) = do_cmp_list t l1 l2 -/
theorem data_to_bvi_do_cmp :
    (∀ (t : spt (ref dataSem.v)) (v1 v2 : dataSem.v) (r : fmap Nat (ref bvlSem.v)),
        (∀ (n : Nat), FLOOKUP r n = lookup n (map data_to_bvi_ref t)) →
          bvlSem.do_cmp r (data_to_bvi_v v1) (data_to_bvi_v v2) = dataSem.do_cmp t v1 v2) ∧
      ∀ (t : spt (ref dataSem.v)) (l1 l2 : List dataSem.v) (r : fmap Nat (ref bvlSem.v)),
        (∀ (n : Nat), FLOOKUP r n = lookup n (map data_to_bvi_ref t)) →
          bvlSem.do_cmp_list r (MAP data_to_bvi_v l1) (MAP data_to_bvi_v l2) = dataSem.do_cmp_list t l1 l2 := by
  set_option maxHeartbeats 2000000 in
    have single (t : spt (ref dataSem.v)) (r : fmap Nat (ref bvlSem.v))
        (hr : ∀ n, FLOOKUP r n = lookup n (map data_to_bvi_ref t)) (x : dataSem.v) :
        ∀ y, bvlSem.do_cmp r (data_to_bvi_v x) (data_to_bvi_v y) = dataSem.do_cmp t x y := by
      induction x using dataSem.v.rec (motive_2 := fun xs => ∀ ys,
        bvlSem.do_cmp_list r (MAP data_to_bvi_v xs) (MAP data_to_bvi_v ys) = dataSem.do_cmp_list t xs ys) with
      | nil ys => cases ys <;> simp [MAP, bvlSem.do_cmp_list, dataSem.do_cmp_list, int_of_num]
      | cons x xs ih it ys =>
        cases ys <;> simp [MAP, bvlSem.do_cmp_list, dataSem.do_cmp_list, ih, it, int_of_num]
        rename_i y ys
        cases dataSem.do_cmp t x y <;> rfl
      | Block ts tag xs ih =>
        have hn (l : List dataSem.v) : NULL l = (l = []) := by cases l <;> simp [NULL]
        intro y
        cases y <;> simp [data_to_bvi_v, bvlSem.do_cmp, dataSem.do_cmp, bvlSem.isClos,
          dataSem.isClos, MAP, LENGTH, int_of_num, hn, ih]
      | RefPtr b n =>
        intro y
        cases y <;> simp only [data_to_bvi_v, bvlSem.do_cmp, dataSem.do_cmp, hr, Aux.lookup_map]
        rename_i c m
        cases lookup n t <;> try rename_i u; cases u
        all_goals cases lookup m t <;> try rename_i v; cases v
        all_goals simp [data_to_bvi_ref, int_of_num] <;> grind
      | _ => intro y; cases y <;> simp [data_to_bvi_v, bvlSem.do_cmp, dataSem.do_cmp, int_of_num]
    refine ⟨fun t x y r hr => single t r hr x y, ?_⟩
    intro t xs ys r hr
    induction xs generalizing ys with
    | nil => cases ys <;> simp [MAP, bvlSem.do_cmp_list, dataSem.do_cmp_list, int_of_num]
    | cons x xs ih =>
      cases ys <;> simp [MAP, bvlSem.do_cmp_list, dataSem.do_cmp_list, single t r hr, ih, int_of_num]
      rename_i y ys
      cases dataSem.do_cmp t x y <;> rfl

/- HOL4: ∀l vl v ts.
    v_to_list v = SOME vl ⇒ data_to_bvi_v (list_to_v ts v l) = data_to_bvi_v (list_to_v ts Block_nil (l ++ vl)) -/
theorem data_to_bvi_v_list_to_v_APPEND (l : List dataSem.v) (vl : List dataSem.v) (v : dataSem.v) (ts : Nat) :
    dataSem.v_to_list v = some vl →
      data_to_bvi_v (dataSem.list_to_v ts v l) =
        data_to_bvi_v (dataSem.list_to_v ts (dataSem.v.Block 0 nil_tag []) (APPEND l vl)) := by
  intro h
  induction l generalizing ts with
  | cons a l ih => simp [APPEND, dataSem.list_to_v, data_to_bvi_v, MAP, ih]
  | nil =>
    simp only [APPEND, List.nil_append, dataSem.list_to_v, data_to_bvi_v_list_to_v_Nil]
    induction v using dataSem.v_to_list.induct generalizing vl <;>
      simp_all [dataSem.v_to_list, data_to_bvi_v, bvlSem.list_to_v, MAP]
    subst vl
    simp_all [bvlSem.list_to_v, MAP]

/- HOL4: ∀s1 s2. (∀n. FLOOKUP s1 n = lookup n (map data_to_bvi_ref s2)) ⇒ (LEAST ptr. ptr ∉ FDOM s1) = LEAST ptr. ptr ∉ domain s2 -/
theorem refs_rel_LEAST_eq (s1 : fmap Nat (ref bvlSem.v)) (s2 : spt (ref dataSem.v)) :
    (∀ (n : Nat), FLOOKUP s1 n = lookup n (map data_to_bvi_ref s2)) →
      (LEAST fun ptr => ¬IN ptr (FDOM s1)) = LEAST fun ptr => ¬IN ptr (domain s2) := by
  intro h
  congr 1
  funext n
  change (¬(FLOOKUP s1 n).isSome) = (¬domain s2 n)
  rw [h, Aux.lookup_map, Aux.domain_iff]
  cases lookup n s2 <;> simp

/- HOL4: ∀parts m1 m2 k ts r t q rs.
    do_build m1 k parts r = (q,rs) ∧ (∀n. FLOOKUP r n = OPTION_MAP data_to_bvi_ref (lookup n t)) ∧
    (∀n. m1 n = data_to_bvi_v (m2 n)) ⇒
    ∃pres s1 ts1.
      do_build m2 k parts t ts = (pres,s1,ts1) ∧ q = data_to_bvi_v pres ∧
      ∀n. FLOOKUP rs n = OPTION_MAP data_to_bvi_ref (lookup n s1) -/
theorem do_build_thm (parts : List const_part) (m1 : Nat → bvlSem.v) (m2 : Nat → dataSem.v) (k : Nat) (ts : Option Nat) (r : fmap Nat (ref bvlSem.v)) (t : spt (ref dataSem.v)) (q : bvlSem.v) (rs : fmap Nat (ref bvlSem.v)) :
    (bvlSem.do_build m1 k parts r = (q, rs) ∧
        (∀ (n : Nat), FLOOKUP r n = OPTION_MAP data_to_bvi_ref (lookup n t)) ∧ ∀ (n : Nat), m1 n = data_to_bvi_v (m2 n)) →
      ∃ pres s1 ts1,
        dataSem.do_build m2 k parts t ts = (pres, s1, ts1) ∧
          q = data_to_bvi_v pres ∧ ∀ (n : Nat), FLOOKUP rs n = OPTION_MAP data_to_bvi_ref (lookup n s1) := by
  induction parts generalizing m1 m2 k ts r t with
  | nil =>
    rintro ⟨h, hr, hm⟩
    simp [bvlSem.do_build] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, hm _, hr⟩
  | cons p ps ih =>
    rintro ⟨h, hr, hm⟩
    obtain ⟨x, r', hx⟩ : ∃ x r', bvlSem.do_part m1 p r = (x, r') := ⟨_, _, rfl⟩
    obtain ⟨y, t', ts', hy⟩ : ∃ y t' ts', dataSem.do_part m2 p t ts = (y,t',ts') :=
      ⟨_, _, _, rfl⟩
    have hp : x = data_to_bvi_v y ∧ ∀ n, FLOOKUP r' n = OPTION_MAP data_to_bvi_ref (lookup n t') := by
      cases p with
      | Str a =>
        have he := refs_rel_LEAST_eq r t (fun n => by rw [hr, Aux.lookup_map, Aux.M17PartT.omap])
        simp only [bvlSem.do_part, dataSem.do_part] at hx hy
        cases hx
        cases hy
        rw [show (LEAST fun n => n ∉ FDOM r) = _ from he]
        exact ⟨by rw [data_to_bvi_v], Aux.M17PartT.update hr _ (.ByteArray True _)⟩
      | Con tag ns =>
        have he : m1 = data_to_bvi_v ∘ m2 := funext hm
        cases ns <;> cases ts <;> simp [bvlSem.do_part, dataSem.do_part] at hx hy <;>
          obtain ⟨rfl,rfl⟩ := hx <;> obtain ⟨rfl,rfl,rfl⟩ := hy <;>
          simp [data_to_bvi_v, MAP, he, hr]
      | _ =>
        simp only [bvlSem.do_part, dataSem.do_part] at hx hy
        cases hx
        cases hy
        exact ⟨by simp [data_to_bvi_v], hr⟩
    rw [bvlSem.do_build, hx] at h
    rw [dataSem.do_build, hy]
    apply ih (UPDATE k x m1) _ _ _ r'
    refine ⟨h, hp.2, ?_⟩
    intro j
    simp only [UPDATE]
    split <;> simp [hp.1, hm]

/- HOL4: data_to_bvi_v x0 = Boolv b ⇒ dest_Boolv x0 = SOME b -/
theorem data_to_bvi_v_Boolv_IMP (x0 : dataSem.v) (b : Prop) :
    data_to_bvi_v x0 = bvlSem.Boolv b → dest_Boolv x0 = some b := by
  cases x0 <;> by_cases hb : b <;>
    simp [data_to_bvi_v, bvlSem.Boolv, backend_common.bool_to_tag, hb,
      backend_common.true_tag, backend_common.false_tag, MAP, dest_Boolv] <;>
    rintro ⟨rfl, rfl⟩ <;> simp

/- HOL4: ∀v refs ts brefs bv brefs'.
    (∀n. FLOOKUP brefs n = OPTION_MAP data_to_bvi_ref (lookup n refs)) ∧
    finalise_cons (data_to_bvi_v v) brefs = SOME (bv,brefs') ⇒
    ∃pv refs' ts'.
      finalise_cons v refs ts = SOME (pv,refs',ts') ∧ bv = data_to_bvi_v pv ∧
      ∀n. FLOOKUP brefs' n = OPTION_MAP data_to_bvi_ref (lookup n refs') -/
theorem data_to_bvi_finalise_cons (v : dataSem.v) (refs : spt (ref dataSem.v)) (ts : Option Nat) (brefs : fmap Nat (ref bvlSem.v)) (bv : bvlSem.v) (brefs' : fmap Nat (ref bvlSem.v)) :
    (∀ (n : Nat), FLOOKUP brefs n = OPTION_MAP data_to_bvi_ref (lookup n refs)) ∧
        bviSem.finalise_cons (data_to_bvi_v v) brefs = some (bv, brefs') →
      ∃ pv refs' ts',
        dataSem.finalise_cons v refs ts = some (pv, refs', ts') ∧
          bv = data_to_bvi_v pv ∧ ∀ (n : Nat), FLOOKUP brefs' n = OPTION_MAP data_to_bvi_ref (lookup n refs') := by
  unfold bviSem.finalise_cons
  generalize FCARD brefs + 1 = fuel
  induction fuel generalizing v refs ts brefs bv brefs' with
  | zero => simp [bviSem.Aux.finaliseFuel]
  | succ fuel ih =>
    rintro ⟨hr, h⟩
    cases v <;> rw [dataSem.finalise_cons.eq_def] <;>
      simp only [data_to_bvi_v, bviSem.Aux.finaliseFuel, hr] at h
    all_goals try
      cases h
      exact ⟨_, _, _, rfl, by simp [data_to_bvi_v], hr⟩
    rename_i b ptr
    simp only
    cases he : lookup ptr refs with
    | none => simp [he, OPTION_MAP] at h
    | some a =>
      cases a <;> simp only [he, OPTION_MAP, data_to_bvi_ref] at h
      all_goals try
        cases h
        exact ⟨_, _, _, rfl, by simp [data_to_bvi_v], hr⟩
      rename_i tag fin l c r
      split at h <;> try contradiction
      rename_i hn
      cases hc : bviSem.Aux.finaliseFuel fuel (data_to_bvi_v c) (fdomsub brefs ptr) with
      | none => simp [hc] at h
      | some p =>
        obtain ⟨c', rs⟩ := p
        rw [hc] at h
        cases h
        obtain ⟨y, t, z, hy, rfl, ht⟩ := ih c _ ts _ c' rs ⟨Aux.M17PartT.remove hr ptr, hc⟩
        simp only [if_pos hn, hy]
        refine ⟨_, _, _, rfl, ?_, ?_⟩
        · simp [data_to_bvi_v, APPEND, MAP]
        · exact Aux.M17PartT.update ht ptr (.MutBlock tag True l c r)

/- HOL4: ∀op t r z res s1.
    op ≠ Install ∧ op ≠ IntOp Greater ∧ op ≠ IntOp GreaterEq ∧ op ≠ WordOp (WordTest W8 (Compare Gt)) ∧
    op ≠ WordOp (WordTest W8 (Compare Geq)) ∧ op ≠ MemOp (CopyByte F) ∧ op ≠ ThunkOp ForceThunk ∧ state_rel r t ∧
    do_app op (MAP data_to_bvi_v z) r = Rval (res,s1) ⇒
    ∃s2 pres. do_app_aux op z t = Rval (pres,s2) ∧ res = data_to_bvi_v pres ∧ state_rel s1 s2 -/
theorem data_to_bvi_do_app {α β : Type} (op : closLang.op) (t : dataSem.state α β) (r : bviSem.state α β) (z : List dataSem.v) (res : bvlSem.v) (s1 : bviSem.state α β) :
    ¬op = Install ∧
        ¬op = IntOp closLang.Greater ∧
          ¬op = IntOp GreaterEq ∧
            ¬op = WordOp (WordTest W8 (Compare Gt)) ∧
              ¬op = WordOp (WordTest W8 (Compare Geq)) ∧
                ¬op = MemOp (CopyByte False) ∧
                  ¬op = ThunkOp ForceThunk ∧ state_rel r t ∧ bviSem.do_app op (MAP data_to_bvi_v z) r = Rval (res, s1) →
      ∃ s2 pres, do_app_aux op z t = Rval (pres, s2) ∧ res = data_to_bvi_v pres ∧ state_rel s1 s2 := by
  rintro ⟨hi, hg, he, ht, hl, hc, hf, hr, ha⟩
  letI : Aux.M17PartZ.Laws data_to_bvi_v := {
    num := by intro i; rw [data_to_bvi_v]
    word := by intro w; rw [data_to_bvi_v]
    code := by intro n; rw [data_to_bvi_v]
    ptr := by intro b p; rw [data_to_bvi_v]
    block := by intro ts n xs; simp [data_to_bvi_v, MAP]
    bool := by intro b; simp [dataSem.Boolv, bvlSem.Boolv, data_to_bvi_v, MAP]
    unit := by simp [dataSem.Unit, bvlSem.Unit, data_to_bvi_v, MAP]
    least := refs_rel_LEAST_eq
  }
  letI : Aux.M17PartZ.Facts data_to_bvi_v := {
    dest := data_to_bvi_v_Boolv_IMP
    append := by
      intro l vl v ts hv
      rw [data_to_bvi_v_list_to_v_APPEND l vl v ts hv, data_to_bvi_v_list_to_v_Nil]
    cmp := data_to_bvi_do_cmp.1
    build := by
      intro ps rs ds ts x rs' hrefs hb
      exact do_build_thm ps (fun _ => .Number 0) (fun _ => .Number 0) 0 ts rs ds x rs'
        ⟨hb, hrefs, by intro n; rw [data_to_bvi_v]⟩
    finish := by
      intro x rs ds ts v rs' hrefs hv
      exact data_to_bvi_finalise_cons x ds ts rs v rs' ⟨hrefs, hv⟩
  }
  exact Aux.M17PartZ.simulate (f := data_to_bvi_v) (r := r) (t := t)
    hr op hi hg he ht hl hc hf z res s1 ha

/- HOL4: ∀s s' safe peak ls smx.
    state_rel s s' ⇔
    state_rel s (s' with <|locals_size := ls; safe_for_space := safe; peak_heap_length := peak; stack_max := smx|>) -/
theorem state_rel_peak_safe {α β : Type} (s : bviSem.state α β) (s' : dataSem.state α β) (safe : Prop) (peak : Nat) (ls : Option Nat) (smx : Option Nat) :
    state_rel s s' =
      state_rel s { s' with locals_size := ls, stack_max := smx, safe_for_space := safe, peak_heap_length := peak } := by
  rfl

/- HOL4: ∀s t safe peak ls smx.
    jump_exc s = SOME t ⇒
    jump_exc (s with <|safe_for_space := safe; peak_heap_length := peak; locals_size := ls; stack_max := smx|>) =
    SOME (t with <|safe_for_space := safe; peak_heap_length := peak; stack_max := smx|>) -/
theorem jump_exc_peak_safe {α β : Type} (s : dataSem.state α β) (t : dataSem.state α β) (safe : Prop) (peak : Nat) (ls : Option Nat) (smx : Option Nat) :
    jump_exc s = some t →
      jump_exc { s with locals_size := ls, stack_max := smx, safe_for_space := safe, peak_heap_length := peak } =
        some { t with stack_max := smx, safe_for_space := safe, peak_heap_length := peak } := by
  intro h
  unfold jump_exc at h ⊢
  split at h <;> simp_all only [if_pos, if_neg] <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

/- HOL4: ∀s t safe peak ls sfs smx.
    jump_exc s = SOME t ⇒
    jump_exc
      (s with
       <|safe_for_space := safe; peak_heap_length := peak; locals_size := ls; stack_frame_sizes := sfs;
         stack_max := smx|>) =
    SOME (t with <|safe_for_space := safe; peak_heap_length := peak; stack_frame_sizes := sfs; stack_max := smx|>) -/
theorem jump_exc_sfs_lss_peak_safe {α β : Type} (s : dataSem.state α β) (t : dataSem.state α β) (safe : Prop) (peak : Nat) (ls : Option Nat) (sfs : spt Nat) (smx : Option Nat) :
    jump_exc s = some t →
      jump_exc
          { s with
            locals_size := ls, stack_max := smx, stack_frame_sizes := sfs, safe_for_space := safe,
            peak_heap_length := peak } =
        some { t with stack_max := smx, stack_frame_sizes := sfs, safe_for_space := safe, peak_heap_length := peak } := by
  intro h
  unfold jump_exc at h ⊢
  split at h <;> simp_all only [if_pos, if_neg] <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

/- HOL4: ∀s t ls. jump_exc s = SOME t ⇒ jump_exc (s with locals_size := ls) = SOME t -/
theorem jump_exc_lss {α β : Type} (s : dataSem.state α β) (t : dataSem.state α β) (ls : Option Nat) :
    jump_exc s = some t → jump_exc { s with locals_size := ls } = some t := by
  intro h
  unfold jump_exc at h ⊢
  split at h <;> simp_all only [if_pos, if_neg] <;> try contradiction

/- HOL4: state_rel s t ∧ dest_thunk (data_to_bvi_v z) s.refs = IsThunk ev v ⇒
  ∃v'. dest_thunk z t.refs = IsThunk ev v' ∧ data_to_bvi_v v' = v -/
theorem state_rel_dest_thunk {α β : Type} (s : bviSem.state α β) (t : dataSem.state α β) (z : dataSem.v) (ev : thunk_mode) (v : bvlSem.v) :
    state_rel s t ∧
        bviSem.dest_thunk (data_to_bvi_v z) (bviSem.recordtype.state.seldef.refs s) = bviSem.dest_thunk_ret.IsThunk ev v →
      ∃ v', dataSem.dest_thunk z (dataSem.state.refs t) = dataSem.dest_thunk_ret.IsThunk ev v' ∧ data_to_bvi_v v' = v := by
  rintro ⟨hs,h⟩
  have hr := hs.2.2.2.2.2.1
  cases z <;> simp only [data_to_bvi_v, bviSem.dest_thunk, hr, Aux.lookup_map] at h <;> try contradiction
  rename_i b n
  cases he : lookup n t.refs with
  | none => simp [he] at h
  | some a =>
    cases a <;> simp [he, data_to_bvi_ref] at h
    rename_i m w
    cases m <;> by_cases hb : b <;> simp [hb] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> exact ⟨w, by simp [dataSem.dest_thunk, he, hb], rfl⟩

/- HOL4: domain (list_insert xs t) = set xs ∪ domain t -/
theorem domain_list_insert2 (xs : List Nat) (t : spt Unit) :
    domain (list_insert xs t) = UNION (LIST_TO_SET xs) (domain t) := by
  funext k
  induction xs generalizing t with
  | nil => simp [list_insert, UNION, LIST_TO_SET]
  | cons x xs ih =>
    rw [list_insert, ih]
    simp only [UNION, LIST_TO_SET, List.mem_cons, Aux.domain_iff, Aux.lookup_insert]
    by_cases h : k = x <;> simp [h, or_comm, or_left_comm]

/- HOL4: domain (list_to_num_set xs) = set xs -/
theorem domain_list_to_num_set2 (xs : List Nat) : domain (list_to_num_set xs) = LIST_TO_SET xs := by
  funext k
  induction xs with
  | nil => simp [list_to_num_set, domain, EMPTY, LIST_TO_SET]
  | cons x xs ih =>
    rw [list_to_num_set, Aux.domain_iff, Aux.lookup_insert]
    by_cases h : k = x
    · simp [h, LIST_TO_SET]
    · simp [h, ← Aux.domain_iff, ih, LIST_TO_SET]

/- HOL4: list_insert xs (list_to_num_set (xs ++ ys ++ zs)) = list_to_num_set (xs ++ ys ++ zs) -/
theorem list_insert_list_to_num_set (xs : List Nat) (ys : List Nat) (zs : List Nat) :
    list_insert xs (list_to_num_set (APPEND (APPEND xs ys) zs)) = list_to_num_set (APPEND (APPEND xs ys) zs) := by
  suffices ∀ (l : List Nat) (t : spt Unit), (∀ x ∈ l, domain t x) → list_insert l t = t by
    apply this
    rw [domain_list_to_num_set2]
    simp [LIST_TO_SET, APPEND]
    grind
  intro l t
  induction l with
  | nil => intro; rfl
  | cons x xs ih =>
    intro h
    obtain ⟨u, hu⟩ := (Aux.domain_iff t x).mp (h x (by simp))
    rw [list_insert, Aux.M17PartT.insert_present x t hu]
    exact ih (fun k hk => h k (by simp [hk]))

/- HOL4: ∀i z r t x. state_rel r t ∧ do_app (FFI i) (MAP data_to_bvi_v z) r = Rerr (Rabort (Rffi_error x)) ⇒ do_app (FFI i) z t = Rerr (Rabort (Rffi_error x)) -/
theorem state_rel_do_app_FFI_err {β α : Type} (i : mlstring) (z : List dataSem.v) (r : bviSem.state α β) (t : dataSem.state α β) (x : final_event) :
    state_rel r t ∧ bviSem.do_app (FFI i) (MAP data_to_bvi_v z) r = Rerr (Rabort (Rffi_error x)) →
      dataSem.do_app (FFI i) z t = Rerr (Rabort (Rffi_error x)) := by
  rintro ⟨hs,h⟩
  have hr := hs.2.2.2.2.2.1
  have hf := hs.2.2.2.2.2.2.1
  simp only [bviSem.do_app, bviSem.do_app_aux, bvlSem.do_app, bviSem.bvi_to_bvl,
    show ¬FFI i = Install from by simp, if_neg, MAP] at h
  cases z with
  | nil => simp [bvlSem.do_app, bvlSem.Error] at h
  | cons a zs =>
    cases a <;> simp [data_to_bvi_v, bvlSem.Error] at h
    rename_i b p
    cases zs with
    | nil => simp [bvlSem.Error] at h
    | cons a zs =>
      cases a <;> simp [data_to_bvi_v, bvlSem.Error] at h
      rename_i c q
      cases zs <;> simp [bvlSem.Error] at h
      simp only [hr, Aux.lookup_map] at h
      cases hp : lookup p t.refs <;> simp [hp, bvlSem.Error] at h
      rename_i a
      cases a <;> simp [data_to_bvi_ref, bvlSem.Error] at h
      rename_i d conf
      cases hq : lookup q t.refs <;> simp [hq, bvlSem.Error] at h
      rename_i a
      cases a <;> simp [data_to_bvi_ref, bvlSem.Error] at h
      rename_i e ws
      simp only [hf] at h
      by_cases hd : d <;> by_cases he : e <;> simp [hd,he] at h <;> try contradiction
      simp [dataSem.do_app, dataSem.do_space, dataLang.op_space_reset, data_space.op_space_req,
        IN, LIST_TO_SET, dataSem.do_stack, dataSem.do_lim_safe, dataSem.do_app_aux, hp, hq, hd, he]
      grind (splits := 30) only

/- HOL4: ∀rets ret_vs env s'. LENGTH ret_vs = rets ⇒ evaluate ([Return (GENLIST Var rets)],ret_vs ++ env,s') = (Rerr (Rraise (Ret ret_vs)),s') -/
theorem evaluate_Return_GENLIST_Var {β α : Type} (rets : Nat) (ret_vs : List bvlSem.v) (env : List bvlSem.v) (s' : bviSem.state α β) :
    LENGTH ret_vs = rets →
      bviSem.evaluate ([Return (GENLIST Var rets)], APPEND ret_vs env, s') = (Rerr (Rraise (Ret ret_vs)), s') := by
  rintro rfl
  have h := bviProps.evaluate_genlist_vars 0 (ret_vs ++ env) ret_vs.length s' (by simp)
  simp at h
  rw [bviSem.evaluate.eq_def]
  simp [APPEND, LENGTH, h]

/- HOL4: ∀xs' env s1 res s2 t1 n corr tail live.
    evaluate (xs',env,s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
    var_corr env corr (map data_to_bvi_v t1.locals) ∧ (LENGTH xs' ≠ 1 ⇒ ¬tail) ∧
    (∀k. n ≤ k ⇒ lookup k t1.locals = NONE) ∧ state_rel s1 t1 ∧ EVERY (λn. lookup n t1.locals ≠ NONE) live ∧
    (isException res ⇒ jump_exc t1 ≠ NONE) ⇒
    ∃t2 prog pres vs next_var ls.
      compile n corr tail live xs' = (prog,vs,next_var) ∧ evaluate (prog,t1) = (pres,t2) ∧ state_rel s2 t2 ∧
      case pres of
        NONE =>
          ¬tail ∧ n ≤ next_var ∧ EVERY (λv. v < next_var) vs ∧ (∀k. next_var ≤ k ⇒ lookup k t2.locals = NONE) ∧
          var_corr env corr (map data_to_bvi_v t2.locals) ∧ (∀k x. lookup k t2.locals = SOME x ⇒ k < next_var) ∧
          (∀k x. lookup k t1.locals = SOME x ∧ (¬MEM k live ⇒ MEM k corr) ⇒ lookup k t2.locals = SOME x) ∧
          t1.stack = t2.stack ∧ t1.handler = t2.handler ∧ (jump_exc t1 ≠ NONE ⇒ jump_exc t2 ≠ NONE) ∧
          (case res of Rval xs => var_corr xs vs (map data_to_bvi_v t2.locals) | Rerr v3 => F)
      | SOME r =>
        (¬isReturn res ⇒ data_to_bvi_result r = res) ∧
        (isReturn res ⇒ ∃vs'. r = Rval vs' ∧ res = Rerr (Rraise (Ret (MAP data_to_bvi_v vs')))) ∧
        (isResult res ∨ isReturn res ⇒ t1.stack = t2.stack ∧ t1.handler = t2.handler) ∧ (isResult res ⇒ tail) ∧
        (isException res ⇒
         jump_exc (t2 with <|stack := t1.stack; handler := t1.handler|>) = SOME (t2 with locals_size := ls)) -/
theorem compile_correct {α β : Type} (xs' : List exp) (env : List bvlSem.v) (s1 : bviSem.state α β) (res : result (List bvlSem.v) exn_or_ret) (s2 : bviSem.state α β) (t1 : dataSem.state α β) (n : Nat) (corr : List Nat) (tail : Prop) (live : List Nat) :
    bviSem.evaluate (xs', env, s1) = (res, s2) ∧
        ¬res = Rerr (Rabort Rtype_error) ∧
          var_corr env corr (map data_to_bvi_v (dataSem.state.locals t1)) ∧
            (¬LENGTH xs' = 1 → ¬tail) ∧
              (∀ (k : Nat), n ≤ k → lookup k (dataSem.state.locals t1) = none) ∧
                state_rel s1 t1 ∧
                  EVERY (fun n => ¬lookup n (dataSem.state.locals t1) = none) live ∧
                    ((∃ v, res = Rerr (Rraise (Exn v))) → ¬jump_exc t1 = none) →
      ∃ t2 prog pres vs next_var ls,
        compile n corr tail live xs' = (prog, vs, next_var) ∧
          dataSem.evaluate (prog, t1) = (pres, t2) ∧
            state_rel s2 t2 ∧
              match pres with
              | none =>
                (¬tail ∧
                  n ≤ next_var ∧
                    EVERY (fun v => v < next_var) vs ∧
                      (∀ (k : Nat), next_var ≤ k → lookup k (dataSem.state.locals t2) = none) ∧
                        var_corr env corr (map data_to_bvi_v (dataSem.state.locals t2)) ∧
                          (∀ (k : Nat) (x : dataSem.v), lookup k (dataSem.state.locals t2) = some x → k < next_var) ∧
                            (∀ (k : Nat) (x : dataSem.v),
                                lookup k (dataSem.state.locals t1) = some x ∧
                                    (¬MEM k live → MEM k corr) →
                                  lookup k (dataSem.state.locals t2) = some x) ∧
                              dataSem.state.stack t1 = dataSem.state.stack t2 ∧
                                dataSem.state.handler t1 = dataSem.state.handler t2 ∧
                                  (¬jump_exc t1 = none → ¬jump_exc t2 = none) ∧
                                    match res with
                                    | .Rval xs => var_corr xs vs (map data_to_bvi_v (dataSem.state.locals t2))
                                    | .Rerr _ => False)
              | some r =>
                ((¬∃ vs, res = Rerr (Rraise (Ret vs))) → data_to_bvi_result r = res) ∧
                  ((∃ vs, res = Rerr (Rraise (Ret vs))) →
                      ∃ vs', r = Rval vs' ∧ res = Rerr (Rraise (Ret (MAP data_to_bvi_v vs')))) ∧
                    (((∃ v, res = Rval v) ∨ ∃ vs, res = Rerr (Rraise (Ret vs))) →
                        dataSem.state.stack t1 = dataSem.state.stack t2 ∧
                          dataSem.state.handler t1 = dataSem.state.handler t2) ∧
                      ((∃ v, res = Rval v) → tail) ∧
                        ((∃ v, res = Rerr (Rraise (Exn v))) →
                          jump_exc { t2 with stack := dataSem.state.stack t1, handler := dataSem.state.handler t1 } =
                            some { t2 with locals_size := ls }) := by
  rintro ⟨ev,nt,vc,ht,bd,rel,hl,he⟩
  let m : Aux.M17PartW.Model := ⟨data_to_bvi_v,data_to_bvi_ref⟩
  have laws : Aux.M17PartW.Laws m α β :=
    ⟨isBool_eq,state_rel_dest_thunk,find_code_lemma,optimise_correct,evaluate_Return_GENLIST_Var⟩
  have ops : Aux.M17PartW.Ops m α β := by
    refine ⟨?_,?_,?_,data_to_bvi_v_Unit,?_,v_to_words_eq,v_to_mlstring_eq,
      state_rel_do_app_FFI_err,data_to_bvi_do_app⟩
    · intro x i; cases x <;> simp [m,data_to_bvi_v]
    · intro x b i; cases x <;> simp [m,data_to_bvi_v]
    · intro i; simp [m,data_to_bvi_v]
    · intro x b ds; cases x <;> simp [m,data_to_bvi_ref]
  have ini : Aux.M17PartW.Init m s1 t1 n env corr live :=
    ⟨rel,bd,vc,Aux.M17PartW.every_iff.mp hl⟩
  have good : Aux.M17PartW.Good t1 res :=
    ⟨nt,fun h => Aux.M17PartW.ready_iff.mpr (he h)⟩
  obtain ⟨p,vs,k,hc⟩ := Aux.M17PartW.compiled n corr tail live xs'
  obtain ⟨u,hr,⟨ys,rfl,hnt,f,fr,c⟩|⟨d,f,done⟩⟩ :=
    Aux.M17PartW.simulate laws ops xs' env s1 ev ini ht good hc
  · refine ⟨u,p,none,vs,k,none,hc,f,hr,hnt,bvi_to_data.compile_LESS_EQ _ _ _ _ _ _ _ _ hc,
      compile_RANGE _ _ _ _ _ _ _ _ hc,fr.bound,(fr.next ini hr).vars,?_,
      Aux.M17PartW.preserve fr.keep,fr.same.1,fr.same.2,?_,c⟩
    · intro i v hv
      exact fr.bound.lt (by rw [hv]; simp)
    · exact fun h => Aux.M17PartW.ready_iff.mp (fr.same.ready (Aux.M17PartW.ready_iff.mpr h))
  · cases done with
    | value zs h hs =>
      refine ⟨u,p,_,vs,k,none,hc,f,hr,?_⟩
      simp [data_to_bvi_result,m,hs.1,hs.2,h]
    | ret zs hs =>
      refine ⟨u,p,_,vs,k,none,hc,f,hr,?_⟩
      simp [m,hs.1,hs.2]
    | exn v hj =>
      obtain ⟨ss,hj⟩ := hj.spec
      refine ⟨u,p,_,vs,k,ss,hc,f,hr,?_⟩
      simp [data_to_bvi_result,m,hj]
    | abort e =>
      refine ⟨u,p,_,vs,k,none,hc,f,hr,?_⟩
      simp [data_to_bvi_result]

/- HOL4: (evaluate ([exp],env,s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
   var_corr env (GENLIST I n) (map data_to_bvi_v t1.locals) ∧ (∀k. n ≤ k ⇒ lookup k t1.locals = NONE) ∧
   state_rel s1 t1 ∧ ∀v. res = Rerr (Rraise (Exn v)) ⇒ jump_exc t1 ≠ NONE) ∧ (∀vs. res ≠ Rerr (Rraise (Ret vs))) ⇒
  ∃t2 prog vs next_var r. evaluate (compile_exp n exp,t1) = (SOME r,t2) ∧ state_rel s2 t2 ∧ data_to_bvi_result r = res -/
theorem compile_exp_correct {α β γ δ ε : Type} [Nonempty γ] [Nonempty δ] [Nonempty ε] (exp : bvi.exp) (env : List bvlSem.v) (s1 : bviSem.state α β) (res : result (List bvlSem.v) exn_or_ret) (s2 : bviSem.state α β) (n : Nat) (t1 : dataSem.state α β) :
    ((bviSem.evaluate ([exp], env, s1) = (res, s2) ∧
          ¬res = Rerr (Rabort Rtype_error) ∧
            var_corr env (GENLIST I n) (map data_to_bvi_v (dataSem.state.locals t1)) ∧
              (∀ (k : Nat), n ≤ k → lookup k (dataSem.state.locals t1) = none) ∧
                state_rel s1 t1 ∧ ∀ (v : bvlSem.v), res = Rerr (Rraise (Exn v)) → ¬jump_exc t1 = none) ∧
        ∀ (vs : List bvlSem.v), ¬res = Rerr (Rraise (Ret vs))) →
      ∃ (t2 : dataSem.state α β),
        ∃ (prog : γ),
          ∃ (vs : δ),
            ∃ (next_var : ε),
              ∃ (r : result (List dataSem.v) dataSem.v),
                dataSem.evaluate (compile_exp n exp, t1) = (some r, t2) ∧ state_rel s2 t2 ∧ data_to_bvi_result r = res := by
  rintro ⟨⟨he, hty, hc, hn, hs, hj⟩, hret⟩
  have hnret : ¬∃ vs, res = Rerr (Rraise (Ret vs)) := by simpa using hret
  have h := compile_correct [exp] env s1 res s2 t1 n (GENLIST I n) True []
    ⟨he, hty, hc, by simp, hn, hs, by simp [EVERY], by simpa using hj⟩
  obtain ⟨t2, p, pres, vs, nv, ls, hp, heval, hrel, hout⟩ := h
  cases pres with
  | none => simp at hout
  | some r =>
    have hr := hout.1 hnret
    have hrty : ¬r = Rerr (Rabort Rtype_error) := by
      intro ht
      subst r
      exact hty hr.symm
    obtain ⟨safe, peak, smx, ls', ho⟩ := optimise_correct p t1 (by simp [heval, hrty])
    refine ⟨{t2 with locals_size := ls', stack_max := smx, safe_for_space := safe, peak_heap_length := peak},
        Classical.choice inferInstance, Classical.choice inferInstance,
        Classical.choice inferInstance, r, ?_, ?_, hr⟩
    · unfold compile_exp
      rw [show COUNT_LIST n = GENLIST I n from ?_, hp]
      simpa [heval, PAIR_MAP, I] using ho
      simp [Aux.COUNT_LIST_eq, Aux.GENLIST_eq, HOL.I]
      change List.range n = List.map id (List.range n)
      simp
    · exact (state_rel_peak_safe _ _ safe peak ls' smx).mp hrel

/- HOL4: state_rel s1 t1 ⇒ state_rel (dec_clock 1 s1) (dec_clock t1) -/
theorem state_rel_dec_clock {β α : Type} (s1 : bviSem.state α β) (t1 : dataSem.state α β) :
    state_rel s1 t1 → state_rel (bviSem.dec_clock 1 s1) (dataSem.dec_clock t1) := by
  intro h
  exact ⟨congrArg (· - 1) h.1, h.2⟩

/- HOL4: evaluate ([Call 0 (SOME start) [] NONE],[],s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) ∧ state_rel s1 t1 ∧
  isEmpty t1.locals ∧ (∀x. res = Rerr (Rraise x) ⇒ jump_exc t1 ≠ NONE) ⇒
  ∃r t2. evaluate (Call NONE (SOME start) [] NONE,t1) = (SOME r,t2) ∧ state_rel s2 t2 ∧ data_to_bvi_result r = res -/
theorem compile_part_evaluate {α β : Type} (start : Nat) (s1 : bviSem.state α β) (res : result (List bvlSem.v) exn_or_ret) (s2 : bviSem.state α β) (t1 : dataSem.state α β) :
    (bviSem.evaluate ([bvi.Call 0 (some start) [] none], [], s1) = (res, s2) ∧
        ¬res = Rerr (Rabort Rtype_error) ∧
          state_rel s1 t1 ∧
            dataSem.state.locals t1 = LN ∧ ∀ (x : exn_or_ret), res = Rerr (Rraise x) → ¬jump_exc t1 = none) →
      ∃ r t2,
        dataSem.evaluate (dataLang.Call none (some start) [] none, t1) = (some r, t2) ∧
          state_rel s2 t2 ∧ data_to_bvi_result r = res := by
  rintro ⟨he, ht, hs, hl, hx⟩
  have h := compile_correct [bvi.Call 0 (some start) [] none] [] s1 res s2 t1 0 [] True []
    ⟨he, ht, by simp [var_corr, LIST_REL], by simp,
      by simp [hl, sptree.lookup], hs, by simp [EVERY],
      by rintro ⟨v,hv⟩; exact hx _ hv⟩
  obtain ⟨t2, p, pres, vs, nv, ls, hp, hv, hs', hr⟩ := h
  simp [compile] at hp
  obtain ⟨rfl,rfl,rfl⟩ := hp
  cases pres with
  | none => simp at hr
  | some r =>
    have hnret : ¬∃ vs, res = Rerr (Rraise (Ret vs)) := by
      rintro ⟨vs,hv⟩
      rw [bviSem.evaluate.eq_def] at he
      simp only [bviSem.evaluate, LENGTH, List.length_nil, Nat.not_lt_zero,
        Nat.sub_zero, bviSem.fix_clock] at he
      repeat' first | (simp_all [bviSem.evaluate]; done) | (split at he <;> simp_all [bviSem.evaluate])
      grind (splits := 30) only
    exact ⟨r, t2, by simpa [dataSem.evaluate, dataSem.fix_clock, dataSem.get_vars,
      dataLang.mk_ticks, FUNPOW, MIN] using hv, hs', hr.1 hnret⟩

/- HOL4: ∀prog. MAP FST (compile_prog prog) = MAP FST prog -/
theorem MAP_FST_compile_prog {α : Type} (prog : List (Nat × Nat × exp × α)) :
    MAP Prod.fst (compile_prog prog) = MAP Prod.fst prog := by
  simp [compile_prog, MAP, Function.comp_def, compile_part]

/- HOL4: evaluate
    ([Call 0 (SOME start) [] NONE],[],
     initial_state ffi0 (fromAList prog) co (λcfg prog. cc cfg (compile_prog prog)) pe aw k) = (r,s) ∧
  r ≠ Rerr (Rabort Rtype_error) ∧ (∀x. r ≠ Rerr (Rraise x)) ⇒
  ∃r2 s2.
    evaluate
      (Call NONE (SOME start) [] NONE,
       initial_state ffi0 (fromAList (compile_prog prog)) ((I ## compile_prog) ∘ co) cc pe aw T lims ss k) =
    (SOME r2,s2) ∧ state_rel s s2 ∧ data_to_bvi_result r2 = r -/
theorem compile_prog_evaluate {α β : Type} [Nonempty α] [Nonempty β] (start : Nat) (ffi0 : ffi_state β) (prog : List (Nat × Nat × exp × metadata)) (co : Nat → α × List (Nat × Nat × exp × metadata)) (cc : α → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × α)) (pe : Nat → Nat → Prop) (aw : arch_width) (k : Nat) (r : result (List bvlSem.v) exn_or_ret) (s : bviSem.state α β) (lims : limits) (ss : spt Nat) :
    (bviSem.evaluate
            ([bvi.Call 0 (some start) [] none], [],
              bviSem.initial_state ffi0 (fromAList prog) co (fun cfg prog => cc cfg (compile_prog prog)) pe aw k) =
          (r, s) ∧
        ¬r = Rerr (Rabort Rtype_error) ∧ ∀ (x : exn_or_ret), ¬r = Rerr (Rraise x)) →
      ∃ r2 s2,
        dataSem.evaluate
              (dataLang.Call none (some start) [] none,
                dataSem.initial_state ffi0 (fromAList (compile_prog prog)) (PAIR_MAP I compile_prog ∘ co) cc pe aw True
                  lims ss k) =
            (some r2, s2) ∧
          state_rel s s2 ∧ data_to_bvi_result r2 = r := by
  rintro ⟨he, ht, hx⟩
  apply compile_part_evaluate start _ r s _ ⟨he, ht, ?_, rfl, fun x h => (hx x h).elim⟩
  unfold state_rel bviSem.initial_state dataSem.initial_state
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
  · refine ⟨Aux.M17PartT.wf_alist _, Aux.M17PartT.wf_alist _, ?_, ?_⟩
    · change domain (fromAList prog) = domain (fromAList (compile_prog prog))
      funext k
      simp only [Aux.domain_iff, Aux.lookup_fromAList]
      rw [Aux.M17PartT.alookup_compile]
      cases ALOOKUP prog k <;> simp [OPTION_MAP]
    · change ∀ n x argc md, lookup n (fromAList prog) = some (argc,x,md) →
        lookup n (fromAList (compile_prog prog)) = some (argc,compile_exp argc x,md)
      intro n x argc md hx
      simp only [Aux.lookup_fromAList] at hx ⊢
      rw [Aux.M17PartT.alookup_compile, hx]
      rfl
  · intro n
    simp [FLOOKUP, FEMPTY, Aux.lookup_map, sptree.lookup]

/- HOL4: FST (compile_part a) = FST a -/
theorem FST_compile_part {α : Type} (a : Nat × Nat × exp × α) : Prod.fst (compile_part a) = Prod.fst a := by
  rfl

/- HOL4: semantics ffi0 (fromAList prog) co (λcfg prog. cc cfg (compile_prog prog)) pe aw start ≠ Fail ⇒
  semantics ffi0 (fromAList (compile_prog prog)) ((I ## compile_prog) ∘ co) cc pe aw lim ss start =
  semantics ffi0 (fromAList prog) co (λcfg prog. cc cfg (compile_prog prog)) pe aw start -/
theorem compile_prog_semantics {α ffi : Type} [Nonempty α] [Nonempty ffi] (ffi0 : ffi_state ffi) (prog : List (Nat × Nat × exp × metadata)) (co : Nat → α × List (Nat × Nat × exp × metadata)) (cc : α → List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × α)) (pe : Nat → Nat → Prop) (aw : arch_width) (start : Nat) (lim : limits) (ss : spt Nat) :
    ¬bviSem.semantics ffi0 (fromAList prog) co (fun cfg prog => cc cfg (compile_prog prog)) pe aw start = Fail →
      dataSem.semantics ffi0 (fromAList (compile_prog prog)) (PAIR_MAP I compile_prog ∘ co) cc pe aw lim ss start =
        bviSem.semantics ffi0 (fromAList prog) co (fun cfg prog => cc cfg (compile_prog prog)) pe aw start := by
  intro hn
  let bs (k : Nat) := bviSem.evaluate ([bvi.Call 0 (some start) [] none], [],
    bviSem.initial_state ffi0 (fromAList prog) co (fun cfg prog => cc cfg (compile_prog prog)) pe aw k)
  let ds (k : Nat) := dataSem.evaluate (dataLang.Call none (some start) [] none,
    dataSem.initial_state ffi0 (fromAList (compile_prog prog)) (PAIR_MAP I compile_prog ∘ co) cc pe aw True lim ss k)
  have hnf : ¬∃ k e, (bs k).1 = Rerr e ∧ e ≠ Rabort semanticPrimitives.Rtimeout_error ∧
      ∀ f, e ≠ Rabort (Rffi_error f) := by
    intro h
    apply hn
    unfold bviSem.semantics
    exact if_pos h
  have hgood k : (bs k).1 ≠ Rerr (Rabort Rtype_error) ∧
      ∀ v, (bs k).1 ≠ Rerr (Rraise v) := by
    refine ⟨?_, ?_⟩
    · intro he
      apply hnf
      exact ⟨k, Rabort Rtype_error, he, by simp, by simp⟩
    · intro v he
      apply hnf
      exact ⟨k, Rraise v, he, by simp, by simp⟩
  have hs k : (∃ r, (ds k).1 = some r ∧ data_to_bvi_result r = (bs k).1) ∧
      (ds k).2.ffi = (bs k).2.ffi := by
    obtain ⟨r, s, he, hr, hv⟩ := compile_prog_evaluate start ffi0 prog co cc pe aw k (bs k).1 (bs k).2 lim ss
      ⟨(Prod.eta _).symm, (hgood k).1, (hgood k).2⟩
    change ds k = (some r,s) at he
    rw [he]
    exact ⟨⟨r,rfl,hv⟩, hr.2.2.2.2.2.2.1.symm⟩
  have hd : ¬∃ k, match (ds k).1 with
      | none => True
      | some v => match v with
        | Rval _ => False
        | Rerr e => e ≠ Rabort semanticPrimitives.Rtimeout_error ∧
            ∀ f, e ≠ Rabort (Rffi_error f) := by
    rintro ⟨k,hk⟩
    obtain ⟨r,he,hr⟩ := (hs k).1
    rw [he] at hk
    cases r with
    | Rval vs => exact hk
    | Rerr e =>
      cases e with
      | Rabort a =>
        apply hnf
        refine ⟨k, Rabort a, hr.symm, ?_⟩
        simp only at hk
        constructor
        · intro he
          cases he
          exact hk.1 rfl
        · intro f he
          cases he
          exact hk.2 f rfl
      | Rraise v => exact (hgood k).2 _ hr.symm
  unfold bviSem.semantics dataSem.semantics
  change (if _ then Fail else _) = (if _ then Fail else _)
  rw [if_neg hnf]
  have hd' : ¬∃ k,
      match Prod.fst (dataSem.evaluate (dataLang.Call none (some start) [] none,
          dataSem.initial_state ffi0 (fromAList (compile_prog prog)) (PAIR_MAP I compile_prog ∘ co)
            cc pe aw True lim ss k)) with
      | none => True
      | some v1 => match v1 with
        | Rval _ => False
        | Rerr e => ¬e = Rabort semanticPrimitives.Rtimeout_error ∧
          ∀ f, ¬e = Rabort (Rffi_error f) := hd
  split
  · rename_i hf
    exact (hd' hf).elim
  generalize hcd : option_some (α := behaviour) _ = dout
  generalize hcb : option_some (α := behaviour) _ = bout
  have hchoices : dout = bout := by
    rw [← hcd, ← hcb]
    congr 1
    funext res
    apply propext
    constructor
    · rintro ⟨k,s,r,out,he,ho,hres⟩
      change ds k = (some r,s) at he
      refine ⟨k, (bs k).2, (bs k).1, out, (Prod.eta _).symm, ?_, ?_⟩
      · obtain ⟨r',her,hrr⟩ := (hs k).1
        have heq : r' = r := by simpa [he] using her.symm
        subst r'
        rw [← hrr]
        cases r with
        | Rval _ => exact ho
        | Rerr e => cases e with
          | Rraise _ => exact ho.elim
          | Rabort a => cases a <;> exact ho
      · have ht := (hs k).2
        rw [he] at ht
        change s.ffi = (bs k).2.ffi at ht
        rw [← ht]
        exact hres
    · rintro ⟨k,s,r,out,he,ho,hres⟩
      change bs k = (r,s) at he
      obtain ⟨r',her,hrr⟩ := (hs k).1
      refine ⟨k, (ds k).2, r', out, ?_, ?_, ?_⟩
      · exact Prod.ext her rfl
      · rw [he] at hrr
        change data_to_bvi_result r' = r at hrr
        rw [← hrr] at ho
        cases r' with
        | Rval _ => exact ho
        | Rerr e => cases e with
          | Rraise _ => exact ho.elim
          | Rabort a => cases a <;> exact ho
      · have ht := (hs k).2
        rw [he] at ht
        change (ds k).2.ffi = s.ffi at ht
        rw [ht]
        exact hres
  cases hchoices
  cases dout with
  | some b => rfl
  | none =>
    have htr : (fun k => llist.fromList (ds k).2.ffi.io_events) =
        (fun k => llist.fromList (bs k).2.ffi.io_events) := by
      funext k
      rw [(hs k).2]
    exact congrArg (fun f => behaviour.Diverge (build_lprefix_lub (IMAGE f UNIV))) htr

/- HOL4: ∀a b c d e. get_code_labels (iAssign a b c d e) = assign_get_code_label b -/
theorem get_code_labels_iAssign (a : Nat) (b : op) (c : List Nat) (d : List Nat) (e : List Nat) :
    dataProps.get_code_labels (iAssign a b c d e) = assign_get_code_label b := by
  unfold iAssign
  dsimp only
  repeat' first | split | subst b
  all_goals simp [dataProps.get_code_labels, assign_get_code_label, UNION, EMPTY]
  funext k
  exact false_or _

/- HOL4: ∀a b c d e. get_code_labels (FST (compile a b c d e)) ⊆ BIGUNION (set (MAP get_code_labels e)) -/
theorem get_code_labels_compile (a : Nat) (b : List Nat) (c : Prop) (d : List Nat) (e : List exp) :
    SUBSET (dataProps.get_code_labels (Prod.fst (compile a b c d e)))
      (BIGUNION (LIST_TO_SET (MAP bviProps.get_code_labels e))) := by
  rw [Aux.M17PartT.labels_list]
  exact Aux.M17PartT.compile_labels get_code_labels_iAssign a b c d e

/- HOL4: ∀p. good_code_labels p elabs ⇒ good_code_labels (compile_prog p) elabs -/
theorem compile_prog_good_code_labels {α : Type} (elabs : Nat → Prop) (p : List (Nat × Nat × exp × α)) :
    bviProps.good_code_labels p elabs → dataProps.good_code_labels (compile_prog p) elabs := by
  intro h k hk
  obtain ⟨labels, hq, hl⟩ := hk
  change labels ∈ List.map _ (compile_prog p) at hq
  simp only [compile_prog, MAP, List.map_map] at hq
  obtain ⟨q, hmem, heq⟩ : ∃ q ∈ p,
      dataProps.get_code_labels (compile_part q).2.2.1 = labels := List.mem_map.mp hq
  subst labels
  rcases q with ⟨name, argc, body, md⟩
  change dataProps.get_code_labels (compile_exp argc body) k at hl
  have ht := Aux.M17PartT.optimise_labels (compile argc (COUNT_LIST argc) True [] [body]).1 k hl
  have hh := get_code_labels_compile argc (COUNT_LIST argc) True [] [body] k ht
  simp only [BIGUNION, LIST_TO_SET, MAP, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_left] at hh
  have hx := h k ⟨(name,argc,body,md), hmem, hh⟩
  rcases hx with hx | hx
  · left
    rw [MAP_FST_compile_prog]
    obtain ⟨q,hq,rfl⟩ := hx
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  · exact Or.inr hx

end bvi_to_dataProof
