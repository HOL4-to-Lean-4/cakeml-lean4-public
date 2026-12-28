import CakeML.Prelude.M19Library
import CakeML.Aux.M19PartD.Thunk
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_thunkProof
open HOL
open ast (AllocThunk UpdateThunk thunk_mode thunk_op)
open backendProps (option_le)
open bvlSem (ref)
open closLang (ThunkOp op)
open dataLang (op_requires_names)
open dataSem (bad_thunk_update consume_space cut_state_opt do_app do_lim_safe do_stack get_vars set_var v)
open data_to_word (None assign config gc_kind)
open data_to_word_gcProof (state_rel)
open data_to_word_memoryProof (memory_rel)
open ffi (ffi_state)
open semanticPrimitives (Rabort Rerr Rtype_error Rval abort error_result)
open sptree (domain insert)
open stackLang (store_name)
open wordLang (prog)
open wordSem (NotEnoughSpace evaluate word_loc)

/- HOL4: memory_rel c be ts x.refs x.space t.store t.memory t.mdomain (x1::x2::xs) ⇒
  memory_rel c be ts x.refs x.space t.store t.memory t.mdomain (x2::x1::xs) -/
theorem reorder_2_lemma {α β γ δ ε : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] (c : config) (be : Prop) (ts : Nat) (x : dataSem.state β γ) (t : wordSem.state α δ ε) (x1 : v × word_loc α) (x2 : v × word_loc α) (xs : List (v × word_loc α)) :
    memory_rel c be ts (dataSem.state.refs x) (dataSem.state.space x) (wordSem.state.store t) (wordSem.state.memory t)
        (wordSem.state.mdomain t) (x1 :: x2 :: xs) →
      memory_rel c be ts (dataSem.state.refs x) (dataSem.state.space x) (wordSem.state.store t) (wordSem.state.memory t)
        (wordSem.state.mdomain t) (x2 :: x1 :: xs) := by
  exact data_to_word_memoryProof.memory_rel_swap c be ts x.refs x.space t.store t.memory t.mdomain x1 x2 xs

/- HOL4: do_app (ThunkOp (AllocThunk m)) [v] x =
  case consume_space (1 + 1) x of
    NONE => Rerr (Rabort Rtype_error)
  | SOME s1 =>
    if bad_thunk_update m v s1.refs then Rerr (Rabort Rtype_error)
    else
      Rval
        (RefPtr F (LEAST ptr. ptr ∉ domain s1.refs),
         s1 with
         <|refs := insert (LEAST ptr. ptr ∉ domain s1.refs) (Thunk m v) s1.refs;
           [removed]        
             (do_stack (ThunkOp (AllocThunk m)) [v] (do_lim_safe s1 (ThunkOp (AllocThunk m)) [v])).safe_for_space;
           stack_max := (do_stack (ThunkOp (AllocThunk m)) [v] (do_lim_safe s1 (ThunkOp (AllocThunk m)) [v])).stack_max|>) -/
theorem do_app_AllocThunk {α β : Type} [Nonempty α] [Nonempty β] (m : thunk_mode) (v : dataSem.v) (x : dataSem.state α β) :
    do_app (ThunkOp (AllocThunk m)) [v] x =
      match consume_space (1 + 1) x with
      | none => Rerr (Rabort Rtype_error)
      | some s1 =>
        if bad_thunk_update m v (dataSem.state.refs s1) then Rerr (Rabort Rtype_error)
        else
          Rval
            (dataSem.v.RefPtr False (LEAST fun ptr => ¬IN ptr (domain (dataSem.state.refs s1))),
              { s1 with
                stack_max :=
                  dataSem.state.stack_max
                    (do_stack (ThunkOp (AllocThunk m)) [v] (do_lim_safe s1 (ThunkOp (AllocThunk m)) [v])),
                refs :=
                  sptree.insert (LEAST fun ptr => ¬IN ptr (domain (dataSem.state.refs s1))) (bvlSem.Thunk m v)
                    (dataSem.state.refs s1),
                safe_for_space :=
                  dataSem.state.safe_for_space
                    (do_stack (ThunkOp (AllocThunk m)) [v] (do_lim_safe s1 (ThunkOp (AllocThunk m)) [v])) }) := by
  rw [do_app, if_neg (by simp), if_neg (by simp [IN, LIST_TO_SET])]
  have e : dataSem.do_space (ThunkOp (AllocThunk m)) [v] x = consume_space (1 + 1) x := by
    simp [dataSem.do_space, dataLang.op_space_reset, data_space.op_space_req, LENGTH]
  rw [e]
  cases consume_space (1+1) x with
  | none => rfl
  | some s => rfl

/- HOL4: (∃ev. op = ThunkOp (AllocThunk ev)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_AllocThunk {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ ev, op = ThunkOp (AllocThunk ev)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨ev,rfl⟩ ⟨hr,hn,hc,hv,_,ha⟩
  simp [op_requires_names, dataLang.op_space_reset] at hn
  subst names_opt
  cases Option.some.inj hc
  have hv1 : ∃ y, vals = [y] := by
    rw [do_app, if_neg (by simp), if_neg (by simp [IN, LIST_TO_SET])] at ha
    split at ha
    · contradiction
    match vals with
    | [y] => exact ⟨y,rfl⟩
    | [] | _::_::_ => contradiction
  obtain ⟨y,rfl⟩ := hv1
  obtain ⟨a,rfl⟩ := data_to_word_assign_commonProof.get_vars_SING _ _ _ hv
  rw [do_app_AllocThunk, consume_space] at ha
  split at ha
  · contradiction
  rename_i s1 hcons
  split at hcons
  · contradiction
  rename_i hsp
  cases Option.some.inj hcons
  split at ha
  · contradiction
  rename_i hbad
  injection ha with e
  obtain ⟨hval,hst⟩ := Prod.mk.inj e
  subst v s2
  obtain ⟨ws,hws,len⟩ := data_to_word_gcProof.state_rel_get_vars_IMP _ _ _ _ _ _ _ _ hr hv
  obtain ⟨w,rfl⟩ : ∃ w, ws = [w] := by
    match ws with
    | [w] => exact ⟨w,rfl⟩
    | [] | _::_::_ => simp [LENGTH] at len
  have hw := data_to_word_assign_commonProof.get_vars_1_imp _ _ _ hws
  have hm := data_to_word_gcProof.memory_rel_get_vars_IMP_lemma c t.be (THE s.tstamps)
    s.refs s.space t.store t.memory t.mdomain s.locals t
    ((data_to_word_gcProof.the_global s.global, FAPPLY t.store stackLang.Globals) ::
      data_to_word_gcProof.flat s.stack t.stack) _ _ _ ⟨Aux.M19PartD.mem hr,hv,hws⟩
  simp only [APPEND, ZIP, List.cons_append, List.nil_append] at hm
  let tag := match ev with | .Evaluated => 14 | .NotEvaluated => 6
  obtain ⟨hd,hh⟩ := Aux.M19PartD.header hr tag (by unfold tag; split <;> omega)
  have fresh := data_to_word_assign_commonProof.LEAST_NOTIN_spt_DOMAIN s.refs
  have hb : ev = ast.Evaluated → dataSem.dest_thunk y s.refs = dataSem.dest_thunk_ret.NotThunk :=
    fun he => Classical.byContradiction (fun hn => hbad ⟨he,hn⟩)
  obtain ⟨eoh,curr,trig,m,he,ht,hc,hstore,hmem⟩ :=
    data_to_word_memoryProof.memory_rel_AllocThunk (β := α) c _ _ _ _ _ _ _ y w
      (Aux.M19PartD.roots s t) ev hd _ ⟨hm,by cases ev <;> exact hh,fresh,hb,
        Nat.le_of_not_lt hsp,hr.2.2.2.2.2.2.2.1⟩
  have harch := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  obtain ⟨ls,hl,hev⟩ := Aux.M19PartD.alloc_run ev a dest n l hd w eoh curr trig m harch
    hr.2.2.2.2.2.2.2.2.1 (by cases ev <;> exact hh) hw he ht hc hstore
  refine ⟨none,_,hev,by simp,fun _ => ⟨?_,rfl⟩⟩
  let op := ThunkOp (AllocThunk ev)
  let z := do_stack op [y] (do_lim_safe {s with space := s.space - 2} op [y])
  exact Aux.M19PartD.result_rel hr dest _ _ _ _ z.stack_max z.safe_for_space ls _ m hl
    (by intro k h1 h2; simp [FLOOKUP,FUPDATE,h1,h2]) (Aux.M19PartD.stack_le _ _) hmem

/- HOL4: (∃ev. op = ThunkOp (UpdateThunk ev)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_UpdateThunk {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ ev, op = ThunkOp (UpdateThunk ev)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨ev,rfl⟩ ⟨hr,hn,hc,hv,_,ha⟩
  simp [op_requires_names, dataLang.op_space_reset] at hn
  subst names_opt
  cases Option.some.inj hc
  obtain ⟨ptr,y,old,rfl,hp,hb,rfl,rfl⟩ := Aux.M19PartD.update_args ha
  obtain ⟨a,b,u,w,rfl,hu,hw,hm⟩ := Aux.M19PartD.two hr hv
  have hm' := reorder_2_lemma c t.be (THE s.tstamps) s t _ _ _ hm
  obtain ⟨ls,m,ht,he,hmem⟩ :=
    Aux.M19PartD.update_run hr ev a b dest l ptr y old u w hu hw hp hb hm'
  have h0 := data_to_word_memoryProof.memory_rel_tl _ _ _ _ _ _ _ _ _ _
    (data_to_word_memoryProof.memory_rel_tl _ _ _ _ _ _ _ _ _ _ hmem)
  have h1 := data_to_word_memoryProof.memory_rel_Unit _ _ _ _ _ _ _ _ _ ⟨h0,hr.2.2.2.2.2.2.2.1⟩
  let op := ThunkOp (UpdateThunk ev)
  let vs := [dataSem.v.RefPtr False ptr,y]
  let z := do_stack op vs (do_lim_safe s op vs)
  refine ⟨none,_,he,by simp,fun _ => ⟨?_,rfl⟩⟩
  exact Aux.M19PartD.result_rel hr dest dataSem.Unit (wordSem.Word (n2w 0))
    (insert ptr (bvlSem.Thunk ev y) s.refs) s.space z.stack_max z.safe_for_space ls t.store m
    ht (fun _ _ _ => rfl) (Aux.M19PartD.stack_le _ _) h1

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  exact fun h d => d.elim h.1 h.2

/- HOL4: (∃ev. op = ThunkOp (AllocThunk ev)) ∨ (∃ev. op = ThunkOp (UpdateThunk ev)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    ((∃ ev, op = ThunkOp (AllocThunk ev)) ∨ ∃ ev, op = ThunkOp (UpdateThunk ev)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  intro h
  exact h.elim (assign_AllocThunk op c l1 l2 s t locs names_opt x args vals v s2 n l dest)
    (assign_UpdateThunk op c l1 l2 s t locs names_opt x args vals v s2 n l dest)

/- HOL4: (∃th. op = ThunkOp th) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_ThunkOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ th, op = ThunkOp th) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨th, rfl⟩
  cases th with
  | AllocThunk m => exact assign_AllocThunk _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨m, rfl⟩
  | UpdateThunk m => exact assign_UpdateThunk _ c l1 l2 s t locs names_opt x args vals v s2 n l dest ⟨m, rfl⟩
  | ForceThunk =>
    rintro ⟨_, _, _, _, _, h⟩
    rw [do_app, if_neg (by simp), if_neg (by simp [IN, LIST_TO_SET])] at h
    split at h
    · contradiction
    cases vals <;> contradiction

end data_to_word_assign_thunkProof
