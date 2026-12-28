import CakeML.Prelude.M19Library
import CakeML.Aux.M19PartD.InstallRun
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMiscProofDefs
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
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.StackLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_miscProof
open HOL
open backendProps (option_le)
open backend_common (bytes_to_mlstring metadata)
open bvlSem (ref)
open closLang (FFI Install Label op)
open dataLang (op_requires_names)
open dataSem (allowed_op cut_state_opt do_app set_var v v_to_words)
open data_to_word (BignumHalt InstallData_code InstallData_location Install_code Install_location None adjust_var assign compile_part config gc_kind)
open data_to_word_gcProof (adjust_set join_env ptr_eq_link state_rel)
open data_to_word_memoryProof (memory_rel)
open ffi (ffi_state final_event)
open misc (fromList2 good_dimindex read_bytearray)
open mlstring (mlstring)
open semanticPrimitives (Rabort Rerr Rffi_error Rval abort error_result)
open sptree (inter lookup toAList)
open stackLang (BitmapBuffer CodeBuffer store_name)
open wordSem (Error FinalFFI NotEnoughSpace Word bad_fun_return buffer evaluate get_var upper_w2w word_loc)

/- HOL4: memory_rel c be ts refs sp st m dm (join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) ∧
  get_vars n ll = SOME x ∧ get_vars (MAP adjust_var n) t = SOME w ⇒
  memory_rel c be ts refs sp st m dm (ZIP (x,w) ++ join_env ll (toAList (inter t.locals (adjust_set ll))) ++ envs) -/
theorem memory_rel_lookup_var_IMP {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (ll : spt v) (t : wordSem.state α γ ffi) (envs : List (v × word_loc α)) (n : List Nat) (x : List v) (w : List (word_loc α)) :
    memory_rel c be ts refs sp st m dm
          (APPEND (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll)))) envs) ∧
        dataSem.get_vars n ll = some x ∧ wordSem.get_vars (MAP adjust_var n) t = some w →
      memory_rel c be ts refs sp st m dm
        (APPEND (APPEND (ZIP (x, w)) (join_env ll (toAList (inter (wordSem.state.locals t) (adjust_set ll))))) envs) := by
  exact data_to_word_gcProof.memory_rel_get_vars_IMP_lemma c be ts refs sp st m dm ll t envs n x w

/- HOL4: ∀ls len a. len = LENGTH ls ∧ (∀i. i < len ⇒ g (a + n2w i) = SOME ls❲i❳) ⇒ read_bytearray a len g = SOME ls -/
theorem IMP_read_bytearray_GENLIST {α β : Type} [Nonempty α] [Nonempty β] (g : word β → Option α) (ls : List α) (len : Nat) (a : word β) :
    (len = LENGTH ls ∧ ∀ (i : Nat), i < len → g (word_add a (n2w i)) = some (EL i ls)) → read_bytearray a len g = some ls := by
  exact Aux.M19PartD.read_all g ls len a

/- HOL4: bytes_to_mlstring bs1 = bytes_to_mlstring bs2 ⇔ bs1 = bs2 -/
theorem bytes_to_mlstring_11 (bs1 : List (word (Fin 8))) (bs2 : List (word (Fin 8))) :
    (bytes_to_mlstring bs1 = bytes_to_mlstring bs2) = (bs1 = bs2) := by
  apply propext
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  have e := congrArg (List.map (fun c => (n2w (ORD c) : word8))) (mlstring.mlstring.implode.inj h)
  simpa [MAP, List.map_map, Function.comp_def, misc.n2w_ORD_CHR_w2n_simp] using e

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ get_var reg t = SOME (Word w) ⇒
  ∃r. evaluate (BignumHalt reg,t) = (if w ' 0 then (SOME NotEnoughSpace,r) else (NONE,t)) ∧ r.ffi = s.ffi ∧
      t.ffi = s.ffi -/
theorem evaluate_BignumHalt {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state α β) (t : wordSem.state γ α β) (locs : List (Nat × Nat)) (reg : Nat) (w : word γ) :
    state_rel c l1 l2 s t none locs ∧ get_var reg t = some (Word w) →
      ∃ r,
        (evaluate (BignumHalt reg, t) = if fcp_index w 0 then (some NotEnoughSpace, r) else (none, t)) ∧
          wordSem.state.ffi r = dataSem.state.ffi s ∧ wordSem.state.ffi t = dataSem.state.ffi s := by
  intro h
  obtain ⟨r, he, hr, ht, _⟩ :=
    data_to_word_assign_commonProof.evaluate_BignumHalt2 c l1 l2 s t locs reg w h
  exact ⟨r, he, hr, ht⟩

/- HOL4: ∀ns ns'. MAP Word64 ns = MAP Word64 ns' ⇔ ns = ns' -/
theorem MAP_Word64_11 (ns : List (word (Fin 64))) (ns' : List (word (Fin 64))) :
    (MAP v.Word64 ns = MAP v.Word64 ns') = (ns = ns') := by
  induction ns generalizing ns' <;> cases ns' <;> simp_all [MAP]

/- HOL4: ∀t c hv2 v1 q2 a1 a2 ret_val s1 vars sp refs ts.
    memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((hv2,a2)::vars) ∧
    (∃md. lookup InstallData_location t.code = SOME (4,InstallData_code c,md)) ∧
    (∃md. lookup Install_location t.code = SOME (3,Install_code c,md)) ∧ v_to_words hv2 = SOME q2 ∧
    LENGTH q2 ≤ t.data_buffer.space_left ∧ LENGTH q2 < t.clock ∧ get_var 0 t = SOME ret_val ∧
    get_var 2 t = SOME (Word (t.data_buffer.position + bytes_in_word * n2w (LENGTH t.data_buffer.buffer))) ∧
    get_var 4 t = SOME a2 ∧ get_var 6 t = SOME a1 ∧ good_dimindex (:α) ⇒
    ∃smx lsz.
      evaluate (InstallData_code c,t) =
      case
        evaluate
          (Install_code c,
           t with
           <|locals :=
               fromList2
                 [ret_val;
                  Word
                    (t.data_buffer.position + bytes_in_word * n2w (LENGTH t.data_buffer.buffer) +
                     bytes_in_word * n2w (LENGTH q2)); a1]; clock := t.clock − LENGTH q2 − 1;
             data_buffer :=
               t.data_buffer with
               <|buffer := t.data_buffer.buffer ++ MAP w2w_upper q2;
                 space_left := t.data_buffer.space_left − LENGTH q2|>; locals_size := lsz; stack_max := smx|>)
      of
        (res,s) => if bad_fun_return res then (SOME Error,s) else (res,s) -/
theorem InstallData_code_thm {α β γ δ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ffi] (t : wordSem.state α γ ffi) (c : config) (hv2 : v) (v1 : β) (q2 : List (word (Fin 64))) (a1 : word_loc α) (a2 : word_loc α) (ret_val : word_loc α) (s1 : δ) (vars : List (v × word_loc α)) (sp : Nat) (refs : spt (ref v)) (ts : Nat) :
    memory_rel c (wordSem.state.be t) ts refs sp (wordSem.state.store t) (wordSem.state.memory t)
          (wordSem.state.mdomain t) ((hv2, a2) :: vars) ∧
        (∃ md, lookup InstallData_location (wordSem.state.code t) = some (4, InstallData_code c, md)) ∧
          (∃ md, lookup Install_location (wordSem.state.code t) = some (3, Install_code c, md)) ∧
            v_to_words hv2 = some q2 ∧
              LENGTH q2 ≤ buffer.space_left (wordSem.state.data_buffer t) ∧
                LENGTH q2 < wordSem.state.clock t ∧
                  get_var 0 t = some ret_val ∧
                    get_var 2 t =
                        some
                          (Word
                            (word_add (buffer.position (wordSem.state.data_buffer t))
                              (word_mul bytes_in_word (n2w (LENGTH (buffer.buffer (wordSem.state.data_buffer t))))))) ∧
                      get_var 4 t = some a2 ∧ get_var 6 t = some a1 ∧ good_dimindex α →
      ∃ smx lsz,
        evaluate (InstallData_code c, t) =
          match
            evaluate
              (Install_code c,
                { t with
                  locals :=
                    fromList2
                      [ret_val,
                        Word
                          (word_add
                            (word_add (buffer.position (wordSem.state.data_buffer t))
                              (word_mul bytes_in_word (n2w (LENGTH (buffer.buffer (wordSem.state.data_buffer t))))))
                            (word_mul bytes_in_word (n2w (LENGTH q2)))),
                        a1],
                  locals_size := lsz, stack_max := smx,
                  data_buffer :=
                    { wordSem.state.data_buffer t with
                      buffer := APPEND (buffer.buffer (wordSem.state.data_buffer t)) (MAP w2w_upper q2),
                      space_left := buffer.space_left (wordSem.state.data_buffer t) - LENGTH q2 },
                  clock := wordSem.state.clock t - LENGTH q2 - 1 }) with
          | (res, s) => if bad_fun_return res then (some Error, s) else (res, s) := by
  rintro ⟨hm,⟨md,hcode⟩,⟨md',hc⟩,hv,hs,ht,h0,h2,h4,h6,hd⟩
  have hl : dataSem.v_to_list hv2 = some (MAP dataSem.v.Word64 q2) :=
    Aux.M19PartD.option_spec (P := fun ns => dataSem.v_to_list hv2 = some (MAP dataSem.v.Word64 ns)) hv
  obtain ⟨sm,sz,e⟩ := Aux.M19PartD.data_loop hm hcode hc hl hs ht h0 h2 h4 h6 hd
  refine ⟨sm,sz,?_⟩
  unfold Aux.M19PartD.ready at e
  rw [Aux.M19PartD.bump] at e
  rw [e]
  unfold Aux.M19PartD.checked Aux.M19PartD.advance Aux.M19PartD.pos
  generalize evaluate (Install_code c, _) = r
  cases r
  rfl

/- HOL4: ∀z1. good_dimindex (:α) ⇒ MAP w2w_upper (MAP upper_w2w z1) = z1 -/
theorem w2w_upper_upper_w2w {α : Type} [Nonempty α] (z1 : List (word α)) :
    good_dimindex α → MAP w2w_upper (MAP upper_w2w z1) = z1 := by
  intro hd
  have inv (w : word α) : w2w_upper (upper_w2w w) = w := by
    apply BitVec.eq_of_toNat_eq
    have hw := w.isLt
    rcases hd with h | h <;> simp only [h] at hw <;>
      simp [w2w_upper, upper_w2w, h, word_extract, word_bits, BITS, w2w,
        n2w, w2n, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Aux.dimindex_64] <;> omega
  simp [MAP, List.map_map, Function.comp_def, inv]

/- HOL4: ∀full_list. MAP FST (MAP (compile_part c) full_list) = MAP FST full_list -/
theorem MAP_FST_MAP_compile_part {α : Type} [Nonempty α] (c : config) (full_list : List (Nat × Nat × dataLang.prog × α)) :
    MAP Prod.fst (MAP (fun x => compile_part c x) full_list) = MAP Prod.fst full_list := by
  induction full_list with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x.1) ih

/- HOL4: (memory_rel c be ts refs sp st⟨BitmapBuffer ↦ x⟩ m dm vars ⇔ memory_rel c be ts refs sp st m dm vars) ∧
  (memory_rel c be ts refs sp st⟨CodeBuffer ↦ x⟩ m dm vars ⇔ memory_rel c be ts refs sp st m dm vars) -/
theorem memory_rel_ignore_buffers {α : Type} [Nonempty α] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (st : fmap store_name (word_loc α)) (x : word_loc α) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) :
    memory_rel c be ts refs sp (FUPDATE st (BitmapBuffer, x)) m dm vars = memory_rel c be ts refs sp st m dm vars ∧
      memory_rel c be ts refs sp (FUPDATE st (CodeBuffer, x)) m dm vars = memory_rel c be ts refs sp st m dm vars := by
  simp [memory_rel, data_to_word_memoryProof.heap_in_memory_store, FDOM, FLOOKUP, FUPDATE, IN]

/- HOL4: compile_part c (a1,a2) = (n,x) ⇒ n = a1 -/
theorem compile_part_loc_IMP {α : Type} [Nonempty α] (c : config) (a1 : Nat) (a2 : Nat × dataLang.prog × α) (n : Nat) (x : Nat × wordLang.prog × α) :
    compile_part c (a1, a2) = (n, x) → n = a1 := by
  intro h
  exact (congrArg Prod.fst h).symm

/- HOL4: do_app op xs s = Rval (r,s1) ∧ s1.safe_for_space ⇒ allowed_op op (LENGTH xs) -/
theorem do_app_safe_for_space_allowed_op {α β : Type} [Nonempty α] [Nonempty β] (op : closLang.op) (xs : List v) (s : dataSem.state α β) (r : v) (s1 : dataSem.state α β) :
    do_app op xs s = Rval (r, s1) ∧ dataSem.state.safe_for_space s1 → allowed_op op (LENGTH xs) := by
  rintro ⟨h, hs⟩
  constructor
  · rintro rfl
    rw [do_app, if_pos rfl] at h
    generalize ({s with stack_max := none, stack_frame_sizes := HOL.LN} : dataSem.state α β) = u at h
    unfold dataSem.do_install at h
    repeat' first | contradiction | split at h
    all_goals try dsimp only at h
    all_goals try split at h
    all_goals first | contradiction | (cases h; exact hs)
  · intro t i he
    subst op
    rw [do_app, if_neg (by simp)] at h
    split at h
    · contradiction
    split at h
    · contradiction
    have hsafe := data_to_word_assign_commonProof.do_app_aux_safe_for_space_mono _ _ _ _ _ ⟨h, hs⟩
    have hn : ¬ allowed_op (closLang.MemOp (closLang.MutCons t i)) (LENGTH xs) :=
      fun hh => hh.2 t i rfl
    simpa [dataSem.do_stack, dataSem.stack_consumed, hn, OPTION_MAP2, OPTION_MAP] using hsafe.2

/- HOL4: op = Install ⇒
  state_rel c l1 l2 s t NONE locs ∧ ptr_eq_link c s t ∧ (op_requires_names op ⇎ names_opt = NONE) ∧
  cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧
  do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE ∧ ptr_eq_link c s2 r) -/
theorem assign_Install {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = Install →
      state_rel c l1 l2 s t none locs ∧
          ptr_eq_link c s t ∧
            ¬op_requires_names op = (names_opt = none) ∧
              cut_state_opt names_opt s = some x ∧
                dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                  wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace →
                state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none ∧ ptr_eq_link c s2 r) := by
  rintro rfl ⟨hr,hlink,hn,hc,hv,ht,ha⟩
  simp [op_requires_names] at hn
  obtain ⟨ns,rfl⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨env,_,he,_,_,_,hx,hy⟩ :=
    data_to_word_assign_commonProof.state_rel_cut_state_opt_SOME c l1 l2 s t locs args vals ns x
      ⟨hr,hv,hc⟩
  obtain ⟨a,b,hab,rfl⟩ := data_to_word_gcProof.cut_env_IMP_cut_envs _ _ _ he
  obtain ⟨u,y,str,ws,cfg,k,rest,ps,rfl,hstr,hwords,ho,hcomp,rfl,rfl⟩ :=
    Aux.M19PartD.install_args ha
  obtain ⟨flag,p,bs,rfl,href,rfl⟩ := Aux.M19PartD.get_string hstr
  have ex := data_to_word_assign_commonProof.cut_state_opt_SOME_eq _ _ _ hc
  have href' : lookup p s.refs = some (bvlSem.ByteArray True bs) := by rw [ex] at href; exact href
  have hp : ptr_eq_link c x t := by rw [ex]; exact hlink
  obtain ⟨hw1,hw2⟩ := Aux.M19PartD.compile_ok hx bytes_to_mlstring_11 w2w_upper_upper_w2w ho hcomp
  let wp := (compile_part c (k,rest)).2
  change t.compile_oracle 0 = (cfg,(k,wp)::ps.map (compile_part c)) at hw1
  rcases Aux.M19PartD.install_eval dest n l hr ht hv href' hwords hab hw1 hw2 with
    h | ⟨hb,hd,hev⟩
  · obtain ⟨r,her,hf⟩ := h
    exact ⟨_,r,her,fun _ => ⟨hf,by simp [Aux.M19PartD.data_new,option_le],fun _ => id⟩,
      fun heq => (heq rfl).elim⟩
  · have post := Aux.M19PartD.install_post hy hp hb hd ((k,rest)::ps)
      (congrArg Prod.snd ho) dest k bs ws rfl rfl
    exact ⟨none,_,hev,by simp,fun _ => ⟨post.1,rfl,post.2⟩⟩

/- HOL4: (∃lab. op = Label lab) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_Label {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ lab, op = Label lab) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨lab, rfl⟩ ⟨hr, hn, hc, _, _, ha⟩
  simp [op_requires_names, dataLang.op_space_reset] at hn
  subst names_opt
  cases Option.some.inj hc
  rw [do_app, if_neg (by simp), if_neg (by simp [IN, LIST_TO_SET])] at ha
  have he : dataSem.do_space (Label lab) vals s = some s := by
    simp [dataSem.do_space, dataLang.op_space_reset, data_space.op_space_req]
  rw [he] at ha
  cases vals with
  | cons => contradiction
  | nil =>
    let u := dataSem.do_stack (Label lab) [] (dataSem.do_lim_safe s (Label lab) [])
    change (if IN lab (sptree.domain s.code) then Rval (dataSem.v.CodePtr lab, u)
      else Rerr (Rabort semanticPrimitives.Rtype_error)) = _ at ha
    split at ha <;> try contradiction
    rename_i hd
    injection ha with eq
    obtain ⟨hv, hs⟩ := Prod.mk.inj eq
    subst v s2
    have hd' : sptree.domain t.code lab := by
      rw [hr.2.2.2.2.2.1.1]
      exact Or.inl hd
    refine ⟨none, wordSem.set_var (adjust_var dest) (wordSem.Loc lab 0) t, ?_,
      by simp, fun _ => ⟨?_, rfl⟩⟩
    · change evaluate (.LocValue (adjust_var dest) lab, t) = _
      rw [evaluate, if_pos hd']
    · exact Aux.M19PartD.result_rel hr dest (.CodePtr lab) (.Loc lab 0) s.refs s.space
        u.stack_max u.safe_for_space t.locals t.store t.memory (Aux.M19PartD.temps_refl _)
        (fun _ _ _ => rfl) (Aux.M19PartD.stack_le s.stack_max _)
        (data_to_word_memoryProof.memory_rel_CodePtr _ _ _ _ _ _ _ _ _ lab (Aux.M19PartD.mem hr))

/- HOL4: (∃n. op = FFI n) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FFI {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ n, op = FFI n) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨i,rfl⟩ ⟨hr,hn,hc,hv,_,ha⟩
  simp [op_requires_names, dataLang.op_space_reset] at hn
  obtain ⟨ns,rfl⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨env,_,he,_,_,_,hx,_⟩ :=
    data_to_word_assign_commonProof.state_rel_cut_state_opt_SOME c l1 l2 s t locs args vals ns x
      ⟨hr,hv,hc⟩
  obtain ⟨bl,bl',q,p,bs,cs,rfl,hq,hp,ha'⟩ := Aux.M19PartD.ffi_args ha (by simp)
  have hrefs : x.refs = s.refs := by
    rw [data_to_word_assign_commonProof.cut_state_opt_SOME_eq _ _ _ hc]
  rw [hrefs] at hq hp
  rw [← hx.1] at ha'
  have run := Aux.M19PartD.ffi_exec i n l dest hr hv he hq hp
  cases e : _root_.ffi.call_FFI t.ffi (_root_.ffi.ffiname.ExtCall i) bs cs <;> rw [e] at ha' run <;>
    try contradiction
  dsimp only at ha'
  injection ha' with h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  subst v s2
  obtain ⟨ls,fp,m,hl,hev,hm⟩ := run
  refine ⟨none,_,hev,by simp,fun _ => ⟨?_,rfl⟩⟩
  rw [hrefs]
  exact Aux.M19PartD.ffi_post hr hc he _ _ fp m ls dest i _ hl hm

/- HOL4: state_rel c l1 l2 s t NONE locs ∧ (op_requires_names (FFI i) ⇎ names_opt = NONE) ∧
  cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧
  do_app (FFI i) vals x = Rerr (Rabort (Rffi_error f)) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest (FFI i) args names_opt),t) = (q,r) ∧ option_le r.stack_max s.stack_max ∧
    q ≠ SOME NotEnoughSpace ∧ r.ffi = t.ffi ∧ q = SOME (FinalFFI f) -/
theorem assign_FFI_final {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (i : mlstring) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (f : final_event) (n : Nat) (l : Nat) (dest : Nat) :
    state_rel c l1 l2 s t none locs ∧
        ¬op_requires_names (FFI i) = (names_opt = none) ∧
          cut_state_opt names_opt s = some x ∧
            dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
              wordSem.state.termdep t > 1 ∧ do_app (FFI i) vals x = Rerr (Rabort (Rffi_error f)) →
      ∃ q r,
        evaluate (Prod.fst (assign c n l dest (FFI i) args names_opt), t) = (q, r) ∧
          option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s) ∧
            ¬q = some NotEnoughSpace ∧ wordSem.state.ffi r = wordSem.state.ffi t ∧ q = some (FinalFFI f) := by
  rintro ⟨hr,hn,hc,hv,_,ha⟩
  simp [op_requires_names, dataLang.op_space_reset] at hn
  obtain ⟨ns,rfl⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨env,_,he,_,_,_,hx,_⟩ :=
    data_to_word_assign_commonProof.state_rel_cut_state_opt_SOME c l1 l2 s t locs args vals ns x
      ⟨hr,hv,hc⟩
  obtain ⟨bl,bl',q,p,bs,cs,rfl,hq,hp,ha'⟩ := Aux.M19PartD.ffi_args ha (by simp)
  have hrefs : x.refs = s.refs := by
    rw [data_to_word_assign_commonProof.cut_state_opt_SOME_eq _ _ _ hc]
  rw [hrefs] at hq hp
  rw [← hx.1] at ha'
  have run := Aux.M19PartD.ffi_exec i n l dest hr hv he hq hp
  cases e : _root_.ffi.call_FFI t.ffi (_root_.ffi.ffiname.ExtCall i) bs cs <;> rw [e] at ha' run <;>
    try contradiction
  dsimp only at ha'
  cases ha'
  exact ⟨_,_,run,by simpa [wordSem.flush_state] using hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,by simp,
    by simp [wordSem.flush_state],rfl⟩

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  exact fun h d => d.elim h.1 h.2

/- HOL4: (∃n. op = FFI n) ∨ (∃lab. op = Label lab) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    ((∃ n, op = FFI n) ∨ ∃ lab, op = Label lab) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  intro h
  exact h.elim (assign_FFI op c l1 l2 s t locs names_opt x args vals v s2 n l dest)
    (assign_Label op c l1 l2 s t locs names_opt x args vals v s2 n l dest)

/- HOL4: (∃lab. op = Label lab) ∨ (∃n. op = FFI n) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_LabelFFI {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    ((∃ lab, op = Label lab) ∨ ∃ n, op = FFI n) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              dataSem.get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (set_var dest v s2) r none locs ∧ q = none) := by
  intro h
  exact imp_assign op c l1 l2 s t locs names_opt x args vals v s2 n l dest h.symm

end data_to_word_assign_miscProof
