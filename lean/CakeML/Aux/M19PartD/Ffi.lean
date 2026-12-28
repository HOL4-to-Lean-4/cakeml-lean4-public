import CakeML.Aux.M19PartD.Thunk

noncomputable section
open Classical HOL
open data_to_word (config adjust_var)
open data_to_word_gcProof data_to_word_memoryProof
open data_to_word_assign_commonProof
open dataSem (v)
open wordSem (word_loc Word)
open backendProps (option_le)
open sptree (lookup insert)
namespace Aux.M19PartD

variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {l1 l2 : Nat} {s : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)}

open asm (arch_width_bits arch_shift arch_bytes)
open wordSem (evaluate word_exp get_var set_var)
open data_to_word (real_addr shift_length adjust_sets)
open mlstring (mlstring mlit)
open ffi (ffi_state call_FFI ExtCall FFI_return FFI_final)
open closLang (FFI)
open semanticPrimitives (Rval Rerr Rabort Rffi_error)

theorem read_all {α β : Type} [Nonempty α] [Nonempty β] (g : word β → Option α) (ls : List α) (len : Nat) (a : word β) :
    (len = LENGTH ls ∧ ∀ (i : Nat), i < len → g (word_add a (n2w i)) = some (EL i ls)) → misc.read_bytearray a len g = some ls := by
  rintro ⟨rfl, h⟩
  induction ls generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have h0 := h 0 (by simp [LENGTH])
    simp [word_add, n2w, EL, HD] at h0
    have ht := ih (a + 1) (by
      intro i hi
      have e := h (i + 1) (by simpa [LENGTH] using hi)
      change g (a + n2w (i+1)) = some (EL i bs) at e
      rw [Nat.add_comm i, ← Aux.n2w_add'] at e
      exact e)
    simp only [LENGTH, List.length_cons, misc.read_bytearray, h0] at *
    rw [ht]

def offset (c : config) (a : Nat) : wordLang.exp :=
  .Op .Add [real_addr c (adjust_var a), .Const (Int.ofNat (arch_bytes c.arch_width))]

def count (c : config) (a : Nat) : wordLang.exp :=
  .Op .Sub [wordLang.ShiftN .Lsr (.Load (real_addr c (adjust_var a)))
    (arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width),
    .Const (Int.ofNat (arch_bytes c.arch_width))]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem shift_r {e : wordLang.exp} {a : word α} {n : Nat}
    (he : word_exp t e = some (Word a)) (hn : n < dimindex α) :
    word_exp t (wordLang.ShiftN .Lsr e n) = some (Word (word_lsr a n)) := by
  have h : w2n (n2w (α := α) n) = n :=
    Nat.mod_eq_of_lt (Nat.lt_trans hn (Nat.lt_two_pow_self))
  rw [wordLang.ShiftN,word_exp,he,iconst]
  simp [wordSem.word_sh,h,Nat.not_le.mpr hn]

def shiftCount (c : config) (e : wordLang.exp) :=
  wordLang.ShiftN .Lsr (.Load e) (arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size)
def subBytes (c : config) (i : Nat) : wordLang.exp :=
  .Op .Sub [.Var i,.Const (Int.ofNat (arch_bytes c.arch_width))]

theorem byte_view {a p : Nat} {bl fl : Prop} {bs : List word8} {w : word_loc α}
    {xs : List (v × word_loc α)}
    (hr : state_rel c l1 l2 s t none locs)
    (hw : get_var (adjust_var a) t = some w)
    (hl : lookup p s.refs = some (bvlSem.ByteArray fl bs))
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((.RefPtr bl p,w) :: xs)) :
    ∃ pw x, w = Word pw ∧ get_real_simple_addr c t.store pw = some x ∧
      get_real_addr c t.store pw = some x ∧ bs.length < dimword α ∧
      (∃ raw : word α,
        (∀ (u : wordSem.state α γ ffi) i, t.memory = u.memory → t.mdomain = u.mdomain →
          get_var i u = some (Word x) → word_exp u (shiftCount c (.Var i)) = some (Word raw)) ∧
        (∀ (u : wordSem.state α γ ffi) i, get_var i u = some (Word raw) →
          word_exp u (subBytes c i) = some (Word (n2w bs.length)))) ∧
      (∀ ls, temps t.locals ls →
        word_exp {t with locals := ls} (offset c a) = some (Word (word_add x bytes_in_word)) ∧
        word_exp {t with locals := ls} (count c a) = some (Word (n2w bs.length))) ∧
      misc.read_bytearray (word_add x bytes_in_word) (w2n (n2w (α := α) bs.length))
        (wordSem.mem_load_byte_aux t.memory t.mdomain t.be) = some bs := by
  have hd := hr.2.2.2.2.2.2.2.1
  have hsh := hr.2.2.2.2.2.2.2.2.1
  have ha := memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  change arch_width_bits c.arch_width = dimindex α at ha
  obtain ⟨pw,x,y,_,rfl,_,_,_,_,_,hs,hx,hy,hdom,rd,_,len⟩ :=
    memory_rel_ByteArray_IMP (β := Unit) _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hl,hd⟩
  have hlen : bs.length < 2 ^ dimindex α ∧
      word_lsr y (arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width) =
        n2w (bs.length + arch_bytes c.arch_width) := by
    change (if dimindex α = 32 then
      bs.length + 4 < 2^(dimindex α - 5) ∧ word_lsr y (dimindex α - c.len_size - 2) = n2w (bs.length+4)
      else bs.length + 8 < 2^(dimindex α - 5) ∧ word_lsr y (dimindex α - c.len_size - 3) = n2w (bs.length+8)) at len
    rw [ha]
    cases e : c.arch_width <;> rw [e] at ha <;> simp [arch_width_bits] at ha <;>
      simp only [← ha, if_true, arch_shift, arch_bytes, show ¬(64 = (32 : Nat)) by decide, if_false] at len ⊢ <;>
      exact ⟨by omega,len.2⟩
  have hn : arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width < dimindex α := by
    rw [ha]
    have hp : 0 < arch_shift c.arch_width := by cases c.arch_width <;> decide
    unfold misc.good_dimindex at hd
    omega
  have ar (m n : Nat) : word_sub (n2w (α := α) (m+n)) (n2w n) = n2w m := by
    unfold word_sub n2w
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  refine ⟨_,_,rfl,hs,hx,hlen.1,⟨n2w (bs.length + arch_bytes c.arch_width),?_,?_⟩,?_,
    read_all _ _ _ _ ⟨Nat.mod_eq_of_lt hlen.1,?_⟩⟩
  · intro u i hm' hd' hi
    have hload : wordSem.mem_load x u = some (Word y) := by
      rw [wordSem.mem_load,← hm',← hd',if_pos (show t.mdomain _ from hdom),hy]
    have he : word_exp u (.Load (.Var i)) = some (Word y) := by
      rw [word_exp,var_exp hi]; exact hload
    rw [shiftCount,show arch_width_bits c.arch_width - arch_shift c.arch_width - c.len_size =
        arch_width_bits c.arch_width - c.len_size - arch_shift c.arch_width by omega,shift_r he hn,hlen.2]
  · intro u i hi
    rw [subBytes,sub (var_exp hi) (iconst u _),ar]
  · intro ls ht
    let u := {t with locals := ls}
    have hu : get_var (adjust_var a) u = some (Word pw) := (ht.2.1 _).trans hw
    have he := get_real_addr_lemma _ _ _ _ _ ⟨hsh,hd,ha,hu,hx⟩
    have hc := iconst u (arch_bytes c.arch_width)
    constructor
    · have e := plus he hc
      rw [show (n2w (arch_bytes c.arch_width) : word α) = bytes_in_word from arch_bytes_word c ha] at e
      exact e
    · have he' : word_exp u (.Load (real_addr c (adjust_var a))) = some (Word y) := by
        rw [word_exp,he]
        exact (show wordSem.mem_load x t = _ by simp [wordSem.mem_load,show t.mdomain x from hdom,hy])
      have e := sub (shift_r he' hn) hc
      rw [hlen.2] at e
      rw [ar] at e
      exact e
  · simpa only [w2n,n2w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hlen.1,LENGTH] using rd

def invoke (i : mlstring) (ns : spt Unit) (d : Nat) (e1 e3 e5 e7 : wordLang.exp) :=
  data_to_word.list_Seq [.Assign 1 e1, .Assign 3 e3, .Assign 5 e5, .Assign 7 e7,
    .FFI i 1 3 5 7 (adjust_sets ns), .Assign (adjust_var d) data_to_word.Unit]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem invoke_run {ns : spt Unit} {env : spt (word_loc α)}
    (i : mlstring) (d : Nat) {e1 e3 e5 e7 : wordLang.exp} {x y z w : word α}
    {bs cs : List word8}
    (hc : wordSem.cut_env (adjust_sets ns) t.locals = some env)
    (h1 : ∀ ls, temps t.locals ls → word_exp {t with locals := ls} e1 = some (Word x))
    (h3 : ∀ ls, temps t.locals ls → word_exp {t with locals := ls} e3 = some (Word y))
    (h5 : ∀ ls, temps t.locals ls → word_exp {t with locals := ls} e5 = some (Word z))
    (h7 : ∀ ls, temps t.locals ls → word_exp {t with locals := ls} e7 = some (Word w))
    (hb : misc.read_bytearray x (w2n y) (wordSem.mem_load_byte_aux t.memory t.mdomain t.be) = some bs)
    (hd : misc.read_bytearray z (w2n w) (wordSem.mem_load_byte_aux t.memory t.mdomain t.be) = some cs) :
    evaluate (invoke i ns d e1 e3 e5 e7,t) =
      match call_FFI t.ffi (ExtCall i) bs cs with
      | FFI_final f => (some (.FinalFFI f),wordSem.flush_state True t)
      | FFI_return st ws => (none,set_var (adjust_var d) (Word (n2w 0))
          {t with memory := wordSem.write_bytearray z ws t.memory t.mdomain t.be,
                  locals := env, fp_regs := FEMPTY, ffi := st}) := by
  let t1 := set_var 1 (Word x) t
  let t3 := set_var 3 (Word y) t1
  let t5 := set_var 5 (Word z) t3
  let t7 := set_var 7 (Word w) t5
  have ht1 : temps t.locals t1.locals := temps_add (temps_refl _) 1 _ (by simp [ODD])
  have ht3 : temps t.locals t3.locals := temps_add ht1 3 _ (by simp [ODD])
  have ht5 : temps t.locals t5.locals := temps_add ht3 5 _ (by simp [ODD])
  have he1 : word_exp t e1 = _ := h1 _ (temps_refl _)
  have he3 : word_exp t1 e3 = _ := h3 _ ht1
  have he5 : word_exp t3 e5 = _ := h5 _ ht3
  have he7 : word_exp t5 e7 = _ := h7 _ ht5
  have hcut : wordSem.cut_env (adjust_sets ns) t7.locals = some env := by
    simp only [t7,t5,t3,t1,set_var]
    rw [cut_env_adjust_sets_insert_ODD 7 _ _ _ (by simp [ODD]),
        cut_env_adjust_sets_insert_ODD 5 _ _ _ (by simp [ODD]),
        cut_env_adjust_sets_insert_ODD 3 _ _ _ (by simp [ODD]),
        cut_env_adjust_sets_insert_ODD 1 _ _ _ (by simp [ODD]),hc]
  have hv : get_var 3 t7 = some (Word y) ∧ get_var 1 t7 = some (Word x) ∧
      get_var 7 t7 = some (Word w) ∧ get_var 5 t7 = some (Word z) := by
    simp [t7,t5,t3,t1,set_var,get_var,Aux.lookup_insert]
  have hf : evaluate (.FFI i 1 3 5 7 (adjust_sets ns),t7) =
      match call_FFI t.ffi (ExtCall i) bs cs with
      | FFI_final f => (some (.FinalFFI f),wordSem.flush_state True t)
      | FFI_return st ws => (none,{t with memory := wordSem.write_bytearray z ws t.memory t.mdomain t.be,
                                          locals := env, fp_regs := FEMPTY, ffi := st}) := by
    rw [evaluate,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]
    simp only [hcut]
    change misc.read_bytearray x (w2n y) (wordSem.mem_load_byte_aux t7.memory t7.mdomain t7.be) = _ at hb
    change misc.read_bytearray z (w2n w) (wordSem.mem_load_byte_aux t7.memory t7.mdomain t7.be) = _ at hd
    rw [hb,hd]
    dsimp only [t7,t5,t3,t1,set_var]
    cases call_FFI t.ffi (ExtCall i) bs cs <;> simp [wordSem.flush_state]
  simp only [invoke,data_to_word.list_Seq]
  rw [seq _ (asgn 1 he1) rfl rfl,seq _ (asgn 3 he3) rfl rfl,seq _ (asgn 5 he5) rfl rfl,
      seq _ (asgn 7 he7) rfl rfl]
  cases h : call_FFI t.ffi (ExtCall i) bs cs with
  | FFI_return st ws =>
    rw [h] at hf
    rw [seq _ hf rfl rfl]
    exact asgn _ (iconst _ 0)
  | FFI_final f =>
    rw [h] at hf
    rw [evaluate,hf]
    simp [wordSem.fix_clock,wordSem.flush_state,t5,t3,t1,set_var]

def runs (c : config) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi)
    (env : spt (word_loc α)) (p d : Nat) (pr : wordLang.prog) : _root_.ffi.ffi_result ffi → Prop
  | FFI_final f => evaluate (pr,t) = (some (.FinalFFI f),wordSem.flush_state True t)
  | FFI_return st ws => ∃ ls fp m, (ls = env ∨ ls = t.locals) ∧
      evaluate (pr,t) = (none,set_var (adjust_var d) (Word (n2w 0))
        {t with locals := ls, fp_regs := fp, memory := m, ffi := st}) ∧
      memory_rel c t.be (THE s.tstamps) (insert p (bvlSem.ByteArray False ws) s.refs)
        s.space t.store m t.mdomain (roots s t)

omit [Nonempty ffi] in
theorem call_len {st st' : ffi_state ffi} {i : mlstring} {bs cs ws : List word8}
    (h : call_FFI st (ExtCall i) bs cs = FFI_return st' ws) : ws.length = cs.length := by
  unfold call_FFI at h
  repeat' first | contradiction | split at h
  all_goals cases h; first | rfl | assumption

theorem ffi_exec {ns : spt Unit} {env : spt (word_loc α)} {args : List Nat}
    (i : mlstring) (n l d : Nat) {p q : Nat} {bl bl' : Prop} {bs cs : List word8}
    (hr : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_vars args s.locals = some [.RefPtr bl q,.RefPtr bl' p])
    (hc : wordSem.cut_env (adjust_sets ns) t.locals = some env)
    (hq : lookup q s.refs = some (bvlSem.ByteArray True bs))
    (hp : lookup p s.refs = some (bvlSem.ByteArray False cs)) :
    runs c s t env p d (data_to_word.assign c n l d (FFI i) args (some ns)).1
      (call_FFI t.ffi (ExtCall i) bs cs) := by
  obtain ⟨a,b,u,w,rfl,hu,hw,hm⟩ := two hr hv
  obtain ⟨pw,x,rfl,_,_,_,_,h1,rd1⟩ := byte_view hr hu hq hm
  have hm' := memory_rel_tl _ _ _ _ _ _ _ _ _ _ hm
  obtain ⟨pw',z,rfl,hs,_,_,_,h2,rd2⟩ := byte_view hr hw hp hm'
  change runs c s t env p d (data_to_word.assign_FFI i c n l d (some ns) a b).1 _
  by_cases hi : i = mlit ""
  · subst i
    have empty (xs : List word8) : call_FFI t.ffi (ExtCall (mlit "")) bs xs = FFI_return t.ffi xs := by
      rw [call_FFI,if_neg (by exact fun h => h rfl)]
    rw [empty,runs,lookup_IMP_insert_EQ _ _ _ hp]
    by_cases hskip : ¬c.call_empty_ffi
    · refine ⟨_,t.fp_regs,_,Or.inr rfl,?_,mem hr⟩
      rw [data_to_word.assign_FFI,if_pos ⟨hskip,rfl⟩]
      exact asgn _ (iconst _ 0)
    · refine ⟨_,FEMPTY,_,Or.inl rfl,?_,mem hr⟩
      have hz (ls) (_ : temps t.locals ls) :
          word_exp {t with locals := ls} (.Const 0) = some (Word (n2w 0)) := iconst _ 0
      have hrd : misc.read_bytearray (n2w (α := α) 0) (w2n (n2w (α := α) 0))
          (wordSem.mem_load_byte_aux t.memory t.mdomain t.be) = some [] := by
        simp [w2n,n2w,misc.read_bytearray]
      have e := invoke_run (mlit "") d hc (fun ls ht => (h1 ls ht).1) (fun ls ht => (h1 ls ht).2)
        hz hz rd1 hrd
      rw [empty] at e
      simp only [data_to_word.assign_FFI, hskip, false_and, if_false, if_true]
      exact e
  · have e := invoke_run i d hc (fun ls ht => (h1 ls ht).1) (fun ls ht => (h1 ls ht).2)
      (fun ls ht => (h2 ls ht).1) (fun ls ht => (h2 ls ht).2) rd1 rd2
    simp only [data_to_word.assign_FFI,hi,and_false,if_false]
    cases h : call_FFI t.ffi (ExtCall i) bs cs with
    | FFI_final f => rw [h] at e; exact e
    | FFI_return st ws =>
      rw [h] at e
      have hmem := memory_rel_write_bytearray _ _ _ _ _ _ _ _ _ _ _ _ _ ws _
        ⟨hm',hp,call_len h,hs,hr.2.2.2.2.2.2.2.1⟩
      exact ⟨env,FEMPTY,_,Or.inl rfl,e,memory_rel_tl _ _ _ _ _ _ _ _ _ _ hmem⟩

def before (i : mlstring) (vs : List v) (s : dataSem.state γ ffi) :=
  let u := {s with
    space := 0
    safe_for_space := s.safe_for_space ∧ dataSem.no_thunks_in_refs s.refs ∧
      dataSem.size_of_heap_args vs s + dataSem.space_consumed s (FFI i) vs ≤ s.limits.heap_limit
    peak_heap_length := MAX s.peak_heap_length (dataSem.size_of_heap_args vs s + dataSem.space_consumed s (FFI i) vs)}
  dataSem.do_stack (FFI i) vs (dataSem.do_lim_safe u (FFI i) vs)

omit [Nonempty γ] [Nonempty ffi] in
theorem ffi_args {vs : List v} {i : mlstring}
    {out : semanticPrimitives.result (v × dataSem.state γ ffi) v}
    (ha : dataSem.do_app (FFI i) vs s = out)
    (hn : out ≠ Rerr (Rabort semanticPrimitives.Rtype_error)) :
    ∃ bl bl' q p bs cs,
      vs = [.RefPtr bl q,.RefPtr bl' p] ∧
      lookup q s.refs = some (bvlSem.ByteArray True bs) ∧
      lookup p s.refs = some (bvlSem.ByteArray False cs) ∧
      (match call_FFI s.ffi (ExtCall i) bs cs with
       | FFI_final f => Rerr (Rabort (Rffi_error f))
       | FFI_return st ws => Rval (dataSem.Unit,
           {before i vs s with refs := insert p (bvlSem.ByteArray False ws) s.refs, ffi := st})) = out := by
  rw [dataSem.do_app,if_neg (by simp),if_neg (by simp [IN,LIST_TO_SET])] at ha
  have hs : dataSem.do_space (FFI i) vs s = some {s with
      space := 0
      safe_for_space := s.safe_for_space ∧ dataSem.no_thunks_in_refs s.refs ∧
        dataSem.size_of_heap_args vs s + dataSem.space_consumed s (FFI i) vs ≤ s.limits.heap_limit
      peak_heap_length := MAX s.peak_heap_length (dataSem.size_of_heap_args vs s + dataSem.space_consumed s (FFI i) vs)} := by
    simp [dataSem.do_space,dataLang.op_space_reset]
  rw [hs] at ha
  change dataSem.do_app_aux (FFI i) vs (before i vs s) = out at ha
  unfold dataSem.do_app_aux at ha
  dsimp only at ha
  clear hs
  iterate 11 (split at ha <;> try exact (hn ha.symm).elim)
  rename_i fl bs hq _ _ fl' cs hp hno hyes
  have e1 : fl = True := propext (iff_true_intro hyes)
  have e2 : fl' = False := propext (iff_false_intro hno)
  subst fl fl'
  refine ⟨_,_,_,_,bs,cs,rfl,hq,hp,?_⟩
  have eq (vs) : (before i vs s).ffi = s.ffi := rfl
  rw [eq] at ha
  cases e : call_FFI s.ffi (ExtCall i) bs cs <;> rw [e] at ha <;> exact ha

theorem ffi_post {ns : spt Unit} {x : dataSem.state γ ffi} {env : spt (word_loc α)}
    (hr : state_rel c l1 l2 s t none locs)
    (hc : dataSem.cut_state_opt (some ns) s = some x)
    (he : wordSem.cut_env (adjust_sets ns) t.locals = some env)
    (refs : spt (bvlSem.ref v)) (st : ffi_state ffi) (fp : fmap Nat word64)
    (m : word α → word_loc α) (ls : spt (word_loc α)) (d : Nat) (i : mlstring) (vs : List v)
    (hl : ls = env ∨ ls = t.locals)
    (hm : memory_rel c t.be (THE s.tstamps) refs s.space t.store m t.mdomain (roots s t)) :
    state_rel c l1 l2 (dataSem.set_var d dataSem.Unit {before i vs x with refs := refs, ffi := st})
      (set_var (adjust_var d) (Word (n2w 0))
        {t with locals := ls, fp_regs := fp, memory := m, ffi := st}) none locs := by
  let u := {s with refs := refs, ffi := st, peak_heap_length := (before i vs x).peak_heap_length}
  let y := {x with refs := refs, ffi := st, peak_heap_length := (before i vs x).peak_heap_length}
  let r := {t with fp_regs := fp, memory := m, ffi := st}
  have hu : state_rel c l1 l2 u r none locs := by
    rcases hr with ⟨_,a,b,f,g,h,j,k,o,p,q,z,vars,l1',l2',j1,j2,j3,j4,j5,_⟩
    refine ⟨rfl,a,b,f,g,h,j,k,o,p,q,z,vars,l1',l2',j1,j2,j3,j4,j5,?_⟩
    change memory_rel c t.be (THE s.tstamps) refs s.space t.store m t.mdomain
      ((([] ++ join_env_locals s.locals t.locals) ++ [(the_global s.global,FAPPLY t.store stackLang.Globals)]) ++
        flat s.stack t.stack)
    simpa only [roots,List.nil_append,List.append_assoc,List.cons_append] using hm
  have hcut : dataSem.cut_state_opt (some ns) u = some y := by
    simp only [dataSem.cut_state_opt,dataSem.cut_state] at hc ⊢
    change (match dataSem.cut_env ns s.locals with
      | none => none | some l => some {u with locals := l}) = _
    split at hc <;> try contradiction
    rename_i e
    rw [e]
    cases Option.some.inj hc
    rfl
  obtain ⟨ls',ws,hls,_,_,_,hy,hy'⟩ := state_rel_cut_state_opt_SOME c l1 l2 u r locs [] [] ns y ⟨hu,rfl,hcut⟩
  have hrel : state_rel c l1 l2 y {r with locals := ls} none locs := by
    rcases hl with rfl | rfl
    · cases Option.some.inj (hls.symm.trans he)
      exact hy'
    · exact hy
  have hmem := memory_rel_zero_space _ _ _ _ _ _ _ _ _ (mem hrel)
  have hunit := memory_rel_Unit _ _ _ _ _ _ _ _ _ ⟨hmem,hr.2.2.2.2.2.2.2.1⟩
  exact result_rel hrel d _ _ _ 0 (before i vs x).stack_max (before i vs x).safe_for_space
    ls t.store m (temps_refl _) (fun _ _ _ => rfl) (stack_le _ _) hunit

end Aux.M19PartD
