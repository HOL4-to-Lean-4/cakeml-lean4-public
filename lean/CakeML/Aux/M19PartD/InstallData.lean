import CakeML.Aux.M19PartD.Ffi
import CakeML.Compiler.Backend.Proofs.DataToWordAssignMiscProofDefs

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

open data_to_word (InstallData_code InstallData_location Install_code Install_location list_Seq)
open data_to_word_assign_miscProof (w2w_upper)
open backend_common (nil_tag cons_tag)
open misc (fromList2 good_dimindex)

theorem option_spec {β : Type} [Nonempty β] {P : β → Prop} {z : β}
    (h : option_some P = some z) : P z := by
  unfold option_some at h
  split at h
  · rename_i he
    cases Option.some.inj h
    exact Classical.epsilon_spec he
  · contradiction

omit [Nonempty γ] [Nonempty ffi] in
theorem load64 {w : word64} {a : word_loc α} {ts sp : Nat} {refs : spt (bvlSem.ref v)}
    {xs : List (v × word_loc α)}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((.Word64 w,a)::xs))
    (hd : good_dimindex α) :
    ∃ p y, a = Word p ∧ get_real_addr c t.store p = some y ∧
      wordSem.mem_load (word_add y bytes_in_word) t = some (Word (w2w_upper w)) := by
  obtain ⟨p,y,h,rfl,hp,_,_,_,_,_,hy,e⟩ :=
    memory_rel_Word64_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hd⟩
  refine ⟨_,_,rfl,hp,?_⟩
  rw [wordSem.mem_load,if_pos (show t.mdomain _ from hy)]
  unfold w2w_upper
  rcases hd with h32 | h64
  · rw [if_pos (by omega)] at e
    rw [if_pos h32,e.1]
  · rw [if_neg (by omega)] at e
    rw [if_neg (by omega),e.1]
    have hfix : (word_extract 63 0 w : word α) = w2w w := by
      have hh : word_bits 63 0 w = w := by
        have hw := w.isLt
        simp only [Aux.dimindex_64] at hw
        apply BitVec.eq_of_toNat_eq
        simp [word_bits,BITS,w2n,n2w,Nat.mod_eq_of_lt hw]
      rw [word_extract,hh]
    rw [hfix]

omit [Nonempty γ] [Nonempty ffi] in
theorem cell {w : word64} {tail : v} {a : word_loc α} {ts sp k : Nat} {refs : spt (bvlSem.ref v)}
    {xs : List (v × word_loc α)}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain
      ((.Block k cons_tag [.Word64 w,tail],a)::xs))
    (hd : good_dimindex α) :
    ∃ pw x p y next, a = Word pw ∧ fcp_index pw 0 ∧ get_real_addr c t.store pw = some x ∧
      wordSem.mem_load (word_add x bytes_in_word) t = some (Word p) ∧
      get_real_addr c t.store p = some y ∧
      wordSem.mem_load (word_add y bytes_in_word) t = some (Word (w2w_upper w)) ∧
      wordSem.mem_load (word_add x (word_mul bytes_in_word (n2w 2))) t = some next ∧
      memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((tail,next) ::
        (.Block k cons_tag [.Word64 w,tail],a)::xs) := by
  obtain ⟨pw,rfl,h⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hd⟩
  rw [if_neg (by simp)] at h
  obtain ⟨x,_,_,hb,_,_,hx,_⟩ := h
  obtain ⟨p0,x0,_,h0,ha,hd0,hm0⟩ := memory_rel_El_any _ _ _ _ _ _ _ _ _ _ _ _ _ 0 ⟨hm,hd,by simp [LENGTH]⟩
  obtain ⟨p1,x1,_,h1,hb',hd1,hm1⟩ := memory_rel_El_any _ _ _ _ _ _ _ _ _ _ _ _ _ 1 ⟨hm,hd,by simp [LENGTH]⟩
  cases h0
  cases h1
  cases Option.some.inj (hx.symm.trans ha)
  cases Option.some.inj (hx.symm.trans hb')
  have e0 : word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w 0)) =
      word_add x bytes_in_word := by simp [word_add,word_mul,n2w]
  have e1 : word_add (word_add x bytes_in_word) (word_mul bytes_in_word (n2w 1)) =
      word_add x (word_mul bytes_in_word (n2w 2)) := by
    have two : n2w (α := α) 2 = n2w 1 + n2w 1 := (BitVec.ofNat_add 1 1)
    rw [two,word_mul,word_mul,BitVec.mul_add]
    simp [word_add,n2w,BitVec.add_assoc]
  rw [e0] at hd0 hm0
  rw [e1] at hd1 hm1
  obtain ⟨p,y,hp,hy,hw⟩ := load64 (t := t) (w := w) hm0 hd
  refine ⟨_,_,_,_,_,rfl,hb,hx,?_,hy,hw,?_,hm1⟩
  · rw [wordSem.mem_load,if_pos (show t.mdomain _ from hd0),hp]
  · rw [wordSem.mem_load,if_pos (show t.mdomain _ from hd1)]

def checked (r : Option (wordSem.result α) × wordSem.state α γ ffi) :=
  if wordSem.bad_fun_return r.1 then (some wordSem.Error,r.2) else r

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem twice (r : Option (wordSem.result α) × wordSem.state α γ ffi) :
    checked (checked r) = checked r := by
  unfold checked
  split <;> simp_all [wordSem.bad_fun_return]

omit [Nonempty γ] [Nonempty ffi] in
theorem branch (t : wordSem.state α γ ffi) (c : config) {w : word α}
    (hw : get_var 4 t = some (Word w)) :
    evaluate (InstallData_code c,t) =
      if ¬ fcp_index w 0 then evaluate (.Call none (some Install_location) [0,2,6] none,t)
      else evaluate (list_Seq [.Assign 3 (real_addr c 4),
        .Assign 4 (.Load (.Op .Add [.Var 3,.Const (Int.ofNat (arch_bytes c.arch_width))])),
        .Assign 4 (real_addr c 4),
        .Assign 4 (.Load (.Op .Add [.Var 4,.Const (Int.ofNat (arch_bytes c.arch_width))])),
        .DataBufferWrite 2 4, .Assign 2 (.Op .Add [.Var 2,.Const (Int.ofNat (arch_bytes c.arch_width))]),
        .Assign 4 (.Load (.Op .Add [.Var 3,.Const (Int.ofNat (2*arch_bytes c.arch_width))])),
        .Call none (some InstallData_location) [0,2,4,6] none], t) := by
  have e : i2w (α := α) 1 = n2w 1 := by
    have hi := iconst t 1
    rw [word_exp] at hi
    exact word_loc.Word.inj (Option.some.inj hi)
  have hh : (w &&& n2w 1 = n2w 0) = (¬ fcp_index w 0) := by
    simpa [asm.word_cmp,word_bit,word_and] using word_cmp_Test_1 w
  rw [InstallData_code,evaluate,hw,wordSem.get_var_imm,e]
  simp only [wordSem.word_cmp,hh,list_Seq]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem tailcall {k : Nat} {md : backend_common.metadata} {p : wordLang.prog}
    {ns : List Nat} {vs : List (word_loc α)}
    (h : lookup k t.code = some (vs.length,p,md))
    (hv : wordSem.get_vars ns t = some vs) (ht : t.clock ≠ 0) :
    evaluate (.Call none (some k) ns none,t) =
      checked (evaluate (p,wordSem.call_env vs (lookup k t.stack_size) (wordSem.dec_clock t))) := by
  rw [evaluate,hv]
  simp only [wordSem.bad_dest_args,reduceCtorEq,false_and,if_false,wordSem.find_code,
    wordSem.add_ret_loc,h,ht,if_true]
  rfl

def pos (t : wordSem.state α γ ffi) := word_add t.data_buffer.position
  (word_mul bytes_in_word (n2w t.data_buffer.buffer.length))

def advance (t : wordSem.state α γ ffi) (xs : List word64) : wordSem.buffer α α :=
  {t.data_buffer with buffer := t.data_buffer.buffer ++ xs.map w2w_upper,
                      space_left := t.data_buffer.space_left - xs.length}

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem load_exp {e : wordLang.exp} {a : word α} {v : word_loc α}
    (h : word_exp t e = some (Word a)) (h' : wordSem.mem_load a t = some v) :
    word_exp t (.Load e) = some v := by rw [word_exp,h]; exact h'

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem push_word {w : word64}
    (h2 : get_var 2 t = some (Word (pos t)))
    (h4 : get_var 4 t = some (Word (w2w_upper w))) (hl : 0 < t.data_buffer.space_left) :
    evaluate (.DataBufferWrite 2 4,t) = (none,{t with data_buffer := advance t [w]}) := by
  rw [evaluate,h2,h4]
  simp [wordSem.buffer_write,hl,pos,advance,word_add,word_mul,bytes_in_word]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem bump (t : wordSem.state α γ ffi) (xs : List word64) :
    pos {t with data_buffer := advance t xs} =
      word_add (pos t) (word_mul bytes_in_word (n2w xs.length)) := by
  simp only [pos,advance,List.length_append,List.length_map,n2w,word_add,word_mul,
    BitVec.ofNat_add,BitVec.mul_add,BitVec.add_assoc]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem bump_one (t : wordSem.state α γ ffi) (w : word64) :
    pos {t with data_buffer := advance t [w]} = word_add (pos t) bytes_in_word := by
  rw [bump]
  simp [word_mul,n2w]

def resume (t : wordSem.state α γ ffi) (w : word64)
    (rv next last : word_loc α) (sm : Option Nat) :=
  {t with locals := fromList2 [rv,Word (word_add (pos t) bytes_in_word),next,last]
          locals_size := lookup InstallData_location t.stack_size
          stack_max := sm
          data_buffer := advance t [w]
          clock := t.clock - 1}

theorem step {rv next last : word_loc α} {pw x p y : word α} {w : word64}
    {md : backend_common.metadata}
    (hcode : lookup InstallData_location t.code = some (4,InstallData_code c,md))
    (ha : arch_width_bits c.arch_width = dimindex α) (hs : shift_length c < dimindex α)
    (hd : good_dimindex α) (hspace : 0 < t.data_buffer.space_left) (ht : t.clock ≠ 0)
    (h0 : get_var 0 t = some rv) (h2 : get_var 2 t = some (Word (pos t)))
    (h4 : get_var 4 t = some (Word pw)) (h6 : get_var 6 t = some last)
    (hb : fcp_index pw 0) (hx : get_real_addr c t.store pw = some x)
    (hp : wordSem.mem_load (word_add x bytes_in_word) t = some (Word p))
    (hy : get_real_addr c t.store p = some y)
    (hw : wordSem.mem_load (word_add y bytes_in_word) t = some (Word (w2w_upper w)))
    (hn : wordSem.mem_load (word_add x (word_mul bytes_in_word (n2w 2))) t = some next) :
    ∃ sm, evaluate (InstallData_code c,t) =
      checked (evaluate (InstallData_code c,resume t w rv next last sm)) := by
  let t1 := set_var 3 (Word x) t
  let t2 := set_var 4 (Word p) t1
  let t3 := set_var 4 (Word y) t2
  let t4 := set_var 4 (Word (w2w_upper w)) t3
  let t5 := {t4 with data_buffer := advance t4 [w]}
  let t6 := set_var 2 (Word (word_add (pos t) bytes_in_word)) t5
  let t7 := set_var 4 next t6
  have bytes (u : wordSem.state α γ ffi) :
      word_exp u (.Const (Int.ofNat (arch_bytes c.arch_width))) = some (Word bytes_in_word) := by
    rw [iconst,show (n2w (arch_bytes c.arch_width) : word α) = bytes_in_word from arch_bytes_word c ha]
  have scale : word_exp t6 (.Const (Int.ofNat (2 * arch_bytes c.arch_width))) =
      some (Word (word_mul bytes_in_word (n2w 2))) := by
    have e := arch_bytes_scaled_word c 2 ha
    change (n2w (2 * arch_bytes c.arch_width) : word α) = _ at e
    rw [iconst,e,word_mul,word_mul,BitVec.mul_comm]
  have r1 : get_var 3 t1 = some (Word x) := by simp [t1,set_var,get_var,Aux.lookup_insert]
  have r2 : get_var 4 t2 = some (Word p) := by simp [t2,set_var,get_var,Aux.lookup_insert]
  have r3 : get_var 4 t3 = some (Word y) := by simp [t3,set_var,get_var,Aux.lookup_insert]
  have r4 : get_var 4 t4 = some (Word (w2w_upper w)) := by simp [t4,set_var,get_var,Aux.lookup_insert]
  have r5 : get_var 2 t4 = some (Word (pos t)) := by
    simpa [get_var,t4,t3,t2,t1,set_var,Aux.lookup_insert] using h2
  have r6 : get_var 3 t6 = some (Word x) := by
    simp [get_var,t6,t5,t4,t3,t2,t1,set_var,Aux.lookup_insert]
  have r7 : wordSem.get_vars [0,2,4,6] t7 =
      some [rv,Word (word_add (pos t) bytes_in_word),next,last] := by
    unfold get_var at h0 h6
    simp [wordSem.get_vars,get_var,t7,t6,t5,t4,t3,t2,t1,set_var,Aux.lookup_insert,h0,h6]
  have e1 := asgn 3 (get_real_addr_lemma _ _ _ _ _ ⟨hs,hd,ha,h4,hx⟩)
  have e2 := asgn 4 (load_exp (plus (var_exp r1) (bytes t1)) hp)
  have e3 := asgn 4 (get_real_addr_lemma _ _ _ _ _ ⟨hs,hd,ha,r2,hy⟩)
  have e4 := asgn 4 (load_exp (plus (var_exp r3) (bytes t3)) hw)
  have e5 := push_word (t := t4) (w := w) r5 r4 hspace
  have e6 := asgn 2 (plus (var_exp (t := t5) (i := 2) (w := Word (pos t)) r5) (bytes t5))
  have e7 := asgn 4 (load_exp (plus (var_exp r6) scale) hn)
  have ec := tailcall (k := InstallData_location) (p := InstallData_code c) (md := md) hcode r7 ht
  refine ⟨(wordSem.call_env [rv,Word (word_add (pos t) bytes_in_word),next,last]
    (lookup InstallData_location t.stack_size) t).stack_max,?_⟩
  rw [branch t c h4, if_neg (not_not_intro hb)]
  simp only [list_Seq]
  rw [seq _ e1 rfl rfl,seq _ e2 rfl rfl,seq _ e3 rfl rfl,seq _ e4 rfl rfl,
    seq _ e5 rfl rfl,seq _ e6 rfl rfl,seq _ e7 rfl rfl]
  exact ec

def ready (t : wordSem.state α γ ffi) (ws : List word64) (rv last : word_loc α)
    (sm sz : Option Nat) :=
  {t with locals := fromList2 [rv,Word (pos {t with data_buffer := advance t ws}),last]
          locals_size := sz
          stack_max := sm
          data_buffer := advance t ws
          clock := t.clock - ws.length - 1}

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem ready_cons (t : wordSem.state α γ ffi) (w : word64) (ws : List word64)
    (rv next last : word_loc α) (sm sm' sz : Option Nat) :
    ready (resume t w rv next last sm) ws rv last sm' sz =
      ready t (w::ws) rv last sm' sz := by
  simp [ready,resume,pos,advance,List.append_assoc,Nat.sub_sub,Nat.add_comm 1]

theorem data_loop {ts sp : Nat} {refs : spt (bvlSem.ref v)}
    {xs : List (v × word_loc α)} {rv last a : word_loc α} {hv : v}
    {md md' : backend_common.metadata} {ws : List word64}
    (hm : memory_rel c t.be ts refs sp t.store t.memory t.mdomain ((hv,a)::xs))
    (hcode : lookup InstallData_location t.code = some (4,InstallData_code c,md))
    (hc : lookup Install_location t.code = some (3,Install_code c,md'))
    (hv' : dataSem.v_to_list hv = some (ws.map v.Word64))
    (hspace : ws.length ≤ t.data_buffer.space_left) (ht : ws.length < t.clock)
    (h0 : get_var 0 t = some rv) (h2 : get_var 2 t = some (Word (pos t)))
    (h4 : get_var 4 t = some a) (h6 : get_var 6 t = some last) (hd : good_dimindex α) :
    ∃ sm sz, evaluate (InstallData_code c,t) =
      checked (evaluate (Install_code c, ready t ws rv last sm sz)) := by
  induction ws generalizing t hv a xs with
  | nil =>
    obtain ⟨k,rfl⟩ := (dataProps.v_to_list_SOME_NIL_IFF hv).mp hv'
    obtain ⟨w,rfl,h⟩ := memory_rel_Block_IMP _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hd⟩
    rw [if_pos (by simp [nil_tag,backend_common.is_exn_tag])] at h
    rw [branch t c h4,if_pos h.2.1]
    have e : wordSem.get_vars [0,2,6] t = some [rv,Word (pos t),last] := by
      simp [wordSem.get_vars,h0,h2,h6]
    have ec := tailcall (k := Install_location) (p := Install_code c) (md := md') hc e (by simpa using Nat.ne_of_gt ht)
    refine ⟨(wordSem.call_env [rv,Word (pos t),last] (lookup Install_location t.stack_size) t).stack_max,
      lookup Install_location t.stack_size,?_⟩
    simpa [ready,advance,wordSem.call_env,wordSem.dec_clock] using ec
  | cons w ws ih =>
    obtain ⟨k,tl,rfl,hlist⟩ := dataProps.v_to_list_SOME_CONS_IMP _ (.Word64 w) (ws.map v.Word64) () hv'
    have ha := memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
    have hs : shift_length c < dimindex α := by
      obtain ⟨_,_,_,_,_,_,hh,_⟩ := hm
      exact hh.2.2.2.2.2.2.1
    obtain ⟨pw,x,p,y,next,rfl,hb,hx,hp,hy,hw,hn,hm'⟩ := cell (t := t) hm hd
    simp only [List.length_cons] at ht hspace
    obtain ⟨sm,he⟩ := step (w := w) hcode ha hs hd (by omega) (by omega) h0 h2 h4 h6 hb hx hp hy hw hn
    let r := resume t w rv next last sm
    have hpos : pos r = word_add (pos t) bytes_in_word := bump_one t w
    have hr : get_var 0 r = some rv ∧ get_var 2 r = some (Word (pos r)) ∧
        get_var 4 r = some next ∧ get_var 6 r = some last := by
      rw [hpos]
      simp [get_var,r,resume,misc.lookup_fromList2,Aux.lookup_fromList,EVEN]
    have hsp : ws.length ≤ r.data_buffer.space_left := by
      change ws.length ≤ t.data_buffer.space_left - 1
      omega
    have hclock : ws.length < r.clock := by change ws.length < t.clock - 1; omega
    obtain ⟨sm',sz,eq⟩ := ih (t := r) hm' hcode hc hlist hsp hclock hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
    refine ⟨sm',sz,?_⟩
    unfold r at eq
    rw [he,eq,twice,ready_cons]

end Aux.M19PartD
