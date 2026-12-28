import CakeML.Aux.M19PartD.State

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

open wordSem (evaluate set_var get_var word_exp)
open ast (thunk_mode AllocThunk UpdateThunk)
open closLang (ThunkOp)
open semanticPrimitives (Rerr Rval Rabort Rtype_error)
open data_to_word (real_addr assign_UpdateThunk list_Seq)
open dataSem (do_stack do_lim_safe do_app bad_thunk_update)

omit [Nonempty γ] [Nonempty ffi] in
theorem update_args {vs : List v} {r : v} {s' : dataSem.state γ ffi} {ev : thunk_mode}
    (h : do_app (ThunkOp (UpdateThunk ev)) vs s = Rval (r,s')) :
    ∃ ptr y old, vs = [.RefPtr False ptr,y] ∧
      lookup ptr s.refs = some (bvlSem.Thunk .NotEvaluated old) ∧
      ¬bad_thunk_update ev y s.refs ∧ r = dataSem.Unit ∧
      s' = {do_stack (ThunkOp (UpdateThunk ev)) vs (do_lim_safe s (ThunkOp (UpdateThunk ev)) vs)
        with refs := insert ptr (bvlSem.Thunk ev y) s.refs} := by
  rw [do_app, if_neg (by simp), if_neg (by simp [IN, LIST_TO_SET])] at h
  have e : dataSem.do_space (ThunkOp (UpdateThunk ev)) vs s = some s := by
    simp [dataSem.do_space, dataLang.op_space_reset, data_space.op_space_req]
  rw [e] at h
  match vs with
  | [] | [_] => contradiction
  | x :: y :: ys =>
    cases x <;> try contradiction
    rename_i b ptr
    cases ys <;> try contradiction
    let u := do_stack (ThunkOp (UpdateThunk ev)) [v.RefPtr b ptr,y]
      (do_lim_safe s (ThunkOp (UpdateThunk ev)) [v.RefPtr b ptr,y])
    change dataSem.do_app_aux (ThunkOp (UpdateThunk ev)) [v.RefPtr b ptr,y] u = _ at h
    unfold dataSem.do_app_aux at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i hb
    have eb := propext (iff_false_intro hb)
    subst b
    split at h <;> try contradiction
    repeat' first | contradiction | split at h
    injection h with h
    exact ⟨_,_,_,rfl,by assumption,by assumption,Prod.mk.inj h.symm⟩

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem var_exp {i : Nat} {w : word_loc α} (h : get_var i t = some w) :
    word_exp t (.Var i) = some w := by rw [word_exp,h]

theorem update_run (hr : state_rel c l1 l2 s t none locs)
    (ev : thunk_mode) (a b dest l ptr : Nat) (y old : v) (u w : word_loc α)
    (hu : get_var (adjust_var a) t = some u) (hw : get_var (adjust_var b) t = some w)
    (hp : lookup ptr s.refs = some (bvlSem.Thunk .NotEvaluated old))
    (hb : ¬bad_thunk_update ev y s.refs)
    (hm : memory_rel c t.be (THE s.tstamps) s.refs s.space t.store t.memory t.mdomain
      ((y,w) :: (.RefPtr False ptr,u) :: roots s t)) :
    ∃ ls m, temps t.locals ls ∧
      evaluate ((assign_UpdateThunk ev c l dest a b).1,t) =
        (none,set_var (adjust_var dest) (Word (n2w 0)) {t with locals := ls, memory := m}) ∧
      memory_rel c t.be (THE s.tstamps) (insert ptr (bvlSem.Thunk ev y) s.refs)
        s.space t.store m t.mdomain ((y,w) :: (.RefPtr False ptr,u) :: roots s t) := by
  have hd := hr.2.2.2.2.2.2.2.1
  have hsh := hr.2.2.2.2.2.2.2.2.1
  have ha := memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hbts := arch_bytes_word c ha
  cases ev with
  | NotEvaluated =>
    obtain ⟨pw,x,rfl,haddr,hdom,hm'⟩ :=
      memory_rel_UpdateThunk_NotEvaluated _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hp,hd⟩
    refine ⟨_,_,temps_refl _,?_,hm'⟩
    have he := get_real_addr_lemma _ _ _ _ _ ⟨hsh,hd,ha,hu,haddr⟩
    have hplus := plus he (iconst t (asm.arch_bytes c.arch_width))
    change (n2w (asm.arch_bytes c.arch_width) : word α) = _ at hbts
    rw [hbts] at hplus
    simp only [assign_UpdateThunk]
    rw [seq _ (write hplus hw hdom) rfl rfl]
    exact asgn _ (iconst _ 0)
  | Evaluated =>
    obtain ⟨hdr,hh⟩ := header hr (8+6) (by omega)
    have hn : dataSem.dest_thunk y s.refs = dataSem.dest_thunk_ret.NotThunk :=
      Classical.byContradiction (fun h => hb ⟨rfl,h⟩)
    obtain ⟨pw,x,rfl,haddr,hx,hdom,hm'⟩ :=
      memory_rel_UpdateThunk_Evaluated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hm,hp,hh,hn,hd⟩
    let t1 := set_var 1 (Word x) t
    let t3 := set_var 3 (Word (n2w hdr)) t1
    let t4 := {t3 with memory := UPDATE x (Word (n2w hdr)) t3.memory}
    have ht : temps t.locals t3.locals :=
      temps_add (temps_add (temps_refl _) 1 _ (by simp [ODD])) 3 _ (by simp [ODD])
    refine ⟨_,_,ht,?_,hm'⟩
    have he := get_real_addr_lemma _ _ _ _ _ ⟨hsh,hd,ha,hu,haddr⟩
    have h1 : get_var 1 t3 = some (Word x) := by simp [get_var,t3,t1,set_var,Aux.lookup_insert]
    have h3 : get_var 3 t3 = some (Word (n2w hdr)) := by simp [get_var,t3,set_var,Aux.lookup_insert]
    have h4 : get_var (adjust_var b) t4 = some w := (ht.2.1 b).trans hw
    have hplus := plus (var_exp (t := t4) (i := 1) (w := Word x) h1)
      (iconst t4 (asm.arch_bytes c.arch_width))
    change (n2w (asm.arch_bytes c.arch_width) : word α) = _ at hbts
    rw [hbts] at hplus
    simp only [assign_UpdateThunk, hh, list_Seq]
    rw [seq _ (asgn 1 he) rfl rfl, seq _ (asgn 3 (iconst t1 hdr)) rfl rfl,
      seq _ (write (var_exp h1) h3 hx) rfl rfl, seq _ (write hplus h4 hdom) rfl rfl]
    exact asgn _ (iconst _ 0)

open stackLang (EndOfHeap TriggerGC CurrHeap)
open data_to_word (shift_length assign_AllocThunk)

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem sub {e f : wordLang.exp} {a b : word α}
    (ha : word_exp t e = some (Word a)) (hb : word_exp t f = some (Word b)) :
    word_exp t (.Op .Sub [e,f]) = some (Word (word_sub a b)) := by
  simp [word_exp, ha, hb, wordSem.the_words, wordSem.word_op, word_sub]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem look {k : stackLang.store_name} {a : word_loc α}
    (h : FLOOKUP t.store k = some a) :
    word_exp t (.Lookup k) = some a := by rw [word_exp]; exact h

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem set {k : stackLang.store_name} {e : wordLang.exp} {a : word_loc α}
    (h : word_exp t e = some a) (hk : k ≠ stackLang.Handler ∧ k ≠ stackLang.BitmapBase) :
    evaluate (.Set k e,t) = (none, wordSem.set_store k a t) := by
  rw [evaluate, if_neg (not_or.mpr hk), h]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem shift_n {e : wordLang.exp} {a : word α} {n : Nat}
    (he : word_exp t e = some (Word a)) (hn : n < dimindex α) :
    word_exp t (wordLang.ShiftN .Lsl e n) = some (Word (word_lsl a n)) := by
  have h : w2n (n2w (α := α) n) = n :=
    Nat.mod_eq_of_lt (Nat.lt_trans hn (Nat.lt_two_pow_self))
  rw [wordLang.ShiftN,word_exp,he,iconst]
  simp [wordSem.word_sh,h,Nat.not_le.mpr hn]

omit [Nonempty α] [Nonempty γ] [Nonempty ffi] in
theorem ptr_exp {e : wordLang.exp} {a : word α}
    (h : asm.arch_width_bits c.arch_width = dimindex α)
    (hs : shift_length c < dimindex α)
    (he : word_exp t e = some (Word a)) :
    word_exp t (.Op .Or [wordLang.ShiftN .Lsl e (shift_length c - asm.arch_shift c.arch_width), .Const 1]) =
      some (make_ptr c a (n2w 0 : word α) (1 : Nat)) := by
  have hsh : asm.arch_shift c.arch_width = backend_common.word_shift (dimindex α) := by
    rw [← h]; cases c.arch_width <;> rfl
  rw [hsh,word_exp,List.map_cons,List.map_cons,List.map_nil,shift_n he (by omega)]
  have h1 : word_exp t (.Const 1) = some (Word (n2w 1)) := iconst t 1
  rw [h1]
  simp [wordSem.the_words,wordSem.word_op,make_ptr,word_or,n2w]

omit [Nonempty α] in
theorem store_comm (st : fmap stackLang.store_name (word_loc α)) (z y : word_loc α) :
    FUPDATE (FUPDATE st (EndOfHeap,z)) (TriggerGC,y) =
    FUPDATE (FUPDATE st (TriggerGC,y)) (EndOfHeap,z) := by
  unfold FUPDATE
  congr 1
  funext k
  by_cases h : k = EndOfHeap <;> simp [h]

theorem alloc_run (ev : thunk_mode) (a dest n l hdr : Nat) (w : word_loc α)
    (eoh curr trig : word α) (m : word α → word_loc α)
    (ha : asm.arch_width_bits c.arch_width = dimindex α)
    (hs : shift_length c < dimindex α)
    (hh : data_to_word.encode_header c (match ev with | .Evaluated => 14 | .NotEvaluated => 6) 1 = some hdr)
    (hw : get_var (adjust_var a) t = some w)
    (he : FLOOKUP t.store EndOfHeap = some (Word eoh))
    (ht : FLOOKUP t.store TriggerGC = some (Word trig))
    (hc : FLOOKUP t.store CurrHeap = some (Word curr))
    (hm : store_list (word_sub eoh (word_mul bytes_in_word (n2w 2))) [Word (n2w hdr), w]
      t.memory t.mdomain = some m) :
    let z := word_sub eoh (word_mul bytes_in_word (n2w 2))
    let y := word_sub trig (word_mul bytes_in_word (n2w 2))
    ∃ ls, temps t.locals ls ∧ evaluate ((assign_AllocThunk ev c n l dest none a).1,t) =
      (none,set_var (adjust_var dest) (make_ptr c (word_sub z curr) (n2w 0 : word α) (1 : Nat))
        {t with locals := ls, store := FUPDATE (FUPDATE t.store (EndOfHeap,Word z)) (TriggerGC,Word y), memory := m}) := by
  intro z y
  let t1 := wordSem.set_store TriggerGC (Word y) t
  let t2 := set_var 1 (Word z) t1
  let t3 := wordSem.set_store EndOfHeap (Word z) t2
  let t4 := set_var 3 (Word (n2w hdr)) t3
  let t5 := {t4 with memory := m}
  have ht4 : temps t.locals t4.locals :=
    temps_add (temps_add (temps_refl _) 1 _ (by simp [ODD])) 3 _ (by simp [ODD])
  refine ⟨_,ht4,?_⟩
  have hb := arch_bytes_scaled_word c 2 ha
  change (n2w (2 * asm.arch_bytes c.arch_width) : word α) = _ at hb
  rw [word_mul,BitVec.mul_comm] at hb
  have decr (u : wordSem.state α γ ffi) :
      word_exp u (.Const (Int.ofNat (2 * asm.arch_bytes c.arch_width))) =
        some (Word (word_mul bytes_in_word (n2w 2))) := by rw [iconst,hb]
  have h1 := set (k := TriggerGC) (sub (look (t := t) ht) (decr t)) (by simp)
  have he' : FLOOKUP t1.store EndOfHeap = some (Word eoh) := by
    simpa [t1,wordSem.set_store,FUPDATE,FLOOKUP] using he
  have h2 := asgn 1 (sub (look (t := t1) he') (decr t1))
  have hz : get_var 1 t2 = some (Word z) := by simp [t2,set_var,get_var,Aux.lookup_insert]
  have h3 := set (k := EndOfHeap) (var_exp hz) (by simp)
  have h4 := asgn 3 (iconst t3 hdr)
  have hz' : get_var 1 t4 = some (Word z) := by
    simp [t4,t3,wordSem.set_store,get_var,set_var,Aux.lookup_insert,t2]
  have hhd : get_var 3 t4 = some (Word (n2w hdr)) := by simp [t4,set_var,get_var,Aux.lookup_insert]
  have hw' : get_var (adjust_var a) t4 = some w := (ht4.2.1 a).trans hw
  have h5 := evaluate_StoreEach [Word (n2w hdr),w] [3,adjust_var a] t4 1 c z m
    ⟨hm,by simp [wordSem.get_vars,hhd,hw'],hz',ha⟩
  have hc' : FLOOKUP t5.store CurrHeap = some (Word curr) := by
    simpa [t5,t4,t3,t2,t1,set_var,wordSem.set_store,FUPDATE,FLOOKUP] using hc
  have h6 := asgn (adjust_var dest) (ptr_exp ha hs
    (sub (var_exp (t := t5) (i := 1) (w := Word z) hz') (look (t := t5) hc')))
  have hh' : data_to_word.encode_header c
      (match ev with | .Evaluated => 8+6 | .NotEvaluated => 0+6) 1 = some hdr := by
    cases ev <;> exact hh
  cases ev <;> simp only [assign_AllocThunk,list_Seq] at * <;> simp only [hh'] <;>
    rw [seq _ h1 rfl rfl,seq _ h2 rfl rfl,seq _ h3 rfl rfl,seq _ h4 rfl rfl,
      seq _ h5 rfl rfl,h6,store_comm] <;> rfl

end Aux.M19PartD
