import CakeML.Aux.M19PartC.Assign

noncomputable section
open Classical HOL wordLang wordSem data_to_word sptree semanticPrimitivesProps
namespace Aux.M19PartC
variable {α C F : Type} {t : state α C F}

open data_to_word_gcProof fpSem
variable {γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
  {c : config} {s s₂ : dataSem.state γ ffi} {u : state α γ ffi}
  {l₁ l₂ : Nat} {ls : List (Nat × Nat)} {a b d : word64}

theorem fpKeep (r : Nat) (a : word64) (h : state_rel c l₁ l₂ s u none ls) :
    state_rel c l₁ l₂ s (set_fp_var r a u) none ls :=
  same h (l := u.locals) (fun _ _ => rfl) _

theorem fpThen {f : asm.fp} {u' : state α γ ffi} {q : prog}
    (h : inst (.FP f) u = some u') (hc : u'.clock = u.clock := by rfl)
    (hd : u'.termdep = u.termdep := by rfl) :
    evaluate (.Seq (.Inst (.FP f)) q,u) = evaluate (q,u') := by
  apply evalThen _ hc hd
  rw [evaluate,h]

theorem fpSet {r : Nat} : get_fp_var r (set_fp_var r a t) = some a := by
  simp [get_fp_var, set_fp_var, FLOOKUP, Aux.look_FUPDATE]

theorem from64 {i : Nat} (r : Nat) (hd : dimindex α = 64)
    (h : get_var i u = some (Word (w2w a))) :
    inst (.FP (.FPMovFromReg r i i)) u = some (set_fp_var r a u) := by
  rw [inst, if_pos hd, h]
  simp only [recover hd]

def Join (α : Type) : Prop :=
  ∀ a : word64, w2w (word_or
    (word_lsl (w2w (word_extract 63 32 a : word α)) (dimindex α))
    (w2w (word_extract 31 0 a : word α)) : word (α ⊕ α)) = a

theorem from32 {i j : Nat} (r : Nat) (hd : dimindex α = 32) (join : Join α)
    (lo : get_var i u = some (Word (word_extract 31 0 a)))
    (hi : get_var j u = some (Word (word_extract 63 32 a))) :
    inst (.FP (.FPMovFromReg r i j)) u = some (set_fp_var r a u) := by
  rw [inst, if_neg (by omega),lo,hi]
  exact congrArg (fun w => some (set_fp_var r w u)) (join a)

theorem unary (f : fp_uop) (h : get_fp_var 0 u = some a) :
    inst (.FP (fp_uop_inst f)) u = some (set_fp_var 1 (fp_uop_comp f a) u) := by
  cases f <;> simp only [fp_uop_inst, inst,h,Option.map,fp_uop_comp]

theorem binary (f : fp_bop) (h : get_fp_var 0 u = some a) (g : get_fp_var 1 u = some b) :
    inst (.FP (fp_bop_inst f)) u = some (set_fp_var 0 (fp_bop_comp f a b) u) := by
  cases f <;> simp only [fp_bop_inst, inst,h,g,fp_bop_comp]

theorem ternary (f : fp_top) (h : get_fp_var 0 u = some a) (g : get_fp_var 1 u = some b)
    (j : get_fp_var 2 u = some d) :
    inst (.FP (fp_top_inst f)) u = some (set_fp_var 0 (fp_top_comp f a b d) u) := by
  cases f <;> simp only [fp_top_inst, inst,h,g,j,fp_top_comp]

theorem compareInst (f : fp_cmp_t) (h : get_fp_var 0 u = some a) (g : get_fp_var 1 u = some b)
    (gt : fp64_greaterThan a b = fp64_lessThan b a ∧ fp64_greaterEqual a b = fp64_lessEqual b a) :
    inst (.FP (fp_cmp_inst f)) u = some (set_var 3 (Word (if fp_cmp_comp f a b then 1 else 0)) u) := by
  cases f <;> simp only [fp_cmp_inst,inst,h,g,fp_cmp_comp,gt.1,gt.2]

theorem to64 {r : Nat} (hd : dimindex α = 64) (h : get_fp_var r u = some a) :
    inst (.FP (.FPMovToReg 3 5 r)) u = some (set_var 3 (Word (w2w a)) u) := by
  rw [inst,h]; simp only [Option.map,if_pos hd]

theorem to32 {r : Nat} (hd : dimindex α = 32) (h : get_fp_var r u = some a) :
    inst (.FP (.FPMovToReg 5 3 r)) u = some (set_var 3 (Word (word_extract 63 32 a))
      (set_var 5 (Word (word_extract 31 0 a)) u)) := by
  rw [inst,h]; simp only [Option.map,if_neg (by omega : dimindex α ≠ 64)]

theorem ret64 {t' : state α γ ffi} {r header dest : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (post : Post s s₂ 3) (hd : dimindex α = 64) (hh : encode_header c word64_tag 1 = some header)
    (hw : Store64 c s t' dest 3 header) (ha : get_fp_var r u = some a) :
    Done c l₁ l₂ s₂ t' ls dest (.Word64 a)
      (evaluate (.Seq (.Inst (.FP (.FPMovToReg 3 5 r))) (WriteWord64 c header dest 3),u)) := by
  rw [fpThen (to64 hd ha)]
  exact finish64 (keep (i := 3) (Word (w2w a)) h (by decide)) post hd hh hw
    (by decide) (Aux.lookup_insert_same _ _ _)

theorem ret32 {t' : state α γ ffi} {r header dest : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (post : Post s s₂ 3) (hd : dimindex α = 32) (hh : encode_header c word64_tag 2 = some header)
    (hw : Store32 c s t' dest 5 3 header) (ha : get_fp_var r u = some a) :
    Done c l₁ l₂ s₂ t' ls dest (.Word64 a)
      (evaluate (.Seq (.Inst (.FP (.FPMovToReg 5 3 r))) (WriteWord64_on_32 c header dest 5 3),u)) := by
  rw [fpThen (to32 hd ha)]
  have hr := keep (i := 3) (Word (word_extract 63 32 a))
    (keep (i := 5) (Word (word_extract 31 0 a)) h (by decide)) (by decide)
  exact finish32 hr post hd hh hw (by decide) (by decide)
    (by simp [get_var,set_var,Aux.lookup_insert]) (Aux.lookup_insert_same _ _ _)

theorem inputs1_64 {i : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a))
    (hd : dimindex α = 64) :
    ∃ t', state_rel c l₁ l₂ s t' none ls ∧
      get_fp_var 0 t' = some a ∧
      ∀ q : prog, evaluate ((.Seq (.Assign 3 (loadAt c (real_addr c (adjust_var i)) (asm.arch_bytes c.arch_width)))
        (.Seq (.Inst (.FP (.FPMovFromReg 0 3 3)))
        q)),u) = evaluate (q,t') := by
  let u1 := set_var 3 (Word (w2w a)) u
  have h1 : state_rel c l₁ l₂ s u1 none ls := keep _ h (by decide)
  let u2 := set_fp_var 0 a u1
  have h2 : state_rel c l₁ l₂ s u2 none ls := fpKeep _ _ h1
  refine ⟨u2,h2,?_,?_⟩
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u2]
  · intro q
    rw [evalSeqA (get64 h ha hd)]
    rw [fpThen (from64 (u := u1) (a := a) (i := 3) 0 hd (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1]))]

theorem inputs1_32 {i : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a))
    (hd : dimindex α = 32) (join : Join α) :
    ∃ t', state_rel c l₁ l₂ s t' none ls ∧
      get_fp_var 0 t' = some a ∧
      ∀ q : prog, evaluate ((.Seq (.Assign 15 (real_addr c (adjust_var i)))
        (.Seq (.Assign 11 (loadAt c (.Var 15) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 13 (loadAt c (.Var 15) (2*asm.arch_bytes c.arch_width)))
        (.Seq (.Inst (.FP (.FPMovFromReg 0 13 11)))
        q)))),u) = evaluate (q,t') := by
  obtain ⟨x0,e0,p0⟩ := get32 h ha hd
  let u1 := set_var 15 (Word (x0)) u
  have h1 : state_rel c l₁ l₂ s u1 none ls := keep _ h (by decide)
  let u2 := set_var 11 (Word (word_extract 63 32 a)) u1
  have h2 : state_rel c l₁ l₂ s u2 none ls := keep _ h1 (by decide)
  let u3 := set_var 13 (Word (word_extract 31 0 a)) u2
  have h3 : state_rel c l₁ l₂ s u3 none ls := keep _ h2 (by decide)
  let u4 := set_fp_var 0 a u3
  have h4 : state_rel c l₁ l₂ s u4 none ls := fpKeep _ _ h3
  refine ⟨u4,h4,?_,?_⟩
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u4]
  · intro q
    rw [evalSeqA e0]
    rw [evalSeqA (loadHi (t' := u1) (r := 15) (width h) p0 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1]) rfl rfl)]
    rw [evalSeqA (loadLo (t' := u2) (r := 15) (width h) p0 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2]) rfl rfl)]
    rw [fpThen (from32 (u := u3) (a := a) (i := 13) (j := 11) 0 hd join (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3]) (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3]))]

theorem inputs2_64 {i j : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a))
    (hb : dataSem.get_var j s.locals = some (.Word64 b))
    (hd : dimindex α = 64) :
    ∃ t', state_rel c l₁ l₂ s t' none ls ∧
      get_fp_var 0 t' = some a ∧ get_fp_var 1 t' = some b ∧
      ∀ q : prog, evaluate ((.Seq (.Assign 3 (loadAt c (real_addr c (adjust_var i)) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 5 (loadAt c (real_addr c (adjust_var j)) (asm.arch_bytes c.arch_width)))
        (.Seq (.Inst (.FP (.FPMovFromReg 0 3 3)))
        (.Seq (.Inst (.FP (.FPMovFromReg 1 5 5)))
        q)))),u) = evaluate (q,t') := by
  let u1 := set_var 3 (Word (w2w a)) u
  have h1 : state_rel c l₁ l₂ s u1 none ls := keep _ h (by decide)
  let u2 := set_var 5 (Word (w2w b)) u1
  have h2 : state_rel c l₁ l₂ s u2 none ls := keep _ h1 (by decide)
  let u3 := set_fp_var 0 a u2
  have h3 : state_rel c l₁ l₂ s u3 none ls := fpKeep _ _ h2
  let u4 := set_fp_var 1 b u3
  have h4 : state_rel c l₁ l₂ s u4 none ls := fpKeep _ _ h3
  refine ⟨u4,h4,?_,?_,?_⟩
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u3,u4]
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u3,u4]
  · intro q
    rw [evalSeqA (get64 h ha hd)]
    rw [evalSeqA (get64 h1 hb hd)]
    rw [fpThen (from64 (u := u2) (a := a) (i := 3) 0 hd (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2]))]
    rw [fpThen (from64 (u := u3) (a := b) (i := 5) 1 hd (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3]))]

theorem inputs2_32 {i j : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a))
    (hb : dataSem.get_var j s.locals = some (.Word64 b))
    (hd : dimindex α = 32) (join : Join α) :
    ∃ t', state_rel c l₁ l₂ s t' none ls ∧
      get_fp_var 0 t' = some a ∧ get_fp_var 1 t' = some b ∧
      ∀ q : prog, evaluate ((.Seq (.Assign 15 (real_addr c (adjust_var i)))
        (.Seq (.Assign 17 (real_addr c (adjust_var j)))
        (.Seq (.Assign 11 (loadAt c (.Var 15) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 13 (loadAt c (.Var 15) (2*asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 21 (loadAt c (.Var 17) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 23 (loadAt c (.Var 17) (2*asm.arch_bytes c.arch_width)))
        (.Seq (.Inst (.FP (.FPMovFromReg 0 13 11)))
        (.Seq (.Inst (.FP (.FPMovFromReg 1 23 21)))
        q)))))))),u) = evaluate (q,t') := by
  obtain ⟨x0,e0,p0⟩ := get32 h ha hd
  let u1 := set_var 15 (Word (x0)) u
  have h1 : state_rel c l₁ l₂ s u1 none ls := keep _ h (by decide)
  obtain ⟨x1,e1,p1⟩ := get32 h1 hb hd
  let u2 := set_var 17 (Word (x1)) u1
  have h2 : state_rel c l₁ l₂ s u2 none ls := keep _ h1 (by decide)
  let u3 := set_var 11 (Word (word_extract 63 32 a)) u2
  have h3 : state_rel c l₁ l₂ s u3 none ls := keep _ h2 (by decide)
  let u4 := set_var 13 (Word (word_extract 31 0 a)) u3
  have h4 : state_rel c l₁ l₂ s u4 none ls := keep _ h3 (by decide)
  let u5 := set_var 21 (Word (word_extract 63 32 b)) u4
  have h5 : state_rel c l₁ l₂ s u5 none ls := keep _ h4 (by decide)
  let u6 := set_var 23 (Word (word_extract 31 0 b)) u5
  have h6 : state_rel c l₁ l₂ s u6 none ls := keep _ h5 (by decide)
  let u7 := set_fp_var 0 a u6
  have h7 : state_rel c l₁ l₂ s u7 none ls := fpKeep _ _ h6
  let u8 := set_fp_var 1 b u7
  have h8 : state_rel c l₁ l₂ s u8 none ls := fpKeep _ _ h7
  refine ⟨u8,h8,?_,?_,?_⟩
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u7,u8]
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u7,u8]
  · intro q
    rw [evalSeqA e0]
    rw [evalSeqA e1]
    rw [evalSeqA (loadHi (t' := u2) (r := 15) (width h) p0 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2]) rfl rfl)]
    rw [evalSeqA (loadLo (t' := u3) (r := 15) (width h) p0 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3]) rfl rfl)]
    rw [evalSeqA (loadHi (t' := u4) (r := 17) (width h) p1 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4]) rfl rfl)]
    rw [evalSeqA (loadLo (t' := u5) (r := 17) (width h) p1 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5]) rfl rfl)]
    rw [fpThen (from32 (u := u6) (a := a) (i := 13) (j := 11) 0 hd join (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6]) (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6]))]
    rw [fpThen (from32 (u := u7) (a := b) (i := 23) (j := 21) 1 hd join (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7]) (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7]))]

theorem inputs3_64 {i j o : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a))
    (hb : dataSem.get_var j s.locals = some (.Word64 b))
    (hdv : dataSem.get_var o s.locals = some (.Word64 d))
    (hd : dimindex α = 64) :
    ∃ t', state_rel c l₁ l₂ s t' none ls ∧
      get_fp_var 0 t' = some a ∧ get_fp_var 1 t' = some b ∧ get_fp_var 2 t' = some d ∧
      ∀ q : prog, evaluate ((.Seq (.Assign 3 (loadAt c (real_addr c (adjust_var i)) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 5 (loadAt c (real_addr c (adjust_var j)) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 7 (loadAt c (real_addr c (adjust_var o)) (asm.arch_bytes c.arch_width)))
        (.Seq (.Inst (.FP (.FPMovFromReg 0 3 3)))
        (.Seq (.Inst (.FP (.FPMovFromReg 1 5 5)))
        (.Seq (.Inst (.FP (.FPMovFromReg 2 7 7)))
        q)))))),u) = evaluate (q,t') := by
  let u1 := set_var 3 (Word (w2w a)) u
  have h1 : state_rel c l₁ l₂ s u1 none ls := keep _ h (by decide)
  let u2 := set_var 5 (Word (w2w b)) u1
  have h2 : state_rel c l₁ l₂ s u2 none ls := keep _ h1 (by decide)
  let u3 := set_var 7 (Word (w2w d)) u2
  have h3 : state_rel c l₁ l₂ s u3 none ls := keep _ h2 (by decide)
  let u4 := set_fp_var 0 a u3
  have h4 : state_rel c l₁ l₂ s u4 none ls := fpKeep _ _ h3
  let u5 := set_fp_var 1 b u4
  have h5 : state_rel c l₁ l₂ s u5 none ls := fpKeep _ _ h4
  let u6 := set_fp_var 2 d u5
  have h6 : state_rel c l₁ l₂ s u6 none ls := fpKeep _ _ h5
  refine ⟨u6,h6,?_,?_,?_,?_⟩
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u4,u5,u6]
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u4,u5,u6]
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u4,u5,u6]
  · intro q
    rw [evalSeqA (get64 h ha hd)]
    rw [evalSeqA (get64 h1 hb hd)]
    rw [evalSeqA (get64 h2 hdv hd)]
    rw [fpThen (from64 (u := u3) (a := a) (i := 3) 0 hd (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3]))]
    rw [fpThen (from64 (u := u4) (a := b) (i := 5) 1 hd (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4]))]
    rw [fpThen (from64 (u := u5) (a := d) (i := 7) 2 hd (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5]))]

theorem inputs3_32 {i j o : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a))
    (hb : dataSem.get_var j s.locals = some (.Word64 b))
    (hdv : dataSem.get_var o s.locals = some (.Word64 d))
    (hd : dimindex α = 32) (join : Join α) :
    ∃ t', state_rel c l₁ l₂ s t' none ls ∧
      get_fp_var 0 t' = some a ∧ get_fp_var 1 t' = some b ∧ get_fp_var 2 t' = some d ∧
      ∀ q : prog, evaluate ((.Seq (.Assign 15 (real_addr c (adjust_var i)))
        (.Seq (.Assign 17 (real_addr c (adjust_var j)))
        (.Seq (.Assign 19 (real_addr c (adjust_var o)))
        (.Seq (.Assign 11 (loadAt c (.Var 15) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 13 (loadAt c (.Var 15) (2*asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 21 (loadAt c (.Var 17) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 23 (loadAt c (.Var 17) (2*asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 31 (loadAt c (.Var 19) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign 33 (loadAt c (.Var 19) (2*asm.arch_bytes c.arch_width)))
        (.Seq (.Inst (.FP (.FPMovFromReg 0 13 11)))
        (.Seq (.Inst (.FP (.FPMovFromReg 1 23 21)))
        (.Seq (.Inst (.FP (.FPMovFromReg 2 33 31)))
        q)))))))))))),u) = evaluate (q,t') := by
  obtain ⟨x0,e0,p0⟩ := get32 h ha hd
  let u1 := set_var 15 (Word (x0)) u
  have h1 : state_rel c l₁ l₂ s u1 none ls := keep _ h (by decide)
  obtain ⟨x1,e1,p1⟩ := get32 h1 hb hd
  let u2 := set_var 17 (Word (x1)) u1
  have h2 : state_rel c l₁ l₂ s u2 none ls := keep _ h1 (by decide)
  obtain ⟨x2,e2,p2⟩ := get32 h2 hdv hd
  let u3 := set_var 19 (Word (x2)) u2
  have h3 : state_rel c l₁ l₂ s u3 none ls := keep _ h2 (by decide)
  let u4 := set_var 11 (Word (word_extract 63 32 a)) u3
  have h4 : state_rel c l₁ l₂ s u4 none ls := keep _ h3 (by decide)
  let u5 := set_var 13 (Word (word_extract 31 0 a)) u4
  have h5 : state_rel c l₁ l₂ s u5 none ls := keep _ h4 (by decide)
  let u6 := set_var 21 (Word (word_extract 63 32 b)) u5
  have h6 : state_rel c l₁ l₂ s u6 none ls := keep _ h5 (by decide)
  let u7 := set_var 23 (Word (word_extract 31 0 b)) u6
  have h7 : state_rel c l₁ l₂ s u7 none ls := keep _ h6 (by decide)
  let u8 := set_var 31 (Word (word_extract 63 32 d)) u7
  have h8 : state_rel c l₁ l₂ s u8 none ls := keep _ h7 (by decide)
  let u9 := set_var 33 (Word (word_extract 31 0 d)) u8
  have h9 : state_rel c l₁ l₂ s u9 none ls := keep _ h8 (by decide)
  let u10 := set_fp_var 0 a u9
  have h10 : state_rel c l₁ l₂ s u10 none ls := fpKeep _ _ h9
  let u11 := set_fp_var 1 b u10
  have h11 : state_rel c l₁ l₂ s u11 none ls := fpKeep _ _ h10
  let u12 := set_fp_var 2 d u11
  have h12 : state_rel c l₁ l₂ s u12 none ls := fpKeep _ _ h11
  refine ⟨u12,h12,?_,?_,?_,?_⟩
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u10,u11,u12]
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u10,u11,u12]
  · simp [get_fp_var,set_fp_var,FLOOKUP,Aux.look_FUPDATE,u10,u11,u12]
  · intro q
    rw [evalSeqA e0]
    rw [evalSeqA e1]
    rw [evalSeqA e2]
    rw [evalSeqA (loadHi (t' := u3) (r := 15) (width h) p0 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3]) rfl rfl)]
    rw [evalSeqA (loadLo (t' := u4) (r := 15) (width h) p0 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4]) rfl rfl)]
    rw [evalSeqA (loadHi (t' := u5) (r := 17) (width h) p1 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5]) rfl rfl)]
    rw [evalSeqA (loadLo (t' := u6) (r := 17) (width h) p1 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6]) rfl rfl)]
    rw [evalSeqA (loadHi (t' := u7) (r := 19) (width h) p2 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7]) rfl rfl)]
    rw [evalSeqA (loadLo (t' := u8) (r := 19) (width h) p2 (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8]) rfl rfl)]
    rw [fpThen (from32 (u := u9) (a := a) (i := 13) (j := 11) 0 hd join (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8,u9]) (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8,u9]))]
    rw [fpThen (from32 (u := u10) (a := b) (i := 23) (j := 21) 1 hd join (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10]) (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10]))]
    rw [fpThen (from32 (u := u11) (a := d) (i := 33) (j := 31) 2 hd join (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11]) (by simp [get_var,set_var,set_fp_var,Aux.lookup_insert,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11]))]

theorem retCmp {t' : state α γ ffi} {dest : Nat} (b : Prop) (h : state_rel c l₁ l₂ s u none ls)
    (p : Post s s₂ 0) :
    Done c l₁ l₂ s₂ t' ls dest (dataSem.Boolv b)
      (evaluate (.Assign (adjust_var dest) (ShiftVar (dimindex α) .Lsl 3 1),
        set_var 3 (Word (if b then 1 else 0)) u)) := by
  let t₁ := set_var 3 (Word (if b then 1 else 0)) u
  have hr : state_rel c l₁ l₂ s t₁ none ls := keep _ h (by decide)
  have he : word_exp t₁ (ShiftVar (dimindex α) .Lsl 3 1) =
      some (Word (n2w (if b then 2 else 0))) := by
    have hx := data_to_word_assign_commonProof.word_exp_ShiftVar_bits (dimindex α) t₁ .Lsl 3 1 rfl
    rw [hx]
    simp only [t₁,set_var,Aux.lookup_insert_same,OPTION_MAP]
    by_cases hb : b
    · simp only [hb,↓reduceIte]
      apply congrArg some
      apply congrArg Word
      apply BitVec.eq_of_toNat_eq
      rcases good h with hd|hd <;> simp [word_lsl, n2w, BitVec.toNat_shiftLeft,hd]
    · simp [hb,word_lsl,n2w]
  erw [evalA he]
  apply done
  apply imm hr p
  exact data_to_word_memoryProof.memory_rel_Boolv _ _ _ _ _ _ _ _ _ _ _
    ⟨relMem hr,good h,fun hb => by simp [hb],fun hb => by simp [hb]⟩

end Aux.M19PartC
