import CakeML.Aux.M19PartC.Eval
import CakeML.Prelude.M19Library

noncomputable section
open Classical HOL wordLang wordSem data_to_word sptree semanticPrimitivesProps
namespace Aux.M19PartC
variable {α C F : Type} {t : state α C F}

open data_to_word_gcProof data_to_word_memoryProof data_to_word_assign_commonProof
open closLang (WordOp WordShift WordShiftVar FP_bop FP_uop FP_top FP_cmp)
open dataSem (v do_app do_word_app)
open semanticPrimitives (Rval)
open ast (W8 W64)
variable {γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
open backendProps (option_le)
open stackLang (Globals NextFree HeapLength)
open data_space (op_space_req)

variable {c : config} {s s₂ : dataSem.state γ ffi} {u : state α γ ffi}
  {l₁ l₂ : Nat} {ls : List (Nat × Nat)} {args : List Nat} {vals : List v} {y : v}

structure Post (s s₂ : dataSem.state γ ffi) (k : Nat) : Prop where
  room : k ≤ s.space
  form : s₂ = {s with space := s.space-k, stack_max := s₂.stack_max, safe_for_space := s₂.safe_for_space}
  stack : option_le s.stack_max s₂.stack_max

theorem transLe {a b d : Option Nat} (h : option_le a b) (g : option_le b d) : option_le a d := by
  cases a <;> cases b <;> cases d <;> simp [option_le] at * <;> omega

theorem maxLe (a b : Option Nat) : option_le a (OPTION_MAP2 MAX a b) := by
  cases a <;> cases b <;> simp [option_le, OPTION_MAP2, MAX] <;> split <;> omega

theorem names {w : closLang.word_op} {n : Option (spt Unit)} {x : dataSem.state γ ffi}
    (h : ¬ dataLang.op_requires_names (WordOp w) = (n = none)) (g : dataSem.cut_state_opt n s = some x) :
    n = none ∧ x = s := by
  simp [dataLang.op_requires_names, dataLang.op_space_reset] at h
  subst n
  exact ⟨rfl, (Option.some.inj g).symm⟩

theorem space {w : closLang.word_op} {k : Nat} {x : dataSem.state γ ffi}
    (req : op_space_req (WordOp w) (LENGTH vals) = k)
    (h : dataSem.do_space (WordOp w) vals s = some x) :
    k ≤ s.space ∧ x = {s with space := s.space-k} := by
  simp only [dataSem.do_space, dataLang.op_space_reset, ↓reduceIte, req, dataSem.consume_space] at h
  split at h
  · rename_i hk; rw [hk]
    exact ⟨Nat.zero_le _, (Option.some.inj h).symm⟩
  · split at h
    · contradiction
    · exact ⟨by omega, (Option.some.inj h).symm⟩

theorem prep {w : closLang.word_op} {k : Nat}
    (req : op_space_req (WordOp w) (LENGTH vals) = k)
    (h : do_app (WordOp w) vals s = Rval (y,s₂)) :
    do_word_app w vals = some y ∧ Post s s₂ k ∧
      (s₂.safe_for_space → dataSem.lim_safe s.limits (WordOp w) vals) := by
  have hf : ¬ IN (WordOp w) (LIST_TO_SET [closLang.IntOp closLang.Greater, closLang.IntOp closLang.GreaterEq]) := by
    simp [IN, LIST_TO_SET]
  rw [do_app, if_neg (by simp), if_neg hf] at h
  cases he : dataSem.do_space (WordOp w) vals s with
  | none => rw [he] at h; contradiction
  | some x =>
    rw [he] at h
    obtain ⟨hr, rfl⟩ := space req he
    let a := dataSem.do_stack (WordOp w) vals
      (dataSem.do_lim_safe {s with space := s.space-k} (WordOp w) vals)
    change (match do_word_app w vals with
      | none => semanticPrimitives.Rerr (.Rabort .Rtype_error)
      | some z => Rval (z,a)) = Rval (y,s₂) at h
    cases hv : do_word_app w vals with
    | none => rw [hv] at h; contradiction
    | some z =>
      rw [hv] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (semanticPrimitives.result.Rval.inj h)
      exact ⟨rfl, ⟨hr,rfl,maxLe _ _⟩, fun hs => hs.1.1⟩

theorem getCons {x : v} {l : List v}
    (h : dataSem.get_vars args s.locals = some (x::l)) :
    ∃ i is, args = i::is ∧ dataSem.get_var i s.locals = some x ∧ dataSem.get_vars is s.locals = some l := by
  cases args with
  | nil => simp [dataSem.get_vars] at h
  | cons i is =>
    rw [dataSem.get_vars] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨_,_,rfl,by assumption,by assumption⟩

theorem getNil (h : dataSem.get_vars args s.locals = some []) : args = [] := by
  cases args
  · rfl
  · rw [dataSem.get_vars] at h
    split at h <;> try contradiction
    split at h <;> simp at h

def Env (s : dataSem.state γ ffi) (u : state α γ ffi) :=
  (data_to_word_gcProof.the_global s.global, FAPPLY u.store Globals) :: flat s.stack u.stack

def RelMem (c : config) (s : dataSem.state γ ffi) (u : state α γ ffi)
    (a : List (v × word_loc α)) :=
  memory_rel c u.be (THE s.tstamps) s.refs s.space u.store u.memory u.mdomain
    (a ++ (join_env_locals s.locals u.locals ++ Env s u))

theorem relMem (h : state_rel c l₁ l₂ s u none ls) : RelMem c s u [] := by
  rw [state_rel_thm] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm⟩ := h
  simpa only [RelMem, Env, join_env_locals, APPEND, List.nil_append, List.append_assoc,
    List.cons_append] using hm

theorem width (h : state_rel c l₁ l₂ s u none ls) : asm.arch_width_bits c.arch_width = dimindex α :=
  memory_rel_arch_width _ _ _ _ _ _ _ _ _ (relMem h)

theorem good (h : state_rel c l₁ l₂ s u none ls) : misc.good_dimindex α :=
  h.2.2.2.2.2.2.2.1

theorem shLen (h : state_rel c l₁ l₂ s u none ls) : shift_length c < dimindex α :=
  h.2.2.2.2.2.2.2.2.1

theorem getWord (h : state_rel c l₁ l₂ s u none ls) {i : Nat} {a : word64}
    (ha : dataSem.get_var i s.locals = some (.Word64 a)) :
    ∃ p, get_var (adjust_var i) u = some p ∧ RelMem c s u [(.Word64 a,p)] := by
  obtain ⟨p,hp⟩ := state_rel_get_var_IMP _ _ _ _ _ _ _ _ _ h ha
  exact ⟨p,hp,memory_rel_get_var_IMP i _ u _ _ s _ (Env s u) _ _ _ _ _ ⟨relMem h,ha,hp⟩⟩
def Done (c : config) (l₁ l₂ : Nat) (s₂ : dataSem.state γ ffi) (u : state α γ ffi)
    (ls : List (Nat × Nat)) (dest : Nat) (y : v) (out : Option (result α) × state α γ ffi) : Prop :=
  ∃ q r, out = (q,r) ∧
    (q = some NotEnoughSpace → r.ffi = u.ffi ∧ option_le r.stack_max s₂.stack_max ∧
      (¬ c.gc_kind = .None → ¬s₂.safe_for_space)) ∧
    (¬ q = some NotEnoughSpace → state_rel c l₁ l₂ (dataSem.set_var dest y s₂) r none ls ∧ q = none)

theorem done {r : state α γ ffi} {dest : Nat}
    (h : state_rel c l₁ l₂ (dataSem.set_var dest y s₂) r none ls) :
    Done c l₁ l₂ s₂ u ls dest y (none,r) :=
  ⟨_,_,rfl,(fun e => nomatch e),fun _ => ⟨h,rfl⟩⟩

theorem give {dest k : Nat} (h : state_rel c l₁ l₂ s u none ls)
    (p : Post s s₂ k) (hf : ¬s₂.safe_for_space) :
    Done c l₁ l₂ s₂ u ls dest y (evaluate (GiveUp,u)) := by
  obtain ⟨r,he,hr,hu,hmax⟩ := evaluate_GiveUp2 _ _ _ _ _ _ h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := h
  exact ⟨_,r,he,fun _ => ⟨hr.trans hu.symm,transLe hmax (transLe hm p.stack),fun _ => hf⟩,
    fun e => (e rfl).elim⟩

theorem limits (h : state_rel c l₁ l₂ s u none ls) :
    s.limits.length_limit = c.len_size ∧ s.limits.arch_64_bit = (dimindex α = 64) ∧
    s.limits.has_fp_ops = c.has_fp_ops ∧ s.limits.has_fp_tops = c.has_fp_tern := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_⟩ := h
  exact ⟨hl.2.1,hl.2.2.1,hl.2.2.2.2.2⟩

theorem same (h : state_rel c l₁ l₂ s u none ls) {l : spt (word_loc α)}
    (he : ∀ i, EVEN i → lookup i l = lookup i u.locals) (fp : fmap Nat word64) :
    state_rel c l₁ l₂ s {u with locals := l, fp_regs := fp} none ls := by
  have hi : inter l (data_to_word_gcProof.adjust_set s.locals) =
      inter u.locals (data_to_word_gcProof.adjust_set s.locals) :=
    Aux.M12PartC.inter_congr fun i hi => he i (domain_adjust_set_EVEN i _ hi)
  unfold state_rel at *
  obtain ⟨a,b,d,e,f,g,j,k,m,n,o,r,vv,z,w,x,y,t1,t2,t3,t4⟩ := h
  refine ⟨a,b,d,e,f,g,j,k,m,n,o,fun hn => (he 0 (by trivial)).trans (r hn),?_,z,w,x,y,t1,t2,t3,?_⟩
  · intro i h'
    change IS_SOME (lookup _ l)
    rw [he _ (EVEN_adjust_var i)]
    exact vv i h'
  · simpa only [hi] using t4

theorem insertDom {l : spt (word_loc α)} {dest : Nat}
    (h : ∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) l))
    (hd : IS_SOME (lookup (adjust_var dest) l)) (n : Nat)
    (hn : IS_SOME (lookup n (sptree.insert dest y s.locals))) :
    IS_SOME (lookup (adjust_var n) l) := by
  rw [Aux.lookup_insert] at hn
  split at hn
  · subst n; exact hd
  · exact h n hn

theorem imm {dest : Nat} {w : word_loc α} (h : state_rel c l₁ l₂ s u none ls)
    (p : Post s s₂ 0) (hm : RelMem c s u [(y,w)]) :
    state_rel c l₁ l₂ (dataSem.set_var dest y s₂) (set_var (adjust_var dest) w u) none ls := by
  have hm' := memory_rel_insert c u.be (THE s.tstamps) s.refs s.space u.store u.memory u.mdomain
    y w s.locals u.locals (Env s u) dest hm
  rw [state_rel_thm] at h ⊢
  obtain ⟨a,b,d,e,f,g,j,k,m,n,o,r,vv,z,t',x,st,t1,t2,t3,_⟩ := h
  rw [p.form]
  refine ⟨a,b,d,e,f,g,j,k,m,n,o,?_,?_,z,t',x,transLe st p.stack,t1,t2,t3,?_⟩
  · intro hn
    simp [set_var, Aux.lookup_insert, adjust_var, r hn]
  · apply insertDom (s := s)
    · intro i hi
      simp only [set_var, Aux.lookup_insert]
      split
      · exact by simp [IS_SOME]
      · exact vv i hi
    · simp [set_var, Aux.lookup_insert, IS_SOME]
  · simpa only [Env, dataSem.set_var, set_var, APPEND, List.nil_append, List.append_assoc,
      List.cons_append] using hm'

theorem written {dest : Nat} {a : word64} {nf : word_loc α} {m' : word α → word_loc α}
    {l : spt (word_loc α)} {k : Nat}
    (h : state_rel c l₁ l₂ s u none ls) (p : Post s s₂ 3) (hk : k ≤ 3)
    (hm : memory_rel c u.be (THE s.tstamps) s.refs (s.space-k) (FUPDATE u.store (NextFree,nf))
      m' u.mdomain (join_env_locals (sptree.insert dest (.Word64 a) s.locals) l ++ Env s u))
    (hv : ∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) l))
    (hd : IS_SOME (lookup (adjust_var dest) l)) (hz : lookup 0 l = lookup 0 u.locals) :
    state_rel c l₁ l₂ (dataSem.set_var dest (.Word64 a) s₂)
      {u with locals := l, store := FUPDATE u.store (NextFree,nf), memory := m'} none ls := by
  have hm' := memory_rel_less_space _ _ _ _ _ _ _ _ _ (s.space-3) ⟨hm,by omega⟩
  rw [state_rel_thm] at h ⊢
  obtain ⟨a1,b,d,e,f,g,j,k',m,n,o,r,_,z,t',x,st,t1,t2,t3,_⟩ := h
  rw [p.form]
  refine ⟨a1,b,d,e,f,g,?_,k',m,n,?_,fun hr => hz.trans (r hr),insertDom hv hd,
    z,t',x,transLe st p.stack,t1,t2,?_,?_⟩
  · simp only [dataSem.set_var, code_oracle_rel_NextFree]; exact j
  · simpa [EVERY, IN, FDOM, Aux.look_FUPDATE] using o
  · simpa [dataSem.set_var, FLOOKUP, Aux.look_FUPDATE] using t3
  · simpa [Env, join_env_locals, dataSem.set_var, APPEND, FAPPLY, Aux.look_FUPDATE] using hm'

theorem specSome {β : Type} {P : β → Prop} {x : β} (h : option_some P = some x) : P x := by
  unfold option_some at h
  split at h
  · rename_i e
    cases h
    exact Classical.epsilon_spec e
  · contradiction

theorem inv_assign_WordShiftW64 (sh : ast.shift) (m : Nat) (h : do_word_app (WordShift W64 sh m) vals = some y) :
    ∃ a : word64, vals = [.Word64 a] ∧
      y = .Word64 (shift_lookup sh a m) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases xs with
  | cons => cases z <;> first | contradiction | (cases z' <;> contradiction)
  | nil =>
    cases z <;> try (change (none : Option v) = some y at h; contradiction)
    rename_i a
    exact ⟨a,rfl,(Option.some.inj h).symm⟩

theorem inv_assign_WordShiftVarW64 (sh : ast.shift) (h : do_word_app (WordShiftVar W64 sh) vals = some y) :
    ∃ a b : word64, vals = [.Word64 a, .Word64 b] ∧
      y = .Word64 (shift_lookup sh a (w2n b)) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  rcases xs with _|⟨z',xs⟩
  · cases z <;> contradiction
  cases xs with
  | cons => cases z <;> first | contradiction | (cases z' <;> contradiction)
  | nil =>
    cases z <;> try (change (none : Option v) = some y at h; contradiction)
    rename_i a
    cases z' <;> try (change (none : Option v) = some y at h; contradiction)
    rename_i b
    exact ⟨a,b,rfl,(Option.some.inj h).symm⟩

theorem inv_assign_FP_uop (f : fpSem.fp_uop) (h : do_word_app (FP_uop f) vals = some y) :
    ∃ a : word64, vals = [.Word64 a] ∧
      y = .Word64 (fpSem.fp_uop_comp f a) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i a
  cases xs with
  | cons => change (none : Option v) = some y at h; contradiction
  | nil =>
    exact ⟨a,rfl,(Option.some.inj h).symm⟩

theorem inv_assign_FP_bop (f : fpSem.fp_bop) (h : do_word_app (FP_bop f) vals = some y) :
    ∃ a b : word64, vals = [.Word64 a, .Word64 b] ∧
      y = .Word64 (fpSem.fp_bop_comp f a b) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i a
  rcases xs with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i b
  cases xs with
  | cons => change (none : Option v) = some y at h; contradiction
  | nil =>
    exact ⟨a,b,rfl,(Option.some.inj h).symm⟩

theorem inv_assign_FP_top (f : fpSem.fp_top) (h : do_word_app (FP_top f) vals = some y) :
    ∃ a b d : word64, vals = [.Word64 a, .Word64 b, .Word64 d] ∧
      y = .Word64 (fpSem.fp_top_comp f a b d) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i a
  rcases xs with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i b
  rcases xs with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i d
  cases xs with
  | cons => change (none : Option v) = some y at h; contradiction
  | nil =>
    exact ⟨a,b,d,rfl,(Option.some.inj h).symm⟩

theorem inv_assign_FP_cmp (f : fpSem.fp_cmp_t) (h : do_word_app (FP_cmp f) vals = some y) :
    ∃ a b : word64, vals = [.Word64 a, .Word64 b] ∧
      y = dataSem.Boolv (fpSem.fp_cmp_comp f a b) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i a
  rcases xs with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  cases z <;> try (change (none : Option v) = some y at h; contradiction)
  rename_i b
  cases xs with
  | cons => change (none : Option v) = some y at h; contradiction
  | nil =>
    exact ⟨a,b,rfl,(Option.some.inj h).symm⟩

theorem inv_assign_WordShiftVarW8 (sh : ast.shift) (h : do_word_app (WordShiftVar W8 sh) vals = some y) :
    ∃ a b : word (Fin 8), vals = [.Number (int_of_num (w2n a)), .Number (int_of_num (w2n b))] ∧
      y = .Number (int_of_num (w2n (shift_lookup sh a (w2n b)))) := by
  rcases vals with _|⟨z,xs⟩
  · change (none : Option v) = some y at h; contradiction
  rcases xs with _|⟨z',xs⟩
  · cases z <;> contradiction
  cases xs with
  | cons => cases z <;> first | contradiction | (cases z' <;> contradiction)
  | nil =>
    cases z <;> try (change (none : Option v) = some y at h; contradiction)
    rename_i a
    cases z' <;> try (change (none : Option v) = some y at h; contradiction)
    rename_i b
    rw [do_word_app] at h
    split at h
    · contradiction
    · rename_i z hz
      obtain ⟨i,j⟩ := z
      obtain ⟨rfl,rfl⟩ := specSome hz
      exact ⟨i,j,rfl,(Option.some.inj h).symm⟩

theorem avail (h : state_rel c l₁ l₂ s u none ls) :
    ∀ i, IS_SOME (lookup i s.locals) → IS_SOME (lookup (adjust_var i) u.locals) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem recover {a : word64} (d : dimindex α = 64) : w2w (w2w a : word α) = a := by
  apply BitVec.eq_of_toNat_eq
  have hb := a.isLt
  simp only [d64] at hb
  simp only [w2w, n2w, w2n, BitVec.toNat_ofNat, d, d64]
  omega

def Writes (c : config) (s : dataSem.state γ ffi) (u : state α γ ffi)
    (dest : Nat) (a : word64) (p : prog) (k : Nat) : Prop :=
  ∃ nf m' l, ∃ _ : Unit,
    evaluate (p,u) = (none, {u with locals := l, store := FUPDATE u.store (NextFree,nf), memory := m'}) ∧
    memory_rel c u.be (THE s.tstamps) s.refs (s.space-k) (FUPDATE u.store (NextFree,nf))
      m' u.mdomain (join_env_locals (sptree.insert dest (.Word64 a) s.locals) l ++ Env s u) ∧
    (∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) l)) ∧
    IS_SOME (lookup (adjust_var dest) l) ∧ lookup 0 l = lookup 0 u.locals

def Store64 (c : config) (s : dataSem.state γ ffi) (u : state α γ ffi) (dest src header : Nat) :=
  ∀ (t : state α γ ffi) (w : word α),
    (RelMem c s t [] ∧ get_var src t = some (Word w) ∧ shift_length c < dimindex α ∧ src ≠ 1 ∧
      1 < s.space ∧ dimindex α = 64 ∧ encode_header c word64_tag 1 = some header ∧
      ∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) t.locals)) →
    Writes c s t dest (w2w w) (WriteWord64 c header dest src) 2

def Store32 (c : config) (s : dataSem.state γ ffi) (u : state α γ ffi) (dest lo hi header : Nat) :=
  ∀ (t : state α γ ffi) (w : word64),
    (RelMem c s t [] ∧ get_var lo t = some (Word (word_extract 31 0 w)) ∧
      get_var hi t = some (Word (word_extract 63 32 w)) ∧ shift_length c < dimindex α ∧ lo ≠ 1 ∧ hi ≠ 1 ∧
      2 < s.space ∧ dimindex α = 32 ∧ encode_header c word64_tag 2 = some header ∧
      ∀ n, IS_SOME (lookup n s.locals) → IS_SOME (lookup (adjust_var n) t.locals)) →
    Writes c s t dest w (WriteWord64_on_32 c header dest lo hi) 3

theorem finish {t' : state α γ ffi} {k dest : Nat} {a : word64} {p : prog}
    (h : state_rel c l₁ l₂ s t' none ls) (post : Post s s₂ 3) (hk : k ≤ 3)
    (hw : Writes c s t' dest a p k) :
    Done c l₁ l₂ s₂ u ls dest (.Word64 a) (evaluate (p,t')) := by
  obtain ⟨nf,m',l,_,he,hm,hv,hd,hz⟩ := hw
  rw [he]
  exact done (written h post hk hm hv hd hz)

theorem finish64 {dest src header : Nat} {a : word64} {t' : state α γ ffi}
    (h : state_rel c l₁ l₂ s t' none ls) (post : Post s s₂ 3) (d : dimindex α = 64)
    (hh : encode_header c word64_tag 1 = some header)
    (hw : Store64 c s u dest src header) (hne : src ≠ 1)
    (hv : get_var src t' = some (Word (w2w a))) :
    Done c l₁ l₂ s₂ u ls dest (.Word64 a) (evaluate (WriteWord64 c header dest src,t')) := by
  have hwr := hw t' (w2w a) ⟨relMem h,hv,shLen h,hne,Nat.lt_of_succ_lt post.room,d,hh,avail h⟩
  rw [recover d] at hwr
  exact finish h post (by decide : 2 ≤ 3) hwr

theorem finish32 {dest lo hi header : Nat} {a : word64} {t' : state α γ ffi}
    (h : state_rel c l₁ l₂ s t' none ls) (post : Post s s₂ 3) (d : dimindex α = 32)
    (hh : encode_header c word64_tag 2 = some header)
    (hw : Store32 c s u dest lo hi header) (hl : lo ≠ 1) (hh' : hi ≠ 1)
    (hv : get_var lo t' = some (Word (word_extract 31 0 a)))
    (hv' : get_var hi t' = some (Word (word_extract 63 32 a))) :
    Done c l₁ l₂ s₂ u ls dest (.Word64 a) (evaluate (WriteWord64_on_32 c header dest lo hi,t')) :=
  finish h post (by decide : 3 ≤ 3)
    (hw t' a ⟨relMem h,hv,hv',shLen h,hl,hh',post.room,d,hh,avail h⟩)

theorem addr {i : Nat} {w a : word α} (h : state_rel c l₁ l₂ s u none ls)
    (hv : get_var (adjust_var i) u = some (Word w))
    (ha : data_to_word_memoryProof.get_real_addr c u.store w = some a) :
    word_exp u (real_addr c (adjust_var i)) = some (Word a) := by
  have hx := word_exp_real_addr c u w a i ⟨ha,shLen h,good h,width h,hv⟩ w
  have hn : adjust_var i ≠ 1 := by unfold adjust_var; omega
  simp only [real_addr] at hx ⊢
  by_cases h1 : asm.arch_shift c.arch_width = shift_length c ∧ c.len_bits = 0 ∧ c.tag_bits = 0 <;>
    by_cases h2 : asm.arch_shift c.arch_width ≤ c.pad_bits + 1 <;>
    simpa only [h1,h2,and_self, ↓reduceIte, word_exp, ShiftN, get_var, Aux.lookup_insert,
      get_store, List.map, if_neg hn] using hx

def loadAt (c : config) (e : exp) (n : Nat) : exp :=
  .Load (.Op .Add [e,.Const (Int.ofNat n)])

theorem load {x y z : word α} {e : exp} {n : Nat} (he : word_exp u e = some (Word x))
    (hn : n2w n = y) (hd : IN (word_add x y) u.mdomain) (hm : u.memory (word_add x y) = Word z) :
    word_exp u (loadAt c e n) = some (Word z) := by
  have ha : word_op .Add [x,y] = some (word_add x y) := by simp [word_op,word_add,n2w]
  change u.mdomain _ at hd
  simp only [loadAt,word_exp,he,numI,hn,List.map,the_words,ha,Option.map,mem_load,if_pos hd,hm]

theorem get64 {i : Nat} {a : word64} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a)) (d : dimindex α = 64) :
    word_exp u (loadAt c (real_addr c (adjust_var i)) (asm.arch_bytes c.arch_width)) =
      some (Word (w2w a)) := by
  obtain ⟨p,hp,hm⟩ := getWord h ha
  obtain ⟨ptr,x,w,rfl,hx,_,_,_,_,_,hd,hw⟩ :=
    memory_rel_Word64_IMP _ _ _ _ _ _ _ _ a p _ ⟨hm,good h⟩
  rw [if_neg (by omega)] at hw
  have he : (word_extract 63 0 a : word α) = w2w a := by
    apply BitVec.eq_of_toNat_eq
    have hb := a.isLt
    simp only [d64] at hb
    simp only [word_extract, word_bits, w2w, w2n, n2w, BitVec.toNat_ofNat,BITS,d,d64]
    omega
  rw [← he]
  exact load (addr h hp hx) (arch_bytes_word c (width h)) hd hw.1

structure PairAt (c : config) (u : state α γ ffi) (x : word α) (a : word64) : Prop where
  hi : IN (word_add x bytes_in_word) u.mdomain
  hiVal : u.memory (word_add x bytes_in_word) = Word (word_extract 63 32 a)
  lo : IN (word_add x (word_lsl bytes_in_word 1)) u.mdomain
  loVal : u.memory (word_add x (word_lsl bytes_in_word 1)) = Word (word_extract 31 0 a)

theorem get32 {i : Nat} {a : word64} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a)) (d : dimindex α = 32) :
    ∃ x, word_exp u (real_addr c (adjust_var i)) = some (Word x) ∧ PairAt c u x a := by
  obtain ⟨p,hp,hm⟩ := getWord h ha
  obtain ⟨ptr,x,w,rfl,hx,_,_,_,_,_,hd,hw⟩ :=
    memory_rel_Word64_IMP _ _ _ _ _ _ _ _ a p _ ⟨hm,good h⟩
  rw [if_pos (by omega)] at hw
  exact ⟨x,addr h hp hx,hd,hw.1,hw.2.1,hw.2.2.1⟩

theorem bytes2 (h : asm.arch_width_bits c.arch_width = dimindex α) :
    (n2w (2*asm.arch_bytes c.arch_width) : word α) = word_lsl bytes_in_word 1 := by
  rw [← arch_bytes_word c h]
  apply BitVec.eq_of_toNat_eq
  simp only [word_lsl, n2w, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_comm 2, Nat.mod_mul_mod]

theorem loadHi {t' : state α γ ffi} {x : word α} {a : word64} {r : Nat} (h : asm.arch_width_bits c.arch_width = dimindex α)
    (hp : PairAt c u x a) (hr : lookup r t'.locals = some (Word x))
    (hmem : t'.memory = u.memory) (hdom : t'.mdomain = u.mdomain) :
    word_exp t' (loadAt c (.Var r) (asm.arch_bytes c.arch_width)) =
      some (Word (word_extract 63 32 a)) := by
  apply load (x := x) (y := bytes_in_word) (hn := arch_bytes_word c h)
  · rw [word_exp]; exact hr
  · rw [hdom]; exact hp.hi
  · rw [hmem]; exact hp.hiVal

theorem loadLo {t' : state α γ ffi} {x : word α} {a : word64} {r : Nat} (h : asm.arch_width_bits c.arch_width = dimindex α)
    (hp : PairAt c u x a) (hr : lookup r t'.locals = some (Word x))
    (hmem : t'.memory = u.memory) (hdom : t'.mdomain = u.mdomain) :
    word_exp t' (loadAt c (.Var r) (2*asm.arch_bytes c.arch_width)) =
      some (Word (word_extract 31 0 a)) := by
  apply load (x := x) (y := word_lsl bytes_in_word 1) (hn := bytes2 h)
  · rw [word_exp]; exact hr
  · rw [hdom]; exact hp.lo
  · rw [hmem]; exact hp.loVal

theorem byteSmall (h : misc.good_dimindex α) (a : word (Fin 8)) :
    small_int (dimindex α) (int_of_num (w2n a)) := by
  have hb := a.isLt
  simp only [d8] at hb
  rcases h with h|h <;> simp only [small_int,h,int_of_num,w2n, Int.ofNat_eq_natCast] <;> omega

theorem byteDown (h : misc.good_dimindex α) (a : word (Fin 8)) :
    word_lsr (word_lsl (w2w a : word α) 1) 1 = n2w (w2n a) := by
  have hb := a.isLt
  simp only [d8] at hb
  apply BitVec.eq_of_toNat_eq
  rcases h with h|h <;>
    simp only [word_lsr, word_lsl, w2w, w2n, n2w, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,h] <;> omega

theorem byteLoad {i : Nat} {a : word (Fin 8)} (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Number (int_of_num (w2n a)))) :
    lookup (adjust_var i) u.locals = some (Word (data_to_word_memoryProof.Smallnum (int_of_num (w2n a)))) :=
  (state_rel_get_var_Number_IMP (δ := Unit) c l₁ l₂ s u none ls i _ ⟨h,ha,byteSmall (good h) a⟩).choose_spec

theorem bytePut {dest : Nat} (a : word (Fin 8)) (h : state_rel c l₁ l₂ s u none ls)
    (p : Post s s₂ 0) :
    state_rel c l₁ l₂ (dataSem.set_var dest (.Number (int_of_num (w2n a))) s₂)
      (set_var (adjust_var dest) (Word (data_to_word_memoryProof.Smallnum (int_of_num (w2n a)))) u)
      none ls :=
  imm h p (IMP_memory_rel_Number _ _ _ _ _ _ _ _ _ _ ⟨good h,byteSmall (good h) a,relMem h⟩)

theorem evalThen {p q : prog} {u' : state α γ ffi} (h : evaluate (p,u) = (none,u'))
    (hc : u'.clock = u.clock := by rfl) (hd : u'.termdep = u.termdep := by rfl) :
    evaluate (.Seq p q,u) = evaluate (q,u') := by
  rw [evaluate]
  simp only [h,wordSem.fix_clock,← hc,← hd,Nat.min_self,↓reduceIte]

theorem evalSeqA {e : exp} {v : Nat} {w : word α} {q : prog}
    (h : word_exp u e = some (Word w)) :
    evaluate (.Seq (.Assign v e) q,u) = evaluate (q,set_var v (Word w) u) :=
  evalThen (evalA h)

theorem keep {i : Nat} (w : word_loc α) (h : state_rel c l₁ l₂ s u none ls)
    (hi : i%2 = 1) : state_rel c l₁ l₂ s (set_var i w u) none ls :=
  same h (l := sptree.insert i w u.locals) (fun j hj => by
    rw [Aux.EVEN_iff] at hj; rw [Aux.lookup_insert, if_neg (by omega)]) u.fp_regs

theorem header1 (h : state_rel c l₁ l₂ s u none ls) (d : dimindex α = 64) :
    ∃ n, encode_header c word64_tag 1 = some n := by
  obtain ⟨h0,hs⟩ := memory_rel_len_size _ _ _ _ _ _ _ _ _ (relMem h)
  change c.len_size ≠ 0 at h0
  change c.len_size + 9 < dimindex α at hs
  have h1 : 2^4 ≤ 2^(64-c.len_size-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^1 ≤ 2^c.len_size := Nat.pow_le_pow_right (by decide) (by omega)
  unfold encode_header word64_tag
  rw [width h,d, if_pos (by omega)]
  exact ⟨_,rfl⟩

theorem header2 (h : state_rel c l₁ l₂ s u none ls) (d : dimindex α = 32)
    (hl : 1 < c.len_size) : ∃ n, encode_header c word64_tag 2 = some n := by
  obtain ⟨_,hs⟩ := memory_rel_len_size _ _ _ _ _ _ _ _ _ (relMem h)
  change c.len_size + 9 < dimindex α at hs
  have h1 : 2^4 ≤ 2^(32-c.len_size-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^2 ≤ 2^c.len_size := Nat.pow_le_pow_right (by decide) (by omega)
  unfold encode_header word64_tag
  rw [width h,d, if_pos (by omega)]
  exact ⟨_,rfl⟩

theorem castShift {α : Type} (sh : ast.shift) (c : word64) (k : Nat)
    (h : dimindex α = 64) : (w2w (shift_lookup sh c k) : word α) = shift_lookup sh (w2w c) k := by
  have he := h.trans d64.symm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases sh <;> simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror,
    castSame he, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_rotateRight, he]

theorem read64 {i : Nat} {a : word64} (r : Nat) (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a)) (d : dimindex α = 64) {q : prog} :
    evaluate (.Seq (LoadWord64 c r (adjust_var i)) q,u) =
      evaluate (q,set_var r (Word (w2w a)) u) := evalSeqA (get64 h ha d)

theorem read32 {i : Nat} {a : word64} (r hi lo : Nat) (h : state_rel c l₁ l₂ s u none ls)
    (ha : dataSem.get_var i s.locals = some (.Word64 a)) (d : dimindex α = 32)
    (hn : r ≠ hi) :
    ∃ x, ∀ q : prog, evaluate (.Seq (.Assign r (real_addr c (adjust_var i)))
      (.Seq (.Assign hi (loadAt c (.Var r) (asm.arch_bytes c.arch_width)))
        (.Seq (.Assign lo (loadAt c (.Var r) (2*asm.arch_bytes c.arch_width))) q)),u) =
      evaluate (q,set_var lo (Word (word_extract 31 0 a))
        (set_var hi (Word (word_extract 63 32 a)) (set_var r (Word x) u))) := by
  obtain ⟨x,he,hp⟩ := get32 h ha d
  refine ⟨x,?_⟩
  intro q
  let u₁ := set_var r (Word x) u
  let u₂ := set_var hi (Word (word_extract 63 32 a)) u₁
  have h1 := loadHi (t' := u₁) (r := r) (width h) hp (Aux.lookup_insert_same _ _ _) rfl rfl
  have h2 := loadLo (t' := u₂) (r := r) (width h) hp
    (by simp [u₂,u₁,set_var,Aux.lookup_insert,hn]) rfl rfl
  rw [evalSeqA he,evalSeqA h1,evalSeqA h2]

end Aux.M19PartC
