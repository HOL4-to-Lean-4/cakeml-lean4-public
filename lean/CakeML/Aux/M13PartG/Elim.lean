import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.WordElim
import CakeML.Aux.M8PartC.Fmap

/-! Dead code elimination for wordLang: an invariant on the code locations of a state, and the
independence of `evaluate` from unreachable code. -/

open Classical
noncomputable section
namespace Aux.M13PartG
open HOL wordLang wordSem Aux.M12PartC
open stackLang (store_name)

variable {α C F : Type} {R : Nat → Prop}

/-- the location (if any) satisfies `R` -/
def okv (R : Nat → Prop) : word_loc α → Prop
  | .Loc n _ => R n
  | .Word _ => True

def okL (R : Nat → Prop) (l : List (Nat × word_loc α)) : Prop := ∀ p, p ∈ l → okv R p.2

def okT (R : Nat → Prop) (t : num_map (word_loc α)) : Prop :=
  ∀ k v, sptree.lookup k t = some v → okv R v

def okF (R : Nat → Prop) : stack_frame α → Prop
  | .StackFrame _ e0 e _ => okL R e0 ∧ okL R e

def okS (R : Nat → Prop) (l : List (stack_frame α)) : Prop := ∀ f, f ∈ l → okF R f

def okM (R : Nat → Prop) (m : HOL.word α → word_loc α) (d : HOL.set (HOL.word α)) : Prop :=
  ∀ a, d a → okv R (m a)

def okSt (R : Nat → Prop) (st : fmap store_name (word_loc α)) : Prop :=
  ∀ k v, FLOOKUP st k = some v → okv R v

/-- all code locations of the state satisfy `R` -/
structure Inv (R : Nat → Prop) (s : state α C F) : Prop where
  loc : okT R s.locals
  sto : okSt R s.store
  stk : okS R s.stack
  mem : okM R s.memory s.mdomain

def okR (R : Nat → Prop) : Option (result α) → Prop
  | some (.Result _ ys) => ∀ y, y ∈ ys → okv R y
  | some (.Exception _ w) => okv R w
  | _ => True

/-- garbage collection does not introduce locations outside of `R` -/
def gcok (R : Nat → Prop) (g : gc_fun_type α store_name) : Prop :=
  ∀ sta mem mdom sto wl mem1 sto1 sta1,
    g (enc_stack sta, mem, mdom, sto) = some (wl, mem1, sto1) → dec_stack wl sta = some sta1 →
    okS R sta → okM R mem mdom → okSt R sto → okS R sta1 ∧ okM R mem1 mdom ∧ okSt R sto1

/-! ### Trees -/

theorem okT_LN : okT R (LN : num_map (word_loc α)) := by
  intro k v h; rw [Aux.lookup_LN] at h; cases h

theorem okT_insert {t : num_map (word_loc α)} (n : Nat) {v : word_loc α} (hv : okv R v) (h : okT R t) :
    okT R (sptree.insert n v t) := by
  intro k w hk
  rw [Aux.lookup_insert] at hk
  split at hk
  · cases hk; exact hv
  · exact h k w hk

theorem okT_delete {t : num_map (word_loc α)} (n : Nat) (h : okT R t) : okT R (sptree.delete n t) := by
  intro k w hk
  rw [Aux.lookup_delete] at hk
  split at hk
  · cases hk
  · exact h k w hk

theorem okT_union {a b : num_map (word_loc α)} (ha : okT R a) (hb : okT R b) : okT R (sptree.union a b) := by
  intro k v h
  rw [Aux.lookup_union] at h
  cases hl : sptree.lookup k a with
  | none => rw [hl] at h; exact hb k v h
  | some w => rw [hl] at h; cases h; exact ha k _ hl

theorem okT_inter {β : Type} {a : num_map (word_loc α)} (b : num_map β) (ha : okT R a) :
    okT R (sptree.inter a b) := by
  intro k v h
  rw [Aux.lookup_inter] at h
  cases hl : sptree.lookup k b with
  | none => rw [hl] at h; cases h
  | some w => rw [hl] at h; exact ha k v h

theorem okT_fromAList {l : List (Nat × word_loc α)} (h : okL R l) : okT R (sptree.fromAList l) := by
  intro k v hk
  rw [Aux.lookup_fromAList] at hk
  exact h _ (Aux.ALOOKUP_some_mem _ _ _ hk)

theorem okL_toAList {t : num_map (word_loc α)} (h : okT R t) : okL R (sptree.toAList t) := by
  intro p hp
  obtain ⟨k, v⟩ := p
  exact h k v ((mem_toAList t k v).1 hp)

theorem okL_perm {l l' : List (Nat × word_loc α)} (hp : l.Perm l') (h : okL R l') : okL R l :=
  fun p hm => h p (hp.mem_iff.1 hm)

theorem okT_fromList2 {l : List (word_loc α)} (h : ∀ y, y ∈ l → okv R y) : okT R (misc.fromList2 l) := by
  intro k v hk
  exact h v ((misc.fromList2_value v l () ()).2 ⟨k, hk⟩)

theorem okT_alist : ∀ (ns : List Nat) (ys : List (word_loc α)) {t : num_map (word_loc α)},
    (∀ y, y ∈ ys → okv R y) → okT R t → okT R (sptree.alist_insert ns ys t)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | n :: ns, y :: ys, _, hy, h =>
    okT_insert n (hy y (List.mem_cons_self ..))
      (okT_alist ns ys (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h)

theorem okT_cuts {ns : cutsets} {t : num_map (word_loc α)} {e : num_map (word_loc α) × num_map (word_loc α)}
    (h : okT R t) (hc : cut_envs ns t = some e) : okT R e.1 ∧ okT R e.2 := by
  unfold cut_envs cut_names at hc
  split at hc
  · rename_i h1 h2
    cases hc
    split at h1
    · cases h1
      split at h2
      · cases h2; exact ⟨okT_inter _ h, okT_inter _ h⟩
      · cases h2
    · cases h1
  · cases hc

theorem okT_cut {ns : cutsets} {t e : num_map (word_loc α)} (h : okT R t) (hc : cut_env ns t = some e) :
    okT R e := by
  unfold cut_env at hc
  rw [Option.map_eq_some_iff] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  obtain ⟨h1, h2⟩ := okT_cuts h hp
  exact okT_union h2 h1

/-! ### Memory and store -/

theorem okM_upd {m : HOL.word α → word_loc α} {d : HOL.set (HOL.word α)} (a : HOL.word α) {v : word_loc α}
    (hv : okv R v) (h : okM R m d) : okM R (HOL.UPDATE a v m) d := by
  intro b hb
  unfold HOL.UPDATE
  split
  · exact hv
  · exact h b hb

theorem okSt_upd {st : fmap store_name (word_loc α)} (k : store_name) {v : word_loc α}
    (hv : okv R v) (h : okSt R st) : okSt R (FUPDATE st (k,v)) := by
  intro j w hj
  change (if j = k then some v else st.look j) = some w at hj
  split at hj
  · cases hj; exact hv
  · exact h j w hj

theorem okSt_empty : okSt R (FEMPTY : fmap store_name (word_loc α)) := by
  intro k v h; cases h

theorem okM_byte {m m' : HOL.word α → word_loc α} {d : HOL.set (HOL.word α)} {be : Prop} {a : HOL.word α}
    {b : word8} (h : okM R m d) (hm : mem_store_byte_aux m d be a b = some m') : okM R m' d := by
  unfold mem_store_byte_aux at hm
  split at hm
  · split at hm
    · cases hm; exact okM_upd _ trivial h
    · cases hm
  · cases hm

theorem okM_32 {m m' : HOL.word α → word_loc α} {d : HOL.set (HOL.word α)} {be : Prop} {a : HOL.word α}
    {b : word32} (h : okM R m d) (hm : mem_store_32 m d be a b = some m') : okM R m' d := by
  unfold mem_store_32 at hm
  split at hm
  · split at hm
    · split at hm
      · cases hm; exact okM_upd _ trivial h
      · cases hm
    · cases hm
  · cases hm

theorem okM_bytes {m : HOL.word α → word_loc α} {d : HOL.set (HOL.word α)} {be : Prop} (h : okM R m d) :
    ∀ (bs : List word8) (a : HOL.word α), okM R (write_bytearray a bs m d be) d
  | [], _ => h
  | b :: bs, a => by
    rw [write_bytearray]
    split
    · rename_i m' hm; exact okM_byte (okM_bytes h bs (a+1)) hm
    · exact h

theorem okM_const {d : HOL.set (HOL.word α)} (off : HOL.word α) :
    ∀ (ws : List (Prop × HOL.word α)) (a : HOL.word α) {m : HOL.word α → word_loc α}, okM R m d →
      okM R (const_writes a off ws m) d
  | [], _, _, h => h
  | (_, _) :: ws, _, _, h => okM_const off ws _ (okM_upd _ trivial h)

/-! ### Expressions -/

theorem get_vars_ok {s : state α C F} (h : okT R s.locals) : ∀ (xs : List Nat) {ys : List (word_loc α)},
    get_vars xs s = some ys → ∀ y, y ∈ ys → okv R y
  | [], ys, hg, y, hy => by
    simp only [get_vars] at hg; cases hg; cases hy
  | x :: xs, ys, hg, y, hy => by
    simp only [get_vars] at hg
    split at hg
    · rename_i a as h1 h2
      cases hg
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h x _ h1
      · exact get_vars_ok h xs h2 y hy
    · cases hg

theorem word_exp_ok {s : state α C F} (h : Inv R s) (e : wordLang.exp) {v : word_loc α}
    (hv : word_exp s e = some v) : okv R v := by
  cases e with
  | Const => simp only [word_exp] at hv; cases hv; trivial
  | Var x => simp only [word_exp] at hv; exact h.loc _ _ hv
  | Lookup n => simp only [word_exp] at hv; exact h.sto _ _ hv
  | Load a =>
    simp only [word_exp] at hv
    split at hv
    · unfold mem_load at hv
      split at hv
      · rename_i hd; cases hv; exact h.mem _ hd
      · cases hv
    · cases hv
  | Op op es =>
    simp only [word_exp] at hv
    split at hv
    · rw [Option.map_eq_some_iff] at hv; obtain ⟨w, _, rfl⟩ := hv; trivial
    · cases hv
  | Shift sh a b =>
    simp only [word_exp] at hv
    split at hv
    · rw [Option.map_eq_some_iff] at hv; obtain ⟨w, _, rfl⟩ := hv; trivial
    · cases hv

/-! ### State operations -/

theorem Inv.setl {s : state α C F} (h : Inv R s) {l : num_map (word_loc α)} (hl : okT R l) :
    Inv R {s with locals := l} := ⟨hl, h.sto, h.stk, h.mem⟩

theorem Inv.setv {s : state α C F} (h : Inv R s) (n : Nat) {v : word_loc α} (hv : okv R v) :
    Inv R (set_var n v s) := h.setl (okT_insert n hv h.loc)

theorem Inv.setw {s : state α C F} (h : Inv R s) (n : Nat) (w : HOL.word α) :
    Inv R (set_var n (.Word w) s) := h.setv n trivial

theorem Inv.setm {s : state α C F} (h : Inv R s) {m : HOL.word α → word_loc α} (hm : okM R m s.mdomain) :
    Inv R {s with memory := m} := ⟨h.loc, h.sto, h.stk, hm⟩

theorem Inv.fp {s : state α C F} (h : Inv R s) (n : Nat) (w : word64) :
    Inv R (set_fp_var n w s) := ⟨h.loc, h.sto, h.stk, h.mem⟩

theorem Inv.flush {s : state α C F} (h : Inv R s) : Inv R (flush_state True s) := by
  rw [flush_true]
  exact ⟨okT_LN, okSt_empty, fun f hf => (by cases hf), h.mem⟩

theorem Inv.flushF {s : state α C F} (h : Inv R s) : Inv R (flush_state False s) := by
  rw [flush_false]
  exact ⟨okT_LN, h.sto, h.stk, h.mem⟩

theorem Inv.store {s : state α C F} (h : Inv R s) {a : HOL.word α} {w : word_loc α} {s1 : state α C F}
    (hw : okv R w) (hs : mem_store a w s = some s1) : Inv R s1 := by
  unfold mem_store at hs
  split at hs
  · cases hs; exact h.setm (okM_upd _ hw h.mem)
  · cases hs

theorem Inv.assign {s : state α C F} (h : Inv R s) {r : Nat} {e : wordLang.exp} {s1 : state α C F}
    (hs : assign r e s = some s1) : Inv R s1 := by
  unfold wordSem.assign at hs
  rw [Option.map_eq_some_iff] at hs
  obtain ⟨w, hw, rfl⟩ := hs
  exact h.setv _ (word_exp_ok h e hw)

theorem Inv.inst {s : state α C F} (h : Inv R s) {i : asm.inst} {s1 : state α C F}
    (hs : inst i s = some s1) : Inv R s1 := by
  cases i with
  | Skip => simp only [wordSem.inst] at hs; cases hs; exact h
  | Const r j => simp only [wordSem.inst] at hs; exact h.assign hs
  | Arith a =>
    cases a with
    | Binop => simp only [wordSem.inst] at hs; exact h.assign hs
    | Shift => simp only [wordSem.inst] at hs; exact h.assign hs
    | _ =>
      simp only [wordSem.inst] at hs
      split at hs
      · first
          | (cases hs; exact (h.setw _ _).setw _ _)
          | (split at hs
             · cases hs
             · first
                 | (cases hs; first | exact (h.setw _ _).setw _ _ | exact h.setw _ _)
                 | (split at hs
                    · cases hs; exact (h.setw _ _).setw _ _
                    · cases hs))
      · cases hs
  | Mem m r a =>
    obtain ⟨a, off⟩ := a
    cases m <;> simp only [wordSem.inst] at hs <;> (try cases hs) <;> split at hs <;> (try cases hs)
    · rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      unfold mem_load at hx
      split at hx
      · rename_i hd; cases hx; exact h.setv _ (h.mem _ hd)
      · cases hx
    · rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact h.setw _ _
    · rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact h.setw _ _
    · rename_i hg; exact h.store (h.loc _ _ hg) hs
    · rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact h.setm (okM_byte h.mem hx)
    · rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      exact h.setm (okM_32 h.mem hx)
  | FP f =>
    cases f with
    | FPMovToReg r1 r2 d =>
      simp only [wordSem.inst] at hs
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, _, rfl⟩ := hs
      split
      · exact h.setw _ _
      · exact (h.setw _ _).setw _ _
    | FPMovFromReg d r1 r2 =>
      simp only [wordSem.inst] at hs
      split at hs <;> split at hs <;> cases hs <;> exact h.fp _ _
    | FPToInt d1 d2 =>
      simp only [wordSem.inst] at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · split at hs
          · split at hs
            · cases hs; exact h.fp _ _
            · rw [Option.map_eq_some_iff] at hs
              obtain ⟨x, _, rfl⟩ := hs
              exact h.fp _ _
          · cases hs
    | FPFromInt d1 d2 =>
      simp only [wordSem.inst] at hs
      split at hs
      · rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, _, rfl⟩ := hs
        exact h.fp _ _
      · rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, _, rfl⟩ := hs
        exact h.fp _ _
    | _ =>
      simp only [wordSem.inst] at hs
      first
        | (split at hs
           · cases hs; first | exact h.setw _ _ | exact h.fp _ _
           · cases hs)
        | (rw [Option.map_eq_some_iff] at hs
           obtain ⟨x, _, rfl⟩ := hs
           exact h.fp _ _)

/-! ### The stack -/

theorem Inv.push {s : state α C F} (h : Inv R s) {envs : num_map (word_loc α) × num_map (word_loc α)}
    (he : okT R envs.1 ∧ okT R envs.2) (hd : Option (Nat × prog × Nat × Nat)) :
    Inv R (push_env envs hd s) := by
  refine ⟨h.loc, h.sto, ?_, h.mem⟩
  rw [push_stack]
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨okL_toAList he.1, okL_perm (e2l_perm _ _) (okL_toAList he.2)⟩
  · exact h.stk f hf

theorem okT_frame {e0 e : List (Nat × word_loc α)} (h0 : okL R e0) (h : okL R e) :
    okT R (sptree.union (sptree.fromAList e) (sptree.fromAList e0)) :=
  okT_union (okT_fromAList h) (okT_fromAList h0)

theorem Inv.pop {s t : state α C F} (h : Inv R s) (hp : pop_env s = some t) : Inv R t := by
  obtain ⟨⟨m, e0, e, o⟩, xs, hs, rfl⟩ := pop_inv hp
  have hk := h.stk
  rw [hs] at hk
  obtain ⟨h1, h2⟩ := hk _ (List.mem_cons_self ..)
  exact ⟨okT_frame h1 h2, h.sto, fun f hf => hk f (List.mem_cons_of_mem _ hf), h.mem⟩

theorem Inv.jump {s t : state α C F} {l1 l2 : Nat} (h : Inv R s) (hp : jump_exc s = some (t,l1,l2)) :
    Inv R t := by
  unfold jump_exc at hp
  split at hp
  · split at hp
    · rename_i m e0 e n a b xs hl
      cases hp
      obtain ⟨pre, hpre⟩ := lastn_suffix (s.handler + 1) s.stack
      have hk : okS R (LASTN (s.handler + 1) s.stack) := by
        intro f hf
        apply h.stk f
        rw [hpre]
        exact List.mem_append_right _ hf
      rw [hl] at hk
      obtain ⟨h1, h2⟩ := hk _ (List.mem_cons_self ..)
      exact ⟨okT_frame h1 h2, h.sto, fun f hf => hk f (List.mem_cons_of_mem _ hf), h.mem⟩
    · cases hp
  · cases hp

theorem Inv.gc {s t : state α C F} (h : Inv R s) (hg : gcok R s.gc_fun) (hp : gc s = some t) : Inv R t := by
  rw [gc_eq] at hp
  split at hp
  · cases hp
  · rename_i wl m st he
    rw [Option.map_eq_some_iff] at hp
    obtain ⟨stk, hs, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := hg _ _ _ _ _ _ _ _ he hs h.stk h.mem h.sto
    exact ⟨h.loc, h3, h1, h2⟩

theorem Inv.alloc {s : state α C F} (h : Inv R s) (hg : gcok R s.gc_fun) (w : HOL.word α) (names : cutsets) :
    Inv R (alloc w names s).2 ∧ okR R (alloc w names s).1 := by
  unfold wordSem.alloc
  split
  · exact ⟨h.flush, trivial⟩
  · rename_i envs he
    have h0 : Inv R (set_store store_name.AllocSize (.Word w) s) :=
      ⟨h.loc, okSt_upd _ trivial h.sto, h.stk, h.mem⟩
    have h1 := h0.push (okT_cuts h.loc he) none
    split
    · exact ⟨h.flush, trivial⟩
    · rename_i s1 hs1
      have h2 : Inv R s1 := h1.gc hg hs1
      split
      · exact ⟨h2.flush, trivial⟩
      · rename_i s2 hs2
        have h3 := h2.pop hs2
        split
        · split
          · split
            · exact ⟨h3, trivial⟩
            · exact ⟨h3.flush, trivial⟩
          · exact ⟨h3, trivial⟩
        · exact ⟨h3, trivial⟩

theorem Inv.share {s : state α C F} (h : Inv R s) (op : asm.memop) (v : Nat) (a : HOL.word α) :
    Inv R (share_inst op v a s : Option (result α) × state α C F).2 ∧
    okR R (share_inst op v a s : Option (result α) × state α C F).1 := by
  have key : ∀ r : Option (ffi.ffi_result F), Inv R (sh_mem_set_var r v s : Option (result α) × _).2 ∧
      okR R (sh_mem_set_var r v s : Option (result α) × _).1 := by
    intro r
    cases r with
    | none => exact ⟨h, trivial⟩
    | some r =>
      cases r with
      | FFI_final o => exact ⟨h.flush, trivial⟩
      | FFI_return a b => exact ⟨⟨okT_insert _ (v := .Word _) trivial h.loc, h.sto, h.stk, h.mem⟩, trivial⟩
  cases op with
  | Load => exact key _
  | Load8 => exact key _
  | Load16 => exact key _
  | Load32 => exact key _
  | _ =>
    simp only [share_inst]
    split
    · first
        | unfold sh_mem_store
        | unfold sh_mem_store_byte
        | unfold sh_mem_store16
        | unfold sh_mem_store32
      split
      · split
        · exact ⟨h.flush, trivial⟩
        · exact ⟨⟨h.loc, h.sto, h.stk, h.mem⟩, trivial⟩
      · exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩

/-! ### Leaf programs -/

theorem Inv.leaf {s : state α C F} (h : Inv R s) (hg : gcok R s.gc_fun) (p : prog) (hp : isLeaf p) :
    Inv R (evaluate (p,s)).2 ∧ okR R (evaluate (p,s)).1 := by
  cases p with
  | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq => exact hp.elim
  | Skip => simp only [evaluate]; exact ⟨h, trivial⟩
  | Break => simp only [evaluate]; exact ⟨h, trivial⟩
  | Continue => simp only [evaluate]; exact ⟨h, trivial⟩
  | Alloc n names =>
    simp only [evaluate]
    split
    · exact h.alloc hg _ _
    · exact ⟨h, trivial⟩
  | StoreConsts t1 t2 a o ws =>
    simp only [evaluate]
    split
    · split
      · exact ⟨h, trivial⟩
      · refine ⟨⟨?_, h.sto, h.stk, okM_const _ _ _ h.mem⟩, trivial⟩
        exact okT_insert _ (v := .Word _) trivial
          (okT_insert _ (v := .Word _) trivial (okT_delete _ (okT_delete _ h.loc)))
    · exact ⟨h, trivial⟩
  | Move n ms =>
    simp only [evaluate]
    split
    · split
      · rename_i xs hx
        exact ⟨h.setl (okT_alist _ _ (get_vars_ok h.loc _ hx) h.loc), trivial⟩
      · exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩
  | Inst i =>
    simp only [evaluate]
    split
    · rename_i hi; exact ⟨h.inst hi, trivial⟩
    · exact ⟨h, trivial⟩
  | Assign =>
    simp only [evaluate]
    split
    · rename_i hw; exact ⟨h.setv _ (word_exp_ok h _ hw), trivial⟩
    · exact ⟨h, trivial⟩
  | Get v n =>
    simp only [evaluate]
    split
    · rename_i hw; exact ⟨h.setv _ (h.sto _ _ hw), trivial⟩
    · exact ⟨h, trivial⟩
  | Set =>
    simp only [evaluate]
    split
    · exact ⟨h, trivial⟩
    · split
      · rename_i hw
        exact ⟨⟨h.loc, okSt_upd _ (word_exp_ok h _ hw) h.sto, h.stk, h.mem⟩, trivial⟩
      · exact ⟨h, trivial⟩
  | OpCurrHeap =>
    simp only [evaluate]
    split
    · rename_i hw; exact ⟨h.setv _ (word_exp_ok h _ hw), trivial⟩
    · exact ⟨h, trivial⟩
  | Store e v =>
    simp only [evaluate]
    split
    · rename_i hw
      split
      · rename_i hs; exact ⟨h.store (h.loc _ _ hw) hs, trivial⟩
      · exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩
  | Raise n =>
    simp only [evaluate]
    split
    · exact ⟨h, trivial⟩
    · rename_i w hw
      split
      · rename_i hj; exact ⟨h.jump hj, h.loc _ _ hw⟩
      · exact ⟨h, trivial⟩
  | Return =>
    simp only [evaluate]
    split
    · rename_i hy; exact ⟨h.flushF, get_vars_ok h.loc _ hy⟩
    · exact ⟨h, trivial⟩
  | DataBufferWrite =>
    simp only [evaluate]
    split
    · split
      · exact ⟨⟨h.loc, h.sto, h.stk, h.mem⟩, trivial⟩
      · exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩
  | FFI =>
    simp only [evaluate]
    split
    · split
      · exact ⟨h, trivial⟩
      · rename_i he
        split
        · split
          · exact ⟨h.flush, trivial⟩
          · exact ⟨⟨okT_cut h.loc he, h.sto, h.stk, okM_bytes h.mem _ _⟩, trivial⟩
        · exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩
  | ShareInst =>
    simp only [evaluate]
    split
    · exact h.share _ _ _
    · exact ⟨h, trivial⟩

/-! ### Independence of unreachable code -/

/-- the code table `c` can replace `code` as long as only labels in `R` are used -/
structure CodeOk (R : Nat → Prop) (c code : num_map (Nat × prog × backend_common.metadata))
    (g : gc_fun_type α store_name) : Prop where
  gc : gcok R g
  closed : ∀ k a q md, R k → sptree.lookup k code = some (a,q,md) →
    ∀ n, sptree.domain (word_elim.find_word_ref q) n → R n
  inst : ∀ k n q md, sptree.lookup k code = some (n,q,md) → wordConvs.no_install q
  agree : ∀ k, R k → sptree.lookup k code = sptree.lookup k c

/-- replace the code table -/
abbrev wc (c : num_map (Nat × prog × backend_common.metadata)) (s : state α C F) : state α C F :=
  {s with code := c}

theorem CodeOk.step {c} {s : state α C F} (h : CodeOk R c s.code s.gc_fun) {p : prog}
    (hp : wordConvs.no_install p) :
    CodeOk R c (evaluate (p,s)).2.code (evaluate (p,s)).2.gc_fun := by
  rw [no_install_all p s hp h.inst, ← (ev_cR p s).1]
  exact h

theorem mem_front : ∀ (xs : List (word_loc α)) (z : word_loc α), z ∈ HOL.FRONT xs → z ∈ xs
  | [], z, h => by simp [HOL.FRONT] at h
  | [_], z, h => by simp [HOL.FRONT] at h
  | a :: b :: xs, z, h => by
    simp only [HOL.FRONT, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_front (b :: xs) z (by simpa only [HOL.FRONT] using h))

theorem fc_agree {δ : Type} {c code : num_map (Nat × prog × backend_common.metadata)} {dest : Option Nat}
    {args : List (word_loc α)} {ls : num_map δ} (hd : ∀ n, dest = some n → R n)
    (ha : ∀ y, y ∈ args → okv R y) (hc : ∀ k, R k → sptree.lookup k code = sptree.lookup k c) :
    find_code dest args c ls = find_code dest args code ls ∧
    ∀ args1 q ss, find_code dest args code ls = some (args1,q,ss) →
      (∀ y, y ∈ args1 → okv R y) ∧ ∃ k a md, R k ∧ sptree.lookup k code = some (a,q,md) := by
  cases dest with
  | some n =>
    unfold find_code
    dsimp only
    rw [← hc n (hd n rfl)]
    refine ⟨rfl, ?_⟩
    intro args1 q ss h
    split at h
    · rename_i a e md hl
      split at h
      · cases h; exact ⟨ha, n, a, md, hd n rfl, hl⟩
      · cases h
    · cases h
  | none =>
    unfold find_code
    dsimp only
    by_cases h0 : args = []
    · rw [if_pos h0, if_pos h0]
      exact ⟨rfl, fun _ _ _ h => by cases h⟩
    · rw [if_neg h0, if_neg h0]
      cases hl : args.getLast? with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some y =>
        have hy := ha y (List.mem_of_getLast? hl)
        cases y with
        | Word w => exact ⟨rfl, fun _ _ _ h => by cases h⟩
        | Loc l i =>
          cases i with
          | succ i => exact ⟨rfl, fun _ _ _ h => by cases h⟩
          | zero =>
            dsimp only
            rw [← hc l hy]
            refine ⟨rfl, ?_⟩
            intro args1 q ss h
            split at h
            · rename_i a e md hl
              split at h
              · cases h
                exact ⟨fun z hz => ha z (mem_front _ _ hz), l, a, md, hy, hl⟩
              · cases h
            · cases h

/-- The statement of the simulation. -/
def Sim (R : Nat → Prop) (c : num_map (Nat × prog × backend_common.metadata)) (_s : state α C F)
    (x y : Option (result α) × state α C F) : Prop :=
  y = (x.1, wc c x.2) ∧ Inv R x.2 ∧ okR R x.1

theorem Sim.triv {c} {s t : state α C F} (h : Inv R t) {r : Option (result α)} (hr : okR R r) :
    Sim R c s (r,t) (r,wc c t) := ⟨rfl, h, hr⟩

theorem Sim.err {c} {s t : state α C F} (h : Inv R t) :
    Sim R c s (some .Error,t) (some .Error,wc c t) := ⟨rfl, h, trivial⟩

theorem wc_flush (c) (b : Prop) (s : state α C F) : flush_state b (wc c s) = wc c (flush_state b s) := by
  unfold flush_state; split <;> rfl

theorem wc_pop (c) (s : state α C F) : pop_env (wc c s) = (pop_env s).map (wc c) := by
  unfold pop_env
  dsimp only
  split <;> rfl

theorem wc_vars (c) (xs : List Nat) (s : state α C F) : get_vars xs (wc c s) = get_vars xs s :=
  get_vars_congr2 _ _ _ rfl

theorem dom_union {a b : num_set} {n : Nat} : sptree.domain (sptree.union a b) n ↔
    sptree.domain a n ∨ sptree.domain b n := domain_union a b n

theorem dom_insert {β : Type} {t : num_map β} {k n : Nat} {v : β} :
    sptree.domain (sptree.insert k v t) n ↔ n = k ∨ sptree.domain t n := by
  rw [Aux.domain_iff, Aux.domain_iff, Aux.lookup_insert]
  by_cases h : n = k
  · simp [h]
  · simp [h]

theorem okR_exit {r : Option (result α)} (h : okR R r) : okR R (exit_loop r) := by
  rcases r with _ | r
  · exact h
  · cases r <;> exact h

theorem sim_callRet {c} {s : state α C F} {ns : List Nat}
    {envs : num_map (word_loc α) × num_map (word_loc α)} {rh : prog} {l1 l2 : Nat}
    {handler : Option (Nat × prog × Nat × Nat)} {r r' : Option (result α) × state α C F}
    (hr : Sim R c s r r')
    (h1 : ∀ t : state α C F, Inv R t → t.clock = r.2.clock → t.termdep = r.2.termdep →
      t.code = r.2.code → t.gc_fun = r.2.gc_fun →
      Sim R c s (evaluate (rh,t)) (evaluate (rh,wc c t)))
    (h2 : ∀ n h l1 l2, handler = some (n,h,l1,l2) → ∀ t : state α C F, Inv R t →
      t.clock = r.2.clock → t.termdep = r.2.termdep → t.code = r.2.code → t.gc_fun = r.2.gc_fun →
      Sim R c s (evaluate (h,t)) (evaluate (h,wc c t))) :
    Sim R c s (callRet ns envs rh l1 l2 handler r) (callRet ns envs rh l1 l2 handler r') := by
  obtain ⟨rfl, hi, ho⟩ := hr
  obtain ⟨r, t⟩ := r
  rcases r with _ | r
  · exact Sim.err hi
  · cases r with
    | Result v ys =>
      simp only [callRet, wc_pop]
      by_cases hv : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · simp only [if_pos hv]; exact Sim.err hi
      · simp only [if_neg hv]
        cases hp : pop_env t with
        | none => exact Sim.err hi
        | some t1 =>
          have hi1 := hi.pop hp
          dsimp only [Option.map_some]
          by_cases hd : sptree.domain t1.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos hd]
            obtain ⟨f, xs, _, he⟩ := pop_inv hp
            obtain ⟨m, e0, e, o⟩ := f
            subst he
            exact h1 (set_vars ns ys _) (hi1.setl (okT_alist _ _ ho hi1.loc)) rfl rfl rfl rfl
          · simp only [if_neg hd]; exact Sim.err hi1
    | Exception v w =>
      rcases handler with _ | ⟨n, h, k1, k2⟩
      · exact ⟨rfl, hi, ho⟩
      · simp only [callRet]
        by_cases hv : v ≠ .Loc k1 k2
        · simp only [if_pos hv]; exact Sim.err hi
        · simp only [if_neg hv]
          by_cases hd : sptree.domain t.locals = UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos hd]
            exact h2 n h k1 k2 rfl (set_var n w t) (hi.setv _ ho) rfl rfl rfl rfl
          · simp only [if_neg hd]; exact Sim.err hi
    | _ => exact ⟨rfl, hi, trivial⟩

theorem sim_all (c : num_map (Nat × prog × backend_common.metadata)) (p : prog) (s : state α C F) :
    wordConvs.no_install p → (∀ n, sptree.domain (word_elim.find_word_ref p) n → R n) →
    CodeOk R c s.code s.gc_fun → Inv R s → Sim R c s (evaluate (p,s)) (evaluate (p,wc c s)) := by
  induction p, s using ev_ind with
  | leaf p s h =>
    intro _ _ hk hi
    refine ⟨?_, hi.leaf hk.gc p h⟩
    rw [leaf_form p s h, leaf_form p (wc c s) h]
    rfl
  | tick s =>
    intro _ _ _ hi
    simp only [evaluate]
    by_cases h0 : s.clock = 0
    · simp only [if_pos h0, wc_flush]; exact ⟨rfl, hi.flush, trivial⟩
    · simp only [if_neg h0]; exact ⟨rfl, ⟨hi.loc, hi.sto, hi.stk, hi.mem⟩, trivial⟩
  | locv r l s =>
    intro _ hr hk hi
    have hl : R l := hr l (by simp only [word_elim.find_word_ref]; exact dom_insert.2 (Or.inl rfl))
    have hd : sptree.domain c l ↔ sptree.domain s.code l := by
      rw [Aux.domain_iff, Aux.domain_iff, hk.agree l hl]
    simp only [evaluate]
    by_cases h0 : sptree.domain s.code l
    · simp only [if_pos h0, if_pos (hd.2 h0)]; exact ⟨rfl, hi.setv _ hl, trivial⟩
    · simp only [if_neg h0, if_neg (fun h => h0 (hd.1 h))]; exact Sim.err hi
  | install a b d e f n s => intro h; exact (h rfl).elim
  | ptreq a b d e f s =>
    intro _ _ _ hi
    simp only [evaluate, show ∀ x, get_var x (wc c s) = get_var x s from fun _ => rfl]
    split
    · split
      · exact ⟨rfl, hi.setw _ _, trivial⟩
      · refine ⟨rfl, ?_, trivial⟩
        exact ⟨okT_insert _ (v := .Word _) trivial hi.loc, hi.sto, hi.stk, hi.mem⟩
    · exact Sim.err hi
  | mt p s ih =>
    intro hp hr hk hi
    simp only [word_elim.find_word_ref] at hr
    rw [ev_MT, ev_MT]
    by_cases h0 : s.termdep = 0
    · simp only [if_pos h0]; exact Sim.err hi
    · simp only [if_neg h0]
      obtain ⟨h1, h2, h3⟩ := ih h0 hp.2 hr hk ⟨hi.loc, hi.sto, hi.stk, hi.mem⟩
      have h1' : evaluate (p,{wc c s with clock := MustTerminate_limit α, termdep := s.termdep - 1}) =
          ((evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})).1,
            wc c (evaluate (p,{s with clock := MustTerminate_limit α, termdep := s.termdep - 1})).2) := h1
      simp only [h1']
      split
      · exact Sim.err hi
      · exact ⟨rfl, ⟨h2.loc, h2.sto, h2.stk, h2.mem⟩, h3⟩
  | seq p q s ih1 ih2 =>
    intro hp hr hk hi
    simp only [word_elim.find_word_ref] at hr
    have H1 := ih1 hp.1 (fun n hn => hr n (dom_union.2 (Or.inl hn))) hk hi
    have ck := evaluate_ck p s
    rw [ev_Seq, ev_Seq, H1.1]
    dsimp only
    split
    · exact ih2 _ ck.2 ck.1 hp.2 (fun n hn => hr n (dom_union.2 (Or.inr hn))) (hk.step hp.1) H1.2.1
    · exact ⟨rfl, H1.2⟩
  | ite d r ri p q s ih1 ih2 =>
    intro hp hr hk hi
    simp only [word_elim.find_word_ref] at hr
    rw [ev_If, ev_If]
    have e1 : get_var_imm ri (wc c s) = get_var_imm ri s := by cases ri <;> rfl
    rw [e1, show get_var r (wc c s) = get_var r s from rfl]
    split
    · split
      · split
        · exact ih1 hp.1 (fun n hn => hr n (dom_union.2 (Or.inl hn))) hk hi
        · exact ih2 hp.2 (fun n hn => hr n (dom_union.2 (Or.inr hn))) hk hi
      · exact Sim.err hi
    · exact Sim.err hi
  | loop names body exits s ih1 ih2 =>
    intro hp hr hk hi
    have hr0 := hr
    simp only [word_elim.find_word_ref] at hr
    rw [ev_Loop, ev_Loop]
    dsimp only
    cases he : cut_env (names,LN) s.locals with
    | none => exact Sim.err hi
    | some env =>
      have hi' : Inv R {s with locals := env} := hi.setl (okT_cut hi.loc he)
      have H1 := ih1 env hp hr hk hi'
      have ck := evaluate_ck body {s with locals := env}
      have hk' : CodeOk R c (evaluate (body,{s with locals := env})).2.code
          (evaluate (body,{s with locals := env})).2.gc_fun :=
        CodeOk.step (s := {s with locals := env}) hk hp
      have E : evaluate (body,{wc c s with locals := env}) = ((evaluate (body,{s with locals := env})).1,
          wc c (evaluate (body,{s with locals := env})).2) := H1.1
      simp only [E]
      obtain ⟨_, h2, h3⟩ := H1
      generalize evaluate (body,{s with locals := env}) = x at h2 h3 hk' ck ⊢
      obtain ⟨r, t⟩ := x
      dsimp only at h2 h3 hk' ⊢
      split
      · by_cases h0 : t.clock = 0
        · simp only [if_pos h0, wc_flush]; exact ⟨rfl, h2.flush, trivial⟩
        · simp only [if_neg h0]
          have ck1 : t.clock ≤ s.clock := ck.1
          exact ih2 _ (dec_clock t) ck.2 (by show t.clock - 1 < s.clock; omega) hp hr0 hk'
            ⟨h2.loc, h2.sto, h2.stk, h2.mem⟩
      · split
        · unfold cut_state
          dsimp only
          cases hx : cut_env (exits,LN) t.locals with
          | none => exact Sim.err h2
          | some e => exact ⟨rfl, h2.setl (okT_cut h2.loc hx), trivial⟩
        · exact ⟨rfl, h2, okR_exit h3⟩
  | call ret dest args handler s ih =>
    intro hp hr hk hi
    rw [word_elim.find_word_ref.eq_def] at hr
    dsimp only at hr
    have hdest : ∀ n, dest = some n → R n := by
      rintro n rfl
      exact hr n (dom_union.2 (Or.inl (dom_insert.2 (Or.inl rfl))))
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none, ev_Call_none, wc_vars c args s]
      cases hv : get_vars args s with
      | none => exact Sim.err hi
      | some xs =>
        dsimp only
        split
        · exact Sim.err hi
        · obtain ⟨f1, f2⟩ := fc_agree (ls := s.stack_size) hdest (get_vars_ok hi.loc _ hv) hk.agree
          rw [f1]
          cases hf : find_code dest xs s.code s.stack_size with
          | none => exact Sim.err hi
          | some q =>
            obtain ⟨args1, callee, ss⟩ := q
            obtain ⟨g1, k, a, md, g2, g3⟩ := f2 _ _ _ hf
            dsimp only
            split
            · by_cases h0 : s.clock = 0
              · simp only [if_pos h0, wc_flush]; exact ⟨rfl, hi.flush, trivial⟩
              · simp only [if_neg h0]
                have H := ih callee (call_env args1 ss (dec_clock s)) rfl
                  (by show s.clock - 1 < s.clock; omega) (hk.inst _ _ _ _ g3) (hk.closed _ _ _ _ g2 g3)
                  hk ⟨okT_fromList2 g1, hi.sto, hi.stk, hi.mem⟩
                have E : evaluate (callee, call_env args1 ss (dec_clock (wc c s))) =
                    ((evaluate (callee, call_env args1 ss (dec_clock s))).1,
                      wc c (evaluate (callee, call_env args1 ss (dec_clock s))).2) := H.1
                rw [E]
                dsimp only
                split
                · exact Sim.err H.2.1
                · exact ⟨rfl, H.2⟩
            · exact Sim.err hi
    · dsimp only at hr
      have hrs : ∀ n, sptree.domain (sptree.insert l1 () (word_elim.find_word_ref rh)) n → R n :=
        fun n hn => hr n (dom_union.2 (Or.inr (dom_union.2 (Or.inl hn))))
      rw [ev_Call_some, ev_Call_some, wc_vars c args s]
      cases hv : get_vars args s with
      | none => exact Sim.err hi
      | some xs =>
        dsimp only
        split
        · exact Sim.err hi
        · have hargs : ∀ y, y ∈ (word_loc.Loc l1 l2 :: xs) → okv R y := by
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hrs l1 (dom_insert.2 (Or.inl rfl))
            · exact get_vars_ok hi.loc _ hv y hy
          obtain ⟨f1, f2⟩ := fc_agree (ls := s.stack_size) hdest hargs hk.agree
          rw [f1]
          cases hf : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
          | none => exact Sim.err hi
          | some q =>
            obtain ⟨args1, callee, ss⟩ := q
            obtain ⟨g1, k, a, md, g2, g3⟩ := f2 _ _ _ hf
            dsimp only
            split
            · exact Sim.err hi
            · cases he : cut_envs names s.locals with
              | none => exact Sim.err hi
              | some envs =>
                dsimp only
                by_cases h0 : s.clock = 0
                · simp only [if_pos h0, flush_true]
                  exact ⟨rfl, ⟨okT_LN, okSt_empty, fun f hf => (by cases hf), hi.mem⟩, trivial⟩
                · simp only [if_neg h0]
                  have hd : Inv R (dec_clock s) := ⟨hi.loc, hi.sto, hi.stk, hi.mem⟩
                  have hpu := hd.push (okT_cuts hi.loc he) handler
                  have H := ih callee (callSt args1 ss envs handler s) rfl
                    (by show s.clock - 1 < s.clock; omega) (hk.inst _ _ _ _ g3) (hk.closed _ _ _ _ g2 g3)
                    hk ⟨okT_fromList2 g1, hpu.sto, hpu.stk, hpu.mem⟩
                  have ck := evaluate_ck callee (callSt args1 ss envs handler s)
                  have ck1 : (evaluate (callee, callSt args1 ss envs handler s)).2.clock ≤ s.clock - 1 := ck.1
                  have ck2 : (evaluate (callee, callSt args1 ss envs handler s)).2.termdep = s.termdep := ck.2
                  have hk' : CodeOk R c (evaluate (callee, callSt args1 ss envs handler s)).2.code
                      (evaluate (callee, callSt args1 ss envs handler s)).2.gc_fun :=
                    CodeOk.step (s := callSt args1 ss envs handler s) hk (hk.inst _ _ _ _ g3)
                  refine sim_callRet (r' := evaluate (callee, callSt args1 ss envs handler (wc c s))) H ?_ ?_
                  · intro t ht c1 c2 c3 c4
                    exact ih rh t (by omega) (by omega) (ncs_ret hp)
                      (fun n hn => hrs n (dom_insert.2 (Or.inr hn))) (by rw [c3, c4]; exact hk') ht
                  · rintro n h k1 k2 rfl t ht c1 c2 c3 c4
                    exact ih h t (by omega) (by omega) (ncs_han hp)
                      (fun m hm => hr m (dom_union.2 (Or.inr (dom_union.2 (Or.inr hm)))))
                      (by rw [c3, c4]; exact hk') ht

/-! ### Lists and sets -/

theorem fold_dom : ∀ (xs : List Nat) (t : num_set) (k : Nat),
    sptree.domain (xs.foldl (fun acc x => sptree.insert x () acc) t) k ↔ sptree.domain t k ∨ k ∈ xs
  | [], t, k => by simp
  | x :: xs, t, k => by
    rw [List.foldl_cons, fold_dom xs, dom_insert, List.mem_cons, or_comm (a := k = x), or_assoc]

theorem mem_locs {β : Type} (f : β → Option Nat) (l : List β) (n : Nat) :
    n ∈ ((l.map f).filter Option.isSome).map THE ↔ ∃ v, v ∈ l ∧ f v = some n := by
  constructor
  · intro h
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
    refine ⟨v, hv, ?_⟩
    cases hf : f v with
    | none => rw [hf] at h2; cases h2
    | some m => rfl
  · rintro ⟨v, hv, hf⟩
    exact List.mem_map.2 ⟨some n, List.mem_filter.2 ⟨List.mem_map.2 ⟨v, hv, hf⟩, rfl⟩, rfl⟩

theorem mem_setlist {β : Type} [Nonempty β] {s : HOL.set β} (fin : FINITE s) (x : β) :
    x ∈ SET_TO_LIST s ↔ s x := by
  obtain ⟨l,nd,hl⟩ := Aux.FINITE_list fin
  rw [SET_TO_LIST, if_pos fin]
  exact Aux.M8PartC.fuelMem _ _ l nd (Aux.CARD_eq _ l nd hl).symm hl x

theorem finite_word (d : HOL.set (HOL.word α)) : FINITE d := by
  refine Aux.FINITE_of_list
    (((List.range (2 ^ dimindex α)).map (BitVec.ofNat (dimindex α))).filter (fun x => decide (d x))) _ ?_
  intro x
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨x.toNat, x.isLt, by simp⟩, h⟩, fun h => h.2⟩

theorem frange_iff {β γ : Type} [Nonempty γ] (m : fmap β γ) (y : γ) :
    FRANGE m y ↔ ∃ x, FLOOKUP m x = some y := by
  unfold FRANGE FDOM FAPPLY FLOOKUP
  constructor
  · rintro ⟨x, h1, h2⟩
    refine ⟨x, ?_⟩
    cases h : m.look x with
    | none => rw [h] at h1; cases h1
    | some v => rw [h] at h2; exact congrArg some h2
  · rintro ⟨x, h⟩
    exact ⟨x, by rw [h]; rfl, by rw [h]⟩

theorem finite_frange {β γ : Type} [Nonempty γ] (m : fmap β γ) : FINITE (FRANGE m) := by
  obtain ⟨l, hl⟩ := m.finite
  refine Aux.FINITE_of_list ((l.filter (fun x => (m.look x).isSome)).map (FAPPLY m)) _ ?_
  intro y
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, h1, h2⟩
    exact ⟨x, ⟨hl x h1, h1⟩, h2⟩
  · rintro ⟨x, ⟨_, h1⟩, h2⟩
    exact ⟨x, h1, h2⟩

theorem okS_dec : ∀ (st : List (stack_frame α)) (xs : List (word_loc α)) {st' : List (stack_frame α)},
    (∀ y, y ∈ xs → okv R y) → okS R st → dec_stack xs st = some st' → okS R st'
  | [], xs, st', hx, hs, hd => by
    cases xs <;> simp only [dec_stack] at hd <;> cases hd
    exact hs
  | .StackFrame n l0 l o :: st, xs, st', hx, hs, hd => by
    rw [dec_cons] at hd
    split at hd
    · cases hd
    · rw [Option.map_eq_some_iff] at hd
      obtain ⟨s, h1, rfl⟩ := hd
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · refine ⟨(hs _ (List.mem_cons_self ..)).1, ?_⟩
        intro p hp
        exact hx _ (List.mem_of_mem_take (List.of_mem_zip (a := p.1) (b := p.2) hp).2)
      · exact okS_dec st _ (fun y hy => hx y (List.mem_of_mem_drop hy))
          (fun g hg => hs g (List.mem_cons_of_mem _ hg)) h1 f hf

/-! ### The closure computation -/

theorem subspt_lookup {β : Type} (s t : spt β) (h : sptree.subspt s t) :
    ∀ k v, sptree.lookup k s = some v → sptree.lookup k t = some v := by
  have cen (u : spt β) : sptree.lookup 0 u = sptree.spt_center u := by
    cases u <;> simp [sptree.lookup, sptree.spt_center]
  have child (u : spt β) (k : Nat) :
      sptree.lookup k (sptree.spt_left u) = sptree.lookup (2*k+2) u ∧
      sptree.lookup k (sptree.spt_right u) = sptree.lookup (2*k+1) u := by
    cases u <;> simp [sptree.spt_left, sptree.spt_right, Aux.lookup_LN, Aux.lookup_LS_even,
      Aux.lookup_LS_odd, Aux.lookup_BN_even, Aux.lookup_BN_odd, Aux.lookup_BS_even, Aux.lookup_BS_odd]
  induction s generalizing t with
  | LN => intro k v hk; rw [Aux.lookup_LN] at hk; cases hk
  | LS a =>
    intro k v hk
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · rw [Aux.lookup_LS_zero] at hk; rw [cen, ← hk]; exact h
    · rw [Aux.lookup_LS_odd] at hk; cases hk
    · rw [Aux.lookup_LS_even] at hk; cases hk
  | BN l r il ir =>
    intro k v hk
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · rw [Aux.lookup_BN_zero] at hk; cases hk
    · rw [Aux.lookup_BN_odd] at hk; rw [← (child t m).2]; exact ir _ h.2 m v hk
    · rw [Aux.lookup_BN_even] at hk; rw [← (child t m).1]; exact il _ h.1 m v hk
  | BS l a r il ir =>
    intro k v hk
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · rw [Aux.lookup_BS_zero] at hk; rw [cen, ← hk]; exact h.1
    · rw [Aux.lookup_BS_odd] at hk; rw [← (child t m).2]; exact ir _ h.2.2 m v hk
    · rw [Aux.lookup_BS_even] at hk; rw [← (child t m).1]; exact il _ h.2.1 m v hk

theorem dom_fold (t : num_map num_set) : ∀ (acc : num_set) (n : Nat),
    sptree.domain (sptree.spt_fold sptree.union acc t) n ↔
      sptree.domain acc n ∨ ∃ k a, sptree.lookup k t = some a ∧ sptree.domain a n := by
  induction t with
  | LN => intro acc n; simp [sptree.spt_fold, Aux.lookup_LN]
  | LS a =>
    intro acc n
    rw [sptree.spt_fold, dom_union]
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨0, a, Aux.lookup_LS_zero _, h⟩
      · exact Or.inl h
    · rintro (h | ⟨k, b, h1, h2⟩)
      · exact Or.inr h
      · rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
        · rw [Aux.lookup_LS_zero] at h1; cases h1; exact Or.inl h2
        · rw [Aux.lookup_LS_odd] at h1; cases h1
        · rw [Aux.lookup_LS_even] at h1; cases h1
  | BN l r il ir =>
    intro acc n
    rw [sptree.spt_fold, ir, il]
    constructor
    · rintro ((h | ⟨k, b, h1, h2⟩) | ⟨k, b, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨2*k+2, b, by rw [Aux.lookup_BN_even]; exact h1, h2⟩
      · exact Or.inr ⟨2*k+1, b, by rw [Aux.lookup_BN_odd]; exact h1, h2⟩
    · rintro (h | ⟨k, b, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
        · rw [Aux.lookup_BN_zero] at h1; cases h1
        · rw [Aux.lookup_BN_odd] at h1; exact Or.inr ⟨m, b, h1, h2⟩
        · rw [Aux.lookup_BN_even] at h1; exact Or.inl (Or.inr ⟨m, b, h1, h2⟩)
  | BS l a r il ir =>
    intro acc n
    rw [sptree.spt_fold, ir, dom_union, il]
    constructor
    · rintro ((h | h | ⟨k, b, h1, h2⟩) | ⟨k, b, h1, h2⟩)
      · exact Or.inr ⟨0, a, Aux.lookup_BS_zero .., h⟩
      · exact Or.inl h
      · exact Or.inr ⟨2*k+2, b, by rw [Aux.lookup_BS_even]; exact h1, h2⟩
      · exact Or.inr ⟨2*k+1, b, by rw [Aux.lookup_BS_odd]; exact h1, h2⟩
    · rintro (h | ⟨k, b, h1, h2⟩)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
        · rw [Aux.lookup_BS_zero] at h1; cases h1; exact Or.inl (Or.inl h2)
        · rw [Aux.lookup_BS_odd] at h1; exact Or.inr ⟨m, b, h1, h2⟩
        · rw [Aux.lookup_BS_even] at h1; exact Or.inl (Or.inr (Or.inr ⟨m, b, h1, h2⟩))

theorem kv_length {β : Type} (t : spt β) : (kv t).length = sptree.size t := by
  induction t with
  | LN => rfl
  | LS => rfl
  | BN l r il ir => simp [kv, sptree.size, il, ir]
  | BS l a r il ir => simp [kv, sptree.size, il, ir]

theorem filter_le {β : Type} {p q : β → Bool} (h : ∀ x, p x = true → q x = true) : ∀ l : List β,
    (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := filter_le h l
    by_cases hp : p x = true
    · simp [hp, h x hp, ih]
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq, ih]

theorem filter_lt {β : Type} {p q : β → Bool} (h : ∀ x, p x = true → q x = true) {y : β}
    (h1 : q y = true) (h2 : ¬ p y = true) : ∀ l : List β, y ∈ l →
    (l.filter p).length < (l.filter q).length
  | [], hy => nomatch hy
  | x :: l, hy => by
    have hle := filter_le h l
    rcases List.mem_cons.1 hy with rfl | hy
    · simp [h1, h2]; omega
    · have ih := filter_lt h h1 h2 l hy
      by_cases hp : p x = true
      · simp [hp, h x hp, ih]
      · by_cases hq : q x = true
        · simp [hp, hq]; omega
        · simp [hp, hq, ih]

/-- closed under the successor relation -/
def adjClosed (tree : num_map num_set) (r : num_set) : Prop :=
  ∀ x a y, sptree.domain r x → sptree.lookup x tree = some a → sptree.domain a y → sptree.domain r y

theorem closure_fuel (tree : num_map num_set) (L : List Nat)
    (hL : ∀ x a y, sptree.lookup x tree = some a → sptree.domain a y → y ∈ L) :
    ∀ (fuel : Nat) (r : num_set), (L.filter (fun k => decide (¬ sptree.domain r k))).length < fuel →
      (∀ x, sptree.domain r x → sptree.domain (spt_closure.closure_spt_fuel fuel r tree) x) ∧
      adjClosed tree (spt_closure.closure_spt_fuel fuel r tree) := by
  intro fuel
  induction fuel with
  | zero => intro r h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro r hf
    have hn : ∀ y, sptree.domain (sptree.spt_fold sptree.union LN (sptree.inter tree r)) y ↔
        ∃ x a, sptree.domain r x ∧ sptree.lookup x tree = some a ∧ sptree.domain a y := by
      intro y
      rw [dom_fold]
      constructor
      · rintro (h | ⟨k, a, h1, h2⟩)
        · exact h.elim
        · rw [Aux.lookup_inter] at h1
          cases hl : sptree.lookup k r with
          | none => rw [hl] at h1; cases h1
          | some w => rw [hl] at h1; exact ⟨k, a, (Aux.domain_iff _ _).2 ⟨w, hl⟩, h1, h2⟩
      · rintro ⟨x, a, h1, h2, h3⟩
        obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 h1
        exact Or.inr ⟨x, a, by rw [Aux.lookup_inter, hw]; exact h2, h3⟩
    simp only [spt_closure.closure_spt_fuel]
    split
    · rename_i hs
      refine ⟨fun _ h => h, ?_⟩
      intro x a y h1 h2 h3
      obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 ((hn y).2 ⟨x, a, h1, h2, h3⟩)
      exact (Aux.domain_iff _ _).2 ⟨w, subspt_lookup _ _ hs y w hw⟩
    · rename_i hs
      have hex : ∃ y, sptree.domain (sptree.spt_fold sptree.union LN (sptree.inter tree r)) y ∧
          ¬ sptree.domain r y := by
        apply Classical.byContradiction
        intro hne
        apply hs
        apply subspt_of
        intro k v hk
        have hr : sptree.domain r k := by
          apply Classical.byContradiction
          intro hr
          exact hne ⟨k, (Aux.domain_iff _ _).2 ⟨v, hk⟩, hr⟩
        obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 hr
        exact hw
      obtain ⟨y, h1, h2⟩ := hex
      obtain ⟨x, a, _, h4, h5⟩ := (hn y).1 h1
      have hlt : (L.filter (fun k => decide (¬ sptree.domain (sptree.union r
          (sptree.spt_fold sptree.union LN (sptree.inter tree r))) k))).length <
          (L.filter (fun k => decide (¬ sptree.domain r k))).length := by
        refine filter_lt (y := y) ?_ ?_ ?_ L (hL x a y h4 h5)
        · intro z hz
          simp only [decide_eq_true_eq] at hz ⊢
          exact fun h => hz (dom_union.2 (Or.inl h))
        · simpa using h2
        · simp only [decide_eq_true_eq, Classical.not_not]
          exact dom_union.2 (Or.inr h1)
      obtain ⟨g1, g2⟩ := ih _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf))
      exact ⟨fun z hz => g1 z (dom_union.2 (Or.inl hz)), g2⟩

theorem closure_ok (r : num_set) (tree : num_map num_set) :
    (∀ x, sptree.domain r x → sptree.domain (spt_closure.closure_spt r tree) x) ∧
    adjClosed tree (spt_closure.closure_spt r tree) := by
  refine closure_fuel tree ((kv (sptree.spt_fold sptree.union LN tree)).map Prod.fst) ?_ _ r ?_
  · intro x a y h1 h2
    obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 ((dom_fold tree LN y).2 (Or.inr ⟨x, a, h1, h2⟩))
    exact List.mem_map.2 ⟨(y,w), (mem_kv _ _ _).2 hw, rfl⟩
  · refine Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) ?_)
    rw [List.length_map, kv_length]
    exact Nat.le_refl _

theorem alookup_filter {β : Type} (p : Nat → Bool) (k : Nat) (hk : p k = true) :
    ∀ l : List (Nat × β), ALOOKUP (l.filter (fun x => p x.1)) k = ALOOKUP l k
  | [] => rfl
  | (j,v) :: l => by
    have ih := alookup_filter p k hk l
    by_cases hj : p j = true
    · simp [hj, ALOOKUP, ih]
    · have hne : j ≠ k := by rintro rfl; exact hj hk
      simp [hj, ALOOKUP, ih, hne]

end Aux.M13PartG
