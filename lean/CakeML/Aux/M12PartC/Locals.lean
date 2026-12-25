import CakeML.Aux.M12PartC.Swap

/-! Evaluation only depends on the locals below `temp` (the content of `locals_rel_evaluate_thm`). -/

open Classical
noncomputable section
namespace Aux.M12PartC
open HOL wordLang wordSem

/-- the relation `locals_rel` -/
def LR {α : Type} (temp : Nat) (s t : num_map (word_loc α)) : Prop :=
  ∀ x, x < temp → sptree.lookup x s = sptree.lookup x t

variable {α C F : Type} {temp : Nat}

theorem LR_insert (n : Nat) (v : word_loc α) {s t : num_map (word_loc α)} (h : LR temp s t) :
    LR temp (sptree.insert n v s) (sptree.insert n v t) := by
  intro x hx
  rw [Aux.lookup_insert, Aux.lookup_insert, h x hx]

theorem LR_delete (n : Nat) {s t : num_map (word_loc α)} (h : LR temp s t) :
    LR temp (sptree.delete n s) (sptree.delete n t) := by
  intro x hx
  rw [Aux.lookup_delete, Aux.lookup_delete, h x hx]

theorem LR_alist (ls : List Nat) (vs : List (word_loc α)) {s t : num_map (word_loc α)} (h : LR temp s t) :
    LR temp (sptree.alist_insert ls vs s) (sptree.alist_insert ls vs t) := by
  induction ls generalizing vs with
  | nil => simpa only [sptree.alist_insert] using h
  | cons a ls ih =>
    cases vs with
    | nil => simpa only [sptree.alist_insert] using h
    | cons v vs => simp only [sptree.alist_insert]; exact LR_insert _ _ (ih vs)

variable {s : state α C F} {loc : num_map (word_loc α)}

theorem LR_get (h : LR temp s.locals loc) {x : Nat} (hx : x < temp) :
    get_var x { s with locals := loc } = get_var x s := (h x hx).symm

theorem LR_gets (h : LR temp s.locals loc) : ∀ {xs : List Nat}, (∀ x ∈ xs, x < temp) →
    get_vars xs { s with locals := loc } = get_vars xs s
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [get_vars]
    rw [LR_get h (hx x (List.mem_cons_self ..)), LR_gets h (fun y hy => hx y (List.mem_cons_of_mem _ hy))]

theorem LR_imm (h : LR temp s.locals loc) {r : asm.reg_imm} (hx : every_var_imm (fun x => x < temp) r) :
    get_var_imm r { s with locals := loc } = get_var_imm r s := by
  cases r with
  | Reg r => exact LR_get h hx
  | Imm w => rfl

theorem LR_exp (h : LR temp s.locals loc) : ∀ e, every_var_exp (fun x => x < temp) e →
    word_exp { s with locals := loc } e = word_exp s e
  | .Const _, _ => by simp only [word_exp]
  | .Var _, hv => by
      simp only [word_exp]
      exact LR_get h (by simpa only [every_var_exp] using hv)
  | .Lookup _, _ => by simp only [word_exp]; rfl
  | .Load a, hv => by
      simp only [word_exp, LR_exp h a (by simpa only [every_var_exp] using hv)]; rfl
  | .Op op es, hv => by
      have hv' : ∀ e ∈ es, every_var_exp (fun x => x < temp) e := by simpa only [every_var_exp] using hv
      have : es.map (word_exp { s with locals := loc }) = es.map (word_exp s) :=
        List.map_congr_left (fun e he => LR_exp h e (hv' e he))
      simp only [word_exp, this]
  | .Shift sh a b, hv => by
      have hv' : every_var_exp (fun x => x < temp) a ∧ every_var_exp (fun x => x < temp) b := by
        simpa only [every_var_exp] using hv
      simp only [word_exp, LR_exp h a hv'.1, LR_exp h b hv'.2]
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem he; omega)

theorem LR_cutn {β : Type} {ns : num_map β} {a b : num_map (word_loc α)}
    (h : ∀ k, sptree.domain ns k → sptree.lookup k a = sptree.lookup k b) :
    cut_names ns a = cut_names ns b := by
  have e : SUBSET (sptree.domain ns) (sptree.domain a) = SUBSET (sptree.domain ns) (sptree.domain b) := by
    apply propext
    constructor
    · intro hs k hk
      have := hs k hk
      rw [Aux.domain_iff] at this ⊢
      rwa [← h k hk]
    · intro hs k hk
      have := hs k hk
      rw [Aux.domain_iff] at this ⊢
      rwa [h k hk]
  unfold cut_names
  rw [e, inter_congr (a := a) (b := b) (c := ns) h]

theorem LR_cut {names : cutsets} {a b : num_map (word_loc α)} (h : LR temp a b)
    (hn : every_name (fun x => x < temp) names) : cut_envs names a = cut_envs names b := by
  unfold cut_envs
  rw [LR_cutn (ns := names.1) (a := a) (b := b), LR_cutn (ns := names.2) (a := a) (b := b)]
  · intro k hk
    exact h k ((Aux.EVERY_iff _ _).1 hn.2 k ((mem_keys _ _).2 hk))
  · intro k hk
    exact h k ((Aux.EVERY_iff _ _).1 hn.1 k ((mem_keys _ _).2 hk))

theorem LR_cute {names : cutsets} {a b : num_map (word_loc α)} (h : LR temp a b)
    (hn : every_name (fun x => x < temp) names) : cut_env names a = cut_env names b := by
  unfold cut_env; rw [LR_cut h hn]

/-! ### inst -/

theorem assign_lr (h : LR temp s.locals loc) (r : Nat) (e : wordLang.exp)
    (he : every_var_exp (fun x => x < temp) e) {s1 : state α C F} (hs : assign r e s = some s1) :
    ∃ loc', assign r e { s with locals := loc } = some { s1 with locals := loc' } ∧ LR temp s1.locals loc' := by
  unfold assign at hs ⊢
  rw [LR_exp h e he]
  rw [Option.map_eq_some_iff] at hs
  obtain ⟨w, hw, rfl⟩ := hs
  rw [hw]
  exact ⟨_, rfl, LR_insert _ _ h⟩

theorem inst_lr (h : LR temp s.locals loc) (i : asm.inst)
    (hv : every_var_inst (HOL.dimindex α) (fun x => x < temp) i) {s1 : state α C F} (hs : inst i s = some s1) :
    ∃ loc', inst i { s with locals := loc } = some { s1 with locals := loc' } ∧ LR temp s1.locals loc' := by
  have hf : ∀ d, get_fp_var d { s with locals := loc } = get_fp_var d s := fun _ => rfl
  cases i with
  | Skip => cases hs; exact ⟨loc, rfl, h⟩
  | Const r j => simp only [inst] at hs ⊢; exact assign_lr h _ _ (by simp only [every_var_exp]) hs
  | Arith a =>
    cases a with
    | Binop b r1 r2 ri =>
      simp only [inst] at hs ⊢; refine assign_lr h _ _ ?_ hs
      simp only [every_var_inst] at hv
      cases ri <;> simp_all [every_var_exp, every_var_imm]
    | Shift b r1 r2 ri =>
      simp only [inst] at hs ⊢; refine assign_lr h _ _ ?_ hs
      simp only [every_var_inst] at hv
      cases ri <;> simp_all [every_var_exp, every_var_imm]
    | _ =>
      simp only [every_var_inst] at hv
      simp only [inst] at hs ⊢
      rw [LR_gets h (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)]
      split at hs
      · rename_i heq
        try simp only [heq]
        first
          | (cases hs; exact ⟨_, rfl, LR_insert _ _ h⟩)
          | (cases hs; exact ⟨_, rfl, LR_insert _ _ (LR_insert _ _ h)⟩)
          | (split at hs
             · cases hs
             · rename_i hc
               simp only [if_neg hc]
               first
                 | (cases hs; exact ⟨_, rfl, LR_insert _ _ h⟩)
                 | (cases hs; exact ⟨_, rfl, LR_insert _ _ (LR_insert _ _ h)⟩)
                 | (split at hs
                    · rename_i hc'
                      simp only [if_pos hc']
                      cases hs; exact ⟨_, rfl, LR_insert _ _ (LR_insert _ _ h)⟩
                    · cases hs))
      · cases hs
  | Mem m r a =>
    obtain ⟨a, off⟩ := a
    cases m with
    | Load16 => simp only [inst] at hs; cases hs
    | Store16 => simp only [inst] at hs; cases hs
    | Load =>
      simp only [every_var_inst] at hv
      have he := LR_exp h (.Op .Add [.Var a,.Const off]) (by simp [every_var_exp, hv.2])
      simp only [inst, he] at hs ⊢
      split at hs
      · rename_i w heq
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        try simp only [heq]
        rw [show mem_load w { s with locals := loc } = mem_load w s from rfl, hx]
        exact ⟨_, rfl, LR_insert _ _ h⟩
      · cases hs
    | Load8 =>
      simp only [every_var_inst] at hv
      have he := LR_exp h (.Op .Add [.Var a,.Const off]) (by simp [every_var_exp, hv.2])
      simp only [inst, he] at hs ⊢
      split at hs
      · rename_i w heq
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [heq, hx]
        exact ⟨_, rfl, LR_insert _ _ h⟩
      · cases hs
    | Load32 =>
      simp only [every_var_inst] at hv
      have he := LR_exp h (.Op .Add [.Var a,.Const off]) (by simp [every_var_exp, hv.2])
      simp only [inst, he] at hs ⊢
      split at hs
      · rename_i w heq
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [heq, hx]
        exact ⟨_, rfl, LR_insert _ _ h⟩
      · cases hs
    | Store =>
      simp only [every_var_inst] at hv
      have he := LR_exp h (.Op .Add [.Var a,.Const off]) (by simp [every_var_exp, hv.2])
      simp only [inst, he, LR_get h hv.1] at hs ⊢
      split at hs
      · rename_i w x heq heq'
        try simp only [heq, heq']
        simp only [mem_store] at hs ⊢
        by_cases hd : s.mdomain w
        · rw [if_pos hd] at hs ⊢
          cases hs
          exact ⟨_, rfl, h⟩
        · rw [if_neg hd] at hs; cases hs
      · cases hs
    | Store8 =>
      simp only [every_var_inst] at hv
      have he := LR_exp h (.Op .Add [.Var a,.Const off]) (by simp [every_var_exp, hv.2])
      simp only [inst, he, LR_get h hv.1] at hs ⊢
      split at hs
      · rename_i w x heq heq'
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [heq, heq', hx]
        exact ⟨_, rfl, h⟩
      · cases hs
    | Store32 =>
      simp only [every_var_inst] at hv
      have he := LR_exp h (.Op .Add [.Var a,.Const off]) (by simp [every_var_exp, hv.2])
      simp only [inst, he, LR_get h hv.1] at hs ⊢
      split at hs
      · rename_i w x heq heq'
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [heq, heq', hx]
        exact ⟨_, rfl, h⟩
      · cases hs
  | FP f =>
    cases f with
    | FPMovToReg r1 r2 d =>
      simp only [inst, hf] at hs ⊢
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, hs⟩ := hs
      rw [hx]
      by_cases hd : HOL.dimindex α = 64
      · simp only [if_pos hd] at hs; subst hs
        simp only [Option.map_some, if_pos hd]
        exact ⟨_, rfl, LR_insert _ _ h⟩
      · simp only [if_neg hd] at hs; subst hs
        simp only [Option.map_some, if_neg hd]
        exact ⟨_, rfl, LR_insert _ _ (LR_insert _ _ h)⟩
    | FPMovFromReg d r1 r2 =>
      simp only [inst, every_var_inst] at hs hv ⊢
      by_cases hd : HOL.dimindex α = 64
      · simp only [if_pos hd] at hs hv ⊢
        rw [LR_get h hv]
        split at hs
        · rename_i heq
          try simp only [heq]
          cases hs; exact ⟨_, rfl, h⟩
        · cases hs
      · simp only [if_neg hd] at hs hv ⊢
        rw [LR_get h hv.1, LR_get h hv.2]
        split at hs
        · rename_i heq heq'
          try simp only [heq, heq']
          cases hs; exact ⟨_, rfl, h⟩
        · cases hs
    | FPToInt d1 d2 =>
      simp only [inst, hf] at hs ⊢
      split at hs
      · cases hs
      · rename_i heq
        try simp only [heq]
        split at hs
        · cases hs
        · rename_i heq
          try simp only [heq]
          split at hs
          · rename_i hc
            simp only [if_pos hc]
            split at hs
            · rename_i hc
              simp only [if_pos hc]
              cases hs; exact ⟨_, rfl, h⟩
            · rename_i hc
              simp only [if_neg hc]
              rw [Option.map_eq_some_iff] at hs
              obtain ⟨x, hx, rfl⟩ := hs
              simp only [hx]
              exact ⟨_, rfl, h⟩
          · cases hs
    | FPFromInt d1 d2 =>
      simp only [inst, hf] at hs ⊢
      split at hs
      · rename_i hc
        simp only [if_pos hc]
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [hx]
        exact ⟨_, rfl, h⟩
      · rename_i hc
        simp only [if_neg hc]
        rw [Option.map_eq_some_iff] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [hx]
        exact ⟨_, rfl, h⟩
    | _ =>
      simp only [inst, hf] at hs ⊢
      first
        | (rw [Option.map_eq_some_iff] at hs
           obtain ⟨x, hx, rfl⟩ := hs
           simp only [hx]
           exact ⟨_, rfl, h⟩)
        | (split at hs
           · try simp only [*]
             cases hs
             first
               | exact ⟨_, rfl, h⟩
               | exact ⟨_, rfl, LR_insert _ _ h⟩
           · cases hs)

/-! ### evaluate -/

/-- results after which the relation (and not equality) of the locals is claimed -/
def nb : Option (result α) → Prop
  | none | some (.Break _) | some (.Continue _) => True
  | _ => False

/-- `y` is the outcome `x` up to locals. -/
def Lc (temp : Nat) (x y : Option (result α) × state α C F) : Prop :=
  x.1 = some .Error ∨ ∃ loc', y = (x.1, { x.2 with locals := loc' }) ∧ LR temp x.2.locals loc' ∧
    (¬ nb x.1 → x.2.locals = loc')

theorem Lc_refl (x : Option (result α) × state α C F) : Lc temp x x :=
  Or.inr ⟨x.2.locals, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Lc_eq {x y : Option (result α) × state α C F} (h : y = x) : Lc temp x y := h ▸ Lc_refl _

theorem Lc_none {t u : state α C F} (loc' : num_map (word_loc α)) (e : u = { t with locals := loc' })
    (h : LR temp t.locals loc') : Lc temp (none, t) (none, u) :=
  Or.inr ⟨loc', by rw [e], h, fun hn => (hn trivial).elim⟩

theorem gc_locals (t : state α C F) (l : num_map (word_loc α)) :
    gc { t with locals := l } = (gc t).map (fun x => { x with locals := l }) := by
  rw [gc_eq, gc_eq]
  dsimp only
  cases t.gc_fun (enc_stack t.stack, t.memory, t.mdomain, t.store) with
  | none => rfl
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    dsimp only
    cases dec_stack wl t.stack <;> rfl

theorem pop_locals (t : state α C F) (l : num_map (word_loc α)) :
    pop_env { t with locals := l } = pop_env t := by
  have hs : t.stack = [] ∨ ∃ f xs, t.stack = f :: xs := by
    cases t.stack with
    | nil => exact Or.inl rfl
    | cons f xs => exact Or.inr ⟨f, xs, rfl⟩
  rcases hs with hs | ⟨f, xs, hs⟩
  ·
    have e : pop_env { t with locals := l } = none := pop_nil { t with locals := l } hs
    exact e.trans (pop_nil t hs).symm
  · have e : pop_env { t with locals := l } = some (popF f xs { t with locals := l }) :=
      pop_cons f xs { t with locals := l } hs
    exact e.trans (pop_cons f xs t hs).symm

theorem Lc_share (h : LR temp s.locals loc) (op : asm.memop) (v : Nat) (hv : v < temp) (a : HOL.word α) :
    Lc temp (share_inst op v a s) (share_inst op v a { s with locals := loc }) := by
  have key : ∀ r : Option (ffi.ffi_result F), Lc temp (sh_mem_set_var r v s : Option (result α) × _)
      (sh_mem_set_var r v { s with locals := loc }) := by
    intro r
    cases r with
    | none => exact Or.inl rfl
    | some r =>
      cases r with
      | FFI_final o => apply Lc_eq; simp only [sh_mem_set_var, flush_true]
      | FFI_return a b => exact Lc_none _ rfl (LR_insert _ _ h)
  cases op with
  | Load => exact key _
  | Load8 => exact key _
  | Load16 => exact key _
  | Load32 => exact key _
  | _ =>
    simp only [share_inst, LR_get h hv]
    split
    · first
        | unfold sh_mem_store
        | unfold sh_mem_store_byte
        | unfold sh_mem_store16
        | unfold sh_mem_store32
      dsimp only
      split
      · split
        · apply Lc_eq; simp only [flush_true]
        · exact Lc_none _ rfl h
      · exact Or.inl rfl
    · exact Or.inl rfl

theorem Lc_alloc (h : LR temp s.locals loc) (w : HOL.word α) (names : cutsets)
    (hn : every_name (fun x => x < temp) names) :
    Lc temp (alloc w names s) (alloc w names { s with locals := loc }) := by
  apply Lc_eq
  simp only [alloc, ← LR_cut h hn]
  cases cut_envs names s.locals with
  | none => simp only [flush_true]
  | some envs =>
    dsimp only
    have e : gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) { s with locals := loc })) =
        (gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s))).map
          (fun x => { x with locals := loc }) :=
      gc_locals (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)) loc
    rw [e]
    cases gc (push_env envs none (set_store stackLang.store_name.AllocSize (.Word w) s)) with
    | none => simp only [Option.map_none, flush_true]
    | some t =>
      dsimp only [Option.map_some]
      rw [pop_locals]
      cases pop_env t with
      | none => simp only [flush_true]
      | some u => rfl

theorem Lc_leaf (p : prog) (hp : isLeaf p) (h : LR temp s.locals loc)
    (hv : every_var (HOL.dimindex α) (fun x => x < temp) p) :
    Lc temp (evaluate (p,s)) (evaluate (p,{ s with locals := loc })) := by
  cases p with
  | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq => exact hp.elim
  | Skip => simp only [evaluate]; exact Lc_none _ rfl h
  | Break k => simp only [evaluate]; exact Or.inr ⟨loc, rfl, h, fun hn => (hn trivial).elim⟩
  | Continue k => simp only [evaluate]; exact Or.inr ⟨loc, rfl, h, fun hn => (hn trivial).elim⟩
  | Alloc n names =>
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.1]
    split
    · exact Lc_alloc h _ _ hv.2
    · exact Or.inl rfl
  | StoreConsts t1 t2 a o ws =>
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.2.2.1, LR_get h hv.2.2.2]
    split
    · split
      · exact Or.inl rfl
      · exact Lc_none _ rfl (LR_insert _ _ (LR_insert _ _ (LR_delete _ (LR_delete _ h))))
    · exact Or.inl rfl
  | Move n ms =>
    simp only [every_var] at hv
    have hv' : ∀ x ∈ ms.map Prod.snd, x < temp := (Aux.EVERY_iff _ _).1 hv.2
    simp only [evaluate, LR_gets h hv']
    split
    · split
      · refine Lc_none _ rfl ?_
        exact LR_alist _ _ h
      · exact Or.inl rfl
    · exact Or.inl rfl
  | Inst i =>
    simp only [every_var] at hv
    simp only [evaluate]
    cases hi : inst i s with
    | none => exact Or.inl rfl
    | some s1 =>
      obtain ⟨loc', h1, h2⟩ := inst_lr h i hv hi
      rw [h1]
      exact Lc_none _ rfl h2
  | Assign v e =>
    simp only [every_var] at hv
    simp only [evaluate, LR_exp h e hv.2]
    split
    · exact Lc_none _ rfl (LR_insert _ _ h)
    · exact Or.inl rfl
  | Get v n =>
    simp only [evaluate, show get_store n { s with locals := loc } = get_store n s from rfl]
    split
    · exact Lc_none _ rfl (LR_insert _ _ h)
    · exact Or.inl rfl
  | Set n e =>
    simp only [every_var] at hv
    simp only [evaluate, LR_exp h e hv]
    split
    · exact Or.inl rfl
    · split
      · exact Lc_none _ rfl h
      · exact Or.inl rfl
  | Store e v =>
    simp only [every_var] at hv
    simp only [evaluate, LR_exp h e hv.2, LR_get h hv.1]
    split
    · rename_i a w _ _
      simp only [mem_store]
      by_cases hd : s.mdomain a
      · simp only [if_pos hd]; exact Lc_none _ rfl h
      · simp only [if_neg hd]; exact Or.inl rfl
    · exact Or.inl rfl
  | Raise n =>
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv, show jump_exc { s with locals := loc } = jump_exc s from rfl]
    split
    · exact Or.inl rfl
    · split
      · exact Lc_refl _
      · exact Or.inl rfl
  | Return n ms =>
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.1, LR_gets h ((Aux.EVERY_iff _ _).1 hv.2), flush_false]
    split
    · exact Lc_refl _
    · exact Or.inl rfl
  | OpCurrHeap b d r =>
    simp only [every_var] at hv
    simp only [evaluate, LR_exp h (.Op b [.Var r,.Lookup .CurrHeap]) (by simp [every_var_exp, hv.2])]
    split
    · exact Lc_none _ rfl (LR_insert _ _ h)
    · exact Or.inl rfl
  | DataBufferWrite a b =>
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.1, LR_get h hv.2]
    split
    · split
      · exact Lc_none _ rfl h
      · exact Or.inl rfl
    · exact Or.inl rfl
  | FFI i a b c d ns =>
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.1, LR_get h hv.2.1, LR_get h hv.2.2.1, LR_get h hv.2.2.2.1,
      ← LR_cute h hv.2.2.2.2, flush_true]
    split
    · split
      · exact Or.inl rfl
      · split
        · split
          · exact Lc_refl _
          · exact Lc_refl _
        · exact Or.inl rfl
    · exact Or.inl rfl
  | ShareInst op v e =>
    simp only [every_var] at hv
    simp only [evaluate, LR_exp h e hv.2]
    split
    · exact Lc_share h _ _ hv.1 _
    · exact Or.inl rfl

theorem Lc_all (temp : Nat) (p : prog) (s : state α C F) : ∀ loc, LR temp s.locals loc →
    every_var (HOL.dimindex α) (fun x => x < temp) p →
    Lc temp (evaluate (p,s)) (evaluate (p,{ s with locals := loc })) := by
  induction p, s using ev_ind with
  | leaf p s hp => intro loc h hv; exact Lc_leaf p hp h hv
  | tick s =>
    intro loc h hv
    simp only [evaluate, flush_true]
    split
    · exact Lc_refl _
    · exact Lc_none _ rfl h
  | locv r l s =>
    intro loc h hv
    simp only [evaluate]
    split
    · exact Lc_none _ rfl (LR_insert _ _ h)
    · exact Or.inl rfl
  | install a b c d e n s =>
    intro loc h hv
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.1, LR_get h hv.2.1, LR_get h hv.2.2.1, LR_get h hv.2.2.2.1,
      LR_get h hv.2.2.2.2.1, ← LR_cute h hv.2.2.2.2.2]
    repeat' split
    all_goals first | exact Or.inl rfl | exact Lc_refl _
  | ptreq a b c d e s =>
    intro loc h hv
    simp only [every_var] at hv
    simp only [evaluate, LR_get h hv.2.1, LR_get h hv.2.2]
    split
    · split
      · exact Lc_none _ rfl (LR_insert _ _ h)
      · exact Lc_none _ rfl (LR_insert _ _ h)
    · exact Or.inl rfl
  | mt p s ih =>
    intro loc h hv
    simp only [every_var] at hv
    rw [ev_MT, ev_MT]
    by_cases h0 : s.termdep = 0
    · rw [if_pos h0]; exact Or.inl rfl
    rw [if_neg h0, if_neg h0]
    have H := ih h0 loc h hv
    dsimp only at H ⊢
    generalize evaluate (p,{ s with clock := MustTerminate_limit α, termdep := s.termdep - 1 }) = x at H ⊢
    rcases H with H | ⟨loc', H, h1, h2⟩
    · left; rw [H, if_neg (by simp)]
    · rw [H]
      by_cases ht : x.1 = some .TimeOut
      · left; rw [if_pos ht]
      · rw [if_neg ht, if_neg ht]
        exact Or.inr ⟨loc', rfl, h1, h2⟩
  | seq p q s ih1 ih2 =>
    intro loc h hv
    simp only [every_var] at hv
    rw [ev_Seq, ev_Seq]
    have H := ih1 loc h hv.1
    have ck := evaluate_ck p s
    generalize evaluate (p,s) = x at H ck ⊢
    rcases H with H | ⟨loc', H, h1, h2⟩
    · left; rw [H, if_neg (by simp)]; exact H
    · rw [H]
      by_cases ht : x.1 = none
      · rw [if_pos ht, if_pos ht]
        exact ih2 x.2 ck.2 ck.1 loc' h1 hv.2
      · rw [if_neg ht, if_neg ht]
        exact Or.inr ⟨loc', rfl, h1, h2⟩
  | ite c r ri p q s ih1 ih2 =>
    intro loc h hv
    simp only [every_var] at hv
    rw [ev_If, ev_If, LR_get h hv.1, LR_imm h hv.2.1]
    split
    · split
      · split
        · exact ih1 loc h hv.2.2.1
        · exact ih2 loc h hv.2.2.2
      · exact Or.inl rfl
    · exact Or.inl rfl
  | loop names body exits s ih1 ih2 =>
    intro loc h hv
    simp only [every_var] at hv
    have hc : cut_env (names,HOL.LN) s.locals = cut_env (names,HOL.LN) loc :=
      LR_cute h ⟨hv.1, trivial⟩
    rw [ev_Loop, ev_Loop]
    dsimp only
    rw [← hc]
    cases cut_env (names,HOL.LN) s.locals with
    | none => exact Or.inl rfl
    | some env => exact Lc_refl _
  | call ret dest args handler s ih =>
    intro loc h hv
    unfold every_var at hv
    have hg := LR_gets h ((Aux.EVERY_iff _ _).1 hv.1)
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · rw [ev_Call_none, ev_Call_none, hg]
      simp only [flush_true]
      cases get_vars args s with
      | none => exact Or.inl rfl
      | some ws =>
      dsimp only
      split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Lc_refl _
          · exact Or.inl rfl
    · rw [ev_Call_some, ev_Call_some, hg]
      dsimp only at hv ⊢
      rw [← LR_cut h hv.2.2.1]
      try simp only [flush_true]
      cases get_vars args s with
      | none => exact Or.inl rfl
      | some ws =>
      dsimp only
      split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · exact Lc_refl _

end Aux.M12PartC
