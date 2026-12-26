import CakeML.Aux.M11PartF.Compile
import CakeML.Compiler.Backend.Proofs.BviTmcProof

/-! No `MutCons` operation is produced by the passes before `bvi_tmc`. -/

open Classical
noncomputable section
namespace Aux.M11PartF
open bvl_to_bvi backend_common
open bvi_tmcProof (no_mutcons no_mutcons_op)

theorem nmc_var (n) : no_mutcons (.Var n) ↔ True := ⟨fun _ => trivial, fun _ => .var n⟩
theorem nmc_force (n m) : no_mutcons (.Force n m) ↔ True := ⟨fun _ => trivial, fun _ => .force_ n m⟩
theorem nmc_if (a b c) : no_mutcons (.If a b c) ↔ no_mutcons a ∧ no_mutcons b ∧ no_mutcons c :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›⟩, fun h => .if_ _ _ _ h.1 h.2.1 h.2.2⟩
theorem nmc_let (xs e) : no_mutcons (.Let xs e) ↔ (∀ x ∈ xs, no_mutcons x) ∧ no_mutcons e :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .let_ _ _ h.1 h.2⟩
theorem nmc_raise (e) : no_mutcons (.Raise e) ↔ no_mutcons e :=
  ⟨fun h => by cases h; assumption, fun h => .raise_ _ h⟩
theorem nmc_tick (e) : no_mutcons (.Tick e) ↔ no_mutcons e :=
  ⟨fun h => by cases h; assumption, fun h => .tick_ _ h⟩
theorem nmc_call (n d xs h) : no_mutcons (.Call n d xs h) ↔
    (∀ x ∈ xs, no_mutcons x) ∧ (∀ e, h = some e → no_mutcons e) :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .call_ _ _ _ _ h.1 h.2⟩
theorem nmc_letcall (r t d xs e) : no_mutcons (.LetCall r t d xs e) ↔
    (∀ x ∈ xs, no_mutcons x) ∧ no_mutcons e :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .letcall_ _ _ _ _ _ h.1 h.2⟩
theorem nmc_return (xs) : no_mutcons (.Return xs) ↔ (∀ x ∈ xs, no_mutcons x) :=
  ⟨fun h => by cases h; assumption, fun h => .return_ _ h⟩
theorem nmc_op (op xs) : no_mutcons (.Op op xs) ↔ no_mutcons_op op ∧ (∀ x ∈ xs, no_mutcons x) :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .op_ _ _ h.1 h.2⟩

/-! ### bvi_let -/

theorem compile_list_map (env d) : ∀ xs, bvi_let.compile_list env d xs = xs.map (bvi_let.compile_sing env d)
  | [] => by simp [bvi_let.compile_list]
  | x :: xs => by simp [bvi_let.compile_list, compile_list_map env d xs]

theorem compile_exp_sing (x) : bvi_let.compile_exp x = bvi_let.compile_sing [] 0 x := by
  simp [bvi_let.compile_exp, bvi_let.compile, bvi_let.compile_list]

theorem mem_FRONT {α : Type} {x : α} {xs : List α} (h : x ∈ HOL.FRONT xs) : x ∈ xs := by
  rw [_root_.Aux.FRONT_eq] at h; exact List.dropLast_subset _ h

theorem LAST_mem {α : Type} [Nonempty α] {xs : List α} (h : xs ≠ []) : HOL.LAST xs ∈ xs := by
  rw [_root_.Aux.LAST_eq _ h]; exact List.getLast_mem _

theorem nmc_delete_var {x} (h : no_mutcons x) : no_mutcons (bvi_let.delete_var x) := by
  cases x <;> simp only [bvi_let.delete_var] <;> try exact h
  rw [nmc_op]; exact ⟨(by intro _ _ h; cases h), by simp⟩

theorem nmc_compile_sing {e} (h : no_mutcons e) : ∀ env d, no_mutcons (bvi_let.compile_sing env d e) := by
  induction h with
  | var n => intro env d; rw [bvi_let.compile_sing]; split <;> exact .var _
  | force_ n m => intro env d; rw [bvi_let.compile_sing]; split <;> exact .force_ _ _
  | if_ a b c _ _ _ i1 i2 i3 => intro env d; rw [bvi_let.compile_sing]; exact .if_ _ _ _ (i1 _ _) (i2 _ _) (i3 _ _)
  | raise_ e _ i => intro env d; rw [bvi_let.compile_sing]; exact .raise_ _ (i _ _)
  | tick_ e _ i => intro env d; rw [bvi_let.compile_sing]; exact .tick_ _ (i _ _)
  | op_ op xs ho _ i =>
    intro env d; rw [bvi_let.compile_sing, compile_list_map]
    refine .op_ _ _ ho ?_
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact i y hy _ _
  | return_ xs _ i =>
    intro env d; rw [bvi_let.compile_sing, compile_list_map]
    refine .return_ _ ?_
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact i y hy _ _
  | letcall_ r t dd xs e _ _ i j =>
    intro env d; rw [bvi_let.compile_sing, compile_list_map]
    refine .letcall_ _ _ _ _ _ ?_ (j _ _)
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact i y hy _ _
  | call_ n dd xs h _ _ i j =>
    intro env d; rw [bvi_let.compile_sing.eq_def]; dsimp only; rw [compile_list_map]
    refine .call_ _ _ _ _ ?_ ?_
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact i y hy _ _
    · intro e he
      cases h with
      | none => simp at he
      | some a => simp only [Option.some.injEq] at he; subst he; exact j a rfl _ _
  | let_ xs e _ _ i j =>
    intro env d; rw [bvi_let.compile_sing]
    simp only [compile_list_map]
    split
    · exact j _ _
    · next hl =>
      have hne : xs ≠ [] := by intro h; subst h; exact hl rfl
      split
      · refine .let_ _ _ ?_ (i _ (LAST_mem hne) _ _)
        intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact i y (mem_FRONT hy) _ _
      · refine .let_ _ _ ?_ (j _ _)
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact nmc_delete_var (i z hz _ _)

theorem nmc_compile_exp {e} (h : no_mutcons e) : no_mutcons (bvi_let.compile_exp e) := by
  rw [compile_exp_sing]; exact nmc_compile_sing h _ _

/-! ### bvl_to_bvi -/

theorem nmc_compile_int (i) : no_mutcons (compile_int i) := by
  unfold compile_int
  split <;> exact .op_ _ [] (by intro tag j h; cases h) (by simp)

theorem nmc_compile_op {op c} (h : ∀ x ∈ c, no_mutcons x) : no_mutcons (compile_op op c) := by
  have hz : ∀ i, no_mutcons (.Op (.IntOp (.Const i)) []) := fun i =>
    .op_ _ [] (by intro tag j h; cases h) (by simp)
  have hc : ∀ (b : Bool), ∀ x ∈ (if b = true then [bvi.exp.Op (.IntOp (.Const 0)) []] else c), no_mutcons x := by
    intro b x hx
    split at hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hz 0
    · exact h x hx
  unfold compile_op
  split
  case h_6 =>
    refine .let_ _ _ ?_ ?_
    · intro x hx
      split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .let_ _ _ h (hz 0)
        · exact hz 0
      · exact h x hx
    · simp [nmc_op, nmc_call, nmc_var, no_mutcons_op]
  all_goals first
    | (refine .op_ _ _ ?_ h
       intro tag i he
       subst he
       exact (by assumption : ∀ a b, closLang.op.MemOp (.MutCons tag i) = .MemOp (.MutCons a b) → False) tag i rfl)
    | exact .op_ _ _ (by intro _ _ h; cases h) h
    | exact .let_ _ _ h (hz 0)
    | exact .call_ _ _ _ _ h (by simp)
    | exact .let_ _ _ (hc _) (by simp [nmc_op, nmc_call, nmc_var, no_mutcons_op])
    | (split
       · first
         | exact nmc_compile_int _
         | exact .op_ _ _ (by intro _ _ h; cases h) (by simp)
       · first
         | (refine .let_ _ _ ?_ (nmc_compile_int _)
            simp only [List.mem_singleton, forall_eq]
            exact .op_ _ _ (by intro _ _ h; cases h) h)
         | exact .let_ _ _ h (by simp [nmc_op, nmc_var, no_mutcons_op]))

mutual
theorem CE.nmc {n e c l n1} : CE n e c l n1 → no_mutcons c ∧ ∀ p ∈ l, no_mutcons p.2.2
  | .var _ v => ⟨.var v, by simp⟩
  | .force _ _ _ => ⟨.force_ _ _, by simp⟩
  | .if_ h1 h2 h3 => by
    have i1 := h1.nmc; have i2 := h2.nmc; have i3 := h3.nmc
    clear h1 h2 h3
    refine ⟨.if_ _ _ _ i1.1 i2.1 i3.1, ?_⟩
    intro p hp; simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact i1.2 p hp
    · exact i2.2 p hp
    · exact i3.2 p hp
  | .let0 h1 h2 => by
    have i1 := h1.nmc; have i2 := h2.nmc
    clear h1 h2
    refine ⟨.call_ _ _ _ _ i1.1 (by simp), ?_⟩
    intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | hp
    · exact i1.2 p hp
    · exact i2.2 p hp
    · rw [hp]; exact nmc_compile_exp i2.1
  | .let1 _ h1 h2 => by
    have i1 := h1.nmc; have i2 := h2.nmc
    clear h1 h2
    refine ⟨.let_ _ _ i1.1 i2.1, ?_⟩
    intro p hp; simp only [List.mem_append] at hp
    rcases hp with hp | hp
    · exact i1.2 p hp
    · exact i2.2 p hp
  | .raise h => ⟨.raise_ _ h.nmc.1, h.nmc.2⟩
  | .tick h => ⟨.tick_ _ h.nmc.1, h.nmc.2⟩
  | .op h => ⟨nmc_compile_op h.nmc.1, h.nmc.2⟩
  | .call h => ⟨.call_ _ _ _ _ h.nmc.1 (by simp), h.nmc.2⟩
  | .handle h1 h2 h3 => by
    have i1 := h1.nmc; have i2 := h2.nmc; have i3 := h3.nmc
    clear h1 h2 h3
    refine ⟨.call_ _ _ _ _ i1.1 ?_, ?_⟩
    · intro e he; simp only [Option.some.injEq] at he; rw [← he]; exact i3.1
    intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact i1.2 p hp
    · exact i2.2 p hp
    · exact i3.2 p hp
    · rw [hp]; exact nmc_compile_exp i2.1
theorem CL.nmc {n es c l n1} : CL n es c l n1 → (∀ x ∈ c, no_mutcons x) ∧ ∀ p ∈ l, no_mutcons p.2.2
  | .nil _ => by simp
  | .cons h1 h2 => by
    have i1 := h1.nmc; have i2 := h2.nmc
    clear h1 h2
    refine ⟨?_, ?_⟩
    · intro x hx; rcases List.mem_cons.1 hx with hx | hx
      · rw [hx]; exact i1.1
      · exact i2.1 x hx
    · intro p hp; rcases List.mem_append.1 hp with hp | hp
      · exact i1.2 p hp
      · exact i2.2 p hp
end

theorem mem_add_metadata {α β γ δ : Type} {md : δ} {l : List (α × β × γ)} {p} :
    p ∈ add_metadata md l ↔ ∃ q ∈ l, p = (q.1, q.2.1, q.2.2, md) := by
  simp only [add_metadata, HOL.MAP, List.mem_map]
  constructor
  · rintro ⟨q, h, rfl⟩; exact ⟨q, h, rfl⟩
  · rintro ⟨q, h, rfl⟩; exact ⟨q, h, rfl⟩

theorem CP.nmc {α : Type} {n ps code n1} : CP (α := α) n ps code n1 → ∀ p ∈ code, no_mutcons p.2.2.1
  | .nil _ => by simp
  | .cons h1 h2 => by
    have i1 := h1.nmc; have i2 := h2.nmc
    clear h1 h2
    intro p hp
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · rw [hp]; exact nmc_compile_exp i1.1
    · obtain ⟨q, hq, hp⟩ := mem_add_metadata.1 hp; rw [hp]; exact i1.2 q hq
    · exact i2 p hp

theorem nmc_stubs (start n) : ∀ p ∈ stubs start n, no_mutcons p.2.2.1 := by
  simp [stubs, AllocGlobal_code, InitGlobals_code, ListLength_code, FromListByte_code, ToListByte_code,
    SumListLength_code, ConcatByte_code, nmc_op, nmc_call, nmc_let, nmc_if, nmc_var, no_mutcons_op]

/-! ### bvi_tailrec -/
open bvi_tailrec

theorem nmc_apply_op (op e1 e2) : no_mutcons (apply_op op e1 e2) ↔ no_mutcons e1 ∧ no_mutcons e2 := by
  have : no_mutcons_op (to_op op) := by cases op <;> intro _ _ h <;> cases h
  simp [apply_op, nmc_op, this]

theorem nmc_opbinargs {opr e a b} (h : opbinargs opr e = some (a, b)) (he : no_mutcons e) :
    no_mutcons a ∧ no_mutcons b := by
  unfold opbinargs at h
  split at h
  · unfold get_bin_args at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [nmc_op] using ((nmc_op _ _).1 he).2
    · simp at h
  · simp at h

theorem nmc_try_swap {loc opr e} (he : no_mutcons e) : no_mutcons (try_swap loc opr e) := by
  unfold try_swap
  split
  · exact he
  · split
    · exact he
    · next h =>
      split
      · have := nmc_opbinargs h he
        exact (nmc_apply_op _ _ _).2 ⟨this.2, this.1⟩
      · exact he

theorem nmc_check_op {ts opr loc e e2} (h : check_op ts opr loc e = some e2) (he : no_mutcons e) :
    no_mutcons e2 := by
  unfold check_op at h
  split at h
  · simp at h
  · next h1 =>
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact (nmc_apply_op _ _ _).2 (nmc_opbinargs h1 (nmc_try_swap he))
    · simp at h

theorem nmc_args_from {f t d args hdl} (h : args_from f = some (t, d, args, hdl)) (hf : no_mutcons f) :
    (∀ x ∈ args, no_mutcons x) ∧ (∀ e, hdl = some e → no_mutcons e) := by
  unfold args_from at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact (nmc_call _ _ _ _).1 hf
  · simp at h

theorem nmc_push_call {n op acc x f} (hx : no_mutcons x) (hf : no_mutcons f) :
    no_mutcons (push_call n op acc x (args_from f)) := by
  rcases h : args_from f with _ | ⟨t, d, args, hdl⟩
  · exact .var _
  · have := nmc_args_from h hf
    refine .call_ _ _ _ _ ?_ this.2
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact this.1 y hy
    · exact (nmc_apply_op _ _ _).2 ⟨.var _, hx⟩

theorem nmc_catchall {ts opr loc exp acc next r y}
    (h : (match check_op ts opr loc exp with
      | none => (False, apply_op opr (.Var acc) exp)
      | some v1 => match opbinargs opr v1 with
        | none => (False, apply_op opr (.Var acc) v1)
        | some (xs, f) => (True, push_call next opr acc xs (args_from f))) = (r, y))
    (he : no_mutcons exp) : no_mutcons y := by
  split at h
  · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact (nmc_apply_op _ _ _).2 ⟨.var _, he⟩
  · next h1 =>
    have h2 := nmc_check_op h1 he
    split at h
    · simp only [Prod.mk.injEq] at h; rw [← h.2]; exact (nmc_apply_op _ _ _).2 ⟨.var _, h2⟩
    · next h3 =>
      simp only [Prod.mk.injEq] at h; rw [← h.2]
      have := nmc_opbinargs h3 h2
      exact nmc_push_call this.1 this.2

theorem nmc_rewrite {e} (he : no_mutcons e) : ∀ loc next opr acc ts,
    no_mutcons (rewrite loc next opr acc ts e).2 := by
  induction he with
  | var n => intros; rw [rewrite]; exact .var _
  | force_ n m => intros; rw [rewrite]; exact .force_ _ _
  | tick_ e _ i => intros; rw [rewrite]; exact .tick_ _ (i _ _ _ _ _)
  | let_ xs e hxs _ _ i => intros; rw [rewrite]; exact .let_ _ _ hxs (i _ _ _ _ _)
  | if_ a b c ha hb hc _ i2 i3 =>
    intros; rw [rewrite]
    refine .if_ _ _ _ ha ?_ ?_
    · dsimp only; split
      · exact i2 _ _ _ _ _
      · exact (nmc_apply_op _ _ _).2 ⟨.var _, hb⟩
    · dsimp only; split
      · exact i3 _ _ _ _ _
      · exact (nmc_apply_op _ _ _).2 ⟨.var _, hc⟩
  | raise_ e h _ =>
    intro loc next opr acc ts
    rw [rewrite.eq_def]; exact nmc_catchall rfl (.raise_ _ h)
  | op_ op xs ho h _ =>
    intro loc next opr acc ts
    rw [rewrite.eq_def]; exact nmc_catchall rfl (.op_ _ _ ho h)
  | return_ xs h _ =>
    intro loc next opr acc ts
    rw [rewrite.eq_def]; exact nmc_catchall rfl (.return_ _ h)
  | letcall_ r t d xs e h h' _ _ =>
    intro loc next opr acc ts
    rw [rewrite.eq_def]; exact nmc_catchall rfl (.letcall_ _ _ _ _ _ h h')
  | call_ n d xs hd h h' _ _ =>
    intro loc next opr acc ts
    rw [rewrite.eq_def]; exact nmc_catchall rfl (.call_ _ _ _ _ h h')

theorem nmc_tailrec_compile_exp {loc next arity e a b}
    (h : bvi_tailrec.compile_exp loc next arity e = some (a, b)) (he : no_mutcons e) :
    no_mutcons a ∧ no_mutcons b := by
  unfold bvi_tailrec.compile_exp at h
  split at h
  · simp at h
  · next op _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := nmc_rewrite he loc next op arity (List.replicate arity .Any)
    refine ⟨?_, h1⟩
    unfold let_wrap
    refine .let_ _ _ ?_ h1
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact .var _
    · simp only [List.mem_singleton] at hx; subst hx
      cases op
      · exact .op_ _ [] (by intro tag i h; cases h) (by simp)
      · exact .op_ _ [] (by intro tag i h; cases h) (by simp)
      · exact .op_ _ [] (by intro tag i h; cases h) (by simp)
      · exact .var _

theorem nmc_compile_each : ∀ (prog : List (Nat × Nat × bvi.exp × metadata)) next,
    (∀ p ∈ prog, no_mutcons p.2.2.1) → ∀ p ∈ (bvi_tailrec.compile_each next prog).2, no_mutcons p.2.2.1
  | [], next, _ => by simp [bvi_tailrec.compile_each]
  | (loc, arity, e, md) :: xs, next, h => by
    have he : no_mutcons e := h _ (List.mem_cons_self ..)
    have hx : ∀ p ∈ xs, no_mutcons p.2.2.1 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [bvi_tailrec.compile_each]
    split
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact he
      · exact nmc_compile_each xs _ hx p hp
    · next h1 =>
      have := nmc_tailrec_compile_exp h1 he
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact this.1
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact this.2
        · exact nmc_compile_each xs _ hx p hp

end Aux.M11PartF
