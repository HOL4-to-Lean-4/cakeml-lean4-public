import CakeML.Aux.M17PartY.StackSwap

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error result abort)
open dataLang (prog)
namespace Aux.M17PartY

variable {α β : Type} {s t u w : state α β} {x y : Out α β}

abbrev Handler := Option (Nat × prog)

def resume (k : Nat) (save : List v → state α β → state α β) (hd : Handler)
    (o : Out α β) : Out α β :=
  match _h : o with
  | (none, a) => (some (Rerr (Rabort Rtype_error)), a)
  | (some (.Rval zs), a) =>
    if LENGTH zs = k then
      match pop_env a with
      | none => (some (Rerr (Rabort Rtype_error)), a)
      | some b => (none, save zs b)
    else (some (Rerr (Rabort Rtype_error)), a)
  | (some (.Rerr (.Rraise z)), a) =>
    match hd with
    | none => (some (Rerr (Rraise z)), a)
    | some (n, c) => evaluate (c, set_var n z a)
  | (some (.Rerr (.Rabort e)), a) => (some (Rerr (Rabort e)), a)

def Sim (c : prog) (s t : state α β) :=
  Post s t (evaluate (c, s)) (evaluate (c, t))

theorem Post.resume {hd : Handler} {e : spt v}
    (h : Same s t)
    (p : Post (push_env e (IS_SOME hd) s) (push_env e (IS_SOME hd) t) x y)
    (k : Nat) (save : List v → state α β → state α β)
    (ok : ∀ zs a b, Same a b → Stable a b (save zs a) (save zs b))
    (clk : x.2.clock ≤ s.clock)
    (ih : ∀ n c, hd = some (n, c) → ∀ a b : state α β, a.clock ≤ s.clock → Same a b → Sim c a b) :
    Post s t (resume k save hd x) (resume k save hd y) := by
  cases p with
  | bad | done => exact .bad
  | ret g =>
    obtain ⟨a, b, hl, hr, hg⟩ := Stable.pop h g
    simp only [resume, hl, hr]
    split
    · exact .done (hg.trans (ok _ a b hg.toSame))
    · exact .bad
  | stop g l r => exact .stop g l r
  | @raised a y z l r =>
    cases hd with
    | none =>
      simp only [IS_SOME, target_push] at l r
      refine .raised l fun f hf => ?_
      obtain ⟨b, rfl, hb, he⟩ := r f hf
      exact ⟨b, rfl, hb, he⟩
    | some q =>
      obtain ⟨n, c⟩ := q
      simp only [IS_SOME, target_handler, Option.some.injEq] at l r
      obtain ⟨b, rfl, hb, he⟩ := r _ rfl
      simp only [frame, Prod.mk.injEq] at l hb
      have ab : Stable s t a b :=
        ⟨⟨he, l.1.symm.trans hb.1.symm, l.2.2.symm.trans (h.hand.trans hb.2.2.symm),
          by rw [← l.2.1, hb.2.1, h.len]⟩, l.2.1.symm, hb.2.1, l.2.2.symm, hb.2.2⟩
      have g := ab.trans (ab.toSame.set n z)
      exact g.castPost (ih n c rfl _ _ clk g.toSame)

-- Recursion measure shared by sequenced subprograms, handlers and calls.
def Smaller (c : prog) (s : state α β) :=
  ∀ (q : prog) (a b : state α β), Prod.Lex (· < ·) (· < ·)
    (a.clock, sizeOf q) (s.clock, sizeOf c) → Same a b → Sim q a b

theorem Smaller.sub {c q : prog} (ih : Smaller c s) (sz : sizeOf q < sizeOf c)
    (a b : state α β) (hc : a.clock ≤ s.clock) (h : Same a b) : Sim q a b := by
  apply ih q a b _ h
  rcases Nat.lt_or_eq_of_le hc with lt | eq
  · exact .left _ _ lt
  · rw [eq]
    exact .right _ sz

theorem Smaller.seq {p q : prog} (ih : Smaller (.Seq p q) s) (h : Same s t) :
    Sim (.Seq p q) s t := by
  have hp : Post s t (evaluate (p, s)) (evaluate (p, t)) :=
    ih.sub (q := p) (by simp; omega) s t (Nat.le_refl _) h
  have he := hp.seq q (ih.sub (q := q) (by simp; omega)) (evaluateAux_clock p s)
  unfold Sim
  rw [evaluate.eq_8, evaluate.eq_8, evaluateAux_fix_clock, evaluateAux_fix_clock]
  generalize evaluate (p, s) = a, evaluate (p, t) = b at he ⊢
  cases a; cases b
  exact he

theorem Smaller.tail {c : prog} (ih : Smaller c s) (h : Same s t) (nz : s.clock ≠ 0)
    (q : prog) (vs : List v) (sz : Option Nat) :
    Post s t (tailResult (evaluate (q, call_env vs sz (dec_clock s))))
      (tailResult (evaluate (q, call_env vs sz (dec_clock t)))) := by
  have g := h.tick.trans (h.tick.toSame.call vs sz)
  have he : Post _ _ _ _ := ih q _ _ (.left _ _ (evaluateAux_clock_step nz)) g.toSame
  exact g.castPost he.tail

theorem Smaller.enter {c : prog} (ih : Smaller c s) (h : Same s t) (nz : s.clock ≠ 0)
    (q : prog) (vs : List v) (sz : Option Nat) (e : spt v) (hd : Handler)
    (k : Nat) (save : List v → state α β → state α β)
    (ok : ∀ zs a b, Same a b → Stable a b (save zs a) (save zs b)) :
    let a := call_env vs sz (push_env e (IS_SOME hd) (dec_clock s))
    let b := call_env vs sz (push_env e (IS_SOME hd) (dec_clock t))
    Post s t (resume k save hd (evaluate (q, a))) (resume k save hd (evaluate (q, b))) := by
  intro a b
  have g := (h.tick.toSame.push e (IS_SOME hd)).call vs sz
  have hc : a.clock = (dec_clock s).clock := evaluateAux_push_env_clock _ _ _
  have lt : a.clock < s.clock := hc ▸ evaluateAux_clock_step nz
  have he := g.castPost (ih q a b (.left _ _ lt) g.toSame)
  apply h.tick.castPost
  refine he.resume h.tick.toSame k save ok (Nat.le_trans (evaluateAux_clock q a) (Nat.le_of_eq hc)) ?_
  intro n d _ u w hu hw
  exact ih d u w (.left _ _ (Nat.lt_of_le_of_lt hu (evaluateAux_clock_step nz))) hw


set_option maxHeartbeats 1200000 in
theorem Smaller.call {ret dest args hd} (ih : Smaller (.Call ret dest args hd) s) (h : Same s t) :
    Sim (.Call ret dest args hd) s t := by
  unfold Sim
  rw [evaluate.eq_11, evaluate.eq_11, ← h.loc, ← h.code, ← h.sizes, ← h.clock]
  cases get_vars args s.locals with
  | none => exact .bad
  | some xs =>
    simp only
    cases find_code dest xs s.code s.stack_frame_sizes with
    | none => exact .bad
    | some body =>
      obtain ⟨vs, q, sz⟩ := body
      cases ret with
      | none =>
        simp only
        split
        · split
          · exact h.stop _
          · rename_i nz
            exact ih.tail h nz q vs sz
        · exact .bad
      | some pair =>
        obtain ⟨ns, names⟩ := pair
        simp only
        split
        · exact .bad
        · cases cut_env names s.locals with
          | none => exact .bad
          | some e =>
            simp only
            split
            · exact ((h.tick.toSame.push e (IS_SOME hd)).call vs sz).toSame.clear
            · rename_i nz
              rw [evaluateAux_fix_clock, evaluateAux_fix_clock]
              exact ih.enter h nz q vs sz e hd (LENGTH ns) (set_vars ns)
                (fun zs _ _ g => g.sets ns zs)


theorem Post.convert {a b : Out α β} (p : Post s t x y) (hl : x = a) (hr : y = b) :
    Post s t a b := hl ▸ hr ▸ p

set_option maxHeartbeats 1200000 in
theorem Smaller.force {ret loc src} (ih : Smaller (.Force ret loc src) s) (h : Same s t) :
    Sim (.Force ret loc src) s t := by
  unfold Sim
  rw [evaluate.eq_10, evaluate.eq_10, ← h.loc, ← h.code, ← h.sizes, ← h.clock, ← h.refs]
  cases get_var src s.locals with
  | none => exact .bad
  | some thunk =>
    simp only
    cases dest_thunk thunk s.refs with
    | BadRef | NotThunk => exact .bad
    | IsThunk mode z =>
      cases mode with
      | Evaluated =>
        cases ret with
        | none => exact .ret h.flush
        | some pair =>
          obtain ⟨dest, names⟩ := pair
          simp only
          cases cut_env names s.locals with
          | none => exact .bad
          | some e =>
            have g := (h.locals e).trans ((h.locals e).toSame.set dest z)
            simp only
            apply Post.done
            simpa only [← h.sizes, ← h.clock, ← h.code, ← h.refs] using g
      | NotEvaluated =>
        simp only
        cases find_code (some loc) [thunk, z] s.code s.stack_frame_sizes with
        | none => exact .bad
        | some body =>
          obtain ⟨vs, q, sz⟩ := body
          cases ret with
          | none =>
            simp only
            split
            · simpa only [← h.sizes, ← h.clock, ← h.code, ← h.refs] using
                (h.clear (s := s) (t := t))
            · rename_i nz
              exact ih.tail h nz q vs sz
          | some pair =>
            obtain ⟨dest, names⟩ := pair
            simp only
            cases cut_env names s.locals with
            | none => exact .bad
            | some e =>
              simp only
              split
              · exact ((h.tick.toSame.push e False).call vs sz).toSame.clear
              · rename_i nz
                rw [evaluateAux_fix_clock, evaluateAux_fix_clock]
                have he := ih.enter h nz q vs sz e none 1 (fun zs => set_var dest (HD zs))
                  (fun zs _ _ g => g.set dest (HD zs))
                simp only [IS_SOME] at he
                apply he.convert <;> split <;> rename_i eqn <;> rw [eqn] <;>
                  first | rfl | rename_i err _; cases err <;> rfl

end Aux.M17PartY
