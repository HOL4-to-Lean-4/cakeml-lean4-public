/-
  The case `Move` of `comp_correct`.
-/
import CakeML.Aux.M13PartM.CompEasy
import CakeML.Aux.M13PartM.ParMove

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config} {k f f' extra : Nat} {lens : List Nat}
variable {s s1 s2 : wordSem.state α (Nat × C) F} {t t' t1 : stackSem.state α C F}

/-- The variables and the temporary hold the environment `ρ`. -/
structure Env (k : Nat) (ρ : Option Nat → Option (word_loc α)) (s : wordSem.state α (Nat × C) F)
    (t : stackSem.state α C F) : Prop where
  loc : ∀ x, sptree.lookup (2*x) s.locals = ρ (some x)
  tmp : ∀ v, ρ none = some v → stackSem.get_var (k+1) t = some v

variable {ρ : Option Nat → Option (word_loc α)}

theorem ev_or (r1 r2 : Nat) {v} (h : stackSem.get_var r2 t = some v) :
    stackSem.evaluate (.Inst (.Arith (.Binop .Or r1 r2 (.Reg r2))),t) = (none,stackSem.set_var r1 v t) := by
  refine ev_Inst ?_
  simp [stackSem.inst, h]

theorem even_two (a : Nat) : EVEN (2*a) := even_mod.2 (by omega)

theorem env_set {a : Nat} {v} (e : Env k ρ s t) (ht : stackSem.get_var (k+1) t' = stackSem.get_var (k+1) t) :
    Env k (fun x => if x = some a then some v else ρ x) (wordSem.set_var (2*a) v s) t' := by
  constructor
  · intro x
    show sptree.lookup (2*x) (sptree.insert (2*a) v s.locals) = _
    rw [Aux.lookup_insert]
    by_cases h : x = a
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by simpa using h)]; exact e.loc x
  · intro v' hv
    rw [if_neg (by simp)] at hv
    rw [ht]; exact e.tmp v' hv

/-- Writing the target of a move from the register `r0`. -/
theorem move_write (h : SRel ac k f f' s t lens 0) (e : Env k ρ s t) {d : Option Nat} {v} {r0 : Nat}
    (hd : ∀ a, d = some a → a < f'+k) (hr : stackSem.get_var r0 t = some v) :
    ∃ t' s', stackSem.evaluate (wMoveSingle (format_var k d,.inl r0) (k,f,f'),t) = (none,t') ∧
      SRel ac k f f' s' t' lens 0 ∧ Env k (fun x => if x = d then some v else ρ x) s' t' ∧
      ∃ l, s' = {s with locals := l} := by
  cases d with
  | none =>
    refine ⟨stackSem.set_var (k+1) v t, s, ev_or _ _ hr, h.setHi (Nat.le_succ _) v, ⟨fun x => ?_, fun v' hv => ?_⟩, s.locals, rfl⟩
    · rw [if_neg (by simp)]; exact e.loc x
    · rw [if_pos rfl] at hv; cases hv; exact sget_set _ _ _
  | some a =>
    have ha := hd a rfl
    unfold format_var
    by_cases hk : a < k
    · simp only [if_pos hk]
      have h1 := h.setLo (r := 2*a) v (even_two a) (by omega)
      rw [show 2*a/2 = a by omega] at h1
      exact ⟨_, _, ev_or _ _ hr, h1, env_set e (sget_set_ne _ _ (by omega)), _, rfl⟩
    · simp only [if_neg hk]
      have h1 := h.setHiSlot (r := 2*a) v (even_two a) (by omega) (by omega)
      have h2 := slot_lt h (r := 2*a) (by omega) (by omega)
      rw [show 2*a/2 = a by omega] at h1 h2
      exact ⟨_, _, ev_StackStore h.use_stack h2 hr, h1, env_set e rfl, _, rfl⟩

theorem move_single (h : SRel ac k f f' s t lens 0) (e : Env k ρ s t) {d src : Option Nat} {v}
    (hd : ∀ a, d = some a → a < f'+k) (hv : ρ src = some v) :
    ∃ t' s', stackSem.evaluate (wMoveSingle (format_var k d,format_var k src) (k,f,f'),t) = (none,t') ∧
      SRel ac k f f' s' t' lens 0 ∧ Env k (fun x => if x = d then ρ src else ρ x) s' t' ∧
      ∃ l, s' = {s with locals := l} := by
  rw [hv]
  cases src with
  | none => exact move_write h e hd (e.tmp v hv)
  | some b =>
    have hb : wordSem.get_var (2*b) s = some v := (e.loc b).trans hv
    by_cases hk : b < k
    · have : format_var k (some b) = .inl b := if_pos hk
      rw [this]
      have h1 := h.getLo hb (by omega)
      rw [show 2*b/2 = b by omega] at h1
      exact move_write h e hd h1
    · have hf : format_var k (some b) = .inr b := if_neg hk
      rw [hf]
      obtain ⟨h1, h2⟩ := h.getHi hb (by omega)
      rw [show 2*b/2 = b by omega] at h1 h2
      cases d with
      | none =>
        refine ⟨stackSem.set_var (k+1) v t, s, ?_, h.setHi (Nat.le_succ _) v, ⟨fun x => ?_, fun v' hv => ?_⟩, s.locals, rfl⟩
        · show stackSem.evaluate (.StackLoad (k+1) _,t) = _
          rw [ev_StackLoad h.use_stack h1, EL_get h2]
        · rw [if_neg (by simp)]; exact e.loc x
        · rw [if_pos rfl] at hv; cases hv; exact sget_set _ _ _
      | some a =>
        have ha := hd a rfl
        by_cases hka : a < k
        · have hfa : format_var k (some a) = .inl a := if_pos hka
          rw [hfa]
          have h3 := h.setLo (r := 2*a) v (even_two a) (by omega)
          rw [show 2*a/2 = a by omega] at h3
          refine ⟨_, _, ?_, h3, env_set e (sget_set_ne _ _ (by omega)), _, rfl⟩
          show stackSem.evaluate (.StackLoad a _,t) = _
          rw [ev_StackLoad h.use_stack h1, EL_get h2]
        · have hfa : format_var k (some a) = .inr a := if_neg hka
          rw [hfa]
          have h' := h.setHi (Nat.le_refl k) v
          have e' : Env k ρ s (stackSem.set_var k v t) := ⟨e.loc, fun v' hv' => by
            rw [sget_set_ne _ _ (by omega)]; exact e.tmp v' hv'⟩
          have h3 := h'.setHiSlot (r := 2*a) v (even_two a) (by omega) (by omega)
          have h4 := slot_lt h' (r := 2*a) (by omega) (by omega)
          rw [show 2*a/2 = a by omega] at h3 h4
          refine ⟨_, _, ?_, h3, env_set e' rfl, _, rfl⟩
          show stackSem.evaluate (.Seq (.StackLoad k _) (.StackStore k _),t) = _
          rw [ev_Seq_none (ev_StackLoad h.use_stack h1), EL_get h2]
          exact ev_StackStore h'.use_stack h4 (sget_set _ _ _)

theorem ev_wMoveAux_cons (x) (xs) (kf : Nat × Nat × Nat) (t : stackSem.state α C F) :
    stackSem.evaluate (wMoveAux (x :: xs) kf,t) = stackSem.evaluate (.Seq (wMoveSingle x kf) (wMoveAux xs kf),t) := by
  cases xs with
  | nil => exact (ev_Seq_Skip _ t).symm
  | cons y xs => rw [wMoveAux]; simp

theorem moves_sim : ∀ (l : List (Option Nat × Option Nat)) (ρ : Option Nat → Option (word_loc α))
    (s : wordSem.state α (Nat × C) F) (t : stackSem.state α C F),
    Dfd l ρ → (∀ d r, (some d,r) ∈ l → d < f'+k) → SRel ac k f f' s t lens 0 → Env k ρ s t →
    ∃ t' s', stackSem.evaluate (wMoveAux (l.map (fun p => (format_var k p.1,format_var k p.2))) (k,f,f'),t) = (none,t') ∧
      SRel ac k f f' s' t' lens 0 ∧ Env k (parmove.seqsem l ρ) s' t' ∧ ∃ l, s' = {s with locals := l}
  | [], ρ, s, t, _, _, h, e => ⟨t, s, ev_Skip t, h, by rw [seq_nil]; exact e, s.locals, rfl⟩
  | (d,r) :: l, ρ, s, t, hd, hb, h, e => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd.1
    obtain ⟨t1, s1, e1, h1, g1, l1, q1⟩ := move_single h e (d := d) (fun a ha => hb a r (by rw [ha]; simp)) hv
    obtain ⟨t2, s2, e2, h2, g2, l2, q2⟩ := moves_sim l _ s1 t1 hd.2 (fun d' r' hm => hb d' r' (List.mem_cons_of_mem _ hm)) h1 (by
      refine Eq.mp ?_ g1
      congr 1
      funext x
      by_cases q : x = d <;> simp [q])
    refine ⟨t2, s2, ?_, h2, by rw [seq_cons]; exact g2, l2, by rw [q2, q1]⟩
    rw [List.map_cons, ev_wMoveAux_cons, ev_Seq_none e1, e2]

/-- Values after a parallel move. -/
theorem al_get (s : wordSem.state α (Nat × C) F) : ∀ (ms : List (Nat × Nat)) (xs) (L : HOL.num_map (word_loc α)),
    wordSem.get_vars (ms.map Prod.snd) s = some xs → (ms.map Prod.fst).Nodup →
    (∀ d r, (d,r) ∈ ms → sptree.lookup d (sptree.alist_insert (ms.map Prod.fst) xs L) = wordSem.get_var r s ∧
      (wordSem.get_var r s).isSome) ∧
    (∀ x, (∀ r, (x,r) ∉ ms) → sptree.lookup x (sptree.alist_insert (ms.map Prod.fst) xs L) = sptree.lookup x L)
  | [], xs, L, _, _ => ⟨by simp, fun x _ => rfl⟩
  | (d,r) :: ms, xs, L, h, hn => by
    rw [List.map_cons, wordSem.get_vars] at h
    rcases h1 : wordSem.get_var r s with _ | v <;> rcases h2 : wordSem.get_vars (ms.map Prod.snd) s with _ | ys <;>
      simp only [h1, h2] at h <;> cases h
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨i1, i2⟩ := al_get s ms ys L h2 hn.2
    constructor
    · intro d' r' hm
      show sptree.lookup d' (sptree.insert d v _) = _ ∧ _
      rw [Aux.lookup_insert]
      rcases List.mem_cons.1 hm with hm2 | hm2
      · cases hm2; rw [if_pos rfl, h1]; exact ⟨rfl, rfl⟩
      · rw [if_neg]
        · exact i1 d' r' hm2
        · rintro rfl; exact hn.1 (List.mem_map.2 ⟨_, hm2, rfl⟩)
    · intro x hx
      show sptree.lookup x (sptree.insert d v _) = _
      rw [Aux.lookup_insert, if_neg]
      · exact i2 x (fun r' hm => hx r' (List.mem_cons_of_mem _ hm))
      · rintro rfl; exact hx r (by simp)

theorem wf_alist : ∀ (vs : List Nat) (xs : List (word_loc α)) (L : HOL.num_map (word_loc α)),
    sptree.wf L → sptree.wf (sptree.alist_insert vs xs L)
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | _ :: vs, _ :: xs, L, h => M3PartA.wf_insert _ _ _ (wf_alist vs xs L h)

theorem mem_le_MAX {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ HOL.MAX_LIST l := by
  rw [Aux.MAX_LIST_eq]
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem CC_Move (pri : Nat) (ms : List (Nat × Nat)) : CC ac (.Move pri ms) s := by
  intro k f f' res s1 t bs bs' sprog lens he hr h hp hf hc _ _ hm
  rw [wordSem.evaluate] at he
  rw [comp.eq_def] at hc; cases hc
  split at he
  rotate_left
  · cases he; exact absurd rfl hr
  rename_i hnd
  have hnd := (Aux.ALL_DISTINCT_iff _).1 hnd
  rcases h1 : wordSem.get_vars (ms.map Prod.snd) s with _ | xs
  · simp only [h1] at he; cases he; exact absurd rfl hr
  simp only [h1] at he; cases he
  obtain ⟨p1, p2⟩ := hp.1
  have p1 := (Aux.M12PartF.every_iff _ _).1 p1
  have p2 := (Aux.M12PartF.every_iff _ _).1 p2
  have ev1 : ∀ d r, (d,r) ∈ ms → d = 2*(d/2) ∧ r = 2*(r/2) := by
    intro d r hd
    have q1 : d % 2 = 0 := p1 d (List.mem_map.2 ⟨_, hd, rfl⟩)
    have q2 : r % 2 = 0 := p2 r (List.mem_map.2 ⟨_, hd, rfl⟩)
    omega
  have bd : ∀ d r, (d,r) ∈ ms → d < 2*f'+2*k := by
    intro d r hd
    refine Nat.lt_of_le_of_lt (mem_le_MAX ?_) hm
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, hd, rfl⟩)
  let L := sptree.alist_insert (ms.map Prod.fst) xs s.locals
  obtain ⟨g1, g2⟩ := al_get s ms xs s.locals h1 hnd
  let ρ0 : Option Nat → Option (word_loc α) := fun x => match x with
    | none => none | some x => sptree.lookup (2*x) s.locals
  let T : Option Nat → Option (word_loc α) := fun x => match x with
    | none => none | some x => sptree.lookup (2*x) L
  have hmem : ∀ d r, (d,r) ∈ ms.map (fun p => (p.1/2,p.2/2)) → (2*d,2*r) ∈ ms := by
    intro d r hd
    obtain ⟨⟨a, b⟩, q1, q2⟩ := List.mem_map.1 hd
    obtain ⟨q3, q4⟩ := ev1 a b q1
    cases q2
    show (2*(a/2),2*(b/2)) ∈ ms
    rw [← q3, ← q4]; exact q1
  obtain ⟨r1, r2, r3⟩ := parmove_ok (P := fun d => d < f'+k) (T := T) (ρ0 := ρ0) (ms.map (fun p => (p.1/2,p.2/2)))
    (by
      rw [List.map_map]
      have : ms.map (Prod.fst ∘ fun p : Nat × Nat => (p.1/2,p.2/2)) = (ms.map Prod.fst).map (·/2) := by
        rw [List.map_map]; rfl
      rw [this]
      unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hnd
      intro a b ha hb hab
      have q1 : a % 2 = 0 := p1 a ha
      have q2 : b % 2 = 0 := p1 b hb
      omega)
    (fun d r hd => by
      have q := hmem d r hd
      obtain ⟨q1, q2⟩ := g1 _ _ q
      have q3 := bd _ _ q
      refine ⟨?_, ?_, by omega⟩
      · exact q1.symm
      · show (sptree.lookup (2*d) L).isSome
        rw [q1]; exact q2)
    (fun x hx => by
      refine (g2 (2*x) (fun r hm => hx (r/2) ?_)).symm
      exact List.mem_map.2 ⟨_, hm, by simp⟩)
  obtain ⟨t', s', e1, h2, e2, l2, rfl⟩ := moves_sim _ ρ0 s t r1 r3 h ⟨fun _ => rfl, fun v hv => by cases hv⟩
  refine .of_eval e1 ?_
  exact { h2 with
    wf := wf_alist _ _ _ h.wf
    locals := by
      intro n v hv
      have hv : sptree.lookup n L = some v := hv
      have hn : n % 2 = 0 := by
        by_cases q : ∃ r, (n,r) ∈ ms
        · obtain ⟨r, q⟩ := q; have := (ev1 n r q).1; omega
        · have q1 := g2 n (fun r hm => q ⟨r, hm⟩)
          have q1 : sptree.lookup n L = _ := q1
          rw [hv] at q1
          exact even_mod.1 (h.locals n v q1.symm).1
      have hv2 : sptree.lookup (2*(n/2)) L = some v := by rw [show 2*(n/2) = n by omega]; exact hv
      have q3 := (e2.loc (n/2)).trans (r2 (n/2))
      have q3 : sptree.lookup (2*(n/2)) l2 = sptree.lookup (2*(n/2)) L := q3
      rw [hv2, show 2*(n/2) = n by omega] at q3
      exact h2.locals n v q3 }

end
end Aux.M13PartM
