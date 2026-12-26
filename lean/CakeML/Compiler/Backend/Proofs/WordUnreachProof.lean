import CakeML.Compiler.Backend.WordUnreach
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Aux.M13PartG.Unreach

open Classical
noncomputable section

namespace word_unreachProof
open HOL wordLang wordSem sptree
open word_unreach

/- HOL4: copy_vars [] from to = to; copy_vars ((l,r)::rest) from to = insert l (THE (lookup r from)) (copy_vars rest from to) -/
def copy_vars {α : Type} [Nonempty α] : List (Nat × Nat) → HOL.num_map α → HOL.num_map α → HOL.num_map α
  | [], _, to => to
  | (l, r) :: rest, src, to =>
      sptree.insert l (HOL.THE (sptree.lookup r src)) (copy_vars rest src to)

/- HOL4: evaluate (Seq Skip p,s) = evaluate (p,^s) -/
theorem evaluate_Skip_Seq {α C F : Type} (p : wordLang.prog) (s : state α C F) :
    evaluate (.Seq .Skip p, s) = evaluate (p, s) := by
  rw [evaluate, show evaluate (.Skip,s) = (none,s) from by rw [evaluate]]
  simp [fix_clock]

/- HOL4: !p1 s. evaluate (Seq p1 Skip,s) = evaluate (p1,^s) -/
theorem evaluate_Seq_Skip {α C F : Type} : ∀ (p1 : wordLang.prog) (s : state α C F),
    evaluate (.Seq p1 .Skip, s) = evaluate (p1, s) := by
  intro p1 s
  rw [evaluate, fix_clock_evaluate]
  generalize he : evaluate (p1,s) = rt
  obtain ⟨r,t⟩ := rt
  by_cases h : r = none
  · subst r
    simp only [ite_true, evaluate]
  · simp [h]

/- HOL4: evaluate (Seq p1 (Seq p2 p3), s) = evaluate (Seq (Seq p1 p2) p3, s) -/
theorem evaluate_Seq_assoc {α C F : Type} (p1 p2 p3 : wordLang.prog) (s : state α C F) :
    evaluate (.Seq p1 (.Seq p2 p3), s) = evaluate (.Seq (.Seq p1 p2) p3, s) := by
  have ev (a b : wordLang.prog) (u : state α C F) :
      evaluate (.Seq a b,u) = if (evaluate (a,u)).1 = none then evaluate (b,(evaluate (a,u)).2) else evaluate (a,u) := by
    rw [evaluate, fix_clock_evaluate]
  rw [ev, ev, ev]
  generalize he : evaluate (p1,s) = rt
  obtain ⟨res,t⟩ := rt
  by_cases hr : res = none
  · subst res
    simp [he, ev]
  · simp [he, hr, ev]

/- HOL4: ALL_DISTINCT (MAP FST (merge_moves l1 l2)) -/
theorem ALL_DISTINCT_merge_moves (l1 l2 : List (Nat × Nat)) :
    HOL.ALL_DISTINCT ((merge_moves l1 l2).map Prod.fst) := by
  rw [Aux.ALL_DISTINCT_iff]
  unfold merge_moves
  have h := misc.anub_all_distinct_keys (l2.map (fun (x,y) =>
    match HOL.ALOOKUP l1 y with | none => (x,y) | some v => (x,v)) ++ l1) []
    ((Aux.ALL_DISTINCT_iff []).2 (by simp))
  rw [Aux.ALL_DISTINCT_iff] at h
  simpa using h

/- HOL4: ∀xs ys from to. copy_vars (xs ++ ys) from to = copy_vars xs from (copy_vars ys from to) -/
theorem copy_vars_append {α : Type} [Nonempty α] : ∀ (xs ys : List (Nat × Nat)) (src dst : HOL.num_map α),
    copy_vars (xs ++ ys) src dst = copy_vars xs src (copy_vars ys src dst) := by
  intro xs ys src dst
  induction xs generalizing ys src dst with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, copy_vars]
      exact congrArg (fun m => sptree.insert x.1 (HOL.THE (sptree.lookup x.2 src)) m) (ih ys src dst)

/- HOL4: evaluate (Move pri moves,s) = if ALL_DISTINCT (MAP FST moves) then case get_vars (MAP SND moves) s of NONE => (SOME Error,s) | SOME l => (NONE,s with locals := copy_vars moves s.locals s.locals) else (SOME Error,s) -/
theorem evaluate_Move {α C F : Type} (pri : Nat) (moves : List (Nat × Nat)) (s : state α C F) :
    evaluate (.Move pri moves, s) =
      if HOL.ALL_DISTINCT (moves.map Prod.fst) then
        match get_vars (moves.map Prod.snd) s with
        | none => (some .Error, s)
        | some _ => (none, {s with locals := copy_vars moves s.locals s.locals})
      else (some .Error, s) := by
  have hcopy : ∀ (ms : List (Nat × Nat)) (xs : List (word_loc α)),
      get_vars (ms.map Prod.snd) s = some xs →
      sptree.alist_insert (ms.map Prod.fst) xs s.locals = copy_vars ms s.locals s.locals := by
    intro ms
    induction ms with
    | nil =>
        intro xs h
        simp [get_vars] at h
        subst xs
        rfl
    | cons p ms ih =>
        intro xs h
        simp only [List.map_cons, get_vars] at h
        cases hv : get_var p.2 s with
        | none => simp [hv] at h
        | some v =>
            cases ht : get_vars (ms.map Prod.snd) s with
            | none => simp [hv, ht] at h
            | some vs =>
                simp [hv, ht] at h
                subst xs
                simp only [List.map_cons, sptree.alist_insert]
                rw [copy_vars]
                have hi := ih vs ht
                rw [hi]
                change sptree.insert p.1 v (copy_vars ms s.locals s.locals) = _
                have hlookup : sptree.lookup p.2 s.locals = some v := by simpa [get_var] using hv
                simp [HOL.THE, hlookup]
  unfold evaluate
  by_cases hd : HOL.ALL_DISTINCT (moves.map Prod.fst)
  · simp only [hd, ↓reduceIte]
    cases hvars : get_vars (moves.map Prod.snd) s with
    | none => simp [hvars]
    | some xs =>
        simp only [set_vars]
        rw [hcopy moves xs hvars]
  · simp [hd]

/- HOL4: ∀xs acc n w. MEM n acc ⇒ insert n w (copy_vars (anub xs acc) s t) = insert n w (copy_vars (anub xs (FILTER (λx. n ≠ x) acc)) s t) -/
theorem copy_vars_MEM_acc {α : Type} [Nonempty α] : ∀ (xs : List (Nat × Nat)) (acc : List Nat) (n : Nat) (w : α) (s t : HOL.num_map α),
    n ∈ acc → sptree.insert n w (copy_vars (misc.anub xs acc) s t) =
      sptree.insert n w (copy_vars (misc.anub xs (acc.filter (fun x => n ≠ x))) s t) := by
  intro xs
  induction xs with
  | nil => intro acc n w s t _; rfl
  | cons p xs ih =>
      intro acc n w s t hn
      obtain ⟨k, v⟩ := p
      simp only [misc.anub]
      by_cases hk : k = n
      · subst hk
        rw [if_pos hn, if_neg (by simp)]
        rw [copy_vars, Aux.M13PartG.insert_shadow, ih acc k w s t hn,
          ih (k :: acc.filter (fun x => k ≠ x)) k w s t (by simp)]
        congr 3
        simp
      · by_cases ha : k ∈ acc
        · rw [if_pos ha, if_pos (by simp [ha, Ne.symm hk])]
          exact ih acc n w s t hn
        · rw [if_neg ha, if_neg (by simp [ha])]
          rw [copy_vars, copy_vars, Aux.insert_comm _ _ _ _ _ (Ne.symm hk),
            Aux.insert_comm _ _ _ _ _ (Ne.symm hk),
            ih (k :: acc) n w s t (List.mem_cons_of_mem _ hn)]
          congr 4
          simp [Ne.symm hk]

/- HOL4: copy_vars (anub xs []) = copy_vars xs -/
theorem copy_vars_anub {α : Type} [Nonempty α] (xs : List (Nat × Nat)) (s t : HOL.num_map α) :
    copy_vars (misc.anub xs []) s t = copy_vars xs s t := by
  induction xs generalizing s t with
  | nil => rfl
  | cons p xs ih =>
      rw [misc.anub, if_neg (by simp)]
      rw [copy_vars]
      have hmem := copy_vars_MEM_acc xs [p.1] p.1 (HOL.THE (sptree.lookup p.2 s)) s t (by simp)
      calc
        sptree.insert p.1 (HOL.THE (sptree.lookup p.2 s)) (copy_vars (misc.anub xs [p.1]) s t) =
            sptree.insert p.1 (HOL.THE (sptree.lookup p.2 s)) (copy_vars (misc.anub xs []) s t) := by
              simpa [misc.anub] using hmem
        _ = sptree.insert p.1 (HOL.THE (sptree.lookup p.2 s)) (copy_vars xs s t) := by rw [ih]

/- HOL4: ∀l1 h1 x y. ALOOKUP l1 h1 = NONE ⇒ lookup h1 (copy_vars l1 x y) = lookup h1 y -/
theorem lookup_copy_vars_ignore {α : Type} [Nonempty α] : ∀ (l1 : List (Nat × Nat)) (h1 : Nat) (x y : HOL.num_map α),
    HOL.ALOOKUP l1 h1 = none → sptree.lookup h1 (copy_vars l1 x y) = sptree.lookup h1 y := by
  intro l1
  induction l1 with
  | nil => simp [copy_vars, HOL.ALOOKUP]
  | cons p l ih =>
      intro h1 x y hlook
      obtain ⟨k,r⟩ := p
      simp only [HOL.ALOOKUP] at hlook
      by_cases hk : k = h1
      · simp [hk] at hlook
      · have hi := ih h1 x y (by simpa [hk] using hlook)
        have hne : h1 ≠ k := fun e => hk e.symm
        rw [copy_vars, Aux.lookup_insert]
        simp only [hne, ↓reduceIte]
        exact hi

/- HOL4: ∀l1 h1 y s t z. ALOOKUP l1 h1 = SOME y ∧ lookup h1 (copy_vars l1 s t) = SOME z ⇒ THE (lookup y s) = z -/
theorem lookup_copy_vars {α : Type} [Nonempty α] : ∀ (l1 : List (Nat × Nat)) (h1 : Nat) (y : Nat) (src dst : HOL.num_map α) (z : α),
    HOL.ALOOKUP l1 h1 = some y ∧ sptree.lookup h1 (copy_vars l1 src dst) = some z →
      HOL.THE (sptree.lookup y src) = z := by
  intro l1
  induction l1 with
  | nil => simp [HOL.ALOOKUP] 
  | cons p l ih =>
      intro h1 y src dst z h
      obtain ⟨k,r⟩ := p
      simp only [HOL.ALOOKUP] at h
      by_cases hk : k = h1
      · simp [hk, copy_vars, Aux.lookup_insert] at h
        simpa [h.1] using h.2
      · have ha : HOL.ALOOKUP l h1 = some y := by simpa [hk] using h.1
        have hl : sptree.lookup h1 (copy_vars l src dst) = some z := by
          simpa [copy_vars, Aux.lookup_insert, Ne.symm hk] using h.2
        exact ih h1 y src dst z ⟨ha,hl⟩

/- HOL4: ∀xs s. (∃ws. get_vars xs s = SOME ws) ⇔ EVERY (λx. IS_SOME (lookup x s.locals)) xs -/
theorem get_vars_IS_SOME_lookup {α C F : Type} : ∀ (xs : List Nat) (s : state α C F),
    (∃ ws, get_vars xs s = some ws) ↔ HOL.EVERY (fun x => (sptree.lookup x s.locals).isSome) xs := by
  intro xs
  induction xs with
  | nil => intro s; simp [get_vars, HOL.EVERY]
  | cons x xs ih =>
      intro s
      simp only [get_vars, HOL.EVERY]
      constructor
      · rintro ⟨ws, hws⟩
        cases hx : get_var x s with
        | none => simp [hx] at hws
        | some v =>
            cases ht : get_vars xs s with
            | none => simp [ht] at hws
            | some ws' =>
                simp [hx, ht] at hws
                subst ws
                have hxs : (sptree.lookup x s.locals).isSome = true := by
                  change (get_var x s).isSome = true
                  rw [hx]
                  exact Option.isSome_some
                exact ⟨hxs, (ih s).1 ⟨ws', ht⟩⟩
      · intro h
        obtain ⟨hx, htail⟩ := h
        have hx' : ∃ v, get_var x s = some v := by
          simpa [Option.isSome_iff_exists] using hx
        obtain ⟨v, hv⟩ := hx'
        have ht' : ∃ ws, get_vars xs s = some ws := (ih s).2 htail
        obtain ⟨ws, hws⟩ := ht'
        refine ⟨v :: ws, ?_⟩
        simp [hv, hws]

/- HOL4: ∀xs acc p. EVERY p (MAP SND xs) ⇒ EVERY p (MAP SND (anub xs acc)) -/
theorem IMP_EVERY_MAP_SND_anub {α β : Type} : ∀ (xs : List (α × β)) (acc : List α) (p : β → Prop),
    HOL.EVERY p (xs.map Prod.snd) → HOL.EVERY p ((misc.anub xs acc).map Prod.snd) := by
  intro xs
  induction xs with
  | nil => simp [misc.anub, HOL.EVERY]
  | cons x xs ih =>
      intro acc p hp
      obtain ⟨hpx, htail⟩ := by simpa [HOL.EVERY] using hp
      simp only [misc.anub]
      by_cases hx : x.1 ∈ acc
      · rw [if_pos hx]
        exact ih acc p htail
      · rw [if_neg hx]
        constructor
        · exact hpx
        · exact ih (x.1 :: acc) p htail

/- HOL4: ∀l1 l2 s res s1. evaluate (Seq (Move n1 l1) (Move n2 l2),s) = (res,s1) ∧ res ≠ SOME Error ⇒ evaluate (Move m (merge_moves l1 l2),s) = (res,s1) -/
theorem merge_moves_Skip {α C F : Type} (n1 n2 m : Nat) (l1 l2 : List (Nat × Nat)) (s : state α C F) (res : Option (result α)) (s1 : state α C F) :
    evaluate (.Seq (.Move n1 l1) (.Move n2 l2), s) = (res, s1) ∧ res ≠ some .Error →
    evaluate (.Move m (merge_moves l1 l2), s) = (res, s1) := by
  rintro ⟨he, hr⟩
  have everyIff : ∀ (P : Nat → Prop) (l : List Nat), HOL.EVERY P l ↔ ∀ x ∈ l, P x := by
    intro P l
    induction l with
    | nil => simp [HOL.EVERY]
    | cons a l ih => simp [HOL.EVERY, ih]
  rw [Aux.M13PartG.ev_seq, evaluate_Move] at he
  by_cases hd : HOL.ALL_DISTINCT (l1.map Prod.fst)
  · rw [if_pos hd] at he
    cases hv : get_vars (l1.map Prod.snd) s with
    | none => simp [hv] at he; exact absurd he.1.symm hr
    | some vs =>
        simp only [hv, ite_true] at he
        rw [evaluate_Move] at he
        by_cases hd2 : HOL.ALL_DISTINCT (l2.map Prod.fst)
        · rw [if_pos hd2] at he
          have h1 := (everyIff _ _).1 ((get_vars_IS_SOME_lookup (l1.map Prod.snd) s).1 ⟨vs, hv⟩)
          cases hv2 : get_vars (l2.map Prod.snd) {s with locals := copy_vars l1 s.locals s.locals} with
          | none => rw [hv2] at he; cases he; exact absurd rfl hr
          | some vs2 =>
              rw [hv2] at he
              have h2 := (everyIff _ _).1
                ((get_vars_IS_SOME_lookup (l2.map Prod.snd) _).1 ⟨vs2, hv2⟩)
              dsimp only at he h2
              rw [evaluate_Move, if_pos (ALL_DISTINCT_merge_moves l1 l2)]
              have hsome : ∃ ws, get_vars ((merge_moves l1 l2).map Prod.snd) s = some ws := by
                apply (get_vars_IS_SOME_lookup _ s).2
                unfold merge_moves
                apply IMP_EVERY_MAP_SND_anub
                rw [everyIff]
                intro y hy
                simp only [List.map_append, List.mem_append] at hy
                rcases hy with hy | hy
                · simp only [List.map_map, List.mem_map] at hy
                  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hy
                  dsimp only [Function.comp]
                  cases hl : HOL.ALOOKUP l1 b with
                  | none =>
                      have := h2 b (List.mem_map.2 ⟨_, hab, rfl⟩)
                      rw [lookup_copy_vars_ignore l1 b _ _ hl] at this
                      exact this
                  | some c =>
                      exact h1 c (List.mem_map.2 ⟨_, Aux.ALOOKUP_some_mem _ _ _ hl, rfl⟩)
                · exact h1 y hy
              obtain ⟨ws, hws⟩ := hsome
              rw [hws]
              have hc : ∀ (l : List (Nat × Nat)) (T : HOL.num_map (word_loc α)),
                  (∀ x ∈ l.map Prod.snd, (sptree.lookup x (copy_vars l1 s.locals s.locals)).isSome) →
                  copy_vars (l.map (fun (x, y) =>
                    match HOL.ALOOKUP l1 y with
                    | none => (x, y)
                    | some v => (x, v))) s.locals T =
                  copy_vars l (copy_vars l1 s.locals s.locals) T := by
                intro l T
                induction l with
                | nil => intro _; rfl
                | cons p l ih =>
                    intro h
                    obtain ⟨a, b⟩ := p
                    have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
                    have hb := h b (List.mem_cons_self ..)
                    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hb
                    rw [List.map_cons]
                    show copy_vars ((match HOL.ALOOKUP l1 b with
                      | none => (a, b)
                      | some v => (a, v)) :: _) _ _ = _
                    cases hl : HOL.ALOOKUP l1 b with
                    | none =>
                        show sptree.insert a (HOL.THE (sptree.lookup b s.locals)) _ =
                          sptree.insert a (HOL.THE (sptree.lookup b (copy_vars l1 s.locals s.locals))) _
                        rw [hi, lookup_copy_vars_ignore l1 b _ _ hl]
                    | some c =>
                        have := lookup_copy_vars l1 b c _ _ z ⟨hl, hz⟩
                        show sptree.insert a (HOL.THE (sptree.lookup c s.locals)) _ =
                          sptree.insert a (HOL.THE (sptree.lookup b (copy_vars l1 s.locals s.locals))) _
                        rw [hi, this, hz]; rfl
              have hloc : copy_vars (merge_moves l1 l2) s.locals s.locals =
                  copy_vars l2 (copy_vars l1 s.locals s.locals) (copy_vars l1 s.locals s.locals) := by
                unfold merge_moves
                rw [copy_vars_anub, copy_vars_append]
                exact hc l2 _ h2
              rw [hloc]
              exact he
        · rw [if_neg hd2] at he; cases he; exact absurd rfl hr
  · simp [hd] at he
    exact absurd he.1.symm hr

/- HOL4: ∀p l1 l2 s res s1. evaluate (Seq (Move n1 l1) (Seq (Move n2 l2) p),s) = (res,s1) ∧ res ≠ SOME Error ⇒ evaluate (Seq (Move m (merge_moves l1 l2)) p,s) = (res,s1) -/
theorem merge_moves_thm {α C F : Type} (n1 n2 m : Nat) (p : wordLang.prog) (l1 l2 : List (Nat × Nat)) (s : state α C F) (res : Option (result α)) (s1 : state α C F) :
    evaluate (.Seq (.Move n1 l1) (.Seq (.Move n2 l2) p), s) = (res, s1) ∧ res ≠ some .Error →
    evaluate (.Seq (.Move m (merge_moves l1 l2)) p, s) = (res, s1) := by
  rintro ⟨he, hr⟩
  rw [evaluate_Seq_assoc] at he
  exact Aux.M13PartG.seq_refines
    (fun s res s1 h => merge_moves_Skip n1 n2 m l1 l2 s res s1 h)
    (Aux.M13PartG.refines_refl p) s res s1 ⟨he, hr⟩

/- HOL4: evaluate (Seq p1 p2,s) = (res,s1) ∧ res ≠ SOME Error ⇒ evaluate (SimpSeq p1 p2,s) = (res,s1) -/
theorem evaluate_SimpSeq {α C F : Type} (p1 p2 : wordLang.prog) (s : state α C F) (res : Option (result α)) (s1 : state α C F) :
    evaluate (.Seq p1 p2, s) = (res, s1) ∧ res ≠ some .Error → evaluate (SimpSeq p1 p2, s) = (res, s1) := by
  intro h
  rcases h with ⟨hev, hres⟩
  by_cases hp2 : p2 = .Skip
  · subst p2
    rw [evaluate_Seq_Skip] at hev
    simpa [SimpSeq] using hev
  · cases p1 with
    | Skip =>
        rw [evaluate_Skip_Seq] at hev
        simpa [SimpSeq, hp2] using hev
    | Move pri moves =>
        cases p2 with
        | Move pri2 moves2 =>
            simpa [SimpSeq, hp2, dest_Seq_Move] using
              (merge_moves_Skip pri pri2 (max pri pri2) moves moves2 s res s1 ⟨hev, hres⟩)
        | Seq q1 q2 =>
            cases q1 with
            | Move pri2 moves2 =>
                by_cases hq : q2 = .Skip
                · subst q2
                  have hmid : evaluate (.Seq (.Move pri moves) (.Move pri2 moves2), s) = (res,s1) := by
                    calc
                      evaluate (.Seq (.Move pri moves) (.Move pri2 moves2), s) =
                          evaluate (.Seq (.Seq (.Move pri moves) (.Move pri2 moves2)) .Skip, s) :=
                            (evaluate_Seq_Skip _ _).symm
                      _ = evaluate (.Seq (.Move pri moves) (.Seq (.Move pri2 moves2) .Skip), s) :=
                            (evaluate_Seq_assoc _ _ _ _).symm
                      _ = (res,s1) := hev
                  simpa [SimpSeq, hp2, dest_Seq_Move] using
                    (merge_moves_Skip pri pri2 (max pri pri2) moves moves2 s res s1 ⟨hmid, hres⟩)
                · simpa [SimpSeq, hp2, dest_Seq_Move, hq] using
                    (merge_moves_thm pri pri2 (max pri pri2) q2 moves moves2 s res s1 ⟨hev, hres⟩)
            | _ => simpa [SimpSeq, hp2, dest_Seq_Move] using hev
        | _ => first | exact False.elim (hp2 rfl) | simpa [SimpSeq, hp2, dest_Seq_Move] using hev
    | Raise n =>
        have hn : (evaluate (.Raise n, s)).1 ≠ none := by
          intro h
          cases hv : get_var n s
          · simp [evaluate, hv] at h
          · cases hj : jump_exc s <;> simp [evaluate, hv, hj] at h
        rw [evaluate, fix_clock_evaluate] at hev
        simp [hn] at hev
        simpa [SimpSeq, hp2] using hev
    | Return n ns =>
        have hn : (evaluate (.Return n ns, s)).1 ≠ none := by
          intro h
          cases hv : get_var n s
          · simp [evaluate, hv] at h
          · rename_i v
            cases hw : get_vars ns s
            · simp [evaluate, hv, hw] at h
            · cases hloc : v <;> simp [evaluate, hv, hw, hloc] at h
        rw [evaluate, fix_clock_evaluate] at hev
        simp [hn] at hev
        simpa [SimpSeq, hp2] using hev
    | Break n =>
        simp [evaluate, fix_clock, SimpSeq, hp2] at hev ⊢
        cases s <;> simp_all
    | Continue n =>
        simp [evaluate, fix_clock, SimpSeq, hp2] at hev ⊢
        cases s <;> simp_all
    | _ => simpa [SimpSeq, hp2, dest_Seq_Move] using hev

/- HOL4: push_env x' (case handler of NONE => NONE | SOME (y1,q2,y2,y3) => SOME (y1,Seq_assoc_right q2 Skip,y2,y3)) (dec_clock s) = push_env x' handler (dec_clock s) -/
theorem push_env_handler {α C F : Type} (x' : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    push_env x' (handler.map (fun h => (h.1, Seq_assoc_right h.2.1 .Skip, h.2.2.1, h.2.2.2))) (dec_clock s) = push_env x' handler (dec_clock s) := by
  cases handler <;> simp [push_env]

/- HOL4: ∀p1 p2 s res s1. evaluate (Seq p1 p2,^s) = (res,s1) ∧ res ≠ SOME Error ⇒ evaluate (Seq_assoc_right p1 p2,s) = (res,s1) -/
theorem evaluate_Seq_assoc_right_lemma {α C F : Type} : ∀ (p1 p2 : wordLang.prog) (s : state α C F) (res : Option (result α)) (s1 : state α C F),
    evaluate (.Seq p1 p2, s) = (res, s1) ∧ res ≠ some .Error → evaluate (Seq_assoc_right p1 p2, s) = (res, s1) := by
  have pos : ∀ p : wordLang.prog, 0 < sizeOf p := by intro p; cases p <;> simp <;> omega
  have key : ∀ (fuel : Nat) (p : wordLang.prog), sizeOf p ≤ fuel → ∀ acc,
      Aux.M13PartG.Refines α C F (.Seq p acc) (Seq_assoc_right_fuel fuel p acc) := by
    intro fuel
    induction fuel with
    | zero => intro p hp; have := pos p; omega
    | succ fuel ih =>
        intro p hp acc
        have ihS : ∀ q : wordLang.prog, sizeOf q ≤ fuel →
            Aux.M13PartG.Refines α C F q (Seq_assoc_right_fuel fuel q .Skip) := by
          intro q hq s res s1 h
          exact ih q hq .Skip s res s1 (by rw [evaluate_Seq_Skip]; exact h)
        have simp1 : ∀ p p' : wordLang.prog, Aux.M13PartG.Refines α C F p p' →
            Aux.M13PartG.Refines α C F (.Seq p acc) (SimpSeq p' acc) := by
          intro p p' h s res s1 hh
          exact evaluate_SimpSeq p' acc s res s1
            ⟨Aux.M13PartG.seq_refines h (Aux.M13PartG.refines_refl acc) s res s1 hh, hh.2⟩
        cases p with
        | Skip =>
            intro s res s1 h
            rw [evaluate_Skip_Seq] at h
            exact h.1
        | Seq q1 q2 =>
            simp only [prog.Seq.sizeOf_spec] at hp
            intro s res s1 h
            rw [← evaluate_Seq_assoc] at h
            simp only [Seq_assoc_right_fuel]
            exact ih q1 (by omega) _ s res s1
              ⟨Aux.M13PartG.seq_refines (Aux.M13PartG.refines_refl q1) (ih q2 (by omega) acc)
                s res s1 h, h.2⟩
        | If c n r q1 q2 =>
            simp only [prog.If.sizeOf_spec] at hp
            exact simp1 _ _ (Aux.M13PartG.if_refines (ihS q1 (by omega)) (ihS q2 (by omega)) c n r)
        | MustTerminate q =>
            simp only [prog.MustTerminate.sizeOf_spec] at hp
            exact simp1 _ _ (Aux.M13PartG.mt_refines (ihS q (by omega)))
        | Loop ns q es =>
            simp only [prog.Loop.sizeOf_spec] at hp
            exact simp1 _ _ (Aux.M13PartG.loop_refines (ihS q (by omega)) ns es)
        | Call ret dest args handler =>
            cases ret with
            | none =>
                intro s res s1 h
                rw [Aux.M13PartG.ev_seq, if_neg (Aux.M13PartG.call_none_ne _ _ _ _)] at h
                exact h.1
            | some x =>
                obtain ⟨x1, x2, q1, x3, x4⟩ := x
                simp only [prog.Call.sizeOf_spec, Option.some.sizeOf_spec, Prod.mk.sizeOf_spec] at hp
                refine simp1 _ _ (Aux.M13PartG.call_refines (ihS q1 (by omega))
                  (fun q => Seq_assoc_right_fuel fuel q .Skip) x1 x2 x3 x4 dest args handler ?_)
                rintro y1 q2 y2 y3 rfl
                simp only [Option.some.sizeOf_spec, Prod.mk.sizeOf_spec] at hp
                exact ihS q2 (by omega)
        | _ => exact simp1 _ _ (Aux.M13PartG.refines_refl _)
  intro p1 p2 s res s1 h
  exact key (sizeOf p1) p1 (Nat.le_refl _) p2 s res s1 h

/- HOL4: evaluate (Loop names c' exit_names,s) ... -/
theorem evaluate_Loop_body_eq {α C F : Type} (names exit_names : HOL.num_set) (p1 p2 : wordLang.prog) :
    (∀ (s : state α C F) (res : Option (result α)) (s1 : state α C F),
      evaluate (p1, s) = (res, s1) ∧ res ≠ some .Error → evaluate (p2, s) = (res, s1)) →
    ∀ (s : state α C F) (res : Option (result α)) (s1 : state α C F),
      evaluate (.Loop names p1 exit_names, s) = (res, s1) ∧ res ≠ some .Error →
      evaluate (.Loop names p2 exit_names, s) = (res, s1) := by
  intro h
  exact Aux.M13PartG.loop_refines h names exit_names

/- HOL4: ∀p s res s1. evaluate (p,s) = (res,s1) ∧ res ≠ SOME Error ⇒ evaluate (remove_unreach p,s) = (res,s1) -/
theorem evaluate_remove_unreach {α C F : Type} (p : wordLang.prog) (s : state α C F) (res : Option (result α)) (s1 : state α C F) :
    evaluate (p, s) = (res, s1) ∧ res ≠ some .Error → evaluate (remove_unreach p, s) = (res, s1) := by
  intro h
  simpa [remove_unreach] using
    (evaluate_Seq_assoc_right_lemma p .Skip s res s1 ⟨by simpa [evaluate_Seq_Skip] using h.1, h.2⟩)

end word_unreachProof
