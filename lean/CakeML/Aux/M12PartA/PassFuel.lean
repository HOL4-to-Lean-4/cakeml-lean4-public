import CakeML.Compiler.Backend.WordAlloc

/-! Fuel irrelevance for the fuelled passes `apply_colour` and `remove_dead`. -/

noncomputable section
namespace Aux.M12PartA
open HOL Classical wordLang word_alloc

theorem prog_size_pos (p : wordLang.prog) : 1 ≤ sizeOf p := by
  cases p <;> simp <;> omega

theorem apply_colour_fuel_irrel (f : Nat → Nat) : ∀ (a b : Nat) (p : wordLang.prog),
    sizeOf p ≤ a → sizeOf p ≤ b → apply_colour_fuel a f p = apply_colour_fuel b f p := by
  intro a
  induction a with
  | zero => intro b p h; have := prog_size_pos p; omega
  | succ a ih =>
      intro b p ha hb
      cases b with
      | zero => have := prog_size_pos p; omega
      | succ b =>
          cases p with
          | Seq p q =>
              simp only [prog.Seq.sizeOf_spec] at ha hb
              simp only [apply_colour_fuel]
              rw [ih b p (by omega) (by omega), ih b q (by omega) (by omega)]
          | If c r ri p q =>
              simp only [prog.If.sizeOf_spec] at ha hb
              simp only [apply_colour_fuel]
              rw [ih b p (by omega) (by omega), ih b q (by omega) (by omega)]
          | MustTerminate p =>
              simp only [prog.MustTerminate.sizeOf_spec] at ha hb
              simp only [apply_colour_fuel]
              rw [ih b p (by omega) (by omega)]
          | Loop n p e =>
              simp only [prog.Loop.sizeOf_spec] at ha hb
              simp only [apply_colour_fuel]
              rw [ih b p (by omega) (by omega)]
          | Call ret dest args h =>
              rcases ret with _ | ⟨vs,cuts,rh,l1,l2⟩ <;> rcases h with _ | ⟨v,hp,l3,l4⟩ <;>
                simp only [prog.Call.sizeOf_spec, Option.some.sizeOf_spec, Option.none.sizeOf_spec,
                  Prod.mk.sizeOf_spec] at ha hb <;>
                simp only [apply_colour_fuel, Option.map_some, Option.map_none]
              · rw [ih b hp (by omega) (by omega)]
              · rw [ih b rh (by omega) (by omega)]
              · rw [ih b rh (by omega) (by omega), ih b hp (by omega) (by omega)]
          | _ => simp only [apply_colour_fuel]

theorem apply_colour_fuel_eq (f : Nat → Nat) (a : Nat) (p : wordLang.prog) (h : sizeOf p ≤ a) :
    apply_colour_fuel a f p = apply_colour f p :=
  apply_colour_fuel_irrel f a _ p h (Nat.le_refl _)

theorem remove_dead_fuel_irrel (bits : Nat) : ∀ (a b : Nat) (p : wordLang.prog)
    (live : HOL.num_set) (nlive : List stackLang.store_name)
    (lt : List (HOL.num_set × HOL.num_set)),
    sizeOf p ≤ a → sizeOf p ≤ b →
    remove_dead_fuel a bits p live nlive lt = remove_dead_fuel b bits p live nlive lt := by
  intro a
  induction a with
  | zero => intro b p _ _ _ h; have := prog_size_pos p; omega
  | succ a ih =>
      intro b p live nlive lt ha hb
      cases b with
      | zero => have := prog_size_pos p; omega
      | succ b =>
          cases p with
          | Seq p q =>
              simp only [prog.Seq.sizeOf_spec] at ha hb
              simp only [remove_dead_fuel]
              rw [ih b q _ _ _ (by omega) (by omega), ih b p _ _ _ (by omega) (by omega)]
          | If c r ri p q =>
              simp only [prog.If.sizeOf_spec] at ha hb
              simp only [remove_dead_fuel]
              rw [ih b q _ _ _ (by omega) (by omega), ih b p _ _ _ (by omega) (by omega)]
          | MustTerminate p =>
              simp only [prog.MustTerminate.sizeOf_spec] at ha hb
              simp only [remove_dead_fuel]
              rw [ih b p _ _ _ (by omega) (by omega)]
          | Loop n p e =>
              simp only [prog.Loop.sizeOf_spec] at ha hb
              simp only [remove_dead_fuel]
              rw [ih b p _ _ _ (by omega) (by omega)]
          | Call ret dest args h =>
              rcases ret with _ | ⟨vs,cuts,rh,l1,l2⟩ <;> rcases h with _ | ⟨v,hp,l3,l4⟩ <;>
                simp only [prog.Call.sizeOf_spec, Option.some.sizeOf_spec, Option.none.sizeOf_spec,
                  Prod.mk.sizeOf_spec] at ha hb <;>
                simp only [remove_dead_fuel, Option.map_some, Option.map_none]
              · rw [ih b rh _ _ _ (by omega) (by omega)]
              · rw [ih b rh _ _ _ (by omega) (by omega), ih b hp _ _ _ (by omega) (by omega)]
          | Set st e => cases e <;> simp only [remove_dead_fuel]
          | _ => simp only [remove_dead_fuel]

theorem remove_dead_fuel_eq (bits a : Nat) (p : wordLang.prog) (live : HOL.num_set)
    (nlive : List stackLang.store_name) (lt : List (HOL.num_set × HOL.num_set))
    (h : sizeOf p ≤ a) :
    remove_dead_fuel a bits p live nlive lt = remove_dead bits p live nlive lt :=
  remove_dead_fuel_irrel bits a _ p live nlive lt h (Nat.le_refl _)

theorem apply_colour_Loop (f : Nat → Nat) (n : HOL.num_map Unit) (p : wordLang.prog)
    (e : HOL.num_map Unit) : apply_colour f (.Loop n p e) =
      .Loop (apply_nummap_key f n) (apply_colour f p) (apply_nummap_key f e) := by
  have hs : sizeOf (prog.Loop n p e) = (sizeOf n + sizeOf p + sizeOf e) + 1 := by
    simp only [prog.Loop.sizeOf_spec]; omega
  rw [apply_colour, hs]
  simp only [apply_colour_fuel]
  rw [apply_colour_fuel_eq f _ p (by omega)]

theorem apply_colour_Seq (f : Nat → Nat) (p q : wordLang.prog) :
    apply_colour f (.Seq p q) = .Seq (apply_colour f p) (apply_colour f q) := by
  have hs : sizeOf (prog.Seq p q) = (sizeOf p + sizeOf q) + 1 := by
    simp only [prog.Seq.sizeOf_spec]; omega
  rw [apply_colour, hs]
  simp only [apply_colour_fuel]
  rw [apply_colour_fuel_eq f _ p (by omega), apply_colour_fuel_eq f _ q (by omega)]

theorem apply_colour_MustTerminate (f : Nat → Nat) (p : wordLang.prog) :
    apply_colour f (.MustTerminate p) = .MustTerminate (apply_colour f p) := by
  have hs : sizeOf (prog.MustTerminate p) = sizeOf p + 1 := by
    simp only [prog.MustTerminate.sizeOf_spec]; omega
  rw [apply_colour, hs]
  simp only [apply_colour_fuel]
  rw [apply_colour_fuel_eq f _ p (by omega)]

theorem apply_colour_If (f : Nat → Nat) (c : asm.cmp) (r : Nat) (ri : asm.reg_imm)
    (p q : wordLang.prog) : apply_colour f (.If c r ri p q) =
      .If c (f r) (apply_colour_imm f ri) (apply_colour f p) (apply_colour f q) := by
  have hs : sizeOf (prog.If c r ri p q) =
      (sizeOf c + sizeOf r + sizeOf ri + sizeOf p + sizeOf q) + 1 := by
    simp only [prog.If.sizeOf_spec]; omega
  rw [apply_colour, hs]
  simp only [apply_colour_fuel]
  rw [apply_colour_fuel_eq f _ p (by omega), apply_colour_fuel_eq f _ q (by omega)]

theorem apply_colour_Call (f : Nat → Nat)
    (ret : Option (List Nat × wordLang.cutsets × wordLang.prog × Nat × Nat)) (dest : Option Nat)
    (args : List Nat) (h : Option (Nat × wordLang.prog × Nat × Nat)) :
    apply_colour f (.Call ret dest args h) =
      .Call (ret.map fun (vs, cuts, rh, l1, l2) =>
          (vs.map f, apply_nummaps_key f cuts, apply_colour f rh, l1, l2)) dest (args.map f)
        (h.map fun (v, p, l1, l2) => (f v, apply_colour f p, l1, l2)) := by
  have hs : sizeOf (prog.Call ret dest args h) =
      (sizeOf ret + sizeOf dest + sizeOf args + sizeOf h) + 1 := by
    simp only [prog.Call.sizeOf_spec]; omega
  rw [apply_colour, hs]
  rcases ret with _ | ⟨vs,cuts,rh,l1,l2⟩ <;> rcases h with _ | ⟨v,hp,l3,l4⟩ <;>
    simp only [apply_colour_fuel, Option.map_some, Option.map_none]
  · rw [apply_colour_fuel_eq f _ hp (by
      simp only [Option.some.sizeOf_spec, Option.none.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)]
  · rw [apply_colour_fuel_eq f _ rh (by
      simp only [Option.some.sizeOf_spec, Option.none.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)]
  · rw [apply_colour_fuel_eq f _ rh (by
      simp only [Option.some.sizeOf_spec, Prod.mk.sizeOf_spec]; omega),
      apply_colour_fuel_eq f _ hp (by
      simp only [Option.some.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)]

theorem remove_dead_Loop (bits : Nat) (n : HOL.num_map Unit) (p : wordLang.prog)
    (e : HOL.num_map Unit) (live : HOL.num_set) (nlive : List stackLang.store_name)
    (lt : List (HOL.num_set × HOL.num_set)) : remove_dead bits (.Loop n p e) live nlive lt =
      (.Loop n (remove_dead bits p n [] ((n,e)::lt)).1 e, n, []) := by
  have hs : sizeOf (prog.Loop n p e) = (sizeOf n + sizeOf p + sizeOf e) + 1 := by
    simp only [prog.Loop.sizeOf_spec]; omega
  rw [remove_dead, hs]
  simp only [remove_dead_fuel]
  rw [remove_dead_fuel_eq bits _ p _ _ _ (by omega)]

end Aux.M12PartA
