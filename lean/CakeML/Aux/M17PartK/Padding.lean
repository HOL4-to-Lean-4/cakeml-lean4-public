import CakeML.Compiler.Backend.LabToTarget

namespace Aux.M17PartK
open HOL lab_to_target

theorem sum_map_reverse {α : Type} (f : α → Nat) (xs : List α) :
    SUM (MAP f (REVERSE xs)) = SUM (MAP f xs) := by
  have append (ys : List Nat) (n : Nat) : SUM (ys ++ [n]) = SUM ys + n := by
    induction ys with
    | nil => simp [SUM]
    | cons y ys ih => simp [SUM, ih, Nat.add_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [REVERSE, MAP, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, SUM] at *
    rw [append, ih, Nat.add_comm]

theorem flat_succ {α : Type} (n : Nat) (xs : List α) :
    FLAT (REPLICATE (n+1) xs) = FLAT (REPLICATE n xs) ++ xs := by
  induction n with
  | zero => simp [REPLICATE, FLAT]
  | succ n ih =>
    rw [REPLICATE, FLAT, show xs ++ FLAT (REPLICATE (n+1) xs) = (xs ++ FLAT (REPLICATE n xs)) ++ xs by rw [List.append_assoc, ← ih], REPLICATE, FLAT]

theorem flat_length {α : Type} (n : Nat) (xs : List α) :
    (FLAT (REPLICATE n xs)).length = n * xs.length := by
  induction n with
  | zero => simp [REPLICATE, FLAT]
  | succ n ih => rw [flat_succ, List.length_append, ih, Nat.succ_mul]

theorem pad_exact {α : Type} (xs nop : List α) (len : Nat)
    (hle : xs.length ≤ len) (hx : xs.length % nop.length = 0)
    (hl : len % nop.length = 0) (_hp : 0 < nop.length) :
    pad_bytes xs len nop = xs ++ FLAT (REPLICATE ((len - xs.length) / nop.length) nop) ∧
    (pad_bytes xs len nop).length = len := by
  let n := (len - xs.length) / nop.length
  have hn : n * nop.length = len - xs.length :=
    Nat.div_mul_cancel (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hl) (Nat.dvd_of_mod_eq_zero hx))
  have hsize : (xs ++ FLAT (REPLICATE n nop)).length = len := by
    rw [List.length_append, flat_length, hn, Nat.add_sub_of_le hle]
  suffices h : pad_bytes xs len nop = xs ++ FLAT (REPLICATE n nop) from
    ⟨h, (congrArg List.length h).trans hsize⟩
  have hrep (n m : Nat) : REPLICATE (n+m) nop = REPLICATE n nop ++ REPLICATE m nop := by
    induction n with
    | zero => simp [REPLICATE]
    | succ i ih => rw [Nat.succ_add, REPLICATE, ih, REPLICATE, List.cons_append]
  have hflat (a b : List (List α)) : FLAT (a ++ b) = FLAT a ++ FLAT b := by
    induction a <;> simp_all only [List.nil_append, List.cons_append, FLAT, List.append_assoc]
  have hnle : n ≤ len := Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  unfold pad_bytes
  dsimp
  split
  · have he : len = xs.length := by omega
    simp [n, he, REPLICATE, FLAT]
  · have hr := hrep n (len - n)
    rw [Nat.add_sub_of_le hnle] at hr
    rw [hr, hflat, ← List.append_assoc, TAKE, ← hsize, List.take_left]

end Aux.M17PartK
