import CakeML.Compiler.Backend.Serialiser.NumListEncDec

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace num_tree_enc_dec
open HOL
open misc (app_list)
open mlstring (implode mlstring)

inductive num_tree where
  | Tree (_ : Nat) (_ : List num_tree)
  deriving Inhabited

/- HOL4: num_tree_enc' [] = List [] ∧
  ∀xs ts k. num_tree_enc' (Tree k xs::ts) = Append (Append (List [k; LENGTH xs]) (num_tree_enc' xs)) (num_tree_enc' ts) -/
def num_tree_enc' : List num_tree → app_list Nat
  | [] => app_list.List []
  | num_tree.Tree k xs :: ts =>
    app_list.Append (app_list.Append (app_list.List [k, LENGTH xs]) (num_tree_enc' xs)) (num_tree_enc' ts)

/- HOL4: ∀ns c.
    num_tree_dec' c ns =
    if c = 0 then ([],ns)
    else
      case ns of
        [] => ([],ns)
      | [t] => ([],ns)
      | t::v2::v3 =>
        (let (ts1,ns1) = num_tree_dec' v2 v3; (ts2,ns2) = num_tree_dec' (c − 1) ns1 in (Tree t ts1::ts2,ns2)) -/
def num_tree_dec'_aux (c : Nat) (ns : List Nat) : { r : List num_tree × List Nat // r.2.length ≤ ns.length } :=
  if _hc : c = 0 then ⟨([], ns), Nat.le_refl _⟩
  else
    match _hns : ns with
    | [] => ⟨([], []), Nat.le_refl _⟩
    | [t] => ⟨([], [t]), Nat.le_refl _⟩
    | t :: v2 :: v3 =>
      let r1 := num_tree_dec'_aux v2 v3
      have _h1 : r1.1.2.length < (t :: v2 :: v3).length := Nat.lt_succ_of_le (Nat.le_succ_of_le r1.2)
      let r2 := num_tree_dec'_aux (c - 1) r1.1.2
      ⟨(.Tree t r1.1.1 :: r2.1.1, r2.1.2), by exact Nat.le_trans r2.2 (Nat.le_of_lt _h1)⟩
  termination_by ns.length
  decreasing_by
    · simp only [List.length_cons]; omega
    · exact _h1

/-- The second call reads what the first call left over. `num_tree_dec'_aux` carries the proof that this is never longer than the input. -/
def num_tree_dec' (c : Nat) (ns : List Nat) : List num_tree × List Nat := (num_tree_dec'_aux c ns).1


/- HOL4: ∀t. num_tree_enc t = num_tree_enc' [t] -/
def num_tree_enc (t : num_tree) : app_list Nat := num_tree_enc' [t]

/- HOL4: ∀ns. num_tree_dec ns = case num_tree_dec' 1 ns of ([],ns) => (Tree 0 [],ns) | (t::ts,ns) => (t,ns) -/
def num_tree_dec (ns : List Nat) : num_tree × List Nat :=
  match num_tree_dec' 1 ns with
  | (v, ns) =>
    match v with
    | [] => (num_tree.Tree 0 [], ns)
    | t :: _ => (t, ns)

/- HOL4: (∀n. nth n [] = Tree 0 []) ∧ ∀n x xs. nth n (x::xs) = if n = 0 then x else nth (n − 1) xs -/
def nth : Nat → List num_tree → num_tree
  | n, [] => num_tree.Tree 0 []
  | n, x :: xs => if n = 0 then x else nth (n - 1) xs

/- HOL4: ∀n. num_enc' n = Tree n [] -/
def num_enc' (n : Nat) : num_tree := num_tree.Tree n []

/- HOL4: ∀n xs. num_dec' (Tree n xs) = n -/
def num_dec' : num_tree → Nat
  | num_tree.Tree n xs => n

/- HOL4: ∀n. int_enc' n = if n < 0 then Tree (Num (0 − n)) [Tree 0 []] else Tree (Num n) [] -/
def int_enc' (n : Int) : num_tree :=
  if n < int_of_num 0 then num_tree.Tree (Num (int_of_num 0 - n)) [num_tree.Tree 0 []] else num_tree.Tree (Num n) []

/- HOL4: int_dec' (Tree n []) = &n ∧ int_dec' (Tree n (v2::v3)) = -&n -/
def int_dec' : num_tree → Int
  | num_tree.Tree n [] => int_of_num n
  | num_tree.Tree n (v2 :: v3) => -int_of_num n

/- HOL4: bool_enc' F = Tree 0 [] ∧ bool_enc' T = Tree 1 [] -/
def bool_enc' (b : Prop) : num_tree := if b then (num_tree.Tree 1 []) else (num_tree.Tree 0 [])

/- HOL4: ∀n xs. bool_dec' (Tree n xs) ⇔ n = 1 -/
def bool_dec' : num_tree → Prop
  | num_tree.Tree n xs => n = 1

/- HOL4: ∀c. chr_enc' c = Tree (ORD c) [] -/
def chr_enc' (c : char) : num_tree := num_tree.Tree (ORD c) []

/- HOL4: ∀n xs. chr_dec' (Tree n xs) = if n < 256 then CHR n else #" " -/
def chr_dec' : num_tree → char
  | num_tree.Tree n xs => if n < 256 then CHR n else CHR 32

/- HOL4: ∀f xs. list_enc' f xs = Tree 0 (MAP f xs) -/
def list_enc' {α : Type} (f : α → num_tree) (xs : List α) : num_tree := num_tree.Tree 0 (MAP f xs)
@[wf_preprocess] theorem list_enc'_wf {α : Type} (f : α → num_tree) (xs : List α) : list_enc' f xs = .Tree 0 (MAP f xs) := rfl


/- HOL4: ∀f v0 xs. list_dec' f (Tree v0 xs) = MAP f xs -/
def list_dec' {α : Type} : (num_tree → α) → num_tree → List α
  | f, num_tree.Tree v0 xs => MAP f xs
/-- the subtrees -/
def kids : num_tree → List num_tree | .Tree _ xs => xs
theorem nth_kids {n : Nat} {xs : List num_tree} {x : num_tree} (h : x ∈ kids (nth n xs)) : sizeOf x < sizeOf xs := by
  induction xs generalizing n with
  | nil => simp [nth, kids] at h
  | cons a l ih =>
    simp only [nth] at h
    split at h
    · cases a; have := List.sizeOf_lt_of_mem h; simp [kids] at *; omega
    · have := ih h; simp; omega
theorem kids_sizeOf (t : num_tree) : sizeOf (kids t) < sizeOf t := by cases t; simp [kids]; omega
theorem nth_sizeOf (n : Nat) (xs : List num_tree) : sizeOf (nth n xs) ≤ sizeOf xs + 1 := by
  induction xs generalizing n with
  | nil => simp [nth]
  | cons a l ih =>
    simp only [nth]
    split
    · simp; omega
    · have := ih (n - 1); simp; omega
attribute [grind →] nth_kids
grind_pattern kids_sizeOf => kids t
grind_pattern nth_sizeOf => nth n xs
@[wf_preprocess] theorem list_dec'_wf {α : Type} (f : num_tree → α) (t : num_tree) :
    list_dec' f t = (kids t).attach.map fun ⟨x, _⟩ => f x := by cases t; simp [list_dec', kids]


/- HOL4: list_chr_dec' [] = "" ∧ ∀x xs. list_chr_dec' (x::xs) = STRING (chr_dec' x) (list_chr_dec' xs) -/
def list_chr_dec' : List num_tree → List char
  | [] => []
  | x :: xs => chr_dec' x :: list_chr_dec' xs

/- HOL4: ∀v0 xs. string_dec' (Tree v0 xs) = IMPLODE (list_chr_dec' xs) -/
def string_dec' : num_tree → List char
  | num_tree.Tree v0 xs => IMPLODE (list_chr_dec' xs)

/- HOL4: ∀f f' x y. pair_enc' f f' (x,y) = Tree 0 [f x; f' y] -/
def pair_enc' {α β : Type} : (α → num_tree) → (β → num_tree) → α × β → num_tree
  | f, f', (x, y) => num_tree.Tree 0 [f x, f' y]
@[wf_preprocess] theorem pair_enc'_wf {α β : Type} (f : α → num_tree) (g : β → num_tree) (p : α × β) :
    pair_enc' f g p = .Tree 0 [f p.1, g p.2] := rfl


/- HOL4: ∀f f' v0 xs. pair_dec' f f' (Tree v0 xs) = (f (nth 0 xs),f' (nth 1 xs)) -/
def pair_dec' {α β : Type} : (num_tree → α) → (num_tree → β) → num_tree → α × β
  | f, f', num_tree.Tree v0 xs => (f (nth 0 xs), f' (nth 1 xs))
@[wf_preprocess] theorem pair_dec'_wf {α β : Type} (f : num_tree → α) (g : num_tree → β) (t : num_tree) :
    pair_dec' f g t = (f (nth 0 (kids t)), g (nth 1 (kids t))) := by cases t; rfl


/- HOL4: (∀f. option_enc' f NONE = Tree 0 []) ∧ ∀f x. option_enc' f (SOME x) = Tree 1 [f x] -/
def option_enc' {α : Type} : (α → num_tree) → Option α → num_tree
  | f, none => num_tree.Tree 0 []
  | f, some x => num_tree.Tree 1 [f x]
@[wf_preprocess] theorem option_enc'_wf {α : Type} (f : α → num_tree) (o : Option α) :
    option_enc' f o = .Tree (if o.isSome then 1 else 0) (o.toList.attach.map fun ⟨x, _⟩ => f x) := by
  cases o <;> simp [option_enc']


/- HOL4: ∀f n xs. option_dec' f (Tree n xs) = if n = 0 then NONE else SOME (f (nth 0 xs)) -/
def option_dec' {α : Type} : (num_tree → α) → num_tree → Option α
  | f, num_tree.Tree n xs => if n = 0 then none else some (f (nth 0 xs))
@[wf_preprocess] theorem option_dec'_wf {α : Type} (f : num_tree → α) (t : num_tree) :
    option_dec' f t = if (match t with | .Tree n _ => n = 0) then none else some (f (nth 0 (kids t))) := by
  cases t; simp only [option_dec', kids]


/- HOL4: ∀a0 a1. num_tree_size (Tree a0 a1) = 1 + (a0 + list_size num_tree_size a1) -/
def num_tree_size : num_tree → Nat
  | num_tree.Tree a0 a1 => 1 + (a0 + list_size num_tree_size a1)

/- HOL4: ∀n. word64_enc' n = Tree (w2n n) [] -/
def word64_enc' (n : word (Fin 64)) : num_tree := num_tree.Tree (w2n n) []

/- HOL4: ∀n xs. word64_dec' (Tree n xs) = n2w n -/
def word64_dec' : num_tree → word (Fin 64)
  | num_tree.Tree n xs => n2w n

/- HOL4: ∀s. mlstring_enc' (implode s) = list_enc' chr_enc' s -/
def mlstring_enc' : mlstring → num_tree
  | implode s => list_enc' chr_enc' s

/- HOL4: mlstring_dec' = implode ∘ list_dec' chr_dec' -/
def mlstring_dec' : num_tree → mlstring := implode ∘ list_dec' chr_dec'

end num_tree_enc_dec

namespace num_tree_enc_dec
open HOL
open misc (app_list)
open mlstring (mlstring)
open num_list_enc_dec (dec_ok enc_dec_ok fix_res)

/- HOL4: (x,ns1) = fix_res ns res ⇒ LENGTH ns1 ≤ LENGTH ns -/
theorem fix_res_IMP {α β : Type} (x : α) (ns1 : List β) (ns : List β) (res : α × List β) :
    (x, ns1) = fix_res ns res → LENGTH ns1 ≤ LENGTH ns := by
  rcases res with ⟨y, ys⟩
  simp only [fix_res]
  split <;> rintro h <;> cases h <;> omega

/- HOL4: dec_ok d ⇒ ∀ns. fix_res ns (d ns) = d ns -/
theorem dec_ok_fix_res {α : Type} (d : List Nat → α × List Nat) :
    dec_ok d → ∀ (ns : List Nat), fix_res ns (d ns) = d ns := by
  intro h ns
  simp only [fix_res, if_neg (Nat.not_lt.mpr (h ns))]

/- HOL4: ∀l. dec_ok (num_tree_dec' l) -/
theorem dec_ok_num_tree_dec' (l : Nat) : dec_ok (num_tree_dec' l) := by
  exact fun ns => (num_tree_dec'_aux l ns).property

/- HOL4: ∀ns c.
    num_tree_dec' c ns =
    if c = 0 then ([],ns)
    else
      case ns of
        [] => ([],ns)
      | [t] => ([],ns)
      | t::v2::v3 =>
        (let (ts1,ns1) = num_tree_dec' v2 v3; (ts2,ns2) = num_tree_dec' (c − 1) ns1 in (Tree t ts1::ts2,ns2)) -/
theorem num_tree_dec'_def (ns : List Nat) (c : Nat) :
    num_tree_dec' c ns =
      if c = 0 then ([], ns)
      else
        match ns with
        | [] => ([], ns)
        | t :: v1 =>
          match v1 with
          | [] => ([], ns)
          | v2 :: v3 =>
            let (ts1, ns1) := num_tree_dec' v2 v3;
            let (ts2, ns2) := num_tree_dec' (c - 1) ns1;
            (num_tree.Tree t ts1 :: ts2, ns2) := by
  unfold num_tree_dec'
  rw [num_tree_dec'_aux.eq_def]
  by_cases h : c = 0
  · simp only [h, dite_true, if_true]
  · simp only [h, dite_false, if_false]
    match ns with
    | [] | [_] | _ :: _ :: _ => rfl

/- HOL4: ∀P. (∀c ns.
         (∀t v2 v3 ts1 ns1. c ≠ 0 ∧ ns = t::v2::v3 ∧ (ts1,ns1) = num_tree_dec' v2 v3 ⇒ P (c − 1) ns1) ∧
         (∀t v2 v3. c ≠ 0 ∧ ns = t::v2::v3 ⇒ P v2 v3) ⇒
         P c ns) ⇒
      ∀v v1. P v v1 -/
theorem num_tree_dec'_ind (P : Nat → List Nat → Prop) :
    (∀ (c : Nat) (ns : List Nat),
        ((∀ (t v2 : Nat) (v3 : List Nat) (ts1 : List num_tree) (ns1 : List Nat),
              ¬c = 0 ∧ ns = t :: v2 :: v3 ∧ (ts1, ns1) = num_tree_dec' v2 v3 → P (c - 1) ns1) ∧
            ∀ (t v2 : Nat) (v3 : List Nat), ¬c = 0 ∧ ns = t :: v2 :: v3 → P v2 v3) →
          P c ns) →
      ∀ (v : Nat) (v1 : List Nat), P v v1 := by
  intro step v ns
  induction ns using (_root_.measure (List.length (α := Nat))).wf.induction generalizing v with
  | h ns ih =>
    apply step
    constructor
    · rintro t v2 v3 ts1 ns1 ⟨_, rfl, he⟩
      apply ih ns1
      change ns1.length < (t :: v2 :: v3).length
      have h := dec_ok_num_tree_dec' v2 v3
      rw [← he] at h
      simp only [LENGTH, List.length_cons] at *
      omega
    · rintro t v2 v3 ⟨_, rfl⟩
      apply ih v3
      change v3.length < (t :: v2 :: v3).length
      simp only [List.length_cons]
      omega

/- HOL4: dec_ok num_tree_dec -/
theorem dec_ok_num_tree_dec : dec_ok num_tree_dec := by
  intro ns
  have h := dec_ok_num_tree_dec' 1 ns
  unfold num_tree_dec
  cases he : num_tree_dec' 1 ns with
  | mk ts rest =>
    rw [he] at h
    cases ts <;> exact h

/- HOL4: enc_dec_ok num_tree_enc num_tree_dec -/
theorem num_tree_enc_dec_ok : enc_dec_ok num_tree_enc num_tree_dec := by
  refine ⟨dec_ok_num_tree_dec, ?_⟩
  have decode (ts : List num_tree) (acc rest : List Nat) :
      num_tree_dec' ts.length (misc.append_aux (num_tree_enc' ts) acc ++ rest) =
        (ts, acc ++ rest) := by
    induction ts using num_tree_enc'.induct generalizing acc with
    | case1 => rw [num_tree_dec'_def, num_tree_enc']; rfl
    | case2 k xs ts ih₁ ih₂ =>
      rw [num_tree_enc']
      simp only [misc.append_aux, List.cons_append, List.nil_append, List.length_cons]
      rw [num_tree_dec'_def]
      simp only [Nat.succ_ne_zero, if_false, LENGTH, Nat.add_sub_cancel, ih₁, ih₂]
  intro t rest
  unfold num_tree_dec num_tree_enc APPEND misc.append
  rw [show num_tree_dec' 1 _ = ([t], [] ++ rest) from decode [t] [] rest]
  rfl

/- HOL4: ∀e d. (∀x. d (e x) = x) ⇒ enc_dec_ok (num_tree_enc ∘ e) ((d ## I) ∘ num_tree_dec) -/
theorem imp_enc_dec_ok {α : Type} [Nonempty α] (e : α → num_tree) (d : num_tree → α) :
    (∀ (x : α), d (e x) = x) → enc_dec_ok (num_tree_enc ∘ e) (PAIR_MAP d I ∘ num_tree_dec) := by
  intro h
  refine ⟨fun ns => dec_ok_num_tree_dec ns, ?_⟩
  intro x xs
  simp only [Function.comp_apply, num_tree_enc_dec_ok.2, PAIR_MAP, I, h]

/- HOL4: num_dec' (num_enc' n) = n -/
theorem num_dec_enc' (n : Nat) : num_dec' (num_enc' n) = n := by
  rfl

/- HOL4: int_dec' (int_enc' n) = n -/
theorem int_dec_enc' (n : Int) : int_dec' (int_enc' n) = n := by
  have castNum (i : Int) (hi : 0 ≤ i) : (Num i : Int) = i := by
    unfold Num
    simp only [hi, if_true]
    exact (Classical.epsilon_spec (p := fun k : Nat => i = (k : Int))
      ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩).symm
  unfold int_enc'
  split
  · simp only [int_dec', int_of_num] at *
    rw [castNum _ (by omega)]
    omega
  · simp only [int_dec', int_of_num] at *
    exact castNum _ (by omega)

/- HOL4: bool_dec' (bool_enc' b) ⇔ b -/
theorem bool_dec_enc' (b : Prop) : bool_dec' (bool_enc' b) = b := by
  by_cases h : b <;> simp [bool_enc', bool_dec', h]

/- HOL4: chr_dec' (chr_enc' c) = c -/
theorem chr_enc'_thm (c : char) : chr_dec' (chr_enc' c) = c := by
  have h : ORD c < 256 := c.val.isLt
  simp only [chr_enc', chr_dec', if_pos h, CHR, dif_pos h]
  rfl

/- HOL4: (∀x. MEM x xs ⇒ g (f x) = x) ⇒ list_dec' g (list_enc' f xs) = xs -/
theorem list_enc'_mem {α : Type} [Nonempty α] (xs : List α) (g : num_tree → α) (f : α → num_tree) :
    (∀ (x : α), MEM x xs → g (f x) = x) → list_dec' g (list_enc' f xs) = xs := by
  intro h
  change (xs.map f).map g = xs
  rw [List.map_map]
  exact (List.map_congr_left (g := id) h).trans (List.map_id xs)

/- HOL4: (∀x. g (f x) = x) ⇒ list_dec' g (list_enc' f xs) = xs -/
theorem list_enc'_thm {α : Type} [Nonempty α] (g : num_tree → α) (f : α → num_tree) (xs : List α) :
    (∀ (x : α), g (f x) = x) → list_dec' g (list_enc' f xs) = xs := by
  intro h
  exact list_enc'_mem xs g f fun x _ => h x

/- HOL4: ∀l1 l2 f f'. l1 = l2 ∧ (∀x. MEM x l2 ⇒ f x = f' x) ⇒ list_enc' f l1 = list_enc' f' l2 -/
theorem list_enc'_cong {α : Type} [Nonempty α] (l1 : List α) (l2 : List α) (f : α → num_tree) (f' : α → num_tree) :
    (l1 = l2 ∧ ∀ (x : α), MEM x l2 → f x = f' x) → list_enc' f l1 = list_enc' f' l2 := by
  rintro ⟨rfl, h⟩
  exact congrArg (num_tree.Tree 0) (List.map_congr_left h)

/- HOL4: ∀l1 l2 f f'. l1 = l2 ∧ (∀x. MEM x (list_dec' I l2) ⇒ f x = f' x) ⇒ list_dec' f l1 = list_dec' f' l2 -/
theorem list_dec'_cong {α : Type} (l1 : num_tree) (l2 : num_tree) (f : num_tree → α) (f' : num_tree → α) :
    (l1 = l2 ∧ ∀ (x : num_tree), MEM x (list_dec' I l2) → f x = f' x) → list_dec' f l1 = list_dec' f' l2 := by
  rintro ⟨rfl, h⟩
  cases l1 with
  | Tree n xs =>
    change ∀ x ∈ xs.map id, f x = f' x at h
    rw [List.map_id] at h
    exact List.map_congr_left h

/- HOL4: list_dec' chr_dec' = string_dec' -/
theorem string_dec'_intro : list_dec' chr_dec' = string_dec' := by
  funext t
  cases t with
  | Tree n xs =>
    change xs.map chr_dec' = IMPLODE (list_chr_dec' xs)
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, list_chr_dec', IMPLODE, ih]

/- HOL4: g (f (FST x)) = FST x ∧ g' (f' (SND x)) = SND x ⇒ pair_dec' g g' (pair_enc' f f' x) = x -/
theorem pair_enc'_fst_snd {α β : Type} (g : num_tree → α) (f : α → num_tree) (x : α × β) (g' : num_tree → β) (f' : β → num_tree) :
    g (f (Prod.fst x)) = Prod.fst x ∧ g' (f' (Prod.snd x)) = Prod.snd x → pair_dec' g g' (pair_enc' f f' x) = x := by
  intro h
  exact Prod.ext h.1 h.2

/- HOL4: (∀x. g (f x) = x) ∧ (∀x. g' (f' x) = x) ⇒ pair_dec' g g' (pair_enc' f f' x) = x -/
theorem pair_enc'_thm {α β : Type} [Nonempty α] [Nonempty β] (g : num_tree → α) (f : α → num_tree) (g' : num_tree → β) (f' : β → num_tree) (x : α × β) :
    ((∀ (x : α), g (f x) = x) ∧ ∀ (x : β), g' (f' x) = x) → pair_dec' g g' (pair_enc' f f' x) = x := by
  intro h
  exact pair_enc'_fst_snd g f x g' f' ⟨h.1 _, h.2 _⟩

/- HOL4: ∀l1 l2 f f' g g'.
    l1 = l2 ∧ (∀x. x = FST l1 ⇒ f x = f' x) ∧ (∀x. x = SND l1 ⇒ g x = g' x) ⇒ pair_enc' f g l1 = pair_enc' f' g' l2 -/
theorem pair_enc'_cong {α β : Type} [Nonempty α] [Nonempty β] (l1 : α × β) (l2 : α × β) (f : α → num_tree) (f' : α → num_tree) (g : β → num_tree) (g' : β → num_tree) :
    (l1 = l2 ∧ (∀ (x : α), x = Prod.fst l1 → f x = f' x) ∧ ∀ (x : β), x = Prod.snd l1 → g x = g' x) →
      pair_enc' f g l1 = pair_enc' f' g' l2 := by
  rintro ⟨rfl, hf, hg⟩
  rw [pair_enc'_wf, pair_enc'_wf, hf _ rfl, hg _ rfl]

/- HOL4: ∀l1 l2 f f' g g'.
    l1 = l2 ∧ (∀x. x = nth 0 (list_dec' I l1) ⇒ f x = f' x) ∧ (∀x. x = nth 1 (list_dec' I l1) ⇒ g x = g' x) ⇒
    pair_dec' f g l1 = pair_dec' f' g' l2 -/
theorem pair_dec'_cong {α β : Type} (l1 : num_tree) (l2 : num_tree) (f : num_tree → α) (f' : num_tree → α) (g : num_tree → β) (g' : num_tree → β) :
    (l1 = l2 ∧
        (∀ (x : num_tree), x = nth 0 (list_dec' I l1) → f x = f' x) ∧
          ∀ (x : num_tree), x = nth 1 (list_dec' I l1) → g x = g' x) →
      pair_dec' f g l1 = pair_dec' f' g' l2 := by
  rintro ⟨rfl, hf, hg⟩
  cases l1 with
  | Tree n xs =>
    have h : list_dec' I (.Tree n xs) = xs := List.map_id xs
    rw [h] at hf hg
    exact Prod.ext (hf _ rfl) (hg _ rfl)

/- HOL4: (∀x. g (f x) = x) ⇒ option_dec' g (option_enc' f x) = x -/
theorem option_enc'_thm {α : Type} [Nonempty α] (g : num_tree → α) (f : α → num_tree) (x : Option α) :
    (∀ (x : α), g (f x) = x) → option_dec' g (option_enc' f x) = x := by
  intro h
  cases x <;> simp [option_enc', option_dec', nth, h]

/- HOL4: (∀y. x = SOME y ⇒ g (f y) = y) ⇒ option_dec' g (option_enc' f x) = x -/
theorem option_enc'_some {α : Type} [Nonempty α] (x : Option α) (g : num_tree → α) (f : α → num_tree) :
    (∀ (y : α), x = some y → g (f y) = y) → option_dec' g (option_enc' f x) = x := by
  intro h
  cases x with
  | none => rfl
  | some y => exact congrArg some (h y rfl)

/- HOL4: ∀l1 l2 f f'. l1 = l2 ∧ (∀x. l2 = SOME x ⇒ f x = f' x) ⇒ option_enc' f l1 = option_enc' f' l2 -/
theorem option_enc'_cong {α : Type} [Nonempty α] (l1 : Option α) (l2 : Option α) (f : α → num_tree) (f' : α → num_tree) :
    (l1 = l2 ∧ ∀ (x : α), l2 = some x → f x = f' x) → option_enc' f l1 = option_enc' f' l2 := by
  rintro ⟨rfl, h⟩
  cases l1 with
  | none => rfl
  | some x => simp only [option_enc', h x rfl]

/- HOL4: ∀l1 l2 f f'. l1 = l2 ∧ (∀x. x = nth 0 (list_dec' I l1) ⇒ f x = f' x) ⇒ option_dec' f l1 = option_dec' f' l2 -/
theorem option_dec'_cong {α : Type} (l1 : num_tree) (l2 : num_tree) (f : num_tree → α) (f' : num_tree → α) :
    (l1 = l2 ∧ ∀ (x : num_tree), x = nth 0 (list_dec' I l1) → f x = f' x) → option_dec' f l1 = option_dec' f' l2 := by
  rintro ⟨rfl, h⟩
  cases l1 with
  | Tree n xs =>
    have he : list_dec' I (.Tree n xs) = xs := List.map_id xs
    rw [he] at h
    simp only [option_dec', h _ rfl]

/- HOL4: ∀xs i. num_tree_size (nth i xs) ≤ list_size num_tree_size xs + 1 -/
theorem num_tree_size_nth (xs : List num_tree) (i : Nat) :
    num_tree_size (nth i xs) ≤ list_size num_tree_size xs + 1 := by
  induction xs generalizing i with
  | nil => simp [nth, num_tree_size, list_size]
  | cons x xs ih =>
    have := ih (i - 1)
    simp only [nth, list_size]
    split <;> omega

/- HOL4: ∀xs i j. num_tree_size (nth i (list_dec' I (nth j xs))) ≤ list_size num_tree_size xs + 1 -/
theorem num_tree_size_nth_nth (xs : List num_tree) (i : Nat) (j : Nat) :
    num_tree_size (nth i (list_dec' I (nth j xs))) ≤ list_size num_tree_size xs + 1 := by
  have h := num_tree_size_nth xs j
  cases he : nth j xs with
  | Tree n ys =>
    rw [he, num_tree_size] at h
    have hid : list_dec' I (.Tree n ys) = ys := List.map_id ys
    rw [hid]
    have := num_tree_size_nth ys i
    omega

/- HOL4: word64_dec' (word64_enc' n) = n -/
theorem word64_dec_enc' (n : word (Fin 64)) : word64_dec' (word64_enc' n) = n := by
  simp [word64_dec', word64_enc', n2w, w2n]

/- HOL4: mlstring_dec' (mlstring_enc' s) = s -/
theorem mlstring_dec_enc' (s : mlstring) : mlstring_dec' (mlstring_enc' s) = s := by
  cases s with
  | implode xs =>
    exact congrArg mlstring.implode (list_enc'_thm chr_dec' chr_enc' xs chr_enc'_thm)

end num_tree_enc_dec
