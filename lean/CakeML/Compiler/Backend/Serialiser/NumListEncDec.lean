import CakeML.Prelude.M16Library
import CakeML.Aux.M16PartP.Trees

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace num_list_enc_dec
open HOL
open misc (app_list append)
open mlstring (implode mlstring)
open sptree (fromAList toAList wf)

/- HOL4: ∀dec. dec_ok dec ⇔ ∀i. LENGTH (SND (dec i)) ≤ LENGTH i -/
def dec_ok {α : Type} (dec : List Nat → α × List Nat) : Prop :=
  ∀ (i : List Nat), LENGTH (Prod.snd (dec i)) ≤ LENGTH i

/- HOL4: ∀enc dec. enc_dec_ok enc dec ⇔ dec_ok dec ∧ ∀x xs. dec (append (enc x) ++ xs) = (x,xs) -/
def enc_dec_ok {α : Type} (enc : α → app_list Nat) (dec : List Nat → α × List Nat) : Prop :=
  dec_ok dec ∧ ∀ (x : α) (xs : List Nat), dec (APPEND (append (enc x)) xs) = (x, xs)

/- HOL4: ∀p enc dec. enc_dec_ok' p enc dec ⇔ dec_ok dec ∧ ∀x xs. p x ⇒ dec (append (enc x) ++ xs) = (x,xs) -/
def enc_dec_ok' {α : Type} (p : α → Prop) (enc : α → app_list Nat) (dec : List Nat → α × List Nat) : Prop :=
  dec_ok dec ∧ ∀ (x : α) (xs : List Nat), p x → dec (APPEND (append (enc x)) xs) = (x, xs)

/- HOL4: ∀a xs. const_dec a xs = (a,xs) -/
def const_dec {α : Type} (a : α) (xs : List Nat) : α × List Nat := (a, xs)

/- HOL4: ∀ns x ns'. fix_res ns (x,ns') = if LENGTH ns < LENGTH ns' then (x,ns) else (x,ns') -/
def fix_res {α β : Type} : List β → α × List β → α × List β
  | ns, (x, ns') => if LENGTH ns < LENGTH ns' then (x, ns) else (x, ns')

/- HOL4: ∀n. unit_enc n = List [] -/
def unit_enc {α : Type} (n : Unit) : app_list α := app_list.List []

/- HOL4: ∀ns. unit_dec ns = ((),ns) -/
def unit_dec (ns : List Nat) : Unit × List Nat := (PUnit.unit, ns)

/- HOL4: ∀n. num_enc n = List [n] -/
def num_enc (n : Nat) : app_list Nat := app_list.List [n]

/- HOL4: ∀ns. num_dec ns = case ns of [] => (0,[]) | r::rs => (r,rs) -/
def num_dec (ns : List Nat) : Nat × List Nat :=
  match ns with
  | [] => (0, [])
  | r :: rs => (r, rs)

/- HOL4: ∀w. word64_enc w = List [w2n w] -/
def word64_enc (w : word (Fin 64)) : app_list Nat := app_list.List [w2n w]

/- HOL4: ∀ns. word64_dec ns = case ns of [] => (0w,[]) | r::rs => (n2w r,rs) -/
def word64_dec (ns : List Nat) : word (Fin 64) × List Nat :=
  match ns with
  | [] => (n2w 0, [])
  | r :: rs => (n2w r, rs)

/- HOL4: ∀e xs. list_enc e xs = Append (List [LENGTH xs]) (FOLDR (λx y. Append (e x) y) (List []) xs) -/
def list_enc {α : Type} (e : α → app_list Nat) (xs : List α) : app_list Nat :=
  app_list.Append (app_list.List [LENGTH xs]) (FOLDR (fun x y => app_list.Append (e x) y) (app_list.List []) xs)

/- HOL4: (∀d ns. list_dec' 0 d ns = ([],ns)) ∧
  ∀k d ns. list_dec' (SUC k) d ns = (let (x1,ns1) = d ns; (xs1,ns2) = list_dec' k d ns1 in (x1::xs1,ns2)) -/
def list_dec' {α β : Type} : Nat → (β → α × β) → β → List α × β
  | 0, d, ns => ([], ns)
  | Nat.succ k, d, ns =>
    let (x1, ns1) := d ns;
    let (xs1, ns2) := list_dec' k d ns1;
    (x1 :: xs1, ns2)

/- HOL4: ∀d ns. list_dec d ns = case ns of [] => ([],[]) | n::ns => list_dec' n d ns -/
def list_dec {α : Type} (d : List Nat → α × List Nat) (ns : List Nat) : List α × List Nat :=
  match ns with
  | [] => ([], [])
  | n :: ns => list_dec' n d ns

/- HOL4: bool_enc = num_enc ∘ (λb. if b then 1 else 0) -/
def bool_enc : Prop → app_list Nat := num_enc ∘ fun b => if b then 1 else 0

/- HOL4: bool_dec = ($= 1 ## I) ∘ num_dec -/
def bool_dec : List Nat → Prop × List Nat := PAIR_MAP (Eq 1) I ∘ num_dec

/- HOL4: int_enc = num_enc ∘ (λn. if n < 0 then 2 * Num (ABS n) + 1 else 2 * Num (ABS n)) -/
def int_enc : Int → app_list Nat :=
  num_enc ∘ fun n => if n < int_of_num 0 then 2 * Num (ABS n) + 1 else 2 * Num (ABS n)

/- HOL4: int_dec = ((λr. if ODD r then 0 − &(r DIV 2) else &(r DIV 2)) ## I) ∘ num_dec -/
def int_dec : List Nat → Int × List Nat :=
  PAIR_MAP (fun r => if ODD r then int_of_num 0 - int_of_num (r / 2) else int_of_num (r / 2)) I ∘ num_dec

/- HOL4: word_enc = num_enc ∘ w2n -/
def word_enc {α : Type} : word α → app_list Nat := num_enc ∘ w2n

/- HOL4: word_dec = ((λn. n2w n) ## I) ∘ num_dec -/
def word_dec {α : Type} : List Nat → word α × List Nat := PAIR_MAP (fun n => n2w n) I ∘ num_dec

/- HOL4: char_enc = num_enc ∘ ORD -/
def char_enc : char → app_list Nat := num_enc ∘ ORD

/- HOL4: ∀n. safe_chr n = CHR (n MOD 256) -/
def safe_chr (n : Nat) : char := CHR (n % 256)

/- HOL4: char_dec = (safe_chr ## I) ∘ num_dec -/
def char_dec : List Nat → char × List Nat := PAIR_MAP safe_chr I ∘ num_dec

/- HOL4: ∀ns. safe_chr_list ns = MAP safe_chr ns -/
def safe_chr_list (ns : List Nat) : List char := MAP safe_chr ns

/- HOL4: ∀ns n.
    take_pad n ns =
    if n = 0 then ([],ns)
    else (let (xs,ys) = take_pad (n − 1) (TL ns) in case ns of [] => (0::xs,ys) | x::v1 => (x::xs,ys)) -/
def take_pad (n : Nat) (ns : List Nat) : List Nat × List Nat :=
  if n = 0 then ([], ns)
  else
    let (xs, ys) := take_pad (n - 1) (TL ns);
    match ns with
    | [] => (0 :: xs, ys)
    | x :: _ => (x :: xs, ys)

/- HOL4: ∀ns.
    string_dec ns = case ns of [] => ("",[]) | n::ns => (let (xs,ys) = take_pad n ns in (IMPLODE (safe_chr_list xs),ys)) -/
def string_dec (ns : List Nat) : List char × List Nat :=
  match ns with
  | [] => ([], [])
  | n :: ns =>
    let (xs, ys) := take_pad n ns;
    (IMPLODE (safe_chr_list xs), ys)

/- HOL4: ∀s. mlstring_enc (implode s) = list_enc char_enc s -/
def mlstring_enc : mlstring → app_list Nat
  | implode s => list_enc char_enc s

/- HOL4: mlstring_dec = (implode ## I) ∘ list_dec char_dec -/
def mlstring_dec : List Nat → mlstring × List Nat := PAIR_MAP implode I ∘ list_dec char_dec

/- HOL4: ∀e1 e2 x y. prod_enc e1 e2 (x,y) = Append (e1 x) (e2 y) -/
def prod_enc {α β γ : Type} : (β → app_list α) → (γ → app_list α) → β × γ → app_list α
  | e1, e2, (x, y) => app_list.Append (e1 x) (e2 y)

/- HOL4: ∀d1 d2 ns. prod_dec d1 d2 ns = (let (x,ns1) = d1 ns; (y,ns2) = d2 ns1 in ((x,y),ns2)) -/
def prod_dec {α β γ ε : Type} (d1 : δ → α × ε) (d2 : ε → β × γ) (ns : δ) : (α × β) × γ :=
  let (x, ns1) := d1 ns;
  let (y, ns2) := d2 ns1;
  ((x, y), ns2)

/- HOL4: (∀e. option_enc e NONE = List [0]) ∧ ∀e y. option_enc e (SOME y) = Append (List [1]) (e y) -/
def option_enc {α : Type} : (α → app_list Nat) → Option α → app_list Nat
  | e, none => app_list.List [0]
  | e, some y => app_list.Append (app_list.List [1]) (e y)

/- HOL4: ∀d ns. option_dec d ns = case ns of [] => (NONE,ns) | 0::v1 => (NONE,v1) | v::v1 => (SOME ## I) (d v1) -/
def option_dec {α : Type} (d : List Nat → α × List Nat) (ns : List Nat) : Option α × List Nat :=
  match ns with
  | [] => (none, ns)
  | v :: v1 => if v = 0 then (none, v1) else PAIR_MAP some I (d v1)

/- HOL4: (∀e1 e2 x. sum_enc e1 e2 (INL x) = Append (List [0]) (e1 x)) ∧
  ∀e1 e2 y. sum_enc e1 e2 (INR y) = Append (List [1]) (e2 y) -/
def sum_enc {α β : Type} : (α → app_list Nat) → (β → app_list Nat) → α ⊕ β → app_list Nat
  | e1, e2, Sum.inl x => app_list.Append (app_list.List [0]) (e1 x)
  | e1, e2, Sum.inr y => app_list.Append (app_list.List [1]) (e2 y)

/- HOL4: ∀d1 d2 ns.
    sum_dec d1 d2 ns = case ns of [] => (INL ## I) (d1 ns) | 0::v1 => (INL ## I) (d1 v1) | v::v1 => (INR ## I) (d2 v1) -/
def sum_dec {α β γ : Type} (d1 : List Nat → α × γ) (d2 : List Nat → β × γ) (ns : List Nat) : (α ⊕ β) × γ :=
  match ns with
  | [] => PAIR_MAP Sum.inl I (d1 ns)
  | v :: v1 => if v = 0 then PAIR_MAP Sum.inl I (d1 v1) else PAIR_MAP Sum.inr I (d2 v1)

/- HOL4: (∀e. spt_enc' e LN = List [0]) ∧ (∀e x. spt_enc' e ⦕ 0 ↦ x ⦖ = Append (List [1]) (e x)) ∧
  (∀e t1 t2. spt_enc' e (BN t1 t2) = Append (List [2]) (Append (spt_enc' e t1) (spt_enc' e t2))) ∧
  ∀e t1 x t2. spt_enc' e (BS t1 x t2) = Append (List [3]) (Append (spt_enc' e t1) (Append (e x) (spt_enc' e t2))) -/
def spt_enc' {α : Type} : (α → app_list Nat) → spt α → app_list Nat
  | e, LN => app_list.List [0]
  | e, LS x => app_list.Append (app_list.List [1]) (e x)
  | e, BN t1 t2 => app_list.Append (app_list.List [2]) (app_list.Append (spt_enc' e t1) (spt_enc' e t2))
  | e, BS t1 x t2 =>
    app_list.Append (app_list.List [3]) (app_list.Append (spt_enc' e t1) (app_list.Append (e x) (spt_enc' e t2)))

/- HOL4: (∀t2 t1. spt_depth (BN t1 t2) = MAX (spt_depth t1) (spt_depth t2) + 1) ∧
  (∀v0 t2 t1. spt_depth (BS t1 v0 t2) = MAX (spt_depth t1) (spt_depth t2) + 1) ∧ spt_depth LN = 0 ∧
  ∀v. spt_depth ⦕ 0 ↦ v ⦖ = 0 -/
def spt_depth {α : Type} : spt α → Nat
  | BN t1 t2 => MAX (spt_depth t1) (spt_depth t2) + 1
  | BS t1 v0 t2 => MAX (spt_depth t1) (spt_depth t2) + 1
  | LN => 0
  | LS v => 0

/- HOL4: ∀e t. spt_enc'' e t = prod_enc num_enc (spt_enc' e) (spt_depth t,t) -/
def spt_enc'' {α : Type} (e : α → app_list Nat) (t : spt α) : app_list Nat :=
  prod_enc num_enc (spt_enc' e) (spt_depth t, t)

/- HOL4: ∀ns k d.
    spt_dec' k d ns =
    case ns of
      [] => (LN,ns)
    | 0::v1 => (LN,v1)
    | 1::v1 => (let (x,ns) = d v1 in (⦕ 0 ↦ x ⦖,ns))
    | v::v1 =>
      if k = 0 then (LN,v1)
      else if v = 2 then (let (t1,ns') = spt_dec' (k − 1) d v1; (t2,ns'') = spt_dec' (k − 1) d ns' in (BN t1 t2,ns''))
      else
        (let (t1,ns1) = spt_dec' (k − 1) d v1; (x,ns2) = d ns1; (t2,ns3) = spt_dec' (k − 1) d ns2 in (BS t1 x t2,ns3)) -/
def spt_dec' {α : Type} (k : Nat) (d : List Nat → α × List Nat) (ns : List Nat) : spt α × List Nat :=
  match ns with
  | [] => (LN, ns)
  | v :: v1 =>
    if v = 0 then (LN, v1)
    else
      if v = 1 then
        let (x, ns) := d v1;
        (LS x, ns)
      else
        if k = 0 then (LN, v1)
        else
          if v = 2 then
            let (t1, ns') := spt_dec' (k - 1) d v1;
            let (t2, ns'') := spt_dec' (k - 1) d ns';
            (BN t1 t2, ns'')
          else
            let (t1, ns1) := spt_dec' (k - 1) d v1;
            let (x, ns2) := d ns1;
            let (t2, ns3) := spt_dec' (k - 1) d ns2;
            (BS t1 x t2, ns3)

/- HOL4: ∀d ns. spt_dec'' d ns = case ns of [] => (LN,ns) | m::ms => spt_dec' m d ms -/
def spt_dec'' {α : Type} (d : List Nat → α × List Nat) (ns : List Nat) : spt α × List Nat :=
  match ns with
  | [] => (LN, ns)
  | m :: ms => spt_dec' m d ms

/- HOL4: ∀e. spt_enc e = sum_enc (list_enc (prod_enc num_enc e)) (spt_enc'' e) ∘ (λt. if wf t then INL (toAList t) else INR t) -/
def spt_enc {α : Type} (e : α → app_list Nat) : spt α → app_list Nat :=
  sum_enc (list_enc (prod_enc num_enc e)) (spt_enc'' e) ∘ fun t => if wf t then Sum.inl (toAList t) else Sum.inr t

/- HOL4: ∀d. spt_dec d =
      ((λx. case x of INL xs => fromAList xs | INR t => t) ## I) ∘ sum_dec (list_dec (prod_dec num_dec d)) (spt_dec'' d) -/
def spt_dec {α : Type} (d : List Nat → α × List Nat) : List Nat → spt α × List Nat :=
  PAIR_MAP
      (fun x =>
        match x with
        | .inl xs => fromAList xs
        | .inr t => t)
      I ∘
    sum_dec (list_dec (prod_dec num_dec d)) (spt_dec'' d)

/- HOL4: (∀ys xs e.
     namespace_enc' e (Bind xs ys) =
     (let ns1 = list_enc (prod_enc mlstring_enc e) xs; ns2 = namespace_enc'_list e ys in Append ns1 ns2)) ∧
  (∀e. namespace_enc'_list e [] = List [0]) ∧
  ∀xs x m e.
    namespace_enc'_list e ((m,x)::xs) =
    Append (Append (List [1]) (mlstring_enc m)) (Append (namespace_enc' e x) (namespace_enc'_list e xs)) -/
mutual
def namespace_enc' {α : Type} : (α → app_list Nat) → «namespace».namespace mlstring mlstring α → app_list Nat
  | e, «namespace».Bind xs ys =>
    let ns1 := list_enc (prod_enc mlstring_enc e) xs;
    let ns2 := namespace_enc'_list e ys;
    app_list.Append ns1 ns2
def namespace_enc'_list {α : Type} : (α → app_list Nat) → List (mlstring × «namespace».namespace mlstring mlstring α) → app_list Nat
  | e, [] => app_list.List [0]
  | e, (m, x) :: xs =>
    app_list.Append (app_list.Append (app_list.List [1]) (mlstring_enc m))
      (app_list.Append (namespace_enc' e x) (namespace_enc'_list e xs))
end

/- HOL4: (∀ys xs. namespace_depth (Bind xs ys) = 1 + namespace_depth_list ys) ∧ namespace_depth_list [] = 0 ∧
  ∀xs x m. namespace_depth_list ((m,x)::xs) = 1 + MAX (namespace_depth x) (namespace_depth_list xs) -/
mutual
def namespace_depth {α β γ : Type} : «namespace».namespace α β γ → Nat
  | «namespace».Bind xs ys => 1 + namespace_depth_list ys
def namespace_depth_list {α β γ : Type} : List (α × «namespace».namespace α β γ) → Nat
  | [] => 0
  | (m, x) :: xs => 1 + MAX (namespace_depth x) (namespace_depth_list xs)
end

/- HOL4: ∀e t. namespace_enc e t = prod_enc num_enc (namespace_enc' e) (namespace_depth t,t) -/
def namespace_enc {α : Type} (e : α → app_list Nat) (t : «namespace».namespace mlstring mlstring α) : app_list Nat :=
  prod_enc num_enc (namespace_enc' e) (namespace_depth t, t)

/- HOL4: (∀ns k d.
     namespace_dec' k d ns =
     if k = 0 then (Bind [] [],ns)
     else
       (let
          (xs,ns1) = list_dec (prod_dec mlstring_dec d) ns;
          (ys,ns2) = namespace_dec'_list (k − 1) d ns1
        in
          (Bind xs ys,ns2))) ∧
  ∀ns k d.
    namespace_dec'_list k d ns =
    case ns of
      [] => ([],ns)
    | 0::rest => ([],rest)
    | n::rest =>
      if k = 0 then ([],ns)
      else
        (let
           (m,ns') = mlstring_dec rest;
           (x,ns'') = namespace_dec' (k − 1) d ns';
           (ys,ns'³') = namespace_dec'_list (k − 1) d ns''
         in
           ((m,x)::ys,ns'³')) -/
mutual
def namespace_dec' {α : Type} (k : Nat) (d : List Nat → α × List Nat) (ns : List Nat) : «namespace».namespace mlstring mlstring α × List Nat :=
  if k = 0 then («namespace».Bind [] [], ns)
  else
    let (xs, ns1) := list_dec (prod_dec mlstring_dec d) ns;
    let (ys, ns2) := namespace_dec'_list (k - 1) d ns1;
    («namespace».Bind xs ys, ns2)
def namespace_dec'_list {α : Type} (k : Nat) (d : List Nat → α × List Nat) (ns : List Nat) : List (mlstring × «namespace».namespace mlstring mlstring α) × List Nat :=
  match ns with
  | [] => ([], ns)
  | n :: rest =>
    if n = 0 then ([], rest)
    else
      if k = 0 then ([], ns)
      else
        let (m, ns') := mlstring_dec rest;
        let (x, ns'') := namespace_dec' (k - 1) d ns';
        let (ys, ns''') := namespace_dec'_list (k - 1) d ns'';
        ((m, x) :: ys, ns''')
end

/- HOL4: ∀d ns. namespace_dec d ns = case ns of [] => (Bind [] [],ns) | m::ms => namespace_dec' m d ms -/
def namespace_dec {α : Type} (d : List Nat → α × List Nat) (ns : List Nat) : «namespace».namespace mlstring mlstring α × List Nat :=
  match ns with
  | [] => («namespace».Bind [] [], ns)
  | m :: ms => namespace_dec' m d ms

/- HOL4: (∀res. append_rev Nil res = res) ∧ (∀xs res. append_rev (List xs) res = REV xs res) ∧
  ∀l1 l2 res. append_rev (Append l1 l2) res = append_rev l2 (append_rev l1 res) -/
def append_rev {α : Type} : app_list α → List α → List α
  | app_list.Nil, res => res
  | app_list.List xs, res => REV xs res
  | app_list.Append l1 l2, res => append_rev l2 (append_rev l1 res)

/- HOL4: ∀n. num_to_chars n =
      if n < 30 then STRING (CHR (n + 32)) "" else STRING (CHR (n MOD 30 + 32 + 30)) (num_to_chars (n DIV 30)) -/
def num_to_chars (n : Nat) : List char :=
  if n < 30 then [CHR (n + 32)] else CHR (n % 30 + 32 + 30) :: num_to_chars (n / 30)

/- HOL4: (∀res. rev_nums_to_chars [] res = res) ∧
  ∀n ns res. rev_nums_to_chars (n::ns) res = rev_nums_to_chars ns (STRCAT (num_to_chars n) res) -/
def rev_nums_to_chars : List Nat → List char → List char
  | [], res => res
  | n :: ns, res => rev_nums_to_chars ns (APPEND (num_to_chars n) res)

/- HOL4: nums_to_chars [] = "" ∧
  ∀ns n.
    nums_to_chars (n::ns) =
    if n < 30 then STRING (CHR (n + 32)) (nums_to_chars ns)
    else STRING (CHR (n MOD 30 + 32 + 30)) (nums_to_chars (n DIV 30::ns)) -/
def nums_to_chars : List Nat → List char
  | [] => []
  | n :: ns =>
    if n < 30 then CHR (n + 32) :: nums_to_chars ns else CHR (n % 30 + 32 + 30) :: nums_to_chars (n / 30 :: ns)

/- HOL4: (∀k l. dec_next k l "" = (k,"")) ∧
  ∀k l n ns.
    dec_next k l (STRING n ns) =
    (let m = ORD n − 32 in if m < 30 then (k + l * m,ns) else dec_next (k + l * (m − 30)) (l * 30) ns) -/
def dec_next : Nat → Nat → List char → Nat × List char
  | k, l, [] => (k, [])
  | k, l, n :: ns =>
    let m := ORD n - 32;
    if m < 30 then (k + l * m, ns) else dec_next (k + l * (m - 30)) (l * 30) ns

/- HOL4: ∀ns. chars_to_nums ns = if NULL ns then [] else (let (k,ks) = dec_next 0 1 ns in k::chars_to_nums ks) -/
theorem dec_next_length (k l : Nat) (ns : List char) : (dec_next k l ns).2.length ≤ ns.length - 1 := by
  induction ns generalizing k l with
  | nil => simp [dec_next]
  | cons n ns ih =>
    simp only [dec_next]
    split
    · simp
    · exact Nat.le_trans (ih _ _) (by simp)
def chars_to_nums (ns : List char) : List Nat :=
  if NULL ns then []
  else
    match _hm : dec_next 0 1 ns with
    | (k, ks) => k :: chars_to_nums ks
  termination_by ns.length
  decreasing_by
    have h := dec_next_length 0 1 ns
    rw [_hm] at h
    cases ns with
    | nil => simp_all [NULL]
    | cons a l => simp at h ⊢; omega


/- HOL4: ∀ns acc.
    chars_to_nums_acc ns acc = if NULL ns then acc else (let (k,ks) = dec_next 0 1 ns in chars_to_nums_acc ks (k::acc)) -/
def chars_to_nums_acc (ns : List char) (acc : List Nat) : List Nat :=
  if NULL ns then acc
  else
    match _hm : dec_next 0 1 ns with
    | (k, ks) => chars_to_nums_acc ks (k :: acc)
  termination_by ns.length
  decreasing_by
    have h := dec_next_length 0 1 ns
    rw [_hm] at h
    cases ns with
    | nil => simp_all [NULL]
    | cons a l => simp at h ⊢; omega


end num_list_enc_dec

namespace Aux.M16PartP
open HOL misc

theorem append_aux_eq {α : Type} (t : app_list α) (xs : List α) :
    append_aux t xs = append t ++ xs := by
  induction t generalizing xs with
  | Nil | List => simp [append, append_aux]
  | Append a b ha hb =>
    simp only [append, append_aux]
    rw [ha, ha (append_aux b []), hb xs, List.append_assoc]
    rfl

theorem flatten_pair {α : Type} (a b : app_list α) :
    append (.Append a b) = append a ++ append b := by
  exact append_aux_eq a (append b)

theorem flatten_list {α : Type} (xs : List α) : append (.List xs) = xs := by
  simp [append, append_aux]

theorem odd_double (n : Nat) : ¬ ODD (2 * n) := by
  induction n with
  | zero => simp [ODD]
  | succ n ih => simp [Nat.mul_succ, ODD, ih]

theorem num_abs (i : Int) : (Num (ABS i) : Int) = ABS i := by
  have h : 0 ≤ ABS i := by unfold ABS; split <;> omega
  have ex : ∃ n : Nat, if 0 ≤ ABS i then ABS i = (n : Int) else ABS i = -(n : Int) :=
    ⟨(ABS i).toNat, by rw [if_pos h]; omega⟩
  have e := Classical.epsilon_spec ex
  rw [if_pos h] at e
  exact e.symm

end Aux.M16PartP

namespace num_list_enc_dec
open Aux.M16PartP
open HOL
open misc (app_list append)
open mlstring (mlstring)

/- HOL4: dec_ok ((f ## I) ∘ d) ⇔ dec_ok d -/
theorem dec_ok_simp {α β : Type} (f : β → α) (d : List Nat → β × List Nat) :
    dec_ok (PAIR_MAP f I ∘ d) = dec_ok d := by
  rfl

/- HOL4: enc_dec_ok e d ∧ (∀x. f (g x) = x) ⇒ enc_dec_ok (e ∘ g) ((f ## I) ∘ d) -/
theorem enc_dec_ok_o {α β : Type} [Nonempty β] (e : α → app_list Nat) (d : List Nat → α × List Nat) (f : α → β) (g : β → α) :
    (enc_dec_ok e d ∧ ∀ (x : β), f (g x) = x) → enc_dec_ok (e ∘ g) (PAIR_MAP f I ∘ d) := by
  rintro ⟨⟨hd, he⟩, h⟩
  refine ⟨(dec_ok_simp f d).symm ▸ hd, ?_⟩
  intro x xs
  simp only [Function.comp_apply, he, PAIR_MAP, h, I]

/- HOL4: enc_dec_ok enc dec ⇒ enc_dec_ok' (K T) enc dec -/
theorem IMP_enc_dec_ok {α : Type} (enc : α → app_list Nat) (dec : List Nat → α × List Nat) :
    enc_dec_ok enc dec → enc_dec_ok' (K True) enc dec := by
  exact fun h => ⟨h.1, fun x xs _ => h.2 x xs⟩

/- HOL4: enc_dec_ok' (λx. T) enc dec ⇒ enc_dec_ok enc dec -/
theorem enc_dec_ok'_IMP {α : Type} (enc : α → app_list Nat) (dec : List Nat → α × List Nat) :
    enc_dec_ok' (fun x => True) enc dec → enc_dec_ok enc dec := by
  exact fun h => ⟨h.1, fun x xs => h.2 x xs trivial⟩

/- HOL4: ∀x. enc_dec_ok' ($= x) (K (List [])) (const_dec x) -/
theorem enc_dec_ok'_const {α : Type} (x : α) : enc_dec_ok' (Eq x) (K (app_list.List [])) (const_dec x) := by
  refine ⟨fun _ => Nat.le_refl _, ?_⟩
  rintro _ xs rfl
  rfl

/- HOL4: enc_dec_ok' p e d ∧ (∀x. f (g x) = x) ⇒ enc_dec_ok' (p ∘ g) (e ∘ g) ((f ## I) ∘ d) -/
theorem enc_dec_ok'_o {α β : Type} [Nonempty β] (p : α → Prop) (e : α → app_list Nat) (d : List Nat → α × List Nat) (f : α → β) (g : β → α) :
    (enc_dec_ok' p e d ∧ ∀ (x : β), f (g x) = x) → enc_dec_ok' (p ∘ g) (e ∘ g) (PAIR_MAP f I ∘ d) := by
  rintro ⟨⟨hd, he⟩, h⟩
  refine ⟨(dec_ok_simp f d).symm ▸ hd, ?_⟩
  intro x xs hx
  simp only [Function.comp_apply, he (g x) xs hx, PAIR_MAP, h, I]

/- HOL4: (x,ns2) = fix_res ns1 y ⇒ LENGTH ns2 ≤ LENGTH ns1 -/
theorem fix_res_IMP {α β : Type} (x : α) (ns2 : List β) (ns1 : List β) (y : α × List β) :
    (x, ns2) = fix_res ns1 y → LENGTH ns2 ≤ LENGTH ns1 := by
  rcases y with ⟨a, ys⟩
  simp only [fix_res]
  split <;> simp only [Prod.mk.injEq] <;> rintro ⟨_, rfl⟩ <;> omega

/- HOL4: enc_dec_ok unit_enc unit_dec -/
theorem unit_enc_dec_ok : enc_dec_ok unit_enc unit_dec := by
  exact ⟨fun _ => Nat.le_refl _, fun _ _ => rfl⟩

/- HOL4: enc_dec_ok num_enc num_dec -/
theorem num_enc_dec_ok : enc_dec_ok num_enc num_dec := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro ns
  cases ns <;> simp [num_dec, LENGTH]

/- HOL4: enc_dec_ok word64_enc word64_dec -/
theorem word64_enc_dec_ok : enc_dec_ok word64_enc word64_dec := by
  constructor
  · intro ns
    cases ns <;> simp [word64_dec, LENGTH]
  · intro w xs
    change (n2w (w2n w), xs) = (w, xs)
    simp [n2w, w2n]

/- HOL4: ∀k d ns x ns1. list_dec' k d ns = (x,ns1) ∧ dec_ok d ⇒ LENGTH ns1 ≤ LENGTH ns -/
theorem list_dec'_length {α : Type} (k : Nat) (d : List Nat → α × List Nat) (ns : List Nat) (x : List α) (ns1 : List Nat) :
    list_dec' k d ns = (x, ns1) ∧ dec_ok d → LENGTH ns1 ≤ LENGTH ns := by
  rintro ⟨eqn, hd⟩
  have h : LENGTH (list_dec' k d ns).2 ≤ LENGTH ns := by
    clear eqn
    induction k generalizing ns with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      simp only [list_dec']
      exact Nat.le_trans (ih _) (hd ns)
  rwa [eqn] at h

/- HOL4: dec_ok d ⇒ dec_ok (list_dec d) -/
theorem list_dec_ok {α : Type} (d : List Nat → α × List Nat) : dec_ok d → dec_ok (list_dec d) := by
  intro hd ns
  cases ns with
  | nil => exact Nat.le_refl _
  | cons k ns =>
    exact Nat.le_succ_of_le (list_dec'_length k d ns _ _ ⟨rfl, hd⟩)

/- HOL4: enc_dec_ok e d ⇒ enc_dec_ok (list_enc e) (list_dec d) -/
theorem list_enc_dec_ok {α : Type} (e : α → app_list Nat) (d : List Nat → α × List Nat) :
    enc_dec_ok e d → enc_dec_ok (list_enc e) (list_dec d) := by
  intro h
  refine ⟨list_dec_ok d h.1, ?_⟩
  intro xs ns
  simp only [list_enc, flatten_pair, flatten_list, APPEND, List.cons_append,
    List.nil_append, list_dec, FOLDR, LENGTH]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.foldr_cons, flatten_pair, List.append_assoc, list_dec']
    rw [h.2 x, ih]

/- HOL4: enc_dec_ok bool_enc bool_dec -/
theorem bool_enc_dec_ok : enc_dec_ok bool_enc bool_dec := by
  apply enc_dec_ok_o num_enc num_dec
  refine ⟨num_enc_dec_ok, ?_⟩
  intro b
  by_cases h : b <;> simp [h]

/- HOL4: enc_dec_ok int_enc int_dec -/
theorem int_enc_dec_ok : enc_dec_ok int_enc int_dec := by
  apply enc_dec_ok_o num_enc num_dec
  refine ⟨num_enc_dec_ok, ?_⟩
  intro i
  have hi := num_abs i
  by_cases h : i < 0
  · simp only [int_of_num, Int.natCast_zero, h, if_true, ODD, odd_double, not_false_eq_true]
    have ha : ABS i = -i := if_pos h
    omega
  · simp only [int_of_num, Int.natCast_zero, h, if_false, odd_double]
    have ha : ABS i = i := if_neg h
    omega

/- HOL4: enc_dec_ok word_enc word_dec -/
theorem word_enc_dec_ok {α : Type} : enc_dec_ok (word_enc : word α → app_list Nat) word_dec := by
  apply enc_dec_ok_o num_enc num_dec
  exact ⟨num_enc_dec_ok, by simp [n2w, w2n]⟩

/- HOL4: enc_dec_ok char_enc char_dec -/
theorem char_enc_dec_ok : enc_dec_ok char_enc char_dec := by
  apply enc_dec_ok_o num_enc num_dec
  refine ⟨num_enc_dec_ok, ?_⟩
  rintro ⟨⟨n, hn⟩⟩
  simp [safe_chr, ORD, Nat.mod_eq_of_lt hn, CHR, hn]

/- HOL4: string_dec = list_dec char_dec -/
theorem string_dec_thm : string_dec = list_dec char_dec := by
  have imp (cs : List char) : IMPLODE cs = cs := by
    induction cs <;> simp_all [IMPLODE]
  funext ns
  cases ns with
  | nil => rfl
  | cons k ns =>
    simp only [string_dec, list_dec, imp, safe_chr_list, MAP]
    induction k generalizing ns with
    | zero => rw [take_pad, if_pos rfl]; rfl
    | succ k ih =>
      rw [take_pad, if_neg (Nat.succ_ne_zero _)]
      simp only [list_dec', ← ih]
      cases ns <;> rfl

/- HOL4: enc_dec_ok (list_enc char_enc) string_dec -/
theorem string_enc_dec_ok : enc_dec_ok (list_enc char_enc) string_dec := by
  rw [string_dec_thm]
  exact list_enc_dec_ok _ _ char_enc_dec_ok

/- HOL4: dec_ok string_dec -/
theorem string_dec_ok : dec_ok string_dec := by
  exact string_enc_dec_ok.1

/- HOL4: enc_dec_ok mlstring_enc mlstring_dec -/
theorem mlstring_enc_dec_ok : enc_dec_ok mlstring_enc mlstring_dec := by
  refine ⟨?_, ?_⟩
  · rw [mlstring_dec, dec_ok_simp]
    exact (list_enc_dec_ok _ _ char_enc_dec_ok).1
  · rintro ⟨s⟩ ns
    simp only [mlstring_enc, mlstring_dec, Function.comp_apply,
      (list_enc_dec_ok _ _ char_enc_dec_ok).2, PAIR_MAP, I]

/- HOL4: dec_ok mlstring_dec -/
theorem mlstring_dec_ok : dec_ok mlstring_dec := by
  exact mlstring_enc_dec_ok.1

/- HOL4: dec_ok d1 ∧ dec_ok d2 ⇒ dec_ok (prod_dec d1 d2) -/
theorem prod_dec_ok {α β : Type} (d1 : List Nat → α × List Nat) (d2 : List Nat → β × List Nat) :
    dec_ok d1 ∧ dec_ok d2 → dec_ok (prod_dec d1 d2) := by
  rintro ⟨h1, h2⟩ ns
  simp only [prod_dec]
  exact Nat.le_trans (h2 _) (h1 ns)

/- HOL4: enc_dec_ok e1 d1 ∧ enc_dec_ok e2 d2 ⇒ enc_dec_ok (prod_enc e1 e2) (prod_dec d1 d2) -/
theorem prod_enc_dec_ok {α β : Type} (e1 : α → app_list Nat) (d1 : List Nat → α × List Nat) (e2 : β → app_list Nat) (d2 : List Nat → β × List Nat) :
    enc_dec_ok e1 d1 ∧ enc_dec_ok e2 d2 → enc_dec_ok (prod_enc e1 e2) (prod_dec d1 d2) := by
  rintro ⟨h1, h2⟩
  refine ⟨prod_dec_ok _ _ ⟨h1.1, h2.1⟩, ?_⟩
  rintro ⟨x, y⟩ ns
  simp only [prod_enc, flatten_pair, APPEND, List.append_assoc, prod_dec]
  rw [h1.2 x, h2.2 y]

/- HOL4: enc_dec_ok' p1 e1 d1 ∧ enc_dec_ok' p2 e2 d2 ⇒
  enc_dec_ok' (λx. p1 (FST x) ∧ p2 (SND x)) (prod_enc e1 e2) (prod_dec d1 d2) -/
theorem prod_enc_dec_ok' {α β : Type} (p1 : α → Prop) (e1 : α → app_list Nat) (d1 : List Nat → α × List Nat) (p2 : β → Prop) (e2 : β → app_list Nat) (d2 : List Nat → β × List Nat) :
    enc_dec_ok' p1 e1 d1 ∧ enc_dec_ok' p2 e2 d2 →
      enc_dec_ok' (fun x => p1 (Prod.fst x) ∧ p2 (Prod.snd x)) (prod_enc e1 e2) (prod_dec d1 d2) := by
  rintro ⟨h1, h2⟩
  refine ⟨prod_dec_ok _ _ ⟨h1.1, h2.1⟩, ?_⟩
  rintro ⟨x, y⟩ ns ⟨hx, hy⟩
  simp only [prod_enc, flatten_pair, APPEND, List.append_assoc, prod_dec]
  rw [h1.2 x _ hx, h2.2 y _ hy]

/- HOL4: enc_dec_ok e d ⇒ enc_dec_ok (option_enc e) (option_dec d) -/
theorem option_enc_dec_ok {α : Type} (e : α → app_list Nat) (d : List Nat → α × List Nat) :
    enc_dec_ok e d → enc_dec_ok (option_enc e) (option_dec d) := by
  intro h
  constructor
  · intro ns
    cases ns with
    | nil => exact Nat.le_refl _
    | cons v ns =>
      simp only [option_dec]
      split
      · exact Nat.le_succ _
      · exact Nat.le_succ_of_le (h.1 ns)
  · intro x ns
    cases x with
    | none => rfl
    | some x =>
      change PAIR_MAP some I (d (APPEND (append (e x)) ns)) = _
      rw [h.2]
      rfl

/- HOL4: enc_dec_ok e1 d1 ∧ enc_dec_ok e2 d2 ⇒ enc_dec_ok (sum_enc e1 e2) (sum_dec d1 d2) -/
theorem sum_enc_dec_ok {α β : Type} (e1 : α → app_list Nat) (d1 : List Nat → α × List Nat) (e2 : β → app_list Nat) (d2 : List Nat → β × List Nat) :
    enc_dec_ok e1 d1 ∧ enc_dec_ok e2 d2 → enc_dec_ok (sum_enc e1 e2) (sum_dec d1 d2) := by
  rintro ⟨h1, h2⟩
  constructor
  · intro ns
    cases ns with
    | nil => exact h1.1 []
    | cons v ns =>
      simp only [sum_dec]
      split
      · exact Nat.le_succ_of_le (h1.1 ns)
      · exact Nat.le_succ_of_le (h2.1 ns)
  · intro x ns
    cases x with
    | inl x =>
      change PAIR_MAP Sum.inl I (d1 (APPEND (append (e1 x)) ns)) = _
      rw [h1.2]
      rfl
    | inr y =>
      change PAIR_MAP Sum.inr I (d2 (APPEND (append (e2 y)) ns)) = _
      rw [h2.2]
      rfl

/- HOL4: enc_dec_ok e d ⇒ enc_dec_ok (spt_enc'' e) (spt_dec'' d) -/
theorem spt_enc''_dec_ok {α : Type} (e : α → app_list Nat) (d : List Nat → α × List Nat) :
    enc_dec_ok e d → enc_dec_ok (spt_enc'' e) (spt_dec'' d) := by
  intro h
  have bound (k : Nat) : dec_ok (spt_dec' k d) := by
    induction k with
    | zero =>
      intro ns
      cases ns with
      | nil => rw [spt_dec']; exact Nat.le_refl _
      | cons v ns =>
        rw [spt_dec']
        simp only [if_true]
        split
        · exact Nat.le_succ _
        · split
          · exact Nat.le_succ_of_le (h.1 ns)
          · exact Nat.le_succ _
    | succ k ih =>
      intro ns
      cases ns with
      | nil => rw [spt_dec']; exact Nat.le_refl _
      | cons v ns =>
        rw [spt_dec']
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        split
        · exact Nat.le_succ _
        · split
          · exact Nat.le_succ_of_le (h.1 ns)
          · split
            · exact Nat.le_succ_of_le (Nat.le_trans (ih _) (ih ns))
            · exact Nat.le_succ_of_le (Nat.le_trans (ih _) (Nat.le_trans (h.1 _) (ih ns)))
  have roundtrip (t : spt α) (k : Nat) (ns : List Nat) (hk : spt_depth t ≤ k) :
      spt_dec' k d (append (spt_enc' e t) ++ ns) = (t, ns) := by
    induction t generalizing k ns with
    | LN => rw [spt_enc', flatten_list, List.singleton_append, spt_dec']; rfl
    | LS x =>
      simp only [spt_enc', flatten_pair, flatten_list, List.cons_append, List.nil_append]
      rw [spt_dec']
      simp only [Nat.one_ne_zero, if_false, if_true]
      rw [h.2 x]
    | BN a b ha hb =>
      simp only [spt_depth, MAX] at hk
      have hk0 : k ≠ 0 := by omega
      have ea := ha (k - 1) (append (spt_enc' e b) ++ ns) (by split at hk <;> omega)
      have eb := hb (k - 1) ns (by split at hk <;> omega)
      simp only [spt_enc', flatten_pair, flatten_list, List.cons_append, List.nil_append,
        List.append_assoc]
      rw [spt_dec']
      simp [hk0, ea, eb]
    | BS a x b ha hb =>
      simp only [spt_depth, MAX] at hk
      have hk0 : k ≠ 0 := by omega
      have ea := ha (k - 1) (append (e x) ++ (append (spt_enc' e b) ++ ns)) (by split at hk <;> omega)
      have eb := hb (k - 1) ns (by split at hk <;> omega)
      simp only [spt_enc', flatten_pair, flatten_list, List.cons_append, List.nil_append,
        List.append_assoc]
      rw [spt_dec']
      have ex := h.2 x (append (spt_enc' e b) ++ ns)
      unfold APPEND at ex
      simp [hk0, ea, ex, eb]
  constructor
  · intro ns
    cases ns with
    | nil => exact Nat.le_refl _
    | cons k ns => exact Nat.le_succ_of_le (bound k ns)
  · intro t ns
    exact roundtrip t _ ns (Nat.le_refl _)

/- HOL4: enc_dec_ok e d ⇒ enc_dec_ok (spt_enc e) (spt_dec d) -/
theorem spt_enc_dec_ok {α : Type} (e : α → app_list Nat) (d : List Nat → α × List Nat) :
    enc_dec_ok e d → enc_dec_ok (spt_enc e) (spt_dec d) := by
  intro h
  apply enc_dec_ok_o
  refine ⟨sum_enc_dec_ok _ _ _ _ ⟨list_enc_dec_ok _ _ (prod_enc_dec_ok _ _ _ _
    ⟨num_enc_dec_ok, h⟩), spt_enc''_dec_ok _ _ h⟩, ?_⟩
  intro t
  by_cases hw : sptree.wf t
  · rw [if_pos hw]
    exact tree_roundtrip t hw
  · rw [if_neg hw]

/- HOL4: ∀k. dec_ok d ⇒ dec_ok (namespace_dec' k d) -/
theorem dec_ok_namespace_dec' {α : Type} (d : List Nat → α × List Nat) (k : Nat) :
    dec_ok d → dec_ok (namespace_dec' k d) := by
  intro hd
  have hxs := list_dec_ok _ (prod_dec_ok _ _ ⟨mlstring_dec_ok, hd⟩)
  suffices dec_ok (namespace_dec' k d) ∧ dec_ok (namespace_dec'_list k d) from this.1
  induction k with
  | zero =>
    constructor
    · intro ns
      rw [namespace_dec', if_pos rfl]
      exact Nat.le_refl _
    · intro ns
      cases ns with
      | nil => rw [namespace_dec'_list]; exact Nat.le_refl _
      | cons n rest =>
        rw [namespace_dec'_list]
        simp only [if_true]
        split
        · exact Nat.le_succ _
        · exact Nat.le_refl _
  | succ k ih =>
    constructor
    · intro ns
      rw [namespace_dec']
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact Nat.le_trans (ih.2 _) (hxs ns)
    · intro ns
      cases ns with
      | nil => rw [namespace_dec'_list]; exact Nat.le_refl _
      | cons n rest =>
        rw [namespace_dec'_list]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        split
        · exact Nat.le_succ _
        · exact Nat.le_succ_of_le (Nat.le_trans (ih.2 _)
            (Nat.le_trans (ih.1 _) (mlstring_dec_ok rest)))

/- HOL4: enc_dec_ok e d ⇒ enc_dec_ok (namespace_enc e) (namespace_dec d) -/
theorem namespace_enc_dec_ok {α : Type} (e : α → app_list Nat) (d : List Nat → α × List Nat) :
    enc_dec_ok e d → enc_dec_ok (namespace_enc e) (namespace_dec d) := by
  intro h
  have hx := list_enc_dec_ok _ _ (prod_enc_dec_ok _ _ _ _ ⟨mlstring_enc_dec_ok, h⟩)
  have roundtrip (k : Nat) :
      (∀ t ns, namespace_depth t ≤ k →
        namespace_dec' k d (append (namespace_enc' e t) ++ ns) = (t, ns)) ∧
      (∀ ys ns, namespace_depth_list ys ≤ k →
        namespace_dec'_list k d (append (namespace_enc'_list e ys) ++ ns) = (ys, ns)) := by
    induction k with
    | zero =>
      constructor
      · rintro ⟨xs, ys⟩ ns hk
        rw [namespace_depth] at hk
        omega
      · intro ys ns hk
        cases ys with
        | nil => rw [namespace_enc'_list, flatten_list, List.singleton_append, namespace_dec'_list]; rfl
        | cons p ys =>
          rcases p with ⟨m, t⟩
          rw [namespace_depth_list] at hk
          omega
    | succ k ih =>
      constructor
      · rintro ⟨xs, ys⟩ ns hk
        rw [namespace_depth] at hk
        rw [namespace_enc', flatten_pair, List.append_assoc, namespace_dec']
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [hx.2 xs]
        simp only [ih.2 ys ns (by omega)]
      · intro ys ns hk
        cases ys with
        | nil => rw [namespace_enc'_list, flatten_list, List.singleton_append, namespace_dec'_list]; rfl
        | cons p ys =>
          rcases p with ⟨m, t⟩
          simp only [namespace_depth_list, MAX] at hk
          have et := ih.1 t (append (namespace_enc'_list e ys) ++ ns) (by split at hk <;> omega)
          have ey := ih.2 ys ns (by split at hk <;> omega)
          simp only [namespace_enc'_list, flatten_pair, flatten_list, List.cons_append,
            List.nil_append, List.append_assoc]
          rw [namespace_dec'_list]
          simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          rw [mlstring_enc_dec_ok.2 m]
          simp only [et, ey]
  constructor
  · intro ns
    cases ns with
    | nil => exact Nat.le_refl _
    | cons k ns => exact Nat.le_succ_of_le (dec_ok_namespace_dec' d k h.1 ns)
  · intro t ns
    exact (roundtrip _).1 t ns (Nat.le_refl _)

end num_list_enc_dec

namespace Aux.M16PartP
open HOL num_list_enc_dec

theorem ord_chr_lt (n : Nat) (h : n < 256) : ORD (CHR n) = n := by
  simp [CHR, h, ORD]

theorem nums_cons (n : Nat) (ns : List Nat) :
    nums_to_chars (n :: ns) = num_to_chars n ++ nums_to_chars ns := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [nums_to_chars, num_to_chars]
    split
    · rfl
    · rw [ih (n / 30) (by omega)]
      rfl

end Aux.M16PartP

namespace num_list_enc_dec
open HOL Aux.M16PartP
open misc (app_list append)

/- HOL4: ∀l res. append_rev l res = REVERSE (append l) ++ res -/
theorem append_rev_thm {α : Type} (l : app_list α) (res : List α) :
    append_rev l res = APPEND (REVERSE (append l)) res := by
  induction l generalizing res with
  | Nil => rfl
  | List xs =>
    rw [flatten_list, append_rev]
    induction xs generalizing res with
    | nil => rfl
    | cons x xs ih => simp [REV, ih, REVERSE, APPEND]
  | Append a b ha hb =>
    simp [append_rev, ha, hb, flatten_pair, REVERSE, APPEND]

/- HOL4: ORD #" " ≤ 32 ∧ 32 + 30 + 30 ≤ ORD #"\\" -/
theorem good_chars : ORD (CHR 32) ≤ 32 ∧ 32 + 30 + 30 ≤ ORD (CHR 92) := by
  rw [ord_chr_lt 32 (by decide), ord_chr_lt 92 (by decide)]
  decide

/- HOL4: ∀k ks n l t. (k,ks) = dec_next n l t ⇒ STRLEN ks ≤ STRLEN t -/
theorem dec_next_LENGTH (k : Nat) (ks : List char) (n : Nat) (l : Nat) (t : List char) :
    (k, ks) = dec_next n l t → LENGTH ks ≤ LENGTH t := by
  intro eqn
  have h := dec_next_length n l t
  rw [← eqn] at h
  exact Nat.le_trans h (Nat.sub_le _ _)

/- HOL4: ∀ns acc. chars_to_nums_acc ns acc = REVERSE (chars_to_nums ns) ++ acc -/
theorem chars_to_nums_acc_thm (ns : List char) (acc : List Nat) :
    chars_to_nums_acc ns acc = APPEND (REVERSE (chars_to_nums ns)) acc := by
  rw [chars_to_nums_acc, chars_to_nums]
  split
  · rfl
  · rename_i hn
    generalize he : dec_next 0 1 ns = z
    rcases z with ⟨k, ks⟩
    have hlt : ks.length < ns.length := by
      have h := dec_next_length 0 1 ns
      rw [he] at h
      cases ns with
      | nil => exact (hn trivial).elim
      | cons x xs => simp at h ⊢; omega
    simp only [chars_to_nums_acc_thm ks (k :: acc), REVERSE, APPEND, List.reverse_cons,
      List.append_assoc, List.singleton_append]
  termination_by ns.length

/- HOL4: chars_to_nums ns = REVERSE (chars_to_nums_acc ns []) -/
theorem chars_to_nums_eq (ns : List char) : chars_to_nums ns = REVERSE (chars_to_nums_acc ns []) := by
  simp [chars_to_nums_acc_thm, REVERSE, APPEND]

/- HOL4: ∀h l ns k. dec_next k (30 ** l) (nums_to_chars (h::ns)) = (k + 30 ** l * h,nums_to_chars ns) -/
theorem dec_next_nums_to_chars (h : Nat) (l : Nat) (ns : List Nat) (k : Nat) :
    dec_next k (30 ^ l) (nums_to_chars (h :: ns)) = (k + 30 ^ l * h, nums_to_chars ns) := by
  induction h using Nat.strongRecOn generalizing l k with
  | ind h ih =>
    rw [nums_to_chars]
    split
    · rename_i hlt
      rw [dec_next, ord_chr_lt _ (by omega)]
      simp [hlt]
    · rename_i hge
      rw [dec_next, ord_chr_lt _ (by omega)]
      have hm : h % 30 + 32 + 30 - 32 = h % 30 + 30 := by omega
      simp only [hm, Nat.not_lt_of_ge (Nat.le_add_left 30 _), if_false, Nat.add_sub_cancel]
      rw [← Nat.pow_succ, ih (h / 30) (by omega), Nat.pow_succ, Nat.add_assoc,
        Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]

/- HOL4: ∀ns. chars_to_nums (nums_to_chars ns) = ns -/
theorem chars_to_nums_nums_to_chars (ns : List Nat) : chars_to_nums (nums_to_chars ns) = ns := by
  induction ns with
  | nil => rw [nums_to_chars, chars_to_nums, if_pos (by trivial)]
  | cons h ns ih =>
    have hn : ¬ NULL (nums_to_chars (h :: ns)) := by
      rw [nums_to_chars]
      split <;> simp [NULL]
    have step := dec_next_nums_to_chars h 0 ns 0
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at step
    rw [chars_to_nums, if_neg hn]
    simp only [step, ih]

/- HOL4: ∀xs ys. nums_to_chars (xs ++ ys) = STRCAT (nums_to_chars xs) (nums_to_chars ys) -/
theorem nums_to_chars_APPEND (xs : List Nat) (ys : List Nat) :
    nums_to_chars (APPEND xs ys) = APPEND (nums_to_chars xs) (nums_to_chars ys) := by
  induction xs with
  | nil => rw [nums_to_chars]; rfl
  | cons x xs ih =>
    simp only [APPEND] at *
    rw [List.cons_append, nums_cons, nums_cons x xs, ih, List.append_assoc]

/- HOL4: ∀ns res. rev_nums_to_chars ns res = STRCAT (nums_to_chars (REVERSE ns)) res -/
theorem rev_nums_to_chars_thm (ns : List Nat) (res : List char) :
    rev_nums_to_chars ns res = APPEND (nums_to_chars (REVERSE ns)) res := by
  induction ns generalizing res with
  | nil => simp [rev_nums_to_chars, REVERSE, nums_to_chars, APPEND]
  | cons x xs ih =>
    rw [rev_nums_to_chars, ih]
    simp only [REVERSE, List.reverse_cons]
    rw [nums_to_chars_APPEND xs.reverse [x], nums_cons, nums_to_chars]
    simp [APPEND]

end num_list_enc_dec
