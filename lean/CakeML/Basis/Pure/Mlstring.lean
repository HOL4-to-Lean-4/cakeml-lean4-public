/-
  Translation of CakeML `basis/pure/mlstringScript.sml` (milestone 1).
  Everything of HOL4 theory `mlstring` is in namespace `mlstring`. The type is
  `mlstring.mlstring` with the single constructor `mlstring.implode` (HOL4 overload `strlit`).
-/
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mllist
import CakeML.Aux.PartD.Lists
open Classical

noncomputable section

namespace mlstring
open HOL

/- HOL4: Datatype:
  mlstring = implode string -/
inductive mlstring where
  | implode : string → mlstring
  deriving Inhabited

export mlstring (implode)

/- HOL4: Overload strlit[inferior] = “implode” -/
abbrev strlit : string → mlstring := implode

/- HOL4: Theorem INFINITE_mlstring:
  INFINITE 𝕌(:mlstring) -/
theorem INFINITE_mlstring : INFINITE (UNIV : set mlstring) := by
  intro hfin
  have key : ∀ s : set mlstring, FINITE s →
      ∃ n, ∀ x, s x → (match x with | implode l => l.length) < n := by
    intro s hs
    induction hs with
    | empty => exact ⟨0, fun x hx => by simp [EMPTY] at hx⟩
    | insert e s _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n ((match e with | implode l => l.length) + 1), fun x hx => ?_⟩
      simp only [INSERT] at hx
      rcases hx with rfl | hx
      · omega
      · have := hn x hx; omega
  obtain ⟨n, hn⟩ := key _ hfin
  have := hn (implode (List.replicate n default)) (by simp [UNIV])
  simp at this

/-- Helper (not a HOL4 constant): the HOL4 mlstring literal «s» for an ASCII Lean string `s`. -/
def mlit (s : String) : mlstring := implode (HOL.lit s)

/- HOL4: Definition strlen_def[simp]:
  strlen (strlit s) = LENGTH s -/
def strlen : mlstring → Nat
  | implode s => LENGTH s

/- HOL4: Definition strsub_def[simp]:
  strsub (strlit s) n = EL n s -/
def strsub : mlstring → Nat → char
  | implode s, n => EL n s

/- HOL4: Definition strsub_unsafe_def: (* same as strsub_def, but translator targets Strsub_unsafe *)
  strsub_unsafe (strlit s) n = EL n s -/
def strsub_unsafe : mlstring → Nat → char
  | implode s, n => EL n s

/- HOL4: Theorem strsub_unsafe_eq_strsub:
  strsub_unsafe s n = strsub s n -/
theorem strsub_unsafe_eq_strsub : ∀ (s : mlstring) (n : Nat), strsub_unsafe s n = strsub s n := by
  intro s n; cases s; rfl

/- HOL4: Definition substring_def:
  substring (strlit s) off len = strlit (if off + len ≤ LENGTH s then SEG len off s
                                         else if off <= LENGTH s then DROP off s
                                         else "") -/
def substring : mlstring → Nat → Nat → mlstring
  | implode s, off, len =>
    strlit (if off + len ≤ LENGTH s then SEG len off s else if off ≤ LENGTH s then DROP off s else [])

/- HOL4: Definition concat_def:
  concat l = strlit (FLAT (MAP (λs. case s of strlit x => x) l)) -/
def concat (l : List mlstring) : mlstring :=
  strlit (FLAT (MAP (fun s => match s with | implode x => x) l))

/- HOL4: Theorem concat_nil[simp]:
   concat [] = «» -/
theorem concat_nil : concat [] = implode [] := rfl

/- HOL4: Definition explode_aux_def[simp]:
  (explode_aux s n 0 = []) ∧
  (explode_aux s n (SUC len) =
    strsub s n :: (explode_aux s (n + 1) len)) -/
def explode_aux (s : mlstring) : Nat → Nat → List char
  | _, 0 => []
  | n, len + 1 => strsub s n :: explode_aux s (n + 1) len

/- HOL4: Theorem explode_aux_thm:
   ∀max n ls.
    (n + max = LENGTH ls) ⇒
    (explode_aux (strlit ls) n max = DROP n ls) -/
theorem explode_aux_thm :
    ∀ (max n : Nat) (ls : string), n + max = LENGTH ls → explode_aux (strlit ls) n max = DROP n ls := by
  intro max
  induction max with
  | zero =>
    intro n ls h
    simp only [explode_aux, DROP, LENGTH] at *
    exact (List.drop_eq_nil_of_le (by omega)).symm
  | succ m ih =>
    intro n ls h
    simp only [LENGTH] at h
    simp only [explode_aux, strsub, strlit]
    rw [ih (n + 1) ls (by simp only [LENGTH]; omega)]
    simp only [DROP]
    rw [Aux.PD_EL_eq n ls (by omega), List.drop_eq_getElem_cons (show n < ls.length by omega)]

/- HOL4: Definition explode_def:
  explode s = explode_aux s 0 (strlen s) -/
def explode (s : mlstring) : string := explode_aux s 0 (strlen s)

/- HOL4: Theorem explode_thm[simp]:
   explode (strlit ls) = ls -/
theorem explode_thm : ∀ (ls : string), explode (strlit ls) = ls := by
  intro ls
  have := explode_aux_thm (LENGTH ls) 0 ls (by simp)
  simp only [explode, strlen, strlit] at *
  rw [this]; simp

/- HOL4: Theorem explode_implode[simp]:
   ∀x. explode (implode x) = x -/
theorem explode_implode : ∀ (x : string), explode (implode x) = x := explode_thm

/- HOL4: Theorem implode_explode[simp]:
   ∀x. implode (explode x) = x -/
theorem implode_explode : ∀ (x : mlstring), implode (explode x) = x := by
  intro x; cases x with | implode l => rw [explode_implode]

/- HOL4: Theorem explode_11[simp]:
   ∀s1 s2. (explode s1 = explode s2) ⇔ (s1 = s2) -/
theorem explode_11 : ∀ (s1 s2 : mlstring), explode s1 = explode s2 ↔ s1 = s2 := by
  intro s1 s2; constructor
  · intro h; rw [← implode_explode s1, ← implode_explode s2, h]
  · intro h; rw [h]

/- HOL4: Theorem implode_BIJ:
   BIJ implode UNIV UNIV -/
theorem implode_BIJ : BIJ implode (UNIV : set string) (UNIV : set mlstring) := by
  refine ⟨⟨fun _ _ => trivial, fun x y _ _ h => ?_⟩, fun _ _ => trivial,
    fun x _ => ⟨explode x, trivial, implode_explode x⟩⟩
  injection h

/- HOL4: Theorem explode_BIJ:
   BIJ explode UNIV UNIV -/
theorem explode_BIJ : BIJ explode (UNIV : set mlstring) (UNIV : set string) := by
  refine ⟨⟨fun _ _ => trivial, fun x y _ _ h => (explode_11 x y).1 h⟩, fun _ _ => trivial,
    fun x _ => ⟨implode x, trivial, explode_implode x⟩⟩

/- HOL4: Theorem LENGTH_explode[simp]:
   LENGTH (explode s) = strlen s -/
theorem LENGTH_explode : ∀ (s : mlstring), LENGTH (explode s) = strlen s := by
  intro s; cases s with | implode l => rw [explode_implode]; rfl

/- HOL4: Theorem concat_thm:
   concat l = implode (FLAT (MAP explode l)) -/
theorem concat_thm : ∀ (l : List mlstring), concat l = implode (FLAT (MAP explode l)) := by
  intro l
  simp only [concat, strlit, MAP]
  congr 2
  apply List.map_congr_left
  intro s _
  cases s
  simp [explode_implode]

/- HOL4: Theorem strlen_implode[simp]:
   strlen (implode s) = LENGTH s -/
theorem strlen_implode : ∀ (s : string), strlen (implode s) = LENGTH s := fun _ => rfl

theorem _root_.Aux.PD_substring_eq (l : string) (off len : Nat) :
    substring (implode l) off len = implode ((l.drop off).take len) := by
  simp only [substring, strlit, LENGTH, DROP]
  by_cases h1 : off + len ≤ l.length
  · rw [if_pos h1, Aux.PD_SEG_eq len off l (by omega)]
  · rw [if_neg h1]
    by_cases h2 : off ≤ l.length
    · rw [if_pos h2, List.take_of_length_le (by simp; omega)]
    · rw [if_neg h2, List.drop_eq_nil_of_le (by omega)]; simp

theorem _root_.Aux.PD_drop_explode (s : mlstring) (n : Nat) (h : n < strlen s) :
    DROP n (explode s) = strsub s n :: DROP (n + 1) (explode s) := by
  cases s with | implode l =>
  simp only [explode_implode, strsub, strlen, LENGTH, DROP] at *
  rw [Aux.PD_EL_eq n l h, List.drop_eq_getElem_cons h]

theorem _root_.Aux.PD_drop_explode_nil (s : mlstring) (n : Nat) (h : strlen s ≤ n) :
    DROP n (explode s) = [] := by
  cases s with | implode l =>
  simp only [explode_implode, strlen, LENGTH, DROP] at *
  exact List.drop_eq_nil_of_le h

theorem _root_.Aux.PD_EL_explode (s : mlstring) (n : Nat) : EL n (explode s) = strsub s n := by
  cases s with | implode l => rw [explode_implode]; rfl

/- HOL4: Theorem strlen_substring:
   strlen (substring s i j) = if i + j <= strlen s then j
                              else if i <= strlen s then strlen s - i
                              else 0 -/
theorem strlen_substring :
    ∀ (s : mlstring) (i j : Nat),
      strlen (substring s i j) =
        if i + j ≤ strlen s then j else if i ≤ strlen s then strlen s - i else 0 := by
  intro s i j; cases s with | implode l =>
  rw [Aux.PD_substring_eq]
  simp only [strlen, LENGTH, List.length_take, List.length_drop]
  by_cases h1 : i + j ≤ l.length
  · rw [if_pos h1]; omega
  · rw [if_neg h1]
    by_cases h2 : i ≤ l.length
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega

/- HOL4: Definition extract_def:
  extract s i opt =
    if strlen s <= i
      then implode []
    else case opt of
        SOME x => substring s i (MIN (strlen s - i) x)
      | NONE => substring s i (strlen s - i) -/
def extract (s : mlstring) (i : Nat) (opt : Option Nat) : mlstring :=
  if strlen s ≤ i then implode []
  else match opt with
    | some x => substring s i (MIN (strlen s - i) x)
    | none => substring s i (strlen s - i)

theorem _root_.Aux.PD_extract_eq (l : string) (i : Nat) (opt : Option Nat) :
    extract (implode l) i opt =
      implode (match opt with | some x => (l.drop i).take x | none => l.drop i) := by
  unfold extract
  by_cases h : strlen (implode l) ≤ i
  · rw [if_pos h]
    simp only [strlen, LENGTH] at h
    cases opt <;> simp [List.drop_eq_nil_of_le h]
  · rw [if_neg h]
    simp only [strlen, LENGTH] at h
    cases opt with
    | none => simp only [Aux.PD_substring_eq, strlen, LENGTH]; rw [List.take_of_length_le (by simp)]
    | some x =>
      simp only [Aux.PD_substring_eq, strlen, LENGTH, MIN]
      by_cases hx : l.length - i < x
      · rw [if_pos hx, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
      · rw [if_neg hx]

/- HOL4: Theorem strlen_extract_le:
 !s x y. strlen (extract s x y) <= strlen s - x -/
theorem strlen_extract_le :
    ∀ (s : mlstring) (x : Nat) (y : Option Nat), strlen (extract s x y) ≤ strlen s - x := by
  intro s x y; cases s with | implode l =>
  rw [Aux.PD_extract_eq]
  cases y <;> simp [strlen, LENGTH] <;> omega

/- HOL4: Theorem strsub_substring_0_thm:
   ∀m n l. m < n ⇒ strsub (substring l 0 n) m = strsub l m -/
theorem strsub_substring_0_thm :
    ∀ (m n : Nat) (l : mlstring), m < n → strsub (substring l 0 n) m = strsub l m := by
  intro m n l h; cases l with | implode l =>
  rw [Aux.PD_substring_eq]
  simp only [strsub, List.drop_zero]
  by_cases hn : n ≤ l.length
  · rw [Aux.PD_EL_eq _ _ (by simp; omega), Aux.PD_EL_eq _ _ (by omega)]; simp
  · rw [List.take_of_length_le (by omega)]

/- HOL4: Theorem substring_full[simp]:
   substring s 0 (strlen s) = s -/
theorem substring_full : ∀ (s : mlstring), substring s 0 (strlen s) = s := by
  intro s; cases s with | implode l =>
  rw [Aux.PD_substring_eq]; simp [strlen]

/- HOL4: Theorem substring_too_long:
   strlen s <= i ==> substring s i j = «» -/
theorem substring_too_long :
    ∀ (s : mlstring) (i j : Nat), strlen s ≤ i → substring s i j = implode [] := by
  intro s i j h; cases s with | implode l =>
  rw [Aux.PD_substring_eq]
  simp only [strlen, LENGTH] at h
  simp [List.drop_eq_nil_of_le h]

/- HOL4: Definition strcat_def:
  strcat s1 s2 = concat [s1; s2]
  (infix ^) -/
def strcat (s1 s2 : mlstring) : mlstring := concat [s1, s2]

/- HOL4: Theorem concat_cons:
   concat (h::t) = strcat h (concat t) -/
theorem _root_.Aux.PD_strcat_implode (a b : string) : strcat (implode a) (implode b) = implode (a ++ b) := by
  simp [strcat, concat, FLAT]

theorem concat_cons : ∀ (h : mlstring) (t : List mlstring), concat (h :: t) = strcat h (concat t) := by
  intro h t; cases h; simp [concat, strcat, FLAT]

/- HOL4: Theorem strcat_thm:
   strcat s1 s2 = implode (explode s1 ++ explode s2) -/
theorem strcat_thm : ∀ (s1 s2 : mlstring), strcat s1 s2 = implode (explode s1 ++ explode s2) := by
  intro s1 s2; cases s1; cases s2; rw [Aux.PD_strcat_implode, explode_implode, explode_implode]

/- HOL4: Theorem strcat_assoc[simp]:
   !s1 s2 s3.
    s1 ^ (s2 ^ s3) = s1 ^ s2 ^ s3 -/
theorem strcat_assoc :
    ∀ (s1 s2 s3 : mlstring), strcat s1 (strcat s2 s3) = strcat (strcat s1 s2) s3 := by
  intro s1 s2 s3; cases s1; cases s2; cases s3
  simp only [Aux.PD_strcat_implode, List.append_assoc]

/- HOL4: Theorem strcat_o:
  strcat x ∘ strcat y = strcat (x ^ y) -/
theorem strcat_o : ∀ (x y : mlstring), strcat x ∘ strcat y = strcat (strcat x y) := by
  intro x y; funext z; exact strcat_assoc x y z

/- HOL4: Theorem strcat_nil[simp]:
   (strcat «» s = s) ∧
   (strcat s «» = s) -/
theorem strcat_nil : ∀ (s : mlstring), strcat (implode []) s = s ∧ strcat s (implode []) = s := by
  intro s; cases s; simp [Aux.PD_strcat_implode]

/- HOL4: Theorem mlstring_common_prefix[simp]:
  ∀s t1 t2. s ^ t1 = s ^ t2 ⇔ t1 = t2 -/
theorem mlstring_common_prefix : ∀ (s t1 t2 : mlstring), strcat s t1 = strcat s t2 ↔ t1 = t2 := by
  intro s t1 t2; cases s; cases t1; cases t2; simp [Aux.PD_strcat_implode]

/- HOL4: Theorem mlstring_common_char_prefix[simp]:
  ∀c1 s1 s2 t2 t2. (strlit (c1 :: s1) ^ t1) = (strlit (c2 :: s2) ^ t2) ⇔
    c1 = c2 ∧ strlit s1 ^ t1 = strlit s2 ^ t2 -/
-- HOL4 binds `t2` twice: the first bound `t2` is shadowed and has the free type `'a`
-- (type_vars 'a in the export); `t1` and `c2` are free (universally quantified).
theorem mlstring_common_char_prefix {α : Type} :
    ∀ (t1 : mlstring) (c2 : char), ∀ (c1 : char) (s1 s2 : string) (_t2 : α) (t2 : mlstring),
      strcat (strlit (c1 :: s1)) t1 = strcat (strlit (c2 :: s2)) t2 ↔
        c1 = c2 ∧ strcat (strlit s1) t1 = strcat (strlit s2) t2 := by
  intro t1 c2 c1 s1 s2 _ t2; cases t1; cases t2; simp [Aux.PD_strcat_implode]

/- HOL4: Theorem mlstring_common_suffix[simp]:
  ∀s t1 t2. t1 ^ s = t2 ^ s ⇔ t1 = t2 -/
theorem mlstring_common_suffix : ∀ (s t1 t2 : mlstring), strcat t1 s = strcat t2 s ↔ t1 = t2 := by
  intro s t1 t2; cases s; cases t1; cases t2; simp [Aux.PD_strcat_implode]

/- HOL4: Theorem concat_append:
  concat (xs ++ ys) = concat xs ^ concat ys -/
theorem concat_append :
    ∀ (xs ys : List mlstring), concat (xs ++ ys) = strcat (concat xs) (concat ys) := by
  intro xs ys
  rw [concat_thm, concat_thm, concat_thm, Aux.PD_strcat_implode]
  simp [Aux.PD_FLAT_eq]

/- HOL4: Theorem implode_STRCAT:
   !l1 l2.
    implode(STRCAT l1 l2) = implode l1 ^ implode l2 -/
theorem implode_STRCAT :
    ∀ (l1 l2 : string), implode (STRCAT l1 l2) = strcat (implode l1) (implode l2) := by
  intro l1 l2; rw [Aux.PD_strcat_implode]

/- HOL4: Theorem explode_strcat[simp]:
   explode (strcat s1 s2) = explode s1 ++ explode s2 -/
theorem explode_strcat : ∀ (s1 s2 : mlstring), explode (strcat s1 s2) = explode s1 ++ explode s2 := by
  intro s1 s2; rw [strcat_thm, explode_implode]

/- HOL4: Theorem strlen_strcat[simp]:
   strlen (strcat s1 s2) = strlen s1 + strlen s2 -/
theorem strlen_strcat : ∀ (s1 s2 : mlstring), strlen (strcat s1 s2) = strlen s1 + strlen s2 := by
  intro s1 s2; cases s1; cases s2; simp [Aux.PD_strcat_implode, strlen]

/- HOL4: Definition concatWith_def:
  concatWith s l = concat (intersperse s l) -/
def concatWith (s : mlstring) (l : List mlstring) : mlstring := concat (mllist.intersperse s l)

/- HOL4: Definition chr_to_str_def:
  chr_to_str (c: char) = implode [c]
  (overloaded as toString) -/
def chr_to_str (c : char) : mlstring := implode [c]

/- HOL4: Theorem explode_toString[simp]:
   explode (toString c) = [c] -/
theorem explode_toString : ∀ (c : char), explode (chr_to_str c) = [c] := fun c => explode_implode [c]

/- HOL4: Theorem strlen_toString[simp]:
   strlen (toString c) = 1 -/
theorem strlen_toString : ∀ (c : char), strlen (chr_to_str c) = 1 := fun _ => rfl

/- HOL4: Definition translate_aux_def:
  (translate_aux f s n 0 = []) /\
  (translate_aux f s n (SUC len) = f (strsub s n)::translate_aux f s (n + 1) len) -/
def translate_aux {α : Type} (f : char → α) (s : mlstring) : Nat → Nat → List α
  | _, 0 => []
  | n, len + 1 => f (strsub s n) :: translate_aux f s (n + 1) len

/- HOL4: Definition translate_def:
  translate f s = implode (translate_aux f s 0 (strlen s)) -/
def translate (f : char → char) (s : mlstring) : mlstring := implode (translate_aux f s 0 (strlen s))

/- HOL4: Theorem translate_aux_thm[local]:
  !f s n len. (n + len = strlen s) ==> (translate_aux f s n len = MAP f (DROP n (explode s))) -/
-- HOL4's `translate_aux` (and this theorem) is polymorphic, `f : char -> 'a` (here `α`).
theorem translate_aux_thm {α : Type} :
    ∀ (f : char → α) (s : mlstring) (n len : Nat),
      n + len = strlen s → translate_aux f s n len = MAP f (DROP n (explode s)) := by
  intro f s n len
  induction len generalizing n with
  | zero =>
    intro h
    rw [Aux.PD_drop_explode_nil s n (by omega)]; rfl
  | succ len ih =>
    intro h
    simp only [translate_aux]
    rw [ih (n + 1) (by omega), Aux.PD_drop_explode s n (by omega)]
    rfl

/- HOL4: Theorem translate_thm:
   !f s. translate f s = implode (MAP f (explode s)) -/
theorem translate_thm : ∀ (f : char → char) (s : mlstring), translate f s = implode (MAP f (explode s)) := by
  intro f s
  unfold translate
  rw [translate_aux_thm f s 0 (strlen s) (by simp)]
  simp

/- HOL4: Definition splitl_aux_def:
  splitl_aux P s i =
    if i < strlen s ∧ P (strsub s i) then
        splitl_aux P s (i+1)
    else (extract s 0 (SOME i), extract s i NONE) -/
def splitl_aux (P : char → Prop) (s : mlstring) (i : Nat) : mlstring × mlstring :=
  if h : i < strlen s ∧ P (strsub s i) then splitl_aux P s (i + 1)
  else (extract s 0 (some i), extract s i none)
termination_by strlen s - i
decreasing_by omega

/- HOL4: Definition splitl_def:
  splitl P s = splitl_aux P s 0 -/
def splitl (P : char → Prop) (s : mlstring) : mlstring × mlstring := splitl_aux P s 0

/- HOL4: Theorem splitl_aux_SPLITP:
   ∀P s i.
    splitl_aux P s i =
    (implode o ((++)(TAKE i (explode s))) ## implode)
      (SPLITP ((~) o P) (DROP i (explode s))) -/
theorem splitl_aux_SPLITP :
    ∀ (P : char → Prop) (s : mlstring) (i : Nat),
      splitl_aux P s i =
        PAIR_MAP (implode ∘ APPEND (TAKE i (explode s))) implode
          (SPLITP (Not ∘ P) (DROP i (explode s))) := by
  intro P s
  cases s with | implode l =>
  suffices H : ∀ k i, l.length - i = k → splitl_aux P (implode l) i =
      PAIR_MAP (implode ∘ APPEND (TAKE i (explode (implode l)))) implode
        (SPLITP (Not ∘ P) (DROP i (explode (implode l)))) by
    intro i; exact H _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [splitl_aux, dif_neg (by simp [strlen, LENGTH]; omega)]
    have hle : l.length ≤ i := by omega
    simp only [Aux.PD_extract_eq, explode_implode, DROP, TAKE, List.drop_eq_nil_of_le hle,
      Aux.PD_SPLITP_nil, PAIR_MAP, Function.comp, APPEND, List.drop_zero,
      List.take_of_length_le hle, List.append_nil]
  | succ k ih =>
    intro i hk
    have hi : i < l.length := by omega
    rw [splitl_aux]
    simp only [explode_implode, DROP, TAKE]
    rw [List.drop_eq_getElem_cons hi, Aux.PD_SPLITP_cons]
    by_cases hp : P (l[i])
    · rw [dif_pos ⟨by simp [strlen]; omega, by simp only [strsub]; rw [Aux.PD_EL_eq i l hi]; exact hp⟩,
        if_neg (by simp [hp])]
      rw [ih (i + 1) (by omega)]
      simp only [explode_implode, DROP, TAKE, PAIR_MAP, Function.comp, APPEND]
      rw [List.take_succ_eq_append_getElem hi, List.append_assoc]
      rfl
    · rw [dif_neg (by simp only [strsub]; rw [Aux.PD_EL_eq i l hi]; intro h; exact hp h.2),
        if_pos (by simp [hp])]
      simp only [Aux.PD_extract_eq, PAIR_MAP, Function.comp, APPEND, List.drop_zero,
        List.append_nil]
      rw [List.drop_eq_getElem_cons hi]

/- HOL4: Theorem splitl_SPLITL:
   splitl P s = (implode ## implode) (SPLITL P (explode s)) -/
theorem splitl_SPLITL :
    ∀ (P : char → Prop) (s : mlstring), splitl P s = PAIR_MAP implode implode (SPLITL P (explode s)) := by
  intro P s
  unfold splitl
  rw [splitl_aux_SPLITP]
  simp [PAIR_MAP, SPLITL, Function.comp]
  exact ⟨rfl, rfl⟩

/- HOL4: Definition tokens_aux_def:
  (tokens_aux f s [] n 0 = []) /\
  (tokens_aux f s (h::t) n 0 = [implode (REVERSE (h::t))]) /\
  (tokens_aux f s [] n (SUC len) =
    if f (strsub s n)
      then tokens_aux f s [] (n + 1) len
    else tokens_aux f s [strsub s n] (n + 1) len) /\
  (tokens_aux f s (h::t) n (SUC len) =
    if f (strsub s n)
      then (implode (REVERSE (h::t)))::(tokens_aux f s [] (n + 1) len)
    else tokens_aux f s (strsub s n::(h::t)) (n + 1) len) -/
def tokens_aux (f : char → Prop) (s : mlstring) : List char → Nat → Nat → List mlstring
  | [], _, 0 => []
  | h :: t, _, 0 => [implode (REVERSE (h :: t))]
  | [], n, len + 1 =>
    if f (strsub s n) then tokens_aux f s [] (n + 1) len else tokens_aux f s [strsub s n] (n + 1) len
  | h :: t, n, len + 1 =>
    if f (strsub s n) then implode (REVERSE (h :: t)) :: tokens_aux f s [] (n + 1) len
    else tokens_aux f s (strsub s n :: h :: t) (n + 1) len

/- HOL4: Definition tokens_def:
 tokens f s = tokens_aux f s [] 0 (strlen s) -/
def tokens (f : char → Prop) (s : mlstring) : List mlstring := tokens_aux f s [] 0 (strlen s)

/- HOL4: Theorem tokens_aux_filter[local]:
  !f s ss n len. (n + len = strlen s) ==> (concat (tokens_aux f s ss n len) =
      implode (REVERSE ss++FILTER ($~ o f) (DROP n (explode s)))) -/
theorem tokens_aux_filter :
    ∀ (f : char → Prop) (s : mlstring) (ss : List char) (n len : Nat),
      n + len = strlen s →
        concat (tokens_aux f s ss n len) = implode (REVERSE ss ++ FILTER (Not ∘ f) (DROP n (explode s))) := by
  intro f s ss n len
  induction len generalizing ss n with
  | zero =>
    intro h
    rw [Aux.PD_drop_explode_nil s n (by omega)]
    cases ss <;> simp [tokens_aux, FILTER, concat_thm, explode_implode, FLAT]
  | succ len ih =>
    intro h
    rw [Aux.PD_drop_explode s n (by omega), Aux.PD_FILTER_cons]
    cases ss with
    | nil =>
      simp only [tokens_aux]
      by_cases hf : f (strsub s n)
      · rw [if_pos hf, ih [] (n + 1) (by omega), if_neg (show ¬ (Not ∘ f) (strsub s n) from fun h => h hf)]
      · rw [if_neg hf, ih _ (n + 1) (by omega), if_pos (show (Not ∘ f) (strsub s n) from hf)]
        simp
    | cons hd tl =>
      simp only [tokens_aux]
      by_cases hf : f (strsub s n)
      · rw [if_pos hf, concat_cons, ih [] (n + 1) (by omega),
          if_neg (show ¬ (Not ∘ f) (strsub s n) from fun h => h hf), Aux.PD_strcat_implode]
        simp
      · rw [if_neg hf, ih _ (n + 1) (by omega), if_pos (show (Not ∘ f) (strsub s n) from hf)]
        simp

/- HOL4: Theorem tokens_filter:
   !f s. concat (tokens f s) = implode (FILTER ($~ o f) (explode s)) -/
theorem tokens_filter :
    ∀ (f : char → Prop) (s : mlstring), concat (tokens f s) = implode (FILTER (Not ∘ f) (explode s)) := by
  intro f s
  unfold tokens
  rw [tokens_aux_filter f s [] 0 (strlen s) (by simp)]
  simp

/- HOL4: Theorem TOKENS_eq_tokens_aux:
   !P ls ss n len. (n + len = LENGTH (explode ls)) ==>
      (MAP explode (tokens_aux P ls ss n len) = case ss of
        | (h::t) => if (len <> 0) /\ ($~ (P (EL n (explode ls)))) then
          (REVERSE (h::t) ++ HD (TOKENS P (DROP n (explode ls))))::TL (TOKENS P (DROP n (explode ls)))
           else if (len <> 0) then
              REVERSE (h::t)::(TOKENS P (DROP n (explode ls)))
           else [REVERSE(h::t)]
        | [] => (TOKENS P (DROP n (explode ls)))) -/
theorem TOKENS_eq_tokens_aux :
    ∀ (P : char → Prop) (ls : mlstring) (ss : List char) (n len : Nat),
      n + len = LENGTH (explode ls) →
        MAP explode (tokens_aux P ls ss n len) =
          match ss with
          | h :: t =>
            if len ≠ 0 ∧ ¬ P (EL n (explode ls)) then
              (REVERSE (h :: t) ++ HD (TOKENS P (DROP n (explode ls)))) :: TL (TOKENS P (DROP n (explode ls)))
            else if len ≠ 0 then REVERSE (h :: t) :: TOKENS P (DROP n (explode ls))
            else [REVERSE (h :: t)]
          | [] => TOKENS P (DROP n (explode ls)) := by
  intro P ls ss n len
  induction len generalizing ss n with
  | zero =>
    intro h
    rw [LENGTH_explode] at h
    rw [Aux.PD_drop_explode_nil ls n (by omega)]
    cases ss <;> simp [tokens_aux, Aux.PD_TOKENS_nil, explode_implode]
  | succ len ih =>
    intro h
    rw [LENGTH_explode] at h
    have hlt : n < strlen ls := by omega
    rw [Aux.PD_EL_explode, Aux.PD_drop_explode ls n hlt]
    have h0 : len = 0 → DROP (n + 1) (explode ls) = [] := fun hl =>
      Aux.PD_drop_explode_nil ls (n + 1) (by omega)
    have h1 : len ≠ 0 → ∃ r', DROP (n + 1) (explode ls) = EL (n + 1) (explode ls) :: r' := fun hl =>
      ⟨_, by rw [Aux.PD_EL_explode]; exact Aux.PD_drop_explode ls (n + 1) (by omega)⟩
    have ihs := fun ss => ih ss (n + 1) (by rw [LENGTH_explode]; omega)
    cases ss with
    | nil =>
      simp only [tokens_aux]
      by_cases hc : P (strsub ls n)
      · rw [if_pos hc, ihs [], Aux.PD_TOKENS_cons_pos _ _ _ hc]
      · rw [if_neg hc, ihs [strsub ls n], Aux.PD_TOKENS_cons_neg _ _ _ hc]
        have := Aux.PD_TOKENS_K P [strsub ls n] _ len _ h0 h1
        simpa using this
    | cons hd tl =>
      simp only [tokens_aux]
      by_cases hc : P (strsub ls n)
      · rw [if_pos hc]
        simp only [MAP] at ihs
        simp only [MAP, List.map_cons, explode_implode]
        rw [ihs [], Aux.PD_TOKENS_cons_pos _ _ _ hc]
        simp [hc]
      · rw [if_neg hc, ihs _, Aux.PD_TOKENS_cons_neg _ _ _ hc]
        have := Aux.PD_TOKENS_K P (REVERSE (strsub ls n :: hd :: tl)) _ len _ h0 h1
        simp only [] at this ⊢
        rw [this]
        simp [hc, HD, TL]

/- HOL4: Theorem TOKENS_eq_tokens:
   !P ls.(MAP explode (tokens P ls) = TOKENS P (explode ls)) -/
theorem TOKENS_eq_tokens :
    ∀ (P : char → Prop) (ls : mlstring), MAP explode (tokens P ls) = TOKENS P (explode ls) := by
  intro P ls
  unfold tokens
  rw [TOKENS_eq_tokens_aux P ls [] 0 (strlen ls) (by rw [LENGTH_explode]; simp)]
  simp

/- HOL4: Theorem TOKENS_eq_tokens_sym (derived theorem; saved statement):
  tokens P ls = MAP implode (TOKENS P (explode ls)) -/
theorem TOKENS_eq_tokens_sym :
    ∀ (P : char → Prop) (ls : mlstring), tokens P ls = MAP implode (TOKENS P (explode ls)) := by
  intro P ls
  rw [← TOKENS_eq_tokens]
  have : implode ∘ explode = id := funext implode_explode
  simp only [MAP, List.map_map, this, List.map_id]

/- HOL4: Theorem tokens_append:
   !P s1 x s2.
    P x ==>
      (tokens P (strcat (strcat s1 (toString x)) s2) = tokens P s1 ++ tokens P s2) -/
theorem tokens_append :
    ∀ (P : char → Prop) (s1 : mlstring) (x : char) (s2 : mlstring),
      P x → tokens P (strcat (strcat s1 (chr_to_str x)) s2) = tokens P s1 ++ tokens P s2 := by
  intro P s1 x s2 hx
  rw [TOKENS_eq_tokens_sym, TOKENS_eq_tokens_sym, TOKENS_eq_tokens_sym,
    explode_strcat, explode_strcat, explode_toString,
    Aux.PD_TOKENS_append P x hx _ _ _ (Nat.le_refl _)]
  simp [MAP]

/- HOL4: Definition tokens_alt_aux_def:
  (tokens_alt_aux f s i j n =
  if j < n then
    (if f (strsub s j)
    then
      (if i = j then tokens_alt_aux f s (i+1) (j+1) n
      else
        substring s i (j-i)::
        (tokens_alt_aux f s (j+1) (j+1) n))
    else
      tokens_alt_aux f s i (j+1) n)
  else
    if i = j then []
    else [substring s i (j-i)]) -/
def tokens_alt_aux (f : char → Prop) (s : mlstring) (i j n : Nat) : List mlstring :=
  if h : j < n then
    (if f (strsub s j) then
      (if i = j then tokens_alt_aux f s (i + 1) (j + 1) n
       else substring s i (j - i) :: tokens_alt_aux f s (j + 1) (j + 1) n)
     else tokens_alt_aux f s i (j + 1) n)
  else if i = j then [] else [substring s i (j - i)]
termination_by n - j
decreasing_by all_goals omega

/- HOL4: Theorem substring_1_strsub:
  i < strlen s ⇒
  substring s i 1 = toString (strsub s i) -/
theorem substring_1_strsub :
    ∀ (i : Nat) (s : mlstring), i < strlen s → substring s i 1 = chr_to_str (strsub s i) := by
  intro i s h; cases s with | implode l =>
  simp only [strlen, LENGTH] at h
  rw [Aux.PD_substring_eq, List.drop_eq_getElem_cons h]
  simp only [List.take_succ_cons, List.take_zero, chr_to_str, strsub]
  rw [Aux.PD_EL_eq i l h]

/- HOL4: Theorem substring_0[simp]:
  substring s i 0 = «» -/
theorem substring_0 : ∀ (s : mlstring) (i : Nat), substring s i 0 = implode [] := by
  intro s i; cases s; rw [Aux.PD_substring_eq]; simp

/- HOL4: Theorem substring_add:
  i + x + y ≤ strlen s ⇒
  substring s i (x + y) =
  substring s i x ^ substring s (i + x) y -/
theorem substring_add :
    ∀ (i x y : Nat) (s : mlstring),
      i + x + y ≤ strlen s → substring s i (x + y) = strcat (substring s i x) (substring s (i + x) y) := by
  intro i x y s _; cases s with | implode l =>
  rw [Aux.PD_substring_eq, Aux.PD_substring_eq, Aux.PD_substring_eq, Aux.PD_strcat_implode,
    List.take_add, List.drop_drop]

theorem _root_.Aux.PD_acc_step (s : mlstring) (i j : Nat) (hij : i ≤ j) (hj : j < strlen s) :
    strsub s j :: REVERSE (explode (substring s i (j - i))) =
      REVERSE (explode (substring s i (j + 1 - i))) := by
  rw [show j + 1 - i = (j - i) + 1 by omega, substring_add i (j - i) 1 s (by omega),
    show i + (j - i) = j by omega, substring_1_strsub j s hj, explode_strcat, explode_toString]
  simp

/- HOL4: Theorem tokens_alt_tokens_alt_aux:
  ∀f s acc j l i.
  i ≤ j ∧ j ≤ strlen s ∧
  strlen s - j = l ∧
  acc = REVERSE (explode (substring s i (j - i))) ⇒
  tokens_aux f s acc j l =
  tokens_alt_aux f s i j (strlen s) -/
theorem tokens_alt_tokens_alt_aux :
    ∀ (f : char → Prop) (s : mlstring) (acc : List char) (j l i : Nat),
      i ≤ j ∧ j ≤ strlen s ∧ strlen s - j = l ∧ acc = REVERSE (explode (substring s i (j - i))) →
        tokens_aux f s acc j l = tokens_alt_aux f s i j (strlen s) := by
  intro f s acc j l
  induction l generalizing acc j with
  | zero =>
    intro i ⟨hij, hj, hl, hacc⟩
    rw [tokens_alt_aux, dif_neg (by omega)]
    by_cases hij2 : i = j
    · subst hij2
      rw [if_pos rfl, hacc, Nat.sub_self, substring_0, explode_implode]
      rfl
    · rw [if_neg hij2]
      have hne : acc ≠ [] := by
        rw [hacc]
        cases s with | implode L =>
        simp only [Aux.PD_substring_eq, explode_implode, strlen, LENGTH] at *
        simp; omega
      obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
      subst hat
      simp only [tokens_aux]
      rw [hacc]; simp [implode_explode]
  | succ l ih =>
    intro i ⟨hij, hj, hl, hacc⟩
    have hjlt : j < strlen s := by omega
    rw [tokens_alt_aux, dif_pos hjlt]
    by_cases hij2 : i = j
    · subst hij2
      have hacc' : acc = [] := by rw [hacc, Nat.sub_self, substring_0, explode_implode]; rfl
      subst hacc'
      simp only [tokens_aux]
      by_cases hf : f (strsub s i)
      · rw [if_pos hf, if_pos hf]
        simp only [ite_true]
        exact ih [] (i + 1) (i + 1)
          ⟨Nat.le_refl _, by omega, by omega, by rw [Nat.sub_self, substring_0, explode_implode]; rfl⟩
      · rw [if_neg hf, if_neg hf]
        exact ih _ (i + 1) i ⟨by omega, by omega, by omega, by
          rw [← Aux.PD_acc_step s i i (Nat.le_refl _) hjlt, Nat.sub_self, substring_0, explode_implode]
          rfl⟩
    · cases acc with
      | nil =>
        exfalso
        cases s with | implode L =>
        simp only [Aux.PD_substring_eq, explode_implode, strlen, LENGTH] at *
        have := congrArg List.length hacc
        simp at this; omega
      | cons a t =>
        simp only [tokens_aux]
        by_cases hf : f (strsub s j)
        · rw [if_pos hf, if_pos hf, if_neg hij2]
          congr 1
          · rw [hacc]; simp [implode_explode]
          · exact ih [] (j + 1) (j + 1)
              ⟨Nat.le_refl _, by omega, by omega, by rw [Nat.sub_self, substring_0, explode_implode]; rfl⟩
        · rw [if_neg hf, if_neg hf]
          exact ih _ (j + 1) i ⟨by omega, by omega, by omega, by
            rw [← Aux.PD_acc_step s i j hij hjlt, hacc]⟩

/- HOL4: Theorem tokens_alt:
  tokens f s =
  tokens_alt_aux f s 0 0 (strlen s) -/
theorem tokens_alt : ∀ (f : char → Prop) (s : mlstring), tokens f s = tokens_alt_aux f s 0 0 (strlen s) := by
  intro f s
  unfold tokens
  exact tokens_alt_tokens_alt_aux f s [] 0 (strlen s) 0
    ⟨Nat.le_refl _, Nat.zero_le _, by omega, by rw [Nat.sub_self, substring_0, explode_implode]; rfl⟩

/- HOL4: Definition fields_aux_def:
  (fields_aux f s ss n 0 = [implode (REVERSE ss)]) /\
  (fields_aux f s ss n (SUC len) =
    if f (strsub s n)
      then implode (REVERSE ss)::(fields_aux f s [] (n + 1) len)
    else fields_aux f s (strsub s n::ss) (n + 1) len) -/
def fields_aux (f : char → Prop) (s : mlstring) : List char → Nat → Nat → List mlstring
  | ss, _, 0 => [implode (REVERSE ss)]
  | ss, n, len + 1 =>
    if f (strsub s n) then implode (REVERSE ss) :: fields_aux f s [] (n + 1) len
    else fields_aux f s (strsub s n :: ss) (n + 1) len

/- HOL4: Definition fields_def:
  fields f s = fields_aux f s [] 0 (strlen s) -/
def fields (f : char → Prop) (s : mlstring) : List mlstring := fields_aux f s [] 0 (strlen s)

/- HOL4: Theorem fields_aux_filter[local]:
  !f s ss n len. (n + len = strlen s) ==> (concat (fields_aux f s ss n len) =
      implode (REVERSE ss++FILTER ($~ o f) (DROP n (explode s)))) -/
theorem fields_aux_filter :
    ∀ (f : char → Prop) (s : mlstring) (ss : List char) (n len : Nat),
      n + len = strlen s →
        concat (fields_aux f s ss n len) = implode (REVERSE ss ++ FILTER (Not ∘ f) (DROP n (explode s))) := by
  intro f s ss n len
  induction len generalizing ss n with
  | zero =>
    intro h
    rw [Aux.PD_drop_explode_nil s n (by omega)]
    simp [fields_aux, FILTER, concat_thm, explode_implode, FLAT]
  | succ len ih =>
    intro h
    rw [Aux.PD_drop_explode s n (by omega), Aux.PD_FILTER_cons]
    simp only [fields_aux]
    by_cases hf : f (strsub s n)
    · rw [if_pos hf, concat_cons, ih [] (n + 1) (by omega),
        if_neg (show ¬ (Not ∘ f) (strsub s n) from fun h => h hf), Aux.PD_strcat_implode]
      simp
    · rw [if_neg hf, ih _ (n + 1) (by omega), if_pos (show (Not ∘ f) (strsub s n) from hf)]
      simp

/- HOL4: Theorem fields_filter:
   !f s. concat (fields f s) = implode (FILTER ($~ o f) (explode s)) -/
theorem fields_filter :
    ∀ (f : char → Prop) (s : mlstring), concat (fields f s) = implode (FILTER (Not ∘ f) (explode s)) := by
  intro f s
  unfold fields
  rw [fields_aux_filter f s [] 0 (strlen s) (by simp)]
  simp

/- HOL4: Theorem fields_aux_length[local]:
  !f s ss n len. (n + len = strlen s) ==>
    (LENGTH (fields_aux f s ss n len) = LENGTH (FILTER f (DROP n (explode s))) + 1) -/
theorem fields_aux_length :
    ∀ (f : char → Prop) (s : mlstring) (ss : List char) (n len : Nat),
      n + len = strlen s →
        LENGTH (fields_aux f s ss n len) = LENGTH (FILTER f (DROP n (explode s))) + 1 := by
  intro f s ss n len
  induction len generalizing ss n with
  | zero =>
    intro h
    rw [Aux.PD_drop_explode_nil s n (by omega)]
    simp [fields_aux, FILTER]
  | succ len ih =>
    intro h
    rw [Aux.PD_drop_explode s n (by omega), Aux.PD_FILTER_cons]
    simp only [fields_aux]
    by_cases hf : f (strsub s n)
    · rw [if_pos hf, if_pos hf]
      have := ih [] (n + 1) (by omega)
      simp only [LENGTH, List.length_cons] at this ⊢
      omega
    · rw [if_neg hf, if_neg hf, ih _ (n + 1) (by omega)]

/- HOL4: Theorem fields_length:
   !f s. LENGTH (fields f s) = (LENGTH (FILTER f (explode s)) + 1) -/
theorem fields_length :
    ∀ (f : char → Prop) (s : mlstring), LENGTH (fields f s) = LENGTH (FILTER f (explode s)) + 1 := by
  intro f s
  unfold fields
  rw [fields_aux_length f s [] 0 (strlen s) (by simp)]
  simp

/- HOL4: Definition fields_alt_aux_def:
  (fields_alt_aux f s i j n =
  if j < n then
    (if f (strsub s j)
    then
        substring s i (j-i)::
        (fields_alt_aux f s (j+1) (j+1) n)
    else
      fields_alt_aux f s i (j+1) n)
  else
    [substring s i (j-i)]) -/
def fields_alt_aux (f : char → Prop) (s : mlstring) (i j n : Nat) : List mlstring :=
  if h : j < n then
    (if f (strsub s j) then substring s i (j - i) :: fields_alt_aux f s (j + 1) (j + 1) n
     else fields_alt_aux f s i (j + 1) n)
  else [substring s i (j - i)]
termination_by n - j
decreasing_by all_goals omega

/- HOL4: Theorem fields_alt_fields_alt_aux:
  ∀l acc j i.
  i ≤ j ∧ j ≤ strlen s ∧
  strlen s - j = l ∧
  acc = REVERSE (explode (substring s i (j - i))) ⇒
  fields_aux f s acc j l =
  fields_alt_aux f s i j (strlen s) -/
theorem fields_alt_fields_alt_aux :
    ∀ (s : mlstring) (f : char → Prop), ∀ (l : Nat) (acc : List char) (j i : Nat),
      i ≤ j ∧ j ≤ strlen s ∧ strlen s - j = l ∧ acc = REVERSE (explode (substring s i (j - i))) →
        fields_aux f s acc j l = fields_alt_aux f s i j (strlen s) := by
  intro s f l
  induction l with
  | zero =>
    intro acc j i ⟨hij, hj, hl, hacc⟩
    rw [fields_alt_aux, dif_neg (by omega)]
    simp only [fields_aux]
    rw [hacc]; simp [implode_explode]
  | succ l ih =>
    intro acc j i ⟨hij, hj, hl, hacc⟩
    have hjlt : j < strlen s := by omega
    rw [fields_alt_aux, dif_pos hjlt]
    simp only [fields_aux]
    by_cases hf : f (strsub s j)
    · rw [if_pos hf, if_pos hf]
      congr 1
      · rw [hacc]; simp [implode_explode]
      · exact ih [] (j + 1) (j + 1)
          ⟨Nat.le_refl _, by omega, by omega, by rw [Nat.sub_self, substring_0, explode_implode]; rfl⟩
    · rw [if_neg hf, if_neg hf]
      exact ih _ (j + 1) i ⟨by omega, by omega, by omega, by
        rw [← Aux.PD_acc_step s i j hij hjlt, hacc]⟩

/- HOL4: Theorem fields_alt:
  fields f s =
  fields_alt_aux f s 0 0 (strlen s) -/
theorem fields_alt : ∀ (f : char → Prop) (s : mlstring), fields f s = fields_alt_aux f s 0 0 (strlen s) := by
  intro f s
  unfold fields
  exact fields_alt_fields_alt_aux s f (strlen s) [] 0 0
    ⟨Nat.le_refl _, Nat.zero_le _, by omega, by rw [Nat.sub_self, substring_0, explode_implode]; rfl⟩

/- HOL4: Definition scan_eq_def:
  scan_eq start end c s =
    if end ≤ start then end
    else start +
      LENGTH (FST (SPLITP (\x. x = c) (DROP start (TAKE end (explode s))))) -/
def scan_eq (start «end» : Nat) (c : char) (s : mlstring) : Nat :=
  if «end» ≤ start then «end»
  else start + LENGTH (SPLITP (fun x => x = c) (DROP start (TAKE «end» (explode s)))).1

/- HOL4: Definition scan_neq_def:
  scan_neq start end c s =
    if end ≤ start then end
    else start +
      LENGTH (FST (SPLITP (\x. x ≠ c) (DROP start (TAKE end (explode s))))) -/
def scan_neq (start «end» : Nat) (c : char) (s : mlstring) : Nat :=
  if «end» ≤ start then «end»
  else start + LENGTH (SPLITP (fun x => x ≠ c) (DROP start (TAKE «end» (explode s)))).1

/- HOL4: Definition str_findi_def:
  str_findi P i s = if i < strlen s
    then if P (strsub s i) then SOME i else str_findi P (i + 1) s
    else NONE -/
def str_findi (P : char → Prop) (i : Nat) (s : mlstring) : Option Nat :=
  if h : i < strlen s then (if P (strsub s i) then some i else str_findi P (i + 1) s) else none
termination_by strlen s - i
decreasing_by omega

/- HOL4: Theorem str_findi_range:
  !P i s. str_findi P i s = SOME j ==> i <= j /\ j < strlen s -/
theorem str_findi_range :
    ∀ (j : Nat), ∀ (P : char → Prop) (i : Nat) (s : mlstring),
      str_findi P i s = some j → i ≤ j ∧ j < strlen s := by
  intro j P i s
  suffices H : ∀ k i, strlen s - i ≤ k → str_findi P i s = some j → i ≤ j ∧ j < strlen s from
    H _ i (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [str_findi, dif_neg (by omega)] at h
    cases h
  | succ k ih =>
    intro i hk h
    rw [str_findi] at h
    by_cases hi : i < strlen s
    · rw [dif_pos hi] at h
      by_cases hp : P (strsub s i)
      · rw [if_pos hp] at h
        cases h
        exact ⟨Nat.le_refl _, hi⟩
      · rw [if_neg hp] at h
        have := ih (i + 1) (by omega) h
        omega
    · rw [dif_neg hi] at h
      cases h

/- HOL4: Theorem OLEAST_LE_STEP:
  (OLEAST j. i <= j /\ P j) = (if P i then SOME i
    else (OLEAST j. i + 1 <= j /\ P j)) -/
theorem OLEAST_LE_STEP :
    ∀ (i : Nat) (P : Nat → Prop),
      OLEAST (fun j => i ≤ j ∧ P j) = if P i then some i else OLEAST (fun j => i + 1 ≤ j ∧ P j) := by
  intro i P
  by_cases hp : P i
  · rw [if_pos hp]
    unfold OLEAST
    rw [if_pos ⟨i, Nat.le_refl _, hp⟩]
    congr 1
    exact Aux.PD_LEAST_eq _ i ⟨Nat.le_refl _, hp⟩ (fun m hm h => by have := h.1; omega)
  · rw [if_neg hp]
    have : (fun j => i ≤ j ∧ P j) = (fun j => i + 1 ≤ j ∧ P j) := by
      funext j; apply propext; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · omega
        · subst h; exact absurd h2 hp
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this]

/- HOL4: Theorem str_findi_OLEAST:
  !P i s. str_findi P i s = (OLEAST j. i <= j /\ j < strlen s /\ P (strsub s j)) -/
theorem str_findi_OLEAST :
    ∀ (P : char → Prop) (i : Nat) (s : mlstring),
      str_findi P i s = OLEAST (fun j => i ≤ j ∧ j < strlen s ∧ P (strsub s j)) := by
  intro P i s
  suffices H : ∀ k i, strlen s - i ≤ k →
      str_findi P i s = OLEAST (fun j => i ≤ j ∧ j < strlen s ∧ P (strsub s j)) from
    H _ i (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [str_findi, dif_neg (by omega)]
    unfold OLEAST
    rw [if_neg]
    rintro ⟨n, h1, h2, _⟩; omega
  | succ k ih =>
    intro i hk
    rw [str_findi, OLEAST_LE_STEP i (fun j => j < strlen s ∧ P (strsub s j))]
    by_cases hi : i < strlen s
    · rw [dif_pos hi]
      by_cases hp : P (strsub s i)
      · rw [if_pos hp, if_pos ⟨hi, hp⟩]
      · rw [if_neg hp, if_neg (fun h => hp h.2), ih (i + 1) (by omega)]
    · rw [dif_neg hi, if_neg (fun h => hi h.1)]
      unfold OLEAST
      rw [if_neg]
      rintro ⟨n, h1, h2, _⟩; omega

/- HOL4: Definition contains_def:
  contains s c = IS_SOME (str_findi (λx. x = c) 0 s) -/
def contains (s : mlstring) (c : char) : Prop := IS_SOME (str_findi (fun x => x = c) 0 s)

/- HOL4: Theorem contains_thm:
  contains s c ⇔ MEM c (explode s) -/
theorem contains_thm : ∀ (s : mlstring) (c : char), contains s c ↔ MEM c (explode s) := by
  intro s c
  unfold contains
  rw [str_findi_OLEAST]
  unfold OLEAST
  cases s with | implode l =>
  simp only [explode_implode, strlen, LENGTH, strsub, MEM]
  constructor
  · intro h
    by_cases hex : ∃ n, 0 ≤ n ∧ n < l.length ∧ EL n l = c
    · obtain ⟨n, _, hn, he⟩ := hex
      rw [Aux.PD_EL_eq n l hn] at he
      rw [← he]; exact List.getElem_mem hn
    · rw [if_neg hex] at h; simp [IS_SOME] at h
  · intro h
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 h
    rw [if_pos ⟨n, Nat.zero_le _, hn, by rw [Aux.PD_EL_eq n l hn, he]⟩]
    trivial

/- HOL4: Definition isStringThere_aux_def:
  (isStringThere_aux s1 s2 s1i s2i 0 = T) /\
  (isStringThere_aux s1 s2 s1i s2i (SUC len) =
    if strsub s1 s1i = strsub s2 s2i
      then isStringThere_aux s1 s2 (s1i + 1) (s2i + 1) len
    else F) -/
def isStringThere_aux (s1 s2 : mlstring) : Nat → Nat → Nat → Prop
  | _, _, 0 => True
  | s1i, s2i, len + 1 =>
    if strsub s1 s1i = strsub s2 s2i then isStringThere_aux s1 s2 (s1i + 1) (s2i + 1) len else False

/- HOL4: Definition isPrefix_def:
  isPrefix s1 s2 =
    if strlen s1 <= strlen s2
      then isStringThere_aux s1 s2 0 0 (strlen s1)
    else F -/
def isPrefix (s1 s2 : mlstring) : Prop :=
  if strlen s1 ≤ strlen s2 then isStringThere_aux s1 s2 0 0 (strlen s1) else False

/- HOL4: Theorem exists_mlstring:
  (∃x:mlstring. P x) ⇔ (∃s. P (strlit s)) -/
theorem exists_mlstring : ∀ (P : mlstring → Prop), (∃ x : mlstring, P x) ↔ ∃ s, P (strlit s) := by
  intro P
  constructor
  · rintro ⟨x, hx⟩; cases x with | implode l => exact ⟨l, hx⟩
  · rintro ⟨s, hs⟩; exact ⟨_, hs⟩

theorem _root_.Aux.PD_EL_append_length {α : Type} [Nonempty α] (y : α) (ys : List α) :
    ∀ xs : List α, EL xs.length (xs ++ y :: ys) = y
  | [] => rfl
  | _ :: xs => by
    show EL xs.length (xs ++ y :: ys) = y
    exact Aux.PD_EL_append_length y ys xs

/- HOL4: Theorem isprefix_thm_aux[local]:
  ∀ys xs zs.
    LENGTH ys ≤ LENGTH zs ⇒
    (isStringThere_aux (strlit (xs ++ ys)) (strlit (xs ++ zs))
       (LENGTH xs) (LENGTH xs) (LENGTH ys) ⇔
       ys ≼ zs) -/
theorem isprefix_thm_aux :
    ∀ (ys xs zs : string),
      LENGTH ys ≤ LENGTH zs →
        (isStringThere_aux (strlit (xs ++ ys)) (strlit (xs ++ zs)) (LENGTH xs) (LENGTH xs) (LENGTH ys) ↔
          isPREFIX ys zs) := by
  intro ys
  induction ys with
  | nil => intro xs zs _; simp [isStringThere_aux, isPREFIX]
  | cons y ys ih =>
    intro xs zs h
    cases zs with
    | nil => simp [LENGTH] at h
    | cons z zs =>
      simp only [LENGTH, List.length_cons] at h ⊢
      simp only [isStringThere_aux, strsub, strlit, isPREFIX, Aux.PD_EL_append_length]
      by_cases hyz : y = z
      · subst hyz
        rw [if_pos rfl]
        have := ih (xs ++ [y]) zs (by simp [LENGTH]; omega)
        simp only [List.append_assoc, List.singleton_append, LENGTH, List.length_append,
          List.length_singleton] at this
        rw [this]; simp
      · rw [if_neg hyz]; simp [hyz]

/- HOL4: Theorem isprefix_thm:
  isPrefix s₁ s₂ ⇔ explode s₁ ≼ explode s₂ -/
theorem isprefix_thm : ∀ (s₁ s₂ : mlstring), isPrefix s₁ s₂ ↔ isPREFIX (explode s₁) (explode s₂) := by
  intro s1 s2
  cases s1 with | implode l1 => cases s2 with | implode l2 =>
  unfold isPrefix
  simp only [strlen, explode_implode, LENGTH]
  by_cases h : l1.length ≤ l2.length
  · rw [if_pos h]
    have := isprefix_thm_aux l1 [] l2 h
    simpa using this
  · rw [if_neg h]
    simp only [false_iff]
    intro hp
    rw [Aux.PD_isPREFIX_iff] at hp
    exact h hp.length_le

/- HOL4: Theorem isprefix_strcat:
  ∀s₁ s₂. isPrefix s₁ s₂ = ∃s₃. s₂ = s₁ ^ s₃ -/
theorem isprefix_strcat : ∀ (s₁ s₂ : mlstring), isPrefix s₁ s₂ ↔ ∃ s₃, s₂ = strcat s₁ s₃ := by
  intro s1 s2
  rw [isprefix_thm, Aux.PD_isPREFIX_iff]
  cases s1 with | implode l1 => cases s2 with | implode l2 =>
  simp only [explode_implode]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨implode t, by rw [Aux.PD_strcat_implode]⟩
  · rintro ⟨s3, h⟩
    cases s3 with | implode t =>
    rw [Aux.PD_strcat_implode] at h
    injection h with h
    exact ⟨t, h.symm⟩

/- HOL4: Definition isSuffix_def:
  isSuffix s1 s2 =
    if strlen s1 <= strlen s2
      then isStringThere_aux s1 s2 0 (strlen s2 - strlen s1) (strlen s1)
    else F -/
def isSuffix (s1 s2 : mlstring) : Prop :=
  if strlen s1 ≤ strlen s2 then isStringThere_aux s1 s2 0 (strlen s2 - strlen s1) (strlen s1) else False

/- HOL4: Definition isSubstring_aux_def:
  (isSubstring_aux s1 s2 lens1 n 0 = F) /\
  (isSubstring_aux s1 s2 lens1 n (SUC len) =
    if (isStringThere_aux s1 s2 0 n lens1)
      then T
    else isSubstring_aux s1 s2 lens1 (n + 1) len) -/
def isSubstring_aux (s1 s2 : mlstring) (lens1 : Nat) : Nat → Nat → Prop
  | _, 0 => False
  | n, len + 1 => if isStringThere_aux s1 s2 0 n lens1 then True else isSubstring_aux s1 s2 lens1 (n + 1) len

/- HOL4: Definition isSubstring_def:
  isSubstring s1 s2 =
  if strlen s1 <= strlen s2
    then isSubstring_aux s1 s2 (strlen s1) 0 ((strlen s2) - (strlen s1) + 1)
  else F -/
def isSubstring (s1 s2 : mlstring) : Prop :=
  if strlen s1 ≤ strlen s2 then isSubstring_aux s1 s2 (strlen s1) 0 (strlen s2 - strlen s1 + 1) else False

/- HOL4: Theorem isStringThere_SEG:
   ∀i1 i2.
     i1 + n ≤ LENGTH s1 ∧ i2 + n ≤ LENGTH s2 ⇒
     (isStringThere_aux (strlit s1) (strlit s2) i1 i2 n <=>
       (SEG n i1 s1 = SEG n i2 s2)) -/
theorem isStringThere_SEG :
    ∀ (n : Nat) (s1 s2 : string), ∀ (i1 i2 : Nat),
      i1 + n ≤ LENGTH s1 ∧ i2 + n ≤ LENGTH s2 →
        (isStringThere_aux (strlit s1) (strlit s2) i1 i2 n ↔ SEG n i1 s1 = SEG n i2 s2) := by
  intro n s1 s2
  induction n with
  | zero => intro i1 i2 _; simp [isStringThere_aux, SEG]
  | succ n ih =>
    intro i1 i2 ⟨h1, h2⟩
    simp only [LENGTH] at h1 h2
    have ih' := ih (i1 + 1) (i2 + 1) ⟨by simp only [LENGTH]; omega, by simp only [LENGTH]; omega⟩
    rw [Aux.PD_SEG_eq _ _ _ (by omega), Aux.PD_SEG_eq _ _ _ (by omega)] at ih'
    rw [Aux.PD_SEG_eq _ _ _ h1, Aux.PD_SEG_eq _ _ _ h2]
    simp only [isStringThere_aux, strsub, strlit]
    rw [Aux.PD_EL_eq _ _ (by omega), Aux.PD_EL_eq _ _ (by omega),
      List.drop_eq_getElem_cons (show i1 < s1.length by omega),
      List.drop_eq_getElem_cons (show i2 < s2.length by omega)]
    simp only [List.take_succ_cons, List.cons.injEq]
    by_cases h : s1[i1] = s2[i2]
    · rw [if_pos h, ih']; simp [h]
    · rw [if_neg h]; simp [h]

theorem _root_.Aux.PD_isSubstring_aux (s1 s2 : mlstring) (lens1 : Nat) : ∀ (len i : Nat),
    (isSubstring_aux s1 s2 lens1 i len ↔ ∃ n, n < len ∧ isStringThere_aux s1 s2 0 (n + i) lens1)
  | 0, i => by simp [isSubstring_aux]
  | len + 1, i => by
    simp only [isSubstring_aux]
    rw [Aux.PD_isSubstring_aux s1 s2 lens1 len (i + 1)]
    by_cases h : isStringThere_aux s1 s2 0 i lens1
    · rw [if_pos h]; simp only [true_iff]; exact ⟨0, by omega, by simpa using h⟩
    · rw [if_neg h]
      constructor
      · rintro ⟨n, hn, hs⟩
        exact ⟨n + 1, by omega, by rw [show n + 1 + i = n + (i + 1) by omega]; exact hs⟩
      · rintro ⟨n, hn, hs⟩
        cases n with
        | zero => simp at hs; exact absurd hs h
        | succ n => exact ⟨n, by omega, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hs⟩

/- HOL4: Theorem isSubstring_aux_lemma:
   ∀i len.
     i + len ≤ strlen s2 ==>
     (isSubstring_aux s1 s2 lens1 i len ⇔
      ∃n. n < len ∧ isStringThere_aux s1 s2 0 (n+i) lens1) -/
theorem isSubstring_aux_lemma :
    ∀ (s1 s2 : mlstring) (lens1 : Nat), ∀ (i len : Nat),
      i + len ≤ strlen s2 →
        (isSubstring_aux s1 s2 lens1 i len ↔ ∃ n, n < len ∧ isStringThere_aux s1 s2 0 (n + i) lens1) := by
  intro s1 s2 lens1 i len _
  exact Aux.PD_isSubstring_aux s1 s2 lens1 len i

/- HOL4: Theorem isSubstring_SEG:
   isSubstring (strlit s1) (strlit s2) <=>
   ∃i. i + LENGTH s1 ≤ LENGTH s2 ∧ SEG (LENGTH s1) i s2 = s1 -/
theorem isSubstring_SEG :
    ∀ (s1 s2 : string),
      isSubstring (strlit s1) (strlit s2) ↔ ∃ i, i + LENGTH s1 ≤ LENGTH s2 ∧ SEG (LENGTH s1) i s2 = s1 := by
  intro s1 s2
  unfold isSubstring
  simp only [strlen, strlit]
  by_cases h : LENGTH s1 ≤ LENGTH s2
  · rw [if_pos h, Aux.PD_isSubstring_aux]
    have hseg0 : SEG (LENGTH s1) 0 s1 = s1 := by
      rw [Aux.PD_SEG_eq _ _ _ (by simp)]; simp
    constructor
    · rintro ⟨n, hn, hs⟩
      rw [Nat.add_zero] at hs
      have hb : n + LENGTH s1 ≤ LENGTH s2 := by omega
      refine ⟨n, hb, ?_⟩
      rw [isStringThere_SEG _ _ _ 0 n ⟨by simp, hb⟩, hseg0] at hs
      exact hs.symm
    · rintro ⟨i, hi, hs⟩
      refine ⟨i, by omega, ?_⟩
      rw [Nat.add_zero, isStringThere_SEG _ _ _ 0 i ⟨by simp, hi⟩, hs, hseg0]
  · rw [if_neg h]
    simp only [false_iff]
    rintro ⟨i, hi, _⟩
    omega

/- HOL4: Theorem strlit_STRCAT:
   strlit a ^ strlit b = strlit (a ++ b) -/
theorem strlit_STRCAT : ∀ (a b : string), strcat (strlit a) (strlit b) = strlit (a ++ b) :=
  Aux.PD_strcat_implode

/- HOL4: Theorem isSubString_spec:
   isSubstring s1 s2 ⇔ ∃p s. s2 = p ^ s1 ^ s -/
theorem isSubString_spec :
    ∀ (s1 s2 : mlstring), isSubstring s1 s2 ↔ ∃ p s, s2 = strcat (strcat p s1) s := by
  intro s1 s2
  cases s1 with | implode l1 => cases s2 with | implode l2 =>
  rw [isSubstring_SEG]
  constructor
  · rintro ⟨i, hi, hs⟩
    simp only [LENGTH] at hi hs
    rw [Aux.PD_SEG_eq _ _ _ hi] at hs
    refine ⟨implode (l2.take i), implode (l2.drop (i + l1.length)), ?_⟩
    rw [Aux.PD_strcat_implode, Aux.PD_strcat_implode]
    have e1 : l2 = l2.take i ++ ((l2.drop i).take l1.length ++ (l2.drop i).drop l1.length) := by
      rw [List.take_append_drop, List.take_append_drop]
    rw [hs, List.drop_drop, ← List.append_assoc] at e1
    exact congrArg implode e1
  · rintro ⟨p, s, h⟩
    cases p with | implode lp => cases s with | implode ls =>
    rw [Aux.PD_strcat_implode, Aux.PD_strcat_implode] at h
    injection h with h
    subst h
    refine ⟨lp.length, by simp [LENGTH], ?_⟩
    rw [Aux.PD_SEG_eq _ _ _ (by simp [LENGTH])]
    simp [LENGTH]

/- HOL4: Definition compare_aux_def:
  compare_aux (s1: mlstring) s2 ord start len =
    if len = 0n then
      ord
    else if strsub s2 start < strsub s1 start
      then GREATER
    else if strsub s1 start < strsub s2 start
      then LESS
    else compare_aux s1 s2 ord (start + 1) (len - 1) -/
def compare_aux (s1 s2 : mlstring) (ord : ordering) (start len : Nat) : ordering :=
  if h : len = 0 then ord
  else if char_lt (strsub s2 start) (strsub s1 start) then .GREATER
  else if char_lt (strsub s1 start) (strsub s2 start) then .LESS
  else compare_aux s1 s2 ord (start + 1) (len - 1)
termination_by len
decreasing_by omega

/- HOL4: Definition compare_def:
  compare s1 s2 = if (strlen s1) < (strlen s2)
    then compare_aux s1 s2 LESS 0 (strlen s1)
  else if (strlen s2) < (strlen s1)
    then compare_aux s1 s2 GREATER 0 (strlen s2)
  else compare_aux s1 s2 EQUAL 0 (strlen s2) -/
def compare (s1 s2 : mlstring) : ordering :=
  if strlen s1 < strlen s2 then compare_aux s1 s2 .LESS 0 (strlen s1)
  else if strlen s2 < strlen s1 then compare_aux s1 s2 .GREATER 0 (strlen s2)
  else compare_aux s1 s2 .EQUAL 0 (strlen s2)

/- HOL4: Definition mlstring_lt_def:
  mlstring_lt s1 s2 ⇔ (compare s1 s2 = LESS)
  (overloaded <; similarly mlstring_le (<=), mlstring_gt (>), mlstring_ge (>=)) -/
def mlstring_lt (s1 s2 : mlstring) : Prop := compare s1 s2 = .LESS
/- HOL4: Definition mlstring_le_def:
  mlstring_le s1 s2 ⇔ (compare s1 s2 ≠ GREATER) -/
def mlstring_le (s1 s2 : mlstring) : Prop := compare s1 s2 ≠ .GREATER
/- HOL4: Definition mlstring_gt_def:
  mlstring_gt s1 s2 ⇔ (compare s1 s2 = GREATER) -/
def mlstring_gt (s1 s2 : mlstring) : Prop := compare s1 s2 = .GREATER
/- HOL4: Definition mlstring_ge_def:
  mlstring_ge s1 s2 ⇔ (compare s1 s2 <> LESS) -/
def mlstring_ge (s1 s2 : mlstring) : Prop := compare s1 s2 ≠ .LESS

/- HOL4: Theorem compare_thm:
  compare s1 s2 =
    if mlstring_lt s1 s2 then LESS else
    if mlstring_le s1 s2 then EQUAL else GREATER -/
theorem compare_thm :
    ∀ (s1 s2 : mlstring),
      compare s1 s2 = if mlstring_lt s1 s2 then .LESS else if mlstring_le s1 s2 then .EQUAL else .GREATER := by
  intro s1 s2
  unfold mlstring_lt mlstring_le
  cases compare s1 s2 <;> simp

/- HOL4: Overload "<" = ``λx y. mlstring_lt x y`` and Overload "<=" = ``λx y. mlstring_le x y`` -/
instance : LT mlstring := ⟨mlstring_lt⟩
instance : LE mlstring := ⟨mlstring_le⟩

/- HOL4: Definition fast_lt_def:
  fast_lt s1 s2 =
    if strlen s1 = strlen s2 then mlstring_lt s1 s2 else strlen s1 < strlen s2 -/
def fast_lt (s1 s2 : mlstring) : Prop :=
  if strlen s1 = strlen s2 then mlstring_lt s1 s2 else strlen s1 < strlen s2
/- HOL4: Definition fast_le_def:
  fast_le s1 s2 =
    if strlen s1 = strlen s2 then mlstring_le s1 s2 else strlen s1 ≤ strlen s2 -/
def fast_le (s1 s2 : mlstring) : Prop :=
  if strlen s1 = strlen s2 then mlstring_le s1 s2 else strlen s1 ≤ strlen s2
/- HOL4: Definition fast_gt_def:
  fast_gt s1 s2 =
    if strlen s1 = strlen s2 then mlstring_gt s1 s2 else strlen s1 > strlen s2 -/
def fast_gt (s1 s2 : mlstring) : Prop :=
  if strlen s1 = strlen s2 then mlstring_gt s1 s2 else strlen s1 > strlen s2
/- HOL4: Definition fast_ge_def:
  fast_ge s1 s2 =
    if strlen s1 = strlen s2 then mlstring_ge s1 s2 else strlen s1 ≥ strlen s2 -/
def fast_ge (s1 s2 : mlstring) : Prop :=
  if strlen s1 = strlen s2 then mlstring_ge s1 s2 else strlen s1 ≥ strlen s2

/- HOL4: Definition fast_compare_def:
  fast_compare s1 s2 =
    if fast_lt s1 s2 then LESS else
    if fast_le s1 s2 then EQUAL else GREATER -/
def fast_compare (s1 s2 : mlstring) : ordering :=
  if fast_lt s1 s2 then .LESS else if fast_le s1 s2 then .EQUAL else .GREATER

/- HOL4: Overload flip_ord = ``invert_comparison`` -/
abbrev flip_ord : ordering → ordering := invert_comparison

/- HOL4: Theorem compare_aux_spec[local]:
  !s1 s2 ord_in start len.
    len + start ≤ strlen s1 ∧ len + start ≤ strlen s2 ⇒
    (compare_aux s1 s2 ord_in start len =
      if TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2)) then
        ord_in
      else if string_lt (TAKE len (DROP start (explode s1))) (TAKE len (DROP start (explode s2))) then
        LESS
      else
        GREATER) -/
theorem compare_aux_spec :
    ∀ (s1 s2 : mlstring) (ord_in : ordering) (start len : Nat),
      len + start ≤ strlen s1 ∧ len + start ≤ strlen s2 →
        compare_aux s1 s2 ord_in start len =
          if TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2)) then ord_in
          else if string_lt (TAKE len (DROP start (explode s1))) (TAKE len (DROP start (explode s2))) then .LESS
          else .GREATER := by
  intro s1 s2 ord_in start len
  induction len generalizing start with
  | zero => intro _; rw [compare_aux, dif_pos rfl]; simp
  | succ len ih =>
    intro ⟨h1, h2⟩
    rw [compare_aux, dif_neg (by omega)]
    rw [Aux.PD_drop_explode s1 start (by omega), Aux.PD_drop_explode s2 start (by omega)]
    simp only [TAKE, DROP, List.take_succ_cons, List.cons.injEq, string_lt, Nat.add_sub_cancel]
    rw [ih (start + 1) ⟨by omega, by omega⟩]
    simp only [TAKE, DROP]
    by_cases hba : char_lt (strsub s2 start) (strsub s1 start)
    · have hne : strsub s1 start ≠ strsub s2 start := by
        intro h; rw [h] at hba; simp [char_lt] at hba
      have hnab : ¬ char_lt (strsub s1 start) (strsub s2 start) := by simp [char_lt] at *; omega
      simp [hba, hne, hnab]
    · by_cases hab : char_lt (strsub s1 start) (strsub s2 start)
      · have hne : strsub s1 start ≠ strsub s2 start := by
          intro h; rw [h] at hab; simp [char_lt] at hab
        simp [hba, hne, hab]
      · have heq : strsub s1 start = strsub s2 start :=
          (Aux.PD_char_eq_iff _ _).2 (by simp [char_lt] at *; omega)
        simp [heq, char_lt]

/- HOL4: Theorem compare_aux_refl[local]:
  !s1 s2 start len.
    start + len ≤ strlen s1 ∧ start + len ≤ strlen s2
    ⇒
    ((compare_aux s1 s2 EQUAL start len = EQUAL)
     ⇔
     (TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2)))) -/
theorem compare_aux_refl :
    ∀ (s1 s2 : mlstring) (start len : Nat),
      start + len ≤ strlen s1 ∧ start + len ≤ strlen s2 →
        (compare_aux s1 s2 .EQUAL start len = .EQUAL ↔
          TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2))) := by
  intro s1 s2 start len ⟨h1, h2⟩
  rw [compare_aux_spec s1 s2 .EQUAL start len ⟨by omega, by omega⟩]
  by_cases h : TAKE len (DROP start (explode s1)) = TAKE len (DROP start (explode s2))
  · simp [h]
  · rw [if_neg h]
    by_cases h' : string_lt (TAKE len (DROP start (explode s1))) (TAKE len (DROP start (explode s2)))
    · rw [if_pos h']; simp [h]
    · rw [if_neg h']; simp [h]

/- HOL4: Theorem compare_aux_equal[local]:
  !s1 s2 ord_in start len.
    (compare_aux s1 s2 ord_in start len = EQUAL) ⇒ (ord_in = EQUAL) -/
theorem compare_aux_equal :
    ∀ (s1 s2 : mlstring) (ord_in : ordering) (start len : Nat),
      compare_aux s1 s2 ord_in start len = .EQUAL → ord_in = .EQUAL := by
  intro s1 s2 ord_in start len
  induction len generalizing start with
  | zero => intro h; rw [compare_aux, dif_pos rfl] at h; exact h
  | succ len ih =>
    intro h
    rw [compare_aux, dif_neg (by omega)] at h
    simp only [Nat.add_sub_cancel] at h
    by_cases hba : char_lt (strsub s2 start) (strsub s1 start)
    · rw [if_pos hba] at h; cases h
    · rw [if_neg hba] at h
      by_cases hab : char_lt (strsub s1 start) (strsub s2 start)
      · rw [if_pos hab] at h; cases h
      · rw [if_neg hab] at h; exact ih (start + 1) h

theorem _root_.Aux.PD_compare_aux_flip (s1 s2 : mlstring) (o : ordering) : ∀ (len start : Nat),
    compare_aux s2 s1 (flip_ord o) start len = flip_ord (compare_aux s1 s2 o start len)
  | 0, start => by
    conv => lhs; rw [compare_aux]
    conv => rhs; rw [compare_aux]
    rw [dif_pos rfl, dif_pos rfl]
  | len + 1, start => by
    conv => lhs; rw [compare_aux]
    conv => rhs; rw [compare_aux]
    rw [dif_neg (by omega), dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    by_cases hba : char_lt (strsub s2 start) (strsub s1 start)
    · have hnab : ¬ char_lt (strsub s1 start) (strsub s2 start) := by simp [char_lt] at *; omega
      simp only [hba, hnab, if_true, if_false]; rfl
    · by_cases hab : char_lt (strsub s1 start) (strsub s2 start)
      · simp only [hba, hab, if_true, if_false]; rfl
      · simp only [hba, hab, if_false]
        exact Aux.PD_compare_aux_flip s1 s2 o len (start + 1)

/- HOL4: Theorem compare_aux_sym[local]:
  !s1 s2 ord_in start len ord_out.
    (compare_aux s1 s2 ord_in start len = ord_out)
    ⇔
    (compare_aux s2 s1 (flip_ord ord_in) start len = flip_ord ord_out) -/
theorem compare_aux_sym :
    ∀ (s1 s2 : mlstring) (ord_in : ordering) (start len : Nat) (ord_out : ordering),
      compare_aux s1 s2 ord_in start len = ord_out ↔
        compare_aux s2 s1 (flip_ord ord_in) start len = flip_ord ord_out := by
  intro s1 s2 o start len out
  rw [Aux.PD_compare_aux_flip]
  constructor
  · intro h; rw [h]
  · intro h
    cases h1 : compare_aux s1 s2 o start len <;> cases out <;>
      simp_all [flip_ord, invert_comparison]

/- HOL4: Theorem string_lt_take_mono[local]:
  !s1 s2 x.
    s1 < s2 ⇒ TAKE x s1 < TAKE x s2 ∨ (TAKE x s1 = TAKE x s2) -/
theorem string_lt_take_mono :
    ∀ (s1 s2 : string) (x : Nat),
      string_lt s1 s2 → string_lt (TAKE x s1) (TAKE x s2) ∨ TAKE x s1 = TAKE x s2 :=
  Aux.PD_string_lt_take_mono

/- HOL4: Theorem string_lt_remove_take[local]:
  !s1 s2 x. TAKE x s1 < TAKE x s2 ⇒ s1 < s2 -/
theorem string_lt_remove_take :
    ∀ (s1 s2 : string) (x : Nat), string_lt (TAKE x s1) (TAKE x s2) → string_lt s1 s2 :=
  Aux.PD_string_lt_remove_take

/- HOL4: Theorem string_prefix_le[local]:
  !s1 s2. s1 ≼ s2 ⇒ s1 ≤ s2 -/
theorem string_prefix_le : ∀ (s1 s2 : string), isPREFIX s1 s2 → string_le s1 s2 := by
  intro s1 s2 h
  rw [Aux.PD_isPREFIX_iff] at h
  unfold string_le
  by_cases he : s1 = s2
  · left; exact he
  · right; exact Aux.PD_string_lt_of_prefix _ _ h he

/- HOL4: Theorem take_prefix[local]:
  !l s. TAKE l s ≼ s -/
theorem take_prefix {α : Type} : ∀ (l : Nat) (s : List α), isPREFIX (TAKE l s) s := by
  intro l s; rw [Aux.PD_isPREFIX_iff]; exact List.take_prefix l s

theorem _root_.Aux.PD_compare_eq (s1 s2 : mlstring) :
    compare s1 s2 =
      if s1 = s2 then .EQUAL else if string_lt (explode s1) (explode s2) then .LESS else .GREATER := by
  cases s1 with | implode l1 => cases s2 with | implode l2 =>
  have spec := fun o len (h : len + 0 ≤ strlen (implode l1) ∧ len + 0 ≤ strlen (implode l2)) =>
    compare_aux_spec (implode l1) (implode l2) o 0 len h
  simp only [explode_implode, strlen, LENGTH, DROP, TAKE, List.drop_zero, Nat.add_zero] at spec ⊢
  unfold compare
  simp only [strlen, LENGTH]
  by_cases h12 : l1.length < l2.length
  · rw [if_pos h12, spec _ _ ⟨by omega, by omega⟩, List.take_length]
    have hne : implode l1 ≠ implode l2 := by intro h; injection h with h; subst h; omega
    rw [if_neg hne]
    by_cases hlt : string_lt l1 l2
    · rw [if_pos hlt]
      rcases Aux.PD_string_lt_take_mono l1 l2 l1.length hlt with h | h <;>
        rw [List.take_length] at h
      · by_cases he : l1 = l2.take l1.length
        · rw [if_pos he]
        · rw [if_neg he, if_pos h]
      · rw [if_pos h]
    · rw [if_neg hlt]
      have hne2 : l1 ≠ l2.take l1.length := by
        intro he; apply hlt; apply Aux.PD_string_lt_of_prefix
        · rw [he]; exact List.take_prefix _ _
        · intro h; subst h; omega
      have hlt2 : ¬ string_lt l1 (l2.take l1.length) := fun h =>
        hlt (Aux.PD_string_lt_prefix_right _ _ _ h (List.take_prefix _ _))
      rw [if_neg hne2, if_neg hlt2]
  · rw [if_neg h12]
    by_cases h21 : l2.length < l1.length
    · rw [if_pos h21, spec _ _ ⟨by omega, by omega⟩, List.take_length]
      have hne : implode l1 ≠ implode l2 := by intro h; injection h with h; subst h; omega
      rw [if_neg hne]
      by_cases hlt : string_lt l1 l2
      · rw [if_pos hlt]
        rcases Aux.PD_string_lt_take_mono l1 l2 l2.length hlt with h | h <;>
          rw [List.take_length] at h
        · have hne2 : l1.take l2.length ≠ l2 := by
            intro he; rw [he] at h; exact Aux.PD_string_lt_irrefl _ h
          rw [if_neg hne2, if_pos h]
        · exfalso
          apply Aux.PD_not_string_lt_of_prefix l1 l2 _ hlt
          rw [← h]; exact List.take_prefix _ _
      · rw [if_neg hlt]
        have : ¬ string_lt (l1.take l2.length) l2 := fun h =>
          hlt (Aux.PD_string_lt_remove_take l1 l2 l2.length (by rw [List.take_length]; exact h))
        rw [if_neg this]
        by_cases he : l1.take l2.length = l2
        · rw [if_pos he]
        · rw [if_neg he]
    · rw [if_neg h21]
      rw [spec _ _ ⟨by omega, by omega⟩, List.take_of_length_le (by omega), List.take_length]
      by_cases he : l1 = l2
      · subst he; simp
      · have hne : implode l1 ≠ implode l2 := fun h => he (by injection h)
        rw [if_neg he, if_neg hne]

theorem _root_.Aux.PD_compare_less (s1 s2 : mlstring) :
    compare s1 s2 = .LESS ↔ string_lt (explode s1) (explode s2) := by
  rw [Aux.PD_compare_eq]
  by_cases h : s1 = s2
  · subst h; simp [Aux.PD_string_lt_irrefl]
  · rw [if_neg h]
    by_cases h' : string_lt (explode s1) (explode s2) <;> simp [h']

theorem _root_.Aux.PD_compare_greater (s1 s2 : mlstring) :
    compare s1 s2 = .GREATER ↔ string_lt (explode s2) (explode s1) := by
  rw [Aux.PD_compare_eq]
  by_cases h : s1 = s2
  · subst h; simp [Aux.PD_string_lt_irrefl]
  · rw [if_neg h]
    by_cases h' : string_lt (explode s1) (explode s2)
    · simp only [h', if_true]
      constructor
      · intro c; cases c
      · intro c; exact absurd c (fun c => Aux.PD_string_lt_asym _ _ h' c)
    · simp only [h', if_false, true_iff]
      rcases Aux.PD_string_lt_tri (explode s1) (explode s2) with c | c | c
      · exact absurd c h'
      · exact absurd ((explode_11 _ _).1 c) h
      · exact c

theorem _root_.Aux.PD_compare_equal (s1 s2 : mlstring) : compare s1 s2 = .EQUAL ↔ s1 = s2 := by
  rw [Aux.PD_compare_eq]
  by_cases h : s1 = s2
  · simp [h]
  · rw [if_neg h]
    by_cases h' : string_lt (explode s1) (explode s2) <;> simp [h', h]

/- HOL4: Theorem mlstring_lt_inv_image:
   mlstring_lt = inv_image string_lt explode -/
theorem mlstring_lt_inv_image : mlstring_lt = inv_image string_lt explode := by
  funext s1 s2
  apply propext
  unfold mlstring_lt inv_image
  exact Aux.PD_compare_less s1 s2

theorem _root_.Aux.PD_mlstring_lt_iff (s1 s2 : mlstring) :
    mlstring_lt s1 s2 ↔ string_lt (explode s1) (explode s2) := Aux.PD_compare_less s1 s2

/- HOL4: Theorem TotOrd_compare:
   TotOrd compare -/
theorem TotOrd_compare : TotOrd compare := by
  refine ⟨fun x y => Aux.PD_compare_equal x y, fun x y => ?_, fun x y z h1 h2 => ?_⟩
  · rw [Aux.PD_compare_greater, Aux.PD_compare_less]
  · rw [Aux.PD_compare_less] at *
    exact Aux.PD_string_lt_trans _ _ _ h1 h2

/- HOL4: Theorem good_cmp_compare:
   good_cmp compare -/
theorem good_cmp_compare : good_cmp compare := by
  refine ⟨fun x => (Aux.PD_compare_equal x x).2 rfl, fun x y h => ?_, fun x y => ?_,
    fun x y z h1 h2 => ?_, fun x y z h1 h2 => ?_, fun x y z h1 h2 => ?_, fun x y z h1 h2 => ?_⟩
  · rw [Aux.PD_compare_equal] at *; exact h.symm
  · rw [Aux.PD_compare_greater, Aux.PD_compare_less]
  · rw [Aux.PD_compare_equal] at h1; subst h1; exact h2
  · rw [Aux.PD_compare_equal] at h2; subst h2; exact h1
  · rw [Aux.PD_compare_equal] at *; rw [h1, h2]
  · rw [Aux.PD_compare_less] at *
    exact Aux.PD_string_lt_trans _ _ _ h1 h2

/- HOL4: Theorem mlstring_lt_antisym:
   ∀s t. ¬(s < t ∧ t < s) -/
theorem mlstring_lt_antisym : ∀ (s t : mlstring), ¬ (mlstring_lt s t ∧ mlstring_lt t s) := by
  intro s t ⟨h1, h2⟩
  rw [Aux.PD_mlstring_lt_iff] at h1 h2
  exact Aux.PD_string_lt_asym _ _ h1 h2

/- HOL4: Theorem mlstring_lt_cases:
   ∀s t. (s = t) ∨ s < t ∨ t < s -/
theorem mlstring_lt_cases : ∀ (s t : mlstring), s = t ∨ mlstring_lt s t ∨ mlstring_lt t s := by
  intro s t
  rw [Aux.PD_mlstring_lt_iff, Aux.PD_mlstring_lt_iff]
  rcases Aux.PD_string_lt_tri (explode s) (explode t) with c | c | c
  · right; left; exact c
  · left; exact (explode_11 _ _).1 c
  · right; right; exact c

/- HOL4: Theorem mlstring_lt_nonrefl:
   ∀s. ¬(s < s) -/
theorem mlstring_lt_nonrefl : ∀ (s : mlstring), ¬ mlstring_lt s s := by
  intro s h; rw [Aux.PD_mlstring_lt_iff] at h; exact Aux.PD_string_lt_irrefl _ h

/- HOL4: Theorem mlstring_lt_trans:
   ∀s1 s2 s3. s1 < s2 ∧ s2 < s3 ⇒ s1 < s3 -/
theorem mlstring_lt_trans :
    ∀ (s1 s2 s3 : mlstring), mlstring_lt s1 s2 ∧ mlstring_lt s2 s3 → mlstring_lt s1 s3 := by
  intro s1 s2 s3 ⟨h1, h2⟩
  rw [Aux.PD_mlstring_lt_iff] at *
  exact Aux.PD_string_lt_trans _ _ _ h1 h2

/- HOL4: Theorem mlstring_le_thm:
   !s1 s2. s1 ≤ s2 ⇔ (s1 = s2) ∨ s1 < s2 -/
theorem mlstring_le_thm : ∀ (s1 s2 : mlstring), mlstring_le s1 s2 ↔ s1 = s2 ∨ mlstring_lt s1 s2 := by
  intro s1 s2
  unfold mlstring_le
  rw [Ne, Aux.PD_compare_greater, Aux.PD_mlstring_lt_iff]
  constructor
  · intro h
    rcases Aux.PD_string_lt_tri (explode s1) (explode s2) with c | c | c
    · right; exact c
    · left; exact (explode_11 _ _).1 c
    · exact absurd c h
  · rintro (rfl | h)
    · exact Aux.PD_string_lt_irrefl _
    · exact fun h' => Aux.PD_string_lt_asym _ _ h h'

/- HOL4: Theorem mlstring_gt_thm:
   !s1 s2. s1 > s2 ⇔ s2 < s1 -/
theorem mlstring_gt_thm : ∀ (s1 s2 : mlstring), mlstring_gt s1 s2 ↔ mlstring_lt s2 s1 := by
  intro s1 s2
  unfold mlstring_gt
  rw [Aux.PD_compare_greater, Aux.PD_mlstring_lt_iff]

/- HOL4: Theorem mlstring_ge_thm:
   !s1 s2. s1 ≥ s2 ⇔ s2 ≤ s1 -/
theorem mlstring_ge_thm : ∀ (s1 s2 : mlstring), mlstring_ge s1 s2 ↔ mlstring_le s2 s1 := by
  intro s1 s2
  unfold mlstring_ge mlstring_le
  rw [Ne, Ne, Aux.PD_compare_less, Aux.PD_compare_greater]

/- HOL4: Theorem transitive_mlstring_le:
   transitive mlstring_le -/
theorem transitive_mlstring_le : transitive mlstring_le := by
  intro x y z h1 h2
  rw [mlstring_le_thm] at *
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · right; exact h1
    · right; exact mlstring_lt_trans _ _ _ ⟨h1, h2⟩

/- HOL4: Theorem antisymmetric_mlstring_le:
   antisymmetric mlstring_le -/
theorem antisymmetric_mlstring_le : antisymmetric mlstring_le := by
  intro x y h1 h2
  rw [mlstring_le_thm] at *
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact absurd ⟨h1, h2⟩ (mlstring_lt_antisym x y)

/- HOL4: Theorem char_lt_total:
   !(c1:char) c2. ¬(c1 < c2) ∧ ¬(c2 < c1) ⇒ c1 = c2 -/
theorem char_lt_total : ∀ (c1 c2 : char), ¬ char_lt c1 c2 ∧ ¬ char_lt c2 c1 → c1 = c2 := by
  intro c1 c2 ⟨h1, h2⟩
  exact (Aux.PD_char_eq_iff _ _).2 (by simp [char_lt] at *; omega)

/- HOL4: Theorem string_lt_total:
   !(s1:string) s2. ¬(s1 < s2) ∧ ¬(s2 < s1) ⇒ s1 = s2 -/
theorem string_lt_total : ∀ (s1 s2 : string), ¬ string_lt s1 s2 ∧ ¬ string_lt s2 s1 → s1 = s2 := by
  intro s1 s2 ⟨h1, h2⟩
  rcases Aux.PD_string_lt_tri s1 s2 with c | c | c
  · exact absurd c h1
  · exact c
  · exact absurd c h2

/- HOL4: Theorem total_mlstring_le:
   total mlstring_le -/
theorem total_mlstring_le : total mlstring_le := by
  intro x y
  rw [mlstring_le_thm, mlstring_le_thm]
  rcases mlstring_lt_cases x y with c | c | c
  · left; left; exact c
  · left; right; exact c
  · right; right; exact c

/- HOL4: Theorem transitive_mlstring_lt[local]:
  transitive mlstring_lt -/
theorem transitive_mlstring_lt : transitive mlstring_lt :=
  fun x y z h1 h2 => mlstring_lt_trans x y z ⟨h1, h2⟩

/- HOL4: Theorem strlit_le_strlit:
   strlit s1 ≤ strlit s2 <=> s1 <= s2 -/
theorem strlit_le_strlit : ∀ (s1 s2 : string), mlstring_le (strlit s1) (strlit s2) ↔ string_le s1 s2 := by
  intro s1 s2
  rw [mlstring_le_thm, Aux.PD_mlstring_lt_iff, explode_implode, explode_implode]
  unfold string_le
  constructor
  · rintro (h | h)
    · left; injection h
    · right; exact h
  · rintro (h | h)
    · left; rw [h]
    · right; exact h

/- HOL4: Theorem irreflexive_mlstring_lt[local]:
  irreflexive mlstring_lt -/
theorem irreflexive_mlstring_lt : irreflexive mlstring_lt := mlstring_lt_nonrefl

/- HOL4: Theorem trichotomous_mlstring_lt[local]:
  trichotomous mlstring_lt -/
theorem trichotomous_mlstring_lt : trichotomous mlstring_lt := by
  intro a b
  rcases mlstring_lt_cases a b with c | c | c
  · right; right; exact c
  · left; exact c
  · right; left; exact c

/- HOL4: Theorem StrongLinearOrder_mlstring_lt:
   StrongLinearOrder mlstring_lt -/
theorem StrongLinearOrder_mlstring_lt : StrongLinearOrder mlstring_lt :=
  ⟨⟨irreflexive_mlstring_lt, transitive_mlstring_lt⟩, trichotomous_mlstring_lt⟩

/- HOL4: Theorem fast_lt_nonrefl:
   ∀s. ¬fast_lt s s -/
theorem fast_lt_nonrefl : ∀ (s : mlstring), ¬ fast_lt s s := by
  intro s
  unfold fast_lt
  rw [if_pos rfl]
  exact mlstring_lt_nonrefl s

/- HOL4: Theorem fast_lt_trans:
   ∀s1 s2 s3. fast_lt s1 s2 ∧ fast_lt s2 s3 ⇒ fast_lt s1 s3 -/
theorem fast_lt_trans : ∀ (s1 s2 s3 : mlstring), fast_lt s1 s2 ∧ fast_lt s2 s3 → fast_lt s1 s3 := by
  intro s1 s2 s3 ⟨h1, h2⟩
  unfold fast_lt at *
  by_cases e12 : strlen s1 = strlen s2
  · rw [if_pos e12] at h1
    by_cases e23 : strlen s2 = strlen s3
    · rw [if_pos e23] at h2
      rw [if_pos (e12.trans e23)]
      exact mlstring_lt_trans _ _ _ ⟨h1, h2⟩
    · rw [if_neg e23] at h2
      rw [if_neg (by omega)]
      omega
  · rw [if_neg e12] at h1
    by_cases e23 : strlen s2 = strlen s3
    · rw [if_pos e23] at h2
      rw [if_neg (by omega)]
      omega
    · rw [if_neg e23] at h2
      rw [if_neg (by omega)]
      omega

/- HOL4: Theorem fast_le_thm:
   ∀s1 s2. fast_le s1 s2 ⇔ s1 = s2 ∨ fast_lt s1 s2 -/
theorem fast_le_thm : ∀ (s1 s2 : mlstring), fast_le s1 s2 ↔ s1 = s2 ∨ fast_lt s1 s2 := by
  intro s1 s2
  unfold fast_le fast_lt
  by_cases h : strlen s1 = strlen s2
  · rw [if_pos h, if_pos h]; exact mlstring_le_thm s1 s2
  · rw [if_neg h, if_neg h]
    constructor
    · intro h'; right; omega
    · rintro (rfl | h')
      · exact absurd rfl h
      · omega

/- HOL4: Theorem fast_gt_thm:
   ∀s1 s2. fast_gt s1 s2 ⇔ fast_lt s2 s1 -/
theorem fast_gt_thm : ∀ (s1 s2 : mlstring), fast_gt s1 s2 ↔ fast_lt s2 s1 := by
  intro s1 s2
  unfold fast_gt fast_lt
  by_cases h : strlen s1 = strlen s2
  · rw [if_pos h, if_pos h.symm]; exact mlstring_gt_thm s1 s2
  · rw [if_neg h, if_neg (fun e => h e.symm)]

/- HOL4: Theorem fast_ge_thm:
   ∀s1 s2. fast_ge s1 s2 ⇔ fast_le s2 s1 -/
theorem fast_ge_thm : ∀ (s1 s2 : mlstring), fast_ge s1 s2 ↔ fast_le s2 s1 := by
  intro s1 s2
  unfold fast_ge fast_le
  by_cases h : strlen s1 = strlen s2
  · rw [if_pos h, if_pos h.symm]; exact mlstring_ge_thm s1 s2
  · rw [if_neg h, if_neg (fun e => h e.symm)]

theorem _root_.Aux.PD_fast_lt_tri (a b : mlstring) : fast_lt a b ∨ fast_lt b a ∨ a = b := by
  unfold fast_lt
  by_cases h : strlen a = strlen b
  · rw [if_pos h, if_pos h.symm]
    rcases mlstring_lt_cases a b with c | c | c
    · right; right; exact c
    · left; exact c
    · right; left; exact c
  · rw [if_neg h, if_neg (fun e => h e.symm)]
    omega

/- HOL4: Theorem transitive_fast_le:
   transitive fast_le -/
theorem transitive_fast_le : transitive fast_le := by
  intro x y z h1 h2
  rw [fast_le_thm] at *
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · right; exact h1
    · right; exact fast_lt_trans _ _ _ ⟨h1, h2⟩

/- HOL4: Theorem antisymmetric_fast_le:
   antisymmetric fast_le -/
theorem antisymmetric_fast_le : antisymmetric fast_le := by
  intro x y h1 h2
  rw [fast_le_thm] at *
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact absurd (fast_lt_trans _ _ _ ⟨h1, h2⟩) (fast_lt_nonrefl x)

/- HOL4: Theorem total_fast_le:
   total fast_le -/
theorem total_fast_le : total fast_le := by
  intro x y
  rw [fast_le_thm, fast_le_thm]
  rcases Aux.PD_fast_lt_tri x y with c | c | c
  · left; right; exact c
  · right; right; exact c
  · left; left; exact c

/- HOL4: Theorem transitive_fast_lt:
   transitive fast_lt -/
theorem transitive_fast_lt : transitive fast_lt :=
  fun x y z h1 h2 => fast_lt_trans x y z ⟨h1, h2⟩

/- HOL4: Theorem irreflexive_fast_lt:
   irreflexive fast_lt -/
theorem irreflexive_fast_lt : irreflexive fast_lt := fast_lt_nonrefl

/- HOL4: Theorem trichotomous_fast_lt:
   trichotomous fast_lt -/
theorem trichotomous_fast_lt : trichotomous fast_lt := Aux.PD_fast_lt_tri

/- HOL4: Theorem StrongLinearOrder_fast_lt:
   StrongLinearOrder fast_lt -/
theorem StrongLinearOrder_fast_lt : StrongLinearOrder fast_lt :=
  ⟨⟨irreflexive_fast_lt, transitive_fast_lt⟩, trichotomous_fast_lt⟩

/- HOL4: Theorem fast_compare_thm:
   fast_compare = TO_of_LinearOrder fast_lt -/
theorem fast_compare_thm : fast_compare = TO_of_LinearOrder fast_lt := by
  funext x y
  unfold fast_compare TO_of_LinearOrder
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_neg (fast_lt_nonrefl x), if_pos ((fast_le_thm x x).2 (Or.inl rfl))]
  · rw [if_neg h]
    by_cases hl : fast_lt x y
    · rw [if_pos hl, if_pos hl]
    · rw [if_neg hl, if_neg hl, if_neg]
      rw [fast_le_thm]
      rintro (e | e)
      · exact h e
      · exact hl e

/- HOL4: Theorem TotOrd_fast_compare:
   TotOrd fast_compare -/
theorem TotOrd_fast_compare : TotOrd fast_compare := by
  rw [fast_compare_thm]
  exact Aux.PD_TotOrd_TO _ irreflexive_fast_lt transitive_fast_lt trichotomous_fast_lt

/- HOL4: Definition collate_aux_def:
  (collate_aux f (s1: mlstring) s2 ord n 0 = ord) /\
  (collate_aux f s1 s2 ord n (SUC len) =
    if f (strsub s1 n) (strsub s2 n) = EQUAL
      then collate_aux f s1 s2 ord (n + 1) len
    else f (strsub s1 n) (strsub s2 n)) -/
def collate_aux (f : char → char → ordering) (s1 s2 : mlstring) (ord : ordering) : Nat → Nat → ordering
  | _, 0 => ord
  | n, len + 1 =>
    if f (strsub s1 n) (strsub s2 n) = .EQUAL then collate_aux f s1 s2 ord (n + 1) len
    else f (strsub s1 n) (strsub s2 n)

/- HOL4: Definition collate_def:
  collate f s1 s2 =
  if (strlen s1) < (strlen s2)
    then collate_aux f s1 s2 LESS 0 (strlen s1)
  else if (strlen s2) < (strlen s1)
    then collate_aux f s1 s2 GREATER 0 (strlen s2)
  else collate_aux f s1 s2 EQUAL 0 (strlen s2) -/
def collate (f : char → char → ordering) (s1 s2 : mlstring) : ordering :=
  if strlen s1 < strlen s2 then collate_aux f s1 s2 .LESS 0 (strlen s1)
  else if strlen s2 < strlen s1 then collate_aux f s1 s2 .GREATER 0 (strlen s2)
  else collate_aux f s1 s2 .EQUAL 0 (strlen s2)

/- HOL4: Theorem collate_aux_less_thm[local]:
  !f s1 s2 n len.
    n + len = strlen s1 /\ strlen s1 < strlen s2 ==>
    collate_aux f s1 s2 Less n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2)) -/
theorem collate_aux_less_thm :
    ∀ (f : char → char → ordering) (s1 s2 : mlstring) (n len : Nat),
      n + len = strlen s1 ∧ strlen s1 < strlen s2 →
        collate_aux f s1 s2 Less n len = mllist.collate f (DROP n (explode s1)) (DROP n (explode s2)) := by
  intro f s1 s2 n len
  induction len generalizing n with
  | zero =>
    intro ⟨h1, h2⟩
    simp only [collate_aux]
    rw [Aux.PD_drop_explode_nil s1 n (by omega), Aux.PD_drop_explode s2 n (by omega)]
    rfl
  | succ len ih =>
    intro ⟨h1, h2⟩
    simp only [collate_aux]
    rw [Aux.PD_drop_explode s1 n (by omega), Aux.PD_drop_explode s2 n (by omega), mllist.collate,
      ih (n + 1) ⟨by omega, h2⟩]

/- HOL4: Theorem collate_aux_equal_thm[local]:
  !f s1 s2 n len.
    n + len = strlen s2 /\ strlen s1 = strlen s2 ==>
    collate_aux f s1 s2 Equal n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2)) -/
theorem collate_aux_equal_thm :
    ∀ (f : char → char → ordering) (s1 s2 : mlstring) (n len : Nat),
      n + len = strlen s2 ∧ strlen s1 = strlen s2 →
        collate_aux f s1 s2 Equal n len = mllist.collate f (DROP n (explode s1)) (DROP n (explode s2)) := by
  intro f s1 s2 n len
  induction len generalizing n with
  | zero =>
    intro ⟨h1, h2⟩
    simp only [collate_aux]
    rw [Aux.PD_drop_explode_nil s1 n (by omega), Aux.PD_drop_explode_nil s2 n (by omega)]
    rfl
  | succ len ih =>
    intro ⟨h1, h2⟩
    simp only [collate_aux]
    rw [Aux.PD_drop_explode s1 n (by omega), Aux.PD_drop_explode s2 n (by omega), mllist.collate,
      ih (n + 1) ⟨by omega, h2⟩]

/- HOL4: Theorem collate_aux_greater_thm[local]:
  !f s1 s2 n len.
    n + len = strlen s2 /\ strlen s2 < strlen s1 ==>
    collate_aux f s1 s2 Greater n len =
    mllist$collate f (DROP n (explode s1)) (DROP n (explode s2)) -/
theorem collate_aux_greater_thm :
    ∀ (f : char → char → ordering) (s1 s2 : mlstring) (n len : Nat),
      n + len = strlen s2 ∧ strlen s2 < strlen s1 →
        collate_aux f s1 s2 Greater n len = mllist.collate f (DROP n (explode s1)) (DROP n (explode s2)) := by
  intro f s1 s2 n len
  induction len generalizing n with
  | zero =>
    intro ⟨h1, h2⟩
    simp only [collate_aux]
    rw [Aux.PD_drop_explode s1 n (by omega), Aux.PD_drop_explode_nil s2 n (by omega)]
    rfl
  | succ len ih =>
    intro ⟨h1, h2⟩
    simp only [collate_aux]
    rw [Aux.PD_drop_explode s1 n (by omega), Aux.PD_drop_explode s2 n (by omega), mllist.collate,
      ih (n + 1) ⟨by omega, h2⟩]

/- HOL4: Theorem collate_thm:
   !f s1 s2. collate f s1 s2 = mllist$collate f (explode s1) (explode s2) -/
theorem collate_thm :
    ∀ (f : char → char → ordering) (s1 s2 : mlstring),
      collate f s1 s2 = mllist.collate f (explode s1) (explode s2) := by
  intro f s1 s2
  unfold collate
  by_cases h12 : strlen s1 < strlen s2
  · rw [if_pos h12]
    exact (collate_aux_less_thm f s1 s2 0 (strlen s1) ⟨by omega, h12⟩).trans (by simp)
  · rw [if_neg h12]
    by_cases h21 : strlen s2 < strlen s1
    · rw [if_pos h21]
      exact (collate_aux_greater_thm f s1 s2 0 (strlen s2) ⟨by omega, h21⟩).trans (by simp)
    · rw [if_neg h21]
      exact (collate_aux_equal_thm f s1 s2 0 (strlen s2) ⟨by omega, by omega⟩).trans (by simp)

/- HOL4: Definition char_escape_seq_def:
  char_escape_seq c =
    if c = #"\t"
    then SOME «\\t»
    else if c = #"\n"
    then SOME «\\n»
    else if c = #"\\"
    then SOME «\\\\»
    else if c = #"\""
    then SOME (strlit "\\\"")
    else NONE -/
def char_escape_seq (c : char) : Option mlstring :=
  if c = chr '\t' then some (mlit "\\t")
  else if c = chr '\n' then some (mlit "\\n")
  else if c = chr '\\' then some (mlit "\\\\")
  else if c = chr '"' then some (mlit "\\\"")
  else none

/- HOL4: Definition char_escaped_def:
  char_escaped c = case char_escape_seq c of
    NONE => [c]
  | SOME s => explode s -/
def char_escaped (c : char) : string :=
  match char_escape_seq c with
  | none => [c]
  | some s => explode s

/- HOL4: Definition escape_str_def:
  escape_str s = implode ("\"" ++ FLAT (MAP char_escaped (explode s)) ++ "\"") -/
def escape_str (s : mlstring) : mlstring :=
  implode (HOL.lit "\"" ++ FLAT (MAP char_escaped (explode s)) ++ HOL.lit "\"")

/- HOL4: Definition escape_char_def:
  escape_char c = implode ("#\"" ++ char_escaped c ++ "\"") -/
def escape_char (c : char) : mlstring := implode (HOL.lit "#\"" ++ char_escaped c ++ HOL.lit "\"")

/- HOL4: Theorem ALL_DISTINCT_MAP_implode[simp]:
   ALL_DISTINCT ls ⇒ ALL_DISTINCT (MAP implode ls) -/
theorem ALL_DISTINCT_MAP_implode : ∀ (ls : List string), ALL_DISTINCT ls → ALL_DISTINCT (MAP implode ls) := by
  intro ls h
  exact (Aux.PD_ALL_DISTINCT_MAP_inj implode (fun a b h => by injection h) ls).2 h

/- HOL4: Theorem ALL_DISTINCT_MAP_explode[simp]:
   ∀ls. ALL_DISTINCT (MAP explode ls) ⇔ ALL_DISTINCT ls -/
theorem ALL_DISTINCT_MAP_explode : ∀ (ls : List mlstring), ALL_DISTINCT (MAP explode ls) ↔ ALL_DISTINCT ls := by
  intro ls
  exact Aux.PD_ALL_DISTINCT_MAP_inj explode (fun a b h => (explode_11 a b).1 h) ls

/- HOL4: Datatype:
  app_list_ann = BigList ('a list)
               | BigAppend app_list_ann app_list_ann
               | Small ('a app_list) -/
inductive app_list_ann (α : Type) where
  | BigList : List α → app_list_ann α
  | BigAppend : app_list_ann α → app_list_ann α → app_list_ann α
  | Small : misc.app_list α → app_list_ann α

export app_list_ann (BigList BigAppend Small)

/- HOL4: Definition sum_sizes_def:
  sum_sizes [] k = k ∧
  sum_sizes (l::ls) k = sum_sizes ls (strlen l + k) -/
def sum_sizes : List mlstring → Nat → Nat
  | [], k => k
  | l :: ls, k => sum_sizes ls (strlen l + k)

/- HOL4: Overload size_limit[local] = “2048:num”
   Definition make_app_list_ann_def:
  make_app_list_ann input =
    case input of
    | Nil => (Small input, 0)
    | Append l1 l2 =>
        (let (x1,n1) = make_app_list_ann l1 in
         let (x2,n2) = make_app_list_ann l2 in
         let n = n1+n2 in
           if n < size_limit then
             (Small input,n)
           else
             (BigAppend x1 x2,n))
    | List ls =>
        (let n = sum_sizes ls 0 in
           if n < size_limit then
             (Small input,n)
           else (BigList ls,n)) -/
def make_app_list_ann (input : misc.app_list mlstring) : app_list_ann mlstring × Nat :=
  match input with
  | .Nil => (Small input, 0)
  | .Append l1 l2 =>
    let p1 := make_app_list_ann l1
    let p2 := make_app_list_ann l2
    let n := p1.2 + p2.2
    if n < 2048 then (Small input, n) else (BigAppend p1.1 p2.1, n)
  | .List ls =>
    let n := sum_sizes ls 0
    if n < 2048 then (Small input, n) else (BigList ls, n)

/- HOL4: Definition shrink_def:
  shrink (Small t) = List [concat (append t)] ∧
  shrink (BigList ls) = List ls ∧
  shrink (BigAppend l1 l2) = Append (shrink l1) (shrink l2) -/
def shrink : app_list_ann mlstring → misc.app_list mlstring
  | Small t => .List [concat (misc.append t)]
  | BigList ls => .List ls
  | BigAppend l1 l2 => .Append (shrink l1) (shrink l2)

/- HOL4: Definition str_app_list_opt_def:
  str_app_list_opt l =
    let (t,n) = make_app_list_ann l in
      shrink t -/
def str_app_list_opt (l : misc.app_list mlstring) : misc.app_list mlstring :=
  shrink (make_app_list_ann l).1

/- HOL4: Theorem str_app_list_opt_test[local]:
  str_app_list_opt (Append (List [«Hello»; « there»])
                           (List [«!»])) =
  List [«Hello there!»] -/
theorem str_app_list_opt_test :
    str_app_list_opt (.Append (.List [mlit "Hello", mlit " there"]) (.List [mlit "!"])) =
      .List [mlit "Hello there!"] := by
  rfl

theorem _root_.Aux.PD_append_aux {α : Type} : ∀ (l : misc.app_list α) (xs : List α),
    misc.append_aux l xs = misc.append l ++ xs
  | .Nil, xs => rfl
  | .List ys, xs => by simp [misc.append, misc.append_aux]
  | .Append l1 l2, xs => by
    simp only [misc.append, misc.append_aux]
    rw [Aux.PD_append_aux l2 xs, Aux.PD_append_aux l1, Aux.PD_append_aux l1 (misc.append_aux l2 []),
      Aux.PD_append_aux l2 []]
    simp [misc.append]

theorem _root_.Aux.PD_concat_sing (x : mlstring) : concat [x] = x := by
  cases x; simp [concat, FLAT]

theorem _root_.Aux.PD_concat_append_Append {α : Type} (l1 l2 : misc.app_list α) :
    misc.append (.Append l1 l2) = misc.append l1 ++ misc.append l2 := by
  simp only [misc.append, misc.append_aux]
  rw [Aux.PD_append_aux l1]
  rfl

theorem _root_.Aux.PD_make_app_list_ann (l : misc.app_list mlstring) :
    concat (misc.append (shrink (make_app_list_ann l).1)) = concat (misc.append l) := by
  induction l with
  | Nil => simp [make_app_list_ann, shrink, misc.append, misc.append_aux, Aux.PD_concat_sing]
  | List ls =>
    simp only [make_app_list_ann]
    by_cases h : sum_sizes ls 0 < 2048
    · rw [if_pos h]; simp [shrink, misc.append, misc.append_aux, Aux.PD_concat_sing]
    · rw [if_neg h]; simp [shrink]
  | Append l1 l2 ih1 ih2 =>
    simp only [make_app_list_ann]
    by_cases h : (make_app_list_ann l1).2 + (make_app_list_ann l2).2 < 2048
    · rw [if_pos h]; simp [shrink, misc.append, misc.append_aux, Aux.PD_concat_sing]
    · rw [if_neg h]
      simp only [shrink]
      rw [Aux.PD_concat_append_Append, concat_append, ih1, ih2, Aux.PD_concat_append_Append,
        concat_append]

/- HOL4: Theorem str_app_list_opt_thm:
  concat (append (str_app_list_opt l)) = concat (append l) -/
theorem str_app_list_opt_thm :
    ∀ (l : misc.app_list mlstring), concat (misc.append (str_app_list_opt l)) = concat (misc.append l) :=
  Aux.PD_make_app_list_ann

/- HOL4: Theorem concat_sing[simp]:
  concat [x] = x -/
theorem concat_sing : ∀ (x : mlstring), concat [x] = x := Aux.PD_concat_sing

/- HOL4: Definition char_to_word8_def[simp]:
  char_to_word8 (c:char) = n2w (ORD c) :word8 -/
def char_to_word8 (c : char) : word8 := n2w (ORD c)

/- HOL4: Definition word8_to_char_def[simp]:
  word8_to_char (w:word8) = CHR (w2n w) : char -/
def word8_to_char (w : word8) : char := CHR (w2n w)

/- HOL4: Definition empty_ffi_def:
  empty_ffi (s:mlstring) = () -/
def empty_ffi (_ : mlstring) : Unit := ()

end mlstring

end
