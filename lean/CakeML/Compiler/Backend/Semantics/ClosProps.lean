import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Prelude.BagOrder
import CakeML.Aux.M9PartB.Observations
import CakeML.Aux.M9PartB.AppRel

/-! Translation of CakeML `compiler/backend/semantics/closPropsScript.sml`: properties of closLang and its
semantics. -/

open Classical
noncomputable section
namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

/- HOL4: (s:('c,'ffi) closSem$state) with clock := s.clock = s -/
theorem with_same_clock {s : state κ φ} : { s with clock := s.clock } = s := by
  rfl

/- HOL4: (dec_clock x y).code = y.code -/
theorem dec_clock_code {x : Nat} {y : state κ φ} : (dec_clock x y).code = y.code := by
  rfl

/- HOL4: (dec_clock x y).ffi = y.ffi -/
theorem dec_clock_ffi {x : Nat} {y : state κ φ} : (dec_clock x y).ffi = y.ffi := by
  rfl

/- HOL4: (closSem$dec_clock n s).compile_oracle = s.compile_oracle -/
theorem dec_clock_compile_oracle {n : Nat} {s : state κ φ} :
    (dec_clock n s).compile_oracle = s.compile_oracle := by
  rfl

/- HOL4: (closSem$dec_clock n s).compile = s.compile -/
theorem dec_clock_compile {n : Nat} {s : state κ φ} : (dec_clock n s).compile = s.compile := by
  rfl

/- HOL4: !(x: closSem$v) y xs ys.
     v_to_list x = SOME xs /\
     v_to_list y = SOME ys /\
     (!t l. P (Block t l) <=> EVERY P l) /\
     P x /\ P y ==>
       P (list_to_v (xs ++ ys)) -/
theorem list_to_v_EVERY_APPEND {P : v → Prop} : ∀ (x y : v) (xs ys : List v),
    v_to_list x = some xs ∧
    v_to_list y = some ys ∧
    (∀ (t : Nat) (l : List v), P (Block t l) ↔ EVERY P l) ∧
    P x ∧ P y →
      P (list_to_v (xs ++ ys)) := by
  rintro x y xs ys ⟨hx,hy,hp,hx',hy'⟩
  have aux (l : List v) (a : v) (e : v_to_list a = some l) (h : P a) : EVERY P l := by
    induction l generalizing a with
    | nil => trivial
    | cons u us ih =>
      cases a <;> try (simp [v_to_list] at e; done)
      rename_i t l
      rcases l with _|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩ <;> simp [v_to_list] at e
      rw [hp] at h
      cases ec : v_to_list c <;> simp [ec] at e
      grind only [EVERY]
  have hxs := aux xs x hx hx'
  have hys := aux ys y hy hy'
  have mk (l : List v) (h : EVERY P l) : P (list_to_v l) := by
    induction l with
    | nil => rw [list_to_v,hp]; trivial
    | cons a l ih => rw [list_to_v,hp]; exact ⟨h.1,ih h.2,trivial⟩
  apply mk
  clear hx
  induction xs <;> simp_all [EVERY]

/- HOL4: (∀x. P x) ⇔ (∀a. P (INL a)) ∧ ∀ b. P (INR b) -/
theorem forall_sum {α β : Type} {P : Sum α β → Prop} :
    (∀ x, P x) ↔ (∀ a, P (Sum.inl a)) ∧ ∀ b, P (Sum.inr b) := by
  exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h x => by cases x; apply h.1; apply h.2⟩

/- HOL4: (∀xs s1.
    (∀ys s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  exp3_alt_size ys < exp3_alt_size xs) ⇒ P1 ys s2) ⇒
    (∀args s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  LENGTH args < exp3_alt_size xs) ⇒ P2 args s2) ⇒
    P1 xs s1) ∧
  (∀args s1.
    (∀ys s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  exp3_alt_size ys < LENGTH args) ⇒ P1 ys s2) ⇒
    (∀args' s2. s2.clock ≤ s1.clock ∧ (s2.clock = s1.clock ⇒  LENGTH args' < LENGTH args) ⇒ P2 args' s2) ⇒
    P2 args s1) ⇒
  (∀(xs:closLang$exp list) (s1:('c,'ffi) closSem$state). P1 xs s1) ∧
  (∀(args:v list) (s1:('c,'ffi) closSem$state). P2 args s1) -/
theorem evaluate_better_ind {P1 : List exp → state κ φ → Prop} {P2 : List v → state κ φ → Prop} :
    (∀ (xs : List exp) (s1 : state κ φ),
      (∀ (ys : List exp) (s2 : state κ φ), s2.clock ≤ s1.clock ∧
        (s2.clock = s1.clock → exp3_alt_size ys < exp3_alt_size xs) → P1 ys s2) →
      (∀ (args : List v) (s2 : state κ φ), s2.clock ≤ s1.clock ∧
        (s2.clock = s1.clock → LENGTH args < exp3_alt_size xs) → P2 args s2) →
      P1 xs s1) ∧
    (∀ (args : List v) (s1 : state κ φ),
      (∀ (ys : List exp) (s2 : state κ φ), s2.clock ≤ s1.clock ∧
        (s2.clock = s1.clock → exp3_alt_size ys < LENGTH args) → P1 ys s2) →
      (∀ (args' : List v) (s2 : state κ φ), s2.clock ≤ s1.clock ∧
        (s2.clock = s1.clock → LENGTH args' < LENGTH args) → P2 args' s2) →
      P2 args s1) →
    (∀ (xs : List exp) (s1 : state κ φ), P1 xs s1) ∧
    (∀ (args : List v) (s1 : state κ φ), P2 args s1) := by
  rintro ⟨h1,h2⟩
  have aux (k n : Nat) :
      (∀ xs (s : state κ φ), s.clock = k → exp3_alt_size xs = n → P1 xs s) ∧
      (∀ args (s : state κ φ), s.clock = k → LENGTH args = n → P2 args s) := by
    induction k using Nat.strongRecOn generalizing n with
    | ind k ik =>
      induction n using Nat.strongRecOn with
      | ind n ih =>
        constructor
        all_goals intro xs s hs hx; first | apply h1 | apply h2
        all_goals
          intro ys t ht
          by_cases h : t.clock = k
          · first
            | exact (ih (exp3_alt_size ys) (by grind)).1 ys t h rfl
            | exact (ih (LENGTH ys) (by grind)).2 ys t h rfl
          · first
            | exact (ik t.clock (by omega) _).1 ys t rfl rfl
            | exact (ik t.clock (by omega) _).2 ys t rfl rfl
  exact ⟨fun xs s => (aux _ _).1 xs s rfl rfl, fun a s => (aux _ _).2 a s rfl rfl⟩

/- HOL4: (ref_rel R (ValueArray vs) (ValueArray ws) ⇔ LIST_REL R vs ws) ∧
  (ref_rel R (ByteArray as) (ByteArray bs) ⇔ as = bs) ∧
  (ref_rel R (Thunk ma a) (Thunk mb b) ⇔ ma = mb ∧ R a b) ∧
  (ref_rel _ _ _ = F) -/
def ref_rel {α β : Type} (R : α → β → Prop) : closSem.ref α → closSem.ref β → Prop
  | .ValueArray vs, .ValueArray ws => LIST_REL R vs ws
  | .ByteArray as, .ByteArray bs => as = bs
  | .Thunk ma a, .Thunk mb b => ma = mb ∧ R a b
  | _, _ => False

/- HOL4: (ref_rel R (ValueArray vs) y ⇔ ∃ws. y = ValueArray ws ∧ LIST_REL R vs ws) ∧
   (ref_rel R (ByteArray bs) y ⇔ y = ByteArray bs) ∧
   (ref_rel R (Thunk m a) y ⇔ ∃b. y = Thunk m b ∧ R a b) -/
theorem ref_rel_simp {α β : Type} {R : α → β → Prop} {vs : List α} {y : closSem.ref β}
    {bs : List word8} {m : thunk_mode} {a : α} :
    (ref_rel R (.ValueArray vs) y ↔ ∃ ws, y = .ValueArray ws ∧ LIST_REL R vs ws) ∧
    (ref_rel R (.ByteArray bs) y ↔ y = .ByteArray bs) ∧
    (ref_rel R (.Thunk m a) y ↔ ∃ b, y = .Thunk m b ∧ R a b) := by
  cases y <;> simp [ref_rel,eq_comm,and_assoc]

theorem Aux.list_pos{α : Type} [SizeOf α] (xs : List α) : 0 < sizeOf xs := by
  cases xs <;> simp <;> omega

theorem Aux.sizeOf_attach_snd {α β : Type} [SizeOf α] [SizeOf β] (xs : List (α × β)) :
    sizeOf (List.map (fun x : { x // x ∈ xs } => x.val.snd) xs.attach) ≤ sizeOf xs := by
  have h := closLang.Aux.sizeOf_map_snd xs
  have he : List.map (fun x : { x // x ∈ xs } => x.val.snd) xs.attach = MAP Prod.snd xs := by
    have := List.attach_map_val (l := xs) (f := Prod.snd)
    simpa [MAP] using this
  rw [he]; exact h

set_option hygiene false in
/-- Descent through `MAP SND fns` and through the members of a list. -/
macro "clos_decr" : tactic => `(tactic| (
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Aux.list_pos xs; omega)
    | (have := closLang.Aux.sizeOf_map_snd fns; simp only [MAP] at *; omega)
    | (refine Nat.lt_of_le_of_lt (closProps.Aux.sizeOf_attach_snd fns) ?_; omega)
    | (have := closLang.Aux.sizeOf_snd_mem ‹_ ∈ _›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)))

/- HOL4: (code_locs [] = []) /\
  (code_locs (x::y::xs) =
     let c1 = code_locs [x] in
     let c2 = code_locs (y::xs) in
       c1 ++ c2) /\
  (code_locs [Var _ v] = []) /\
  (code_locs [If _ x1 x2 x3] =
     let c1 = code_locs [x1] in
     let c2 = code_locs [x2] in
     let c3 = code_locs [x3] in
       c1 ++ c2 ++ c3) /\
  (code_locs [Let _ xs x2] =
     let c1 = code_locs xs in
     let c2 = code_locs [x2] in
       c1 ++ c2) /\
  (code_locs [Raise _ x1] =
     code_locs [x1]) /\
  (code_locs [Tick _ x1] =
     code_locs [x1]) /\
  (code_locs [Op _ op xs] =
     code_locs xs) /\
  (code_locs [App _ loc_opt x1 xs] =
     let c1 = code_locs [x1] in
     let c2 = code_locs xs in
         c1++c2) /\
  (code_locs [Fn _ loc_opt vs num_args x1] =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let c1 = code_locs [x1] in
       c1 ++ [loc]) /\
  (code_locs [Letrec _ loc_opt vs fns x1] =
     let loc = case loc_opt of NONE => 0 | SOME n => n in
     let c1 = code_locs (MAP SND fns) in
     let c2 = code_locs [x1] in
     c1 ++ GENLIST (λn. loc + 2*n) (LENGTH fns) ++ c2) /\
  (code_locs [Handle _ x1 x2] =
     let c1 = code_locs [x1] in
     let c2 = code_locs [x2] in
       c1 ++ c2) /\
  (code_locs [Call _ ticks dest xs] =
     code_locs xs) -/
def code_locs : List exp → List Nat
  | [] => []
  | x :: y :: xs => code_locs [x] ++ code_locs (y :: xs)
  | [.Var _ _] => []
  | [.If _ x1 x2 x3] => code_locs [x1] ++ code_locs [x2] ++ code_locs [x3]
  | [.Let _ xs x2] => code_locs xs ++ code_locs [x2]
  | [.Raise _ x1] => code_locs [x1]
  | [.Tick _ x1] => code_locs [x1]
  | [.Op _ _ xs] => code_locs xs
  | [.App _ _ x1 xs] => code_locs [x1] ++ code_locs xs
  | [.Fn _ loc_opt _ _ x1] =>
      let loc := match loc_opt with | none => 0 | some n => n
      code_locs [x1] ++ [loc]
  | [.Letrec _ loc_opt _ fns x1] =>
      let loc := match loc_opt with | none => 0 | some n => n
      code_locs (MAP Prod.snd fns) ++ GENLIST (fun n => loc + 2 * n) (LENGTH fns) ++ code_locs [x1]
  | [.Handle _ x1 x2] => code_locs [x1] ++ code_locs [x2]
  | [.Call _ _ _ xs] => code_locs xs
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: ∀x xs. code_locs (x::xs) = code_locs [x] ++ code_locs xs -/
theorem code_locs_cons : ∀ (x : exp) (xs : List exp),
    code_locs (x :: xs) = code_locs [x] ++ code_locs xs := by
  intro x xs
  cases xs with
  | nil => simp [code_locs]
  | cons => rw [code_locs]

/- HOL4: !l1 l2. code_locs (l1 ++ l2) = code_locs l1 ++ code_locs l2 -/
theorem code_locs_append : ∀ (l1 l2 : List exp),
    code_locs (l1 ++ l2) = code_locs l1 ++ code_locs l2 := by
  intro l1 l2
  induction l1 with
  | nil => simp [code_locs]
  | cons x xs ih => rw [List.cons_append, code_locs_cons, code_locs_cons x xs, ih, List.append_assoc]

/- HOL4: !xs f. code_locs (MAP f xs) = FLAT (MAP (\x. code_locs [f x]) xs) -/
theorem code_locs_map {α : Type} : ∀ (xs : List α) (f : α → exp),
    code_locs (MAP f xs) = FLAT (MAP (fun x => code_locs [f x]) xs) := by
  intro xs f
  induction xs with
  | nil => simp [MAP,code_locs,FLAT]
  | cons x xs ih => rw [show MAP f (x::xs) = f x :: MAP f xs from rfl, code_locs_cons, ih]; rfl

/- HOL4: BIGUNION (set (MAP (set ∘ code_locs ∘ (λx. [SND (SND x)])) xs)) =
    set (code_locs (MAP (SND o SND) xs)) -/
theorem BIGUNION_MAP_code_locs_SND_SND {α β : Type} {xs : List (α × β × exp)} :
    BIGUNION (LIST_TO_SET (MAP (LIST_TO_SET ∘ code_locs ∘ (fun x : α × β × exp => [x.2.2])) xs)) =
      LIST_TO_SET (code_locs (MAP (Prod.snd ∘ Prod.snd) xs)) := by
  funext x
  apply propext
  induction xs with
  | nil => simp [BIGUNION, LIST_TO_SET, MAP,code_locs]
  | cons a xs ih =>
    simp only [MAP, List.map_cons, code_locs_cons (a.2.2) (List.map _ xs), Function.comp_apply,
      BIGUNION, LIST_TO_SET, List.mem_cons, List.mem_append, or_and_right, exists_or] at *
    rw [ih]; simp [LIST_TO_SET]

/- HOL4: (contains_App_SOME max_app [] ⇔ F) /\
  (contains_App_SOME max_app (x::y::xs) ⇔
     contains_App_SOME max_app [x] ∨
     contains_App_SOME max_app (y::xs)) /\
  (contains_App_SOME max_app [Var _ v] ⇔ F) /\
  (contains_App_SOME max_app [If _ x1 x2 x3] ⇔
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app [x2] ∨
     contains_App_SOME max_app [x3]) /\
  (contains_App_SOME max_app [Let _ xs x2] ⇔
     contains_App_SOME max_app [x2] ∨
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [Raise _ x1] ⇔
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Tick _ x1] ⇔
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Op _ (ThunkOp ForceThunk) xs] ⇔
     max_app < 1 ∨
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [Op _ op xs] ⇔
     contains_App_SOME max_app xs) /\
  (contains_App_SOME max_app [App _ loc_opt x1 x2] ⇔
     IS_SOME loc_opt ∨ max_app < LENGTH x2 ∨
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app x2) /\
  (contains_App_SOME max_app [Fn _ loc vs num_args x1] ⇔
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Letrec _ loc vs fns x1] ⇔
     contains_App_SOME max_app (MAP SND fns) ∨
     contains_App_SOME max_app [x1]) /\
  (contains_App_SOME max_app [Handle _ x1 x2] ⇔
     contains_App_SOME max_app [x1] ∨
     contains_App_SOME max_app [x2]) /\
  (contains_App_SOME max_app [Call _ ticks dest xs] ⇔
     contains_App_SOME max_app xs) -/
def contains_App_SOME (max_app : Nat) : List exp → Prop
  | [] => False
  | x :: y :: xs => contains_App_SOME max_app [x] ∨ contains_App_SOME max_app (y :: xs)
  | [.Var _ _] => False
  | [.If _ x1 x2 x3] =>
      contains_App_SOME max_app [x1] ∨ contains_App_SOME max_app [x2] ∨ contains_App_SOME max_app [x3]
  | [.Let _ xs x2] => contains_App_SOME max_app [x2] ∨ contains_App_SOME max_app xs
  | [.Raise _ x1] => contains_App_SOME max_app [x1]
  | [.Tick _ x1] => contains_App_SOME max_app [x1]
  | [.Op _ (.ThunkOp .ForceThunk) xs] => max_app < 1 ∨ contains_App_SOME max_app xs
  | [.Op _ _ xs] => contains_App_SOME max_app xs
  | [.App _ loc_opt x1 x2] =>
      IS_SOME loc_opt ∨ max_app < LENGTH x2 ∨ contains_App_SOME max_app [x1] ∨
        contains_App_SOME max_app x2
  | [.Fn _ _ _ _ x1] => contains_App_SOME max_app [x1]
  | [.Letrec _ _ _ fns x1] =>
      contains_App_SOME max_app (MAP Prod.snd fns) ∨ contains_App_SOME max_app [x1]
  | [.Handle _ x1 x2] => contains_App_SOME max_app [x1] ∨ contains_App_SOME max_app [x2]
  | [.Call _ _ _ xs] => contains_App_SOME max_app xs
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: ∀ls max_app. contains_App_SOME max_app ls ⇔ EXISTS (λx. contains_App_SOME max_app [x]) ls -/
theorem contains_App_SOME_EXISTS : ∀ (ls : List exp) (max_app : Nat),
    contains_App_SOME max_app ls ↔ EXISTS (fun x => contains_App_SOME max_app [x]) ls := by
  intro ls max_app
  induction ls with
  | nil => simp [contains_App_SOME, EXISTS]
  | cons a l ih =>
    cases l with
    | nil => simp [EXISTS]
    | cons b l => rw [contains_App_SOME, ih]; rfl

/- HOL4: (every_Fn_SOME [] ⇔ T) ∧
  (every_Fn_SOME (x::y::xs) ⇔
     every_Fn_SOME [x] ∧
     every_Fn_SOME (y::xs)) ∧
  (every_Fn_SOME [Var _ v] ⇔ T) ∧
  (every_Fn_SOME [If _ x1 x2 x3] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME [x2] ∧
     every_Fn_SOME [x3]) ∧
  (every_Fn_SOME [Let _ xs x2] ⇔
     every_Fn_SOME [x2] ∧
     every_Fn_SOME xs) ∧
  (every_Fn_SOME [Raise _ x1] ⇔
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Tick _ x1] ⇔
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Op _ op xs] ⇔
     every_Fn_SOME xs) ∧
  (every_Fn_SOME [App _ loc_opt x1 x2] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME x2) ∧
  (every_Fn_SOME [Fn _ loc_opt vs num_args x1] ⇔
     IS_SOME loc_opt ∧
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Letrec _ loc_opt vs fns x1] ⇔
     IS_SOME loc_opt ∧
     every_Fn_SOME (MAP SND fns) ∧
     every_Fn_SOME [x1]) ∧
  (every_Fn_SOME [Handle _ x1 x2] ⇔
     every_Fn_SOME [x1] ∧
     every_Fn_SOME [x2]) ∧
  (every_Fn_SOME [Call _ ticks dest xs] ⇔
     every_Fn_SOME xs) -/
def every_Fn_SOME : List exp → Prop
  | [] => True
  | x :: y :: xs => every_Fn_SOME [x] ∧ every_Fn_SOME (y :: xs)
  | [.Var _ _] => True
  | [.If _ x1 x2 x3] => every_Fn_SOME [x1] ∧ every_Fn_SOME [x2] ∧ every_Fn_SOME [x3]
  | [.Let _ xs x2] => every_Fn_SOME [x2] ∧ every_Fn_SOME xs
  | [.Raise _ x1] => every_Fn_SOME [x1]
  | [.Tick _ x1] => every_Fn_SOME [x1]
  | [.Op _ _ xs] => every_Fn_SOME xs
  | [.App _ _ x1 x2] => every_Fn_SOME [x1] ∧ every_Fn_SOME x2
  | [.Fn _ loc_opt _ _ x1] => IS_SOME loc_opt ∧ every_Fn_SOME [x1]
  | [.Letrec _ loc_opt _ fns x1] =>
      IS_SOME loc_opt ∧ every_Fn_SOME (MAP Prod.snd fns) ∧ every_Fn_SOME [x1]
  | [.Handle _ x1 x2] => every_Fn_SOME [x1] ∧ every_Fn_SOME [x2]
  | [.Call _ _ _ xs] => every_Fn_SOME xs
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: ∀ls. every_Fn_SOME ls ⇔ EVERY (λx. every_Fn_SOME [x]) ls -/
theorem every_Fn_SOME_EVERY : ∀ (ls : List exp),
    every_Fn_SOME ls ↔ EVERY (fun x => every_Fn_SOME [x]) ls := by
  intro ls
  induction ls with
  | nil => simp [every_Fn_SOME, EVERY]
  | cons a l ih =>
    cases l with
    | nil => simp [EVERY]
    | cons b l => rw [every_Fn_SOME, ih]; rfl

/- HOL4: every_Fn_SOME (l1 ++ l2) ⇔ every_Fn_SOME l1 ∧ every_Fn_SOME l2 -/
theorem every_Fn_SOME_APPEND {l1 l2 : List exp} :
    every_Fn_SOME (l1 ++ l2) ↔ every_Fn_SOME l1 ∧ every_Fn_SOME l2 := by
  rw [every_Fn_SOME_EVERY, every_Fn_SOME_EVERY l1, every_Fn_SOME_EVERY l2]
  induction l1 <;> simp_all [EVERY,and_assoc]

/- HOL4: (every_Fn_vs_NONE [] ⇔ T) ∧
  (every_Fn_vs_NONE (x::y::xs) ⇔
     every_Fn_vs_NONE [x] ∧
     every_Fn_vs_NONE (y::xs)) ∧
  (every_Fn_vs_NONE [Var _ v] ⇔ T) ∧
  (every_Fn_vs_NONE [If _ x1 x2 x3] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE [x2] ∧
     every_Fn_vs_NONE [x3]) ∧
  (every_Fn_vs_NONE [Let _ xs x2] ⇔
     every_Fn_vs_NONE [x2] ∧
     every_Fn_vs_NONE xs) ∧
  (every_Fn_vs_NONE [Raise _ x1] ⇔
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Tick _ x1] ⇔
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Op _ op xs] ⇔
     every_Fn_vs_NONE xs) ∧
  (every_Fn_vs_NONE [App _ loc_opt x1 x2] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE x2) ∧
  (every_Fn_vs_NONE [Fn _ loc vs_opt num_args x1] ⇔
     IS_NONE vs_opt ∧
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Letrec _ loc vs_opt fns x1] ⇔
     IS_NONE vs_opt ∧
     every_Fn_vs_NONE (MAP SND fns) ∧
     every_Fn_vs_NONE [x1]) ∧
  (every_Fn_vs_NONE [Handle _ x1 x2] ⇔
     every_Fn_vs_NONE [x1] ∧
     every_Fn_vs_NONE [x2]) ∧
  (every_Fn_vs_NONE [Call _ ticks dest xs] ⇔
     every_Fn_vs_NONE xs) -/
def every_Fn_vs_NONE : List exp → Prop
  | [] => True
  | x :: y :: xs => every_Fn_vs_NONE [x] ∧ every_Fn_vs_NONE (y :: xs)
  | [.Var _ _] => True
  | [.If _ x1 x2 x3] => every_Fn_vs_NONE [x1] ∧ every_Fn_vs_NONE [x2] ∧ every_Fn_vs_NONE [x3]
  | [.Let _ xs x2] => every_Fn_vs_NONE [x2] ∧ every_Fn_vs_NONE xs
  | [.Raise _ x1] => every_Fn_vs_NONE [x1]
  | [.Tick _ x1] => every_Fn_vs_NONE [x1]
  | [.Op _ _ xs] => every_Fn_vs_NONE xs
  | [.App _ _ x1 x2] => every_Fn_vs_NONE [x1] ∧ every_Fn_vs_NONE x2
  | [.Fn _ _ vs_opt _ x1] => IS_NONE vs_opt ∧ every_Fn_vs_NONE [x1]
  | [.Letrec _ _ vs_opt fns x1] =>
      IS_NONE vs_opt ∧ every_Fn_vs_NONE (MAP Prod.snd fns) ∧ every_Fn_vs_NONE [x1]
  | [.Handle _ x1 x2] => every_Fn_vs_NONE [x1] ∧ every_Fn_vs_NONE [x2]
  | [.Call _ _ _ xs] => every_Fn_vs_NONE xs
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: ∀ls. every_Fn_vs_NONE ls ⇔ EVERY (λx. every_Fn_vs_NONE [x]) ls -/
theorem every_Fn_vs_NONE_EVERY : ∀ (ls : List exp),
    every_Fn_vs_NONE ls ↔ EVERY (fun x => every_Fn_vs_NONE [x]) ls := by
  intro ls
  induction ls with
  | nil => simp [every_Fn_vs_NONE, EVERY]
  | cons a l ih =>
    cases l with
    | nil => simp [EVERY]
    | cons b l => rw [every_Fn_vs_NONE, ih]; rfl

/- HOL4: every_Fn_vs_NONE ls ⇒ every_Fn_vs_NONE (TAKE n ls) -/
theorem IMP_every_Fn_vs_NONE_TAKE {ls : List exp} {n : Nat} :
    every_Fn_vs_NONE ls → every_Fn_vs_NONE (TAKE n ls) := by
  rw [every_Fn_vs_NONE_EVERY, every_Fn_vs_NONE_EVERY]
  induction ls generalizing n with
  | nil => simp [TAKE, EVERY]
  | cons a l ih =>
    cases n with
    | zero => simp [TAKE, EVERY]
    | succ n => exact fun h => ⟨h.1,ih h.2⟩

/- HOL4: every_Fn_vs_NONE (l1 ++ l2) ⇔ every_Fn_vs_NONE l1 ∧ every_Fn_vs_NONE l2 -/
theorem every_Fn_vs_NONE_APPEND {l1 l2 : List exp} :
    every_Fn_vs_NONE (l1 ++ l2) ↔ every_Fn_vs_NONE l1 ∧ every_Fn_vs_NONE l2 := by
  rw [every_Fn_vs_NONE_EVERY, every_Fn_vs_NONE_EVERY l1, every_Fn_vs_NONE_EVERY l2]
  induction l1 <;> simp_all [EVERY,and_assoc]

/- HOL4: (every_Fn_vs_SOME [] ⇔ T) ∧
  (every_Fn_vs_SOME (x::y::xs) ⇔
     every_Fn_vs_SOME [x] ∧
     every_Fn_vs_SOME (y::xs)) ∧
  (every_Fn_vs_SOME [Var _ v] ⇔ T) ∧
  (every_Fn_vs_SOME [If _ x1 x2 x3] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME [x2] ∧
     every_Fn_vs_SOME [x3]) ∧
  (every_Fn_vs_SOME [Let _ xs x2] ⇔
     every_Fn_vs_SOME [x2] ∧
     every_Fn_vs_SOME xs) ∧
  (every_Fn_vs_SOME [Raise _ x1] ⇔
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Tick _ x1] ⇔
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Op _ op xs] ⇔
     every_Fn_vs_SOME xs) ∧
  (every_Fn_vs_SOME [App _ loc_opt x1 x2] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME x2) ∧
  (every_Fn_vs_SOME [Fn _ loc vs_opt num_args x1] ⇔
     IS_SOME vs_opt ∧
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Letrec _ loc vs_opt fns x1] ⇔
     IS_SOME vs_opt ∧
     every_Fn_vs_SOME (MAP SND fns) ∧
     every_Fn_vs_SOME [x1]) ∧
  (every_Fn_vs_SOME [Handle _ x1 x2] ⇔
     every_Fn_vs_SOME [x1] ∧
     every_Fn_vs_SOME [x2]) ∧
  (every_Fn_vs_SOME [Call _ ticks dest xs] ⇔
     every_Fn_vs_SOME xs) -/
def every_Fn_vs_SOME : List exp → Prop
  | [] => True
  | x :: y :: xs => every_Fn_vs_SOME [x] ∧ every_Fn_vs_SOME (y :: xs)
  | [.Var _ _] => True
  | [.If _ x1 x2 x3] => every_Fn_vs_SOME [x1] ∧ every_Fn_vs_SOME [x2] ∧ every_Fn_vs_SOME [x3]
  | [.Let _ xs x2] => every_Fn_vs_SOME [x2] ∧ every_Fn_vs_SOME xs
  | [.Raise _ x1] => every_Fn_vs_SOME [x1]
  | [.Tick _ x1] => every_Fn_vs_SOME [x1]
  | [.Op _ _ xs] => every_Fn_vs_SOME xs
  | [.App _ _ x1 x2] => every_Fn_vs_SOME [x1] ∧ every_Fn_vs_SOME x2
  | [.Fn _ _ vs_opt _ x1] => IS_SOME vs_opt ∧ every_Fn_vs_SOME [x1]
  | [.Letrec _ _ vs_opt fns x1] =>
      IS_SOME vs_opt ∧ every_Fn_vs_SOME (MAP Prod.snd fns) ∧ every_Fn_vs_SOME [x1]
  | [.Handle _ x1 x2] => every_Fn_vs_SOME [x1] ∧ every_Fn_vs_SOME [x2]
  | [.Call _ _ _ xs] => every_Fn_vs_SOME xs
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: ∀ls. every_Fn_vs_SOME ls ⇔ EVERY (λx. every_Fn_vs_SOME [x]) ls -/
theorem every_Fn_vs_SOME_EVERY : ∀ (ls : List exp),
    every_Fn_vs_SOME ls ↔ EVERY (fun x => every_Fn_vs_SOME [x]) ls := by
  intro ls
  induction ls with
  | nil => simp [every_Fn_vs_SOME, EVERY]
  | cons a l ih =>
    cases l with
    | nil => simp [EVERY]
    | cons b l => rw [every_Fn_vs_SOME, ih]; rfl

/- HOL4: every_Fn_vs_SOME (l1 ++ l2) ⇔ every_Fn_vs_SOME l1 ∧ every_Fn_vs_SOME l2 -/
theorem every_Fn_vs_SOME_APPEND {l1 l2 : List exp} :
    every_Fn_vs_SOME (l1 ++ l2) ↔ every_Fn_vs_SOME l1 ∧ every_Fn_vs_SOME l2 := by
  rw [every_Fn_vs_SOME_EVERY, every_Fn_vs_SOME_EVERY l1, every_Fn_vs_SOME_EVERY l2]
  induction l1 <;> simp_all [EVERY,and_assoc]

/- HOL4: (no_mti (Var t n) = T) ∧
  (no_mti (If t e1 e2 e3) <=>
    no_mti e1 /\
    no_mti e2 /\
    no_mti e3) ∧
  (no_mti (Let t es e) <=>
    EVERY no_mti es /\
    no_mti e) ∧
  (no_mti (Raise t e) <=>
    no_mti e) ∧
  (no_mti (Handle t e1 e2) <=>
    no_mti e1 /\
    no_mti e2) ∧
  (no_mti (Tick t e) <=>
    no_mti e) ∧
  (no_mti (Call t ticks n es) = F) /\
  (no_mti (App t opt e es) <=>
    LENGTH es = 1 /\ opt = NONE /\
    EVERY no_mti es /\
    no_mti e) ∧
  (no_mti (Fn t opt1 opt2 num_args e) <=>
    num_args = 1 /\ opt1 = NONE /\ opt2 = NONE /\
    no_mti e) /\
  (no_mti (Letrec t opt1 opt2 funs e) <=>
    no_mti e /\ opt1 = NONE /\ opt2 = NONE /\
    EVERY (\x. FST x = 1 /\ no_mti (SND x)) funs) ∧
  (no_mti (closLang$Op t op es) <=>
    EVERY no_mti es) -/
def no_mti : exp → Prop
  | .Var _ _ => True
  | .If _ e1 e2 e3 => no_mti e1 ∧ no_mti e2 ∧ no_mti e3
  | .Let _ es e => (∀ x ∈ es, no_mti x) ∧ no_mti e
  | .Raise _ e => no_mti e
  | .Handle _ e1 e2 => no_mti e1 ∧ no_mti e2
  | .Tick _ e => no_mti e
  | .Call _ _ _ _ => False
  | .App _ opt e es => LENGTH es = 1 ∧ opt = none ∧ (∀ x ∈ es, no_mti x) ∧ no_mti e
  | .Fn _ opt1 opt2 num_args e => num_args = 1 ∧ opt1 = none ∧ opt2 = none ∧ no_mti e
  | .Letrec _ opt1 opt2 funs e =>
      no_mti e ∧ opt1 = none ∧ opt2 = none ∧ ∀ x ∈ funs, x.1 = 1 ∧ no_mti x.2
  | .Op _ _ es => ∀ x ∈ es, no_mti x
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: (fv n [] <=> F) /\
  (fv n ((x:closLang$exp)::y::xs) <=>
     fv n [x] \/ fv n (y::xs)) /\
  (fv n [Var _ v] <=> (n = v)) /\
  (fv n [If _ x1 x2 x3] <=>
     fv n [x1] \/ fv n [x2] \/ fv n [x3]) /\
  (fv n [Let _ xs x2] <=>
     fv n xs \/ fv (n + LENGTH xs) [x2]) /\
  (fv n [Raise _ x1] <=> fv n [x1]) /\
  (fv n [Tick _ x1] <=> fv n [x1]) /\
  (fv n [Op _ op xs] <=> fv n xs) /\
  (fv n [App _ loc_opt x1 x2] <=>
     fv n [x1] \/ fv n x2) /\
  (fv n [Fn _ loc vs num_args x1] <=>
     fv (n + num_args) [x1]) /\
  (fv n [Letrec _ loc vs fns x1] <=>
     EXISTS (\(num_args, x). fv (n + num_args + LENGTH fns) [x]) fns \/ fv (n + LENGTH fns) [x1]) /\
  (fv n [Handle _ x1 x2] <=>
     fv n [x1] \/ fv (n+1) [x2]) /\
  (fv n [Call _ ticks dest xs] <=> fv n xs) -/
def fv (n : Nat) : List exp → Prop
  | [] => False
  | x :: y :: xs => fv n [x] ∨ fv n (y :: xs)
  | [.Var _ v] => n = v
  | [.If _ x1 x2 x3] => fv n [x1] ∨ fv n [x2] ∨ fv n [x3]
  | [.Let _ xs x2] => fv n xs ∨ fv (n + LENGTH xs) [x2]
  | [.Raise _ x1] => fv n [x1]
  | [.Tick _ x1] => fv n [x1]
  | [.Op _ _ xs] => fv n xs
  | [.App _ _ x1 x2] => fv n [x1] ∨ fv n x2
  | [.Fn _ _ _ num_args x1] => fv (n + num_args) [x1]
  | [.Letrec _ _ _ fns x1] =>
      (∃ p, ∃ _ : p ∈ fns, fv (n + p.1 + LENGTH fns) [p.2]) ∨ fv (n + LENGTH fns) [x1]
  | [.Handle _ x1 x2] => fv n [x1] ∨ fv (n + 1) [x2]
  | [.Call _ _ _ xs] => fv n xs
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: ∀v l1. fv v (l1 ++ l2) ⇔ fv v l1 ∨ fv v l2 -/
theorem fv_append {l2 : List exp} : ∀ (v : Nat) (l1 : List exp),
    fv v (l1 ++ l2) ↔ fv v l1 ∨ fv v l2 := by
  intro v l1
  have hc (a : exp) (l : List exp) : fv v (a::l) ↔ fv v [a] ∨ fv v l := by
    cases l <;> simp [fv]
  induction l1 with
  | nil => simp [fv]
  | cons a l ih =>
    rw [List.cons_append, hc a (l ++ l2), hc a l]
    exact (or_congr Iff.rfl ih).trans or_assoc.symm

/- HOL4: fv v [] ⇔ F -/
theorem fv_nil {v : Nat} : fv v [] ↔ False := by
  rw [fv]

/- HOL4: fv1 v e = fv v [e] -/
def fv1 (n : Nat) (e : exp) : Prop := fv n [e]

/- HOL4: ∀v e. fv v [e] ⇔ fv1 v e -/
theorem fv1_intro : ∀ (v : Nat) (e : exp), fv v [e] ↔ fv1 v e := by
  intros; rfl

/- HOL4: (∀y xs x n. fv n (x::y::xs) ⇔ fv1 n x ∨ fv n (y::xs)) ∧ (∀v0 v n. fv1 n (Var v0 v) ⇔ n = v) ∧
  (∀x3 x2 x1 v1 n. fv1 n (If v1 x1 x2 x3) ⇔ fv1 n x1 ∨ fv1 n x2 ∨ fv1 n x3) ∧
  (∀xs x2 v2 n. fv1 n (Let v2 xs x2) ⇔ fv n xs ∨ fv1 (n + LENGTH xs) x2) ∧ (∀x1 v3 n. fv1 n (Raise v3 x1) ⇔ fv1 n x1) ∧
  (∀x1 v4 n. fv1 n (Tick v4 x1) ⇔ fv1 n x1) ∧ (∀xs v5 op n. fv1 n (Op v5 op xs) ⇔ fv n xs) ∧
  (∀x2 x1 v6 n loc_opt. fv1 n (App v6 loc_opt x1 x2) ⇔ fv1 n x1 ∨ fv n x2) ∧
  (∀x1 vs v7 num_args n loc. fv1 n (Fn v7 loc vs num_args x1) ⇔ fv1 (n + num_args) x1) ∧
  (∀x1 vs v8 n loc fns.
     fv1 n (Letrec v8 loc vs fns x1) ⇔
     EXISTS (λ(num_args,x). fv1 (n + num_args + LENGTH fns) x) fns ∨ fv1 (n + LENGTH fns) x1) ∧
  (∀x2 x1 v9 n. fv1 n (Handle v9 x1 x2) ⇔ fv1 n x1 ∨ fv1 (n + 1) x2) ∧
  ∀xs v10 ticks n dest. fv1 n (Call v10 ticks dest xs) ⇔ fv n xs -/
theorem fv1_thm :
    (∀ (y : exp) (xs : List exp) (x : exp) (n : Nat), fv n (x :: y :: xs) ↔ fv1 n x ∨ fv n (y :: xs)) ∧
    (∀ (v0 : tra) (v n : Nat), fv1 n (.Var v0 v) ↔ n = v) ∧
    (∀ (x3 x2 x1 : exp) (v1 : tra) (n : Nat),
      fv1 n (.If v1 x1 x2 x3) ↔ fv1 n x1 ∨ fv1 n x2 ∨ fv1 n x3) ∧
    (∀ (xs : List exp) (x2 : exp) (v2 : tra) (n : Nat),
      fv1 n (.Let v2 xs x2) ↔ fv n xs ∨ fv1 (n + LENGTH xs) x2) ∧
    (∀ (x1 : exp) (v3 : tra) (n : Nat), fv1 n (.Raise v3 x1) ↔ fv1 n x1) ∧
    (∀ (x1 : exp) (v4 : tra) (n : Nat), fv1 n (.Tick v4 x1) ↔ fv1 n x1) ∧
    (∀ (xs : List exp) (v5 : tra) (op : closLang.op) (n : Nat), fv1 n (.Op v5 op xs) ↔ fv n xs) ∧
    (∀ (x2 : List exp) (x1 : exp) (v6 : tra) (n : Nat) (loc_opt : Option Nat),
      fv1 n (.App v6 loc_opt x1 x2) ↔ fv1 n x1 ∨ fv n x2) ∧
    (∀ (x1 : exp) (vs : Option (List Nat)) (v7 : mlstring.mlstring) (num_args n : Nat) (loc : Option Nat),
      fv1 n (.Fn v7 loc vs num_args x1) ↔ fv1 (n + num_args) x1) ∧
    (∀ (x1 : exp) (vs : Option (List Nat)) (v8 : List mlstring.mlstring) (n : Nat) (loc : Option Nat)
        (fns : List (Nat × exp)),
      fv1 n (.Letrec v8 loc vs fns x1) ↔
        EXISTS (fun p : Nat × exp => fv1 (n + p.1 + LENGTH fns) p.2) fns ∨ fv1 (n + LENGTH fns) x1) ∧
    (∀ (x2 x1 : exp) (v9 : tra) (n : Nat), fv1 n (.Handle v9 x1 x2) ↔ fv1 n x1 ∨ fv1 (n + 1) x2) ∧
    ∀ (xs : List exp) (v10 : tra) (ticks n dest : Nat), fv1 n (.Call v10 ticks dest xs) ↔ fv n xs := by
  have he (P : Nat × exp → Prop) (l : List (Nat × exp)) :
      EXISTS P l ↔ ∃ x, x ∈ l ∧ P x := by
    induction l <;> simp_all [EXISTS, or_and_right, exists_or]
  repeat' apply And.intro
  all_goals intros; simp only [fv1, fv,he]
  apply or_congr_left
  constructor
  · rintro ⟨p,h,k⟩; exact ⟨p,h,k⟩
  · rintro ⟨p,h,k⟩; exact ⟨p,h,k⟩

/- HOL4: fv v (x::xs) ⇔ fv1 v x ∨ fv v xs -/
theorem fv_cons {v : Nat} {x : exp} {xs : List exp} : fv v (x :: xs) ↔ fv1 v x ∨ fv v xs := by
  cases xs <;> simp [fv1,fv]

/- HOL4: ∀ls. fv v ls ⇔ EXISTS (fv1 v) ls -/
theorem fv_exists {v : Nat} : ∀ (ls : List exp), fv v ls ↔ EXISTS (fv1 v) ls := by
  intro ls
  induction ls with
  | nil => simp [fv, EXISTS]
  | cons x xs ih => rw [fv_cons, ih, EXISTS]

/- HOL4: ∀l x f. fv x (MAPi f l) ⇔ ∃n. n < LENGTH l ∧ fv x [f n (EL n l)] -/
theorem fv_MAPi {α : Type} [Nonempty α] : ∀ (l : List α) (x : Nat) (f : Nat → α → exp),
    fv x (MAPi f l) ↔ ∃ n, n < LENGTH l ∧ fv x [f n (EL n l)] := by
  intro l x f
  induction l generalizing f with
  | nil => simp [MAPi, fv, LENGTH]
  | cons a l ih =>
    rw [MAPi, fv_cons, ih]
    constructor
    · rintro (h|⟨n,hn,h⟩)
      · exact ⟨0, Nat.succ_pos _,h⟩
      · exact ⟨n+1,Nat.succ_lt_succ hn,h⟩
    · rintro ⟨_|n,hn,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n,Nat.lt_of_succ_lt_succ hn,h⟩

/- HOL4: ∀n. fv v (GENLIST (Var tra) n) ⇔ v < n -/
theorem fv_GENLIST_Var {v : Nat} {t : tra} : ∀ (n : Nat), fv v (GENLIST (exp.Var t) n) ↔ v < n := by
  have sn (a : exp) (l : List exp) : SNOC a l = l ++ [a] := by
    induction l <;> simp_all [SNOC]
  intro n
  induction n with
  | zero => simp [GENLIST,fv]
  | succ n ih => rw [GENLIST, sn, fv_append, ih, fv]; omega

/- HOL4: fv n (REPLICATE m e) ⇔ 0 < m ∧ fv1 n e -/
theorem fv_REPLICATE {n m : Nat} {e : exp} : fv n (REPLICATE m e) ↔ 0 < m ∧ fv1 n e := by
  induction m with
  | zero => simp [REPLICATE, fv]
  | succ m ih => rw [REPLICATE, fv_cons, ih]; simp

/- HOL4: ∀op ls s e.
     do_app op ls s = Rerr e ⇒
     (op ≠ BlockOp Equal ⇒ ∃a. e = Rabort a) -/
end closProps

namespace Aux.M9PartB
open closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

theorem appFacts {κ φ : Type} (op : closLang.op) (vs : List v) (s : state κ φ) :
    match do_app op vs s with
    | Rerr e => e = Rabort Rtype_error ∨ ∃ f i, e = Rabort (Rffi_error f) ∧ op = closLang.op.FFI i
    | Rval (_,t) => isPREFIX s.ffi.io_events t.ffi.io_events := by
  have hp (l : List io_event) : isPREFIX l l := by
    induction l <;> simp_all [isPREFIX]
  have ha (l : List io_event) (x : io_event) : isPREFIX l (l ++ [x]) := by
    induction l <;> simp_all [isPREFIX]
  have hf (n : mlstring.mlstring) (conf bs : List word8) (t : ffi_state φ) (ys : List word8)
      (h : call_FFI s.ffi (ExtCall n) conf bs = .FFI_return t ys) :
      isPREFIX s.ffi.io_events t.io_events := by
    unfold call_FFI at h
    repeat' split at h
    all_goals first | contradiction | (cases h; first | apply hp | apply ha)
  generalize h : do_app op vs s = r
  unfold do_app at h
  dsimp only at h
  split at h
  all_goals
    repeat' first
      | (cases h; exact Or.inl rfl)
      | (cases h; exact hp _)
      | (cases h; exact Or.inr ⟨_,_,rfl,rfl⟩)
      | (cases h; solve_by_elim [hf])
      | split at h

def withData {κ δ φ : Type} (s : state κ φ) (t : state δ φ) : state δ φ :=
  { t with refs := s.refs, globals := s.globals, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle }

theorem appTransport {κ δ φ : Type} (op : closLang.op) (vs : List v) (s : state κ φ) (t : state δ φ) :
    do_app op vs (withData s t) =
      semanticPrimitivesProps.map_result (fun p => (p.1, withData p.2 t)) I (do_app op vs s) := by
  unfold do_app
  dsimp only [withData]
  repeat' first | rfl | split

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

theorem do_app_err : ∀ (op : closLang.op) (ls : List v) (s : state κ φ) (e : error_result v),
    do_app op ls s = Rerr e →
    (op ≠ BlockOp block_op.Equal → ∃ a, e = Rabort a) := by
  intro op l s e h _
  have ht := Aux.M9PartB.appFacts op l s
  rw [h] at ht
  rcases ht with rfl|⟨f,i,rfl,_⟩ <;> exact ⟨_,rfl⟩

/- HOL4: closSem$Boolv b1 = Boolv b2 ⇔ b1 = b2 -/
theorem Boolv_11 {b1 b2 : Prop} : closSem.Boolv b1 = closSem.Boolv b2 ↔ b1 = b2 := by
  by_cases h : b1 <;> by_cases k : b2 <;> simp [Boolv,h,k,true_tag,false_tag]

/- HOL4: (∀x y.
    (case do_cmp x y of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error) =
    (case do_cmp y x of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error)) ∧
  (∀x y.
    (case do_cmp_list x y of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error) =
    (case do_cmp_list y x of Cmp_val n => Eq_val (n = 0) | _ => Eq_type_error)) -/
theorem do_cmp_eq_sym :
    (∀ (x y : v),
      (match do_cmp x y with
       | .Cmp_val n => semanticPrimitives.eq_result.Eq_val (n = 0)
       | _ => semanticPrimitives.eq_result.Eq_type_error) =
      (match do_cmp y x with
       | .Cmp_val n => semanticPrimitives.eq_result.Eq_val (n = 0)
       | _ => semanticPrimitives.eq_result.Eq_type_error)) ∧
    (∀ (x y : List v),
      (match do_cmp_list x y with
       | .Cmp_val n => semanticPrimitives.eq_result.Eq_val (n = 0)
       | _ => semanticPrimitives.eq_result.Eq_type_error) =
      (match do_cmp_list y x with
       | .Cmp_val n => semanticPrimitives.eq_result.Eq_val (n = 0)
       | _ => semanticPrimitives.eq_result.Eq_type_error)) := by
  have hz (i j : Int) : semanticPrimitives.compare_int i j = 0 ↔ i = j := by
    unfold semanticPrimitives.compare_int; split <;> (try split) <;> omega
  have hv (p q : Prop) : semanticPrimitives.Eq_val p = semanticPrimitives.Eq_val q ↔ (p ↔ q) := by simp
  have href (b c : Prop) (i j : Nat) :
      (if b ∧ c then semanticPrimitives.Cmp_val (if i = j then 0 else 1) else semanticPrimitives.Cmp_type_error) =
      (if c ∧ b then semanticPrimitives.Cmp_val (if j = i then 0 else 1) else semanticPrimitives.Cmp_type_error) := by
    by_cases hb : b <;> by_cases hc : c <;> simp [hb,hc,eq_comm]
  apply do_cmp.mutual_induct
  all_goals
    intros
    conv => lhs; first | rw [do_cmp.eq_def] | rw [do_cmp_list.eq_def]
    conv => rhs; first | rw [do_cmp.eq_def] | rw [do_cmp_list.eq_def]
    try rfl
  all_goals
    try simp only [semanticPrimitives.compare_lit,hv,hz]
    try (rw [href]; done)
  all_goals grind (splits := 20) only

/- HOL4: ∀l1 l2 l3 l4.
     LENGTH l1 = LENGTH l2 ∧ LENGTH l3 = LENGTH l4 ∧
     LIST_REL (λp1 p2. UNCURRY do_cmp p1 = UNCURRY do_cmp p2) (ZIP(l1,l2)) (ZIP(l3,l4)) ⇒
     closSem$do_cmp_list l1 l2 = do_cmp_list l3 l4 -/
theorem do_cmp_list_rel : ∀ (l1 l2 l3 l4 : List v),
    LENGTH l1 = LENGTH l2 ∧ LENGTH l3 = LENGTH l4 ∧
    LIST_REL (fun p1 p2 => UNCURRY do_cmp p1 = UNCURRY do_cmp p2) (ZIP (l1, l2)) (ZIP (l3, l4)) →
    closSem.do_cmp_list l1 l2 = closSem.do_cmp_list l3 l4 := by
  intro l1 l2 l3 l4
  induction l1 generalizing l2 l3 l4 with
  | nil =>
    cases l2 <;> cases l3 <;> cases l4 <;> simp [LENGTH,ZIP,LIST_REL,do_cmp_list]
  | cons x xs ih =>
    cases l2 <;> cases l3 <;> cases l4 <;> simp [LENGTH,ZIP,LIST_REL,UNCURRY]
    rintro e f h r
    rw [do_cmp_list,do_cmp_list,h,ih _ _ _ ⟨e,f,r⟩]

/- HOL4: (∀p_1 p_1' p_2. case evaluate (p_1,p_1',p_2) of (Rval res,s1) => LENGTH p_1 = LENGTH res | (Rerr v7,s1) => T) ∧
  ∀v0 v1 v2 v3. case evaluate_app v0 v1 v2 v3 of (Rval res,s1) => LENGTH res = 1 | (Rerr v7,s1) => T -/
theorem evaluate_LENGTH :
    (∀ (p_1 : List exp) (p_1' : List v) (p_2 : state κ φ),
      match evaluate (p_1, p_1', p_2) with
      | (.Rval res, _) => LENGTH p_1 = LENGTH res
      | (.Rerr _, _) => True) ∧
    ∀ (v0 : Option Nat) (v1 : v) (v2 : List v) (v3 : state κ φ),
      match evaluate_app v0 v1 v2 v3 with
      | (.Rval res, _) => LENGTH res = 1
      | (.Rerr _, _) => True := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have H : (∀ (x : List exp × List v × state κ φ), ∀ vs t, evaluate x = (Rval vs,t) → LENGTH x.1 = LENGTH vs) ∧
      (∀ l f a (s : state κ φ), ∀ vs t, evaluate_app l f a s = (Rval vs,t) → LENGTH vs = 1) := by
    apply evaluate.mutual_induct
    all_goals
      intros
      rename_i h
      first | rw [evaluate.eq_def] at h | rw [evaluate_app.eq_def] at h
      try simp only [he] at *
      try grind (splits := 12) only [fix_clock_evaluate,List.length_cons,List.length_nil]
    rename_i hp hn _ vs t
    apply False.elim
    apply hn vs t
    simpa only [if_pos hp] using h
  constructor
  · intro xs env s
    rcases h : evaluate (xs,env,s) with ⟨vs|e,t⟩
    · exact H.1 _ vs t h
    · trivial
  · intro l f a s
    rcases h : evaluate_app l f a s with ⟨vs|e,t⟩
    · exact H.2 _ _ _ _ vs t h
    · trivial

/- HOL4: (evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res) -/
theorem evaluate_IMP_LENGTH {xs : List exp} {s : List v} {env s1 : state κ φ} {res : List v} :
    evaluate (xs, s, env) = (Rval res, s1) → LENGTH xs = LENGTH res := by
  intro h
  have hh := evaluate_LENGTH.1 xs s env
  rw [h] at hh
  exact hh

/- HOL4: (evaluate_app x1 x2 x3 x4 = (Rval res,s1)) ==> (LENGTH res = 1) -/
theorem evaluate_app_IMP_LENGTH {x1 : Option Nat} {x2 : v} {x3 : List v} {x4 s1 : state κ φ}
    {res : List v} : evaluate_app x1 x2 x3 x4 = (Rval res, s1) → LENGTH res = 1 := by
  intro h
  have hh := evaluate_LENGTH.2 x1 x2 x3 x4
  rw [h] at hh
  exact hh

/- HOL4: (evaluate ([x],s,env) = (Rval r,s2)) ==> ?r1. r = [r1] -/
theorem evaluate_SING {x : exp} {s : List v} {env s2 : state κ φ} {r : List v} :
    evaluate ([x], s, env) = (Rval r, s2) → ∃ r1, r = [r1] := by
  intro h
  have e := evaluate_IMP_LENGTH h
  exact List.length_eq_one_iff.mp e.symm

/- HOL4: evaluate (x::xs,env,s) =
      case evaluate ([x],env,s) of
      | (Rval v,s2) =>
         (case evaluate (xs,env,s2) of
          | (Rval vs,s1) => (Rval (HD v::vs),s1)
          | t => t)
      | t => t -/
theorem evaluate_CONS {x : exp} {xs : List exp} {env : List v} {s : state κ φ} :
    evaluate (x :: xs, env, s) =
      match evaluate ([x], env, s) with
      | (.Rval w, s2) =>
        (match evaluate (xs, env, s2) with
         | (.Rval vs, s1) => (Rval (HD w :: vs), s1)
         | t => t)
      | t => t := by
  cases xs with
  | nil =>
    cases h : evaluate ([x],env,s) with
    | mk r t =>
      cases r with
      | Rerr => rfl
      | Rval w =>
        obtain ⟨a,rfl⟩ := evaluate_SING h
        simp [evaluate_def.1, HD]
  | cons y ys =>
    rw [evaluate_def.2.1]
    grind only

/- HOL4: !xs ys env s.
    evaluate (xs ++ ys,env,s) =
      case evaluate (xs,env,s) of
        (Rval vs,s2) =>
          (case evaluate (ys,env,s2) of
             (Rval ws,s1) => (Rval (vs ++ ws),s1)
           | (Rerr v8,s1) => (Rerr v8,s1))
      | (Rerr v10,s2) => (Rerr v10,s2) -/
theorem evaluate_APPEND : ∀ (xs ys : List exp) (env : List v) (s : state κ φ),
    evaluate (xs ++ ys, env, s) =
      match evaluate (xs, env, s) with
      | (.Rval vs, s2) =>
        (match evaluate (ys, env, s2) with
         | (.Rval ws, s1) => (Rval (vs ++ ws), s1)
         | (.Rerr v8, s1) => (Rerr v8, s1))
      | (.Rerr v10, s2) => (Rerr v10, s2) := by
  intro xs ys env s
  induction xs generalizing s with
  | nil => rw [List.nil_append,evaluate_def.1]; grind only
  | cons x xs ih =>
    rw [List.cons_append,evaluate_CONS,evaluate_CONS (x := x) (xs := xs)]
    rcases evaluate ([x],env,s) with ⟨w|e,t⟩
    · simp only [ih]
      rcases evaluate (xs,env,t) with ⟨v|e,u⟩
      · dsimp only
        rcases evaluate (ys,env,u) with ⟨_|_,_⟩ <;> rfl
      · rfl
    · rfl

/- HOL4: !xs env s x.
      evaluate (SNOC x xs,env,s) =
      case evaluate (xs,env,s) of
      | (Rval vs,s2) =>
         (case evaluate ([x],env,s2) of
          | (Rval v,s1) => (Rval (vs ++ v),s1)
          | t => t)
      | t => t -/
theorem evaluate_SNOC : ∀ (xs : List exp) (env : List v) (s : state κ φ) (x : exp),
    evaluate (SNOC x xs, env, s) =
      match evaluate (xs, env, s) with
      | (.Rval vs, s2) =>
        (match evaluate ([x], env, s2) with
         | (.Rval w, s1) => (Rval (vs ++ w), s1)
         | t => t)
      | t => t := by
  intro xs env s x
  have sn : SNOC x xs = xs ++ [x] := by induction xs <;> simp_all [SNOC]
  rw [sn,evaluate_APPEND]
  grind only

/- HOL4: do_install vs s = (res,s') ⇒
   s'.max_app = s.max_app ∧
   s'.ffi = s.ffi -/
theorem do_install_const {vs : List v} {s s' : state κ φ} {res : result (List exp) v} :
    do_install vs s = (res, s') → s'.max_app = s.max_app ∧ s'.ffi = s.ffi := by
  intro h
  unfold do_install at h
  dsimp only at h
  repeat' split at h
  all_goals injection h with _ he; subst s'; exact ⟨rfl,rfl⟩

/- HOL4: (evaluate (xs,env,s) = (res,s1)) ==>
      (s1.max_app = s.max_app) -/
theorem evaluate_const {xs : List exp} {env : List v} {s s1 : state κ φ} {res : result (List v) v} :
    evaluate (xs, env, s) = (res, s1) → s1.max_app = s.max_app := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have H : (∀ (x : List exp × List v × state κ φ), ∀ r t, evaluate x = (r,t) → t.max_app = x.2.2.max_app) ∧
      (∀ l f a (s : state κ φ), ∀ r t, evaluate_app l f a s = (r,t) → t.max_app = s.max_app) := by
    apply evaluate.mutual_induct
    all_goals
      intros
      rename_i h
      first | rw [evaluate.eq_def] at h | rw [evaluate_app.eq_def] at h
      try simp only [he] at *
      try grind (splits := 12) only [fix_clock_evaluate,dec_clock,do_app_const,do_install_const]
    rename_i ha _ _ _
    have := (do_app_const ha).2.1
    grind only [fix_clock_evaluate]
  exact H.1 _ _ _

/- HOL4: (evaluate_app x1 x2 x3 x4 = (res,s1)) ==>
      (s1.max_app = x4.max_app) -/
theorem evaluate_app_const {x1 : Option Nat} {x2 : v} {x3 : List v} {x4 s1 : state κ φ}
    {res : result (List v) v} : evaluate_app x1 x2 x3 x4 = (res, s1) → s1.max_app = x4.max_app := by
  have evaluate_app_rw : ∀ (args : List v) (loc_opt : Option Nat) (f : v) (s : state κ φ),
        args ≠ [] →
        evaluate_app loc_opt f args s =
          match dest_closure s.max_app loc_opt f args with
          | none => (Rerr (Rabort Rtype_error), s)
          | some (.Partial_app w) =>
            if s.clock < LENGTH args then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
            else (Rval [w], dec_clock (LENGTH args) s)
          | some (.Full_app e env rest_args) =>
            if s.clock < LENGTH args - LENGTH rest_args then
              (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
            else
              match evaluate ([e], env, dec_clock (LENGTH args - LENGTH rest_args) s) with
              | (.Rval [w], s1) => evaluate_app loc_opt w rest_args s1
              | res => res := by
    intro args l f s h
    cases args with
    | nil => contradiction
    | cons a as =>
      rw [evaluate_app.eq_def]
      grind (splits := 15) only [fix_clock_evaluate]
  induction x3 using (_root_.measure (fun l : List v => l.length)).wf.induction generalizing x1 x2 x4 s1 res with
  | h a ih =>
    intro h
    by_cases ha : a = []
    · subst a; rw [evaluate_app_NIL] at h; cases h; rfl
    rw [evaluate_app_rw a x1 x2 x4 ha] at h
    split at h
    · cases h; rfl
    · split at h <;> cases h <;> rfl
    · rename_i e env rest hd
      have lt := dest_closure_length _ _ _ _ _ _ _ () hd
      split at h
      · cases h; rfl
      · split at h
        · rename_i x t hx
          exact (ih rest lt h).trans (evaluate_const (s := dec_clock (LENGTH a - LENGTH rest) x4) hx)
        · exact evaluate_const (s := dec_clock (LENGTH a - LENGTH rest) x4) h

/- HOL4: (evaluate (xs,env,s) = (res,s1)) ==>
      ∃n. s1.compile_oracle = shift_seq n s.compile_oracle ∧
          let ls = FLAT (MAP (SND o SND) (GENLIST s.compile_oracle n)) in
          s1.code = s.code |++ ls ∧
          ALL_DISTINCT (MAP FST ls) ∧
          DISJOINT (FDOM s.code) (set (MAP FST ls)) -/
end closProps

namespace Aux.M9PartB
open closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ φ : Type}

def codeChange (s t : state κ φ) : Prop :=
  ∃ n, t.compile_oracle = shift_seq n s.compile_oracle ∧
    (let ls := FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST s.compile_oracle n))
     t.code = FUPDATE_LIST s.code ls ∧ ALL_DISTINCT (MAP Prod.fst ls) ∧
     DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst ls)))

theorem disjointIff {α : Type} {p : HOL.set α} {l : List α} :
    DISJOINT p (LIST_TO_SET l) ↔ ∀ a, p a → a ∉ l := by
  constructor
  · intro h a hp ha
    exact (congrFun h a).mp ⟨hp,ha⟩
  · intro h
    funext a
    exact propext ⟨fun ⟨ha,hb⟩ => h a ha hb,False.elim⟩

theorem updateDom {α : Type} (m : fmap Nat α) (xs : List (Nat × α)) (x : Nat) :
    FDOM (FUPDATE_LIST m xs) x ↔ FDOM m x ∨ x ∈ MAP Prod.fst xs := by
  induction xs generalizing m with
  | nil => simp [FUPDATE_LIST,MAP]
  | cons a l ih =>
    rw [show FUPDATE_LIST m (a::l) = FUPDATE_LIST (FUPDATE m a) l from rfl,ih]
    simp only [MAP,List.map_cons,List.mem_cons,FDOM,FUPDATE]
    split <;> simp [*] <;> grind only

theorem concatCode {α β : Type} (f : Nat → α) (g : α → List β) (n m : Nat) :
    FLAT (MAP g (GENLIST f (n+m))) =
      FLAT (MAP g (GENLIST f n)) ++ FLAT (MAP g (GENLIST (shift_seq n f) m)) := by
  have sn (x : α) (l : List α) : FLAT (MAP g (SNOC x l)) = FLAT (MAP g l) ++ g x := by
    induction l <;> simp_all [FLAT,MAP,SNOC]
  induction m with
  | zero => simp [GENLIST,FLAT,MAP]
  | succ m ih =>
    rw [Nat.add_succ,GENLIST,GENLIST,sn,sn,ih]
    simp [shift_seq,Nat.add_comm]

theorem changeTrans (s t u : state κ φ) (h : codeChange s t) (k : codeChange t u) :
    codeChange s u := by
  obtain ⟨n,hn,h1⟩ := h
  obtain ⟨m,hm,h2⟩ := k
  dsimp only at h1 h2
  refine ⟨n+m,?_,?_⟩
  · rw [hm,hn]
    funext i
    simp [shift_seq,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  dsimp only
  rw [concatCode,← hn]
  generalize ea : FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST s.compile_oracle n)) = a at *
  generalize eb : FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST t.compile_oracle m)) = b at *
  refine ⟨?_,?_⟩
  · rw [h2.1,h1.1]
    simp [FUPDATE_LIST,List.foldl_append]
  have ha := disjointIff.mp h1.2.2
  have hb := disjointIff.mp h2.2.2
  rw [h1.1] at hb
  simp only [updateDom] at hb
  have app (a b : List Nat) (ha : ALL_DISTINCT a) (hb : ALL_DISTINCT b)
      (d : ∀ i, i ∈ a → i ∉ b) : ALL_DISTINCT (a ++ b) := by
    induction a with
    | nil => exact hb
    | cons x xs ih =>
      rw [List.cons_append,ALL_DISTINCT]
      exact ⟨by simp [ha.1,d x (by simp)],ih ha.2 (fun i h => d i (by simp [h]))⟩
  rw [show MAP Prod.fst (a ++ b) = MAP Prod.fst a ++ MAP Prod.fst b from List.map_append]
  exact ⟨app _ _ h1.2.1 h2.2.1 (fun i hi => hb i (.inr hi)),
    disjointIff.mpr (fun i hi hx => (List.mem_append.mp hx).elim (ha i hi) (hb i (.inl hi)))⟩

theorem changeSame (s t : state κ φ) (ho : t.compile_oracle = s.compile_oracle)
    (hc : t.code = s.code) : codeChange s t := by
  refine ⟨0,ho,hc,trivial,disjointIff.mpr ?_⟩
  intro i hi
  exact List.not_mem_nil

theorem installChange (vs : List v) (s : state κ φ) : codeChange s (do_install vs s).2 := by
  unfold do_install
  dsimp only
  repeat' split
  all_goals first
    | exact changeSame _ _ rfl rfl
    | (refine ⟨1,rfl,?_⟩
       simp only [GENLIST,SNOC,MAP,List.map_cons,List.map_nil,FLAT,Function.comp_apply,List.append_nil]
       exact ⟨trivial,by grind only,by grind only⟩)

theorem evalChange : (∀ p : List exp × List v × state κ φ, codeChange p.2.2 (evaluate p).2) ∧
    ∀ l f a (s : state κ φ), codeChange s (evaluate_app l f a s).2 := by
  have refl (s : state κ φ) := changeSame s s rfl rfl
  have dec (s : state κ φ) (k : Nat) := changeSame s (dec_clock k s) rfl rfl
  have clk (s : state κ φ) := changeSame s {s with clock := 0} rfl rfl
  have refs (s : state κ φ) (r : fmap Nat (closSem.ref v)) := changeSame s {s with refs := r} rfl rfl
  have tr := @changeTrans κ φ
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  apply evaluate.mutual_induct
  all_goals
    intros
    conv => rhs; first | rw [evaluate.eq_def] | rw [evaluate_app.eq_def]
    try simp only [he] at *
    try grind (splits := 12) only [fix_clock_evaluate,installChange]
  rename_i hx _
  obtain ⟨_,_,hd,ho,_⟩ := do_app_const hx
  have := changeSame _ _ ho hd
  grind only [fix_clock_evaluate]

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

theorem evaluate_code {xs : List exp} {env : List v} {s s1 : state κ φ} {res : result (List v) v} :
    evaluate (xs, env, s) = (res, s1) →
      ∃ n, s1.compile_oracle = misc.shift_seq n s.compile_oracle ∧
        (let ls := FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST s.compile_oracle n))
         s1.code = FUPDATE_LIST s.code ls ∧
         ALL_DISTINCT (MAP Prod.fst ls) ∧
         DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst ls))) := by
  intro h
  have ht := Aux.M9PartB.evalChange.1 (xs,env,s)
  rw [h] at ht
  exact ht

/- HOL4: (evaluate_app lopt f args s = (res,s1)) ==>
      ∃n. s1.compile_oracle = shift_seq n s.compile_oracle ∧
          let ls = FLAT (MAP (SND o SND) (GENLIST s.compile_oracle n)) in
          s1.code = s.code |++ ls ∧
          ALL_DISTINCT (MAP FST ls) ∧
          DISJOINT (FDOM s.code) (set (MAP FST ls)) -/
theorem evaluate_app_code {lopt : Option Nat} {f : v} {args : List v} {s s1 : state κ φ}
    {res : result (List v) v} :
    evaluate_app lopt f args s = (res, s1) →
      ∃ n, s1.compile_oracle = misc.shift_seq n s.compile_oracle ∧
        (let ls := FLAT (MAP (Prod.snd ∘ Prod.snd) (GENLIST s.compile_oracle n))
         s1.code = FUPDATE_LIST s.code ls ∧
         ALL_DISTINCT (MAP Prod.fst ls) ∧
         DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst ls))) := by
  intro h
  have ht := Aux.M9PartB.evalChange.2 lopt f args s
  rw [h] at ht
  exact ht

/- HOL4: !xs env s1 vs s2.
     (evaluate (xs,env,s1) = (vs,s2)) ==>
     s1.code SUBMAP s2.code -/
theorem evaluate_mono : ∀ (xs : List exp) (env : List v) (s1 : state κ φ) (vs : result (List v) v)
    (s2 : state κ φ), evaluate (xs, env, s1) = (vs, s2) → SUBMAP s1.code s2.code := by
  intro xs env s r u h
  obtain ⟨n,_,h'⟩ := evaluate_code h
  dsimp only at h'
  rw [h'.1]
  generalize hls : FLAT _ = ls at *
  intro x hx
  have ha : ∀ (l : List (Nat × Nat × exp × metadata)) (m : fmap Nat (Nat × exp × metadata)),
      x ∉ l.map Prod.fst → (FUPDATE_LIST m l).look x = m.look x := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro m h
      simp only [List.map_cons,List.mem_cons,not_or] at h
      rw [show FUPDATE_LIST m (a::l) = FUPDATE_LIST (FUPDATE m a) l from rfl,ih _ h.2]
      simp [FUPDATE,h.1]
  have hn : x ∉ ls.map Prod.fst := by
    intro e
    have hd := h'.2.2
    unfold DISJOINT at hd
    exact (congrFun hd x).mp ⟨hx,e⟩
  simp only [FDOM,FAPPLY,ha _ _ hn] at *
  exact ⟨hx,trivial⟩

/- HOL4: ∀f env s ls.
      evaluate (MAP (λx. Op tra (IntOp (Const (f x))) []) ls,env,s) =
      (Rval (MAP (Number o f) ls),s) -/
theorem evaluate_MAP_Op_Const {α : Type} {t : tra} :
    ∀ (f : α → _root_.Int) (env : List v) (s : state κ φ) (ls : List α),
      evaluate (MAP (fun x => exp.Op t (IntOp (int_op.Const (f x))) []) ls, env, s) =
        (Rval (MAP (Number ∘ f) ls), s) := by
  intro f env s ls
  induction ls with
  | nil => exact evaluate_def.1 s env
  | cons a l ih =>
    have h : evaluate ([exp.Op t (IntOp (int_op.Const (f a))) []],env,s) = (Rval [Number (f a)],s) := by
      rw [evaluate_def.2.2.2.2.2.2.2.1, evaluate_def.1]
      simp [do_app, do_int_app,REVERSE]
    simp only [MAP,List.map_cons] at *
    rw [evaluate_CONS,h]
    simp only [ih]
    rfl

/- HOL4: !vs. (lookup_vars vs env = NONE) <=> ?v. MEM v vs /\ LENGTH env <= v -/
theorem lookup_vars_NONE {α : Type} [Nonempty α] {env : List α} : ∀ (vs : List Nat),
    lookup_vars vs env = none ↔ ∃ w, MEM w vs ∧ LENGTH env ≤ w := by
  intro vs
  induction vs with
  | nil => simp [lookup_vars,MEM]
  | cons a l ih =>
    rw [lookup_vars]
    simp only [MEM,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    split <;> cases h : lookup_vars l env <;> grind only

/- HOL4: !vs env xs.
      (lookup_vars vs env = SOME xs) ==>
      (LENGTH vs = LENGTH xs) -/
theorem lookup_vars_SOME {α : Type} [Nonempty α] : ∀ (vs : List Nat) (env xs : List α),
    lookup_vars vs env = some xs → LENGTH vs = LENGTH xs := by
  intro vs env xs
  induction vs generalizing xs with
  | nil => simp [lookup_vars]; grind
  | cons a l ih =>
    rw [lookup_vars]
    split <;> try simp
    split <;> simp
    grind

/- HOL4: (lookup_vars ys env2 = SOME x) /\ n < LENGTH ys ==>
      (EL n ys) < LENGTH env2 /\
      (EL n x = EL (EL n ys) env2) -/
theorem lookup_vars_MEM {ys : List Nat} {n : Nat} {x env2 : List v} :
    lookup_vars ys env2 = some x ∧ n < LENGTH ys →
      EL n ys < LENGTH env2 ∧ EL n x = EL (EL n ys) env2 := by
  rintro ⟨h,hn⟩
  induction ys generalizing x n with
  | nil => simp [LENGTH] at hn
  | cons a l ih =>
    rw [lookup_vars] at h
    split at h <;> try contradiction
    rename_i ha
    split at h <;> try contradiction
    rename_i xs eq
    cases h
    cases n with
    | zero => exact ⟨ha,rfl⟩
    | succ n => exact ih eq (Nat.lt_of_succ_lt_succ hn)

/- HOL4: !s. (s with clock := s.clock) = s -/
theorem clock_lemmas : ∀ (s : state κ φ), { s with clock := s.clock } = s := by
  intros; rfl

/- HOL4: (!args loc_opt f s.
  args ≠ [] ⇒
  evaluate_app loc_opt f args s =
    case dest_closure s.max_app loc_opt f args of
       | NONE => (Rerr(Rabort Rtype_error),s)
       | SOME (Partial_app v) =>
           if s.clock < LENGTH args then
             (Rerr(Rabort Rtimeout_error),s with clock := 0)
           else (Rval [v], dec_clock (LENGTH args) s)
       | SOME (Full_app exp env rest_args) =>
           if s.clock < (LENGTH args - LENGTH rest_args) then
             (Rerr(Rabort Rtimeout_error),s with clock := 0)
           else
             case evaluate ([exp],env,dec_clock (LENGTH args - LENGTH rest_args) s) of
                | (Rval [v], s1) =>
                    evaluate_app loc_opt v rest_args s1
                | res => res) -/
theorem evaluate_app_rw : ∀ (args : List v) (loc_opt : Option Nat) (f : v) (s : state κ φ),
    args ≠ [] →
    evaluate_app loc_opt f args s =
      match dest_closure s.max_app loc_opt f args with
      | none => (Rerr (Rabort Rtype_error), s)
      | some (.Partial_app w) =>
        if s.clock < LENGTH args then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
        else (Rval [w], dec_clock (LENGTH args) s)
      | some (.Full_app e env rest_args) =>
        if s.clock < LENGTH args - LENGTH rest_args then
          (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
        else
          match evaluate ([e], env, dec_clock (LENGTH args - LENGTH rest_args) s) with
          | (.Rval [w], s1) => evaluate_app loc_opt w rest_args s1
          | res => res := by
  intro args l f s h
  cases args with
  | nil => contradiction
  | cons a as =>
    rw [evaluate_app.eq_def]
    grind (splits := 15) only [fix_clock_evaluate]

/- HOL4: (∀t es E (s:('c,'ffi) closSem$state). t = (es,E,s) ∧ EVERY closLang$pure es ⇒
               case evaluate(es, E, s) of
                 (Rval vs, s') => s' = s ∧ LENGTH vs = LENGTH es
               | (Rerr (Rraise a), _) => F
               | (Rerr (Rabort a), _) => a = Rtype_error) ∧
   (∀(n: num option) (v:closSem$v)
     (vl : closSem$v list) (s : ('c,'ffi) closSem$state). T) -/
end closProps

namespace Aux.M9PartB
open closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

theorem opok {κ φ : Type} (op : closLang.op) (l : List v) (s : state κ φ) (hp : pure_op op) :
    (do_app op l s = Rerr (Rabort Rtype_error)) ∨ ∃ x, do_app op l s = Rval (x,s) := by
  generalize h : do_app op l s = r
  unfold do_app at h
  dsimp only at h
  repeat' first
    | (cases h; exact Or.inl rfl)
    | (cases h; exact Or.inr ⟨_,rfl⟩)
    | split at h
  all_goals simp [pure_op] at hp
  all_goals contradiction

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

theorem EVERY_pure_correct :
    (∀ (t : List exp × List v × state κ φ) (es : List exp) (E : List v) (s : state κ φ),
      t = (es, E, s) ∧ EVERY closLang.pure es →
        match evaluate (es, E, s) with
        | (.Rval vs, s') => s' = s ∧ LENGTH vs = LENGTH es
        | (.Rerr (.Rraise _), _) => False
        | (.Rerr (.Rabort a), _) => a = Rtype_error) ∧
    (∀ (_ : Option Nat) (_ : v) (_ : List v) (_ : state κ φ), True) := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have hev (l : List exp) : (∀ e ∈ l, closLang.pure e) ↔ EVERY closLang.pure l := by
    induction l <;> simp_all [EVERY]
  have aux : (∀ x : List exp × List v × state κ φ, EVERY closLang.pure x.1 →
      (evaluate x).1 = Rerr (Rabort Rtype_error) ∨ ∃ vs, evaluate x = (Rval vs,x.2.2)) ∧
      (∀ (_ : Option Nat) (_ : v) (_ : List v) (_ : state κ φ), True) := by
    have xi : ¬ pure_op Install := by simp [pure_op]
    have xt : ¬ pure_op (ThunkOp ast.ForceThunk) := by simp [pure_op]
    apply evaluate.mutual_induct
    all_goals
      intros
      try trivial
    all_goals
      simp only [EVERY,closLang.pure,hev,he] at *
      try contradiction
    all_goals
      rw [evaluate.eq_def]
      try grind (splits := 10) only [fix_clock_evaluate]
    case case26 =>
      rename_i v1 t _ _ _ err _ _ hp
      have := Aux.M9PartB.opok _ (REVERSE v1) t hp.1.2
      grind only [fix_clock_evaluate]
    case case27 =>
      rename_i v1 t _ _ _ x u _ _ hp
      have := Aux.M9PartB.opok _ (REVERSE v1) t hp.1.2
      grind only [fix_clock_evaluate]
  refine ⟨?_,aux.2⟩
  rintro t es env s ⟨_,h⟩
  have hh := aux.1 (es,env,s) h
  rcases e : evaluate (es,env,s) with ⟨r,u⟩
  rw [e] at hh
  rcases r with a|(_|ab)
  · exact ⟨by grind only,(evaluate_IMP_LENGTH e).symm⟩
  · grind only
  · grind only

/- HOL4: ∀es E s.
    EVERY pure es ⇒
    case evaluate (es,E,s) of
      (Rval vs,s') => s' = s ∧ LENGTH vs = LENGTH es
    | (Rerr (Rraise a),s') => F
    | (Rerr (Rabort a''),s') => a'' = Rtype_error -/
theorem EVERY_pure_correct_second : ∀ (es : List exp) (E : List v) (s : state κ φ),
    EVERY closLang.pure es →
      match evaluate (es, E, s) with
      | (.Rval vs, s') => s' = s ∧ LENGTH vs = LENGTH es
      | (.Rerr (.Rraise _), _) => False
      | (.Rerr (.Rabort a), _) => a = Rtype_error := by
  intro es env s h
  exact EVERY_pure_correct.1 (es,env,s) es env s ⟨rfl,h⟩

/- HOL4: pure e ⇒
  case evaluate ([e],env,s) of
    (Rval vs,s') => s' = s ∧ LENGTH vs = 1
  | (Rerr (Rraise a),s') => F
  | (Rerr (Rabort a''),s') => a'' = Rtype_error -/
theorem pure_correct {e : exp} {env : List v} {s : state κ φ} :
    closLang.pure e →
      match evaluate ([e], env, s) with
      | (.Rval vs, s') => s' = s ∧ LENGTH vs = 1
      | (.Rerr (.Rraise _), _) => False
      | (.Rerr (.Rabort a), _) => a = Rtype_error := by
  intro h
  exact EVERY_pure_correct_second [e] env s ⟨h,trivial⟩

/- HOL4: evaluate (xs,env,s) = (res,t:('c,'ffi) state) ∧ EVERY pure xs ⇒
  ∃vs. res = Rval vs ∧ t = s ∨ res = Rerr (Rabort Rtype_error) -/
theorem evaluate_pure {xs : List exp} {env : List v} {s t : state κ φ} {res : result (List v) v} :
    evaluate (xs, env, s) = (res, t) ∧ EVERY closLang.pure xs →
      ∃ vs, res = Rval vs ∧ t = s ∨ res = Rerr (Rabort Rtype_error) := by
  rintro ⟨h,hp⟩
  have hh := EVERY_pure_correct_second xs env s hp
  rw [h] at hh
  rcases res with vs | (x|a)
  · exact ⟨vs,Or.inl ⟨rfl,hh.1⟩⟩
  · exact False.elim hh
  · exact ⟨[],Or.inr (by rw [show a = Rtype_error from hh])⟩

/- HOL4: !f v z. (let (x,y) = z in f x y) = v ⇔ ∃x1 x2. z = (x1,x2) ∧ (f x1 x2 = v) -/
theorem pair_lam_lem {α β γ : Type} : ∀ (f : α → β → γ) (w : γ) (z : α × β),
    (let (x, y) := z; f x y) = w ↔ ∃ x1 x2, z = (x1, x2) ∧ f x1 x2 = w := by
  rintro f w ⟨a,b⟩
  simp [and_assoc]

/- HOL4: do_app op vs s = res
  <=>
  vs = [] /\ do_app op [] s = res \/
  ?v vs1. vs = v::vs1 /\ do_app op (v::vs1) s = res -/
theorem do_app_split_list {op : closLang.op} {vs : List v} {s : state κ φ}
    {res : result (v × state κ φ) v} :
    do_app op vs s = res ↔
      vs = [] ∧ do_app op [] s = res ∨
      ∃ w vs1, vs = w :: vs1 ∧ do_app op (w :: vs1) s = res := by
  cases vs <;> simp [and_assoc]

/- HOL4: !max_app l cl vs v e env rest.
    (dest_closure max_app l cl vs = SOME (Partial_app v) ⇒ l = NONE) ∧
    (dest_closure max_app l cl vs = SOME (Full_app e env rest) ∧ rest ≠ [] ⇒ l = NONE) -/
theorem dest_closure_none_loc : ∀ (max_app : Nat) (l : Option Nat) (cl : v) (vs : List v) (w : v)
    (e : exp) (env rest : List v),
    (dest_closure max_app l cl vs = some (Partial_app w) → l = none) ∧
    (dest_closure max_app l cl vs = some (Full_app e env rest) ∧ rest ≠ [] → l = none) := by
  intro m l c vs w e a r
  cases l with
  | none => simp
  | some n =>
    constructor
    · intro h
      cases c <;> simp only [dest_closure,check_loc] at h <;> try contradiction
      all_goals split at h <;> try contradiction
      all_goals split at h <;> first | (simp at h; done) | (simp only [not_or] at *; omega) | omega
    · rintro ⟨h,hr⟩
      have hp : 0 < r.length := by cases r <;> simp_all
      cases c <;> simp only [dest_closure,check_loc] at h <;> try contradiction
      all_goals
        split at h <;> try contradiction
        split at h <;> try (simp at h; done)
        simp only [Option.some.injEq,app_kind.Full_app.injEq] at h
        rw [← h.2.2] at hp
        simp only [REVERSE,DROP,LENGTH,List.length_reverse,List.length_drop,not_or] at *
        omega

/- HOL4: (is_closure (Closure _ _ _ _ _) ⇔ T) ∧
  (is_closure (Recclosure _ _ _ _ _) ⇔ T) ∧
  (is_closure _ ⇔ F) -/
def is_closure : v → Prop
  | .Closure _ _ _ _ _ => True
  | .Recclosure _ _ _ _ _ => True
  | _ => False

/- HOL4 leaves the next six functions open on values that are not closures. The opaque constants below stand for
the values there. -/
opaque clo_to_loc_unspec : v → Option Nat
opaque clo_to_env_unspec : v → List v
opaque clo_to_partial_args_unspec : v → List v
opaque clo_add_partial_args_unspec : List v → v → v
opaque clo_to_num_params_unspec : v → Nat
opaque rec_clo_ok_unspec : v → Prop

/- HOL4: (clo_to_loc (Closure l _ _ _ _) = l) ∧
  (clo_to_loc (Recclosure l _ _ _ i) = OPTION_MAP ((+) (2 * i)) l) -/
def clo_to_loc : v → Option Nat
  | .Closure l _ _ _ _ => l
  | .Recclosure l _ _ _ i => OPTION_MAP (fun n => 2 * i + n) l
  | x => clo_to_loc_unspec x

/- HOL4: (clo_to_env (Closure _ _ env _ _) = env) ∧
  (clo_to_env (Recclosure loc _ env fns _) =
   GENLIST (Recclosure loc [] env fns) (LENGTH fns) ++ env) -/
def clo_to_env : v → List v
  | .Closure _ _ env _ _ => env
  | .Recclosure loc _ env fns _ => GENLIST (Recclosure loc [] env fns) (LENGTH fns) ++ env
  | x => clo_to_env_unspec x

/- HOL4: (clo_to_partial_args (Closure _ args _ _ _) = args) ∧
  (clo_to_partial_args (Recclosure _ args _ _ _) = args) -/
def clo_to_partial_args : v → List v
  | .Closure _ args _ _ _ => args
  | .Recclosure _ args _ _ _ => args
  | x => clo_to_partial_args_unspec x

/- HOL4: (clo_add_partial_args args (Closure x1 args' x2 x3 x4) =
   Closure x1 (args ++ args') x2 x3 x4) ∧
  (clo_add_partial_args args (Recclosure x1 args' x2 x3 x4) =
   Recclosure x1 (args ++ args') x2 x3 x4) -/
def clo_add_partial_args (args : List v) : v → v
  | .Closure x1 args' x2 x3 x4 => Closure x1 (args ++ args') x2 x3 x4
  | .Recclosure x1 args' x2 x3 x4 => Recclosure x1 (args ++ args') x2 x3 x4
  | x => clo_add_partial_args_unspec args x

/- HOL4: (clo_to_num_params (Closure _ _ _ n _) = n) ∧
  (clo_to_num_params (Recclosure _ _ _ fns i) = FST (EL i fns)) -/
def clo_to_num_params : v → Nat
  | .Closure _ _ _ n _ => n
  | .Recclosure _ _ _ fns i => (EL i fns).1
  | x => clo_to_num_params_unspec x

/- HOL4: (rec_clo_ok (Recclosure _ _ _ fns i) ⇔ i < LENGTH fns) ∧
  (rec_clo_ok (Closure _ _ _ _ _) ⇔ T) -/
def rec_clo_ok : v → Prop
  | .Recclosure _ _ _ fns i => i < LENGTH fns
  | .Closure _ _ _ _ _ => True
  | x => rec_clo_ok_unspec x

/- HOL4: !max_app l v vs e args rest.
    dest_closure max_app l v vs = SOME (Full_app e args rest)
    ⇒
    LENGTH (clo_to_partial_args v) < clo_to_num_params v ∧
    LENGTH vs + LENGTH (clo_to_partial_args v) = clo_to_num_params v + LENGTH rest ∧
    LENGTH args = clo_to_num_params v + LENGTH (clo_to_env v) -/
theorem dest_closure_full_length : ∀ (max_app : Nat) (l : Option Nat) (w : v) (vs : List v) (e : exp)
    (args rest : List v),
    dest_closure max_app l w vs = some (Full_app e args rest) →
      LENGTH (clo_to_partial_args w) < clo_to_num_params w ∧
      LENGTH vs + LENGTH (clo_to_partial_args w) = clo_to_num_params w + LENGTH rest ∧
      LENGTH args = clo_to_num_params w + LENGTH (clo_to_env w) := by
  intro m l w vs e a r h
  cases w <;> simp only [dest_closure] at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try (simp at h; done)
    simp only [Option.some.injEq, app_kind.Full_app.injEq] at h
    rw [← h.2.2, ← h.2.1]
    simp only [clo_to_partial_args,clo_to_num_params,clo_to_env,LENGTH,REVERSE,DROP,TAKE,
      List.length_append,List.length_reverse,List.length_drop,List.length_take,not_or] at *
    omega

/- HOL4: !loc_opt f args s1 vs s2.
    args ≠ [] ∧
    evaluate_app loc_opt f args s1 = (Rval vs, s2)
    ⇒
    s2.clock < s1.clock -/
theorem evaluate_app_clock_less : ∀ (loc_opt : Option Nat) (f : v) (args : List v) (s1 : state κ φ)
    (vs : List v) (s2 : state κ φ),
    args ≠ [] ∧ evaluate_app loc_opt f args s1 = (Rval vs, s2) → s2.clock < s1.clock := by
  rintro l f a s vs t ⟨ha,h⟩
  have pos : 0 < LENGTH a := by cases a <;> simp_all [LENGTH]
  rw [evaluate_app_rw _ _ _ _ ha] at h
  split at h
  · simp at h
  · split at h <;> simp [dec_clock] at h
    obtain ⟨_,rfl⟩ := h; dsimp; omega
  · rename_i e env rest hd
    have lt := dest_closure_length _ _ _ _ _ _ _ () hd
    split at h <;> try (simp at h; done)
    split at h
    · rename_i x u hu
      have h1 := evaluate_clock_help.1 _ _ _ hu
      have h2 := evaluate_clock_help.2 _ _ _ _ _ _ h
      simp only [dec_clock] at h1; omega
    · have h1 := evaluate_clock_help.1 _ _ _ h
      simp only [dec_clock] at h1; omega

/- HOL4: !x. is_closure x ⇒ clo_add_partial_args [] x = x -/
theorem clo_add_partial_args_nil : ∀ (x : v), is_closure x → clo_add_partial_args [] x = x := by
  intro x; cases x <;> simp [is_closure,clo_add_partial_args]

/- HOL4: clo_can_apply loc cl num_args ⇔
    LENGTH (clo_to_partial_args cl) < clo_to_num_params cl ∧
    rec_clo_ok cl ∧
    (loc ≠ NONE ⇒
     loc = clo_to_loc cl ∧
     num_args = clo_to_num_params cl ∧
     clo_to_partial_args cl = []) -/
def clo_can_apply (loc : Option Nat) (cl : v) (num_args : Nat) : Prop :=
  LENGTH (clo_to_partial_args cl) < clo_to_num_params cl ∧ rec_clo_ok cl ∧
    (loc ≠ none → loc = clo_to_loc cl ∧ num_args = clo_to_num_params cl ∧ clo_to_partial_args cl = [])

/- HOL4: check_closures cl cl' ⇔
    !loc num_args.
      clo_can_apply loc cl num_args ⇒ clo_can_apply loc cl' num_args -/
def check_closures (cl cl' : v) : Prop :=
  ∀ loc num_args, clo_can_apply loc cl num_args → clo_can_apply loc cl' num_args

/- HOL4: dest_closure max_app l v vs = SOME (Partial_app v') ⇒
  is_closure v' -/
theorem dest_closure_partial_is_closure {max_app : Nat} {l : Option Nat} {w w' : v} {vs : List v} :
    dest_closure max_app l w vs = some (Partial_app w') → is_closure w' := by
  intro h
  cases w <;> simp only [dest_closure] at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> simp [is_closure] at h
    subst w'
    simp [is_closure]

/- HOL4: is_closure v ⇒ (clo_add_partial_args [] v = v) -/
theorem is_closure_add_partial_args_nil {w : v} :
    is_closure w → clo_add_partial_args [] w = w := by
  exact clo_add_partial_args_nil w

/- HOL4: s0.clock = 0 ∧ args ≠ [] ⇒
   evaluate_app lopt r args s0 ≠ (Rval vs, s) -/
theorem evaluate_app_clock0 {s0 s : state κ φ} {args : List v} {lopt : Option Nat} {r : v}
    {vs : List v} :
    s0.clock = 0 ∧ args ≠ [] → evaluate_app lopt r args s0 ≠ (Rval vs, s) := by
  rintro ⟨hz,hn⟩ h
  have := evaluate_app_clock_less _ _ _ _ _ _ ⟨hn,h⟩
  omega

/- HOL4: s0.clock = 0 ∧ args ≠ [] ∧
   evaluate_app lopt r args s0 = (Rerr e, s) ∧
   e ≠ Rabort Rtype_error ⇒
     e = Rabort Rtimeout_error -/
theorem evaluate_app_clock0_timeout {s0 s : state κ φ} {args : List v} {lopt : Option Nat} {r : v}
    {e : error_result v} :
    s0.clock = 0 ∧ args ≠ [] ∧
    evaluate_app lopt r args s0 = (Rerr e, s) ∧
    e ≠ Rabort Rtype_error →
      e = Rabort Rtimeout_error := by
  rintro ⟨hz,ha,h,he⟩
  have pos : 0 < LENGTH args := by cases args <;> simp_all [LENGTH]
  rw [evaluate_app_rw _ _ _ _ ha] at h
  split at h
  · simp at h; grind
  · split at h <;> simp at h; exact h.1.symm
  · rename_i e' env rest hd
    have lt := dest_closure_length _ _ _ _ _ _ _ () hd
    rw [if_pos (by omega)] at h
    simp at h; exact h.1.symm

/- HOL4: ∀args f lopt s0 s vs.
     evaluate_app lopt f args s0 = (Rval vs, s) ⇒
     s.clock + LENGTH args ≤ s0.clock -/
theorem evaluate_app_clock_drop : ∀ (args : List v) (f : v) (lopt : Option Nat) (s0 s : state κ φ)
    (vs : List v),
    evaluate_app lopt f args s0 = (Rval vs, s) → s.clock + LENGTH args ≤ s0.clock := by
  intro args
  induction args using (_root_.measure (fun a : List v => a.length)).wf.induction with
  | h a ih =>
    intro f l s t vs h
    by_cases ha : a = []
    · subst a; rw [evaluate_app_NIL] at h; cases h; simp [LENGTH]
    rw [evaluate_app_rw _ _ _ _ ha] at h
    split at h
    · simp at h
    · split at h <;> simp [dec_clock] at h
      obtain ⟨_,rfl⟩ := h; dsimp; omega
    · rename_i e env rest hd
      have lt := dest_closure_length _ _ _ _ _ _ _ () hd
      split at h <;> try (simp at h; done)
      split at h
      · rename_i x u hu
        have h1 := evaluate_clock_help.1 _ _ _ hu
        have h2 := ih rest lt _ _ _ _ _ h
        simp only [dec_clock] at h1; omega
      · obtain ⟨x,rfl⟩ := evaluate_SING h
        grind only

/- HOL4: dest_closure max_app lopt f vs = SOME r ⇒ is_closure f -/
theorem dest_closure_is_closure {max_app : Nat} {lopt : Option Nat} {f : v} {vs : List v}
    {r : app_kind} : dest_closure max_app lopt f vs = some r → is_closure f := by
  intro h
  cases f <;> simp_all [is_closure,dest_closure]

/- HOL4: is_closure c ∧
   dest_closure max_app NONE v (rest ++ used) =
     SOME (Partial_app (clo_add_partial_args rest c)) ⇒
   dest_closure max_app NONE c rest =
     SOME (Partial_app (clo_add_partial_args rest c)) -/
theorem stage_partial_app {c w : v} {max_app : Nat} {rest used : List v} :
    is_closure c ∧
    dest_closure max_app none w (rest ++ used) = some (Partial_app (clo_add_partial_args rest c)) →
      dest_closure max_app none c rest = some (Partial_app (clo_add_partial_args rest c)) := by
  rintro ⟨hc,h⟩
  cases w <;> simp only [dest_closure,check_loc] at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try (simp at h; done)
    cases c <;> simp [is_closure,clo_add_partial_args] at hc h
    all_goals
      simp only [dest_closure,check_loc,clo_add_partial_args,LENGTH,List.length_append,not_or] at *
      try simp [List.append_assoc] at h
      rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      simp only [List.length_append]
      split <;> try omega
      split <;> first | rfl | omega

/- HOL4: dest_closure max_app NONE c vs = SOME (Full_app b env r) ∧
   LENGTH more + LENGTH vs ≤ max_app ⇒
   dest_closure max_app NONE c (more ++ vs) = SOME (Full_app b env (more ++ r)) -/
theorem dest_closure_full_addargs {max_app : Nat} {c : v} {vs env r more : List v} {b : exp} :
    dest_closure max_app none c vs = some (Full_app b env r) ∧
    LENGTH more + LENGTH vs ≤ max_app →
      dest_closure max_app none c (more ++ vs) = some (Full_app b env (more ++ r)) := by
  rintro ⟨h,hm⟩
  have aux (k : Nat) (hk : k ≤ vs.length) :
      (TAKE k (REVERSE (more ++ vs)) = TAKE k (REVERSE vs)) ∧
      REVERSE (DROP k (REVERSE (more ++ vs))) = more ++ REVERSE (DROP k (REVERSE vs)) := by
    simp [TAKE,REVERSE,DROP,List.take_append_of_le_length,List.drop_append_of_le_length,hk]
  cases c <;> simp only [dest_closure,check_loc] at h ⊢ <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try (simp at h; done)
    simp only [Option.some.injEq,app_kind.Full_app.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp only [LENGTH,List.length_append,not_or] at *
    split <;> try omega
    split <;> try omega
    simp only [Option.some.injEq, app_kind.Full_app.injEq]
    refine ⟨trivial,?_,(aux _ (by omega)).2⟩
    rw [(aux _ (by omega)).1]

/- HOL4: !es1 es2 env s.
  evaluate (es1 ++ es2, env, s) =
    case evaluate (es1, env, s) of
    | (Rval vs1, s') =>
        (case evaluate (es2, env, s') of
         | (Rval vs2, s'') => (Rval (vs1++vs2), s'')
         | x => x)
    | x => x -/
theorem evaluate_append : ∀ (es1 es2 : List exp) (env : List v) (s : state κ φ),
    evaluate (es1 ++ es2, env, s) =
      match evaluate (es1, env, s) with
      | (.Rval vs1, s') =>
        (match evaluate (es2, env, s') with
         | (.Rval vs2, s'') => (Rval (vs1 ++ vs2), s'')
         | x => x)
      | x => x := by
  intros; rw [evaluate_APPEND]; grind only

/- HOL4: ∀n env s.
   evaluate (GENLIST (Var tra) n, env, s) =
   if n ≤ LENGTH env then
     (Rval (TAKE n env),s)
   else
     (Rerr (Rabort Rtype_error),s) -/
theorem evaluate_GENLIST_Var {t : tra} : ∀ (n : Nat) (env : List v) (s : state κ φ),
    evaluate (GENLIST (exp.Var t) n, env, s) =
      if n ≤ LENGTH env then (Rval (TAKE n env), s) else (Rerr (Rabort Rtype_error), s) := by
  intro n env s
  have ev (k : Nat) : evaluate ([exp.Var t k],env,s) =
      if k < LENGTH env then (Rval [EL k env],s) else (Rerr (Rabort Rtype_error),s) :=
    evaluate_def.2.2.1 _ _ _ _
  have ht (l : List v) (k : Nat) (hk : k < l.length) :
      TAKE k l ++ [EL k l] = TAKE (k+1) l := by
    induction l generalizing k with
    | nil => simp at hk
    | cons a l ih =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [TAKE,List.take_succ_cons,List.cons_append,EL,TL]
        exact congrArg (a :: ·) (ih k (Nat.lt_of_succ_lt_succ hk))
  induction n with
  | zero => simp [GENLIST,evaluate_def.1,TAKE]
  | succ n ih =>
    rw [GENLIST,evaluate_SNOC,ih]
    by_cases hn : n < LENGTH env
    · rw [if_pos (Nat.le_of_lt hn),if_pos (show n+1 ≤ LENGTH env from hn)]
      simp only [ev,if_pos hn,ht _ n hn]
    · by_cases he : n ≤ LENGTH env <;> simp [ev,he,hn,show ¬ n+1 ≤ LENGTH env by omega]

/- HOL4: evaluate (es,env,s1) = (Rval vs, s2) ⇒ LENGTH es = LENGTH vs -/
theorem evaluate_length_imp {es : List exp} {env : List v} {s1 s2 : state κ φ} {vs : List v} :
    evaluate (es, env, s1) = (Rval vs, s2) → LENGTH es = LENGTH vs := by
  exact evaluate_IMP_LENGTH

/- HOL4: evaluate_app l f args s = (Rval vs, s2) ⇒ LENGTH vs = 1 -/
theorem evaluate_app_length_imp {l : Option Nat} {f : v} {args : List v} {s s2 : state κ φ}
    {vs : List v} : evaluate_app l f args s = (Rval vs, s2) → LENGTH vs = 1 := by
  exact evaluate_app_IMP_LENGTH

/- HOL4: !max_app l f args1 args2.
  dest_closure max_app NONE f args2 = NONE ⇒
  dest_closure max_app NONE f (args1 ++ args2) = NONE -/
theorem dest_closure_none_append {α : Type} : ∀ (max_app : Nat) (l : α) (f : v) (args1 args2 : List v),
    dest_closure max_app none f args2 = none →
    dest_closure max_app none f (args1 ++ args2) = none := by
  intro m _ f a b
  cases f <;> simp only [dest_closure,check_loc,LENGTH,List.length_append] <;> grind

/- HOL4: ∀max_app l f args1 args2.
    LENGTH args1 + LENGTH args2 ≤ max_app ∧
    dest_closure max_app NONE f (args1 ++ args2) = NONE ⇒
    dest_closure max_app NONE f args2 = NONE -/
theorem dest_closure_none_append2 {α : Type} : ∀ (max_app : Nat) (l : α) (f : v) (args1 args2 : List v),
    LENGTH args1 + LENGTH args2 ≤ max_app ∧
    dest_closure max_app none f (args1 ++ args2) = none →
    dest_closure max_app none f args2 = none := by
  intro m _ f a b
  cases f <;> simp only [dest_closure,check_loc,LENGTH,List.length_append] <;> grind

/- HOL4: dest_closure max_app NONE f args = SOME (Full_app e l rest) ⇒ LENGTH rest < LENGTH args -/
theorem dest_closure_rest_length {max_app : Nat} {f : v} {args l rest : List v} {e : exp} :
    dest_closure max_app none f args = some (Full_app e l rest) → LENGTH rest < LENGTH args := by
  exact dest_closure_length _ _ _ _ _ _ _ ()

/- HOL4: ∀max_app f args1 args2 cl res.
  LENGTH args1 + LENGTH args2 ≤ max_app ∧
  dest_closure max_app NONE f (args1 ++ args2) = res ∧
  dest_closure max_app NONE f args2 = SOME (Partial_app cl)
  ⇒
  dest_closure max_app NONE cl args1 = res -/
theorem dest_closure_partial_twice : ∀ (max_app : Nat) (f : v) (args1 args2 : List v) (cl : v)
    (res : Option app_kind),
    LENGTH args1 + LENGTH args2 ≤ max_app ∧
    dest_closure max_app none f (args1 ++ args2) = res ∧
    dest_closure max_app none f args2 = some (Partial_app cl) →
    dest_closure max_app none cl args1 = res := by
  rintro m f a b c z ⟨hm,rfl,h⟩
  cases f <;> simp only [dest_closure,check_loc] at h ⊢ <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try (simp at h; done)
    simp only [Option.some.injEq,app_kind.Partial_app.injEq] at h
    subst c
    simp only [dest_closure,check_loc,LENGTH,List.length_append,not_or] at *
    repeat' first | (split <;> try omega) | rfl
    all_goals
      try (simp [List.append_assoc]; done)
    all_goals
      have ht (k : Nat) (hk : b.length ≤ k) :
          REVERSE (TAKE k (REVERSE (a ++ b))) =
            REVERSE (TAKE (k-b.length) (REVERSE a)) ++ b ∧
          REVERSE (DROP k (REVERSE (a ++ b))) = REVERSE (DROP (k-b.length) (REVERSE a)) := by
        simp [REVERSE,TAKE,DROP,List.take_append,List.drop_append,List.drop_eq_nil_of_le,hk,
          List.take_of_length_le,show b.reverse.length ≤ k by simpa]
      rw [(ht _ (by omega)).1,(ht _ (by omega)).2]
      simp [List.append_assoc, Nat.sub_sub, Nat.add_comm]

/- HOL4: !args2 f args1 s.
  LENGTH (args1 ++ args2) ≤ s.max_app ⇒
  evaluate_app NONE f (args1 ++ args2) s =
    case evaluate_app NONE f args2 s of
    | (Rval vs1, s1) => evaluate_app NONE (HD vs1) args1 s1
    | err => err -/
theorem evaluate_app_append : ∀ (args2 : List v) (f : v) (args1 : List v) (s : state κ φ),
    LENGTH (args1 ++ args2) ≤ s.max_app →
    evaluate_app none f (args1 ++ args2) s =
      match evaluate_app none f args2 s with
      | (.Rval vs1, s1) => evaluate_app none (HD vs1) args1 s1
      | err => err := by
  intro args
  induction args using (_root_.measure (fun a : List v => a.length)).wf.induction with
  | h b ih =>
    intro f a s hm
    by_cases hb : b = []
    · subst b; rw [List.append_nil,evaluate_app_NIL]; rfl
    by_cases ha : a = []
    · subst a; rw [List.nil_append]
      rcases h : evaluate_app none f b s with ⟨vs|e,t⟩
      · obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (evaluate_app_IMP_LENGTH h)
        exact (evaluate_app_NIL (w := w)).symm
      · rfl
    rw [evaluate_app_rw _ _ _ _ (show a ++ b ≠ [] by simp [ha]),evaluate_app_rw b _ _ _ hb]
    rw [LENGTH,List.length_append] at hm
    cases hd : dest_closure s.max_app none f b with
    | none => rw [dest_closure_none_append _ () _ a b hd]
    | some k =>
      cases k with
      | Partial_app x =>
        have hx := dest_closure_partial_twice s.max_app f a b x _ ⟨hm,rfl,hd⟩
        rw [← hx]
        have cost (n : Nat) (hn : n ≤ a.length) : dec_clock (a.length + b.length - n) s =
            dec_clock (a.length - n) (dec_clock b.length s) := by
          simp [dec_clock,Nat.sub_sub]
          omega
        cases he : dest_closure s.max_app none x a with
        | none =>
          have hn := dest_closure_none_append2 s.max_app () f a b ⟨hm,hx.symm.trans he⟩
          rw [hd] at hn; contradiction
        | some k =>
          cases k with
          | Partial_app y =>
            by_cases h : s.clock < b.length
            · simp [h,LENGTH,List.length_append,show s.clock < a.length + b.length by omega]
            · simp only [LENGTH,if_neg h,HD]
              rw [evaluate_app_rw a _ _ _ ha]
              simp only [dec_clock,he,LENGTH,List.length_append,Nat.sub_sub]
              split <;> split <;> first | rfl | (simp [Nat.add_comm]; done) | omega
          | Full_app e env rest =>
            have lt := dest_closure_length _ _ _ _ _ _ _ () he
            simp only [LENGTH] at lt
            by_cases h : s.clock < b.length
            · simp [h,LENGTH,List.length_append,show s.clock < a.length + b.length - rest.length by omega]
            · simp only [LENGTH,if_neg h,HD]
              rw [evaluate_app_rw a _ _ _ ha]
              have eq : (dec_clock b.length s).max_app = s.max_app := rfl
              rw [eq,he]
              have le : s.clock < a.length + b.length - rest.length ↔
                  (dec_clock b.length s).clock < a.length - rest.length := by simp only [dec_clock]; omega
              simp only [LENGTH,List.length_append,le]
              rw [cost rest.length (Nat.le_of_lt lt)]; rfl
      | Full_app e env rest =>
        have lt := dest_closure_length _ _ _ _ _ _ _ () hd
        rw [dest_closure_full_addargs ⟨hd,hm⟩]
        simp only [LENGTH,List.length_append,show a.length+b.length-(a.length+rest.length) =
          b.length-rest.length by omega]
        split
        · rfl
        · rcases hv : evaluate ([e],env,dec_clock (b.length-rest.length) s) with ⟨vs|err,t⟩
          · obtain ⟨x,rfl⟩ := evaluate_SING hv
            apply ih rest lt x a t
            rw [evaluate_const hv]
            simp only [LENGTH] at lt
            simp [LENGTH,dec_clock]; omega
          · rfl

/- HOL4: [] = REVERSE l ⇔ l = [] -/
theorem revnil {α : Type} {l : List α} : [] = REVERSE l ↔ l = [] := by
  rw [eq_comm]; simp [REVERSE]

/- HOL4: dest_closure max_app NONE c vs = SOME (Full_app b env r) ∧ r ≠ [] ⇒
   LENGTH vs ≤ max_app -/
theorem dest_closure_full_maxapp {max_app : Nat} {c : v} {vs env r : List v} {b : exp} :
    dest_closure max_app none c vs = some (Full_app b env r) ∧ r ≠ [] → LENGTH vs ≤ max_app := by
  rintro ⟨h,_⟩
  cases c <;> simp only [dest_closure,check_loc] at h <;> try contradiction
  all_goals split at h <;> grind only

/- HOL4: dest_closure max_app loc v vs = SOME (Full_app e env rest) ⇒
   ∃used.
    vs = rest ++ used ∧ dest_closure max_app loc v used = SOME (Full_app e env []) -/
theorem dest_closure_full_split' {max_app : Nat} {loc : Option Nat} {w : v} {vs env rest : List v}
    {e : exp} :
    dest_closure max_app loc w vs = some (Full_app e env rest) →
      ∃ used, vs = rest ++ used ∧ dest_closure max_app loc w used = some (Full_app e env []) := by
  intro h
  by_cases hn : rest = []
  · subst rest; exact ⟨vs,rfl,h⟩
  have hl := (dest_closure_none_loc _ _ _ _ (Number 0) _ _ _).2 ⟨h,hn⟩
  subst loc
  have aux (k : Nat) : vs = REVERSE (DROP k (REVERSE vs)) ++ REVERSE (TAKE k (REVERSE vs)) := by
    simp [REVERSE,DROP,TAKE,← List.reverse_append]
  cases w <;> simp only [dest_closure,check_loc] at h ⊢ <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try (simp at h; done)
    simp only [Option.some.injEq,app_kind.Full_app.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨_,aux _,?_⟩
    simp only [LENGTH,not_or,REVERSE,TAKE,List.length_reverse,List.length_take] at *
    split <;> try omega
    split <;> try omega
    simp [DROP,List.drop_eq_nil_of_le,List.take_take]

/- HOL4: !max_app v1 vs v2 n.
  dest_closure max_app NONE v1 vs = SOME (Partial_app v2) ∧
  n ≤ LENGTH vs
  ⇒
  ?v3.
    dest_closure max_app NONE v1 (DROP n vs) = SOME (Partial_app v3) ∧
    v2 = clo_add_partial_args (TAKE n vs) v3 -/
theorem dest_closure_partial_split : ∀ (max_app : Nat) (v1 : v) (vs : List v) (v2 : v) (n : Nat),
    dest_closure max_app none v1 vs = some (Partial_app v2) ∧ n ≤ LENGTH vs →
      ∃ v3, dest_closure max_app none v1 (DROP n vs) = some (Partial_app v3) ∧
        v2 = clo_add_partial_args (TAKE n vs) v3 := by
  rintro m f vs c n ⟨h,hn⟩
  cases f <;> simp only [dest_closure,check_loc] at h ⊢ <;> try contradiction
  all_goals
    split at h <;> try contradiction
    split at h <;> try (simp at h; done)
    simp only [Option.some.injEq,app_kind.Partial_app.injEq] at h
    subst c
    simp only [LENGTH,DROP,TAKE,List.length_drop,not_or] at *
    split <;> try omega
    split <;> try omega
    refine ⟨_,rfl,?_⟩
    simp [clo_add_partial_args,← List.append_assoc]

/- HOL4: ∀max_app n v vs cl.
      dest_closure max_app NONE v vs = SOME (Partial_app cl) ∧ n ≤ LENGTH vs ⇒
      ∃cl0 used rest.
         vs = rest ++ used ∧ LENGTH rest = n ∧
         dest_closure max_app NONE v used = SOME (Partial_app cl0) ∧
         cl = clo_add_partial_args rest cl0 -/
theorem dest_closure_partial_split' : ∀ (max_app n : Nat) (w : v) (vs : List v) (cl : v),
    dest_closure max_app none w vs = some (Partial_app cl) ∧ n ≤ LENGTH vs →
      ∃ cl0 used rest, vs = rest ++ used ∧ LENGTH rest = n ∧
        dest_closure max_app none w used = some (Partial_app cl0) ∧
        cl = clo_add_partial_args rest cl0 := by
  intro m n w vs c h
  obtain ⟨z,hz,e⟩ := dest_closure_partial_split _ _ _ _ _ h
  exact ⟨z,DROP n vs,TAKE n vs,(List.take_append_drop n vs).symm,
    by simp [LENGTH,TAKE,Nat.min_eq_left h.2],hz,e⟩

/- HOL4: dest_closure max_app  NONE v (l1 ++ l2) = SOME (Full_app b env []) ∧ l1 ≠ [] ⇒
   ∃cl. dest_closure max_app NONE v l2 = SOME (Partial_app cl) ∧
        dest_closure max_app NONE cl l1 = SOME (Full_app b env []) -/
theorem dest_closure_NONE_Full_to_Partial {max_app : Nat} {w : v} {l1 l2 env : List v} {b : exp} :
    dest_closure max_app none w (l1 ++ l2) = some (Full_app b env []) ∧ l1 ≠ [] →
      ∃ cl, dest_closure max_app none w l2 = some (Partial_app cl) ∧
        dest_closure max_app none cl l1 = some (Full_app b env []) := by
  rintro ⟨h,hn⟩
  have le : LENGTH l1 + LENGTH l2 ≤ max_app := by
    unfold dest_closure at h
    dsimp only [check_loc,LENGTH,List.length_append] at h
    split at h <;> (try simp only [List.length_append] at *) <;> grind only
  suffices ∃ c, dest_closure max_app none w l2 = some (Partial_app c) by
    obtain ⟨c,he⟩ := this
    exact ⟨c,he,dest_closure_partial_twice _ _ _ _ _ _ ⟨le,h,he⟩⟩
  have hl := dest_closure_full_length _ _ _ _ _ _ _ h
  have hp : 0 < l1.length := by cases l1 <;> simp_all
  cases w <;> simp only [dest_closure,check_loc,clo_to_num_params,clo_to_partial_args,LENGTH,
    List.length_append,List.length_nil] at h hl ⊢ <;> try contradiction
  all_goals
    split at h <;> try contradiction
    simp only [not_or] at *
    split <;> try omega
    split <;> first | omega | exact ⟨_,rfl⟩

/- HOL4: ((dec_clock n s) with clock := y) = (s with clock := y) -/
theorem dec_clock_with_clock {n y : Nat} {s : state κ φ} :
    { dec_clock n s with clock := y } = { s with clock := y } := by
  rfl

/- HOL4: do_app op vs s = Rerr (Rabort (Rffi_error f)) ==> ?i. op = FFI i -/
theorem do_app_ffi_error_IMP {op : closLang.op} {vs : List v} {s : state κ φ} {f : final_event} :
    do_app op vs s = Rerr (Rabort (Rffi_error f)) → ∃ i, op = closLang.op.FFI i := by
  intro h
  have ht := Aux.M9PartB.appFacts op vs s
  rw [h] at ht
  rcases ht with h'|⟨f,i,_,e⟩
  · simp at h'
  · exact ⟨i,e⟩

/- HOL4: (do_app op vs (s with clock := s.clock + extra) =
    map_result (λ(v,s). (v,s with clock := s.clock + extra)) I (do_app op vs s)) -/
theorem do_app_add_to_clock {op : closLang.op} {vs : List v} {s : state κ φ} {extra : Nat} :
    do_app op vs { s with clock := s.clock + extra } =
      semanticPrimitivesProps.map_result
        (fun p : v × state κ φ => (p.1, { p.2 with clock := p.2.clock + extra })) HOL.I
        (do_app op vs s) := by
  let t : state κ φ := { s with clock := s.clock + extra }
  have h := Aux.M9PartB.appTransport op vs s t
  change do_app op vs t = _
  rw [show do_app op vs t = _ from h]
  rcases e : do_app op vs s with ⟨⟨x,u⟩⟩|err
  · obtain ⟨hc,hm,hd,ho,hf⟩ := do_app_const e
    simp only [semanticPrimitivesProps.map_result,Aux.M9PartB.withData,t,hc,hm,hd,ho,hf]
  · cases err <;> rfl

/- HOL4: do_install vs s = (Rval e,s') ⇒
   do_install vs (s with clock := s.clock + extra) =
     (Rval e, s' with clock := s'.clock + extra) -/
theorem do_install_add_to_clock {vs : List v} {s s' : state κ φ} {e : List exp} {extra : Nat} :
    do_install vs s = (Rval e, s') →
      do_install vs { s with clock := s.clock + extra } =
        (Rval e, { s' with clock := s'.clock + extra }) := by
  intro h
  have hp := (do_install_clock h).1
  unfold do_install at *
  dsimp only at *
  repeat' split at h <;> try (simp at h; done)
  all_goals
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp [*,show s.clock + extra ≠ 0 by omega,show s.clock + extra - 1 = s.clock - 1 + extra by omega]

/- HOL4: do_install vs s = (Rerr(Rabort Rtype_error),t) ⇒
   do_install vs (s with clock := s.clock + extra) =
     (Rerr(Rabort Rtype_error),t with clock := t.clock + extra) -/
theorem do_install_type_error_add_to_clock {vs : List v} {s t : state κ φ} {extra : Nat} :
    do_install vs s = (Rerr (Rabort Rtype_error), t) →
      do_install vs { s with clock := s.clock + extra } =
        (Rerr (Rabort Rtype_error), { t with clock := t.clock + extra }) := by
  intro h
  unfold do_install at *
  dsimp only at *
  repeat' split at h <;> try (simp at h; done)
  all_goals simp at h; subst t; simp [*]

/- HOL4: do_install vs s = (res,t) ==> res ≠ Rerr(Rraise r) -/
theorem do_install_not_Rraise {vs : List v} {s t : state κ φ} {res : result (List exp) v} {r : v} :
    do_install vs s = (res, t) → res ≠ Rerr (Rraise r) := by
  intro h he
  subst res
  unfold do_install at h
  dsimp only at h
  repeat' split at h
  all_goals simp at h

/- HOL4: do_install vs s = (res,t) ==> res ≠ Rerr(Rabort (Rffi_error f)) -/
theorem do_install_not_Rffi_error {vs : List v} {s t : state κ φ} {res : result (List exp) v}
    {f : final_event} : do_install vs s = (res, t) → res ≠ Rerr (Rabort (Rffi_error f)) := by
  intro h he
  subst res
  unfold do_install at h
  dsimp only at h
  repeat' split at h
  all_goals simp at h

end closProps

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

def bump (k : Nat) (s : state κ φ) := {s with clock := s.clock + k}

set_option maxHeartbeats 4000000 in
theorem clockSim (k : Nat) :
    (∀ (p : List exp × List v × state κ φ),
      (evaluate p).1 ≠ Rerr (Rabort Rtimeout_error) →
      evaluate (p.1,p.2.1,bump k p.2.2) = ((evaluate p).1,bump k (evaluate p).2)) ∧
    (∀ (l : Option Nat) (x : v) (xs : List v) (s : state κ φ),
      (evaluate_app l x xs s).1 ≠ Rerr (Rabort Rtimeout_error) →
      evaluate_app l x xs (bump k s) = ((evaluate_app l x xs s).1,bump k (evaluate_app l x xs s).2)) := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have hd (s : state κ φ) (n : Nat) (h : n ≤ s.clock) :
      dec_clock n (bump k s) = bump k (dec_clock n s) := by
    simp only [dec_clock,bump,show s.clock + k - n = s.clock - n + k by omega]
  have hc (s : state κ φ) : (bump k s).clock = s.clock + k := rfl
  have hm (s : state κ φ) : (bump k s).max_app = s.max_app := rfl
  have hr (s : state κ φ) : (bump k s).refs = s.refs := rfl
  have hf (s : state κ φ) : (bump k s).code = s.code := rfl
  have hu (s : state κ φ) (rs : fmap Nat (ref v)) :
      {bump k s with refs := rs} = bump k {s with refs := rs} := rfl
  have hi (vs : List v) (s u : state κ φ) (es : List exp)
      (h : do_install vs s = (Rval es,u)) :
      do_install vs (bump k s) = (Rval es,bump k u) := do_install_add_to_clock h
  have hie (vs : List v) (s u : state κ φ) (e : error_result v)
      (h : do_install vs s = (Rerr e,u)) (hn : e ≠ Rabort Rtimeout_error) :
      do_install vs (bump k s) = (Rerr e,bump k u) := by
    rcases e with _|(_|_|_)
    all_goals first | exact do_install_type_error_add_to_clock h | contradiction | exact False.elim (do_install_not_Rraise h rfl) | exact False.elim (do_install_not_Rffi_error h rfl)
  have ha (op : closLang.op) (vs : List v) (s : state κ φ) :
      do_app op vs (bump k s) = semanticPrimitivesProps.map_result
        (fun p => (p.1,bump k p.2)) HOL.I (do_app op vs s) := do_app_add_to_clock
  have herr (op : closLang.op) (vs : List v) (s : state κ φ) (e : error_result v)
      (h : do_app op vs s = Rerr e) : do_app op vs (bump k s) = Rerr e := by
    rw [ha,h]
    cases e <;> rfl
  apply evaluate.mutual_induct
  all_goals
    intros
    rename_i hn
    simp only [evaluate_def] at hn ⊢
    try simp only [he,fix_clock_evaluate] at *
  all_goals
    first
    | (simp_all only [ne_eq, result.Rerr.injEq, reduceCtorEq, not_false_eq_true, true_implies, if_true, if_false] <;>
       grind (splits := 12) only [semanticPrimitivesProps.map_result,HOL.I])
    | try grind (splits := 12) only [semanticPrimitivesProps.map_result,HOL.I]

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

/- HOL4: (∀p es env ^s r s'.
       p = (es,env,s) ∧
       evaluate (es,env,s) = (r,s') ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate (es,env,s with clock := s.clock + extra) =
         (r,s' with clock := s'.clock + extra)) ∧
   (∀loc_opt v rest_args ^s r s'.
       evaluate_app loc_opt v rest_args s = (r,s') ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate_app loc_opt v rest_args (s with clock := s.clock + extra) =
         (r,s' with clock := s'.clock + extra)) -/
theorem evaluate_add_to_clock {extra : Nat} :
    (∀ (p : List exp × List v × state κ φ) (es : List exp) (env : List v) (s : state κ φ)
        (r : result (List v) v) (s' : state κ φ),
      p = (es, env, s) ∧ evaluate (es, env, s) = (r, s') ∧ r ≠ Rerr (Rabort Rtimeout_error) →
        evaluate (es, env, { s with clock := s.clock + extra }) =
          (r, { s' with clock := s'.clock + extra })) ∧
    (∀ (loc_opt : Option Nat) (w : v) (rest_args : List v) (s : state κ φ) (r : result (List v) v)
        (s' : state κ φ),
      evaluate_app loc_opt w rest_args s = (r, s') ∧ r ≠ Rerr (Rabort Rtimeout_error) →
        evaluate_app loc_opt w rest_args { s with clock := s.clock + extra } =
          (r, { s' with clock := s'.clock + extra })) := by
  constructor
  · rintro _ es env s r u ⟨rfl,h,hn⟩
    have hs := (Aux.M9PartB.clockSim extra (κ := κ) (φ := φ)).1 (es,env,s)
    rw [h] at hs
    exact hs hn
  · rintro l x xs s r u ⟨h,hn⟩
    have hs := (Aux.M9PartB.clockSim extra).2 l x xs s
    rw [h] at hs
    exact hs hn

/- HOL4: ∀s' s r es env.
    evaluate (es,env,s) = (r,s') ∧ r ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀extra. evaluate (es,env,s with clock := s.clock + extra) = (r,s' with clock := s'.clock + extra) -/
theorem evaluate_add_clock : ∀ (s' s : state κ φ) (r : result (List v) v) (es : List exp) (env : List v),
    evaluate (es, env, s) = (r, s') ∧ r ≠ Rerr (Rabort Rtimeout_error) →
      ∀ (extra : Nat), evaluate (es, env, { s with clock := s.clock + extra }) =
        (r, { s' with clock := s'.clock + extra }) := by
  intro t s r es env h k
  exact (evaluate_add_to_clock (extra := k)).1 (es,env,s) es env s r t ⟨rfl,h⟩

/- HOL4: evaluate (es,env,initial_state ffi ma code co cc pe k) = (r,s') ∧
  r ≠ Rerr (Rabort Rtimeout_error) ⇒
  ∀extra.
    evaluate (es,env,initial_state ffi ma code co cc pe (k + extra)) =
    (r,s' with clock := s'.clock + extra) -/
theorem evaluate_add_clock_initial_state {es : List exp} {env : List v} {io : ffi_state φ} {ma : Nat}
    {code : fmap Nat (Nat × exp × metadata)} {co : clos_co κ} {cc : clos_cc κ} {pe : Nat → Nat → Prop}
    {k : Nat} {r : result (List v) v} {s' : state κ φ} :
    evaluate (es, env, closSem.initial_state io ma code co cc pe k) = (r, s') ∧
    r ≠ Rerr (Rabort Rtimeout_error) →
      ∀ (extra : Nat), evaluate (es, env, closSem.initial_state io ma code co cc pe (k + extra)) =
        (r, { s' with clock := s'.clock + extra }) := by
  intro h k'
  exact evaluate_add_clock _ _ _ _ _ h k'

/- HOL4: do_app op vs s = Rval(v,s') ⇒
   s.ffi.io_events ≼ s'.ffi.io_events -/
theorem do_app_io_events_mono {op : closLang.op} {vs : List v} {s s' : state κ φ} {w : v} :
    do_app op vs s = Rval (w, s') → isPREFIX s.ffi.io_events s'.ffi.io_events := by
  intro h
  have ht := Aux.M9PartB.appFacts op vs s
  rw [h] at ht
  exact ht

/- HOL4: (∀p. ((SND(SND p)):('c,'ffi) closSem$state).ffi.io_events ≼ (SND (evaluate p)).ffi.io_events) ∧
   (∀loc_opt v rest ^s.
     s.ffi.io_events ≼ (SND(evaluate_app loc_opt v rest s)).ffi.io_events) -/
theorem evaluate_io_events_mono :
    (∀ (p : List exp × List v × state κ φ),
      isPREFIX p.2.2.ffi.io_events (evaluate p).2.ffi.io_events) ∧
    (∀ (loc_opt : Option Nat) (w : v) (rest : List v) (s : state κ φ),
      isPREFIX s.ffi.io_events (evaluate_app loc_opt w rest s).2.ffi.io_events) := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have refl (a : List io_event) : isPREFIX a a := by induction a <;> simp_all [isPREFIX]
  have tr (a b c : List io_event) : isPREFIX a b → isPREFIX b c → isPREFIX a c := by
    induction a generalizing b c with
    | nil => simp [isPREFIX]
    | cons a l ih =>
      cases b <;> cases c <;> simp [isPREFIX] <;> grind only
  have hi (l : List v) (s : state κ φ) : (do_install l s).2.ffi = s.ffi := (do_install_const rfl).2
  have ha (op : closLang.op) (l : List v) (s : state κ φ) (x : v) (t : state κ φ) :
      do_app op l s = Rval (x,t) → isPREFIX s.ffi.io_events t.ffi.io_events := do_app_io_events_mono
  apply evaluate.mutual_induct
  all_goals
    intros
    conv => rhs; first | rw [evaluate.eq_def] | rw [evaluate_app.eq_def]
    try simp only [he] at *
    try grind (splits := 12) only [fix_clock_evaluate,do_app_io_events_mono,do_install_const,dec_clock]
  all_goals rename_i heq _; have hp := do_app_io_events_mono heq; grind only [fix_clock_evaluate]

/- HOL4: evaluate (es,env,s) = (r,s') ⇒
    s.ffi.io_events ≼ s'.ffi.io_events -/
theorem evaluate_io_events_mono_imp {es : List exp} {env : List v} {s s' : state κ φ}
    {r : result (List v) v} :
    evaluate (es, env, s) = (r, s') → isPREFIX s.ffi.io_events s'.ffi.io_events := by
  intro h
  have hh := evaluate_io_events_mono.1 (es,env,s)
  rw [h] at hh
  exact hh

/- HOL4: (s with clock := k).ffi = s.ffi -/
theorem with_clock_ffi {s : state κ φ} {k : Nat} : ({ s with clock := k } : state κ φ).ffi = s.ffi := by
  rfl

end closProps

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

set_option maxHeartbeats 5000000 in
theorem prefixSim (k : Nat) :
    (∀ (p : List exp × List v × state κ φ),
      (evaluate p).1 = Rerr (Rabort Rtimeout_error) →
      isPREFIX (evaluate p).2.ffi.io_events
        (evaluate (p.1,p.2.1,{p.2.2 with clock := p.2.2.clock + k})).2.ffi.io_events) ∧
    (∀ (l : Option Nat) (x : v) (xs : List v) (s : state κ φ),
      (evaluate_app l x xs s).1 = Rerr (Rabort Rtimeout_error) →
      isPREFIX (evaluate_app l x xs s).2.ffi.io_events
        (evaluate_app l x xs {s with clock := s.clock + k}).2.ffi.io_events) := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have refl (a : List io_event) : isPREFIX a a := by induction a <;> simp_all [isPREFIX]
  have tr (a b c : List io_event) : isPREFIX a b → isPREFIX b c → isPREFIX a c := by
    induction a generalizing b c with
    | nil => simp [isPREFIX]
    | cons a l ih =>
      cases b <;> cases c <;> simp [isPREFIX] <;> grind only
  have hi (l : List v) (s : state κ φ) : (do_install l s).2.ffi = s.ffi := (do_install_const rfl).2
  have ha (op : closLang.op) (l : List v) (s : state κ φ) (x : v) (t : state κ φ) :
      do_app op l s = Rval (x,t) → isPREFIX s.ffi.io_events t.ffi.io_events := do_app_io_events_mono
  have ev (es : List exp) (env : List v) (s : state κ φ) :
      isPREFIX s.ffi.io_events (evaluate (es,env,s)).2.ffi.io_events :=
    evaluate_io_events_mono.1 (es,env,s)
  have ap := (evaluate_io_events_mono (κ := κ) (φ := φ)).2
  have step (es : List exp) (env : List v) (s u : state κ φ) (vs : List v)
      (h : evaluate (es,env,s) = (Rval vs,u)) :
      evaluate (es,env,{s with clock := s.clock + k}) = (Rval vs,{u with clock := u.clock + k}) :=
    evaluate_add_clock _ _ _ _ _ ⟨h,by simp⟩ k
  have hd (s : state κ φ) (n : Nat) (h : n ≤ s.clock) :
      dec_clock n {s with clock := s.clock + k} =
      {dec_clock n s with clock := (dec_clock n s).clock + k} := by
    simp only [dec_clock,show s.clock + k - n = s.clock - n + k by omega]
  have hi' (vs : List v) (s u : state κ φ) (es : List exp)
      (h : do_install vs s = (Rval es,u)) :
      do_install vs {s with clock := s.clock + k} = (Rval es,{u with clock := u.clock + k}) :=
    do_install_add_to_clock h
  have never (op : closLang.op) (vs : List v) (s : state κ φ) :
      do_app op vs s ≠ Rerr (Rabort Rtimeout_error) := by
    intro h
    have t := appFacts op vs s
    rw [h] at t
    simp at t
  apply evaluate.mutual_induct
  all_goals
    intros
    rename_i hn
    simp only [evaluate_def] at hn ⊢
    try simp only [he,fix_clock_evaluate] at *
  all_goals
    try simp only [*, reduceCtorEq, if_true, if_false, result.Rerr.injEq] at hn
  all_goals
    try grind (splits := 12) only [dec_clock_ffi]
  case case15 =>
    rename_i h
    have h' := evaluate_add_clock _ _ _ _ _ ⟨h,by simp⟩ k
    grind only

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

/- HOL4: (∀p es env ^s.
     p = (es,env,s) ⇒
     (SND(evaluate p)).ffi.io_events ≼
     (SND(evaluate (es,env,s with clock := s.clock + extra))).ffi.io_events) ∧
   (∀l v r ^s.
     (SND(evaluate_app l v r s)).ffi.io_events ≼
     (SND(evaluate_app l v r (s with clock := s.clock + extra))).ffi.io_events) -/
theorem evaluate_add_to_clock_io_events_mono {extra : Nat} :
    (∀ (p : List exp × List v × state κ φ) (es : List exp) (env : List v) (s : state κ φ),
      p = (es, env, s) →
        isPREFIX (evaluate p).2.ffi.io_events
          (evaluate (es, env, { s with clock := s.clock + extra })).2.ffi.io_events) ∧
    (∀ (l : Option Nat) (w : v) (r : List v) (s : state κ φ),
      isPREFIX (evaluate_app l w r s).2.ffi.io_events
        (evaluate_app l w r { s with clock := s.clock + extra }).2.ffi.io_events) := by
  have refl (a : List io_event) : isPREFIX a a := by induction a <;> simp_all [isPREFIX]
  constructor
  · rintro _ es env s rfl
    by_cases h : (evaluate (es,env,s)).1 = Rerr (Rabort Rtimeout_error)
    · exact (Aux.M9PartB.prefixSim extra).1 (es,env,s) h
    · have e := (Aux.M9PartB.clockSim extra).1 (es,env,s) h
      dsimp only [Aux.M9PartB.bump] at e
      rw [e]
      apply refl
  · intro l x xs s
    by_cases h : (evaluate_app l x xs s).1 = Rerr (Rabort Rtimeout_error)
    · exact (Aux.M9PartB.prefixSim extra).2 l x xs s h
    · have e := (Aux.M9PartB.clockSim extra).2 l x xs s h
      dsimp only [Aux.M9PartB.bump] at e
      rw [e]
      apply refl

/- HOL4: do_app op args s ≠ Rerr (Rabort Rtimeout_error) -/
theorem do_app_never_timesout {op : closLang.op} {args : List v} {s : state κ φ} :
    do_app op args s ≠ Rerr (Rabort Rtimeout_error) := by
  intro h
  have ht := Aux.M9PartB.appFacts op args s
  rw [h] at ht
  rcases ht with h'|⟨f,i,h',_⟩ <;> simp at h'

/- HOL4: (∀v (s:('c,'ffi) closSem$state).
      evaluate v = (Rerr (Rabort Rtimeout_error), s) ⇒ s.clock = 0) ∧
   (∀locopt v env (s:('c,'ffi) closSem$state) s'.
       evaluate_app locopt v env s = (Rerr (Rabort Rtimeout_error), s') ⇒
       s'.clock = 0) -/
theorem evaluate_timeout_clocks0 :
    (∀ (p : List exp × List v × state κ φ) (s : state κ φ),
      evaluate p = (Rerr (Rabort Rtimeout_error), s) → s.clock = 0) ∧
    (∀ (locopt : Option Nat) (w : v) (env : List v) (s s' : state κ φ),
      evaluate_app locopt w env s = (Rerr (Rabort Rtimeout_error), s') → s'.clock = 0) := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  have hi (vs : List v) (s u : state κ φ) :
      do_install vs s = (Rerr (Rabort Rtimeout_error),u) → u.clock = 0 := by
    intro h
    unfold do_install at h
    dsimp only at h
    repeat' split at h <;> try (simp at h; done)
    all_goals simp at h; subst u; simp [*]
  apply evaluate.mutual_induct
  all_goals
    intros
    rename_i h
    first | rw [evaluate.eq_def] at h | rw [evaluate_app.eq_def] at h
    try simp only [he] at *
    grind (splits := 15) only [fix_clock_evaluate,do_app_never_timesout]

/- HOL4: closSem$evaluate(es,env,s0) = (Rval [], s) ⇔ s0 = s ∧ es = [] -/
theorem evaluate_eq_nil {es : List exp} {env : List v} {s0 s : state κ φ} :
    closSem.evaluate (es, env, s0) = (Rval [], s) ↔ s0 = s ∧ es = [] := by
  constructor
  · intro h
    have hh := evaluate_IMP_LENGTH h
    have : es = [] := List.length_eq_zero_iff.mp hh
    subst es
    simp [evaluate_def.1] at h
    exact ⟨h,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact evaluate_def.1 _ _

/- HOL4: op_gbag (GlobOp (SetGlobal n)) = BAG_INSERT n {||} ∧
  op_gbag _ = {||} -/
def op_gbag : op → bag Nat
  | .GlobOp (.SetGlobal n) => BAG_INSERT n EMPTY_BAG
  | _ => EMPTY_BAG

/- HOL4: (set_globals (Var _ _) = {||}) ∧
  (set_globals (If _ e1 e2 e3) =
    set_globals e1 ⊎ set_globals e2 ⊎ set_globals e3) ∧
  (set_globals (Let _ binds e) = set_globals e ⊎ elist_globals binds) ∧
  (set_globals (Raise _ e) = set_globals e) ∧
  (set_globals (Handle _ e1 e2) = set_globals e1 ⊎ set_globals e2) ∧
  (set_globals (Tick _ e) = set_globals e) ∧
  (set_globals (Call _ _ _ args) = elist_globals args) ∧
  (set_globals (App _ _ f args) = set_globals f ⊎ elist_globals args) ∧
  (set_globals (Fn _ _ _ _ bod) = set_globals bod) ∧
  (set_globals (Letrec _ _ _ fbinds bod) =
    set_globals bod ⊎ elist_globals (MAP SND fbinds)) ∧
  (set_globals (Op _ opn args) = op_gbag opn ⊎ elist_globals args) ∧
  (elist_globals [] = {||}) ∧
  (elist_globals (e::es) = set_globals e ⊎ elist_globals es) -/
mutual
def set_globals : exp → bag Nat
  | .Var _ _ => EMPTY_BAG
  | .If _ e1 e2 e3 => BAG_UNION (BAG_UNION (set_globals e1) (set_globals e2)) (set_globals e3)
  | .Let _ binds e => BAG_UNION (set_globals e) (elist_globals binds)
  | .Raise _ e => set_globals e
  | .Handle _ e1 e2 => BAG_UNION (set_globals e1) (set_globals e2)
  | .Tick _ e => set_globals e
  | .Call _ _ _ args => elist_globals args
  | .App _ _ f args => BAG_UNION (set_globals f) (elist_globals args)
  | .Fn _ _ _ _ bod => set_globals bod
  | .Letrec _ _ _ fns bod => BAG_UNION (set_globals bod) (elist_globals (MAP Prod.snd fns))
  | .Op _ opn args => BAG_UNION (op_gbag opn) (elist_globals args)
termination_by e => sizeOf e
decreasing_by clos_decr

def elist_globals : List exp → bag Nat
  | [] => EMPTY_BAG
  | e :: es => BAG_UNION (set_globals e) (elist_globals es)
termination_by es => sizeOf es
decreasing_by clos_decr
end

/- HOL4: (vsgc_free (Closure _ VL1 VL2 _ body) ⇔
     set_globals body = {||} ∧
     EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
  (vsgc_free (Recclosure _ VL1 VL2 bods _) ⇔
     elist_globals (MAP SND bods) = {||} ∧
     EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
  (vsgc_free (Block _ VL) ⇔ EVERY vsgc_free VL) ∧
  (vsgc_free _ ⇔ T) -/
def vsgc_free : v → Prop
  | .Closure _ VL1 VL2 _ body =>
      set_globals body = EMPTY_BAG ∧ (∀ x ∈ VL1, vsgc_free x) ∧ ∀ x ∈ VL2, vsgc_free x
  | .Recclosure _ VL1 VL2 bods _ =>
      elist_globals (MAP Prod.snd bods) = EMPTY_BAG ∧ (∀ x ∈ VL1, vsgc_free x) ∧ ∀ x ∈ VL2, vsgc_free x
  | .Block _ VL => ∀ x ∈ VL, vsgc_free x
  | _ => True
termination_by x => sizeOf x
decreasing_by hol_decr

/- HOL4: (∀v1 v0 body VL2 VL1.
     vsgc_free (Closure v0 VL1 VL2 v1 body) ⇔ set_globals body = {||} ∧ EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
  (∀v3 v2 bods VL2 VL1.
     vsgc_free (Recclosure v2 VL1 VL2 bods v3) ⇔
     elist_globals (MAP SND bods) = {||} ∧ EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
  (∀v4 VL. vsgc_free (Block v4 VL) ⇔ EVERY vsgc_free VL) ∧ (∀v. vsgc_free (Number v)) ∧ (∀v6. vsgc_free (Word64 v6)) ∧
  (∀v9. vsgc_free (ByteVector v9)) ∧ ∀v11 v10. vsgc_free (RefPtr v10 v11) -/
theorem vsgc_free_def :
    (∀ (v1 : Nat) (v0 : Option Nat) (body : exp) (VL2 VL1 : List v),
      vsgc_free (Closure v0 VL1 VL2 v1 body) ↔
        set_globals body = EMPTY_BAG ∧ EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
    (∀ (v3 : Nat) (v2 : Option Nat) (bods : List (Nat × exp)) (VL2 VL1 : List v),
      vsgc_free (Recclosure v2 VL1 VL2 bods v3) ↔
        elist_globals (MAP Prod.snd bods) = EMPTY_BAG ∧ EVERY vsgc_free VL1 ∧ EVERY vsgc_free VL2) ∧
    (∀ (v4 : Nat) (VL : List v), vsgc_free (Block v4 VL) ↔ EVERY vsgc_free VL) ∧
    (∀ (i : _root_.Int), vsgc_free (Number i)) ∧
    (∀ (v6 : word64), vsgc_free (Word64 v6)) ∧
    (∀ (v9 : List word8), vsgc_free (ByteVector v9)) ∧
    ∀ (v11 : Nat) (v10 : Prop), vsgc_free (RefPtr v10 v11) := by
  have he (l : List v) : EVERY vsgc_free l ↔ ∀ x ∈ l, vsgc_free x := by
    induction l <;> simp_all [EVERY]
  simp [vsgc_free,he]

/- HOL4: vsgc_free Unit -/
theorem vsgc_free_Unit : vsgc_free closSem.Unit := by
  simp [closSem.Unit,vsgc_free]

/- HOL4: vsgc_free (Boolv b) -/
theorem vsgc_free_Boolv {b : Prop} : vsgc_free (closSem.Boolv b) := by
  simp [closSem.Boolv,vsgc_free]

/- HOL4: (rsgc_free (Rval vs) ⇔ EVERY vsgc_free vs) ∧
  (rsgc_free (Rerr (Rabort _)) ⇔ T) ∧
  (rsgc_free (Rerr (Rraise v)) ⇔ vsgc_free v) -/
def rsgc_free : result (List v) v → Prop
  | .Rval vs => EVERY vsgc_free vs
  | .Rerr (.Rabort _) => True
  | .Rerr (.Rraise x) => vsgc_free x

/- HOL4: (esgc_free (Var _ _) ⇔ T) ∧
  (esgc_free (If _ e1 e2 e3) ⇔ esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3) ∧
  (esgc_free (Let _ binds e) ⇔ EVERY esgc_free binds ∧ esgc_free e) ∧
  (esgc_free (Raise _ e) ⇔ esgc_free e) ∧
  (esgc_free (Handle _ e1 e2) ⇔ esgc_free e1 ∧ esgc_free e2) ∧
  (esgc_free (Tick _ e) ⇔ esgc_free e) ∧
  (esgc_free (Call _ _ _ args) ⇔ EVERY esgc_free args) ∧
  (esgc_free (App _ _ e args) ⇔ esgc_free e ∧ EVERY esgc_free args) ∧
  (esgc_free (Fn _ _ _ _ b) ⇔ set_globals b = {||}) ∧
  (esgc_free (Letrec _ _ _ binds bod) ⇔
    elist_globals (MAP SND binds) = {||} ∧ esgc_free bod) ∧
  (esgc_free (Op _ _ args) ⇔ EVERY esgc_free args) -/
def esgc_free : exp → Prop
  | .Var _ _ => True
  | .If _ e1 e2 e3 => esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3
  | .Let _ binds e => (∀ x ∈ binds, esgc_free x) ∧ esgc_free e
  | .Raise _ e => esgc_free e
  | .Handle _ e1 e2 => esgc_free e1 ∧ esgc_free e2
  | .Tick _ e => esgc_free e
  | .Call _ _ _ args => ∀ x ∈ args, esgc_free x
  | .App _ _ e args => esgc_free e ∧ ∀ x ∈ args, esgc_free x
  | .Fn _ _ _ _ b => set_globals b = EMPTY_BAG
  | .Letrec _ _ _ binds bod => elist_globals (MAP Prod.snd binds) = EMPTY_BAG ∧ esgc_free bod
  | .Op _ _ args => ∀ x ∈ args, esgc_free x
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: (∀v1 v0. esgc_free (Var v0 v1)) ∧
  (∀v2 e3 e2 e1. esgc_free (If v2 e1 e2 e3) ⇔ esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3) ∧
  (∀v3 e binds. esgc_free (Let v3 binds e) ⇔ EVERY esgc_free binds ∧ esgc_free e) ∧
  (∀v4 e. esgc_free (Raise v4 e) ⇔ esgc_free e) ∧
  (∀v5 e2 e1. esgc_free (Handle v5 e1 e2) ⇔ esgc_free e1 ∧ esgc_free e2) ∧
  (∀v6 e. esgc_free (Tick v6 e) ⇔ esgc_free e) ∧
  (∀v9 v8 v7 args. esgc_free (Call v7 v8 v9 args) ⇔ EVERY esgc_free args) ∧
  (∀v11 v10 e args. esgc_free (App v10 v11 e args) ⇔ esgc_free e ∧ EVERY esgc_free args) ∧
  (∀v15 v14 v13 v12 b. esgc_free (Fn v12 v13 v14 v15 b) ⇔ set_globals b = {||}) ∧
  (∀v18 v17 v16 bod binds.
     esgc_free (Letrec v16 v17 v18 binds bod) ⇔ elist_globals (MAP SND binds) = {||} ∧ esgc_free bod) ∧
  ∀v20 v19 args. esgc_free (Op v19 v20 args) ⇔ EVERY esgc_free args -/
theorem esgc_free_def :
    (∀ (v1 : Nat) (v0 : tra), esgc_free (.Var v0 v1)) ∧
    (∀ (v2 : tra) (e3 e2 e1 : exp),
      esgc_free (.If v2 e1 e2 e3) ↔ esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3) ∧
    (∀ (v3 : tra) (e : exp) (binds : List exp),
      esgc_free (.Let v3 binds e) ↔ EVERY esgc_free binds ∧ esgc_free e) ∧
    (∀ (v4 : tra) (e : exp), esgc_free (.Raise v4 e) ↔ esgc_free e) ∧
    (∀ (v5 : tra) (e2 e1 : exp), esgc_free (.Handle v5 e1 e2) ↔ esgc_free e1 ∧ esgc_free e2) ∧
    (∀ (v6 : tra) (e : exp), esgc_free (.Tick v6 e) ↔ esgc_free e) ∧
    (∀ (v9 v8 : Nat) (v7 : tra) (args : List exp),
      esgc_free (.Call v7 v8 v9 args) ↔ EVERY esgc_free args) ∧
    (∀ (v11 : Option Nat) (v10 : tra) (e : exp) (args : List exp),
      esgc_free (.App v10 v11 e args) ↔ esgc_free e ∧ EVERY esgc_free args) ∧
    (∀ (v15 : Nat) (v14 : Option (List Nat)) (v13 : Option Nat) (v12 : mlstring.mlstring) (b : exp),
      esgc_free (.Fn v12 v13 v14 v15 b) ↔ set_globals b = EMPTY_BAG) ∧
    (∀ (v18 : Option (List Nat)) (v17 : Option Nat) (v16 : List mlstring.mlstring) (bod : exp)
        (binds : List (Nat × exp)),
      esgc_free (.Letrec v16 v17 v18 binds bod) ↔
        elist_globals (MAP Prod.snd binds) = EMPTY_BAG ∧ esgc_free bod) ∧
    ∀ (v20 : closLang.op) (v19 : tra) (args : List exp),
      esgc_free (.Op v19 v20 args) ↔ EVERY esgc_free args := by
  have he (l : List exp) : EVERY esgc_free l ↔ ∀ x ∈ l, esgc_free x := by
    induction l <;> simp_all [EVERY]
  simp [esgc_free,he]

/- HOL4: ssgc_free ^s ⇔
    (∀n m e md. FLOOKUP s.code n = SOME (m,e,md) ⇒ set_globals e = {||}) ∧
    (∀n vl. FLOOKUP s.refs n = SOME (ValueArray vl) ⇒ EVERY vsgc_free vl) ∧
    (∀n m v. FLOOKUP s.refs n = SOME (Thunk m v) ⇒ vsgc_free v) ∧
    (∀v. MEM (SOME v) s.globals ⇒ vsgc_free v) ∧
    (∀n exp aux. SND (s.compile_oracle n) = (exp, aux) ⇒ EVERY esgc_free exp ∧
         elist_globals (MAP (FST o SND o SND) aux) = {||}) -/
def ssgc_free (s : state κ φ) : Prop :=
  (∀ n m e md, FLOOKUP s.code n = some (m, e, md) → set_globals e = EMPTY_BAG) ∧
  (∀ n vl, FLOOKUP s.refs n = some (.ValueArray vl) → EVERY vsgc_free vl) ∧
  (∀ n m x, FLOOKUP s.refs n = some (.Thunk m x) → vsgc_free x) ∧
  (∀ x, MEM (some x) s.globals → vsgc_free x) ∧
  (∀ n es aux, (s.compile_oracle n).2 = (es, aux) →
    EVERY esgc_free es ∧ elist_globals (MAP (Prod.fst ∘ Prod.snd ∘ Prod.snd) aux) = EMPTY_BAG)

/- HOL4: ssgc_free (s with clock updated_by f) = ssgc_free s -/
theorem ssgc_free_clockupd {s : state κ φ} {f : Nat → Nat} :
    ssgc_free { s with clock := f s.clock } = ssgc_free s := by
  rfl

/- HOL4: ssgc_free (dec_clock n s) ⇔ ssgc_free s -/
theorem ssgc_free_dec_clock {n : Nat} {s : state κ φ} : ssgc_free (dec_clock n s) ↔ ssgc_free s := by
  rfl

/- HOL4: elist_globals l = {||} ⇔ ∀e. MEM e l ⇒ set_globals e = {||} -/
theorem elglobals_EQ_EMPTY {l : List exp} :
    elist_globals l = EMPTY_BAG ↔ ∀ e, MEM e l → set_globals e = EMPTY_BAG := by
  have h (a b : bag Nat) : BAG_UNION a b = EMPTY_BAG ↔ a = EMPTY_BAG ∧ b = EMPTY_BAG := by
    constructor
    · intro he
      constructor <;> funext n <;> have ht := congrFun he n <;>
        simp only [BAG_UNION,EMPTY_BAG] at * <;> omega
    · rintro ⟨rfl,rfl⟩; rfl
  induction l <;> simp_all [elist_globals,h,MEM]

/- HOL4: set_globals e = {||} ⇒ esgc_free e -/
theorem set_globals_empty_esgc_free {e : exp} : set_globals e = EMPTY_BAG → esgc_free e := by
  have h (a b : bag Nat) : BAG_UNION a b = EMPTY_BAG ↔ a = EMPTY_BAG ∧ b = EMPTY_BAG := by
    constructor
    · intro he
      constructor <;> funext n <;> have ht := congrFun he n <;>
        simp only [BAG_UNION,EMPTY_BAG] at * <;> omega
    · rintro ⟨rfl,rfl⟩; rfl
  induction e using (_root_.measure (fun x : exp => sizeOf x)).wf.induction with
  | h e ih =>
    have aux (xs : List exp) (lt : sizeOf xs < sizeOf e) (he : elist_globals xs = EMPTY_BAG) :
        ∀ x ∈ xs, esgc_free x := by
      intro x hx
      exact ih x (Nat.lt_trans (List.sizeOf_lt_of_mem hx) lt) (elglobals_EQ_EMPTY.mp he _ hx)
    cases e <;> simp only [set_globals,esgc_free,h] at *
    all_goals
      intro he
      repeat' first
        | assumption
        | trivial
        | apply And.intro
        | (apply ih _ (by change sizeOf _ < sizeOf _; simp; omega); grind)
        | (apply aux _ (by simp; omega); grind)
    all_goals grind

/- HOL4: ∀a b. elist_globals (a++b) =
  elist_globals a ⊎ elist_globals b -/
theorem elist_globals_append : ∀ (a b : List exp),
    elist_globals (a ++ b) = BAG_UNION (elist_globals a) (elist_globals b) := by
  intro a b
  induction a with
  | nil => funext n; simp [elist_globals,BAG_UNION,EMPTY_BAG]
  | cons a l ih =>
    rw [List.cons_append,elist_globals,ih,elist_globals]
    funext n
    simp [BAG_UNION,Nat.add_assoc]

/- HOL4: elist_globals es = FOLDR BAG_UNION {||} (MAP set_globals es) -/
theorem elist_globals_FOLDR {es : List exp} :
    elist_globals es = FOLDR BAG_UNION EMPTY_BAG (MAP set_globals es) := by
  induction es <;> simp_all [elist_globals,FOLDR,MAP]

/- HOL4: ∀ls. elist_globals (REVERSE ls) = elist_globals ls -/
theorem elist_globals_reverse : ∀ (ls : List exp), elist_globals (REVERSE ls) = elist_globals ls := by
  intro ls
  induction ls with
  | nil => rfl
  | cons a l ih =>
    rw [REVERSE,List.reverse_cons,elist_globals_append,ih,elist_globals,elist_globals]
    funext x
    simp [elist_globals,BAG_UNION,EMPTY_BAG,Nat.add_comm]

/- HOL4: isClos (Closure x1 x2 x3 x4 x5) = T /\
  isClos (Recclosure y1 y2 y3 y4 y5) = T /\
  isClos _ = F -/
def isClos : v → Prop
  | .Closure _ _ _ _ _ => True
  | .Recclosure _ _ _ _ _ => True
  | _ => False

/- HOL4: isClos x <=>
    (?x1 x2 x3 x4 x5. x = Closure x1 x2 x3 x4 x5) \/
    (?y1 y2 y3 y4 y5. x = Recclosure y1 y2 y3 y4 y5) -/
theorem isClos_cases {x : v} :
    isClos x ↔
      (∃ x1 x2 x3 x4 x5, x = Closure x1 x2 x3 x4 x5) ∨
      (∃ y1 y2 y3 y4 y5, x = Recclosure y1 y2 y3 y4 y5) := by
  cases x <;> simp [isClos,and_assoc]

/- HOL4: simple_val_rel vr <=>
   (∀x n. vr x (Number n) ⇔ x = Number n) ∧
   (∀x p n.
      vr x (Block n p) ⇔
      ∃xs. x = Block n xs ∧ LIST_REL vr xs p) ∧
   (∀x p. vr x (Word64 p) ⇔ x = Word64 p) ∧
   (∀x p. vr x (ByteVector p) ⇔ x = ByteVector p) ∧
   (∀x p b. vr x (RefPtr b p) ⇔ x = RefPtr b p) ∧
   (∀x5 x4 x3 x2 x1 x.
      vr x (Closure x1 x2 x3 x4 x5) ==> isClos x) ∧
   (∀y5 y4 y3 y2 y1 x.
      vr x (Recclosure y1 y2 y3 y4 y5) ==> isClos x) -/
def simple_val_rel (vr : v → v → Prop) : Prop :=
  (∀ x n, vr x (Number n) ↔ x = Number n) ∧
  (∀ x p n, vr x (Block n p) ↔ ∃ xs, x = Block n xs ∧ LIST_REL vr xs p) ∧
  (∀ x p, vr x (Word64 p) ↔ x = Word64 p) ∧
  (∀ x p, vr x (ByteVector p) ↔ x = ByteVector p) ∧
  (∀ x p b, vr x (RefPtr b p) ↔ x = RefPtr b p) ∧
  (∀ x5 x4 x3 x2 x1 x, vr x (Closure x1 x2 x3 x4 x5) → isClos x) ∧
  (∀ y5 y4 y3 y2 y1 x, vr x (Recclosure y1 y2 y3 y4 y5) → isClos x)

/- HOL4: simple_val_rel vr <=>
     (∀x n. vr x (Number n) ⇔ x = Number n) ∧
     (∀x p n.
        vr x (Block n p) ⇔
        ∃xs. x = Block n xs ∧ LIST_REL vr xs p) ∧
     (∀x p. vr x (Word64 p) ⇔ x = Word64 p) ∧
     (∀x p. vr x (ByteVector p) ⇔ x = ByteVector p) ∧
     (∀x p b. vr x (RefPtr b p) ⇔ x = RefPtr b p) ∧
     (∀x5 x4 x3 x2 x1 x.
        vr x (Closure x1 x2 x3 x4 x5) ==> isClos x) ∧
     (∀y5 y4 y3 y2 y1 x.
        vr x (Recclosure y1 y2 y3 y4 y5) ==> isClos x) /\
     (!b1 b2. vr (Boolv b1) (Boolv b2) <=> (b1 = b2)) /\
     (vr (Unit) (Unit) <=> T) -/
theorem simple_val_rel_alt {vr : v → v → Prop} :
    simple_val_rel vr ↔
      (∀ x n, vr x (Number n) ↔ x = Number n) ∧
      (∀ x p n, vr x (Block n p) ↔ ∃ xs, x = Block n xs ∧ LIST_REL vr xs p) ∧
      (∀ x p, vr x (Word64 p) ↔ x = Word64 p) ∧
      (∀ x p, vr x (ByteVector p) ↔ x = ByteVector p) ∧
      (∀ x p b, vr x (RefPtr b p) ↔ x = RefPtr b p) ∧
      (∀ x5 x4 x3 x2 x1 x, vr x (Closure x1 x2 x3 x4 x5) → isClos x) ∧
      (∀ y5 y4 y3 y2 y1 x, vr x (Recclosure y1 y2 y3 y4 y5) → isClos x) ∧
      (∀ b1 b2 : Prop, vr (closSem.Boolv b1) (closSem.Boolv b2) ↔ b1 = b2) ∧
      (vr closSem.Unit closSem.Unit ↔ True) := by
  constructor
  · rintro ⟨n,b,w,y,r,c,d⟩
    refine ⟨n,b,w,y,r,c,d,?_,?_⟩
    · intro u v
      rw [← Boolv_11]
      unfold closSem.Boolv
      rw [b]
      constructor
      · rintro ⟨_|_,h,k⟩
        · exact h
        · contradiction
      · intro h; exact ⟨[],h,trivial⟩
    · simp [closSem.Unit,b,LIST_REL]
  · rintro ⟨n,b,w,y,r,c,d,_⟩; exact ⟨n,b,w,y,r,c,d⟩

/- HOL4: simple_state_rel vr sr <=>
    (!s t ptr. FLOOKUP t.refs ptr = NONE /\ sr s t ==>
               FLOOKUP s.refs ptr = NONE) /\
    (∀w t s ptr.
      FLOOKUP t.refs ptr = SOME (ByteArray w) ∧ sr s t ⇒
      FLOOKUP s.refs ptr = SOME (ByteArray w)) /\
    (∀w (t:('c,'ffi) closSem$state) (s:('d,'ffi) closSem$state) ptr.
      FLOOKUP t.refs ptr = SOME (ValueArray w) ∧ sr s t ⇒
      ∃w1.
        FLOOKUP s.refs ptr = SOME (ValueArray w1) ∧
        LIST_REL vr w1 w) /\
    (∀m v t s ptr.
      FLOOKUP t.refs ptr = SOME (Thunk m v) ∧ sr s t ⇒
      ∃w.
        FLOOKUP s.refs ptr = SOME (Thunk m w) ∧
        vr w v) /\
    (!s t. sr s t ==> s.ffi = t.ffi /\ FDOM s.refs = FDOM t.refs /\
                      LIST_REL (OPTREL vr) s.globals t.globals) /\
    (!f s t.
      sr s t ==> sr (s with ffi := f)
                    (t with ffi := f)) /\
    (!bs s t p.
      sr s t ==> sr (s with refs := s.refs |+ (p,ByteArray bs))
                    (t with refs := t.refs |+ (p,ByteArray bs))) /\
    (!s t p xs ys.
      sr s t /\ LIST_REL vr xs ys ==>
      sr (s with refs := s.refs |+ (p,ValueArray xs))
         (t with refs := t.refs |+ (p,ValueArray ys))) /\
    (!s t p m v w.
      sr s t /\ vr v w ==>
      sr (s with refs := s.refs |+ (p,Thunk m v))
         (t with refs := t.refs |+ (p,Thunk m w))) /\
    (!s t xs ys.
      sr s t /\ LIST_REL (OPTREL vr) xs ys ==>
      sr (s with globals := xs) (t with globals := ys)) /\
    (!s t. sr s t ==> s.ptr_eq_oracle = t.ptr_eq_oracle) /\
    (!s t pe.
      sr s t ==> sr (s with ptr_eq_oracle := pe)
                    (t with ptr_eq_oracle := pe)) -/
def simple_state_rel (vr : v → v → Prop) (sr : state κ' φ → state κ φ → Prop) : Prop :=
  (∀ (s : state κ' φ) (t : state κ φ) ptr,
    FLOOKUP t.refs ptr = none ∧ sr s t → FLOOKUP s.refs ptr = none) ∧
  (∀ w (t : state κ φ) (s : state κ' φ) ptr,
    FLOOKUP t.refs ptr = some (.ByteArray w) ∧ sr s t → FLOOKUP s.refs ptr = some (.ByteArray w)) ∧
  (∀ w (t : state κ φ) (s : state κ' φ) ptr,
    FLOOKUP t.refs ptr = some (.ValueArray w) ∧ sr s t →
      ∃ w1, FLOOKUP s.refs ptr = some (.ValueArray w1) ∧ LIST_REL vr w1 w) ∧
  (∀ m x (t : state κ φ) (s : state κ' φ) ptr,
    FLOOKUP t.refs ptr = some (.Thunk m x) ∧ sr s t →
      ∃ w, FLOOKUP s.refs ptr = some (.Thunk m w) ∧ vr w x) ∧
  (∀ s t, sr s t → s.ffi = t.ffi ∧ FDOM s.refs = FDOM t.refs ∧
    LIST_REL (OPTREL vr) s.globals t.globals) ∧
  (∀ f s t, sr s t → sr { s with ffi := f } { t with ffi := f }) ∧
  (∀ bs s t p, sr s t →
    sr { s with refs := FUPDATE s.refs (p, .ByteArray bs) }
      { t with refs := FUPDATE t.refs (p, .ByteArray bs) }) ∧
  (∀ s t p xs ys, sr s t ∧ LIST_REL vr xs ys →
    sr { s with refs := FUPDATE s.refs (p, .ValueArray xs) }
      { t with refs := FUPDATE t.refs (p, .ValueArray ys) }) ∧
  (∀ s t p m x w, sr s t ∧ vr x w →
    sr { s with refs := FUPDATE s.refs (p, .Thunk m x) }
      { t with refs := FUPDATE t.refs (p, .Thunk m w) }) ∧
  (∀ s t xs ys, sr s t ∧ LIST_REL (OPTREL vr) xs ys →
    sr { s with globals := xs } { t with globals := ys }) ∧
  (∀ s t, sr s t → s.ptr_eq_oracle = t.ptr_eq_oracle) ∧
  (∀ s t pe, sr s t → sr { s with ptr_eq_oracle := pe } { t with ptr_eq_oracle := pe })

/- HOL4: simple_state_rel vr sr /\ sr s t ==> s.ffi = t.ffi -/
theorem simple_state_rel_ffi {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop} {s : state κ' φ}
    {t : state κ φ} : simple_state_rel vr sr ∧ sr s t → s.ffi = t.ffi := by
  exact fun h => (h.1.2.2.2.2.1 s t h.2).1

/- HOL4: simple_state_rel vr sr /\ sr s t ==> FDOM s.refs = FDOM t.refs -/
theorem simple_state_rel_fdom {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop} {s : state κ' φ}
    {t : state κ φ} : simple_state_rel vr sr ∧ sr s t → FDOM s.refs = FDOM t.refs := by
  exact fun h => (h.1.2.2.2.2.1 s t h.2).2.1

/- HOL4: simple_state_rel vr sr /\ sr s t ==>
    sr (s with ffi := f) (t with ffi := f) -/
theorem simple_state_rel_update_ffi {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {f : ffi_state φ} :
    simple_state_rel vr sr ∧ sr s t → sr { s with ffi := f } { t with ffi := f } := by
  exact fun h => h.1.2.2.2.2.2.1 f s t h.2

/- HOL4: simple_state_rel vr sr /\ sr s t ==>
    sr (s with refs := s.refs |+ (p,ByteArray bs))
       (t with refs := t.refs |+ (p,ByteArray bs)) -/
theorem simple_state_rel_update_bytes {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {p : Nat} {bs : List word8} :
    simple_state_rel vr sr ∧ sr s t →
      sr { s with refs := FUPDATE s.refs (p, .ByteArray bs) }
        { t with refs := FUPDATE t.refs (p, .ByteArray bs) } := by
  exact fun h => h.1.2.2.2.2.2.2.1 bs s t p h.2

/- HOL4: simple_state_rel vr sr /\ sr s t /\ LIST_REL vr xs ys ==>
    sr (s with refs := s.refs |+ (p,ValueArray xs))
       (t with refs := t.refs |+ (p,ValueArray ys)) -/
theorem simple_state_rel_update_values {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {p : Nat} {xs ys : List v} :
    simple_state_rel vr sr ∧ sr s t ∧ LIST_REL vr xs ys →
      sr { s with refs := FUPDATE s.refs (p, .ValueArray xs) }
        { t with refs := FUPDATE t.refs (p, .ValueArray ys) } := by
  exact fun h => h.1.2.2.2.2.2.2.2.1 s t p xs ys h.2

/- HOL4: simple_state_rel vr sr /\ sr s t /\ vr v w ==>
    sr (s with refs := s.refs |+ (p,Thunk m v))
       (t with refs := t.refs |+ (p,Thunk m w)) -/
theorem simple_state_rel_update_thunks {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {p : Nat} {m : thunk_mode} {x w : v} :
    simple_state_rel vr sr ∧ sr s t ∧ vr x w →
      sr { s with refs := FUPDATE s.refs (p, .Thunk m x) }
        { t with refs := FUPDATE t.refs (p, .Thunk m w) } := by
  exact fun h => h.1.2.2.2.2.2.2.2.2.1 s t p m x w h.2

/- HOL4: simple_state_rel vr sr /\ sr s t /\ LIST_REL (OPTREL vr) xs ys ==>
    sr (s with globals := xs) (t with globals := ys) -/
theorem simple_state_rel_update_globals {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {xs ys : List (Option v)} :
    simple_state_rel vr sr ∧ sr s t ∧ LIST_REL (OPTREL vr) xs ys →
      sr { s with globals := xs } { t with globals := ys } := by
  exact fun h => h.1.2.2.2.2.2.2.2.2.2.1 s t xs ys h.2

/- HOL4: simple_state_rel vr sr /\ sr s t /\ get_global n t.globals = x ⇒
    case x of
    | NONE => get_global n s.globals = NONE
    | SOME NONE => get_global n s.globals = SOME NONE
    | SOME (SOME y) => ?x. get_global n s.globals = SOME (SOME x) /\ vr x y -/
theorem simple_state_rel_get_global {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {n : Nat} {x : Option (Option v)} :
    simple_state_rel vr sr ∧ sr s t ∧ get_global n t.globals = x →
      match x with
      | none => get_global n s.globals = none
      | some none => get_global n s.globals = some none
      | some (some y) => ∃ x, get_global n s.globals = some (some x) ∧ vr x y := by
  rintro ⟨h,r,eq⟩
  have rel := (h.2.2.2.2.1 s t r).2.2
  generalize s.globals = l at *
  generalize t.globals = k at *
  clear r h
  induction k generalizing l n with
  | nil =>
    cases l <;> cases x <;> simp_all [LIST_REL,get_global,LENGTH]
  | cons a k ih =>
    cases l with
    | nil => contradiction
    | cons b l =>
      cases n with
      | zero =>
        simp [get_global,LENGTH,EL,HD] at eq
        subst x
        cases a <;> cases b <;> simp_all [LIST_REL,OPTREL,get_global,LENGTH,EL,HD]
      | succ n =>
        have e (z : Option v) (zs : List (Option v)) : get_global (n+1) (z::zs) = get_global n zs := by
          simp [get_global,LENGTH,EL,TL]
        rw [e] at eq ⊢
        exact ih l eq rel.2

/- HOL4: !xs ys.
  list_to_v xs = list_to_v ys <=>
  xs = ys -/
theorem list_to_v_INJ : ∀ (xs ys : List v), list_to_v xs = list_to_v ys ↔ xs = ys := by
  intro xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp [list_to_v]
  | cons a l ih => cases ys <;> simp [list_to_v,ih]

/- HOL4: isClos x ==> v_to_list x = NONE -/
theorem isClos_IMP_v_to_list_NONE {x : v} : isClos x → v_to_list x = none := by
  cases x <;> simp [isClos,v_to_list]

/- HOL4: simple_val_rel vr ==>
    !lv x.
      vr x lv ==>
      !wss. (v_to_list x = SOME (MAP ByteVector wss) <=>
             v_to_list lv = SOME (MAP ByteVector wss)) -/
end closProps

namespace Aux.M9PartB
open closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

theorem listRel {vr : v → v → Prop} (hv : simple_val_rel vr) (x y : v) (hr : vr x y) :
    OPTREL (LIST_REL vr) (v_to_list x) (v_to_list y) := by
  induction y using (_root_.measure (fun z : v => sizeOf z)).wf.induction generalizing x with
  | h y ih =>
    rcases hv with ⟨hn,hb,hw,hy,hp,hc,hd⟩
    cases y with
    | Number => rw [(hn _ _).mp hr]; simp [v_to_list,OPTREL]
    | Word64 => rw [(hw _ _).mp hr]; simp [v_to_list,OPTREL]
    | ByteVector => rw [(hy _ _).mp hr]; simp [v_to_list,OPTREL]
    | RefPtr => rw [(hp _ _ _).mp hr]; simp [v_to_list,OPTREL]
    | Closure => rw [isClos_IMP_v_to_list_NONE (hc _ _ _ _ _ _ hr)]; simp [v_to_list,OPTREL]
    | Recclosure => rw [isClos_IMP_v_to_list_NONE (hd _ _ _ _ _ _ hr)]; simp [v_to_list,OPTREL]
    | Block tag ys =>
      obtain ⟨xs,rfl,r⟩ := (hb _ _ _).mp hr
      rcases xs with _|⟨a,_|⟨b,_|⟨u,us⟩⟩⟩ <;>
        rcases ys with _|⟨c,_|⟨d,_|⟨w,ws⟩⟩⟩ <;>
        simp only [LIST_REL] at r <;> try (simp at r; done)
      all_goals try (simp [v_to_list,OPTREL]; done)
      · simp only [v_to_list]; split <;> simp [OPTREL,LIST_REL]
      · have rel := ih d (by change sizeOf d < _; simp; omega) b r.2.1
        simp only [v_to_list]
        split
        · cases e : v_to_list b <;> cases f : v_to_list d <;> simp [e,f,OPTREL,LIST_REL,r.1] at rel ⊢
          exact rel
        · trivial

theorem mapLiteral {α : Type} {vr : v → v → Prop} (hv : simple_val_rel vr)
    (f : α → v) (hl : ∀ z a, vr z (f a) ↔ z = f a) (hr : ∀ z a, vr (f a) z ↔ z = f a)
    (x y : v) (h : vr x y) (ns : List α) :
    v_to_list x = some (MAP f ns) ↔ v_to_list y = some (MAP f ns) := by
  have r := listRel hv x y h
  cases ex : v_to_list x <;> cases ey : v_to_list y <;> simp [ex,ey,OPTREL] at r ⊢
  rename_i xs ys
  clear ex ey
  induction ns generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [LIST_REL,MAP]
  | cons a l ih =>
    cases xs <;> cases ys <;> simp only [LIST_REL] at r <;> try contradiction
    · simp [MAP]
    rename_i u us w ws
    have he : u = f a ↔ w = f a := by
      constructor
      · rintro rfl; exact (hr _ _).mp r.1
      · rintro rfl; exact (hl _ _).mp r.1
    simp only [MAP,List.map_cons,List.cons.injEq,he,ih us ws r.2]

theorem relCode {vr : v → v → Prop} (h : simple_val_rel vr) (xs ys : List v) :
    vr (list_to_v xs) (list_to_v ys) ↔ LIST_REL vr xs ys := by
  induction xs generalizing ys <;> cases ys <;> simp [list_to_v,h.2.1,LIST_REL,and_assoc, *]

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

theorem v_rel_to_list_ByteVector {vr : v → v → Prop} :
    simple_val_rel vr →
      ∀ (lv x : v), vr x lv →
        ∀ (wss : List (List word8)),
          v_to_list x = some (MAP ByteVector wss) ↔ v_to_list lv = some (MAP ByteVector wss) := by
  rintro hv y x hr ns
  refine Aux.M9PartB.mapLiteral hv ByteVector (fun z a => hv.2.2.2.1 z _) ?_ x y hr ns
  rcases hv with ⟨n,b,w,yv,r,c,d⟩
  intro z a
  constructor
  · intro hx
    cases z <;> first
      | exact ((yv _ _).mp hx).symm
      | (simp [Function.comp_def,n,b,w,yv,r] at hx; done)
      | (have := c _ _ _ _ _ _ hx; simp [Function.comp_def,isClos] at this)
      | (have := d _ _ _ _ _ _ hx; simp [Function.comp_def,isClos] at this)
  · rintro rfl; exact (yv _ _).mpr rfl

/- HOL4: simple_val_rel vr ==>
    !y x.
      vr x y ==>
      !ns. (v_to_list x = SOME (MAP (Number ∘ $&) ns)) <=>
           (v_to_list y = SOME (MAP (Number ∘ $&) ns)) -/
theorem v_rel_to_list_byte1 {vr : v → v → Prop} :
    simple_val_rel vr →
      ∀ (y x : v), vr x y →
        ∀ (ns : List Nat),
          v_to_list x = some (MAP (Number ∘ (fun n : Nat => (n : _root_.Int))) ns) ↔
            v_to_list y = some (MAP (Number ∘ (fun n : Nat => (n : _root_.Int))) ns) := by
  rintro hv y x hr ns
  refine Aux.M9PartB.mapLiteral hv (Number ∘ fun n : Nat => (n : Int)) (fun z a => hv.1 z _) ?_ x y hr ns
  rcases hv with ⟨n,b,w,yv,r,c,d⟩
  intro z a
  constructor
  · intro hx
    cases z <;> first
      | exact ((n _ _).mp hx).symm
      | (simp [Function.comp_def,n,b,w,yv,r] at hx; done)
      | (have := c _ _ _ _ _ _ hx; simp [Function.comp_def,isClos] at this)
      | (have := d _ _ _ _ _ _ hx; simp [Function.comp_def,isClos] at this)
  · rintro rfl; exact (n _ _).mpr rfl

/- HOL4: simple_val_rel vr ==>
    !y x.
      vr x y ==>
      !ns. (v_to_list x = SOME (MAP (Number ∘ $&) ns) ∧
            EVERY (λn. n < 256) ns) <=>
           (v_to_list y = SOME (MAP (Number ∘ $&) ns) ∧
            EVERY (λn. n < 256) ns) -/
theorem v_rel_to_list_byte2 {vr : v → v → Prop} :
    simple_val_rel vr →
      ∀ (y x : v), vr x y →
        ∀ (ns : List Nat),
          (v_to_list x = some (MAP (Number ∘ (fun n : Nat => (n : _root_.Int))) ns) ∧
            EVERY (fun n : Nat => n < 256) ns) ↔
          (v_to_list y = some (MAP (Number ∘ (fun n : Nat => (n : _root_.Int))) ns) ∧
            EVERY (fun n : Nat => n < 256) ns) := by
  intro h y x r ns
  exact and_congr (v_rel_to_list_byte1 h y x r ns) Iff.rfl

/- HOL4: simple_val_rel vr ==>
    !y ys x.
      vr x y /\ v_to_list y = SOME ys ==>
      ∃xs. LIST_REL vr xs ys ∧ v_to_list x = SOME xs -/
theorem v_to_list_SOME {vr : v → v → Prop} :
    simple_val_rel vr →
      ∀ (y : v) (ys : List v) (x : v), vr x y ∧ v_to_list y = some ys →
        ∃ xs, LIST_REL vr xs ys ∧ v_to_list x = some xs := by
  rintro h y ys x ⟨r,e⟩
  have hh := Aux.M9PartB.listRel h x y r
  rw [e] at hh
  cases eq : v_to_list x <;> rw [eq] at hh
  · contradiction
  · exact ⟨_,hh,rfl⟩

/- HOL4: simple_val_rel vr ==>
    !y x. vr x y /\ v_to_list y = NONE ==>
          v_to_list x = NONE -/
theorem v_to_list_NONE {vr : v → v → Prop} :
    simple_val_rel vr → ∀ (y x : v), vr x y ∧ v_to_list y = none → v_to_list x = none := by
  rintro h y x ⟨r,e⟩
  have hh := Aux.M9PartB.listRel h x y r
  rw [e] at hh
  cases eq : v_to_list x <;> rw [eq] at hh
  · contradiction

/- HOL4: simple_val_rel vr ==>
    (!y1 y2 x1 x2.
      vr x1 y1 /\ vr x2 y2 ==>
      do_cmp x1 x2 = do_cmp y1 y2) /\
    (!y1 y2 x1 x2.
      LIST_REL vr x1 y1 /\ LIST_REL vr x2 y2 ==>
      do_cmp_list x1 x2 = do_cmp_list y1 y2) -/
theorem v_rel_do_cmp {vr : v → v → Prop} :
    simple_val_rel vr →
      (∀ (y1 y2 x1 x2 : v), vr x1 y1 ∧ vr x2 y2 → do_cmp x1 x2 = do_cmp y1 y2) ∧
      (∀ (y1 y2 x1 x2 : List v), LIST_REL vr x1 y1 ∧ LIST_REL vr x2 y2 →
        do_cmp_list x1 x2 = do_cmp_list y1 y2) := by
  rintro ⟨hn,hb,hw,hy,hp,hc,hd⟩
  have len {xs ys : List v} (h : LIST_REL (fun a b => vr a b) xs ys) : LENGTH xs = LENGTH ys := by
    induction xs generalizing ys <;> cases ys <;> simp_all only [LIST_REL,LENGTH,List.length_cons,List.length_nil] <;> grind
  have nz {xs ys : List v} (h : LIST_REL vr xs ys) : NULL xs = NULL ys := by
    cases xs <;> cases ys <;> first | rfl | contradiction
  have cl (x y : v) (h : vr x y) : isClos x ↔ isClos y := by
    cases y
    · rw [(hn _ _).mp h]
    · rw [(hw _ _).mp h]
    · obtain ⟨_,rfl,_⟩ := (hb _ _ _).mp h; simp [isClos]
    · rw [(hy _ _).mp h]
    · rw [(hp _ _ _).mp h]
    · exact iff_of_true (hc _ _ _ _ _ _ h) trivial
    · exact iff_of_true (hd _ _ _ _ _ _ h) trivial
  have cr (x y : v) (h : isClos x) :
      do_cmp x y = if isClos y then semanticPrimitives.Cmp_val 0 else semanticPrimitives.Cmp_type_error := by
    cases x <;> simp only [isClos] at h <;> try contradiction
    all_goals cases y <;> simp [isClos,do_cmp]
  have dr (x y : v) (h : isClos y) :
      do_cmp x y = if isClos x then semanticPrimitives.Cmp_val 0 else semanticPrimitives.Cmp_type_error := by
    cases y <;> simp only [isClos] at h <;> try contradiction
    all_goals cases x <;> simp [isClos,do_cmp]
  have aux (n : Nat) :
      (∀ (y1 y2 x1 x2 : v), sizeOf y1 = n → vr x1 y1 → vr x2 y2 → do_cmp x1 x2 = do_cmp y1 y2) ∧
      (∀ (y1 y2 x1 x2 : List v), sizeOf y1 = n → LIST_REL vr x1 y1 → LIST_REL vr x2 y2 → do_cmp_list x1 x2 = do_cmp_list y1 y2) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor
      · intro a b x y he h r
        subst n
        by_cases h1 : isClos a
        · rw [cr x y ((cl x a h).mpr h1),cr a b h1,cl y b r]
        by_cases h2 : isClos b
        · rw [dr x y ((cl y b r).mpr h2),dr a b h2,cl x a h]
        cases a <;> cases b <;> simp only [isClos] at h1 h2 <;> try contradiction
        all_goals
          simp only [hn,hb,hw,hy,hp] at h r
          try obtain ⟨_,rfl,ha⟩ := h
          try obtain ⟨_,rfl,hb'⟩ := r
          subst_vars
          try rfl
        rw [do_cmp,do_cmp,len ha,len hb',nz ha,nz hb', (ih _ (by simp; omega)).2 _ _ _ _ rfl ha hb']
      · intro a b x y he h r
        subst n
        cases a <;> cases x <;> cases b <;> cases y <;> simp only [LIST_REL] at h r <;> try contradiction
        all_goals try rfl
        rw [do_cmp_list,do_cmp_list,(ih _ (by simp; omega)).1 _ _ _ _ rfl h.1 r.1,
          (ih _ (by simp; omega)).2 _ _ _ _ rfl h.2 r.2]
  exact ⟨fun a b x y h => (aux _).1 a b x y rfl h.1 h.2,
    fun a b x y h => (aux _).2 a b x y rfl h.1 h.2⟩

/- HOL4: simple_state_rel vr sr /\ sr s t /\
    FLOOKUP t.refs p = x ==>
    case x of
    | NONE => FLOOKUP s.refs p = NONE
    | SOME (ByteArray bs) => FLOOKUP s.refs p = SOME (ByteArray bs)
    | SOME (ValueArray vs) =>
        ?xs. FLOOKUP s.refs p = SOME (ValueArray xs) /\ LIST_REL vr xs vs
    | SOME (Thunk m w) =>
        ?v. FLOOKUP s.refs p = SOME (Thunk m v) /\ vr v w -/
theorem simple_state_rel_FLOOKUP_refs_IMP {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {p : Nat} {x : Option (closSem.ref v)} :
    simple_state_rel vr sr ∧ sr s t ∧ FLOOKUP t.refs p = x →
      match x with
      | none => FLOOKUP s.refs p = none
      | some (.ByteArray bs) => FLOOKUP s.refs p = some (.ByteArray bs)
      | some (.ValueArray vs) => ∃ xs, FLOOKUP s.refs p = some (.ValueArray xs) ∧ LIST_REL vr xs vs
      | some (.Thunk m w) => ∃ x, FLOOKUP s.refs p = some (.Thunk m x) ∧ vr x w := by
  rintro ⟨h,r,hx⟩
  rcases x with _|⟨_|_|_⟩
  · exact h.1 s t p ⟨hx,r⟩
  · exact h.2.2.1 _ t s p ⟨hx,r⟩
  · exact h.2.1 _ t s p ⟨hx,r⟩
  · exact h.2.2.2.1 _ _ t s p ⟨hx,r⟩

/- HOL4: ((s:('c,'ffi) closSem$state) with <|refs := refs'; ffi := ffi'|>) =
    ((s with refs := refs') with ffi := ffi') -/
theorem refs_ffi_lemma {s : state κ φ} {refs' : fmap Nat (closSem.ref v)} {ffi' : ffi_state φ} :
    { s with refs := refs', ffi := ffi' } =
      { ({ s with refs := refs' } : state κ φ) with ffi := ffi' } := by
  rfl

/- HOL4: !x x1 xs vr.
     simple_val_rel vr /\
     vr x x1 /\
     v_to_list x1 = SOME xs
     ==>
     ?xs1.
     vr (list_to_v xs1) (list_to_v xs) /\
     v_to_list x = SOME xs1 -/
theorem simple_val_rel_list : ∀ (x x1 : v) (xs : List v) (vr : v → v → Prop),
    simple_val_rel vr ∧ vr x x1 ∧ v_to_list x1 = some xs →
      ∃ xs1, vr (list_to_v xs1) (list_to_v xs) ∧ v_to_list x = some xs1 := by
  rintro x y xs vr ⟨h,r⟩
  obtain ⟨l,hl,e⟩ := v_to_list_SOME h _ _ _ r
  exact ⟨l,(Aux.M9PartB.relCode h _ _).mpr hl,e⟩

/- HOL4: !xs1 ys1 xs2 ys2 vr.
   simple_val_rel vr /\
   vr (list_to_v xs1) (list_to_v xs2) /\
   vr (list_to_v ys1) (list_to_v ys2)
   ==>
   vr (list_to_v (xs1++ys1)) (list_to_v (xs2++ys2)) -/
theorem simple_val_rel_APPEND : ∀ (xs1 ys1 xs2 ys2 : List v) (vr : v → v → Prop),
    simple_val_rel vr ∧ vr (list_to_v xs1) (list_to_v xs2) ∧ vr (list_to_v ys1) (list_to_v ys2) →
      vr (list_to_v (xs1 ++ ys1)) (list_to_v (xs2 ++ ys2)) := by
  rintro xs ys zs ws vr ⟨h,a,b⟩
  rw [Aux.M9PartB.relCode h] at a b ⊢
  induction xs generalizing zs with
  | nil => cases zs <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases zs with
    | nil => contradiction
    | cons z zs => exact ⟨a.1,ih _ a.2⟩

/- HOL4: !x x1 vr.
   simple_val_rel vr /\
   vr x x1 /\
   v_to_list x1 = NONE ==>
   v_to_list x = NONE -/
theorem vr_list_NONE : ∀ (x x1 : v) (vr : v → v → Prop),
    simple_val_rel vr ∧ vr x x1 ∧ v_to_list x1 = none → v_to_list x = none := by
  rintro x y vr ⟨h,r⟩
  exact v_to_list_NONE h y x r

/- HOL4: !xs vys.
  simple_val_rel vr ==>
  vr vys (list_to_v xs) = (?ys. vys = (list_to_v ys) /\ LIST_REL vr ys xs) -/
theorem vr_list_to_v {vr : v → v → Prop} : ∀ (xs : List v) (vys : v),
    simple_val_rel vr →
      vr vys (list_to_v xs) = (∃ ys, vys = list_to_v ys ∧ LIST_REL vr ys xs) := by
  intro xs z h
  apply propext
  constructor
  · intro r
    induction xs generalizing z with
    | nil =>
      rw [list_to_v,h.2.1] at r
      obtain ⟨_|_,rfl,hr⟩ := r
      · exact ⟨[],rfl,trivial⟩
      · contradiction
    | cons x l ih =>
      rw [list_to_v,h.2.1] at r
      obtain ⟨ys,rfl,hr⟩ := r
      rcases ys with _|⟨a,_|⟨b,_|⟨d,ds⟩⟩⟩ <;> simp [LIST_REL] at hr
      obtain ⟨bs,rfl,e⟩ := ih b hr.2
      exact ⟨a::bs,rfl,hr.1,e⟩
  · rintro ⟨l,rfl,hl⟩
    exact (Aux.M9PartB.relCode h _ _).mpr hl

/- HOL4: result_rel R1 R2 r (Rval v) = ∃v'. (r = Rval v') ∧ R1 v' v -/
theorem result_rel_Rval2 {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {r : result α γ}
    {w : β} : result_rel R1 R2 r (Rval w) = ∃ w', r = Rval w' ∧ R1 w' w := by
  cases r <;> simp [result_rel]

/- HOL4: RPROD (R1:'a->'b->bool)
          (R2:'c->'d->bool) = \(s,t) (u,v). R1 s u /\ R2 t v
   (pair$RPROD of the HOL4 library; PAIR_REL, infix ###, is an overload of it) -/
def RPROD {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (p : α × γ) (q : β × δ) : Prop :=
  R1 p.1 q.1 ∧ R2 p.2 q.2

/- HOL4: (((R1 ### R2) n (c,d)) <=> (?x y. n = (x,y) /\ R1 x c /\ R2 y d)) /\
  (((R1 ### R2) (a,b) m) <=> (?x y. m = (x,y) /\ R1 a x /\ R2 b y)) -/
theorem PAIR_REL_SIMP {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {n : α × γ} {c : β}
    {d : δ} {a : α} {b : γ} {m : β × δ} :
    (RPROD R1 R2 n (c, d) ↔ ∃ x y, n = (x, y) ∧ R1 x c ∧ R2 y d) ∧
    (RPROD R1 R2 (a, b) m ↔ ∃ x y, m = (x, y) ∧ R1 a x ∧ R2 b y) := by
  cases n; cases m; simp [RPROD,and_assoc]

/- HOL4: v_CASE x (λa. y) (λa. y) (λa0 a1. y) (λa. y) (λa0 a1. y) (λa0 a1 a2 a3 a4. y)
     (λa0 a1 a2 a3 a4. y) = y
   (the source generates the statement from the datatype) -/
theorem v_case_const {α : Type} {x : v} {y : α} :
    v_CASE x (fun _ => y) (fun _ => y) (fun _ _ => y) (fun _ => y) (fun _ _ => y)
      (fun _ _ _ _ _ => y) (fun _ _ _ _ _ => y) = y := by
  cases x <;> rfl

/- HOL4: option_CASE x y (λa. y) = y
   (the source generates the statement from the datatype) -/
theorem option_case_const {α β : Type} {x : Option α} {y : β} : option_CASE x y (fun _ => y) = y := by
  cases x <;> rfl

/- HOL4: list_CASE x y (λa0 a1. y) = y
   (the source generates the statement from the datatype) -/
theorem list_case_const {α β : Type} {x : List α} {y : β} : list_CASE x y (fun _ _ => y) = y := by
  cases x <;> rfl

/- HOL4: ! l.
  LIST_REL R l l <=> EVERY (\x. R x x) l -/
theorem LIST_REL_REFL_EVERY {α : Type} {R : α → α → Prop} : ∀ (l : List α),
    LIST_REL R l l ↔ EVERY (fun x => R x x) l := by
  intro l; induction l <;> simp_all [LIST_REL,EVERY]

/- HOL4: 0 ≤ (i:int) <=> ∃n. i = &n -/
theorem POS_INT_EQ_NUM {i : _root_.Int} : 0 ≤ i ↔ ∃ n : Nat, i = (n : _root_.Int) := by
  constructor
  · intro h; exact ⟨i.toNat,by omega⟩
  · rintro ⟨n,rfl⟩; omega

/- HOL4: simple_val_rel vr ⇒
  (vr (Boolv b) v1 ⇒ v1 = Boolv b) ∧
  (vr v1 (Boolv b) ⇒ v1 = Boolv b) -/
theorem simple_val_rel_Boolv {vr : v → v → Prop} {b : Prop} {v1 : v} :
    simple_val_rel vr →
      (vr (closSem.Boolv b) v1 → v1 = closSem.Boolv b) ∧
      (vr v1 (closSem.Boolv b) → v1 = closSem.Boolv b) := by
  intro h
  have hr (z : v) : vr z (closSem.Boolv b) ↔ z = closSem.Boolv b := by
    unfold closSem.Boolv
    rw [h.2.1]
    constructor
    · rintro ⟨_|_,e,r⟩
      · exact e
      · contradiction
    · intro e; exact ⟨[],e,trivial⟩
  refine ⟨?_,(hr _).mp⟩
  rcases h with ⟨n,bk,w,y,r,c,d⟩
  intro hx
  cases v1
  · simp [n,closSem.Boolv] at hx
  · simp [w,closSem.Boolv] at hx
  · obtain ⟨_|_,e,rel⟩ := (bk _ _ _).mp hx
    · rename_i l
      cases l <;> first | exact e.symm | contradiction
    · simp [closSem.Boolv] at e
  · simp [y,closSem.Boolv] at hx
  · simp [r,closSem.Boolv] at hx
  · have := c _ _ _ _ _ _ hx; simp [closSem.Boolv,isClos] at this
  · have := d _ _ _ _ _ _ hx; simp [closSem.Boolv,isClos] at this

/- HOL4: simple_val_rel vr /\ simple_state_rel vr sr /\ sr s t /\ vr x y ==>
  smallnum_witness_length s.refs x = smallnum_witness_length t.refs y -/
theorem simple_val_rel_smallnum_witness {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {x y : v} :
    simple_val_rel vr ∧ simple_state_rel vr sr ∧ sr s t ∧ vr x y →
      smallnum_witness_length s.refs x = smallnum_witness_length t.refs y := by
  rintro ⟨⟨hn,hb,hw,hy,hp,hc,hd⟩,h,r,hr⟩
  have len {l k : List v} (hl : LIST_REL vr l k) : LENGTH l = LENGTH k := by
    induction l generalizing k <;> cases k <;> simp_all only [LIST_REL,LENGTH,List.length_cons,List.length_nil] <;> grind
  cases y with
  | Number => rw [(hn _ _).mp hr]; rfl
  | Word64 => rw [(hw _ _).mp hr]; rfl
  | ByteVector => rw [(hy _ _).mp hr]; rfl
  | Block =>
    obtain ⟨xs,rfl,rel⟩ := (hb _ _ _).mp hr
    simp only [smallnum_witness_length,len rel]
  | RefPtr b p =>
    rw [(hp _ _ _).mp hr]
    simp only [smallnum_witness_length]
    cases e : FLOOKUP t.refs p with
    | none => rw [h.1 s t p ⟨e,r⟩]
    | some a =>
      cases a with
      | ByteArray => rw [h.2.1 _ t s p ⟨e,r⟩]
      | ValueArray =>
        obtain ⟨l,eq,rel⟩ := h.2.2.1 _ t s p ⟨e,r⟩
        simp [eq,len rel]
      | Thunk =>
        obtain ⟨_,eq,_⟩ := h.2.2.2.1 _ _ t s p ⟨e,r⟩
        simp [eq]
  | Closure => have := hc _ _ _ _ _ _ hr; cases x <;> simp [isClos,smallnum_witness_length] at *
  | Recclosure => have := hd _ _ _ _ _ _ hr; cases x <;> simp [isClos,smallnum_witness_length] at *

end closProps

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error copy_array)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

open closSem.v
variable {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
  {s : state κ' φ} {t : state κ φ} {xs ys : List v} {y : v} {u : state κ φ}

theorem flipSimple (h : simple_val_rel vr) : simple_val_rel (fun x y => vr y x) := by
  obtain ⟨hn,hb,hw,hy,hp,hc,hd⟩ := h
  unfold simple_val_rel
  simp only [lrFlip]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x n; cases x <;> simp [hn,hb,hw,hy,hp,eq_comm]
    all_goals intro h; first | exact hc _ _ _ _ _ _ h | exact hd _ _ _ _ _ _ h
  · intro x p n; cases x <;> simp [hn,hb,hw,hy,hp] <;> try grind only
    all_goals intro h; first | exact hc _ _ _ _ _ _ h | exact hd _ _ _ _ _ _ h
  · intro x w; cases x <;> simp [hn,hb,hw,hy,hp,eq_comm]
    all_goals intro h; first | exact hc _ _ _ _ _ _ h | exact hd _ _ _ _ _ _ h
  · intro x w; cases x <;> simp [hn,hb,hw,hy,hp,eq_comm]
    all_goals intro h; first | exact hc _ _ _ _ _ _ h | exact hd _ _ _ _ _ _ h
  · intro x p b; cases x <;> simp [hn,hb,hw,hy,hp] <;> try grind only
    all_goals intro h; first | exact hc _ _ _ _ _ _ h | exact hd _ _ _ _ _ _ h
  · intro _ _ _ _ _ x; cases x <;> simp [hn,hb,hw,hy,hp,isClos]
  · intro _ _ _ _ _ x; cases x <;> simp [hn,hb,hw,hy,hp,isClos]

theorem flipState (h : simple_state_rel vr sr) :
    simple_state_rel (fun x y => vr y x) (fun s t => sr t s) := by
  have opt : OPTREL (fun x y => vr y x) = fun x y => OPTREL vr y x := by
    funext x y; cases x <;> cases y <;> rfl
  have look (s : state κ' φ) (t : state κ φ) (p : Nat) (hr : sr s t) :
      OPTREL (ref_rel vr) (FLOOKUP s.refs p) (FLOOKUP t.refs p) := by
    rcases e : FLOOKUP t.refs p with _|(_|_|_)
    all_goals
      have hu := simple_state_rel_FLOOKUP_refs_IMP ⟨h,hr,e⟩
      dsimp only at hu
      first | rw [hu]; trivial | (obtain ⟨w,hw,hl⟩ := hu; rw [hw]; first | exact hl | exact ⟨rfl,hl⟩)
  simp only [simple_state_rel,opt,lrFlip]
  obtain ⟨_,_,_,_,a,b,c,d,e,f,g,i⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s t p ⟨eq,hr⟩
    have hh := look t s p hr
    rw [eq] at hh
    cases el : FLOOKUP s.refs p <;> rw [el] at hh <;> first | rfl | exact False.elim hh
  · rintro w t s p ⟨eq,hr⟩
    have hh := look t s p hr
    rw [eq] at hh
    rcases el : FLOOKUP s.refs p with _|(_|_|_) <;> rw [el] at hh <;> simp [OPTREL,ref_rel] at hh ⊢ <;> grind only
  · rintro w t s p ⟨eq,hr⟩
    have hh := look t s p hr
    rw [eq] at hh
    rcases el : FLOOKUP s.refs p with _|(_|_|_) <;> rw [el] at hh <;> simp [OPTREL,ref_rel] at hh ⊢ <;> grind only
  · rintro m w t s p ⟨eq,hr⟩
    have hh := look t s p hr
    rw [eq] at hh
    rcases el : FLOOKUP s.refs p with _|(_|_|_) <;> rw [el] at hh <;> simp [OPTREL,ref_rel] at hh ⊢ <;> grind only
  · intro s t hr
    obtain ⟨hf,hd,hg⟩ := a t s hr
    exact ⟨hf.symm,hd.symm,hg⟩
  · exact fun x _ _ h => b x _ _ h
  · exact fun x _ _ p h => c x _ _ p h
  · exact fun _ _ p _ _ h => d _ _ p _ _ h
  · exact fun _ _ p m _ _ h => e _ _ p m _ _ h
  · exact fun _ _ _ _ h => f _ _ _ _ h
  · exact fun _ _ h => (g _ _ h).symm
  · exact fun _ _ p h => i _ _ p h

theorem boolRef (hv : simple_val_rel vr) (p : Prop) : vr (Boolv p) (Boolv p) :=
  ((simple_val_rel_alt.mp hv).2.2.2.2.2.2.2.1 p p).mpr rfl

theorem unitRef (hv : simple_val_rel vr) : vr closSem.Unit closSem.Unit :=
  (simple_val_rel_alt.mp hv).2.2.2.2.2.2.2.2.mpr trivial

theorem blockRel (hv : simple_val_rel vr) (n : Nat) (h : LIST_REL vr xs ys) :
    vr (Block n xs) (Block n ys) := (hv.2.1 _ _ _).mpr ⟨_,rfl,h⟩

theorem vrReflConst (hv : simple_val_rel vr) (c : const) : vr (make_const c) (make_const c) := by
  induction c using make_const.induct <;> rw [make_const]
  all_goals first
    | exact (hv.1 _ _).mpr rfl
    | exact (hv.2.2.1 _ _).mpr rfl
    | exact (hv.2.2.2.1 _ _).mpr rfl
    | apply blockRel hv
  rename_i cs ih
  induction cs with
  | nil => trivial
  | cons x xs h =>
    exact ⟨ih x (by simp),h (fun y hy => ih y (by simp [hy]))⟩

set_option maxHeartbeats 4000000 in
theorem passBlockOp (op : block_op)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app (BlockOp op) ys t = Rval (y,u)) :
    ∃ x w, vr x y ∧ sr w u ∧ do_app (BlockOp op) xs s = Rval (x,w) := by
  unfold do_app at e
  try dsimp only at e
  repeat' split at e <;> try contradiction
  all_goals
    injection e with ee
    cases ee
    try simp only [lr1,lr0] at hl
    first
    | obtain ⟨x1,l1,rfl,h1,x2,l2,rfl,h2,x3,l3,rfl,h3,x4,l4,rfl,h4,x5,l5,rfl,h5,hl'⟩ := hl
    | obtain ⟨x1,l1,rfl,h1,x2,l2,rfl,h2,x3,l3,rfl,h3,x4,l4,rfl,h4,hl'⟩ := hl
    | obtain ⟨x1,l1,rfl,h1,x2,l2,rfl,h2,x3,l3,rfl,h3,hl'⟩ := hl
    | obtain ⟨x1,l1,rfl,h1,x2,l2,rfl,h2,hl'⟩ := hl
    | obtain ⟨x1,l1,rfl,h1,hl'⟩ := hl
    | skip
    try simp only [hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1] at *
    try subst_vars
  · exact ⟨_,_,vrReflConst hv _,hr,rfl⟩
  · exact ⟨_,_,⟨_,rfl,hl⟩,hr,rfl⟩
  · rename_i low len tot _ hg
    obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,⟨_,rfl,lrCat hl' (lrTake _ (lrDrop _ hw))⟩,hr,
      by simp only [do_app,lrLen hw,lrLen hl',if_neg hg]⟩
  · rename_i a b ha hb
    have eq {x y : v} (h : vr x y) (k : ¬(y ≠ Boolv True ∧ y ≠ Boolv False)) : x = y := by
      by_cases ht : y = Boolv True
      · subst y; exact (simple_val_rel_Boolv hv).2 h
      · have hf := Classical.byContradiction (fun hf => k ⟨ht,hf⟩)
        rw [hf] at h ⊢; exact (simple_val_rel_Boolv hv).2 h
    have hx1 : x1 = a := eq h1 ha
    have hx2 : x2 = b := eq h2 hb
    subst x1
    subst x2
    exact ⟨_,_,boolRef hv _,hr,by simp [do_app,ha,hb]⟩
  · exact ⟨_,_,boolRef hv _,hr,by simp [do_app,(simple_val_rel_Boolv hv).2 h1]⟩
  · exact ⟨_,_,boolRef hv _,hr,by simp [do_app,(simple_val_rel_Boolv hv).2 h1, *]⟩
  · rename_i h
    obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,lrEl hw h,hr,by simp only [do_app,lrLen hw,if_pos h]⟩
  · rename_i he hf
    obtain ⟨_,ha,ea⟩ := v_to_list_SOME hv _ _ _ ⟨h1,he⟩
    obtain ⟨_,hb,eb⟩ := v_to_list_SOME hv _ _ _ ⟨h2,hf⟩
    exact ⟨_,_,(relCode hv _ _).mpr (lrCat ha hb),hr,by simp [do_app,ea,eb]⟩
  · obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,rfl,hr,by simp only [do_app,lrLen hw]⟩
  · rename_i he
    obtain ⟨_,ha,ea⟩ := v_to_list_SOME hv _ _ _ ⟨h1,he⟩
    exact ⟨_,_,⟨_,rfl,ha⟩,hr,by simp [do_app,ea]⟩
  · obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,boolRef hv _,hr,rfl⟩
  · obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,boolRef hv _,hr,by simp only [do_app,lrLen hw]⟩
  · obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,boolRef hv _,hr,by simp only [do_app,lrLen hw]⟩
  · exact ⟨_,_,boolRef hv _,hr,rfl⟩
  · exact ⟨_,_,boolRef hv _,hr,rfl⟩
  · exact ⟨_,_,boolRef hv _,hr,rfl⟩
  · exact ⟨_,_,rfl,hr,by simp [do_app,(v_rel_do_cmp hv).1 _ _ _ _ ⟨h1,h2⟩, *]⟩
  · exact ⟨_,_,boolRef hv _,hr,by simp [do_app,(v_rel_do_cmp hv).1 _ _ _ _ ⟨h1,h2⟩, *]⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hp,hu⟩ := hs
    exact ⟨_,_,boolRef hv _,hu _ _ _ hr,by simp [do_app,(v_rel_do_cmp hv).1 _ _ _ _ ⟨h1,h2⟩,hp _ _ hr, *]⟩
  · obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,boolRef hv _,hr,by simp only [do_app,lrLen hw]⟩

theorem passInt (op : int_op) (hv : simple_val_rel vr) (hl : LIST_REL vr xs ys)
    (e : do_int_app op ys = some y) : do_int_app op xs = some y ∧ vr y y := by
  have hn (i : Int) : vr (Number i) (Number i) := (hv.1 _ _).mpr rfl
  unfold do_int_app at e
  split at e
  all_goals try contradiction
  all_goals
    simp only [lr1,lr0,hv.1] at hl
    first
    | obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
    | obtain rfl := hl
    refine ⟨e,?_⟩
    try split at e
    all_goals try contradiction
    all_goals try (cases e; first | exact hn _ | exact boolRef hv _)
  rename_i o i j
  cases ho : backendProps.bounded_smallnum_app none o i j with
  | none => simp [ho,OPTION_MAP] at e
  | some r => cases r <;> simp [ho,OPTION_MAP] at e <;> subst y <;> first | exact hn _ | exact boolRef hv _

theorem passWord (op : word_op) (hv : simple_val_rel vr) (hl : LIST_REL vr xs ys)
    (e : do_word_app op ys = some y) : do_word_app op xs = some y ∧ vr y y := by
  have hn (i : Int) : vr (Number i) (Number i) := (hv.1 _ _).mpr rfl
  have hw (i : word64) : vr (Word64 i) (Word64 i) := (hv.2.2.1 _ _).mpr rfl
  unfold do_word_app at e
  split at e
  all_goals try contradiction
  all_goals
    simp only [lr1,lr0,hv.1,hv.2.2.1] at hl
    first
    | obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
    | obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
    | obtain ⟨_,_,rfl,rfl,rfl⟩ := hl
    refine ⟨e,?_⟩
    repeat' split at e
    all_goals try contradiction
    all_goals (cases e; first | exact hn _ | exact hw _ | exact boolRef hv _)

theorem thunkIff (hv : simple_val_rel vr) (hs : simple_state_rel vr sr) (hr : sr s t)
    {a b : v} (h : vr a b) : dest_thunk [a] s.refs = NotThunk ↔ dest_thunk [b] t.refs = NotThunk := by
  cases b with
  | RefPtr b p =>
    rw [(hv.2.2.2.2.1 _ _ _).mp h]
    rcases e : FLOOKUP t.refs p with _|(_|_|⟨_|_,_⟩) <;>
      have hu := simple_state_rel_FLOOKUP_refs_IMP ⟨hs,hr,e⟩ <;> dsimp only at hu
    all_goals
      try obtain ⟨_,hu,_⟩ := hu
      simp only [dest_thunk,e,hu]
      try split <;> simp
  | Number => rw [(hv.1 _ _).mp h]; simp [dest_thunk]
  | Word64 => rw [(hv.2.2.1 _ _).mp h]; simp [dest_thunk]
  | ByteVector => rw [(hv.2.2.2.1 _ _).mp h]; simp [dest_thunk]
  | Block => obtain ⟨_,rfl,_⟩ := (hv.2.1 _ _ _).mp h; simp [dest_thunk]
  | Closure =>
    have := hv.2.2.2.2.2.1 _ _ _ _ _ _ h
    cases a <;> simp [isClos,dest_thunk] at *
  | Recclosure =>
    have := hv.2.2.2.2.2.2 _ _ _ _ _ _ h
    cases a <;> simp [isClos,dest_thunk] at *

theorem badIff (hv : simple_val_rel vr) (hs : simple_state_rel vr sr) (hr : sr s t)
    {a b : v} (m : ast.thunk_mode) (h : vr a b) :
    bad_thunk_update m a s.refs ↔ bad_thunk_update m b t.refs := by
  unfold bad_thunk_update
  rw [ne_eq,ne_eq,thunkIff hv hs hr h]

theorem passThunk (op : ast.thunk_op)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app (ThunkOp op) ys t = Rval (y,u)) :
    ∃ x w, vr x y ∧ sr w u ∧ do_app (ThunkOp op) xs s = Rval (x,w) := by
  unfold do_app at e
  dsimp only at e
  split at e
  · split at e
    · contradiction
    · rename_i hb
      cases e
      simp only [lr1,lr0] at hl
      obtain ⟨a,_,rfl,h,rfl⟩ := hl
      refine ⟨_,_,(hv.2.2.2.2.1 _ _ _).mpr rfl,simple_state_rel_update_thunks ⟨hs,hr,h⟩,?_⟩
      simp only [do_app,badIff hv hs hr _ h,if_neg hb,simple_state_rel_fdom ⟨hs,hr⟩]
  · repeat' split at e
    all_goals try contradiction
    rename_i hp hb _ _ hf
    cases e
    simp only [lr1,lr0,hv.2.2.2.2.1] at hl
    obtain ⟨_,_,rfl,rfl,a,_,rfl,h,rfl⟩ := hl
    obtain ⟨_,hg,_⟩ := simple_state_rel_FLOOKUP_refs_IMP ⟨hs,hr,hf⟩
    refine ⟨_,_,unitRef hv,simple_state_rel_update_thunks ⟨hs,hr,h⟩,?_⟩
    simp only [do_app,badIff hv hs hr _ h,if_neg hb,if_neg hp,hg]
  · contradiction

theorem passGlob (op : glob_op)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app (GlobOp op) ys t = Rval (y,u)) :
    ∃ x w, vr x y ∧ sr w u ∧ do_app (GlobOp op) xs s = Rval (x,w) := by
  have hg := (hs.2.2.2.2.1 s t hr).2.2
  unfold do_app at e
  dsimp only at e
  repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    simp only [lr1,lr0,hv.1] at hl
  · rename_i h
    obtain rfl := hl
    obtain ⟨x,hx,hy⟩ := simple_state_rel_get_global ⟨hs,hr,h⟩
    exact ⟨x,s,hy,hr,by simp only [do_app,hx]⟩
  · rename_i hi _ h
    obtain ⟨_,_,rfl,rfl,rfl⟩ := hl
    obtain ⟨x,hx,hy⟩ := simple_state_rel_get_global ⟨hs,hr,h⟩
    exact ⟨x,s,hy,hr,by simp only [do_app,if_neg hi,hx]⟩
  · rename_i h
    obtain ⟨a,_,rfl,ha,rfl⟩ := hl
    have hx := simple_state_rel_get_global ⟨hs,hr,h⟩
    exact ⟨_,_,unitRef hv,simple_state_rel_update_globals ⟨hs,hr,lrUpd (R := OPTREL vr) (x := some a) _ ha hg⟩,
      by simp only [do_app,hx]⟩
  · rename_i hi
    obtain ⟨_,_,rfl,rfl,rfl⟩ := hl
    exact ⟨_,_,unitRef hv,simple_state_rel_update_globals ⟨hs,hr,lrCat hg (lrRepl (R := OPTREL vr) (a := none) (b := none) _ trivial)⟩,
      by simp only [do_app,if_neg hi]⟩

theorem ffiEq (n : mlstring.mlstring) {o : final_event}
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app (closLang.op.FFI n) ys t = Rerr (Rabort (Rffi_error o))) :
    do_app (closLang.op.FFI n) xs s = Rerr (Rabort (Rffi_error o)) := by
  unfold do_app at e
  dsimp only at e
  repeat' split at e
  all_goals try (simp at e; done)
  rename_i hf _ _ hc
  cases e
  simp only [lr1,lr0,hv.2.2.2.1,hv.2.2.2.2.1] at hl
  obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
  have hg := simple_state_rel_FLOOKUP_refs_IMP ⟨hs,hr,hf⟩
  dsimp only at hg
  simp only [do_app,hg,simple_state_rel_ffi ⟨hs,hr⟩,hc]

theorem passFFI (n : mlstring.mlstring)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app (closLang.op.FFI n) ys t = Rval (y,u)) :
    ∃ x w, vr x y ∧ sr w u ∧ do_app (closLang.op.FFI n) xs s = Rval (x,w) := by
  unfold do_app at e
  dsimp only at e
  repeat' split at e
  all_goals try (simp at e; done)
  rename_i hf _ _ _ hc
  cases e
  simp only [lr1,lr0,hv.2.2.2.1,hv.2.2.2.2.1] at hl
  obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
  have hg := simple_state_rel_FLOOKUP_refs_IMP ⟨hs,hr,hf⟩
  dsimp only at hg
  exact ⟨_,_,unitRef hv,simple_state_rel_update_ffi ⟨hs,simple_state_rel_update_bytes ⟨hs,hr⟩⟩,
    by simp only [do_app,hg,simple_state_rel_ffi ⟨hs,hr⟩,hc]⟩

set_option maxHeartbeats 4000000 in
theorem passMem (op : mem_op)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app (MemOp op) ys t = Rval (y,u)) :
    ∃ x w, vr x y ∧ sr w u ∧ do_app (MemOp op) xs s = Rval (x,w) := by
  have hB (p : Nat) (w : List word8) (h : FLOOKUP t.refs p = some (.ByteArray w)) :
      FLOOKUP s.refs p = some (.ByteArray w) := hs.2.1 _ _ _ _ ⟨h,hr⟩
  have hA (p : Nat) (w : List v) (h : FLOOKUP t.refs p = some (.ValueArray w)) :
      ∃ z, FLOOKUP s.refs p = some (.ValueArray z) ∧ LIST_REL vr z w := hs.2.2.1 _ _ _ _ ⟨h,hr⟩
  have hD := simple_state_rel_fdom ⟨hs,hr⟩
  have hn (i : Int) : vr (Number i) (Number i) := (hv.1 _ _).mpr rfl
  have hy (i : List word8) : vr (ByteVector i) (ByteVector i) := (hv.2.2.2.1 _ _).mpr rfl
  have hp (b : Prop) (p : Nat) : vr (RefPtr b p) (RefPtr b p) := (hv.2.2.2.2.1 _ _ _).mpr rfl
  have hub (p : Nat) (bs : List word8) := simple_state_rel_update_bytes (p := p) (bs := bs) ⟨hs,hr⟩
  unfold do_app at e
  dsimp only at e
  repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    try simp only [lr1,lr0,hv.1,hv.2.1,hv.2.2.2.1,hv.2.2.2.2.1] at hl
    first
    | obtain ⟨_,_,rfl,h1,_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
    | obtain ⟨_,_,rfl,h1,_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩ := hl
    | obtain ⟨_,_,rfl,h1,_,_,rfl,rfl,_,_,rfl,h3,rfl⟩ := hl
    | obtain ⟨_,_,rfl,h1,_,_,rfl,h2,rfl⟩ := hl
    | obtain ⟨_,_,rfl,h1,rfl⟩ := hl
    | skip
    try subst_vars
    try (
      first
      | refine ⟨_,_,hn _,hr,?_⟩
      | refine ⟨_,_,hy _,hr,?_⟩
      | refine ⟨_,_,unitRef hv,hr,?_⟩
      | refine ⟨_,_,unitRef hv,hub _ _,?_⟩
      | refine ⟨_,_,hp _ _,hub _ _,?_⟩
      | refine ⟨_,_,boolRef hv _,hr,?_⟩
      first
      | (have hq := hB _ _ (by assumption); simp only [do_app,hq])
      | (have hh := hA _ _ (by assumption)
         obtain ⟨z,hq,hl⟩ := hh
         simp only [do_app,hq,lrLen hl])
      | simp only [do_app,hD]
      repeat' split
      all_goals first
        | rfl
        | contradiction
        | (clear hB hA hD hn hy hp hub hs hv hr; simp_all; done)
      done)
  · rename_i h _
    obtain ⟨ws,rfl,hw⟩ := h1
    exact ⟨_,_,lrEl hw h.2,hr,by simp only [do_app,lrLen hw,if_pos h]⟩
  · rename_i i _ zs hf h
    obtain ⟨z,hq,hw⟩ := hA _ _ hf
    refine ⟨_,_,lrEl hw ?_,hr,by simp only [do_app,hq,lrLen hw,if_pos h]⟩
    have hi := Classical.epsilon_spec
      (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int))
      ⟨i.toNat,by dsimp only; rw [if_pos h.1]; omega⟩
    try dsimp only at hi
    rw [if_pos h.1] at hi
    change i = (Num i : Int) at hi
    omega
  · rename_i h _
    exact ⟨_,_,hp _ _,simple_state_rel_update_values ⟨hs,hr,lrRepl _ h2⟩,
      by simp only [do_app,hD,if_pos h]⟩
  · rename_i b _ _ hf h a
    have hq := hB _ _ hf
    have he : a = b := by
      rcases h.2.2 with hh|hh <;> rw [hh] at h3 ⊢ <;> exact (simple_val_rel_Boolv hv).2 h3
    subst he
    exact ⟨_,_,unitRef hv,hub _ _,by simp only [do_app,hq,if_pos h]⟩
  · rename_i ho _
    refine ⟨_,_,hy _,hr,?_⟩
    simp only [do_app,v_rel_to_list_ByteVector hv _ _ h1,ho]
  · rename_i ho _
    refine ⟨_,_,hy _,hr,?_⟩
    have hb := v_rel_to_list_byte2 hv _ _ h1
    simp only [Function.comp_def] at hb
    simp only [do_app,hb,ho]
  · rename_i bs
    refine ⟨_,_,(relCode hv _ _).mpr ?_,hr,rfl⟩
    induction bs with
    | nil => trivial
    | cons b l ih => exact ⟨hn _,ih⟩
  · rename_i hc _ _ hf _ _ he _
    obtain ⟨ws,rfl,hw⟩ := h1
    obtain ⟨z,hq,hz⟩ := hA _ _ hf
    obtain ⟨cs,hx,hy⟩ := copySome hw hz he
    exact ⟨_,_,unitRef hv,simple_state_rel_update_values ⟨hs,hr,hy⟩,
      by simp only [do_app,if_neg hc,hq,hx]⟩
  · rename_i hc _ _ _ _ hg hf _ _ he
    obtain ⟨ws,hq',hw⟩ := hA _ _ hg
    obtain ⟨z,hq,hz⟩ := hA _ _ hf
    obtain ⟨cs,hx,hy⟩ := copySome hw hz he
    exact ⟨_,_,unitRef hv,simple_state_rel_update_values ⟨hs,hr,hy⟩,
      by simp only [do_app,if_neg hc,hq,hq',hx]⟩
  · rename_i hc _ _ he _
    obtain ⟨ws,rfl,hw⟩ := h1
    obtain ⟨cs,hx,hy⟩ := copyNone hw he
    exact ⟨_,_,blockRel hv 0 hy,hr,by simp only [do_app,if_pos hc,hx]⟩
  · rename_i hc _ _ hf _ _ he
    obtain ⟨ws,hq,hw⟩ := hA _ _ hf
    obtain ⟨cs,hx,hy⟩ := copyNone hw he
    exact ⟨_,_,blockRel hv 0 hy,hr,by simp only [do_app,if_pos hc,hq,hx]⟩
  · rename_i hc _ _ _ _ hg hf _ _ he
    exact ⟨_,_,unitRef hv,hub _ _,by simp only [do_app,if_neg hc,hB _ _ hg,hB _ _ hf,he]⟩
  · refine ⟨_,_,hp _ _,simple_state_rel_update_values ⟨hs,hr,hl⟩,?_⟩
    rw [← hD]
    rfl
  · rename_i hf h _
    obtain ⟨z,hq,hz⟩ := hA _ _ hf
    exact ⟨_,_,unitRef hv,simple_state_rel_update_values ⟨hs,hr,lrUpd _ h3 hz⟩,
      by simp only [do_app,hq,lrLen hz,if_pos h]⟩

theorem passApp (op : closLang.op)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) (e : do_app op ys t = Rval (y,u)) :
    ∃ x w, vr x y ∧ sr w u ∧ do_app op xs s = Rval (x,w) := by
  have int (iop : int_op) (h : do_app (IntOp iop) ys t = Rval (y,u))
      (hd : ∀ {κ : Type} (l : List v) (r : state κ φ), (l = xs ∨ l = ys) → do_app (IntOp iop) l r =
        match do_int_app iop l with
        | some res => Rval (res,r)
        | none => Rerr (Rabort Rtype_error)) :
      ∃ x w, vr x y ∧ sr w u ∧ do_app (IntOp iop) xs s = Rval (x,w) := by
    rw [hd _ _ (Or.inr rfl)] at h
    split at h
    · rename_i hi
      cases h
      obtain ⟨ha,hb⟩ := passInt iop hv hl hi
      exact ⟨_,_,hb,hr,by rw [hd _ _ (Or.inl rfl),ha]⟩
    · contradiction
  cases op with
  | Label => cases e
  | Install => cases e
  | FFI n => exact passFFI n hv hs hr hl e
  | BlockOp op => exact passBlockOp op hv hs hr hl e
  | GlobOp op => exact passGlob op hv hs hr hl e
  | MemOp op => exact passMem op hv hs hr hl e
  | ThunkOp op => exact passThunk op hv hs hr hl e
  | WordOp op =>
    simp only [do_app] at e ⊢
    split at e
    · rename_i hi
      cases e
      obtain ⟨ha,hb⟩ := passWord op hv hl hi
      exact ⟨_,_,hb,hr,by rw [ha]⟩
    · contradiction
  | IntOp op =>
    by_cases hsm : ∃ o i j w, op = Smallnum o ∧ ys = [Number i,Number j,w]
    · obtain ⟨o,i,j,w,rfl,rfl⟩ := hsm
      simp only [lr1,lr0,hv.1] at hl
      obtain ⟨_,_,rfl,rfl,_,_,rfl,rfl,a,_,rfl,ha,rfl⟩ := hl
      simp only [do_app,simple_val_rel_smallnum_witness ⟨hv,hs,hr,ha⟩] at e ⊢
      repeat' split at e
      all_goals try contradiction
      all_goals
        cases e
        first
        | exact ⟨_,_,(hv.1 _ _).mpr rfl,hr,rfl⟩
        | exact ⟨_,_,boolRef hv _,hr,rfl⟩
    · refine int op e ?_
      intro κ l r hh
      cases op <;> try rfl
      rename_i o
      unfold do_app
      dsimp only
      split
      · rename_i i j w
        exfalso
        apply hsm
        rcases hh with rfl|rfl
        · cases ys with
          | nil => contradiction
          | cons a l =>
            obtain ⟨ha,hl⟩ := hl
            cases l with
            | nil => contradiction
            | cons b l =>
              obtain ⟨hb,hl⟩ := hl
              cases l with
              | nil => contradiction
              | cons c l =>
                obtain ⟨_,hl⟩ := hl
                cases l with
                | cons => contradiction
                | nil =>
                  exact ⟨o,i,j,c,rfl,by
                    rw [((flipSimple hv).1 _ _).mp ha,((flipSimple hv).1 _ _).mp hb]⟩
        · exact ⟨o,i,j,w,rfl,rfl⟩
      · rfl

theorem appRev (op : closLang.op)
    (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (hr : sr s t) (hl : LIST_REL vr xs ys) :
    match do_app op ys t with
    | .Rerr err2 => ∃ err1, do_app op xs s = Rerr err1 ∧ semanticPrimitivesProps.exc_rel vr err1 err2
    | .Rval (y, t1) => ∃ x s1, vr x y ∧ sr s1 t1 ∧ do_app op xs s = Rval (x, s1) := by
  rcases e : do_app op ys t with ⟨⟨y,u⟩⟩|err
  · exact passApp op hv hs hr hl e
  · rcases k : do_app op xs s with ⟨⟨x,w⟩⟩|err1
    · obtain ⟨_,_,_,_,h⟩ := passApp op (flipSimple hv) (flipState hs) hr ((lrFlip _ _).mpr hl) k
      rw [e] at h
      contradiction
    · refine ⟨err1,rfl,?_⟩
      have ha := appFacts op xs s
      have hb := appFacts op ys t
      rw [k] at ha
      rw [e] at hb
      rcases hb with rfl|⟨f,i,rfl,rfl⟩
      · rcases ha with rfl|⟨g,i,rfl,rfl⟩
        · rfl
        · have h := ffiEq i (flipSimple hv) (flipState hs) hr ((lrFlip _ _).mpr hl) k
          rw [e] at h
          simp at h
      · have h := ffiEq i hv hs hr hl e
        rw [k] at h
        cases h
        rfl

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

/- HOL4: simple_val_rel vr /\ simple_state_rel vr sr ==>
    [HOL4 proof text removed]
    case do_app opp ys t of
    | Rerr err2 => (?err1. do_app opp xs s = Rerr err1 /\
                           exc_rel vr err1 err2)
    | Rval (y,t1) => ?x s1. vr x y /\ sr s1 t1 /\
                            do_app opp xs s = Rval (x,s1) -/
theorem simple_val_rel_do_app_rev {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {xs ys : List v} {opp : closLang.op} :
    simple_val_rel vr ∧ simple_state_rel vr sr →
    sr s t ∧ LIST_REL vr xs ys →
      match do_app opp ys t with
      | .Rerr err2 => ∃ err1, do_app opp xs s = Rerr err1 ∧ semanticPrimitivesProps.exc_rel vr err1 err2
      | .Rval (y, t1) => ∃ x s1, vr x y ∧ sr s1 t1 ∧ do_app opp xs s = Rval (x, s1) := by
  rintro ⟨hv,hs⟩ ⟨hr,hl⟩
  exact Aux.M9PartB.appRev opp hv hs hr hl

/- HOL4: simple_val_rel vr /\ simple_state_rel vr sr ==>
    [HOL4 proof text removed]
    case do_app opp xs s of
    | Rerr err1 => (?err2. do_app opp ys t = Rerr err2 /\
                           exc_rel vr err1 err2)
    | Rval (x,s1) => ?y t1. vr x y /\ sr s1 t1 /\
                            do_app opp ys t = Rval (y,t1) -/
theorem simple_val_rel_do_app {vr : v → v → Prop} {sr : state κ' φ → state κ φ → Prop}
    {s : state κ' φ} {t : state κ φ} {xs ys : List v} {opp : closLang.op} :
    simple_val_rel vr ∧ simple_state_rel vr sr →
    sr s t ∧ LIST_REL vr xs ys →
      match do_app opp xs s with
      | .Rerr err1 => ∃ err2, do_app opp ys t = Rerr err2 ∧ semanticPrimitivesProps.exc_rel vr err1 err2
      | .Rval (x, s1) => ∃ y t1, vr x y ∧ sr s1 t1 ∧ do_app opp ys t = Rval (y, t1) := by
  rintro ⟨hv,hs⟩ ⟨hr,hl⟩
  have h := simple_val_rel_do_app_rev (opp := opp) ⟨hv,hs⟩ ⟨hr,hl⟩
  rcases eq : do_app opp ys t with ⟨⟨y,u⟩⟩|err <;> rw [eq] at h
  · obtain ⟨x,s',r,sr',ex⟩ := h
    rw [ex]
    exact ⟨y,u,r,sr',rfl⟩
  · obtain ⟨e,he,rel⟩ := h
    rw [he]
    exact ⟨err,rfl,rel⟩

/- HOL4: simple_val_rel vr /\ vr x y ==> v_to_mlstring x = v_to_mlstring y -/
theorem simple_val_rel_v_to_mlstring {vr : v → v → Prop} {x y : v} :
    simple_val_rel vr ∧ vr x y → closSem.v_to_mlstring x = closSem.v_to_mlstring y := by
  rintro ⟨⟨n,b,w,yv,r,c,d⟩,h⟩
  cases y
  · rw [(n _ _).mp h]
  · rw [(w _ _).mp h]
  · obtain ⟨_,rfl,_⟩ := (b _ _ _).mp h; rfl
  · rw [(yv _ _).mp h]
  · rw [(r _ _ _).mp h]
  · have := c _ _ _ _ _ _ h
    cases x <;> simp_all only [isClos,v_to_mlstring, imp_false]
  · have := d _ _ _ _ _ _ h
    cases x <;> simp_all only [isClos,v_to_mlstring, imp_false]

/- HOL4: simple_val_rel vr ==> !x w. vr (Word64 w) x = (x = Word64 w) -/
theorem simple_val_rel_Word64_left {vr : v → v → Prop} :
    simple_val_rel vr → ∀ (x : v) (w : word64), vr (Word64 w) x = (x = Word64 w) := by
  rintro ⟨n,b,u,y,r,c,d⟩ x w
  apply propext
  constructor
  · intro hx
    cases x <;> first
      | exact ((u _ _).mp hx).symm
      | (simp only [n,b,u,y,r] at hx; simp at hx)
      | (have := c _ _ _ _ _ _ hx; simp [isClos] at this)
      | (have := d _ _ _ _ _ _ hx; simp [isClos] at this)
  · rintro rfl; exact (u _ _).mpr rfl

/- HOL4: simple_val_rel vr ==> (!xs ys. LIST_REL vr xs ys ==>
    !ns. (xs = MAP Word64 ns) = (ys = MAP Word64 ns)) -/
theorem val_rel_to_words_lemma {vr : v → v → Prop} :
    simple_val_rel vr → (∀ (xs ys : List v), LIST_REL vr xs ys →
      ∀ (ns : List word64), (xs = MAP Word64 ns) = (ys = MAP Word64 ns)) := by
  intro h xs ys hr ns
  induction ns generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [LIST_REL,MAP]
  | cons a l ih =>
    cases xs <;> cases ys <;> simp only [LIST_REL] at hr <;> try contradiction
    · rfl
    rename_i x xs y ys
    have he : x = Word64 a ↔ y = Word64 a := by
      constructor
      · rintro rfl; exact (simple_val_rel_Word64_left h _ _).mp hr.1
      · rintro rfl; exact (h.2.2.1 _ _).mp hr.1
    simp only [MAP,List.map_cons,List.cons.injEq,he,ih xs ys hr.2]

/- HOL4: !x y. simple_val_rel vr /\ vr x y ==> v_to_words x = v_to_words y -/
theorem simple_val_rel_v_to_words {vr : v → v → Prop} : ∀ (x y : v),
    simple_val_rel vr ∧ vr x y → closSem.v_to_words x = closSem.v_to_words y := by
  rintro x y ⟨h,r⟩
  unfold v_to_words
  congr 1
  funext ns
  cases e : v_to_list y with
  | none => rw [v_to_list_NONE h y x ⟨r,e⟩]
  | some ys =>
    obtain ⟨xs,rel,hx⟩ := v_to_list_SOME h y ys x ⟨r,e⟩
    rw [hx,Option.some.injEq,Option.some.injEq,val_rel_to_words_lemma h _ _ rel ns]

/- HOL4: simple_compile_state_rel vr sr comp cr <=>
    simple_state_rel vr sr /\
    (! (s:('c, 'ffi) closSem$state) (t:('c, 'ffi) closSem$state).
        sr s t ==>
        t.clock = s.clock /\ s.compile = pure_cc comp t.compile /\
        t.compile_oracle = pure_co comp o s.compile_oracle /\
        (! n exps res p aux. SND (s.compile_oracle n) = (p, aux) ==>
            comp (p, aux) = (exps, res) ==>
            res = [] /\ LENGTH exps = LENGTH p /\ cr p exps) /\
        (!n. SND (SND (s.compile_oracle n)) = []) /\
        (! n. sr (s with <| clock := n; compile_oracle :=
                        shift_seq 1 s.compile_oracle; code := s.code |>)
             (t with <| clock := n; compile_oracle :=
                        shift_seq 1 t.compile_oracle; code := t.code |>))) -/
def simple_compile_state_rel (vr : v → v → Prop) (sr : state κ φ → state κ φ → Prop)
    (comp : clos_prog → clos_prog) (cr : List exp → List exp → Prop) : Prop :=
  simple_state_rel vr sr ∧
  (∀ s t : state κ φ, sr s t →
    t.clock = s.clock ∧ s.compile = pure_cc comp t.compile ∧
    t.compile_oracle = pure_co comp ∘ s.compile_oracle ∧
    (∀ n exps res p aux, (s.compile_oracle n).2 = (p, aux) → comp (p, aux) = (exps, res) →
      res = [] ∧ LENGTH exps = LENGTH p ∧ cr p exps) ∧
    (∀ n, (s.compile_oracle n).2.2 = []) ∧
    (∀ n, sr { s with clock := n, compile_oracle := shift_seq 1 s.compile_oracle, code := s.code }
      { t with clock := n, compile_oracle := shift_seq 1 t.compile_oracle, code := t.code }))

/- HOL4: !comp. simple_val_rel vr /\ simple_compile_state_rel vr sr comp cr ==>
    [HOL4 proof text removed]
    case do_install xs s of
      | (Rerr err1, s1) => ?err2 t1. do_install ys t = (Rerr err2, t1) /\
                            exc_rel vr err1 err2 /\ sr s1 t1
      | (Rval exps1, s1) => ?exps2 t1. sr s1 t1 /\ (~ (exps1 = [])) /\
                               cr exps1 exps2 /\
                               do_install ys t = (Rval exps2, t1) -/
theorem simple_val_rel_do_install {vr : v → v → Prop} {sr : state κ φ → state κ φ → Prop}
    {cr : List exp → List exp → Prop} {s t : state κ φ} {xs ys : List v} :
    ∀ (comp : clos_prog → clos_prog),
    simple_val_rel vr ∧ simple_compile_state_rel vr sr comp cr →
    sr s t ∧ LIST_REL vr xs ys →
      match do_install xs s with
      | (.Rerr err1, s1) => ∃ err2 t1, do_install ys t = (Rerr err2, t1) ∧
          semanticPrimitivesProps.exc_rel vr err1 err2 ∧ sr s1 t1
      | (.Rval exps1, s1) => ∃ exps2 t1, sr s1 t1 ∧ ¬ (exps1 = []) ∧ cr exps1 exps2 ∧
          do_install ys t = (Rval exps2, t1) := by
  rintro comp ⟨hv,hs,hr⟩ ⟨ht,hl⟩
  obtain ⟨hc,hcc,hco,hp,hn,hu⟩ := hr s t ht
  have pe := hs.2.2.2.2.2.2.2.2.2.2.1 s t ht
  have hu' : sr {s with clock := s.clock - 1, compile_oracle := shift_seq 1 s.compile_oracle, ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle}
      {t with clock := s.clock - 1, compile_oracle := shift_seq 1 t.compile_oracle, ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle} := by
    rw [← pe]
    exact hs.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (hu _)
  obtain ⟨hr',he,hcr⟩ := hp 0 _ _ _ _ rfl rfl
  have ne : (comp (s.compile_oracle 0).2).1 = [] ↔ (s.compile_oracle 0).2.1 = [] := by
    simp only [← List.length_eq_zero_iff]
    exact iff_of_eq (congrArg (fun k => k = 0) he)
  have hd (c : fmap Nat (Nat × exp × metadata)) : DISJOINT (FDOM c) (LIST_TO_SET []) :=
    Aux.M9PartB.disjointIff.mpr (by simp)
  rcases xs with _|⟨x,_|⟨z,_|⟨_,_⟩⟩⟩ <;>
    rcases ys with _|⟨y,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL] at hl <;> try (simp at hl; done)
  all_goals try exact ⟨Rabort Rtype_error,t,rfl,rfl,ht⟩
  have h1 := simple_val_rel_v_to_mlstring ⟨hv,hl.1⟩
  have h2 := simple_val_rel_v_to_words _ _ ⟨hv,hl.2.1⟩
  rw [hco,hcc] at hu'
  change (comp (s.compile_oracle 0).2).2 = [] at hr'
  change cr (s.compile_oracle 0).2.1 (comp (s.compile_oracle 0).2).1 at hcr
  unfold do_install
  simp only [h1,h2,hco,Function.comp_apply,pure_co,PAIR_MAP,I,shift_seq,hcc,pure_cc,hc,Ne,ne]
  simp only [hn 0,hr',MAP,List.map_nil,hd,ALL_DISTINCT,FUPDATE_LIST,List.foldl_nil,and_self,if_true]
  cases v_to_mlstring y <;> cases v_to_words w <;>
    try exact ⟨Rabort Rtype_error,t,rfl,rfl,ht⟩
  cases t.compile (s.compile_oracle 0).1 (comp (s.compile_oracle 0).2) with
  | none => exact ⟨Rabort Rtype_error,t,rfl,rfl,ht⟩
  | some p =>
    rename_i b d
    obtain ⟨bytes,data,cfg⟩ := p
    dsimp only
    by_cases htest : b = bytes ∧ d = data ∧ (s.compile_oracle 1).1 = cfg ∧ (s.compile_oracle 0).2.1 ≠ []
    · simp only [Nat.zero_add,if_pos htest]
      by_cases hz : s.clock = 0
      · simp only [if_pos hz]; exact ⟨Rabort Rtimeout_error,_,rfl,rfl,hu'⟩
      · simp only [if_neg hz]; exact ⟨_,_,hu',htest.2.2.2,hcr,rfl⟩
    · simp only [Nat.zero_add,if_neg htest]
      exact ⟨Rabort Rtype_error,t,rfl,rfl,ht⟩

/- HOL4: !P. LIST_REL P xs ys /\ (~ (xs = [])) ==> P (LAST xs) (LAST ys) -/
theorem LIST_REL_LAST {α β : Type} [Nonempty α] [Nonempty β] {xs : List α} {ys : List β} :
    ∀ (P : α → β → Prop), LIST_REL P xs ys ∧ ¬ (xs = []) → P (LAST xs) (LAST ys) := by
  intro P
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons b k =>
      rintro ⟨h,_⟩
      cases l <;> cases k <;> simp only [LIST_REL,LAST] at *
      · exact h.1
      · exact h.2.elim
      · exact h.2.elim
      · exact ih ⟨h.2,by simp⟩

/- HOL4: FST x = y <=> ?y1. x = (y,y1) -/
theorem FST_EQ_LEMMA {α β : Type} {x : α × β} {y : α} : x.1 = y ↔ ∃ y1, x = (y, y1) := by
  cases x; simp

/- HOL4: (initial_state ffi max_app code co cc pe k).max_app = max_app -/
theorem initial_state_max_app {io : ffi_state φ} {max_app : Nat}
    {code : fmap Nat (Nat × exp × metadata)} {co : clos_co κ} {cc : clos_cc κ} {pe : Nat → Nat → Prop}
    {k : Nat} : (closSem.initial_state io max_app code co cc pe k).max_app = max_app := by
  rfl

/- HOL4: eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel allow_fail =
    !k res1 s2.
      evaluate (es1,[],initial_state ffi max_app code1 co1 cc1 pe k) = (res1,s2) /\
      (allow_fail \/ res1 <> Rerr (Rabort Rtype_error)) /\
      rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
      ?ck res2 t2.
        evaluate (es2,[],
          initial_state ffi max_app code2 co2 cc2 pe (k+ck)) = (res2,t2) /\
        result_rel (\x y. T) (\x y. T) res1 res2 /\ s2.ffi = t2.ffi -/
def eval_sim (io : ffi_state φ) (max_app : Nat) (pe : Nat → Nat → Prop)
    (code1 : fmap Nat (Nat × exp × metadata)) (co1 : clos_co κ) (cc1 : clos_cc κ) (es1 : List exp)
    (code2 : fmap Nat (Nat × exp × metadata)) (co2 : clos_co κ') (cc2 : clos_cc κ') (es2 : List exp)
    (rel : fmap Nat (Nat × exp × metadata) → clos_co κ → clos_cc κ → List exp →
      fmap Nat (Nat × exp × metadata) → clos_co κ' → clos_cc κ' → List exp → Prop)
    (allow_fail : Prop) : Prop :=
  ∀ k res1 s2,
    evaluate (es1, [], initial_state io max_app code1 co1 cc1 pe k) = (res1, s2) ∧
    (allow_fail ∨ res1 ≠ Rerr (Rabort Rtype_error)) ∧
    rel code1 co1 cc1 es1 code2 co2 cc2 es2 →
    ∃ ck res2 t2,
      evaluate (es2, [], initial_state io max_app code2 co2 cc2 pe (k + ck)) = (res2, t2) ∧
      result_rel (fun _ _ => True) (fun _ _ => True) res1 res2 ∧ s2.ffi = t2.ffi

/- HOL4: (initial_state ffi ma code co cc pe k with clock :=
      (initial_state ffi ma code co cc pe k).clock + ck) =
    initial_state ffi ma code co cc pe (k + ck) -/
theorem initial_state_with_clock {io : ffi_state φ} {ma : Nat}
    {code : fmap Nat (Nat × exp × metadata)} {co : clos_co κ} {cc : clos_cc κ} {pe : Nat → Nat → Prop}
    {k ck : Nat} :
    { closSem.initial_state io ma code co cc pe k with
        clock := (closSem.initial_state io ma code co cc pe k).clock + ck } =
      closSem.initial_state io ma code co cc pe (k + ck) := by
  rfl

/- HOL4: eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel F /\
   semantics (ffi:'ffi ffi_state) max_app code1 co1 cc1 pe es1 <> Fail ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   semantics ffi max_app code2 co2 cc2 pe es2 =
   semantics ffi max_app code1 co1 cc1 pe es1 -/
theorem IMP_semantics_eq {io : ffi_state φ} {max_app : Nat} {pe : Nat → Nat → Prop}
    {code1 : fmap Nat (Nat × exp × metadata)} {co1 : clos_co κ} {cc1 : clos_cc κ} {es1 : List exp}
    {code2 : fmap Nat (Nat × exp × metadata)} {co2 : clos_co κ'} {cc2 : clos_cc κ'} {es2 : List exp}
    {rel : fmap Nat (Nat × exp × metadata) → clos_co κ → clos_cc κ → List exp →
      fmap Nat (Nat × exp × metadata) → clos_co κ' → clos_cc κ' → List exp → Prop} :
    eval_sim io max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel False ∧
    closSem.semantics io max_app code1 co1 cc1 pe es1 ≠ Fail →
    rel code1 co1 cc1 es1 code2 co2 cc2 es2 →
      closSem.semantics io max_app code2 co2 cc2 pe es2 =
        closSem.semantics io max_app code1 co1 cc1 pe es1 := by
  rintro ⟨hs,hn⟩ hr
  let f := fun k => evaluate (es1,[],initial_state io max_app code1 co1 cc1 pe k)
  let g := fun k => evaluate (es2,[],initial_state io max_app code2 co2 cc2 pe k)
  apply Aux.M9PartB.obsEq f g hn
  · intro k h
    obtain ⟨d,r,t,he,hrel,hffi⟩ := hs k _ _ ⟨rfl,Or.inr h,hr⟩
    refine ⟨d,?_⟩
    change g (k+d) = _ at he
    rw [he]
    exact ⟨hrel,hffi⟩
  · intro k d h
    have e : g (k+d) = ((g k).1,{(g k).2 with clock := (g k).2.clock + d}) :=
      evaluate_add_clock_initial_state (k := k) ⟨rfl,h⟩ d
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro k d
    exact (evaluate_add_to_clock_io_events_mono (extra := d)).1
      (es2,[],initial_state io max_app code2 co2 cc2 pe k) _ _ _ rfl

/- HOL4: eval_sim ffi max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel T ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   semantics ffi max_app code2 co2 cc2 pe es2 =
   semantics ffi max_app code1 co1 cc1 pe es1 -/
theorem IMP_semantics_eq_no_fail {io : ffi_state φ} {max_app : Nat} {pe : Nat → Nat → Prop}
    {code1 : fmap Nat (Nat × exp × metadata)} {co1 : clos_co κ} {cc1 : clos_cc κ} {es1 : List exp}
    {code2 : fmap Nat (Nat × exp × metadata)} {co2 : clos_co κ'} {cc2 : clos_cc κ'} {es2 : List exp}
    {rel : fmap Nat (Nat × exp × metadata) → clos_co κ → clos_cc κ → List exp →
      fmap Nat (Nat × exp × metadata) → clos_co κ' → clos_cc κ' → List exp → Prop} :
    eval_sim io max_app pe code1 co1 cc1 es1 code2 co2 cc2 es2 rel True →
    rel code1 co1 cc1 es1 code2 co2 cc2 es2 →
      closSem.semantics io max_app code2 co2 cc2 pe es2 =
        closSem.semantics io max_app code1 co1 cc1 pe es1 := by
  intro hs hr
  by_cases h : ∃ k, (evaluate (es1, [], initial_state io max_app code1 co1 cc1 pe k)).1 =
      Rerr (Rabort Rtype_error)
  · have ht : ∃ k, (evaluate (es2, [], initial_state io max_app code2 co2 cc2 pe k)).1 =
        Rerr (Rabort Rtype_error) := by
      obtain ⟨k,hk⟩ := h
      generalize he : evaluate (es1,[],initial_state io max_app code1 co1 cc1 pe k) = p at *
      obtain ⟨r,u⟩ := p
      dsimp at hk
      subst r
      obtain ⟨ck,r,t,et,rel,_⟩ := hs _ _ _ ⟨he, Or.inl trivial,hr⟩
      refine ⟨k+ck,?_⟩
      rw [et]
      rcases r with _|(_|a) <;> simp_all only [result_rel,semanticPrimitivesProps.exc_rel] <;> grind only
    unfold closSem.semantics
    dsimp only
    rw [if_pos ht,if_pos h]
  · apply IMP_semantics_eq (rel := rel) _ hr
    refine ⟨?_,?_⟩
    · rintro k r t ⟨he,_,hr⟩
      exact hs k r t ⟨he,Or.inl trivial,hr⟩
    · unfold closSem.semantics
      dsimp only
      rw [if_neg h]
      split <;> try contradiction
      rename_i res e
      intro eq
      subst res
      unfold option_some at e
      split at e <;> try contradiction
      rename_i ex
      injection e with e
      have he := Classical.epsilon_spec ex
      rw [e] at he
      obtain ⟨_,_,_,_,_,_,hf⟩ := he
      contradiction
      all_goals simp

/- HOL4: adj_orac_rel cc f s1 s2 ⇔
     (!n x y. s1.compile_oracle n = (x, y) ==>
        OPTION_MAP (I ## (I ## f)) (s1.compile x y) = cc (f x) y) /\
     s2 = <|
      globals := s1.globals; refs := s1.refs;
      ffi := s1.ffi; clock := s1.clock;
      compile := cc;
      compile_oracle := (f ## I) o s1.compile_oracle;
      code := s1.code; max_app := s1.max_app;
      ptr_eq_oracle := s1.ptr_eq_oracle |> -/
def adj_orac_rel (cc : clos_cc κ') (f : κ → κ') (s1 : state κ φ) (s2 : state κ' φ) : Prop :=
  (∀ n x y, s1.compile_oracle n = (x, y) →
    OPTION_MAP (PAIR_MAP I (PAIR_MAP I f)) (s1.compile x y) = cc (f x) y) ∧
  s2 = {
    globals := s1.globals
    refs := s1.refs
    ffi := s1.ffi
    clock := s1.clock
    compile := cc
    compile_oracle := PAIR_MAP f I ∘ s1.compile_oracle
    code := s1.code
    max_app := s1.max_app
    ptr_eq_oracle := s1.ptr_eq_oracle }

/- HOL4: do_install xs z1 = (r,s1) ∧
   adj_orac_rel cc f z1 z2 ∧
   r ≠ Rerr (Rabort Rtype_error) ⇒
   ∃s2.
     do_install xs z2 = (r,s2) ∧
     adj_orac_rel cc f s1 s2 -/
theorem do_install_adj_orac {xs : List v} {z1 s1 : state κ φ} {z2 : state κ' φ}
    {r : result (List exp) v} {cc : clos_cc κ'} {f : κ → κ'} :
    do_install xs z1 = (r, s1) ∧ adj_orac_rel cc f z1 z2 ∧ r ≠ Rerr (Rabort Rtype_error) →
      ∃ s2, do_install xs z2 = (r, s2) ∧ adj_orac_rel cc f s1 s2 := by
  rintro ⟨h,⟨hc,rfl⟩,hn⟩
  have eq0 := hc 0 _ _ rfl
  unfold do_install at *
  dsimp only at *
  repeat' split at h <;> try (simp at h; obtain ⟨rfl,rfl⟩ := h; contradiction)
  all_goals
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨_,?_,?_,rfl⟩
    · simp only [Function.comp_apply,PAIR_MAP,I]
      rw [← eq0]
      simp only [shift_seq] at *
      simp [*,OPTION_MAP,PAIR_MAP,I]
      rfl
    · intro n x y e
      exact hc (n+1) x y e

/- HOL4: (exc_rel $= err1 err2 <=> err1 = err2) /\
    LIST_REL $= xs xs /\
    simple_state_rel $= (adj_orac_rel cc f) /\
    simple_val_rel $= -/
theorem do_app_lemma_simp {α β : Type} {err1 err2 : error_result α} {xs : List β} {cc : clos_cc κ'}
    {f : κ → κ'} :
    (semanticPrimitivesProps.exc_rel (fun x y => x = y) err1 err2 ↔ err1 = err2) ∧
    LIST_REL (fun x y => x = y) xs xs ∧
    simple_state_rel (fun x y => x = y) (adj_orac_rel cc f : state κ φ → state κ' φ → Prop) ∧
    simple_val_rel (fun x y => x = y) := by
  have hl {α : Type} (l k : List α) : LIST_REL Eq l k ↔ l = k := by
    induction l generalizing k <;> cases k <;> simp_all [LIST_REL]
  have ho : OPTREL (fun x y : v => x = y) = Eq := by
    funext x y; cases x <;> cases y <;> simp [OPTREL]
  refine ⟨?_,(hl xs xs).mpr rfl,?_,?_⟩
  · cases err1 <;> cases err2 <;> simp [semanticPrimitivesProps.exc_rel]
  · unfold simple_state_rel
    simp only [ho,hl]
    repeat' apply And.intro
    all_goals
      intros
      simp only [adj_orac_rel] at *
      grind only
  · simp [simple_val_rel,hl,isClos]

/- HOL4: ∀op xs s1 s2 r.
    do_app op xs s1 = Rerr r ∧
    adj_orac_rel cc f s1 s2 ⇒
    do_app op xs s2 = Rerr r -/
theorem do_app_adj_orac_Rerr {cc : clos_cc κ'} {f : κ → κ'} :
    ∀ (op : closLang.op) (xs : List v) (s1 : state κ φ) (s2 : state κ' φ) (r : error_result v),
    do_app op xs s1 = Rerr r ∧ adj_orac_rel cc f s1 s2 → do_app op xs s2 = Rerr r := by
  rintro op xs s t r ⟨h,hr⟩
  have hh := Aux.M9PartB.appTransport op xs s t
  have ht : Aux.M9PartB.withData s t = t := by
    rw [hr.2]; rfl
  rw [ht,h] at hh
  cases r <;> exact hh

/- HOL4: ∀op xs s1 s2 r z1.
    do_app op xs s1 = Rval (r,z1) ∧
    adj_orac_rel cc f s1 s2 ⇒
    ∃z2.
    do_app op xs s2 = Rval (r,z2) ∧
    adj_orac_rel cc f z1 z2 -/
theorem do_app_adj_orac_Rval {cc : clos_cc κ'} {f : κ → κ'} :
    ∀ (op : closLang.op) (xs : List v) (s1 : state κ φ) (s2 : state κ' φ) (r : v) (z1 : state κ φ),
    do_app op xs s1 = Rval (r, z1) ∧ adj_orac_rel cc f s1 s2 →
      ∃ z2, do_app op xs s2 = Rval (r, z2) ∧ adj_orac_rel cc f z1 z2 := by
  rintro op xs s t r u ⟨h,hr⟩
  have hh := Aux.M9PartB.appTransport op xs s t
  have ht : Aux.M9PartB.withData s t = t := by
    rw [hr.2]; rfl
  rw [ht,h] at hh
  refine ⟨_,hh,?_⟩
  obtain ⟨hc,hm,hd,ho,hf⟩ := do_app_const h
  constructor
  · intro n x y he
    rw [ho] at he
    rw [hf]
    exact hr.1 n x y he
  · rw [hr.2]
    simp only [Aux.M9PartB.withData,hc,hm,hd,ho]

end closProps

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

set_option maxHeartbeats 6000000 in
theorem simEval (R : state κ φ → state κ' φ → Prop)
    (fields : ∀ s t, R s t → s.max_app = t.max_app ∧ s.refs = t.refs ∧ s.clock = t.clock)
    (upd : ∀ s t rs, R s t → R {s with refs := rs} {t with refs := rs})
    (zero : ∀ s t, R s t → R {s with clock := 0} {t with clock := 0})
    (dec : ∀ s t n, R s t → R (dec_clock n s) (dec_clock n t))
    (code : ∀ s t d (args : List v) p, R s t → find_code d args s.code = some p →
      find_code d args t.code = some p)
    (inst : ∀ s t vs r u, R s t → do_install vs s = (r,u) → r ≠ Rerr (Rabort Rtype_error) →
      ∃ w, do_install vs t = (r,w) ∧ R u w)
    (err : ∀ op xs s t e, do_app op xs s = Rerr e ∧ R s t → do_app op xs t = Rerr e)
    (val : ∀ op xs s t x u, do_app op xs s = Rval (x,u) ∧ R s t →
      ∃ w, do_app op xs t = Rval (x,w) ∧ R u w) :
    (∀ (p : List exp × List v × state κ φ) (t : state κ' φ),
      R p.2.2 t → (evaluate p).1 ≠ Rerr (Rabort Rtype_error) →
      (evaluate (p.1,p.2.1,t)).1 = (evaluate p).1 ∧ R (evaluate p).2 (evaluate (p.1,p.2.1,t)).2) ∧
    (∀ (l : Option Nat) (x : v) (xs : List v) (s : state κ φ) (t : state κ' φ),
      R s t → (evaluate_app l x xs s).1 ≠ Rerr (Rabort Rtype_error) →
      (evaluate_app l x xs t).1 = (evaluate_app l x xs s).1 ∧
      R (evaluate_app l x xs s).2 (evaluate_app l x xs t).2) := by
  have he (fns : List (Nat × exp)) (m : Nat) :
      EVERY (fun x => x.val.1 ≤ m ∧ x.val.1 ≠ 0) fns.attach ↔
      EVERY (fun x => x.1 ≤ m ∧ x.1 ≠ 0) fns := by
    have aux {α β : Type} (p : β → Prop) (f : α → β) (xs : List α) :
        EVERY (fun x => p (f x)) xs ↔ EVERY p (xs.map f) := by induction xs <;> simp_all [EVERY]
    rw [aux (fun x : Nat × exp => x.1 ≤ m ∧ x.1 ≠ 0) Subtype.val]
    have hh : fns.attach.map Subtype.val = fns := List.unattach_attach
    rw [hh]
  apply evaluate.mutual_induct
  case case15 =>
    intro a x y env s w u hx ih ih' t ht hn
    rw [fix_clock_evaluate] at hx
    have hi := ih t ht (by rw [hx]; simp)
    rw [hx] at hi
    have h : evaluate ([x],env,t) = (Rerr (Rraise w),(evaluate ([x],env,t)).2) :=
      Prod.ext hi.1 rfl
    simp only [evaluate_def,hx] at hn
    have hh := ih' _ hi.2 hn
    simp only [evaluate_def,hx]
    rw [h]
    exact hh
  case case19 =>
    intro a xs env s vs u he e w hi ih t ht hn
    rw [fix_clock_evaluate] at he
    have hp := ih t ht (by rw [he]; simp)
    rw [he] at hp
    have h : evaluate (xs,env,t) = (Rval vs,(evaluate (xs,env,t)).2) :=
      Prod.ext hp.1 rfl
    simp only [evaluate_def,he,if_true,hi] at hn
    obtain ⟨z,hz,hr⟩ := inst _ _ _ _ _ hp.2 hi (by simpa using hn)
    simp only [evaluate_def,he,if_true,hi]
    rw [h]
    simp only [hz,hr,and_self]
  all_goals
    intros
    rename_i t ht hn
    simp only [evaluate_def] at hn ⊢
    try simp only [he,fix_clock_evaluate] at *
  all_goals
    try simp only [*, reduceCtorEq, if_true, if_false] at hn
  all_goals
    try grind (splits := 12) (gen := 6) only

end Aux.M9PartB

namespace closProps
open HOL misc ffi fpSem backend_common closLang closSem
open ast (thunk_mode)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
open backendProps (pure_cc pure_co oracle_monotonic)

variable {κ κ' φ : Type}

/- HOL4: (∀p (z1:('a, 'ffi)closSem$state) r s1 s2 (z2:('b,'ffi)closSem$state).
    closSem$evaluate p = (r,s1) ∧
    SND (SND p) = z1 ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    adj_orac_rel cc f z1 z2
    ⇒
    ∃s2.
    closSem$evaluate (FST p, FST (SND p), z2) = (r,s2) ∧
    adj_orac_rel cc f s1 s2) ∧
   (∀w x y (z1:('a, 'ffi)closSem$state) r s1 s2 (z2:('b,'ffi)closSem$state).
    evaluate_app w x y z1 = (r,s1) ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    adj_orac_rel cc f z1 z2
    ⇒
    ∃s2.
    evaluate_app w x y z2 = (r,s2) ∧
    adj_orac_rel cc f s1 s2)
   (the two outer s2 are unused and have type variables of their own) -/
theorem evaluate_adj_orac {γ δ : Type} {cc : clos_cc κ'} {f : κ → κ'} :
    (∀ (p : List exp × List v × state κ φ) (z1 : state κ φ) (r : result (List v) v) (s1 : state κ φ)
        (_ : γ) (z2 : state κ' φ),
      closSem.evaluate p = (r, s1) ∧ p.2.2 = z1 ∧ r ≠ Rerr (Rabort Rtype_error) ∧
      adj_orac_rel cc f z1 z2 →
        ∃ s2, closSem.evaluate (p.1, p.2.1, z2) = (r, s2) ∧ adj_orac_rel cc f s1 s2) ∧
    (∀ (w : Option Nat) (x : v) (y : List v) (z1 : state κ φ) (r : result (List v) v) (s1 : state κ φ)
        (_ : δ) (z2 : state κ' φ),
      evaluate_app w x y z1 = (r, s1) ∧ r ≠ Rerr (Rabort Rtype_error) ∧ adj_orac_rel cc f z1 z2 →
        ∃ s2, evaluate_app w x y z2 = (r, s2) ∧ adj_orac_rel cc f s1 s2) := by
  have hs := Aux.M9PartB.simEval (φ := φ) (adj_orac_rel cc f)
    (by intros; simp only [adj_orac_rel] at *; grind only)
    (by intros; simp only [adj_orac_rel] at *; grind only)
    (by intros; simp only [adj_orac_rel] at *; grind only)
    (by intros; simp only [adj_orac_rel,dec_clock] at *; grind only)
    (by intros; simp only [adj_orac_rel] at *; grind only)
    (fun _ _ _ _ _ h e n => do_install_adj_orac ⟨e,h,n⟩)
    do_app_adj_orac_Rerr do_app_adj_orac_Rval
  constructor
  · rintro ⟨x,y,s⟩ _ r u _ t ⟨e,rfl,n,h⟩
    have q := hs.1 (x,y,s) t h
    rw [e] at q
    exact ⟨_,Prod.ext (q n).1 rfl,(q n).2⟩
  · rintro l x y s r u _ t ⟨e,n,h⟩
    have q := hs.2 l x y s t h
    rw [e] at q
    exact ⟨_,Prod.ext (q n).1 rfl,(q n).2⟩

/- HOL4: semantics ffi max_app code co cc_x pe es ≠ Fail /\
   (co_x = (f ## I) o co) /\
   (!n x y. co n = (x, y) ==> cc (f x) y = OPTION_MAP (I ## (I ## f)) (cc_x x y)) ==>
   semantics ffi max_app code co_x cc pe es =
   semantics ffi max_app code co cc_x pe es -/
theorem semantics_adj_orac {io : ffi_state φ} {max_app : Nat} {code : fmap Nat (Nat × exp × metadata)}
    {co : clos_co κ} {cc_x : clos_cc κ} {pe : Nat → Nat → Prop} {es : List exp} {co_x : clos_co κ'}
    {f : κ → κ'} {cc : clos_cc κ'} :
    closSem.semantics io max_app code co cc_x pe es ≠ Fail ∧
    co_x = PAIR_MAP f I ∘ co ∧
    (∀ (n : Nat) (x : κ) (y : clos_prog), co n = (x, y) →
      cc (f x) y = OPTION_MAP (PAIR_MAP I (PAIR_MAP I f)) (cc_x x y)) →
      closSem.semantics io max_app code co_x cc pe es =
        closSem.semantics io max_app code co cc_x pe es := by
  rintro ⟨hn,rfl,hh⟩
  refine IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_,hn⟩ trivial
  rintro k r t ⟨e,hr,_⟩
  have ha : adj_orac_rel cc f (initial_state io max_app code co cc_x pe k)
      (initial_state io max_app code (PAIR_MAP f I ∘ co) cc pe k) :=
    ⟨fun n x y h => (hh n x y h).symm,rfl⟩
  obtain ⟨u,eu,hu⟩ := (evaluate_adj_orac (γ := Unit) (δ := Unit)).1 _ _ _ _ () _ ⟨e,rfl,hr.resolve_left id,ha⟩
  refine ⟨0,r,u,eu,?_,?_⟩
  · rcases r with _|(_|_) <;> simp [result_rel,semanticPrimitivesProps.exc_rel]
  · rw [hu.2]

/- HOL4: (∀n x y. co n = (x, y) ⇒ cc_x x y = state_cc (CURRY I) cc x y) ⇒
   semantics ffi max_app code co cc_x pe es ≠ Fail ⇒
   semantics ffi max_app code (state_co (CURRY I) co) cc pe es =
   semantics ffi max_app code co cc_x pe es -/
theorem semantics_CURRY_I_gen {σ : Type} {io : ffi_state φ} {max_app : Nat}
    {code : fmap Nat (Nat × exp × metadata)} {co : clos_co (σ × κ)} {cc_x : clos_cc (σ × κ)}
    {cc : clos_cc κ} {pe : Nat → Nat → Prop} {es : List exp} :
    (∀ (n : Nat) (x : σ × κ) (y : clos_prog), co n = (x, y) →
      cc_x x y = backendProps.state_cc (CURRY I) cc x y) →
    closSem.semantics io max_app code co cc_x pe es ≠ Fail →
      closSem.semantics io max_app code (backendProps.state_co (CURRY I) co) cc pe es =
        closSem.semantics io max_app code co cc_x pe es := by
  intro h hn
  apply semantics_adj_orac (f := Prod.snd)
  refine ⟨hn,rfl,?_⟩
  intro n x y e
  rw [h n x y e]
  simp only [backendProps.state_cc,CURRY,I]
  cases cc x.2 y <;> rfl

/- HOL4: semantics ffi max_app code co (state_cc (CURRY I) cc) pe es ≠ Fail ⇒
   semantics ffi max_app code (state_co (CURRY I) co) cc pe es =
   semantics ffi max_app code co (state_cc (CURRY I) cc) pe es -/
theorem semantics_CURRY_I {σ : Type} {io : ffi_state φ} {max_app : Nat}
    {code : fmap Nat (Nat × exp × metadata)} {co : clos_co (σ × κ)} {cc : clos_cc κ}
    {pe : Nat → Nat → Prop} {es : List exp} :
    closSem.semantics io max_app code co (backendProps.state_cc (CURRY I) cc) pe es ≠ Fail →
      closSem.semantics io max_app code (backendProps.state_co (CURRY I) co) cc pe es =
        closSem.semantics io max_app code co (backendProps.state_cc (CURRY I) cc) pe es := by
  apply semantics_CURRY_I_gen
  intros; rfl

/- HOL4: semantics ffi maxapp code co cc pe [] = Terminate Success ffi.io_events -/
theorem semantics_nil {io : ffi_state φ} {maxapp : Nat} {code : fmap Nat (Nat × exp × metadata)}
    {co : clos_co κ} {cc : clos_cc κ} {pe : Nat → Nat → Prop} :
    closSem.semantics io maxapp code co cc pe [] = Terminate Success io.io_events := by
  unfold closSem.semantics
  simp only [evaluate_def.1]
  simp [option_some,initial_state,and_assoc]
  exact epsilon_spec (show ∃ x, x = Terminate Success io.io_events from ⟨_,rfl⟩)

/- HOL4: find_code dest vs code1 = SOME p ∧ code1 ⊑ code2 ⇒
   find_code dest vs code2 = SOME p -/
theorem find_code_SUBMAP {α β γ δ : Type} [Nonempty γ] [Nonempty δ] {dest : α} {vs : List β} {code1 code2 : fmap α (Nat × γ × δ)}
    {p : List β × γ} :
    closSem.find_code dest vs code1 = some p ∧ SUBMAP code1 code2 →
      closSem.find_code dest vs code2 = some p := by
  rintro ⟨h,sub⟩
  unfold find_code FLOOKUP at *
  cases e : code1.look dest with
  | none => simp [e] at h
  | some a =>
    have hs := sub dest (by simp [FDOM,e])
    have he : code2.look dest = some a := by
      cases e2 : code2.look dest <;> simp [FDOM,FAPPLY,e,e2] at hs
      exact congrArg some hs.symm
    rw [he,← e]; exact h

/- HOL4: SUBMAP_rel z1 z2 ⇔
    z2 = z1 with code := z2.code ∧ z1.code ⊑ z2.code ∧
    oracle_monotonic (set ∘ MAP FST ∘ SND ∘ SND) $<
        (FDOM z2.code) z1.compile_oracle -/
def SUBMAP_rel (z1 z2 : state κ φ) : Prop :=
  z2 = { z1 with code := z2.code } ∧ SUBMAP z1.code z2.code ∧
  oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ Prod.snd) (fun a b : Nat => a < b)
    (FDOM z2.code) z1.compile_oracle

/- HOL4: find_code dest vs s1.code = SOME p ∧ SUBMAP_rel s1 s2 ⇒
   find_code dest vs s2.code = SOME p -/
theorem find_code_SUBMAP_rel {β : Type} {dest : Nat} {vs : List β} {s1 s2 : state κ φ}
    {p : List β × exp} :
    closSem.find_code dest vs s1.code = some p ∧ SUBMAP_rel s1 s2 →
      closSem.find_code dest vs s2.code = some p := by
  exact fun h => find_code_SUBMAP ⟨h.1,h.2.2.1⟩

/- HOL4: SUBMAP_rel z1 z2 ==> ?code. z2 = z1 with code := code /\ z1.code ⊑ code -/
theorem SUBMAP_rel_EX {z1 z2 : state κ φ} :
    SUBMAP_rel z1 z2 →
      ∃ code : fmap Nat (Nat × exp × metadata), z2 = { z1 with code := code } ∧ SUBMAP z1.code code := by
  exact fun h => ⟨_,h.1,h.2.1⟩

/- HOL4: do_install xs z1 = (r,s1) ∧ r ≠ Rerr (Rabort Rtype_error) ∧
  SUBMAP_rel z1 z2 ⇒
  ∃s2. do_install xs z2 = (r,s2) ∧ SUBMAP_rel s1 s2 -/
theorem do_install_SUBMAP {xs : List v} {z1 z2 s1 : state κ φ} {r : result (List exp) v} :
    do_install xs z1 = (r, s1) ∧ r ≠ Rerr (Rabort Rtype_error) ∧ SUBMAP_rel z1 z2 →
      ∃ s2, do_install xs z2 = (r, s2) ∧ SUBMAP_rel s1 s2 := by
  rintro ⟨h,hn,hr⟩
  obtain ⟨c,rfl,hs⟩ := SUBMAP_rel_EX hr
  have om := hr.2.2
  let l := (z1.compile_oracle 0).2.2
  have dj : DISJOINT (FDOM c) (LIST_TO_SET (MAP Prod.fst l)) := by
    apply Aux.M9PartB.disjointIff.mpr
    intro x hx hx'
    exact Nat.lt_irrefl x (om.2 0 x x ⟨hx,hx'⟩)
  have sub : SUBMAP (FUPDATE_LIST z1.code l) (FUPDATE_LIST c l) := by
    suffices ∀ (a : List (Nat × Nat × exp × metadata)) (m n : fmap Nat (Nat × exp × metadata)),
        SUBMAP m n → SUBMAP (FUPDATE_LIST m a) (FUPDATE_LIST n a) from this l _ _ hs
    intro a
    induction a with
    | nil => exact fun _ _ h => h
    | cons x a ih =>
      intro m n h
      apply ih (FUPDATE m x) (FUPDATE n x)
      intro y hy
      by_cases e : y = x.1
      · simp [FDOM,FAPPLY,FUPDATE,e]
      · simp [FDOM,FAPPLY,FUPDATE,e] at hy ⊢
        exact h y hy
  have mono : oracle_monotonic (LIST_TO_SET ∘ MAP Prod.fst ∘ Prod.snd ∘ Prod.snd)
      (fun a b : Nat => a < b) (FDOM (FUPDATE_LIST c l)) (shift_seq 1 z1.compile_oracle) := by
    apply backendProps.oracle_monotonic_shift_seq _ _ _ _ _ 1
    refine ⟨om,Nat.zero_lt_succ _,?_⟩
    intro i hi
    exact (Aux.M9PartB.updateDom c l i).mp hi |>.symm
  unfold do_install at *
  dsimp only at *
  repeat' split at h <;> try (simp at h; obtain ⟨rfl,rfl⟩ := h; contradiction)
  all_goals
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨{z1 with clock := z1.clock - 1, code := FUPDATE_LIST c l, compile_oracle := shift_seq 1 z1.compile_oracle, ptr_eq_oracle := shift_seq 1 z1.ptr_eq_oracle},?_,rfl,sub,mono⟩
    unfold l at dj
    simp [*,l]

/- HOL4: (exc_rel $= err1 err2 <=> err1 = err2) /\
    LIST_REL $= xs xs /\
    simple_state_rel $= SUBMAP_rel /\
    simple_val_rel $=
   (second theorem of this name in the script) -/
theorem do_app_lemma_simp_second {α β : Type} {err1 err2 : error_result α} {xs : List β} :
    (semanticPrimitivesProps.exc_rel (fun x y => x = y) err1 err2 ↔ err1 = err2) ∧
    LIST_REL (fun x y => x = y) xs xs ∧
    simple_state_rel (fun x y => x = y) (SUBMAP_rel : state κ φ → state κ φ → Prop) ∧
    simple_val_rel (fun x y => x = y) := by
  have hl {α : Type} (l k : List α) : LIST_REL Eq l k ↔ l = k := by
    induction l generalizing k <;> cases k <;> simp_all [LIST_REL]
  have ho : OPTREL (fun x y : v => x = y) = Eq := by
    funext x y; cases x <;> cases y <;> simp [OPTREL]
  refine ⟨?_,(hl xs xs).mpr rfl,?_,?_⟩
  · cases err1 <;> cases err2 <;> simp [semanticPrimitivesProps.exc_rel]
  · unfold simple_state_rel
    simp only [ho,hl]
    repeat' apply And.intro
    all_goals
      intros
      simp only [SUBMAP_rel] at *
      grind only
  · simp [simple_val_rel,hl,isClos]

/- HOL4: ∀op xs s1 s2 r.
    do_app op xs s1 = Rerr r ∧
    SUBMAP_rel s1 s2 ⇒
    do_app op xs s2 = Rerr r -/
theorem do_app_SUBMAP_Rerr : ∀ (op : closLang.op) (xs : List v) (s1 s2 : state κ φ) (r : error_result v),
    do_app op xs s1 = Rerr r ∧ SUBMAP_rel s1 s2 → do_app op xs s2 = Rerr r := by
  rintro op xs s t r ⟨h,hr⟩
  have hh := Aux.M9PartB.appTransport op xs s t
  have ht : Aux.M9PartB.withData s t = t := by
    obtain ⟨_,rfl,_⟩ := SUBMAP_rel_EX hr; rfl
  rw [ht,h] at hh
  cases r <;> exact hh

/- HOL4: ∀op xs s1 s2 r z1.
    do_app op xs s1 = Rval (r,z1) ∧
    SUBMAP_rel s1 s2 ⇒
    ∃z2.
    do_app op xs s2 = Rval (r,z2) ∧
    SUBMAP_rel z1 z2 -/
theorem do_app_SUBMAP_Rval : ∀ (op : closLang.op) (xs : List v) (s1 s2 : state κ φ) (r : v)
    (z1 : state κ φ),
    do_app op xs s1 = Rval (r, z1) ∧ SUBMAP_rel s1 s2 →
      ∃ z2, do_app op xs s2 = Rval (r, z2) ∧ SUBMAP_rel z1 z2 := by
  rintro op xs s t r u ⟨h,hr⟩
  have hh := Aux.M9PartB.appTransport op xs s t
  have ht : Aux.M9PartB.withData s t = t := by
    obtain ⟨_,rfl,_⟩ := SUBMAP_rel_EX hr; rfl
  rw [ht,h] at hh
  refine ⟨_,hh,?_⟩
  obtain ⟨hc,hm,hd,ho,hf⟩ := do_app_const h
  obtain ⟨c,e,_⟩ := SUBMAP_rel_EX hr
  subst t
  refine ⟨?_,?_⟩
  · simp only [Aux.M9PartB.withData,hc,hm,hd,ho,hf]
  · simp only [Aux.M9PartB.withData,hd,ho]
    exact hr.2

/- HOL4: SUBMAP_rel s1 s2 ⇒ s1.refs = s2.refs ∧ s1.clock = s2.clock -/
theorem SUBMAP_refs_clocks_eqs {s1 s2 : state κ φ} :
    SUBMAP_rel s1 s2 → s1.refs = s2.refs ∧ s1.clock = s2.clock := by
  intro h
  obtain ⟨_,rfl,_⟩ := SUBMAP_rel_EX h
  exact ⟨rfl,rfl⟩

/- HOL4: SUBMAP_rel s1 s2 ⇒ SUBMAP_rel (dec_clock 1 s1) (dec_clock 1 s2) -/
theorem SUBMAP_dec_clock {s1 s2 : state κ φ} :
    SUBMAP_rel s1 s2 → SUBMAP_rel (dec_clock 1 s1) (dec_clock 1 s2) := by
  intro h
  obtain ⟨c,he,_⟩ := SUBMAP_rel_EX h
  subst s2
  exact ⟨rfl,h.2⟩

/- HOL4: (∀p x y (z1:('c, 'ffi)closSem$state) r s1 s2 (z2:('c,'ffi)closSem$state).
    p = (x,y,z1) ∧
    closSem$evaluate (x,y,z1) = (r,s1) ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    SUBMAP_rel z1 z2
    ⇒
    ∃s2.
    closSem$evaluate (x,y,z2) = (r,s2) ∧
    SUBMAP_rel s1 s2) ∧
   (∀w x y (z1:('c, 'ffi)closSem$state) r s1 s2 (z2:('c,'ffi)closSem$state).
    evaluate_app w x y z1 = (r,s1) ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    SUBMAP_rel z1 z2
    ⇒
    ∃s2.
    evaluate_app w x y z2 = (r,s2) ∧
    SUBMAP_rel s1 s2)
   (the two outer s2 are unused and have type variables of their own) -/
theorem evaluate_code_SUBMAP {α β : Type} :
    (∀ (p : List exp × List v × state κ φ) (x : List exp) (y : List v) (z1 : state κ φ)
        (r : result (List v) v) (s1 : state κ φ) (_ : α) (z2 : state κ φ),
      p = (x, y, z1) ∧ closSem.evaluate (x, y, z1) = (r, s1) ∧ r ≠ Rerr (Rabort Rtype_error) ∧
      SUBMAP_rel z1 z2 →
        ∃ s2, closSem.evaluate (x, y, z2) = (r, s2) ∧ SUBMAP_rel s1 s2) ∧
    (∀ (w : Option Nat) (x : v) (y : List v) (z1 : state κ φ) (r : result (List v) v) (s1 : state κ φ)
        (_ : β) (z2 : state κ φ),
      evaluate_app w x y z1 = (r, s1) ∧ r ≠ Rerr (Rabort Rtype_error) ∧ SUBMAP_rel z1 z2 →
        ∃ s2, evaluate_app w x y z2 = (r, s2) ∧ SUBMAP_rel s1 s2) := by
  have hs := Aux.M9PartB.simEval (φ := φ) (SUBMAP_rel (κ := κ))
    (by intros; simp only [SUBMAP_rel] at *; grind only)
    (by intros; simp only [SUBMAP_rel] at *; grind only)
    (by intros; simp only [SUBMAP_rel] at *; grind only)
    (by intros; simp only [SUBMAP_rel,dec_clock] at *; grind only)
    (fun _ _ _ _ _ h e => find_code_SUBMAP_rel ⟨e,h⟩)
    (fun _ _ _ _ _ h e n => do_install_SUBMAP ⟨e,n,h⟩)
    do_app_SUBMAP_Rerr do_app_SUBMAP_Rval
  constructor
  · rintro _ x y s r u _ t ⟨rfl,e,n,h⟩
    have q := hs.1 (x,y,s) t h
    rw [e] at q
    exact ⟨(evaluate (x,y,t)).2,Prod.ext (q n).1 rfl,(q n).2⟩
  · rintro l x y s r u _ t ⟨e,n,h⟩
    have q := hs.2 l x y s t h
    rw [e] at q
    exact ⟨(evaluate_app l x y t).2,Prod.ext (q n).1 rfl,(q n).2⟩

/- HOL4: (obeys_max_app m (Var _ _) ⇔ T) ∧
  (obeys_max_app m (If _ e1 e2 e3) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2 ∧ obeys_max_app m e3) ∧
  (obeys_max_app m (Let _ es e) ⇔ EVERY (obeys_max_app m) es ∧ obeys_max_app m e) ∧
  (obeys_max_app m (Raise _ e) ⇔ obeys_max_app m e) ∧
  (obeys_max_app m (Handle _ e1 e2) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2) ∧
  (obeys_max_app m (Tick _ e) ⇔ obeys_max_app m e) ∧
  (obeys_max_app m (Call _ _ _ es) ⇔ EVERY (obeys_max_app m) es) ∧
  (obeys_max_app m (App _ _ e es) ⇔ LENGTH es ≤ m ∧ obeys_max_app m e ∧ EVERY (obeys_max_app m) es) ∧
  (obeys_max_app m (Fn _ _ _ _ e) ⇔ obeys_max_app m e) ∧
  (obeys_max_app m (Letrec _ _ _ es e) ⇔ EVERY (obeys_max_app m) (MAP SND es) ∧ obeys_max_app m e) ∧
  (obeys_max_app m (Op _ _ es) ⇔ EVERY (obeys_max_app m) es) -/
def obeys_max_app (m : Nat) : exp → Prop
  | .Var _ _ => True
  | .If _ e1 e2 e3 => obeys_max_app m e1 ∧ obeys_max_app m e2 ∧ obeys_max_app m e3
  | .Let _ es e => (∀ x ∈ es, obeys_max_app m x) ∧ obeys_max_app m e
  | .Raise _ e => obeys_max_app m e
  | .Handle _ e1 e2 => obeys_max_app m e1 ∧ obeys_max_app m e2
  | .Tick _ e => obeys_max_app m e
  | .Call _ _ _ es => ∀ x ∈ es, obeys_max_app m x
  | .App _ _ e es => LENGTH es ≤ m ∧ obeys_max_app m e ∧ ∀ x ∈ es, obeys_max_app m x
  | .Fn _ _ _ _ e => obeys_max_app m e
  | .Letrec _ _ _ es e => (∀ p ∈ es, obeys_max_app m p.2) ∧ obeys_max_app m e
  | .Op _ _ es => ∀ x ∈ es, obeys_max_app m x
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: (∀v1 v0 m. obeys_max_app m (Var v0 v1)) ∧
  (∀v2 m e3 e2 e1. obeys_max_app m (If v2 e1 e2 e3) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2 ∧ obeys_max_app m e3) ∧
  (∀v3 m es e. obeys_max_app m (Let v3 es e) ⇔ EVERY (obeys_max_app m) es ∧ obeys_max_app m e) ∧
  (∀v4 m e. obeys_max_app m (Raise v4 e) ⇔ obeys_max_app m e) ∧
  (∀v5 m e2 e1. obeys_max_app m (Handle v5 e1 e2) ⇔ obeys_max_app m e1 ∧ obeys_max_app m e2) ∧
  (∀v6 m e. obeys_max_app m (Tick v6 e) ⇔ obeys_max_app m e) ∧
  (∀v9 v8 v7 m es. obeys_max_app m (Call v7 v8 v9 es) ⇔ EVERY (obeys_max_app m) es) ∧
  (∀v11 v10 m es e. obeys_max_app m (App v10 v11 e es) ⇔ LENGTH es ≤ m ∧ obeys_max_app m e ∧ EVERY (obeys_max_app m) es) ∧
  (∀v15 v14 v13 v12 m e. obeys_max_app m (Fn v12 v13 v14 v15 e) ⇔ obeys_max_app m e) ∧
  (∀v18 v17 v16 m es e.
     obeys_max_app m (Letrec v16 v17 v18 es e) ⇔ EVERY (obeys_max_app m) (MAP SND es) ∧ obeys_max_app m e) ∧
  ∀v20 v19 m es. obeys_max_app m (Op v19 v20 es) ⇔ EVERY (obeys_max_app m) es -/
theorem obeys_max_app_def :
    (∀ (v1 : Nat) (v0 : tra) (m : Nat), obeys_max_app m (.Var v0 v1)) ∧
    (∀ (v2 : tra) (m : Nat) (e3 e2 e1 : exp),
      obeys_max_app m (.If v2 e1 e2 e3) ↔ obeys_max_app m e1 ∧ obeys_max_app m e2 ∧ obeys_max_app m e3) ∧
    (∀ (v3 : tra) (m : Nat) (es : List exp) (e : exp),
      obeys_max_app m (.Let v3 es e) ↔ EVERY (obeys_max_app m) es ∧ obeys_max_app m e) ∧
    (∀ (v4 : tra) (m : Nat) (e : exp), obeys_max_app m (.Raise v4 e) ↔ obeys_max_app m e) ∧
    (∀ (v5 : tra) (m : Nat) (e2 e1 : exp),
      obeys_max_app m (.Handle v5 e1 e2) ↔ obeys_max_app m e1 ∧ obeys_max_app m e2) ∧
    (∀ (v6 : tra) (m : Nat) (e : exp), obeys_max_app m (.Tick v6 e) ↔ obeys_max_app m e) ∧
    (∀ (v9 v8 : Nat) (v7 : tra) (m : Nat) (es : List exp),
      obeys_max_app m (.Call v7 v8 v9 es) ↔ EVERY (obeys_max_app m) es) ∧
    (∀ (v11 : Option Nat) (v10 : tra) (m : Nat) (es : List exp) (e : exp),
      obeys_max_app m (.App v10 v11 e es) ↔
        LENGTH es ≤ m ∧ obeys_max_app m e ∧ EVERY (obeys_max_app m) es) ∧
    (∀ (v15 : Nat) (v14 : Option (List Nat)) (v13 : Option Nat) (v12 : mlstring.mlstring) (m : Nat)
        (e : exp),
      obeys_max_app m (.Fn v12 v13 v14 v15 e) ↔ obeys_max_app m e) ∧
    (∀ (v18 : Option (List Nat)) (v17 : Option Nat) (v16 : List mlstring.mlstring) (m : Nat)
        (es : List (Nat × exp)) (e : exp),
      obeys_max_app m (.Letrec v16 v17 v18 es e) ↔
        EVERY (obeys_max_app m) (MAP Prod.snd es) ∧ obeys_max_app m e) ∧
    ∀ (v20 : closLang.op) (v19 : tra) (m : Nat) (es : List exp),
      obeys_max_app m (.Op v19 v20 es) ↔ EVERY (obeys_max_app m) es := by
  have he {α : Type} (P : α → Prop) (l : List α) : EVERY P l ↔ ∀ x ∈ l, P x := by
    induction l <;> simp_all [EVERY]
  simp [obeys_max_app,he,MAP]
  intros; exact forall_comm

/- HOL4: (no_Labels (Var _ _) ⇔ T) ∧
  (no_Labels (If _ e1 e2 e3) ⇔ no_Labels e1 ∧ no_Labels e2 ∧ no_Labels e3) ∧
  (no_Labels (Let _ es e) ⇔ EVERY no_Labels es ∧ no_Labels e) ∧
  (no_Labels (Raise _ e) ⇔ no_Labels e) ∧
  (no_Labels (Handle _ e1 e2) ⇔ no_Labels e1 ∧ no_Labels e2) ∧
  (no_Labels (Tick _ e) ⇔ no_Labels e) ∧
  (no_Labels (Call _ _ _ es) ⇔ EVERY no_Labels es) ∧
  (no_Labels (App _ _ e es) ⇔ no_Labels e ∧ EVERY no_Labels es) ∧
  (no_Labels (Fn _ _ _ _ e) ⇔ no_Labels e) ∧
  (no_Labels (Letrec _ _ _ es e) ⇔ EVERY no_Labels (MAP SND es) ∧ no_Labels e) ∧
  (no_Labels (Op _ op es) ⇔ (∀n. op ≠ Label n) ∧ EVERY no_Labels es) -/
def no_Labels : exp → Prop
  | .Var _ _ => True
  | .If _ e1 e2 e3 => no_Labels e1 ∧ no_Labels e2 ∧ no_Labels e3
  | .Let _ es e => (∀ x ∈ es, no_Labels x) ∧ no_Labels e
  | .Raise _ e => no_Labels e
  | .Handle _ e1 e2 => no_Labels e1 ∧ no_Labels e2
  | .Tick _ e => no_Labels e
  | .Call _ _ _ es => ∀ x ∈ es, no_Labels x
  | .App _ _ e es => no_Labels e ∧ ∀ x ∈ es, no_Labels x
  | .Fn _ _ _ _ e => no_Labels e
  | .Letrec _ _ _ es e => (∀ p ∈ es, no_Labels p.2) ∧ no_Labels e
  | .Op _ op es => (∀ n, op ≠ Label n) ∧ ∀ x ∈ es, no_Labels x
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: (∀v1 v0. no_Labels (Var v0 v1)) ∧
  (∀v2 e3 e2 e1. no_Labels (If v2 e1 e2 e3) ⇔ no_Labels e1 ∧ no_Labels e2 ∧ no_Labels e3) ∧
  (∀v3 es e. no_Labels (Let v3 es e) ⇔ EVERY no_Labels es ∧ no_Labels e) ∧
  (∀v4 e. no_Labels (Raise v4 e) ⇔ no_Labels e) ∧
  (∀v5 e2 e1. no_Labels (Handle v5 e1 e2) ⇔ no_Labels e1 ∧ no_Labels e2) ∧
  (∀v6 e. no_Labels (Tick v6 e) ⇔ no_Labels e) ∧ (∀v9 v8 v7 es. no_Labels (Call v7 v8 v9 es) ⇔ EVERY no_Labels es) ∧
  (∀v11 v10 es e. no_Labels (App v10 v11 e es) ⇔ no_Labels e ∧ EVERY no_Labels es) ∧
  (∀v15 v14 v13 v12 e. no_Labels (Fn v12 v13 v14 v15 e) ⇔ no_Labels e) ∧
  (∀v18 v17 v16 es e. no_Labels (Letrec v16 v17 v18 es e) ⇔ EVERY no_Labels (MAP SND es) ∧ no_Labels e) ∧
  ∀v19 op es. no_Labels (Op v19 op es) ⇔ (∀n. op ≠ Label n) ∧ EVERY no_Labels es -/
theorem no_Labels_def :
    (∀ (v1 : Nat) (v0 : tra), no_Labels (.Var v0 v1)) ∧
    (∀ (v2 : tra) (e3 e2 e1 : exp),
      no_Labels (.If v2 e1 e2 e3) ↔ no_Labels e1 ∧ no_Labels e2 ∧ no_Labels e3) ∧
    (∀ (v3 : tra) (es : List exp) (e : exp),
      no_Labels (.Let v3 es e) ↔ EVERY no_Labels es ∧ no_Labels e) ∧
    (∀ (v4 : tra) (e : exp), no_Labels (.Raise v4 e) ↔ no_Labels e) ∧
    (∀ (v5 : tra) (e2 e1 : exp), no_Labels (.Handle v5 e1 e2) ↔ no_Labels e1 ∧ no_Labels e2) ∧
    (∀ (v6 : tra) (e : exp), no_Labels (.Tick v6 e) ↔ no_Labels e) ∧
    (∀ (v9 v8 : Nat) (v7 : tra) (es : List exp),
      no_Labels (.Call v7 v8 v9 es) ↔ EVERY no_Labels es) ∧
    (∀ (v11 : Option Nat) (v10 : tra) (es : List exp) (e : exp),
      no_Labels (.App v10 v11 e es) ↔ no_Labels e ∧ EVERY no_Labels es) ∧
    (∀ (v15 : Nat) (v14 : Option (List Nat)) (v13 : Option Nat) (v12 : mlstring.mlstring) (e : exp),
      no_Labels (.Fn v12 v13 v14 v15 e) ↔ no_Labels e) ∧
    (∀ (v18 : Option (List Nat)) (v17 : Option Nat) (v16 : List mlstring.mlstring)
        (es : List (Nat × exp)) (e : exp),
      no_Labels (.Letrec v16 v17 v18 es e) ↔ EVERY no_Labels (MAP Prod.snd es) ∧ no_Labels e) ∧
    ∀ (v19 : tra) (op : closLang.op) (es : List exp),
      no_Labels (.Op v19 op es) ↔ (∀ n, op ≠ Label n) ∧ EVERY no_Labels es := by
  have he {α : Type} (P : α → Prop) (l : List α) : EVERY P l ↔ ∀ x ∈ l, P x := by
    induction l <;> simp_all [EVERY]
  simp [no_Labels,he,MAP]
  intros; exact forall_comm

/- HOL4: (app_call_dests opt [] = {}) /\
  (app_call_dests opt (x::y::xs) =
     let c1 = app_call_dests opt [x] in
     let c2 = app_call_dests opt (y::xs) in
       c1 ∪ c2) /\
  (app_call_dests opt [Var _ v] = {}) /\
  (app_call_dests opt [If _ x1 x2 x3] =
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt [x2] in
     let c3 = app_call_dests opt [x3] in
       c1 ∪ c2 ∪ c3) /\
  (app_call_dests opt [Let _ xs x2] =
     let c1 = app_call_dests opt xs in
     let c2 = app_call_dests opt [x2] in
       c1 ∪ c2) /\
  (app_call_dests opt [Raise _ x1] =
     app_call_dests opt [x1]) /\
  (app_call_dests opt [Tick _ x1] =
     app_call_dests opt [x1]) /\
  (app_call_dests opt [Op _ op xs] =
     app_call_dests opt xs) /\
  (app_call_dests opt [App _ loc_opt x1 xs] =
     let ll = if opt = SOME T then {} else
                case loc_opt of SOME n => {n} | _ => {} in
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt xs in
         ll ∪ c1 ∪ c2) /\
  (app_call_dests opt [Fn _ loc_opt vs num_args x1] =
     let c1 = app_call_dests opt [x1] in c1) /\
  (app_call_dests opt [Letrec _ loc_opt vs fns x1] =
     let c1 = app_call_dests opt (MAP SND fns) in
     let c2 = app_call_dests opt [x1] in
     c1 ∪ c2) /\
  (app_call_dests opt [Handle _ x1 x2] =
     let c1 = app_call_dests opt [x1] in
     let c2 = app_call_dests opt [x2] in
       c1 ∪ c2) /\
  (app_call_dests opt [Call _ ticks dest xs] =
     if opt = SOME F then app_call_dests opt xs else
       dest INSERT app_call_dests opt xs) -/
def app_call_dests (opt : Option Prop) : List exp → set Nat
  | [] => EMPTY
  | x :: y :: xs => UNION (app_call_dests opt [x]) (app_call_dests opt (y :: xs))
  | [.Var _ _] => EMPTY
  | [.If _ x1 x2 x3] =>
      UNION (UNION (app_call_dests opt [x1]) (app_call_dests opt [x2])) (app_call_dests opt [x3])
  | [.Let _ xs x2] => UNION (app_call_dests opt xs) (app_call_dests opt [x2])
  | [.Raise _ x1] => app_call_dests opt [x1]
  | [.Tick _ x1] => app_call_dests opt [x1]
  | [.Op _ _ xs] => app_call_dests opt xs
  | [.App _ loc_opt x1 xs] =>
      let ll : set Nat := if opt = some True then EMPTY else
        match loc_opt with
        | some n => INSERT n EMPTY
        | none => EMPTY
      UNION (UNION ll (app_call_dests opt [x1])) (app_call_dests opt xs)
  | [.Fn _ _ _ _ x1] => app_call_dests opt [x1]
  | [.Letrec _ _ _ fns x1] => UNION (app_call_dests opt (MAP Prod.snd fns)) (app_call_dests opt [x1])
  | [.Handle _ x1 x2] => UNION (app_call_dests opt [x1]) (app_call_dests opt [x2])
  | [.Call _ _ dest xs] =>
      if opt = some False then app_call_dests opt xs else INSERT dest (app_call_dests opt xs)
termination_by xs => sizeOf xs
decreasing_by clos_decr

/- HOL4: (∀opt. app_call_dests opt [] = ∅) ∧
  (∀y xs x opt.
     app_call_dests opt (x::y::xs) = (let c1 = app_call_dests opt [x]; c2 = app_call_dests opt (y::xs) in c1 ∪ c2)) ∧
  (∀v0 v opt. app_call_dests opt [Var v0 v] = ∅) ∧
  (∀x3 x2 x1 v1 opt.
     app_call_dests opt [If v1 x1 x2 x3] =
     (let c1 = app_call_dests opt [x1]; c2 = app_call_dests opt [x2]; c3 = app_call_dests opt [x3] in c1 ∪ c2 ∪ c3)) ∧
  (∀xs x2 v2 opt.
     app_call_dests opt [Let v2 xs x2] = (let c1 = app_call_dests opt xs; c2 = app_call_dests opt [x2] in c1 ∪ c2)) ∧
  (∀x1 v3 opt. app_call_dests opt [Raise v3 x1] = app_call_dests opt [x1]) ∧
  (∀x1 v4 opt. app_call_dests opt [Tick v4 x1] = app_call_dests opt [x1]) ∧
  (∀xs v5 opt op. app_call_dests opt [Op v5 op xs] = app_call_dests opt xs) ∧
  (∀xs x1 v6 opt loc_opt.
     app_call_dests opt [App v6 loc_opt x1 xs] =
     (let
        ll = if opt = SOME T then ∅ else case loc_opt of NONE => ∅ | SOME n => {n};
        c1 = app_call_dests opt [x1];
        c2 = app_call_dests opt xs
      in
        ll ∪ c1 ∪ c2)) ∧
  (∀x1 vs v7 opt num_args loc_opt.
     app_call_dests opt [Fn v7 loc_opt vs num_args x1] = (let c1 = app_call_dests opt [x1] in c1)) ∧
  (∀x1 vs v8 opt loc_opt fns.
     app_call_dests opt [Letrec v8 loc_opt vs fns x1] =
     (let c1 = app_call_dests opt (MAP SND fns); c2 = app_call_dests opt [x1] in c1 ∪ c2)) ∧
  (∀x2 x1 v9 opt.
     app_call_dests opt [Handle v9 x1 x2] = (let c1 = app_call_dests opt [x1]; c2 = app_call_dests opt [x2] in c1 ∪ c2)) ∧
  ∀xs v10 ticks opt dest.
    app_call_dests opt [Call v10 ticks dest xs] =
    if opt = SOME F then app_call_dests opt xs else dest INSERT app_call_dests opt xs -/
theorem app_call_dests_def :
    (∀ (opt : Option Prop), app_call_dests opt [] = EMPTY) ∧
    (∀ (y : exp) (xs : List exp) (x : exp) (opt : Option Prop),
      app_call_dests opt (x :: y :: xs) =
        (let c1 := app_call_dests opt [x]
         let c2 := app_call_dests opt (y :: xs)
         UNION c1 c2)) ∧
    (∀ (v0 : tra) (n : Nat) (opt : Option Prop), app_call_dests opt [.Var v0 n] = EMPTY) ∧
    (∀ (x3 x2 x1 : exp) (v1 : tra) (opt : Option Prop),
      app_call_dests opt [.If v1 x1 x2 x3] =
        (let c1 := app_call_dests opt [x1]
         let c2 := app_call_dests opt [x2]
         let c3 := app_call_dests opt [x3]
         UNION (UNION c1 c2) c3)) ∧
    (∀ (xs : List exp) (x2 : exp) (v2 : tra) (opt : Option Prop),
      app_call_dests opt [.Let v2 xs x2] =
        (let c1 := app_call_dests opt xs
         let c2 := app_call_dests opt [x2]
         UNION c1 c2)) ∧
    (∀ (x1 : exp) (v3 : tra) (opt : Option Prop),
      app_call_dests opt [.Raise v3 x1] = app_call_dests opt [x1]) ∧
    (∀ (x1 : exp) (v4 : tra) (opt : Option Prop),
      app_call_dests opt [.Tick v4 x1] = app_call_dests opt [x1]) ∧
    (∀ (xs : List exp) (v5 : tra) (opt : Option Prop) (op : closLang.op),
      app_call_dests opt [.Op v5 op xs] = app_call_dests opt xs) ∧
    (∀ (xs : List exp) (x1 : exp) (v6 : tra) (opt : Option Prop) (loc_opt : Option Nat),
      app_call_dests opt [.App v6 loc_opt x1 xs] =
        (let ll : set Nat := if opt = some True then EMPTY else
           match loc_opt with
           | none => EMPTY
           | some n => INSERT n EMPTY
         let c1 := app_call_dests opt [x1]
         let c2 := app_call_dests opt xs
         UNION (UNION ll c1) c2)) ∧
    (∀ (x1 : exp) (vs : Option (List Nat)) (v7 : mlstring.mlstring) (opt : Option Prop)
        (num_args : Nat) (loc_opt : Option Nat),
      app_call_dests opt [.Fn v7 loc_opt vs num_args x1] =
        (let c1 := app_call_dests opt [x1]
         c1)) ∧
    (∀ (x1 : exp) (vs : Option (List Nat)) (v8 : List mlstring.mlstring) (opt : Option Prop)
        (loc_opt : Option Nat) (fns : List (Nat × exp)),
      app_call_dests opt [.Letrec v8 loc_opt vs fns x1] =
        (let c1 := app_call_dests opt (MAP Prod.snd fns)
         let c2 := app_call_dests opt [x1]
         UNION c1 c2)) ∧
    (∀ (x2 x1 : exp) (v9 : tra) (opt : Option Prop),
      app_call_dests opt [.Handle v9 x1 x2] =
        (let c1 := app_call_dests opt [x1]
         let c2 := app_call_dests opt [x2]
         UNION c1 c2)) ∧
    ∀ (xs : List exp) (v10 : tra) (ticks : Nat) (opt : Option Prop) (dest : Nat),
      app_call_dests opt [.Call v10 ticks dest xs] =
        if opt = some False then app_call_dests opt xs else INSERT dest (app_call_dests opt xs) := by
  simp [app_call_dests]
  intro xs x t o l; cases l <;> rw [app_call_dests]

/- HOL4: Overload call_dests = ``app_call_dests (SOME T)`` -/
abbrev call_dests := app_call_dests (some True)
/- HOL4: Overload app_dests = ``app_call_dests (SOME F)`` -/
abbrev app_dests := app_call_dests (some False)
/- HOL4: Overload any_dests = ``app_call_dests NONE`` -/
abbrev any_dests := app_call_dests none

/- HOL4: ∀y x. app_call_dests opt (x::y) =
         app_call_dests opt [x] ∪ app_call_dests opt y -/
theorem app_call_dests_cons {opt : Option Prop} : ∀ (y : List exp) (x : exp),
    app_call_dests opt (x :: y) = UNION (app_call_dests opt [x]) (app_call_dests opt y) := by
  intro y x
  cases y with
  | nil => funext n; simp [UNION,app_call_dests,EMPTY]
  | cons => rw [app_call_dests]

/- HOL4: ∀y x. any_dests (x::y) = any_dests [x] ∪ any_dests y -/
theorem any_dest_cons : ∀ (y : List exp) (x : exp),
    any_dests (x :: y) = UNION (any_dests [x]) (any_dests y) := by
  exact app_call_dests_cons

/- HOL4: ∀y x. call_dests (x::y) = call_dests [x] ∪ call_dests y -/
theorem call_dest_cons : ∀ (y : List exp) (x : exp),
    call_dests (x :: y) = UNION (call_dests [x]) (call_dests y) := by
  exact app_call_dests_cons

/- HOL4: ∀y x. app_dests (x::y) = app_dests [x] ∪ app_dests y -/
theorem app_dest_cons : ∀ (y : List exp) (x : exp),
    app_dests (x :: y) = UNION (app_dests [x]) (app_dests y) := by
  exact app_call_dests_cons

/- HOL4: ∀l1 l2. app_call_dests opt (l1 ++ l2) =
           app_call_dests opt l1 ∪ app_call_dests opt l2 -/
theorem app_call_dests_append {opt : Option Prop} : ∀ (l1 l2 : List exp),
    app_call_dests opt (l1 ++ l2) = UNION (app_call_dests opt l1) (app_call_dests opt l2) := by
  intro l1 l2
  induction l1 with
  | nil => funext n; simp [app_call_dests,EMPTY,UNION]
  | cons x l ih =>
    rw [List.cons_append,app_call_dests_cons,app_call_dests_cons l,ih]
    funext n
    simp [UNION,or_assoc]

/- HOL4: ∀l1 l2. any_dests (l1 ++ l2) = any_dests l1 ∪ any_dests l2 -/
theorem any_dest_append : ∀ (l1 l2 : List exp),
    any_dests (l1 ++ l2) = UNION (any_dests l1) (any_dests l2) := by
  exact app_call_dests_append

/- HOL4: ∀l1 l2. call_dests (l1 ++ l2) = call_dests l1 ∪ call_dests l2 -/
theorem call_dest_append : ∀ (l1 l2 : List exp),
    call_dests (l1 ++ l2) = UNION (call_dests l1) (call_dests l2) := by
  exact app_call_dests_append

/- HOL4: ∀l1 l2. app_dests (l1 ++ l2) = app_dests l1 ∪ app_dests l2 -/
theorem app_dest_append : ∀ (l1 l2 : List exp),
    app_dests (l1 ++ l2) = UNION (app_dests l1) (app_dests l2) := by
  exact app_call_dests_append

/- HOL4: ∀ls. app_call_dests opt (MAP f ls) =
        BIGUNION (set (MAP (λx. app_call_dests opt [f x]) ls)) -/
theorem app_call_dests_map {α : Type} {opt : Option Prop} {f : α → exp} : ∀ (ls : List α),
    app_call_dests opt (MAP f ls) =
      BIGUNION (LIST_TO_SET (MAP (fun x => app_call_dests opt [f x]) ls)) := by
  intro ls
  induction ls with
  | nil => funext x; simp [app_call_dests,EMPTY,MAP,BIGUNION,LIST_TO_SET]
  | cons a l ih =>
    rw [show MAP f (a::l) = f a :: MAP f l from rfl,app_call_dests_cons,ih]
    funext x
    simp only [UNION,BIGUNION,LIST_TO_SET,MAP,List.map_cons,List.mem_cons,or_and_right,exists_or]
    simp

/- HOL4: !xs. any_dests xs = call_dests xs UNION app_dests xs -/
theorem any_dests_call_dests_app_dests : ∀ (xs : List exp),
    any_dests xs = UNION (call_dests xs) (app_dests xs) := by
  intro xs
  induction xs using app_call_dests.induct none
  all_goals
    try simp only [any_dests,call_dests,app_dests,List.attach_map_val] at *
    funext n
    simp [app_call_dests,UNION,INSERT,EMPTY, *]
  all_goals try grind only
  all_goals
    rename_i a l e xs ih1 ih2
    cases l <;> simp [app_call_dests,UNION,EMPTY,INSERT, *] <;> grind only

/- HOL4: (get_code_labels (Var _ _) = {}) ∧
  (get_code_labels (If _ e1 e2 e3) =
    get_code_labels e1 ∪
    get_code_labels e2 ∪
    get_code_labels e3) ∧
  (get_code_labels (Let _ es e) =
    BIGUNION (set (MAP get_code_labels es)) ∪
    get_code_labels e) ∧
  (get_code_labels (Raise _ e) = get_code_labels e) ∧
  (get_code_labels (Handle _ e1 e2) =
    get_code_labels e1 ∪
    get_code_labels e2) ∧
  (get_code_labels (Tick _ e) = get_code_labels e) ∧
  (get_code_labels (Call _ _ l es) =
    {l} ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (App _ l e es) =
    (case l of NONE => {} | SOME n => {n}) ∪
    get_code_labels e ∪
    BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (Fn _ l _ _ e) =
   (case l of NONE => {} | SOME n => {n}) ∪
   get_code_labels e) ∧
  (get_code_labels (Letrec _ l _ es e) =
   (case l of NONE => {} | SOME n =>
     IMAGE (λk. n + 2 * k) (count (LENGTH es))) ∪
    get_code_labels e ∪
    BIGUNION (set (MAP get_code_labels (MAP SND es)))) ∧
  (get_code_labels (Op _ op es) =
    BIGUNION (set (MAP get_code_labels es)) ∪
    closLang$assign_get_code_label op) -/
def get_code_labels : exp → set Nat
  | .Var _ _ => EMPTY
  | .If _ e1 e2 e3 => UNION (UNION (get_code_labels e1) (get_code_labels e2)) (get_code_labels e3)
  | .Let _ es e =>
      UNION (BIGUNION (LIST_TO_SET (es.map fun x => get_code_labels x))) (get_code_labels e)
  | .Raise _ e => get_code_labels e
  | .Handle _ e1 e2 => UNION (get_code_labels e1) (get_code_labels e2)
  | .Tick _ e => get_code_labels e
  | .Call _ _ l es =>
      UNION (INSERT l EMPTY) (BIGUNION (LIST_TO_SET (es.map fun x => get_code_labels x)))
  | .App _ l e es =>
      UNION (UNION (match l with | none => EMPTY | some n => INSERT n EMPTY) (get_code_labels e))
        (BIGUNION (LIST_TO_SET (es.map fun x => get_code_labels x)))
  | .Fn _ l _ _ e =>
      UNION (match l with | none => EMPTY | some n => INSERT n EMPTY) (get_code_labels e)
  | .Letrec _ l _ es e =>
      UNION (UNION (match l with
          | none => EMPTY
          | some n => IMAGE (fun k => n + 2 * k) (count (LENGTH es))) (get_code_labels e))
        (BIGUNION (LIST_TO_SET (es.map fun p => get_code_labels p.2)))
  | .Op _ op es =>
      UNION (BIGUNION (LIST_TO_SET (es.map fun x => get_code_labels x))) (assign_get_code_label op)
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: (∀v1 v0. get_code_labels (Var v0 v1) = ∅) ∧
  (∀v2 e3 e2 e1. get_code_labels (If v2 e1 e2 e3) = get_code_labels e1 ∪ get_code_labels e2 ∪ get_code_labels e3) ∧
  (∀v3 es e. get_code_labels (Let v3 es e) = BIGUNION (set (MAP get_code_labels es)) ∪ get_code_labels e) ∧
  (∀v4 e. get_code_labels (Raise v4 e) = get_code_labels e) ∧
  (∀v5 e2 e1. get_code_labels (Handle v5 e1 e2) = get_code_labels e1 ∪ get_code_labels e2) ∧
  (∀v6 e. get_code_labels (Tick v6 e) = get_code_labels e) ∧
  (∀v8 v7 l es. get_code_labels (Call v7 v8 l es) = {l} ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (∀v9 l es e.
     get_code_labels (App v9 l e es) =
     (case l of NONE => ∅ | SOME n => {n}) ∪ get_code_labels e ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (∀v12 v11 v10 l e. get_code_labels (Fn v10 l v11 v12 e) = (case l of NONE => ∅ | SOME n => {n}) ∪ get_code_labels e) ∧
  (∀v14 v13 l es e.
     get_code_labels (Letrec v13 l v14 es e) =
     (case l of NONE => ∅ | SOME n => IMAGE (λk. n + 2 * k) (count (LENGTH es))) ∪ get_code_labels e ∪
     BIGUNION (set (MAP (get_code_labels ∘ SND) es))) ∧
  ∀v15 op es. get_code_labels (Op v15 op es) = BIGUNION (set (MAP get_code_labels es)) ∪ assign_get_code_label op -/
theorem get_code_labels_def :
    (∀ (v1 : Nat) (v0 : tra), get_code_labels (.Var v0 v1) = EMPTY) ∧
    (∀ (v2 : tra) (e3 e2 e1 : exp),
      get_code_labels (.If v2 e1 e2 e3) =
        UNION (UNION (get_code_labels e1) (get_code_labels e2)) (get_code_labels e3)) ∧
    (∀ (v3 : tra) (es : List exp) (e : exp),
      get_code_labels (.Let v3 es e) =
        UNION (BIGUNION (LIST_TO_SET (MAP get_code_labels es))) (get_code_labels e)) ∧
    (∀ (v4 : tra) (e : exp), get_code_labels (.Raise v4 e) = get_code_labels e) ∧
    (∀ (v5 : tra) (e2 e1 : exp),
      get_code_labels (.Handle v5 e1 e2) = UNION (get_code_labels e1) (get_code_labels e2)) ∧
    (∀ (v6 : tra) (e : exp), get_code_labels (.Tick v6 e) = get_code_labels e) ∧
    (∀ (v8 : Nat) (v7 : tra) (l : Nat) (es : List exp),
      get_code_labels (.Call v7 v8 l es) =
        UNION (INSERT l EMPTY) (BIGUNION (LIST_TO_SET (MAP get_code_labels es)))) ∧
    (∀ (v9 : tra) (l : Option Nat) (es : List exp) (e : exp),
      get_code_labels (.App v9 l e es) =
        UNION (UNION (match l with | none => EMPTY | some n => INSERT n EMPTY) (get_code_labels e))
          (BIGUNION (LIST_TO_SET (MAP get_code_labels es)))) ∧
    (∀ (v12 : Nat) (v11 : Option (List Nat)) (v10 : mlstring.mlstring) (l : Option Nat) (e : exp),
      get_code_labels (.Fn v10 l v11 v12 e) =
        UNION (match l with | none => EMPTY | some n => INSERT n EMPTY) (get_code_labels e)) ∧
    (∀ (v14 : Option (List Nat)) (v13 : List mlstring.mlstring) (l : Option Nat)
        (es : List (Nat × exp)) (e : exp),
      get_code_labels (.Letrec v13 l v14 es e) =
        UNION (UNION (match l with
            | none => EMPTY
            | some n => IMAGE (fun k => n + 2 * k) (count (LENGTH es))) (get_code_labels e))
          (BIGUNION (LIST_TO_SET (MAP (get_code_labels ∘ Prod.snd) es)))) ∧
    ∀ (v15 : tra) (op : closLang.op) (es : List exp),
      get_code_labels (.Op v15 op es) =
        UNION (BIGUNION (LIST_TO_SET (MAP get_code_labels es))) (assign_get_code_label op) := by
  simp [get_code_labels,MAP,Function.comp_def]
  refine ⟨?_,?_,?_⟩
  · intro t l; cases l <;> intros <;> rw [get_code_labels]
  · intro n vs t l; cases l <;> intros <;> rw [get_code_labels]
  · intro vs t l; cases l <;> intros <;> rw [get_code_labels]

/- HOL4: ∀xs. EVERY no_Labels xs ∧ every_Fn_SOME xs ⇒
        BIGUNION (set (MAP get_code_labels xs)) =
        set (code_locs xs) ∪ any_dests xs -/
theorem get_code_labels_code_locs : ∀ (xs : List exp),
    EVERY no_Labels xs ∧ every_Fn_SOME xs →
      BIGUNION (LIST_TO_SET (MAP get_code_labels xs)) =
        UNION (LIST_TO_SET (code_locs xs)) (any_dests xs) := by
  have he (l : List exp) : EVERY no_Labels l ↔ ∀ x ∈ l, no_Labels x := by
    induction l <;> simp_all [EVERY]
  have hg (n k x : Nat) :
      x ∈ GENLIST (fun i => n + 2*i) k ↔ IMAGE (fun i => n+2*i) (count k) x := by
    have sn (y : Nat) (l : List Nat) : SNOC y l = l ++ [y] := by induction l <;> simp_all [SNOC]
    induction k with
    | zero => simp [GENLIST,IMAGE,count]
    | succ k ih =>
      rw [GENLIST,sn,List.mem_append]
      simp only [IMAGE,count] at ih
      simp only [IMAGE,count,List.mem_singleton]
      constructor
      · rintro (hm|eq)
        · obtain ⟨i,e,hi⟩ := ih.mp hm
          exact ⟨i,e,by omega⟩
        · exact ⟨k,eq,by omega⟩
      · rintro ⟨i,e,hi⟩
        by_cases hi' : i = k
        · exact Or.inr (hi' ▸ e)
        · exact Or.inl (ih.mpr ⟨i,e,by omega⟩)
  have hc (op : closLang.op) (h : ∀ n, op ≠ Label n) : assign_get_code_label op = EMPTY := by
    cases op <;> simp [assign_get_code_label] <;> grind
  intro xs h
  funext x
  revert h
  induction xs using code_locs.induct
  all_goals
    intro h
    try simp only [List.attach_map_val] at *
    simp only [EVERY,no_Labels,every_Fn_SOME] at h
    try simp only [← he] at h
    simp only [EVERY, MAP,List.map_nil,List.map_cons,any_dests,app_call_dests,code_locs,get_code_labels,
      BIGUNION,LIST_TO_SET,UNION,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_and_right,exists_or,exists_eq_left,false_and,or_false,EMPTY,INSERT] at *
    try grind only
  case case8 =>
    rename_i op es ih
    rw [hc op h.1.1.1]
    simp only [EMPTY,or_false]
    exact ih ⟨h.1.1.2,h.2⟩
  case case9 =>
    rename_i l a xs ih ih'
    specialize ih ⟨h.1.1.2,h.2.2⟩
    specialize ih' ⟨⟨h.1.1.1,trivial⟩,h.2.1⟩
    cases l <;> simp [get_code_labels,app_call_dests,UNION,EMPTY,INSERT,BIGUNION,LIST_TO_SET] at * <;> grind only
  case case10 =>
    rename_i l _ _ e ih
    cases l <;> simp [IS_SOME,get_code_labels,code_locs,UNION,EMPTY,INSERT] at * <;> grind only
  case case11 =>
    rename_i l _ fns e ih ih'
    have hh : EVERY no_Labels (MAP Prod.snd fns) := by
      rw [he]
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact h.1.1.1 p hp
    specialize ih ⟨hh,h.2.2.1⟩
    specialize ih' ⟨⟨h.1.1.2,trivial⟩,h.2.2.2⟩
    cases l <;> simp [IS_SOME,get_code_labels,code_locs,UNION,BIGUNION,LIST_TO_SET,MAP,hg] at * <;> grind only
  case case13 =>
    rename_i ih
    specialize ih ⟨h.1.1,h.2⟩
    simp [INSERT] at *
    grind only

/- HOL4: (initial_state ffi max_app f co cc pe k).clock = k /\
  ((initial_state ffi max_app f co cc pe k' with clock := k) =
   initial_state ffi max_app f co cc pe k) -/
theorem initial_state_clock {io : ffi_state φ} {max_app : Nat} {f : fmap Nat (Nat × exp × metadata)}
    {co : clos_co κ} {cc : clos_cc κ} {pe : Nat → Nat → Prop} {k k' : Nat} :
    (closSem.initial_state io max_app f co cc pe k).clock = k ∧
    { closSem.initial_state io max_app f co cc pe k' with clock := k } =
      closSem.initial_state io max_app f co cc pe k := by
  exact ⟨rfl,rfl⟩

end closProps
