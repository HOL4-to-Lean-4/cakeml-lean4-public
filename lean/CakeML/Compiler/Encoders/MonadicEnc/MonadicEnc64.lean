import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc
import CakeML.Translator.Monadic.MonadBase.MlMonadBase

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace monadic_enc64
open HOL
open asm (Inst Skip asm inst)
open backend_common (metadata)
open labLang (Asm LabAsm Label Section asm_or_shmem asm_with_lab line sec)
open lab_to_target (compile_shmem lab_inst)
open ml_monadBase (M_success Marray_length Marray_sub Marray_update exc run st_ex_bind st_ex_ignore_bind st_ex_return)
open monadic_enc (hash_asm)

structure enc_state_64 where
  hash_tab_64 : List (List (asm × List (word (Fin 8))))
  deriving Inhabited

inductive state_exn_64 where
  | Fail (_ : List char)
  | Subscript
  deriving Inhabited

/- HOL4: get_hash_tab_64 = (λstate. (M_success state.hash_tab_64,state)) -/
def get_hash_tab_64 {γ : Type} : enc_state_64 → exc (List (List (asm × List (word (Fin 8))))) γ × enc_state_64 :=
  fun state => (M_success (enc_state_64.hash_tab_64 state), state)

/- HOL4: hash_tab_64_length = Marray_length (λstate. state.hash_tab_64) -/
def hash_tab_64_length {γ : Type} : enc_state_64 → exc Nat γ × enc_state_64 :=
  Marray_length fun state => enc_state_64.hash_tab_64 state

/- HOL4: hash_tab_64_sub = Marray_sub (λstate. state.hash_tab_64) Subscript -/
def hash_tab_64_sub : Nat → enc_state_64 → exc (List (asm × List (word (Fin 8)))) state_exn_64 × enc_state_64 :=
  Marray_sub (fun state => enc_state_64.hash_tab_64 state) state_exn_64.Subscript

/- HOL4: ∀x. set_hash_tab_64 x = (λstate. (M_success (),state with hash_tab_64 := x)) -/
def set_hash_tab_64 {γ : Type} (x : List (List (asm × List (word (Fin 8))))) : enc_state_64 → exc Unit γ × enc_state_64 :=
  fun state => (M_success PUnit.unit, { hash_tab_64 := K x (enc_state_64.hash_tab_64 state) })

/- HOL4: update_hash_tab_64 = Marray_update (λstate. state.hash_tab_64) (λx state. state with hash_tab_64 := x) Subscript -/
def update_hash_tab_64 : Nat → List (asm × List (word (Fin 8))) → enc_state_64 → exc Unit state_exn_64 × enc_state_64 :=
  Marray_update (fun state => enc_state_64.hash_tab_64 state)
    (fun x state => { hash_tab_64 := K x (enc_state_64.hash_tab_64 state) }) state_exn_64.Subscript

/- HOL4: ∀enc n a.
    lookup_ins_table_64 enc n a =
    (let
       v = hash_asm n a MOD n
     in
       do
         ls <- hash_tab_64_sub v;
         case ALOOKUP ls a of
           NONE => do encode <- st_ex_return (enc a); update_hash_tab_64 v ((a,encode)::ls); st_ex_return encode od
         | SOME res => st_ex_return res
       od) -/
def lookup_ins_table_64 (enc : asm → List (word (Fin 8))) (n : Nat) (a : asm) : enc_state_64 → exc (List (word (Fin 8))) state_exn_64 × enc_state_64 :=
  let v := hash_asm n a % n;
  st_ex_bind (hash_tab_64_sub v) fun ls =>
    match ALOOKUP ls a with
    | none =>
      st_ex_bind (st_ex_return (enc a)) fun encode =>
        st_ex_ignore_bind (update_hash_tab_64 v ((a, encode) :: ls)) (st_ex_return encode)
    | some res => st_ex_return res

/- HOL4: (∀enc skip_len n n1 n2 n3. enc_line_hash_64 enc skip_len n (Label n1 n2 n3) = st_ex_return (Label n1 n2 skip_len)) ∧
  (∀enc skip_len n a v0 v1.
     enc_line_hash_64 enc skip_len n (Asm a v0 v1) =
     do bs <- lookup_ins_table_64 enc n (compile_shmem a); st_ex_return (Asm a bs (LENGTH bs)) od) ∧
  ∀enc skip_len n l v2 v3 v4.
    enc_line_hash_64 enc skip_len n (LabAsm l v2 v3 v4) =
    do bs <- lookup_ins_table_64 enc n (lab_inst 0 l); st_ex_return (LabAsm l 0 bs (LENGTH bs)) od -/
def enc_line_hash_64 : (asm → List (word (Fin 8))) → Nat → Nat → line → enc_state_64 → exc line state_exn_64 × enc_state_64
  | enc, skip_len, n, Label n1 n2 n3 => st_ex_return (Label n1 n2 skip_len)
  | enc, skip_len, n, Asm a v0 v1 =>
    st_ex_bind (lookup_ins_table_64 enc n (compile_shmem a)) fun bs => st_ex_return (Asm a bs (LENGTH bs))
  | enc, skip_len, n, LabAsm l v2 v3 v4 =>
    st_ex_bind (lookup_ins_table_64 enc n (lab_inst (int_of_num 0) l)) fun bs =>
      st_ex_return (LabAsm l (int_of_num 0) bs (LENGTH bs))

/- HOL4: (∀enc skip_len n. enc_line_hash_64_ls enc skip_len n [] = st_ex_return []) ∧
  ∀enc skip_len n x xs.
    enc_line_hash_64_ls enc skip_len n (x::xs) =
    do fx <- enc_line_hash_64 enc skip_len n x; fxs <- enc_line_hash_64_ls enc skip_len n xs; st_ex_return (fx::fxs) od -/
def enc_line_hash_64_ls : (asm → List (word (Fin 8))) → Nat → Nat → List line → enc_state_64 → exc (List line) state_exn_64 × enc_state_64
  | enc, skip_len, n, [] => st_ex_return []
  | enc, skip_len, n, x :: xs =>
    st_ex_bind (enc_line_hash_64 enc skip_len n x) fun fx =>
      st_ex_bind (enc_line_hash_64_ls enc skip_len n xs) fun fxs => st_ex_return (fx :: fxs)

/- HOL4: (∀enc skip_len n. enc_sec_hash_64_ls enc skip_len n [] = st_ex_return []) ∧
  ∀enc skip_len n x xs.
    enc_sec_hash_64_ls enc skip_len n (x::xs) =
    case x of
      Section k ys md =>
        do
          ls <- enc_line_hash_64_ls enc skip_len n ys;
          rest <- enc_sec_hash_64_ls enc skip_len n xs;
          st_ex_return (Section k ls md::rest)
        od -/
def enc_sec_hash_64_ls : (asm → List (word (Fin 8))) → Nat → Nat → List sec → enc_state_64 → exc (List sec) state_exn_64 × enc_state_64
  | enc, skip_len, n, [] => st_ex_return []
  | enc, skip_len, n, x :: xs =>
    match x with
    | .Section k ys md =>
      st_ex_bind (enc_line_hash_64_ls enc skip_len n ys) fun ls =>
        st_ex_bind (enc_sec_hash_64_ls enc skip_len n xs) fun rest => st_ex_return (Section k ls md :: rest)

/- HOL4: ∀enc n xs. enc_sec_hash_64_ls_full enc n xs = enc_sec_hash_64_ls enc (LENGTH (enc (Inst Skip))) n xs -/
def enc_sec_hash_64_ls_full (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) : enc_state_64 → exc (List sec) state_exn_64 × enc_state_64 :=
  enc_sec_hash_64_ls enc (LENGTH (enc (Inst Skip))) n xs

structure ienc_state_64 where
  hash_tab_64 : Nat × List (asm × List (word (Fin 8)))
  deriving Inhabited

/- HOL4: ∀x state. run_ienc_state_64 x state = run x (enc_state_64 (REPLICATE (FST state.hash_tab_64) (SND state.hash_tab_64))) -/
def run_ienc_state_64 {β γ : Type} (x : enc_state_64 → exc β γ × enc_state_64) (state : ienc_state_64) : exc β γ :=
  run x
    {

            hash_tab_64 :=
        REPLICATE (Prod.fst (ienc_state_64.hash_tab_64 state)) (Prod.snd (ienc_state_64.hash_tab_64 state)) }

/- HOL4: ∀enc n xs. enc_secs_64_aux enc n xs = run_ienc_state_64 (enc_sec_hash_64_ls_full enc n xs) <|hash_tab_64 := (n,[])|> -/
def enc_secs_64_aux (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) : exc (List sec) state_exn_64 :=
  run_ienc_state_64 (enc_sec_hash_64_ls_full enc n xs) { hash_tab_64 := K (n, []) (ienc_state_64.hash_tab_64 ARB) }

/- HOL4: ∀enc n xs.
    enc_secs_64 enc n xs =
    case enc_secs_64_aux enc (if n = 0 then 1 else n) xs of M_success xs => xs | M_failure v1 => [] -/
def enc_secs_64 (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) : List sec :=
  match enc_secs_64_aux enc (if n = 0 then 1 else n) xs with
  | .M_success xs => xs
  | .M_failure _ => []

/- HOL4: ∀enc n s. good_table_64 enc n s ⇔ EVERY (λls. EVERY (λ(x,y). enc x = y) ls) s.hash_tab_64 ∧ LENGTH s.hash_tab_64 = n -/
def good_table_64 (enc : asm → List (word (Fin 8))) (n : Nat) (s : enc_state_64) : Prop :=
  EVERY (fun ls => EVERY (fun (x, y) => enc x = y) ls) (enc_state_64.hash_tab_64 s) ∧
    LENGTH (enc_state_64.hash_tab_64 s) = n

end monadic_enc64

namespace Aux.M16PartS

open HOL

theorem everyAt {α : Type} [Nonempty α] {P : α → Prop} {xs : List α} {i : Nat}
    (h : EVERY P xs) (hi : i < LENGTH xs) :
    P (EL i xs) ∧ ∀ y, P y →
      EVERY P (LUPDATE y i xs) ∧ LENGTH (LUPDATE y i xs) = LENGTH xs := by
  induction xs generalizing i with
  | nil => simp [LENGTH] at hi
  | cons x xs ih =>
    rw [EVERY] at h
    cases i with
    | zero =>
      exact ⟨h.1, fun y hy => ⟨⟨hy, h.2⟩, rfl⟩⟩
    | succ i =>
      obtain ⟨he, hu⟩ := ih h.2 (Nat.lt_of_succ_lt_succ hi)
      refine ⟨he, fun y hy => ?_⟩
      obtain ⟨hp, hl⟩ := hu y hy
      exact ⟨⟨h.1, hp⟩, congrArg Nat.succ hl⟩

theorem lookupEvery {α β : Type} {f : α → β} {xs : List (α × β)} {a : α} {b : β}
    (h : EVERY (fun (x, y) => f x = y) xs) (hl : ALOOKUP xs a = some b) :
    f a = b := by
  induction xs with
  | nil => simp [ALOOKUP] at hl
  | cons xy xs ih =>
    rcases xy with ⟨x, y⟩
    rw [ALOOKUP] at hl
    rw [EVERY] at h
    split at hl
    · subst x
      cases hl
      exact h.1
    · exact ih h.2 hl

end Aux.M16PartS

namespace monadic_enc64
open HOL
open asm (asm)
open labLang (line sec)
open lab_to_target (enc_line enc_sec enc_sec_list)
open ml_monadBase (M_failure M_success Marray_length Marray_sub Marray_update Msub Mupdate exc)

/- HOL4: get_hash_tab_64 = (λstate. (M_success state.hash_tab_64,state)) ∧
  (∀x. set_hash_tab_64 x = (λstate. (M_success (),state with hash_tab_64 := x))) ∧
  hash_tab_64_length = Marray_length (λstate. state.hash_tab_64) ∧
  hash_tab_64_sub = Marray_sub (λstate. state.hash_tab_64) Subscript ∧
  update_hash_tab_64 = Marray_update (λstate. state.hash_tab_64) (λx state. state with hash_tab_64 := x) Subscript -/
theorem hash_tab_64_accessor {γ : Type} :
    ((get_hash_tab_64 : enc_state_64 → exc (List (List (asm × List (word (Fin 8))))) γ × enc_state_64) = fun state =>
        (M_success (enc_state_64.hash_tab_64 state), state)) ∧
      (∀ (x : List (List (asm × List (word (Fin 8))))),
          (set_hash_tab_64 x : enc_state_64 → exc Unit γ × enc_state_64) = fun state =>
            (M_success (), { hash_tab_64 := x : enc_state_64 })) ∧
        ((hash_tab_64_length : enc_state_64 → exc Nat γ × enc_state_64) =
            Marray_length fun state => enc_state_64.hash_tab_64 state) ∧
          hash_tab_64_sub = Marray_sub (fun state => enc_state_64.hash_tab_64 state) state_exn_64.Subscript ∧
            update_hash_tab_64 =
              Marray_update (fun state => enc_state_64.hash_tab_64 state)
                (fun x state => { hash_tab_64 := x : enc_state_64 }) state_exn_64.Subscript := by
  exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl⟩

/- HOL4: ∀e n ls v. Msub e n ls = if n < LENGTH ls then M_success ls❲n❳ else M_failure e -/
theorem Msub_eqn {α β γ : Type} [Nonempty β] (e : α) (n : Nat) (ls : List β) (v : γ) :
    Msub e n ls = if n < LENGTH ls then M_success (EL n ls) else M_failure e := by
  induction ls generalizing n with
  | nil => simp [Msub, LENGTH]
  | cons a ls ih =>
    cases n with
    | zero => rfl
    | succ n => simpa [Msub, LENGTH, EL, TL] using ih n

/- HOL4: hash_tab_64_sub n s = if n < LENGTH s.hash_tab_64 then (M_success s.hash_tab_64❲n❳,s) else (M_failure Subscript,s) -/
theorem hash_tab_64_sub_eqn (n : Nat) (s : enc_state_64) :
    hash_tab_64_sub n s =
      if n < LENGTH (enc_state_64.hash_tab_64 s) then (M_success (EL n (enc_state_64.hash_tab_64 s)), s)
      else (M_failure state_exn_64.Subscript, s) := by
  unfold hash_tab_64_sub Marray_sub
  rw [Msub_eqn _ _ _ ()]
  split <;> rfl

/- HOL4: ∀e x n ls. Mupdate e x n ls = if n < LENGTH ls then M_success ls❲n ↦ x❳ else M_failure e -/
theorem Mupdate_eqn {α β : Type} (e : α) (x : β) (n : Nat) (ls : List β) :
    Mupdate e x n ls = if n < LENGTH ls then M_success (LUPDATE x n ls) else M_failure e := by
  induction ls generalizing n with
  | nil => simp [Mupdate, LENGTH]
  | cons a ls ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp [Mupdate, ih, LUPDATE, LENGTH]
      by_cases h : n < ls.length <;> simp [h]

/- HOL4: update_hash_tab_64 n t s =
  if n < LENGTH s.hash_tab_64 then (M_success (),s with hash_tab_64 := s.hash_tab_64❲n ↦ t❳)
  else (M_failure Subscript,s) -/
theorem update_hash_tab_64_eqn (n : Nat) (t : List (asm × List (word (Fin 8)))) (s : enc_state_64) :
    update_hash_tab_64 n t s =
      if n < LENGTH (enc_state_64.hash_tab_64 s) then
        (M_success (), { hash_tab_64 := LUPDATE t n (enc_state_64.hash_tab_64 s) : enc_state_64 })
      else (M_failure state_exn_64.Subscript, s) := by
  unfold update_hash_tab_64 Marray_update
  rw [Mupdate_eqn]
  by_cases h : n < LENGTH s.hash_tab_64 <;> simp [h, K]

/- HOL4: good_table_64 enc n s ∧ 0 < n ⇒ ∃s'. lookup_ins_table_64 enc n aa s = (M_success (enc aa),s') ∧ good_table_64 enc n s' -/
theorem lookup_ins_table_64_correct (enc : asm → List (word (Fin 8))) (n : Nat) (s : enc_state_64) (aa : asm) :
    good_table_64 enc n s ∧ 0 < n →
      ∃ s', lookup_ins_table_64 enc n aa s = (M_success (enc aa), s') ∧ good_table_64 enc n s' := by
  rintro ⟨hg, hn⟩
  let i := monadic_enc.hash_asm n aa % n
  have hi : i < LENGTH s.hash_tab_64 := hg.2.symm ▸ Nat.mod_lt _ hn
  obtain ⟨hb, hu⟩ := Aux.M16PartS.everyAt hg.1 hi
  cases hl : ALOOKUP (EL i s.hash_tab_64) aa with
  | some bs =>
    have he := Aux.M16PartS.lookupEvery hb hl
    refine ⟨s, ?_, hg⟩
    unfold i at hi hl
    simp only [lookup_ins_table_64, ml_monadBase.st_ex_bind, hash_tab_64_sub_eqn,
      if_pos hi, hl, ml_monadBase.st_ex_return, he]
  | none =>
    let bucket := (aa, enc aa) :: EL i s.hash_tab_64
    obtain ⟨hp, hlen⟩ := hu bucket (by exact ⟨rfl, hb⟩)
    refine ⟨⟨LUPDATE bucket i s.hash_tab_64⟩, ?_, hp, hlen.trans hg.2⟩
    unfold i at hi hl
    simp only [lookup_ins_table_64, ml_monadBase.st_ex_ignore_bind, ml_monadBase.st_ex_bind,
      hash_tab_64_sub_eqn, if_pos hi, hl, ml_monadBase.st_ex_return, update_hash_tab_64_eqn]
    rfl

/- HOL4: ∀line. good_table_64 enc n s ∧ 0 < n ⇒ ∃s'. enc_line_hash_64 enc skip_len n line s = (M_success (enc_line enc skip_len line),s') ∧ good_table_64 enc n s' -/
theorem enc_line_hash_64_correct (enc : asm → List (word (Fin 8))) (n : Nat) (s : enc_state_64) (skip_len : Nat) (line : labLang.line) :
    good_table_64 enc n s ∧ 0 < n →
      ∃ s', enc_line_hash_64 enc skip_len n line s = (M_success (enc_line enc skip_len line), s') ∧ good_table_64 enc n s' := by
  intro h
  cases line with
  | Label _ _ _ => exact ⟨s, rfl, h.1⟩
  | Asm a _ _ =>
    obtain ⟨s', hl, hg⟩ := lookup_ins_table_64_correct enc n s (lab_to_target.compile_shmem a) h
    refine ⟨s', ?_, hg⟩
    simp only [enc_line_hash_64, ml_monadBase.st_ex_bind, hl]
    rfl
  | LabAsm l _ _ _ =>
    obtain ⟨s', hl, hg⟩ := lookup_ins_table_64_correct enc n s (lab_to_target.lab_inst (int_of_num 0) l) h
    refine ⟨s', ?_, hg⟩
    simp only [enc_line_hash_64, ml_monadBase.st_ex_bind, hl]
    rfl

/- HOL4: ∀xs s. good_table_64 enc n s ∧ 0 < n ⇒ ∃s'. enc_line_hash_64_ls enc skip_len n xs s = (M_success (MAP (enc_line enc skip_len) xs),s') ∧ good_table_64 enc n s' -/
theorem enc_line_hash_64_ls_correct (enc : asm → List (word (Fin 8))) (n : Nat) (skip_len : Nat) (xs : List line) (s : enc_state_64) :
    good_table_64 enc n s ∧ 0 < n →
      ∃ s',
        enc_line_hash_64_ls enc skip_len n xs s = (M_success (MAP (enc_line enc skip_len) xs), s') ∧
          good_table_64 enc n s' := by
  induction xs generalizing s with
  | nil => exact fun h => ⟨s, rfl, h.1⟩
  | cons x xs ih =>
    intro h
    obtain ⟨s₁, h₁, hg⟩ := enc_line_hash_64_correct enc n s skip_len x h
    obtain ⟨s₂, h₂, hg'⟩ := ih s₁ ⟨hg, h.2⟩
    refine ⟨s₂, ?_, hg'⟩
    simp only [enc_line_hash_64_ls, ml_monadBase.st_ex_bind, h₁, h₂]
    rfl

/- HOL4: ∀xs s. good_table_64 enc n s ∧ 0 < n ⇒ ∃s'. enc_sec_hash_64_ls enc skip_len n xs s = (M_success (MAP (enc_sec enc skip_len) xs),s') ∧ good_table_64 enc n s' -/
theorem enc_sec_hash_64_ls_correct (enc : asm → List (word (Fin 8))) (n : Nat) (skip_len : Nat) (xs : List sec) (s : enc_state_64) :
    good_table_64 enc n s ∧ 0 < n →
      ∃ s',
        enc_sec_hash_64_ls enc skip_len n xs s = (M_success (MAP (enc_sec enc skip_len) xs), s') ∧ good_table_64 enc n s' := by
  induction xs generalizing s with
  | nil => exact fun h => ⟨s, rfl, h.1⟩
  | cons x xs ih =>
    intro h
    rcases x with ⟨key, ys, md⟩
    obtain ⟨s₁, h₁, hg⟩ := enc_line_hash_64_ls_correct enc n skip_len ys s h
    obtain ⟨s₂, h₂, hg'⟩ := ih s₁ ⟨hg, h.2⟩
    refine ⟨s₂, ?_, hg'⟩
    simp only [enc_sec_hash_64_ls, ml_monadBase.st_ex_bind, h₁, h₂]
    rfl

/- HOL4: enc_secs_64 enc n xs = enc_sec_list enc xs -/
theorem enc_secs_64_correct (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) :
    enc_secs_64 enc n xs = enc_sec_list enc xs := by
  let k := if n = 0 then 1 else n
  have hk : 0 < k := by unfold k; split <;> omega
  have init (m : Nat) : good_table_64 enc m ⟨REPLICATE m []⟩ := by
    induction m with
    | zero => exact ⟨True.intro, rfl⟩
    | succ m ih => exact ⟨⟨True.intro, ih.1⟩, congrArg Nat.succ ih.2⟩
  obtain ⟨s', hs, _⟩ := enc_sec_hash_64_ls_correct enc k
    (LENGTH (enc (asm.Inst asm.Skip))) xs _ ⟨init k, hk⟩
  have haux : enc_secs_64_aux enc k xs = M_success (enc_sec_list enc xs) :=
    congrArg Prod.fst hs
  unfold enc_secs_64
  rw [haux]

end monadic_enc64
