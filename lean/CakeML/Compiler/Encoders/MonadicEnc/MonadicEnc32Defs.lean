import CakeML.Prelude.M22Library
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.LabLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace monadic_enc32
open HOL
open asm (Inst Skip asm inst)
open backend_common (metadata)
open labLang (Asm LabAsm Label Section asm_or_shmem asm_with_lab line sec)
open lab_to_target (compile_shmem lab_inst)
open ml_monadBase (M_success Marray_length Marray_sub Marray_update exc run st_ex_bind st_ex_ignore_bind st_ex_return)
open monadic_enc (hash_asm)

structure enc_state_32 where
  hash_tab_32 : List (List (asm × List (word (Fin 8))))
  deriving Inhabited

inductive state_exn_32 where
  | Fail (_ : List char)
  | Subscript
  deriving Inhabited

/- HOL4: get_hash_tab_32 = (λstate. (M_success state.hash_tab_32,state)) -/
def get_hash_tab_32 {γ : Type} : enc_state_32 → exc (List (List (asm × List (word (Fin 8))))) γ × enc_state_32 :=
  fun state => (M_success (enc_state_32.hash_tab_32 state), state)

/- HOL4: hash_tab_32_length = Marray_length (λstate. state.hash_tab_32) -/
def hash_tab_32_length {γ : Type} : enc_state_32 → exc Nat γ × enc_state_32 :=
  Marray_length fun state => enc_state_32.hash_tab_32 state

/- HOL4: hash_tab_32_sub = Marray_sub (λstate. state.hash_tab_32) Subscript -/
def hash_tab_32_sub : Nat → enc_state_32 → exc (List (asm × List (word (Fin 8)))) state_exn_32 × enc_state_32 :=
  Marray_sub (fun state => enc_state_32.hash_tab_32 state) state_exn_32.Subscript

/- HOL4: ∀x. set_hash_tab_32 x = (λstate. (M_success (),state with hash_tab_32 := x)) -/
def set_hash_tab_32 {γ : Type} (x : List (List (asm × List (word (Fin 8))))) : enc_state_32 → exc Unit γ × enc_state_32 :=
  fun state => (M_success (), { hash_tab_32 := x : enc_state_32 })

/- HOL4: update_hash_tab_32 = Marray_update (λstate. state.hash_tab_32) (λx state. state with hash_tab_32 := x) Subscript -/
def update_hash_tab_32 : Nat → List (asm × List (word (Fin 8))) → enc_state_32 → exc Unit state_exn_32 × enc_state_32 :=
  Marray_update (fun state => enc_state_32.hash_tab_32 state) (fun x state => { hash_tab_32 := x : enc_state_32 })
    state_exn_32.Subscript

/- HOL4: ∀enc n a.
    lookup_ins_table_32 enc n a =
    (let
       v = hash_asm n a MOD n
     in
       do
         ls <- hash_tab_32_sub v;
         case ALOOKUP ls a of
           NONE => do encode <- st_ex_return (enc a); update_hash_tab_32 v ((a,encode)::ls); st_ex_return encode od
         | SOME res => st_ex_return res
       od) -/
def lookup_ins_table_32 (enc : asm → List (word (Fin 8))) (n : Nat) (a : asm) : enc_state_32 → exc (List (word (Fin 8))) state_exn_32 × enc_state_32 :=
  let v := hash_asm n a % n;
  st_ex_bind (hash_tab_32_sub v) fun ls =>
    match ALOOKUP ls a with
    | none =>
      st_ex_bind (st_ex_return (enc a)) fun encode =>
        st_ex_ignore_bind (update_hash_tab_32 v ((a, encode) :: ls)) (st_ex_return encode)
    | some res => st_ex_return res

/- HOL4: (∀enc skip_len n n1 n2 n3. enc_line_hash_32 enc skip_len n (Label n1 n2 n3) = st_ex_return (Label n1 n2 skip_len)) ∧
  (∀enc skip_len n a v0 v1.
     enc_line_hash_32 enc skip_len n (Asm a v0 v1) =
     do bs <- lookup_ins_table_32 enc n (compile_shmem a); st_ex_return (Asm a bs (LENGTH bs)) od) ∧
  ∀enc skip_len n l v2 v3 v4.
    enc_line_hash_32 enc skip_len n (LabAsm l v2 v3 v4) =
    do bs <- lookup_ins_table_32 enc n (lab_inst 0 l); st_ex_return (LabAsm l 0 bs (LENGTH bs)) od -/
def enc_line_hash_32 : (asm → List (word (Fin 8))) → Nat → Nat → line → enc_state_32 → exc line state_exn_32 × enc_state_32
  | enc, skip_len, n, Label n1 n2 n3 => st_ex_return (Label n1 n2 skip_len)
  | enc, skip_len, n, Asm a v0 v1 =>
    st_ex_bind (lookup_ins_table_32 enc n (compile_shmem a)) fun bs => st_ex_return (Asm a bs (LENGTH bs))
  | enc, skip_len, n, LabAsm l v2 v3 v4 =>
    st_ex_bind (lookup_ins_table_32 enc n (lab_inst (int_of_num 0) l)) fun bs =>
      st_ex_return (LabAsm l (int_of_num 0) bs (LENGTH bs))

/- HOL4: (∀enc skip_len n. enc_line_hash_32_ls enc skip_len n [] = st_ex_return []) ∧
  ∀enc skip_len n x xs.
    enc_line_hash_32_ls enc skip_len n (x::xs) =
    do fx <- enc_line_hash_32 enc skip_len n x; fxs <- enc_line_hash_32_ls enc skip_len n xs; st_ex_return (fx::fxs) od -/
def enc_line_hash_32_ls : (asm → List (word (Fin 8))) → Nat → Nat → List line → enc_state_32 → exc (List line) state_exn_32 × enc_state_32
  | enc, skip_len, n, [] => st_ex_return []
  | enc, skip_len, n, x :: xs =>
    st_ex_bind (enc_line_hash_32 enc skip_len n x) fun fx =>
      st_ex_bind (enc_line_hash_32_ls enc skip_len n xs) fun fxs => st_ex_return (fx :: fxs)

/- HOL4: (∀enc skip_len n. enc_sec_hash_32_ls enc skip_len n [] = st_ex_return []) ∧
  ∀enc skip_len n x xs.
    enc_sec_hash_32_ls enc skip_len n (x::xs) =
    case x of
      Section k ys md =>
        do
          ls <- enc_line_hash_32_ls enc skip_len n ys;
          rest <- enc_sec_hash_32_ls enc skip_len n xs;
          st_ex_return (Section k ls md::rest)
        od -/
def enc_sec_hash_32_ls : (asm → List (word (Fin 8))) → Nat → Nat → List sec → enc_state_32 → exc (List sec) state_exn_32 × enc_state_32
  | enc, skip_len, n, [] => st_ex_return []
  | enc, skip_len, n, x :: xs =>
    match x with
    | .Section k ys md =>
      st_ex_bind (enc_line_hash_32_ls enc skip_len n ys) fun ls =>
        st_ex_bind (enc_sec_hash_32_ls enc skip_len n xs) fun rest => st_ex_return (Section k ls md :: rest)

/- HOL4: ∀enc n xs. enc_sec_hash_32_ls_full enc n xs = enc_sec_hash_32_ls enc (LENGTH (enc (Inst Skip))) n xs -/
def enc_sec_hash_32_ls_full (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) : enc_state_32 → exc (List sec) state_exn_32 × enc_state_32 :=
  enc_sec_hash_32_ls enc (LENGTH (enc (Inst Skip))) n xs

structure ienc_state_32 where
  hash_tab_32 : Nat × List (asm × List (word (Fin 8)))
  deriving Inhabited

/- HOL4: ∀x state. run_ienc_state_32 x state = run x (enc_state_32 (REPLICATE (FST state.hash_tab_32) (SND state.hash_tab_32))) -/
def run_ienc_state_32 {β γ : Type} (x : enc_state_32 → exc β γ × enc_state_32) (state : ienc_state_32) : exc β γ :=
  run x
    { hash_tab_32 :=
        REPLICATE (Prod.fst (ienc_state_32.hash_tab_32 state)) (Prod.snd (ienc_state_32.hash_tab_32 state)) }

/- HOL4: ∀enc n xs. enc_secs_32_aux enc n xs = run_ienc_state_32 (enc_sec_hash_32_ls_full enc n xs) <|hash_tab_32 := (n,[])|> -/
def enc_secs_32_aux (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) : exc (List sec) state_exn_32 :=
  run_ienc_state_32 (enc_sec_hash_32_ls_full enc n xs) { hash_tab_32 := (n, []) : ienc_state_32 }

/- HOL4: ∀enc n xs.
    enc_secs_32 enc n xs =
    case enc_secs_32_aux enc (if n = 0 then 1 else n) xs of M_success xs => xs | M_failure v1 => [] -/
def enc_secs_32 (enc : asm → List (word (Fin 8))) (n : Nat) (xs : List sec) : List sec :=
  match enc_secs_32_aux enc (if n = 0 then 1 else n) xs with
  | .M_success xs => xs
  | .M_failure _ => []

/- HOL4: ∀enc n s. good_table_32 enc n s ⇔ EVERY (λls. EVERY (λ(x,y). enc x = y) ls) s.hash_tab_32 ∧ LENGTH s.hash_tab_32 = n -/
def good_table_32 (enc : asm → List (word (Fin 8))) (n : Nat) (s : enc_state_32) : Prop :=
  EVERY (fun ls => EVERY (fun (x, y) => enc x = y) ls) (enc_state_32.hash_tab_32 s) ∧
    LENGTH (enc_state_32.hash_tab_32 s) = n

end monadic_enc32
