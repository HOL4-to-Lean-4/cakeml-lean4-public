import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Prelude.Translator

open Classical
noncomputable section
namespace bvlSem
open HOL misc ffi fpSem backend_common bvl
open closLang (int_op word_op op const_part)
open ast (thunk_mode NotEvaluated Evaluated StrLit W8 W64)
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error cmp_result Cmp_val Cmp_type_error compare_int compare_lit copy_array
  xor_bytes)
open semanticPrimitivesProps (shift_lookup)
set_option maxHeartbeats 4000000

/- HOL4: Datatype:
  ref = ValueArray ('a list)
      | ByteArray bool (word8 list)
               (* T = compare-by-contents, immutable
                  F = compare-by-pointer, mutable *)
               (* in closLang all are ByteArray F,
                  ByteArray T introduced in BVL to implement ByteVector *)
      | Thunk thunk_mode 'a
      | MutBlock num bool ('a list) 'a ('a list) -/
inductive ref (α : Type) where
  | ValueArray : List α → ref α
  | ByteArray : Prop → List word8 → ref α
  | Thunk : thunk_mode → α → ref α
  | MutBlock : Nat → Prop → List α → α → List α → ref α
export ref (ValueArray ByteArray Thunk MutBlock)
instance {α : Type} : Inhabited (ref α) := ⟨ValueArray []⟩
/- HOL4: Datatype:
  ref = ValueArray ('a list)
      | ByteArray bool (word8 list)
               (* T = compare-by-contents, immutable
                  F = compare-by-pointer, mutable *)
               (* in closLang all are ByteArray F,
                  ByteArray T introduced in BVL to implement ByteVector *)
      | Thunk thunk_mode 'a
      | MutBlock num bool ('a list) 'a ('a list) -/
def ref_CASE {α β : Type} (x : ref α) (a : List α → β) (b : Prop → List word8 → β)
    (c : thunk_mode → α → β) (d : Nat → Prop → List α → α → List α → β) :=
  match x with
  | .ValueArray xs => a xs
  | .ByteArray f bs => b f bs
  | .Thunk m y => c m y
  | .MutBlock n f l y r => d n f l y r
/- HOL4: Datatype:
  ref = ValueArray ('a list)
      | ByteArray bool (word8 list)
               (* T = compare-by-contents, immutable
                  F = compare-by-pointer, mutable *)
               (* in closLang all are ByteArray F,
                  ByteArray T introduced in BVL to implement ByteVector *)
      | Thunk thunk_mode 'a
      | MutBlock num bool ('a list) 'a ('a list) -/
def ref_size {α : Type} (f : α → Nat) : ref α → Nat
  | .ValueArray xs => 1+list_size f xs
  | .ByteArray _ bs => 1+list_size w2n bs
  | .Thunk m x => 1+ast.thunk_mode_size m+f x
  | .MutBlock n _ l x r => 1+n+list_size f l+f x+list_size f r
/- HOL4: Datatype:
  ref = ValueArray ('a list)
      | ByteArray bool (word8 list)
               (* T = compare-by-contents, immutable
                  F = compare-by-pointer, mutable *)
               (* in closLang all are ByteArray F,
                  ByteArray T introduced in BVL to implement ByteVector *)
      | Thunk thunk_mode 'a
      | MutBlock num bool ('a list) 'a ('a list) -/
def refMAP {α β : Type} (f : α → β) : ref α → ref β
  | .ValueArray xs => .ValueArray (xs.map f)
  | .ByteArray b bs => .ByteArray b bs
  | .Thunk m x => .Thunk m (f x)
  | .MutBlock n b l x r => .MutBlock n b (l.map f) (f x) (r.map f)
/- HOL4: Datatype:
  ref = ValueArray ('a list)
      | ByteArray bool (word8 list)
               (* T = compare-by-contents, immutable
                  F = compare-by-pointer, mutable *)
               (* in closLang all are ByteArray F,
                  ByteArray T introduced in BVL to implement ByteVector *)
      | Thunk thunk_mode 'a
      | MutBlock num bool ('a list) 'a ('a list) -/
def refSET {α : Type} : ref α → α → Prop
  | .ValueArray xs => LIST_TO_SET xs
  | .ByteArray .. => fun _ => False
  | .Thunk _ x => fun y => y = x
  | .MutBlock _ _ l x r => LIST_TO_SET (l++x::r)
/- HOL4: refREL R x y = ∃z. (∀p. p ∈ refSET z ⇒ R (FST p) (SND p)) ∧ refMAP FST z = x ∧ refMAP SND z = y -/
def refREL {α β : Type} (R : α → β → Prop) (x : ref α) (y : ref β) :=
  ∃ z : ref (α × β), (∀ p, refSET z p → R p.1 p.2) ∧ refMAP Prod.fst z = x ∧ refMAP Prod.snd z = y
/- HOL4: Datatype:
  v =
    Number int          (* integer *)
  | Word64 word64       (* 64-bit word *)
  | Block num (v list)  (* cons block: tag and payload *)
  | CodePtr num         (* code pointer *)
  | RefPtr bool num     (* pointer to ref cell, bool is T if Eq test is allows *) -/
inductive v where
  | Number : Int → v
  | Word64 : word64 → v
  | Block : Nat → List v → v
  | CodePtr : Nat → v
  | RefPtr : Prop → Nat → v
  deriving Inhabited
export v (Number Word64 Block CodePtr RefPtr)
/- HOL4: Datatype:
  v =
    Number int          (* integer *)
  | Word64 word64       (* 64-bit word *)
  | Block num (v list)  (* cons block: tag and payload *)
  | CodePtr num         (* code pointer *)
  | RefPtr bool num     (* pointer to ref cell, bool is T if Eq test is allows *) -/
def v_CASE {α : Type} (x : v) (a : Int → α) (b : word64 → α) (c : Nat → List v → α)
    (d : Nat → α) (e : Prop → Nat → α) :=
  match x with
  | .Number i => a i
  | .Word64 w => b w
  | .Block t xs => c t xs
  | .CodePtr n => d n
  | .RefPtr f n => e f n
mutual
/- HOL4: Datatype:
  v =
    Number int          (* integer *)
  | Word64 word64       (* 64-bit word *)
  | Block num (v list)  (* cons block: tag and payload *)
  | CodePtr num         (* code pointer *)
  | RefPtr bool num     (* pointer to ref cell, bool is T if Eq test is allows *) -/
def v_size : v → Nat
  | .Number _ => 1
  | .Word64 w => 1+w2n w
  | .Block t xs => 1+t+Aux.vs_size xs
  | .CodePtr n | .RefPtr _ n => 1+n
/- HOL4: list_size v_size -/
def Aux.vs_size : List v → Nat
  | [] => 0
  | x::xs => 1+v_size x+Aux.vs_size xs
end
/- HOL4: Definition Boolv_def:
  Boolv b = bvlSem$Block (bool_to_tag b) [] -/
def Boolv (b : Prop) := Block (bool_to_tag b) []
/- HOL4: Definition Unit_def:
  Unit = bvlSem$Block (tuple_tag) [] -/
def Unit := Block tuple_tag []

abbrev Prog := List (Nat × Nat × exp × metadata)
abbrev CC (κ : Type) := κ → Prog → Option (mlstring.mlstring × List word64 × κ)
abbrev CO (κ : Type) := Nat → κ × Prog
abbrev Code := HOL.num_map (Nat × exp × metadata)
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
structure state (κ φ : Type) where
  globals : List (Option v)
  refs : fmap Nat (ref v)
  clock : Nat
  compile : CC κ
  compile_oracle : CO κ
  code : Code
  ffi : ffi_state φ
  ptr_eq_oracle : Nat → Nat → Prop
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state_CASE  {κ φ : Type} {α : Type} (x : state κ φ) (f : (List (Option v)) → (fmap Nat (ref v)) → (Nat) → (CC κ) → (CO κ) → (Code) → (ffi_state φ) → (Nat → Nat → Prop) → α) :=
  f x.globals x.refs x.clock x.compile x.compile_oracle x.code x.ffi x.ptr_eq_oracle
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.globals_fupd  {κ φ : Type} (f : (List (Option v)) → List (Option v)) (x : state κ φ) := { x with globals := f x.globals }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.refs_fupd  {κ φ : Type} (f : (fmap Nat (ref v)) → fmap Nat (ref v)) (x : state κ φ) := { x with refs := f x.refs }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.clock_fupd  {κ φ : Type} (f : (Nat) → Nat) (x : state κ φ) := { x with clock := f x.clock }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.compile_fupd  {κ φ : Type} (f : (CC κ) → CC κ) (x : state κ φ) := { x with compile := f x.compile }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.compile_oracle_fupd  {κ φ : Type} (f : (CO κ) → CO κ) (x : state κ φ) := { x with compile_oracle := f x.compile_oracle }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.code_fupd  {κ φ : Type} (f : (Code) → Code) (x : state κ φ) := { x with code := f x.code }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.ffi_fupd {κ φ ψ : Type} (f : ffi_state φ → ffi_state ψ) (x : state κ φ) : state κ ψ := { x with ffi := f x.ffi }
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state.ptr_eq_oracle_fupd  {κ φ : Type} (f : (Nat → Nat → Prop) → Nat → Nat → Prop) (x : state κ φ) := { x with ptr_eq_oracle := f x.ptr_eq_oracle }
variable {κ φ : Type}
instance [Nonempty κ] [Nonempty φ] : Nonempty (state κ φ) :=
  ⟨⟨[],FEMPTY,0,fun _ _ => none,fun _ => (ARB,[]),LN,initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) ARB,fun _ _ => False⟩⟩
/- HOL4: Datatype:
  state =
    <| globals : (bvlSem$v option) list
     ; refs    : num |-> bvlSem$v ref
     ; clock   : num
     ; compile : 'c -> (num # num # bvl$exp # metadata) list -> (mlstring # word64 list # 'c) option
     ; compile_oracle : num -> 'c # (num # num # bvl$exp # metadata) list
     ; code    : (num # bvl$exp # metadata) num_map
     ; ffi     : 'ffi ffi_state
     ; ptr_eq_oracle : num -> num -> bool |> -/
def state_size (_ : κ → Nat) (f : φ → Nat) (s : state κ φ) :=
  1+list_size (option_size v_size) s.globals+
  fmap_size (fun _ => 0) (fun x => 1 + ref_size v_size x) s.refs+s.clock+
  sptree.spt_size (pair_size id (pair_size exp_size metadata_size)) s.code+ffi_state_size f s.ffi
/- HOL4: Definition v_to_list_def:
  (v_to_list (Block tag []) =
     if tag = nil_tag then SOME [] else NONE) ∧
  (v_to_list (Block tag [h;bt]) =
     if tag = cons_tag then
       (case v_to_list bt of
        | SOME t => SOME (h::t)
        | _ => NONE )
     else NONE) ∧
  (v_to_list _ = NONE) -/
def v_to_list : v → Option (List v)
  | .Block tag [] => if tag = nil_tag then some [] else none
  | .Block tag [h, bt] =>
      if tag = cons_tag then
        match v_to_list bt with
        | some t => some (h :: t)
        | none => none
      else none
  | _ => none
/- HOL4: Definition list_to_v_def:
  list_to_v [] = Block nil_tag [] /\
  list_to_v (v::vs) = Block cons_tag [v; list_to_v vs] -/
def list_to_v : List v → v
  | [] => Block nil_tag []
  | x :: xs => Block cons_tag [x, list_to_v xs]
/- HOL4: Definition isClos_def:
  isClos t1 l1 = (((t1 = closure_tag) \/ (t1 = partial_app_tag)) /\ l1 <> []) -/
def isClos {α : Type} (t : Nat) (l : List α) := (t = closure_tag ∨ t = partial_app_tag) ∧ l ≠ []
mutual
/- HOL4: Definition do_cmp_def[simp]:
  (do_cmp _ (CodePtr _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (CodePtr _) = Cmp_type_error) ∧
  (do_cmp _ (Number n1) (Number n2) = Cmp_val (compare_int n1 n2)) ∧
  (do_cmp _ (Number _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (Number _) = Cmp_type_error) ∧
  (do_cmp _ (Word64 w1) (Word64 w2) = Cmp_val (compare_int (&w2n w1) (&w2n w2))) ∧
  (do_cmp _ (Word64 _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (Word64 _) = Cmp_type_error) ∧
  (do_cmp refs (RefPtr b1 n1) (RefPtr b2 n2) =
    if b1 ∧ b2 then
      (case (FLOOKUP refs n1, FLOOKUP refs n2) of
         (SOME (ByteArray T bs1), SOME (ByteArray T bs2)) =>
           compare_lit (StrLit (bytes_to_mlstring bs1)) (StrLit (bytes_to_mlstring bs2))
       | (SOME (ByteArray T bs1), _) => Cmp_type_error
       | (_, SOME (ByteArray T bs2)) => Cmp_type_error
       | _ => Cmp_val (if n1 = n2 then 0 else 1))
    else Cmp_type_error) ∧
  (do_cmp _ (RefPtr _ _) _ = Cmp_type_error) ∧
  (do_cmp _ _ (RefPtr _ _) = Cmp_type_error) ∧
  (do_cmp refs (Block t1 l1) (Block t2 l2) =
    if isClos t1 l1 ∨ isClos t2 l2 then
      if isClos t1 l1 ∧ isClos t2 l2 then Cmp_val 0 else Cmp_type_error
    else if t1 = t2 ∧ LENGTH l1 = LENGTH l2 then do_cmp_list refs l1 l2
    else if is_exn_tag t1 then Cmp_val 1
    else if t1 = t2 then Cmp_val (compare_int (&LENGTH l1) (&LENGTH l2))
    else if NULL l1 ∧ ¬NULL l2 then Cmp_val (-1)
    else if ¬NULL l1 ∧ NULL l2 then Cmp_val 1
    else Cmp_val (compare_int (&t1) (&t2))) ∧
  (do_cmp_list _ [] [] = Cmp_val 0) ∧
  (do_cmp_list _ [] (_::ys) = Cmp_val (-1)) ∧
  (do_cmp_list _ (_::xs) [] = Cmp_val 1) ∧
  (do_cmp_list refs (v1::vs1) (v2::vs2) =
    case do_cmp refs v1 v2 of
      Cmp_val n => if n = 0 then do_cmp_list refs vs1 vs2 else Cmp_val n
    | bad => bad) -/
def do_cmp {α : Type} (refs : fmap Nat (ref α)) : v → v → cmp_result
  | .Number i,.Number j => Cmp_val (compare_int i j)
  | .Word64 i,.Word64 j => Cmp_val (compare_int (w2n i) (w2n j))
  | .RefPtr b n,.RefPtr c m =>
    if b ∧ c then
      let bytes := fun k => match FLOOKUP refs k with
        | some (.ByteArray f bs) => if f then some bs else none
        | _ => none
      match bytes n,bytes m with
      | some x,some y => compare_lit (StrLit (bytes_to_mlstring x)) (StrLit (bytes_to_mlstring y))
      | none,none => Cmp_val (if n = m then 0 else 1)
      | _,_ => Cmp_type_error
    else Cmp_type_error
  | .Block t l,.Block u r =>
    if isClos t l ∨ isClos u r then
      if isClos t l ∧ isClos u r then Cmp_val 0 else Cmp_type_error
    else if t = u ∧ l.length = r.length then do_cmp_list refs l r
    else if is_exn_tag t then Cmp_val 1
    else if t = u then Cmp_val (compare_int l.length r.length)
    else if l = [] ∧ r ≠ [] then Cmp_val (-1)
    else if l ≠ [] ∧ r = [] then Cmp_val 1
    else Cmp_val (compare_int t u)
  | _,_ => Cmp_type_error
/- HOL4: do_cmp_list _ [] [] = Cmp_val 0 -/
def do_cmp_list {α : Type} (refs : fmap Nat (ref α)) : List v → List v → cmp_result
  | [],[] => Cmp_val 0
  | [],_::_ => Cmp_val (-1)
  | _::_,[] => Cmp_val 1
  | x::xs,y::ys =>
    match do_cmp refs x y with
    | .Cmp_val n => if n = 0 then do_cmp_list refs xs ys else Cmp_val n
    | bad => bad
end
/- HOL4: Overload Error[local] = ``(Rerr(Rabort Rtype_error)):(bvlSem$v#('c,'ffi) bvlSem$state, bvlSem$v)result`` -/
abbrev Error : result (v × state κ φ) v := Rerr (Rabort Rtype_error)

/- HOL4: Definition v_to_mlstring_def:
  v_to_mlstring refs lv =
    case lv of
    | RefPtr _ p =>
        (case FLOOKUP refs p of
         | SOME (ByteArray T bs) => SOME (bytes_to_mlstring bs)
         | _ => NONE)
    | _ => NONE -/
def v_to_mlstring {α : Type} (refs : fmap Nat (ref α)) : v → Option mlstring.mlstring
  | .RefPtr _ p =>
    match FLOOKUP refs p with
    | some (.ByteArray b bs) => if b then some (bytes_to_mlstring bs) else none
    | _ => none
  | _ => none
/- HOL4: Definition v_to_words_def:
  v_to_words lv = some ns. v_to_list lv = SOME (MAP Word64 ns) -/
def v_to_words (lv : v) : Option (List word64) :=
  option_some (fun ns => v_to_list lv = some (MAP Word64 ns))
/- HOL4: Definition do_install_def:
  do_install vs ^s =
      (case vs of
       | [v1;v2] =>
           (case (v_to_mlstring s.refs v1, v_to_words v2) of
            | (SOME bytes, SOME data) =>
               let (cfg,progs) = s.compile_oracle 0 in
               let new_oracle = shift_seq 1 s.compile_oracle in
                (if DISJOINT (domain s.code) (set (MAP FST progs)) /\
                    ALL_DISTINCT (MAP FST progs) then
                 (case s.compile cfg progs, progs of
                  | SOME (bytes',data',cfg'), (k,_)::_ =>
                      if bytes = bytes' ∧ data = data' ∧ FST(new_oracle 0) = cfg' then
                        let s' =
                          s with <|
                             code := union s.code (fromAList progs)
                           ; compile_oracle := new_oracle
                           ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>
                        in
                          Rval (CodePtr k, s')
                      else Rerr(Rabort Rtype_error)
                  | _ => Rerr(Rabort Rtype_error))
                  else Rerr(Rabort Rtype_error))
            | _ => Rerr(Rabort Rtype_error))
       | _ => Rerr(Rabort Rtype_error)) -/
def do_install {α : Type} (vs : List v) (s : state κ φ) : result (v × state κ φ) α :=
  let err : result (v × state κ φ) α := Rerr (Rabort Rtype_error)
  match vs with
  | [x,y] =>
    match v_to_mlstring s.refs x,v_to_words y with
    | some bytes,some data =>
      let (cfg,p) := s.compile_oracle 0
      let co := shift_seq 1 s.compile_oracle
      if DISJOINT (sptree.domain s.code) (LIST_TO_SET (p.map Prod.fst)) ∧ ALL_DISTINCT (p.map Prod.fst) then
        match s.compile cfg p,p with
        | some (bs,ds,c),(k,_)::_ =>
          if bytes = bs ∧ data = ds ∧ (co 0).1 = c then
            Rval (CodePtr k,{ s with code := sptree.union s.code (sptree.fromAList p), compile_oracle := co, ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle })
          else err
        | _,_ => err
      else err
    | _,_ => err
  | _ => err
/- HOL4: Definition do_part_def:
  do_part m (Int i) refs = (Number i, refs) ∧
  do_part m (W64 w) refs = (Word64 w, refs) ∧
  do_part m (Con t ns) refs = (Block t (MAP m ns), refs) ∧
  do_part m (Str t) refs =
    let ptr = (LEAST ptr. ¬(ptr IN FDOM refs)) in
    let bytes = MAP (n2w o ORD) (mlstring$explode t) in
      (RefPtr T ptr, refs |+ (ptr,(ByteArray T bytes):v ref)) -/
def do_part (m : Nat → v) (p : const_part) (rs : fmap Nat (ref v)) :=
  match p with
  | .Int i => (Number i,rs)
  | .W64 w => (Word64 w,rs)
  | .Con t ns => (Block t (ns.map m),rs)
  | .Str t =>
    let n := LEAST (fun n => n ∉ FDOM rs)
    (RefPtr True n,FUPDATE rs (n,ByteArray True ((mlstring.explode t).map (n2w ∘ ORD))))
/- HOL4: Definition do_build_def:
  do_build m i [] refs = (m (i-1), refs) ∧
  do_build m i (p::rest) refs =
    let (x,refs1) = do_part m p refs in
      do_build ((i =+ x) m) (i+1) rest refs1 -/
def do_build (m : Nat → v) (i : Nat) : List const_part → fmap Nat (ref v) → v × fmap Nat (ref v)
  | [],rs => (m (i-1),rs)
  | p::ps,rs =>
    let (x,rs) := do_part m p rs
    do_build (UPDATE i x m) (i+1) ps rs
/- HOL4: Definition do_build_const_def:
  do_build_const xs refs = do_build (λx. Number 0) 0 xs refs -/
def do_build_const := do_build (fun _ => Number 0) 0
/- HOL4: Definition smallnum_witness_length_def:
  smallnum_witness_length refs (Block tag xs) =
    (if tag = 0 then
       SOME (MAX (256 * LENGTH xs)
                 (case v_to_list (Block tag xs) of
                  | SOME vs => 3 * LENGTH vs
                  | NONE => 0))
     else NONE) /\
  smallnum_witness_length refs (RefPtr _ ptr) =
    (case FLOOKUP refs ptr of
       SOME (ValueArray xs) => SOME (256 * LENGTH xs)
     | SOME (ByteArray _ xs) => SOME (32 * LENGTH xs)
     | _ => NONE) /\
  smallnum_witness_length refs v = NONE -/
def smallnum_witness_length {α : Type} (refs : fmap Nat (ref α)) : v → Option Nat
  | .Block tag xs => if tag = 0 then some (max (256 * LENGTH xs) (3 * ((v_to_list (Block tag xs)).getD []).length)) else none
  | .RefPtr _ ptr =>
      match FLOOKUP refs ptr with
      | some (.ValueArray xs) => some (256 * LENGTH xs)
      | some (.ByteArray _ xs) => some (32 * LENGTH xs)
      | _ => none
  | _ => none
/- HOL4: Definition do_int_app_def:
  do_int_app (Const n) [] = SOME (Number n) /\
  do_int_app (Add) [Number n1;Number n2] = SOME (Number (n1 + n2)) /\
  do_int_app (Sub) [Number n1;Number n2] = SOME (Number (n1 - n2)) /\
  do_int_app (Mult) [Number n1;Number n2] = SOME (Number (n1 * n2)) /\
  do_int_app (Div) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 / n2))) /\
  do_int_app (Mod) [Number n1;Number n2] =
      (if n2 = 0 then NONE else SOME (Number (n1 % n2))) /\
  do_int_app (Less) [Number n1;Number n2] = SOME (Boolv (n1 < n2)) /\
  do_int_app (LessEq) [Number n1;Number n2] = SOME (Boolv (n1 <= n2)) /\
  do_int_app (Greater) [Number n1;Number n2] = SOME (Boolv (n1 > n2)) /\
  do_int_app (GreaterEq) [Number n1;Number n2] = SOME (Boolv (n1 >= n2)) /\
  do_int_app (Smallnum op) [Number i; Number j] =
    OPTION_MAP (\r. case r of INL n => Number n | INR b => Boolv b)
      (backendProps$bounded_smallnum_app NONE op i j) /\
  do_int_app (op:closLang$int_op) (vs:bvlSem$v list) = NONE -/
def do_int_app : int_op → List v → Option v
  | .Const n, [] => some (Number n)
  | .Add, [.Number n1, .Number n2] => some (Number (n1 + n2))
  | .Sub, [.Number n1, .Number n2] => some (Number (n1 - n2))
  | .Mult, [.Number n1, .Number n2] => some (Number (n1 * n2))
  | .Div, [.Number n1, .Number n2] => if n2 = 0 then none else some (Number (int_div n1 n2))
  | .Mod, [.Number n1, .Number n2] => if n2 = 0 then none else some (Number (int_mod n1 n2))
  | .Less, [.Number n1, .Number n2] => some (Boolv (n1 < n2))
  | .LessEq, [.Number n1, .Number n2] => some (Boolv (n1 ≤ n2))
  | .Greater, [.Number n1, .Number n2] => some (Boolv (n1 > n2))
  | .GreaterEq, [.Number n1, .Number n2] => some (Boolv (n1 ≥ n2))
  | .Smallnum o, [.Number i, .Number j] =>
      OPTION_MAP (fun r : Sum Int Prop => match r with | .inl n => Number n | .inr b => Boolv b)
        (backendProps.bounded_smallnum_app none o i j)
  | _, _ => none
/- HOL4: Definition do_word_app_def:
  (do_word_app (WordOpw W8 opw) [Number n1; Number n2] =
       (case some (w1:word8,w2:word8). n1 = &(w2n w1) ∧ n2 = &(w2n w2) of
        | NONE => NONE
        | SOME (w1,w2) => SOME (Number &(w2n (opw_lookup opw w1 w2))))) /\
  do_word_app (WordOpw W64 opw) [Word64 w1; Word64 w2] =
        SOME (Word64 (opw_lookup opw w1 w2)) /\
  do_word_app (WordTest W8 test) [Number n1; Number n2] =
       (if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
          (case test of
           | Equal       => SOME (Boolv (n1 = n2))
           | Compare cmp => SOME (Boolv (int_cmp cmp n1 n2))
           | _           => NONE)
        else NONE) /\
  do_word_app (WordShift W8 sh n) [Number i] =
       (case some (w:word8). i = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Number &(w2n (shift_lookup sh w n)))) /\
  do_word_app (WordShift W64 sh n) [Word64 w] =
       SOME (Word64 (shift_lookup sh w n)) /\
  do_word_app (WordShiftVar W8 sh) [Number i; Number n] =
       (case some (w:word8,count:word8). i = &(w2n w) /\ n = &(w2n count) of
        | NONE => NONE
        | SOME (w,count) => SOME (Number &(w2n (shift_lookup sh w (w2n count))))) /\
  do_word_app (WordShiftVar W64 sh) [Word64 w; Word64 count] =
       SOME (Word64 (shift_lookup sh w (w2n count))) /\
  do_word_app (WordFromInt) [Number i] =
       SOME (Word64 (i2w i)) /\
  do_word_app WordToInt [Word64 w] =
       SOME (Number (&(w2n w))) /\
  do_word_app (WordFromWord T) [Word64 w] =
       SOME (Number (&(w2n ((w2w:word64->word8) w)))) /\
  do_word_app (WordFromWord F) [Number n] =
       (case some (w:word8). n = &(w2n w) of
        | NONE => NONE
        | SOME w => SOME (Word64 (w2w w))) /\
  do_word_app (FP_top t_op) ws =
        (case ws of
         | [Word64 w1; Word64 w2; Word64 w3] =>
             (SOME (Word64 (fp_top_comp t_op w1 w2 w3)))
         | _ => NONE) /\
  do_word_app (FP_bop bop) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Word64 (fp_bop_comp bop w1 w2)))
         | _ => NONE) /\
  do_word_app (FP_uop uop) ws =
        (case ws of
         | [Word64 w] => (SOME (Word64 (fp_uop_comp uop w)))
         | _ => NONE) /\
  do_word_app (FP_cmp cmp) ws =
        (case ws of
         | [Word64 w1; Word64 w2] => (SOME (Boolv (fp_cmp_comp cmp w1 w2)))
         | _ => NONE) /\
  do_word_app (op:closLang$word_op) (vs:bvlSem$v list) = NONE -/
def do_word_app : word_op → List v → Option v
  | .WordOpw .W8 opw, [.Number n1, .Number n2] =>
      match option_some (fun p : word8 × word8 => n1 = (w2n p.1 : Int) ∧ n2 = (w2n p.2 : Int)) with
      | none => none
      | some (w1, w2) => some (Number (w2n (closSem.opw_lookup opw w1 w2) : Int))
  | .WordOpw .W64 opw, [.Word64 w1, .Word64 w2] => some (Word64 (closSem.opw_lookup opw w1 w2))
  | .WordTest .W8 test, [.Number n1, .Number n2] =>
      if 0 ≤ n1 ∧ n1 < 256 ∧ 0 ≤ n2 ∧ n2 < 256 then
        match test with
        | .Equal => some (Boolv (n1 = n2))
        | .Compare cmp => some (Boolv (semanticPrimitives.int_cmp cmp n1 n2))
        | _ => none
      else none
  | .WordShift .W8 sh n, [.Number i] =>
      match option_some (fun w : word8 => i = (w2n w : Int)) with
      | none => none
      | some w => some (Number (w2n (shift_lookup sh w n) : Int))
  | .WordShift .W64 sh n, [.Word64 w] => some (Word64 (shift_lookup sh w n))
  | .WordShiftVar .W8 sh, [.Number i, .Number n] =>
      match option_some (fun p : word8 × word8 => i = (w2n p.1 : Int) ∧ n = (w2n p.2 : Int)) with
      | none => none
      | some (w, count) => some (Number (w2n (shift_lookup sh w (w2n count)) : Int))
  | .WordShiftVar .W64 sh, [.Word64 w, .Word64 count] => some (Word64 (shift_lookup sh w (w2n count)))
  | .WordFromInt, [.Number i] => some (Word64 (i2w i))
  | .WordToInt, [.Word64 w] => some (Number (w2n w : Int))
  | .WordFromWord b, [.Word64 w] =>
      if b then some (Number (w2n (w2w w : word8) : Int)) else none
  | .WordFromWord b, [.Number n] =>
      if b then none else
        match option_some (fun w : word8 => n = (w2n w : Int)) with
        | none => none
        | some w => some (Word64 (w2w w))
  | .FP_top t_op, [.Word64 w1, .Word64 w2, .Word64 w3] => some (Word64 (fp_top_comp t_op w1 w2 w3))
  | .FP_bop bop, [.Word64 w1, .Word64 w2] => some (Word64 (fp_bop_comp bop w1 w2))
  | .FP_uop uop, [.Word64 w] => some (Word64 (fp_uop_comp uop w))
  | .FP_cmp cmp, [.Word64 w1, .Word64 w2] => some (Boolv (fp_cmp_comp cmp w1 w2))
  | _, _ => none
/- HOL4: Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v -/
inductive dest_thunk_ret where
  | BadRef
  | NotThunk
  | IsThunk : thunk_mode → v → dest_thunk_ret
  deriving Inhabited
export dest_thunk_ret (BadRef NotThunk IsThunk)

/- HOL4: (∀v v0 f. dest_thunk_ret_CASE BadRef v v0 f = v) ∧ (∀v v0 f. dest_thunk_ret_CASE NotThunk v v0 f = v0) ∧
  ∀a0 a1 v v0 f. dest_thunk_ret_CASE (IsThunk a0 a1) v v0 f = f a0 a1 -/
def dest_thunk_ret_CASE {α : Type} (x : dest_thunk_ret) (a a0 : α) (f : thunk_mode → v → α) : α :=
  match x with
  | .BadRef => a
  | .NotThunk => a0
  | .IsThunk m w => f m w

/- HOL4: dest_thunk_ret_size BadRef = 0 ∧ dest_thunk_ret_size NotThunk = 0 ∧
  ∀a0 a1. dest_thunk_ret_size (IsThunk a0 a1) = 1 + (thunk_mode_size a0 + v_size a1) -/
def dest_thunk_ret_size : dest_thunk_ret → Nat
  | .BadRef => 0
  | .NotThunk => 0
  | .IsThunk a0 a1 => 1 + (ast.thunk_mode_size a0 + v_size a1)
/- HOL4: Definition dest_thunk_def:
  dest_thunk (RefPtr b ptr) refs =
    (case FLOOKUP refs ptr of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk _ refs = NotThunk -/
def dest_thunk : v → fmap Nat (ref v) → dest_thunk_ret
  | .RefPtr b p,rs =>
    match FLOOKUP rs p with
    | none => BadRef
    | some (.Thunk m x) => if b then BadRef else IsThunk m x
    | _ => NotThunk
  | _,_ => NotThunk
/- HOL4: Definition bad_thunk_update_def:
  bad_thunk_update m v refs ⇔
    m = Evaluated ∧ dest_thunk v refs ≠ NotThunk -/
def bad_thunk_update (m : thunk_mode) (x : v) (rs : fmap Nat (ref v)) :=
  m = Evaluated ∧ dest_thunk x rs ≠ NotThunk
/- HOL4: Definition do_app_def:
  do_app op vs ^s =
    case (op,vs) of
    | (GlobOp (Global n),[]) =>
        (case get_global n s.globals of
         | SOME (SOME v) => Rval (v,s)
         | _ => Error)
    | (GlobOp (Global _),[Number i]) =>
        (if i < 0 then Error else
         case get_global (Num i + num_added_globals) s.globals of
         | SOME (SOME v) => Rval (v,s)
         | _ => Error)
    | (GlobOp (SetGlobal n),[v]) =>
        (case get_global n s.globals of
         | SOME _ => Rval (Unit,
             s with globals := (LUPDATE (SOME v) n s.globals))
         | _ => Error)
    | (GlobOp AllocGlobal,[Number i]) =>
        (if i < 0 then Error
         else Rval (Unit, s with globals := s.globals ++ REPLICATE (Num i) NONE))
    | (Install,vs) => do_install vs s
    | (BlockOp (Cons tag),xs) => Rval (Block tag xs, s)
    | (BlockOp (BoolTest test),[v1;v2]) =>
        (if (v1 ≠ Boolv T ∧ v1 ≠ Boolv F) then Error else
         if (v2 ≠ Boolv T ∧ v2 ≠ Boolv F) then Error else
           Rval (Boolv (v1 = v2), s))
    | (BlockOp BoolNot,[v1]) =>
        (if v1 = Boolv T then Rval (Boolv F, s) else
         if v1 = Boolv F then Rval (Boolv T, s) else Error)
    | (BlockOp (Build parts),[]) =>
        (let (v,rs) = do_build_const parts s.refs in Rval (v, s with refs := rs))
    | (BlockOp (ConsExtend tag),Block _ xs'::Number lower::Number len::Number tot::xs) =>
        if lower < 0 ∨ len < 0 ∨ lower + len > &LENGTH xs' ∨
           tot = 0 ∨ tot ≠ &LENGTH xs + len then
          Error
        else
          Rval (Block tag (xs++TAKE (Num len) (DROP (Num lower) xs')), s)
    | (BlockOp (ConsExtend tag),_) => Error
    | (MemOp El,[Block tag xs; Number i]) =>
        if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
    | (MemOp El,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (EL (Num i) xs, s)
             else Error)
         | _ => Error)
    | (BlockOp (ElemAt n),[Block tag xs]) =>
        if n < LENGTH xs then Rval (EL n xs, s) else Error
    | (BlockOp (ElemAt n),[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if n < LENGTH xs
             then Rval (EL n xs, s)
             else Error)
         | _ => Error)
    | (BlockOp ListAppend,[x1;x2]) =>
        (case (v_to_list x1, v_to_list x2) of
         | (SOME xs, SOME ys) => Rval (list_to_v (xs ++ ys),s)
         | _ => Error)
    | (BlockOp LengthBlock,[Block tag xs]) =>
        Rval (Number (&LENGTH xs), s)
    | (MemOp Length,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
          | SOME (ValueArray xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp LengthByte,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
          | SOME (ByteArray _ xs) =>
              Rval (Number (&LENGTH xs), s)
          | _ => Error)
    | (MemOp (RefByte F),[Number i;Number b]) =>
         if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
           let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
             Rval (RefPtr T ptr, s with refs := s.refs |+
               (ptr,ByteArray F (REPLICATE (Num i) (i2w b))))
         else Error
    | (MemOp RefArray,[Number i;v]) =>
        if 0 ≤ i then
          let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
            Rval (RefPtr T ptr, s with refs := s.refs |+
              (ptr,ValueArray (REPLICATE (Num i) v)))
         else Error
    | (MemOp (ScanByte neq),[Number start; Number end; Number b; RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray _ ws) =>
             if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∧
                0 ≤ b ∧ b < 256 then
               Rval (Number (&(if Num end ≤ Num start then Num end else Num start +
                 LENGTH (FST (SPLITP (\w. (w = i2w b) ⇔ ¬neq)
                   (DROP (Num start) (TAKE (Num end) ws)))))),s)
             else Error
         | _ => Error)
    | (MemOp DerefByte,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray _ ws) =>
            (if 0 ≤ i ∧ i < &LENGTH ws
             then Rval (Number (& (w2n (EL (Num i) ws))),s)
             else Error)
         | _ => Error)
    | (MemOp UpdateByte,[RefPtr _ ptr; Number i; Number b]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray f bs) =>
            (if 0 ≤ i ∧ i < &LENGTH bs ∧ (∃w:word8. b = & (w2n w))
             then
               Rval (Unit, s with refs := s.refs |+
                 (ptr, ByteArray f (LUPDATE (i2w b) (Num i) bs)))
             else Error)
         | _ => Error)
    | (MemOp DerefBit,[RefPtr _ ptr; Number i]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray _ ws) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH ws
             then Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8)),s)
             else Error)
         | _ => Error)
    | (MemOp UpdateBit,[RefPtr _ ptr; Number i; v]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray f bs) =>
            (if 0 ≤ i ∧ i < 8 * &LENGTH bs ∧ (v = Boolv T ∨ v = Boolv F)
             then
               Rval (Unit, s with refs := s.refs |+
                 (ptr, ByteArray f (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                             (EL (Num i DIV 8) bs))
                                            (Num i DIV 8) bs)))
             else Error)
         | _ => Error)
    | (MemOp ConcatByteVec,[lv]) =>
         (case
            (some wss. ∃ps.
              v_to_list lv = SOME (MAP (RefPtr T) ps) ∧
              MAP (FLOOKUP s.refs) ps = MAP (SOME o ByteArray T) wss)
          of SOME wss =>
            let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
              Rval (RefPtr T ptr, s with refs := s.refs |+
                       (ptr,ByteArray T (FLAT wss)))
          | _ => Error)
    | (BlockOp (FromList n),[lv]) =>
        (case v_to_list lv of
         | SOME vs => Rval (Block n vs, s)
         | _ => Error)
    | (MemOp FromListByte,[lv]) =>
        (case some ns. v_to_list lv = SOME (MAP (Number o $&) ns) ∧ EVERY (λn. n < 256) ns of
          | SOME ns => let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in
                         Rval (RefPtr T ptr, s with refs := s.refs |+
                           (ptr,ByteArray T (MAP n2w ns)))
          | NONE => Error)
    | (MemOp ToListByte,[RefPtr _ ptr]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ByteArray f bs) =>
            (Rval (list_to_v (MAP (\b. Number (& (w2n b))) bs), s))
         | _ => Error)
    | (MemOp (CopyWord F),[Block tag ws; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case FLOOKUP s.refs dst of
         | SOME (ValueArray ds) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ValueArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ValueArray ws), SOME (ValueArray ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ValueArray ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyWord T),[Block tag ws; Number srcoff; Number len]) =>
        (case copy_array (ws,srcoff) len NONE of
         | SOME ds => Rval (Block 0 ds, s)
         | NONE => Error)
    | (MemOp (CopyWord T),[RefPtr _ src; Number srcoff; Number len]) =>
        (case FLOOKUP s.refs src of
         | SOME (ValueArray ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds => Rval (Block 0 ds, s)
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte F),[RefPtr _ src; Number srcoff; Number len; RefPtr _ dst; Number dstoff]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ByteArray _ ws), SOME (ByteArray fl ds)) =>
           (case copy_array (ws,srcoff) len (SOME(ds,dstoff)) of
            | SOME ds => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray fl ds))
            | NONE => Error)
         | _ => Error)
    | (MemOp (CopyByte T),[RefPtr _ src; Number srcoff; Number len]) =>
       (case (FLOOKUP s.refs src) of
        | SOME (ByteArray _ ws) =>
           (case copy_array (ws,srcoff) len NONE of
            | SOME ds =>
              let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
              Rval (RefPtr T ptr, s with
                    refs := s.refs |+ (ptr, ByteArray T ds))
            | _ => Error)
        | _ => Error)
    | (MemOp XorByte,[RefPtr _ dst; RefPtr _ src]) =>
        (case (FLOOKUP s.refs src, FLOOKUP s.refs dst) of
         | (SOME (ByteArray _ ws), SOME (ByteArray fl ds)) =>
           (case xor_bytes ws ds of
            | SOME ds1 => Rval (Unit, s with refs := s.refs |+ (dst, ByteArray fl ds1))
            | NONE => Error)
         | _ => Error)
    | (MemOp (StringCmp b cmp),[RefPtr _ s1; RefPtr _ s2]) =>
        (case (FLOOKUP s.refs s1, FLOOKUP s.refs s2) of
         | (SOME (ByteArray _ ws1), SOME (ByteArray _ ws2)) =>
             (let s1 = implode (MAP (CHR o w2n) ws1) in
              let s2 = implode (MAP (CHR o w2n) ws2) in
                Rval (Boolv (semanticPrimitives$str_cmp b cmp s1 s2), s))
         | _ => Error)
    | (BlockOp (TagEq n),[Block tag xs]) =>
        Rval (Boolv (tag = n), s)
    | (BlockOp (LenEq l),[Block tag xs]) =>
        Rval (Boolv (LENGTH xs = l),s)
    | (BlockOp (TagLenEq n l),[Block tag xs]) =>
        Rval (Boolv (tag = n ∧ LENGTH xs = l),s)
    | (BlockOp (EqualConst p),[x1]) =>
        (case p of
         | Int i => (case x1 of Number j => Rval (Boolv (i = j), s) | _ => Error)
         | W64 i => (case x1 of Word64 j => Rval (Boolv (i = j), s) | _ => Error)
         | Str i => (case x1 of RefPtr _ p =>
                       (case FLOOKUP s.refs p of SOME (ByteArray T j) =>
                          Rval (Boolv (j = MAP (n2w ∘ ORD) (explode i)), s)
                        | _ => Error)
                     | _ => Error)
         | _ => Error)
    | (BlockOp PolyCompare,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n => Rval (Number n, s)
         | _ => Error)
    | (BlockOp Equal,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n => Rval (Boolv (n = 0), s)
         | _ => Error)
    | (BlockOp PtrEqual,[x1;x2]) =>
        (case do_cmp s.refs x1 x2 of
         | Cmp_val n =>
             Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
                   s with ptr_eq_oracle :=
                     (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
         | _ => Error)
    | (MemOp Ref,xs) =>
        let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
          Rval (RefPtr T ptr, s with refs := s.refs |+ (ptr,ValueArray xs))
    | (MemOp Update,[RefPtr _ ptr; Number i; x]) =>
        (case FLOOKUP s.refs ptr of
         | SOME (ValueArray xs) =>
            (if 0 <= i /\ i < & (LENGTH xs)
             then Rval (Unit, s with refs := s.refs |+
                              (ptr,ValueArray (LUPDATE x (Num i) xs)))
             else Error)
         | _ => Error)
    | (Label n,[]) =>
        if n IN domain s.code then Rval (CodePtr n, s) else Error
    | (IntOp (Smallnum smallop), [Number i; Number j; witness]) =>
        (case smallnum_witness_length s.refs witness of
           NONE => Error
         | SOME len =>
             case backendProps$bounded_smallnum_app (SOME len) smallop i j of
               NONE => Error
             | SOME (INL n) => Rval (Number n,s)
             | SOME (INR b) => Rval (Boolv b,s))
    | (IntOp intop, vs) =>
        (case do_int_app intop vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (WordOp wordop, vs) =>
        (case do_word_app wordop vs of
        | SOME res => Rval (res ,s)
        | _ => Error)
    | (FFI n, [RefPtr _ cptr; RefPtr _ ptr]) =>
        (case (FLOOKUP s.refs cptr, FLOOKUP s.refs ptr) of
         | SOME (ByteArray T cws), SOME (ByteArray F ws) =>
           (case call_FFI s.ffi (ExtCall n) cws ws of
            | FFI_return ffi' ws' =>
                Rval (Unit,
                      s with <| refs := s.refs |+ (ptr,ByteArray F ws')
                              ; ffi   := ffi'|>)
            | FFI_final outcome =>
                Rerr (Rabort (Rffi_error outcome)))
         | _ => Error)
    | (BlockOp BoundsCheckBlock,xs) =>
        (case xs of
         | [Block tag ys; Number i] =>
               Rval (Boolv (0 <= i /\ i < & LENGTH ys),s)
         | _ => Error)
    | (MemOp (BoundsCheckByte loose),xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case FLOOKUP s.refs ptr of
           | SOME (ByteArray _ ws) =>
               Rval (Boolv (0 <= i /\ (if loose then $<= else $<) i (& LENGTH ws)),s)
           | _ => Error)
         | _ => Error)
    | (MemOp BoundsCheckBit,xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case FLOOKUP s.refs ptr of
           | SOME (ByteArray _ ws) =>
               Rval (Boolv (0 <= i /\ i < 8 * & LENGTH ws),s)
           | _ => Error)
         | _ => Error)
    | (MemOp BoundsCheckArray,xs) =>
        (case xs of
         | [RefPtr _ ptr; Number i] =>
          (case FLOOKUP s.refs ptr of
           | SOME (ValueArray ws) =>
               Rval (Boolv (0 <= i /\ i < & LENGTH ws),s)
           | _ => Error)
         | _ => Error)
    | (MemOp ConfigGC,[Number _; Number _]) => (Rval (Unit, s))
    | (ThunkOp th_op, vs) =>
        (case (th_op,vs) of
         | (AllocThunk m, [v]) =>
             (if bad_thunk_update m v s.refs then Error else
              let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
                Rval (RefPtr F ptr, s with refs := s.refs |+ (ptr,Thunk m v)))
         | (UpdateThunk m, [RefPtr F ptr; v]) =>
             (if bad_thunk_update m v s.refs then Error else
              case FLOOKUP s.refs ptr of
              | SOME (Thunk NotEvaluated _) =>
                 Rval (Unit, s with refs := s.refs |+ (ptr,Thunk m v))
              | _ => Error)
         | _ => Error)
    | _ => Error -/
def do_app (op : op) (vs : List v) (s : state κ φ) : result (v × state κ φ) v :=
  let Error : result (v × state κ φ) v := bvlSem.Error
  let freshBytes : List word8 → result (v × state κ φ) v := fun bs =>
    let p := LEAST (fun p => p ∉ FDOM s.refs)
    Rval (RefPtr True p,{s with refs := FUPDATE s.refs (p,ByteArray True bs)})
  match op with
  | .Install => do_install vs s
  | .Label n => if vs = [] ∧ n ∈ sptree.domain s.code then Rval (CodePtr n,s) else Error
  | .GlobOp gop =>
    match gop, vs with
    | .Global n, [] =>
      match closSem.get_global n s.globals with
      | some (some x) => Rval (x, s)
      | _ => Error
    | .Global _, [.Number i] =>
      if i < 0 then Error else
        match closSem.get_global (Num i + clos_to_bvl.num_added_globals) s.globals with
        | some (some x) => Rval (x, s)
        | _ => Error
    | .SetGlobal n, [x] =>
      match closSem.get_global n s.globals with
      | some _ => Rval (Unit, { s with globals := LUPDATE (some x) n s.globals })
      | _ => Error
    | .AllocGlobal, [.Number i] =>
      if i < 0 then Error
      else Rval (Unit, { s with globals := s.globals ++ REPLICATE (Num i) none })
    | _, _ => Error
  | .BlockOp bop =>
    match bop, vs with
    | .Build ps, [] =>
      let (x,rs) := do_build_const ps s.refs
      Rval (x,{s with refs := rs})
    | .ElemAt n, [.RefPtr _ p] =>
      match FLOOKUP s.refs p with
      | some (.ValueArray xs) => if n < xs.length then Rval (EL n xs,s) else Error
      | _ => Error
    | .Cons tag, xs => Rval (Block tag xs, s)
    | .ConsExtend tag, .Block _ xs' :: .Number lower :: .Number len :: .Number tot :: xs =>
      if lower < 0 ∨ len < 0 ∨ (LENGTH xs' : Int) < lower + len ∨
          tot = 0 ∨ tot ≠ (LENGTH xs : Int) + len then Error
      else Rval (Block tag (xs ++ TAKE (Num len) (DROP (Num lower) xs')), s)
    | .BoolTest _, [v1, v2] =>
      if v1 ≠ Boolv True ∧ v1 ≠ Boolv False then Error else
      if v2 ≠ Boolv True ∧ v2 ≠ Boolv False then Error else
        Rval (Boolv (v1 = v2), s)
    | .BoolNot, [v1] =>
      if v1 = Boolv True then Rval (Boolv False, s) else
      if v1 = Boolv False then Rval (Boolv True, s) else Error
    | .ElemAt n, [.Block _ xs] => if n < LENGTH xs then Rval (EL n xs, s) else Error
    | .ListAppend, [x1, x2] =>
      match v_to_list x1, v_to_list x2 with
      | some xs, some ys => Rval (list_to_v (xs ++ ys), s)
      | _, _ => Error
    | .LengthBlock, [.Block _ xs] => Rval (Number (LENGTH xs : Int), s)
    | .FromList n, [lv] =>
      match v_to_list lv with
      | some ws => Rval (Block n ws, s)
      | none => Error
    | .TagEq n, [.Block tag _] => Rval (Boolv (tag = n), s)
    | .LenEq l, [.Block _ xs] => Rval (Boolv (LENGTH xs = l), s)
    | .TagLenEq n l, [.Block tag xs] => Rval (Boolv (tag = n ∧ LENGTH xs = l), s)
    | .EqualConst p, [x1] =>
      match p, x1 with
      | .Int i, .Number j => Rval (Boolv (i = j), s)
      | .W64 i, .Word64 j => Rval (Boolv (i = j), s)
      | .Str i, .RefPtr _ p =>
        match FLOOKUP s.refs p with
        | some (.ByteArray b j) => if b then Rval (Boolv (j = MAP (n2w ∘ ORD) (mlstring.explode i)),s) else Error
        | _ => Error
      | _, _ => Error
    | .PolyCompare, [x1, x2] =>
      match do_cmp s.refs x1 x2 with
      | .Cmp_val n => Rval (Number n, s)
      | _ => Error
    | .Equal, [x1, x2] =>
      match do_cmp s.refs x1 x2 with
      | .Cmp_val n => Rval (Boolv (n = 0), s)
      | _ => Error
    | .PtrEqual, [x1, x2] =>
      match do_cmp s.refs x1 x2 with
      | .Cmp_val n =>
        Rval (Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0),
          { s with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle })
      | _ => Error
    | .BoundsCheckBlock, [.Block _ ys, .Number i] =>
      Rval (Boolv (0 ≤ i ∧ i < (LENGTH ys : Int)), s)
    | _, _ => Error
  | .MemOp mop =>
    match mop, vs with
    | .El, [.Block _ xs, .Number i] =>
      if 0 ≤ i ∧ Num i < LENGTH xs then Rval (EL (Num i) xs, s) else Error
    | .El, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) =>
        if 0 ≤ i ∧ i < (LENGTH xs : Int) then Rval (EL (Num i) xs, s) else Error
      | _ => Error
    | .Length, [.RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) => Rval (Number (LENGTH xs : Int), s)
      | _ => Error
    | .LengthByte, [.RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray _ xs) => Rval (Number (LENGTH xs : Int), s)
      | _ => Error
    | .RefByte immutable, [.Number i, .Number b] =>
      if immutable then Error else
      if 0 ≤ i ∧ (∃ w : word8, b = (w2n w : Int)) then
        let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
        Rval (RefPtr True ptr,
          { s with refs := FUPDATE s.refs (ptr, ByteArray False (REPLICATE (Num i) (i2w b))) })
      else Error
    | .RefArray, [.Number i, x] =>
      if 0 ≤ i then
        let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
        Rval (RefPtr True ptr,
          { s with refs := FUPDATE s.refs (ptr, ValueArray (REPLICATE (Num i) x)) })
      else Error
    | .ScanByte neq, [.Number start, .Number stop, .Number b, .RefPtr _ ptr] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray _ ws) =>
        if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ stop ∧ stop ≤ (LENGTH ws : Int) ∧
            0 ≤ b ∧ b < 256 then
          Rval (Number ((if Num stop ≤ Num start then Num stop else Num start +
            LENGTH (SPLITP (fun w => (w = i2w b) ↔ ¬ neq)
              (DROP (Num start) (TAKE (Num stop) ws))).1 : Nat) : Int), s)
        else Error
      | _ => Error
    | .DerefByte, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray _ ws) =>
        if 0 ≤ i ∧ i < (LENGTH ws : Int) then Rval (Number (w2n (EL (Num i) ws) : Int), s) else Error
      | _ => Error
    | .UpdateByte, [.RefPtr _ ptr, .Number i, .Number b] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray f bs) =>
        if 0 ≤ i ∧ i < (LENGTH bs : Int) ∧ (∃ w : word8, b = (w2n w : Int)) then
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ByteArray f (LUPDATE (i2w b) (Num i) bs)) })
        else Error
      | _ => Error
    | .DerefBit, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray _ ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8)), s)
        else Error
      | _ => Error
    | .UpdateBit, [.RefPtr _ ptr, .Number i, x] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray f bs) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH bs : Int) ∧ (x = Boolv True ∨ x = Boolv False) then
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ByteArray f
            (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) bs)) (Num i / 8) bs)) })
        else Error
      | _ => Error
    | .ConcatByteVec, [lv] =>
      match option_some (fun wss : List (List word8) => ∃ ps : List Nat,
          v_to_list lv = some (ps.map (RefPtr True)) ∧
          ps.map (FLOOKUP s.refs) = wss.map (some ∘ ByteArray True)) with
      | some wss => freshBytes wss.flatten
      | none => Error
    | .FromListByte, [lv] =>
      match option_some (fun ns : List Nat =>
          v_to_list lv = some (MAP (fun n : Nat => Number (n : Int)) ns) ∧ EVERY (fun n => n < 256) ns) with
      | some ns => freshBytes (MAP n2w ns)
      | none => Error
    | .ToListByte, [.RefPtr _ p] =>
      match FLOOKUP s.refs p with
      | some (.ByteArray _ bs) => Rval (list_to_v (MAP (fun b => Number (w2n b : Int)) bs),s)
      | _ => Error
    | .CopyWord fresh, [.Block _ ws, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs dst with
      | some (.ValueArray ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ValueArray ds) })
        | none => Error
      | _ => Error
    | .CopyWord fresh,
        [.RefPtr _ src, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs src, FLOOKUP s.refs dst with
      | some (.ValueArray ws), some (.ValueArray ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ValueArray ds) })
        | none => Error
      | _, _ => Error
    | .CopyWord fresh, [.Block _ ws, .Number srcoff, .Number len] =>
      if fresh then
        match copy_array (ws, srcoff) len none with
        | some ds => Rval (Block 0 ds, s)
        | none => Error
      else Error
    | .CopyWord fresh, [.RefPtr _ src, .Number srcoff, .Number len] =>
      if fresh then
        match FLOOKUP s.refs src with
        | some (.ValueArray ws) =>
          match copy_array (ws, srcoff) len none with
          | some ds => Rval (Block 0 ds, s)
          | none => Error
        | _ => Error
      else Error
    | .CopyByte fresh,
        [.RefPtr _ src, .Number srcoff, .Number len, .RefPtr _ dst, .Number dstoff] =>
      if fresh then Error else
      match FLOOKUP s.refs src, FLOOKUP s.refs dst with
      | some (.ByteArray _ ws), some (.ByteArray f ds) =>
        match copy_array (ws, srcoff) len (some (ds, dstoff)) with
        | some ds => Rval (Unit, { s with refs := FUPDATE s.refs (dst, ByteArray f ds) })
        | none => Error
      | _, _ => Error
    | .CopyByte fresh, [.RefPtr _ src, .Number srcoff, .Number len] =>
      if fresh then
        match FLOOKUP s.refs src with
        | some (.ByteArray _ ws) =>
          match copy_array (ws, srcoff) len none with
          | some ds => freshBytes ds
          | none => Error
        | _ => Error
      else Error
    | .XorByte, [.RefPtr _ dst, .RefPtr _ src] =>
      match FLOOKUP s.refs src, FLOOKUP s.refs dst with
      | some (.ByteArray _ ws),some (.ByteArray f ds) =>
        match xor_bytes ws ds with
        | some ds1 => Rval (Unit,{s with refs := FUPDATE s.refs (dst,ByteArray f ds1)})
        | none => Error
      | _,_ => Error
    | .StringCmp b cmp, [.RefPtr _ p, .RefPtr _ q] =>
      match FLOOKUP s.refs p,FLOOKUP s.refs q with
      | some (.ByteArray _ x),some (.ByteArray _ y) =>
        Rval (Boolv (semanticPrimitives.str_cmp b cmp (bytes_to_mlstring x) (bytes_to_mlstring y)),s)
      | _,_ => Error
    | .Ref, xs =>
      let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
      Rval (RefPtr True ptr, { s with refs := FUPDATE s.refs (ptr, ValueArray xs) })
    | .Update, [.RefPtr _ ptr, .Number i, x] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) =>
        if 0 ≤ i ∧ i < (LENGTH xs : Int) then
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ValueArray (LUPDATE x (Num i) xs)) })
        else Error
      | _ => Error
    | .BoundsCheckByte loose, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray _ ws) =>
        Rval (Boolv (0 ≤ i ∧ (if loose then i ≤ (LENGTH ws : Int) else i < (LENGTH ws : Int))), s)
      | _ => Error
    | .BoundsCheckBit, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ByteArray _ ws) => Rval (Boolv (0 ≤ i ∧ i < 8 * (LENGTH ws : Int)), s)
      | _ => Error
    | .BoundsCheckArray, [.RefPtr _ ptr, .Number i] =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray ws) => Rval (Boolv (0 ≤ i ∧ i < (LENGTH ws : Int)), s)
      | _ => Error
    | .ConfigGC, [.Number _, .Number _] => Rval (Unit, s)
    | _, _ => Error
  | .IntOp (.Smallnum smallop) =>
    match vs with
    | [.Number i, .Number j, witness] =>
      match smallnum_witness_length s.refs witness with
      | none => Error
      | some len =>
        match backendProps.bounded_smallnum_app (some len) smallop i j with
        | none => Error
        | some (.inl n) => Rval (Number n, s)
        | some (.inr b) => Rval (Boolv b, s)
    | vs =>
      match do_int_app (.Smallnum smallop) vs with
      | some res => Rval (res, s)
      | none => Error
  | .IntOp iop =>
    match do_int_app iop vs with
    | some res => Rval (res, s)
    | none => Error
  | .WordOp wop =>
    match do_word_app wop vs with
    | some res => Rval (res, s)
    | none => Error
  | .FFI n =>
    match vs with
    | [.RefPtr _ p, .RefPtr _ ptr] =>
      match FLOOKUP s.refs p,FLOOKUP s.refs ptr with
      | some (.ByteArray b conf),some (.ByteArray f ws) =>
        if ¬b ∨ f then Error else
        match call_FFI s.ffi (ExtCall n) conf ws with
        | .FFI_return ffi' ws' =>
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, ByteArray False ws'), ffi := ffi' })
        | .FFI_final oc => Rerr (Rabort (Rffi_error oc))
      | _,_ => Error
    | _ => Error
  | .ThunkOp th_op =>
    match th_op, vs with
    | .AllocThunk m, [x] =>
      if bad_thunk_update m x s.refs then Error else
        let ptr := LEAST (fun ptr => ¬ (ptr ∈ FDOM s.refs))
        Rval (RefPtr False ptr, { s with refs := FUPDATE s.refs (ptr, .Thunk m x) })
    | .UpdateThunk m, [.RefPtr b ptr, x] =>
      if b then Error else
      if bad_thunk_update m x s.refs then Error else
        match FLOOKUP s.refs ptr with
        | some (.Thunk .NotEvaluated _) =>
          Rval (Unit, { s with refs := FUPDATE s.refs (ptr, .Thunk m x) })
        | _ => Error
    | _, _ => Error

/- HOL4: Definition dec_clock_def:
  dec_clock n s = s with clock := s.clock - n -/
def dec_clock (n : Nat) (s : state κ φ) : state κ φ := { s with clock := s.clock - n }
/- HOL4: Definition find_code_def:
  (find_code (SOME p) args code =
     case lookup p code of
     | NONE => NONE
     | SOME (arity,exp,md) => if LENGTH args = arity then SOME (args,exp)
                                                  else NONE) /\
  (find_code NONE args code =
     if args = [] then NONE else
       case LAST args of
       | CodePtr loc =>
           (case sptree$lookup loc code of
            | NONE => NONE
            | SOME (arity,exp,md) => if LENGTH args = arity + 1
                                  then SOME (FRONT args,exp)
                                  else NONE)
       | other => NONE) -/
def find_code {α β : Type} (p : Option Nat) (args : List v) (code : spt (Nat × α × β)) : Option (List v × α) :=
  match p with
  | some l =>
    match sptree.lookup l code with
    | some (n,x,_) => if args.length = n then some (args,x) else none
    | none => none
  | none =>
    if args = [] then none else
    match LAST args with
    | .CodePtr l =>
      match sptree.lookup l code with
      | some (n,x,_) => if args.length = n+1 then some (FRONT args,x) else none
      | none => none
    | _ => none
/- HOL4: Definition fix_clock_def:
  fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock) -/
def fix_clock {κ' φ' α : Type} (s : state κ φ) (x : α × state κ' φ') : α × state κ' φ' :=
  (x.1, { x.2 with clock := min s.clock x.2.clock })

namespace Aux

theorem clock_bound {α : Type} {s s' : state κ φ} {x : α × state κ φ} {r : α}
    (h : fix_clock s x = (r, s')) : s'.clock ≤ s.clock := by
  have he := congrArg (fun p => p.2.clock) h
  simp only [fix_clock] at he
  omega

theorem positive (xs : List exp) : 0 < sizeOf xs := by cases xs <;> simp <;> omega

theorem smaller {a b c d : Nat} (h : a ≤ c) (k : b < d) :
    Prod.Lex (· < ·) (· < ·) (a,b) (c,d) := by
  cases Nat.eq_or_lt_of_le h with
  | inl he => subst c; exact Prod.Lex.right _ k
  | inr ht => exact Prod.Lex.left _ _ ht
end Aux

set_option maxRecDepth 4096
/- HOL4: Definition evaluate_def:
  (evaluate ([],env,^s) = (Rval [],s)) /\
  (evaluate (x::y::xs,env,s) =
     case fix_clock s (evaluate ([x],env,s)) of
     | (Rval v1,s1) =>
         (case evaluate (y::xs,env,s1) of
          | (Rval vs,s2) => (Rval (HD v1::vs),s2)
          | res => res)
     | res => res) /\
  (evaluate ([Var n],env,s) =
     if n < LENGTH env then (Rval [EL n env],s) else (Rerr(Rabort Rtype_error),s)) /\
  (evaluate ([If x1 x2 x3],env,s) =
     case fix_clock s (evaluate ([x1],env,s)) of
     | (Rval vs,s1) =>
          if Boolv T = HD vs then evaluate([x2],env,s1) else
          if Boolv F = HD vs then evaluate([x3],env,s1) else
            (Rerr(Rabort Rtype_error),s1)
     | res => res) /\
  (evaluate ([Let xs x2],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s1) => evaluate ([x2],vs++env,s1)
     | res => res) /\
  (evaluate ([Raise x1],env,s) =
     case evaluate ([x1],env,s) of
     | (Rval vs,s) => (Rerr(Rraise (HD vs)),s)
     | res => res) /\
  (evaluate ([Handle x1 x2],env,s1) =
     case fix_clock s1 (evaluate ([x1],env,s1)) of
     | (Rerr(Rraise v),s) => evaluate ([x2],v::env,s)
     | res => res) /\
  (evaluate ([Op op xs],env,s) =
     case fix_clock s (evaluate (xs,env,s)) of
     | (Rval vs,s) =>
         (case do_app op (REVERSE vs) s of
          | Rerr err => (Rerr err,s)
          | Rval (v,s) => (Rval [v],s))
     | res => res) /\
  (evaluate ([Tick x],env,s) =
     if s.clock = 0 then (Rerr(Rabort Rtimeout_error),s)
     else evaluate ([x],env,dec_clock 1 s)) /\
  (evaluate ([Force force_loc n],env,s) =
     if ~(n < LENGTH env) then (Rerr(Rabort Rtype_error),s) else
       let thunk_v = EL n env in
         case dest_thunk thunk_v s.refs of
         | BadRef => (Rerr (Rabort Rtype_error),s)
         | NotThunk => (Rerr (Rabort Rtype_error),s)
         | IsThunk Evaluated v => (Rval [v],s)
         | IsThunk NotEvaluated f =>
             (case find_code (SOME force_loc) [thunk_v; f] s.code of
              | NONE => (Rerr(Rabort Rtype_error),s)
              | SOME (args,exp) =>
                  if s.clock = 0 then
                    (Rerr(Rabort Rtimeout_error),s with clock := 0)
                  else
                    evaluate ([exp],args,dec_clock 1 s))) /\
  (evaluate ([Call ticks dest xs],env,s1) =
     case fix_clock s1 (evaluate (xs,env,s1)) of
     | (Rval vs,s) =>
         (case find_code dest vs s.code of
          | NONE => (Rerr(Rabort Rtype_error),s)
          | SOME (args,exp) =>
              if s.clock < ticks + 1 then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
                  evaluate ([exp],args,dec_clock (ticks + 1) s))
     | res => res) -/
def evaluate : List exp × List v × state κ φ → result (List v) v × state κ φ
  | ([], _, s) => (Rval [], s)
  | (x :: y :: xs, env, s) =>
    match h : fix_clock s (evaluate ([x], env, s)) with
    | (.Rval v1, s1) =>
      match evaluate (y :: xs, env, s1) with
      | (.Rval vs, s2) => (Rval (HD v1 :: vs), s2)
      | res => res
    | res => res
  | ([.Var n], env, s) =>
    if n < LENGTH env then (Rval [EL n env], s) else (Rerr (Rabort Rtype_error), s)
  | ([.If x1 x2 x3], env, s) =>
    match h : fix_clock s (evaluate ([x1], env, s)) with
    | (.Rval vs, s1) =>
      if Boolv True = HD vs then evaluate ([x2], env, s1) else
      if Boolv False = HD vs then evaluate ([x3], env, s1) else
        (Rerr (Rabort Rtype_error), s1)
    | res => res
  | ([.Let xs x2], env, s) =>
    match h : fix_clock s (evaluate (xs, env, s)) with
    | (.Rval vs, s1) => evaluate ([x2], vs ++ env, s1)
    | res => res
  | ([.Raise x1], env, s) =>
    match evaluate ([x1], env, s) with
    | (.Rval vs, s) => (Rerr (Rraise (HD vs)), s)
    | res => res
  | ([.Handle x1 x2], env, s1) =>
    match h : fix_clock s1 (evaluate ([x1], env, s1)) with
    | (.Rerr (.Rraise x), s) => evaluate ([x2], x :: env, s)
    | res => res
  | ([.Op op xs], env, s) =>
    match h : fix_clock s (evaluate (xs, env, s)) with
    | (.Rval vs, s) =>
      match do_app op (REVERSE vs) s with
      | .Rerr err => (Rerr err,s)
      | .Rval (x,s) => (Rval [x],s)
    | res => res
  | ([.Tick x],env,s) =>
    if h : s.clock = 0 then (Rerr (Rabort Rtimeout_error),s)
    else evaluate ([x],env,dec_clock 1 s)
  | ([.Force loc n],env,s) =>
    if ¬ n < env.length then (Rerr (Rabort Rtype_error),s) else
    let w := EL n env
    match dest_thunk w s.refs with
    | .IsThunk .Evaluated x => (Rval [x],s)
    | .IsThunk .NotEvaluated f =>
      match find_code (some loc) [w,f] s.code with
      | none => (Rerr (Rabort Rtype_error),s)
      | some (args,x) =>
        if h : s.clock = 0 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
        else evaluate ([x],args,dec_clock 1 s)
    | _ => (Rerr (Rabort Rtype_error),s)
  | ([.Call ticks dest xs],env,s1) =>
    match h : fix_clock s1 (evaluate (xs,env,s1)) with
    | (.Rval vs,s) =>
      match find_code dest vs s.code with
      | none => (Rerr (Rabort Rtype_error),s)
      | some (args,x) =>
        if h' : s.clock < ticks+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
        else evaluate ([x],args,dec_clock (ticks+1) s)
    | res => res
termination_by p => (p.2.2.clock,sizeOf p.1)
decreasing_by
  all_goals
    try have pos := Aux.positive xs
    try have bound := Aux.clock_bound h
    try simp only [dec_clock, List.cons.sizeOf_spec, List.nil.sizeOf_spec, bvl.exp.If.sizeOf_spec,
      bvl.exp.Let.sizeOf_spec, bvl.exp.Handle.sizeOf_spec, bvl.exp.Call.sizeOf_spec,
      bvl.exp.Op.sizeOf_spec, bvl.exp.Raise.sizeOf_spec, bvl.exp.Tick.sizeOf_spec]
    first | (apply Prod.Lex.left; omega) | (apply Aux.smaller <;> omega)
/- HOL4: Definition initial_state_def:
  initial_state ffi code co cc pe k = <|
    clock := k;
    ffi := ffi;
    code := code;
    compile := cc;
    compile_oracle := co;
    globals := [];
    refs := FEMPTY;
    ptr_eq_oracle := pe
  |> -/
def initial_state (io : ffi_state φ) (code : Code) (co : CO κ) (cc : CC κ) (pe : Nat → Nat → Prop) (k : Nat) :
    state κ φ := ⟨[],FEMPTY,k,cc,co,code,io,pe⟩
/- HOL4: Definition semantics_def:
  semantics init_ffi code co cc pe start =
  let es = [Call 0 (SOME start) []] in
  let init = initial_state init_ffi code co cc pe in
    if ∃k. FST (evaluate (es,[],init k)) = Rerr (Rabort Rtype_error)
      then Fail
    else
    case some res.
      ∃k s r outcome.
        evaluate (es,[],init k) = (r,s) ∧
        (case r of
         | Rerr (Rabort Rtimeout_error) => F
         | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
         | _ => outcome = Success) ∧
        res = Terminate outcome s.ffi.io_events
    of SOME res => res
     | NONE =>
       Diverge
         (build_lprefix_lub
           (IMAGE (λk. fromList
              (SND (evaluate (es,[],init k))).ffi.io_events) UNIV)) -/
def semantics (io : ffi_state φ) (code : Code) (co : CO κ) (cc : CC κ) (pe : Nat → Nat → Prop) (start : Nat) : behaviour :=
  let es := [Call 0 (some start) []]
  let st := initial_state io code co cc pe
  if ∃ k, (evaluate (es, [], st k)).1 = Rerr (Rabort Rtype_error) then Fail
  else
    match option_some (fun res => ∃ (k : Nat) (r : result (List v) v) (s : state κ φ) (oc : outcome),
      evaluate (es, [], st k) = (r, s) ∧
      (match r with
       | .Rerr (.Rabort .Rtimeout_error) => False
       | .Rerr (.Rabort (.Rffi_error e)) => oc = FFI_outcome e
       | _ => oc = Success) ∧ res = Terminate oc s.ffi.io_events) with
    | some res => res
    | none => Diverge (build_lprefix_lub
        (IMAGE (fun k => llist.fromList (evaluate (es, [], st k)).2.ffi.io_events) UNIV))

/- HOL4: (!n. do_int_app (Const n) vs = SOME res ==>
    vs = [] /\ res = Number n) /\
  (do_int_app (Add) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Number (n1 + n2)) /\
  (do_int_app (Sub) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Number (n1 - n2)) /\
  (do_int_app (Mult) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Number (n1 * n2)) /\
  (do_int_app (Div) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ n2 ≠ 0 ∧ res = Number (n1 / n2)) /\
  (do_int_app (Mod) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ n2 ≠ 0 ∧ res = Number (n1 % n2)) /\
  (do_int_app (Less) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 < n2)) /\
  (do_int_app (LessEq) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 <= n2)) /\
  (do_int_app (Greater) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 > n2)) /\
  (do_int_app (GreaterEq) vs = SOME res ==>
    ?n1 n2. vs = [Number n1;Number n2] /\ res = Boolv (n1 >= n2)) -/
theorem do_int_app_eq_some (vs : List v) (res : v) :
    (∀n, do_int_app (.Const n) vs = some res → vs = [] ∧ res = Number n) ∧
      (do_int_app .Add vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Number (n1 + n2)) ∧
      (do_int_app .Sub vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Number (n1 - n2)) ∧
      (do_int_app .Mult vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Number (n1 * n2)) ∧
      (do_int_app .Div vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ n2 ≠ 0 ∧ res = Number (int_div n1 n2)) ∧
      (do_int_app .Mod vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ n2 ≠ 0 ∧ res = Number (int_mod n1 n2)) ∧
      (do_int_app .Less vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Boolv (n1 < n2)) ∧
      (do_int_app .LessEq vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Boolv (n1 ≤ n2)) ∧
      (do_int_app .Greater vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Boolv (n1 > n2)) ∧
      (do_int_app .GreaterEq vs = some res → ∃n1 n2, vs = [Number n1, Number n2] ∧ res = Boolv (n1 ≥ n2)) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z,zs⟩⟩⟩
  · simp [do_int_app]
    intro n h
    exact h.symm
  · cases x <;> simp [do_int_app]
  · cases x <;> cases y <;> simp [do_int_app, and_assoc]
    repeat' apply And.intro
    all_goals intros; repeat' apply And.intro
    all_goals first | assumption | exact Eq.symm ‹_›
  · cases x <;> cases y <;> simp [do_int_app]

/- HOL4: fix_clock s x = (res,s1) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {κ' φ' α : Type} (s : state κ φ) (x : α × state κ' φ') (res : α) (s1 : state κ' φ') :
    fix_clock s x = (res,s1) → s1.clock ≤ s.clock := by
  rcases x with ⟨r,t⟩
  intro h
  have hh := congrArg (fun p : α × state κ' φ' => p.2.clock) h
  change min s.clock t.clock = s1.clock at hh
  rw [← hh]
  exact Nat.min_le_left _ _

/- HOL4: (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (op_CASE x f f0 f1 f2 f3 f4 f5 v f6 = v' ⇔
   (∃n. x = Label n ∧ f n = v') ∨ (∃m. x = FFI m ∧ f0 m = v') ∨ (∃i. x = IntOp i ∧ f1 i = v') ∨
   (∃w. x = WordOp w ∧ f2 w = v') ∨ (∃b. x = BlockOp b ∧ f3 b = v') ∨ (∃g. x = GlobOp g ∧ f4 g = v') ∨
   (∃m. x = MemOp m ∧ f5 m = v') ∨ x = Install ∧ v = v' ∨ ∃t. x = ThunkOp t ∧ f6 t = v') ∧
  (v_CASE x f f0 f1 f2 f3 = v ⇔
   (∃i. x = Number i ∧ f i = v) ∨ (∃c. x = Word64 c ∧ f0 c = v) ∨ (∃n l. x = Block n l ∧ f1 n l = v) ∨
   (∃n. x = CodePtr n ∧ f2 n = v) ∨ ∃b n. x = RefPtr b n ∧ f3 b n = v) ∧
  (ref_CASE x f f0 f1 f2 = v ⇔
   (∃l. x = ValueArray l ∧ f l = v) ∨ (∃b l. x = ByteArray b l ∧ f0 b l = v) ∨ (∃t a. x = Thunk t a ∧ f1 t a = v) ∨
   ∃n b l a l0. x = MutBlock n b l a l0 ∧ f2 n b l a l0 = v) ∧
  (word_op_CASE x f f0 f1 f2 v v0 f3 f4 f5 f6 f7 = v' ⇔
   (∃w o'. x = WordOpw w o' ∧ f w o' = v') ∨ (∃w s n. x = WordShift w s n ∧ f0 w s n = v') ∨
   (∃w s. x = WordShiftVar w s ∧ f1 w s = v') ∨ (∃w t. x = WordTest w t ∧ f2 w t = v') ∨ x = WordFromInt ∧ v = v' ∨
   x = WordToInt ∧ v0 = v' ∨ (∃b. x = WordFromWord b ∧ f3 b = v') ∨ (∃f'. x = FP_cmp f' ∧ f4 f' = v') ∨
   (∃f'. x = FP_uop f' ∧ f5 f' = v') ∨ (∃f'. x = FP_bop f' ∧ f6 f' = v') ∨ ∃f'. x = FP_top f' ∧ f7 f' = v') ∧
  (block_op_CASE x f f0 f1 f2 f3 v f4 v0 v1 f5 f6 v2 f7 v3 v4 v5 f8 f9 = v' ⇔
   (∃n. x = Cons n ∧ f n = v') ∨ (∃n. x = ElemAt n ∧ f0 n = v') ∨ (∃n n0. x = TagLenEq n n0 ∧ f1 n n0 = v') ∨
   (∃n. x = LenEq n ∧ f2 n = v') ∨ (∃n. x = TagEq n ∧ f3 n = v') ∨ x = LengthBlock ∧ v = v' ∨
   (∃t. x = BoolTest t ∧ f4 t = v') ∨ x = BoolNot ∧ v0 = v' ∨ x = BoundsCheckBlock ∧ v1 = v' ∨
   (∃n. x = ConsExtend n ∧ f5 n = v') ∨ (∃n. x = FromList n ∧ f6 n = v') ∨ x = ListAppend ∧ v2 = v' ∨
   (∃c. x = Constant c ∧ f7 c = v') ∨ x = Equal ∧ v3 = v' ∨ x = PolyCompare ∧ v4 = v' ∨ x = PtrEqual ∧ v5 = v' ∨
   (∃c. x = EqualConst c ∧ f8 c = v') ∨ ∃l. x = Build l ∧ f9 l = v') ∧
  (glob_op_CASE x f f0 v v0 v1 = v' ⇔
   (∃n. x = Global n ∧ f n = v') ∨ (∃n. x = SetGlobal n ∧ f0 n = v') ∨ x = AllocGlobal ∧ v = v' ∨
   x = GlobalsPtr ∧ v0 = v' ∨ x = SetGlobalsPtr ∧ v1 = v') ∧
  (mem_op_CASE x v v0 v1 v2 v3 f v4 f0 v5 v6 v7 v8 v9 f1 f2 v10 v11 v12 v13 f3 v14 v15 v16 f4 f5 v17 v18 v19 = v' ⇔
   x = Ref ∧ v = v' ∨ x = Update ∧ v0 = v' ∨ x = El ∧ v1 = v' ∨ x = Length ∧ v2 = v' ∨ x = LengthByte ∧ v3 = v' ∨
   (∃b. x = RefByte b ∧ f b = v') ∨ x = RefArray ∧ v4 = v' ∨ (∃b. x = ScanByte b ∧ f0 b = v') ∨
   x = DerefByte ∧ v5 = v' ∨ x = UpdateByte ∧ v6 = v' ∨ x = DerefBit ∧ v7 = v' ∨ x = UpdateBit ∧ v8 = v' ∨
   x = ConcatByteVec ∧ v9 = v' ∨ (∃b. x = CopyWord b ∧ f1 b = v') ∨ (∃b. x = CopyByte b ∧ f2 b = v') ∨
   x = FromListByte ∧ v10 = v' ∨ x = ToListByte ∧ v11 = v' ∨ x = LengthByteVec ∧ v12 = v' ∨
   x = DerefByteVec ∧ v13 = v' ∨ (∃b o'. x = StringCmp b o' ∧ f3 b o' = v') ∨ x = XorByte ∧ v14 = v' ∨
   x = BoundsCheckArray ∧ v15 = v' ∨ x = BoundsCheckBit ∧ v16 = v' ∨ (∃b. x = BoundsCheckByte b ∧ f4 b = v') ∨
   (∃n n0. x = MutCons n n0 ∧ f5 n n0 = v') ∨ x = UpdateCons ∧ v17 = v' ∨ x = FinaliseCons ∧ v18 = v' ∨
   x = ConfigGC ∧ v19 = v') ∧ ((case x of W8 => v0 | W64 => v1) = v ⇔ x = W8 ∧ v0 = v ∨ x = W64 ∧ v1 = v) ∧
  (cmp_result_CASE x f v = v' ⇔ (∃i. x = Cmp_val i ∧ f i = v') ∨ x = Cmp_type_error ∧ v = v') ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) -/
theorem case_eq_thms {α β γ : Type} (pair_p : α × β) (pair_f : α → β → γ) (pair_v : γ) (cond_x : Prop) (cond_t1 : α)
    (cond_t2 : α) (cond_v : α) (list_x : List α) (list_f : α → List α → β) (list_v : β)
    (list_vNext : β) (opt_x : Option α) (opt_f : α → β) (op_x : op) (op_f : Nat → α)
    (op_f0 : mlstring.mlstring → α) (op_f1 : int_op → α) (op_f2 : word_op → α)
    (op_f3 : closLang.block_op → α) (op_f4 : closLang.glob_op → α) (op_f5 : closLang.mem_op → α)
    (op_f6 : ast.thunk_op → α) (op_vNext : α) (val_x : bvlSem.v) (val_f : Int → α)
    (val_f0 : word64 → α) (val_f1 : Nat → List bvlSem.v → α) (val_f2 : Nat → α)
    (val_f3 : Prop → Nat → α) (ref_x : ref α) (ref_f : List α → β)
    (ref_f0 : Prop → List word8 → β) (ref_f1 : thunk_mode → α → β)
    (ref_f2 : Nat → Prop → List α → α → List α → β) (word_x : word_op)
    (word_f : ast.word_size → opw → α) (word_f0 : ast.word_size → ast.shift → Nat → α)
    (word_f1 : ast.word_size → ast.shift → α) (word_f2 : ast.word_size → ast.test → α)
    (word_f3 : Prop → α) (word_f4 : fp_cmp_t → α) (word_f5 : fp_uop → α) (word_f6 : fp_bop → α)
    (word_f7 : fp_top → α) (word_v0 : α) (block_x : closLang.block_op) (block_f0 : Nat → α)
    (block_f1 : Nat → Nat → α) (block_f3 : Nat → α) (block_f4 : ast.test → α)
    (block_f5 : Nat → α) (block_f6 : Nat → α) (block_f7 : closLang.const → α)
    (block_f8 : const_part → α) (block_f9 : List const_part → α) (block_v1 : α) (block_v2 : α)
    (block_v3 : α) (block_v4 : α) (block_v5 : α) (glob_x : closLang.glob_op)
    (mem_x : closLang.mem_op) (mem_f : Prop → α) (mem_f0 : Prop → α) (mem_f1 : Prop → α)
    (mem_f2 : Prop → α) (mem_f3 : Prop → ast.opb → α) (mem_f4 : Prop → α)
    (mem_f5 : Nat → Nat → α) (mem_v6 : α) (mem_v7 : α) (mem_v8 : α) (mem_v9 : α) (mem_v10 : α)
    (mem_v11 : α) (mem_v12 : α) (mem_v13 : α) (mem_v14 : α) (mem_v15 : α) (mem_v16 : α)
    (mem_v17 : α) (mem_v18 : α) (mem_v19 : α) (size_x : ast.word_size) (cmp_x : cmp_result)
    (ffi_x : ffi_result φ) (ffi_f : ffi_state φ → List word8 → α) (ffi_f0 : final_event → α) :
    (pair_CASE pair_p pair_f = pair_v ↔ ∃x y, pair_p = (x,y) ∧ pair_f x y = pair_v) ∧
    ((if cond_x then cond_t1 else cond_t2) = cond_v ↔ (cond_x ↔ True) ∧ cond_t1 = cond_v ∨
         (cond_x ↔ False) ∧ cond_t2 = cond_v) ∧
    (list_CASE list_x list_v list_f = list_vNext ↔ list_x = [] ∧ list_v = list_vNext ∨
         ∃a l, list_x = a::l ∧ list_f a l = list_vNext) ∧
    (option_CASE opt_x list_v opt_f = list_vNext ↔ opt_x = none ∧ list_v = list_vNext ∨
         ∃a, opt_x = some a ∧ opt_f a = list_vNext) ∧
    (closLang.op_CASE op_x op_f op_f0 op_f1 op_f2 op_f3 op_f4 op_f5 cond_v op_f6 = op_vNext ↔
       (∃n, op_x = .Label n ∧ op_f n = op_vNext) ∨ (∃m, op_x = .FFI m ∧ op_f0 m = op_vNext) ∨
         (∃i, op_x = .IntOp i ∧ op_f1 i = op_vNext) ∨
       (∃w, op_x = .WordOp w ∧ op_f2 w = op_vNext) ∨ (∃b, op_x = .BlockOp b ∧ op_f3 b = op_vNext) ∨
         (∃g, op_x = .GlobOp g ∧ op_f4 g = op_vNext) ∨
       (∃m, op_x = .MemOp m ∧ op_f5 m = op_vNext) ∨ op_x = .Install ∧ cond_v = op_vNext ∨
         ∃t, op_x = .ThunkOp t ∧ op_f6 t = op_vNext) ∧
    (v_CASE val_x val_f val_f0 val_f1 val_f2 val_f3 = cond_v ↔
       (∃i, val_x = .Number i ∧ val_f i = cond_v) ∨ (∃c, val_x = .Word64 c ∧ val_f0 c = cond_v) ∨
         (∃n l, val_x = .Block n l ∧ val_f1 n l = cond_v) ∨
       (∃n, val_x = .CodePtr n ∧ val_f2 n = cond_v) ∨ ∃b n, val_x = .RefPtr b n ∧ val_f3 b n = cond_v) ∧
    (ref_CASE ref_x ref_f ref_f0 ref_f1 ref_f2 = list_v ↔
       (∃l, ref_x = .ValueArray l ∧ ref_f l = list_v) ∨ (∃b l, ref_x = .ByteArray b l ∧ ref_f0 b l = list_v) ∨
         (∃t a, ref_x = .Thunk t a ∧ ref_f1 t a = list_v) ∨
       ∃n b l a l0, ref_x = .MutBlock n b l a l0 ∧ ref_f2 n b l a l0 = list_v) ∧
    (closLang.word_op_CASE word_x word_f word_f0 word_f1 word_f2 cond_v word_v0 word_f3 word_f4 word_f5 word_f6
         word_f7 = op_vNext ↔
       (∃w o', word_x = .WordOpw w o' ∧ word_f w o' = op_vNext) ∨
         (∃w s n, word_x = .WordShift w s n ∧ word_f0 w s n = op_vNext) ∨
       (∃w s, word_x = .WordShiftVar w s ∧ word_f1 w s = op_vNext) ∨
         (∃w t, word_x = .WordTest w t ∧ word_f2 w t = op_vNext) ∨ word_x = .WordFromInt ∧ cond_v = op_vNext ∨
       word_x = .WordToInt ∧ word_v0 = op_vNext ∨ (∃b, word_x = .WordFromWord b ∧ word_f3 b = op_vNext) ∨
         (∃f', word_x = .FP_cmp f' ∧ word_f4 f' = op_vNext) ∨
       (∃f', word_x = .FP_uop f' ∧ word_f5 f' = op_vNext) ∨ (∃f', word_x = .FP_bop f' ∧ word_f6 f' = op_vNext) ∨
         ∃f', word_x = .FP_top f' ∧ word_f7 f' = op_vNext) ∧
    (closLang.block_op_CASE block_x op_f block_f0 block_f1 val_f2 block_f3 cond_v block_f4 word_v0 block_v1
         block_f5 block_f6 block_v2 block_f7 block_v3 block_v4 block_v5 block_f8 block_f9 = op_vNext ↔
       (∃n, block_x = .Cons n ∧ op_f n = op_vNext) ∨ (∃n, block_x = .ElemAt n ∧ block_f0 n = op_vNext) ∨
         (∃n n0, block_x = .TagLenEq n n0 ∧ block_f1 n n0 = op_vNext) ∨
       (∃n, block_x = .LenEq n ∧ val_f2 n = op_vNext) ∨ (∃n, block_x = .TagEq n ∧ block_f3 n = op_vNext) ∨
         block_x = .LengthBlock ∧ cond_v = op_vNext ∨
       (∃t, block_x = .BoolTest t ∧ block_f4 t = op_vNext) ∨ block_x = .BoolNot ∧ word_v0 = op_vNext ∨
         block_x = .BoundsCheckBlock ∧ block_v1 = op_vNext ∨
       (∃n, block_x = .ConsExtend n ∧ block_f5 n = op_vNext) ∨ (∃n, block_x = .FromList n ∧ block_f6 n = op_vNext) ∨
         block_x = .ListAppend ∧ block_v2 = op_vNext ∨
       (∃c, block_x = .Constant c ∧ block_f7 c = op_vNext) ∨ block_x = .Equal ∧ block_v3 = op_vNext ∨
         block_x = .PolyCompare ∧ block_v4 = op_vNext ∨ block_x = .PtrEqual ∧ block_v5 = op_vNext ∨
       (∃c, block_x = .EqualConst c ∧ block_f8 c = op_vNext) ∨ ∃l, block_x = .Build l ∧ block_f9 l = op_vNext) ∧
    (closLang.glob_op_CASE glob_x op_f block_f0 cond_v word_v0 block_v1 = op_vNext ↔
       (∃n, glob_x = .Global n ∧ op_f n = op_vNext) ∨ (∃n, glob_x = .SetGlobal n ∧ block_f0 n = op_vNext) ∨
         glob_x = .AllocGlobal ∧ cond_v = op_vNext ∨
       glob_x = .GlobalsPtr ∧ word_v0 = op_vNext ∨ glob_x = .SetGlobalsPtr ∧ block_v1 = op_vNext) ∧
    (closLang.mem_op_CASE mem_x cond_v word_v0 block_v1 block_v2 block_v3 mem_f block_v4 mem_f0 block_v5 mem_v6
         mem_v7 mem_v8 mem_v9 mem_f1 mem_f2 mem_v10 mem_v11 mem_v12 mem_v13 mem_f3 mem_v14 mem_v15 mem_v16 mem_f4
         mem_f5 mem_v17 mem_v18 mem_v19 = op_vNext ↔
       mem_x = .Ref ∧ cond_v = op_vNext ∨ mem_x = .Update ∧ word_v0 = op_vNext ∨ mem_x = .El ∧ block_v1 = op_vNext ∨
         mem_x = .Length ∧ block_v2 = op_vNext ∨ mem_x = .LengthByte ∧ block_v3 = op_vNext ∨
       (∃b, mem_x = .RefByte b ∧ mem_f b = op_vNext) ∨ mem_x = .RefArray ∧ block_v4 = op_vNext ∨
         (∃b, mem_x = .ScanByte b ∧ mem_f0 b = op_vNext) ∨
       mem_x = .DerefByte ∧ block_v5 = op_vNext ∨ mem_x = .UpdateByte ∧ mem_v6 = op_vNext ∨
         mem_x = .DerefBit ∧ mem_v7 = op_vNext ∨ mem_x = .UpdateBit ∧ mem_v8 = op_vNext ∨
       mem_x = .ConcatByteVec ∧ mem_v9 = op_vNext ∨ (∃b, mem_x = .CopyWord b ∧ mem_f1 b = op_vNext) ∨
         (∃b, mem_x = .CopyByte b ∧ mem_f2 b = op_vNext) ∨
       mem_x = .FromListByte ∧ mem_v10 = op_vNext ∨ mem_x = .ToListByte ∧ mem_v11 = op_vNext ∨
         mem_x = .LengthByteVec ∧ mem_v12 = op_vNext ∨
       mem_x = .DerefByteVec ∧ mem_v13 = op_vNext ∨ (∃b o', mem_x = .StringCmp b o' ∧ mem_f3 b o' = op_vNext) ∨
         mem_x = .XorByte ∧ mem_v14 = op_vNext ∨
       mem_x = .BoundsCheckArray ∧ mem_v15 = op_vNext ∨ mem_x = .BoundsCheckBit ∧ mem_v16 = op_vNext ∨
         (∃b, mem_x = .BoundsCheckByte b ∧ mem_f4 b = op_vNext) ∨
       (∃n n0, mem_x = .MutCons n n0 ∧ mem_f5 n n0 = op_vNext) ∨ mem_x = .UpdateCons ∧ mem_v17 = op_vNext ∨
         mem_x = .FinaliseCons ∧ mem_v18 = op_vNext ∨
       mem_x = .ConfigGC ∧ mem_v19 = op_vNext) ∧
    ((match size_x with | .W8 => word_v0 | .W64 => block_v1) = cond_v ↔ size_x = .W8 ∧ word_v0 = cond_v ∨
         size_x = .W64 ∧ block_v1 = cond_v) ∧
    ((match cmp_x with | .Cmp_val i => val_f i | .Cmp_type_error => cond_v) = op_vNext ↔ (∃i, cmp_x = .Cmp_val i ∧
         val_f i = op_vNext) ∨ cmp_x = .Cmp_type_error ∧ cond_v = op_vNext) ∧
    ((match ffi_x with | .FFI_return st l => ffi_f st l | .FFI_final ev => ffi_f0 ev) = cond_v ↔ (∃f' l, ffi_x =
         .FFI_return f' l ∧ ffi_f f' l = cond_v) ∨ ∃f', ffi_x = .FFI_final f' ∧ ffi_f0 f' = cond_v) := by
  have prop_exists (a : Prop) (P : Prop → Prop) : (∃ b, (a ↔ b) ∧ P b) ↔ P a := by
    constructor
    · rintro ⟨b,h,hp⟩
      cases propext h
      exact hp
    · intro h; exact ⟨a,Iff.rfl,h⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases pair_p; simp [pair_CASE, and_assoc]
  · by_cases cond_x <;> simp_all
  · cases list_x <;> simp [list_CASE, and_assoc]
  · cases opt_x <;> simp [option_CASE]
  · cases op_x <;> simp [closLang.op_CASE, and_assoc]
  · cases val_x <;> simp [v_CASE, and_assoc, prop_exists]
  · cases ref_x <;> simp [ref_CASE, and_assoc, prop_exists]
  · cases word_x <;> simp [closLang.word_op_CASE, and_assoc, prop_exists]
    rename_i f
    cases f
    constructor
    · intro h; exact ⟨_,h⟩
    · rintro ⟨f,h⟩; cases f; exact h
  · cases block_x <;> simp [closLang.block_op_CASE, and_assoc]
  · cases glob_x <;> simp [closLang.glob_op_CASE]
  · cases mem_x <;> simp [closLang.mem_op_CASE, and_assoc, prop_exists]
  · cases size_x <;> simp
  · cases cmp_x <;> simp
  · cases ffi_x <;> simp [and_assoc]

/- HOL4: (bvlSem$do_app op args s1 = Rval (res,s2)) ==>
    (s2.clock = s1.clock) /\
    (op <> Install ==> s2.code = s1.code /\
                       s2.compile = s1.compile /\
                       s2.compile_oracle = s1.compile_oracle) -/
theorem do_app_const (op : op) (args : List v) (s1 : state κ φ) (res : v) (s2 : state κ φ) :
    do_app op args s1 = Rval (res,s2) →
      s2.clock = s1.clock ∧
      (op ≠ .Install → s2.code = s1.code ∧ s2.compile = s1.compile ∧ s2.compile_oracle = s1.compile_oracle) := by
  intro h
  unfold do_app do_install at h
  dsimp +zetaHave only at h
  repeat' first
    | (solve |
        simp +zetaHave only [Error,semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        simp)
    | split at h
  all_goals cases h

/- HOL4: do_app (MemOp Ref) vs s = Rval
     (RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs),
      s with refs :=
        s.refs |+ ((LEAST ptr. ptr ∉ FDOM s.refs),ValueArray vs)) -/
theorem bvl_do_app_Ref (vs : List v) (s : state κ φ) :
    do_app (.MemOp .Ref) vs s =
      (let ptr := LEAST (fun ptr => ptr ∉ FDOM s.refs)
       Rval (RefPtr True ptr, {s with refs := FUPDATE s.refs (ptr, ValueArray vs)})) := by
  rfl

/- HOL4: do_app (BlockOp (Cons tag)) vs s = Rval (Block tag vs,s) -/
theorem bvl_do_app_Cons (tag : Nat) (vs : List v) (s : state κ φ) :
    do_app (.BlockOp (.Cons tag)) vs s = Rval (Block tag vs,s) := by
  rfl

/- HOL4: !xs env s1 vs s2.
     (evaluate (xs,env,s1) = (vs,s2)) ==> s2.clock <= s1.clock -/
theorem evaluate_clock :
    ∀xs env (s1 : state κ φ) vs s2, evaluate (xs,env,s1) = (vs,s2) → s2.clock ≤ s1.clock := by
  have bound :
      ∀ p : List exp × List v × state κ φ,
        ∀ res t, evaluate p = (res,t) → t.clock ≤ p.2.2.clock := by
    intro p
    fun_induction evaluate p
    all_goals intro res t he
    all_goals try grind (splits := 12) only [Aux.clock_bound,do_app_const,dec_clock]
  intro xs env s1 res t he
  exact bound (xs,env,s1) res t he

/- HOL4: fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s) -/
theorem fix_clock_evaluate (s : state κ φ) (xs : List exp) (env : List v) :
    fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s) := by
  have h := evaluate_clock xs env s (evaluate (xs,env,s)).1 (evaluate (xs,env,s)).2 rfl
  simp [fix_clock, Nat.min_eq_right h]

/- HOL4: (∀s env. evaluate ([],env,s) = (Rval [],s)) ∧
  (∀y xs x s env.
     evaluate (x::y::xs,env,s) =
     case evaluate ([x],env,s) of
       (Rval v1,s1) =>
         (case evaluate (y::xs,env,s1) of (Rval vs,s2) => (Rval (HD v1::vs),s2) | (Rerr v8,s2) => (Rerr v8,s2))
     | (Rerr v10,s1) => (Rerr v10,s1)) ∧
  (∀s n env. evaluate ([Var n],env,s) = if n < LENGTH env then (Rval [env❲n❳],s) else (Rerr (Rabort Rtype_error),s)) ∧
  (∀x3 x2 x1 s env.
     evaluate ([If x1 x2 x3],env,s) =
     case evaluate ([x1],env,s) of
       (Rval vs,s1) =>
         if Boolv T = HD vs then evaluate ([x2],env,s1)
         else if Boolv F = HD vs then evaluate ([x3],env,s1)
         else (Rerr (Rabort Rtype_error),s1)
     | (Rerr v7,s1) => (Rerr v7,s1)) ∧
  (∀xs x2 s env.
     evaluate ([Let xs x2],env,s) =
     case evaluate (xs,env,s) of (Rval vs,s1) => evaluate ([x2],vs ++ env,s1) | (Rerr v7,s1) => (Rerr v7,s1)) ∧
  (∀x1 s env.
     evaluate ([Raise x1],env,s) =
     case evaluate ([x1],env,s) of (Rval vs,s') => (Rerr (Rraise (HD vs)),s') | (Rerr v7,s') => (Rerr v7,s')) ∧
  (∀x2 x1 s1 env.
     evaluate ([Handle x1 x2],env,s1) =
     case evaluate ([x1],env,s1) of
       (Rval v7,s) => (Rval v7,s)
     | (Rerr (Rraise v),s) => evaluate ([x2],v::env,s)
     | (Rerr (Rabort v12),s) => (Rerr (Rabort v12),s)) ∧
  (∀xs s op env.
     evaluate ([Op op xs],env,s) =
     case evaluate (xs,env,s) of
       (Rval vs,s') => (case do_app op (REVERSE vs) s' of Rval (v3,v4) => (Rval [v3],v4) | Rerr err => (Rerr err,s'))
     | (Rerr v10,s') => (Rerr v10,s')) ∧
  (∀x s env.
     evaluate ([Tick x],env,s) =
     if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s)) ∧
  (∀s n force_loc env.
     evaluate ([Force force_loc n],env,s) =
     if ¬(n < LENGTH env) then (Rerr (Rabort Rtype_error),s)
     else
       (let
          thunk_v = env❲n❳
        in
          case dest_thunk thunk_v s.refs of
            BadRef => (Rerr (Rabort Rtype_error),s)
          | NotThunk => (Rerr (Rabort Rtype_error),s)
          | IsThunk Evaluated v => (Rval [v],s)
          | IsThunk NotEvaluated v =>
            case find_code (SOME force_loc) [thunk_v; v] s.code of
              NONE => (Rerr (Rabort Rtype_error),s)
            | SOME (args,exp) =>
              if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s with clock := 0)
              else evaluate ([exp],args,dec_clock 1 s))) ∧
  ∀xs ticks s1 env dest.
    evaluate ([Call ticks dest xs],env,s1) =
    case evaluate (xs,env,s1) of
      (Rval vs,s) =>
        (case find_code dest vs s.code of
           NONE => (Rerr (Rabort Rtype_error),s)
         | SOME (args,exp) =>
           if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error),s with clock := 0)
           else evaluate ([exp],args,dec_clock (ticks + 1) s))
    | (Rerr v8,s) => (Rerr v8,s) -/
theorem evaluate_def :
    (∀ (s : state κ φ) env, evaluate ([], env, s) = (Rval [], s)) ∧
    (∀ y xs x (s : state κ φ) env, evaluate (x :: y :: xs, env, s) =
        match (evaluate ([x], env, s)) with
        | (.Rval v1, s1) =>
          match evaluate (y :: xs, env, s1) with
          | (.Rval vs, s2) => (Rval (HD v1 :: vs), s2)
          | res => res
        | res => res) ∧
    (∀ (s : state κ φ) n env, evaluate ([.Var n], env, s) =
        if n < LENGTH env then (Rval [EL n env], s) else (Rerr (Rabort Rtype_error), s)) ∧
    (∀ x3 x2 x1 (s : state κ φ) env, evaluate ([.If x1 x2 x3], env, s) =
        match (evaluate ([x1], env, s)) with
        | (.Rval vs, s1) =>
          if Boolv True = HD vs then evaluate ([x2], env, s1) else
          if Boolv False = HD vs then evaluate ([x3], env, s1) else
            (Rerr (Rabort Rtype_error), s1)
        | res => res) ∧
    (∀ xs x2 (s : state κ φ) env, evaluate ([.Let xs x2], env, s) =
        match (evaluate (xs, env, s)) with
        | (.Rval vs, s1) => evaluate ([x2], vs ++ env, s1)
        | res => res) ∧
    (∀ x1 (s : state κ φ) env, evaluate ([.Raise x1], env, s) =
        match evaluate ([x1], env, s) with
        | (.Rval vs, s) => (Rerr (Rraise (HD vs)), s)
        | res => res) ∧
    (∀ x2 x1 (s1 : state κ φ) env, evaluate ([.Handle x1 x2], env, s1) =
        match (evaluate ([x1], env, s1)) with
        | (.Rerr (.Rraise x), s) => evaluate ([x2], x :: env, s)
        | res => res) ∧
    (∀ xs (s : state κ φ) op env, evaluate ([.Op op xs], env, s) =
        match (evaluate (xs, env, s)) with
        | (.Rval vs, s) =>
          match do_app op (REVERSE vs) s with
          | .Rerr err => (Rerr err,s)
          | .Rval (x,s) => (Rval [x],s)
        | res => res) ∧
    (∀ x (s : state κ φ) env, evaluate ([.Tick x],env,s) =
        if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s)
        else evaluate ([x],env,dec_clock 1 s)) ∧
    (∀ (s : state κ φ) n loc env, evaluate ([.Force loc n],env,s) =
        if ¬ n < env.length then (Rerr (Rabort Rtype_error),s) else
        let w := EL n env
        match dest_thunk w s.refs with
        | .IsThunk .Evaluated x => (Rval [x],s)
        | .IsThunk .NotEvaluated f =>
          match find_code (some loc) [w,f] s.code with
          | none => (Rerr (Rabort Rtype_error),s)
          | some (args,x) =>
            if s.clock = 0 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
            else evaluate ([x],args,dec_clock 1 s)
        | _ => (Rerr (Rabort Rtype_error),s)) ∧
    (∀ xs ticks (s1 : state κ φ) env dest, evaluate ([.Call ticks dest xs],env,s1) =
        match (evaluate (xs,env,s1)) with
        | (.Rval vs,s) =>
          match find_code dest vs s.code with
          | none => (Rerr (Rabort Rtype_error),s)
          | some (args,x) =>
            if s.clock < ticks+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
            else evaluate ([x],args,dec_clock (ticks+1) s)
        | res => res) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros
  all_goals rw [evaluate]
  all_goals try simp only [dite_eq_ite]
  all_goals first
    | rfl
    | (split <;> rename_i he <;> rw [fix_clock_evaluate] at he <;>
        first | (rw [he]; simp only [dite_eq_ite]) | (split <;> simp_all))
  all_goals apply fix_clock_evaluate

/- HOL4: ∀P. (∀env s. P ([],env,s)) ∧
      (∀x y xs env s.
         (∀v4 s1 v1. evaluate ([x],env,s) = (v4,s1) ∧ v4 = Rval v1 ⇒ P (y::xs,env,s1)) ∧ P ([x],env,s) ⇒
         P (x::y::xs,env,s)) ∧ (∀n env s. P ([Var n],env,s)) ∧
      (∀x1 x2 x3 env s.
         (∀v2 s1 vs.
            evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧ Boolv T ≠ HD vs ∧ Boolv F = HD vs ⇒ P ([x3],env,s1)) ∧
         (∀v2 s1 vs. evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧ Boolv T = HD vs ⇒ P ([x2],env,s1)) ∧
         P ([x1],env,s) ⇒
         P ([If x1 x2 x3],env,s)) ∧
      (∀xs x2 env s.
         (∀v2 s1 vs. evaluate (xs,env,s) = (v2,s1) ∧ v2 = Rval vs ⇒ P ([x2],vs ++ env,s1)) ∧ P (xs,env,s) ⇒
         P ([Let xs x2],env,s)) ∧ (∀x1 env s. P ([x1],env,s) ⇒ P ([Raise x1],env,s)) ∧
      (∀x1 x2 env s1.
         (∀v3 s v8 v. evaluate ([x1],env,s1) = (v3,s) ∧ v3 = Rerr v8 ∧ v8 = Rraise v ⇒ P ([x2],v::env,s)) ∧
         P ([x1],env,s1) ⇒
         P ([Handle x1 x2],env,s1)) ∧ (∀op xs env s. P (xs,env,s) ⇒ P ([Op op xs],env,s)) ∧
      (∀x env s. (s.clock ≠ 0 ⇒ P ([x],env,dec_clock 1 s)) ⇒ P ([Tick x],env,s)) ∧
      (∀force_loc n env s.
         (∀thunk_v v1 v v' args exp.
            n < LENGTH env ∧ thunk_v = env❲n❳ ∧ dest_thunk thunk_v s.refs = IsThunk v1 v ∧ v1 = NotEvaluated ∧
            find_code (SOME force_loc) [thunk_v; v] s.code = SOME v' ∧ v' = (args,exp) ∧ s.clock ≠ 0 ⇒
            P ([exp],args,dec_clock 1 s)) ⇒
         P ([Force force_loc n],env,s)) ∧
      (∀ticks dest xs env s1.
         (∀v3 s vs v args exp.
            evaluate (xs,env,s1) = (v3,s) ∧ v3 = Rval vs ∧ find_code dest vs s.code = SOME v ∧ v = (args,exp) ∧
            ¬(s.clock < ticks + 1) ⇒
            P ([exp],args,dec_clock (ticks + 1) s)) ∧ P (xs,env,s1) ⇒
         P ([Call ticks dest xs],env,s1)) ⇒
      ∀v v1 v2. P (v,v1,v2) -/
theorem evaluate_ind :
    ∀ P : List exp × List v × state κ φ → Prop, (∀env s, P ([],env,s)) ∧
          (∀x y xs env s,
             (∀v4 s1 v1, evaluate ([x],env,s) = (v4,s1) ∧ v4 = Rval v1 → P (y::xs,env,s1)) ∧ P ([x],env,s) →
             P (x::y::xs,env,s)) ∧ (∀n env s, P ([Var n],env,s)) ∧
          (∀x1 x2 x3 env s,
             (∀v2 s1 vs,
                evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧ Boolv True ≠ HD vs ∧ Boolv False = HD vs → P ([x3],env,s1)) ∧
             (∀v2 s1 vs, evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧ Boolv True = HD vs → P ([x2],env,s1)) ∧
             P ([x1],env,s) →
             P ([If x1 x2 x3],env,s)) ∧
          (∀xs x2 env s,
             (∀v2 s1 vs, evaluate (xs,env,s) = (v2,s1) ∧ v2 = Rval vs → P ([x2],vs ++ env,s1)) ∧ P (xs,env,s) →
             P ([Let xs x2],env,s)) ∧ (∀x1 env s, P ([x1],env,s) → P ([Raise x1],env,s)) ∧
          (∀x1 x2 env s1,
             (∀v3 s v8 v, evaluate ([x1],env,s1) = (v3,s) ∧ v3 = Rerr v8 ∧ v8 = Rraise v → P ([x2],v::env,s)) ∧
             P ([x1],env,s1) →
             P ([Handle x1 x2],env,s1)) ∧ (∀op xs env s, P (xs,env,s) → P ([Op op xs],env,s)) ∧
          (∀x env (s : state κ φ), (s.clock ≠ 0 → P ([x],env,dec_clock 1 s)) → P ([Tick x],env,s)) ∧
          (∀force_loc n env (s : state κ φ),
             (∀thunk_v v1 v v' args exp,
                n < LENGTH env ∧ thunk_v = (EL n env) ∧ dest_thunk thunk_v s.refs = IsThunk v1 v ∧ v1 = NotEvaluated ∧
                find_code (some force_loc) [thunk_v, v] s.code = some v' ∧ v' = (args,exp) ∧ s.clock ≠ 0 →
                P ([exp],args,dec_clock 1 s)) →
             P ([Force force_loc n],env,s)) ∧
          (∀ticks dest xs env s1,
             (∀v3 s vs v args exp,
                evaluate (xs,env,s1) = (v3,s) ∧ v3 = Rval vs ∧ find_code dest vs s.code = some v ∧ v = (args,exp) ∧
                ¬(s.clock < ticks + 1) →
                P ([exp],args,dec_clock (ticks + 1) s)) ∧ P (xs,env,s1) →
             P ([Call ticks dest xs],env,s1)) →
          ∀v v1 v2, P (v,v1,v2) := by
  rintro P ⟨hnil,hcons,hvar,hif,hlet,hraise,hhandle,hop,htick,hforce,hcall⟩
  have all : ∀ p, P p := by
    intro p
    fun_induction evaluate p
    all_goals try simp only [fix_clock_evaluate] at *
    all_goals first
      | apply hnil
      | apply hcons
      | apply hvar
      | apply hif
      | apply hlet
      | apply hraise
      | apply hhandle
      | apply hop
      | apply htick
      | apply hforce
      | apply hcall
    all_goals clear hnil hcons hvar hif hlet hraise hhandle hop htick hforce hcall
    all_goals repeat' first | constructor | intro
    all_goals try dsimp +zetaDelta only at *
    all_goals try simp_all only [and_imp]
    all_goals try grind (splits := 12) only
    all_goals rename_i hbad1 hbad2 he
    all_goals rcases he with ⟨_,rfl,he,rfl,_,_,_⟩
    all_goals exact False.elim (hbad2 _ he)
  intro xs env s
  exact all (xs,env,s)

end bvlSem
