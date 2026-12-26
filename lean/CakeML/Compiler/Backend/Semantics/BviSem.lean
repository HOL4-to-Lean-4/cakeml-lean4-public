import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Prelude.ArchWidthSize
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.BackendMetadataSizes

open Classical
noncomputable section
namespace bviSem
open HOL bvi bvlSem backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/- HOL4: exn_or_ret = Exn bvlSem$v | Ret (bvlSem$v list) -/
inductive exn_or_ret where | Exn : bvlSem.v → exn_or_ret | Ret : List bvlSem.v → exn_or_ret deriving Inhabited
export exn_or_ret (Exn Ret)
/- HOL4: exn_or_ret_CASE (Exn v) f g = f v ∧ exn_or_ret_CASE (Ret vs) f g = g vs -/
def exn_or_ret_CASE {α : Type} (x : exn_or_ret) (f : bvlSem.v → α) (g : List bvlSem.v → α) : α :=
  match x with | .Exn v => f v | .Ret vs => g vs
/- HOL4: exn_or_ret_size (Exn v) = 1 + v_size v ∧
  exn_or_ret_size (Ret vs) = 1 + list_size v_size vs -/
def exn_or_ret_size : exn_or_ret → Nat
  | .Exn v => 1 + bvlSem.v_size v
  | .Ret vs => 1 + HOL.list_size bvlSem.v_size vs
/- HOL4: Type bvi_result = “: (bvlSem$v list, exn_or_ret) semanticPrimitives$result ” -/
abbrev bvi_result := semanticPrimitives.result (List bvlSem.v) exn_or_ret
/- HOL4: state =
    <| refs : num |-> bvlSem$v ref; clock : num; arch_width : asm$arch_width;
       global : num option;
       compile : 'c -> (num # num # bvi$exp # metadata) list -> (mlstring # word64 list # 'c) option;
       compile_oracle : num -> 'c # (num # num # bvi$exp # metadata) list;
       code : (num # bvi$exp # metadata) num_map; ffi : 'ffi ffi_state;
       ptr_eq_oracle : num -> num -> bool |> -/
structure state (κ φ : Type) where
  refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)
  clock : Nat
  arch_width : asm.arch_width
  global : Option Nat
  compile : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) → Option (mlstring.mlstring × List word64 × κ)
  compile_oracle : Nat → κ × List (Nat × Nat × bvi.exp × backend_common.metadata)
  code : HOL.num_map (Nat × bvi.exp × backend_common.metadata)
  ffi : ffi.ffi_state φ
  ptr_eq_oracle : Nat → Nat → Prop

/- HOL4: state_CASE (state f n a o f0 f1 s f2 f3) h = h f n a o f0 f1 s f2 f3 -/
def state_CASE {κ φ α : Type} (s : state κ φ)
    (f : HOL.fmap Nat (bvlSem.ref bvlSem.v) → Nat → asm.arch_width → Option Nat →
      (κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ)) →
      (Nat → κ × List (Nat × Nat × bvi.exp × metadata)) →
      HOL.num_map (Nat × bvi.exp × metadata) → ffi.ffi_state φ → (Nat → Nat → Prop) → α) :=
  f s.refs s.clock s.arch_width s.global s.compile s.compile_oracle s.code s.ffi s.ptr_eq_oracle
/- HOL4: state_size f0 f1 (state a0 a1 a2 a3 a4 a5 a6 a7 a8) =
    1 + (fmap_size (λk. 0) (λv. 1 + ref_size v_size v) a0 +
      (a1 + (arch_width_size a2 + (option_size (λx. x) a3 +
       (spt_size (pair_size (λx. x) (pair_size exp_size metadata_size)) a6 + ffi_state_size f1 a7))))) -/
def state_size {κ φ : Type} (_ : κ → Nat) (f : φ → Nat) (s : state κ φ) :=
  1 + (HOL.fmap_size (fun _ => 0) (fun v => 1 + bvlSem.ref_size bvlSem.v_size v) s.refs +
    (s.clock + (asm.arch_width_size s.arch_width + (HOL.option_size id s.global +
      (sptree.spt_size (HOL.pair_size id (HOL.pair_size bvi.exp_size backend_common.metadata_size)) s.code +
        ffi.ffi_state_size f s.ffi)))))

namespace recordtype
/- HOL4: recordtype.state -/
abbrev state := @bviSem.state.mk
namespace state.seldef
/- HOL4: recordtype.state.seldef.refs -/
abbrev refs := @bviSem.state.refs
/- HOL4: recordtype.state.seldef.clock -/
abbrev clock := @bviSem.state.clock
/- HOL4: recordtype.state.seldef.arch_width -/
abbrev arch_width := @bviSem.state.arch_width
/- HOL4: recordtype.state.seldef.global -/
abbrev global := @bviSem.state.global
/- HOL4: recordtype.state.seldef.compile -/
abbrev compile := @bviSem.state.compile
/- HOL4: recordtype.state.seldef.compile_oracle -/
abbrev compile_oracle := @bviSem.state.compile_oracle
/- HOL4: recordtype.state.seldef.code -/
abbrev code := @bviSem.state.code
/- HOL4: recordtype.state.seldef.ffi -/
abbrev ffi := @bviSem.state.ffi
/- HOL4: recordtype.state.seldef.ptr_eq_oracle -/
abbrev ptr_eq_oracle := @bviSem.state.ptr_eq_oracle
/- HOL4: s with refs updated_by f -/
def refs_fupd {κ φ} (f : HOL.fmap Nat (bvlSem.ref bvlSem.v) → HOL.fmap Nat (bvlSem.ref bvlSem.v)) (s : bviSem.state κ φ) := {s with refs := f s.refs}
/- HOL4: s with clock updated_by f -/
def clock_fupd {κ φ} (f : Nat → Nat) (s : bviSem.state κ φ) := {s with clock := f s.clock}
/- HOL4: s with arch_width updated_by f -/
def arch_width_fupd {κ φ} (f : asm.arch_width → asm.arch_width) (s : bviSem.state κ φ) := {s with arch_width := f s.arch_width}
/- HOL4: s with global updated_by f -/
def global_fupd {κ φ} (f : Option Nat → Option Nat) (s : bviSem.state κ φ) := {s with global := f s.global}
/- HOL4: s with compile updated_by f -/
def compile_fupd {κ φ}
    (f : (κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ)) →
      κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (s : bviSem.state κ φ) := {s with compile := f s.compile}
/- HOL4: s with compile_oracle updated_by f -/
def compile_oracle_fupd {κ φ}
    (f : (Nat → κ × List (Nat × Nat × bvi.exp × metadata)) → Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (s : bviSem.state κ φ) := {s with compile_oracle := f s.compile_oracle}
/- HOL4: s with code updated_by f -/
def code_fupd {κ φ} (f : HOL.num_map (Nat × bvi.exp × metadata) → HOL.num_map (Nat × bvi.exp × metadata))
    (s : bviSem.state κ φ) := {s with code := f s.code}
/- HOL4: s with ffi updated_by f -/
def ffi_fupd {κ φ ψ} (f : ffi.ffi_state φ → ffi.ffi_state ψ) (s : bviSem.state κ φ) : bviSem.state κ ψ := {s with ffi := f s.ffi}
/- HOL4: s with ptr_eq_oracle updated_by f -/
def ptr_eq_oracle_fupd {κ φ} (f : (Nat → Nat → Prop) → Nat → Nat → Prop) (s : bviSem.state κ φ) := {s with ptr_eq_oracle := f s.ptr_eq_oracle}
end state.seldef
end recordtype

instance {κ φ : Type} [Nonempty κ] [Nonempty φ] : Nonempty (state κ φ) :=
  ⟨⟨HOL.FEMPTY, 0, .Arch32, none, fun _ _ => none, fun _ => (HOL.ARB, []), HOL.LN,
    ffi.initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) HOL.ARB,
    fun _ _ => False⟩⟩

/- HOL4: dec_clock x s = s with clock := s.clock - x -/
def dec_clock {κ φ} (x : Nat) (s : state κ φ) : state κ φ := {s with clock := s.clock - x}
/- HOL4: (bvi_to_bvl:('c,'ffi) bviSem$state->('c,'ffi) bvlSem$state) s =
    <| refs := s.refs; clock := s.clock; code := map (K ARB) s.code;
       ffi := s.ffi; ptr_eq_oracle := s.ptr_eq_oracle |> -/
def bvi_to_bvl {κ φ} (s : state κ φ) : bvlSem.state κ φ :=
  letI : Nonempty (bvlSem.state κ φ) := ⟨⟨[],s.refs,s.clock,fun _ _ => none,
    fun _ => ((s.compile_oracle 0).1,[]),sptree.map (fun _ => HOL.ARB) s.code,s.ffi,s.ptr_eq_oracle⟩⟩
  {(HOL.ARB : bvlSem.state κ φ) with
    refs := s.refs
    clock := s.clock
    code := sptree.map (fun _ => HOL.ARB) s.code
    ffi := s.ffi
    ptr_eq_oracle := s.ptr_eq_oracle}
/- HOL4: bvl_to_bvi s t = t with <| refs := s.refs; clock := s.clock;
       ffi := s.ffi; ptr_eq_oracle := s.ptr_eq_oracle |> -/
def bvl_to_bvi {κ φ} (t : bvlSem.state κ φ) (s : state κ φ) : state κ φ :=
  {s with refs := t.refs, clock := t.clock, ffi := t.ffi, ptr_eq_oracle := t.ptr_eq_oracle}

namespace Aux
/- HOL4: finalise_cons (RefPtr b ptr) refs =
    case FLOOKUP refs ptr of
    | SOME (MutBlock tag finalised l c r) => if ~finalised then
        (case finalise_cons c (refs \\ ptr) of
         | SOME (c',refs') => SOME (Block tag (l ++ [c'] ++ r),refs'⟨ptr ↦ MutBlock tag T l c r⟩)
         | NONE => NONE) else NONE
    | SOME res => SOME (RefPtr b ptr,refs) | NONE => NONE ∧
  finalise_cons v refs = SOME (v,refs) -/
def finaliseFuel : Nat → bvlSem.v → HOL.fmap Nat (bvlSem.ref bvlSem.v) →
    Option (bvlSem.v × HOL.fmap Nat (bvlSem.ref bvlSem.v))
  | 0, _, _ => none
  | fuel+1, .RefPtr b ptr, refs =>
    match FLOOKUP refs ptr with
    | some (.MutBlock tag finalised l c r) =>
      if ¬finalised then
        match finaliseFuel fuel c (fdomsub refs ptr) with
        | some (c',refs') => some (.Block tag (l ++ [c'] ++ r), FUPDATE refs' (ptr,.MutBlock tag True l c r))
        | none => none
      else none
    | some _ => some (.RefPtr b ptr,refs)
    | none => none
  | _+1, v, refs => some (v,refs)
end Aux
/- HOL4: finalise_cons (RefPtr b ptr) refs =
    case FLOOKUP refs ptr of
    | SOME (MutBlock tag finalised l c r) => if ~finalised then
        (case finalise_cons c (refs \\ ptr) of
         | SOME (c',refs') => SOME (Block tag (l ++ [c'] ++ r),refs'⟨ptr ↦ MutBlock tag T l c r⟩)
         | NONE => NONE) else NONE
    | SOME res => SOME (RefPtr b ptr,refs) | NONE => NONE ∧
  finalise_cons v refs = SOME (v,refs) -/
def finalise_cons (v : bvlSem.v) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) :=
  Aux.finaliseFuel (HOL.FCARD refs + 1) v refs

/- HOL4: do_app_aux op (vs:bvlSem$v list) s =
    case (op,vs) of
    | (IntOp (Smallnum smallop),[Number i; Number j]) =>
        (case backendProps$arch_smallnum_app s.arch_width smallop i j of
         | NONE => NONE | SOME (INL n) => SOME (SOME (Number n,s))
         | SOME (INR b) => SOME (SOME (Boolv b,s)))
    | (IntOp (IsSmallnum allow_neg),xs) =>
        (case xs of | [Number i] => SOME (SOME
             (Boolv (is_smallnum s.arch_width i /\ (allow_neg \/ 0 <= i)),s)) | _ => NONE)
    | (IntOp (Const i),xs) => if small_enough_int i /\ NULL xs then SOME (SOME (Number i, s)) else NONE
    | (Label l,xs) => (case xs of | [] => if l IN domain s.code then SOME (SOME (CodePtr l, s)) else NONE | _ => NONE)
    | (GlobOp GlobalsPtr,xs) => (case xs of | [] => (case s.global of | SOME p => SOME (SOME (RefPtr T p, s)) | NONE => NONE) | _ => NONE)
    | (GlobOp SetGlobalsPtr,xs) => (case xs of | [RefPtr T p] => SOME (SOME (Unit, s with global := SOME p)) | _ => NONE)
    | (GlobOp (Global n), xs) => (case xs of | [] => (case s.global of
        | SOME ptr => (case FLOOKUP s.refs ptr of | SOME (ValueArray xs) =>
            (if n < LENGTH xs then SOME (SOME (EL n xs, s)) else NONE) | _ => NONE) | NONE => NONE) | _ => NONE)
    | (GlobOp (SetGlobal n), xs) => (case xs of | [x] => (case s.global of
        | SOME ptr => (case FLOOKUP s.refs ptr of | SOME (ValueArray xs) =>
            (if n < LENGTH xs then SOME (SOME (Unit, s with refs := s.refs |+
                (ptr, ValueArray (LUPDATE x n xs)) )) else NONE) | _ => NONE) | NONE => NONE) | _ => NONE)
    | (BlockOp (FromList n), xs) => (case xs of | [len;lv] => (case v_to_list lv of
        | SOME vs => if len = Number (& (LENGTH vs)) then SOME (SOME (Block n vs, s)) else NONE | _ => NONE) | _ => NONE)
    | (MemOp (RefByte f), xs) => (case xs of | [Number i; Number b] =>
        if 0 ≤ i ∧ (∃w:word8. b = & (w2n w)) then
          let ptr = (LEAST ptr. ¬(ptr IN FDOM s.refs)) in SOME (SOME (RefPtr T ptr,
            s with refs := s.refs |+ (ptr, ByteArray f (REPLICATE (Num i) (i2w b))))) else NONE | _ => NONE)
    | (MemOp (MutCons tag i),xs) => (let ptr = (LEAST ptr. ~(ptr IN FDOM s.refs)) in
        if i >= LENGTH xs then NONE else let l = TAKE i xs in let c = EL i xs in
          let r = DROP (i+1) xs in let b = MutBlock tag F l c r in
            SOME (SOME (RefPtr F ptr, (s with refs := s.refs |+ (ptr,b)))))
    | (MemOp UpdateCons,[RefPtr _ ptr; Number i; x]) => (case FLOOKUP s.refs ptr of
        | SOME (MutBlock tag finalised l c r) => if i ≠ & LENGTH l ∨ finalised then NONE else
            SOME (SOME (Unit, s with refs := s.refs |+ (ptr,MutBlock tag F l x r))) | _ => NONE)
    | (MemOp FinaliseCons,[x]) => (case finalise_cons x s.refs of
        | SOME (v,refs') => SOME (SOME (v,s with refs := refs')) | NONE => NONE)
    | (GlobOp AllocGlobal, _) => NONE | (MemOp FromListByte, _) => NONE
    | (MemOp ToListByte, _) => NONE | (MemOp ConcatByteVec, _) => NONE | _ => SOME NONE -/
def do_app_aux {κ φ} (op : closLang.op) (vs : List bvlSem.v) (s : state κ φ) : Option (Option (bvlSem.v × state κ φ)) :=
  match op, vs with
  | .IntOp (.Smallnum smallop), [.Number i,.Number j] =>
    match backendProps.arch_smallnum_app s.arch_width smallop i j with
    | none => none
    | some (.inl n) => some (some (.Number n,s))
    | some (.inr b) => some (some (Boolv b,s))
  | .IntOp (.IsSmallnum allow_neg), xs =>
    match xs with
    | [.Number i] => some (some (Boolv (is_smallnum s.arch_width i ∧ (allow_neg ∨ 0 ≤ i)),s))
    | _ => none
  | .IntOp (.Const i), xs => if small_enough_int i ∧ xs = [] then some (some (.Number i,s)) else none
  | .Label l, xs => if xs = [] ∧ sptree.domain s.code l then some (some (.CodePtr l,s)) else none
  | .GlobOp .GlobalsPtr, xs =>
    if xs = [] then s.global.map (fun p => some (.RefPtr True p,s)) else none
  | .GlobOp .SetGlobalsPtr, xs =>
    match xs with
    | [.RefPtr b p] => if b then some (some (Unit,{s with global := some p})) else none
    | _ => none
  | .GlobOp (.Global n), xs =>
    match xs, s.global with
    | [], some ptr =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) => if n < xs.length then some (some (EL n xs,s)) else none
      | _ => none
    | _, _ => none
  | .GlobOp (.SetGlobal n), xs =>
    match xs, s.global with
    | [x], some ptr =>
      match FLOOKUP s.refs ptr with
      | some (.ValueArray xs) =>
        if n < xs.length then some (some (Unit,{s with refs := FUPDATE s.refs (ptr,.ValueArray (LUPDATE x n xs))})) else none
      | _ => none
    | _, _ => none
  | .BlockOp (.FromList n), xs =>
    match xs with
    | [len,lv] =>
      match v_to_list lv with
      | some vs => if len = .Number (Int.ofNat vs.length) then some (some (.Block n vs,s)) else none
      | none => none
    | _ => none
  | .MemOp (.RefByte f), xs =>
    match xs with
    | [.Number i,.Number b] =>
      if 0 ≤ i ∧ (∃ w : word8, b = Int.ofNat (w2n w)) then
        let ptr := LEAST (fun ptr => ¬ FDOM s.refs ptr)
        some (some (.RefPtr True ptr,{s with refs := FUPDATE s.refs (ptr,.ByteArray f (List.replicate i.toNat (i2w b)))}))
      else none
    | _ => none
  | .MemOp (.MutCons tag i), xs =>
    let ptr := LEAST (fun ptr => ¬ FDOM s.refs ptr)
    if i ≥ xs.length then none else
      some (some (.RefPtr False ptr,{s with refs := FUPDATE s.refs (ptr,.MutBlock tag False (xs.take i) (EL i xs) (xs.drop (i+1)))}))
  | .MemOp .UpdateCons, [.RefPtr _ ptr,.Number i,x] =>
    match FLOOKUP s.refs ptr with
    | some (.MutBlock tag finalised l _ r) =>
      if i ≠ Int.ofNat l.length ∨ finalised then none else
        some (some (Unit,{s with refs := FUPDATE s.refs (ptr,.MutBlock tag False l x r)}))
    | _ => none
  | .MemOp .FinaliseCons, [x] =>
    (finalise_cons x s.refs).map (fun (v,refs') => some (v,{s with refs := refs'}))
  | .GlobOp .AllocGlobal, _ | .MemOp .FromListByte, _ | .MemOp .ToListByte, _ | .MemOp .ConcatByteVec, _ => none
  | _, _ => some none

/- HOL4: do_install vs s =
      (case vs of | [v1;v2;vl2] =>
        (case (v_to_mlstring s.refs v1, v_to_words v2) of | (SOME bytes, SOME data) =>
          if vl2 <> Number (& LENGTH data) then Rerr(Rabort Rtype_error) else
          let (cfg,progs) = s.compile_oracle 0 in let new_oracle = shift_seq 1 s.compile_oracle in
          if DISJOINT (domain s.code) (set (MAP FST progs)) ∧ ALL_DISTINCT (MAP FST progs) then
            (case s.compile cfg progs, progs of | SOME (bytes',data',cfg'), (k,_)::_ =>
              if bytes = bytes' ∧ data = data' ∧ FST(new_oracle 0) = cfg' then
                let s' = s with <| code := union s.code (fromAList progs);
                  compile_oracle := new_oracle; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>
                in Rval (CodePtr k, s') else Rerr(Rabort Rtype_error)
            | _ => Rerr(Rabort Rtype_error)) else Rerr(Rabort Rtype_error)
        | _ => Rerr(Rabort Rtype_error)) | _ => Rerr(Rabort Rtype_error)) -/
def do_install {α κ φ : Type} (vs : List bvlSem.v) (s : state κ φ) : semanticPrimitives.result (bvlSem.v × state κ φ) α :=
  match vs with
  | [v1,v2,vl2] =>
    match v_to_mlstring s.refs v1, v_to_words v2 with
    | some bytes, some data =>
      if vl2 ≠ .Number (Int.ofNat data.length) then Rerr (Rabort Rtype_error) else
      let (cfg,progs) := s.compile_oracle 0
      let new_oracle := fun n => s.compile_oracle (n+1)
      if (∀ p ∈ progs, ¬sptree.domain s.code p.1) ∧ (progs.map Prod.fst).Nodup then
        match s.compile cfg progs, progs with
        | some (bytes',data',cfg'), (k,_)::_ =>
          if bytes = bytes' ∧ data = data' ∧ (new_oracle 0).1 = cfg' then
            Rval (.CodePtr k,{s with
              code := sptree.union s.code (sptree.fromAList progs)
              compile_oracle := new_oracle
              ptr_eq_oracle := fun n => s.ptr_eq_oracle (n+1)})
          else Rerr (Rabort Rtype_error)
        | _, _ => Rerr (Rabort Rtype_error)
      else Rerr (Rabort Rtype_error)
    | _, _ => Rerr (Rabort Rtype_error)
  | _ => Rerr (Rabort Rtype_error)
/- HOL4: do_app op vs s = if op = Install then do_install vs s else
    case do_app_aux op vs s of | NONE => Rerr(Rabort Rtype_error)
    | SOME (SOME (v,t)) => Rval (v,t)
    | SOME NONE => (case bvlSem$do_app op vs (bvi_to_bvl s) of
        | Rval (v,t) => Rval (v, bvl_to_bvi t s) | Rerr (Rabort a) => Rerr (Rabort a)
        | Rerr (Rraise v) => Rerr (Rraise (Exn v))) -/
def do_app {κ φ} (op : closLang.op) (vs : List bvlSem.v) (s : state κ φ) : semanticPrimitives.result (bvlSem.v × state κ φ) exn_or_ret :=
  if op = .Install then do_install (α := exn_or_ret) vs s else
  match do_app_aux op vs s with
  | none => Rerr (Rabort Rtype_error)
  | some (some (v,t)) => Rval (v,t)
  | some none =>
    match bvlSem.do_app op vs (bvi_to_bvl s) with
    | .Rval (v,t) => Rval (v,bvl_to_bvi t s)
    | .Rerr (.Rabort a) => Rerr (Rabort a)
    | .Rerr (.Rraise v) => Rerr (Rraise (.Exn v))
/- HOL4: dest_thunk_ret = BadRef | NotThunk | IsThunk thunk_mode v -/
inductive dest_thunk_ret | BadRef | NotThunk | IsThunk : ast.thunk_mode → bvlSem.v → dest_thunk_ret deriving Inhabited
/- HOL4: dest_thunk_ret_CASE BadRef b n f = b ∧ dest_thunk_ret_CASE NotThunk b n f = n ∧
  dest_thunk_ret_CASE (IsThunk m v) b n f = f m v -/
def dest_thunk_ret_CASE {β : Type} (x : dest_thunk_ret) (b n : β) (f : ast.thunk_mode → bvlSem.v → β) :=
  match x with | .BadRef => b | .NotThunk => n | .IsThunk m v => f m v
/- HOL4: dest_thunk_ret_size BadRef = 0 ∧ dest_thunk_ret_size NotThunk = 0 ∧
  dest_thunk_ret_size (IsThunk m v) = 1 + thunk_mode_size m + v_size v -/
def dest_thunk_ret_size : dest_thunk_ret → Nat
  | dest_thunk_ret.BadRef | dest_thunk_ret.NotThunk => 0
  | .IsThunk m v => 1 + ast.thunk_mode_size m + bvlSem.v_size v
/- HOL4: dest_thunk (RefPtr b ptr) refs =
    (case FLOOKUP refs ptr of | NONE => BadRef
     | SOME (Thunk Evaluated v) => if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) => if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧ dest_thunk vs refs = NotThunk -/
def dest_thunk : bvlSem.v → HOL.fmap Nat (bvlSem.ref bvlSem.v) → dest_thunk_ret
  | bvlSem.v.RefPtr b ptr, refs =>
      match HOL.FLOOKUP refs ptr with
      | none => dest_thunk_ret.BadRef
      | some (bvlSem.ref.Thunk m v0) => if b then dest_thunk_ret.BadRef else dest_thunk_ret.IsThunk m v0
      | _ => .NotThunk
  | _, _ => .NotThunk
/- HOL4: fix_clock s (res,s1) = (res,s1 with clock := MIN s.clock s1.clock) -/
def fix_clock {κ φ κ' φ' α : Type} (s : state κ φ) (r : α × state κ' φ') : α × state κ' φ' :=
  (r.1, {r.2 with clock := min s.clock r.2.clock})

namespace Aux
theorem positive (xs : List bvi.exp) : 0 < sizeOf xs := by cases xs <;> simp <;> omega
theorem clock_bound {κ φ α : Type} {s s' : state κ φ} {x : α × state κ φ} {r : α}
    (h : fix_clock s x = (r,s')) : s'.clock ≤ s.clock := by
  have he := congrArg (fun p => p.2.clock) h
  simp only [fix_clock] at he
  omega
theorem smaller {a b c d : Nat} (h : a ≤ c) (k : b < d) :
    Prod.Lex (· < ·) (· < ·) (a,b) (c,d) := by
  cases Nat.eq_or_lt_of_le h with
  | inl he => subst c; exact Prod.Lex.right _ k
  | inr ht => exact Prod.Lex.left _ _ ht
end Aux

/- HOL4: evaluate ([],env,s) = (Rval [] : bvi_result,s) ∧
  evaluate (x::y::xs,env,s) =
    (case fix_clock s (evaluate ([x],env,s)) of | (Rval v1,s1) =>
      (case evaluate (y::xs,env,s1) of | (Rval vs,s2) => (Rval (HD v1::vs),s2) | res => res) | res => res) ∧
  evaluate ([Var n],env,s) = (if n < LENGTH env then (Rval [EL n env],s) else (Rerr(Rabort Rtype_error),s)) ∧
  evaluate ([If x1 x2 x3],env,s) = (case fix_clock s (evaluate ([x1],env,s)) of
    | (Rval vs,s1) => if Boolv T = HD vs then evaluate([x2],env,s1) else
        if Boolv F = HD vs then evaluate([x3],env,s1) else (Rerr(Rabort Rtype_error),s1) | res => res) ∧
  evaluate ([Let xs x2],env,s) = (case fix_clock s (evaluate (xs,env,s)) of
    | (Rval vs,s1) => evaluate ([x2],vs++env,s1) | res => res) ∧
  evaluate ([Raise x1],env,s) = (case evaluate ([x1],env,s) of
    | (Rval vs,s) => (Rerr(Rraise (Exn (HD vs))),s) | res => res) ∧
  evaluate ([Return xs],env,s) = (case evaluate (xs,env,s) of
    | (Rval vs,s) => (Rerr(Rraise (Ret vs)),s) | res => res) ∧
  evaluate ([Op op xs],env,s) = (case fix_clock s (evaluate (xs,env,s)) of
    | (Rval vs,s) => (case do_app op (REVERSE vs) s of
      | Rerr e => (Rerr e,s) | Rval (v,s) => (Rval [v],s)) | res => res) ∧
  evaluate ([Tick x],env,s) = (if s.clock = 0 then (Rerr(Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s)) ∧
  evaluate ([Force force_loc n],env,s) = (if ~(n < LENGTH env) then (Rerr(Rabort Rtype_error),s) else
    let thunk_v = EL n env in case dest_thunk thunk_v s.refs of
    | BadRef => (Rerr (Rabort Rtype_error),s) | NotThunk => (Rerr (Rabort Rtype_error),s)
    | IsThunk Evaluated v => (Rval [v],s)
    | IsThunk NotEvaluated f => (case find_code (SOME force_loc) [thunk_v; f] s.code of
      | NONE => (Rerr(Rabort Rtype_error),s) | SOME (args,exp) => if s.clock = 0 then
        (Rerr(Rabort Rtimeout_error),s with clock := 0) else
        (case evaluate ([exp],args,dec_clock 1 s) of
         | (Rerr(Rraise (Ret _)),s1) => (Rerr(Rabort Rtype_error),s1) | res => res))) ∧
  evaluate ([Call ticks dest xs handler],env,s1) =
    (if IS_NONE dest /\ IS_SOME handler then (Rerr(Rabort Rtype_error),s1) else
    case fix_clock s1 (evaluate (xs,env,s1)) of | (Rval vs,s) =>
      (case find_code dest vs s.code of | NONE => (Rerr(Rabort Rtype_error),s)
      | SOME (args,exp) => if (s.clock < ticks + 1) then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
        case fix_clock (dec_clock (ticks+1) s) (evaluate ([exp],args,dec_clock (ticks+1) s)) of
        | (Rerr(Rraise (Exn v)),s) => (case handler of | SOME x =>
            (case evaluate ([x],v::env,s) of | (Rerr(Rraise (Ret _)),s1) => (Rerr(Rabort Rtype_error),s1) | res => res)
            | NONE => (Rerr(Rraise (Exn v)),s))
        | (Rerr(Rraise _),s) => (Rerr(Rabort Rtype_error),s) | res => res) | res => res) ∧
  evaluate ([LetCall rets ticks dest xs y],env,s1) =
    (case fix_clock s1 (evaluate (xs,env,s1)) of | (Rval vs,s) =>
      (case find_code (SOME dest) vs s.code of | NONE => (Rerr(Rabort Rtype_error),s)
      | SOME (args,exp) => if (s.clock < ticks + 1) then (Rerr(Rabort Rtimeout_error),s with clock := 0) else
        case fix_clock (dec_clock (ticks+1) s) (evaluate ([exp],args,dec_clock (ticks+1) s)) of
        | (Rval _,s) => (Rerr(Rabort Rtype_error),s)
        | (Rerr(Rraise (Ret ret_vs)),s) => if LENGTH ret_vs = rets then evaluate ([y],ret_vs ++ env,s)
            else (Rerr(Rabort Rtype_error),s) | res => res) | res => res) -/
variable {κ φ : Type}
def evaluate : List bvi.exp × List bvlSem.v × state κ φ → bvi_result × state κ φ
  | ([],_,s) => (Rval [],s)
  | (x::y::xs,env,s) =>
    match h : fix_clock s (evaluate ([x],env,s)) with
    | (.Rval v1,s1) =>
      match evaluate (y::xs,env,s1) with
      | (.Rval vs,s2) => (Rval (HD v1::vs),s2)
      | res => res
    | res => res
  | ([.Var n],env,s) => if n < env.length then (Rval [EL n env],s) else (Rerr (Rabort Rtype_error),s)
  | ([.If x1 x2 x3],env,s) =>
    match h : fix_clock s (evaluate ([x1],env,s)) with
    | (.Rval vs,s1) =>
      if Boolv True = HD vs then evaluate ([x2],env,s1) else
      if Boolv False = HD vs then evaluate ([x3],env,s1) else (Rerr (Rabort Rtype_error),s1)
    | res => res
  | ([.Let xs x2],env,s) =>
    match h : fix_clock s (evaluate (xs,env,s)) with
    | (.Rval vs,s1) => evaluate ([x2],vs++env,s1)
    | res => res
  | ([.Raise x1],env,s) =>
    match evaluate ([x1],env,s) with
    | (.Rval vs,s) => (Rerr (Rraise (.Exn (HD vs))),s)
    | res => res
  | ([.Return xs],env,s) =>
    match evaluate (xs,env,s) with
    | (.Rval vs,s) => (Rerr (Rraise (.Ret vs)),s)
    | res => res
  | ([.Op op xs],env,s) =>
    match h : fix_clock s (evaluate (xs,env,s)) with
    | (.Rval vs,s) =>
      match do_app op vs.reverse s with
      | .Rerr e => (Rerr e,s)
      | .Rval (v,s) => (Rval [v],s)
    | res => res
  | ([.Tick x],env,s) =>
    if h : s.clock = 0 then (Rerr (Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s)
  | ([.Force loc n],env,s) =>
    if ¬n < env.length then (Rerr (Rabort Rtype_error),s) else
    let w := EL n env
    match dest_thunk w s.refs with
    | .BadRef | .NotThunk => (Rerr (Rabort Rtype_error),s)
    | .IsThunk .Evaluated v => (Rval [v],s)
    | .IsThunk .NotEvaluated f =>
      match bvlSem.find_code (some loc) [w,f] s.code with
      | none => (Rerr (Rabort Rtype_error),s)
      | some (args,x) =>
        if h : s.clock = 0 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
        match evaluate ([x],args,dec_clock 1 s) with
        | (.Rerr (.Rraise (.Ret _)),s1) => (Rerr (Rabort Rtype_error),s1)
        | res => res
  | ([.Call ticks dest xs handler],env,s1) =>
    if dest = none ∧ handler.isSome then (Rerr (Rabort Rtype_error),s1) else
    match h : fix_clock s1 (evaluate (xs,env,s1)) with
    | (.Rval vs,s) =>
      match bvlSem.find_code dest vs s.code with
      | none => (Rerr (Rabort Rtype_error),s)
      | some (args,x) =>
        if h' : s.clock < ticks+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
        match hc : fix_clock (dec_clock (ticks+1) s) (evaluate ([x],args,dec_clock (ticks+1) s)) with
        | (.Rerr (.Rraise (.Exn v)),t) =>
          if handler = none then (Rerr (Rraise (.Exn v)),t) else
            match evaluate ([HOL.THE handler],v::env,t) with
            | (.Rerr (.Rraise (.Ret _)),s2) => (Rerr (Rabort Rtype_error),s2)
            | res => res
        | (.Rerr (.Rraise (.Ret _)),t) => (Rerr (Rabort Rtype_error),t)
        | res => res
    | res => res
  | ([.LetCall rets ticks dest xs y],env,s1) =>
    match h : fix_clock s1 (evaluate (xs,env,s1)) with
    | (.Rval vs,s) =>
      match bvlSem.find_code (some dest) vs s.code with
      | none => (Rerr (Rabort Rtype_error),s)
      | some (args,x) =>
        if h' : s.clock < ticks+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
        match hc : fix_clock (dec_clock (ticks+1) s) (evaluate ([x],args,dec_clock (ticks+1) s)) with
        | (.Rval _,t) => (Rerr (Rabort Rtype_error),t)
        | (.Rerr (.Rraise (.Ret ret_vs)),t) =>
          if ret_vs.length = rets then evaluate ([y],ret_vs++env,t) else (Rerr (Rabort Rtype_error),t)
        | res => res
    | res => res
termination_by p => (p.2.2.clock,sizeOf p.1)
decreasing_by
  all_goals
    try have pos := Aux.positive xs
    try have bound := Aux.clock_bound h
    try have bound2 := Aux.clock_bound hc
    try simp only [dec_clock] at bound2
    try simp only [dec_clock, List.cons.sizeOf_spec, List.nil.sizeOf_spec,
      bvi.exp.If.sizeOf_spec, bvi.exp.Let.sizeOf_spec, bvi.exp.Call.sizeOf_spec,
      bvi.exp.LetCall.sizeOf_spec, bvi.exp.Return.sizeOf_spec, bvi.exp.Force.sizeOf_spec,
      bvi.exp.Op.sizeOf_spec, bvi.exp.Raise.sizeOf_spec, bvi.exp.Tick.sizeOf_spec]
    first | (apply Prod.Lex.left; omega) | (apply Aux.smaller <;> omega)
/- HOL4: initial_state ffi code co cc pe aw k = <| clock := k; arch_width := aw;
    ffi := ffi; code := code; compile := cc; compile_oracle := co; refs := FEMPTY;
    global := NONE; ptr_eq_oracle := pe |> -/
def initial_state (ffi : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × backend_common.metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × backend_common.metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k : Nat) : state κ φ :=
  {refs := HOL.FEMPTY, clock := k, arch_width := aw, global := none, compile := cc,
   compile_oracle := co, code := code, ffi := ffi, ptr_eq_oracle := pe}
/- HOL4: semantics init_ffi code co cc pe aw start =
  let es = [bvi$Call 0 (SOME start) [] NONE] in let init = initial_state init_ffi code co cc pe aw in
    if ∃k e. FST (evaluate (es,[],init k)) = Rerr e ∧ e ≠ Rabort Rtimeout_error
       ∧ (!f. e ≠ Rabort (Rffi_error f)) then Fail else
    case some res. ∃k s r outcome. evaluate (es,[],init k) = (r,s) ∧
      (case r of | Rerr (Rabort (Rffi_error e)) => outcome = FFI_outcome e
       | Rval _ => outcome = Success | _ => F) ∧ res = Terminate outcome s.ffi.io_events
    of SOME res => res | NONE => Diverge (build_lprefix_lub
      (IMAGE (λk. fromList (SND (evaluate (es,[],init k))).ffi.io_events) UNIV)) -/
def semantics (io : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × metadata))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
    (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) : ffi.behaviour :=
  let es := [bvi.exp.Call 0 (some start) [] none]
  let init := initial_state io code co cc pe aw
  if ∃ k e, (evaluate (es,[],init k)).1 = Rerr e ∧ e ≠ Rabort Rtimeout_error ∧
      (∀ f, e ≠ Rabort (Rffi_error f)) then ffi.Fail else
  match option_some (fun res => ∃ (k : Nat) (s : state κ φ) (r : bvi_result) (outcome : ffi.outcome),
    evaluate (es,[],init k) = (r,s) ∧
    (match r with
     | .Rerr (.Rabort (.Rffi_error e)) => outcome = ffi.FFI_outcome e
     | .Rval _ => outcome = ffi.Success
     | _ => False) ∧ res = ffi.Terminate outcome s.ffi.io_events) with
  | some res => res
  | none => ffi.Diverge (build_lprefix_lub (IMAGE (fun k =>
      llist.fromList (evaluate (es,[],init k)).2.ffi.io_events) UNIV))

private abbrev exn_or_ret_repr := Sum bvlSem.v (List bvlSem.v)
/- HOL4: (∀a. exn_or_ret_ABS (exn_or_ret_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ exn_or_ret_REP (exn_or_ret_ABS r) = r -/
opaque exn_or_ret_bij : HOL.Aux.DatatypeBijection exn_or_ret_repr exn_or_ret := {
  abs := fun x => match x with | .inl v => .Exn v | .inr vs => .Ret vs
  rep := fun x => match x with | .Exn v => .inl v | .Ret vs => .inr vs
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; cases x <;> rfl
}
/- HOL4: bviSem$exn_or_ret_ABS -/
def exn_or_ret_ABS := exn_or_ret_bij.abs
/- HOL4: bviSem$exn_or_ret_REP -/
def exn_or_ret_REP := exn_or_ret_bij.rep
/- HOL4: exn_or_ret_CONS = exn_or_ret_ABS -/
abbrev exn_or_ret_CONS := exn_or_ret_ABS

private abbrev dest_thunk_ret_repr := Sum Unit (Sum Unit (ast.thunk_mode × bvlSem.v))
/- HOL4: (∀a. dest_thunk_ret_ABS (dest_thunk_ret_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ dest_thunk_ret_REP (dest_thunk_ret_ABS r) = r -/
opaque dest_thunk_ret_bij : HOL.Aux.DatatypeBijection dest_thunk_ret_repr dest_thunk_ret := {
  abs := fun x => match x with | .inl _ => .BadRef | .inr (.inl _) => .NotThunk | .inr (.inr (m,v)) => .IsThunk m v
  rep := fun x => match x with | .BadRef => .inl () | .NotThunk => .inr (.inl ()) | .IsThunk m v => .inr (.inr (m,v))
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro x; rcases x with a | (b | c) <;> cases ‹_› <;> rfl
}
/- HOL4: bviSem$dest_thunk_ret_ABS -/
def dest_thunk_ret_ABS := dest_thunk_ret_bij.abs
/- HOL4: bviSem$dest_thunk_ret_REP -/
def dest_thunk_ret_REP := dest_thunk_ret_bij.rep
/- HOL4: dest_thunk_ret_CONS = dest_thunk_ret_ABS -/
abbrev dest_thunk_ret_CONS := dest_thunk_ret_ABS

private abbrev state_repr (κ φ : Type) :=
  HOL.fmap Nat (bvlSem.ref bvlSem.v) × Nat × asm.arch_width × Option Nat ×
  (κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ)) ×
  (Nat → κ × List (Nat × Nat × bvi.exp × metadata)) ×
  HOL.num_map (Nat × bvi.exp × metadata) × ffi.ffi_state φ × (Nat → Nat → Prop)
/- HOL4: (∀a. state_ABS (state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_REP (state_ABS r) = r -/
opaque state_bij {κ φ : Type} : HOL.Aux.DatatypeBijection (state_repr κ φ) (state κ φ) := {
  abs := fun (a,b,c,d,e,f,g,h,i) => ⟨a,b,c,d,e,f,g,h,i⟩
  rep := fun s => (s.refs,s.clock,s.arch_width,s.global,s.compile,s.compile_oracle,s.code,s.ffi,s.ptr_eq_oracle)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro x; rcases x with ⟨a,b,c,d,e,f,g,h,i⟩; rfl
}
/- HOL4: bviSem$state_ABS -/
def state_ABS {κ φ : Type} := (state_bij (κ := κ) (φ := φ)).abs
/- HOL4: bviSem$state_REP -/
def state_REP {κ φ : Type} := (state_bij (κ := κ) (φ := φ)).rep
/- HOL4: state_CONS = state_ABS -/
abbrev state_CONS {κ φ : Type} := state_ABS (κ := κ) (φ := φ)

/- HOL4: r.clock <= (dec_clock x s).clock ==> r.clock <= s.clock -/
theorem LESS_EQ_dec_clock {κ' φ' : Type} {r : state κ φ} {x : Nat} {s : state κ' φ'} :
    r.clock ≤ (dec_clock x s).clock → r.clock ≤ s.clock := by
  simp [dec_clock]
  omega

/- HOL4: fix_clock s x = (res,s1) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {κ' φ' α : Type} {s : state κ φ} {x : α × state κ' φ'} {res : α}
    {s1 : state κ' φ'} : fix_clock s x = (res,s1) → s1.clock ≤ s.clock := by
  intro h
  have he := congrArg (fun p => p.2.clock) h
  simp only [fix_clock] at he
  omega

/- HOL4: do_app op args s1 = Rval (res,s2) ==> s2.clock = s1.clock -/
theorem do_app_const {κ φ : Type} {op : closLang.op} {args : List bvlSem.v}
    {s1 s2 : state κ φ} {res : bvlSem.v} :
    do_app op args s1 = Rval (res,s2) → s2.clock = s1.clock := by
  intro h
  unfold do_app at h
  split at h
  · unfold do_install at h
    dsimp +zetaHave only at h
    repeat' first
      | (solve |
          simp +zetaHave only [semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
          obtain ⟨_,rfl⟩ := h
          rfl)
      | split at h
    all_goals cases h
  · split at h
    · cases h
    · rename_i v t he
      cases h
      unfold do_app_aux at he
      dsimp +zetaHave only at he
      repeat' first
        | (solve |
            simp +zetaHave only [Option.some.injEq,Prod.mk.injEq] at he
            obtain ⟨_,rfl⟩ := he
            rfl)
        | (solve |
            rw [Option.map_eq_some_iff] at he
            obtain ⟨_,_,he⟩ := he
            cases he
            rfl)
        | (solve | cases he)
        | split at he
    · split at h
      · rename_i v t he
        cases h
        exact (bvlSem.do_app_const _ _ _ _ _ he).1
      · cases h
      · cases h

/- HOL4: !xs env s1 vs s2. (evaluate (xs,env,s1) = (vs,s2)) ==> s2.clock <= s1.clock -/
theorem evaluate_clock {κ φ : Type} :
    ∀ xs env (s1 : state κ φ) vs s2, evaluate (xs,env,s1) = (vs,s2) → s2.clock ≤ s1.clock := by
  have bound :
      ∀ p : List bvi.exp × List bvlSem.v × state κ φ,
        ∀ res t, evaluate p = (res,t) → t.clock ≤ p.2.2.clock := by
    intro p
    fun_induction evaluate p
    all_goals intro res t he
    all_goals try grind (splits := 12) only [Aux.clock_bound,do_app_const,dec_clock]
  intro xs env s1 res t he
  exact bound (xs,env,s1) res t he

/- HOL4: fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s) -/
theorem fix_clock_evaluate {κ φ : Type} (s : state κ φ) (xs : List bvi.exp) (env : List bvlSem.v) :
    fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s) := by
  have hc := evaluate_clock xs env s (evaluate (xs,env,s)).1 (evaluate (xs,env,s)).2 rfl
  simp only [fix_clock]
  have hm : min s.clock (evaluate (xs,env,s)).2.clock = (evaluate (xs,env,s)).2.clock :=
    Nat.min_eq_right hc
  simp [hm]

/- HOL4: evaluate_def -/
theorem evaluate_def {κ φ : Type} :
    (∀ (s : state κ φ) env, evaluate ([],env,s) = (Rval [],s)) ∧
    (∀ y xs x (s : state κ φ) env, evaluate (x::y::xs,env,s) =
      match evaluate ([x],env,s) with
      | (.Rval v1,s1) =>
        match evaluate (y::xs,env,s1) with
        | (.Rval vs,s2) => (Rval (HD v1::vs),s2)
        | res => res
      | res => res) ∧
    (∀ (s : state κ φ) n env, evaluate ([.Var n],env,s) =
      if n < LENGTH env then (Rval [EL n env],s) else (Rerr (Rabort Rtype_error),s)) ∧
    (∀ x3 x2 x1 (s : state κ φ) env, evaluate ([.If x1 x2 x3],env,s) =
      match evaluate ([x1],env,s) with
      | (.Rval vs,s1) =>
        if Boolv True = HD vs then evaluate ([x2],env,s1)
        else if Boolv False = HD vs then evaluate ([x3],env,s1)
        else (Rerr (Rabort Rtype_error),s1)
      | res => res) ∧
    (∀ xs x2 (s : state κ φ) env, evaluate ([.Let xs x2],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs,s1) => evaluate ([x2],vs ++ env,s1)
      | res => res) ∧
    (∀ x1 (s : state κ φ) env, evaluate ([.Raise x1],env,s) =
      match evaluate ([x1],env,s) with
      | (.Rval vs,s') => (Rerr (Rraise (Exn (HD vs))),s')
      | res => res) ∧
    (∀ xs (s : state κ φ) env, evaluate ([.Return xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs,s') => (Rerr (Rraise (Ret vs)),s')
      | res => res) ∧
    (∀ xs (s : state κ φ) op env, evaluate ([.Op op xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs,s') =>
        match do_app op (REVERSE vs) s' with
        | .Rval (v,s'') => (Rval [v],s'')
        | .Rerr e => (Rerr e,s')
      | res => res) ∧
    (∀ x (s : state κ φ) env, evaluate ([.Tick x],env,s) =
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s)
      else evaluate ([x],env,dec_clock 1 s)) ∧
    (∀ (s : state κ φ) n force_loc env, evaluate ([.Force force_loc n],env,s) =
      if ¬ n < LENGTH env then (Rerr (Rabort Rtype_error),s) else
      let thunk_v := EL n env
      match dest_thunk thunk_v s.refs with
      | .BadRef | .NotThunk => (Rerr (Rabort Rtype_error),s)
      | .IsThunk .Evaluated v => (Rval [v],s)
      | .IsThunk .NotEvaluated f =>
        match bvlSem.find_code (some force_loc) [thunk_v,f] s.code with
        | none => (Rerr (Rabort Rtype_error),s)
        | some (args,exp) =>
          if s.clock = 0 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
          match evaluate ([exp],args,dec_clock 1 s) with
          | (.Rerr (.Rraise (.Ret _)),s1) => (Rerr (Rabort Rtype_error),s1)
          | res => res) ∧
    (∀ xs ticks (s1 : state κ φ) handler env dest, evaluate ([.Call ticks dest xs handler],env,s1) =
      if dest = none ∧ handler.isSome then (Rerr (Rabort Rtype_error),s1) else
      match evaluate (xs,env,s1) with
      | (.Rval vs,s) =>
        match bvlSem.find_code dest vs s.code with
        | none => (Rerr (Rabort Rtype_error),s)
        | some (args,exp) =>
          if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
          match evaluate ([exp],args,dec_clock (ticks+1) s) with
          | (.Rerr (.Rraise (.Exn v)),s') =>
            match handler with
            | none => (Rerr (Rraise (.Exn v)),s')
            | some h =>
              match evaluate ([h],v::env,s') with
              | (.Rerr (.Rraise (.Ret _)),s2) => (Rerr (Rabort Rtype_error),s2)
              | res => res
          | (.Rerr (.Rraise (.Ret _)),s') => (Rerr (Rabort Rtype_error),s')
          | res => res
      | res => res) ∧
    (∀ y xs ticks (s1 : state κ φ) rets env dest, evaluate ([.LetCall rets ticks dest xs y],env,s1) =
      (match evaluate (xs,env,s1) with
      | (.Rval vs,s) =>
        match bvlSem.find_code (some dest) vs s.code with
        | none => (Rerr (Rabort Rtype_error),s)
        | some (args,exp) =>
          if s.clock < ticks + 1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0}) else
          match evaluate ([exp],args,dec_clock (ticks+1) s) with
          | (.Rval _,s') => (Rerr (Rabort Rtype_error),s')
          | (.Rerr (.Rraise (.Exn v)),s') => (Rerr (Rraise (.Exn v)),s')
          | (.Rerr (.Rraise (.Ret ret_vs)),s') =>
            if ret_vs.length = rets then evaluate ([y],ret_vs ++ env,s') else (Rerr (Rabort Rtype_error),s')
          | (.Rerr (.Rabort e),s') => (Rerr (Rabort e),s')
      | (.Rerr e,s) => (Rerr e,s))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    rw [evaluate]
  · intro y xs x s env
    rw [evaluate,fix_clock_evaluate]
    generalize evaluate ([x],env,s) = q
    rcases q with ⟨_ | _,_⟩ <;> rfl
  · intros
    rw [evaluate]
  · intro x3 x2 x1 s env
    rw [evaluate,fix_clock_evaluate]
    generalize evaluate ([x1],env,s) = q
    rcases q with ⟨_ | _,_⟩ <;> rfl
  · intro xs x2 s env
    rw [evaluate,fix_clock_evaluate]
    generalize evaluate (xs,env,s) = q
    rcases q with ⟨_ | _,_⟩ <;> rfl
  · intro x1 s env
    rw [evaluate]
  · intro xs s env
    rw [evaluate]
  · intro xs s op env
    rw [evaluate,fix_clock_evaluate]
    generalize evaluate (xs,env,s) = q
    rcases q with ⟨vs | _,t⟩
    · show _ = match do_app op vs.reverse t with
        | .Rval (v,s'') => (Rval [v],s'')
        | .Rerr e => (Rerr e,t)
      dsimp only
      generalize do_app op vs.reverse t = r
      rcases r with ⟨_,_⟩ | _ <;> rfl
    · rfl
  · intro x s env
    rw [evaluate]
    simp only [dite_eq_ite]
  · intro s n loc env
    rw [evaluate]
    simp only [dite_eq_ite,LENGTH]
  · intro xs ticks s1 handler env dest
    rw [evaluate]
    split
    · rfl
    · rw [fix_clock_evaluate]
      generalize evaluate (xs,env,s1) = q
      rcases q with ⟨vs | _,s⟩
      · dsimp only
        cases hf : bvlSem.find_code dest vs s.code with
        | none => rfl
        | some p =>
            obtain ⟨args,e⟩ := p
            dsimp only
            split
            · rfl
            · rw [fix_clock_evaluate]
              generalize evaluate ([e],args,dec_clock (ticks+1) s) = q
              rcases q with ⟨_ | (_ | _) | _,t⟩ <;> cases handler <;> simp [HOL.THE]
      · rfl
  · intro y xs ticks s1 rets env dest
    rw [evaluate,fix_clock_evaluate]
    generalize evaluate (xs,env,s1) = q
    rcases q with ⟨vs | _,s⟩
    · dsimp only
      cases hf : bvlSem.find_code (some dest) vs s.code with
      | none => rfl
      | some p =>
          obtain ⟨args,e⟩ := p
          dsimp only
          split
          · rfl
          · rw [fix_clock_evaluate]
            generalize evaluate ([e],args,dec_clock (ticks+1) s) = q
            rcases q with ⟨_ | (_ | _) | _,t⟩ <;> rfl
    · rfl

/- HOL4: evaluate_ind -/
theorem evaluate_ind {κ φ : Type} : ∀ P : List bvi.exp × List bvlSem.v × state κ φ → Prop,
    (∀ env s, P ([],env,s)) ∧
    (∀ x y xs env s, (∀ v4 s1 v1, evaluate ([x],env,s) = (v4,s1) ∧ v4 = Rval v1 → P (y::xs,env,s1)) ∧ P ([x],env,s) → P (x::y::xs,env,s)) ∧
    (∀ n env s, P ([.Var n],env,s)) ∧
    (∀ x1 x2 x3 env s, (∀ v2 s1 vs, evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧ Boolv True ≠ HD vs ∧ Boolv False = HD vs → P ([x3],env,s1)) ∧
      (∀ v2 s1 vs, evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧ Boolv True = HD vs → P ([x2],env,s1)) ∧ P ([x1],env,s) → P ([.If x1 x2 x3],env,s)) ∧
    (∀ xs x2 env s, (∀ v2 s1 vs, evaluate (xs,env,s) = (v2,s1) ∧ v2 = Rval vs → P ([x2],vs ++ env,s1)) ∧ P (xs,env,s) → P ([.Let xs x2],env,s)) ∧
    (∀ x1 env s, P ([x1],env,s) → P ([.Raise x1],env,s)) ∧
    (∀ xs env s, P (xs,env,s) → P ([.Return xs],env,s)) ∧
    (∀ op xs env s, P (xs,env,s) → P ([.Op op xs],env,s)) ∧
    (∀ x env s, (s.clock ≠ 0 → P ([x],env,dec_clock 1 s)) → P ([.Tick x],env,s)) ∧
    (∀ force_loc n env s, (∀ (thunk_v : bvlSem.v) (v1 : ast.thunk_mode) (v : bvlSem.v)
      (v' : List bvlSem.v × bvi.exp) (args : List bvlSem.v) (exp : bvi.exp),
      n < LENGTH env ∧ thunk_v = EL n env ∧ dest_thunk thunk_v s.refs = .IsThunk v1 v ∧ v1 = .NotEvaluated ∧
      bvlSem.find_code (some force_loc) [thunk_v,v] s.code = some v' ∧ v' = (args,exp) ∧ s.clock ≠ 0 →
      P ([exp],args,dec_clock 1 s)) → P ([.Force force_loc n],env,s)) ∧
    (∀ ticks dest xs handler env s1,
      (∀ (v8 : bvi_result) (s : state κ φ) (vs : List bvlSem.v)
          (v1 : List bvlSem.v × bvi.exp) (args : List bvlSem.v) (exp : bvi.exp)
          (v4 : bvi_result) (s' : state κ φ) v13 v18 (v : bvlSem.v) (x : bvi.exp),
        ¬ (dest = none ∧ handler.isSome) ∧
        evaluate (xs,env,s1) = (v8,s) ∧ v8 = Rval vs ∧
        bvlSem.find_code dest vs s.code = some v1 ∧ v1 = (args,exp) ∧
        ¬ (s.clock < ticks+1) ∧
        evaluate ([exp],args,dec_clock (ticks+1) s) = (v4,s') ∧
        v4 = Rerr v13 ∧ v13 = Rraise v18 ∧ v18 = .Exn v ∧ handler = some x →
        P ([x],v::env,s')) ∧
      (∀ (v8 : bvi_result) (s : state κ φ) (vs : List bvlSem.v)
          (v1 : List bvlSem.v × bvi.exp) (args : List bvlSem.v) (exp : bvi.exp),
        ¬ (dest = none ∧ handler.isSome) ∧
        evaluate (xs,env,s1) = (v8,s) ∧ v8 = Rval vs ∧
        bvlSem.find_code dest vs s.code = some v1 ∧ v1 = (args,exp) ∧
        ¬ (s.clock < ticks+1) →
        P ([exp],args,dec_clock (ticks+1) s)) ∧
      (¬ (dest = none ∧ handler.isSome) → P (xs,env,s1)) →
      P ([.Call ticks dest xs handler],env,s1)) ∧
    (∀ rets ticks dest xs y env s1,
      (∀ (v4 : bvi_result) (s : state κ φ) (vs : List bvlSem.v)
          (v : List bvlSem.v × bvi.exp) (args : List bvlSem.v) (exp : bvi.exp)
          (v2 : bvi_result) (s' : state κ φ) v7 v10 (ret_vs : List bvlSem.v),
        evaluate (xs,env,s1) = (v4,s) ∧ v4 = Rval vs ∧
        bvlSem.find_code (some dest) vs s.code = some v ∧ v = (args,exp) ∧
        ¬ (s.clock < ticks+1) ∧
        evaluate ([exp],args,dec_clock (ticks+1) s) = (v2,s') ∧
        v2 = Rerr v7 ∧ v7 = Rraise v10 ∧ v10 = .Ret ret_vs ∧ ret_vs.length = rets →
        P ([y],ret_vs ++ env,s')) ∧
      (∀ (v4 : bvi_result) (s : state κ φ) (vs : List bvlSem.v)
          (v : List bvlSem.v × bvi.exp) (args : List bvlSem.v) (exp : bvi.exp),
        evaluate (xs,env,s1) = (v4,s) ∧ v4 = Rval vs ∧
        bvlSem.find_code (some dest) vs s.code = some v ∧ v = (args,exp) ∧
        ¬ (s.clock < ticks+1) →
        P ([exp],args,dec_clock (ticks+1) s)) ∧
      P (xs,env,s1) →
      P ([.LetCall rets ticks dest xs y],env,s1)) →
    ∀ v v1 v2, P (v,v1,v2) := by
  rintro P ⟨hnil,hcons,hvar,hif,hlet,hraise,hreturn,hop,htick,hforce,hcall,hletcall⟩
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
      | apply hreturn
      | apply hop
      | apply htick
      | apply hforce
      | apply hcall
      | apply hletcall
    all_goals clear hnil hcons hvar hif hlet hraise hreturn hop htick hforce hcall hletcall
    all_goals repeat' first | constructor | intro
    all_goals try dsimp +zetaDelta only at *
    all_goals try simp_all only
    all_goals try grind (splits := 12) [HOL.THE]
  intro xs env s
  exact all (xs,env,s)

end bviSem
