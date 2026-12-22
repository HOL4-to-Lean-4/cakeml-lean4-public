import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.Sptree
import CakeML.Basis.Pure.Mlstring

open Classical
noncomputable section
namespace backend_common
open HOL asm mlstring

/- HOL4: is_smallnum aw i <=>
    -&(2 ** arch_width_bits aw DIV 4) <= i /\
    i < &(2 ** arch_width_bits aw DIV 4):int -/
def is_smallnum (aw : arch_width) (i : Int) : Prop :=
  let limit : Int := ((2 ^ arch_width_bits aw / 4 : Nat) : Int)
  (-limit) ≤ i ∧ i < limit

/- HOL4: smallnum_op = SmallAdd | SmallSub | SmallMult | SmallDiv | SmallMod
              | SmallLess | SmallLessEq | SmallGreater | SmallGreaterEq
              | SmallEqual -/
inductive smallnum_op where
  | SmallAdd
  | SmallSub
  | SmallMult
  | SmallDiv
  | SmallMod
  | SmallLess
  | SmallLessEq
  | SmallGreater
  | SmallGreaterEq
  | SmallEqual
  deriving Inhabited
export smallnum_op (SmallAdd SmallSub SmallMult SmallDiv SmallMod SmallLess SmallLessEq SmallGreater SmallGreaterEq SmallEqual)

/- HOL4: annotation = MustInline | Stub | BVI_Worker -/
inductive annotation where
  | MustInline
  | Stub
  | BVI_Worker
  deriving Inhabited
export annotation (MustInline Stub BVI_Worker)

/- HOL4: metadata = Metadata mlstring (annotation list) -/
inductive metadata where
  | Metadata : mlstring → List annotation → metadata
  deriving Inhabited
export metadata (Metadata)

/- HOL4: empty_metadata = Metadata (strlit "") [] -/
def empty_metadata := Metadata (mlit "") []

/- HOL4: add_annotation a (Metadata s annots) = Metadata s (annots ++ [a]) -/
def add_annotation (a : annotation) : metadata → metadata
  | .Metadata s annots => Metadata s (annots ++ [a])

/- HOL4: add_metadata md xs = MAP (\(n,args,e). (n,args,e,md)) xs -/
def add_metadata {α β γ δ : Type} (md : δ) (xs : List (α × β × γ)) :=
  MAP (fun (n, args, e) => (n, args, e, md)) xs

/- HOL4: opw = Andw | Orw | Xor | Add | Sub -/
inductive opw where
  | Andw
  | Orw
  | Xor
  | Add
  | Sub
  deriving Inhabited
export opw (Andw Orw Xor Add Sub)

/- HOL4: small_enough_int i <=> -268435457 <= i /\ i <= 268435457:int -/
def small_enough_int (i : Int) : Prop := -268435457 ≤ i ∧ i ≤ 268435457

/- HOL4: bind_tag      = 0 -/
def bind_tag : Nat := 0

/- HOL4: chr_tag       = 1 -/
def chr_tag : Nat := 1

/- HOL4: div_tag       = 2 -/
def div_tag : Nat := 2

/- HOL4: subscript_tag = 3 -/
def subscript_tag : Nat := 3

/- HOL4: false_tag = 0 -/
def false_tag : Nat := 0

/- HOL4: true_tag  = 1 -/
def true_tag : Nat := 1

/- HOL4: nil_tag   = 0 -/
def nil_tag : Nat := 0

/- HOL4: cons_tag  = 0 -/
def cons_tag : Nat := 0

/- HOL4: none_tag  = 0 -/
def none_tag : Nat := 0

/- HOL4: some_tag  = 0 -/
def some_tag : Nat := 0

/- HOL4: tuple_tag = 0 -/
def tuple_tag : Nat := 0

/- HOL4: runtime_ctor_tag (tag:num) = if tag < 10 then tag else 2 * (tag - 10) + 11 -/
def runtime_ctor_tag (tag : Nat) := if tag < 10 then tag else 2 * (tag - 10) + 11

/- HOL4: runtime_exn_tag (tag:num) = 2 * tag + 10 -/
def runtime_exn_tag (tag : Nat) := 2 * tag + 10

/- HOL4: is_exn_tag (tag:num) ⇔ 10 ≤ tag ∧ tag MOD 2 = 0 -/
def is_exn_tag (tag : Nat) : Prop := 10 ≤ tag ∧ tag % 2 = 0

/- HOL4: runtime_ctor_tag tag1 < runtime_ctor_tag tag2 ⇔ tag1 < tag2 -/
theorem runtime_ctor_tag_lt (tag1 tag2 : Nat) :
    runtime_ctor_tag tag1 < runtime_ctor_tag tag2 ↔ tag1 < tag2 := by
  unfold runtime_ctor_tag
  split <;> split <;> omega

/- HOL4: runtime_ctor_tag tag1 = runtime_ctor_tag tag2 ⇔ tag1 = tag2 -/
theorem runtime_ctor_tag_eq (tag1 tag2 : Nat) :
    runtime_ctor_tag tag1 = runtime_ctor_tag tag2 ↔ tag1 = tag2 := by
  unfold runtime_ctor_tag
  split <;> split <;> omega

/- HOL4: ¬is_exn_tag (runtime_ctor_tag tag) -/
theorem is_exn_tag_ctor (tag : Nat) : ¬is_exn_tag (runtime_ctor_tag tag) := by
  unfold is_exn_tag runtime_ctor_tag
  split <;> omega

/- HOL4: is_exn_tag (runtime_exn_tag tag) -/
theorem is_exn_tag_exn (tag : Nat) : is_exn_tag (runtime_exn_tag tag) := by
  unfold is_exn_tag runtime_exn_tag
  omega

/- HOL4: closure_tag = 30:num -/
def closure_tag : Nat := 30

/- HOL4: partial_app_tag = 31:num -/
def partial_app_tag : Nat := 31

/- HOL4: clos_tag_shift tag = if tag < 30 then tag:num else tag+2 -/
def clos_tag_shift (tag : Nat) := if tag < 30 then tag else tag + 2

/- HOL4: clos_tag_shift tag1 < clos_tag_shift tag2 ⇔ tag1 < tag2 -/
theorem clos_tag_shift_lt (tag1 tag2 : Nat) :
    clos_tag_shift tag1 < clos_tag_shift tag2 ↔ tag1 < tag2 := by
  unfold clos_tag_shift
  split <;> split <;> omega

/- HOL4: is_exn_tag (clos_tag_shift tag) ⇔ is_exn_tag tag -/
theorem is_exn_tag_shift (tag : Nat) :
    is_exn_tag (clos_tag_shift tag) ↔ is_exn_tag tag := by
  unfold is_exn_tag clos_tag_shift
  split <;> omega

/- HOL4: tra =
    | SourceLoc num (* start-row *) num (* start-col *) num (* end-row *) num (* end-col *)
    | Cons tra num
    | Union tra tra
    | None (* Dead trace, do not make traces at all *) -/
inductive tra where
  | SourceLoc : Nat → Nat → Nat → Nat → tra
  | Cons : tra → Nat → tra
  | Union : tra → tra → tra
  | None
  deriving Inhabited
export tra (SourceLoc Cons Union None)

/- HOL4: (∀a0 a1 a2 a3. tra_size (SourceLoc a0 a1 a2 a3) = 1 + (a0 + (a1 + (a2 + a3)))) ∧
  (∀a0 a1. tra_size (a0 ▷ a1) = 1 + (tra_size a0 + a1)) ∧
  (∀a0 a1. tra_size (Union a0 a1) = 1 + (tra_size a0 + tra_size a1)) ∧ tra_size None = 0 -/
def tra_size : tra → Nat
  | .SourceLoc a b c d => 1 + (a + (b + (c + d)))
  | .Cons t n => 1 + (tra_size t + n)
  | .Union t u => 1 + (tra_size t + tra_size u)
  | .None => 0

/- HOL4: Overload "▷" = ``backend_common$Cons`` -/
scoped infixl:65 " ▷ " => Cons

/- HOL4: orphan_trace = SourceLoc 2 2 1 1 -/
def orphan_trace := SourceLoc 2 2 1 1

/- HOL4: mk_cons tr n =
    case tr of
       | None => None
       | _    => Cons tr n -/
def mk_cons (tr : tra) (n : Nat) : tra :=
  match tr with
  | .None => .None
  | _ => .Cons tr n

/- HOL4: Overload "§" = ``backend_common$mk_cons`` -/
scoped infixl:65 " § " => mk_cons

/- HOL4: mk_union tr1 tr2 =
    case tr1 of
       | None => None
       | _    => case tr2 of
                  | None  => None
                  | _     => Union tr1 tr2 -/
def mk_union (tr1 tr2 : tra) : tra :=
  match tr1, tr2 with
  | .None, _ | _, .None => .None
  | _, _ => .Union tr1 tr2

/- HOL4: bool_to_tag b = if b then true_tag else false_tag -/
def bool_to_tag (b : Prop) := if b then true_tag else false_tag

/- HOL4: stack_num_stubs = 5n -/
def stack_num_stubs : Nat := 5

/- HOL4: word_num_stubs = stack_num_stubs + 1 (* raise *) + 1 (* store consts *) -/
def word_num_stubs := stack_num_stubs + 1 + 1

/- HOL4: data_num_stubs = word_num_stubs + (* general: *) 38 + (* bignum: *) 23 -/
def data_num_stubs := word_num_stubs + 38 + 23

/- HOL4: bvl_num_stubs = data_num_stubs + 8 + (* dummy to make it a multiple of 4 *) 4 -/
def bvl_num_stubs := data_num_stubs + 8 + 4

/- HOL4: bvl_to_bvi_namespaces = 4n -/
def bvl_to_bvi_namespaces : Nat := 4

/- HOL4: EVEN data_num_stubs -/
theorem data_num_stubs_EVEN : EVEN data_num_stubs := by
  change EVEN 68
  simp [EVEN]

/- HOL4: bvl_num_stubs MOD bvl_to_bvi_namespaces = 0 -/
theorem bvl_num_stub_MOD : bvl_num_stubs % bvl_to_bvi_namespaces = 0 := by
  rfl

/- HOL4: word_shift (bits:num) =
    (* this could be defined as LOG 2 bits - 3, but I want
       to be sure that LOG doesn't unnecessarily end up in the
       generated CakeML code *)
    if bits = 32 then 2 else 3:num -/
def word_shift (bits : Nat) : Nat := if bits = 32 then 2 else 3

/- HOL4: upper_n2w aw (n:num) =
    n2w (if aw = Arch32 then n * 2 ** 32 else n):word64 -/
def upper_n2w (aw : arch_width) (n : Nat) : word64 := n2w (if aw = Arch32 then n * 2 ^ 32 else n)

/- HOL4: list_delete [] s = s ∧
  list_delete (v::vs) s = list_delete vs (delete v s) -/
def list_delete {α : Type} : List Nat → spt α → spt α
  | [], s => s
  | v :: vs, s => list_delete vs (sptree.delete v s)

/- HOL4: !xs l n. lookup n (list_delete xs l) =
           if MEM n xs then NONE else lookup n l -/
theorem lookup_list_delete {α : Type} :
    ∀ (xs : List Nat) (l : spt α) (n : Nat),
      sptree.lookup n (list_delete xs l) = if MEM n xs then none else sptree.lookup n l := by
  intro xs
  induction xs with
  | nil => simp [list_delete, MEM]
  | cons x xs ih =>
    intro l n
    rw [list_delete, ih, Aux.lookup_delete]
    by_cases h : n = x <;> simp [MEM, h]

/- HOL4: bytes_to_mlstring (bs:word8 list) = implode (MAP (λw. CHR (w2n w)) bs) -/
def bytes_to_mlstring (bs : List word8) := implode (MAP (fun w => CHR (w2n w)) bs)

/- HOL4: bytes_to_mlstring (MAP (n2w o ORD) (explode s)) = s -/
theorem bytes_to_mlstring_explode (s : mlstring) :
    bytes_to_mlstring (MAP (n2w ∘ ORD) (explode s)) = s := by
  have h : (fun w : word8 => CHR (w2n w)) ∘ (n2w ∘ ORD) = id := by
    funext c
    change CHR (BitVec.ofNat (dimindex (Fin 8)) (ORD c)).toNat = c
    have bound : ORD c < 2 ^ 8 := c.val.isLt
    rw [BitVec.toNat_ofNat, Aux.dimindex_8, Nat.mod_eq_of_lt bound, CHR,
      dif_pos (show ORD c < 256 from bound)]
    rfl
  simp only [bytes_to_mlstring, MAP, List.map_map, h, List.map_id, implode_explode]

end backend_common
