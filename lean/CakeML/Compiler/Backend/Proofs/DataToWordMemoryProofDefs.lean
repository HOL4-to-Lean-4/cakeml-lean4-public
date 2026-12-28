import CakeML.Compiler.Backend.Gc.GcCombined
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Semantics.DataSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_memoryProof
open HOL
open asm (Arch32 arch_width arch_width_bits)
open ast (Evaluated NotEvaluated thunk_mode)
open backend_common (closure_tag cons_tag is_exn_tag partial_app_tag word_shift)
open bvlSem (MutBlock ValueArray ref)
open closLang (Con Str W64 const_part)
open dataSem (dest_thunk dest_thunk_ret do_cmp isClos v)
open data_to_word (Generational byte_len config encode_header gc_kind make_byte_header make_header shift_length small_int small_shift_length word64_tag)
open gc_combined (gen_state)
open gc_shared (ADDR_MAP Data DataElement ForwardPointer Pointer Unused el_length gc_related heap_address heap_element heap_expand heap_length heap_lookup heap_ok heap_split isDataElement isSomeDataElement reachable_addresses roots_ok)
open gen_gc (gen_gc_conf)
open misc (good_dimindex word_list word_list_exists)
open mlstring (explode mlstring)
open semanticPrimitives (cmp_result)
open set_sep (STAR emp fun2set one)
open sptree (domain lookup)
open stackLang (CurrHeap EndOfHeap GenStart GlobReal Globals HeapLength NextFree OtherHeap TriggerGC store_name)
open wordSem (Loc MustTerminate_limit Word isWord mem_load_byte_aux mem_store_byte_aux theWord word_loc)
open word_gcFunctions (decode_length)

/- HOL4: (∀a m dm. store_list a [] m dm = SOME m) ∧
  ∀a w ws m dm. store_list a (w::ws) m dm = if a ∈ dm then store_list (a + bytes_in_word) ws m⦇a ↦ w⦈ dm else NONE -/
def store_list {α : Type} : word α → List (word_loc α) → (word α → word_loc α) → (word α → Prop) → Option (word α → word_loc α)
  | a, [], m, dm => some m
  | a, w :: ws, m, dm =>
    if IN a dm then store_list (word_add a bytes_in_word) ws (UPDATE a w m) dm else none

/- HOL4: ∀m k dm a2 a1.
    memcopy k a1 a2 m dm =
    if k = 0 then SOME m
    else if a1 ∈ dm ∧ a2 ∈ dm then memcopy (k − 1) (a1 + bytes_in_word) (a2 + bytes_in_word) m⦇a2 ↦ m a1⦈ dm
    else NONE -/
def memcopy {α β : Type} (k : Nat) (a1 : word α) (a2 : word α) (m : word α → β) (dm : word α → Prop) : Option (word α → β) :=
  if k = 0 then some m
  else
    if IN a1 dm ∧ IN a2 dm then
      memcopy (k - 1) (word_add a1 bytes_in_word) (word_add a2 bytes_in_word) (UPDATE a2 (m a1) m) dm
    else none

/- HOL4: ∀m k dm a2 a1.
    memcopy_bwd k a1 a2 m dm =
    if k = 0 then SOME m
    else
      (let
         copy_source = a1 − bytes_in_word;
         copy_target = a2 − bytes_in_word
       in
         if copy_source ∈ dm ∧ copy_target ∈ dm then
           memcopy_bwd (k − 1) copy_source copy_target m⦇copy_target ↦ m copy_source⦈ dm
         else NONE) -/
def memcopy_bwd {α β : Type} (k : Nat) (a1 : word α) (a2 : word α) (m : word α → β) (dm : word α → Prop) : Option (word α → β) :=
  if k = 0 then some m
  else
    let copy_source := word_sub a1 bytes_in_word;
    let copy_target := word_sub a2 bytes_in_word;
    if IN copy_source dm ∧ IN copy_target dm then
      memcopy_bwd (k - 1) copy_source copy_target (UPDATE copy_target (m copy_source) m) dm
    else none

/- HOL4: ∀k a1 a2 m.
    copy_word_chunk k a1 a2 m =
    FOLDL (λnext i. next⦇a2 + n2w i * bytes_in_word ↦ m (a1 + n2w i * bytes_in_word)⦈) m (GENLIST I k) -/
def copy_word_chunk {α β : Type} (k : Nat) (a1 : word α) (a2 : word α) (m : word α → β) : word α → β :=
  FOLDL
    (fun next i =>
      UPDATE (word_add a2 (word_mul (n2w i) bytes_in_word)) (m (word_add a1 (word_mul (n2w i) bytes_in_word))) next)
    m (GENLIST I k)

/- HOL4: ∀m k dm a2 a1.
    memcopy6 k a1 a2 m dm =
    if k < 6 then memcopy k a1 a2 m dm
    else if EVERY (λi. a1 + n2w i * bytes_in_word ∈ dm ∧ a2 + n2w i * bytes_in_word ∈ dm) (GENLIST I 6) then
      memcopy6 (k − 6) (a1 + 6w * bytes_in_word) (a2 + 6w * bytes_in_word) (copy_word_chunk 6 a1 a2 m) dm
    else NONE -/
def memcopy6 {α β : Type} (k : Nat) (a1 : word α) (a2 : word α) (m : word α → β) (dm : word α → Prop) : Option (word α → β) :=
  if k < 6 then memcopy k a1 a2 m dm
  else
    if
        EVERY
          (fun i =>
            IN (word_add a1 (word_mul (n2w i) bytes_in_word)) dm ∧ IN (word_add a2 (word_mul (n2w i) bytes_in_word)) dm)
          (GENLIST I 6) then
      memcopy6 (k - 6) (word_add a1 (word_mul (n2w 6) bytes_in_word)) (word_add a2 (word_mul (n2w 6) bytes_in_word))
        (copy_word_chunk 6 a1 a2 m) dm
    else none

/- HOL4: (∀a m dm. eq_assum a m dm [] ⇔ T) ∧
  ∀a m dm v vs. eq_assum a m dm (v::vs) ⇔ a ∈ dm ∧ eq_assum (a + bytes_in_word) m dm vs -/
def eq_assum {α β γ : Type} : word α → β → (word α → Prop) → List γ → Prop
  | a, m, dm, [] => True
  | a, m, dm, v :: vs => IN a dm ∧ eq_assum (word_add a bytes_in_word) m dm vs

/- HOL4: (∀a m dm. eq_explode a m dm [] = []) ∧
  ∀a m dm v vs. eq_explode a m dm (v::vs) = (v,m a)::eq_explode (a + bytes_in_word) m dm vs -/
def eq_explode {α β γ δ : Type} : word γ → (word γ → β) → δ → List α → List (α × β)
  | a, m, dm, [] => []
  | a, m, dm, v :: vs => (v, m a) :: eq_explode (word_add a bytes_in_word) m dm vs

/- HOL4: ∀conf. tag_mask conf = (let l = dimindex (:α) − conf.len_size in (l − 1 '' 2) (¬0w)) -/
def tag_mask {α : Type} (conf : config) : word α :=
  let l := dimindex α - data_to_word.recordtype.config.seldef.len_size conf;
  word_slice (l - 1) 2 (word_1comp (n2w 0))

/- HOL4: ∀m n. all_ones m n = if m ≤ n then 0w else (m − 1 '' n) (¬0w) -/
def all_ones {α : Type} (m : Nat) (n : Nat) : word α :=
  if m ≤ n then n2w 0 else word_slice (m - 1) n (word_1comp (n2w 0))

/- HOL4: ∀n rep_len k. maxout_bits n rep_len k = if n < 2 ** rep_len − 1 then n2w n ≪ k else all_ones (k + rep_len) k -/
def maxout_bits {α : Type} (n : Nat) (rep_len : Nat) (k : Nat) : word α :=
  if n < 2 ^ rep_len - 1 then word_lsl (n2w n) k else all_ones (k + rep_len) k

/- HOL4: ∀conf tag len.
    ptr_bits conf tag len = maxout_bits tag conf.tag_bits (1 + conf.len_bits) ‖ maxout_bits len conf.len_bits 1 -/
def ptr_bits {α : Type} (conf : config) (tag : Nat) (len : Nat) : word α :=
  word_or
    (maxout_bits tag (data_to_word.recordtype.config.seldef.tag_bits conf)
      (1 + data_to_word.recordtype.config.seldef.len_bits conf))
    (maxout_bits len (data_to_word.recordtype.config.seldef.len_bits conf) 1)

/- HOL4: ∀i. Smallnum i = if i < 0 then 0w − n2w (Num (2 * (0 − i))) else n2w (Num (2 * i)) -/
def Smallnum {α : Type} (i : Int) : word α :=
  if i < int_of_num 0 then word_sub (n2w 0) (n2w (Num (int_of_num 2 * (int_of_num 0 - i))))
  else n2w (Num (int_of_num 2 * i))

/- HOL4: (∀bs be. write_bytes bs [] be = []) ∧
  ∀bs w ws be.
    write_bytes bs (w::ws) be =
    (let k = dimindex (:α) DIV 8 in bytes_to_word k 0w bs w be::write_bytes (DROP k bs) ws be) -/
def write_bytes {α : Type} : List (word (Fin 8)) → List (word α) → Prop → List (word α)
  | bs, [], be => []
  | bs, w :: ws, be =>
    let k := dimindex α / 8;
    bytes_to_word k (n2w 0) bs w be :: write_bytes (DROP k bs) ws be

inductive tag where
  | BlockTag (_ : Nat)
  | RefTag
  | BytesTag (_ : Prop) (_ : Nat)
  | ThunkTag (_ : thunk_mode)
  | NumTag (_ : Prop)
  | Word64Tag
  deriving Inhabited

/- HOL4: ∀tag xs. BlockRep tag xs = DataElement xs (LENGTH xs) (BlockTag tag,[]) -/
def BlockRep {α β : Type} (tag : Nat) (xs : List (heap_address α)) : heap_element α (data_to_word_memoryProof.tag × List β) :=
  heap_element.DataElement xs (LENGTH xs) (data_to_word_memoryProof.tag.BlockTag tag, [])

/- HOL4: ∀is_bigendian cmp_by_contents bs ws.
    Bytes is_bigendian cmp_by_contents bs ws =
    (let
       ws = write_bytes bs ws is_bigendian
     in
       DataElement [] (LENGTH ws) (BytesTag cmp_by_contents (LENGTH bs),MAP Word ws)) -/
def Bytes {α : Type} (is_bigendian : Prop) (cmp_by_contents : Prop) (bs : List (word (Fin 8))) (ws : List (word α)) : heap_element (word_loc α) (tag × List (word_loc α)) :=
  let ws := write_bytes bs ws is_bigendian;
  heap_element.DataElement [] (LENGTH ws) (tag.BytesTag cmp_by_contents (LENGTH bs), MAP Word ws)

/- HOL4: ∀i. Bignum i = (let (sign,payload) = i2mw i in DataElement [] (LENGTH payload) (NumTag sign,MAP Word payload)) -/
def Bignum {α β : Type} (i : Int) : heap_element β (tag × List (word_loc α)) :=
  let (sign, payload) := i2mw i;
  heap_element.DataElement [] (LENGTH payload) (tag.NumTag sign, MAP Word payload)

/- HOL4: ∀n. BlockNil n = n2w n ≪ 1 -/
def BlockNil {α : Type} (n : Nat) : word α := word_lsl (n2w n) 1

/- HOL4: ∀w. Word64Rep (:α) w =
      if dimindex (:α) < 64 then DataElement [] 2 (Word64Tag,[Word ((63 >< 32) w); Word ((31 >< 0) w)])
      else DataElement [] 1 (Word64Tag,[Word ((63 >< 0) w)]) -/
def Word64Rep (α : Type) {β : Type} (w : word (Fin 64)) : heap_element β (tag × List (word_loc α)) :=
  if dimindex α < 64 then .DataElement [] 2 (tag.Word64Tag, [.Word (word_extract 63 32 w), .Word (word_extract 31 0 w)])
  else .DataElement [] 1 (tag.Word64Tag, [.Word (word_extract 63 0 w)])

/- HOL4: ∀ev x. ThunkBlock ev x = DataElement [x] 1 (ThunkTag ev,[]) -/
def ThunkBlock {α β : Type} (ev : thunk_mode) (x : heap_address α) : heap_element α (tag × List β) :=
  heap_element.DataElement [x] 1 (tag.ThunkTag ev, [])

/- HOL4: ref_ptr_annot conf (SOME (MutBlock tg fin l c r)) = Word (ptr_bits conf tg (LENGTH l + 1 + LENGTH r)) ∧
  ref_ptr_annot conf NONE = Word 0w ∧ ref_ptr_annot conf (SOME (ValueArray v4)) = Word 0w ∧
  ref_ptr_annot conf (SOME (ByteArray v5 v6)) = Word 0w ∧ ref_ptr_annot conf (SOME (Thunk v7 v8)) = Word 0w -/
def ref_ptr_annot {α β : Type} : config → Option (ref β) → word_loc α
  | conf, some (MutBlock tg fin l c r) => Word (ptr_bits conf tg (LENGTH l + 1 + LENGTH r))
  | conf, none => Word (n2w 0)
  | conf, some (ValueArray v4) => Word (n2w 0)
  | conf, some (bvlSem.ByteArray v5 v6) => Word (n2w 0)
  | conf, some (bvlSem.Thunk v7 v8) => Word (n2w 0)

/- HOL4: (∀ck conf f heap i refs tf.
     small_int (dimindex (:α)) i ⇒ v_inv_ck ck conf (Number i) refs (Data (Word (Smallnum i)),f,tf,heap)) ∧
  (∀ck conf f heap i ptr refs tf.
     ¬small_int (dimindex (:α)) i ∧ heap_lookup ptr heap = SOME (Bignum i) ⇒
     v_inv_ck ck conf (Number i) refs (Pointer ptr (Word 0w),f,tf,heap)) ∧
  (∀ck conf f heap ptr refs tf w.
     heap_lookup ptr heap = SOME (Word64Rep (:α) w) ⇒ v_inv_ck ck conf (Word64 w) refs (Pointer ptr (Word 0w),f,tf,heap)) ∧
  (∀ck conf f heap n refs tf. v_inv_ck ck conf (CodePtr n) refs (Data (Loc n 0),f,tf,heap)) ∧
  (∀b ck conf f heap n refs tf.
     n ∈ FDOM f ∧ (∀ev v. lookup n refs ≠ SOME (Thunk ev v)) ∧
     (∀tg fin l c r. lookup n refs = SOME (MutBlock tg fin l c r) ⇒ ¬b) ⇒
     v_inv_ck ck conf (RefPtr b n) refs (Pointer f⟨n⟩ (ref_ptr_annot conf (lookup n refs)),f,tf,heap)) ∧
  (∀ck conf ev f heap n refs tf v x.
     lookup n refs = SOME (Thunk ev v) ∧ (ev = Evaluated ⇒ dest_thunk v refs = NotThunk) ∧ n ∈ FDOM f ∧
     heap_lookup f⟨n⟩ heap = SOME (ThunkBlock ev x) ∧ (ck ≠ 0 ⇒ v_inv_ck (ck − 1) conf v refs (x,f,tf,heap)) ⇒
     v_inv_ck ck conf (RefPtr F n) refs (Pointer f⟨n⟩ (Word 0w),f,tf,heap)) ∧
  (∀ck conf f heap n refs tf v x.
     lookup n refs = SOME (Thunk Evaluated v) ∧ dest_thunk v refs = NotThunk ∧
     (ck ≠ 0 ⇒ v_inv_ck (ck − 1) conf v refs (x,f,tf,heap)) ⇒
     v_inv_ck ck conf (RefPtr F n) refs (x,f,tf,heap)) ∧
  (∀ck conf f heap n refs tf ts vs.
     vs = [] ∧ ¬is_exn_tag n ∧ n < dimword (:α) DIV 4 ∧ ts = 0 ⇒
     v_inv_ck ck conf (Block ts n vs) refs (Data (Word (BlockNil n)),f,tf,heap)) ∧
  (∀ck conf f heap n ptr refs tf ts.
     is_exn_tag n ∧ ts = 0 ∧ heap_lookup ptr heap = SOME (BlockRep n []) ⇒
     v_inv_ck ck conf (Block ts n []) refs (Pointer ptr (Word (ptr_bits conf n 0)),f,tf,heap)) ∧
  ∀ck conf f heap n ptr refs tf ts vs xs.
    vs ≠ [] ∧ (ck ≠ 0 ⇒ LIST_REL (λv x. v_inv_ck (ck − 1) conf v refs (x,f,tf,heap)) vs xs) ∧ FLOOKUP tf ts = SOME ptr ∧
    heap_lookup ptr heap = SOME (BlockRep n xs) ⇒
    v_inv_ck ck conf (Block ts n vs) refs (Pointer ptr (Word (ptr_bits conf n (LENGTH xs))),f,tf,heap) -/
inductive v_inv_ck : {α : Type} →
  Nat →
    config →
      v →
        spt (ref v) →
          heap_address (word_loc α) ×
              fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))) →
            Prop where
  | rule1 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (i : Int) (refs : spt (ref v)) (tf : fmap Nat Nat),
        small_int (dimindex α) i →
          v_inv_ck ck conf (v.Number i) refs
            ((heap_address.Data (Word (Smallnum i)), f, tf, heap) :
              heap_address (word_loc α) ×
                fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule2 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (i : Int) (ptr : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat),
        ¬small_int (dimindex α) i ∧ heap_lookup ptr heap = some (Bignum i) →
          v_inv_ck ck conf (v.Number i) refs
            ((heap_address.Pointer ptr (Word (n2w 0)), f, tf, heap) :
              heap_address (word_loc α) ×
                fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule3 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (ptr : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat) (w : word (Fin 64)),
        heap_lookup ptr heap = some (Word64Rep α w) →
          v_inv_ck ck conf (v.Word64 w) refs
            ((heap_address.Pointer ptr (Word (n2w 0)), f, tf, heap) :
              heap_address (word_loc α) ×
                fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule4 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (n : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat),
        v_inv_ck ck conf (v.CodePtr n) refs
          ((heap_address.Data (Loc n 0), f, tf, heap) :
            heap_address (word_loc α) ×
              fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule5 : ∀ (b : Prop) (ck : Nat) (conf : config) (f : fmap Nat Nat)
        (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (n : Nat) (refs : spt (ref v))
        (tf : fmap Nat Nat),
        (IN n (FDOM f) ∧
            (∀ (ev : thunk_mode) (v : v), ¬lookup n refs = some (bvlSem.Thunk ev v)) ∧
              ∀ (tg : Nat) (fin : Prop) (l : List v) (c : v) (r : List v),
                lookup n refs = some (MutBlock tg fin l c r) → ¬b) →
          v_inv_ck ck conf (v.RefPtr b n) refs
            ((heap_address.Pointer (FAPPLY f n) (ref_ptr_annot conf (lookup n refs)), f, tf, heap) :
              heap_address (word_loc α) ×
                fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule6 : ∀ (ck : Nat) (conf : config) (ev : thunk_mode) (f : fmap Nat Nat)
        (heap : List (heap_element (word_loc α) (tag × List (word_loc α)))) (n : Nat) (refs : spt (ref v))
        (tf : fmap Nat Nat) (v : v) (x : heap_address (word_loc α)),
        lookup n refs = some (bvlSem.Thunk ev v) →
          (ev = Evaluated → dest_thunk v refs = dest_thunk_ret.NotThunk) →
            IN n (FDOM f) →
              heap_lookup (FAPPLY f n) heap = some (ThunkBlock ev x) →
                (¬ck = 0 → v_inv_ck (ck - (1 : Nat)) conf v refs (x, f, tf, heap)) →
                  v_inv_ck ck conf (dataSem.v.RefPtr False n) refs
                    ((heap_address.Pointer (FAPPLY f n) (Word (n2w 0)), f, tf, heap) :
                      heap_address (word_loc α) ×
                        fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule7 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (n : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat) (v : v) (x : heap_address (word_loc α)),
        lookup n refs = some (bvlSem.Thunk Evaluated v) →
          dest_thunk v refs = dest_thunk_ret.NotThunk →
            (¬ck = 0 → v_inv_ck (ck - (1 : Nat)) conf v refs (x, f, tf, heap)) →
              v_inv_ck ck conf (dataSem.v.RefPtr False n) refs (x, f, tf, heap)
  | rule8 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (n : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat) (ts : Nat) (vs : List v),
        vs = [] ∧ ¬is_exn_tag n ∧ n < dimword α / (4 : Nat) ∧ ts = 0 →
          v_inv_ck ck conf (v.Block ts n vs) refs
            ((heap_address.Data (Word (BlockNil n)), f, tf, heap) :
              heap_address (word_loc α) ×
                fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule9 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (n ptr : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat) (ts : Nat),
        is_exn_tag n ∧ ts = 0 ∧ heap_lookup ptr heap = some (BlockRep n []) →
          v_inv_ck ck conf (v.Block ts n []) refs
            ((heap_address.Pointer ptr (Word (ptr_bits conf n 0)), f, tf, heap) :
              heap_address (word_loc α) ×
                fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))
  | rule10 : ∀ (ck : Nat) (conf : config) (f : fmap Nat Nat) (heap : List (heap_element (word_loc α) (tag × List (word_loc α))))
        (n ptr : Nat) (refs : spt (ref v)) (tf : fmap Nat Nat) (ts : Nat) (vs : List v)
        (xs : List (heap_address (word_loc α))),
        ¬vs = [] →
          (¬ck = 0 → LENGTH vs = LENGTH xs) →
            (¬ck = 0 → ∀ p, p ∈ List.zip vs xs → v_inv_ck (ck - (1 : Nat)) conf p.1 refs (p.2, f, tf, heap)) →
            FLOOKUP tf ts = some ptr →
              heap_lookup ptr heap = some (BlockRep n xs) →
                v_inv_ck ck conf (v.Block ts n vs) refs
                  ((heap_address.Pointer ptr (Word (ptr_bits conf n (LENGTH xs))), f, tf, heap) :
                    heap_address (word_loc α) ×
                      fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))))

theorem v_inv_ckAux_LIST_REL {α β : Type} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β},
    LIST_REL R l1 l2 → LENGTH l1 = LENGTH l2 ∧ ∀ p, p ∈ List.zip l1 l2 → R p.1 p.2
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _ :: _, h => by simp [LIST_REL] at h
  | _ :: _, [], h => by simp [LIST_REL] at h
  | a :: l1, b :: l2, h => by
    simp only [LIST_REL] at h
    obtain ⟨h1, h2⟩ := v_inv_ckAux_LIST_REL h.2
    refine ⟨by simpa using h1, fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact h2 p hp

/- HOL4: ∀conf v refs x f tf heap. v_inv conf v refs (x,f,tf,heap) ⇔ ∀ck. v_inv_ck ck conf v refs (x,f,tf,heap) -/
def v_inv {α : Type} : config → dataSem.v → spt (ref dataSem.v) → heap_address (word_loc α) × fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))) → Prop
  | conf, v, refs, (x, f, tf, heap) => ∀ (ck : Nat), v_inv_ck ck conf v refs (x, f, tf, heap)

/- HOL4: (∀v0. get_refs (Number v0) = []) ∧ (∀v1. get_refs (Word64 v1) = []) ∧ (∀v2. get_refs (CodePtr v2) = []) ∧
  (∀v3 p. get_refs (RefPtr v3 p) = [p]) ∧ ∀v4 v5 vs. get_refs (Block v4 v5 vs) = FLAT (MAP get_refs vs) -/
def get_refs : v → List Nat
  | v.Number v0 => []
  | v.Word64 v1 => []
  | v.CodePtr v2 => []
  | v.RefPtr v3 p => [p]
  | v.Block v4 v5 vs => FLAT (MAP get_refs vs)

/- HOL4: ∀refs x res.
    ref_edge refs x res ⇔
    case lookup x refs of
      NONE => F
    | SOME (ValueArray ys) => MEM res (get_refs (Block 0 ARB ys))
    | SOME (ByteArray v14 v15) => F
    | SOME (Thunk v16 v) => MEM res (get_refs (Block 0 ARB [v]))
    | SOME (MutBlock v18 v19 l c r) => MEM res (get_refs (Block 0 ARB (l ++ [c] ++ r))) -/
def ref_edge (refs : spt (ref v)) (x : Nat) (res : Nat) : Prop :=
  match lookup x refs with
  | none => False
  | some v2 =>
    match v2 with
    | .ValueArray ys => MEM res (get_refs (v.Block 0 ARB ys))
    | .ByteArray _ _ => False
    | .Thunk _ v => MEM res (get_refs (dataSem.v.Block 0 ARB [v]))
    | .MutBlock _ _ l c r => MEM res (get_refs (v.Block 0 ARB (APPEND (APPEND l [c]) r)))

/- HOL4: ∀roots refs t. reachable_refs roots refs t ⇔ ∃x r. MEM x roots ∧ MEM r (get_refs x) ∧ (ref_edge refs)꙳ r t -/
def reachable_refs (roots : List v) (refs : spt (ref v)) (t : Nat) : Prop :=
  ∃ x r, MEM x roots ∧ MEM r (get_refs x) ∧ RTC (ref_edge refs) r t

/- HOL4: ∀xs. RefBlock xs = DataElement xs (LENGTH xs) (RefTag,[]) -/
def RefBlock {α β : Type} (xs : List (heap_address α)) : heap_element α (tag × List β) :=
  heap_element.DataElement xs (LENGTH xs) (tag.RefTag, [])

/- HOL4: ∀conf n refs f tf heap be.
    bc_ref_inv conf n refs (f,tf,heap,be) ⇔
    case (FLOOKUP f n,lookup n refs) of
      (NONE,v4) => F
    | (SOME x,NONE) => F
    | (SOME x,SOME (ValueArray ys)) =>
      ∃zs. heap_lookup x heap = SOME (RefBlock zs) ∧ LIST_REL (λz y. v_inv conf y refs (z,f,tf,heap)) zs ys
    | (SOME x,SOME (ByteArray flag bs)) =>
      (let
         ws = LENGTH bs DIV (dimindex (:α) DIV 8) + 1
       in
         heap_lookup x heap = SOME (Bytes be flag bs (REPLICATE ws 0w)))
    | (SOME x,SOME (Thunk ev v)) =>
      ∃z. heap_lookup x heap = SOME (ThunkBlock ev z) ∧ (ev = Evaluated ⇒ dest_thunk v refs = NotThunk) ∧
          v_inv conf v refs (z,f,tf,heap)
    | (SOME x,SOME (MutBlock tg fin l c r)) =>
      (∀gs. conf.gc_kind ≠ Generational gs) ∧ (¬fin ⇒ x ∉ IMAGE (FAPPLY tf) (FDOM tf)) ∧
      ∃zs.
        heap_lookup x heap = SOME (BlockRep tg zs) ∧ LIST_REL (λz y. v_inv conf y refs (z,f,tf,heap)) zs (l ++ [c] ++ r) -/
def bc_ref_inv {α : Type} : config → Nat → spt (ref v) → fmap Nat Nat × fmap Nat Nat × List (heap_element (word_loc α) (tag × List (word_loc α))) × Prop → Prop
  | conf, n, refs, (f, tf, heap, be) =>
    match (FLOOKUP f n, lookup n refs) with
    | (v3, v4) =>
      match v3 with
      | none => False
      | some x =>
        match v4 with
        | none => False
        | some v8 =>
          match v8 with
          | .ValueArray ys =>
            ∃ zs, heap_lookup x heap = some (RefBlock zs) ∧ LIST_REL (fun z y => v_inv conf y refs (z, f, tf, heap)) zs ys
          | .ByteArray flag bs =>
            let ws := LENGTH bs / (dimindex α / 8) + 1;
            heap_lookup x heap = some (Bytes be flag bs (REPLICATE ws (n2w 0)))
          | .Thunk ev v =>
            ∃ z,
              heap_lookup x heap = some (ThunkBlock ev z) ∧
                (ev = Evaluated → dest_thunk v refs = dest_thunk_ret.NotThunk) ∧ v_inv conf v refs (z, f, tf, heap)
          | .MutBlock tg fin l c r =>
            (∀ (gs : List Nat), ¬data_to_word.recordtype.config.seldef.gc_kind conf = Generational gs) ∧
              (¬fin → ¬IN x (IMAGE (FAPPLY tf) (FDOM tf))) ∧
                ∃ zs,
                  heap_lookup x heap = some (BlockRep tg zs) ∧
                    LIST_REL (fun z y => v_inv conf y refs (z, f, tf, heap)) zs (APPEND (APPEND l [c]) r)

/- HOL4: (∀xs v0 ts. v_all_ts (Block ts v0 xs) = ts::FLAT (MAP v_all_ts xs)) ∧ (∀v. v_all_ts (Number v) = []) ∧
  (∀v2. v_all_ts (Word64 v2) = []) ∧ (∀v6. v_all_ts (CodePtr v6) = []) ∧ ∀v8 v7. v_all_ts (RefPtr v7 v8) = [] -/
def v_all_ts : v → List Nat
  | v.Block ts v0 xs => ts :: FLAT (MAP v_all_ts xs)
  | dataSem.v.Number v => []
  | v.Word64 v2 => []
  | v.CodePtr v6 => []
  | v.RefPtr v7 v8 => []

/- HOL4: (find_ref (ValueArray l) x ⇔ MEM x l) ∧ (find_ref (Thunk m v) x ⇔ v = x) ∧
  (find_ref (MutBlock tg fin l c r) x ⇔ MEM x (l ++ [c] ++ r)) ∧ (find_ref (ByteArray v5 v6) v1 ⇔ F) -/
def find_ref {α : Type} : ref α → α → Prop
  | ValueArray l, x => MEM x l
  | bvlSem.Thunk m v, x => v = x
  | MutBlock tg fin l c r, x => MEM x (APPEND (APPEND l [c]) r)
  | bvlSem.ByteArray v5 v6, v1 => False

/- HOL4: ∀refs stack.
    all_ts refs stack =
    (let
       refs_v = {x | ∃n r. lookup n refs = SOME r ∧ find_ref r x}
     in
       {ts | ∃x. (x ∈ refs_v ∨ MEM x stack) ∧ MEM ts (v_all_ts x)}) -/
def all_ts (refs : spt (ref v)) (stack : List v) : Nat → Prop :=
  let refs_v := GSPEC fun x => (x, ∃ n r, lookup n refs = some r ∧ find_ref r x);
  GSPEC fun ts => (ts, ∃ x, (IN x refs_v ∨ MEM x stack) ∧ MEM ts (v_all_ts x))

/- HOL4: ∀b1 b2. be_ok b1 b2 ⇔ b1 = b2 -/
def be_ok {α : Type} (b1 : α) (b2 : α) : Prop := b1 = b2

/- HOL4: (∀xs ts tag l. v_all_vs (Block ts tag l::xs) = Block ts tag l::v_all_vs l ++ v_all_vs xs) ∧
  (∀xs v2. v_all_vs (Number v2::xs) = Number v2::v_all_vs xs) ∧
  (∀xs v3. v_all_vs (Word64 v3::xs) = Word64 v3::v_all_vs xs) ∧
  (∀xs v7. v_all_vs (CodePtr v7::xs) = CodePtr v7::v_all_vs xs) ∧
  (∀xs v9 v8. v_all_vs (RefPtr v8 v9::xs) = RefPtr v8 v9::v_all_vs xs) ∧ v_all_vs [] = [] -/
def v_all_vs : List v → List v
  | v.Block ts tag l :: xs => APPEND (v.Block ts tag l :: v_all_vs l) (v_all_vs xs)
  | v.Number v2 :: xs => v.Number v2 :: v_all_vs xs
  | v.Word64 v3 :: xs => v.Word64 v3 :: v_all_vs xs
  | v.CodePtr v7 :: xs => v.CodePtr v7 :: v_all_vs xs
  | v.RefPtr v8 v9 :: xs => v.RefPtr v8 v9 :: v_all_vs xs
  | [] => []

/- HOL4: ∀refs stack.
    all_vs refs stack =
    {v | ∃n l. lookup n refs = SOME (ValueArray l) ∧ MEM v (v_all_vs l)} ∪
    {v | ∃n ev x. lookup n refs = SOME (Thunk ev x) ∧ MEM v (v_all_vs [x])} ∪
    {v | ∃n tg fin l c r. lookup n refs = SOME (MutBlock tg fin l c r) ∧ MEM v (v_all_vs (l ++ [c] ++ r))} ∪
    {v | MEM v (v_all_vs stack)} -/
def all_vs (refs : spt (ref v)) (stack : List v) : v → Prop :=
  UNION
    (UNION
      (UNION (GSPEC fun v => (v, ∃ n l, lookup n refs = some (ValueArray l) ∧ MEM v (v_all_vs l)))
        (GSPEC fun v => (v, ∃ n ev x, lookup n refs = some (bvlSem.Thunk ev x) ∧ MEM v (v_all_vs [x]))))
      (GSPEC fun v =>
        (v,
          ∃ n tg fin l c r,
            lookup n refs = some (MutBlock tg fin l c r) ∧ MEM v (v_all_vs (APPEND (APPEND l [c]) r)))))
    (GSPEC fun v => (v, MEM v (v_all_vs stack)))

/- HOL4: ∀ts vs.
    blocks_unique ts vs ⇔
    ∀t a1 xs1 a2 xs2. Block t a1 xs1 ∈ vs ∧ xs1 ≠ [] ∧ Block t a2 xs2 ∈ vs ∧ xs2 ≠ [] ⇒ a1 = a2 ∧ xs1 = xs2 ∧ t < ts -/
def blocks_unique (ts : Nat) (vs : v → Prop) : Prop :=
  ∀ (t a1 : Nat) (xs1 : List v) (a2 : Nat) (xs2 : List v),
    IN (v.Block t a1 xs1) vs ∧ ¬xs1 = [] ∧ IN (v.Block t a2 xs2) vs ∧ ¬xs2 = [] → a1 = a2 ∧ xs1 = xs2 ∧ t < ts

/- HOL4: ∀conf ts stack refs roots heap be.
    bc_stack_ref_inv conf ts stack refs (roots,heap,be) ⇔
    ∃f tf.
      INJ (FAPPLY f) (FDOM f) {a | isSomeDataElement (heap_lookup a heap)} ∧ FDOM f ⊆ domain refs ∧
      INJ (FAPPLY tf) (FDOM tf) {a | isSomeDataElement (heap_lookup a heap)} ∧ FDOM tf ⊆ all_ts refs stack ∧
      FDOM tf ⊆ {n | n < ts} ∧ be_ok conf.be be ∧ blocks_unique ts (all_vs refs stack) ∧
      LIST_REL (λv x. v_inv conf v refs (x,f,tf,heap)) stack roots ∧
      ∀n. reachable_refs stack refs n ∧ n ∈ FDOM f ⇒ bc_ref_inv conf n refs (f,tf,heap,be) -/
def bc_stack_ref_inv {α : Type} : config → Nat → List v → spt (ref v) → List (heap_address (word_loc α)) × List (heap_element (word_loc α) (tag × List (word_loc α))) × Prop → Prop
  | conf, ts, stack, refs, (roots, heap, be) =>
    ∃ f tf,
      INJ (FAPPLY f) (FDOM f) (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap))) ∧
        SUBSET (FDOM f) (domain refs) ∧
          INJ (FAPPLY tf) (FDOM tf) (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap))) ∧
            SUBSET (FDOM tf) (all_ts refs stack) ∧
              SUBSET (FDOM tf) (GSPEC fun n => (n, n < ts)) ∧
                be_ok (data_to_word.recordtype.config.seldef.be conf) be ∧
                  blocks_unique ts (all_vs refs stack) ∧
                    LIST_REL (fun v x => v_inv conf v refs (x, f, tf, heap)) stack roots ∧
                      ∀ (n : Nat), reachable_refs stack refs n ∧ IN n (FDOM f) → bc_ref_inv conf n refs (f, tf, heap, be)

/- HOL4: ∀a heap. data_up_to a heap ⇔ ∃h1 h2. heap_split a heap = SOME (h1,h2) ∧ EVERY isDataElement h1 -/
def data_up_to {α β : Type} (a : Nat) (heap : List (heap_element α β)) : Prop :=
  ∃ h1 h2, heap_split a heap = some (h1, h2) ∧ EVERY isDataElement h1

/- HOL4: ∀ptr l heap.
    unused_space_inv ptr l heap ⇔
    (l ≠ 0 ⇒ heap_lookup ptr heap = SOME (Unused (l − 1))) ∧ ptr + l ≤ heap_length heap ∧ data_up_to ptr heap -/
def unused_space_inv {α β : Type} (ptr : Nat) (l : Nat) (heap : List (heap_element α β)) : Prop :=
  (¬l = 0 → heap_lookup ptr heap = some (heap_element.Unused (l - 1))) ∧
    ptr + l ≤ heap_length heap ∧ data_up_to ptr heap

/- HOL4: ∀t. isMutTag t ⇔ t = RefTag ∨ ∃ev. t = ThunkTag ev -/
def isMutTag (t : tag) : Prop := t = tag.RefTag ∨ ∃ ev, t = tag.ThunkTag ev

/- HOL4: (isRef (DataElement ys l (tag,qs)) ⇔ isMutTag tag) ∧ (isRef (Unused v) ⇔ F) ∧ (isRef (ForwardPointer v1 v2 v3) ⇔ F) -/
def isRef {α β : Type} : heap_element α (data_to_word_memoryProof.tag × β) → Prop
  | heap_element.DataElement ys l (tag, qs) => isMutTag tag
  | heap_element.Unused v => False
  | heap_element.ForwardPointer v1 v2 v3 => False

/- HOL4: ∀heap refs_start gen_start.
    gen_start_ok heap refs_start gen_start ⇔
    ∃h1 h2.
      heap_split gen_start heap = SOME (h1,h2) ∧
      ∀xs l d p e. MEM (DataElement xs l d) h1 ∧ MEM (Pointer p e) xs ⇒ p < gen_start ∨ refs_start ≤ p -/
def gen_start_ok {α β : Type} (heap : List (heap_element α β)) (refs_start : Nat) (gen_start : Nat) : Prop :=
  ∃ h1 h2,
    heap_split gen_start heap = some (h1, h2) ∧
      ∀ (xs : List (heap_address α)) (l : Nat) (d : β) (p : Nat) (e : α),
        MEM (heap_element.DataElement xs l d) h1 ∧ MEM (heap_address.Pointer p e) xs →
          p < gen_start ∨ refs_start ≤ p

/- HOL4: ∀a refs_start heap v0 starts.
    gen_state_ok a refs_start heap (GenState v0 starts) ⇔
    EVERY (λs. s ≤ a) starts ∧ EVERY (gen_start_ok heap refs_start) starts -/
def gen_state_ok {α β : Type} : Nat → Nat → List (heap_element α β) → gen_state → Prop
  | a, refs_start, heap, gen_state.GenState v0 starts =>
    EVERY (fun s => s ≤ a) starts ∧ EVERY (gen_start_ok heap refs_start) starts

/- HOL4: ∀c a sp sp1 gens heap.
    gc_kind_inv c a sp sp1 gens heap ⇔
    case c.gc_kind of
      None => sp1 = 0
    | Simple => sp1 = 0
    | Generational sizes =>
      gen_state_ok a (a + sp + sp1) heap gens ∧
      ∃h1 h2. heap_split (a + sp + sp1) heap = SOME (h1,h2) ∧ EVERY (λx. ¬isRef x) h1 ∧ EVERY isRef h2 -/
def gc_kind_inv {α β : Type} (c : config) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (heap : List (heap_element α (tag × β))) : Prop :=
  match data_to_word.recordtype.config.seldef.gc_kind c with
  | .Generational _ =>
    gen_state_ok a (a + sp + sp1) heap gens ∧
      ∃ h1 h2, heap_split (a + sp + sp1) heap = some (h1, h2) ∧ EVERY (fun x => ¬isRef x) h1 ∧ EVERY isRef h2
  | _ => sp1 = 0

/- HOL4: ∀conf stack refs roots heap be a sp sp1 gens limit ts.
    abs_ml_inv conf stack refs (roots,heap,be,a,sp,sp1,gens) limit ts ⇔
    roots_ok roots heap ∧ heap_ok heap limit ∧ gc_kind_inv conf a sp sp1 gens heap ∧
    unused_space_inv a (sp + sp1) heap ∧ bc_stack_ref_inv conf ts stack refs (roots,heap,be) -/
def abs_ml_inv {α : Type} : config → List v → spt (ref v) → List (heap_address (word_loc α)) ×
  List (heap_element (word_loc α) (tag × List (word_loc α))) × Prop × Nat × Nat × Nat × gen_state → Nat → Nat → Prop
  | conf, stack, refs, (roots, heap, be, a, sp, sp1, gens), limit, ts =>
    roots_ok roots heap ∧
      heap_ok heap limit ∧
        gc_kind_inv conf a sp sp1 gens heap ∧
          unused_space_inv a (sp + sp1) heap ∧ bc_stack_ref_inv conf ts stack refs (roots, heap, be)

/- HOL4: ∀refs n. evaluated_thunk_ptr refs n ⇔ ∃v. lookup n refs = SOME (Thunk Evaluated v) -/
def evaluated_thunk_ptr {α : Type} (refs : spt (ref α)) (n : Nat) : Prop :=
  ∃ v, lookup n refs = some (bvlSem.Thunk Evaluated v)

/- HOL4: ∀inline h1.
    (∀x. gc_inline_rel inline h1 x x) ∧
    ∀block p u x. heap_lookup p h1 = SOME block ∧ inline block x ⇒ gc_inline_rel inline h1 (Pointer p u) x -/
inductive gc_inline_rel : {α β γ : Type} →
  (heap_element α β → heap_address γ → Prop) → List (heap_element α β) → heap_address γ → heap_address γ → Prop where
  | rule1 : ∀ (inline : heap_element α β → heap_address γ → Prop) (h1 : List (heap_element α β)) (x : heap_address γ),
        gc_inline_rel inline h1 x x
  | rule2 : ∀ (inline : heap_element α β → heap_address γ → Prop) (h1 : List (heap_element α β)) (block : heap_element α β)
        (p : Nat) (u : γ) (x : heap_address γ),
        heap_lookup p h1 = some block ∧ inline block x → gc_inline_rel inline h1 (heap_address.Pointer p u) x

/- HOL4: ∀inline h1.
    (∀x. gc_heap_inline_rel inline h1 x x) ∧
    ∀d n xs ys.
      LIST_REL (gc_inline_rel inline h1) xs ys ⇒ gc_heap_inline_rel inline h1 (DataElement xs n d) (DataElement ys n d) -/
inductive gc_heap_inline_rel : {α β γ δ : Type} →
  (heap_element α β → heap_address γ → Prop) → List (heap_element α β) → heap_element γ δ → heap_element γ δ → Prop where
  | rule1 : ∀ (inline : heap_element α β → heap_address γ → Prop) (h1 : List (heap_element α β)) (x : heap_element γ δ),
        gc_heap_inline_rel inline h1 x x
  | rule2 : ∀ (inline : heap_element α β → heap_address γ → Prop) (h1 : List (heap_element α β)) (d : δ) (n : Nat)
        (xs ys : List (heap_address γ)),
        LIST_REL (gc_inline_rel inline h1) xs ys →
          gc_heap_inline_rel inline h1 (heap_element.DataElement xs n d) (heap_element.DataElement ys n d)

/- HOL4: ∀inline r1 h1 r2 h2.
    gc_inline inline (r1,h1) (r2,h2) ⇔
    LIST_REL (gc_inline_rel inline h1) r1 r2 ∧ LIST_REL (gc_heap_inline_rel inline h1) h1 h2 -/
def gc_inline {α β : Type} : (heap_element α β → heap_address α → Prop) → List (heap_address α) × List (heap_element α β) → List (heap_address α) × List (heap_element α β) → Prop
  | inline, (r1, h1), (r2, h2) =>
    LIST_REL (gc_inline_rel inline h1) r1 r2 ∧ LIST_REL (gc_heap_inline_rel inline h1) h1 h2

/- HOL4: ∀f r1 h1 r2 h2.
    gc_related_roots_heap f (r1,h1) (r2,h2) ⇔
    gc_related f h1 h2 ∧ r2 = ADDR_MAP (FAPPLY f) r1 ∧ ∀ptr u. MEM (Pointer ptr u) r1 ⇒ ptr ∈ FDOM f -/
def gc_related_roots_heap {α β γ : Type} : fmap Nat Nat → List (heap_address α) × List (heap_element β γ) → List (heap_address α) × List (heap_element β γ) → Prop
  | f, (r1, h1), (r2, h2) =>
    gc_related f h1 h2 ∧
      r2 = ADDR_MAP (FAPPLY f) r1 ∧
        ∀ (ptr : Nat) (u : α), MEM (heap_address.Pointer ptr u) r1 → IN ptr (FDOM f)

/- HOL4: ∀inline f r1 h1 r2 h2.
    gc_inline_related inline f (r1,h1) (r2,h2) ⇔
    ∃ri hi. gc_inline inline (r1,h1) (ri,hi) ∧ gc_related_roots_heap f (ri,hi) (r2,h2) -/
def gc_inline_related {α β : Type} : (heap_element α β → heap_address α → Prop) → fmap Nat Nat → List (heap_address α) × List (heap_element α β) → List (heap_address α) × List (heap_element α β) → Prop
  | inline, f, (r1, h1), (r2, h2) =>
    ∃ ri hi, gc_inline inline (r1, h1) (ri, hi) ∧ gc_related_roots_heap f (ri, hi) (r2, h2)

/- HOL4: ∀roots heap.
    all_reachable_from_roots roots heap ⇔
    ∀p xs l d. heap_lookup p heap = SOME (DataElement xs l d) ⇒ p ∈ reachable_addresses roots heap -/
def all_reachable_from_roots {α β γ : Type} (roots : List (heap_address α)) (heap : List (heap_element β γ)) : Prop :=
  ∀ (p : Nat) (xs : List (heap_address β)) (l : Nat) (d : γ),
    heap_lookup p heap = some (heap_element.DataElement xs l d) → IN p (reachable_addresses roots heap)

/- HOL4: ∀limit. make_gc_conf limit = <|limit := limit; isRef := isMutTag ∘ FST|> -/
def make_gc_conf {α : Type} (limit : Nat) : gen_gc_conf (tag × α) :=
  { limit := limit, isRef := isMutTag ∘ Prod.fst : gen_gc_conf (tag × α) }

/- HOL4: ∀conf a.
    reset_gens conf a =
    case conf.gc_kind of
      None => GenState 0 []
    | Simple => GenState 0 []
    | Generational sizes => GenState 0 (MAP (K a) sizes) -/
def reset_gens (conf : config) (a : Nat) : gen_state :=
  match data_to_word.recordtype.config.seldef.gc_kind conf with
  | .Generational sizes => gen_state.GenState 0 (MAP (K a) sizes)
  | _ => gen_state.GenState 0 []

/- HOL4: ∀v0 xs. has_gen (GenState v0 xs) ⇔ xs ≠ [] -/
def has_gen : gen_state → Prop
  | gen_state.GenState v0 xs => ¬xs = []

/- HOL4: data_pointers [] = [] ∧
  (∀z y x rest.
     data_pointers (DataElement x y z::rest) = 0::MAP (λn. n + el_length (DataElement x y z)) (data_pointers rest)) ∧
  (∀v2 rest. data_pointers (Unused v2::rest) = MAP (λn. n + el_length (Unused v2)) (data_pointers rest)) ∧
  ∀v5 v4 v3 rest.
    data_pointers (ForwardPointer v3 v4 v5::rest) =
    MAP (λn. n + el_length (ForwardPointer v3 v4 v5)) (data_pointers rest) -/
def data_pointers {α β : Type} : List (heap_element α β) → List Nat
  | [] => []
  | heap_element.DataElement x y z :: rest =>
    0 :: MAP (fun n => n + el_length (heap_element.DataElement x y z)) (data_pointers rest)
  | heap_element.Unused v2 :: rest =>
    MAP (fun n => n + el_length (heap_element.Unused v2 : heap_element α β)) (data_pointers rest)
  | heap_element.ForwardPointer v3 v4 v5 :: rest =>
    MAP (fun n => n + el_length (heap_element.ForwardPointer v3 v4 v5 : heap_element α β)) (data_pointers rest)

/- HOL4: ∀heap p. lookup_len heap p = case heap_lookup p heap of NONE => 0 | SOME x => el_length x -/
def lookup_len {α β : Type} (heap : List (heap_element α β)) (p : Nat) : Nat :=
  match heap_lookup p heap with
  | none => 0
  | some x => el_length x

/- HOL4: ∀heap. data_length heap = SUM (MAP (lookup_len heap) (data_pointers heap)) -/
def data_length {α β : Type} (heap : List (heap_element α β)) : Nat :=
  SUM (MAP (lookup_len heap) (data_pointers heap))

/- HOL4: (∀a y. heap_store a y [] = ([],F)) ∧
  ∀a y x xs.
    heap_store a y (x::xs) =
    if a = 0 then (y ++ xs,el_length x = heap_length y)
    else if a < el_length x then (x::xs,F)
    else (let (xs,c) = heap_store (a − el_length x) y xs in (x::xs,c)) -/
def heap_store {α β : Type} : Nat → List (heap_element α β) → List (heap_element α β) → List (heap_element α β) × Prop
  | a, y, [] => ([], False)
  | a, y, x :: xs =>
    if a = 0 then (APPEND y xs, el_length x = heap_length y)
    else
      if a < el_length x then (x :: xs, False)
      else
        let (xs, c) := heap_store (a - el_length x) y xs;
        (x :: xs, c)

/- HOL4: ∀x. isUnused x ⇔ ∃k. x = Unused k -/
def isUnused {α β : Type} (x : heap_element α β) : Prop := ∃ k, x = heap_element.Unused k

/- HOL4: ∀x. isSomeUnused x ⇔ ∃k. x = SOME (Unused k) -/
def isSomeUnused {α β : Type} (x : Option (heap_element α β)) : Prop := ∃ k, x = some (heap_element.Unused k)

/- HOL4: ∀a sp x xs.
    heap_store_unused a sp x xs =
    if heap_lookup a xs = SOME (Unused (sp − 1)) ∧ el_length x ≤ sp then
      heap_store a (heap_expand (sp − el_length x) ++ [x]) xs
    else (xs,F) -/
def heap_store_unused {α β : Type} (a : Nat) (sp : Nat) (x : heap_element α β) (xs : List (heap_element α β)) : List (heap_element α β) × Prop :=
  if heap_lookup a xs = some (heap_element.Unused (sp - 1)) ∧ el_length x ≤ sp then
    heap_store a (APPEND (heap_expand (sp - el_length x)) [x]) xs
  else (xs, False)

/- HOL4: ∀a sp x xs.
    heap_store_unused_alt a sp x xs =
    if heap_lookup a xs = SOME (Unused (sp − 1)) ∧ el_length x ≤ sp then
      heap_store a ([x] ++ heap_expand (sp − el_length x)) xs
    else (xs,F) -/
def heap_store_unused_alt {α β : Type} (a : Nat) (sp : Nat) (x : heap_element α β) (xs : List (heap_element α β)) : List (heap_element α β) × Prop :=
  if heap_lookup a xs = some (heap_element.Unused (sp - 1)) ∧ el_length x ≤ sp then
    heap_store a (APPEND [x] (heap_expand (sp - el_length x))) xs
  else (xs, False)

/- HOL4: ∀heap heap2.
    heap_store_rel heap heap2 ⇔
    ∀ptr. isSomeDataElement (heap_lookup ptr heap) ⇒ heap_lookup ptr heap2 = heap_lookup ptr heap -/
def heap_store_rel {α β : Type} (heap : List (heap_element α β)) (heap2 : List (heap_element α β)) : Prop :=
  ∀ (ptr : Nat), isSomeDataElement (heap_lookup ptr heap) → heap_lookup ptr heap2 = heap_lookup ptr heap

/- HOL4: (∀conf t a. list_to_BlockReps conf t a [] = ARB) ∧
  ∀conf t a h l.
    list_to_BlockReps conf t a (h::l) =
    case l of
      [] => [BlockRep cons_tag [h; t]]
    | v2::v3 =>
      BlockRep cons_tag [h; Pointer (a + 3) (Word (ptr_bits conf cons_tag 2))]::list_to_BlockReps conf t (a + 3) l -/
def list_to_BlockReps {α β : Type} : config → heap_address (word_loc α) → Nat → List (heap_address (word_loc α)) → List (heap_element (word_loc α) (tag × List β))
  | conf, t, a, [] => ARB
  | conf, t, a, h :: l =>
    match l with
    | [] => [BlockRep cons_tag [h, t]]
    | _ :: _ =>
      BlockRep cons_tag [h, heap_address.Pointer (a + 3) (Word (ptr_bits conf cons_tag 2))] ::
        list_to_BlockReps conf t (a + 3) l

/- HOL4: (∀tf ts k i. bind_each tf ts k i 0 = tf) ∧
  ∀tf ts k i n. bind_each tf ts k i (SUC n) = (bind_each tf (ts + 1) (k + i) i n)⟨ts ↦ k⟩ -/
def bind_each : fmap Nat Nat → Nat → Nat → Nat → Nat → fmap Nat Nat
  | tf, ts, k, i, 0 => tf
  | tf, ts, k, i, Nat.succ n => FUPDATE (bind_each tf (ts + 1) (k + i) i n) (ts, k)

/- HOL4: ∀x. isRefBlock x ⇔ ∃p. x = RefBlock p -/
def isRefBlock {α β : Type} (x : heap_element α (tag × List β)) : Prop := ∃ p, x = RefBlock p

/- HOL4: ∀heap heap2.
    RefBlock_inv heap heap2 ⇔
    (∀n x. heap_lookup n heap = SOME x ∧ ¬isRefBlock x ⇒ heap_lookup n heap2 = SOME x) ∧
    ∀n x. heap_lookup n heap2 = SOME x ∧ ¬isRefBlock x ⇒ heap_lookup n heap = SOME x -/
def RefBlock_inv {α β : Type} (heap : List (heap_element α (tag × List β))) (heap2 : List (heap_element α (tag × List β))) : Prop :=
  (∀ (n : Nat) (x : heap_element α (tag × List β)),
      heap_lookup n heap = some x ∧ ¬isRefBlock x → heap_lookup n heap2 = some x) ∧
    ∀ (n : Nat) (x : heap_element α (tag × List β)),
      heap_lookup n heap2 = some x ∧ ¬isRefBlock x → heap_lookup n heap = some x

/- HOL4: ∀a heap.
    heap_deref a heap =
    case heap_lookup a heap of
      NONE => NONE
    | SOME (Unused v9) => NONE
    | SOME (ForwardPointer v10 v11 v12) => NONE
    | SOME (DataElement xs l (BlockTag v25,v19)) => NONE
    | SOME (DataElement xs l (RefTag,[])) => SOME xs
    | SOME (DataElement xs l (RefTag,v32::v33)) => NONE
    | SOME (DataElement xs l (BytesTag v26 v27,v19)) => NONE
    | SOME (DataElement xs l (ThunkTag v28,v19)) => NONE
    | SOME (DataElement xs l (NumTag v29,v19)) => NONE
    | SOME (DataElement xs l (Word64Tag,v19)) => NONE -/
def heap_deref {α β : Type} (a : Nat) (heap : List (heap_element α (tag × List β))) : Option (List (heap_address α)) :=
  match heap_lookup a heap with
  | none => none
  | some v1 =>
    match v1 with
    | .DataElement xs _ v15 =>
      (match v15 with
      | (v18, v19) =>
        match v18 with
        | .RefTag =>
          (match v19 with
          | [] => some xs
          | _ :: _ => none)
        | _ => none)
    | _ => none

/- HOL4: ∀a heap.
    thunk_deref a heap =
    case heap_lookup a heap of
      NONE => NONE
    | SOME (Unused v9) => NONE
    | SOME (ForwardPointer v10 v11 v12) => NONE
    | SOME (DataElement xs l (BlockTag v25,v19)) => NONE
    | SOME (DataElement xs l (RefTag,v19)) => NONE
    | SOME (DataElement xs l (BytesTag v26 v27,v19)) => NONE
    | SOME (DataElement xs l (ThunkTag Evaluated,v19)) => NONE
    | SOME (DataElement xs l (ThunkTag NotEvaluated,[])) => SOME xs
    | SOME (DataElement xs l (ThunkTag NotEvaluated,v32::v33)) => NONE
    | SOME (DataElement xs l (NumTag v29,v19)) => NONE
    | SOME (DataElement xs l (Word64Tag,v19)) => NONE -/
def thunk_deref {α β : Type} (a : Nat) (heap : List (heap_element α (tag × List β))) : Option (List (heap_address α)) :=
  match heap_lookup a heap with
  | none => none
  | some v1 =>
    match v1 with
    | .DataElement xs _ v15 =>
      (match v15 with
      | (v18, v19) =>
        match v18 with
        | .ThunkTag v28 =>
          (match v28 with
          | .Evaluated => none
          | .NotEvaluated =>
            match v19 with
            | [] => some xs
            | _ :: _ => none)
        | _ => none)
    | _ => none

/- HOL4: heap_el (Pointer a u) n heap =
  (case heap_lookup a heap of
     NONE => (ARB,F)
   | SOME (Unused v9) => (ARB,F)
   | SOME (ForwardPointer v10 v11 v12) => (ARB,F)
   | SOME (DataElement xs l d) => if n < LENGTH xs then (xs❲n❳,T) else (ARB,F)) ∧ heap_el (Data v6) v1 v2 = (ARB,F) -/
def heap_el {α β γ : Type} [Nonempty α] : heap_address β → Nat → List (heap_element α γ) → heap_address α × Prop
  | heap_address.Pointer a u, n, heap =>
    match heap_lookup a heap with
    | none => (ARB, False)
    | some v1 =>
      match v1 with
      | .DataElement xs _ _ => if n < LENGTH xs then (EL n xs, True) else (ARB, False)
      | _ => (ARB, False)
  | heap_address.Data v6, v1, v2 => (ARB, False)

/- HOL4: ∀conf abs_heap n.
    pointer_bits conf abs_heap n =
    case heap_lookup n abs_heap of
      NONE => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (Unused v9) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (ForwardPointer v10 v11 v12) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (DataElement xs l (BlockTag tag,[])) =>
      maxout_bits (LENGTH xs) conf.len_bits (conf.tag_bits + 2) ‖ maxout_bits tag conf.tag_bits 2 ‖ 1w
    | SOME (DataElement xs l (BlockTag tag,v32::v33)) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (DataElement xs l (RefTag,v19)) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (DataElement xs l (BytesTag v26 v27,v19)) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (DataElement xs l (ThunkTag v28,v19)) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (DataElement xs l (NumTag v29,v19)) => all_ones (conf.len_bits + conf.tag_bits + 1) 0
    | SOME (DataElement xs l (Word64Tag,v19)) => all_ones (conf.len_bits + conf.tag_bits + 1) 0 -/
def pointer_bits {α β γ : Type} (conf : config) (abs_heap : List (heap_element β (tag × List γ))) (n : Nat) : word α :=
  match heap_lookup n abs_heap with
  | none =>
    all_ones
      (data_to_word.recordtype.config.seldef.len_bits conf + data_to_word.recordtype.config.seldef.tag_bits conf + 1) 0
  | some v1 =>
    match v1 with
    | .DataElement xs _ v15 =>
      (match v15 with
      | (v18, v19) =>
        match v18 with
        | .BlockTag tag =>
          (match v19 with
          | [] =>
            word_or
              (maxout_bits (LENGTH xs) (data_to_word.recordtype.config.seldef.len_bits conf)
                (data_to_word.recordtype.config.seldef.tag_bits conf + 2))
              (word_or (maxout_bits tag (data_to_word.recordtype.config.seldef.tag_bits conf) 2) (n2w 1))
          | _ :: _ =>
            all_ones
              (data_to_word.recordtype.config.seldef.len_bits conf +
                  data_to_word.recordtype.config.seldef.tag_bits conf +
                1)
              0)
        | _ =>
          all_ones
            (data_to_word.recordtype.config.seldef.len_bits conf + data_to_word.recordtype.config.seldef.tag_bits conf +
              1)
            0)
    | _ =>
      all_ones
        (data_to_word.recordtype.config.seldef.len_bits conf + data_to_word.recordtype.config.seldef.tag_bits conf + 1)
        0

/- HOL4: ∀m n w. is_all_ones m n w ⇔ all_ones m n && w = all_ones m n -/
def is_all_ones {α : Type} (m : Nat) (n : Nat) (w : word α) : Prop := word_and (all_ones m n) w = all_ones m n

/- HOL4: ∀l n w. decode_maxout l n w = if is_all_ones (n + l) n w then NONE else SOME ((n + l -- n) w ≫ n) -/
def decode_maxout {α : Type} (l : Nat) (n : Nat) (w : word α) : Option (word α) :=
  if is_all_ones (n + l) n w then none else some (word_asr (word_bits (n + l) n w) n)

/- HOL4: ∀conf w. decode_addr conf w = (decode_maxout conf.len_bits (conf.tag_bits + 2) w,decode_maxout conf.tag_bits 2 w) -/
def decode_addr {α : Type} (conf : config) (w : word α) : Option (word α) × Option (word α) :=
  (decode_maxout (data_to_word.recordtype.config.seldef.len_bits conf)
      (data_to_word.recordtype.config.seldef.tag_bits conf + 2) w,
    decode_maxout (data_to_word.recordtype.config.seldef.tag_bits conf) 2 w)

/- HOL4: (∀conf w. get_lowerbits conf (Word w) = (small_shift_length conf − 1 -- 0) w ‖ 1w) ∧
  ∀conf v0 v1. get_lowerbits conf (Loc v0 v1) = 1w -/
def get_lowerbits {α : Type} : config → word_loc α → word α
  | conf, Word w => word_or (word_bits (small_shift_length conf - 1) 0 w) (n2w 1)
  | conf, Loc v0 v1 => n2w 1

/- HOL4: ∀conf nf tag len. make_ptr conf nf tag len = Word (nf ≪ (shift_length conf − shift (dimindex (:α))) ‖ 1w) -/
def make_ptr {α : Type} (conf : config) (nf : word α) (tag : β) (len : γ) : word_loc α :=
  Word (word_or (word_lsl nf (shift_length conf - word_shift (dimindex α))) (n2w 1))

/- HOL4: ∀conf nf tag len.
    make_cons_ptr conf nf tag len =
    Word (nf ≪ (shift_length conf − shift (dimindex (:α))) ‖ 1w ‖ get_lowerbits conf (Word (ptr_bits conf tag len))) -/
def make_cons_ptr {α : Type} (conf : config) (nf : word α) (tag : Nat) (len : Nat) : word_loc α :=
  Word
    (word_or (word_lsl nf (shift_length conf - word_shift (dimindex α)))
      (word_or (n2w 1) (get_lowerbits conf (Word (ptr_bits conf tag len)))))

/- HOL4: ∀conf n w. get_addr conf n w = n2w n ≪ shift_length conf ‖ get_lowerbits conf w -/
def get_addr {α : Type} (conf : config) (n : Nat) (w : word_loc α) : word α :=
  word_or (word_lsl (n2w n) (shift_length conf)) (get_lowerbits conf w)

/- HOL4: word_addr conf (Data (Loc l1 l2)) = Loc l1 0 ∧ word_addr conf (Data (Word v)) = Word (v && ¬1w) ∧
  word_addr conf (Pointer n w) = Word (get_addr conf n w) -/
def word_addr {α : Type} : config → heap_address (word_loc α) → word_loc α
  | conf, heap_address.Data (Loc l1 l2) => Loc l1 0
  | conf, heap_address.Data (Word v) => Word (word_and v (word_1comp (n2w 1)))
  | conf, heap_address.Pointer n w => Word (get_addr conf n w)

/- HOL4: thunk_tag_to_bits Evaluated = 1w ∧ thunk_tag_to_bits NotEvaluated = 0w -/
def thunk_tag_to_bits {α : Type} : thunk_mode → word α
  | Evaluated => n2w 1
  | NotEvaluated => n2w 0

/- HOL4: (∀ys l n qs conf.
     word_payload ys l (BlockTag n) qs conf =
     (n2w (make_header conf (4 * n) (LENGTH ys)),MAP (word_addr conf) ys,
      qs = [] ∧ LENGTH ys = l ∧ encode_header conf (n * 4) (LENGTH ys) = SOME (make_header conf (4 * n) (LENGTH ys)))) ∧
  (∀ys l qs conf.
     word_payload ys l RefTag qs conf =
     (n2w (make_header conf 2 (LENGTH ys)),MAP (word_addr conf) ys,qs = [] ∧ LENGTH ys = l)) ∧
  (∀ys l e qs conf.
     word_payload ys l (ThunkTag e) qs conf =
     (n2w (make_header conf (if e = Evaluated then 14 else 6) (LENGTH ys)),MAP (word_addr conf) ys,
      qs = [] ∧ LENGTH ys = 1 ∧ l = 1)) ∧
  (∀ys l qs conf.
     word_payload ys l Word64Tag qs conf =
     (n2w (make_header conf word64_tag l),qs,ys = [] ∧ LENGTH qs = l ∧ IS_SOME (encode_header conf word64_tag l))) ∧
  (∀ys l b qs conf.
     word_payload ys l (NumTag b) qs conf =
     (n2w (make_header conf (if b then 7 else 3) (LENGTH qs)),qs,
      ys = [] ∧ LENGTH qs = l ∧ IS_SOME (encode_header conf (if b then 7 else 3) (LENGTH qs)))) ∧
  ∀ys l fl n qs conf.
    word_payload ys l (BytesTag fl n) qs conf =
    (n2w (make_byte_header conf fl n),qs,
     ys = [] ∧ LENGTH qs = l ∧ (let k = if dimindex (:α) = 32 then 2 else 3 in n + 2 ** k < 2 ** (conf.len_size + k))) -/
def word_payload {α β : Type} : List (heap_address (word_loc β)) → Nat → tag → List (word_loc β) → config → word α × List (word_loc β) × Prop
  | ys, l, tag.BlockTag n, qs, conf =>
    (n2w (make_header conf (4 * n) (LENGTH ys)), MAP (word_addr conf) ys,
      qs = [] ∧ LENGTH ys = l ∧ encode_header conf (n * 4) (LENGTH ys) = some (make_header conf (4 * n) (LENGTH ys)))
  | ys, l, tag.RefTag, qs, conf =>
    (n2w (make_header conf 2 (LENGTH ys)), MAP (word_addr conf) ys, qs = [] ∧ LENGTH ys = l)
  | ys, l, tag.ThunkTag e, qs, conf =>
    (n2w (make_header conf (if e = Evaluated then 14 else 6) (LENGTH ys)), MAP (word_addr conf) ys,
      qs = [] ∧ LENGTH ys = 1 ∧ l = 1)
  | ys, l, tag.Word64Tag, qs, conf =>
    (n2w (make_header conf word64_tag l), qs, ys = [] ∧ LENGTH qs = l ∧ IS_SOME (encode_header conf word64_tag l))
  | ys, l, tag.NumTag b, qs, conf =>
    (n2w (make_header conf (if b then 7 else 3) (LENGTH qs)), qs,
      ys = [] ∧ LENGTH qs = l ∧ IS_SOME (encode_header conf (if b then 7 else 3) (LENGTH qs)))
  | ys, l, tag.BytesTag fl n, qs, conf =>
    (n2w (make_byte_header conf fl n), qs,
      ys = [] ∧
        LENGTH qs = l ∧
          let k := if dimindex α = 32 then 2 else 3;
          n + 2 ^ k < 2 ^ (data_to_word.recordtype.config.seldef.len_size conf + k))

/- HOL4: word_el a (Unused l) conf = word_list_exists a (l + 1) ∧
  word_el a (ForwardPointer n d l) conf = one (a,Word (n2w n ≪ 2)) * word_list_exists (a + bytes_in_word) l ∧
  word_el a (DataElement ys l (tag,qs)) conf =
  (let
     (h,ts,c) = word_payload ys l tag qs conf
   in
     word_list a (Word h::ts) * cond (LENGTH ts < 2 ** (dimindex (:α) − 4) ∧ decode_length conf h = n2w (LENGTH ts) ∧ c)) -/
def word_el {α β : Type} : word α → heap_element (word_loc β) (data_to_word_memoryProof.tag × List (word_loc β)) → config → (word α × word_loc β → Prop) → Prop
  | a, heap_element.Unused l, conf => word_list_exists a (l + 1)
  | a, heap_element.ForwardPointer n d l, conf =>
    STAR (one (a, Word (word_lsl (n2w n) 2))) (word_list_exists (word_add a bytes_in_word) l)
  | a, heap_element.DataElement ys l (tag, qs), conf =>
    let (h, (ts, c)) := word_payload ys l tag qs conf;
    STAR (word_list a (Word h :: ts))
      (set_sep.cond (LENGTH ts < 2 ^ (dimindex α - 4) ∧ decode_length conf h = n2w (LENGTH ts) ∧ c))

/- HOL4: (∀a conf. word_heap a [] conf = emp) ∧
  ∀a x xs conf. word_heap a (x::xs) conf = word_el a x conf * word_heap (a + bytes_in_word * n2w (el_length x)) xs conf -/
def word_heap {α β : Type} : word β → List (heap_element (word_loc α) (tag × List (word_loc α))) → config → (word β × word_loc α → Prop) → Prop
  | a, [], conf => emp
  | a, x :: xs, conf =>
    STAR (word_el a x conf) (word_heap (word_add a (word_mul bytes_in_word (n2w (el_length x)))) xs conf)

/- HOL4: (gen_starts_in_store c (GenState v0 gen_starts) (SOME (Word w)) ⇔
   ∀gen_sizes.
     c.gc_kind = Generational gen_sizes ⇒
     LENGTH gen_starts = LENGTH gen_sizes ∧ ∀x xs. gen_starts = x::xs ⇒ w = bytes_in_word * n2w x) ∧
  (gen_starts_in_store c v1 NONE ⇔ F) ∧ (gen_starts_in_store c v1 (SOME (Loc v9 v10)) ⇔ F) -/
def gen_starts_in_store {α : Type} : config → gen_state → Option (word_loc α) → Prop
  | c, gen_state.GenState v0 gen_starts, some (Word w) =>
    ∀ (gen_sizes : List Nat),
      data_to_word.recordtype.config.seldef.gc_kind c = Generational gen_sizes →
        LENGTH gen_starts = LENGTH gen_sizes ∧
          ∀ (x : Nat) (xs : List Nat), gen_starts = x :: xs → w = word_mul bytes_in_word (n2w x)
  | c, v1, none => False
  | c, v1, some (Loc v9 v10) => False

/- HOL4: ∀c curr globals globreal.
    glob_real_inv c curr globals globreal ⇔
    ∃w. globals = SOME (Word w) ∧ globreal = SOME (Word (curr + w ⋙ shift_length c ≪ shift (dimindex (:α)))) -/
def glob_real_inv {α : Type} (c : config) (curr : word α) (globals : Option (word_loc α)) (globreal : Option (word_loc α)) : Prop :=
  ∃ w,
    globals = some (Word w) ∧
      globreal = some (Word (word_add curr (word_lsl (word_lsr w (shift_length c)) (word_shift (dimindex α)))))

/- HOL4: ∀heap a sp sp1 gens c s m dm limit.
    heap_in_memory_store heap a sp sp1 gens c s m dm limit ⇔
    heap_length heap ≤ dimword (:α) DIV 2 ** shift_length c ∧
    (heap_length heap + 3) * (dimindex (:α) DIV 8) < dimword (:α) ∧ shift (dimindex (:α)) ≤ shift_length c ∧
    c.len_size ≠ 0 ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ∧
    shift_length c < dimindex (:α) ∧ Globals ∈ FDOM s ∧
    ∃curr other.
      byte_aligned curr ∧ byte_aligned other ∧ FLOOKUP s CurrHeap = SOME (Word curr) ∧
      FLOOKUP s OtherHeap = SOME (Word other) ∧ FLOOKUP s NextFree = SOME (Word (curr + bytes_in_word * n2w a)) ∧
      FLOOKUP s TriggerGC = SOME (Word (curr + bytes_in_word * n2w (a + sp))) ∧
      FLOOKUP s EndOfHeap = SOME (Word (curr + bytes_in_word * n2w (a + sp + sp1))) ∧
      FLOOKUP s HeapLength = SOME (Word (bytes_in_word * n2w limit)) ∧
      glob_real_inv c curr (FLOOKUP s Globals) (FLOOKUP s GlobReal) ∧ gen_starts_in_store c gens (FLOOKUP s GenStart) ∧
      (word_heap curr heap c * word_heap other (heap_expand limit) c) (fun2set (m,dm)) -/
def heap_in_memory_store {α β : Type} (heap : List (heap_element (word_loc β) (tag × List (word_loc β)))) (a : Nat) (sp : Nat) (sp1 : Nat) (gens : gen_state) (c : config) (s : fmap store_name (word_loc α)) (m : word α → word_loc β) (dm : word α → Prop) (limit : Nat) : Prop :=
  heap_length heap ≤ dimword α / 2 ^ shift_length c ∧
    (heap_length heap + 3) * (dimindex α / 8) < dimword α ∧
      word_shift (dimindex α) ≤ shift_length c ∧
        ¬data_to_word.recordtype.config.seldef.len_size c = 0 ∧
          arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
            data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α ∧
              shift_length c < dimindex α ∧
                IN Globals (FDOM s) ∧
                  ∃ curr other,
                    byte_aligned curr ∧
                      byte_aligned other ∧
                        FLOOKUP s CurrHeap = some (Word curr) ∧
                          FLOOKUP s OtherHeap = some (Word other) ∧
                            FLOOKUP s NextFree = some (Word (word_add curr (word_mul bytes_in_word (n2w a)))) ∧
                              FLOOKUP s TriggerGC =
                                  some (Word (word_add curr (word_mul bytes_in_word (n2w (a + sp))))) ∧
                                FLOOKUP s EndOfHeap =
                                    some (Word (word_add curr (word_mul bytes_in_word (n2w (a + sp + sp1))))) ∧
                                  FLOOKUP s HeapLength = some (Word (word_mul bytes_in_word (n2w limit))) ∧
                                    glob_real_inv c curr (FLOOKUP s Globals) (FLOOKUP s GlobReal) ∧
                                      gen_starts_in_store c gens (FLOOKUP s GenStart) ∧
                                        STAR (word_heap curr heap c) (word_heap other (heap_expand limit) c)
                                          (fun2set (m, dm))

/- HOL4: ∀heap be a sp sp1 gens limit ts c refs stack.
    word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs stack ⇔
    ∃hs.
      abs_ml_inv c (MAP FST stack) refs (hs,heap,be,a,sp,sp1,gens) limit ts ∧
      LIST_REL (λv w. word_addr c v = w) hs (MAP SND stack) -/
def word_ml_inv {α : Type} : List (heap_element (word_loc α) (tag × List (word_loc α))) × Prop × Nat × Nat × Nat × gen_state → Nat → Nat → config → spt (ref v) → List (v × word_loc α) → Prop
  | (heap, be, a, sp, sp1, gens), limit, ts, c, refs, stack =>
    ∃ hs,
      abs_ml_inv c (MAP Prod.fst stack) refs (hs, heap, be, a, sp, sp1, gens) limit ts ∧
        LIST_REL (fun v w => word_addr c v = w) hs (MAP Prod.snd stack)

/- HOL4: ∀c be ts refs space st m dm vars.
    memory_rel c be ts refs space st m dm vars ⇔
    ∃heap limit a sp sp1 gens.
      heap_in_memory_store heap a sp sp1 gens c st m dm limit ∧
      word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs vars ∧
      (limit + 3) * (dimindex (:α) DIV 8) + 1 < dimword (:α) ∧ space ≤ sp -/
def memory_rel {α : Type} (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (space : Nat) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (vars : List (v × word_loc α)) : Prop :=
  ∃ heap limit a sp sp1 gens,
    heap_in_memory_store heap a sp sp1 gens c st m dm limit ∧
      word_ml_inv (heap, be, a, sp, sp1, gens) limit ts c refs vars ∧
        (limit + 3) * (dimindex α / 8) + 1 < dimword α ∧ space ≤ sp

/- HOL4: ∀conf st w.
    get_real_addr conf st w =
    (let
       k = shift (dimindex (:α))
     in
       case FLOOKUP st CurrHeap of
         NONE => NONE
       | SOME (Word curr) =>
         if k = shift_length conf ∧ conf.len_bits = 0 ∧ conf.tag_bits = 0 then SOME (curr + w − 1w)
         else if k ≤ conf.pad_bits + 1 then SOME (curr + w ⋙ (shift_length conf − k))
         else SOME (curr + w ⋙ shift_length conf ≪ k)
       | SOME (Loc v6 v7) => NONE) -/
def get_real_addr {α : Type} (conf : config) (st : fmap store_name (word_loc α)) (w : word α) : Option (word α) :=
  let k := word_shift (dimindex α);
  match FLOOKUP st CurrHeap with
  | none => none
  | some v1 =>
    match v1 with
    | .Word curr =>
      if
          k = shift_length conf ∧
            data_to_word.recordtype.config.seldef.len_bits conf = 0 ∧
              data_to_word.recordtype.config.seldef.tag_bits conf = 0 then
        some (word_sub (word_add curr w) (n2w 1))
      else
        if k ≤ data_to_word.recordtype.config.seldef.pad_bits conf + 1 then
          some (word_add curr (word_lsr w (shift_length conf - k)))
        else some (word_add curr (word_lsl (word_lsr w (shift_length conf)) k))
    | .Loc _ _ => none

/- HOL4: ∀w. get_real_offset w = if dimindex (:α) = 32 then SOME (w ≪ 1 + bytes_in_word) else SOME (w ≪ 2 + bytes_in_word) -/
def get_real_offset {α : Type} (w : word α) : Option (word α) :=
  if dimindex α = 32 then some (word_add (word_lsl w 1) bytes_in_word) else some (word_add (word_lsl w 2) bytes_in_word)

/- HOL4: ∀conf st w.
    get_real_simple_addr conf st w =
    case FLOOKUP st CurrHeap of
      NONE => NONE
    | SOME (Word curr) => SOME (curr + w ⋙ shift_length conf ≪ shift (dimindex (:α)))
    | SOME (Loc v6 v7) => NONE -/
def get_real_simple_addr {α : Type} (conf : config) (st : fmap store_name (word_loc α)) (w : word α) : Option (word α) :=
  match FLOOKUP st CurrHeap with
  | none => none
  | some v1 =>
    match v1 with
    | .Word curr => some (word_add curr (word_lsl (word_lsr w (shift_length conf)) (word_shift (dimindex α))))
    | .Loc _ _ => none

/- HOL4: ∀refs copy_source copy_values.
    word_copy_source refs copy_source copy_values ⇔
    (∃copy_stamp copy_tag. copy_source = Block copy_stamp copy_tag copy_values) ∨
    ∃copy_flag copy_location.
      copy_source = RefPtr copy_flag copy_location ∧ lookup copy_location refs = SOME (ValueArray copy_values) -/
def word_copy_source (refs : spt (ref v)) (copy_source : v) (copy_values : List v) : Prop :=
  (∃ copy_stamp copy_tag, copy_source = v.Block copy_stamp copy_tag copy_values) ∨
    ∃ copy_flag copy_location,
      copy_source = v.RefPtr copy_flag copy_location ∧ lookup copy_location refs = some (ValueArray copy_values)

/- HOL4: ∀w. word_of_byte w = (let w = w ≪ 8 ‖ w; w = w ≪ 16 ‖ w in if dimindex (:α) = 32 then w else w ≪ 32 ‖ w) -/
def word_of_byte {α : Type} (w : word α) : word α :=
  let w := word_or (word_lsl w 8) w;
  let w := word_or (word_lsl w 16) w;
  if dimindex α = 32 then w else word_or (word_lsl w 32) w

/- HOL4: ∀w k be b a. last_bytes k b a w be = if k = 0 then w else set_byte a b (last_bytes (k − 1) b (a + 1w) w be) be -/
def last_bytes {α : Type} (k : Nat) (b : word (Fin 8)) (a : word α) (w : word α) (be : Prop) : word α :=
  if k = 0 then w else set_byte a b (last_bytes (k - 1) b (word_add a (n2w 1)) w be) be

/- HOL4: ∀x st m k dm c' b a.
    copy_list c' st k (a,x,b,m,dm) =
    (let
       c = (b ∈ dm);
       m' = m⦇b ↦ x⦈;
       b' = b + bytes_in_word
     in
       if k = 0 then if c then SOME (b',m') else NONE
       else
         case a of
           Word a' =>
             (case get_real_addr c' st a' of
                NONE => NONE
              | SOME a'' =>
                (let
                   c'' = (c ∧ a'' + 2w * bytes_in_word ∈ dm ∧ a'' + bytes_in_word ∈ dm);
                   x' = m' (a'' + bytes_in_word);
                   a'³' = m' (a'' + 2w * bytes_in_word)
                 in
                   if c'' then copy_list c' st (k − 1) (a'³',x',b',m',dm) else NONE))
         | Loc v1 v2 => NONE) -/
def copy_list {α : Type} : config → fmap store_name (word_loc α) → Nat → word_loc α × word_loc α × word α × (word α → word_loc α) × (word α → Prop) → Option (word α × (word α → word_loc α))
  | c', st, k, (a, x, b, m, dm) =>
    let c := IN b dm;
    let m' := UPDATE b x m;
    let b' := word_add b bytes_in_word;
    if k = 0 then if c then some (b', m') else none
    else
      match a with
      | .Word a' =>
        (match get_real_addr c' st a' with
        | none => none
        | some a'' =>
          let c'' := c ∧ IN (word_add a'' (word_mul (n2w 2) bytes_in_word)) dm ∧ IN (word_add a'' bytes_in_word) dm;
          let x' := m' (word_add a'' bytes_in_word);
          let a''' := m' (word_add a'' (word_mul (n2w 2) bytes_in_word));
          if c'' then copy_list c' st (k - 1) (a''', x', b', m', dm) else none)
      | .Loc _ _ => none

/- HOL4: hide_memory_rel = memory_rel -/
def hide_memory_rel {α : Type} : config →
  Prop →
    Nat →
      spt (ref v) →
        Nat → fmap store_name (word_loc α) → (word α → word_loc α) → (word α → Prop) → List (v × word_loc α) → Prop :=
  memory_rel

/- HOL4: hide_heap_in_memory_store = heap_in_memory_store -/
def hide_heap_in_memory_store {α β : Type} : List (heap_element (word_loc α) (tag × List (word_loc α))) →
  Nat →
    Nat →
      Nat → gen_state → config → fmap store_name (word_loc β) → (word β → word_loc α) → (word β → Prop) → Nat → Prop :=
  heap_in_memory_store

/- HOL4: ∀i j. word_cmp_res i j = if i = j then 1w else if i < j then 0w else 2w -/
def word_cmp_res {α : Type} (i : Int) (j : Int) : word α :=
  if i = j then n2w 1 else if i < j then n2w 0 else n2w 2

/- HOL4: ∀m l dm a2 a1.
    word_cmp_loop l a1 a2 dm m =
    if l = 0w then SOME 1w
    else if a1 ∈ dm ∧ a2 ∈ dm then
      case (m a1,m a2) of
        (Word w1,Word w2) =>
          if w1 = w2 then word_cmp_loop (l − 1w) (a1 − bytes_in_word) (a2 − bytes_in_word) dm m
          else if w1 <₊ w2 then SOME 0w
          else SOME 2w
      | (Word w1,Loc v14 v15) => NONE
      | (Loc v8 v9,v3) => NONE
    else NONE -/
def word_cmp_loop {α : Type} : word α → word α → word α → (word α → Prop) → (word α → word_loc α) → Option (word α)
  | l, a1, a2, dm, m =>
    if l = n2w 0 then some (n2w 1)
    else
      if IN a1 dm ∧ IN a2 dm then
        match (m a1, m a2) with
        | (v2, v3) =>
          match v2 with
          | .Word w1 =>
            (match v3 with
            | .Word w2 =>
              if w1 = w2 then
                word_cmp_loop (word_sub l (n2w 1)) (word_sub a1 bytes_in_word) (word_sub a2 bytes_in_word) dm m
              else if word_lo w1 w2 then some (n2w 0) else some (n2w 2)
            | .Loc _ _ => none)
          | .Loc _ _ => none
      else none
  termination_by l => w2n l
  decreasing_by exact w2n_pred_lt _ (by assumption)

/- HOL4: (∀v1 v0. v_same_type (Number v0) (Number v1) ⇔ T) ∧ (∀v3 v2. v_same_type (Word64 v2) (Word64 v3) ⇔ T) ∧
  (∀v5 v4 t2 t1 l2 l1.
     v_same_type (Block v4 t1 l1) (Block v5 t2 l2) ⇔ t1 = t2 ∧ LENGTH l1 = LENGTH l2 ⇒ LIST_REL v_same_type l1 l2) ∧
  (∀v7 v6. v_same_type (CodePtr v6) (CodePtr v7) ⇔ T) ∧
  (∀v9 v8 v11 v10. v_same_type (RefPtr v8 v9) (RefPtr v10 v11) ⇔ T) ∧
  (∀v32 v15. v_same_type (Number v15) (Word64 v32) ⇔ F) ∧
  (∀v35 v34 v33 v15. v_same_type (Number v15) (Block v33 v34 v35) ⇔ F) ∧
  (∀v36 v15. v_same_type (Number v15) (CodePtr v36) ⇔ F) ∧
  (∀v38 v37 v15. v_same_type (Number v15) (RefPtr v37 v38) ⇔ F) ∧
  (∀v47 v16. v_same_type (Word64 v16) (Number v47) ⇔ F) ∧
  (∀v51 v50 v49 v16. v_same_type (Word64 v16) (Block v49 v50 v51) ⇔ F) ∧
  (∀v52 v16. v_same_type (Word64 v16) (CodePtr v52) ⇔ F) ∧
  (∀v54 v53 v16. v_same_type (Word64 v16) (RefPtr v53 v54) ⇔ F) ∧
  (∀v63 v19 v18 v17. v_same_type (Block v17 v18 v19) (Number v63) ⇔ F) ∧
  (∀v64 v19 v18 v17. v_same_type (Block v17 v18 v19) (Word64 v64) ⇔ F) ∧
  (∀v68 v19 v18 v17. v_same_type (Block v17 v18 v19) (CodePtr v68) ⇔ F) ∧
  (∀v70 v69 v19 v18 v17. v_same_type (Block v17 v18 v19) (RefPtr v69 v70) ⇔ F) ∧
  (∀v79 v20. v_same_type (CodePtr v20) (Number v79) ⇔ F) ∧ (∀v80 v20. v_same_type (CodePtr v20) (Word64 v80) ⇔ F) ∧
  (∀v83 v82 v81 v20. v_same_type (CodePtr v20) (Block v81 v82 v83) ⇔ F) ∧
  (∀v86 v85 v20. v_same_type (CodePtr v20) (RefPtr v85 v86) ⇔ F) ∧
  (∀v95 v22 v21. v_same_type (RefPtr v21 v22) (Number v95) ⇔ F) ∧
  (∀v96 v22 v21. v_same_type (RefPtr v21 v22) (Word64 v96) ⇔ F) ∧
  (∀v99 v98 v97 v22 v21. v_same_type (RefPtr v21 v22) (Block v97 v98 v99) ⇔ F) ∧
  ∀v22 v21 v100. v_same_type (RefPtr v21 v22) (CodePtr v100) ⇔ F -/
mutual
def v_same_type : v → v → Prop
  | v.Number _, v.Number _ => True
  | v.Word64 _, v.Word64 _ => True
  | v.Block _ t1 l1, v.Block _ t2 l2 => t1 = t2 ∧ LENGTH l1 = LENGTH l2 → v_same_typeAux_list l1 l2
  | v.CodePtr _, v.CodePtr _ => True
  | v.RefPtr _ _, v.RefPtr _ _ => True
  | _, _ => False
/-- `LIST_REL v_same_type`, written out so that the recursion is structural -/
def v_same_typeAux_list : List v → List v → Prop
  | [], [] => True
  | h1 :: t1, h2 :: t2 => v_same_type h1 h2 ∧ v_same_typeAux_list t1 t2
  | _, _ => False
end

theorem v_same_typeAux_list_eq : ∀ l1 l2 : List v, v_same_typeAux_list l1 l2 = LIST_REL v_same_type l1 l2
  | [], [] => by simp only [v_same_typeAux_list, LIST_REL]
  | [], _ :: _ => by simp only [v_same_typeAux_list, LIST_REL]
  | _ :: _, [] => by simp only [v_same_typeAux_list, LIST_REL]
  | h1 :: t1, h2 :: t2 => by simp only [v_same_typeAux_list, LIST_REL, v_same_typeAux_list_eq t1 t2]

/- HOL4: (∀v1 v0 ls. v_depth (Block v0 v1 ls) = (if NULL ls then 0 else 1) + MAX_LIST (MAP v_depth ls)) ∧
  (∀v. v_depth (Number v) = 0) ∧ (∀v3. v_depth (Word64 v3) = 0) ∧ (∀v7. v_depth (CodePtr v7) = 0) ∧
  ∀v9 v8. v_depth (RefPtr v8 v9) = 0 -/
def v_depth : v → Nat
  | v.Block v0 v1 ls => (if NULL ls then 0 else 1) + MAX_LIST (MAP v_depth ls)
  | dataSem.v.Number v => 0
  | v.Word64 v3 => 0
  | v.CodePtr v7 => 0
  | v.RefPtr v8 v9 => 0

/- HOL4: (elements_list [] ⇔ T) ∧ (∀v. elements_list [v] ⇔ T) ∧
  ∀w vs v. elements_list (v::w::vs) ⇔ ∃ts t ls1 ls2. w = Block ts t (ls1 ++ [v] ++ ls2) ∧ elements_list (w::vs) -/
def elements_list : List dataSem.v → Prop
  | [] => True
  | [v] => True
  | v :: w :: vs =>
    ∃ ts t ls1 ls2, w = dataSem.v.Block ts t (APPEND (APPEND ls1 [v]) ls2) ∧ elements_list (w :: vs)

/- HOL4: (∀ts2 ts1 t2 t1 refs l2 l1.
     vb_cmp_size refs (Block ts1 t1 l1) (Block ts2 t2 l2) =
     if ¬isClos t1 l1 ∧ ¬isClos t2 l2 ∧ t1 = t2 ∧ LENGTH l1 = LENGTH l2 then
       OPTION_MAP (λ(n,result). (n + 1,result)) (vb_cmp_size_list refs l1 l2)
     else
       case do_cmp refs (Block ts1 t1 l1) (Block ts2 t2 l2) of
         Cmp_val result => SOME (1,result)
       | Cmp_type_error => NONE) ∧
  (∀v2 v15 refs.
     vb_cmp_size refs (Number v15) v2 =
     case do_cmp refs (Number v15) v2 of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v2 v16 refs.
     vb_cmp_size refs (Word64 v16) v2 =
     case do_cmp refs (Word64 v16) v2 of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v31 v19 v18 v17 refs.
     vb_cmp_size refs (Block v17 v18 v19) (Number v31) =
     case do_cmp refs (Block v17 v18 v19) (Number v31) of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v32 v19 v18 v17 refs.
     vb_cmp_size refs (Block v17 v18 v19) (Word64 v32) =
     case do_cmp refs (Block v17 v18 v19) (Word64 v32) of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v36 v19 v18 v17 refs.
     vb_cmp_size refs (Block v17 v18 v19) (CodePtr v36) =
     case do_cmp refs (Block v17 v18 v19) (CodePtr v36) of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v38 v37 v19 v18 v17 refs.
     vb_cmp_size refs (Block v17 v18 v19) (RefPtr v37 v38) =
     case do_cmp refs (Block v17 v18 v19) (RefPtr v37 v38) of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v20 v2 refs.
     vb_cmp_size refs (CodePtr v20) v2 =
     case do_cmp refs (CodePtr v20) v2 of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v22 v21 v2 refs.
     vb_cmp_size refs (RefPtr v21 v22) v2 =
     case do_cmp refs (RefPtr v21 v22) v2 of Cmp_val result => SOME (1,result) | Cmp_type_error => NONE) ∧
  (∀v0. vb_cmp_size_list v0 [] [] = SOME (0,0)) ∧ (∀v5 v4 v3. vb_cmp_size_list v3 [] (v4::v5) = SOME (0,-1)) ∧
  (∀v8 v7 v6. vb_cmp_size_list v6 (v7::v8) [] = SOME (0,1)) ∧
  ∀vs2 vs1 v2 v1 refs.
    vb_cmp_size_list refs (v1::vs1) (v2::vs2) =
    case vb_cmp_size refs v1 v2 of
      NONE => NONE
    | SOME (n,result) =>
      if result ≠ 0 then SOME (n + 1,result)
      else case vb_cmp_size_list refs vs1 vs2 of NONE => NONE | SOME (m,result) => SOME (m + n + 1,result) -/
mutual
def vb_cmp_size {α : Type} : spt (ref α) → v → v → Option (Nat × Int)
  | refs, v.Block ts1 t1 l1, v.Block ts2 t2 l2 =>
    if ¬isClos t1 l1 ∧ ¬isClos t2 l2 ∧ t1 = t2 ∧ LENGTH l1 = LENGTH l2 then
      OPTION_MAP (fun (n, result) => (n + 1, result)) (vb_cmp_size_list refs l1 l2)
    else
      match do_cmp refs (v.Block ts1 t1 l1) (v.Block ts2 t2 l2) with
      | .Cmp_val result => some (1, result)
      | .Cmp_type_error => none
  | refs, v.Number v15, v2 =>
    match do_cmp refs (v.Number v15) v2 with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.Word64 v16, v2 =>
    match do_cmp refs (v.Word64 v16) v2 with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.Block v17 v18 v19, v.Number v31 =>
    match do_cmp refs (v.Block v17 v18 v19) (v.Number v31) with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.Block v17 v18 v19, v.Word64 v32 =>
    match do_cmp refs (v.Block v17 v18 v19) (v.Word64 v32) with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.Block v17 v18 v19, v.CodePtr v36 =>
    match do_cmp refs (v.Block v17 v18 v19) (v.CodePtr v36) with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.Block v17 v18 v19, v.RefPtr v37 v38 =>
    match do_cmp refs (v.Block v17 v18 v19) (v.RefPtr v37 v38) with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.CodePtr v20, v2 =>
    match do_cmp refs (v.CodePtr v20) v2 with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
  | refs, v.RefPtr v21 v22, v2 =>
    match do_cmp refs (v.RefPtr v21 v22) v2 with
    | .Cmp_val result => some (1, result)
    | .Cmp_type_error => none
def vb_cmp_size_list {α : Type} : spt (ref α) → List v → List v → Option (Nat × Int)
  | v0, [], [] => some (0, int_of_num 0)
  | v3, [], v4 :: v5 => some (0, -int_of_num 1)
  | v6, v7 :: v8, [] => some (0, int_of_num 1)
  | refs, v1 :: vs1, v2 :: vs2 =>
    match vb_cmp_size refs v1 v2 with
    | none => none
    | some v1' =>
      match v1' with
      | (n, result) =>
        if ¬result = int_of_num 0 then some (n + 1, result)
        else
          match vb_cmp_size_list refs vs1 vs2 with
          | none => none
          | some v =>
            match v with
            | (m, result) => some (m + n + 1, result)
end

/- HOL4: ∀c st a dm m.
    word_header c st a dm m =
    case get_real_addr c st a of
      NONE => NONE
    | SOME a1 => if a1 ∉ dm then NONE else case m a1 of Word x1 => SOME (a1,x1) | Loc v4 v5 => NONE -/
def word_header {α β : Type} (c : config) (st : fmap store_name (word_loc α)) (a : word α) (dm : word α → Prop) (m : word α → word_loc β) : Option (word α × word β) :=
  match get_real_addr c st a with
  | none => none
  | some a1 =>
    if ¬IN a1 dm then none
    else
      match m a1 with
      | .Word x1 => some (a1, x1)
      | .Loc _ _ => none

/- HOL4: fix_clock ck l NONE = NONE ∧
  fix_clock ck l (SOME (y,l1,ck1)) =
  (let new_ck = if ck < ck1 then ck else ck1; new_l = if l < l1 then l else l1 in SOME (y,new_l,new_ck)) -/
def fix_clock {α : Type} : Nat → Nat → Option (α × Nat × Nat) → Option (α × Nat × Nat)
  | ck, l, none => none
  | ck, l, some (y, l1, ck1) =>
    let new_ck := if ck < ck1 then ck else ck1;
    let new_l := if l < l1 then l else l1;
    some (y, new_l, new_ck)

/- HOL4: ∀c h.
    word_is_clos c h ⇔
    decode_length c h ≠ 0w ∧
    (h && (tag_mask c ‖ 2w) = n2w (16 * closure_tag + 2) ∨ h && (tag_mask c ‖ 2w) = n2w (16 * partial_app_tag + 2)) -/
def word_is_clos {α : Type} (c : config) (h : word α) : Prop :=
  ¬decode_length c h = n2w 0 ∧
    (word_and h (word_or (tag_mask c) (n2w 2)) = n2w (16 * closure_tag + 2) ∨
      word_and h (word_or (tag_mask c) (n2w 2)) = n2w (16 * partial_app_tag + 2))

/- HOL4: ∀r2 r1 m len dm ck be a2 a1.
    word_str_cmp_loop a1 a2 r1 r2 len dm m be ck =
    if ck = 0 then NONE
    else if len = bytes_in_word then SOME (r1,r2)
    else
      case mem_load_byte_aux m dm be a1 of
        NONE => NONE
      | SOME b1 =>
        case mem_load_byte_aux m dm be a2 of
          NONE => NONE
        | SOME b2 =>
          if b1 = b2 then word_str_cmp_loop (a1 + 1w) (a2 + 1w) r1 r2 (len − 1w) dm m be (ck − 1)
          else SOME (w2w b1,w2w b2) -/
def word_str_cmp_loop {α β γ : Type} (a1 : word α) (a2 : word α) (r1 : word β) (r2 : word γ) (len : word α) (dm : word α → Prop) (m : word α → word_loc α) (be : Prop) (ck : Nat) : Option (word β × word γ) :=
  if ck = 0 then none
  else
    if len = bytes_in_word then some (r1, r2)
    else
      match mem_load_byte_aux m dm be a1 with
      | none => none
      | some b1 =>
        match mem_load_byte_aux m dm be a2 with
        | none => none
        | some b2 =>
          if b1 = b2 then
            word_str_cmp_loop (word_add a1 (n2w 1)) (word_add a2 (n2w 1)) r1 r2 (word_sub len (n2w 1)) dm m be (ck - 1)
          else some (w2w b1, w2w b2)

/- HOL4: ∀b a1 a2 dm m be c.
    word_str_cmp b a1 a2 dm m be c =
    (let
       k = dimindex (:α) − c.len_size − shift (dimindex (:α))
     in
       if a1 ∈ dm ∧ a2 ∈ dm ∧ isWord (m a1) ∧ isWord (m a2) then
         (let
            l1 = theWord (m a1) ⋙ k;
            l2 = theWord (m a2) ⋙ k
          in
            if b then
              if l1 ≠ l2 then SOME (l1,l2)
              else word_str_cmp_loop (a1 + bytes_in_word) (a2 + bytes_in_word) l1 l1 l1 dm m be (dimword (:α))
            else
              (let
                 l = n2w (MIN (w2n l1) (w2n l2))
               in
                 word_str_cmp_loop (a1 + bytes_in_word) (a2 + bytes_in_word) l1 l2 l dm m be (dimword (:α))))
       else NONE) -/
def word_str_cmp {α : Type} (b : Prop) (a1 : word α) (a2 : word α) (dm : word α → Prop) (m : word α → word_loc α) (be : Prop) (c : config) : Option (word α × word α) :=
  let k := dimindex α - data_to_word.recordtype.config.seldef.len_size c - word_shift (dimindex α);
  if IN a1 dm ∧ IN a2 dm ∧ isWord (m a1) ∧ isWord (m a2) then
    let l1 := word_lsr (theWord (m a1)) k;
    let l2 := word_lsr (theWord (m a2)) k;
    if b then
      if ¬l1 = l2 then some (l1, l2)
      else word_str_cmp_loop (word_add a1 bytes_in_word) (word_add a2 bytes_in_word) l1 l1 l1 dm m be (dimword α)
    else
      let l := n2w (MIN (w2n l1) (w2n l2));
      word_str_cmp_loop (word_add a1 bytes_in_word) (word_add a2 bytes_in_word) l1 l2 l dm m be (dimword α)
  else none

/- HOL4: (∀r2 r1. find_diff [] [] r1 r2 = (r1,r2)) ∧
  ∀ys y xs x r2 r1. find_diff (x::xs) (y::ys) r1 r2 = if x = y then find_diff xs ys r1 r2 else (w2w x,w2w y) -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque find_diff_unspecified {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] : List (word γ) → List (word γ) → word α → word β → word α × word β
def find_diff {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] : List (word γ) → List (word γ) → word α → word β → word α × word β
  | [], [], r1, r2 => (r1, r2)
  | x :: xs, y :: ys, r1, r2 => if x = y then find_diff xs ys r1 r2 else (w2w x, w2w y)
  | x1, x2, x3, x4 => find_diff_unspecified x1 x2 x3 x4

/- HOL4: ∀c st dm m w1 w2.
    word_num_cmp c st dm m w1 w2 =
    if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then SOME (word_cmp_res (w2i w1) (w2i w2))
    else if ¬word_bit 0 w1 then
      case word_header c st w2 dm m of NONE => NONE | SOME (a2,h2) => SOME (if h2 && 16w = 0w then 0w else 2w)
    else if ¬word_bit 0 w2 then
      case word_header c st w1 dm m of NONE => NONE | SOME (a1,h1) => SOME (if h1 && 16w = 0w then 2w else 0w)
    else
      case (word_header c st w1 dm m,word_header c st w2 dm m) of
        (NONE,v3) => NONE
      | (SOME v5,NONE) => NONE
      | (SOME (a1,h1),SOME (a2,h2)) =>
        if h1 = h2 then
          (let
             len = decode_length c h1;
             p1 = a1 + bytes_in_word * len;
             p2 = a2 + bytes_in_word * len
           in
             if h1 && 16w = 0w then word_cmp_loop len p1 p2 dm m else word_cmp_loop len p2 p1 dm m)
        else
          SOME
            (if h1 && 16w = 0w then
               if h2 && 16w = 0w then if decode_length c h1 <₊ decode_length c h2 then 0w else 2w else 2w
             else if h2 && 16w = 0w then 0w
             else if decode_length c h1 <₊ decode_length c h2 then 2w
             else 0w) -/
def word_num_cmp {α : Type} (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (w1 : word α) (w2 : word α) : Option (word α) :=
  if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then some (word_cmp_res (w2i w1) (w2i w2))
  else
    if ¬word_bit 0 w1 then
      match word_header c st w2 dm m with
      | none => none
      | some v =>
        match v with
        | (_, h2) => some (if word_and h2 (n2w 16) = n2w 0 then n2w 0 else n2w 2)
    else
      if ¬word_bit 0 w2 then
        match word_header c st w1 dm m with
        | none => none
        | some v =>
          match v with
          | (_, h1) => some (if word_and h1 (n2w 16) = n2w 0 then n2w 2 else n2w 0)
      else
        match (word_header c st w1 dm m, word_header c st w2 dm m) with
        | (v2, v3) =>
          match v2 with
          | none => none
          | some v5 =>
            match v3 with
            | none => none
            | some v7 =>
              match v7 with
              | (a2, h2) =>
                match v5 with
                | (a1, h1) =>
                  if h1 = h2 then
                    let len := decode_length c h1;
                    let p1 := word_add a1 (word_mul bytes_in_word len);
                    let p2 := word_add a2 (word_mul bytes_in_word len);
                    if word_and h1 (n2w 16) = n2w 0 then word_cmp_loop len p1 p2 dm m else word_cmp_loop len p2 p1 dm m
                  else
                    some
                      (if word_and h1 (n2w 16) = n2w 0 then
                        if word_and h2 (n2w 16) = n2w 0 then
                          if word_lo (decode_length c h1) (decode_length c h2) then n2w 0 else n2w 2
                        else n2w 2
                      else
                        if word_and h2 (n2w 16) = n2w 0 then n2w 0
                        else if word_lo (decode_length c h1) (decode_length c h2) then n2w 2 else n2w 0)

/- HOL4: (∀w2 w1 st m l dm ck c.
     word_eq c st dm m l ck w1 w2 =
     if w1 = w2 then SOME (1w,l,ck)
     else if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then SOME (word_cmp_res (w2i w1) (w2i w2),l,ck)
     else if ¬word_bit 0 w1 then
       case word_header c st w2 dm m of
         NONE => NONE
       | SOME (a2,h2) =>
         if h2 && 12w = 0w then
           SOME
             (if decode_length c h2 = 0w then word_cmp_res (&w2n (w1 ⋙ 1)) (&w2n ((h2 && tag_mask c) ⋙ 4)) else 0w,l,ck)
         else if l ≤ dimword (:α) then NONE
         else OPTION_MAP (λres. (res,l − dimword (:α),ck)) (word_num_cmp c st dm m w1 w2)
     else if ¬word_bit 0 w2 then
       case word_header c st w1 dm m of
         NONE => NONE
       | SOME (a1,h1) =>
         if h1 && 12w = 0w then SOME (2w,l,ck)
         else if l ≤ dimword (:α) then NONE
         else OPTION_MAP (λres. (res,l − dimword (:α),ck)) (word_num_cmp c st dm m w1 w2)
     else
       case (word_header c st w1 dm m,word_header c st w2 dm m) of
         (NONE,v7) => NONE
       | (SOME v11,NONE) => NONE
       | (SOME (a1,h1),SOME (a2,h2)) =>
         if h1 && 12w = 0w then
           if word_is_clos c h1 then SOME (1w,l,ck)
           else if h1 = h2 then
             if l = 0 then NONE
             else word_eq_list c st dm m (l − 1) ck (decode_length c h1) (a1 + bytes_in_word) (a2 + bytes_in_word)
           else
             (let
                tag1 = (h1 && tag_mask c) ⋙ 4;
                tag2 = (h2 && tag_mask c) ⋙ 4;
                len1 = decode_length c h1;
                len2 = decode_length c h2
              in
                SOME
                  (if ¬(tag1 <₊ 10w) ∧ tag1 && 1w = 0w then 2w
                   else if tag1 = tag2 then word_cmp_res (&w2n len1) (&w2n len2)
                   else if len1 = 0w then 0w
                   else if len2 = 0w then 2w
                   else word_cmp_res (&w2n tag1) (&w2n tag2),l,ck))
         else if ¬word_bit 2 h1 then SOME (2w,l,ck)
         else if ¬word_bit 3 h1 then
           if word_bit 4 h1 then SOME (2w,l,ck)
           else if l ≤ dimword (:α) then NONE
           else
             OPTION_MAP (λ(r1,r2). (word_cmp_res (&w2n r1) (&w2n r2),l − dimword (:α),ck))
               (word_str_cmp F a1 a2 dm m c.be c)
         else if h1 && tag_mask c = n2w (4 * word64_tag) then
           if a1 + bytes_in_word ∉ dm ∨ a2 + bytes_in_word ∉ dm then NONE
           else
             case (m (a1 + bytes_in_word),m (a2 + bytes_in_word)) of
               (Word p1,Word p2) =>
                 if p1 = p2 ∧ c.arch_width = Arch32 then
                   if a1 + 2w * bytes_in_word ∉ dm ∨ a2 + 2w * bytes_in_word ∉ dm then NONE
                   else
                     case (m (a1 + 2w * bytes_in_word),m (a2 + 2w * bytes_in_word)) of
                       (Word q1,Word q2) => SOME (word_cmp_res (&w2n q1) (&w2n q2),l,ck)
                     | (Word q1,Loc v14 v15) => NONE
                     | (Loc v8 v9,v3) => NONE
                 else SOME (word_cmp_res (&w2n p1) (&w2n p2),l,ck)
             | (Word p1,Loc v20 v21) => NONE
             | (Loc v12 v13,v5) => NONE
         else if l ≤ dimword (:α) then NONE
         else OPTION_MAP (λres. (res,l − dimword (:α),ck)) (word_num_cmp c st dm m w1 w2)) ∧
  ∀w st m l dm ck c a2 a1.
    word_eq_list c st dm m l ck w a1 a2 =
    if w = 0w then SOME (1w,l,ck)
    else if a1 ∉ dm ∨ a2 ∉ dm ∨ l = 0 ∨ ck = 0 then NONE
    else
      case (m a1,m a2) of
        (Word w1,Word w2) =>
          (case word_eq c st dm m (l − 1) (ck − 1) w1 w2 of
             NONE => NONE
           | SOME (x,l',ck'') =>
             if x ≠ 1w then SOME (x,l',ck)
             else if l' = 0 then NONE
             else word_eq_list c st dm m (l' − 1) ck (w − 1w) (a1 + bytes_in_word) (a2 + bytes_in_word))
      | (Word w1,Loc v16 v17) => NONE
      | (Loc v10 v11,v5) => NONE -/
theorem word_eqAux_fix {α : Type} {ck l : Nat} {r : Option (α × Nat × Nat)} {x : α} {l1 ck1 : Nat} (h : fix_clock ck l r = some (x, l1, ck1)) :
    l1 ≤ l ∧ ck1 ≤ ck := by
  rcases r with _ | ⟨y, a, b⟩
  · simp [fix_clock] at h
  · simp only [fix_clock, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, h1, h2⟩ := h
    constructor
    · rw [← h1]; split <;> omega
    · rw [← h2]; split <;> omega
mutual
def word_eq {α : Type} (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l : Nat) (ck : Nat) (w1 : word α) (w2 : word α) : Option (word α × Nat × Nat) :=
  if w1 = w2 then some (n2w 1, l, ck)
  else
    if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then some (word_cmp_res (w2i w1) (w2i w2), l, ck)
    else
      if ¬word_bit 0 w1 then
        match word_header c st w2 dm m with
        | none => none
        | some v =>
          match v with
          | (_, h2) =>
            if word_and h2 (n2w 12) = n2w 0 then
              some
                (if decode_length c h2 = n2w 0 then
                    word_cmp_res (int_of_num (w2n (word_lsr w1 1)))
                      (int_of_num (w2n (word_lsr (word_and h2 (tag_mask c)) 4)))
                  else n2w 0,
                  l, ck)
            else
              if l ≤ dimword α then none
              else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
      else
        if ¬word_bit 0 w2 then
          match word_header c st w1 dm m with
          | none => none
          | some v =>
            match v with
            | (_, h1) =>
              if word_and h1 (n2w 12) = n2w 0 then some (n2w 2, l, ck)
              else
                if l ≤ dimword α then none
                else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
        else
          match (word_header c st w1 dm m, word_header c st w2 dm m) with
          | (v6, v7) =>
            match v6 with
            | none => none
            | some v11 =>
              match v7 with
              | none => none
              | some v17 =>
                match v17 with
                | (a2, h2) =>
                  match v11 with
                  | (a1, h1) =>
                    if word_and h1 (n2w 12) = n2w 0 then
                      if word_is_clos c h1 then some (n2w 1, l, ck)
                      else
                        if h1 = h2 then
                          if l = 0 then none
                          else
                            word_eq_list c st dm m (l - 1) ck (decode_length c h1) (word_add a1 bytes_in_word)
                              (word_add a2 bytes_in_word)
                        else
                          let tag1 := word_lsr (word_and h1 (tag_mask c)) 4;
                          let tag2 := word_lsr (word_and h2 (tag_mask c)) 4;
                          let len1 := decode_length c h1;
                          let len2 := decode_length c h2;
                          some
                            (if ¬word_lo tag1 (n2w 10) ∧ word_and tag1 (n2w 1) = n2w 0 then n2w 2
                              else
                                if tag1 = tag2 then word_cmp_res (int_of_num (w2n len1)) (int_of_num (w2n len2))
                                else
                                  if len1 = n2w 0 then n2w 0
                                  else
                                    if len2 = n2w 0 then n2w 2
                                    else word_cmp_res (int_of_num (w2n tag1)) (int_of_num (w2n tag2)),
                              l, ck)
                    else
                      if ¬word_bit 2 h1 then some (n2w 2, l, ck)
                      else
                        if ¬word_bit 3 h1 then
                          if word_bit 4 h1 then some (n2w 2, l, ck)
                          else
                            if l ≤ dimword α then none
                            else
                              OPTION_MAP
                                (fun (r1, r2) =>
                                  (word_cmp_res (int_of_num (w2n r1)) (int_of_num (w2n r2)), l - dimword α, ck))
                                (word_str_cmp False a1 a2 dm m (data_to_word.recordtype.config.seldef.be c) c)
                        else
                          if word_and h1 (tag_mask c) = n2w (4 * word64_tag) then
                            if ¬IN (word_add a1 bytes_in_word) dm ∨ ¬IN (word_add a2 bytes_in_word) dm then none
                            else
                              match (m (word_add a1 bytes_in_word), m (word_add a2 bytes_in_word)) with
                              | (v4, v5) =>
                                match v4 with
                                | .Word p1 =>
                                  (match v5 with
                                  | .Word p2 =>
                                    (if p1 = p2 ∧ data_to_word.recordtype.config.seldef.arch_width c = Arch32 then
                                      if
                                          ¬IN (word_add a1 (word_mul (n2w 2) bytes_in_word)) dm ∨
                                            ¬IN (word_add a2 (word_mul (n2w 2) bytes_in_word)) dm then
                                        none
                                      else
                                        match
                                          (m (word_add a1 (word_mul (n2w 2) bytes_in_word)),
                                            m (word_add a2 (word_mul (n2w 2) bytes_in_word))) with
                                        | (v2, v3) =>
                                          match v2 with
                                          | .Word q1 =>
                                            (match v3 with
                                            | .Word q2 =>
                                              some (word_cmp_res (int_of_num (w2n q1)) (int_of_num (w2n q2)), l, ck)
                                            | .Loc _ _ => none)
                                          | .Loc _ _ => none
                                    else some (word_cmp_res (int_of_num (w2n p1)) (int_of_num (w2n p2)), l, ck))
                                  | .Loc _ _ => none)
                                | .Loc _ _ => none
                          else
                            if l ≤ dimword α then none
                            else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
termination_by l
decreasing_by omega
def word_eq_list {α : Type} (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l : Nat) (ck : Nat) (w : word α) (a1 : word α) (a2 : word α) : Option (word α × Nat × Nat) :=
  if w = n2w 0 then some (n2w 1, l, ck)
  else
    if ¬IN a1 dm ∨ ¬IN a2 dm ∨ l = 0 ∨ ck = 0 then none
    else
      match (m a1, m a2) with
      | (v4, v5) =>
        match v4 with
        | .Word w1 =>
          (match v5 with
          | .Word w2 =>
            (match hf : fix_clock (ck - 1) (l - 1) (word_eq c st dm m (l - 1) (ck - 1) w1 w2) with
            | none => none
            | some (x, l', _) =>
                  if ¬x = n2w 1 then some (x, l', ck)
                  else
                    if l' = 0 then none
                    else
                      word_eq_list c st dm m (l' - 1) ck (word_sub w (n2w 1)) (word_add a1 bytes_in_word)
                        (word_add a2 bytes_in_word))
          | .Loc _ _ => none)
        | .Loc _ _ => none
termination_by l
decreasing_by
  · omega
  · have := word_eqAux_fix hf; omega
end

/-- the two clocks of a result are at most `l` and `ck` -/
def word_eqAux_le {α : Type} (l ck : Nat) (r : Option (α × Nat × Nat)) : Prop := ∀ x l1 ck1, r = some (x, l1, ck1) → l1 ≤ l ∧ ck1 ≤ ck
theorem word_eqAux_ite {α : Type} {l ck : Nat} {p : Prop} [Decidable p] {a b : Option (α × Nat × Nat)}
    (ha : p → word_eqAux_le l ck a) (hb : ¬p → word_eqAux_le l ck b) : word_eqAux_le l ck (if p then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
theorem word_eqAux_none {α : Type} {l ck : Nat} : word_eqAux_le l ck (none : Option (α × Nat × Nat)) := fun _ _ _ h => nomatch h
theorem word_eqAux_some {α : Type} {l ck l1 ck1 : Nat} {x : α} (h1 : l1 ≤ l) (h2 : ck1 ≤ ck) : word_eqAux_le l ck (some (x, l1, ck1)) := by
  intro _ _ _ h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
theorem word_eqAux_map {α β : Type} {l ck l1 : Nat} {f : β → α} {o : Option β} (h1 : l1 ≤ l) :
    word_eqAux_le l ck (OPTION_MAP (fun x => (f x, l1, ck)) o) := by
  cases o with
  | none => exact word_eqAux_none
  | some _ => exact word_eqAux_some h1 (Nat.le_refl _)
theorem word_eqAux_mono {α : Type} {l ck l1 : Nat} {r : Option (α × Nat × Nat)} (h : word_eqAux_le l1 ck r) (h1 : l1 ≤ l) : word_eqAux_le l ck r :=
  fun _ _ _ e => ⟨Nat.le_trans (h _ _ _ e).1 h1, (h _ _ _ e).2⟩

theorem word_eqAux_bound {α : Type} (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l : Nat) :
    (∀ ck w1 w2, word_eqAux_le l ck (word_eq c st dm m l ck w1 w2)) ∧
    (∀ ck w a1 a2, word_eqAux_le l ck (word_eq_list c st dm m l ck w a1 a2)) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    constructor
    · intro ck w1 w2
      rw [word_eq]
      repeat' first
        | with_reducible exact word_eqAux_none
        | with_reducible exact word_eqAux_some (Nat.le_refl _) (Nat.le_refl _)
        | with_reducible exact word_eqAux_map (Nat.sub_le _ _)
        | with_reducible refine word_eqAux_ite (fun _ => ?_) (fun _ => ?_)
        | exact word_eqAux_mono ((ih (l - 1) (by omega)).2 _ _ _ _) (Nat.sub_le _ _)
        | split
        | exact word_eqAux_map (f := fun r => (word_cmp_res (int_of_num (w2n r.1)) (int_of_num (w2n r.2)))) (Nat.sub_le _ _)
    · intro ck w a1 a2
      rw [word_eq_list]
      repeat' first
        | with_reducible exact word_eqAux_none
        | with_reducible exact word_eqAux_some (Nat.le_refl _) (Nat.le_refl _)
        | with_reducible refine word_eqAux_ite (fun _ => ?_) (fun _ => ?_)
        | (have h0 := word_eqAux_fix ‹fix_clock _ _ _ = _›; exact word_eqAux_some (by omega) (Nat.le_refl _))
        | (have h0 := word_eqAux_fix ‹fix_clock _ _ _ = _›; exact word_eqAux_mono ((ih _ (by omega)).2 _ _ _ _) (by omega))
        | split

theorem word_eqAux_clock {α : Type} (c : config) (st : fmap store_name (word_loc α)) (dm : word α → Prop) (m : word α → word_loc α) (l ck : Nat) (w1 w2 : word α) :
    fix_clock ck l (word_eq c st dm m l ck w1 w2) = word_eq c st dm m l ck w1 w2 := by
  rcases h : word_eq c st dm m l ck w1 w2 with _ | ⟨x, l1, ck1⟩
  · rfl
  · have := (word_eqAux_bound c st dm m l).1 _ _ _ _ _ _ h
    simp only [fix_clock, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor <;> split <;> omega

theorem word_eq_eqn {α : Type} :
  (∀ (w2 : word α) (w1 : word α) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (l : Nat) (dm : word α → Prop) (ck : Nat) (c : config),
    word_eq c st dm m l ck w1 w2 =  
    if w1 = w2 then some (n2w 1, l, ck)
    else
      if ¬word_bit 0 w1 ∧ ¬word_bit 0 w2 then some (word_cmp_res (w2i w1) (w2i w2), l, ck)
      else
        if ¬word_bit 0 w1 then
          match word_header c st w2 dm m with
          | none => none
          | some v =>
            match v with
            | (_, h2) =>
              if word_and h2 (n2w 12) = n2w 0 then
                some
                  (if decode_length c h2 = n2w 0 then
                      word_cmp_res (int_of_num (w2n (word_lsr w1 1)))
                        (int_of_num (w2n (word_lsr (word_and h2 (tag_mask c)) 4)))
                    else n2w 0,
                    l, ck)
              else
                if l ≤ dimword α then none
                else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
        else
          if ¬word_bit 0 w2 then
            match word_header c st w1 dm m with
            | none => none
            | some v =>
              match v with
              | (_, h1) =>
                if word_and h1 (n2w 12) = n2w 0 then some (n2w 2, l, ck)
                else
                  if l ≤ dimword α then none
                  else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
          else
            match (word_header c st w1 dm m, word_header c st w2 dm m) with
            | (v6, v7) =>
              match v6 with
              | none => none
              | some v11 =>
                match v7 with
                | none => none
                | some v17 =>
                  match v17 with
                  | (a2, h2) =>
                    match v11 with
                    | (a1, h1) =>
                      if word_and h1 (n2w 12) = n2w 0 then
                        if word_is_clos c h1 then some (n2w 1, l, ck)
                        else
                          if h1 = h2 then
                            if l = 0 then none
                            else
                              word_eq_list c st dm m (l - 1) ck (decode_length c h1) (word_add a1 bytes_in_word)
                                (word_add a2 bytes_in_word)
                          else
                            let tag1 := word_lsr (word_and h1 (tag_mask c)) 4;
                            let tag2 := word_lsr (word_and h2 (tag_mask c)) 4;
                            let len1 := decode_length c h1;
                            let len2 := decode_length c h2;
                            some
                              (if ¬word_lo tag1 (n2w 10) ∧ word_and tag1 (n2w 1) = n2w 0 then n2w 2
                                else
                                  if tag1 = tag2 then word_cmp_res (int_of_num (w2n len1)) (int_of_num (w2n len2))
                                  else
                                    if len1 = n2w 0 then n2w 0
                                    else
                                      if len2 = n2w 0 then n2w 2
                                      else word_cmp_res (int_of_num (w2n tag1)) (int_of_num (w2n tag2)),
                                l, ck)
                      else
                        if ¬word_bit 2 h1 then some (n2w 2, l, ck)
                        else
                          if ¬word_bit 3 h1 then
                            if word_bit 4 h1 then some (n2w 2, l, ck)
                            else
                              if l ≤ dimword α then none
                              else
                                OPTION_MAP
                                  (fun (r1, r2) =>
                                    (word_cmp_res (int_of_num (w2n r1)) (int_of_num (w2n r2)), l - dimword α, ck))
                                  (word_str_cmp False a1 a2 dm m (data_to_word.recordtype.config.seldef.be c) c)
                          else
                            if word_and h1 (tag_mask c) = n2w (4 * word64_tag) then
                              if ¬IN (word_add a1 bytes_in_word) dm ∨ ¬IN (word_add a2 bytes_in_word) dm then none
                              else
                                match (m (word_add a1 bytes_in_word), m (word_add a2 bytes_in_word)) with
                                | (v4, v5) =>
                                  match v4 with
                                  | .Word p1 =>
                                    (match v5 with
                                    | .Word p2 =>
                                      (if p1 = p2 ∧ data_to_word.recordtype.config.seldef.arch_width c = Arch32 then
                                        if
                                            ¬IN (word_add a1 (word_mul (n2w 2) bytes_in_word)) dm ∨
                                              ¬IN (word_add a2 (word_mul (n2w 2) bytes_in_word)) dm then
                                          none
                                        else
                                          match
                                            (m (word_add a1 (word_mul (n2w 2) bytes_in_word)),
                                              m (word_add a2 (word_mul (n2w 2) bytes_in_word))) with
                                          | (v2, v3) =>
                                            match v2 with
                                            | .Word q1 =>
                                              (match v3 with
                                              | .Word q2 =>
                                                some (word_cmp_res (int_of_num (w2n q1)) (int_of_num (w2n q2)), l, ck)
                                              | .Loc _ _ => none)
                                            | .Loc _ _ => none
                                      else some (word_cmp_res (int_of_num (w2n p1)) (int_of_num (w2n p2)), l, ck))
                                    | .Loc _ _ => none)
                                  | .Loc _ _ => none
                            else
                              if l ≤ dimword α then none
                              else OPTION_MAP (fun res => (res, l - dimword α, ck)) (word_num_cmp c st dm m w1 w2)
  ) ∧
  (∀ (w : word α) (st : fmap store_name (word_loc α)) (m : word α → word_loc α) (l : Nat) (dm : word α → Prop) (ck : Nat) (c : config) (a2 : word α) (a1 : word α),
    word_eq_list c st dm m l ck w a1 a2 =  
    if w = n2w 0 then some (n2w 1, l, ck)
    else
      if ¬IN a1 dm ∨ ¬IN a2 dm ∨ l = 0 ∨ ck = 0 then none
      else
        match (m a1, m a2) with
        | (v4, v5) =>
          match v4 with
          | .Word w1 =>
            (match v5 with
            | .Word w2 =>
              (match word_eq c st dm m (l - 1) (ck - 1) w1 w2 with
              | none => none
              | some v =>
                match v with
                | (x, v2) =>
                  match v2 with
                  | (l', _) =>
                    if ¬x = n2w 1 then some (x, l', ck)
                    else
                      if l' = 0 then none
                      else
                        word_eq_list c st dm m (l' - 1) ck (word_sub w (n2w 1)) (word_add a1 bytes_in_word)
                          (word_add a2 bytes_in_word))
            | .Loc _ _ => none)
          | .Loc _ _ => none
  ) := by
  constructor
  · intro w2 w1 st m l dm ck c
    rw [word_eq]
    repeat' split
    all_goals first | rfl | simp_all
  · intro w st m l dm ck c a2 a1
    have hc := word_eqAux_clock c st dm m (l - 1) (ck - 1)
    rw [word_eq_list]
    repeat' split
    all_goals first | rfl | (simp_all; done) | (simp only [hc] at *; simp_all; done) | (simp only [hc] at *; simp_all; grind)

/- HOL4: ∀c m dm st w1 w2.
    word_ptr_eq c m dm st w1 w2 ⇔
    w1 = w2 ∨
    ∃l1 ck1. word_eq c st dm m (MustTerminate_limit (:α) − 1) (MustTerminate_limit (:α)) w1 w2 = SOME (1w,l1,ck1) -/
def word_ptr_eq {α : Type} (c : config) (m : word α → word_loc α) (dm : word α → Prop) (st : fmap store_name (word_loc α)) (w1 : word α) (w2 : word α) : Prop :=
  w1 = w2 ∨
    ∃ l1 ck1, word_eq c st dm m (MustTerminate_limit α - 1) (MustTerminate_limit α) w1 w2 = some (n2w 1, l1, ck1)

/- HOL4: (∀a dm m. word_mem_eq a [] dm m = SOME T) ∧
  ∀a x xs dm m.
    word_mem_eq a (x::xs) dm m =
    if a ∉ dm then NONE
    else if ¬isWord (m a) then NONE
    else if m a ≠ Word x then SOME F
    else word_mem_eq (a + bytes_in_word) xs dm m -/
def word_mem_eq {α β : Type} : word α → List (word β) → (word α → Prop) → (word α → word_loc β) → Option Prop
  | a, [], dm, m => some True
  | a, x :: xs, dm, m =>
    if ¬IN a dm then none
    else
      if ¬isWord (m a) then none else if ¬m a = Word x then some False else word_mem_eq (word_add a bytes_in_word) xs dm m

/- HOL4: ∀c i.
    bignum_words c i =
    (let
       (sign,payload) = i2mw i
     in
       case encode_header c (if sign then 7 else 3) (LENGTH payload) of NONE => NONE | SOME h => SOME (n2w h::payload)) -/
def bignum_words {α : Type} (c : config) (i : Int) : Option (List (word α)) :=
  let (sign, payload) := i2mw i;
  match encode_header c (if sign then 7 else 3) (LENGTH payload) with
  | none => none
  | some h => some (n2w h :: payload)

/- HOL4: ∀n m dm be b a.
    word_copy_fwd be n a b m dm =
    if dimword (:α) ≤ 4 then NONE
    else if n <₊ 4w then
      if n <₊ 2w then
        if n = 0w then SOME m else OPTION_BIND (mem_load_byte_aux m dm be a) (λw. mem_store_byte_aux m dm be b w)
      else
        OPTION_BIND (mem_load_byte_aux m dm be a)
          (λw1.
             OPTION_BIND (mem_load_byte_aux m dm be (a + 1w))
               (λw2.
                  if n = 2w then
                    OPTION_BIND (mem_store_byte_aux m dm be b w1)
                      (λm. OPTION_BIND (mem_store_byte_aux m dm be (b + 1w) w2) (λm. SOME m))
                  else
                    OPTION_BIND (mem_load_byte_aux m dm be (a + 2w))
                      (λw3.
                         OPTION_BIND (mem_store_byte_aux m dm be b w1)
                           (λm.
                              OPTION_BIND (mem_store_byte_aux m dm be (b + 1w) w2)
                                (λm. OPTION_BIND (mem_store_byte_aux m dm be (b + 2w) w3) (λm. SOME m))))))
    else
      OPTION_BIND (mem_load_byte_aux m dm be a)
        (λw1.
           OPTION_BIND (mem_load_byte_aux m dm be (a + 1w))
             (λw2.
                OPTION_BIND (mem_load_byte_aux m dm be (a + 2w))
                  (λw3.
                     OPTION_BIND (mem_load_byte_aux m dm be (a + 3w))
                       (λw4.
                          OPTION_BIND (mem_store_byte_aux m dm be b w1)
                            (λm'.
                               OPTION_BIND (mem_store_byte_aux m' dm be (b + 1w) w2)
                                 (λm''.
                                    OPTION_BIND (mem_store_byte_aux m'' dm be (b + 2w) w3)
                                      (λm'³'.
                                         OPTION_BIND (mem_store_byte_aux m'³' dm be (b + 3w) w4)
                                           (λm'⁴'. word_copy_fwd be (n − 4w) (a + 4w) (b + 4w) m'⁴' dm)))))))) -/
theorem word_copy_fwdAux_lt {α : Type} (n : word α) (k : Nat) (hk : 0 < k) (hd : k < 2 ^ dimindex α) (h : ¬word_lo n (n2w k)) :
    w2n (word_sub n (n2w k)) < w2n n := by
  have hn := n.isLt
  have h1 : (n2w k : word α).toNat = k := by simp [n2w, Nat.mod_eq_of_lt hd]
  have h2 : k ≤ n.toNat := by
    rcases Nat.lt_or_ge n.toNat k with h0 | h0
    · exact absurd (show word_lo n (n2w k) by simpa [word_lo, BitVec.lt_def, h1] using h0) h
    · exact h0
  show (n - n2w k).toNat < n.toNat
  rw [BitVec.toNat_sub, h1, show 2 ^ dimindex α - k + n.toNat = (n.toNat - k) + 2 ^ dimindex α by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
def word_copy_fwd {α : Type} : Prop → word α → word α → word α → (word α → word_loc α) → (word α → Prop) → Option (word α → word_loc α)
  | be, n, a, b, m, dm =>
    if dimword α ≤ 4 then none
    else
      if word_lo n (n2w 4) then
        if word_lo n (n2w 2) then
          if n = n2w 0 then some m else OPTION_BIND (mem_load_byte_aux m dm be a) fun w => mem_store_byte_aux m dm be b w
        else
          OPTION_BIND (mem_load_byte_aux m dm be a) fun w1 =>
            OPTION_BIND (mem_load_byte_aux m dm be (word_add a (n2w 1))) fun w2 =>
              if n = n2w 2 then
                OPTION_BIND (mem_store_byte_aux m dm be b w1) fun m =>
                  OPTION_BIND (mem_store_byte_aux m dm be (word_add b (n2w 1)) w2) fun m => some m
              else
                OPTION_BIND (mem_load_byte_aux m dm be (word_add a (n2w 2))) fun w3 =>
                  OPTION_BIND (mem_store_byte_aux m dm be b w1) fun m =>
                    OPTION_BIND (mem_store_byte_aux m dm be (word_add b (n2w 1)) w2) fun m =>
                      OPTION_BIND (mem_store_byte_aux m dm be (word_add b (n2w 2)) w3) fun m => some m
      else
        OPTION_BIND (mem_load_byte_aux m dm be a) fun w1 =>
          OPTION_BIND (mem_load_byte_aux m dm be (word_add a (n2w 1))) fun w2 =>
            OPTION_BIND (mem_load_byte_aux m dm be (word_add a (n2w 2))) fun w3 =>
              OPTION_BIND (mem_load_byte_aux m dm be (word_add a (n2w 3))) fun w4 =>
                OPTION_BIND (mem_store_byte_aux m dm be b w1) fun m' =>
                  OPTION_BIND (mem_store_byte_aux m' dm be (word_add b (n2w 1)) w2) fun m'' =>
                    OPTION_BIND (mem_store_byte_aux m'' dm be (word_add b (n2w 2)) w3) fun m''' =>
                      OPTION_BIND (mem_store_byte_aux m''' dm be (word_add b (n2w 3)) w4) fun m'''' =>
                        word_copy_fwd be (word_sub n (n2w 4)) (word_add a (n2w 4)) (word_add b (n2w 4)) m'''' dm
  termination_by _ n => w2n n
  decreasing_by exact word_copy_fwdAux_lt _ 4 (by omega) (Nat.lt_of_not_le (by assumption)) (by assumption)

/- HOL4: ∀ys yp xs xp n.
    list_copy_fwd n xp xs yp ys =
    if xp + n ≤ LENGTH xs ∧ yp + n ≤ LENGTH ys then
      if n = 0 then SOME ys
      else if n = 1 then SOME ys❲yp ↦ xs❲xp❳❳
      else if n = 2 then SOME ((LUPDATE xs❲xp + 1❳ (yp + 1) ∘ LUPDATE xs❲xp + 0❳ (yp + 0)) ys)
      else if n = 3 then
        SOME ((LUPDATE xs❲xp + 2❳ (yp + 2) ∘ LUPDATE xs❲xp + 1❳ (yp + 1) ∘ LUPDATE xs❲xp + 0❳ (yp + 0)) ys)
      else
        list_copy_fwd (n − 4) (xp + 4) xs (yp + 4)
          ((LUPDATE xs❲xp + 3❳ (yp + 3) ∘ LUPDATE xs❲xp + 2❳ (yp + 2) ∘ LUPDATE xs❲xp + 1❳ (yp + 1) ∘
            LUPDATE xs❲xp + 0❳ (yp + 0)) ys)
    else NONE -/
def list_copy_fwd {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (xs : List α) (yp : Nat) (ys : List α) : Option (List α) :=
  if xp + n ≤ LENGTH xs ∧ yp + n ≤ LENGTH ys then
    if n = 0 then some ys
    else
      if n = 1 then some (LUPDATE (EL xp xs) yp ys)
      else
        if n = 2 then some ((LUPDATE (EL (xp + 1) xs) (yp + 1) ∘ LUPDATE (EL (xp + 0) xs) (yp + 0)) ys)
        else
          if n = 3 then
            some
              ((LUPDATE (EL (xp + 2) xs) (yp + 2) ∘
                  LUPDATE (EL (xp + 1) xs) (yp + 1) ∘ LUPDATE (EL (xp + 0) xs) (yp + 0))
                ys)
          else
            list_copy_fwd (n - 4) (xp + 4) xs (yp + 4)
              ((LUPDATE (EL (xp + 3) xs) (yp + 3) ∘
                  LUPDATE (EL (xp + 2) xs) (yp + 2) ∘
                    LUPDATE (EL (xp + 1) xs) (yp + 1) ∘ LUPDATE (EL (xp + 0) xs) (yp + 0))
                ys)
  else none

/- HOL4: ∀ys yp xp n.
    list_copy_fwd_alias n xp yp ys =
    if xp + n ≤ LENGTH ys ∧ yp + n ≤ LENGTH ys then
      if n = 0 then SOME ys
      else if n = 1 then SOME ys❲yp ↦ ys❲xp❳❳
      else if n = 2 then SOME ((LUPDATE ys❲xp + 1❳ (yp + 1) ∘ LUPDATE ys❲xp + 0❳ (yp + 0)) ys)
      else if n = 3 then
        SOME ((LUPDATE ys❲xp + 2❳ (yp + 2) ∘ LUPDATE ys❲xp + 1❳ (yp + 1) ∘ LUPDATE ys❲xp + 0❳ (yp + 0)) ys)
      else
        list_copy_fwd_alias (n − 4) (xp + 4) (yp + 4)
          ((LUPDATE ys❲xp + 3❳ (yp + 3) ∘ LUPDATE ys❲xp + 2❳ (yp + 2) ∘ LUPDATE ys❲xp + 1❳ (yp + 1) ∘
            LUPDATE ys❲xp + 0❳ (yp + 0)) ys)
    else NONE -/
def list_copy_fwd_alias {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (yp : Nat) (ys : List α) : Option (List α) :=
  if xp + n ≤ LENGTH ys ∧ yp + n ≤ LENGTH ys then
    if n = 0 then some ys
    else
      if n = 1 then some (LUPDATE (EL xp ys) yp ys)
      else
        if n = 2 then some ((LUPDATE (EL (xp + 1) ys) (yp + 1) ∘ LUPDATE (EL (xp + 0) ys) (yp + 0)) ys)
        else
          if n = 3 then
            some
              ((LUPDATE (EL (xp + 2) ys) (yp + 2) ∘
                  LUPDATE (EL (xp + 1) ys) (yp + 1) ∘ LUPDATE (EL (xp + 0) ys) (yp + 0))
                ys)
          else
            list_copy_fwd_alias (n - 4) (xp + 4) (yp + 4)
              ((LUPDATE (EL (xp + 3) ys) (yp + 3) ∘
                  LUPDATE (EL (xp + 2) ys) (yp + 2) ∘
                    LUPDATE (EL (xp + 1) ys) (yp + 1) ∘ LUPDATE (EL (xp + 0) ys) (yp + 0))
                ys)
  else none

/- HOL4: ∀n m dm be b a.
    word_copy_bwd be n a b m dm =
    if dimword (:α) ≤ 4 then NONE
    else if n <₊ 4w then
      if n <₊ 2w then
        if n = 0w then SOME m else OPTION_BIND (mem_load_byte_aux m dm be a) (λw. mem_store_byte_aux m dm be b w)
      else
        OPTION_BIND (mem_load_byte_aux m dm be a)
          (λw1.
             OPTION_BIND (mem_load_byte_aux m dm be (a − 1w))
               (λw2.
                  if n = 2w then
                    OPTION_BIND (mem_store_byte_aux m dm be b w1)
                      (λm. OPTION_BIND (mem_store_byte_aux m dm be (b − 1w) w2) (λm. SOME m))
                  else
                    OPTION_BIND (mem_load_byte_aux m dm be (a − 2w))
                      (λw3.
                         OPTION_BIND (mem_store_byte_aux m dm be b w1)
                           (λm.
                              OPTION_BIND (mem_store_byte_aux m dm be (b − 1w) w2)
                                (λm. OPTION_BIND (mem_store_byte_aux m dm be (b − 2w) w3) (λm. SOME m))))))
    else
      OPTION_BIND (mem_load_byte_aux m dm be a)
        (λw1.
           OPTION_BIND (mem_load_byte_aux m dm be (a − 1w))
             (λw2.
                OPTION_BIND (mem_load_byte_aux m dm be (a − 2w))
                  (λw3.
                     OPTION_BIND (mem_load_byte_aux m dm be (a − 3w))
                       (λw4.
                          OPTION_BIND (mem_store_byte_aux m dm be b w1)
                            (λm'.
                               OPTION_BIND (mem_store_byte_aux m' dm be (b − 1w) w2)
                                 (λm''.
                                    OPTION_BIND (mem_store_byte_aux m'' dm be (b − 2w) w3)
                                      (λm'³'.
                                         OPTION_BIND (mem_store_byte_aux m'³' dm be (b − 3w) w4)
                                           (λm'⁴'. word_copy_bwd be (n − 4w) (a − 4w) (b − 4w) m'⁴' dm)))))))) -/
theorem word_copy_bwdAux_lt {α : Type} (n : word α) (k : Nat) (hk : 0 < k) (hd : k < 2 ^ dimindex α) (h : ¬word_lo n (n2w k)) :
    w2n (word_sub n (n2w k)) < w2n n := by
  have hn := n.isLt
  have h1 : (n2w k : word α).toNat = k := by simp [n2w, Nat.mod_eq_of_lt hd]
  have h2 : k ≤ n.toNat := by
    rcases Nat.lt_or_ge n.toNat k with h0 | h0
    · exact absurd (show word_lo n (n2w k) by simpa [word_lo, BitVec.lt_def, h1] using h0) h
    · exact h0
  show (n - n2w k).toNat < n.toNat
  rw [BitVec.toNat_sub, h1, show 2 ^ dimindex α - k + n.toNat = (n.toNat - k) + 2 ^ dimindex α by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
def word_copy_bwd {α : Type} : Prop → word α → word α → word α → (word α → word_loc α) → (word α → Prop) → Option (word α → word_loc α)
  | be, n, a, b, m, dm =>
    if dimword α ≤ 4 then none
    else
      if word_lo n (n2w 4) then
        if word_lo n (n2w 2) then
          if n = n2w 0 then some m else OPTION_BIND (mem_load_byte_aux m dm be a) fun w => mem_store_byte_aux m dm be b w
        else
          OPTION_BIND (mem_load_byte_aux m dm be a) fun w1 =>
            OPTION_BIND (mem_load_byte_aux m dm be (word_sub a (n2w 1))) fun w2 =>
              if n = n2w 2 then
                OPTION_BIND (mem_store_byte_aux m dm be b w1) fun m =>
                  OPTION_BIND (mem_store_byte_aux m dm be (word_sub b (n2w 1)) w2) fun m => some m
              else
                OPTION_BIND (mem_load_byte_aux m dm be (word_sub a (n2w 2))) fun w3 =>
                  OPTION_BIND (mem_store_byte_aux m dm be b w1) fun m =>
                    OPTION_BIND (mem_store_byte_aux m dm be (word_sub b (n2w 1)) w2) fun m =>
                      OPTION_BIND (mem_store_byte_aux m dm be (word_sub b (n2w 2)) w3) fun m => some m
      else
        OPTION_BIND (mem_load_byte_aux m dm be a) fun w1 =>
          OPTION_BIND (mem_load_byte_aux m dm be (word_sub a (n2w 1))) fun w2 =>
            OPTION_BIND (mem_load_byte_aux m dm be (word_sub a (n2w 2))) fun w3 =>
              OPTION_BIND (mem_load_byte_aux m dm be (word_sub a (n2w 3))) fun w4 =>
                OPTION_BIND (mem_store_byte_aux m dm be b w1) fun m' =>
                  OPTION_BIND (mem_store_byte_aux m' dm be (word_sub b (n2w 1)) w2) fun m'' =>
                    OPTION_BIND (mem_store_byte_aux m'' dm be (word_sub b (n2w 2)) w3) fun m''' =>
                      OPTION_BIND (mem_store_byte_aux m''' dm be (word_sub b (n2w 3)) w4) fun m'''' =>
                        word_copy_bwd be (word_sub n (n2w 4)) (word_sub a (n2w 4)) (word_sub b (n2w 4)) m'''' dm
  termination_by _ n => w2n n
  decreasing_by exact word_copy_bwdAux_lt _ 4 (by omega) (Nat.lt_of_not_le (by assumption)) (by assumption)

/- HOL4: ∀m n. minus m n = m − n -/
def minus (m : Nat) (n : Nat) : Nat := m - n

/- HOL4: ∀ys yp xs xp n.
    list_copy_bwd n xp xs yp ys =
    if n ≤ xp + 1 ∧ xp < LENGTH xs ∧ n ≤ yp + 1 ∧ yp < LENGTH ys then
      if n = 0 then SOME ys
      else if n = 1 then SOME ys❲yp ↦ xs❲xp❳❳
      else if n = 2 then SOME ((LUPDATE xs❲minus xp 1❳ (minus yp 1) ∘ LUPDATE xs❲minus xp 0❳ (minus yp 0)) ys)
      else if n = 3 then
        SOME
          ((LUPDATE xs❲minus xp 2❳ (minus yp 2) ∘ LUPDATE xs❲minus xp 1❳ (minus yp 1) ∘
            LUPDATE xs❲minus xp 0❳ (minus yp 0)) ys)
      else
        list_copy_bwd (n − 4) (minus xp 4) xs (minus yp 4)
          ((LUPDATE xs❲minus xp 3❳ (minus yp 3) ∘ LUPDATE xs❲minus xp 2❳ (minus yp 2) ∘
            LUPDATE xs❲minus xp 1❳ (minus yp 1) ∘ LUPDATE xs❲minus xp 0❳ (minus yp 0)) ys)
    else NONE -/
def list_copy_bwd {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (xs : List α) (yp : Nat) (ys : List α) : Option (List α) :=
  if n ≤ xp + 1 ∧ xp < LENGTH xs ∧ n ≤ yp + 1 ∧ yp < LENGTH ys then
    if n = 0 then some ys
    else
      if n = 1 then some (LUPDATE (EL xp xs) yp ys)
      else
        if n = 2 then some ((LUPDATE (EL (minus xp 1) xs) (minus yp 1) ∘ LUPDATE (EL (minus xp 0) xs) (minus yp 0)) ys)
        else
          if n = 3 then
            some
              ((LUPDATE (EL (minus xp 2) xs) (minus yp 2) ∘
                  LUPDATE (EL (minus xp 1) xs) (minus yp 1) ∘ LUPDATE (EL (minus xp 0) xs) (minus yp 0))
                ys)
          else
            list_copy_bwd (n - 4) (minus xp 4) xs (minus yp 4)
              ((LUPDATE (EL (minus xp 3) xs) (minus yp 3) ∘
                  LUPDATE (EL (minus xp 2) xs) (minus yp 2) ∘
                    LUPDATE (EL (minus xp 1) xs) (minus yp 1) ∘ LUPDATE (EL (minus xp 0) xs) (minus yp 0))
                ys)
  else none

/- HOL4: ∀ys yp xp n.
    list_copy_bwd_alias n xp yp ys =
    if n ≤ xp + 1 ∧ xp < LENGTH ys ∧ n ≤ yp + 1 ∧ yp < LENGTH ys then
      if n = 0 then SOME ys
      else if n = 1 then SOME ys❲yp ↦ ys❲xp❳❳
      else if n = 2 then SOME ((LUPDATE ys❲minus xp 1❳ (minus yp 1) ∘ LUPDATE ys❲minus xp 0❳ (minus yp 0)) ys)
      else if n = 3 then
        SOME
          ((LUPDATE ys❲minus xp 2❳ (minus yp 2) ∘ LUPDATE ys❲minus xp 1❳ (minus yp 1) ∘
            LUPDATE ys❲minus xp 0❳ (minus yp 0)) ys)
      else
        list_copy_bwd_alias (n − 4) (minus xp 4) (minus yp 4)
          ((LUPDATE ys❲minus xp 3❳ (minus yp 3) ∘ LUPDATE ys❲minus xp 2❳ (minus yp 2) ∘
            LUPDATE ys❲minus xp 1❳ (minus yp 1) ∘ LUPDATE ys❲minus xp 0❳ (minus yp 0)) ys)
    else NONE -/
def list_copy_bwd_alias {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (yp : Nat) (ys : List α) : Option (List α) :=
  if n ≤ xp + 1 ∧ xp < LENGTH ys ∧ n ≤ yp + 1 ∧ yp < LENGTH ys then
    if n = 0 then some ys
    else
      if n = 1 then some (LUPDATE (EL xp ys) yp ys)
      else
        if n = 2 then some ((LUPDATE (EL (minus xp 1) ys) (minus yp 1) ∘ LUPDATE (EL (minus xp 0) ys) (minus yp 0)) ys)
        else
          if n = 3 then
            some
              ((LUPDATE (EL (minus xp 2) ys) (minus yp 2) ∘
                  LUPDATE (EL (minus xp 1) ys) (minus yp 1) ∘ LUPDATE (EL (minus xp 0) ys) (minus yp 0))
                ys)
          else
            list_copy_bwd_alias (n - 4) (minus xp 4) (minus yp 4)
              ((LUPDATE (EL (minus xp 3) ys) (minus yp 3) ∘
                  LUPDATE (EL (minus xp 2) ys) (minus yp 2) ∘
                    LUPDATE (EL (minus xp 1) ys) (minus yp 1) ∘ LUPDATE (EL (minus xp 0) ys) (minus yp 0))
                ys)
  else none

/- HOL4: ∀n xp xs yp ys.
    list_copy n xp xs yp ys =
    if yp ≤ xp ∨ n + xp = 0 then list_copy_fwd n xp xs yp ys else list_copy_bwd n (xp + n − 1) xs (yp + n − 1) ys -/
def list_copy {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (xs : List α) (yp : Nat) (ys : List α) : Option (List α) :=
  if yp ≤ xp ∨ n + xp = 0 then list_copy_fwd n xp xs yp ys else list_copy_bwd n (xp + n - 1) xs (yp + n - 1) ys

/- HOL4: ∀n xp yp ys.
    list_copy_alias n xp yp ys =
    if yp ≤ xp ∨ n + xp = 0 then list_copy_fwd_alias n xp yp ys else list_copy_bwd_alias n (xp + n − 1) (yp + n − 1) ys -/
def list_copy_alias {α : Type} [Nonempty α] (n : Nat) (xp : Nat) (yp : Nat) (ys : List α) : Option (List α) :=
  if yp ≤ xp ∨ n + xp = 0 then list_copy_fwd_alias n xp yp ys else list_copy_bwd_alias n (xp + n - 1) (yp + n - 1) ys

/- HOL4: ∀be n a a1 b b1 m dm.
    word_copy_array be n a a1 b b1 m dm =
    if b1 ≤₊ a1 then word_copy_fwd be n (a + a1) (b + b1) m dm
    else word_copy_bwd be n (a + a1 + n − 1w) (b + b1 + n − 1w) m dm -/
def word_copy_array {α : Type} (be : Prop) (n : word α) (a : word α) (a1 : word α) (b : word α) (b1 : word α) (m : word α → word_loc α) (dm : word α → Prop) : Option (word α → word_loc α) :=
  if word_ls b1 a1 then word_copy_fwd be n (word_add a a1) (word_add b b1) m dm
  else
    word_copy_bwd be n (word_sub (word_add (word_add a a1) n) (n2w 1)) (word_sub (word_add (word_add b b1) n) (n2w 1)) m
      dm

/- HOL4: (∀c ptr hdr l. append_writes c ptr hdr [] l = ARB) ∧
  ∀c ptr hdr x xs l.
    append_writes c ptr hdr (x::xs) l =
    Word hdr::x::
      if xs = [] then [l] else (let ptr = ptr + 3w ≪ shift_length c in Word ptr::append_writes c ptr hdr xs l) -/
def append_writes {α : Type} : config → word α → word α → List (word_loc α) → word_loc α → List (word_loc α)
  | c, ptr, hdr, [], l => ARB
  | c, ptr, hdr, x :: xs, l =>
    Word hdr ::
      x ::
        if xs = [] then [l]
        else
          let ptr := word_add ptr (word_lsl (n2w 3) (shift_length c));
          Word ptr :: append_writes c ptr hdr xs l

/- HOL4: ∀ptr n heap conf.
    walk conf heap ptr n =
    if n = 0 then []
    else if n = 1 then [ptr]
    else
      case
        some p. ∃x y.
          heap_lookup ptr heap = SOME (BlockRep cons_tag [x; y]) ∧ y = Pointer p (Word (ptr_bits conf cons_tag 2))
      of
        NONE => []
      | SOME p => ptr::walk conf heap p (n − 1) -/
def walk {α β : Type} (conf : config) (heap : List (heap_element (word_loc α) (tag × List β))) (ptr : Nat) (n : Nat) : List Nat :=
  if n = 0 then []
  else
    if n = 1 then [ptr]
    else
      match
        option_some fun p =>
          ∃ x y,
            heap_lookup ptr heap = some (BlockRep cons_tag [x, y]) ∧
              y = heap_address.Pointer p (Word (ptr_bits conf cons_tag 2)) with
      | none => []
      | some p => ptr :: walk conf heap p (n - 1)

/- HOL4: (∀v. block_drop 0 v = SOME v) ∧ (∀vl ts tag n h. block_drop (SUC n) (Block ts tag [h; vl]) = block_drop n vl) ∧
  (∀v6 v4. block_drop (SUC v4) (Number v6) = NONE) ∧ (∀v7 v4. block_drop (SUC v4) (Word64 v7) = NONE) ∧
  (∀v9 v8 v4. block_drop (SUC v4) (Block v8 v9 []) = NONE) ∧
  (∀v9 v8 v4 v22. block_drop (SUC v4) (Block v8 v9 [v22]) = NONE) ∧
  (∀v9 v8 v4 v31 v30 v26 v22. block_drop (SUC v4) (Block v8 v9 (v22::v26::v30::v31)) = NONE) ∧
  (∀v4 v11. block_drop (SUC v4) (CodePtr v11) = NONE) ∧ ∀v4 v13 v12. block_drop (SUC v4) (RefPtr v12 v13) = NONE -/
def block_drop : Nat → v → Option v
  | 0, v => some v
  | Nat.succ n, v.Block ts tag [h, vl] => block_drop n vl
  | Nat.succ v4, v.Number v6 => none
  | Nat.succ v4, v.Word64 v7 => none
  | Nat.succ v4, v.Block v8 v9 [] => none
  | Nat.succ v4, v.Block v8 v9 [v22] => none
  | Nat.succ v4, v.Block v8 v9 (v22 :: v26 :: v30 :: v31) => none
  | Nat.succ v4, v.CodePtr v11 => none
  | Nat.succ v4, v.RefPtr v12 v13 => none

/- HOL4: (∀c m i offset.
     build_part_words c m (Int i) offset =
     if small_int (dimindex (:α)) i then SOME (Word (Smallnum i),[])
     else
       (let
          (sign,ws) = i2mw i
        in
          case encode_header c (w2n (b2w sign ≪ 2 ‖ 3w)) (LENGTH ws) of
            NONE => NONE
          | SOME hd => SOME (make_ptr c offset 0w (LENGTH ws),Word (n2w hd)::MAP Word ws))) ∧
  (∀c m t ns offset.
     build_part_words c m (Con t ns) offset =
     if NULL ns ∧ ¬is_exn_tag t then if t < dimword (:α) DIV 4 then SOME (Word (n2w (2 * t)),[]) else NONE
     else
       case encode_header c (4 * t) (LENGTH ns) of
         NONE => NONE
       | SOME hd => SOME (make_cons_ptr c offset t (LENGTH ns),Word (n2w hd)::MAP m ns)) ∧
  (∀c m w offset.
     build_part_words c m (W64 w) offset =
     (let
        ws = if dimindex (:α) < 64 then [(63 >< 32) w; (31 >< 0) w] else [(63 >< 0) w]
      in
        case encode_header c word64_tag (LENGTH ws) of
          NONE => NONE
        | SOME hd => SOME (make_ptr c offset 0w (LENGTH ws),Word (n2w hd)::MAP Word ws))) ∧
  ∀c m s offset.
    build_part_words c m (Str s) offset =
    (let
       bytes = MAP (n2w ∘ ORD) (explode s);
       n = LENGTH bytes;
       hd = make_byte_header c T n;
       ws = write_bytes bytes (REPLICATE (byte_len (dimindex (:α)) n) 0w) c.be
     in
       if byte_len (dimindex (:α)) n < 2 ** (dimindex (:α) − 4) ∧ byte_len (dimindex (:α)) n < 2 ** c.len_size then
         SOME (make_ptr c offset 0w (byte_len (dimindex (:α)) n),Word (n2w hd)::MAP Word ws)
       else NONE) -/
def build_part_words {α : Type} : config → (Nat → word_loc α) → const_part → word α → Option (word_loc α × List (word_loc α))
  | c, m, const_part.Int i, offset =>
    if small_int (dimindex α) i then some (Word (Smallnum i), [])
    else
      let (sign, ws) := (i2mw i : Prop × List (word α));
      match encode_header c (w2n (word_or (word_lsl (b2w sign) 2) (n2w 3) : word α)) (LENGTH ws) with
      | none => none
      | some hd => some (make_ptr c offset (n2w 0 : word α) (LENGTH ws), Word (n2w hd) :: MAP Word ws)
  | c, m, Con t ns, offset =>
    if NULL ns ∧ ¬is_exn_tag t then if t < dimword α / (4 : Nat) then some (Word (n2w ((2 : Nat) * t)), []) else none
    else
      match encode_header c ((4 : Nat) * t) (LENGTH ns) with
      | none => none
      | some hd => some (make_cons_ptr c offset t (LENGTH ns), Word (n2w hd) :: MAP m ns)
  | c, m, W64 w, offset =>
    let ws :=
      (if dimindex α < 64 then [word_extract 63 32 w, word_extract 31 0 w] else [word_extract 63 0 w] : List (word α));
    match encode_header c word64_tag (LENGTH ws) with
    | none => none
    | some hd => some (make_ptr c offset (n2w 0 : word α) (LENGTH ws), Word (n2w hd) :: MAP Word ws)
  | c, m, Str s, offset =>
    let bytes := (MAP (n2w ∘ ORD) (explode s) : List (word (Fin 8)));
    let n := LENGTH bytes;
    let hd := make_byte_header c True n;
    let ws :=
      (write_bytes bytes (REPLICATE (byte_len (dimindex α) n) (n2w 0)) (data_to_word.recordtype.config.seldef.be c) :
        List (word α));
    if
        byte_len (dimindex α) n < (2 : Nat) ^ (dimindex α - (4 : Nat)) ∧
          byte_len (dimindex α) n < (2 : Nat) ^ data_to_word.recordtype.config.seldef.len_size c then
      some (make_ptr c offset (n2w 0 : word α) (byte_len (dimindex α) n), Word (n2w hd) :: MAP Word ws)
    else none

/- HOL4: (∀c m i off. build_words c m i [] off = SOME (m (i − 1),[])) ∧
  ∀c m i x parts off.
    build_words c m i (x::parts) off =
    case build_part_words c m x off of
      NONE => NONE
    | SOME (w,xs) =>
      case build_words c m⦇i ↦ w⦈ (i + 1) parts (off + bytes_in_word * n2w (LENGTH xs)) of
        NONE => NONE
      | SOME (r,ys) => SOME (r,xs ++ ys) -/
def build_words {α : Type} : config → (Nat → word_loc α) → Nat → List const_part → word α → Option (word_loc α × List (word_loc α))
  | c, m, i, [], off => some (m (i - 1), [])
  | c, m, i, x :: parts, off =>
    match build_part_words c m x off with
    | none => none
    | some v1 =>
      match v1 with
      | (w, xs) =>
        match build_words c (UPDATE i w m) (i + 1) parts (word_add off (word_mul bytes_in_word (n2w (LENGTH xs)))) with
        | none => none
        | some v =>
          match v with
          | (r, ys) => some (r, APPEND xs ys)

/- HOL4: word_cond_add c a (F,x) = x ∧ word_cond_add c a (T,Word w) = Word (w + a ≪ (shift_length c − shift (dimindex (:α)))) ∧
  word_cond_add c a (T,Loc v7 v8) = Loc v7 v8 -/
def word_cond_add {α : Type} (c : config) (a : word α) : Prop × word_loc α → word_loc α
  | (b, .Word w) => if b then .Word (word_add w (word_lsl a (shift_length c - word_shift (dimindex α)))) else .Word w
  | (_, .Loc l1 l2) => .Loc l1 l2

/- HOL4: ∀c a b i. const_word c a (b,i) = word_cond_add c a (b,Word (i2w i)) -/
def const_word {α : Type} : config → word α → Prop × Int → word_loc α
  | c, a, (b, i) => word_cond_add c a (b, Word (i2w i))

/- HOL4: (good_loc code (Loc n m) ⇔ m = 0 ∧ n ∈ code) ∧ (good_loc v0 (Word v3) ⇔ T) -/
def good_loc {α : Type} : (Nat → Prop) → word_loc α → Prop
  | code, Loc n m => m = 0 ∧ IN n code
  | v0, Word v3 => True

/- HOL4: ∀dm m a. read_word dm m a = (theWord (m a),a ∈ dm ∧ isWord (m a)) -/
def read_word {α β : Type} (dm : β → Prop) (m : β → word_loc α) (a : β) : word α × Prop :=
  (theWord (m a), IN a dm ∧ isWord (m a))

/- HOL4: ∀m len dm a2 a1.
    word_xor_bytes a1 a2 len dm m =
    if len <₊ 2w ∨ ¬good_dimindex (:α) then
      if len = 0w then SOME m
      else
        (let
           (w1a,c1) = read_word dm m a1;
           (w2a,c2) = read_word dm m a2;
           a = w1a ⊕ w2a;
           m = m⦇a2 ↦ Word a⦈
         in
           if c1 ∧ c2 then SOME m else NONE)
    else
      (let
         (w1a,c1) = read_word dm m a1;
         (w2a,c2) = read_word dm m a2;
         (w1b,c3) = read_word dm m (a1 + bytes_in_word);
         (w2b,c4) = read_word dm m (a2 + bytes_in_word);
         a = w1a ⊕ w2a;
         b = w1b ⊕ w2b;
         m' = m⦇a2 + bytes_in_word ↦ Word b; a2 ↦ Word a⦈
       in
         if c1 ∧ c2 ∧ c3 ∧ c4 then word_xor_bytes (a1 + 2w * bytes_in_word) (a2 + 2w * bytes_in_word) (len − 2w) dm m'
         else NONE) -/
theorem word_xor_bytesAux_lt {α : Type} (n : word α) (k : Nat) (hk : 0 < k) (hd : k < 2 ^ dimindex α) (h : ¬word_lo n (n2w k)) :
    w2n (word_sub n (n2w k)) < w2n n := by
  have hn := n.isLt
  have h1 : (n2w k : word α).toNat = k := by simp [n2w, Nat.mod_eq_of_lt hd]
  have h2 : k ≤ n.toNat := by
    rcases Nat.lt_or_ge n.toNat k with h0 | h0
    · exact absurd (show word_lo n (n2w k) by simpa [word_lo, BitVec.lt_def, h1] using h0) h
    · exact h0
  show (n - n2w k).toNat < n.toNat
  rw [BitVec.toNat_sub, h1, show 2 ^ dimindex α - k + n.toNat = (n.toNat - k) + 2 ^ dimindex α by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
def word_xor_bytes {α : Type} : word α → word α → word α → (word α → Prop) → (word α → word_loc α) → Option (word α → word_loc α)
  | a1, a2, len, dm, m =>
    if word_lo len (n2w 2) ∨ ¬good_dimindex α then
      if len = n2w 0 then some m
      else
        let (w1a, c1) := read_word dm m a1;
        let (w2a, c2) := read_word dm m a2;
        let a := word_xor w1a w2a;
        let m := UPDATE a2 (Word a) m;
        if c1 ∧ c2 then some m else none
    else
      let (w1a, c1) := read_word dm m a1;
      let (w2a, c2) := read_word dm m a2;
      let (w1b, c3) := read_word dm m (word_add a1 bytes_in_word);
      let (w2b, c4) := read_word dm m (word_add a2 bytes_in_word);
      let a := word_xor w1a w2a;
      let b := word_xor w1b w2b;
      let m' := UPDATE (word_add a2 bytes_in_word) (Word b) (UPDATE a2 (Word a) m);
      if c1 ∧ c2 ∧ c3 ∧ c4 then
        word_xor_bytes (word_add a1 (word_mul (n2w 2) bytes_in_word)) (word_add a2 (word_mul (n2w 2) bytes_in_word))
          (word_sub len (n2w 2)) dm m'
      else none
  termination_by _ _ len => w2n len
  decreasing_by
    have h : ¬(word_lo len (n2w 2) ∨ ¬good_dimindex α) := by assumption
    have hg : good_dimindex α := Classical.byContradiction fun hg => h (Or.inr hg)
    refine word_xor_bytesAux_lt _ 2 (by omega) ?_ fun hl => h (Or.inl hl)
    rcases hg with hg | hg <;> rw [hg] <;> decide

/- HOL4: ∀vals. make_zeros vals = REPLICATE (LENGTH vals DIV (dimindex (:α) DIV 8) + 1) 0w -/
def make_zeros {α : Type} (vals : List (word (Fin 8))) : List (word α) :=
  REPLICATE (LENGTH vals / (dimindex α / 8) + 1) (n2w 0)

/- HOL4: (∀ys. xor_words [] ys = SOME ys) ∧ (∀v3 v2. xor_words (v2::v3) [] = NONE) ∧
  ∀ys y xs x. xor_words (x::xs) (y::ys) = case xor_words xs ys of NONE => NONE | SOME rest => SOME ((x ⊕ y)::rest) -/
def xor_words {α : Type} : List (word α) → List (word α) → Option (List (word α))
  | [], ys => some ys
  | v2 :: v3, [] => none
  | x :: xs, y :: ys =>
    match xor_words xs ys with
    | none => none
    | some rest => some (word_xor x y :: rest)

/- HOL4: ∀k blocks b actual model.
    byte_copy_memory_rel k blocks b actual model ⇔ ∀p. (∀j. j < 3 * blocks ⇒ p ≠ b + n2w (j * k)) ⇒ actual p = model p -/
def byte_copy_memory_rel {α β : Type} (k : Nat) (blocks : Nat) (b : word α) (actual : word α → β) (model : word α → β) : Prop :=
  ∀ (p : word α), (∀ (j : Nat), j < 3 * blocks → ¬p = word_add b (n2w (j * k))) → actual p = model p

/- HOL4: ∀x. dest_evaluated_thunk_rel (ThunkBlock Evaluated x) x -/
inductive dest_evaluated_thunk_rel : {α β : Type} → heap_element α (tag × List β) → heap_address α → Prop where
  | rule1 : ∀ (x : heap_address α), dest_evaluated_thunk_rel (ThunkBlock Evaluated x : heap_element α (tag × List β)) x

end data_to_word_memoryProof
