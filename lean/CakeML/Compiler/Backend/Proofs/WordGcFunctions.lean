import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordSimpProof

open Classical
noncomputable section
namespace word_gcFunctions
open HOL data_to_word wordSem gc_shared

/- HOL4: ptr_to_addr conf base (w:'a word) = base + ((w >>> (shift_length conf)) * bytes_in_word) -/
def ptr_to_addr {α : Type} (conf : data_to_word.config) (base w : HOL.word α) : HOL.word α :=
  base + (HOL.word_lsr w (data_to_word.shift_length conf) * HOL.bytes_in_word)

/- HOL4: update_addr conf fwd_ptr (old_addr:'a word) =
   ((fwd_ptr << (shift_length conf)) || ((small_shift_length conf - 1) -- 0) old_addr) -/
def update_addr {α : Type} (conf : data_to_word.config) (fwd_ptr old_addr : HOL.word α) : HOL.word α :=
  (HOL.word_lsl fwd_ptr (data_to_word.shift_length conf)) |||
    HOL.word_bits (data_to_word.small_shift_length conf - 1) 0 old_addr

private def memcpyFuel {α β γ : Type} (fuel : Nat) (w : HOL.word α) (a b : HOL.word β)
    (m : HOL.word β → γ) (dm : HOL.set (HOL.word β)) :
    HOL.word β × (HOL.word β → γ) × Prop :=
  if w = 0 then (b,m,True) else
  match fuel with
  | 0 => (b,m,False)
  | fuel + 1 =>
      let (b1,m1,c1) := memcpyFuel fuel (w - 1) (a + HOL.bytes_in_word) (b + HOL.bytes_in_word)
        (HOL.UPDATE b (m a) m) dm
      (b1,m1,c1 ∧ dm a ∧ dm b)

/- HOL4: memcpy w a b m dm =
    if w = 0w then (b,m,T) else
      let (b1,m1,c1) = memcpy (w-1w) (a + bytes_in_word) (b + bytes_in_word)
                      ((b =+ m a) m) dm in
        (b1,m1,c1 /\ a IN dm /\ b IN dm) -/
def memcpy {α β γ : Type} (w : HOL.word α) (a b : HOL.word β)
    (m : HOL.word β → γ) (dm : HOL.set (HOL.word β)) :=
  memcpyFuel (HOL.w2n w) w a b m dm

/- HOL4: decode_length conf (w:'a word) = w >>> (dimindex (:'a) - conf.len_size) -/
def decode_length {α : Type} (conf : data_to_word.config) (w : HOL.word α) : HOL.word α :=
  HOL.word_lsr w (HOL.dimindex α - conf.len_size)

/- HOL4:
  (word_gc_move conf (Loc l1 l2,i,pa,old,m,dm) = (Loc l1 l2,i,pa,m,(l2 = 0))) /\
  (word_gc_move conf (Word w,i,pa,old,m,dm) =
     if (w && 1w) = 0w then (Word w,i,pa,m,T) else
       let c = (ptr_to_addr conf old w IN dm) in
       let v = m (ptr_to_addr conf old w) in
         if is_fwd_ptr v then
           (Word (update_addr conf (theWord v >>> 2) w),i,pa,m,c)
         else
           let header_addr = ptr_to_addr conf old w in
           let c = (c /\ header_addr IN dm /\ isWord (m header_addr)) in
           let len = decode_length conf (theWord (m header_addr)) in
           let v = i + len + 1w in
           let (pa1,m1,c1) = memcpy (len+1w) header_addr pa m dm in
           let c = (c /\ header_addr IN dm /\ c1) in
           let m1 = (header_addr =+ Word (i << 2)) m1 in
             (Word (update_addr conf i w),v,pa1,m1,c)) -/
def word_gc_move {α : Type} (conf : data_to_word.config)
    (p : wordSem.word_loc α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :
    wordSem.word_loc α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  let (loc,i,pa,old,m,dm) := p
  match loc with
  | .Loc l1 l2 => (.Loc l1 l2,i,pa,m,l2 = 0)
  | .Word w =>
    if (w &&& HOL.n2w 1) = 0 then (.Word w,i,pa,m,True) else
    let addr := ptr_to_addr conf old w
    let c := dm addr
    let v := m addr
    if wordSem.is_fwd_ptr v then
      (.Word (update_addr conf (HOL.word_lsr (wordSem.theWord v) 2) w),i,pa,m,c)
    else
      let headerAddr := addr
      let c := c ∧ dm headerAddr ∧ wordSem.isWord (m headerAddr)
      let len := decode_length conf (wordSem.theWord (m headerAddr))
      let v := i + len + 1
      let (pa1,m1,c1) := memcpy (len + 1) headerAddr pa m dm
      let c := c ∧ dm headerAddr ∧ c1
      let m1 := HOL.UPDATE headerAddr (.Word (HOL.word_lsl i 2)) m1
      (.Word (update_addr conf i w),v,pa1,m1,c)

/- HOL4:
  (word_gen_gc_partial_move conf (Loc l1 l2,i,pa,old,m,dm,gs,rs) = (Loc l1 l2,i,pa,m,(l2 = 0))) /\
  (word_gen_gc_partial_move conf (Word w,i,pa,old,m,dm,gs,rs) =
   if (w && 1w) = 0w then (Word w,i,pa,m,T) else
     let header_addr = ptr_to_addr conf old w in
     let tmp = header_addr - old in
       if tmp <+ gs ∨ rs <=+ tmp then
         (Word w, i, pa, m, T)
       else
         let c = (ptr_to_addr conf old w IN dm) in
         let v = m (ptr_to_addr conf old w) in
           if is_fwd_ptr v then
             (Word (update_addr conf (theWord v >>> 2) w),i,pa,m,c)
           else
             let c = (c /\ header_addr IN dm /\ isWord (m header_addr)) in
             let len = decode_length conf (theWord (m header_addr)) in
             let v = i + len + 1w in
             let (pa1,m1,c1) = memcpy (len+1w) header_addr pa m dm in
             let c = (c /\ header_addr IN dm /\ c1) in
             let m1 = (header_addr =+ Word (i << 2)) m1 in
               (Word (update_addr conf i w),v,pa1,m1,c)) -/
def word_gen_gc_partial_move {α : Type} (conf : data_to_word.config)
    (p : wordSem.word_loc α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × HOL.word α × HOL.word α) :
    wordSem.word_loc α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  let (loc,i,pa,old,m,dm,gs,rs) := p
  match loc with
  | .Loc l1 l2 => (.Loc l1 l2,i,pa,m,l2 = 0)
  | .Word w =>
    if (w &&& HOL.n2w 1) = 0 then (.Word w,i,pa,m,True) else
    let headerAddr := ptr_to_addr conf old w
    let tmp := headerAddr - old
    if HOL.word_lo tmp gs ∨ HOL.word_ls rs tmp then (.Word w,i,pa,m,True) else
      let c := dm headerAddr
      let v := m headerAddr
      if wordSem.is_fwd_ptr v then
        (.Word (update_addr conf (HOL.word_lsr (wordSem.theWord v) 2) w),i,pa,m,c)
      else
        let c := c ∧ dm headerAddr ∧ wordSem.isWord (m headerAddr)
        let len := decode_length conf (wordSem.theWord (m headerAddr))
        let v := i + len + 1
        let (pa1,m1,c1) := memcpy (len + 1) headerAddr pa m dm
        let c := c ∧ dm headerAddr ∧ c1
        let m1 := HOL.UPDATE headerAddr (.Word (HOL.word_lsl i 2)) m1
        (.Word (update_addr conf i w),v,pa1,m1,c)

/- HOL4:
  (word_gc_move_roots conf ([],i,pa,old,m,dm) = ([],i,pa,m,T)) /\
  (word_gc_move_roots conf (w::ws,i,pa,old,m,dm) =
     let (w1,i1,pa1,m1,c1) = word_gc_move conf (w,i,pa,old,m,dm) in
     let (ws2,i2,pa2,m2,c2) = word_gc_move_roots conf (ws,i1,pa1,old,m1,dm) in
       (w1::ws2,i2,pa2,m2,c1 /\ c2)) -/
def word_gc_move_roots {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (roots,i,pa,old,m,dm) := p
  let rec go : List (wordSem.word_loc α) → HOL.word α → HOL.word α →
      (HOL.word α → wordSem.word_loc α) → List (wordSem.word_loc α) × HOL.word α × HOL.word α ×
        (HOL.word α → wordSem.word_loc α) × Prop
    | [], i, pa, m => ([],i,pa,m,True)
    | w :: ws, i, pa, m =>
      let (w1,i1,pa1,m1,c1) := word_gc_move conf (w,i,pa,old,m,dm)
      let (ws2,i2,pa2,m2,c2) := go ws i1 pa1 m1
      (w1 :: ws2,i2,pa2,m2,c1 ∧ c2)
  go roots i pa m

private def wordGcMoveListFuel {α : Type} (conf : data_to_word.config) (fuel : Nat)
    (a l i pa old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) : HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  if l = 0 then (a,i,pa,m,True) else
  match fuel with
  | 0 => (a,i,pa,m,False)
  | fuel + 1 =>
    let w := m a
    let (w1,i1,pa1,m1,c1) := word_gc_move conf (w,i,pa,old,m,dm)
    let m1 := HOL.UPDATE a w1 m1
    let (a2,i2,pa2,m2,c2) := wordGcMoveListFuel conf fuel (a + HOL.bytes_in_word) (l - 1) i1 pa1 old m1 dm
    (a2,i2,pa2,m2,dm a ∧ c1 ∧ c2)

/- HOL4: word_gc_move_list conf (a:'a word,l:'a word,i,pa:'a word,old,m,dm) =
   if l = 0w then (a,i,pa,m,T) else
     let w = (m a):'a word_loc in
     let (w1,i1,pa1,m1,c1) = word_gc_move conf (w,i,pa,old,m,dm) in
     let m1 = (a =+ w1) m1 in
     let (a2,i2,pa2,m2,c2) = word_gc_move_list conf (a+bytes_in_word,l-1w,i1,pa1,old,m1,dm) in
       (a2,i2,pa2,m2,a IN dm /\ c1 /\ c2) -/
def word_gc_move_list {α : Type} (conf : data_to_word.config)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (a,l,i,pa,old,m,dm) := p
  wordGcMoveListFuel conf (HOL.w2n l) a l i pa old m dm

/- HOL4:
  (word_gen_gc_partial_move_roots conf ([],i,pa,old,m,dm,gs,rs) = ([],i,pa,m,T)) /\
  (word_gen_gc_partial_move_roots conf (w::ws,i,pa,old,m,dm,gs,rs) =
     let (w1,i1,pa1,m1,c1) = word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs) in
     let (ws2,i2,pa2,m2,c2) = word_gen_gc_partial_move_roots conf (ws,i1,pa1,old,m1,dm,gs,rs) in
       (w1::ws2,i2,pa2,m2,c1 /\ c2)) -/
def word_gen_gc_partial_move_roots {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × HOL.word α × HOL.word α) :=
  let (roots,i,pa,old,m,dm,gs,rs) := p
  let rec go : List (wordSem.word_loc α) → HOL.word α → HOL.word α →
      (HOL.word α → wordSem.word_loc α) → List (wordSem.word_loc α) × HOL.word α × HOL.word α ×
        (HOL.word α → wordSem.word_loc α) × Prop
    | [], i, pa, m => ([],i,pa,m,True)
    | w :: ws, i, pa, m =>
      let (w1,i1,pa1,m1,c1) := word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs)
      let (ws2,i2,pa2,m2,c2) := go ws i1 pa1 m1
      (w1 :: ws2,i2,pa2,m2,c1 ∧ c2)
  go roots i pa m

private def wordGenGcPartialMoveListFuel {α : Type} (conf : data_to_word.config) (fuel : Nat)
    (a l i pa old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) (gs rs : HOL.word α) :
    HOL.word α × HOL.word α × HOL.word α × (HOL.word α → wordSem.word_loc α) × Prop :=
  if l = 0 then (a,i,pa,m,True) else
  match fuel with
  | 0 => (a,i,pa,m,False)
  | fuel + 1 =>
    let w := m a
    let (w1,i1,pa1,m1,c1) := word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs)
    let m1 := HOL.UPDATE a w1 m1
    let (a2,i2,pa2,m2,c2) := wordGenGcPartialMoveListFuel conf fuel
      (a + HOL.bytes_in_word) (l - 1) i1 pa1 old m1 dm gs rs
    (a2,i2,pa2,m2,dm a ∧ c1 ∧ c2)

/- HOL4: word_gen_gc_partial_move_list conf (a:'a word,l:'a word,i,pa:'a word,old,m,dm,gs,rs) =
   if l = 0w then (a,i,pa,m,T) else
     let w = (m a):'a word_loc in
     let (w1,i1,pa1,m1,c1) = word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs) in
     let m1 = (a =+ w1) m1 in
     let (a2,i2,pa2,m2,c2) = word_gen_gc_partial_move_list conf (a+bytes_in_word,l-1w,i1,pa1,old,m1,dm,gs,rs) in
       (a2,i2,pa2,m2,a IN dm /\ c1 /\ c2) -/
def word_gen_gc_partial_move_list {α : Type} (conf : data_to_word.config)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × HOL.word α × HOL.word α) :=
  let (a,l,i,pa,old,m,dm,gs,rs) := p
  wordGenGcPartialMoveListFuel conf (HOL.w2n l) a l i pa old m dm gs rs

private def wordGcMoveLoopFuel {α : Type} (fuel : Nat) (k : Nat) (conf : data_to_word.config)
    (pb i pa old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) (c : Prop) :
    HOL.word α × HOL.word α × (HOL.word α → wordSem.word_loc α) × Prop :=
  if pb = pa then (i,pa,m,c) else
  if k = 0 then (i,pa,m,False) else
  match fuel with
  | 0 => (i,pa,m,False)
  | fuel + 1 =>
    let w := m pb
    let c' := c ∧ dm pb ∧ wordSem.isWord w
    let len := decode_length conf (wordSem.theWord w)
    if word_bit 2 (wordSem.theWord w) then
      wordGcMoveLoopFuel fuel (k-1) conf (pb + (len + 1) * HOL.bytes_in_word) i pa old m dm c'
    else
      let pb' := pb + HOL.bytes_in_word
      let (pb2,i1,pa1,m1,c1) := word_gc_move_list conf
        (pb',len,i,pa,old,m,dm)
      let (i2,pa2,m2,c2) := wordGcMoveLoopFuel fuel (k-1) conf pb2 i1 pa1 old m1 dm (c' ∧ c1)
      (i2,pa2,m2,c2)

/- HOL4: word_gc_move_loop k conf (pb,i,pa,old,m,dm,c) =
    if pb = pa then (i,pa,m,c) else
    if k = 0 then (i,pa,m,F) else
      let w = m pb in
      let c = (c /\ pb IN dm /\ isWord w) in
      let len = decode_length conf (theWord w) in
        if word_bit 2 (theWord w) then
          let pb = pb + (len + 1w) * bytes_in_word in
            word_gc_move_loop (k-1n) conf (pb,i,pa,old,m,dm,c)
        else
          let pb = pb + bytes_in_word in
          let (pb,i1,pa1,m1,c1) = word_gc_move_list conf (pb,len,i,pa,old,m,dm) in
            word_gc_move_loop (k-1n) conf (pb,i1,pa1,old,m1,dm,c /\ c1) -/
def word_gc_move_loop {α : Type} (k : Nat) (conf : data_to_word.config)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × Prop) :=
  let (pb,i,pa,old,m,dm,c) := p
  wordGcMoveLoopFuel k k conf pb i pa old m dm c

/- HOL4: word_full_gc conf (all_roots,new,old:'a word,m,dm) =
    let (rs,i1,pa1,m1,c1) = word_gc_move_roots conf (all_roots,0w,new,old,m,dm) in
    let (i1,pa1,m1,c2) =
          word_gc_move_loop (dimword(:'a)) conf (new,i1,pa1,old,m1,dm,c1)
    in (rs,i1,pa1,m1,c2) -/
def word_full_gc {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (all_roots,new,old,m,dm) := p
  let (rs,i1,pa1,m1,c1) := word_gc_move_roots conf (all_roots,0,new,old,m,dm)
  let (i2,pa2,m2,c2) := word_gc_move_loop (HOL.dimword α) conf (new,i1,pa1,old,m1,dm,c1)
  (rs,i2,pa2,m2,c2)

/- HOL4: word_gc_fun_assum (conf:data_to_word$config) (s:store_name |-> 'a word_loc) <=>
    {Globals; CurrHeap; OtherHeap; HeapLength;
     TriggerGC; GenStart; EndOfHeap} SUBSET FDOM s /\
    isWord (s ' OtherHeap) /\
    isWord (s ' CurrHeap) /\
    isWord (s ' TriggerGC) /\
    isWord (s ' HeapLength) /\
    isWord (s ' GenStart) /\
    isWord (s ' EndOfHeap) /\
    isWord (s ' Globals) /\
    good_dimindex (:'a) /\
    conf.len_size <> 0 /\
    conf.len_size + 2 < dimindex (:'a) /\
    shift_length conf < dimindex (:'a) -/
def word_gc_fun_assum {α : Type} (conf : data_to_word.config)
    (s : HOL.fmap stackLang.store_name (wordSem.word_loc α)) : Prop :=
  HOL.SUBSET
      (fun x => x = stackLang.Globals ∨ x = stackLang.CurrHeap ∨ x = stackLang.OtherHeap ∨
        x = stackLang.HeapLength ∨ x = stackLang.TriggerGC ∨ x = stackLang.GenStart ∨
        x = stackLang.EndOfHeap) (HOL.FDOM s) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.OtherHeap) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.CurrHeap) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.TriggerGC) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.HeapLength) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.GenStart) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.EndOfHeap) ∧
    wordSem.isWord (HOL.FAPPLY s stackLang.Globals) ∧
    misc.good_dimindex α ∧ conf.len_size ≠ 0 ∧
    conf.len_size + 2 < HOL.dimindex α ∧ data_to_word.shift_length conf < HOL.dimindex α

/- HOL4: word_gen_gc_can_do_partial gen_sizes (s:store_name |-> 'a word_loc) <=>
    gen_sizes <> [] /\
    let allo = theWord (s ' AllocSize) in
    let trig = theWord (s ' TriggerGC) in
    let endh = theWord (s ' EndOfHeap) in
      allo <=+ endh - trig -/
def word_gen_gc_can_do_partial {α β : Type} (gen_sizes : List β)
    (s : HOL.fmap stackLang.store_name (wordSem.word_loc α)) : Prop :=
  gen_sizes ≠ [] ∧
    let allo := wordSem.theWord (HOL.FAPPLY s stackLang.AllocSize)
    let trig := wordSem.theWord (HOL.FAPPLY s stackLang.TriggerGC)
    let endh := wordSem.theWord (HOL.FAPPLY s stackLang.EndOfHeap)
    HOL.word_ls allo (endh - trig)

/- HOL4:
  (word_gen_size [] = -bytes_in_word:'a word) /\
  (word_gen_size (x::xs) =
     if dimindex (:'a) DIV 8 * x < dimword (:'a)
     then bytes_in_word * n2w x
     else -bytes_in_word:'a word) -/
def word_gen_size {α : Type} : List Nat → HOL.word α
  | [] => -HOL.bytes_in_word
  | x :: _ => if HOL.dimindex α / 8 * x < HOL.dimword α
      then HOL.bytes_in_word * HOL.n2w x else -HOL.bytes_in_word

/- HOL4: new_trig (heap_space:'a word) (alloc_pref:'a word) gs =
    let a = w2n alloc_pref in
    let g = w2n ((word_gen_size gs):'a word) in
    let h = w2n heap_space in
      if a <= g then n2w (MIN h g) else
      if h < a then n2w h else
      if byte_aligned alloc_pref then alloc_pref else n2w h -/
def new_trig {α : Type} (heap_space alloc_pref : HOL.word α) (gs : List Nat) : HOL.word α :=
  let a := HOL.w2n alloc_pref
  let g := HOL.w2n (word_gen_size gs : HOL.word α)
  let h := HOL.w2n heap_space
  if a ≤ g then HOL.n2w (min h g) else
  if h < a then HOL.n2w h else
  if HOL.byte_aligned alloc_pref then alloc_pref else HOL.n2w h

/- HOL4:
  (refs_to_addresses [] = []) /\
  (refs_to_addresses (DataElement ptrs _ _::refs) =
    ptrs ++ refs_to_addresses refs) /\
  (refs_to_addresses (_::refs) = refs_to_addresses refs) -/
def refs_to_addresses {α β : Type} : List (gc_shared.heap_element α β) → List (gc_shared.heap_address α)
  | [] => []
  | .DataElement ptrs _ _ :: refs => ptrs ++ refs_to_addresses refs
  | _ :: refs => refs_to_addresses refs

private def wordGenGcPartialMoveRefListFuel {α : Type} (fuel k : Nat) (conf : data_to_word.config)
    (pb i pa old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) (c : Prop) (gs rs re : HOL.word α) :
    HOL.word α × HOL.word α × (HOL.word α → wordSem.word_loc α) × Prop :=
  if pb = re then (i,pa,m,c) else
  if k = 0 then (i,pa,m,False) else
  match fuel with
  | 0 => (i,pa,m,False)
  | fuel + 1 =>
    let w := m pb
    let c' := c ∧ dm pb ∧ wordSem.isWord w
    let len := decode_length conf (wordSem.theWord w)
    let (pb',i1,pa1,m1,c1) := word_gen_gc_partial_move_list conf
      (pb + HOL.bytes_in_word,len,i,pa,old,m,dm,gs,rs)
    wordGenGcPartialMoveRefListFuel fuel (k-1) conf pb' i1 pa1 old m1 dm (c' ∧ c1) gs rs re

/- HOL4: word_gen_gc_partial_move_ref_list k conf (pb,i,pa,old,m,dm,c,gs,rs,re) =
    if pb = re then (i,pa,m,c) else
    if k = 0 then (i,pa,m,F) else
      let w = m pb in
      let c = (c /\ pb IN dm /\ isWord w) in
      let len = decode_length conf (theWord w) in
      let pb = pb + bytes_in_word in
      let (pb,i1,pa1,m1,c1) = word_gen_gc_partial_move_list conf (pb,len,i,pa,old,m,dm,gs,rs) in
        word_gen_gc_partial_move_ref_list (k-1n) conf (pb,i1,pa1,old,m1,dm,c /\ c1,gs,rs,re) -/
def word_gen_gc_partial_move_ref_list {α : Type} (k : Nat) (conf : data_to_word.config)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × Prop ×
      HOL.word α × HOL.word α × HOL.word α) :=
  let (pb,i,pa,old,m,dm,c,gs,rs,re) := p
  wordGenGcPartialMoveRefListFuel k k conf pb i pa old m dm c gs rs re

/- HOL4: word_gen_gc_partial_move_data conf k
   (h2a:'a word,i,pa:'a word,old,m,dm,gs,rs) =
    if h2a = pa then (i,pa,m,T) else
    if k = 0n then (i,pa,m,F) else
      let c = (h2a IN dm) in
      let v = m h2a in
      let c = (c /\ isWord v) in
      let l = decode_length conf (theWord v) in
        if word_bit 2 (theWord v) then
          let h2a = h2a + (l + 1w) * bytes_in_word in
          let (i,pa,m,c2) = word_gen_gc_partial_move_data conf (k-1)
                        (h2a,i,pa,old,m,dm,gs,rs) in
            (i,pa,m,c /\ c2)
        else
          let (h2a,i,pa,m,c1) = word_gen_gc_partial_move_list conf
                        (h2a+bytes_in_word,l,i,pa,old,m,dm,gs,rs) in
          let (i,pa,m,c2) = word_gen_gc_partial_move_data conf (k-1)
                        (h2a,i,pa,old,m,dm,gs,rs) in
            (i,pa,m,c /\ c1 /\ c2) -/
def word_gen_gc_partial_move_data {α : Type} (conf : data_to_word.config) : Nat →
    (HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × HOL.word α × HOL.word α) →
    HOL.word α × HOL.word α × (HOL.word α → wordSem.word_loc α) × Prop
  | 0, p =>
      let (h2a,i,pa,old,m,dm,gs,rs) := p
      if h2a = pa then (i,pa,m,True) else (i,pa,m,False)
  | k + 1, p =>
      let (h2a,i,pa,old,m,dm,gs,rs) := p
      if h2a = pa then (i,pa,m,True) else
      let c := dm h2a ∧ wordSem.isWord (m h2a)
      let l := decode_length conf (wordSem.theWord (m h2a))
      if word_bit 2 (wordSem.theWord (m h2a)) then
        let h2a' := h2a + (l + 1) * HOL.bytes_in_word
        let (i',pa',m',c2) := word_gen_gc_partial_move_data conf k
          (h2a',i,pa,old,m,dm,gs,rs)
        (i',pa',m',c ∧ c2)
      else
        let (h2a',i',pa',m',c1) := word_gen_gc_partial_move_list conf
          (h2a + HOL.bytes_in_word,l,i,pa,old,m,dm,gs,rs)
        let (i'',pa'',m'',c2) := word_gen_gc_partial_move_data conf k
          (h2a',i',pa',old,m',dm,gs,rs)
        (i'',pa'',m'',c ∧ c1 ∧ c2)

/- HOL4: word_gen_gc_partial conf (roots,(curr:'a word),new,len,m,dm,gs,rs) =
    let refs_end = curr + len in
    let gen_start = gs ⋙ shift (dimindex (:α)) in
    let (roots,i,pa,m,c1) = word_gen_gc_partial_move_roots conf
                    (roots,gen_start,new,curr,m,dm,gs,rs) in
    let (i,pa,m,c2) = word_gen_gc_partial_move_ref_list (dimword (:'a)) conf
                                 (curr+rs,i,pa,curr,m,dm,c1,gs,rs,refs_end) in
    let (i,pa,m,c3) = word_gen_gc_partial_move_data conf (dimword (:'a))
                                 (new,i,pa,curr,m,dm,gs,rs) in
      (roots,i,pa,m,c2 /\ c3) -/
def word_gen_gc_partial {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × HOL.word α × HOL.word α) :=
  let (roots,curr,new,len,m,dm,gs,rs) := p
  let refs_end := curr + len
  let gen_start := HOL.word_lsr gs (backend_common.word_shift (HOL.dimindex α))
  let (roots',i,pa,m',c1) := word_gen_gc_partial_move_roots conf
    (roots,gen_start,new,curr,m,dm,gs,rs)
  let (i,pa,m',c2) := word_gen_gc_partial_move_ref_list (HOL.dimword α) conf
    (curr + rs,i,pa,curr,m',dm,c1,gs,rs,refs_end)
  let (i,pa,m',c3) := word_gen_gc_partial_move_data conf (HOL.dimword α)
    (new,i,pa,curr,m',dm,gs,rs)
  (roots',i,pa,m',c2 ∧ c3)

/- HOL4: word_gen_gc_partial_full conf (roots,(curr:'a word),new,len,m,dm,gs,rs) =
    let (roots,i,pa,m,c1) = word_gen_gc_partial conf (roots,curr,new,len,m,dm,gs,rs) in
    let cpy_length = (pa - new) >>> shift (dimindex (:'a)) in
    let (b1,m,c2) = memcpy cpy_length new (curr + gs) m dm in
     (roots,i,b1,m,c1 /\ c2) -/
def word_gen_gc_partial_full {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α) × HOL.word α × HOL.word α) :=
  let (roots,curr,new,len,m,dm,gs,rs) := p
  let (roots',i,pa,m',c1) := word_gen_gc_partial conf (roots,curr,new,len,m,dm,gs,rs)
  let cpy_length := HOL.word_lsr (pa - new) (backend_common.word_shift (HOL.dimindex α))
  let (b1,m'',c2) := memcpy cpy_length new (curr + gs) m' dm
  (roots',i,b1,m'',c1 ∧ c2)

/- HOL4: is_ref_header (v:'a word) <=> ((v && 0b1100w) = 0b01000w) -/
def is_ref_header {α : Type} (v : HOL.word α) : Prop :=
  (v &&& HOL.n2w 12) = HOL.n2w 8

/- HOL4:
  (word_gen_gc_move conf (Loc l1 l2,i,pa,ib,pb,old,m,dm) =
     (Loc l1 l2,i,pa,ib,pb,m,(l2 = 0))) /\
  (word_gen_gc_move conf (Word w,i,pa,ib,pb,old,m,dm) =
     if (1w && w) = 0w then (Word w,i,pa,ib,pb,m,T) else
       let c = (ptr_to_addr conf old w IN dm) in
       let v = m (ptr_to_addr conf old w) in
       let c = (c /\ isWord v) in
         if is_fwd_ptr v then
           (Word (update_addr conf (theWord v >>> 2) w),i,pa,ib,pb,m,c)
         else
           let header_addr = ptr_to_addr conf old w in
           let c = (c /\ header_addr IN dm /\ isWord (m header_addr)) in
           let len = decode_length conf (theWord (m header_addr)) in
             if is_ref_header (theWord v) then
               let v = ib - (len + 1w) in
               let pb1 = pb - (len + 1w) * bytes_in_word in
               let (_,m1,c1) = memcpy (len+1w) header_addr pb1 m dm in
               let c = (c /\ header_addr IN dm /\ c1) in
               let m1 = (header_addr =+ Word (v << 2)) m1 in
                 (Word (update_addr conf v w),i,pa,v,pb1,m1,c)
             else
              let v = i + len + 1w in
              let (pa1,m1,c1) = memcpy (len+1w) header_addr pa m dm in
              let c = (c /\ header_addr IN dm /\ c1) in
              let m1 = (header_addr =+ Word (i << 2)) m1 in
                (Word (update_addr conf i w),v,pa1,ib,pb,m1,c)) -/
def word_gen_gc_move {α : Type} (conf : data_to_word.config)
    (p : wordSem.word_loc α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      HOL.word α × (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :
    wordSem.word_loc α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  let (loc,i,pa,ib,pb,old,m,dm) := p
  match loc with
  | .Loc l1 l2 => (.Loc l1 l2,i,pa,ib,pb,m,l2 = 0)
  | .Word w =>
    if (HOL.n2w 1 &&& w) = 0 then (.Word w,i,pa,ib,pb,m,True) else
    let headerAddr := ptr_to_addr conf old w
    let c := dm headerAddr
    let v := m headerAddr
    let c := c ∧ wordSem.isWord v
    if wordSem.is_fwd_ptr v then
      (.Word (update_addr conf (HOL.word_lsr (wordSem.theWord v) 2) w),i,pa,ib,pb,m,c)
    else
      let c := c ∧ dm headerAddr ∧ wordSem.isWord (m headerAddr)
      let len := decode_length conf (wordSem.theWord (m headerAddr))
      if is_ref_header (wordSem.theWord v) then
        let v' := ib - (len + 1)
        let pb1 := pb - (len + 1) * HOL.bytes_in_word
        let (_,m1,c1) := memcpy (len + 1) headerAddr pb1 m dm
        let c' := c ∧ dm headerAddr ∧ c1
        let m1 := HOL.UPDATE headerAddr (.Word (HOL.word_lsl v' 2)) m1
        (.Word (update_addr conf v' w),i,pa,v',pb1,m1,c')
      else
        let v' := i + len + 1
        let (pa1,m1,c1) := memcpy (len + 1) headerAddr pa m dm
        let c' := c ∧ dm headerAddr ∧ c1
        let m1 := HOL.UPDATE headerAddr (.Word (HOL.word_lsl i 2)) m1
        (.Word (update_addr conf i w),v',pa1,ib,pb,m1,c')

/- HOL4:
  (word_gen_gc_move_roots conf ([],i,pa,ib,pb,old,m,dm) = ([],i,pa,ib,pb,m,T)) /\
  (word_gen_gc_move_roots conf (w::ws,i,pa,ib,pb,old,m,dm) =
     let (w1,i1,pa1,ib,pb,m1,c1) = word_gen_gc_move conf (w,i,pa,ib,pb,old,m,dm) in
     let (ws2,i2,pa2,ib,pb,m2,c2) = word_gen_gc_move_roots conf (ws,i1,pa1,ib,pb,old,m1,dm) in
       (w1::ws2,i2,pa2,ib,pb,m2,c1 /\ c2)) -/
def word_gen_gc_move_roots {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      HOL.word α × (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (roots,i,pa,ib,pb,old,m,dm) := p
  let rec go : List (wordSem.word_loc α) → HOL.word α → HOL.word α → HOL.word α → HOL.word α →
      (HOL.word α → wordSem.word_loc α) → List (wordSem.word_loc α) × HOL.word α × HOL.word α ×
        HOL.word α × HOL.word α × (HOL.word α → wordSem.word_loc α) × Prop
    | [], i, pa, ib, pb, m => ([],i,pa,ib,pb,m,True)
    | w :: ws, i, pa, ib, pb, m =>
      let (w1,i1,pa1,ib1,pb1,m1,c1) := word_gen_gc_move conf (w,i,pa,ib,pb,old,m,dm)
      let (ws2,i2,pa2,ib2,pb2,m2,c2) := go ws i1 pa1 ib1 pb1 m1
      (w1 :: ws2,i2,pa2,ib2,pb2,m2,c1 ∧ c2)
  go roots i pa ib pb m

private def wordGenGcMoveListFuel {α : Type} (conf : data_to_word.config) (fuel : Nat)
    (a l i pa : HOL.word α) (ib pb old : HOL.word α)
    (m : HOL.word α → wordSem.word_loc α) (dm : HOL.set (HOL.word α)) :
    HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  if l = 0 then (a,i,pa,ib,pb,m,True) else
  match fuel with
  | 0 => (a,i,pa,ib,pb,m,False)
  | fuel + 1 =>
    let w := m a
    let (w1,i1,pa1,ib1,pb1,m1,c1) := word_gen_gc_move conf (w,i,pa,ib,pb,old,m,dm)
    let m1 := HOL.UPDATE a w1 m1
    let (a2,i2,pa2,ib2,pb2,m2,c2) := wordGenGcMoveListFuel conf fuel
      (a + HOL.bytes_in_word) (l - 1) i1 pa1 ib1 pb1 old m1 dm
    (a2,i2,pa2,ib2,pb2,m2,dm a ∧ c1 ∧ c2)

/- HOL4: word_gen_gc_move_list conf (a:'a word,l:'a word,i,pa:'a word,ib,pb,old,m,dm) =
   if l = 0w then (a,i,pa,ib,pb,m,T) else
     let w = (m a):'a word_loc in
     let (w1,i1,pa1,ib,pb,m1,c1) = word_gen_gc_move conf (w,i,pa,ib,pb,old,m,dm) in
     let m1 = (a =+ w1) m1 in
     let (a2,i2,pa2,ib,pb,m2,c2) = word_gen_gc_move_list conf (a+bytes_in_word,l-1w,i1,pa1,ib,pb,old,m1,dm) in
       (a2,i2,pa2,ib,pb,m2,a IN dm /\ c1 /\ c2) -/
def word_gen_gc_move_list {α : Type} (conf : data_to_word.config)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (a,l,i,pa,ib,pb,old,m,dm) := p
  wordGenGcMoveListFuel conf (HOL.w2n l) a l i pa ib pb old m dm

private def wordGenGcMoveRefsFuel {α : Type} (fuel k : Nat) (conf : data_to_word.config)
    (r2a r1a i pa ib pb old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) :
    HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  if r2a = r1a then (r2a,i,pa,ib,pb,m,True) else
  if k = 0 then (r2a,i,pa,ib,pb,m,False) else
  match fuel with
  | 0 => (r2a,i,pa,ib,pb,m,False)
  | fuel + 1 =>
    let c := dm r2a ∧ wordSem.isWord (m r2a)
    let l := decode_length conf (wordSem.theWord (m r2a))
    let (r2a',i1,pa1,ib1,pb1,m1,c1) := word_gen_gc_move_list conf
      (r2a + HOL.bytes_in_word,l,i,pa,ib,pb,old,m,dm)
    let (r2a'',i2,pa2,ib2,pb2,m2,c2) := wordGenGcMoveRefsFuel fuel (k-1) conf
      r2a' r1a i1 pa1 ib1 pb1 old m1 dm
    (r2a'',i2,pa2,ib2,pb2,m2,c ∧ c1 ∧ c2)

private def wordGenGcMoveDataFuel {α : Type} (fuel k : Nat) (conf : data_to_word.config)
    (h2a i pa ib pb old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) :
    HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  if h2a = pa then (i,pa,ib,pb,m,True) else
  if k = 0 then (i,pa,ib,pb,m,False) else
  match fuel with
  | 0 => (i,pa,ib,pb,m,False)
  | fuel + 1 =>
    let c := dm h2a ∧ wordSem.isWord (m h2a)
    let l := decode_length conf (wordSem.theWord (m h2a))
    if word_bit 2 (wordSem.theWord (m h2a)) then
      let h2a' := h2a + (l + 1) * HOL.bytes_in_word
      let (i1,pa1,ib1,pb1,m1,c1) := wordGenGcMoveDataFuel fuel (k-1) conf
        h2a' i pa ib pb old m dm
      (i1,pa1,ib1,pb1,m1,c ∧ c1)
    else
      let (h2a',i1,pa1,ib1,pb1,m1,c1) := word_gen_gc_move_list conf
        (h2a + HOL.bytes_in_word,l,i,pa,ib,pb,old,m,dm)
      let (i2,pa2,ib2,pb2,m2,c2) := wordGenGcMoveDataFuel fuel (k-1) conf
        h2a' i1 pa1 ib1 pb1 old m1 dm
      (i2,pa2,ib2,pb2,m2,c ∧ c1 ∧ c2)

/- HOL4: word_gen_gc_move_data conf k
   (h2a:'a word,i,pa:'a word,ib,pb,old,m,dm) =
    if h2a = pa then (i,pa,ib,pb,m,T) else
    if k = 0n then (i,pa,ib,pb,m,F) else
      let c = (h2a IN dm) in
      let v = m h2a in
      let c = (c /\ isWord v) in
      let l = decode_length conf (theWord v) in
        if word_bit 2 (theWord v) then
          let h2a = h2a + (l + 1w) * bytes_in_word in
          let (i,pa,ib,pb,m,c2) = word_gen_gc_move_data conf (k-1)
                        (h2a,i,pa,ib,pb,old,m,dm) in
            (i,pa,ib,pb,m,c /\ c2)
        else
          let (h2a,i,pa,ib,pb,m,c1) = word_gen_gc_move_list conf
                        (h2a+bytes_in_word,l,i,pa,ib,pb,old,m,dm) in
          let (i,pa,ib,pb,m,c2) = word_gen_gc_move_data conf (k-1)
                        (h2a,i,pa,ib,pb,old,m,dm) in
            (i,pa,ib,pb,m,c /\ c1 /\ c2) -/
def word_gen_gc_move_data {α : Type} (conf : data_to_word.config) (k : Nat)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (h2a,i,pa,ib,pb,old,m,dm) := p
  wordGenGcMoveDataFuel k k conf h2a i pa ib pb old m dm

/- HOL4: word_gen_gc_move_refs conf k
   (r2a:'a word,r1a:'a word,i,pa:'a word,ib,pb,old,m:'a word -> 'a word_loc,dm) =
    if r2a = r1a then (r2a,i,pa,ib,pb,m,T) else
    if k = 0n then (r2a,i,pa,ib,pb,m,F) else
      let c = (r2a IN dm) in
      let v = m r2a in
      let c = (c /\ isWord v) in
      let l = decode_length conf (theWord v) in
      let (r2a,i,pa,ib,pb,m,c1) = word_gen_gc_move_list conf
                                    (r2a+bytes_in_word,l,i,pa,ib,pb,old,m,dm) in
      let (r2a,i,pa,ib,pb,m,c2) = word_gen_gc_move_refs conf (k-1)
                                    (r2a,r1a,i,pa,ib,pb,old,m,dm) in
        (r2a,i,pa,ib,pb,m,c /\ c1 /\ c2) -/
def word_gen_gc_move_refs {α : Type} (conf : data_to_word.config) (k : Nat)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (r2a,r1a,i,pa,ib,pb,old,m,dm) := p
  wordGenGcMoveRefsFuel k k conf r2a r1a i pa ib pb old m dm

private def wordGenGcMoveLoopFuel {α : Type} (fuel k : Nat) (conf : data_to_word.config)
    (pax i pa ib pb pbx old : HOL.word α) (m : HOL.word α → wordSem.word_loc α)
    (dm : HOL.set (HOL.word α)) :
    HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × Prop :=
  if pbx = pb then
    if pax = pa then (i,pa,ib,pb,m,True) else
      let (i1,pa1,ib1,pb1,m1,c1) := wordGenGcMoveDataFuel (HOL.dimword α) (HOL.dimword α)
        conf pax i pa ib pb old m dm
      if k = 0 then (i1,pa1,ib1,pb1,m1,False) else
        let (i2,pa2,ib2,pb2,m2,c2) := wordGenGcMoveLoopFuel fuel (k-1) conf
          pa1 i1 pa1 ib1 pb1 pbx old m1 dm
        (i2,pa2,ib2,pb2,m2,c1 ∧ c2)
  else
    let (pbx1,i1,pa1,ib1,pb1,m1,c1) := wordGenGcMoveRefsFuel (HOL.dimword α) (HOL.dimword α)
      conf pb pbx i pa ib pb old m dm
    if k = 0 then (i1,pa1,ib1,pb,m1,False) else
      let (i2,pa2,ib2,pb2,m2,c2) := wordGenGcMoveLoopFuel fuel (k-1) conf
        pax i1 pa1 ib1 pb1 pb old m1 dm
      (i2,pa2,ib2,pb2,m2,c1 ∧ c2)

/- HOL4: word_gen_gc_move_loop conf k
   (pax:'a word,i,pa:'a word,ib,pb,pbx,old,m,dm) =
    if pbx = pb then
      if pax = pa then
        (i,pa,ib,pb,m,T)
      else
        let (i,pa,ib,pb,m,c1) = word_gen_gc_move_data conf (dimword (:'a))
                                   (pax,i,pa,ib,pb,old,m,dm) in
          if k = 0 then (i,pa,ib,pb,m,F) else
            let (i,pa,ib,pb,m,c2) = word_gen_gc_move_loop conf (k-1)
                           (pa,i,pa,ib,pb,pbx,old,m,dm) in
              (i,pa,ib,pb,m,c1 /\ c2)
      else
        let (pbx,i,pa,ib,pb',m,c1) = word_gen_gc_move_refs conf (dimword (:'a))
                                   (pb,pbx,i,pa,ib,pb,old,m,dm) in
          if k = 0n then (i,pa,ib,pb,m,F) else
            let (i,pa,ib,pb,m,c2) = word_gen_gc_move_loop conf (k-1)
                           (pax,i,pa,ib,pb',pb,old,m,dm) in
              (i,pa,ib,pb,m,c1 /\ c2) -/
def word_gen_gc_move_loop {α : Type} (conf : data_to_word.config) (k : Nat)
    (p : HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (pax,i,pa,ib,pb,pbx,old,m,dm) := p
  wordGenGcMoveLoopFuel k k conf pax i pa ib pb pbx old m dm

/- HOL4: word_gen_gc conf (roots,curr,new,len:'a word,m,dm) =
    let new_end = new + len in
    let len = len >>> shift (dimindex (:'a)) in
    let (roots,i,pa,ib,pb,m,c1) = word_gen_gc_move_roots conf
                    (roots,0w,new,len,new_end,curr,m,dm) in
    let (i,pa,ib,pb,m,c2) = word_gen_gc_move_loop conf (w2n len)
                                 (new,i,pa,ib,pb,new_end,curr,m,dm) in
      (roots,i,pa,ib,pb,m,c1 /\ c2) -/
def word_gen_gc {α : Type} (conf : data_to_word.config)
    (p : List (wordSem.word_loc α) × HOL.word α × HOL.word α × HOL.word α ×
      (HOL.word α → wordSem.word_loc α) × HOL.set (HOL.word α)) :=
  let (roots,curr,new,len,m,dm) := p
  let new_end := new + len
  let len' := HOL.word_lsr len (backend_common.word_shift (HOL.dimindex α))
  let (roots',i,pa,ib,pb,m',c1) := word_gen_gc_move_roots conf
    (roots,0,new,len',new_end,curr,m,dm)
  let (i,pa,ib,pb,m',c2) := word_gen_gc_move_loop conf (HOL.w2n len')
    (new,i,pa,ib,pb,new_end,curr,m',dm)
  (roots',i,pa,ib,pb,m',c1 ∧ c2)

/- HOL4:
  (glob_real c curr (Word (w:'a word)) =
     Word (curr + (w >>> (shift_length c) << shift (dimindex (:α))))) ∧
  (glob_real c curr w = w) -/
def glob_real {α : Type} (c : data_to_word.config) (curr : HOL.word α) :
    wordSem.word_loc α → wordSem.word_loc α
  | .Word w => .Word (curr + HOL.word_lsl (HOL.word_lsr w (data_to_word.shift_length c))
      (backend_common.word_shift (HOL.dimindex α)))
  | x => x

/- HOL4:
  (word_gc_fun (conf:data_to_word$config)):'a gc_fun_type = \(roots,m,dm,s).
     let c1 = word_gc_fun_assum conf s in
     let new = theWord (s ' OtherHeap) in
     let old = theWord (s ' CurrHeap) in
     let len = theWord (s ' HeapLength) in
     let all_roots = s ' Globals::roots in
       case conf.gc_kind of
       | None =>
        (let s1 = s |++ [(NextFree, Word old);
                         (TriggerGC, Word old);
                         (EndOfHeap, Word old)] in
           if c1 then SOME (roots,m,s1) else NONE)
       | Simple =>
        (let (roots1,i1,pa1,m1,c2) =
           word_full_gc conf (all_roots,new,old,m,dm) in
         let s1 = s |++ [(CurrHeap, Word new);
                         (OtherHeap, Word old);
                         (NextFree, Word pa1);
                         (TriggerGC, Word (new + len));
                         (EndOfHeap, Word (new + len));
                         (Globals, HD roots1);
                         (GlobReal, glob_real conf new (HD roots1))] in
           if c1 /\ c2 then SOME (TL roots1,m1,s1) else NONE)
       | Generational gen_sizes =>
        if ~c1 then NONE else
        if word_gen_gc_can_do_partial gen_sizes s then
          (let gs = theWord (s ' GenStart) in
           let rs = theWord (s ' EndOfHeap) - theWord (s ' CurrHeap) in
           let len = theWord (s ' HeapLength) in
           let endh = theWord (s ' EndOfHeap) in
           let (roots1,i1,pa1,m1,c2) =
             word_gen_gc_partial_full conf (all_roots,old,new,len,m,dm,gs,rs) in
           let a = theWord (s ' AllocSize) in
           let s1 = s |++ [(CurrHeap, Word old);
                           (OtherHeap, Word new);
                           (NextFree, Word pa1);
                           (GenStart, Word (pa1 - old));
                           (TriggerGC, Word (pa1 + new_trig (endh - pa1) a gen_sizes));
                           (Globals, HD roots1);
                           (GlobReal, glob_real conf old (HD roots1));
                           (Temp 0w, Word 0w);
                           (Temp 1w, Word 0w)] in
           let c3 = (a <=+ endh - pa1 /\ a <=+ new_trig (endh - pa1) a gen_sizes) in
             if c2 /\ c3 then SOME (TL roots1,m1,s1) else NONE)
        else
          (let (roots1,i1,pa1,ib1,pb1,m1,c2) =
             word_gen_gc conf (all_roots,old,new,len,m,dm) in
           let a = theWord (s ' AllocSize) in
           let s1 = s |++ [(CurrHeap, Word new);
                           (OtherHeap, Word old);
                           (NextFree, Word pa1);
                           (GenStart, Word (pa1 - new));
                           (TriggerGC, Word (pa1 + new_trig (pb1 - pa1) a gen_sizes));
                           (EndOfHeap, Word pb1);
                           (Globals, HD roots1);
                           (GlobReal, glob_real conf new (HD roots1));
                           (Temp 0w, Word 0w);
                           (Temp 1w, Word 0w);
                           (Temp 2w, Word 0w);
                           (Temp 3w, Word 0w);
                           (Temp 4w, Word 0w);
                           (Temp 5w, Word 0w);
                           (Temp 6w, Word 0w)] in
             if c2 then SOME (TL roots1,m1,s1) else NONE) -/
def word_gc_fun {α : Type} (conf : data_to_word.config) : wordSem.gc_fun_type α stackLang.store_name :=
  fun (roots,m,dm,s) =>
    let c1 := word_gc_fun_assum conf s
    let new := wordSem.theWord (HOL.FAPPLY s stackLang.OtherHeap)
    let old := wordSem.theWord (HOL.FAPPLY s stackLang.CurrHeap)
    let len := wordSem.theWord (HOL.FAPPLY s stackLang.HeapLength)
    let all_roots := HOL.FAPPLY s stackLang.Globals :: roots
    match conf.gc_kind with
    | data_to_word.gc_kind.None =>
        let s1 := HOL.FUPDATE_LIST s
          [(stackLang.NextFree,.Word old),(stackLang.TriggerGC,.Word old),(stackLang.EndOfHeap,.Word old)]
        if c1 then some (roots,m,s1) else none
    | data_to_word.gc_kind.Simple =>
        let (roots1,i1,pa1,m1,c2) := word_full_gc conf (all_roots,new,old,m,dm)
        let h := HOL.HD roots1
        let s1 := HOL.FUPDATE_LIST s
          [(stackLang.CurrHeap,.Word new),(stackLang.OtherHeap,.Word old),
           (stackLang.NextFree,.Word pa1),(stackLang.TriggerGC,.Word (new + len)),
           (stackLang.EndOfHeap,.Word (new + len)),(stackLang.Globals,h),
           (stackLang.GlobReal,glob_real conf new h)]
        if c1 ∧ c2 then some (HOL.TL roots1,m1,s1) else none
    | data_to_word.gc_kind.Generational gen_sizes =>
        if ¬ c1 then none else
        if word_gen_gc_can_do_partial gen_sizes s then
          let gs := wordSem.theWord (HOL.FAPPLY s stackLang.GenStart)
          let rs := wordSem.theWord (HOL.FAPPLY s stackLang.EndOfHeap) - old
          let (roots1,i1,pa1,m1,c2) := word_gen_gc_partial_full conf
            (all_roots,old,new,len,m,dm,gs,rs)
          let a := wordSem.theWord (HOL.FAPPLY s stackLang.AllocSize)
          let endh := wordSem.theWord (HOL.FAPPLY s stackLang.EndOfHeap)
          let h := HOL.HD roots1
          let s1 := HOL.FUPDATE_LIST s
            [(stackLang.CurrHeap,.Word old),(stackLang.OtherHeap,.Word new),
             (stackLang.NextFree,.Word pa1),(stackLang.GenStart,.Word (pa1-old)),
             (stackLang.TriggerGC,.Word (pa1 + new_trig (endh-pa1) a gen_sizes)),
             (stackLang.Globals,h),(stackLang.GlobReal,glob_real conf old h),
             (stackLang.Temp (HOL.n2w 0),.Word 0),(stackLang.Temp (HOL.n2w 1),.Word 0)]
          let c3 := HOL.word_ls a (endh-pa1) ∧
            HOL.word_ls a (new_trig (endh-pa1) a gen_sizes)
          if c2 ∧ c3 then some (HOL.TL roots1,m1,s1) else none
        else
          let (roots1,i1,pa1,ib1,pb1,m1,c2) := word_gen_gc conf (all_roots,old,new,len,m,dm)
          let a := wordSem.theWord (HOL.FAPPLY s stackLang.AllocSize)
          let h := HOL.HD roots1
          let s1 := HOL.FUPDATE_LIST s
            [(stackLang.CurrHeap,.Word new),(stackLang.OtherHeap,.Word old),
             (stackLang.NextFree,.Word pa1),(stackLang.GenStart,.Word (pa1-new)),
             (stackLang.TriggerGC,.Word (pa1 + new_trig (pb1-pa1) a gen_sizes)),
             (stackLang.EndOfHeap,.Word pb1),(stackLang.Globals,h),
             (stackLang.GlobReal,glob_real conf new h),
             (stackLang.Temp (HOL.n2w 0),.Word 0),(stackLang.Temp (HOL.n2w 1),.Word 0),
             (stackLang.Temp (HOL.n2w 2),.Word 0),(stackLang.Temp (HOL.n2w 3),.Word 0),
             (stackLang.Temp (HOL.n2w 4),.Word 0),(stackLang.Temp (HOL.n2w 5),.Word 0),
             (stackLang.Temp (HOL.n2w 6),.Word 0)]
          if c2 then some (HOL.TL roots1,m1,s1) else none

/- HOL4: good_dimindex (:'a) ==>
   (bytes_in_word * w = (w << shift (dimindex (:'a))):'a word) -/
theorem bytes_in_word_mul_eq_shift {α : Type} (w : HOL.word α) :
    misc.good_dimindex α → HOL.bytes_in_word * w =
      HOL.word_lsl w (backend_common.word_shift (HOL.dimindex α)) := by
  intro h
  rcases h with h | h
  · apply BitVec.eq_of_toNat_eq
    simp [HOL.bytes_in_word, backend_common.word_shift, BitVec.toNat_mul,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp [HOL.bytes_in_word, backend_common.word_shift, BitVec.toNat_mul,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]
    omega

/- HOL4: (w || v) = 0w <=> w = 0w /\ v = 0w -/
theorem word_or_eq_0 {α : Type} (w v : HOL.word α) :
    (w ||| v) = 0 ↔ w = 0 ∧ v = 0 := by
  exact BitVec.or_eq_zero_iff

/- HOL4: shift_length (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) = shift_length conf -/
theorem shift_length_has_fp_ops (conf : data_to_word.config) (b1 b2 : Prop) :
    shift_length {conf with has_fp_ops := b1, has_fp_tern := b2} = shift_length conf := by rfl

/- HOL4: word_gen_gc_partial_move_list conf (a,0w,i,pa,old,m,dm,gs,rs) = (a,i,pa,m,T) -/
theorem word_gen_gc_partial_move_list_zero {α : Type} (conf : data_to_word.config)
    (a i pa old : HOL.word α) (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α))
    (gs rs : HOL.word α) :
    word_gen_gc_partial_move_list conf (a,0,i,pa,old,m,dm,gs,rs) = (a,i,pa,m,True) := by
  simp [word_gen_gc_partial_move_list, wordGenGcPartialMoveListFuel]

/- HOL4: word_gen_gc_partial_move_list conf (a,(n2w(SUC l):'a word),i,pa,old,m,dm,gs,rs) =
   if n2w(SUC l) = (0w:'a word) then (a,i,pa,m,T) else
     let w = m a in
     let (w1,i1,pa1,m1,c1) = word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs) in
     let m1 = (a =+ w1) m1 in
     let (a2,i2,pa2,m2,c2) = word_gen_gc_partial_move_list conf (a+bytes_in_word,n2w l,i1,pa1,old,m1,dm,gs,rs) in
       (a2,i2,pa2,m2,a IN dm /\ c1 /\ c2) -/
theorem word_gen_gc_partial_move_list_suc {α : Type} (conf : data_to_word.config)
    (a : HOL.word α) (l : Nat) (i pa old : HOL.word α) (m : HOL.word α → word_loc α)
    (dm : HOL.set (HOL.word α)) (gs rs : HOL.word α) :
    word_gen_gc_partial_move_list conf (a,HOL.n2w (l+1),i,pa,old,m,dm,gs,rs) =
      if (HOL.n2w (l+1) : HOL.word α) = 0 then (a,i,pa,m,True) else
        let w := m a
        let (w1,i1,pa1,m1,c1) := word_gen_gc_partial_move conf (w,i,pa,old,m,dm,gs,rs)
        let m1 := HOL.UPDATE a w1 m1
        let (a2,i2,pa2,m2,c2) := word_gen_gc_partial_move_list conf
          (a+HOL.bytes_in_word,HOL.n2w l,i1,pa1,old,m1,dm,gs,rs)
        (a2,i2,pa2,m2,a ∈ dm ∧ c1 ∧ c2) := by
  by_cases hz : (HOL.n2w (l + 1) : HOL.word α) = 0
  · simp [hz, word_gen_gc_partial_move_list, wordGenGcPartialMoveListFuel]
  · have hadd : (HOL.n2w (l + 1) : HOL.word α) = HOL.n2w l + 1 := by
      simp [HOL.n2w, BitVec.ofNat_add]
    have hb := BitVec.isLt (HOL.n2w l : HOL.word α)
    have hnz : (HOL.n2w (l + 1) : HOL.word α).toNat ≠ 0 := by
      intro he
      exact hz (BitVec.eq_of_toNat_eq he)
    have hw : 0 < HOL.dimindex α := by
      unfold HOL.dimindex
      split <;> omega
    have hone : (1 : HOL.word α).toNat = 1 := BitVec.toNat_one hw
    have ht : (HOL.n2w l : HOL.word α).toNat + 1 < 2 ^ HOL.dimindex α := by
      by_cases h : (HOL.n2w l : HOL.word α).toNat + 1 < 2 ^ HOL.dimindex α
      · exact h
      have he : (HOL.n2w l : HOL.word α).toNat + 1 = 2 ^ HOL.dimindex α := by omega
      apply False.elim
      apply hnz
      rw [hadd, BitVec.toNat_add, hone, he]
      simp
    have hnat : HOL.w2n (HOL.n2w (l + 1) : HOL.word α) =
        HOL.w2n (HOL.n2w l : HOL.word α) + 1 := by
      simp only [HOL.w2n, hadd, BitVec.toNat_add, hone, Nat.mod_eq_of_lt ht]
    have hsub : (HOL.n2w (l + 1) : HOL.word α) - 1 = HOL.n2w l := by
      rw [hadd]
      exact BitVec.add_sub_cancel _ _
    simp only [word_gen_gc_partial_move_list, hnat, wordGenGcPartialMoveListFuel,
      hz, ↓reduceIte, hsub]
    rfl

/- HOL4: !a l l' i pa old m dm gs rs conf.
  (l+l' < dimword (:'a)) ==> (
  word_gen_gc_partial_move_list conf (a,(n2w(l+l'):'a word),i,pa,old,m,dm,gs,rs) =
    let (a2,i2,pa2,m2,c2) = word_gen_gc_partial_move_list conf (a,n2w l,i,pa,old,m,dm,gs,rs) in
    let (a3,i3,pa3,m3,c3) = word_gen_gc_partial_move_list conf (a2,n2w l',i2,pa2,old,m2,dm,gs,rs) in
      (a3,i3,pa3,m3,(c2 /\ c3))) -/
theorem word_gen_gc_partial_move_list_append {α : Type} :
    ∀ (a : HOL.word α) (l l' : Nat) i pa old m dm gs rs conf,
    l+l' < HOL.dimword α →
    word_gen_gc_partial_move_list conf (a,HOL.n2w (l+l'),i,pa,old,m,dm,gs,rs) =
      (let (a2,i2,pa2,m2,c2) := word_gen_gc_partial_move_list conf
          (a,HOL.n2w l,i,pa,old,m,dm,gs,rs)
       let (a3,i3,pa3,m3,c3) := word_gen_gc_partial_move_list conf
          (a2,HOL.n2w l',i2,pa2,old,m2,dm,gs,rs)
       (a3,i3,pa3,m3,c2 ∧ c3)) := by
  intro a l
  induction l generalizing a with
  | zero =>
      intro l' i pa old m dm gs rs conf h
      have hz0 : (HOL.n2w 0 : HOL.word α) = 0 := rfl
      simp only [Nat.zero_add, hz0, word_gen_gc_partial_move_list_zero]
      simp
  | succ l ih =>
      intro l' i pa old m dm gs rs conf h
      have nonzero : ∀ n, 0 < n → n < HOL.dimword α → (HOL.n2w n : HOL.word α) ≠ 0 := by
        intro n hn hb he
        have ht := congrArg BitVec.toNat he
        have hm : n < 2 ^ HOL.dimindex α := hb
        have hz : (0 : HOL.word α).toNat = 0 := rfl
        simp only [HOL.n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, hz] at ht
        omega
      have hz : (HOL.n2w (l + 1) : HOL.word α) ≠ 0 := nonzero _ (by omega) (by omega)
      have hzsum : (HOL.n2w (l + l' + 1) : HOL.word α) ≠ 0 := nonzero _ (by omega) (by omega)
      rw [show l + 1 + l' = l + l' + 1 by omega,
        word_gen_gc_partial_move_list_suc, if_neg hzsum,
        word_gen_gc_partial_move_list_suc, if_neg hz]
      generalize hm : word_gen_gc_partial_move conf (m a,i,pa,old,m,dm,gs,rs) = r
      rcases r with ⟨w1,i1,pa1,m1,c1⟩
      dsimp only
      simp only [hm]
      rw [ih (a + HOL.bytes_in_word) l' i1 pa1 old (HOL.UPDATE a w1 m1) dm gs rs conf (by omega)]
      simp only [and_assoc]

end word_gcFunctions

namespace Aux.M12PartG
open HOL data_to_word wordSem word_gcFunctions

def root_relation {α : Type} (x y : word_loc α) : Prop :=
  (isWord x ↔ isWord y) ∧ (word_simpProof.is_gc_word_const x → x = y)

theorem move_root_relation {α : Type} (c : config) (x : word_loc α)
    (i pa old : HOL.word α) m dm :
    root_relation x (word_gc_move c (x,i,pa,old,m,dm)).1 := by
  cases x with
  | Loc a b => simp [word_gc_move, root_relation, isWord]
  | Word w =>
      by_cases h : (w &&& HOL.n2w 1) = 0
      · simp [word_gc_move, h, root_relation, isWord]
      · have hc : ¬ word_simpProof.is_gc_word_const (.Word w) := h
        simp only [word_gc_move, h, ↓reduceIte]
        split <;> simp [root_relation, isWord, hc]

theorem partial_move_root_relation {α : Type} (c : config) (x : word_loc α)
    (i pa old : HOL.word α) m dm gs rs :
    root_relation x (word_gen_gc_partial_move c (x,i,pa,old,m,dm,gs,rs)).1 := by
  cases x with
  | Loc a b => simp [word_gen_gc_partial_move, root_relation, isWord]
  | Word w =>
      by_cases h : (w &&& HOL.n2w 1) = 0
      · simp [word_gen_gc_partial_move, h, root_relation, isWord]
      · have hc : ¬ word_simpProof.is_gc_word_const (.Word w) := h
        simp only [word_gen_gc_partial_move, h, ↓reduceIte]
        split
        · simp [root_relation, isWord]
        · split <;> simp [root_relation, isWord, hc]

theorem gen_move_root_relation {α : Type} (c : config) (x : word_loc α)
    (i pa ib pb old : HOL.word α) m dm :
    root_relation x (word_gen_gc_move c (x,i,pa,ib,pb,old,m,dm)).1 := by
  cases x with
  | Loc a b => simp [word_gen_gc_move, root_relation, isWord]
  | Word w =>
      by_cases h : (HOL.n2w 1 &&& w) = 0
      · simp [word_gen_gc_move, h, root_relation, isWord]
      · have hc : ¬ word_simpProof.is_gc_word_const (.Word w) := by
          intro hc
          apply h
          rw [BitVec.and_comm]
          exact hc
        simp only [word_gen_gc_move, h, ↓reduceIte]
        split
        · simp [root_relation, isWord, hc]
        · split <;> simp [root_relation, isWord, hc]

end Aux.M12PartG

namespace word_gcFunctions
open HOL data_to_word wordSem gc_shared

/- HOL4: !xs ys pa m i c1 m1 pa1 i1 old dm c.
      word_gc_move_roots c (xs,i,pa,old,m,dm) = (ys,i1,pa1,m1,c1) ==>
      EVERY2 (\x y. (isWord x <=> isWord y) /\
                    (is_gc_word_const x ==> x = y)) xs ys -/
theorem word_gc_move_roots_IMP_EVERY2 {α : Type} :
    ∀ (xs ys : List (word_loc α)) pa m i c1 m1 pa1 i1 old dm c,
    word_gc_move_roots c (xs,i,pa,old,m,dm) = (ys,i1,pa1,m1,c1) →
    EVERY2 (fun x y => (isWord x ↔ isWord y) ∧ (word_simpProof.is_gc_word_const x → x = y)) xs ys := by
  intro xs ys pa m i c1 m1 pa1 i1 old dm c h
  have hg : ∀ xs i pa m,
      EVERY2 _root_.Aux.M12PartG.root_relation xs (word_gc_move_roots.go c old dm xs i pa m).1 := by
    intro xs
    induction xs with
    | nil => intros; trivial
    | cons w ws ih =>
        intro i pa m
        simp only [word_gc_move_roots.go, LIST_REL]
        exact ⟨_root_.Aux.M12PartG.move_root_relation c w i pa old m dm, ih _ _ _⟩
  have hh := hg xs i pa m
  change EVERY2 _root_.Aux.M12PartG.root_relation xs (word_gc_move_roots c (xs,i,pa,old,m,dm)).1 at hh
  rw [h] at hh
  exact hh

/- HOL4: !xs ys pa m i ib pb c1 m1 pa1 i1 ib1 pb1 old dm c.
      word_gen_gc_move_roots c (xs,i,pa,ib,pb,old,m,dm) =
         (ys,i1,pa1,ib1,pb1,m1,c1) ==>
      EVERY2 (\x y. (isWord x <=> isWord y) /\
                    (is_gc_word_const x ==> x = y)) xs ys -/
theorem word_gen_gc_move_roots_IMP_EVERY2 {α : Type} :
    ∀ (xs ys : List (word_loc α)) pa m i ib pb c1 m1 pa1 i1 ib1 pb1 old dm c,
    word_gen_gc_move_roots c (xs,i,pa,ib,pb,old,m,dm) = (ys,i1,pa1,ib1,pb1,m1,c1) →
    EVERY2 (fun x y => (isWord x ↔ isWord y) ∧ (word_simpProof.is_gc_word_const x → x = y)) xs ys := by
  intro xs ys pa m i ib pb c1 m1 pa1 i1 ib1 pb1 old dm c h
  have hg : ∀ xs i pa ib pb m,
      EVERY2 _root_.Aux.M12PartG.root_relation xs (word_gen_gc_move_roots.go c old dm xs i pa ib pb m).1 := by
    intro xs
    induction xs with
    | nil => intros; trivial
    | cons w ws ih =>
        intro i pa ib pb m
        simp only [word_gen_gc_move_roots.go, LIST_REL]
        exact ⟨_root_.Aux.M12PartG.gen_move_root_relation c w i pa ib pb old m dm, ih _ _ _ _ _⟩
  have hh := hg xs i pa ib pb m
  change EVERY2 _root_.Aux.M12PartG.root_relation xs (word_gen_gc_move_roots c (xs,i,pa,ib,pb,old,m,dm)).1 at hh
  rw [h] at hh
  exact hh

/- HOL4: !xs ys pa m i gs rs c1 m1 pa1 i1 old dm c.
      word_gen_gc_partial_move_roots c (xs,i,pa,old,m,dm,gs,rs) =
         (ys,i1,pa1,m1,c1) ==>
      EVERY2 (\x y. (isWord x <=> isWord y) /\
                    (is_gc_word_const x ==> x = y)) xs ys -/
theorem word_gen_gc_partial_move_roots_IMP_EVERY2 {α : Type} :
    ∀ (xs ys : List (word_loc α)) pa m i gs rs c1 m1 pa1 i1 old dm c,
    word_gen_gc_partial_move_roots c (xs,i,pa,old,m,dm,gs,rs) = (ys,i1,pa1,m1,c1) →
    EVERY2 (fun x y => (isWord x ↔ isWord y) ∧ (word_simpProof.is_gc_word_const x → x = y)) xs ys := by
  intro xs ys pa m i gs rs c1 m1 pa1 i1 old dm c h
  have hg : ∀ xs i pa m,
      EVERY2 _root_.Aux.M12PartG.root_relation xs (word_gen_gc_partial_move_roots.go c old dm gs rs xs i pa m).1 := by
    intro xs
    induction xs with
    | nil => intros; trivial
    | cons w ws ih =>
        intro i pa m
        simp only [word_gen_gc_partial_move_roots.go, LIST_REL]
        exact ⟨_root_.Aux.M12PartG.partial_move_root_relation c w i pa old m dm gs rs, ih _ _ _⟩
  have hh := hg xs i pa m
  change EVERY2 _root_.Aux.M12PartG.root_relation xs (word_gen_gc_partial_move_roots c (xs,i,pa,old,m,dm,gs,rs)).1 at hh
  rw [h] at hh
  exact hh

/- HOL4: word_gc_fun c (xs,m,dm,st) = SOME (ys,m1,s1) ==>
    EVERY2 (\x y. (isWord x <=> isWord y) /\ (is_gc_word_const x ==> x = y)) xs ys -/
theorem word_gc_IMP_EVERY2 {α : Type} (c : data_to_word.config)
    (xs ys : List (word_loc α)) (m : HOL.word α → word_loc α) dm st m1 s1 :
    word_gc_fun c (xs,m,dm,st) = some (ys,m1,s1) →
    EVERY2 (fun x y => (isWord x ↔ isWord y) ∧ (word_simpProof.is_gc_word_const x → x = y)) xs ys := by
  let R : word_loc α → word_loc α → Prop := _root_.Aux.M12PartG.root_relation
  have hr : ∀ ws i pa old m dm,
      EVERY2 R ws (word_gc_move_roots c (ws,i,pa,old,m,dm)).1 := by
    intro ws i pa old m dm
    exact word_gc_move_roots_IMP_EVERY2 ws _ pa m i _ _ _ _ old dm c rfl
  have hpr : ∀ ws i pa old m dm gs rs,
      EVERY2 R ws (word_gen_gc_partial_move_roots c (ws,i,pa,old,m,dm,gs,rs)).1 := by
    intro ws i pa old m dm gs rs
    exact word_gen_gc_partial_move_roots_IMP_EVERY2 ws _ pa m i gs rs _ _ _ _ old dm c rfl
  have hgr : ∀ ws i pa ib pb old m dm,
      EVERY2 R ws (word_gen_gc_move_roots c (ws,i,pa,ib,pb,old,m,dm)).1 := by
    intro ws i pa ib pb old m dm
    exact word_gen_gc_move_roots_IMP_EVERY2 ws _ pa m i ib pb _ _ _ _ _ _ old dm c rfl
  have hfull : ∀ ws new old m dm,
      EVERY2 R ws (word_full_gc c (ws,new,old,m,dm)).1 := by
    intro ws new old m dm
    exact hr ws 0 new old m dm
  have hpart : ∀ ws curr new len m dm gs rs,
      EVERY2 R ws (word_gen_gc_partial_full c (ws,curr,new,len,m,dm,gs,rs)).1 := by
    intro ws curr new len m dm gs rs
    exact hpr ws (HOL.word_lsr gs (backend_common.word_shift (HOL.dimindex α))) new curr m dm gs rs
  have hgen : ∀ ws curr new len m dm,
      EVERY2 R ws (word_gen_gc c (ws,curr,new,len,m,dm)).1 := by
    intro ws curr new len m dm
    exact hgr ws 0 new (HOL.word_lsr len (backend_common.word_shift (HOL.dimindex α)))
      (new + len) curr m dm
  have htail : ∀ g ws, EVERY2 R (g :: xs) ws → EVERY2 R xs (HOL.TL ws) := by
    intro g ws hh
    cases ws with
    | nil => exact hh.elim
    | cons w ws => exact hh.2
  have hrefl : ∀ ws : List (word_loc α), EVERY2 R ws ws := by
    intro ws
    induction ws with
    | nil => trivial
    | cons x ws ih => exact ⟨⟨Iff.rfl, fun _ => rfl⟩, ih⟩
  intro h
  cases hk : c.gc_kind with
  | None =>
      simp only [word_gc_fun, hk] at h
      split at h
      · have he : xs = ys := congrArg Prod.fst (Option.some.inj h)
        subst ys
        exact hrefl xs
      · cases h
  | Simple =>
      simp only [word_gc_fun, hk] at h
      split at h
      · have he := congrArg Prod.fst (Option.some.inj h)
        dsimp only at he
        rw [← he]
        exact htail _ _ (hfull _ _ _ _ _)
      · cases h
  | Generational gs =>
      simp only [word_gc_fun, hk] at h
      split at h
      · cases h
      · split at h
        · split at h
          · have he := congrArg Prod.fst (Option.some.inj h)
            dsimp only at he
            rw [← he]
            exact htail _ _ (hpart _ _ _ _ _ _ _ _)
          · cases h
        · split at h
          · have he := congrArg Prod.fst (Option.some.inj h)
            dsimp only at he
            rw [← he]
            exact htail _ _ (hgen _ _ _ _ _ _)
          · cases h

/- HOL4: word_gc_fun c (xs,m,dm,s) = SOME (zs,m1,s1) ==> LENGTH xs = LENGTH zs -/
theorem word_gc_fun_LENGTH {α : Type} (c : data_to_word.config)
    (xs zs : List (word_loc α)) (m : HOL.word α → word_loc α) dm s m1 s1 :
    word_gc_fun c (xs,m,dm,s) = some (zs,m1,s1) → LENGTH xs = LENGTH zs := by
  intro h
  have he := word_gc_IMP_EVERY2 c xs zs m dm s m1 s1 h
  have len : ∀ (as : List (word_loc α)) (bs : List (word_loc α)),
      EVERY2 (fun x y => (isWord x ↔ isWord y) ∧
        (word_simpProof.is_gc_word_const x → x = y)) as bs → as.length = bs.length := by
    intro as
    induction as with
    | nil => intro bs h; cases bs <;> simp [EVERY2, LIST_REL] at h ⊢
    | cons a as ih =>
      intro bs h
      cases bs with
      | nil => simp [EVERY2, LIST_REL] at h
      | cons b bs =>
        simp only [EVERY2, LIST_REL] at h
        have ht := ih bs h.2
        simp [ht]
  exact len xs zs he

/- HOL4: word_gc_fun_assum (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) s =
    word_gc_fun_assum conf s -/
theorem word_gc_fun_assum_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop)
    (s : HOL.fmap stackLang.store_name (word_loc α)) :
    word_gc_fun_assum {conf with has_fp_ops := b1, has_fp_tern := b2} s =
      word_gc_fun_assum conf s := by
  simp [word_gc_fun_assum, shift_length_has_fp_ops]

/- HOL4: !x. word_gc_move (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
        word_gc_move conf x -/
theorem word_gc_move_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    ∀ x, word_gc_move (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gc_move conf x := by
  cases conf <;> simp [word_gc_move, ptr_to_addr, update_addr, decode_length, shift_length,
    small_shift_length]

/- HOL4: !x. word_gen_gc_move (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
        word_gen_gc_move conf x -/
theorem word_gen_gc_move_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    ∀ x, word_gen_gc_move (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_move conf x := by
  cases conf <;> simp [word_gen_gc_move, ptr_to_addr, update_addr, decode_length, shift_length,
    small_shift_length]

/- HOL4: !x. word_gen_gc_partial_move (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
        word_gen_gc_partial_move conf x -/
theorem word_gen_gc_partial_move_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    ∀ x, word_gen_gc_partial_move (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_partial_move conf x := by
  cases conf <;> simp [word_gen_gc_partial_move, ptr_to_addr, update_addr, decode_length, shift_length,
    small_shift_length]

/- HOL4: !conf x. word_gc_move_list (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
             word_gc_move_list conf x -/
theorem word_gc_move_list_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ conf x, word_gc_move_list (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gc_move_list conf x := by
  intro conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hfuel : ∀ fuel (a l i pa old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)),
      wordGcMoveListFuel conf' fuel a l i pa old m dm =
        wordGcMoveListFuel conf fuel a l i pa old m dm := by
    intro fuel
    induction fuel with
    | zero =>
        intro a l i pa old m dm
        simp [wordGcMoveListFuel]
    | succ fuel ih =>
        intro a l i pa old m dm
        unfold wordGcMoveListFuel
        by_cases hl : l = 0
        · simp [hl]
        · simp only [hl, ↓reduceIte]
          rw [word_gc_move_has_fp_ops conf b1 b2]
          simp [ih]
  simpa [word_gc_move_list, conf'] using
    hfuel (HOL.w2n x.2.fst) x.1 x.2.fst x.2.2.fst x.2.2.2.fst
      x.2.2.2.2.fst x.2.2.2.2.2.fst x.2.2.2.2.2.snd

/- HOL4: !conf x. word_gen_gc_move_list (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
             word_gen_gc_move_list conf x -/
theorem word_gen_gc_move_list_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ conf x, word_gen_gc_move_list (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_move_list conf x := by
  intro conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hfuel : ∀ fuel (a l i pa : HOL.word α) (ib pb old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)),
      wordGenGcMoveListFuel conf' fuel a l i pa ib pb old m dm =
        wordGenGcMoveListFuel conf fuel a l i pa ib pb old m dm := by
    intro fuel
    induction fuel with
    | zero =>
        intro a l i pa ib pb old m dm
        simp [wordGenGcMoveListFuel]
    | succ fuel ih =>
        intro a l i pa ib pb old m dm
        unfold wordGenGcMoveListFuel
        by_cases hl : l = 0
        · simp [hl]
        · simp only [hl, ↓reduceIte]
          rw [word_gen_gc_move_has_fp_ops conf b1 b2]
          simp [ih]
  simpa [word_gen_gc_move_list, conf'] using
    hfuel (HOL.w2n x.2.fst) x.1 x.2.fst x.2.2.fst x.2.2.2.fst x.2.2.2.2.fst
      x.2.2.2.2.2.fst x.2.2.2.2.2.2.fst x.2.2.2.2.2.2.2.fst
      x.2.2.2.2.2.2.2.snd

/- HOL4: !conf x. word_gen_gc_partial_move_list (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
             word_gen_gc_partial_move_list conf x -/
theorem word_gen_gc_partial_move_list_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ conf x, word_gen_gc_partial_move_list (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_partial_move_list conf x := by
  intro conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hfuel : ∀ fuel (a l i pa old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (gs rs : HOL.word α),
      wordGenGcPartialMoveListFuel conf' fuel a l i pa old m dm gs rs =
        wordGenGcPartialMoveListFuel conf fuel a l i pa old m dm gs rs := by
    intro fuel
    induction fuel with
    | zero =>
        intro a l i pa old m dm gs rs
        simp [wordGenGcPartialMoveListFuel]
    | succ fuel ih =>
        intro a l i pa old m dm gs rs
        unfold wordGenGcPartialMoveListFuel
        by_cases hl : l = 0
        · simp [hl]
        · simp only [hl, ↓reduceIte]
          rw [word_gen_gc_partial_move_has_fp_ops conf b1 b2]
          simp [ih]
  simpa [word_gen_gc_partial_move_list, conf'] using
    hfuel (HOL.w2n x.2.fst) x.1 x.2.fst x.2.2.fst x.2.2.2.fst x.2.2.2.2.fst
      x.2.2.2.2.2.fst x.2.2.2.2.2.2.fst x.2.2.2.2.2.2.2.fst
      x.2.2.2.2.2.2.2.snd

/- HOL4: !conf x. word_gc_move_roots (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
             word_gc_move_roots conf x -/
theorem word_gc_move_roots_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ conf x, word_gc_move_roots (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gc_move_roots conf x := by
  intro conf x
  rcases x with ⟨roots,i,pa,old,m,dm⟩
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hgo : ∀ roots i pa m,
      word_gc_move_roots.go conf' old dm roots i pa m =
        word_gc_move_roots.go conf old dm roots i pa m := by
    intro roots
    induction roots with
    | nil => intro i pa m; rfl
    | cons w ws ih =>
        intro i pa m
        simp only [word_gc_move_roots.go]
        rw [word_gc_move_has_fp_ops]
        rw [ih]
  exact hgo roots i pa m

/- HOL4: !conf x. word_gen_gc_move_roots (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
             word_gen_gc_move_roots conf x -/
theorem word_gen_gc_move_roots_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ conf x, word_gen_gc_move_roots (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_move_roots conf x := by
  intro conf x
  rcases x with ⟨roots,i,pa,ib,pb,old,m,dm⟩
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hgo : ∀ roots i pa ib pb m,
      word_gen_gc_move_roots.go conf' old dm roots i pa ib pb m =
        word_gen_gc_move_roots.go conf old dm roots i pa ib pb m := by
    intro roots
    induction roots with
    | nil => intro i pa ib pb m; rfl
    | cons w ws ih =>
        intro i pa ib pb m
        simp only [word_gen_gc_move_roots.go]
        rw [word_gen_gc_move_has_fp_ops]
        rw [ih]
  exact hgo roots i pa ib pb m

/- HOL4: !conf x. word_gen_gc_partial_move_roots (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
             word_gen_gc_partial_move_roots conf x -/
theorem word_gen_gc_partial_move_roots_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ conf x, word_gen_gc_partial_move_roots (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_partial_move_roots conf x := by
  intro conf x
  rcases x with ⟨roots,i,pa,old,m,dm,gs,rs⟩
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hgo : ∀ roots i pa m,
      word_gen_gc_partial_move_roots.go conf' old dm gs rs roots i pa m =
        word_gen_gc_partial_move_roots.go conf old dm gs rs roots i pa m := by
    intro roots
    induction roots with
    | nil => intro i pa m; rfl
    | cons w ws ih =>
        intro i pa m
        simp only [word_gen_gc_partial_move_roots.go]
        rw [word_gen_gc_partial_move_has_fp_ops]
        rw [ih]
  exact hgo roots i pa m

/- HOL4: !n conf x. word_gc_move_loop n (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
               word_gc_move_loop n conf x -/
theorem word_gc_move_loop_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ n conf x, word_gc_move_loop (α := α) n {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gc_move_loop n conf x := by
  intro n conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hdecode : ∀ z : HOL.word α, decode_length conf' z = decode_length conf z := by
    intro z
    cases conf <;> rfl
  have hfuel : ∀ fuel k (pb i pa old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (c : Prop),
      wordGcMoveLoopFuel fuel k conf' pb i pa old m dm c =
        wordGcMoveLoopFuel fuel k conf pb i pa old m dm c := by
    intro fuel
    induction fuel with
    | zero => intro k pb i pa old m dm c; simp [wordGcMoveLoopFuel]
    | succ fuel ih =>
      intro k pb i pa old m dm c
      unfold wordGcMoveLoopFuel
      by_cases he : pb = pa
      · simp [he]
      by_cases hk : k = 0
      · simp [he, hk]
      simp only [he, hk, ↓reduceIte, hdecode]
      by_cases hb : word_bit 2 (wordSem.theWord (m pb))
      · simp [hb, ih]
      · rw [word_gc_move_list_has_fp_ops]
        simp [hb, ih]
  rcases x with ⟨pb,i,pa,old,m,dm,c⟩
  simpa [word_gc_move_loop, conf'] using hfuel n n pb i pa old m dm c

/- HOL4: !n conf x. word_gen_gc_partial_move_data (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) n x =
               word_gen_gc_partial_move_data conf n x -/
theorem word_gen_gc_partial_move_data_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ n conf x, word_gen_gc_partial_move_data (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} n x =
      word_gen_gc_partial_move_data conf n x := by
  intro n conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hdecode : ∀ z : HOL.word α, decode_length conf' z = decode_length conf z := by
    intro z
    cases conf <;> rfl
  have hrec : ∀ k (h2a i pa old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (gs rs : HOL.word α),
      word_gen_gc_partial_move_data conf' k (h2a,i,pa,old,m,dm,gs,rs) =
        word_gen_gc_partial_move_data conf k (h2a,i,pa,old,m,dm,gs,rs) := by
    intro k
    induction k with
    | zero =>
        intro h2a i pa old m dm gs rs
        simp [word_gen_gc_partial_move_data]
    | succ k ih =>
        intro h2a i pa old m dm gs rs
        unfold word_gen_gc_partial_move_data
        by_cases he : h2a = pa
        · simp [he]
        simp only [he, ↓reduceIte, hdecode]
        by_cases hb : word_bit 2 (wordSem.theWord (m h2a))
        · simp [hb, ih]
        · rw [word_gen_gc_partial_move_list_has_fp_ops]
          simp [hb, ih]
  rcases x with ⟨h2a,i,pa,old,m,dm,gs,rs⟩
  simpa [word_gen_gc_partial_move_data, conf'] using hrec n h2a i pa old m dm gs rs

/- HOL4: !n conf x. word_gen_gc_move_data (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) n x =
               word_gen_gc_move_data conf n x -/
theorem word_gen_gc_move_data_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ n conf x, word_gen_gc_move_data (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} n x =
      word_gen_gc_move_data conf n x := by
  intro n conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hdecode : ∀ z : HOL.word α, decode_length conf' z = decode_length conf z := by
    intro z
    cases conf <;> rfl
  have hfuel : ∀ fuel k (h2a i pa ib pb old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)),
      wordGenGcMoveDataFuel fuel k conf' h2a i pa ib pb old m dm =
        wordGenGcMoveDataFuel fuel k conf h2a i pa ib pb old m dm := by
    intro fuel
    induction fuel with
    | zero => intro k h2a i pa ib pb old m dm; simp [wordGenGcMoveDataFuel]
    | succ fuel ih =>
      intro k h2a i pa ib pb old m dm
      unfold wordGenGcMoveDataFuel
      by_cases he : h2a = pa
      · simp [he]
      by_cases hk : k = 0
      · simp [he, hk]
      simp only [he, hk, ↓reduceIte, hdecode]
      by_cases hb : word_bit 2 (wordSem.theWord (m h2a))
      · simp [hb, ih]
      · rw [word_gen_gc_move_list_has_fp_ops]
        simp [hb, ih]
  rcases x with ⟨h2a,i,pa,ib,pb,old,m,dm⟩
  simpa [word_gen_gc_move_data, conf'] using hfuel n n h2a i pa ib pb old m dm

/- HOL4: !n conf x. word_gen_gc_move_refs (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) n x =
               word_gen_gc_move_refs conf n x -/
theorem word_gen_gc_move_refs_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ n conf x, word_gen_gc_move_refs (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} n x =
      word_gen_gc_move_refs conf n x := by
  intro n conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hdecode : ∀ z : HOL.word α, decode_length conf' z = decode_length conf z := by
    intro z
    cases conf <;> rfl
  have hfuel : ∀ fuel k (r2a r1a i pa ib pb old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)),
      wordGenGcMoveRefsFuel fuel k conf' r2a r1a i pa ib pb old m dm =
        wordGenGcMoveRefsFuel fuel k conf r2a r1a i pa ib pb old m dm := by
    intro fuel
    induction fuel with
    | zero => intro k r2a r1a i pa ib pb old m dm; simp [wordGenGcMoveRefsFuel]
    | succ fuel ih =>
      intro k r2a r1a i pa ib pb old m dm
      unfold wordGenGcMoveRefsFuel
      by_cases he : r2a = r1a
      · simp [he]
      by_cases hk : k = 0
      · simp [he, hk]
      simp only [he, hk, ↓reduceIte]
      simp only [hdecode]
      rw [word_gen_gc_move_list_has_fp_ops]
      simp [ih]
  rcases x with ⟨r2a,r1a,i,pa,ib,pb,old,m,dm⟩
  simpa [word_gen_gc_move_refs, conf'] using
    hfuel n n r2a r1a i pa ib pb old m dm

/- HOL4: !n conf x. word_gen_gc_partial_move_ref_list n (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
               word_gen_gc_partial_move_ref_list n conf x -/
theorem word_gen_gc_partial_move_ref_list_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ n conf x, word_gen_gc_partial_move_ref_list (α := α) n {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_partial_move_ref_list n conf x := by
  intro n conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hdecode : ∀ z : HOL.word α, decode_length conf' z = decode_length conf z := by
    intro z
    cases conf <;> rfl
  have hfuel : ∀ fuel k (pb i pa old : HOL.word α)
      (m : HOL.word α → word_loc α) (dm : HOL.set (HOL.word α)) (c : Prop)
      (gs rs re : HOL.word α),
      wordGenGcPartialMoveRefListFuel fuel k conf' pb i pa old m dm c gs rs re =
        wordGenGcPartialMoveRefListFuel fuel k conf pb i pa old m dm c gs rs re := by
    intro fuel
    induction fuel with
    | zero => intro k pb i pa old m dm c gs rs re; simp [wordGenGcPartialMoveRefListFuel]
    | succ fuel ih =>
      intro k pb i pa old m dm c gs rs re
      unfold wordGenGcPartialMoveRefListFuel
      by_cases he : pb = re
      · simp [he]
      by_cases hk : k = 0
      · simp [he, hk]
      simp only [he, hk, ↓reduceIte, hdecode]
      rw [word_gen_gc_partial_move_list_has_fp_ops]
      simp [ih]
  rcases x with ⟨pb,i,pa,old,m,dm,c,gs,rs,re⟩
  simpa [word_gen_gc_partial_move_ref_list, conf'] using
    hfuel n n pb i pa old m dm c gs rs re

/- HOL4: !n conf x. word_gen_gc_move_loop (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) n x =
               word_gen_gc_move_loop conf n x -/
theorem word_gen_gc_move_loop_has_fp_ops {α : Type} (b1 b2 : Prop) :
    ∀ n conf x, word_gen_gc_move_loop (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} n x =
      word_gen_gc_move_loop conf n x := by
  intro n conf x
  let conf' : data_to_word.config := {conf with has_fp_ops := b1, has_fp_tern := b2}
  have hd : ∀ (pax i pa ib pb old : HOL.word α) m dm,
      wordGenGcMoveDataFuel (HOL.dimword α) (HOL.dimword α) conf' pax i pa ib pb old m dm =
        wordGenGcMoveDataFuel (HOL.dimword α) (HOL.dimword α) conf pax i pa ib pb old m dm := by
    intro pax i pa ib pb old m dm
    exact word_gen_gc_move_data_has_fp_ops b1 b2 (HOL.dimword α) conf (pax,i,pa,ib,pb,old,m,dm)
  have hr : ∀ (pb pbx i pa ib old : HOL.word α) m dm,
      wordGenGcMoveRefsFuel (HOL.dimword α) (HOL.dimword α) conf' pb pbx i pa ib pb old m dm =
        wordGenGcMoveRefsFuel (HOL.dimword α) (HOL.dimword α) conf pb pbx i pa ib pb old m dm := by
    intro pb pbx i pa ib old m dm
    exact word_gen_gc_move_refs_has_fp_ops b1 b2 (HOL.dimword α) conf (pb,pbx,i,pa,ib,pb,old,m,dm)
  have hf : ∀ k fuel (pax i pa ib pb pbx old : HOL.word α) m dm,
      wordGenGcMoveLoopFuel fuel k conf' pax i pa ib pb pbx old m dm =
        wordGenGcMoveLoopFuel fuel k conf pax i pa ib pb pbx old m dm := by
    intro k
    induction k with
    | zero =>
        intro fuel pax i pa ib pb pbx old m dm
        unfold wordGenGcMoveLoopFuel
        simp [hd, hr]
    | succ k ih =>
        intro fuel pax i pa ib pb pbx old m dm
        unfold wordGenGcMoveLoopFuel
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ↓reduceIte, Nat.add_sub_cancel, hd, hr]
        simp only [ih]
  rcases x with ⟨pax,i,pa,ib,pb,pbx,old,m,dm⟩
  exact hf n n pax i pa ib pb pbx old m dm

/- HOL4: !x. word_full_gc (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
        word_full_gc conf x -/
theorem word_full_gc_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    ∀ x, word_full_gc (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_full_gc conf x := by
  intro x
  simp [word_full_gc, word_gc_move_roots_has_fp_ops, word_gc_move_loop_has_fp_ops]

/- HOL4: !x. word_gen_gc_partial_full (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
        word_gen_gc_partial_full conf x -/
theorem word_gen_gc_partial_full_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    ∀ x, word_gen_gc_partial_full (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc_partial_full conf x := by
  intro x
  simp [word_gen_gc_partial_full, word_gen_gc_partial,
    word_gen_gc_partial_move_roots_has_fp_ops,
    word_gen_gc_partial_move_ref_list_has_fp_ops,
    word_gen_gc_partial_move_data_has_fp_ops]

/- HOL4: !x. word_gen_gc (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x =
        word_gen_gc conf x -/
theorem word_gen_gc_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    ∀ x, word_gen_gc (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} x =
      word_gen_gc conf x := by
  intro x
  simp [word_gen_gc, word_gen_gc_move_roots_has_fp_ops,
    word_gen_gc_move_loop_has_fp_ops]

/- HOL4: glob_real (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) x y =
   glob_real conf x y -/
theorem glob_real_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop)
    (x : HOL.word α) (y : word_loc α) :
    glob_real {conf with has_fp_ops := b1, has_fp_tern := b2} x y = glob_real conf x y := by
  cases y <;> simp [glob_real, shift_length]

/- HOL4: word_gc_fun (conf with <| has_fp_ops := b1; has_fp_tern := b2 |>) = word_gc_fun conf -/
theorem word_gc_fun_has_fp_ops {α : Type} (conf : data_to_word.config) (b1 b2 : Prop) :
    word_gc_fun (α := α) {conf with has_fp_ops := b1, has_fp_tern := b2} = word_gc_fun conf := by
  funext x
  rcases x with ⟨roots,m,dm,s⟩
  simp only [word_gc_fun, word_gc_fun_assum_has_fp_ops, word_full_gc_has_fp_ops,
    word_gen_gc_partial_full_has_fp_ops, word_gen_gc_has_fp_ops, glob_real_has_fp_ops]

end word_gcFunctions
