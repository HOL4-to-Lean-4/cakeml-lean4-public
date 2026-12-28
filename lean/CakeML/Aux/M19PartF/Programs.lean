import CakeML.Aux.M19PartF.Run

open HOL Classical wordSem data_to_word_memoryProof data_to_word_gcProof
open data_to_word_assign_commonProof
open data_to_word (config adjust_var real_addr shift_length list_Seq Equal_code Equal1_code Compare_code Compare1_code
    Equal_location Equal1_location Compare_location Compare1_location)
open asm (arch_bytes arch_width_bits)
open misc (good_dimindex)
open backendProps (option_le)
open sptree (lookup domain)
open dataSem (eq_code_stack_max)
open data_to_word_assign_blockProof (sane_locals_size)

namespace Aux.M19PartF

variable {α C F : Type} [Nonempty α] [Nonempty C] [Nonempty F]
    {t : wordSem.state α C F} {c : config} {l1 l2 ck wck : Nat}
    {x y z : word α} {B : Option Nat} {p q : wordLang.prog}


open wordLang (prog exp)
variable {l k k' i j : Nat} {a b w : word α} {e : exp}


open wordLang (ShiftN)
open word_gcFunctions (decode_length)
open backend_common (closure_tag partial_app_tag)
open data_to_word (word64_tag)
open int_bitwise (int_or)
variable {r1 r2 : word α}

def bytes (c : config) := Int.ofNat (arch_bytes c.arch_width)
def lenShift (c : config) := arch_width_bits c.arch_width - c.len_size
def cmpCall : prog := .Call none (some Compare_location) [0,2,4] none
def cmpSigned : prog :=
  .If .Equal 2 (.Reg 4) (answer 1) (.If .Less 2 (.Reg 4) (answer 0) (answer 2))

noncomputable def mixA (c : config) : prog :=
  list_Seq [.Assign 1 (.Load (real_addr c 4)),
    .If .Test 1 (.Imm 12)
      (list_Seq [.Assign 6 (ShiftN .Lsr (.Var 1) (lenShift c)),
        .If .Equal 6 (.Imm 0)
          (list_Seq [.Assign 6 (ShiftN .Lsr (.Var 2) 1),
            .Assign 8 (ShiftN .Lsr (.Op .And [.Var 1,.Const (data_to_word.tag_mask c)]) 4),
            cmpCode 6 8]) (answer 0)]) cmpCall]

noncomputable def mixB (c : config) : prog :=
  list_Seq [.Assign 1 (.Load (real_addr c 2)), .If .Test 1 (.Imm 12) (answer 2) cmpCall]

noncomputable def closureCheck (c : config) : prog :=
  list_Seq [.Assign 1 (.Op .And [.Var 21,.Const (int_or (data_to_word.tag_mask c) 2)]),
    .If .Equal 1 (.Imm (Int.ofNat (16*closure_tag+2))) (answer 1) .Skip,
    .If .Equal 1 (.Imm (Int.ofNat (16*partial_app_tag+2))) (answer 1) .Skip]

noncomputable def toListCode (c : config) : prog :=
  list_Seq [.Assign 20 (.Op .Add [.Var 20,.Const (bytes c)]),
    .Assign 40 (.Op .Add [.Var 40,.Const (bytes c)]),
    .Call none (some Equal1_location) [0,6,20,40] none]

noncomputable def tagCode (c : config) : prog :=
  list_Seq [.Assign 23 (ShiftN .Lsr (.Op .And [.Var 21,.Const (data_to_word.tag_mask c)]) 4),
    .Assign 43 (ShiftN .Lsr (.Op .And [.Var 41,.Const (data_to_word.tag_mask c)]) 4),
    .If .Lower 23 (.Imm 10) .Skip (.If .Test 23 (.Imm 1) (answer 2) .Skip),
    .If .Equal 23 (.Reg 43) (cmpCode 6 8) .Skip,
    .If .Equal 6 (.Imm 0) (answer 0) .Skip, .If .Equal 8 (.Imm 0) (answer 2) .Skip,
    cmpCode 23 43]

noncomputable def blocks (c : config) : prog :=
  .Seq (.Assign 6 (ShiftN .Lsr (.Var 21) (lenShift c)))
   (.Seq (.If .Equal 6 (.Imm 0) .Skip (closureCheck c))
    (.Seq (.Assign 8 (ShiftN .Lsr (.Var 41) (lenShift c)))
      (.Seq (.If .Equal 21 (.Reg 41) (toListCode c) .Skip) (tagCode c))))

noncomputable def strCode (c : config) : prog :=
  list_Seq [.If .NotTest 21 (.Imm 16) (answer 2) .Skip,
    .Assign 6 (ShiftN .Lsr (.Var 21) (lenShift c-asm.arch_shift c.arch_width)),
    .Assign 8 (ShiftN .Lsr (.Var 41) (lenShift c-asm.arch_shift c.arch_width)), .Assign 10 (.Var 6),
    .If .Lower 8 (.Reg 6) (.Assign 10 (.Var 8)) .Skip,
    .Assign 20 (.Op .Add [.Var 20,.Const (bytes c)]), .Assign 40 (.Op .Add [.Var 40,.Const (bytes c)]),
    byteLoop c]

noncomputable def w64Code (c : config) : prog :=
  list_Seq [.Assign 1 (.Load (.Op .Add [.Var 20,.Const (bytes c)])),
    .Assign 3 (.Load (.Op .Add [.Var 40,.Const (bytes c)])),
    .If .Equal 1 (.Reg 3) .Skip (cmpCode 1 3),
    (if c.arch_width = .Arch32 then list_Seq [
      .Assign 1 (.Load (.Op .Add [.Var 20,.Const (2*bytes c)])),
      .Assign 3 (.Load (.Op .Add [.Var 40,.Const (2*bytes c)]))] else .Skip), cmpCode 1 3]

noncomputable def otherCode (c : config) : prog :=
  list_Seq [.If .Test 21 (.Imm 4) (answer 2) .Skip,
    .If .Test 21 (.Imm 8) (strCode c) .Skip,
    .Assign 1 (.Op .And [.Var 21,.Const (data_to_word.tag_mask c)]),
    .If .Equal 1 (.Imm (Int.ofNat (4*word64_tag))) (w64Code c) .Skip,cmpCall]

noncomputable def ptrCode (c : config) : prog :=
  .Seq (.Assign 20 (real_addr c 2)) (.Seq (.Assign 40 (real_addr c 4))
    (.Seq (.Assign 21 (.Load (.Var 20))) (.Seq (.Assign 41 (.Load (.Var 40)))
      (.Seq (.If .Test 21 (.Imm 12) (blocks c) .Skip) (otherCode c)))))

theorem eqProgram (c : config) : Equal_code c =
  .Seq (.If .Equal 2 (.Reg 4) (answer 1) .Skip)
   (.Seq (.Assign 1 (.Op .Or [.Var 2,.Var 4]))
    (.Seq (.If .Test 1 (.Imm 1) cmpSigned .Skip)
     (.Seq (.If .Test 2 (.Imm 1) (mixA c) .Skip)
      (.Seq (.If .Test 4 (.Imm 1) (mixB c) .Skip) (ptrCode c))))) := by rfl

def HeapRegs (t : state α C F) (l1 l2 : Nat) (a b r1 r2 : word α) :=
  get_var 0 t = some (Loc l1 l2) ∧ get_var 20 t = some (Word a) ∧ get_var 40 t = some (Word b) ∧
  get_var 21 t = some (Word r1) ∧ get_var 41 t = some (Word r2)

theorem headFacts (hh : word_header c t.store x t.mdomain t.memory = some (a,r1)) :
    get_real_addr c t.store x = some a ∧ t.mdomain a ∧ t.memory a = Word r1 := by
  unfold word_header at hh
  split at hh <;> try contradiction
  split at hh <;> try contradiction
  split at hh <;> try contradiction
  simp at hh
  obtain ⟨rfl,rfl⟩ := hh
  exact ⟨by assumption,not_not.mp (by assumption : ¬¬IN _ t.mdomain),by assumption⟩

theorem getReal (h : Setup c t) (hx : get_var i t = some (Word x))
    (he : get_real_addr c t.store x = some a) : word_exp t (real_addr c i) = some (Word a) := by
  obtain ⟨_,_,hw,hs,_,_,_,_,_,_,hd⟩ := h
  exact get_real_addr_lemma c i t x a ⟨hs,hd,hw,hx,he⟩

theorem haveGood (h : Setup c t) : good_dimindex α := h.2.2.2.2.2.2.2.2.2.2

theorem haveDim (h : Setup c t) : 16 < dimindex α := by
  rcases haveGood h with he|he <;> omega

theorem testImm {p q : prog} (hg : get_var i t = some (Word w)) (n : Nat) (m : Int)
    (hm : m = int_of_num n := by rfl) :
    evaluate (.If .Test i (.Imm m) p q,t) =
      if word_and w (n2w n) = n2w 0 then evaluate (p,t) else evaluate (q,t) := by
  subst m; exact ifTest hg n

end Aux.M19PartF
