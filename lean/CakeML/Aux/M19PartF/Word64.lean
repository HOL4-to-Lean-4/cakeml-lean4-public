import CakeML.Aux.M19PartF.Programs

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

theorem loadAt (hg : get_var i t = some (Word a)) {n : Int} (hn : i2w n = y)
    (hd : IN (word_add a y) t.mdomain) (hm : t.memory (word_add a y) = Word x) :
    evaluate (.Assign j (.Load (.Op .Add [.Var i,.Const n])),t) = (none,set_var j (Word x) t) := by
  apply assignStep
  rw [word_exp,eAdd hg hn]
  change t.mdomain _ at hd
  simp [mem_load,hd,hm]

theorem doubleBytes (h : Setup c t) :
    (i2w (2 * bytes c) : word α) = word_mul (n2w 2) bytes_in_word := by
  rw [show 2 * bytes c = int_of_num (2 * arch_bytes c.arch_width) by simp [bytes,int_of_num]]
  rw [natWord,word_mul,← bytesImm h,show (i2w (Int.ofNat (arch_bytes c.arch_width)) : word α)
    = n2w (arch_bytes c.arch_width) from natWord _]
  exact BitVec.ofNat_mul ..

noncomputable abbrev doubleW {α : Type} : word α := word_mul (n2w 2) bytes_in_word

noncomputable def highResult (t : state α C F) (l d : Nat) (a b : word α) :=
  if ¬IN (word_add a doubleW) t.mdomain ∨ ¬IN (word_add b doubleW) t.mdomain then none
  else match t.memory (word_add a doubleW) with
    | .Word x => match t.memory (word_add b doubleW) with
      | .Word y => some (cmpW x y,l,d)
      | .Loc _ _ => none
    | .Loc _ _ => none

noncomputable def wideResult (c : config) (t : state α C F) (l d : Nat) (a b : word α) :=
  if ¬IN (word_add a bytes_in_word) t.mdomain ∨ ¬IN (word_add b bytes_in_word) t.mdomain then none
  else match t.memory (word_add a bytes_in_word) with
    | .Word x => match t.memory (word_add b bytes_in_word) with
      | .Word y => if x = y ∧ c.arch_width = .Arch32 then highResult t l d a b else some (cmpW x y,l,d)
      | .Loc _ _ => none
    | .Loc _ _ => none

theorem highDone (h : Ready c t l wck B) (h0 : get_var 0 t = some (Loc l1 l2))
    (h20 : get_var 20 t = some (Word a)) (h40 : get_var 40 t = some (Word b))
    (he : highResult t l wck a b = some (z,k,k')) :
    Done t l1 l2 z k B
      (.Seq (list_Seq [.Assign 1 (.Load (.Op .Add [.Var 20,.Const (2*bytes c)])),
        .Assign 3 (.Load (.Op .Add [.Var 40,.Const (2*bytes c)]))]) (cmpCode 1 3)) := by
  unfold highResult at he
  split at he <;> try contradiction
  next hd =>
    split at he <;> try contradiction
    next x hx =>
      split at he <;> try contradiction
      next y hy =>
        cases he
        have ha := not_not.mp (fun hn => hd (Or.inl hn))
        have hb := not_not.mp (fun hn => hd (Or.inr hn))
        let u := set_var 1 (Word x) t
        let v := set_var 3 (Word y) u
        have h40' : get_var 40 u = some (Word b) := regKeep h40
        have hev : evaluate (list_Seq [.Assign 1 (.Load (.Op .Add [.Var 20,.Const (2*bytes c)])),
            .Assign 3 (.Load (.Op .Add [.Var 40,.Const (2*bytes c)]))],t) = (none,v) := by
          simp only [list_Seq]
          rw [seqStep (loadAt h20 (doubleBytes h.1) ha hx)]
          exact loadAt h40' (doubleBytes h.1) hb hy
        have hr : Done v l1 l2 (cmpW x y) l B (cmpCode 1 3) := by
          apply doneCmp (t := v) _ h.2.1 h.2.2.1
          all_goals simp [v,u,wordProps.get_var_set_var,h0]
        obtain ⟨k,p,m,hr,hm,hk⟩ := hr
        exact ⟨_,_,_,(seqStep hev).trans hr,hm,hk⟩

theorem wideDone (h : Ready c t l wck B) (hf : HeapRegs t l1 l2 a b r1 r2)
    (he : wideResult c t l wck a b = some (z,k,k')) :
    Done t l1 l2 z k B (w64Code c) := by
  obtain ⟨h0,h20,h40,_,_⟩ := hf
  unfold wideResult at he
  split at he <;> try contradiction
  next hd =>
    split at he <;> try contradiction
    next x hx =>
      split at he <;> try contradiction
      next y hy =>
        have ha := not_not.mp (fun hn => hd (Or.inl hn))
        have hb := not_not.mp (fun hn => hd (Or.inr hn))
        let u := set_var 1 (Word x) t
        let v := set_var 3 (Word y) u
        have h40' : get_var 40 u = some (Word b) := regKeep h40
        simp only [w64Code,list_Seq]
        apply stepSet (loadAt h20 (bytesImm h.1) ha hx)
        apply stepSet (loadAt h40' (bytesImm h.1) hb hy)
        have hv0 : get_var 0 v = some (Loc l1 l2) := by simp [v,u,wordProps.get_var_set_var,h0]
        have h1 : get_var 1 v = some (Word x) := by simp [v,u,wordProps.get_var_set_var]
        have h3 : get_var 3 v = some (Word y) := regSet ..
        by_cases heq : x = y
        · apply stepSkip ((ifRegs h1 h3).trans ((if_pos heq).trans (skipEv v)))
          split
          · next h32 =>
            rw [if_pos ⟨heq,h32⟩] at he
            apply highDone (t := v) h hv0 _ _ he
            all_goals simp [v,u,wordProps.get_var_set_var,h20,h40]
          · next h64 =>
            rw [if_neg (fun e => h64 e.2)] at he
            cases he
            apply stepSkip (skipEv v)
            exact doneCmp hv0 h.2.1 h.2.2.1 h1 h3
        · rw [if_neg (fun e => heq e.1)] at he
          cases he
          apply finishSeq
          apply via ((ifRegs h1 h3).trans (if_neg heq))
          exact doneCmp hv0 h.2.1 h.2.2.1 h1 h3

end Aux.M19PartF
