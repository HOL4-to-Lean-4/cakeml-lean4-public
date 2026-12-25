import CakeML.Compiler.Backend.WordBignum
import CakeML.Prelude.Multiword
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.TailrecLibrary
import CakeML.Prelude.McMultiwordPrimitives
import CakeML.Prelude.McMultiwordMissing
import CakeML.Aux.M12PartD.WordEval
import CakeML.Aux.M12PartD.Big17

open Classical
noncomputable section
namespace word_bignumProof
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc

/- HOL4: state = <| regs : num |-> 'a word; arrays : address -> ('a word) list; clock : num |> -/
structure state (α : Type) where
  regs : HOL.fmap Nat (HOL.word α)
  arrays : word_bignum.address → List (HOL.word α)
  clock : Nat

instance {α : Type} : Inhabited (state α) :=
  ⟨{regs := HOL.FEMPTY, arrays := fun _ => [], clock := 0}⟩

/- HOL4: state_CASE (state a0 a1 a2) f = f a0 a1 a2 -/
def state_CASE {α β : Type} (s : state α)
    (f : HOL.fmap Nat (HOL.word α) → (word_bignum.address → List (HOL.word α)) → Nat → β) : β :=
  f s.regs s.arrays s.clock

/- HOL4: state_size f0 (state a0 a1 a2) = 1 + (fmap_size (λk. 0) (λv. 1 + w2n v) a0 + a2) -/
def state_size {α : Type} (_ : α → Nat) (s : state α) : Nat :=
  1 + (HOL.fmap_size (fun _ => 0) (fun v => 1 + HOL.w2n v) s.regs + s.clock)

private abbrev state_repr (α : Type) :=
  HOL.fmap Nat (HOL.word α) × (word_bignum.address → List (HOL.word α)) × Nat

/- HOL4: (∀a. state_ABS (state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_REP (state_ABS r) = r -/
opaque state_bij {α : Type} : HOL.Aux.DatatypeBijection (state_repr α) (state α) := {
  abs := fun (regs,arrays,clock) => ⟨regs,arrays,clock⟩
  rep := fun s => (s.regs,s.arrays,s.clock)
  abs_rep := by intro s; cases s; rfl
  rep_abs := by intro r; rcases r with ⟨regs,arrays,clock⟩; rfl
}

/- HOL4: word_bignumProof$state_ABS -/
def state_ABS {α : Type} := (state_bij (α := α)).abs
/- HOL4: word_bignumProof$state_REP -/
def state_REP {α : Type} := (state_bij (α := α)).rep
/- HOL4: state_CONS = state_ABS -/
abbrev state_CONS {α : Type} := state_ABS (α := α)

namespace state
/- HOL4: (state f f0 n with regs updated_by f1) = state (f1 f) f0 n -/
def regs_fupd {α : Type} (f : HOL.fmap Nat (HOL.word α) → HOL.fmap Nat (HOL.word α))
    (s : state α) : state α := {s with regs := f s.regs}
/- HOL4: (state f f0 n with arrays updated_by f1) = state f (f1 f0) n -/
def arrays_fupd {α : Type}
    (f : (word_bignum.address → List (HOL.word α)) → (word_bignum.address → List (HOL.word α)))
    (s : state α) : state α := {s with arrays := f s.arrays}
/- HOL4: (state f f0 n with clock updated_by f1) = state f f0 (f1 n) -/
def clock_fupd {α : Type} (f : Nat → Nat) (s : state α) : state α := {s with clock := f s.clock}
end state

/- HOL4: eval_exp leaves unmatched expression forms unspecified -/
opaque eval_exp_unspecified {α : Type} (s : state α) (e : wordLang.exp) : HOL.word α

/- HOL4:
  eval_exp s (Const w) = i2w w /\
  eval_exp s (Var v) = s.regs ' v /\
  eval_exp s (Op Add [x1;x2]) = eval_exp s x1 + eval_exp s x2 /\
  eval_exp s (Op Sub [x1;x2]) = eval_exp s x1 - eval_exp s x2 /\
  eval_exp s (Op And [x1;x2]) = word_and (eval_exp s x1) (eval_exp s x2) /\
  eval_exp s (Op Or [x1;x2]) = word_or (eval_exp s x1) (eval_exp s x2) /\
  eval_exp s (Op Xor [x1;x2]) = word_xor (eval_exp s x1) (eval_exp s x2) /\
  eval_exp s (Shift Lsl x1 x2) = eval_exp s x1 << (w2n (eval_exp s x2)) /\
  eval_exp s (Shift Asr x1 x2) = eval_exp s x1 >> (w2n (eval_exp s x2)) /\
  eval_exp s (Shift Lsr x1 x2) = eval_exp s x1 >>> (w2n (eval_exp s x2)) /\
  eval_exp s (Shift Ror x1 x2) = word_ror (eval_exp s x1) (w2n (eval_exp s x2)) -/
def eval_exp {α : Type} (s : state α) : wordLang.exp → HOL.word α
  | .Const w => HOL.i2w w
  | .Var v => HOL.FAPPLY s.regs v
  | .Op .Add [x,y] => eval_exp s x + eval_exp s y
  | .Op .Sub [x,y] => eval_exp s x - eval_exp s y
  | .Op .And [x,y] => eval_exp s x &&& eval_exp s y
  | .Op .Or [x,y] => eval_exp s x ||| eval_exp s y
  | .Op .Xor [x,y] => eval_exp s x ^^^ eval_exp s y
  | .Shift .Lsl x y => HOL.word_lsl (eval_exp s x) (HOL.w2n (eval_exp s y))
  | .Shift .Asr x y => HOL.word_asr (eval_exp s x) (HOL.w2n (eval_exp s y))
  | .Shift .Lsr x y => HOL.word_lsr (eval_exp s x) (HOL.w2n (eval_exp s y))
  | .Shift .Ror x y => HOL.word_ror (eval_exp s x) (HOL.w2n (eval_exp s y))
  | e => eval_exp_unspecified s e
/- HOL4:
  (eval_exp_pre s (Const w) <=> T) /\
  (eval_exp_pre s (Var v) <=> v IN FDOM s.regs) /\
  (eval_exp_pre s (Op _ [x;y]) <=> eval_exp_pre s x /\ eval_exp_pre s y) /\
  (eval_exp_pre s (Shift sh x1 x2) <=>
     eval_exp_pre s x1 /\ eval_exp_pre s x2 ∧ (w2n (eval_exp s x2) < 32)) /\
  (eval_exp_pre s _ <=> F) -/
def eval_exp_pre {α : Type} (s : state α) : wordLang.exp → Prop
  | .Const _ => True | .Var v => HOL.FDOM s.regs v
  | .Op _ [x,y] => eval_exp_pre s x ∧ eval_exp_pre s y
  | .Shift _ x y => eval_exp_pre s x ∧ eval_exp_pre s y ∧ HOL.w2n (eval_exp s y) < 32
  | _ => False
/- HOL4: (eval_ri_pre s (Reg r) <=> eval_exp_pre (s:'a state) (Var r)) /\
  (eval_ri_pre s (Imm (w:int)) <=> T) -/
def eval_ri_pre {α : Type} (s : state α) : reg_imm → Prop | .Reg r => eval_exp_pre s (.Var r) | .Imm _ => True
/- HOL4: eval_ri s (Reg r) = eval_exp s (Var r) /\
  eval_ri s (Imm w) = i2w w -/
def eval_ri {α : Type} (s : state α) : reg_imm → HOL.word α | .Reg r => eval_exp s (.Var r) | .Imm w => HOL.i2w w
/- HOL4: dec_clock s = s with clock := s.clock - 1 -/
def dec_clock {α : Type} (s : state α) := { s with clock := s.clock - 1 }
/- HOL4: reg_write v NONE (s:'a state) = s with regs := s.regs \\ v /\
  reg_write n (SOME v) s = s with regs := s.regs |+ (n,v) -/
def reg_write {α : Type} (v : Nat) (x : Option (HOL.word α)) (s : state α) :=
  { s with regs := match x with | none => HOL.fdomsub s.regs v | some w => HOL.FUPDATE s.regs (v,w) }
/- HOL4: delete_vars [] s = s /\
  delete_vars (v::vs) s = reg_write v NONE (delete_vars vs s) -/
def delete_vars {α : Type} : List Nat → state α → state α | [],s => s | v::vs,s => reg_write v none (delete_vars vs s)
/- HOL4: array_write n v s = s with arrays := (n =+ v) s.arrays -/
def array_write {α : Type} (n : word_bignum.address) (v : List (HOL.word α)) (s : state α) := { s with arrays := HOL.UPDATE n v s.arrays }
/- HOL4: clock_write l s = s with clock := l -/
def clock_write {α : Type} (l : Nat) (s : state α) := { s with clock := l }
/- HOL4: (copy_vars [] s t = SOME t) /\
  (copy_vars (n::ns) s t =
     case FLOOKUP s n of
     | NONE => NONE
     | SOME x => copy_vars ns s (reg_write n (SOME x) t)) -/
def copy_vars {α : Type} : List Nat → HOL.fmap Nat (HOL.word α) → state α → Option (state α)
  | [], _, t => some t
  | n::ns, s, t => match HOL.FLOOKUP s n with | none => none | some x => copy_vars ns s (reg_write n (some x) t)

/- HOL4 library: asm$word_cmp -/
def cmp_words {α : Type} (c : asm.cmp) (x y : HOL.word α) : Prop :=
  asm.word_cmp c x y

/- HOL4: Inductive eval:
  (!r s. Eval r s Skip (INR (s:'a state))) /\
  (!r s. Eval r s Continue (INL s)) /\
  (!r vs s. Eval r s (Delete vs) (INR (delete_vars vs (s:'a state)))) /\
  (!r s x n.
     eval_exp_pre s x ==>
     Eval r s (Assign n x) (INR (reg_write n (SOME (eval_exp s x)) s))) /\
  (!r s1 s2 s3 p1 p2.
     Eval r s1 p1 (INR s2) /\ Eval r s2 p2 s3 ==>
     Eval r s1 (Seq p1 p2) s3) /\
  (!rec s1 c r ri p1 p2 s2.
     r IN FDOM s1.regs /\ eval_ri_pre s1 ri /\
     Eval rec s1 (if word_cmp c (eval_exp s1 (Var r)) (eval_ri s1 ri)
              then p1 else p2) s2 ==>
     Eval rec s1 (If c r ri p1 p2) s2) /\
  (!rec s r i a w.
     (FLOOKUP s.regs i = SOME w) /\
     w2n w < LENGTH (s.arrays a) ==>
     Eval rec s (Load r i a) (INR (reg_write r (SOME (EL (w2n w) (s.arrays a))) s))) /\
  (!rec s r i w wr.
     (FLOOKUP s.regs i = SOME w) /\ (FLOOKUP s.regs r = SOME wr) /\
     w2n w < LENGTH (s.arrays Out) ==>
     Eval rec s (Store r i) (INR (array_write Out (LUPDATE wr (w2n w) (s.arrays Out)) s))) /\
  (!r s.
     Eval r s Swap (INR (array_write In1 (s.arrays In2)
                      (array_write In2 (s.arrays In1) s)))) /\
  (!r s r1 r2.
     n3 IN FDOM s.regs /\ eval_ri_pre s n4 /\ eval_ri_pre s n5 /\
     (eval_ri s n5 <> 0w ==> eval_ri s n5 = 1w) /\ n1 <> n2 /\
     (single_add_word (s.regs ' n3) (eval_ri s n4) (eval_ri s n5) = (r1,r2)) ==>
     Eval r s (Add n1 n2 n3 n4 n5)
      (INR (reg_write n1 (SOME r1) (reg_write n2 (SOME r2) s)))) /\
  (!r s n1 n2 n3 n4 n5 r1 r2.
     n3 IN FDOM s.regs /\ eval_ri_pre s n4 /\ eval_ri_pre s n5 /\
     (eval_ri s n5 <> 0w ==> eval_ri s n5 = 1w) /\ n1 <> n2 /\
     (single_sub_word (s.regs ' n3) (eval_ri s n4) (eval_ri s n5) = (r1,r2)) ==>
     Eval r s (Sub n1 n2 n3 n4 n5)
      (INR (reg_write n1 (SOME r1) (reg_write n2 (SOME r2) s)))) /\
  (!r s n1 n2 n3 n4.
     n3 IN FDOM s.regs /\ n4 IN FDOM s.regs /\ n1 <> n2 ==>
     Eval r s (Mul n1 n2 n3 n4)
      (INR (reg_write n1 (SOME (FST (single_mul (s.regs ' n3) (s.regs ' n4) 0w)))
           (reg_write n2 (SOME (SND (single_mul (s.regs ' n3) (s.regs ' n4) 0w))) s)))) /\
  (!r s n1 n2 n3 n4 n5.
     n3 IN FDOM s.regs /\ n4 IN FDOM s.regs /\ n5 IN FDOM s.regs /\ n1 <> n2 /\
     single_div_pre (s.regs ' n3) (s.regs ' n4) (s.regs ' n5) ==>
     Eval r s (Div n1 n2 n3 n4 n5)
      (INR (reg_write n1 (SOME (FST (single_div (s.regs ' n3) (s.regs ' n4) (s.regs ' n5))))
           (reg_write n2 (SOME (SND (single_div (s.regs ' n3) (s.regs ' n4) (s.regs ' n5)))) s)))) /\
  (!r s1 p vs s2 rec.
     Eval (if rec then SOME p else NONE) (delete_vars vs (dec_clock s1))
       (LoopBody p) (INR s2) /\ s1.clock <> 0 ==>
     Eval r s1 (Loop rec vs p) (INR s2)) /\
  (!s1 save_regs vs p s2 s3.
     Eval (SOME p) (delete_vars vs (dec_clock s1)) (LoopBody p) (INR s2) /\
     copy_vars save_regs s1.regs s2 = SOME s3 /\
     s1.clock <> 0 ==>
     Eval (SOME p) s1 (Rec save_regs vs) (INR s3)) /\
  (!r s1 p s2.
     Eval r s1 p (INR s2) ==>
     Eval r s1 (LoopBody p) (INR s2)) /\
  (!r s1 s2 s3 p.
     Eval r s1 p (INL s2) /\ s2.clock <> 0 /\
     Eval r (dec_clock s2) (LoopBody p) (INR s3) ==>
     Eval r s1 (LoopBody p) (INR s3)) -/
inductive Eval {α : Type} : Option word_bignum.mini → state α → word_bignum.mini → Sum (state α) (state α) → Prop where
  | skip : Eval r s .Skip (.inr s)
  | continue : Eval r s .Continue (.inl s)
  | delete (vs : List Nat) : Eval r s (.Delete vs) (.inr (delete_vars vs s))
  | assign (n : Nat) (x : wordLang.exp) : eval_exp_pre s x →
      Eval r s (.Assign n x) (.inr (reg_write n (some (eval_exp s x)) s))
  | seq (p1 p2 : word_bignum.mini) (s2 : state α) (s3 : Sum (state α) (state α)) :
      Eval r s p1 (.inr s2) → Eval r s2 p2 s3 → Eval r s (.Seq p1 p2) s3
  | if_ (rec : Option word_bignum.mini) (c : asm.cmp) (n : Nat) (ri : reg_imm)
      (p1 p2 : word_bignum.mini) (s2 : Sum (state α) (state α)) :
      HOL.FDOM s.regs n → eval_ri_pre s ri →
      Eval rec s (if cmp_words c (eval_exp s (.Var n)) (eval_ri s ri) then p1 else p2) s2 →
      Eval rec s (.If c n ri p1 p2) s2
  | load (rec : Option word_bignum.mini) (r i : Nat) (a : word_bignum.address) (w : HOL.word α) :
      HOL.FLOOKUP s.regs i = some w → w2n w < (s.arrays a).length →
      Eval rec s (.Load r i a) (.inr (reg_write r (some (HOL.EL (w2n w) (s.arrays a))) s))
  | store (rec : Option word_bignum.mini) (r i : Nat) (w wr : HOL.word α) :
      HOL.FLOOKUP s.regs i = some w → HOL.FLOOKUP s.regs r = some wr →
      w2n w < (s.arrays .Out).length →
      Eval rec s (.Store r i) (.inr (array_write .Out (HOL.LUPDATE wr (w2n w) (s.arrays .Out)) s))
  | swap : Eval r s .Swap (.inr (array_write .In1 (s.arrays .In2)
      (array_write .In2 (s.arrays .In1) s)))
  | add (n1 n2 n3 : Nat) (r4 r5 : reg_imm) (r1 r2 : HOL.word α) :
      HOL.FDOM s.regs n3 → eval_ri_pre s r4 → eval_ri_pre s r5 →
      (eval_ri s r5 ≠ n2w 0 → eval_ri s r5 = n2w 1) → n1 ≠ n2 →
      HOL.single_add_word (HOL.FAPPLY s.regs n3) (eval_ri s r4) (eval_ri s r5) = (r1,r2) →
      Eval r s (.Add n1 n2 n3 r4 r5)
        (.inr (reg_write n1 (some r1) (reg_write n2 (some r2) s)))
  | sub (n1 n2 n3 : Nat) (r4 r5 : reg_imm) (r1 r2 : HOL.word α) :
      HOL.FDOM s.regs n3 → eval_ri_pre s r4 → eval_ri_pre s r5 →
      (eval_ri s r5 ≠ n2w 0 → eval_ri s r5 = n2w 1) → n1 ≠ n2 →
      HOL.single_sub_word (HOL.FAPPLY s.regs n3) (eval_ri s r4) (eval_ri s r5) = (r1,r2) →
      Eval r s (.Sub n1 n2 n3 r4 r5)
        (.inr (reg_write n1 (some r1) (reg_write n2 (some r2) s)))
  | mul (n1 n2 n3 n4 : Nat) : HOL.FDOM s.regs n3 → HOL.FDOM s.regs n4 → n1 ≠ n2 →
      Eval r s (.Mul n1 n2 n3 n4)
        (.inr (reg_write n1 (some (HOL.single_mul (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (n2w 0)).1)
          (reg_write n2 (some (HOL.single_mul (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (n2w 0)).2) s)))
  | div (n1 n2 n3 n4 n5 : Nat) : HOL.FDOM s.regs n3 → HOL.FDOM s.regs n4 → HOL.FDOM s.regs n5 → n1 ≠ n2 →
      HOL.single_div_pre (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5) →
      Eval r s (.Div n1 n2 n3 n4 n5)
        (.inr (reg_write n1 (some (HOL.single_div (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)).1)
          (reg_write n2 (some (HOL.single_div (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)).2) s)))
  | loop (recflag : Prop) (vs : List Nat) (p : word_bignum.mini) (s2 : state α) :
      Eval (if recflag then some p else none) (delete_vars vs (dec_clock s)) (.LoopBody p) (.inr s2) →
      s.clock ≠ 0 → Eval r s (.Loop recflag vs p) (.inr s2)
  | rec_case (save_regs vs : List Nat) (p : word_bignum.mini) (s2 s3 : state α) :
      Eval (some p) (delete_vars vs (dec_clock s)) (.LoopBody p) (.inr s2) →
      copy_vars save_regs s.regs s2 = some s3 → s.clock ≠ 0 →
      Eval (some p) s (.Rec save_regs vs) (.inr s3)
  | loop_body (p : word_bignum.mini) (s2 : state α) : Eval r s p (.inr s2) →
      Eval r s (.LoopBody p) (.inr s2)
  | loop_continue (p : word_bignum.mini) (s2 s3 : state α) :
      Eval r s p (.inl s2) → s2.clock ≠ 0 → Eval r (dec_clock s2) (.LoopBody p) (.inr s3) →
      Eval r s (.LoopBody p) (.inr s3)

/- HOL4: code_subset (n1,cs1) (n2,cs2) ⇔ ∀n v. ALOOKUP cs1 n = SOME v ⇒ ALOOKUP cs2 n = SOME v -/
def code_subset {κ α β γ : Type} (x : α × List (κ × β)) (y : γ × List (κ × β)) : Prop :=
  ∀ n v, HOL.ALOOKUP x.2 n = some v → HOL.ALOOKUP y.2 n = some v
/- HOL4: array_rel arr v1 v2 v3 m dm frame =
    ?a1 a2 a3 rest1 rest2.
      v1 = SOME (Word a1) /\
      v2 = SOME (Word a2) /\
      v3 = SOME (Word a3) /\
      (word_list a1 (MAP Word (arr In1)) *
       word_list a3 (MAP Word (arr Out)) * rest1) (fun2set (m,dm)) /\
      (word_list a2 (MAP Word (arr In2)) *
       word_list a3 (MAP Word (arr Out)) * rest2) (fun2set (m,dm)) /\
      (word_list a3 (MAP Word (arr Out)) * frame) (fun2set (m,dm)) -/
def array_rel {α β : Type} (arr : word_bignum.address → List (HOL.word β)) (v1 v2 v3 : Option (word_loc α)) (m : HOL.word α → word_loc β) (dm : HOL.set (HOL.word α)) (frame : HOL.set (HOL.set (HOL.word α × word_loc β))) : Prop :=
  ∃ a1 a2 a3 rest1 rest2,
    v1 = some (.Word a1) ∧ v2 = some (.Word a2) ∧ v3 = some (.Word a3) ∧
    set_sep.STAR (set_sep.STAR (misc.word_list a1 (arr .In1 |>.map word_loc.Word)) (misc.word_list a3 (arr .Out |>.map word_loc.Word))) rest1 (set_sep.fun2set (m,dm)) ∧
    set_sep.STAR (set_sep.STAR (misc.word_list a2 (arr .In2 |>.map word_loc.Word)) (misc.word_list a3 (arr .Out |>.map word_loc.Word))) rest2 (set_sep.fun2set (m,dm)) ∧
    set_sep.STAR (misc.word_list a3 (arr .Out |>.map word_loc.Word)) frame (set_sep.fun2set (m,dm))

/- HOL4: code_rel bits cs code <=>
    !prog n p2.
       ALOOKUP (SND cs) prog = SOME (n,p2) ==>
       ?cs1 l2 i2 cs2.
         compile bits n 2 1 cs1 prog = (p2,l2,i2,cs2) /\
         (?md. lookup n code = SOME (1n,Seq p2 (Return 0 [0]),md)) /\
         code_subset cs2 cs -/
def code_rel {β δ : Type} (bits : Nat) (cs : β × List (word_bignum.mini × Nat × wordLang.prog)) (code : HOL.num_map (Nat × wordLang.prog × δ)) : Prop :=
  ∀ prog n p2, HOL.ALOOKUP cs.2 prog = some (n,p2) → ∃ cs1 l2 i2 cs2,
    word_bignum.compile bits n 2 1 cs1 prog = (p2,l2,i2,cs2) ∧ (∃ md, sptree.lookup n code = some (1,p2.Seq (.Return 0 [0]),md)) ∧ code_subset cs2 cs

/- HOL4: div_code_assum (:'a) (:'ffi) (:'c) code =
    !(t1:('a,'c,'ffi) wordSem$state) n l i0 i1 i2 i3 i4 w3 w4 w5 ret_val.
      0 < i0 /\ 0 < i1 /\ 0 < i2 /\ 0 < i3 /\ 0 < i4 /\
      ALL_DISTINCT [i0;i1;i2;i3;i4] /\
      t1.code = code /\ t1.termdep <> 0 /\
      get_var 0 t1 = SOME ret_val /\ single_div_pre w3 w4 w5 ==>
      ?max.
        evaluate
          (DivCode n l i0 i1 i2 i3 i4,
           t1 with locals :=
                insert i2 (Word w3) (insert i3 (Word w4) (insert i4 (Word w5)
                  t1.locals))) =
        (NONE,
          let (w1,w2) = single_div w3 w4 w5 in
            (set_var 0 ret_val o set_var i1 (Word w2) o
             set_var i0 (Word w1) o set_store (Temp 28w) (Word w2)) (t1
            with <| permute := (λn. t1.permute (n + 1)) ;
                    locals := LN;
                    stack_max := max |> )) -/
def div_code_assum (α F C : Type) (code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop :=
  ∀ (t1 : wordSem.state α C F) (n l i0 i1 i2 i3 i4 : Nat)
      (w3 w4 w5 : HOL.word α) (ret_val : wordSem.word_loc α),
    0 < i0 ∧ 0 < i1 ∧ 0 < i2 ∧ 0 < i3 ∧ 0 < i4 ∧
    HOL.ALL_DISTINCT [i0,i1,i2,i3,i4] ∧ t1.code = code ∧ t1.termdep ≠ 0 ∧
    get_var 0 t1 = some ret_val ∧ HOL.single_div_pre w3 w4 w5 →
    ∃ maximum : Option Nat,
      wordSem.evaluate
        (word_bignum.DivCode n l i0 i1 i2 i3 i4,
         {t1 with locals := (sptree.insert i2 (.Word w3)
           (sptree.insert i3 (.Word w4) (sptree.insert i4 (.Word w5) t1.locals)))}) =
      (none,
       let (w1,w2) := HOL.single_div w3 w4 w5
       wordSem.set_var 0 ret_val (wordSem.set_var i1 (.Word w2)
         (wordSem.set_var i0 (.Word w1) (wordSem.set_store (.Temp (HOL.n2w 28)) (.Word w2)
           {t1 with permute := (fun n => t1.permute (n + 1)), locals := HOL.LN,
                    stack_max := maximum}))))

/- HOL4: state_rel s (t:('a,'c,'ffi) wordSem$state) cs t0 frame <=>
    s.clock = t.clock /\
    array_rel s.arrays (FLOOKUP t.store TempIn1)
                       (FLOOKUP t.store TempIn2)
                       (FLOOKUP t.store TempOut) t.memory t.mdomain frame /\
    (!a v.
       FLOOKUP s.regs a = SOME v ==>
       a < 25 /\
       FLOOKUP t.store (Temp (n2w a)) = SOME (Word v)) /\
    code_rel (dimindex(:'a)) cs t.code /\
    div_code_assum (:'a) (:'ffi) (:'c) t.code /\
    t.termdep <> 0 /\
    t0.gc_fun = t.gc_fun /\
    t0.handler = t.handler /\
    t0.termdep = t.termdep /\
    t0.code = t.code /\
    t0.be = t.be /\
    t0.ffi = t.ffi /\
    t0.compile = t.compile /\
    t0.compile_oracle = t.compile_oracle /\
    t0.code_buffer = t.code_buffer /\
    t0.data_buffer = t.data_buffer /\
    t0.stack_limit = t.stack_limit /\
    t0.stack_size = t.stack_size  /\
    FLOOKUP t.store TempOut = FLOOKUP t0.store TempOut /\
    (!n. (!r. n <> Temp r) ==> FLOOKUP t.store n = FLOOKUP t0.store n) -/
def state_rel {α C F β : Type} (s : state α) (t : wordSem.state α C F)
    (cs : β × List (word_bignum.mini × Nat × wordLang.prog)) (t0 : wordSem.state α C F)
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) : Prop :=
  s.clock = t.clock ∧
  array_rel s.arrays (HOL.FLOOKUP t.store TempIn1) (HOL.FLOOKUP t.store TempIn2)
    (HOL.FLOOKUP t.store TempOut) t.memory t.mdomain frame ∧
  (∀ a v, HOL.FLOOKUP s.regs a = some v →
    a < 25 ∧ HOL.FLOOKUP t.store (.Temp (HOL.n2w a)) = some (.Word v)) ∧
  code_rel (HOL.dimindex α) cs t.code ∧ div_code_assum α F C t.code ∧ t.termdep ≠ 0 ∧
  t0.gc_fun = t.gc_fun ∧ t0.handler = t.handler ∧ t0.termdep = t.termdep ∧
  t0.code = t.code ∧ t0.be = t.be ∧ t0.ffi = t.ffi ∧ t0.compile = t.compile ∧
  t0.compile_oracle = t.compile_oracle ∧ t0.code_buffer = t.code_buffer ∧
  t0.data_buffer = t.data_buffer ∧ t0.stack_limit = t.stack_limit ∧ t0.stack_size = t.stack_size ∧
  HOL.FLOOKUP t.store TempOut = HOL.FLOOKUP t0.store TempOut ∧
  (∀ n, (∀ r, n ≠ .Temp r) → HOL.FLOOKUP t.store n = HOL.FLOOKUP t0.store n)
/- HOL4: Overload max_var_name[local] = ``25n`` -/
abbrev max_var_name : Nat := 25

def exp_ok : wordLang.exp → Prop | .Var i => i < 25 | .Const _ => True | .Op _ [x,y] => exp_ok x ∧ exp_ok y | .Shift _ e _ => exp_ok e | _ => False
def syntax_ok_aux : word_bignum.mini → Prop
  | .Loop _ _ body => syntax_ok_aux body
  | .LoopBody _ => False
  | .Seq p q => syntax_ok_aux p ∧ syntax_ok_aux q
  | .Assign n e => n < 25 ∧ exp_ok e
  | .Load n m _ | .Store n m => n < 25 ∧ m < 25
  | .If _ n ri p q => n < 25 ∧ (match ri with | .Reg r => r < 25 | .Imm _ => True) ∧ syntax_ok_aux p ∧ syntax_ok_aux q
  | .Add n1 n2 n3 r4 r5 | .Sub n1 n2 n3 r4 r5 => n1 < 25 ∧ n2 < 25 ∧ n3 < 25 ∧ (match r4 with | .Reg r => r < 25 | .Imm _ => True) ∧ (match r5 with | .Reg r => r < 25 | .Imm _ => True)
  | .Mul n1 n2 n3 n4 => n1 < 25 ∧ n2 < 25 ∧ n3 < 25 ∧ n4 < 25
  | .Div n1 n2 n3 n4 n5 => n1 < 25 ∧ n2 < 25 ∧ n3 < 25 ∧ n4 < 25 ∧ n5 < 25
  | .Rec ns _ => HOL.ALL_DISTINCT ns ∧ ∀ n, n ∈ ns → n < 25
  | _ => True
def syntax_ok : word_bignum.mini → Prop
  | .LoopBody body => syntax_ok_aux body
  | p => syntax_ok_aux p
/- HOL4: list_update [] ys t = t /\ list_update (x::xs) (y::ys) t = insert x y (list_update xs ys t) /\ list_update (x::xs) [] t = insert x ARB (list_update xs [] t) -/
def list_update {α : Type} [Nonempty α] : List Nat → List α → HOL.num_map α → HOL.num_map α
  | [], _, t => t
  | x :: xs, y :: ys, t => sptree.insert x y (list_update xs ys t)
  | x :: xs, [], t => sptree.insert x HOL.ARB (list_update xs [] t)
def list_store {α : Type} [Nonempty α] : List Nat → List α → HOL.fmap store_name α → HOL.fmap store_name α
  | [], _, s => s
  | x :: xs, ys, s => HOL.FUPDATE (list_store xs (HOL.TL ys) s) (.Temp (HOL.n2w x), HOL.HD ys)
def good_code {β : Type} (bits : Nat) (cs3 : β × List (word_bignum.mini × Nat × wordLang.prog)) : Prop :=
  ∀ prog n p2, (prog,n,p2) ∈ cs3.2 → ∃ cs1 l2 i2 cs2, word_bignum.compile bits n 2 1 cs1 prog = (p2,l2,i2,cs2) ∧ code_subset cs2 cs3
def Corr {α : Type} (prog : word_bignum.mini) (s : state α) (s1 : Sum (state α) (state α)) (p : Prop) : Prop := p → Eval none s prog s1
def loop_app {α β γ : Type} (f : β → Sum (state α) γ) (g : β → Prop) (x : β) :
    (Sum (state α) γ) × Prop :=
  match f x with
  | .inl s => ((Sum.inl (dec_clock s) : Sum (state α) γ), g x ∧ s.clock ≠ 0)
  | .inr s => ((Sum.inr s : Sum (state α) γ), g x)
def tick_before {α : Type} (vs : List Nat) (f : state α → state α × Prop) (s : state α) :=
  if s.clock = 0 then (s, False) else f (delete_vars vs (dec_clock s))

/- HOL4: ∀s. mc_sub1_raw_pre s ⇔
  6 ∈ FDOM s.regs ∧ if s.regs⟨6⟩ = 0w then T else (let r6 = s.regs⟨6⟩ + -1w in T) -/
def mc_sub1_raw_pre {α : Type} (s : state α) : Prop := HOL.FDOM s.regs 6

/- HOL4: ∀s. mc_sub1_raw s =
  if s.regs⟨6⟩ = 0w then INR (delete_vars [] (reg_write 6 (SOME s.regs⟨6⟩) s))
  else (let r6 = s.regs⟨6⟩ + -1w in INR (reg_write 6 (SOME r6) s)) -/
def mc_sub1_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 6 = HOL.n2w 0 then
    .inr (delete_vars [] (reg_write 6 (some (HOL.FAPPLY s.regs 6)) s))
  else .inr (reg_write 6 (some (HOL.FAPPLY s.regs 6 + -HOL.n2w 1)) s)

/- HOL4: ∀s. mc_single_mul_raw_pre s ⇔
  ((2 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  (let r2 = SND (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w);
       r0 = FST (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w)
   in 0 ≠ 2 ∧
     (let r4 = SND (single_add_word r0 s.regs⟨1⟩ 0w);
          r0 = FST (single_add_word r0 s.regs⟨1⟩ 0w)
      in 0 ≠ 4 ∧ (let r2 = FST (single_add_word r2 0w r4) in (r4 ≠ 0w ⇒ r4 = 1w) ∧ 2 ≠ 4))) -/
def mc_single_mul_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
  (let r0 := (HOL.single_mul (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 2) (HOL.n2w 0)).1
   let r4 := (HOL.single_add_word r0 (HOL.FAPPLY s.regs 1) (HOL.n2w 0)).2
   (0 : Nat) ≠ 2 ∧ (0 : Nat) ≠ 4 ∧
     (r4 ≠ HOL.n2w 0 → r4 = HOL.n2w 1) ∧ (2 : Nat) ≠ 4)

/- HOL4: ∀s. mc_single_mul_raw s =
  (let r2 = SND (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w);
       r0 = FST (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w);
       r4 = SND (single_add_word r0 s.regs⟨1⟩ 0w);
       r0 = FST (single_add_word r0 s.regs⟨1⟩ 0w);
       r2 = FST (single_add_word r2 0w r4)
   in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
        (reg_write 2 (SOME r2) (reg_write 4 NONE s))))) -/
def mc_single_mul_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r0,r2) := HOL.single_mul (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 2) (HOL.n2w 0)
  let (r0,r4) := HOL.single_add_word r0 (HOL.FAPPLY s.regs 1) (HOL.n2w 0)
  let r2 := (HOL.single_add_word r2 (HOL.n2w 0) r4).1
  .inr (reg_write 0 (some r0) (reg_write 1 (some (HOL.FAPPLY s.regs 1))
    (reg_write 2 (some r2) (reg_write 4 none s))))

/- HOL4: ∀s. mc_single_mul_add_raw_pre s ⇔
  (((2 ∈ FDOM s.regs ∧ 3 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  (let r2 = SND (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w);
       r0 = FST (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w)
   in 0 ≠ 2 ∧
     (let r4 = SND (single_add_word r0 s.regs⟨1⟩ 0w);
          r0 = FST (single_add_word r0 s.regs⟨1⟩ 0w)
      in 0 ≠ 4 ∧
        (let r2 = FST (single_add_word r2 0w r4)
         in (r4 ≠ 0w ⇒ r4 = 1w) ∧ 2 ≠ 4 ∧
           (let r4 = SND (single_add_word r0 s.regs⟨3⟩ 0w);
                r0 = FST (single_add_word r0 s.regs⟨3⟩ 0w)
            in 0 ≠ 4 ∧ (let r2 = FST (single_add_word r2 0w r4) in (r4 ≠ 0w ⇒ r4 = 1w) ∧ 2 ≠ 4))))) -/
def mc_single_mul_add_raw_pre {α : Type} (s : state α) : Prop :=
  (((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
  (let r0 := (HOL.single_mul (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 2) (HOL.n2w 0)).1
   let (r0,r4) := HOL.single_add_word r0 (HOL.FAPPLY s.regs 1) (HOL.n2w 0)
   (0 : Nat) ≠ 2 ∧ (0 : Nat) ≠ 4 ∧
     (r4 ≠ HOL.n2w 0 → r4 = HOL.n2w 1) ∧ (2 : Nat) ≠ 4 ∧
     (let r4 := (HOL.single_add_word r0 (HOL.FAPPLY s.regs 3) (HOL.n2w 0)).2
      (0 : Nat) ≠ 4 ∧ (r4 ≠ HOL.n2w 0 → r4 = HOL.n2w 1) ∧ (2 : Nat) ≠ 4))

/- HOL4: ∀s. mc_single_mul_add_raw s =
  (let r2 = SND (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w);
       r0 = FST (single_mul s.regs⟨0⟩ s.regs⟨2⟩ 0w);
       r4 = SND (single_add_word r0 s.regs⟨1⟩ 0w);
       r0 = FST (single_add_word r0 s.regs⟨1⟩ 0w);
       r2 = FST (single_add_word r2 0w r4);
       r4 = SND (single_add_word r0 s.regs⟨3⟩ 0w);
       r0 = FST (single_add_word r0 s.regs⟨3⟩ 0w);
       r2 = FST (single_add_word r2 0w r4)
   in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
        (reg_write 2 (SOME r2) (reg_write 3 (SOME s.regs⟨3⟩) (reg_write 4 NONE s)))))) -/
def mc_single_mul_add_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r0,r2) := HOL.single_mul (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 2) (HOL.n2w 0)
  let (r0,r4) := HOL.single_add_word r0 (HOL.FAPPLY s.regs 1) (HOL.n2w 0)
  let r2 := (HOL.single_add_word r2 (HOL.n2w 0) r4).1
  let (r0,r4) := HOL.single_add_word r0 (HOL.FAPPLY s.regs 3) (HOL.n2w 0)
  let r2 := (HOL.single_add_word r2 (HOL.n2w 0) r4).1
  .inr (reg_write 0 (some r0) (reg_write 1 (some (HOL.FAPPLY s.regs 1))
    (reg_write 2 (some r2) (reg_write 3 (some (HOL.FAPPLY s.regs 3)) (reg_write 4 none s)))))

/- HOL4: ∀s. mc_single_div_raw_pre s ⇔
  ((2 ∈ FDOM s.regs ∧ 9 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  (let r2 = SND (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨9⟩);
       r0 = FST (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨9⟩)
   in 0 ≠ 2 ∧ single_div_pre s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨9⟩) -/
def mc_single_div_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 0) ∧
  (0 : Nat) ≠ 2 ∧ HOL.single_div_pre (HOL.FAPPLY s.regs 2) (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 9)

/- HOL4: ∀s. mc_single_div_raw s =
  (let r2 = SND (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨9⟩);
       r0 = FST (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨9⟩)
   in INR (reg_write 0 (SOME r0) (reg_write 2 (SOME r2) (reg_write 9 (SOME s.regs⟨9⟩) s)))) -/
def mc_single_div_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r0,r2) := HOL.single_div (HOL.FAPPLY s.regs 2) (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 9)
  .inr (reg_write 0 (some r0) (reg_write 2 (some r2) (reg_write 9 (some (HOL.FAPPLY s.regs 9)) s)))

/- HOL4: ∀s. mc_isub_flip_raw_pre s ⇔
  (3 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧
  if s.regs⟨3⟩ = 0w then T else (let r1 = s.regs⟨1⟩ ⊕ 1w in T) -/
def mc_isub_flip_raw_pre {α : Type} (s : state α) : Prop :=
  HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 1

/- HOL4: ∀s. mc_isub_flip_raw s =
  if s.regs⟨3⟩ = 0w then INR (delete_vars [] (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 3 (SOME s.regs⟨3⟩) s)))
  else (let r1 = s.regs⟨1⟩ ⊕ 1w in INR (reg_write 1 (SOME r1) (reg_write 3 (SOME s.regs⟨3⟩) s))) -/
def mc_isub_flip_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r1 := if HOL.FAPPLY s.regs 3 = HOL.n2w 0 then HOL.FAPPLY s.regs 1
    else HOL.FAPPLY s.regs 1 ^^^ HOL.n2w 1
  .inr (reg_write 1 (some r1) (reg_write 3 (some (HOL.FAPPLY s.regs 3)) s))

/- HOL4: ∀s. mc_imul1_raw_pre s ⇔
  (10 ∈ FDOM s.regs ∧ 11 ∈ FDOM s.regs) ∧
  if s.regs⟨10⟩ = s.regs⟨11⟩ then (let r13 = 0w in T) else (let r13 = 1w in T) -/
def mc_imul1_raw_pre {α : Type} (s : state α) : Prop :=
  HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11

/- HOL4: ∀s. mc_imul1_raw s =
  if s.regs⟨10⟩ = s.regs⟨11⟩ then
    (let r13 = 0w in INR (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) (reg_write 13 (SOME r13) s))))
  else
    (let r13 = 1w in INR (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) (reg_write 13 (SOME r13) s)))) -/
def mc_imul1_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r13 := if HOL.FAPPLY s.regs 10 = HOL.FAPPLY s.regs 11 then HOL.n2w 0 else HOL.n2w 1
  .inr (reg_write 10 (some (HOL.FAPPLY s.regs 10))
    (reg_write 11 (some (HOL.FAPPLY s.regs 11)) (reg_write 13 (some r13) s)))

/- HOL4: ∀s. mc_idiv_mod_header_raw_pre s ⇔
  (6 ∈ FDOM s.regs ∧ 11 ∈ FDOM s.regs) ∧
  if s.regs⟨6⟩ = 0w then T
  else (let r6 = s.regs⟨6⟩ ≪ 1 in w2n 1w < 32 ∧ if s.regs⟨11⟩ && 1w = 0w then T else (let r6 = r6 + 1w in T)) -/
def mc_idiv_mod_header_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 11) ∧
    if HOL.FAPPLY s.regs 6 = HOL.n2w 0 then True else HOL.w2n (HOL.n2w (α := α) 1) < 32

/- HOL4: ∀s. mc_idiv_mod_header_raw s =
  if s.regs⟨6⟩ = 0w then INR (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 11 NONE s))
  else
    (let r6 = s.regs⟨6⟩ ≪ 1
     in if s.regs⟨11⟩ && 1w = 0w then INR (reg_write 6 (SOME r6) (reg_write 11 NONE s))
        else (let r6 = r6 + 1w in INR (reg_write 6 (SOME r6) (reg_write 11 NONE s)))) -/
def mc_idiv_mod_header_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r6 := HOL.FAPPLY s.regs 6
  let r6 := if r6 = HOL.n2w 0 then r6 else
    let shifted := HOL.word_lsl r6 1
    if HOL.FAPPLY s.regs 11 &&& HOL.n2w 1 = HOL.n2w 0 then shifted else shifted + HOL.n2w 1
  .inr (reg_write 6 (some r6) (reg_write 11 none s))

/- HOL4: ∀s. mc_iadd3_raw_pre s ⇔
  0 ∈ FDOM s.regs ∧ if s.regs⟨0⟩ = 0w then T else (let xs = s.arrays In2; ys = s.arrays In1 in T) -/
def mc_iadd3_raw_pre {α : Type} (s : state α) : Prop := HOL.FDOM s.regs 0

/- HOL4: ∀s. mc_iadd3_raw s =
  if s.regs⟨0⟩ = 0w then INR (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2) (reg_write 0 NONE s)))
  else (let xs = s.arrays In2; ys = s.arrays In1 in INR (array_write In1 xs (array_write In2 ys (reg_write 0 NONE s)))) -/
def mc_iadd3_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 0 = HOL.n2w 0 then
    .inr (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2) (reg_write 0 none s)))
  else .inr (array_write .In1 (s.arrays .In2) (array_write .In2 (s.arrays .In1) (reg_write 0 none s)))

/- HOL4: ∀s. mc_iadd2_raw_pre s ⇔
  (((10 ∈ FDOM s.regs ∧ 12 ∈ FDOM s.regs) ∧ 2 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
  (let r0 = 0w
   in if s.regs⟨10⟩ = 1w then (let xs = s.arrays In2; ys = s.arrays In1; r12 = s.regs⟨12⟩ ⊕ 1w; r0 = 1w in T)
      else (let r8 = s.regs⟨1⟩; r1 = s.regs⟨2⟩; r2 = r8 in T)) -/
def mc_iadd2_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 12) ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 1

/- HOL4: ∀s. mc_iadd2_raw s =
  (let r0 = 0w
   in if s.regs⟨10⟩ = 1w then
     (let xs' = s.arrays In2; ys = s.arrays In1; r12 = s.regs⟨12⟩ ⊕ 1w; r0 = 1w
      in INR (array_write In1 xs' (array_write In2 ys
           (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 2 (SOME s.regs⟨2⟩)
           (reg_write 8 NONE (reg_write 10 NONE (reg_write 12 (SOME r12) s)))))))))
   else
     (let r8 = s.regs⟨1⟩; r1 = s.regs⟨2⟩; r2 = r8
      in INR (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
           (reg_write 0 (SOME r0) (reg_write 1 (SOME r1) (reg_write 2 (SOME r2)
           (reg_write 8 NONE (reg_write 10 NONE (reg_write 12 (SOME s.regs⟨12⟩) s)))))))))) -/
def mc_iadd2_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 1 then
    .inr (array_write .In1 (s.arrays .In2) (array_write .In2 (s.arrays .In1)
      (reg_write 0 (some (HOL.n2w 1)) (reg_write 1 (some (HOL.FAPPLY s.regs 1))
      (reg_write 2 (some (HOL.FAPPLY s.regs 2)) (reg_write 8 none (reg_write 10 none
      (reg_write 12 (some (HOL.FAPPLY s.regs 12 ^^^ HOL.n2w 1)) s))))))))
  else
    .inr (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (reg_write 0 (some (HOL.n2w 0)) (reg_write 1 (some (HOL.FAPPLY s.regs 2))
      (reg_write 2 (some (HOL.FAPPLY s.regs 1)) (reg_write 8 none (reg_write 10 none
      (reg_write 12 (some (HOL.FAPPLY s.regs 12)) s))))))))

/- HOL4: ∀s. mc_iadd1_raw_pre s ⇔
  (2 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧
  (let r0 = 0w
   in if s.regs⟨1⟩ <₊ s.regs⟨2⟩ then (let xs = s.arrays In2; ys = s.arrays In1; r0 = 1w in T)
      else (let r8 = s.regs⟨1⟩; r1 = s.regs⟨2⟩; r2 = r8 in T)) -/
def mc_iadd1_raw_pre {α : Type} (s : state α) : Prop :=
  HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 1

/- HOL4: ∀s. mc_iadd1_raw s =
  (let r0 = 0w
   in if s.regs⟨1⟩ <₊ s.regs⟨2⟩ then
     (let xs' = s.arrays In2; ys = s.arrays In1; r0 = 1w
      in INR (array_write In1 xs' (array_write In2 ys (reg_write 0 (SOME r0)
           (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 8 NONE s)))))))
   else
     (let r8 = s.regs⟨1⟩; r1 = s.regs⟨2⟩; r2 = r8
      in INR (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
           (reg_write 0 (SOME r0) (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 8 NONE s)))))))) -/
def mc_iadd1_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  if HOL.word_lo (HOL.FAPPLY s.regs 1) (HOL.FAPPLY s.regs 2) then
    .inr (array_write .In1 (s.arrays .In2) (array_write .In2 (s.arrays .In1)
      (reg_write 0 (some (HOL.n2w 1)) (reg_write 1 (some (HOL.FAPPLY s.regs 1))
      (reg_write 2 (some (HOL.FAPPLY s.regs 2)) (reg_write 8 none s))))))
  else
    .inr (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (reg_write 0 (some (HOL.n2w 0)) (reg_write 1 (some (HOL.FAPPLY s.regs 2))
      (reg_write 2 (some (HOL.FAPPLY s.regs 1)) (reg_write 8 none s))))))

/- HOL4: ∀s. mc_div_sub_raw_pre s ⇔
  ((8 ∈ FDOM s.regs ∧ 3 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  (let r8 = SND (single_sub_word s.regs⟨3⟩ s.regs⟨0⟩ s.regs⟨8⟩);
       r3 = FST (single_sub_word s.regs⟨3⟩ s.regs⟨0⟩ s.regs⟨8⟩)
   in (s.regs⟨8⟩ ≠ 0w ⇒ s.regs⟨8⟩ = 1w) ∧ 3 ≠ 8) -/
def mc_div_sub_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 0) ∧
  (HOL.FAPPLY s.regs 8 ≠ HOL.n2w 0 → HOL.FAPPLY s.regs 8 = HOL.n2w 1) ∧ (3 : Nat) ≠ 8

/- HOL4: ∀s. mc_div_sub_raw s =
  (let r8 = SND (single_sub_word s.regs⟨3⟩ s.regs⟨0⟩ s.regs⟨8⟩);
       r3 = FST (single_sub_word s.regs⟨3⟩ s.regs⟨0⟩ s.regs⟨8⟩)
   in INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 3 (SOME r3) (reg_write 8 (SOME r8) s)))) -/
def mc_div_sub_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r3,r8) := HOL.single_sub_word (HOL.FAPPLY s.regs 3) (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 8)
  .inr (reg_write 0 (some (HOL.FAPPLY s.regs 0)) (reg_write 3 (some r3) (reg_write 8 (some r8) s)))

/- HOL4: ∀s. mc_div_r1_raw_pre s ⇔
  ((2 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  if s.regs⟨2⟩ <₊ s.regs⟨1⟩ then
    (let r2 = SND (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨1⟩);
         r0 = FST (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨1⟩)
     in 0 ≠ 2 ∧ single_div_pre s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨1⟩)
  else (let r0 = 0w; r0 = ¬r0 in T) -/
def mc_div_r1_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
    if HOL.word_lo (HOL.FAPPLY s.regs 2) (HOL.FAPPLY s.regs 1) then
      (0 : Nat) ≠ 2 ∧ HOL.single_div_pre (HOL.FAPPLY s.regs 2) (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 1)
    else True

/- HOL4: ∀s. mc_div_r1_raw s =
  if s.regs⟨2⟩ <₊ s.regs⟨1⟩ then
    (let r2 = SND (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨1⟩);
         r0 = FST (single_div s.regs⟨2⟩ s.regs⟨0⟩ s.regs⟨1⟩)
     in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 2 (SOME r2) s))))
  else (let r0 = 0w; r0 = ¬r0
        in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 2 (SOME s.regs⟨2⟩) s)))) -/
def mc_div_r1_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r0,r2) := if HOL.word_lo (HOL.FAPPLY s.regs 2) (HOL.FAPPLY s.regs 1) then
    HOL.single_div (HOL.FAPPLY s.regs 2) (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 1)
    else (~~~(HOL.n2w 0), HOL.FAPPLY s.regs 2)
  .inr (reg_write 0 (some r0) (reg_write 1 (some (HOL.FAPPLY s.regs 1)) (reg_write 2 (some r2) s)))

/- HOL4: ∀s. mc_adj_cmp_raw_pre s ⇔
  ((8 ∈ FDOM s.regs ∧ 3 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  if s.regs⟨0⟩ = s.regs⟨3⟩ then T else (let r8 = 1w in if s.regs⟨3⟩ <₊ s.regs⟨0⟩ then T else (let r8 = 0w in T)) -/
def mc_adj_cmp_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 0

/- HOL4: ∀s. mc_adj_cmp_raw s =
  if s.regs⟨0⟩ = s.regs⟨3⟩ then
    INR (delete_vars [] (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 3 (SOME s.regs⟨3⟩) (reg_write 8 (SOME s.regs⟨8⟩) s))))
  else (let r8 = 1w
        in if s.regs⟨3⟩ <₊ s.regs⟨0⟩ then
          INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 3 (SOME s.regs⟨3⟩) (reg_write 8 (SOME r8) s)))
        else (let r8 = 0w
              in INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 3 (SOME s.regs⟨3⟩) (reg_write 8 (SOME r8) s))))) -/
def mc_adj_cmp_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r8 := if HOL.FAPPLY s.regs 0 = HOL.FAPPLY s.regs 3 then HOL.FAPPLY s.regs 8
    else if HOL.word_lo (HOL.FAPPLY s.regs 3) (HOL.FAPPLY s.regs 0) then HOL.n2w 1 else HOL.n2w 0
  .inr (reg_write 0 (some (HOL.FAPPLY s.regs 0)) (reg_write 3 (some (HOL.FAPPLY s.regs 3)) (reg_write 8 (some r8) s)))

/- HOL4: ∀s. mc_mul_zero_raw_pre s =
  (λs. (10 ∈ FDOM s.regs ∧ 0 ∈ FDOM s.regs) ∧
    if s.regs⟨10⟩ = 0w then T
    else (let r10 = s.regs⟨10⟩ + -1w; zs = (s.arrays Out)❲w2n r10 ↦ s.regs⟨0⟩❳
          in w2n r10 < LENGTH (s.arrays Out))) -/
def mc_mul_zero_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 0) ∧
    if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then True
    else HOL.w2n (HOL.FAPPLY s.regs 10 + -HOL.n2w 1) < (s.arrays .Out).length

/- HOL4: ∀s. mc_mul_zero_raw s =
  (λs. if s.regs⟨10⟩ = 0w then
    INR (clock_write s.clock (array_write Out (s.arrays Out) (reg_write 0 NONE (reg_write 10 (SOME s.regs⟨10⟩) s))))
  else (let r10 = s.regs⟨10⟩ + -1w; zs = (s.arrays Out)❲w2n r10 ↦ s.regs⟨0⟩❳
        in INL (clock_write s.clock (array_write Out zs (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 10 (SOME r10) s)))))) -/
def mc_mul_zero_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .Out (s.arrays .Out)
      (reg_write 0 none (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s))))
  else
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let zs := HOL.LUPDATE (HOL.FAPPLY s.regs 0) (HOL.w2n r10) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .Out zs
      (reg_write 0 (some (HOL.FAPPLY s.regs 0)) (reg_write 10 (some r10) s))))

/- HOL4: ∀s. mc_calc_d_raw_pre s =
  (λs. (2 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧
    if s.regs⟨1⟩ < 0w then T else (let r1 = 2w * s.regs⟨1⟩; r2 = 2w * s.regs⟨2⟩ in T)) -/
def mc_calc_d_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 1

/- HOL4: ∀s. mc_calc_d_raw s =
  (λs. if s.regs⟨1⟩ < 0w then INR (clock_write s.clock (reg_write 1 NONE (reg_write 2 (SOME s.regs⟨2⟩) s)))
  else (let r1 = 2w * s.regs⟨1⟩; r2 = 2w * s.regs⟨2⟩
        in INL (clock_write s.clock (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) s))))) -/
def mc_calc_d_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.word_lt (HOL.FAPPLY s.regs 1) (HOL.n2w 0) then
    .inr (clock_write s.clock (reg_write 1 none (reg_write 2 (some (HOL.FAPPLY s.regs 2)) s)))
  else .inl (clock_write s.clock (reg_write 1 (some (HOL.n2w 2 * HOL.FAPPLY s.regs 1))
    (reg_write 2 (some (HOL.n2w 2 * HOL.FAPPLY s.regs 2)) s)))

/- HOL4: ∀s. mc_fix_raw_pre s =
  (λs. (10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧
    if s.regs⟨10⟩ = 0w then T
    else (let r10 = s.regs⟨10⟩ + -1w; r8 = (s.arrays Out)❲w2n r10❳
          in w2n r10 < LENGTH (s.arrays Out) ∧ if r8 = 0w then T else (let r10 = r10 + 1w in T))) -/
def mc_fix_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧
    if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then True
    else HOL.w2n (HOL.FAPPLY s.regs 10 + -HOL.n2w 1) < (s.arrays .Out).length

/- HOL4: ∀s. mc_fix_raw s =
  (λs. if s.regs⟨10⟩ = 0w then
    INR (delete_vars [] (clock_write s.clock
      (reg_write 8 (SOME s.regs⟨8⟩) (reg_write 10 (SOME s.regs⟨10⟩) (array_write Out (s.arrays Out) s)))))
  else (let r10 = s.regs⟨10⟩ + -1w; r8 = (s.arrays Out)❲w2n r10❳
        in if r8 = 0w then
          INL (clock_write s.clock (array_write Out (s.arrays Out) (reg_write 8 (SOME r8) (reg_write 10 (SOME r10) s))))
        else (let r10 = r10 + 1w
              in INR (clock_write s.clock (array_write Out (s.arrays Out)
                   (reg_write 8 (SOME r8) (reg_write 10 (SOME r10) s))))))) -/
def mc_fix_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (delete_vars [] (clock_write s.clock (reg_write 8 (some (HOL.FAPPLY s.regs 8))
      (reg_write 10 (some (HOL.FAPPLY s.regs 10)) (array_write .Out (s.arrays .Out) s)))))
  else
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n r10) (s.arrays .Out)
    if r8 = HOL.n2w 0 then
      .inl (clock_write s.clock (array_write .Out (s.arrays .Out)
        (reg_write 8 (some r8) (reg_write 10 (some r10) s))))
    else .inr (clock_write s.clock (array_write .Out (s.arrays .Out)
      (reg_write 8 (some r8) (reg_write 10 (some (r10 + HOL.n2w 1)) s))))

/- HOL4: ∀s. mc_copy_over_raw_pre s =
  (λs. 10 ∈ FDOM s.regs ∧
    if s.regs⟨10⟩ = 0w then T
    else (let r10 = s.regs⟨10⟩ + -1w; r0 = (s.arrays In1)❲w2n r10❳
          in w2n r10 < LENGTH (s.arrays In1) ∧
            (let zs = (s.arrays Out)❲w2n r10 ↦ r0❳ in w2n r10 < LENGTH (s.arrays Out)))) -/
def mc_copy_over_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  HOL.FDOM s.regs 10 ∧
    if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then True else
      let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
      HOL.w2n r10 < (s.arrays .In1).length ∧ HOL.w2n r10 < (s.arrays .Out).length

/- HOL4: ∀s. mc_copy_over_raw s =
  (λs. if s.regs⟨10⟩ = 0w then
    INR (clock_write s.clock (array_write In1 (s.arrays In1)
      (array_write Out (s.arrays Out) (reg_write 0 NONE (reg_write 10 NONE s)))))
  else (let r10 = s.regs⟨10⟩ + -1w; r0 = (s.arrays In1)❲w2n r10❳; zs = (s.arrays Out)❲w2n r10 ↦ r0❳
        in INL (clock_write s.clock (array_write In1 (s.arrays In1)
          (array_write Out zs (reg_write 0 NONE (reg_write 10 (SOME r10) s))))))) -/
def mc_copy_over_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1)
      (array_write .Out (s.arrays .Out) (reg_write 0 none (reg_write 10 none s)))))
  else
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let r0 := HOL.EL (HOL.w2n r10) (s.arrays .In1)
    let zs := HOL.LUPDATE r0 (HOL.w2n r10) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1)
      (array_write .Out zs (reg_write 0 none (reg_write 10 (some r10) s)))))

/- HOL4: ∀s. mc_copy_down_raw_pre s =
  (λs. ((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧
    if s.regs⟨8⟩ = 0w then T
    else (let r0 = (s.arrays Out)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧
            (let r8 = s.regs⟨8⟩ + -1w; r10 = s.regs⟨10⟩ + 1w;
                 zs = (s.arrays Out)❲w2n s.regs⟨11⟩ ↦ r0❳
             in w2n s.regs⟨11⟩ < LENGTH (s.arrays Out) ∧ (let r11 = s.regs⟨11⟩ + 1w in T)))) -/
def mc_copy_down_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 11) ∧
    if HOL.FAPPLY s.regs 8 = HOL.n2w 0 then True else
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length ∧
      HOL.w2n (HOL.FAPPLY s.regs 11) < (s.arrays .Out).length

/- HOL4: ∀s. mc_copy_down_raw s =
  (λs. if s.regs⟨8⟩ = 0w then
    INR (clock_write s.clock (array_write Out (s.arrays Out)
      (reg_write 0 NONE (reg_write 8 NONE (reg_write 10 NONE (reg_write 11 NONE s))))))
  else (let r0 = (s.arrays Out)❲w2n s.regs⟨10⟩❳; r8 = s.regs⟨8⟩ + -1w;
            r10 = s.regs⟨10⟩ + 1w; zs = (s.arrays Out)❲w2n s.regs⟨11⟩ ↦ r0❳; r11 = s.regs⟨11⟩ + 1w
        in INL (clock_write s.clock (array_write Out zs
          (reg_write 0 NONE (reg_write 8 (SOME r8) (reg_write 10 (SOME r10) (reg_write 11 (SOME r11) s)))))))) -/
def mc_copy_down_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 8 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .Out (s.arrays .Out)
      (reg_write 0 none (reg_write 8 none (reg_write 10 none (reg_write 11 none s))))))
  else
    let r0 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    let r8 := HOL.FAPPLY s.regs 8 + -HOL.n2w 1
    let r10 := HOL.FAPPLY s.regs 10 + HOL.n2w 1
    let zs := HOL.LUPDATE r0 (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .Out)
    let r11 := HOL.FAPPLY s.regs 11 + HOL.n2w 1
    .inl (clock_write s.clock (array_write .Out zs (reg_write 0 none
      (reg_write 8 (some r8) (reg_write 10 (some r10) (reg_write 11 (some r11) s))))))

/- HOL4: ∀s. mc_add1_raw_pre s =
  (λs. ((10 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧
    if s.regs⟨10⟩ = s.regs⟨11⟩ then
      (let r0 = 1w; zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0❳
       in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r11 = s.regs⟨11⟩ + 1w in T))
    else (let r0 = (s.arrays Out)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧
            if r0 = s.regs⟨2⟩ then
              (let r0 = 0w; zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0❳
               in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r10 = s.regs⟨10⟩ + 1w in T))
            else (let r0 = r0 + 1w; zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0❳
                  in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out)))) -/
def mc_add1_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 11) ∧
  HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length

/- HOL4: ∀s. mc_add1_raw s =
  (λs. if s.regs⟨10⟩ = s.regs⟨11⟩ then
    (let r0 = 1w; zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0❳; r11 = s.regs⟨11⟩ + 1w
     in INR (clock_write s.clock (array_write Out zs
       (reg_write 0 NONE (reg_write 2 NONE (reg_write 10 NONE (reg_write 11 (SOME r11) s)))))))
  else (let r0 = (s.arrays Out)❲w2n s.regs⟨10⟩❳
        in if r0 = s.regs⟨2⟩ then
          (let r0 = 0w; zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0❳; r10 = s.regs⟨10⟩ + 1w
           in INL (clock_write s.clock (array_write Out zs (reg_write 0 NONE
             (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 10 (SOME r10) (reg_write 11 (SOME s.regs⟨11⟩) s)))))))
        else (let r0 = r0 + 1w; zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0❳
              in INR (clock_write s.clock (array_write Out zs
                (reg_write 0 NONE (reg_write 2 NONE (reg_write 10 NONE (reg_write 11 (SOME s.regs⟨11⟩) s))))))))) -/
def mc_add1_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.FAPPLY s.regs 11 then
    let zs := HOL.LUPDATE (HOL.n2w 1) (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inr (clock_write s.clock (array_write .Out zs (reg_write 0 none (reg_write 2 none
      (reg_write 10 none (reg_write 11 (some (HOL.FAPPLY s.regs 11 + HOL.n2w 1)) s))))))
  else
    let r0 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    if r0 = HOL.FAPPLY s.regs 2 then
      let zs := HOL.LUPDATE (HOL.n2w 0) (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
      .inl (clock_write s.clock (array_write .Out zs (reg_write 0 none
        (reg_write 2 (some (HOL.FAPPLY s.regs 2))
        (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1))
        (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s))))))
    else
      let zs := HOL.LUPDATE (r0 + HOL.n2w 1) (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
      .inr (clock_write s.clock (array_write .Out zs (reg_write 0 none (reg_write 2 none
        (reg_write 10 none (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s))))))

/- HOL4: ∀s. mc_cmp2_raw_pre s ⇔
  (((10 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
  (let r1 = 1w
   in if s.regs⟨2⟩ = s.regs⟨11⟩ then
     if s.regs⟨0⟩ = s.regs⟨10⟩ then (let r1 = 0w in T)
     else if s.regs⟨10⟩ <₊ s.regs⟨0⟩ then T else (let r1 = 0w in T)
   else if s.regs⟨11⟩ <₊ s.regs⟨2⟩ then T else (let r1 = 0w in T)) -/
def mc_cmp2_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 0

/- HOL4: ∀s. mc_cmp2_raw s =
  (let r1 = 1w
   in if s.regs⟨2⟩ = s.regs⟨11⟩ then
     if s.regs⟨0⟩ = s.regs⟨10⟩ then
       (let r1 = 0w in INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 1 (SOME r1)
         (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))
     else if s.regs⟨10⟩ <₊ s.regs⟨0⟩ then
       INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 1 (SOME r1)
         (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s)))))
     else (let r1 = 0w in INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 1 (SOME r1)
       (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))
   else if s.regs⟨11⟩ <₊ s.regs⟨2⟩ then
     INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 1 (SOME r1)
       (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s)))))
   else (let r1 = 0w in INR (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 1 (SOME r1)
     (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))) -/
def mc_cmp2_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r1 := if HOL.FAPPLY s.regs 2 = HOL.FAPPLY s.regs 11 then
    if HOL.FAPPLY s.regs 0 = HOL.FAPPLY s.regs 10 then HOL.n2w 0
    else if HOL.word_lo (HOL.FAPPLY s.regs 10) (HOL.FAPPLY s.regs 0) then HOL.n2w 1 else HOL.n2w 0
    else if HOL.word_lo (HOL.FAPPLY s.regs 11) (HOL.FAPPLY s.regs 2) then HOL.n2w 1 else HOL.n2w 0
  .inr (reg_write 0 (some (HOL.FAPPLY s.regs 0)) (reg_write 1 (some r1)
    (reg_write 2 (some (HOL.FAPPLY s.regs 2)) (reg_write 10 (some (HOL.FAPPLY s.regs 10))
    (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s)))))

/- HOL4: ∀s. mc_cmp3_raw_pre s ⇔
  (((((10 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧
   1 ∈ FDOM s.regs) ∧
  (let r0 = 1w
   in if s.regs⟨3⟩ = s.regs⟨11⟩ then
     if s.regs⟨2⟩ = s.regs⟨10⟩ then
       if s.regs⟨1⟩ = s.regs⟨9⟩ then (let r0 = 0w in T)
       else if s.regs⟨9⟩ <₊ s.regs⟨1⟩ then T else (let r0 = 0w in T)
     else if s.regs⟨10⟩ <₊ s.regs⟨2⟩ then T else (let r0 = 0w in T)
   else if s.regs⟨11⟩ <₊ s.regs⟨3⟩ then T else (let r0 = 0w in T)) -/
def mc_cmp3_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 1

/- HOL4: ∀s. mc_cmp3_raw s =
  (let r0 = 1w
   in if s.regs⟨3⟩ = s.regs⟨11⟩ then
     if s.regs⟨2⟩ = s.regs⟨10⟩ then
       if s.regs⟨1⟩ = s.regs⟨9⟩ then
         (let r0 = 0w in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
           (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
           (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))))
       else if s.regs⟨9⟩ <₊ s.regs⟨1⟩ then
         INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
           (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
           (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s)))))))
       else (let r0 = 0w in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
         (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
         (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))))
     else if s.regs⟨10⟩ <₊ s.regs⟨2⟩ then
       INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
         (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
         (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s)))))))
     else (let r0 = 0w in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
       (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
       (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))))
   else if s.regs⟨11⟩ <₊ s.regs⟨3⟩ then
     INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
       (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
       (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s)))))))
   else (let r0 = 0w in INR (reg_write 0 (SOME r0) (reg_write 1 (SOME s.regs⟨1⟩)
     (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 3 (SOME s.regs⟨3⟩)
     (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) (reg_write 11 (SOME s.regs⟨11⟩) s))))))))) -/
def mc_cmp3_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r0 := if HOL.FAPPLY s.regs 3 = HOL.FAPPLY s.regs 11 then
    if HOL.FAPPLY s.regs 2 = HOL.FAPPLY s.regs 10 then
      if HOL.FAPPLY s.regs 1 = HOL.FAPPLY s.regs 9 then HOL.n2w 0
      else if HOL.word_lo (HOL.FAPPLY s.regs 9) (HOL.FAPPLY s.regs 1) then HOL.n2w 1 else HOL.n2w 0
    else if HOL.word_lo (HOL.FAPPLY s.regs 10) (HOL.FAPPLY s.regs 2) then HOL.n2w 1 else HOL.n2w 0
    else if HOL.word_lo (HOL.FAPPLY s.regs 11) (HOL.FAPPLY s.regs 3) then HOL.n2w 1 else HOL.n2w 0
  .inr (reg_write 0 (some r0) (reg_write 1 (some (HOL.FAPPLY s.regs 1))
    (reg_write 2 (some (HOL.FAPPLY s.regs 2)) (reg_write 3 (some (HOL.FAPPLY s.regs 3))
    (reg_write 9 (some (HOL.FAPPLY s.regs 9)) (reg_write 10 (some (HOL.FAPPLY s.regs 10))
    (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s)))))))

/- HOL4: ∀s. mc_top_two_raw_pre s =
  (λs. (((((8 ∈ FDOM s.regs ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
    0 ∈ FDOM s.regs) ∧
    if s.regs⟨9⟩ = s.regs⟨11⟩ then (let r1 = s.regs⟨3⟩ in T)
    else (let r3 = s.regs⟨0⟩; r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳
          in w2n s.regs⟨11⟩ < LENGTH (s.arrays In2) ∧
            (let r0 = s.regs⟨8⟩; r2' = SND (SND (mc_single_mul (r0,s.regs⟨1⟩,r2)));
                 r0' = FST (mc_single_mul (r0,s.regs⟨1⟩,r2))
             in mc_single_mul_pre (r0,s.regs⟨1⟩,r2) ∧ (let r1 = r2'; r11 = s.regs⟨11⟩ + 1w in T)))) -/
def mc_top_two_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (((((HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 11) ∧
    HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
    if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then True
    else HOL.w2n (HOL.FAPPLY s.regs 11) < (s.arrays .In2).length ∧
      mc_multiword.mc_single_mul_pre (HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 1,
        HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2))

/- HOL4: ∀s. mc_top_two_raw s =
  (λs. if s.regs⟨9⟩ = s.regs⟨11⟩ then
    (let r1 = s.regs⟨3⟩
     in INR (clock_write s.clock (array_write In2 (s.arrays In2)
       (reg_write 0 (SOME s.regs⟨0⟩) (reg_write 1 (SOME r1) (reg_write 2 NONE
       (reg_write 3 NONE (reg_write 4 NONE (reg_write 8 (SOME s.regs⟨8⟩)
       (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 11 (SOME s.regs⟨11⟩) s)))))))))))
  else (let r3 = s.regs⟨0⟩; r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳; r0 = s.regs⟨8⟩;
            r2' = SND (SND (mc_single_mul (r0,s.regs⟨1⟩,r2)));
            r0 = FST (mc_single_mul (r0,s.regs⟨1⟩,r2)); r1 = r2'; r11 = s.regs⟨11⟩ + 1w
        in INL (clock_write s.clock (array_write In2 (s.arrays In2)
          (reg_write 0 (SOME r0) (reg_write 1 (SOME r1) (reg_write 2 NONE
          (reg_write 3 (SOME r3) (reg_write 4 NONE (reg_write 8 (SOME s.regs⟨8⟩)
          (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 11 (SOME r11) s)))))))))))) -/
def mc_top_two_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    .inr (clock_write s.clock (array_write .In2 (s.arrays .In2)
      (reg_write 0 (some (HOL.FAPPLY s.regs 0)) (reg_write 1 (some (HOL.FAPPLY s.regs 3))
      (reg_write 2 none (reg_write 3 none (reg_write 4 none (reg_write 8 (some (HOL.FAPPLY s.regs 8))
      (reg_write 9 (some (HOL.FAPPLY s.regs 9)) (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s))))))))))
  else
    let r2 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2)
    let (r0,_,r1) := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 8,HOL.FAPPLY s.regs 1,r2)
    .inl (clock_write s.clock (array_write .In2 (s.arrays .In2)
      (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 2 none
      (reg_write 3 (some (HOL.FAPPLY s.regs 0)) (reg_write 4 none
      (reg_write 8 (some (HOL.FAPPLY s.regs 8)) (reg_write 9 (some (HOL.FAPPLY s.regs 9))
      (reg_write 11 (some (HOL.FAPPLY s.regs 11 + HOL.n2w 1)) s))))))))))

/- HOL4: ∀s. mc_mul_by_single2_raw_pre s ⇔
  ((6 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 7 ∈ FDOM s.regs) ∧
  (let r0 = s.regs⟨6⟩; r1 = 0w; r2 = s.regs⟨7⟩;
       r2' = SND (SND (mc_single_mul (r0,r1,r2))); r0' = FST (mc_single_mul (r0,r1,r2))
   in mc_single_mul_pre (r0,r1,r2) ∧
     (let r12 = r0'; r0 = s.regs⟨6⟩; r1 = r2'; r2 = s.regs⟨8⟩;
          r2' = SND (SND (mc_single_mul (r0,r1,r2))); r0' = FST (mc_single_mul (r0,r1,r2))
      in mc_single_mul_pre (r0,r1,r2) ∧ (let r3 = r2'; r2 = r0'; r1 = r12 in T))) -/
def mc_mul_by_single2_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 7

/- HOL4: ∀s. mc_mul_by_single2_raw s =
  (let r0 = s.regs⟨6⟩; r1 = 0w; r2 = s.regs⟨7⟩;
       r2' = SND (SND (mc_single_mul (r0,r1,r2))); r0 = FST (mc_single_mul (r0,r1,r2));
       r12 = r0; r0 = s.regs⟨6⟩; r1 = r2'; r2 = s.regs⟨8⟩;
       r2' = SND (SND (mc_single_mul (r0,r1,r2))); r0 = FST (mc_single_mul (r0,r1,r2));
       r3 = r2'; r2 = r0; r1 = r12
   in INR (reg_write 0 NONE (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 3 (SOME r3)
        (reg_write 4 NONE (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 7 (SOME s.regs⟨7⟩)
        (reg_write 8 (SOME s.regs⟨8⟩) (reg_write 12 NONE s)))))))))) -/
def mc_mul_by_single2_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r1,r2,r3,_,_,_) := mc_multiword.mc_mul_by_single2
    (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 8)
  .inr (reg_write 0 none (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 3 (some r3)
    (reg_write 4 none (reg_write 6 (some (HOL.FAPPLY s.regs 6)) (reg_write 7 (some (HOL.FAPPLY s.regs 7))
    (reg_write 8 (some (HOL.FAPPLY s.regs 8)) (reg_write 12 none s)))))))))

/- HOL4: ∀s. mc_cmp_mul2_raw_pre s ⇔
  (((((10 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs) ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧
   7 ∈ FDOM s.regs) ∧
  (let r8 = SND (SND (SND (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩))))));
       r1 = FST (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩));
       r2 = FST (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩)));
       r3 = FST (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩))));
       r6 = FST (SND (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩)))));
       r7 = FST (SND (SND (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩))))))
   in mc_mul_by_single2_pre (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩) ∧
     (let r11 = SND (SND (SND (SND (SND (SND (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))))));
          r0 = FST (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩));
          r9 = FST (SND (SND (SND (SND (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩))))));
          r10 = FST (SND (SND (SND (SND (SND (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))))))
      in mc_cmp3_pre (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩))) -/
def mc_cmp_mul2_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 6) ∧ HOL.FDOM s.regs 8) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 7

/- HOL4: ∀s. mc_cmp_mul2_raw s =
  (let r8 = SND (SND (SND (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩))))));
       r1 = FST (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩));
       r2 = FST (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩)));
       r3 = FST (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩))));
       r6 = FST (SND (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩)))));
       r7 = FST (SND (SND (SND (SND (mc_mul_by_single2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩))))));
       r11' = SND (SND (SND (SND (SND (SND (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))))));
       r0 = FST (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩));
       r9' = FST (SND (SND (SND (SND (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩))))));
       r10 = FST (SND (SND (SND (SND (SND (mc_cmp3 (r1,r2,r3,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))))))
   in INR (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
        (reg_write 6 (SOME r6) (reg_write 7 (SOME r7) (reg_write 8 (SOME r8) (reg_write 9 (SOME r9')
        (reg_write 10 (SOME r10) (reg_write 11 (SOME r11') (reg_write 12 NONE s))))))))))))) -/
def mc_cmp_mul2_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r0,r6,r7,r8,r9,r10,r11) := mc_multiword.mc_cmp_mul2
    (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 8,
     HOL.FAPPLY s.regs 9,HOL.FAPPLY s.regs 10,HOL.FAPPLY s.regs 11)
  .inr (reg_write 0 (some r0) (reg_write 1 none (reg_write 2 none (reg_write 3 none (reg_write 4 none
    (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8) (reg_write 9 (some r9)
    (reg_write 10 (some r10) (reg_write 11 (some r11) (reg_write 12 none s))))))))))))

/- HOL4: ∀s. mc_add_loop2_raw_pre s =
  (λs. ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
    if s.regs⟨1⟩ = 1w then (let r1 = 0w in T)
    else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays In1) ∧
            (let r3' = SND (single_add_word r8 s.regs⟨9⟩ s.regs⟨3⟩);
                 r8 = FST (single_add_word r8 s.regs⟨9⟩ s.regs⟨3⟩)
             in (s.regs⟨3⟩ ≠ 0w ⇒ s.regs⟨3⟩ = 1w) ∧ 8 ≠ 3 ∧
               (let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳
                in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r10 = s.regs⟨10⟩ + 1w in T))))) -/
def mc_add_loop2_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 1) ∧
    if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then True else
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .In1).length ∧
      (HOL.FAPPLY s.regs 3 ≠ HOL.n2w 0 → HOL.FAPPLY s.regs 3 = HOL.n2w 1) ∧
      (8 : Nat) ≠ 3 ∧ HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length

/- HOL4: ∀s. mc_add_loop2_raw s =
  (λs. if s.regs⟨1⟩ = 1w then
    (let r1 = 0w in INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write Out (s.arrays Out)
      (reg_write 1 (SOME r1) (reg_write 3 (SOME s.regs⟨3⟩) (reg_write 8 (SOME s.regs⟨8⟩)
      (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) s)))))))))
  else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳;
            r3' = SND (single_add_word r8 s.regs⟨9⟩ s.regs⟨3⟩);
            r8 = FST (single_add_word r8 s.regs⟨9⟩ s.regs⟨3⟩);
            zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳; r10 = s.regs⟨10⟩ + 1w
        in INL (clock_write s.clock (array_write In1 (s.arrays In1) (array_write Out zs
          (reg_write 1 (SOME r1) (reg_write 3 (SOME r3') (reg_write 8 (SOME r8)
          (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME r10) s)))))))))) -/
def mc_add_loop2_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .Out (s.arrays .Out)
      (reg_write 1 (some (HOL.n2w 0)) (reg_write 3 (some (HOL.FAPPLY s.regs 3))
      (reg_write 8 (some (HOL.FAPPLY s.regs 8)) (reg_write 9 (some (HOL.FAPPLY s.regs 9))
      (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s))))))))
  else
    let r1 := HOL.FAPPLY s.regs 1 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In1)
    let (r8,r3) := HOL.single_add_word r8 (HOL.FAPPLY s.regs 9) (HOL.FAPPLY s.regs 3)
    let zs := HOL.LUPDATE r8 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .Out zs
      (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
      (reg_write 9 (some (HOL.FAPPLY s.regs 9))
      (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) s))))))))

/- HOL4: ∀s. mc_sub_loop2_raw_pre s =
  (λs. ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
    if s.regs⟨1⟩ = 1w then (let r1 = 0w in T)
    else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays In1) ∧
            (let r3' = SND (single_sub_word r8 s.regs⟨9⟩ s.regs⟨3⟩);
                 r8 = FST (single_sub_word r8 s.regs⟨9⟩ s.regs⟨3⟩)
             in (s.regs⟨3⟩ ≠ 0w ⇒ s.regs⟨3⟩ = 1w) ∧ 8 ≠ 3 ∧
               (let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳
                in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r10 = s.regs⟨10⟩ + 1w in T))))) -/
def mc_sub_loop2_raw_pre {α : Type} : state α → state α → Prop := mc_add_loop2_raw_pre

/- HOL4: ∀s. mc_sub_loop2_raw s =
  (λs. if s.regs⟨1⟩ = 1w then
    (let r1 = 0w in INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write Out (s.arrays Out)
      (reg_write 1 (SOME r1) (reg_write 3 (SOME s.regs⟨3⟩) (reg_write 8 (SOME s.regs⟨8⟩)
      (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) s)))))))))
  else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳;
            r3' = SND (single_sub_word r8 s.regs⟨9⟩ s.regs⟨3⟩);
            r8 = FST (single_sub_word r8 s.regs⟨9⟩ s.regs⟨3⟩);
            zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳; r10 = s.regs⟨10⟩ + 1w
        in INL (clock_write s.clock (array_write In1 (s.arrays In1) (array_write Out zs
          (reg_write 1 (SOME r1) (reg_write 3 (SOME r3') (reg_write 8 (SOME r8)
          (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME r10) s)))))))))) -/
def mc_sub_loop2_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .Out (s.arrays .Out)
      (reg_write 1 (some (HOL.n2w 0)) (reg_write 3 (some (HOL.FAPPLY s.regs 3))
      (reg_write 8 (some (HOL.FAPPLY s.regs 8)) (reg_write 9 (some (HOL.FAPPLY s.regs 9))
      (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s))))))))
  else
    let r1 := HOL.FAPPLY s.regs 1 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In1)
    let (r8,r3) := HOL.single_sub_word r8 (HOL.FAPPLY s.regs 9) (HOL.FAPPLY s.regs 3)
    let zs := HOL.LUPDATE r8 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .Out zs
      (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
      (reg_write 9 (some (HOL.FAPPLY s.regs 9))
      (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) s))))))))

/- HOL4: ∀s. mc_add_loop1_raw_pre s =
  (λs. ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
    if s.regs⟨1⟩ = 1w then (let r1 = 0w in T)
    else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays In1) ∧
            (let r9 = (s.arrays In2)❲w2n s.regs⟨10⟩❳
             in w2n s.regs⟨10⟩ < LENGTH (s.arrays In2) ∧
               (let r3' = SND (single_add_word r8 r9 s.regs⟨3⟩); r8 = FST (single_add_word r8 r9 s.regs⟨3⟩)
                in (s.regs⟨3⟩ ≠ 0w ⇒ s.regs⟨3⟩ = 1w) ∧ 8 ≠ 3 ∧
                  (let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳
                   in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r10 = s.regs⟨10⟩ + 1w in T)))))) -/
def mc_add_loop1_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 1) ∧
    if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then True else
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .In1).length ∧
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .In2).length ∧
      (HOL.FAPPLY s.regs 3 ≠ HOL.n2w 0 → HOL.FAPPLY s.regs 3 = HOL.n2w 1) ∧
      (8 : Nat) ≠ 3 ∧ HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length

/- HOL4: ∀s. mc_add_loop1_raw s =
  (λs. if s.regs⟨1⟩ = 1w then
    (let r1 = 0w in INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (array_write Out (s.arrays Out) (reg_write 1 (SOME r1) (reg_write 3 (SOME s.regs⟨3⟩)
      (reg_write 8 (SOME s.regs⟨8⟩) (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) s))))))))))
  else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳; r9 = (s.arrays In2)❲w2n s.regs⟨10⟩❳;
            r3' = SND (single_add_word r8 r9 s.regs⟨3⟩); r8 = FST (single_add_word r8 r9 s.regs⟨3⟩);
            zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳; r10 = s.regs⟨10⟩ + 1w
        in INL (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
          (array_write Out zs (reg_write 1 (SOME r1) (reg_write 3 (SOME r3')
          (reg_write 8 (SOME r8) (reg_write 9 (SOME r9) (reg_write 10 (SOME r10) s))))))))))) -/
def mc_add_loop1_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (array_write .Out (s.arrays .Out) (reg_write 1 (some (HOL.n2w 0))
      (reg_write 3 (some (HOL.FAPPLY s.regs 3)) (reg_write 8 (some (HOL.FAPPLY s.regs 8))
      (reg_write 9 (some (HOL.FAPPLY s.regs 9)) (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s)))))))))
  else
    let r1 := HOL.FAPPLY s.regs 1 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In1)
    let r9 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In2)
    let (r8,r3) := HOL.single_add_word r8 r9 (HOL.FAPPLY s.regs 3)
    let zs := HOL.LUPDATE r8 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (array_write .Out zs (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
      (reg_write 9 (some r9) (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) s)))))))))

/- HOL4: ∀s. mc_sub_loop1_raw_pre s =
  (λs. ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
    if s.regs⟨1⟩ = 1w then (let r1 = 0w in T)
    else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays In1) ∧
            (let r9 = (s.arrays In2)❲w2n s.regs⟨10⟩❳
             in w2n s.regs⟨10⟩ < LENGTH (s.arrays In2) ∧
               (let r3' = SND (single_sub_word r8 r9 s.regs⟨3⟩); r8 = FST (single_sub_word r8 r9 s.regs⟨3⟩)
                in (s.regs⟨3⟩ ≠ 0w ⇒ s.regs⟨3⟩ = 1w) ∧ 8 ≠ 3 ∧
                  (let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳
                   in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r10 = s.regs⟨10⟩ + 1w in T)))))) -/
def mc_sub_loop1_raw_pre {α : Type} : state α → state α → Prop := mc_add_loop1_raw_pre

/- HOL4: ∀s. mc_sub_loop1_raw s =
  (λs. if s.regs⟨1⟩ = 1w then
    (let r1 = 0w in INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (array_write Out (s.arrays Out) (reg_write 1 (SOME r1) (reg_write 3 (SOME s.regs⟨3⟩)
      (reg_write 8 (SOME s.regs⟨8⟩) (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) s))))))))))
  else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨10⟩❳; r9 = (s.arrays In2)❲w2n s.regs⟨10⟩❳;
            r3' = SND (single_sub_word r8 r9 s.regs⟨3⟩); r8 = FST (single_sub_word r8 r9 s.regs⟨3⟩);
            zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳; r10 = s.regs⟨10⟩ + 1w
        in INL (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
          (array_write Out zs (reg_write 1 (SOME r1) (reg_write 3 (SOME r3')
          (reg_write 8 (SOME r8) (reg_write 9 (SOME r9) (reg_write 10 (SOME r10) s))))))))))) -/
def mc_sub_loop1_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (array_write .Out (s.arrays .Out) (reg_write 1 (some (HOL.n2w 0))
      (reg_write 3 (some (HOL.FAPPLY s.regs 3)) (reg_write 8 (some (HOL.FAPPLY s.regs 8))
      (reg_write 9 (some (HOL.FAPPLY s.regs 9)) (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s)))))))))
  else
    let r1 := HOL.FAPPLY s.regs 1 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In1)
    let r9 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In2)
    let (r8,r3) := HOL.single_sub_word r8 r9 (HOL.FAPPLY s.regs 3)
    let zs := HOL.LUPDATE r8 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (array_write .Out zs (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
      (reg_write 9 (some r9) (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) s)))))))))

/- HOL4: ∀s. mc_div_sub_aux1_raw_pre s =
  (λs. ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 4 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
    if s.regs⟨1⟩ = 1w then (let r1 = 0w in T)
    else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In2)❲w2n s.regs⟨10⟩❳
          in w2n s.regs⟨10⟩ < LENGTH (s.arrays In2) ∧
            (let r9 = (s.arrays Out)❲w2n s.regs⟨10⟩❳
             in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧
               (let r4' = SND (single_sub_word r8 r9 s.regs⟨4⟩); r8 = FST (single_sub_word r8 r9 s.regs⟨4⟩)
                in (s.regs⟨4⟩ ≠ 0w ⇒ s.regs⟨4⟩ = 1w) ∧ 8 ≠ 4 ∧
                  (let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳
                   in w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ (let r10 = s.regs⟨10⟩ + 1w in T)))))) -/
def mc_div_sub_aux1_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 4) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
    if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then True else
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .In2).length ∧
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length ∧
      (HOL.FAPPLY s.regs 4 ≠ HOL.n2w 0 → HOL.FAPPLY s.regs 4 = HOL.n2w 1) ∧
      (8 : Nat) ≠ 4 ∧ HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length

/- HOL4: ∀s. mc_div_sub_aux1_raw s =
  (λs. if s.regs⟨1⟩ = 1w then
    (let r1 = 0w in INR (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
      (reg_write 1 (SOME r1) (reg_write 4 (SOME s.regs⟨4⟩) (reg_write 8 (SOME s.regs⟨8⟩)
      (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) s)))))))))
  else (let r1 = s.regs⟨1⟩ + -1w; r8 = (s.arrays In2)❲w2n s.regs⟨10⟩❳; r9 = (s.arrays Out)❲w2n s.regs⟨10⟩❳;
            r4' = SND (single_sub_word r8 r9 s.regs⟨4⟩); r8 = FST (single_sub_word r8 r9 s.regs⟨4⟩);
            zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r8❳; r10 = s.regs⟨10⟩ + 1w
        in INL (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out zs
          (reg_write 1 (SOME r1) (reg_write 4 (SOME r4') (reg_write 8 (SOME r8)
          (reg_write 9 (SOME r9) (reg_write 10 (SOME r10) s)))))))))) -/
def mc_div_sub_aux1_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then
    .inr (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out (s.arrays .Out)
      (reg_write 1 (some (HOL.n2w 0)) (reg_write 4 (some (HOL.FAPPLY s.regs 4))
      (reg_write 8 (some (HOL.FAPPLY s.regs 8)) (reg_write 9 (some (HOL.FAPPLY s.regs 9))
      (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s))))))))
  else
    let r1 := HOL.FAPPLY s.regs 1 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .In2)
    let r9 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    let (r8,r4) := HOL.single_sub_word r8 r9 (HOL.FAPPLY s.regs 4)
    let zs := HOL.LUPDATE r8 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out zs
      (reg_write 1 (some r1) (reg_write 4 (some r4) (reg_write 8 (some r8)
      (reg_write 9 (some r9) (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) s))))))))

/- HOL4: mc_sub_raw_pre s ⇔
 ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 2 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 (let r2 = -1w * s.regs⟨1⟩ + s.regs⟨2⟩;
      (l,r1,r2',r8,r9,r10,xs,ys,zs) = mc_sub_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)
  in mc_sub_loop_pre (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out) ∧
     mc_fix_pre (l − 1,r8,r10,zs) ∧ l ≠ 0) -/
def mc_sub_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 2) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
  let x := (s.clock, HOL.FAPPLY s.regs 1, -HOL.FAPPLY s.regs 1 + HOL.FAPPLY s.regs 2,
    HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
    s.arrays .In1, s.arrays .In2, s.arrays .Out)
  let (l,_,_,r8,_,r10,_,_,zs) := mc_multiword.mc_sub_loop x
  mc_multiword.mc_sub_loop_pre x ∧ mc_multiword.mc_fix_pre (l - 1,r8,r10,zs) ∧ l ≠ 0

/- HOL4: mc_sub_loop_raw_pre s ⇔
 ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 2 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 (let r1 = s.regs⟨1⟩ + 1w; r2 = s.regs⟨2⟩ + 1w; r3 = 1w; r8 = s.regs⟨8⟩;
      (l',_,r3',r8',_,r10',xs',ys',zs') = mc_sub_loop1
       (s.clock − 1,r1,r3,r8,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)
  in mc_sub_loop1_pre (s.clock − 1,r1,r3,r8,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out) ∧
     s.clock ≠ 0 ∧ mc_sub_loop2_pre (l' − 1,r2,r3',r8',0w,r10',xs',zs') ∧ l' ≠ 0) -/
def mc_sub_loop_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 2) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
  let x := (s.clock - 1, HOL.FAPPLY s.regs 1 + HOL.n2w 1, HOL.n2w 1,
    HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
    s.arrays .In1, s.arrays .In2, s.arrays .Out)
  let (l,_,r3,r8,_,r10,xs,_,zs) := mc_multiword.mc_sub_loop1 x
  mc_multiword.mc_sub_loop1_pre x ∧ s.clock ≠ 0 ∧
    mc_multiword.mc_sub_loop2_pre
      (l - 1, HOL.FAPPLY s.regs 2 + HOL.n2w 1,r3,r8,HOL.n2w 0,r10,xs,zs) ∧ l ≠ 0

/- HOL4: mc_simple_div_raw_pre s = (λs.
 ((10 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧
 if s.regs⟨10⟩ = 0w then T else
 (let r10 = s.regs⟨10⟩ + -1w; r0 = (s.arrays In1)❲w2n r10❳ in
  w2n r10 < LENGTH (s.arrays In1) ∧ mc_single_div_pre (r0,s.regs⟨2⟩,s.regs⟨9⟩) ∧
  w2n r10 < LENGTH (s.arrays Out))) -/
def mc_simple_div_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 9) ∧
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then True else
    let r10 := HOL.FAPPLY s.regs 10 - HOL.n2w 1
    HOL.w2n r10 < (s.arrays .In1).length ∧
      mc_multiword.mc_single_div_pre
        (HOL.EL (HOL.w2n r10) (s.arrays .In1), HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9) ∧
      HOL.w2n r10 < (s.arrays .Out).length

/- HOL4: mc_simple_div1_raw_pre s = (λs.
 ((10 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧
 if s.regs⟨10⟩ = 0w then T else
 (let r10 = s.regs⟨10⟩ + -1w; r0 = (s.arrays Out)❲w2n r10❳ in
  w2n r10 < LENGTH (s.arrays Out) ∧ mc_single_div_pre (r0,s.regs⟨2⟩,s.regs⟨9⟩) ∧
  w2n r10 < LENGTH (s.arrays Out))) -/
def mc_simple_div1_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 9) ∧
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then True else
    let r10 := HOL.FAPPLY s.regs 10 - HOL.n2w 1
    HOL.w2n r10 < (s.arrays .Out).length ∧
      mc_multiword.mc_single_div_pre
        (HOL.EL (HOL.w2n r10) (s.arrays .Out), HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9) ∧
      HOL.w2n r10 < (s.arrays .Out).length

/- HOL4: mc_mul_raw_pre s = (λs.
 (((10 ∈ FDOM s.regs ∧ 12 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 7 ∈ FDOM s.regs) ∧
 if s.regs⟨7⟩ = 0w then (let r10 = s.regs⟨10⟩ + s.regs⟨9⟩ in T) else
 (let r7 = s.regs⟨7⟩ + -1w; r8 = (s.arrays In1)❲w2n s.regs⟨12⟩❳ in
  w2n s.regs⟨12⟩ < LENGTH (s.arrays In1) ∧
  mc_mul_pass_pre (s.clock − 1,0w,r8,s.regs⟨9⟩,s.regs⟨10⟩,0w,s.arrays In2,s.arrays Out) ∧ s.clock ≠ 0)) -/
def mc_mul_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 12) ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 7) ∧
  if HOL.FAPPLY s.regs 7 = HOL.n2w 0 then True else
    HOL.w2n (HOL.FAPPLY s.regs 12) < (s.arrays .In1).length ∧
    mc_multiword.mc_mul_pass_pre (s.clock - 1, HOL.n2w 0,
      HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 12)) (s.arrays .In1), HOL.FAPPLY s.regs 9,
      HOL.FAPPLY s.regs 10, HOL.n2w 0, s.arrays .In2, s.arrays .Out) ∧ s.clock ≠ 0

/- HOL4: mc_mul_pass_raw_pre s = (λs.
 ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 if s.regs⟨9⟩ = s.regs⟨11⟩ then w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) else
 (let r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳; r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳ in
  w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ w2n s.regs⟨11⟩ < LENGTH (s.arrays In2) ∧
  mc_single_mul_add_pre (s.regs⟨8⟩,s.regs⟨1⟩,r2,r3) ∧ w2n s.regs⟨10⟩ < LENGTH (s.arrays Out))) -/
def mc_mul_pass_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 1) ∧
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length
  else
    HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length ∧
    HOL.w2n (HOL.FAPPLY s.regs 11) < (s.arrays .In2).length ∧
    mc_multiword.mc_single_mul_add_pre (HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 1,
      HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2),
      HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)) ∧
    HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length

/- HOL4: mc_mul_by_single_raw_pre s = (λs.
 ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 if s.regs⟨9⟩ = s.regs⟨11⟩ then w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) else
 (let r2 = (s.arrays In1)❲w2n s.regs⟨11⟩❳ in
  w2n s.regs⟨11⟩ < LENGTH (s.arrays In1) ∧ mc_single_mul_add_pre (s.regs⟨8⟩,s.regs⟨1⟩,r2,0w) ∧
  w2n s.regs⟨10⟩ < LENGTH (s.arrays Out))) -/
def mc_mul_by_single_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 1) ∧
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length
  else
    HOL.w2n (HOL.FAPPLY s.regs 11) < (s.arrays .In1).length ∧
    mc_multiword.mc_single_mul_add_pre (HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 1,
      HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In1), HOL.n2w 0) ∧
    HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length
/- HOL4: mc_iop_raw_pre s ⇔ ((3 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
 if s.regs⟨3⟩ <₊ 2w then
 (let r1 = FST (mc_isub_flip (s.regs⟨1⟩,s.regs⟨3⟩)) in
  mc_isub_flip_pre (s.regs⟨1⟩,s.regs⟨3⟩) ∧
  mc_iadd_pre (s.clock,s.regs⟨0⟩,r1,s.arrays In1,s.arrays In2,s.arrays Out))
 else if s.regs⟨3⟩ = 4w then mc_imul_pre (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.arrays In1,s.arrays In2,s.arrays Out)
 else mc_idiv_pre (s.clock,s.regs⟨3⟩ + -5w,s.regs⟨0⟩,s.regs⟨1⟩,s.arrays In1,s.arrays In2,s.arrays Out) -/
def mc_iop_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
  if HOL.word_lo (HOL.FAPPLY s.regs 3) (HOL.n2w 2) then
    mc_multiword.mc_isub_flip_pre (HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 3) ∧
    mc_multiword.mc_iadd_pre (s.clock,HOL.FAPPLY s.regs 0,
      (mc_multiword.mc_isub_flip (HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 3)).1,
      s.arrays .In1,s.arrays .In2,s.arrays .Out)
  else if HOL.FAPPLY s.regs 3 = HOL.n2w 4 then
    mc_multiword.mc_imul_pre (s.clock,HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 1,
      s.arrays .In1,s.arrays .In2,s.arrays .Out)
  else mc_multiword.mc_idiv_pre (s.clock,HOL.FAPPLY s.regs 3 - HOL.n2w 5,
    HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 1,s.arrays .In1,s.arrays .In2,s.arrays .Out)

/- HOL4: mc_imul_raw_pre s ⇔ (2 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧
 (let r10 = 0w in if s.regs⟨1⟩ = 0w then T else if s.regs⟨2⟩ = 0w then T else
 (let r0 = 0w; r10 = s.regs⟨2⟩ ⋙ 1;
      (l',_,zs') = mc_mul_zero (s.clock − 1,r0,r10,s.arrays Out);
      r7 = s.regs⟨1⟩ ⋙ 1; r9 = s.regs⟨2⟩ ⋙ 1;
      (l'',r10',xs',ys',zs'') = mc_mul (l' − 1,r7,r9,0w,0w,s.arrays In1,s.arrays In2,zs')
  in w2n 1w < 32 ∧ mc_mul_zero_pre (s.clock − 1,r0,r10,s.arrays Out) ∧ s.clock ≠ 0 ∧
     mc_imul1_pre (1w && s.regs⟨1⟩,1w && s.regs⟨2⟩) ∧ w2n 1w < 32 ∧ w2n 1w < 32 ∧
     mc_mul_pre (l' − 1,r7,r9,0w,0w,s.arrays In1,s.arrays In2,zs') ∧ l' ≠ 0 ∧
     mc_fix_pre (l'' − 1,0w,r10',zs'') ∧ l'' ≠ 0 ∧ w2n 1w < 32)) -/
def mc_imul_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 1) ∧
  if HOL.FAPPLY s.regs 1 = HOL.n2w 0 then True else
  if HOL.FAPPLY s.regs 2 = HOL.n2w 0 then True else
    let z := HOL.n2w (α := α) 0
    let shiftOK := HOL.w2n (HOL.n2w (α := α) 1) < 32
    let x := (s.clock - 1,z,HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,s.arrays .Out)
    let (l,_,zs) := mc_multiword.mc_mul_zero x
    let y := (l - 1,HOL.word_lsr (HOL.FAPPLY s.regs 1) 1,
      HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,z,z,s.arrays .In1,s.arrays .In2,zs)
    let (l',r10,_,_,zs') := mc_multiword.mc_mul y
    shiftOK ∧ mc_multiword.mc_mul_zero_pre x ∧ s.clock ≠ 0 ∧
      mc_multiword.mc_imul1_pre (HOL.n2w 1 &&& HOL.FAPPLY s.regs 1,
        HOL.n2w 1 &&& HOL.FAPPLY s.regs 2) ∧ shiftOK ∧ shiftOK ∧
      mc_multiword.mc_mul_pre y ∧ l ≠ 0 ∧
      mc_multiword.mc_fix_pre (l' - 1,z,r10,zs') ∧ l' ≠ 0 ∧ shiftOK

/- HOL4: mc_idiv_raw_pre s ⇔ ((10 ∈ FDOM s.regs ∧ 11 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧
 (let r0 = s.regs⟨10⟩ ⋙ 1; r1 = s.regs⟨11⟩ ⋙ 1;
      r20 = 1w && (s.regs⟨10⟩ ⊕ s.regs⟨11⟩);
      (l,r0',r3,r6,xs,ys,zs) = mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)
  in w2n 1w < 32 ∧ w2n 1w < 32 ∧
     mc_div_pre (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out) ∧
     mc_idiv0_pre (l,r0',r3,r6,s.regs⟨11⟩,r20,xs,ys,zs)) -/
def mc_idiv_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 3) ∧
  let x := (s.clock,HOL.word_lsr (HOL.FAPPLY s.regs 10) 1,
    HOL.word_lsr (HOL.FAPPLY s.regs 11) 1,HOL.FAPPLY s.regs 3,
    s.arrays .In1,s.arrays .In2,s.arrays .Out)
  let (l,r0,r3,r6,xs,ys,zs) := mc_multiword.mc_div x
  HOL.w2n (HOL.n2w (α := α) 1) < 32 ∧ HOL.w2n (HOL.n2w (α := α) 1) < 32 ∧
    mc_multiword.mc_div_pre x ∧ mc_multiword.mc_idiv0_pre
      (l,r0,r3,r6,HOL.FAPPLY s.regs 11,
        HOL.n2w 1 &&& (HOL.FAPPLY s.regs 10 ^^^ HOL.FAPPLY s.regs 11),xs,ys,zs)

/- HOL4: mc_idiv0_raw_pre s ⇔
 ((((6 ∈ FDOM s.regs ∧ 20 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 3 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
 if s.regs⟨3⟩ = 0w then
 (let r10 = s.regs⟨0⟩; (l',_,r10',zs') = mc_fix (s.clock − 1,r10,r10,s.arrays Out);
      (l,r11',zs) = mc_add1_call (l',s.regs⟨20⟩,s.regs⟨6⟩,r10',zs')
  in mc_fix_pre (s.clock − 1,r10,r10,s.arrays Out) ∧ s.clock ≠ 0 ∧
     mc_add1_call_pre (l',s.regs⟨20⟩,s.regs⟨6⟩,r10',zs') ∧ if r11' = 0w then T else w2n 1w < 32)
 else (let r1 = s.regs⟨11⟩ ⋙ 1;
      (l,r6,ys,zs) = mc_div_sub_call (s.clock,r1,s.regs⟨20⟩,s.regs⟨6⟩,s.arrays In2,s.arrays Out)
  in w2n 1w < 32 ∧ mc_div_sub_call_pre (s.clock,r1,s.regs⟨20⟩,s.regs⟨6⟩,s.arrays In2,s.arrays Out) ∧
     mc_idiv_mod_header_pre (r6,s.regs⟨11⟩)) -/
def mc_idiv0_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 20) ∧ HOL.FDOM s.regs 11) ∧
    HOL.FDOM s.regs 3) ∧ HOL.FDOM s.regs 0) ∧
  if HOL.FAPPLY s.regs 3 = HOL.n2w 0 then
    let x := (s.clock - 1,HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 0,s.arrays .Out)
    let (l,_,r10,zs) := mc_multiword.mc_fix x
    let y := (l,HOL.FAPPLY s.regs 20,HOL.FAPPLY s.regs 6,r10,zs)
    let (_,r11,_) := mc_multiword.mc_add1_call y
    mc_multiword.mc_fix_pre x ∧ s.clock ≠ 0 ∧ mc_multiword.mc_add1_call_pre y ∧
      if r11 = HOL.n2w 0 then True else HOL.w2n (HOL.n2w (α := α) 1) < 32
  else
    let x := (s.clock,HOL.word_lsr (HOL.FAPPLY s.regs 11) 1,
      HOL.FAPPLY s.regs 20,HOL.FAPPLY s.regs 6,s.arrays .In2,s.arrays .Out)
    let (_,r6,_,_) := mc_multiword.mc_div_sub_call x
    HOL.w2n (HOL.n2w (α := α) 1) < 32 ∧ mc_multiword.mc_div_sub_call_pre x ∧
      mc_multiword.mc_idiv_mod_header_pre (r6,HOL.FAPPLY s.regs 11)

/- HOL4: mc_iadd_raw_pre s ⇔ (2 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧
 (let r10 = 1w && s.regs⟨1⟩; r11 = 1w && s.regs⟨2⟩ in
 if r10 = r11 then
 (let r1 = s.regs⟨1⟩ ⋙ 1; r2 = s.regs⟨2⟩ ⋙ 1;
      (r1',r2',r0,xs,ys) = mc_iadd1 (r1,r2,s.arrays In1,s.arrays In2);
      (l,_,_,_,_,r10',xs',ys',zs) = mc_add (s.clock,r1',r2',0w,0w,0w,xs,ys,s.arrays Out)
  in w2n 1w < 32 ∧ w2n 1w < 32 ∧ mc_iadd1_pre (r1,r2,s.arrays In1,s.arrays In2) ∧
     mc_add_pre (s.clock,r1',r2',0w,0w,0w,xs,ys,s.arrays Out) ∧ mc_iadd3_pre (r0,xs',ys') ∧ w2n 1w < 32)
 else (let (l,r10',xs,ys) = mc_compare (s.clock,s.regs⟨1⟩ ⋙ 1,s.regs⟨2⟩ ⋙ 1,s.arrays In1,s.arrays In2) in
  w2n 1w < 32 ∧ w2n 1w < 32 ∧ mc_compare_pre (s.clock,s.regs⟨1⟩ ⋙ 1,s.regs⟨2⟩ ⋙ 1,s.arrays In1,s.arrays In2) ∧
  if r10' = 0w then T else
  (let (r1,r2,r0,r12',xs',ys') = mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10',r10,xs,ys);
       (l',_,_,_,_,r10'',xs'',ys'',zs) = mc_sub (l,r1 ⋙ 1,r2 ⋙ 1,0w,0w,0w,xs',ys',s.arrays Out)
   in mc_iadd2_pre (s.regs⟨1⟩,s.regs⟨2⟩,r10',r10,xs,ys) ∧ w2n 1w < 32 ∧ w2n 1w < 32 ∧
      mc_sub_pre (l,r1 ⋙ 1,r2 ⋙ 1,0w,0w,0w,xs',ys',s.arrays Out) ∧ mc_iadd3_pre (r0,xs'',ys'') ∧ w2n 1w < 32))) -/
def mc_iadd_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 1) ∧
  let z := HOL.n2w (α := α) 0
  let shiftOK := HOL.w2n (HOL.n2w (α := α) 1) < 32
  let r10 := HOL.n2w 1 &&& HOL.FAPPLY s.regs 1
  let r11 := HOL.n2w 1 &&& HOL.FAPPLY s.regs 2
  if r10 = r11 then
    let x := (HOL.word_lsr (HOL.FAPPLY s.regs 1) 1,
      HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,s.arrays .In1,s.arrays .In2)
    let (r1,r2,r0,xs,ys) := mc_multiword.mc_iadd1 x
    let y := (s.clock,r1,r2,z,z,z,xs,ys,s.arrays .Out)
    let (_,_,_,_,_,_,xs',ys',_) := mc_multiword.mc_add y
    shiftOK ∧ shiftOK ∧ mc_multiword.mc_iadd1_pre x ∧ mc_multiword.mc_add_pre y ∧
      mc_multiword.mc_iadd3_pre (r0,xs',ys') ∧ shiftOK
  else
    let x := (s.clock,HOL.word_lsr (HOL.FAPPLY s.regs 1) 1,
      HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,s.arrays .In1,s.arrays .In2)
    let (l,r10',xs,ys) := mc_multiword.mc_compare x
    shiftOK ∧ shiftOK ∧ mc_multiword.mc_compare_pre x ∧
    if r10' = z then True else
      let y := (HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 2,r10',r10,xs,ys)
      let (r1,r2,r0,_,xs',ys') := mc_multiword.mc_iadd2 y
      let t := (l,HOL.word_lsr r1 1,HOL.word_lsr r2 1,z,z,z,xs',ys',s.arrays .Out)
      let (_,_,_,_,_,_,xs'',ys'',_) := mc_multiword.mc_sub t
      mc_multiword.mc_iadd2_pre y ∧ shiftOK ∧ shiftOK ∧ mc_multiword.mc_sub_pre t ∧
        mc_multiword.mc_iadd3_pre (r0,xs'',ys'') ∧ shiftOK
/- HOL4: mc_div_test_raw_pre s = (λs.
 (((((10 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs) ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 7 ∈ FDOM s.regs) ∧
 (let (r0,r6,r7,r8,r9,r10,r11) = mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)
  in mc_cmp_mul2_pre (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩) ∧
  if r0 = 0w then T else (let r6' = mc_sub1 r6;
      (r0',_,r2',_) = mc_single_mul_add (r6',0w,r8,0w)
  in mc_sub1_pre r6 ∧ mc_single_mul_add_pre (r6',0w,r8,0w) ∧ mc_cmp2_pre (r0',r2' + 1w,r10,r11)))) -/
def mc_div_test_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 6) ∧ HOL.FDOM s.regs 8) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 7) ∧
  let x := (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 8,
    HOL.FAPPLY s.regs 9,HOL.FAPPLY s.regs 10,HOL.FAPPLY s.regs 11)
  let (r0,r6,_,r8,_,r10,r11) := mc_multiword.mc_cmp_mul2 x
  mc_multiword.mc_cmp_mul2_pre x ∧
  if r0 = HOL.n2w 0 then True else
    let r6' := mc_multiword.mc_sub1 r6
    let y := (r6',HOL.n2w 0,r8,HOL.n2w 0)
    let (r0',_,r2',_) := mc_multiword.mc_single_mul_add y
    mc_multiword.mc_sub1_pre r6 ∧ mc_multiword.mc_single_mul_add_pre y ∧
      mc_multiword.mc_cmp2_pre (r0',r2' + HOL.n2w 1,r10,r11)

/- HOL4: mc_div_sub_loop_raw_pre s = (λs.
 (((((((10 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs) ∧ 12 ∈ FDOM s.regs) ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧
  11 ∈ FDOM s.regs) ∧ 7 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 if s.regs⟨9⟩ = s.regs⟨11⟩ then
 (let r0 = s.regs⟨12⟩; r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳ in
  w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧ mc_div_sub_pre (r0,r3,s.regs⟨8⟩) ∧ w2n s.regs⟨10⟩ < LENGTH (s.arrays Out))
 else (let r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳;
      (r0',_,r2') = mc_single_mul (s.regs⟨6⟩,s.regs⟨1⟩,r2);
      (r0'',_,r2'') = mc_single_mul (s.regs⟨7⟩,s.regs⟨12⟩,r0');
      r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳
  in w2n s.regs⟨11⟩ < LENGTH (s.arrays In2) ∧ mc_single_mul_pre (s.regs⟨6⟩,s.regs⟨1⟩,r2) ∧
     mc_single_mul_pre (s.regs⟨7⟩,s.regs⟨12⟩,r0') ∧ w2n s.regs⟨10⟩ < LENGTH (s.arrays Out) ∧
     mc_div_sub_pre (r0'',r3,s.regs⟨8⟩) ∧ w2n s.regs⟨10⟩ < LENGTH (s.arrays Out))) -/
def mc_div_sub_loop_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (((((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 6) ∧ HOL.FDOM s.regs 12) ∧
    HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 11) ∧
    HOL.FDOM s.regs 7) ∧ HOL.FDOM s.regs 1) ∧
  let r3 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
  let bound := HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    bound ∧ mc_multiword.mc_div_sub_pre (HOL.FAPPLY s.regs 12,r3,HOL.FAPPLY s.regs 8) ∧ bound
  else
    let x := (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 1,
      HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2))
    let (r0,_,_) := mc_multiword.mc_single_mul x
    let y := (HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 12,r0)
    let (r0',_,_) := mc_multiword.mc_single_mul y
    HOL.w2n (HOL.FAPPLY s.regs 11) < (s.arrays .In2).length ∧
      mc_multiword.mc_single_mul_pre x ∧ mc_multiword.mc_single_mul_pre y ∧ bound ∧
      mc_multiword.mc_div_sub_pre (r0',r3,HOL.FAPPLY s.regs 8) ∧ bound

/- HOL4: mc_div_sub_call_raw_pre s ⇔ ((6 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 if s.regs⟨2⟩ = 0w then T else if s.regs⟨6⟩ = 0w then T else
 (let (l,_,r8',_,_,ys,zs) = mc_div_sub1 (s.clock,s.regs⟨1⟩,s.regs⟨6⟩,s.regs⟨6⟩,s.arrays In2,s.arrays Out)
  in mc_div_sub1_pre (s.clock,s.regs⟨1⟩,s.regs⟨6⟩,s.regs⟨6⟩,s.arrays In2,s.arrays Out) ∧
     mc_fix_pre (l − 1,r8',s.regs⟨1⟩,zs) ∧ l ≠ 0) -/
def mc_div_sub_call_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 1) ∧
  if HOL.FAPPLY s.regs 2 = HOL.n2w 0 then True else
  if HOL.FAPPLY s.regs 6 = HOL.n2w 0 then True else
    let x := (s.clock,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 6,
      s.arrays .In2,s.arrays .Out)
    let (l,_,r8,_,_,_,zs) := mc_multiword.mc_div_sub1 x
    mc_multiword.mc_div_sub1_pre x ∧
      mc_multiword.mc_fix_pre (l - 1,r8,HOL.FAPPLY s.regs 1,zs) ∧ l ≠ 0

/- HOL4: mc_div_sub_aux_raw_pre s ⇔ ((8 ∈ FDOM s.regs ∧ 9 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 (let r10 = 0w; r1 = s.regs⟨1⟩ + 1w; r4 = 1w in
  mc_div_sub_aux1_pre (s.clock − 1,r1,r4,s.regs⟨8⟩,s.regs⟨9⟩,r10,s.arrays In2,s.arrays Out) ∧ s.clock ≠ 0) -/
def mc_div_sub_aux_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
  mc_multiword.mc_div_sub_aux1_pre (s.clock - 1,HOL.FAPPLY s.regs 1 + HOL.n2w 1,
    HOL.n2w 1,HOL.FAPPLY s.regs 8,HOL.FAPPLY s.regs 9,HOL.n2w 0,s.arrays .In2,s.arrays .Out) ∧
  s.clock ≠ 0

/- HOL4: mc_div_sub1_raw_pre s ⇔ ((8 ∈ FDOM s.regs ∧ 9 ∈ FDOM s.regs) ∧ 1 ∈ FDOM s.regs) ∧
 mc_div_sub_aux_pre (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out) -/
def mc_div_sub1_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
  mc_multiword.mc_div_sub_aux_pre (s.clock,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 8,
    HOL.FAPPLY s.regs 9,s.arrays .In2,s.arrays .Out)

/- HOL4: mc_div_raw_pre s ⇔ ((3 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs) ∧ 0 ∈ FDOM s.regs) ∧
 if s.regs⟨0⟩ <₊ s.regs⟨1⟩ then mc_div0_pre (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)
 else if s.regs⟨1⟩ = 1w then mc_div1_pre (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)
 else (let r10 = s.regs⟨1⟩ + -1w; r1 = (s.arrays In2)❲w2n r10❳;
      (l',r2') = mc_calc_d (s.clock − 1,r1,1w)
  in w2n r10 < LENGTH (s.arrays In2) ∧ mc_calc_d_pre (s.clock − 1,r1,1w) ∧ s.clock ≠ 0 ∧
     mc_div3_pre (l',r2',s.regs⟨1⟩,s.regs⟨0⟩,s.regs⟨3⟩,s.regs⟨0⟩,s.arrays In1,s.arrays In2,s.arrays Out)) -/
def mc_div_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
  let x := (s.clock,HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 3,
    s.arrays .In1,s.arrays .In2,s.arrays .Out)
  if HOL.word_lo (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 1) then mc_multiword.mc_div0_pre x
  else if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then mc_multiword.mc_div1_pre x
  else
    let r10 := HOL.FAPPLY s.regs 1 - HOL.n2w 1
    let y := (s.clock - 1,HOL.EL (HOL.w2n r10) (s.arrays .In2),HOL.n2w 1)
    let (l,r2) := mc_multiword.mc_calc_d y
    HOL.w2n r10 < (s.arrays .In2).length ∧ mc_multiword.mc_calc_d_pre y ∧ s.clock ≠ 0 ∧
      mc_multiword.mc_div3_pre (l,r2,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 0,
        HOL.FAPPLY s.regs 3,HOL.FAPPLY s.regs 0,s.arrays .In1,s.arrays .In2,s.arrays .Out)

/- HOL4: mc_div_loop_raw_pre s = (λs.
 (((((14 ∈ FDOM s.regs ∧ 10 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 15 ∈ FDOM s.regs) ∧ 7 ∈ FDOM s.regs) ∧
 if s.regs⟨10⟩ = 0w then T else
 (let r10 = s.regs⟨10⟩ + s.regs⟨9⟩ + -1w; r0 = (s.arrays Out)❲w2n r10❳;
      r1 = (s.arrays Out)❲w2n (r10 + -1w)❳; r2 = (s.arrays Out)❲w2n (r10 + -1w + -1w)❳;
      (l,r6,_,_,_,_,_) = mc_div_guess (s.clock,s.regs⟨15⟩,s.regs⟨14⟩,r2,r1,r0);
      (l',r6',r7',r9',r10',_,ys,zs) = mc_div_adjust (l,s.regs⟨7⟩,r6,s.regs⟨9⟩,s.regs⟨10⟩ + -1w,s.arrays In2,s.arrays Out);
      r10'' = r10' + -1w * r9' + -1w;
      (l'',_,_,_,r10'³',_,ys',zs') = mc_div_sub_loop (l' − 1,0w,r6',r7',1w,r9',r10'',0w,0w,ys,zs)
  in w2n r10 < LENGTH (s.arrays Out) ∧ w2n (r10 + -1w) < LENGTH (s.arrays Out) ∧
     w2n (r10 + -1w + -1w) < LENGTH (s.arrays Out) ∧
     mc_div_guess_pre (s.clock,s.regs⟨15⟩,s.regs⟨14⟩,r2,r1,r0) ∧
     mc_div_adjust_pre (l,s.regs⟨7⟩,r6,s.regs⟨9⟩,s.regs⟨10⟩ + -1w,s.arrays In2,s.arrays Out) ∧
     mc_div_sub_loop_pre (l' − 1,0w,r6',r7',1w,r9',r10'',0w,0w,ys,zs) ∧ l' ≠ 0 ∧ w2n (r10'³' + -1w) < LENGTH zs')) -/
def mc_div_loop_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (((((HOL.FDOM s.regs 14 ∧ HOL.FDOM s.regs 10) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 15) ∧ HOL.FDOM s.regs 7) ∧
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then True else
    let r10 := HOL.FAPPLY s.regs 10 + HOL.FAPPLY s.regs 9 - HOL.n2w 1
    let r10' := r10 - HOL.n2w 1
    let r10'' := r10' - HOL.n2w 1
    let x := (s.clock,HOL.FAPPLY s.regs 15,HOL.FAPPLY s.regs 14,
      HOL.EL (HOL.w2n r10'') (s.arrays .Out),HOL.EL (HOL.w2n r10') (s.arrays .Out),
      HOL.EL (HOL.w2n r10) (s.arrays .Out))
    let (l,r6,_,_,_,_,_) := mc_multiword.mc_div_guess x
    let y := (l,HOL.FAPPLY s.regs 7,r6,HOL.FAPPLY s.regs 9,
      HOL.FAPPLY s.regs 10 - HOL.n2w 1,s.arrays .In2,s.arrays .Out)
    let (l',r6',r7',r9',r10',_,ys,zs) := mc_multiword.mc_div_adjust y
    let t := (l' - 1,HOL.n2w 0,r6',r7',HOL.n2w 1,r9',r10' - r9' - HOL.n2w 1,
      HOL.n2w 0,HOL.n2w 0,ys,zs)
    let (_,_,_,_,r10'',_,_,zs') := mc_multiword.mc_div_sub_loop t
    HOL.w2n r10 < (s.arrays .Out).length ∧ HOL.w2n (r10 - HOL.n2w 1) < (s.arrays .Out).length ∧
      HOL.w2n (r10 - HOL.n2w 1 - HOL.n2w 1) < (s.arrays .Out).length ∧
      mc_multiword.mc_div_guess_pre x ∧ mc_multiword.mc_div_adjust_pre y ∧
      mc_multiword.mc_div_sub_loop_pre t ∧ l' ≠ 0 ∧ HOL.w2n (r10'' - HOL.n2w 1) < zs'.length

/- HOL4: mc_div_guess_raw_pre s ⇔
 ((((10 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs) ∧ 9 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧ 7 ∈ FDOM s.regs) ∧
 (let r0 = s.regs⟨10⟩; r1 = s.regs⟨8⟩; r2 = s.regs⟨11⟩; r6 = FST (mc_div_r1 (r0,r1,r2)) in
  mc_div_r1_pre (r0,r1,r2) ∧ mc_div_test_pre (s.clock − 1,r6,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩) ∧ s.clock ≠ 0) -/
def mc_div_guess_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 7) ∧
  let x := (HOL.FAPPLY s.regs 10,HOL.FAPPLY s.regs 8,HOL.FAPPLY s.regs 11)
  mc_multiword.mc_div_r1_pre x ∧ mc_multiword.mc_div_test_pre
    (s.clock - 1,(mc_multiword.mc_div_r1 x).1,HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 8,
      HOL.FAPPLY s.regs 9,HOL.FAPPLY s.regs 10,HOL.FAPPLY s.regs 11) ∧ s.clock ≠ 0
/- HOL4: mc_div_adjust_raw_pre is the generated precondition for mc_div_adjust_raw. -/
def mc_div_adjust_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 6) ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 7)) ∧
  let z := HOL.n2w (α := α) 0
  let x := (s.clock - 1, z, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, z,
    HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, z, z, s.arrays .In2, s.arrays .Out)
  let (l,r6,r7,r8,r9,r10,r11,ys,zs) := mc_multiword.mc_adjust_aux x
  mc_multiword.mc_adjust_aux_pre x ∧ s.clock ≠ 0 ∧
    (r7 = z ∨ r8 = z ∨ True)

/- HOL4: mc_div3_raw_pre is the generated precondition for mc_div3_raw. -/
def mc_div3_raw_pre {α : Type} (s : state α) : Prop :=
  (((((HOL.FDOM s.regs 18 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 9) ∧
    HOL.FDOM s.regs 19) ∧ HOL.FDOM s.regs 7)) ∧
  let z := HOL.n2w (α := α) 0
  let x1 := (s.clock - 1, z, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9, z, z,
    s.arrays .In1, s.arrays .Out)
  let (l1,_,r8,_,r10,xs,zs) := mc_multiword.mc_mul_by_single x1
  let zs0 := HOL.LUPDATE z (HOL.w2n r10) zs
  let x2 := (l1 - 1, z, z, z, r8, HOL.FAPPLY s.regs 7, z, s.arrays .In2)
  let (l2,r0,r1,r8',r9,_,ys) := mc_multiword.mc_top_two x2
  let r10' := HOL.FAPPLY s.regs 19 - HOL.n2w 1 * r9 + HOL.n2w 2
  let x3 := (l2 - 1, r8', r9, r10', r9, r0, r1, ys, zs0)
  let (l3,r7',r9',_,_,_,_,ys',zs') := mc_multiword.mc_div_loop x3
  let x4 := (l3, r7', r10', r9', r9', HOL.FAPPLY s.regs 18, xs, ys', zs')
  mc_multiword.mc_mul_by_single_pre x1 ∧ s.clock ≠ 0 ∧
    HOL.w2n r10 < zs.length ∧ mc_multiword.mc_top_two_pre x2 ∧ l1 ≠ 0 ∧
    mc_multiword.mc_div_loop_pre x3 ∧ l2 ≠ 0 ∧ mc_multiword.mc_div2_pre x4

/- HOL4: mc_div2_raw_pre is the generated precondition for mc_div2_raw. -/
def mc_div2_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 18 ∧ HOL.FDOM s.regs 10) ∧ HOL.FDOM s.regs 8) ∧
    HOL.FDOM s.regs 11) ∧ HOL.FDOM s.regs 7) ∧
  let z := HOL.n2w (α := α) 0
  let x := (s.clock - 1, z, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 10, s.arrays .Out)
  let (l1,_,_,_,zs) := mc_multiword.mc_simple_div1 x
  let y := (l1 - 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 11, zs)
  let (l2,_,r10,zs') := mc_multiword.mc_fix y
  if HOL.FAPPLY s.regs 18 = z then
    let q := (l2 - 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 11, z, zs')
    mc_multiword.mc_simple_div1_pre x ∧ s.clock ≠ 0 ∧ mc_multiword.mc_fix_pre y ∧ l1 ≠ 0 ∧
      mc_multiword.mc_copy_down_pre q ∧ l2 ≠ 0
  else mc_multiword.mc_simple_div1_pre x ∧ s.clock ≠ 0 ∧ mc_multiword.mc_fix_pre y ∧ l1 ≠ 0

/- HOL4: mc_div1_raw_pre is the generated precondition for mc_div1_raw. -/
def mc_div1_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 0) ∧
  let z := HOL.n2w (α := α) 0
  let x := (s.clock - 1, z,
    HOL.EL (HOL.w2n z) (s.arrays .In2), HOL.FAPPLY s.regs 0,
    s.arrays .In1, s.arrays .Out)
  let (_,_,_,_,_,zs) := mc_multiword.mc_simple_div x
  HOL.w2n z < (s.arrays .In2).length ∧
    mc_multiword.mc_simple_div_pre x ∧ s.clock ≠ 0 ∧
    (HOL.FAPPLY s.regs 3 = z ∨ HOL.w2n z < zs.length)

/- HOL4: mc_div0_raw_pre is the generated precondition for mc_div0_raw. -/
def mc_div0_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 1) ∧ HOL.FDOM s.regs 0) ∧
  let z := HOL.n2w (α := α) 0
  if HOL.FAPPLY s.regs 3 = z then True else
    let x := (s.clock - 1, z, HOL.FAPPLY s.regs 1, s.arrays .Out)
    let (l,_,zs) := mc_multiword.mc_mul_zero x
    let y := (l - 1, HOL.FAPPLY s.regs 0, s.arrays .In1, zs)
    mc_multiword.mc_mul_zero_pre x ∧ s.clock ≠ 0 ∧ mc_multiword.mc_copy_over_pre y ∧ l ≠ 0

/- HOL4: mc_compare_raw_pre is the generated precondition for mc_compare_raw. -/
def mc_compare_raw_pre {α : Type} (s : state α) : Prop :=
  (HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11) ∧
  if HOL.word_lo (HOL.FAPPLY s.regs 10) (HOL.FAPPLY s.regs 11) then True else
  if HOL.word_lo (HOL.FAPPLY s.regs 11) (HOL.FAPPLY s.regs 10) then True else
    let x := (s.clock - 1, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2)
    mc_multiword.mc_cmp_pre x ∧ s.clock ≠ 0

/- HOL4: mc_cmp_raw_pre is the generated precondition for mc_cmp_raw. -/
def mc_cmp_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  HOL.FDOM s.regs 10 ∧
  if HOL.FAPPLY s.regs 10 = HOL.n2w (α := α) 0 then True else
    let r10 := HOL.FAPPLY s.regs 10 - HOL.n2w (α := α) 1
    HOL.w2n r10 < (s.arrays .In1).length ∧ HOL.w2n r10 < (s.arrays .In2).length

/- HOL4: mc_adjust_aux_raw_pre is the generated precondition for mc_adjust_aux_raw. -/
def mc_adjust_aux_raw_pre {α : Type} (_ : state α) (s : state α) : Prop :=
  (((((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 6) ∧ HOL.FDOM s.regs 12) ∧
    HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 11) ∧
    HOL.FDOM s.regs 7) ∧ HOL.FDOM s.regs 1) ∧
  let z := HOL.n2w (α := α) 0
  let r3 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length ∧
      mc_multiword.mc_adj_cmp_pre (HOL.FAPPLY s.regs 12,r3,HOL.FAPPLY s.regs 8)
  else
    let r2 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2)
    let (r0,_,_) := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 1,r2)
    let (r0',_,_) := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 12,r0)
    HOL.w2n (HOL.FAPPLY s.regs 11) < (s.arrays .In2).length ∧
      mc_multiword.mc_single_mul_pre (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 1,r2) ∧
      mc_multiword.mc_single_mul_pre (HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 12,r0) ∧
      HOL.w2n (HOL.FAPPLY s.regs 10) < (s.arrays .Out).length ∧
      mc_multiword.mc_adj_cmp_pre (r0',r3,HOL.FAPPLY s.regs 8)

/- HOL4: mc_add_raw_pre is the generated precondition for mc_add_raw. -/
def mc_add_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 2) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
  let r2 := -HOL.n2w (α := α) 1 * HOL.FAPPLY s.regs 1 + HOL.FAPPLY s.regs 2
  mc_multiword.mc_add_loop_pre
    (s.clock, HOL.FAPPLY s.regs 1, r2, HOL.FAPPLY s.regs 8,
      HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)

/- HOL4: mc_add_loop_raw_pre is the generated precondition for mc_add_loop_raw. -/
def mc_add_loop_raw_pre {α : Type} (s : state α) : Prop :=
  ((((HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 8) ∧ HOL.FDOM s.regs 2) ∧
    HOL.FDOM s.regs 9) ∧ HOL.FDOM s.regs 1) ∧
  let z := HOL.n2w (α := α) 0
  let r1 := HOL.FAPPLY s.regs 1 + HOL.n2w 1
  let r2 := HOL.FAPPLY s.regs 2 + HOL.n2w 1
  let x := (s.clock - 1, r1, z, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9,
    HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)
  let (l,_,r3,r8,_,r10,xs,_,zs) := mc_multiword.mc_add_loop1 x
  let y := (l - 1, r2, r3, r8, z, r10, xs, zs)
  let (l2,r1',r3',r8',r9',r10',xs',zs') := mc_multiword.mc_add_loop2 y
  mc_multiword.mc_add_loop1_pre x ∧ s.clock ≠ 0 ∧ mc_multiword.mc_add_loop2_pre y ∧ l ≠ 0 ∧
    (r3' = z ∨ HOL.w2n r10' < zs'.length)
/- HOL4: ∀s. mc_add1_call_raw_pre s ⇔
  ((6 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs) ∧ 11 ∈ FDOM s.regs) ∧
  if s.regs⟨2⟩ = 0w then T else if s.regs⟨6⟩ = 0w then T else
    mc_add1_pre (s.clock − 1,¬0w,0w,s.regs⟨11⟩,s.arrays Out) ∧ s.clock ≠ 0 -/
def mc_add1_call_raw_pre {α : Type} (s : state α) : Prop :=
  ((HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 2) ∧ HOL.FDOM s.regs 11) ∧
    if HOL.FAPPLY s.regs 2 = HOL.n2w 0 then True else
    if HOL.FAPPLY s.regs 6 = HOL.n2w 0 then True else
      mc_multiword.mc_add1_pre
        (s.clock - 1, ~~~(HOL.n2w 0), HOL.n2w 0, HOL.FAPPLY s.regs 11, s.arrays .Out) ∧
      s.clock ≠ 0

/- HOL4: the remaining mc_*_raw definitions return the two-branch state result. -/
/- HOL4: ∀s. mc_sub_raw s =
  let r2 = -1w * s.regs⟨1⟩ + s.regs⟨2⟩;
      (l',r1,r2',r8',r9',r10',xs',ys',zs') =
        mc_sub_loop (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,
                    s.arrays In1,s.arrays In2,s.arrays Out);
      (l'',r8'',r10,zs'') = mc_fix (l' − 1,r8',r10',zs')
  in INR (clock_write l'' (array_write In1 xs' (array_write In2 ys'
    (array_write Out zs'' (reg_write 1 (SOME r1) (reg_write 2 (SOME r2')
      (reg_write 3 NONE (reg_write 8 (SOME r8'') (reg_write 9 (SOME r9')
        (reg_write 10 (SOME r10) s)))))))))) -/
def mc_sub_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r2 := -HOL.FAPPLY s.regs 1 + HOL.FAPPLY s.regs 2
  let (l',r1,r2',r8',r9',r10',xs',ys',zs') := mc_multiword.mc_sub_loop
    (s.clock, HOL.FAPPLY s.regs 1, r2, HOL.FAPPLY s.regs 8,
      HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
      s.arrays .In1, s.arrays .In2, s.arrays .Out)
  let (l'',r8'',r10,zs'') := mc_multiword.mc_fix (l' - 1, r8', r10', zs')
  .inr (clock_write l'' (array_write .In1 xs' (array_write .In2 ys'
    (array_write .Out zs'' (reg_write 1 (some r1) (reg_write 2 (some r2')
      (reg_write 3 none (reg_write 8 (some r8'') (reg_write 9 (some r9')
        (reg_write 10 (some r10) s))))))))))
/- HOL4: mc_sub_loop_raw s =
 (let r1 = s.regs⟨1⟩ + 1w; r2 = s.regs⟨2⟩ + 1w; r3 = 1w; r8 = s.regs⟨8⟩;
      (l',_,r3,r8',_,r10',xs',ys',zs') = mc_sub_loop1
        (s.clock − 1,r1,r3,r8,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out);
      (l'',r1,_,r8'',r9',r10'',xs'',zs'') = mc_sub_loop2 (l' − 1,r2,r3,r8',0w,r10',xs',zs')
  in INR (clock_write l'' (array_write In1 xs'' (array_write In2 ys' (array_write Out zs''
    (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 3 NONE (reg_write 8 (SOME r8'')
      (reg_write 9 (SOME r9') (reg_write 10 (SOME r10'') s))))))))))) -/
def mc_sub_loop_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r2 := HOL.FAPPLY s.regs 2 + HOL.n2w 1
  let (l,_,r3,r8,_,r10,xs,ys,zs) := mc_multiword.mc_sub_loop1
    (s.clock - 1, HOL.FAPPLY s.regs 1 + HOL.n2w 1, HOL.n2w 1,
      HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
      s.arrays .In1, s.arrays .In2, s.arrays .Out)
  let (l,r1,_,r8,r9,r10,xs,zs) := mc_multiword.mc_sub_loop2
    (l - 1,r2,r3,r8,HOL.n2w 0,r10,xs,zs)
  .inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
    (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 3 none
      (reg_write 8 (some r8) (reg_write 9 (some r9) (reg_write 10 (some r10) s))))))))))
/- HOL4: ∀s. mc_simple_div_raw s =
  if s.regs⟨10⟩ = 0w then
    INR (clock_write s.clock (array_write In1 (s.arrays In1)
      (array_write Out (s.arrays Out) (reg_write 0 NONE
        (reg_write 2 (SOME s.regs⟨2⟩) (reg_write 9 (SOME s.regs⟨9⟩)
          (reg_write 10 (SOME s.regs⟨10⟩) s)))))))
  else
    let r10 = s.regs⟨10⟩ − 1w; r0 = (s.arrays In1)❲w2n r10❳;
        (r0',r2,r9') = mc_single_div (r0,s.regs⟨2⟩,s.regs⟨9⟩);
        zs = (s.arrays Out)❲w2n r10 ↦ r0'❳
    in INL (clock_write s.clock (array_write In1 (s.arrays In1)
      (array_write Out zs (reg_write 0 NONE (reg_write 2 (SOME r2)
        (reg_write 9 (SOME r9') (reg_write 10 (SOME r10) s))))))) -/
def mc_simple_div_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1)
      (array_write .Out (s.arrays .Out) (reg_write 0 none
        (reg_write 2 (some (HOL.FAPPLY s.regs 2))
          (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s)))))))
  else
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let r0 := HOL.EL (HOL.w2n r10) (s.arrays .In1)
    let (r0',r2,r9') := mc_multiword.mc_single_div
      (r0, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9)
    let zs := HOL.LUPDATE r0' (HOL.w2n r10) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1)
      (array_write .Out zs (reg_write 0 none (reg_write 2 (some r2)
        (reg_write 9 (some r9') (reg_write 10 (some r10) s)))))))
/- HOL4: ∀s. mc_simple_div1_raw s =
  if s.regs⟨10⟩ = 0w then
    INR (clock_write s.clock (array_write Out (s.arrays Out)
      (reg_write 0 NONE (reg_write 2 (SOME s.regs⟨2⟩)
        (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩) s))))))
  else
    let r10 = s.regs⟨10⟩ − 1w; r0 = (s.arrays Out)❲w2n r10❳;
        (r0',r2,r9') = mc_single_div (r0,s.regs⟨2⟩,s.regs⟨9⟩);
        zs = (s.arrays Out)❲w2n r10 ↦ r0'❳
    in INL (clock_write s.clock (array_write Out zs
      (reg_write 0 NONE (reg_write 2 (SOME r2)
        (reg_write 9 (SOME r9') (reg_write 10 (SOME r10) s)))))) -/
def mc_simple_div1_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .Out (s.arrays .Out)
      (reg_write 0 none (reg_write 2 (some (HOL.FAPPLY s.regs 2))
        (reg_write 9 (some (HOL.FAPPLY s.regs 9))
          (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s))))))
  else
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let r0 := HOL.EL (HOL.w2n r10) (s.arrays .Out)
    let (r0',r2,r9') := mc_multiword.mc_single_div
      (r0, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9)
    let zs := HOL.LUPDATE r0' (HOL.w2n r10) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .Out zs
      (reg_write 0 none (reg_write 2 (some r2)
        (reg_write 9 (some r9') (reg_write 10 (some r10) s))))))
/- HOL4: ∀s. mc_mul_raw s =
  if s.regs⟨7⟩ = 0w then
    let r10 = s.regs⟨10⟩ + s.regs⟨9⟩
    in INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (array_write Out (s.arrays Out) (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE
        (reg_write 3 NONE (reg_write 4 NONE (reg_write 7 NONE (reg_write 8 NONE
          (reg_write 9 NONE (reg_write 10 (SOME r10) (reg_write 11 NONE (reg_write 12 NONE s)))))))))))))))
  else
    let r7 = s.regs⟨7⟩ − 1w; r8 = (s.arrays In1)❲w2n s.regs⟨12⟩❳; r12 = s.regs⟨12⟩ + 1w;
        (l',_,r9,r10',ys',zs') = mc_mul_pass (s.clock − 1,0w,r8,s.regs⟨9⟩,s.regs⟨10⟩,0w,s.arrays In2,s.arrays Out);
        r10 = r10' − r9
    in INL (clock_write l' (array_write In1 (s.arrays In1) (array_write In2 ys' (array_write Out zs'
      (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
        (reg_write 7 (SOME r7) (reg_write 8 NONE (reg_write 9 (SOME r9) (reg_write 10 (SOME r10)
          (reg_write 11 NONE (reg_write 12 (SOME r12) s))))))))))))))) -/
def mc_mul_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 7 = HOL.n2w 0 then
    let r10 := HOL.FAPPLY s.regs 10 + HOL.FAPPLY s.regs 9
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (array_write .Out (s.arrays .Out) (reg_write 0 none (reg_write 1 none (reg_write 2 none
        (reg_write 3 none (reg_write 4 none (reg_write 7 none (reg_write 8 none
          (reg_write 9 none (reg_write 10 (some r10) (reg_write 11 none (reg_write 12 none s)))))))))))))))
  else
    let r7 := HOL.FAPPLY s.regs 7 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 12)) (s.arrays .In1)
    let r12 := HOL.FAPPLY s.regs 12 + HOL.n2w 1
    let (l',_,r9,r10',ys',zs') := mc_multiword.mc_mul_pass
      (s.clock - 1, HOL.n2w 0, r8, HOL.FAPPLY s.regs 9,
        HOL.FAPPLY s.regs 10, HOL.n2w 0, s.arrays .In2, s.arrays .Out)
    let r10 := r10' + -r9
    .inl (clock_write l' (array_write .In1 (s.arrays .In1) (array_write .In2 ys' (array_write .Out zs'
      (reg_write 0 none (reg_write 1 none (reg_write 2 none (reg_write 3 none (reg_write 4 none
        (reg_write 7 (some r7) (reg_write 8 none (reg_write 9 (some r9) (reg_write 10 (some r10)
          (reg_write 11 none (reg_write 12 (some r12) s)))))))))))))))
/- HOL4: ∀s. mc_mul_pass_raw s =
  if s.regs⟨9⟩ = s.regs⟨11⟩ then
    let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ s.regs⟨1⟩❳
    in INR (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out zs
      (reg_write 0 NONE (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 2 NONE
        (reg_write 3 NONE (reg_write 4 NONE (reg_write 8 NONE
          (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME (s.regs⟨10⟩ + 1w))
            (reg_write 11 NONE s))))))))))))
  else
    let r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳; r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳;
        (r0',_,r2',_) = mc_single_mul_add (s.regs⟨8⟩,s.regs⟨1⟩,r2,r3);
        zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0'❳
    in INL (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out zs
      (reg_write 0 NONE (reg_write 1 (SOME r2') (reg_write 2 NONE (reg_write 3 NONE
        (reg_write 4 NONE (reg_write 8 (SOME s.regs⟨8⟩) (reg_write 9 (SOME s.regs⟨9⟩)
          (reg_write 10 (SOME (s.regs⟨10⟩ + 1w)) (reg_write 11 (SOME (s.regs⟨11⟩ + 1w)) s)))))))))))) -/
def mc_mul_pass_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    let zs := HOL.LUPDATE (HOL.FAPPLY s.regs 1) (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inr (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out zs
      (reg_write 0 none (reg_write 1 (some (HOL.FAPPLY s.regs 1)) (reg_write 2 none
        (reg_write 3 none (reg_write 4 none (reg_write 8 none
          (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) (reg_write 11 none s))))))))))))
  else
    let r3 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    let r2 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2)
    let (r0',_,r2',_) := mc_multiword.mc_single_mul_add
      (HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 1, r2, r3)
    let zs := HOL.LUPDATE r0' (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out zs
      (reg_write 0 none (reg_write 1 (some r2') (reg_write 2 none (reg_write 3 none
        (reg_write 4 none (reg_write 8 (some (HOL.FAPPLY s.regs 8))
          (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1))
              (reg_write 11 (some (HOL.FAPPLY s.regs 11 + HOL.n2w 1)) s))))))))))))
/- HOL4: ∀s. mc_mul_by_single_raw s =
  if s.regs⟨9⟩ = s.regs⟨11⟩ then
    let zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ s.regs⟨1⟩❳
    in INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write Out zs
      (reg_write 0 NONE (reg_write 1 (SOME s.regs⟨1⟩) (reg_write 2 NONE
        (reg_write 3 NONE (reg_write 4 NONE (reg_write 8 (SOME s.regs⟨8⟩)
          (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME (s.regs⟨10⟩ + 1w)
            (reg_write 11 NONE s))))))))))))
  else
    let r2 = (s.arrays In1)❲w2n s.regs⟨11⟩❳; (r0',_,r2') =
      mc_single_mul_add (s.regs⟨8⟩,s.regs⟨1⟩,r2,0w); zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r0'❳
    in INL (clock_write s.clock (array_write In1 (s.arrays In1) (array_write Out zs
      (reg_write 0 NONE (reg_write 1 (SOME r2') (reg_write 2 NONE (reg_write 3 NONE
        (reg_write 4 NONE (reg_write 8 (SOME s.regs⟨8⟩) (reg_write 9 (SOME s.regs⟨9⟩)
          (reg_write 10 (SOME (s.regs⟨10⟩ + 1w)) (reg_write 11 (SOME (s.regs⟨11⟩ + 1w)) s)))))))))))) -/
def mc_mul_by_single_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    let zs := HOL.LUPDATE (HOL.FAPPLY s.regs 1) (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .Out zs
      (reg_write 0 none (reg_write 1 (some (HOL.FAPPLY s.regs 1)) (reg_write 2 none
        (reg_write 3 none (reg_write 4 none (reg_write 8 (some (HOL.FAPPLY s.regs 8))
          (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) (reg_write 11 none s))))))))))))
  else
    let r2 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In1)
    let (r0',_,r2',_) := mc_multiword.mc_single_mul_add
      (HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 1, r2, HOL.n2w 0)
    let zs := HOL.LUPDATE r0' (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .Out zs
      (reg_write 0 none (reg_write 1 (some r2') (reg_write 2 none (reg_write 3 none
        (reg_write 4 none (reg_write 8 (some (HOL.FAPPLY s.regs 8))
          (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1))
              (reg_write 11 (some (HOL.FAPPLY s.regs 11 + HOL.n2w 1)) s))))))))))))
/- HOL4: mc_iop_raw s =
 if s.regs⟨3⟩ <₊ 2w then
 (let r1 = FST (mc_isub_flip (s.regs⟨1⟩,s.regs⟨3⟩)); r2 = r1; r1 = s.regs⟨0⟩;
 l' = FST (mc_iadd (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (SND (mc_iadd (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out)))));
 xs' = FST (SND (SND (mc_iadd (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out))));
 ys' = FST (SND (SND (SND (mc_iadd (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r10 = FST (SND (mc_iadd (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out)))
 in INR (clock_write l' (array_write In1 xs' (array_write In2 ys' (array_write Out zs'
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
 (reg_write 10 (SOME r10) (reg_write 11 NONE (reg_write 12 NONE (reg_write 13 NONE
 (reg_write 14 NONE (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE
 (reg_write 18 NONE (reg_write 19 NONE (reg_write 20 NONE (reg_write 21 NONE s))))))))))))))))))))))))))
 else if s.regs⟨3⟩ = 4w then
 (let r2 = s.regs⟨1⟩; r1 = s.regs⟨0⟩;
 l' = FST (mc_imul (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (SND (mc_imul (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out)))));
 xs' = FST (SND (SND (mc_imul (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out))));
 ys' = FST (SND (SND (SND (mc_imul (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r10 = FST (SND (mc_imul (s.clock,r1,r2,s.arrays In1,s.arrays In2,s.arrays Out)))
 in INR (clock_write l' (array_write In1 xs' (array_write In2 ys' (array_write Out zs'
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
 (reg_write 10 (SOME r10) (reg_write 11 NONE (reg_write 12 NONE (reg_write 13 NONE
 (reg_write 14 NONE (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE
 (reg_write 18 NONE (reg_write 19 NONE (reg_write 20 NONE (reg_write 21 NONE s))))))))))))))))))))))))))
 else
 (let r3 = s.regs⟨3⟩ + -5w; r10 = s.regs⟨0⟩; r11 = s.regs⟨1⟩;
 l' = FST (mc_idiv (s.clock,r3,r10,r11,s.arrays In1,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (SND (mc_idiv (s.clock,r3,r10,r11,s.arrays In1,s.arrays In2,s.arrays Out)))));
 xs' = FST (SND (SND (mc_idiv (s.clock,r3,r10,r11,s.arrays In1,s.arrays In2,s.arrays Out))));
 ys' = FST (SND (SND (SND (mc_idiv (s.clock,r3,r10,r11,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r11 = FST (SND (mc_idiv (s.clock,r3,r10,r11,s.arrays In1,s.arrays In2,s.arrays Out))); r10 = r11
 in INR (clock_write l' (array_write In1 xs' (array_write In2 ys' (array_write Out zs'
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
 (reg_write 10 (SOME r10) (reg_write 11 NONE (reg_write 12 NONE (reg_write 13 NONE
 (reg_write 14 NONE (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE
 (reg_write 18 NONE (reg_write 19 NONE (reg_write 20 NONE (reg_write 21 NONE s)))))))))))))))))))))))))) -/
def mc_iop_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (l,r10,xs,ys,zs) :=
    if HOL.word_lo (HOL.FAPPLY s.regs 3) (HOL.n2w 2) then
      let r2 := (mc_multiword.mc_isub_flip (HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 3)).1
      mc_multiword.mc_iadd (s.clock,HOL.FAPPLY s.regs 0,r2,s.arrays .In1,s.arrays .In2,s.arrays .Out)
    else if HOL.FAPPLY s.regs 3 = HOL.n2w 4 then
      mc_multiword.mc_imul (s.clock,HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 1,
        s.arrays .In1,s.arrays .In2,s.arrays .Out)
    else mc_multiword.mc_idiv (s.clock,HOL.FAPPLY s.regs 3 + -HOL.n2w 5,
      HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 1,s.arrays .In1,s.arrays .In2,s.arrays .Out)
  .inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
    (reg_write 10 (some r10)
      (delete_vars [0,1,2,3,4,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21] s))))))

/- HOL4: mc_imul_raw s =
 (let r10 = 0w in
 if s.regs⟨1⟩ = 0w then INR (clock_write s.clock (array_write In1 (s.arrays In1)
 (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME r10)
 (reg_write 11 NONE (reg_write 12 NONE (reg_write 13 NONE s))))))))))))))))
 else if s.regs⟨2⟩ = 0w then INR (clock_write s.clock (array_write In1 (s.arrays In1)
 (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME r10)
 (reg_write 11 NONE (reg_write 12 NONE (reg_write 13 NONE s))))))))))))))))
 else (let r0 = 0w; r10 = s.regs⟨2⟩; r10 = r10 ⋙ 1;
 l' = FST (mc_mul_zero (s.clock − 1,r0,r10,s.arrays Out));
 zs = SND (SND (mc_mul_zero (s.clock − 1,r0,r10,s.arrays Out)));
 r10 = s.regs⟨1⟩; r10 = 1w && r10; r11 = s.regs⟨2⟩; r11 = 1w && r11;
 r13 = SND (SND (mc_imul1 (r10,r11)));
 r7 = s.regs⟨1⟩; r7 = r7 ⋙ 1; r9 = s.regs⟨2⟩; r9 = r9 ⋙ 1; r10 = 0w; r12 = 0w;
 l'' = FST (mc_mul (l' − 1,r7,r9,r10,r12,s.arrays In1,s.arrays In2,zs));
 zs' = SND (SND (SND (SND (mc_mul (l' − 1,r7,r9,r10,r12,s.arrays In1,s.arrays In2,zs)))));
 xs' = FST (SND (SND (mc_mul (l' − 1,r7,r9,r10,r12,s.arrays In1,s.arrays In2,zs))));
 ys' = FST (SND (SND (SND (mc_mul (l' − 1,r7,r9,r10,r12,s.arrays In1,s.arrays In2,zs)))));
 r10 = FST (SND (mc_mul (l' − 1,r7,r9,r10,r12,s.arrays In1,s.arrays In2,zs))); r8 = 0w;
 l'³' = FST (mc_fix (l'' − 1,r8,r10,zs'));
 zs'' = SND (SND (SND (mc_fix (l'' − 1,r8,r10,zs'))));
 r10 = FST (SND (SND (mc_fix (l'' − 1,r8,r10,zs')))); r10 = r10 ≪ 1; r10 = r10 + r13
 in INR (clock_write l'³' (array_write In1 xs' (array_write In2 ys' (array_write Out zs''
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME r10)
 (reg_write 11 NONE (reg_write 12 NONE (reg_write 13 NONE s)))))))))))))))))) -/
def mc_imul_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let finish := fun l r10 xs ys zs =>
    Sum.inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
      (reg_write 10 (some r10) (delete_vars [0,1,2,3,4,7,8,9,11,12,13] s))))))
  if HOL.FAPPLY s.regs 1 = HOL.n2w 0 then
    finish s.clock (HOL.n2w 0) (s.arrays .In1) (s.arrays .In2) (s.arrays .Out)
  else if HOL.FAPPLY s.regs 2 = HOL.n2w 0 then
    finish s.clock (HOL.n2w 0) (s.arrays .In1) (s.arrays .In2) (s.arrays .Out)
  else
    let (l,_,zs) := mc_multiword.mc_mul_zero
      (s.clock - 1,HOL.n2w 0,HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,s.arrays .Out)
    let (_,_,r13) := mc_multiword.mc_imul1
      (HOL.word_and (HOL.n2w 1) (HOL.FAPPLY s.regs 1),HOL.word_and (HOL.n2w 1) (HOL.FAPPLY s.regs 2))
    let (l,r10,xs,ys,zs) := mc_multiword.mc_mul
      (l - 1,HOL.word_lsr (HOL.FAPPLY s.regs 1) 1,HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,
       HOL.n2w 0,HOL.n2w 0,s.arrays .In1,s.arrays .In2,zs)
    let (l,_,r10,zs) := mc_multiword.mc_fix (l - 1,HOL.n2w 0,r10,zs)
    finish l (HOL.word_lsl r10 1 + r13) xs ys zs

/- HOL4: mc_idiv_raw s =
 (let r0 = s.regs⟨10⟩ ⋙ 1; r1 = s.regs⟨11⟩ ⋙ 1;
 r10 = s.regs⟨10⟩ ⊕ s.regs⟨11⟩; r10 = 1w && r10; r20 = r10; r21 = s.regs⟨11⟩;
 l' = FST (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (SND (SND (SND (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 xs' = FST (SND (SND (SND (SND (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))))));
 ys' = FST (SND (SND (SND (SND (SND (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 r6 = FST (SND (SND (SND (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r3' = FST (SND (SND (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))));
 r0 = FST (SND (mc_div (s.clock,r0,r1,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))); r11 = r21;
 l'' = FST (mc_idiv0 (l',r0,r3',r6,r11,r20,xs',ys',zs'));
 zs'' = SND (SND (SND (SND (mc_idiv0 (l',r0,r3',r6,r11,r20,xs',ys',zs')))));
 xs'' = FST (SND (SND (mc_idiv0 (l',r0,r3',r6,r11,r20,xs',ys',zs'))));
 ys'' = FST (SND (SND (SND (mc_idiv0 (l',r0,r3',r6,r11,r20,xs',ys',zs')))));
 r11 = FST (SND (mc_idiv0 (l',r0,r3',r6,r11,r20,xs',ys',zs')))
 in INR (clock_write l'' (array_write In1 xs'' (array_write In2 ys'' (array_write Out zs''
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 NONE
 (reg_write 11 (SOME r11) (reg_write 12 NONE (reg_write 14 NONE (reg_write 15 NONE
 (reg_write 16 NONE (reg_write 17 NONE (reg_write 18 NONE (reg_write 19 NONE
 (reg_write 20 NONE (reg_write 21 NONE s))))))))))))))))))))))))) -/
def mc_idiv_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r20 := HOL.word_and (HOL.n2w 1) (HOL.word_xor (HOL.FAPPLY s.regs 10) (HOL.FAPPLY s.regs 11))
  let (l,r0,r3,r6,xs,ys,zs) := mc_multiword.mc_div
    (s.clock,HOL.word_lsr (HOL.FAPPLY s.regs 10) 1,HOL.word_lsr (HOL.FAPPLY s.regs 11) 1,
      HOL.FAPPLY s.regs 3,s.arrays .In1,s.arrays .In2,s.arrays .Out)
  let (l,r11,xs,ys,zs) := mc_multiword.mc_idiv0 (l,r0,r3,r6,HOL.FAPPLY s.regs 11,r20,xs,ys,zs)
  .inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
    (reg_write 11 (some r11) (delete_vars [0,1,2,3,4,6,7,8,9,10,12,14,15,16,17,18,19,20,21] s))))))

/- HOL4: mc_idiv0_raw s =
 if s.regs⟨3⟩ = 0w then
 (let r10 = s.regs⟨0⟩; r8 = r10;
 l' = FST (mc_fix (s.clock − 1,r8,r10,s.arrays Out));
 zs' = SND (SND (SND (mc_fix (s.clock − 1,r8,r10,s.arrays Out))));
 r10 = FST (SND (SND (mc_fix (s.clock − 1,r8,r10,s.arrays Out))));
 r11 = r10; r2 = s.regs⟨20⟩; r3 = r2;
 l'' = FST (mc_add1_call (l',r2,s.regs⟨6⟩,r11,zs'));
 zs'' = SND (SND (mc_add1_call (l',r2,s.regs⟨6⟩,r11,zs')));
 r11 = FST (SND (mc_add1_call (l',r2,s.regs⟨6⟩,r11,zs')))
 in if r11 = 0w then INR (clock_write l'' (array_write In1 (s.arrays In1)
 (array_write In2 (s.arrays In2) (array_write Out zs''
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 NONE
 (reg_write 11 (SOME r11) (reg_write 20 NONE s)))))))))))))))
 else (let r11 = r11 ≪ 1; r11 = r11 + r3
 in INR (clock_write l'' (array_write In1 (s.arrays In1)
 (array_write In2 (s.arrays In2) (array_write Out zs''
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 NONE
 (reg_write 11 (SOME r11) (reg_write 20 NONE s)))))))))))))))))
 else (let r2 = s.regs⟨20⟩; r1 = s.regs⟨11⟩; r1 = r1 ⋙ 1;
 l' = FST (mc_div_sub_call (s.clock,r1,r2,s.regs⟨6⟩,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (mc_div_sub_call (s.clock,r1,r2,s.regs⟨6⟩,s.arrays In2,s.arrays Out))));
 ys' = FST (SND (SND (mc_div_sub_call (s.clock,r1,r2,s.regs⟨6⟩,s.arrays In2,s.arrays Out))));
 r6 = FST (SND (mc_div_sub_call (s.clock,r1,r2,s.regs⟨6⟩,s.arrays In2,s.arrays Out)));
 r6 = mc_idiv_mod_header (r6,s.regs⟨11⟩); r11 = r6
 in INR (clock_write l' (array_write In1 (s.arrays In1) (array_write In2 ys' (array_write Out zs'
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 NONE
 (reg_write 11 (SOME r11) (reg_write 20 NONE s)))))))))))))))) -/
def mc_idiv0_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let finish := fun l r11 ys zs =>
    Sum.inr (clock_write l (array_write .In1 (s.arrays .In1) (array_write .In2 ys (array_write .Out zs
      (reg_write 11 (some r11) (delete_vars [0,1,2,3,4,6,8,9,10,20] s))))))
  if HOL.FAPPLY s.regs 3 = HOL.n2w 0 then
    let (l,_,r11,zs) := mc_multiword.mc_fix
      (s.clock - 1,HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 0,s.arrays .Out)
    let (l,r11,zs) := mc_multiword.mc_add1_call (l,HOL.FAPPLY s.regs 20,HOL.FAPPLY s.regs 6,r11,zs)
    let r11 := if r11 = HOL.n2w 0 then r11 else HOL.word_lsl r11 1 + HOL.FAPPLY s.regs 20
    finish l r11 (s.arrays .In2) zs
  else
    let (l,r6,ys,zs) := mc_multiword.mc_div_sub_call
      (s.clock,HOL.word_lsr (HOL.FAPPLY s.regs 11) 1,HOL.FAPPLY s.regs 20,
       HOL.FAPPLY s.regs 6,s.arrays .In2,s.arrays .Out)
    finish l (mc_multiword.mc_idiv_mod_header (r6,HOL.FAPPLY s.regs 11)) ys zs

/- HOL4: mc_iadd_raw s =
 (let r10 = s.regs⟨1⟩; r10 = 1w && r10; r11 = s.regs⟨2⟩; r11 = 1w && r11
 in if r10 = r11 then
 (let r1 = s.regs⟨1⟩ ⋙ 1; r2 = s.regs⟨2⟩ ⋙ 1;
 ys' = SND (SND (SND (SND (mc_iadd1 (r1,r2,s.arrays In1,s.arrays In2)))));
 xs' = FST (SND (SND (SND (mc_iadd1 (r1,r2,s.arrays In1,s.arrays In2)))));
 r0 = FST (SND (SND (mc_iadd1 (r1,r2,s.arrays In1,s.arrays In2))));
 r2' = FST (SND (mc_iadd1 (r1,r2,s.arrays In1,s.arrays In2)));
 r1 = FST (mc_iadd1 (r1,r2,s.arrays In1,s.arrays In2)); r8 = 0w; r9 = r8; r10 = r8;
 l' = FST (mc_add (s.clock,r1,r2',r8,r9,r10,xs',ys',s.arrays Out));
 zs' = SND (SND (SND (SND (SND (SND (SND (SND (mc_add (s.clock,r1,r2',r8,r9,r10,xs',ys',s.arrays Out)))))))));
 xs'' = FST (SND (SND (SND (SND (SND (SND (mc_add (s.clock,r1,r2',r8,r9,r10,xs',ys',s.arrays Out))))))));
 ys'' = FST (SND (SND (SND (SND (SND (SND (SND (mc_add (s.clock,r1,r2',r8,r9,r10,xs',ys',s.arrays Out)))))))));
 r10 = FST (SND (SND (SND (SND (SND (mc_add (s.clock,r1,r2',r8,r9,r10,xs',ys',s.arrays Out)))))));
 ys'³' = SND (mc_iadd3 (r0,xs'',ys'')); xs = FST (mc_iadd3 (r0,xs'',ys''));
 r10 = r10 ≪ 1; r10 = r10 + r11
 in INR (clock_write l' (array_write In1 xs (array_write In2 ys'³' (array_write Out zs'
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 8 NONE
 (reg_write 9 NONE (reg_write 10 (SOME r10) (reg_write 11 NONE (reg_write 12 NONE s))))))))))))))
 else (let r12 = r10; r10 = s.regs⟨1⟩; r10 = r10 ⋙ 1; r11 = s.regs⟨2⟩; r11 = r11 ⋙ 1;
 l' = FST (mc_compare (s.clock,r10,r11,s.arrays In1,s.arrays In2));
 ys' = SND (SND (SND (mc_compare (s.clock,r10,r11,s.arrays In1,s.arrays In2))));
 xs' = FST (SND (SND (mc_compare (s.clock,r10,r11,s.arrays In1,s.arrays In2))));
 r10 = FST (SND (mc_compare (s.clock,r10,r11,s.arrays In1,s.arrays In2)))
 in if r10 = 0w then INR (clock_write l' (array_write In1 xs' (array_write In2 ys'
 (array_write Out (s.arrays Out) (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE
 (reg_write 3 NONE (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME r10)
 (reg_write 11 NONE (reg_write 12 NONE s)))))))))))))
 else (let ys'' = SND (SND (SND (SND (SND (mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10,r12,xs',ys'))))));
 xs'' = FST (SND (SND (SND (SND (mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10,r12,xs',ys'))))));
 r12' = FST (SND (SND (SND (mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10,r12,xs',ys')))));
 r0 = FST (SND (SND (mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10,r12,xs',ys'))));
 r2' = FST (SND (mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10,r12,xs',ys')));
 r1 = FST (mc_iadd2 (s.regs⟨1⟩,s.regs⟨2⟩,r10,r12,xs',ys'));
 r8 = 0w; r9 = r8; r10 = r8; r1 = r1 ⋙ 1; r2 = r2' ⋙ 1;
 l'' = FST (mc_sub (l',r1,r2,r8,r9,r10,xs'',ys'',s.arrays Out));
 zs' = SND (SND (SND (SND (SND (SND (SND (SND (mc_sub (l',r1,r2,r8,r9,r10,xs'',ys'',s.arrays Out)))))))));
 xs'³' = FST (SND (SND (SND (SND (SND (SND (mc_sub (l',r1,r2,r8,r9,r10,xs'',ys'',s.arrays Out))))))));
 ys'³' = FST (SND (SND (SND (SND (SND (SND (SND (mc_sub (l',r1,r2,r8,r9,r10,xs'',ys'',s.arrays Out)))))))));
 r10 = FST (SND (SND (SND (SND (SND (mc_sub (l',r1,r2,r8,r9,r10,xs'',ys'',s.arrays Out)))))));
 ys'⁴' = SND (mc_iadd3 (r0,xs'³',ys'³')); xs = FST (mc_iadd3 (r0,xs'³',ys'³'));
 r10 = r10 ≪ 1; r10 = r10 + r12'
 in INR (clock_write l'' (array_write In1 xs (array_write In2 ys'⁴' (array_write Out zs'
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 8 NONE
 (reg_write 9 NONE (reg_write 10 (SOME r10) (reg_write 11 NONE (reg_write 12 NONE s)))))))))))))))) -/
def mc_iadd_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r10 := HOL.word_and (HOL.n2w 1) (HOL.FAPPLY s.regs 1)
  let r11 := HOL.word_and (HOL.n2w 1) (HOL.FAPPLY s.regs 2)
  let finish := fun l r10 xs ys zs =>
    Sum.inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
      (reg_write 10 (some r10) (delete_vars [0,1,2,3,8,9,11,12] s))))))
  if r10 = r11 then
    let (r1,r2,r0,xs,ys) := mc_multiword.mc_iadd1
      (HOL.word_lsr (HOL.FAPPLY s.regs 1) 1,HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,s.arrays .In1,s.arrays .In2)
    let (l,_,_,_,_,r10,xs,ys,zs) := mc_multiword.mc_add
      (s.clock,r1,r2,HOL.n2w 0,HOL.n2w 0,HOL.n2w 0,xs,ys,s.arrays .Out)
    let (xs,ys) := mc_multiword.mc_iadd3 (r0,xs,ys)
    finish l (HOL.word_lsl r10 1 + r11) xs ys zs
  else
    let r12 := r10
    let (l,r10,xs,ys) := mc_multiword.mc_compare
      (s.clock,HOL.word_lsr (HOL.FAPPLY s.regs 1) 1,HOL.word_lsr (HOL.FAPPLY s.regs 2) 1,
       s.arrays .In1,s.arrays .In2)
    if r10 = HOL.n2w 0 then finish l r10 xs ys (s.arrays .Out) else
      let (r1,r2,r0,r12,xs,ys) := mc_multiword.mc_iadd2
        (HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 2,r10,r12,xs,ys)
      let (l,_,_,_,_,r10,xs,ys,zs) := mc_multiword.mc_sub
        (l,HOL.word_lsr r1 1,HOL.word_lsr r2 1,HOL.n2w 0,HOL.n2w 0,HOL.n2w 0,xs,ys,s.arrays .Out)
      let (xs,ys) := mc_multiword.mc_iadd3 (r0,xs,ys)
      finish l (HOL.word_lsl r10 1 + r12) xs ys zs

/- HOL4: mc_div_test_raw s = (λs.
 (let r11 = SND (SND (SND (SND (SND (SND (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))))));
 r0 = FST (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩));
 r6 = FST (SND (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)));
 r7 = FST (SND (SND (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩))));
 r8 = FST (SND (SND (SND (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))));
 r9 = FST (SND (SND (SND (SND (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩))))));
 r10 = FST (SND (SND (SND (SND (SND (mc_cmp_mul2 (s.regs⟨6⟩,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)))))))
 in if r0 = 0w then INR (clock_write s.clock
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 (SOME r6) (reg_write 7 (SOME r7) (reg_write 8 (SOME r8) (reg_write 9 (SOME r9)
 (reg_write 10 (SOME r10) (reg_write 11 (SOME r11) (reg_write 12 NONE s)))))))))))))
 else (let r6 = mc_sub1 r6; r0 = r6; r1 = 0w; r2 = r8; r3 = r1;
 r0' = FST (mc_single_mul_add (r0,r1,r2,r3));
 r2 = FST (SND (SND (mc_single_mul_add (r0,r1,r2,r3)))); r2 = r2 + 1w;
 r11' = SND (SND (SND (SND (mc_cmp2 (r0',r2,r10,r11)))));
 r1 = FST (SND (mc_cmp2 (r0',r2,r10,r11)));
 r10 = FST (SND (SND (SND (mc_cmp2 (r0',r2,r10,r11)))))
 in if r1 = 0w then INR (clock_write s.clock
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 (SOME r6) (reg_write 7 (SOME r7) (reg_write 8 (SOME r8) (reg_write 9 (SOME r9)
 (reg_write 10 (SOME r10) (reg_write 11 (SOME r11') (reg_write 12 NONE s)))))))))))))
 else INL (clock_write s.clock
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 (SOME r6) (reg_write 7 (SOME r7) (reg_write 8 (SOME r8) (reg_write 9 (SOME r9)
 (reg_write 10 (SOME r10) (reg_write 11 (SOME r11') (reg_write 12 NONE s)))))))))))))))) -/
def mc_div_test_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  let (r0,r6,r7,r8,r9,r10,r11) := mc_multiword.mc_cmp_mul2
    (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 8,
     HOL.FAPPLY s.regs 9,HOL.FAPPLY s.regs 10,HOL.FAPPLY s.regs 11)
  let finish := fun r6 r10 r11 => clock_write s.clock
    (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8)
    (reg_write 9 (some r9) (reg_write 10 (some r10) (reg_write 11 (some r11)
      (delete_vars [0,1,2,3,4,12] s)))))))
  if r0 = HOL.n2w 0 then .inr (finish r6 r10 r11) else
    let r6 := mc_multiword.mc_sub1 r6
    let (r0,_,r2,_) := mc_multiword.mc_single_mul_add (r6,HOL.n2w 0,r8,HOL.n2w 0)
    let (_,r1,_,r10,r11) := mc_multiword.mc_cmp2 (r0,r2 + HOL.n2w 1,r10,r11)
    if r1 = HOL.n2w 0 then .inr (finish r6 r10 r11) else .inl (finish r6 r10 r11)

/- HOL4: mc_div_sub_loop_raw s = (λs.
 if s.regs⟨9⟩ = s.regs⟨11⟩ then
 (let r0 = s.regs⟨12⟩; r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳;
 r3 = FST (SND (mc_div_sub (r0,r3,s.regs⟨8⟩))); r1 = r3;
 zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r1❳; r10 = s.regs⟨10⟩ + 1w
 in INR (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out zs
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 7 (SOME s.regs⟨7⟩) (reg_write 8 NONE
 (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME r10)
 (reg_write 11 (SOME s.regs⟨11⟩) (reg_write 12 NONE s))))))))))))))))
 else (let r0 = s.regs⟨6⟩; r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳;
 r2' = SND (SND (mc_single_mul (r0,s.regs⟨1⟩,r2)));
 r0 = FST (mc_single_mul (r0,s.regs⟨1⟩,r2)); r1 = s.regs⟨12⟩; r12 = r2'; r2 = r0; r0 = s.regs⟨7⟩;
 r2' = SND (SND (mc_single_mul (r0,r1,r2))); r0 = FST (mc_single_mul (r0,r1,r2));
 r1 = r12; r12 = r2'; r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳;
 r8' = SND (SND (mc_div_sub (r0,r3,s.regs⟨8⟩)));
 r3 = FST (SND (mc_div_sub (r0,r3,s.regs⟨8⟩))); r0 = r1; r1 = r3;
 zs = (s.arrays Out)❲w2n s.regs⟨10⟩ ↦ r1❳; r1 = r0;
 r11 = s.regs⟨11⟩ + 1w; r10 = s.regs⟨10⟩ + 1w
 in INL (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out zs
 (reg_write 0 NONE (reg_write 1 (SOME r1) (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 7 (SOME s.regs⟨7⟩) (reg_write 8 (SOME r8')
 (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME r10)
 (reg_write 11 (SOME r11) (reg_write 12 (SOME r12) s))))))))))))))))) -/
def mc_div_sub_loop_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  let r3 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
  let finish := fun r1 r8 r11 r12 zs => clock_write s.clock
    (array_write .In2 (s.arrays .In2) (array_write .Out zs
    (reg_write 1 r1 (reg_write 6 (some (HOL.FAPPLY s.regs 6))
    (reg_write 7 (some (HOL.FAPPLY s.regs 7)) (reg_write 8 r8
    (reg_write 9 (some (HOL.FAPPLY s.regs 9))
    (reg_write 10 (some (HOL.FAPPLY s.regs 10 + HOL.n2w 1)) (reg_write 11 (some r11)
    (reg_write 12 r12 (delete_vars [0,2,3,4] s)))))))))))
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    let (_,r3,_) := mc_multiword.mc_div_sub (HOL.FAPPLY s.regs 12,r3,HOL.FAPPLY s.regs 8)
    let zs := HOL.LUPDATE r3 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inr (finish none none (HOL.FAPPLY s.regs 11) none zs)
  else
    let r2 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2)
    let (r0,_,r1) := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 1,r2)
    let (r0,_,r12) := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 12,r0)
    let (_,r3,r8) := mc_multiword.mc_div_sub (r0,r3,HOL.FAPPLY s.regs 8)
    let zs := HOL.LUPDATE r3 (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    .inl (finish (some r1) (some r8) (HOL.FAPPLY s.regs 11 + HOL.n2w 1) (some r12) zs)
/- HOL4: ∀s. mc_div_sub_call_raw s =
  if s.regs⟨2⟩ = 0w ∨ s.regs⟨6⟩ = 0w then
    INR (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
      (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
        (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 NONE s)))))))))))
  else
    let (l',_,r8,_,_,ys',zs') = mc_div_sub1 (s.clock,s.regs⟨1⟩,s.regs⟨6⟩,s.regs⟨6⟩,s.arrays In2,s.arrays Out);
        (l'',r8',r10',zs'') = mc_fix (l' − 1,r8,s.regs⟨1⟩,zs')
    in INR (clock_write l'' (array_write In2 ys' (array_write Out zs''
      (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
        (reg_write 6 (SOME r10') (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 NONE s))))))))))) -/
def mc_div_sub_call_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 2 = HOL.n2w 0 ∨ HOL.FAPPLY s.regs 6 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out (s.arrays .Out)
      (reg_write 1 none (reg_write 2 none (reg_write 3 none (reg_write 4 none
        (reg_write 6 (some (HOL.FAPPLY s.regs 6)) (reg_write 8 none
          (reg_write 9 none (reg_write 10 none s)))))))))))
  else
    let (l',_,r8,_,_,ys',zs') := mc_multiword.mc_div_sub1
      (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 6,
        s.arrays .In2, s.arrays .Out)
    let (l'',r8',r10',zs'') := mc_multiword.mc_fix
      (l' - 1, r8, HOL.FAPPLY s.regs 1, zs')
    .inr (clock_write l'' (array_write .In2 ys' (array_write .Out zs''
      (reg_write 1 none (reg_write 2 none (reg_write 3 none (reg_write 4 none
        (reg_write 6 (some r10') (reg_write 8 none (reg_write 9 none (reg_write 10 none s)))))))))))
/- HOL4: ∀s. mc_div_sub_aux_raw s =
  let (l',r1',r4',r8',r9',r10',ys',zs') = mc_div_sub_aux1
    (s.clock − 1,s.regs⟨1⟩ + 1w,1w,s.regs⟨8⟩,s.regs⟨9⟩,0w,s.arrays In2,s.arrays Out)
  in INR (clock_write l' (array_write In2 ys' (array_write Out zs'
    (reg_write 1 (SOME r1') (reg_write 4 (SOME r4') (reg_write 8 (SOME r8')
      (reg_write 9 (SOME r9') (reg_write 10 (SOME r10') s))))))) -/
def mc_div_sub_aux_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let (l',r1',r4',r8',r9',r10',ys',zs') := mc_multiword.mc_div_sub_aux1
    (s.clock - 1, HOL.FAPPLY s.regs 1 + HOL.n2w 1, HOL.n2w 1,
      HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, z, s.arrays .In2, s.arrays .Out)
  .inr (clock_write l' (array_write .In2 ys' (array_write .Out zs'
    (reg_write 1 (some r1') (reg_write 4 (some r4') (reg_write 8 (some r8')
      (reg_write 9 (some r9') (reg_write 10 (some r10') s))))))))
/- HOL4: mc_div_sub1_raw s =
 (let l = FST (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out));
 zs = SND (SND (SND (SND (SND (SND (SND (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out))))))));
 ys = FST (SND (SND (SND (SND (SND (SND (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out))))))));
 r10 = FST (SND (SND (SND (SND (SND (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out)))))));
 r9 = FST (SND (SND (SND (SND (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out))))));
 r8 = FST (SND (SND (SND (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out)))));
 r1 = FST (SND (mc_div_sub_aux (s.clock,s.regs⟨1⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.arrays In2,s.arrays Out)))
 in INR (clock_write l (array_write In2 ys (array_write Out zs (reg_write 1 (SOME r1)
 (reg_write 4 NONE (reg_write 8 (SOME r8) (reg_write 9 (SOME r9) (reg_write 10 (SOME r10) s))))))))) -/
def mc_div_sub1_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (l,r1,_,r8,r9,r10,ys,zs) := mc_multiword.mc_div_sub_aux
    (s.clock,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 8,HOL.FAPPLY s.regs 9,s.arrays .In2,s.arrays .Out)
  .inr (clock_write l (array_write .In2 ys (array_write .Out zs
    (reg_write 1 (some r1) (reg_write 4 none (reg_write 8 (some r8)
    (reg_write 9 (some r9) (reg_write 10 (some r10) s))))))))

/- HOL4: mc_div_raw s =
 if s.regs⟨0⟩ <₊ s.regs⟨1⟩ then
 (let l = FST (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out));
 zs = SND (SND (SND (SND (SND (SND (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 xs = FST (SND (SND (SND (SND (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))))));
 ys = FST (SND (SND (SND (SND (SND (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 r6 = FST (SND (SND (SND (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r3 = FST (SND (SND (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))));
 r0 = FST (SND (mc_div0 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))
 in INR (clock_write l (array_write In1 xs (array_write In2 ys (array_write Out zs
 (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
 (reg_write 4 NONE (reg_write 6 (SOME r6) (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
 (reg_write 10 NONE (reg_write 11 NONE (reg_write 12 NONE (reg_write 14 NONE
 (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE (reg_write 18 NONE (reg_write 19 NONE s)))))))))))))))))))))))
 else if s.regs⟨1⟩ = 1w then
 (let l = FST (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out));
 zs = SND (SND (SND (SND (SND (SND (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 xs = FST (SND (SND (SND (SND (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))))));
 ys = FST (SND (SND (SND (SND (SND (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 r6 = FST (SND (SND (SND (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r3 = FST (SND (SND (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))));
 r0 = FST (SND (mc_div1 (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)))
 in INR (clock_write l (array_write In1 xs (array_write In2 ys (array_write Out zs
 (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
 (reg_write 4 NONE (reg_write 6 (SOME r6) (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
 (reg_write 10 NONE (reg_write 11 NONE (reg_write 12 NONE (reg_write 14 NONE
 (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE (reg_write 18 NONE (reg_write 19 NONE s)))))))))))))))))))))))
 else (let r18 = s.regs⟨3⟩; r19 = s.regs⟨0⟩; r7 = s.regs⟨1⟩; r9 = s.regs⟨0⟩;
 r10 = s.regs⟨1⟩; r10 = r10 + -1w; r1 = (s.arrays In2)❲w2n r10❳; r2 = 1w;
 l' = FST (mc_calc_d (s.clock − 1,r1,r2)); r2 = SND (mc_calc_d (s.clock − 1,r1,r2));
 l'' = FST (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (SND (SND (SND (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 xs' = FST (SND (SND (SND (SND (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out))))));
 ys' = FST (SND (SND (SND (SND (SND (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out)))))));
 r6 = FST (SND (SND (SND (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out)))));
 r3 = FST (SND (SND (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out))));
 r0 = FST (SND (mc_div3 (l',r2,r7,r9,r18,r19,s.arrays In1,s.arrays In2,s.arrays Out)))
 in INR (clock_write l'' (array_write In1 xs' (array_write In2 ys' (array_write Out zs'
 (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
 (reg_write 4 NONE (reg_write 6 (SOME r6) (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
 (reg_write 10 NONE (reg_write 11 NONE (reg_write 12 NONE (reg_write 14 NONE
 (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE (reg_write 18 NONE (reg_write 19 NONE s))))))))))))))))))))))) -/
def mc_div_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let x := (s.clock,HOL.FAPPLY s.regs 0,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 3,
    s.arrays .In1,s.arrays .In2,s.arrays .Out)
  let (l,r0,r3,r6,xs,ys,zs) :=
    if HOL.word_lo (HOL.FAPPLY s.regs 0) (HOL.FAPPLY s.regs 1) then mc_multiword.mc_div0 x
    else if HOL.FAPPLY s.regs 1 = HOL.n2w 1 then mc_multiword.mc_div1 x
    else
      let r10 := HOL.FAPPLY s.regs 1 + -HOL.n2w 1
      let r1 := HOL.EL (HOL.w2n r10) (s.arrays .In2)
      let (l,r2) := mc_multiword.mc_calc_d (s.clock - 1,r1,HOL.n2w 1)
      mc_multiword.mc_div3 (l,r2,HOL.FAPPLY s.regs 1,HOL.FAPPLY s.regs 0,
        HOL.FAPPLY s.regs 3,HOL.FAPPLY s.regs 0,s.arrays .In1,s.arrays .In2,s.arrays .Out)
  .inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
    (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 6 (some r6)
      (delete_vars [1,2,4,7,8,9,10,11,12,14,15,16,17,18,19] s))))))))

/- HOL4: mc_div_loop_raw s = (λs.
 if s.regs⟨10⟩ = 0w then INR (clock_write s.clock (array_write In2 (s.arrays In2)
 (array_write Out (s.arrays Out) (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE
 (reg_write 3 NONE (reg_write 4 NONE (reg_write 6 NONE (reg_write 7 (SOME s.regs⟨7⟩)
 (reg_write 8 NONE (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME s.regs⟨10⟩)
 (reg_write 11 (SOME s.regs⟨11⟩) (reg_write 12 NONE (reg_write 14 (SOME s.regs⟨14⟩)
 (reg_write 15 (SOME s.regs⟨15⟩) (reg_write 16 NONE s))))))))))))))))))
 else (let r6 = s.regs⟨14⟩; r3 = s.regs⟨15⟩; r14 = s.regs⟨7⟩; r15 = s.regs⟨9⟩;
 r16 = s.regs⟨10⟩; r10 = s.regs⟨10⟩ + s.regs⟨9⟩; r10 = r10 + -1w;
 r0 = (s.arrays Out)❲w2n r10❳; r10 = r10 + -1w; r1 = (s.arrays Out)❲w2n r10❳;
 r10 = r10 + -1w; r2 = (s.arrays Out)❲w2n r10❳;
 r11 = r0; r10 = r1; r9 = r2; r7 = r3; r8 = r6;
 l' = FST (mc_div_guess (s.clock,r7,r8,r9,r10,r11));
 r6 = FST (SND (mc_div_guess (s.clock,r7,r8,r9,r10,r11)));
 r7' = FST (SND (SND (mc_div_guess (s.clock,r7,r8,r9,r10,r11))));
 r8 = FST (SND (SND (SND (mc_div_guess (s.clock,r7,r8,r9,r10,r11)))));
 r0 = r6; r6 = r14; r9 = r15; r10 = r16; r10 = r10 + -1w; r15 = r7'; r14 = r8; r7 = r0;
 l'' = FST (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out));
 zs' = SND (SND (SND (SND (SND (SND (SND (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out))))))));
 ys' = FST (SND (SND (SND (SND (SND (SND (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out))))))));
 r10' = FST (SND (SND (SND (SND (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out))))));
 r9' = FST (SND (SND (SND (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out)))));
 r7' = FST (SND (SND (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out))));
 r6 = FST (SND (mc_div_adjust (l',r6,r7,r9,r10,s.arrays In2,s.arrays Out)));
 r10 = r10' + -1w * r9'; r10 = r10 + -1w; r1 = 0w; r8 = 1w; r11 = r1; r12 = r1;
 l'³' = FST (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs'));
 zs'' = SND (SND (SND (SND (SND (SND (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs'))))))));
 ys'' = FST (SND (SND (SND (SND (SND (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs'))))))));
 r11' = FST (SND (SND (SND (SND (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs')))))));
 r10' = FST (SND (SND (SND (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs'))))));
 r9'' = FST (SND (SND (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs')))));
 r7'' = FST (SND (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs'))));
 r6 = FST (SND (mc_div_sub_loop (l'' − 1,r1,r6,r7',r8,r9',r10,r11,r12,ys',zs')));
 r10 = r10' + -1w; zs = zs''❲w2n r10 ↦ r7''❳; r10 = r10 + -1w * r9''; r7 = r6
 in INL (clock_write l'³' (array_write In2 ys'' (array_write Out zs
 (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE (reg_write 4 NONE
 (reg_write 6 NONE (reg_write 7 (SOME r7) (reg_write 8 NONE (reg_write 9 (SOME r9'')
 (reg_write 10 (SOME r10) (reg_write 11 (SOME r11') (reg_write 12 NONE
 (reg_write 14 (SOME r14) (reg_write 15 (SOME r15) (reg_write 16 NONE s)))))))))))))))))))) -/
def mc_div_loop_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  let finish := fun l r7 r9 r10 r11 r14 r15 ys zs => clock_write l
    (array_write .In2 ys (array_write .Out zs
      (reg_write 7 (some r7) (reg_write 9 (some r9) (reg_write 10 (some r10)
      (reg_write 11 (some r11) (reg_write 14 (some r14) (reg_write 15 (some r15)
        (delete_vars [0,1,2,3,4,6,8,12,16] s)))))))))
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (finish s.clock (HOL.FAPPLY s.regs 7) (HOL.FAPPLY s.regs 9) (HOL.FAPPLY s.regs 10)
      (HOL.FAPPLY s.regs 11) (HOL.FAPPLY s.regs 14) (HOL.FAPPLY s.regs 15) (s.arrays .In2) (s.arrays .Out))
  else
    let r10 := HOL.FAPPLY s.regs 10 + HOL.FAPPLY s.regs 9 + -HOL.n2w 1
    let r0 := HOL.EL (HOL.w2n r10) (s.arrays .Out)
    let r1 := HOL.EL (HOL.w2n (r10 + -HOL.n2w 1)) (s.arrays .Out)
    let r2 := HOL.EL (HOL.w2n (r10 + -HOL.n2w 1 + -HOL.n2w 1)) (s.arrays .Out)
    let (l,r6g,r7g,r8g,_,_,_) := mc_multiword.mc_div_guess
      (s.clock,HOL.FAPPLY s.regs 15,HOL.FAPPLY s.regs 14,r2,r1,r0)
    let r6 := HOL.FAPPLY s.regs 7
    let r7 := r6g
    let r9 := HOL.FAPPLY s.regs 9
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let r14 := r8g
    let r15 := r7g
    let (l,r6a,r7a,r9a,r10a,_,ys,zs) := mc_multiword.mc_div_adjust
      (l,r6,r7,r9,r10,s.arrays .In2,s.arrays .Out)
    let r10 := r10a + -HOL.n2w 1 * r9a + -HOL.n2w 1
    let (l,r6b,r7b,r9b,r10b,r11b,ys,zs) := mc_multiword.mc_div_sub_loop
      (l - 1,HOL.n2w 0,r6a,r7a,HOL.n2w 1,r9a,r10,HOL.n2w 0,HOL.n2w 0,ys,zs)
    let r10 := r10b + -HOL.n2w 1
    let zs := HOL.LUPDATE r7b (HOL.w2n r10) zs
    .inl (finish l r6b r9b (r10 + -HOL.n2w 1 * r9b) r11b r14 r15 ys zs)
/- HOL4: ∀s. mc_div_guess_raw s =
  let (r6,_,_) = mc_div_r1 (s.regs⟨10⟩,s.regs⟨8⟩,s.regs⟨11⟩);
      (l',r6',r7',r8',r9',r10',r11') =
        mc_div_test (s.clock − 1,r6,s.regs⟨7⟩,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.regs⟨11⟩)
  in INR (clock_write l' (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE
    (reg_write 3 NONE (reg_write 4 NONE (reg_write 6 (SOME r6')
      (reg_write 7 (SOME r7') (reg_write 8 (SOME r8') (reg_write 9 (SOME r9')
        (reg_write 10 (SOME r10') (reg_write 11 (SOME r11') (reg_write 12 NONE s)))))))))))) -/
def mc_div_guess_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let (r6,_,_) := mc_multiword.mc_div_r1
    (HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 11)
  let (l',r6',r7',r8',r9',r10',r11') := mc_multiword.mc_div_test
    (s.clock - 1, r6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8,
      HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11)
  .inr (clock_write l' (reg_write 0 none (reg_write 1 none (reg_write 2 none
    (reg_write 3 none (reg_write 4 none (reg_write 6 (some r6')
      (reg_write 7 (some r7') (reg_write 8 (some r8') (reg_write 9 (some r9')
        (reg_write 10 (some r10') (reg_write 11 (some r11') (reg_write 12 none s)))))))))))))
/- HOL4: ∀s. mc_div_adjust_raw s =
  let (l',r6',r7',r8',r9',r10',r11',ys',zs') =
    mc_adjust_aux (s.clock − 1,0w,s.regs⟨6⟩,s.regs⟨7⟩,0w,s.regs⟨9⟩,s.regs⟨10⟩,0w,0w,
                   s.arrays In2,s.arrays Out);
      r7 = if r7' = 0w then r7' else if r8' = 0w then r7' else r7' − 1w
  in INR (clock_write l' (array_write In2 ys' (array_write Out zs'
    (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE
      (reg_write 4 NONE (reg_write 6 (SOME r6') (reg_write 7 (SOME r7)
        (reg_write 8 NONE (reg_write 9 (SOME r9') (reg_write 10 (SOME r10')
          (reg_write 11 (SOME r11') (reg_write 12 NONE s))))))))))))))) -/
def mc_div_adjust_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let (l',r6',r7',r8',r9',r10',r11',ys',zs') := mc_multiword.mc_adjust_aux
    (s.clock - 1, z, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, z,
      HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, z, z,
      s.arrays .In2, s.arrays .Out)
  let r7 := if r7' = z then r7' else if r8' = z then r7' else r7' - HOL.n2w 1
  .inr (clock_write l' (array_write .In2 ys' (array_write .Out zs'
    (reg_write 0 none (reg_write 1 none (reg_write 2 none (reg_write 3 none
      (reg_write 4 none (reg_write 6 (some r6') (reg_write 7 (some r7)
        (reg_write 8 none (reg_write 9 (some r9') (reg_write 10 (some r10')
          (reg_write 11 (some r11') (reg_write 12 none s)))))))))))))))
/- HOL4: ∀s. mc_div3_raw s =
 (let r1 = 0w; r8 = s.regs⟨2⟩; r10 = r1; r11 = r1;
      l' = FST (mc_mul_by_single (s.clock − 1,r1,r8,s.regs⟨9⟩,r10,r11,s.arrays In1,s.arrays Out));
      zs' = SND (SND (SND (SND (SND (SND (mc_mul_by_single (s.clock − 1,r1,r8,s.regs⟨9⟩,r10,r11,s.arrays In1,s.arrays Out)))))));
      xs' = FST (SND (SND (SND (SND (SND (mc_mul_by_single (s.clock − 1,r1,r8,s.regs⟨9⟩,r10,r11,s.arrays In1,s.arrays Out)))))));
      r10' = FST (SND (SND (SND (SND (mc_mul_by_single (s.clock − 1,r1,r8,s.regs⟨9⟩,r10,r11,s.arrays In1,s.arrays Out))))));
      r8 = FST (SND (SND (mc_mul_by_single (s.clock − 1,r1,r8,s.regs⟨9⟩,r10,r11,s.arrays In1,s.arrays Out))));
      r1 = 0w; zs = zs'❲w2n r10' ↦ r1❳;
      r0 = 0w; r1 = r0; r3 = r0; r11 = r0; r9 = s.regs⟨7⟩;
      l'' = FST (mc_top_two (l' − 1,r0,r1,r3,r8,r9,r11,s.arrays In2));
      ys' = SND (SND (SND (SND (SND (SND (mc_top_two (l' − 1,r0,r1,r3,r8,r9,r11,s.arrays In2)))))));
      r0' = FST (SND (mc_top_two (l' − 1,r0,r1,r3,r8,r9,r11,s.arrays In2)));
      r1' = FST (SND (SND (mc_top_two (l' − 1,r0,r1,r3,r8,r9,r11,s.arrays In2))));
      r8' = FST (SND (SND (SND (mc_top_two (l' − 1,r0,r1,r3,r8,r9,r11,s.arrays In2)))));
      r9 = FST (SND (SND (SND (SND (mc_top_two (l' − 1,r0,r1,r3,r8,r9,r11,s.arrays In2))))));
      r7 = r8'; r11 = r9; r10 = s.regs⟨19⟩; r10 = r10 + -1w * r9;
      r10 = r10 + 2w; r14 = r0'; r15 = r1'; r17 = r10;
      l'³' = FST (mc_div_loop (l'' − 1,r7,r9,r10,r11,r14,r15,ys',zs));
      zs' = SND (SND (SND (SND (SND (SND (SND (SND (mc_div_loop (l'' − 1,r7,r9,r10,r11,r14,r15,ys',zs)))))))));
      ys'' = FST (SND (SND (SND (SND (SND (SND (SND (mc_div_loop (l'' − 1,r7,r9,r10,r11,r14,r15,ys',zs)))))))));
      r9' = FST (SND (SND (mc_div_loop (l'' − 1,r7,r9,r10,r11,r14,r15,ys',zs))));
      r7 = FST (SND (mc_div_loop (l'' − 1,r7,r9,r10,r11,r14,r15,ys',zs)));
      r8 = r17; r11 = r9'; r10 = r9';
      l'⁴' = FST (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs'));
      zs'' = SND (SND (SND (SND (SND (SND (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs')))))));
      xs'' = FST (SND (SND (SND (SND (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs'))))));
      ys'³' = FST (SND (SND (SND (SND (SND (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs')))))));
      r6 = FST (SND (SND (SND (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs')))));
      r3 = FST (SND (SND (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs'))));
      r0 = FST (SND (mc_div2 (l'³',r7,r8,r10,r11,s.regs⟨18⟩,xs',ys'',zs')))
  in INR (clock_write l'⁴' (array_write In1 xs'' (array_write In2 ys'³' (array_write Out zs''
    (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
      (reg_write 4 NONE (reg_write 6 (SOME r6) (reg_write 7 NONE (reg_write 8 NONE
        (reg_write 9 NONE (reg_write 10 NONE (reg_write 11 NONE (reg_write 12 NONE
          (reg_write 14 NONE (reg_write 15 NONE (reg_write 16 NONE (reg_write 17 NONE
            (reg_write 18 NONE (reg_write 19 NONE s))))))))))))))))))))))) -/
def mc_div3_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let (l',_,r8,_,r10',xs',zs') := mc_multiword.mc_mul_by_single
    (s.clock - 1,z,HOL.FAPPLY s.regs 2,HOL.FAPPLY s.regs 9,z,z,s.arrays .In1,s.arrays .Out)
  let zs := HOL.LUPDATE z (HOL.w2n r10') zs'
  let (l'',r0',r1',r8',r9,_,ys') := mc_multiword.mc_top_two
    (l' - 1,z,z,z,r8,HOL.FAPPLY s.regs 7,z,s.arrays .In2)
  let r10 := HOL.FAPPLY s.regs 19 + -HOL.n2w 1 * r9 + HOL.n2w 2
  let (l3,r7,r9',_,_,_,_,ys'',zs') := mc_multiword.mc_div_loop
    (l'' - 1,r8',r9,r10,r9,r0',r1',ys',zs)
  let (l4,r0,r3,r6,xs'',ys3,zs'') := mc_multiword.mc_div2
    (l3,r7,r10,r9',r9',HOL.FAPPLY s.regs 18,xs',ys'',zs')
  .inr (clock_write l4 (array_write .In1 xs'' (array_write .In2 ys3 (array_write .Out zs''
    (delete_vars [1,2,4,7,8,9,10,11,12,14,15,16,17,18,19]
      (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 6 (some r6) s))))))))

/- HOL4: ∀s. mc_div2_raw s =
 (let r9 = s.regs⟨7⟩; r2 = 0w;
      l' = FST (mc_simple_div1 (s.clock − 1,r2,r9,s.regs⟨10⟩,s.arrays Out));
      zs = SND (SND (SND (SND (mc_simple_div1 (s.clock − 1,r2,r9,s.regs⟨10⟩,s.arrays Out)))));
      r9 = s.regs⟨11⟩; r10 = r9; r7 = s.regs⟨8⟩;
      l'' = FST (mc_fix (l' − 1,s.regs⟨8⟩,r10,zs));
      zs' = SND (SND (SND (mc_fix (l' − 1,s.regs⟨8⟩,r10,zs))));
      r10 = FST (SND (SND (mc_fix (l' − 1,s.regs⟨8⟩,r10,zs))));
      r6 = r10; r10 = r9; r3 = s.regs⟨18⟩; r8 = r7
  in if r3 = 0w then
    (let r11 = 0w; l'³' = FST (mc_copy_down (l'' − 1,r8,r10,r11,zs'));
         zs = SND (mc_copy_down (l'' − 1,r8,r10,r11,zs')); r0 = r7
     in INR (clock_write l'³' (array_write In1 (s.arrays In1)
       (array_write In2 (s.arrays In2) (array_write Out zs
         (reg_write 0 (SOME r0) (reg_write 2 NONE (reg_write 3 (SOME r3)
           (reg_write 6 (SOME r6) (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
             (reg_write 10 NONE (reg_write 11 NONE (reg_write 18 NONE s)))))))))))))))
  else (let r0 = r9
    in INR (clock_write l'' (array_write In1 (s.arrays In1)
      (array_write In2 (s.arrays In2) (array_write Out zs'
        (reg_write 0 (SOME r0) (reg_write 2 NONE (reg_write 3 (SOME r3)
          (reg_write 6 (SOME r6) (reg_write 7 NONE (reg_write 8 NONE (reg_write 9 NONE
            (reg_write 10 NONE (reg_write 11 NONE (reg_write 18 NONE s)))))))))))))))) -/
def mc_div2_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let (l',_,_,_,zs) := mc_multiword.mc_simple_div1
    (s.clock - 1,z,HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 10,s.arrays .Out)
  let r9 := HOL.FAPPLY s.regs 11
  let r7 := HOL.FAPPLY s.regs 8
  let (l'',_,r6,zs') := mc_multiword.mc_fix (l' - 1,r7,r9,zs)
  let r3 := HOL.FAPPLY s.regs 18
  let (l,r0,zs) := if r3 = z then
      let (l,zs) := mc_multiword.mc_copy_down (l'' - 1,r7,r9,z,zs')
      (l,r7,zs)
    else (l'',r9,zs')
  .inr (clock_write l (array_write .In1 (s.arrays .In1)
    (array_write .In2 (s.arrays .In2) (array_write .Out zs
      (delete_vars [2,7,8,9,10,11,18]
        (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 6 (some r6) s))))))))

/- HOL4: ∀s. mc_div1_raw s =
 (let r14 = s.regs⟨3⟩; r2 = 0w; r10 = r2; r9 = (s.arrays In2)❲w2n r10❳;
      r10 = s.regs⟨0⟩; r8 = s.regs⟨0⟩;
      l' = FST (mc_simple_div (s.clock − 1,r2,r9,r10,s.arrays In1,s.arrays Out));
      zs' = SND (SND (SND (SND (SND (mc_simple_div (s.clock − 1,r2,r9,r10,s.arrays In1,s.arrays Out))))));
      xs' = FST (SND (SND (SND (SND (mc_simple_div (s.clock − 1,r2,r9,r10,s.arrays In1,s.arrays Out))))));
      r2 = FST (SND (mc_simple_div (s.clock − 1,r2,r9,r10,s.arrays In1,s.arrays Out)));
      r6 = 0w; r0 = r8; r3 = r14
  in if r3 = 0w then if r2 = 0w then
    INR (clock_write l' (array_write In1 xs' (array_write In2 (s.arrays In2) (array_write Out zs'
      (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
        (reg_write 6 (SOME r6) (reg_write 8 NONE (reg_write 9 NONE
          (reg_write 10 NONE (reg_write 14 NONE s)))))))))))))
  else (let r6 = 1w
    in INR (clock_write l' (array_write In1 xs' (array_write In2 (s.arrays In2) (array_write Out zs'
      (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
        (reg_write 6 (SOME r6) (reg_write 8 NONE (reg_write 9 NONE
          (reg_write 10 NONE (reg_write 14 NONE s))))))))))))))
  else (let r0 = 1w; r10 = 0w; zs = zs'❲w2n r10 ↦ r2❳
    in if r2 = 0w then
      INR (clock_write l' (array_write In1 xs' (array_write In2 (s.arrays In2) (array_write Out zs
        (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
          (reg_write 6 (SOME r6) (reg_write 8 NONE (reg_write 9 NONE
            (reg_write 10 NONE (reg_write 14 NONE s)))))))))))))
    else (let r6 = 1w
      in INR (clock_write l' (array_write In1 xs' (array_write In2 (s.arrays In2) (array_write Out zs
        (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 (SOME r3)
          (reg_write 6 (SOME r6) (reg_write 8 NONE (reg_write 9 NONE
            (reg_write 10 NONE (reg_write 14 NONE s)))))))))))))))) -/
def mc_div1_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let r3 := HOL.FAPPLY s.regs 3
  let (l',r2,_,_,xs',zs') := mc_multiword.mc_simple_div
    (s.clock - 1,z,HOL.EL (HOL.w2n z) (s.arrays .In2),HOL.FAPPLY s.regs 0,
      s.arrays .In1,s.arrays .Out)
  let r6 := if r2 = z then z else HOL.n2w 1
  let (r0,zs) := if r3 = z then (HOL.FAPPLY s.regs 0,zs')
    else (HOL.n2w 1,HOL.LUPDATE r2 (HOL.w2n z) zs')
  .inr (clock_write l' (array_write .In1 xs' (array_write .In2 (s.arrays .In2)
    (array_write .Out zs (delete_vars [1,2,8,9,10,14]
      (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 6 (some r6) s))))))))

/- HOL4: ∀s. mc_div0_raw s =
 (let r6 = s.regs⟨0⟩
  in if s.regs⟨3⟩ = 0w then
    (let r0 = 0w
     in INR (clock_write s.clock (array_write In1 (s.arrays In1)
       (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
         (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 3 (SOME s.regs⟨3⟩)
           (reg_write 6 (SOME r6) (reg_write 10 NONE (reg_write 11 NONE s)))))))))))
  else (let r11 = s.regs⟨0⟩; r10 = s.regs⟨1⟩; r0 = 0w;
            l' = FST (mc_mul_zero (s.clock − 1,r0,r10,s.arrays Out));
            zs = SND (SND (mc_mul_zero (s.clock − 1,r0,r10,s.arrays Out)));
            r10 = r11; l'' = FST (mc_copy_over (l' − 1,r10,s.arrays In1,zs));
            zs' = SND (SND (mc_copy_over (l' − 1,r10,s.arrays In1,zs)));
            xs = FST (SND (mc_copy_over (l' − 1,r10,s.arrays In1,zs))); r0 = s.regs⟨1⟩
    in INR (clock_write l'' (array_write In1 xs (array_write In2 (s.arrays In2) (array_write Out zs'
      (reg_write 0 (SOME r0) (reg_write 1 NONE (reg_write 3 (SOME s.regs⟨3⟩)
        (reg_write 6 (SOME r6) (reg_write 10 NONE (reg_write 11 NONE s)))))))))))) -/
def mc_div0_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let r6 := HOL.FAPPLY s.regs 0
  let r3 := HOL.FAPPLY s.regs 3
  let (l,r0,xs,zs) := if r3 = z then (s.clock,z,s.arrays .In1,s.arrays .Out)
    else
      let (l',_,zs) := mc_multiword.mc_mul_zero
        (s.clock - 1,z,HOL.FAPPLY s.regs 1,s.arrays .Out)
      let (l'',xs,zs') := mc_multiword.mc_copy_over (l' - 1,r6,s.arrays .In1,zs)
      (l'',HOL.FAPPLY s.regs 1,xs,zs')
  .inr (clock_write l (array_write .In1 xs (array_write .In2 (s.arrays .In2)
    (array_write .Out zs (delete_vars [1,10,11]
      (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 6 (some r6) s))))))))
/- HOL4: ∀s. mc_compare_raw s =
  if s.regs⟨10⟩ <₊ s.regs⟨11⟩ then
    INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME 1w) (reg_write 11 NONE s)))))))
  else if s.regs⟨11⟩ <₊ s.regs⟨10⟩ then
    INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME 2w) (reg_write 11 NONE s)))))))
  else
    let (l,r10,xs,ys) = mc_cmp (s.clock − 1,s.regs⟨10⟩,s.arrays In1,s.arrays In2)
    in INR (clock_write l (array_write In1 xs (array_write In2 ys
      (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME r10) (reg_write 11 NONE s))))))) -/
def mc_compare_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let one := HOL.n2w (α := α) 1
  let two := HOL.n2w (α := α) 2
  if HOL.word_lo (HOL.FAPPLY s.regs 10) (HOL.FAPPLY s.regs 11) then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (reg_write 8 none (reg_write 9 none (reg_write 10 (some one) (reg_write 11 none s)))))))
  else if HOL.word_lo (HOL.FAPPLY s.regs 11) (HOL.FAPPLY s.regs 10) then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (reg_write 8 none (reg_write 9 none (reg_write 10 (some two) (reg_write 11 none s)))))))
  else
    let (l,r10,xs,ys) := mc_multiword.mc_cmp
      (s.clock - 1, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2)
    .inr (clock_write l (array_write .In1 xs (array_write .In2 ys
      (reg_write 8 none (reg_write 9 none (reg_write 10 (some r10) (reg_write 11 none s)))))))
/- HOL4: ∀s. mc_cmp_raw s =
  if s.regs⟨10⟩ = 0w then
    INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME s.regs⟨10⟩) s)))))
  else
    let r10 = s.regs⟨10⟩ − 1w; r8 = (s.arrays In1)❲w2n r10❳; r9 = (s.arrays In2)❲w2n r10❳
    in if r8 = r9 then
      INL (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
        (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME r10) s)))))
    else INR (clock_write s.clock (array_write In1 (s.arrays In1) (array_write In2 (s.arrays In2)
      (reg_write 8 NONE (reg_write 9 NONE (reg_write 10 (SOME (if r8 <₊ r9 then 1w else 2w)) s))))) -/
def mc_cmp_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 10 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
      (reg_write 8 none (reg_write 9 none (reg_write 10 (some (HOL.FAPPLY s.regs 10)) s))))))
  else
    let r10 := HOL.FAPPLY s.regs 10 + -HOL.n2w 1
    let r8 := HOL.EL (HOL.w2n r10) (s.arrays .In1)
    let r9 := HOL.EL (HOL.w2n r10) (s.arrays .In2)
    if r8 = r9 then
      .inl (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
        (reg_write 8 none (reg_write 9 none (reg_write 10 (some r10) s))))))
    else
      let flag := if HOL.word_lo r8 r9 then HOL.n2w 1 else HOL.n2w 2
      .inr (clock_write s.clock (array_write .In1 (s.arrays .In1) (array_write .In2 (s.arrays .In2)
        (reg_write 8 none (reg_write 9 none (reg_write 10 (some flag) s))))))
/- HOL4: ∀s. mc_adjust_aux_raw s =
 (λs. if s.regs⟨9⟩ = s.regs⟨11⟩ then
   (let r0 = s.regs⟨12⟩; r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳;
        r10 = s.regs⟨10⟩ + 1w; r8 = SND (SND (mc_adj_cmp (r0,r3,s.regs⟨8⟩)))
    in INR (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
      (reg_write 0 NONE (reg_write 1 NONE (reg_write 2 NONE (reg_write 3 NONE
        (reg_write 4 NONE (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 7 (SOME s.regs⟨7⟩)
          (reg_write 8 (SOME r8) (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME r10)
            (reg_write 11 (SOME s.regs⟨11⟩) (reg_write 12 NONE s))))))))))))))))
  else (let r0 = s.regs⟨6⟩; r2 = (s.arrays In2)❲w2n s.regs⟨11⟩❳;
            r2' = SND (SND (mc_single_mul (r0,s.regs⟨1⟩,r2)));
            r0 = FST (mc_single_mul (r0,s.regs⟨1⟩,r2)); r1 = s.regs⟨12⟩;
            r12 = r2'; r2 = r0; r0 = s.regs⟨7⟩;
            r2' = SND (SND (mc_single_mul (r0,r1,r2)));
            r0 = FST (mc_single_mul (r0,r1,r2)); r1 = r12; r12 = r2';
            r3 = (s.arrays Out)❲w2n s.regs⟨10⟩❳;
            r8 = SND (SND (mc_adj_cmp (r0,r3,s.regs⟨8⟩)));
            r11 = s.regs⟨11⟩ + 1w; r10 = s.regs⟨10⟩ + 1w
    in INL (clock_write s.clock (array_write In2 (s.arrays In2) (array_write Out (s.arrays Out)
      (reg_write 0 NONE (reg_write 1 (SOME r1) (reg_write 2 NONE (reg_write 3 NONE
        (reg_write 4 NONE (reg_write 6 (SOME s.regs⟨6⟩) (reg_write 7 (SOME s.regs⟨7⟩)
          (reg_write 8 (SOME r8) (reg_write 9 (SOME s.regs⟨9⟩) (reg_write 10 (SOME r10)
            (reg_write 11 (SOME r11) (reg_write 12 (SOME r12) s))))))))))))))))) -/
def mc_adjust_aux_raw {α : Type} (_ : state α) (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 9 = HOL.FAPPLY s.regs 11 then
    let r3 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    let (_,_,r8) := mc_multiword.mc_adj_cmp (HOL.FAPPLY s.regs 12,r3,HOL.FAPPLY s.regs 8)
    let r10 := HOL.FAPPLY s.regs 10 + HOL.n2w 1
    .inr (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out (s.arrays .Out)
      (delete_vars [0,1,2,3,4,12]
        (reg_write 6 (some (HOL.FAPPLY s.regs 6)) (reg_write 7 (some (HOL.FAPPLY s.regs 7))
          (reg_write 8 (some r8) (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some r10) (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s))))))))))
  else
    let r2 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 11)) (s.arrays .In2)
    let (r0,_,r12) := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 6,HOL.FAPPLY s.regs 1,r2)
    let (r0,_,r12') := mc_multiword.mc_single_mul (HOL.FAPPLY s.regs 7,HOL.FAPPLY s.regs 12,r0)
    let r3 := HOL.EL (HOL.w2n (HOL.FAPPLY s.regs 10)) (s.arrays .Out)
    let (_,_,r8) := mc_multiword.mc_adj_cmp (r0,r3,HOL.FAPPLY s.regs 8)
    let r11 := HOL.FAPPLY s.regs 11 + HOL.n2w 1
    let r10 := HOL.FAPPLY s.regs 10 + HOL.n2w 1
    .inl (clock_write s.clock (array_write .In2 (s.arrays .In2) (array_write .Out (s.arrays .Out)
      (delete_vars [0,2,3,4] (reg_write 1 (some r12)
        (reg_write 6 (some (HOL.FAPPLY s.regs 6)) (reg_write 7 (some (HOL.FAPPLY s.regs 7))
          (reg_write 8 (some r8) (reg_write 9 (some (HOL.FAPPLY s.regs 9))
            (reg_write 10 (some r10) (reg_write 11 (some r11) (reg_write 12 (some r12') s))))))))))))

/- HOL4: ∀s. mc_add_raw s =
 (let r2 = -1w * s.regs⟨1⟩ + s.regs⟨2⟩;
      l' = FST (mc_add_loop (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out));
      zs' = SND (SND (SND (SND (SND (SND (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))))));
      xs' = FST (SND (SND (SND (SND (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out))))))));
      ys' = FST (SND (SND (SND (SND (SND (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))))));
      r10' = FST (SND (SND (SND (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
      r9' = FST (SND (SND (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out))))));
      r8' = FST (SND (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))));
      r2' = FST (SND (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out))));
      r1 = FST (SND (mc_add_loop
        (s.clock,s.regs⟨1⟩,r2,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))
  in INR (clock_write l' (array_write In1 xs' (array_write In2 ys' (array_write Out zs'
    (reg_write 1 (SOME r1) (reg_write 2 (SOME r2') (reg_write 3 NONE
      (reg_write 8 (SOME r8') (reg_write 9 (SOME r9') (reg_write 10 (SOME r10') s))))))))))) -/
def mc_add_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let r2 := -HOL.n2w (α := α) 1 * HOL.FAPPLY s.regs 1 + HOL.FAPPLY s.regs 2
  let (l,r1,r2',r8,r9,r10,xs,ys,zs) := mc_multiword.mc_add_loop
    (s.clock,HOL.FAPPLY s.regs 1,r2,HOL.FAPPLY s.regs 8,HOL.FAPPLY s.regs 9,
      HOL.FAPPLY s.regs 10,s.arrays .In1,s.arrays .In2,s.arrays .Out)
  .inr (clock_write l (array_write .In1 xs (array_write .In2 ys (array_write .Out zs
    (reg_write 1 (some r1) (reg_write 2 (some r2') (reg_write 3 none
      (reg_write 8 (some r8) (reg_write 9 (some r9) (reg_write 10 (some r10) s))))))))))

/- HOL4: ∀s. mc_add_loop_raw s =
 (let r1 = s.regs⟨1⟩ + 1w; r2 = s.regs⟨2⟩ + 1w; r3 = 0w;
      l' = FST (mc_add_loop1 (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out));
      zs' = SND (SND (SND (SND (SND (SND (SND (SND (mc_add_loop1
        (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))))));
      xs' = FST (SND (SND (SND (SND (SND (SND (mc_add_loop1
        (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out))))))));
      ys' = FST (SND (SND (SND (SND (SND (SND (SND (mc_add_loop1
        (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))))));
      r10' = FST (SND (SND (SND (SND (SND (mc_add_loop1
        (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))))));
      r8' = FST (SND (SND (SND (mc_add_loop1
        (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out)))));
      r3 = FST (SND (SND (mc_add_loop1
        (s.clock − 1,r1,r3,s.regs⟨8⟩,s.regs⟨9⟩,s.regs⟨10⟩,s.arrays In1,s.arrays In2,s.arrays Out))));
      r1 = r2; r9 = 0w; l'' = FST (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs'));
      zs'' = SND (SND (SND (SND (SND (SND (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs'))))))));
      xs'' = FST (SND (SND (SND (SND (SND (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs'))))))));
      r10'' = FST (SND (SND (SND (SND (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs')))))));
      r9' = FST (SND (SND (SND (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs'))))));
      r8'' = FST (SND (SND (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs')))));
      r3' = FST (SND (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs'))));
      r1 = FST (SND (mc_add_loop2 (l' − 1,r1,r3,r8',r9,r10',xs',zs')))
  in if r3' = 0w then
    INR (clock_write l'' (array_write In1 xs'' (array_write In2 ys' (array_write Out zs''
      (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 3 NONE
        (reg_write 8 (SOME r8'') (reg_write 9 (SOME r9') (reg_write 10 (SOME r10'') s))))))))))
  else (let r8 = 1w; zs = zs''❲w2n r10'' ↦ r8❳; r10 = r10'' + 1w
    in INR (clock_write l'' (array_write In1 xs'' (array_write In2 ys' (array_write Out zs
      (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 3 NONE
        (reg_write 8 (SOME r8) (reg_write 9 (SOME r9') (reg_write 10 (SOME r10) s)))))))))))) -/
def mc_add_loop_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  let z := HOL.n2w (α := α) 0
  let r2 := HOL.FAPPLY s.regs 2 + HOL.n2w 1
  let (l',_,r3,r8,_,r10,xs,ys,zs) := mc_multiword.mc_add_loop1
    (s.clock - 1,HOL.FAPPLY s.regs 1 + HOL.n2w 1,z,HOL.FAPPLY s.regs 8,
      HOL.FAPPLY s.regs 9,HOL.FAPPLY s.regs 10,s.arrays .In1,s.arrays .In2,s.arrays .Out)
  let (l'',r1,r3',r8',r9',r10',xs',zs') := mc_multiword.mc_add_loop2
    (l' - 1,r2,r3,r8,z,r10,xs,zs)
  let (r8'',r10'',zs'') := if r3' = z then (r8',r10',zs')
    else (HOL.n2w 1,r10' + HOL.n2w 1,HOL.LUPDATE (HOL.n2w 1) (HOL.w2n r10') zs')
  .inr (clock_write l'' (array_write .In1 xs' (array_write .In2 ys (array_write .Out zs''
    (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 3 none
      (reg_write 8 (some r8'') (reg_write 9 (some r9') (reg_write 10 (some r10'') s))))))))))
/- HOL4: ∀s. mc_add1_call_raw s =
  if s.regs⟨2⟩ = 0w then
    INR (clock_write s.clock (array_write Out (s.arrays Out)
      (reg_write 0 NONE (reg_write 2 NONE (reg_write 6 NONE
        (reg_write 10 NONE (reg_write 11 (SOME s.regs⟨11⟩) s)))))))
  else if s.regs⟨6⟩ = 0w then
    INR (clock_write s.clock (array_write Out (s.arrays Out)
      (reg_write 0 NONE (reg_write 2 NONE (reg_write 6 NONE
        (reg_write 10 NONE (reg_write 11 (SOME s.regs⟨11⟩) s)))))))
  else
    let r2 = ¬0w; r10 = 0w;
        (l,r11,zs) = mc_add1 (s.clock − 1,r2,r10,s.regs⟨11⟩,s.arrays Out)
    in INR (clock_write l (array_write Out zs
      (reg_write 0 NONE (reg_write 2 NONE (reg_write 6 NONE (reg_write 10 NONE
        (reg_write 11 (SOME r11) s))))))) -/
def mc_add1_call_raw {α : Type} (s : state α) : Sum (state α) (state α) :=
  if HOL.FAPPLY s.regs 2 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .Out (s.arrays .Out)
      (reg_write 0 none (reg_write 2 none (reg_write 6 none
        (reg_write 10 none (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s)))))))
  else if HOL.FAPPLY s.regs 6 = HOL.n2w 0 then
    .inr (clock_write s.clock (array_write .Out (s.arrays .Out)
      (reg_write 0 none (reg_write 2 none (reg_write 6 none
        (reg_write 10 none (reg_write 11 (some (HOL.FAPPLY s.regs 11)) s)))))))
  else
    let r2 := ~~~(HOL.n2w (α := α) 0)
    let r10 := HOL.n2w (α := α) 0
    let (l,r11,zs) := mc_multiword.mc_add1
      (s.clock - 1, r2, r10, HOL.FAPPLY s.regs 11, s.arrays .Out)
    .inr (clock_write l (array_write .Out zs
      (reg_write 0 none (reg_write 2 none (reg_write 6 none (reg_write 10 none
        (reg_write 11 (some r11) s)))))))

end word_bignumProof

/-! Helper layer for the general theorems below. -/
namespace Aux.M12PartD
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc word_bignumProof

/-! tail recursion -/

theorem while_step {α : Type} [Nonempty α] (p : α → Prop) (f : α → α) (x : α) :
    HOL.WHILE p f x = if p x then HOL.WHILE p f (f x) else x :=
  (HOL.Aux.whileModel α).step p f x

theorem st_inr {τ σ : Type} [Nonempty τ] [Nonempty σ] {f : τ → Sum τ σ × Prop} {t : τ} {z : σ}
    (h : (f t).1 = .inr z) : tailrec.SHORT_TAILREC f t = z := by
  unfold tailrec.SHORT_TAILREC tailrec.TAILREC
  rw [while_step, if_neg (by simp [h, HOL.ISL])]
  simp [h, HOL.OUTR]

theorem st_inl {τ σ : Type} [Nonempty τ] [Nonempty σ] {f : τ → Sum τ σ × Prop} {t t' : τ}
    (h : (f t).1 = .inl t') : tailrec.SHORT_TAILREC f t = tailrec.SHORT_TAILREC f t' := by
  unfold tailrec.SHORT_TAILREC tailrec.TAILREC
  rw [while_step, if_pos (by simp [h, HOL.ISL])]
  simp [h, HOL.OUTL]

theorem pre_now {τ σ : Type} [Nonempty τ] {f : τ → Sum τ σ × Prop} {t : τ}
    (h : tailrec.SHORT_TAILREC_PRE f t) : (f t).2 :=
  h.1 0 (fun m hm => absurd hm (Nat.not_lt_zero m))

/-- Induction along the terminating run of a tail recursive function. -/
theorem pre_induct {τ σ : Type} [Nonempty τ] {f : τ → Sum τ σ × Prop} {P : τ → Prop}
    (hs : ∀ t, (f t).2 → (∀ t', (f t).1 = .inl t' → P t') → P t) (t : τ)
    (h : tailrec.SHORT_TAILREC_PRE f t) : P t := by
  obtain ⟨hp, n, hn⟩ := h
  induction n generalizing t with
  | zero =>
    refine hs t (hp 0 (fun m hm => absurd hm (Nat.not_lt_zero m))) (fun t' ht' => ?_)
    exact absurd (by simp [HOL.FUNPOW, ht', HOL.ISL]) hn
  | succ n ih =>
    refine hs t (hp 0 (fun m hm => absurd hm (Nat.not_lt_zero m))) (fun t' ht' => ?_)
    have he : HOL.OUTL (f t).1 = t' := by simp [ht', HOL.OUTL]
    refine ih t' (fun k hk => ?_) ?_
    · have := hp (k+1) (fun m hm => by
        cases m with
        | zero => simp [HOL.FUNPOW, ht', HOL.ISL]
        | succ m => simpa [HOL.FUNPOW, he] using hk m (by omega))
      simpa [HOL.FUNPOW, he] using this
    · simpa [HOL.FUNPOW, he] using hn

theorem pre_of_inr {τ σ : Type} [Nonempty τ] {g : τ → Sum τ σ × Prop} {t : τ}
    (h1 : (g t).2) (h2 : ¬ HOL.ISL (g t).1) : tailrec.SHORT_TAILREC_PRE g t := by
  refine ⟨fun n hn => ?_, 0, h2⟩
  cases n with
  | zero => exact h1
  | succ n => exact absurd (hn 0 (Nat.succ_pos n)) h2

theorem imul1_pre {α : Type} (r10 r11 : HOL.word α) : mc_multiword.mc_imul1_pre (r10,r11) := by
  refine pre_of_inr ?_ ?_ <;> dsimp only <;> split <;> simp [HOL.ISL]
theorem iadd1_pre {α : Type} {xs ys : List (HOL.word α)} (r1 r2 : HOL.word α) :
    mc_multiword.mc_iadd1_pre (r1,r2,xs,ys) := by
  refine pre_of_inr ?_ ?_ <;> dsimp only <;> split <;> simp [HOL.ISL]
theorem iadd2_pre {α : Type} {xs ys : List (HOL.word α)} (r1 r2 r10 r12 : HOL.word α) :
    mc_multiword.mc_iadd2_pre (r1,r2,r10,r12,xs,ys) := by
  refine pre_of_inr ?_ ?_ <;> dsimp only <;> split <;> simp [HOL.ISL]
theorem iadd3_pre {α : Type} {xs ys : List (HOL.word α)} (r0 : HOL.word α) :
    mc_multiword.mc_iadd3_pre (r0,xs,ys) := by
  refine pre_of_inr ?_ ?_ <;> dsimp only <;> split <;> simp [HOL.ISL]

theorem g_eval_none {α : Type} {r : Option word_bignum.mini} {s1 : state α} {c : word_bignum.mini}
    {s2 : Sum (state α) (state α)} (p : word_bignum.mini) (h : Eval r s1 c s2) :
    r = none → Eval (some p) s1 c s2 := by
  induction h with
  | skip => intro _; exact .skip
  | «continue» => intro _; exact .continue
  | delete vs => intro _; exact .delete vs
  | assign n x h => intro _; exact .assign n x h
  | seq p1 p2 s2 s3 _ _ ih1 ih2 => intro e; exact .seq p1 p2 s2 s3 (ih1 e) (ih2 e)
  | if_ rec c n ri p1 p2 s2 h1 h2 _ ih => intro e; exact .if_ _ c n ri p1 p2 s2 h1 h2 (ih e)
  | load rec r i a w h1 h2 => intro _; exact .load _ r i a w h1 h2
  | store rec r i w wr h1 h2 h3 => intro _; exact .store _ r i w wr h1 h2 h3
  | swap => intro _; exact .swap
  | add n1 n2 n3 r4 r5 r1 r2 h1 h2 h3 h4 h5 h6 => intro _; exact .add n1 n2 n3 r4 r5 r1 r2 h1 h2 h3 h4 h5 h6
  | sub n1 n2 n3 r4 r5 r1 r2 h1 h2 h3 h4 h5 h6 => intro _; exact .sub n1 n2 n3 r4 r5 r1 r2 h1 h2 h3 h4 h5 h6
  | mul n1 n2 n3 n4 h1 h2 h3 => intro _; exact .mul n1 n2 n3 n4 h1 h2 h3
  | div n1 n2 n3 n4 n5 h1 h2 h3 h4 h5 => intro _; exact .div n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
  | loop rf vs p' s2 h1 h2 _ => intro _; exact .loop rf vs p' s2 h1 h2
  | rec_case => intro e; cases e
  | loop_body p' s2 _ ih => intro e; exact .loop_body p' s2 (ih e)
  | loop_continue p' s2 s3 _ h2 _ ih1 ih2 => intro e; exact .loop_continue p' s2 s3 (ih1 e) h2 (ih2 e)

theorem g_look_domsub {κ β : Type} (f : HOL.fmap κ β) (k n : κ) :
    (HOL.fdomsub f k).look n = if n = k then none else f.look n := by
  simp [HOL.fdomsub, _root_.Aux.look_DRESTRICT, HOL.COMPL, HOL.INSERT, HOL.EMPTY]

theorem g_look_delete {α : Type} (vs : List Nat) (s : state α) (n : Nat) :
    (delete_vars vs s).regs.look n = if n ∈ vs then none else s.regs.look n := by
  induction vs with
  | nil => simp [delete_vars]
  | cons v vs ih =>
    show (HOL.fdomsub (delete_vars vs s).regs v).look n = _
    rw [g_look_domsub, ih]
    by_cases h : n = v <;> simp [h]

theorem g_delete_const {α : Type} (vs : List Nat) (s : state α) :
    (delete_vars vs s).clock = s.clock ∧ (delete_vars vs s).arrays = s.arrays := by
  induction vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih => exact ih

theorem g_delete_simp {α : Type} (vs : List Nat) (n : Nat) (s : state α) :
    (delete_vars vs s).clock = s.clock ∧ (delete_vars vs s).arrays = s.arrays ∧
    HOL.FLOOKUP (delete_vars vs s).regs n = (if n ∈ vs then none else HOL.FLOOKUP s.regs n) ∧
    (HOL.FDOM (delete_vars vs s).regs n ↔ if n ∈ vs then False else HOL.FDOM s.regs n) := by
  refine ⟨(g_delete_const vs s).1, (g_delete_const vs s).2, g_look_delete vs s n, ?_⟩
  unfold HOL.FDOM
  rw [g_look_delete]
  by_cases h : n ∈ vs <;> simp [h]

theorem g_rel_weaken {α C F β : Type} {s1 s2 : state α}
    {t1 t0 : wordSem.state α C F}
    {cs : β × List (word_bignum.mini × Nat × wordLang.prog)}
    {frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))}
    (h1 : s1.arrays = s2.arrays) (h2 : s1.clock = s2.clock)
    (h3 : ∀ n v, s2.regs.look n = some v → s1.regs.look n = some v)
    (h : state_rel s1 t1 cs t0 frame) : state_rel s2 t1 cs t0 frame := by
  obtain ⟨c1, c2, c3, c4⟩ := h
  exact ⟨h2 ▸ c1, h1 ▸ c2, fun a v ha => c3 a v (h3 a v ha), c4⟩

theorem g_submap {κ β : Type} [Nonempty β] {f g : HOL.fmap κ β} (h : HOL.SUBMAP f g) (n : κ) (v : β)
    (hv : f.look n = some v) : g.look n = some v := by
  obtain ⟨h1, h2⟩ := h n ((_root_.Aux.FDOM_iff _ _).2 ⟨v, hv⟩)
  obtain ⟨w, hw⟩ := (_root_.Aux.FDOM_iff _ _).1 h1
  rw [_root_.Aux.FAPPLY_of_look _ _ _ hv, _root_.Aux.FAPPLY_of_look _ _ _ hw] at h2
  rw [hw, h2]

theorem g_rel_delete {α C F β : Type} {s1 : state α}
    {t1 t0 : wordSem.state α C F}
    {cs : β × List (word_bignum.mini × Nat × wordLang.prog)}
    {frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))} (vs : List Nat)
    (h : state_rel s1 t1 cs t0 frame) : state_rel (delete_vars vs s1) t1 cs t0 frame := by
  refine g_rel_weaken (g_delete_const vs s1).2.symm (g_delete_const vs s1).1.symm ?_ h
  intro n v hv
  rw [g_look_delete] at hv
  split at hv
  · cases hv
  · exact hv

/-! environments -/

theorem g_bij_one (f : Nat → Nat) (h : HOL.BIJ f (HOL.count 1) (HOL.count 1)) : f 0 = 0 := by
  have := h.1.1 0 (Nat.zero_lt_one)
  have h2 : f 0 < 1 := this
  omega

theorem g_toAList_LS {β : Type} (a : β) : sptree.toAList (HOL.LS a) = [(0,a)] := rfl
theorem g_toAList_LN {β : Type} : sptree.toAList (HOL.LN : HOL.num_map β) = [] := rfl

theorem g_sort_nil {β : Type} (R : β → β → Prop) : mllist.sort R [] = [] := by
  unfold mllist.sort HOL.mergesort_tail
  rw [HOL.mergesortN_tail.eq_def]
  rfl
theorem g_sort_one {β : Type} (R : β → β → Prop) (x : β) : mllist.sort R [x] = [x] := by
  unfold mllist.sort HOL.mergesort_tail
  rw [HOL.mergesortN_tail.eq_def]
  rfl

theorem g_rearrange_one {β : Type} [Nonempty β] (f : Nat → Nat) (x : β) : list_rearrange f [x] = [x] := by
  unfold list_rearrange
  split
  · rename_i h
    have := g_bij_one f h
    simp [_root_.Aux.GENLIST_eq, this, _root_.Aux.EL_zero]
  · rfl
theorem g_rearrange_nil {β : Type} [Nonempty β] (f : Nat → Nat) : list_rearrange f ([] : List β) = [] := by
  unfold list_rearrange
  split
  · simp [_root_.Aux.GENLIST_eq]
  · rfl

theorem g_env_one {α : Type} (ret_val : wordSem.word_loc α) (p : Nat → Nat → Nat) :
    wordSem.env_to_list (sptree.insert 0 ret_val HOL.LN) p =
      ([ (0, ret_val) ], fun n m => p (n + 1) m) := by
  unfold wordSem.env_to_list
  rw [_root_.Aux.insert_zero]
  simp only [g_toAList_LS, g_sort_one, g_rearrange_one]

theorem g_env_nil {α : Type} (p : Nat → Nat → Nat) :
    wordSem.env_to_list (HOL.LN : HOL.num_map (wordSem.word_loc α)) p = ([], fun n m => p (n + 1) m) := by
  unfold wordSem.env_to_list
  simp only [g_toAList_LN, g_sort_nil, g_rearrange_nil]

/-! words -/

theorem g_Num_ofNat (n : Nat) : HOL.Num (n : Int) = n := by
  have h : ∃ m : Nat, (if (0:Int) ≤ (n:Int) then (n:Int) = (m:Int) else (n:Int) = -(m:Int)) :=
    ⟨n, by simp⟩
  have := Classical.epsilon_spec h
  rw [if_pos (Int.natCast_nonneg n)] at this
  exact (Int.ofNat.inj this).symm

theorem g_i2w_eq {α : Type} (i : Int) : (HOL.i2w i : HOL.word α) = BitVec.ofInt (HOL.dimindex α) i := by
  unfold HOL.i2w
  split
  · rename_i h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have e : i = -(n : Int) := by omega
    rw [hn, g_Num_ofNat, e, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  · rename_i h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    rw [hn, g_Num_ofNat, BitVec.ofInt_natCast]

theorem g_i2w_not {α : Type} (i : Int) :
    HOL.i2w (-i - 1) = HOL.word_1comp (HOL.i2w i : HOL.word α) := by
  rw [g_i2w_eq, g_i2w_eq]
  have h1 : (BitVec.ofInt (HOL.dimindex α) (-i - 1)) + 1#_ = -BitVec.ofInt (HOL.dimindex α) i := by
    have : (1#(HOL.dimindex α)) = BitVec.ofInt _ 1 := by rw [show (1:Int) = ((1:Nat):Int) from rfl, BitVec.ofInt_natCast]
    rw [this, ← BitVec.ofInt_add, ← BitVec.ofInt_neg]
    congr 1; omega
  rw [BitVec.neg_eq_not_add] at h1
  have := congrArg (· - 1#(HOL.dimindex α)) h1
  simpa [BitVec.add_sub_cancel] using this

theorem g_shift_bytes {α : Type} (w : HOL.word α) (h : misc.good_dimindex α) :
    HOL.word_lsl w (backend_common.word_shift (HOL.dimindex α) % HOL.dimword α) = w * HOL.bytes_in_word := by
  have key : ∃ k, backend_common.word_shift (HOL.dimindex α) % HOL.dimword α = k ∧ HOL.dimindex α / 8 = 2 ^ k := by
    rcases h with h | h
    · exact ⟨2, by simp [backend_common.word_shift, HOL.dimword, h], by simp [h]⟩
    · exact ⟨3, by simp [backend_common.word_shift, HOL.dimword, h], by simp [h]⟩
  obtain ⟨k, h1, h2⟩ := key
  rw [h1]
  unfold HOL.bytes_in_word
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-! separation logic -/

theorem g_star_comm {β : Type} (p q : HOL.set (HOL.set β)) : set_sep.STAR p q = set_sep.STAR q p := by
  have h : ∀ p q : HOL.set (HOL.set β), ∀ s, set_sep.STAR p q s → set_sep.STAR q p s := by
    rintro p q s ⟨u, v, ⟨h1, h2⟩, hp, hq⟩
    refine ⟨v, u, ⟨?_, ?_⟩, hq, hp⟩
    · rw [← h1]; funext x; exact propext Or.comm
    · rw [_root_.Aux.DISJOINT_iff] at h2 ⊢
      exact fun z hz => h2 z ⟨hz.2, hz.1⟩
  funext s
  exact propext ⟨h _ _ s, h _ _ s⟩

theorem g_star_assoc {β : Type} (p q r : HOL.set (HOL.set β)) :
    set_sep.STAR (set_sep.STAR p q) r = set_sep.STAR p (set_sep.STAR q r) := by
  have h : ∀ p q r : HOL.set (HOL.set β), ∀ s, set_sep.STAR (set_sep.STAR p q) r s → set_sep.STAR p (set_sep.STAR q r) s := by
    rintro p q r s ⟨u, v, ⟨h1, h2⟩, ⟨a, b, ⟨h3, h4⟩, ha, hb⟩, hv⟩
    simp only at h1 h2 h3 h4
    rw [_root_.Aux.DISJOINT_iff] at h2 h4
    refine ⟨a, HOL.UNION b v, ⟨?_, ?_⟩, ha, b, v, ⟨rfl, ?_⟩, hb, hv⟩
    · rw [← h1, ← h3]; funext x; exact propext or_assoc.symm
    · rw [_root_.Aux.DISJOINT_iff]
      rintro z ⟨h5, h6 | h6⟩
      · exact h4 z ⟨h5, h6⟩
      · exact h2 z ⟨by rw [← h3]; exact .inl h5, h6⟩
    · rw [_root_.Aux.DISJOINT_iff]
      rintro z ⟨h5, h6⟩
      exact h2 z ⟨by rw [← h3]; exact .inr h5, h6⟩
  funext s
  refine propext ⟨h _ _ _ s, fun hs => ?_⟩
  rw [g_star_comm p, g_star_comm q] at hs
  rw [g_star_comm, g_star_comm p]
  exact h _ _ _ s hs

theorem g_emp_star {β : Type} (p : HOL.set (HOL.set β)) : set_sep.STAR set_sep.emp p = p := by
  funext s
  refine propext ⟨?_, fun h => ⟨HOL.EMPTY, s, ⟨?_, ?_⟩, rfl, h⟩⟩
  · rintro ⟨u, v, ⟨h1, _⟩, hu, hv⟩
    have hu' : u = HOL.EMPTY := hu
    subst hu'
    have : v = s := by
      rw [← h1]; funext x; simp [HOL.UNION, HOL.EMPTY]
    exact this ▸ hv
  · funext x; simp [HOL.UNION, HOL.EMPTY]
  · rw [_root_.Aux.DISJOINT_iff]; rintro z ⟨h1, _⟩; exact h1

theorem g_word_list_append {α β : Type} (xs ys : List β) (a : HOL.word α) :
    misc.word_list a (xs ++ ys) = set_sep.STAR (misc.word_list a xs)
      (misc.word_list (a + HOL.n2w xs.length * HOL.bytes_in_word) ys) := by
  induction xs generalizing a with
  | nil => simp [misc.word_list, g_emp_star]
  | cons x xs ih =>
    show set_sep.STAR _ (misc.word_list _ (xs ++ ys)) = _
    rw [ih]
    show _ = set_sep.STAR (set_sep.STAR _ _) _
    rw [g_star_assoc]
    congr 3
    rw [List.length_cons]
    have : (HOL.n2w (xs.length + 1) : HOL.word α) = HOL.n2w 1 + HOL.n2w xs.length := by
      rw [Nat.add_comm]; exact (BitVec.ofNat_add ..)
    rw [this, BitVec.add_mul, BitVec.add_assoc]
    congr 2
    exact (BitVec.one_mul _).symm

/-! `list_update` and `list_store` -/

theorem g_update_alist {β : Type} [Nonempty β] (xs : List Nat) (ys : List β) (t : HOL.num_map β)
    (h : xs.length = ys.length) : list_update xs ys t = sptree.alist_insert xs ys t := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      show sptree.insert x y _ = sptree.insert x y _
      rw [ih ys (by simpa using h)]

theorem g_lookup_update {β : Type} [Nonempty β] (xs : List Nat) (ys : List β) (t : HOL.num_map β) (k : Nat)
    (h : k ∉ xs) : sptree.lookup k (list_update xs ys t) = sptree.lookup k t := by
  induction xs generalizing ys with
  | nil => simp [list_update]
  | cons x xs ih =>
    have h1 : k ≠ x := fun e => h (by simp [e])
    have h2 : k ∉ xs := fun e => h (by simp [e])
    cases ys <;> simp only [list_update] <;> rw [_root_.Aux.lookup_insert_ne _ _ _ _ h1, ih _ h2]

theorem g_domain_update {β : Type} [Nonempty β] (xs : List Nat) (ys : List β)
    (x : Nat) (t : HOL.num_map β) :
    x ∈ sptree.domain (list_update xs ys t) ↔ x ∈ xs ∨ x ∈ sptree.domain t := by
  induction xs generalizing ys with
  | nil => simp [list_update]
  | cons y xs ih =>
    have key : ∀ (v : β) (u : HOL.num_map β), x ∈ sptree.domain (sptree.insert y v u) ↔ x = y ∨ x ∈ sptree.domain u := by
      intro v u
      rw [_root_.Aux.mem_domain, _root_.Aux.mem_domain, _root_.Aux.lookup_insert]
      by_cases h : x = y <;> simp [h]
    cases ys <;> simp only [list_update] <;> rw [key, ih] <;> simp [or_assoc]

theorem g_dim5 : HOL.dimindex (Fin 5) = 5 := _root_.Aux.dimindex_fin 5 (by omega)

theorem g_n2w_inj5 {a b : Nat} (ha : a < 32) (hb : b < 32)
    (h : (HOL.n2w a : HOL.word (Fin 5)) = HOL.n2w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [HOL.n2w, BitVec.toNat_ofNat, g_dim5] at this
  omega

theorem g_temp_ne {a b : Nat} (ha : a < 32) (hb : b < 32) (h : a ≠ b) :
    (store_name.Temp (HOL.n2w a)) ≠ .Temp (HOL.n2w b) := by
  intro e
  injection e with e
  exact h (g_n2w_inj5 ha hb e)

theorem g_look_store {β : Type} [Nonempty β] (xs : List Nat) (ys : List β) (s : HOL.fmap store_name β)
    (n : store_name) (h : ∀ x ∈ xs, n ≠ .Temp (HOL.n2w x)) :
    (list_store xs ys s).look n = s.look n := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    show (HOL.FUPDATE _ _).look n = _
    rw [_root_.Aux.look_FUPDATE, if_neg (h x (by simp)), ih _ (fun y hy => h y (by simp [hy]))]

theorem g_store_update {β : Type} [Nonempty β] (save_regs : List Nat)
    (st : HOL.fmap stackLang.store_name β) (ys : List β) (h : Nat) (v : β)
    (h1 : h ∉ save_regs) (h2 : h < 25) (h3 : ∀ x ∈ save_regs, x < 25) :
    list_store save_regs ys (HOL.FUPDATE st (.Temp (HOL.n2w h), v)) =
      HOL.FUPDATE (list_store save_regs ys st) (.Temp (HOL.n2w h), v) := by
  induction save_regs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    have hx : h ≠ x := fun e => h1 (by simp [e])
    have hx3 := h3 x (by simp)
    show HOL.FUPDATE (list_store xs _ _) _ = HOL.FUPDATE (HOL.FUPDATE (list_store xs _ _) _) _
    rw [ih _ (fun e => h1 (by simp [e])) (fun y hy => h3 y (by simp [hy]))]
    apply _root_.Aux.fmap_ext
    intro n
    simp only [_root_.Aux.look_FUPDATE]
    have hne := g_temp_ne (show x < 32 by omega) (show h < 32 by omega) (Ne.symm hx)
    by_cases h4 : n = .Temp (HOL.n2w x)
    · subst h4; simp [hne]
    · simp [h4]

theorem g_store_ignore {β : Type} [Nonempty β] (save_regs : List Nat)
    (vals : List β) (st : HOL.fmap stackLang.store_name β) (h : ∀ x ∈ save_regs, x < 25) :
    HOL.FLOOKUP (list_store save_regs vals st) word_bignum.TempIn1 = HOL.FLOOKUP st word_bignum.TempIn1 ∧
    HOL.FLOOKUP (list_store save_regs vals st) word_bignum.TempIn2 = HOL.FLOOKUP st word_bignum.TempIn2 ∧
    HOL.FLOOKUP (list_store save_regs vals st) word_bignum.TempOut = HOL.FLOOKUP st word_bignum.TempOut ∧
    ∀ n, (∀ r, n ≠ .Temp r) →
      HOL.FLOOKUP (list_store save_regs vals st) n = HOL.FLOOKUP st n := by
  have key : ∀ k, 25 ≤ k → k < 32 → ∀ x ∈ save_regs, (store_name.Temp (HOL.n2w k)) ≠ .Temp (HOL.n2w x) := by
    intro k h1 h2 x hx
    have := h x hx
    exact g_temp_ne h2 (by omega) (by omega)
  refine ⟨g_look_store _ _ _ _ (key 31 (by omega) (by omega)), g_look_store _ _ _ _ (key 30 (by omega) (by omega)),
    g_look_store _ _ _ _ (key 29 (by omega) (by omega)), fun n hn => g_look_store _ _ _ _ (fun x _ => hn _)⟩

theorem g_copy_ignore {α : Type} (save_regs : List Nat)
    (regs : HOL.fmap Nat (HOL.word α)) (s2 s3 : state α) (a : Nat)
    (h : copy_vars save_regs regs s2 = some s3) (ha : a ∉ save_regs) : s3.regs.look a = s2.regs.look a := by
  induction save_regs generalizing s2 with
  | nil => cases h; rfl
  | cons n ns ih =>
    simp only [copy_vars] at h
    split at h
    · cases h
    · rename_i x hx
      rw [ih _ h (fun e => ha (by simp [e]))]
      show (HOL.FUPDATE _ _).look a = _
      rw [_root_.Aux.look_FUPDATE, if_neg (fun e => ha (by simp [show a = n from e]))]

theorem g_mw_last {α : Type} (n : Nat) (h : n ≠ 0) :
    (HOL.n2mw n : List (HOL.word α)) ≠ [] ∧ HOL.LAST (HOL.n2mw n : List (HOL.word α)) ≠ HOL.n2w 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hd : 1 < HOL.dimword α := Nat.one_lt_two_pow (by have := _root_.Aux.dimindex_pos α; omega)
    rw [HOL.n2mw, if_neg h]
    refine ⟨by simp, ?_⟩
    by_cases h2 : n / HOL.dimword α = 0
    · rw [h2, HOL.n2mw, if_pos rfl]
      have hlt : n < HOL.dimword α := by
        rcases Nat.div_eq_zero_iff.1 h2 with h3 | h3
        · omega
        · exact h3
      show (HOL.n2w (n % HOL.dimword α) : HOL.word α) ≠ _
      rw [Nat.mod_eq_of_lt hlt]
      intro e
      have := congrArg BitVec.toNat e
      simp only [HOL.n2w, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (show n < 2 ^ HOL.dimindex α from hlt)] at this
      simp at this
      exact h this
    · obtain ⟨h3, h4⟩ := ih _ (Nat.div_lt_self (by omega) hd) h2
      cases hl : (HOL.n2mw (n / HOL.dimword α) : List (HOL.word α)) with
      | nil => exact absurd hl h3
      | cons y ys => rw [hl] at h4; exact h4

theorem g_n2mw_nil {α : Type} (n : Nat) : (HOL.n2mw n : List (HOL.word α)) = [] ↔ n = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact hn
    · exact absurd h (g_mw_last n hn).1
  · rintro rfl; rw [HOL.n2mw, if_pos rfl]

end Aux.M12PartD

namespace word_bignumProof
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc

/- HOL4: !s1 c s2 p. Eval NONE s1 c s2 ==> Eval (SOME p) s1 c s2 -/
theorem Eval_NONE_IMP {α : Type} (s1 : state α) (c : word_bignum.mini)
    (s2 : Sum (state α) (state α)) (p : word_bignum.mini) :
    Eval none s1 c s2 → Eval (some p) s1 c s2 := by
  exact fun h => Aux.M12PartD.g_eval_none p h rfl
/- HOL4: s1.arrays = s2.arrays /\ s1.clock = s2.clock /\ s2.regs SUBMAP s1.regs ==> state_rel s1 t1 cs t0 frame ==> state_rel s2 t1 cs t0 frame -/
theorem state_rel_delete_vars {α C F β : Type} (s1 s2 : state α)
    (t1 t0 : wordSem.state α C F)
    (cs : β × List (word_bignum.mini × Nat × wordLang.prog))
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) :
    (s1.arrays = s2.arrays ∧ s1.clock = s2.clock ∧ HOL.SUBMAP s2.regs s1.regs) →
    state_rel s1 t1 cs t0 frame → state_rel s2 t1 cs t0 frame := by
  exact fun h => Aux.M12PartD.g_rel_weaken h.1 h.2.1 (Aux.M12PartD.g_submap h.2.2)
/- HOL4: !vs. state_rel s1 t1 cs t0 frame ==> state_rel (delete_vars vs s1) t1 cs t0 frame -/
theorem state_rel_delete_vars_1 {α C F β : Type} (s1 : state α)
    (t1 t0 : wordSem.state α C F)
    (cs : β × List (word_bignum.mini × Nat × wordLang.prog))
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) (vs : List Nat) :
    state_rel s1 t1 cs t0 frame → state_rel (delete_vars vs s1) t1 cs t0 frame := by
  exact Aux.M12PartD.g_rel_delete vs
/- HOL4: !p1 p2 p3 t1. wordSem$evaluate (Seq p1 (Seq p2 p3),t1) = evaluate (Seq (Seq p1 p2) p3,t1) -/
theorem evaluate_Seq_Seq {α C F : Type} (p1 p2 p3 : wordLang.prog) (t1 : wordSem.state α C F) :
    wordSem.evaluate (wordLang.prog.Seq p1 (wordLang.prog.Seq p2 p3), t1) =
      wordSem.evaluate (wordLang.prog.Seq (wordLang.prog.Seq p1 p2) p3, t1) := by
  exact Aux.M12PartD.eval_seq_assoc p1 p2 p3 t1
/- HOL4: env_to_list (insert 0 ret_val LN) p = ([0,ret_val],(\n. p (n+1))) -/
theorem env_to_list_insert_0_LN {α : Type} (ret_val : wordSem.word_loc α) (p : Nat → Nat → Nat) :
    wordSem.env_to_list (sptree.insert 0 ret_val HOL.LN) p =
      ([ (0, ret_val) ], fun n m => p (n + 1) m) := by
  exact Aux.M12PartD.g_env_one ret_val p
/- HOL4: !c1. code_subset c1 c1 -/
theorem code_subset_refl {κ α β : Type} (c1 : α × List (κ × β)) : code_subset c1 c1 := by
  intro n v h
  exact h
/- HOL4: !c1 c2 c3. code_subset c1 c2 /\ code_subset c2 c3 ==> code_subset c1 c3 -/
theorem code_subset_trans {κ α β γ δ : Type}
    (c1 : α × List (κ × β)) (c2 : γ × List (κ × β)) (c3 : δ × List (κ × β)) :
    code_subset c1 c2 ∧ code_subset c2 c3 → code_subset c1 c3 := by
  rintro ⟨h12,h23⟩ n v hv
  exact h23 n v (h12 n v hv)
end word_bignumProof
namespace Aux.M12PartD
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc word_bignumProof

/-! the compiler -/

abbrev Cs := Nat × List (word_bignum.mini × Nat × wordLang.prog)

theorem k_seq (bits n l i : Nat) (cs : Cs) (p q : word_bignum.mini) :
    compile bits n l i cs (.Seq p q) =
      (let r1 := compile bits n l i cs p
       let r2 := compile bits n r1.2.1 r1.2.2.1 r1.2.2.2 q
       (.Seq r1.1 r2.1, r2.2.1, r2.2.2.1, r2.2.2.2)) := rfl

theorem k_if_reg (bits n l i : Nat) (cs : Cs) (c : asm.cmp) (r r2 : Nat) (p q : word_bignum.mini) :
    compile bits n l i cs (.If c r (.Reg r2) p q) =
      (let a := compile bits n l i cs p
       let b := compile bits n a.2.1 a.2.2.1 a.2.2.2 q
       (SeqTemp b.2.2.1 r (SeqTemp (b.2.2.1 + 1) r2 (.If c b.2.2.1 (.Reg (b.2.2.1 + 1)) a.1 b.1)),
         b.2.1, b.2.2.1 + 2, b.2.2.2)) := rfl

theorem k_if_imm (bits n l i : Nat) (cs : Cs) (c : asm.cmp) (r : Nat) (w : Int) (p q : word_bignum.mini) :
    compile bits n l i cs (.If c r (.Imm w) p q) =
      (let a := compile bits n l i cs p
       let b := compile bits n a.2.1 a.2.2.1 a.2.2.2 q
       (SeqTemp b.2.2.1 r (.If c b.2.2.1 (.Imm w) a.1 b.1),
         b.2.1, b.2.2.1 + 1, b.2.2.2)) := rfl

theorem k_loop_old {bits n l i : Nat} {cs : Cs} (f : Prop) (vs : List Nat) {b : word_bignum.mini} {x : Nat} {c : wordLang.prog}
    (h : HOL.ALOOKUP cs.2 b = some (x,c)) :
    compile bits n l i cs (.Loop f vs b) =
      (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some x) [] none, l + 1, i + 1, cs) := by
  have : has_compiled b cs = .inl x := by unfold has_compiled; rw [h]
  simp only [compile, this]

theorem k_loop_new {bits n l i : Nat} {cs : Cs} (f : Prop) (vs : List Nat) {b : word_bignum.mini}
    (h : HOL.ALOOKUP cs.2 b = none) :
    compile bits n l i cs (.Loop f vs b) =
      (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some cs.1) [] none, l + 1, i + 1,
        install (b, cs.1, (compile bits cs.1 2 1 (code_acc_next cs) b).1)
          (compile bits cs.1 2 1 (code_acc_next cs) b).2.2.2) := by
  have : has_compiled b cs = .inr cs.1 := by unfold has_compiled; rw [h]
  simp only [compile, this]

theorem k_mono (prog : word_bignum.mini) : ∀ (bits n l i : Nat) (cs : Cs),
    code_subset cs (compile bits n l i cs prog).2.2.2 ∧ i ≤ (compile bits n l i cs prog).2.2.1 := by
  induction prog with
  | Seq p q ihp ihq =>
    intro bits n l i cs
    rw [k_seq]
    have h1 := ihp bits n l i cs
    have h2 := ihq bits n (compile bits n l i cs p).2.1 (compile bits n l i cs p).2.2.1 (compile bits n l i cs p).2.2.2
    exact ⟨fun a v h => h2.1 a v (h1.1 a v h), Nat.le_trans h1.2 h2.2⟩
  | If c r ri p q ihp ihq =>
    intro bits n l i cs
    have h1 := ihp bits n l i cs
    have h2 := ihq bits n (compile bits n l i cs p).2.1 (compile bits n l i cs p).2.2.1 (compile bits n l i cs p).2.2.2
    cases ri with
    | Reg r2 => rw [k_if_reg]; exact ⟨fun a v h => h2.1 a v (h1.1 a v h), Nat.le_trans (Nat.le_trans h1.2 h2.2) (Nat.le_add_right _ _)⟩
    | Imm w => rw [k_if_imm]; exact ⟨fun a v h => h2.1 a v (h1.1 a v h), Nat.le_trans (Nat.le_trans h1.2 h2.2) (Nat.le_add_right _ _)⟩
  | Loop f vs b ih =>
    intro bits n l i cs
    cases h : HOL.ALOOKUP cs.2 b with
    | some x =>
      obtain ⟨x, c⟩ := x
      rw [k_loop_old f vs h]; exact ⟨fun a v h => h, Nat.le_add_right _ _⟩
    | none =>
      rw [k_loop_new f vs h]
      refine ⟨fun a v ha => ?_, Nat.le_add_right _ _⟩
      show HOL.ALOOKUP ((b, _) :: _) a = _
      rw [_root_.Aux.ALOOKUP_cons, if_neg (fun e => by rw [e, ha] at h; cases h)]
      exact (ih bits cs.1 2 1 (code_acc_next cs)).1 a v ha
  | LoopBody b ih => intro bits n l i cs; exact ih bits n l i cs
  | _ => intro bits n l i cs; exact ⟨fun a v h => h, by first | exact Nat.le_refl _ | exact Nat.le_add_right _ _⟩

theorem k_size (prog : word_bignum.mini) : ∀ (bits n l i : Nat) (cs : Cs) x,
    x ∈ (compile bits n l i cs prog).2.2.2.2 → x ∉ cs.2 → mini_size x.1 < mini_size prog := by
  induction prog with
  | Seq p q ihp ihq =>
    intro bits n l i cs x h1 h2
    rw [k_seq] at h1
    show _ < 1 + (mini_size p + mini_size q)
    by_cases h : x ∈ (compile bits n l i cs p).2.2.2.2
    · have := ihp _ _ _ _ _ x h h2; omega
    · have := ihq _ _ _ _ _ x h1 h; omega
  | If c r ri p q ihp ihq =>
    intro bits n l i cs x h1 h2
    have h1' : x ∈ (compile bits n (compile bits n l i cs p).2.1 (compile bits n l i cs p).2.2.1 (compile bits n l i cs p).2.2.2 q).2.2.2.2 := by
      cases ri with
      | Reg r2 => rw [k_if_reg] at h1; exact h1
      | Imm w => rw [k_if_imm] at h1; exact h1
    show _ < 1 + (_ + (_ + (_ + (mini_size p + mini_size q))))
    by_cases h : x ∈ (compile bits n l i cs p).2.2.2.2
    · have := ihp _ _ _ _ _ x h h2; omega
    · have := ihq _ _ _ _ _ x h1' h; omega
  | Loop f vs b ih =>
    intro bits n l i cs x h1 h2
    show _ < 1 + (_ + (_ + mini_size b))
    cases h : HOL.ALOOKUP cs.2 b with
    | some y => obtain ⟨y, c⟩ := y; rw [k_loop_old f vs h] at h1; exact absurd h1 h2
    | none =>
      rw [k_loop_new f vs h] at h1
      rcases List.mem_cons.1 h1 with h1 | h1
      · rw [h1]; show mini_size b < _; omega
      · have := ih _ _ _ _ _ x h1 h2; omega
  | LoopBody b ih =>
    intro bits n l i cs x h1 h2
    have := ih bits n l i cs x h1 h2
    show _ < 1 + mini_size b; omega
  | _ => intro bits n l i cs x h1 h2; exact absurd h1 h2

theorem k_fresh {bits n l i : Nat} {cs : Cs} {b : word_bignum.mini} (h : HOL.ALOOKUP cs.2 b = none) :
    HOL.ALOOKUP (compile bits n l i cs b).2.2.2.2 b = none := by
  cases h2 : HOL.ALOOKUP (compile bits n l i cs b).2.2.2.2 b with
  | none => rfl
  | some y =>
    have h3 := _root_.Aux.ALOOKUP_some_mem _ _ _ h2
    have h4 : (b,y) ∉ cs.2 := fun h5 =>
      (_root_.Aux.ALOOKUP_none_iff _ _).1 h (List.mem_map.2 ⟨_, h5, rfl⟩)
    exact absurd (k_size b _ _ _ _ _ _ h3 h4) (Nat.lt_irrefl _)

theorem k_good (prog : word_bignum.mini) : ∀ (bits n l i : Nat) (cs : Cs),
    good_code bits cs → good_code bits (compile bits n l i cs prog).2.2.2 := by
  induction prog with
  | Seq p q ihp ihq => intro bits n l i cs h; rw [k_seq]; exact ihq _ _ _ _ _ (ihp _ _ _ _ _ h)
  | If c r ri p q ihp ihq =>
    intro bits n l i cs h
    cases ri with
    | Reg r2 => rw [k_if_reg]; exact ihq _ _ _ _ _ (ihp _ _ _ _ _ h)
    | Imm w => rw [k_if_imm]; exact ihq _ _ _ _ _ (ihp _ _ _ _ _ h)
  | Loop f vs b ih =>
    intro bits n l i cs h
    cases h2 : HOL.ALOOKUP cs.2 b with
    | some y => obtain ⟨y, c⟩ := y; rw [k_loop_old f vs h2]; exact h
    | none =>
      rw [k_loop_new f vs h2]
      have h3 : good_code bits (code_acc_next cs) := h
      have h4 := ih bits cs.1 2 1 _ h3
      have h5 : code_subset (compile bits cs.1 2 1 (code_acc_next cs) b).2.2.2
          (install (b, cs.1, (compile bits cs.1 2 1 (code_acc_next cs) b).1)
            (compile bits cs.1 2 1 (code_acc_next cs) b).2.2.2) := by
        intro a v ha
        show HOL.ALOOKUP ((b, _) :: _) a = _
        rw [_root_.Aux.ALOOKUP_cons, if_neg (fun e => by
          have := k_fresh (bits := bits) (n := cs.1) (l := 2) (i := 1) (cs := code_acc_next cs) h2
          subst e; rw [ha] at this; cases this)]
        exact ha
      intro prog m p2 hm
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
        exact ⟨_, _, _, _, rfl, h5⟩
      · obtain ⟨c1, l2, i2, c2, e1, e2⟩ := h4 prog m p2 hm
        exact ⟨c1, l2, i2, c2, e1, fun a v ha => h5 a v (e2 a v ha)⟩
  | LoopBody b ih => intro bits n l i cs h; exact ih bits n l i cs h
  | _ => intro bits n l i cs h; exact h

/-! environments: lookups after a sort and a rearrangement -/

theorem mem_foldi_pair {β : Type} : ∀ (t : HOL.spt β) (i : Nat) (acc : List (Nat × β)) (x : Nat) (w : β),
    (x,w) ∈ sptree.foldi (fun k v a => (k, v) :: a) i acc t ↔
      (∃ k, sptree.lookup k t = some w ∧ x = i + sptree.lrnext i * k) ∨ (x,w) ∈ acc := by
  intro t
  induction t with
  | LN => intro i acc x w; simp [sptree.foldi, _root_.Aux.lookup_LN]
  | LS a =>
    intro i acc x w
    simp only [sptree.foldi, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · left; exact ⟨0, _root_.Aux.lookup_LS_zero w, by simp⟩
      · right; exact h
    · rintro (⟨k, hv, rfl⟩ | h)
      · left
        rcases _root_.Aux.key_cases k with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [_root_.Aux.lookup_LS_zero] at hv; cases hv; simp
        · rw [_root_.Aux.lookup_LS_odd] at hv; cases hv
        · rw [_root_.Aux.lookup_LS_even] at hv; cases hv
      · right; exact h
  | BN t1 t2 ih1 ih2 =>
    intro i acc x w
    simp only [sptree.foldi]
    rw [ih2, ih1, (_root_.Aux.lrnext_add i).1, (_root_.Aux.lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩ | h)
      · left; refine ⟨2 * k + 1, by rw [_root_.Aux.lookup_BN_odd]; exact hk, ?_⟩; rw [e1]; omega
      · left; refine ⟨2 * k + 2, by rw [_root_.Aux.lookup_BN_even]; exact hk, ?_⟩; rw [e2]; omega
      · right; exact h
    · rintro (⟨K, hv, hx⟩ | h)
      · rcases _root_.Aux.key_cases K with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [_root_.Aux.lookup_BN_zero] at hv; cases hv
        · rw [_root_.Aux.lookup_BN_odd] at hv; left; refine ⟨j, hv, ?_⟩; rw [e1] at hx; omega
        · rw [_root_.Aux.lookup_BN_even] at hv; right; left; refine ⟨j, hv, ?_⟩; rw [e2] at hx; omega
      · right; right; exact h
  | BS t1 a t2 ih1 ih2 =>
    intro i acc x w
    simp only [sptree.foldi]
    rw [ih2]
    simp only [List.mem_cons, Prod.mk.injEq]
    rw [ih1, (_root_.Aux.lrnext_add i).1, (_root_.Aux.lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ∀ k, L * (2 * k + 1) = 2 * L * k + L := fun k => by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm L 2]
    have e2 : ∀ k, L * (2 * k + 2) = 2 * L * k + 2 * L := fun k => by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, hx⟩ | h)
      · left; refine ⟨2 * k + 1, by rw [_root_.Aux.lookup_BS_odd]; exact hk, ?_⟩; rw [e1]; omega
      · left; exact ⟨0, _root_.Aux.lookup_BS_zero t1 w t2, by simp⟩
      · left; refine ⟨2 * k + 2, by rw [_root_.Aux.lookup_BS_even]; exact hk, ?_⟩; rw [e2]; omega
      · right; exact h
    · rintro (⟨K, hv, hx⟩ | h)
      · rcases _root_.Aux.key_cases K with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [_root_.Aux.lookup_BS_zero] at hv; cases hv; right; left; exact ⟨by simpa using hx, rfl⟩
        · rw [_root_.Aux.lookup_BS_odd] at hv; left; refine ⟨j, hv, ?_⟩; rw [e1] at hx; omega
        · rw [_root_.Aux.lookup_BS_even] at hv; right; right; left; refine ⟨j, hv, ?_⟩; rw [e2] at hx; omega
      · right; right; right; exact h

theorem mem_toAList {β : Type} (t : HOL.spt β) (x : Nat) (w : β) :
    (x,w) ∈ sptree.toAList t ↔ sptree.lookup x t = some w := by
  show (x,w) ∈ sptree.foldi (fun k v a => (k, v) :: a) 0 [] t ↔ _
  rw [mem_foldi_pair, _root_.Aux.lrnext_zero]
  constructor
  · rintro (⟨k, hk, rfl⟩ | h)
    · simpa using hk
    · cases h
  · intro h; left; exact ⟨x, h, by simp⟩

theorem alookup_of_mem {β : Type} (l : List (Nat × β)) (t : HOL.spt β)
    (h : ∀ x w, (x,w) ∈ l ↔ sptree.lookup x t = some w) (k : Nat) :
    sptree.lookup k (sptree.fromAList l) = sptree.lookup k t := by
  rw [_root_.Aux.lookup_fromAList]
  cases h1 : HOL.ALOOKUP l k with
  | some v => exact ((h _ _).1 (_root_.Aux.ALOOKUP_some_mem _ _ _ h1)).symm
  | none =>
    cases h2 : sptree.lookup k t with
    | none => rfl
    | some v =>
      exact absurd (List.mem_map.2 ⟨_, (h _ _).2 h2, rfl⟩) ((_root_.Aux.ALOOKUP_none_iff _ _).1 h1)

theorem mem_rearrange {β : Type} [Nonempty β] (f : Nat → Nat) (l : List β) (x : β) :
    x ∈ list_rearrange f l ↔ x ∈ l := by
  unfold list_rearrange
  split
  · rename_i h
    rw [_root_.Aux.GENLIST_eq]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h2 : f i < l.length := h.1.1 i hi
      rw [_root_.Aux.EL_eq _ _ h2]; exact List.getElem_mem _
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      obtain ⟨i, hi, rfl⟩ := h.2.2 j hj
      exact ⟨i, hi, _root_.Aux.EL_eq _ _ hj⟩
  · exact Iff.rfl

/-- the locals after `push_env` and `pop_env` -/
theorem restored {α : Type} (e1 e2 : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat) (k : Nat) :
    sptree.lookup k (sptree.union (sptree.fromAList (env_to_list e2 p).1) (sptree.fromAList (sptree.toAList e1))) =
      match sptree.lookup k e2 with | some v => some v | none => sptree.lookup k e1 := by
  have h2 : ∀ x w, (x,w) ∈ (env_to_list e2 p).1 ↔ sptree.lookup x e2 = some w := by
    intro x w
    unfold env_to_list
    rw [mem_rearrange]
    exact (mllist.sort_MEM (x,w) _ _).trans (mem_toAList _ _ _)
  rw [_root_.Aux.lookup_union, alookup_of_mem _ e1 (mem_toAList e1), alookup_of_mem _ e2 h2]
  cases sptree.lookup k e2 <;> rfl

/-! single evaluation steps -/

theorem insert_same {β : Type} (a b : β) (k : Nat) (t : HOL.spt β) :
    sptree.insert k a (sptree.insert k b t) = sptree.insert k a t := by
  rcases _root_.Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
  cases t <;>
  simp only [_root_.Aux.insert_zero, _root_.Aux.insert_odd, _root_.Aux.insert_even] <;>
  (congr 1; exact insert_same a b m _)
termination_by k
decreasing_by all_goals omega

theorem g_fdom_look {κ β : Type} [Nonempty β] {f : HOL.fmap κ β} {x : κ} (h : HOL.FDOM f x) :
    f.look x = some (HOL.FAPPLY f x) := by
  obtain ⟨v, hv⟩ := (_root_.Aux.FDOM_iff f x).1 h
  rw [hv, _root_.Aux.FAPPLY_of_look _ _ _ hv]

section
variable {α C F β : Type}

theorem ev_assign {v : Nat} {e : wordLang.exp} {w : word_loc α} {t : wordSem.state α C F}
    (h : word_exp t e = some w) : evaluate (.Assign v e, t) = (none, set_var v w t) := by
  rw [evaluate, h]

theorem ev_temp (i r : Nat) (p : wordLang.prog) {t : wordSem.state α C F} {v : word_loc α}
    (h : t.store.look (.Temp (HOL.n2w r)) = some v) :
    evaluate (SeqTemp i r p, t) = evaluate (p, set_var i v t) := by
  refine eval_seq_none p (ev_assign ?_)
  rw [word_exp]; exact h

theorem ev_const (i : Nat) (w : Int) (p : wordLang.prog) (t : wordSem.state α C F) :
    evaluate (.Seq (.Assign i (.Const w)) p, t) = evaluate (p, set_var i (.Word (HOL.i2w w)) t) :=
  eval_seq_none p (ev_assign (by rw [word_exp]))

theorem xor_ones (w : HOL.word α) : HOL.word_xor w (HOL.word_xor (HOL.i2w (-1)) (HOL.n2w 0)) = ~~~ w := by
  have h : (HOL.i2w (-1) : HOL.word α) = ~~~ (HOL.i2w 0) := by
    have := g_i2w_not (α := α) 0
    simpa using this
  have h0 : (HOL.i2w 0 : HOL.word α) = 0#_ := by rw [g_i2w_eq]; simp
  rw [h, h0]
  simp

theorem ev_flip (i : Nat) {w : HOL.word α} (p : wordLang.prog) (t : wordSem.state α C F) :
    evaluate (.Seq (.Assign i (.Op .Xor [.Var i, .Const (-1)])) p, set_var i (.Word w) t) =
      evaluate (p, set_var i (.Word (~~~ w)) t) := by
  have h : word_exp (set_var i (.Word w) t) (.Op .Xor [.Var i, .Const (-1)]) = some (.Word (~~~ w)) := by
    simp only [word_exp, List.map_cons, List.map_nil, get_var, set_var, _root_.Aux.lookup_insert_same,
      the_words, word_op, List.foldr, Option.map_some, xor_ones]
  rw [eval_seq_none p (ev_assign h)]
  simp only [set_var, insert_same]

theorem ev_set {k : HOL.word (Fin 5)} {v : Nat} {w : word_loc α} {t : wordSem.state α C F}
    (h : sptree.lookup v t.locals = some w) :
    evaluate (.Set (.Temp k) (.Var v), t) = (none, set_store (.Temp k) w t) := by
  rw [evaluate]
  simp only [word_exp, get_var, h, reduceCtorEq, or_self, if_false]

theorem ev_set_look {k j : HOL.word (Fin 5)} {w : word_loc α} {t : wordSem.state α C F}
    (h : t.store.look (.Temp j) = some w) :
    evaluate (.Set (.Temp k) (.Lookup (.Temp j)), t) = (none, set_store (.Temp k) w t) := by
  rw [evaluate]
  have h' : word_exp t (.Lookup (.Temp j)) = some w := by rw [word_exp]; exact h
  simp only [h', reduceCtorEq, or_self, if_false]

theorem ev_seqtemp_iff (i r : Nat) (p : wordLang.prog) (t : wordSem.state α C F) :
    wordSem.evaluate (word_bignum.SeqTemp i r p, t) =
      if .Temp (HOL.n2w r) ∈ HOL.FDOM t.store then
        wordSem.evaluate (p, wordSem.set_var i (HOL.FAPPLY t.store (.Temp (HOL.n2w r))) t)
      else wordSem.evaluate (word_bignum.SeqTemp i r p, t) := by
  split
  · rename_i h; exact ev_temp i r p (g_fdom_look h)
  · rfl

theorem ev_seqtempimm_iff (i : Nat) (ri : asm.reg_imm) (p : wordLang.prog) (t : wordSem.state α C F) :
    wordSem.evaluate (word_bignum.SeqTempImm i ri p, t) =
      if ∀ r, ri = .Reg r → .Temp (HOL.n2w r) ∈ HOL.FDOM t.store then
        wordSem.evaluate (p, wordSem.set_var i
          (match ri with | .Imm w => .Word (HOL.i2w w) | .Reg r => HOL.FAPPLY t.store (.Temp (HOL.n2w r))) t)
      else wordSem.evaluate (word_bignum.SeqTempImm i ri p, t) := by
  split
  · rename_i h
    cases ri with
    | Reg r => exact ev_temp i r p (g_fdom_look (h r rfl))
    | Imm w => exact ev_const i w p t
  · rfl

theorem ev_seqtempnot_iff (i : Nat) (ri : asm.reg_imm) (p : wordLang.prog) (t : wordSem.state α C F) :
    wordSem.evaluate (word_bignum.SeqTempImmNot i ri p, t) =
      if ∀ r, ri = .Reg r → .Temp (HOL.n2w r) ∈ HOL.FDOM t.store ∧
          ∃ w, HOL.FAPPLY t.store (.Temp (HOL.n2w r)) = .Word w then
        wordSem.evaluate (p, wordSem.set_var i
          (match ri with
           | .Imm w => .Word (HOL.word_1comp (HOL.i2w w))
           | .Reg r => match HOL.FAPPLY t.store (.Temp (HOL.n2w r)) with
             | .Word w => .Word (HOL.word_1comp w)
             | .Loc _ _ => .Word (HOL.n2w 0)) t)
      else wordSem.evaluate (word_bignum.SeqTempImmNot i ri p, t) := by
  split
  · rename_i h
    cases ri with
    | Reg r =>
      obtain ⟨h1, w, h2⟩ := h r rfl
      show evaluate (SeqTemp i r _, t) = _
      rw [ev_temp i r _ (g_fdom_look h1), h2, ev_flip]
      dsimp only
      rw [h2]
    | Imm w =>
      show evaluate (.Seq (.Assign i (.Const (-w - 1))) p, t) = _
      rw [ev_const, g_i2w_not]
  · rfl

/-! the state relation under updates -/

variable {s : word_bignumProof.state α} {t t0 : wordSem.state α C F}
  {cs2 : β × List (word_bignum.mini × Nat × wordLang.prog)}
  {frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))}

theorem rel_look (h : state_rel s t cs2 t0 frame) {r : Nat} (hr : HOL.FDOM s.regs r) :
    t.store.look (.Temp (HOL.n2w r)) = some (.Word (HOL.FAPPLY s.regs r)) :=
  (h.2.2.1 r _ (g_fdom_look hr)).2

theorem ev_imm (h : state_rel s t cs2 t0 frame) {ri : asm.reg_imm} (hr : eval_ri_pre s ri) (i : Nat)
    (p : wordLang.prog) :
    evaluate (SeqTempImm i ri p, t) = evaluate (p, set_var i (.Word (eval_ri s ri)) t) := by
  cases ri with
  | Reg r => exact ev_temp i r p (rel_look h hr)
  | Imm w => exact ev_const i w p t

theorem ev_not (h : state_rel s t cs2 t0 frame) {ri : asm.reg_imm} (hr : eval_ri_pre s ri) (i : Nat)
    (p : wordLang.prog) :
    evaluate (SeqTempImmNot i ri p, t) = evaluate (p, set_var i (.Word (~~~ (eval_ri s ri))) t) := by
  cases ri with
  | Reg r =>
    show evaluate (SeqTemp i r _, t) = _
    rw [ev_temp i r _ (rel_look h hr), ev_flip]; rfl
  | Imm w =>
    show evaluate (.Seq (.Assign i (.Const (-w - 1))) p, t) = _
    rw [ev_const, g_i2w_not]; rfl

theorem exp_thm (h : state_rel s t cs2 t0 frame) (hd : misc.good_dimindex α) :
    ∀ x : wordLang.exp, eval_exp_pre s x → word_exp t (compile_exp x) = some (.Word (eval_exp s x))
  | .Const w, _ => by simp only [compile_exp, word_exp, eval_exp]
  | .Var v, hp => by simp only [compile_exp, word_exp, eval_exp]; exact rel_look h hp
  | .Op b [x, y], hp => by
    have h1 := exp_thm h hd x hp.1
    have h2 := exp_thm h hd y hp.2
    cases b <;> simp [compile_exp, word_exp, h1, h2, the_words, word_op, eval_exp] <;>
      (show _ &&& (_ &&& _) = _; rw [BitVec.neg_one_eq_allOnes, BitVec.and_allOnes])
  | .Shift sh x y, hp => by
    have h1 := exp_thm h hd x hp.1
    have h2 := exp_thm h hd y hp.2.1
    have h3 : ¬ (HOL.w2n (eval_exp s y) ≠ 0 ∧ HOL.w2n (eval_exp s y) ≥ HOL.dimindex α) := by
      have := hp.2.2
      rcases hd with hd | hd <;> omega
    cases sh <;> simp only [compile_exp, word_exp, h1, h2, word_sh, if_neg h3, eval_exp, Option.map_some]
  | .Op _ [], hp => hp.elim
  | .Op _ [_], hp => hp.elim
  | .Op _ (_ :: _ :: _ :: _), hp => hp.elim
  | .Lookup _, hp => hp.elim
  | .Load _, hp => hp.elim

theorem rel_set (h : state_rel s t cs2 t0 frame) {j : Nat} (hj : j < 25) (w : HOL.word α) :
    state_rel (reg_write j (some w) s) (set_store (.Temp (HOL.n2w j)) (.Word w) t) cs2 t0 frame := by
  have k : ∀ m, 25 ≤ m → m < 32 → HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) (.Word w) t).store (.Temp (HOL.n2w m)) =
      HOL.FLOOKUP t.store (.Temp (HOL.n2w m)) := by
    intro m h1 h2
    exact (_root_.Aux.look_FUPDATE _ _ _).trans (if_neg (g_temp_ne h2 (by omega) (by omega)))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  have k1 : HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) (.Word w) t).store TempIn1 = HOL.FLOOKUP t.store TempIn1 :=
    k 31 (by omega) (by omega)
  have k2 : HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) (.Word w) t).store TempIn2 = HOL.FLOOKUP t.store TempIn2 :=
    k 30 (by omega) (by omega)
  have k3 : HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) (.Word w) t).store TempOut = HOL.FLOOKUP t.store TempOut :=
    k 29 (by omega) (by omega)
  refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, k3.trans h19, ?_⟩
  · rw [k1, k2, k3]; exact h2
  · intro a v ha
    have ha' : (if a = j then some w else s.regs.look a) = some v := by
      rw [← ha]; exact ((_root_.Aux.look_FUPDATE _ _ _).trans (by congr)).symm
    show a < 25 ∧ (HOL.FUPDATE _ _).look _ = _
    rw [_root_.Aux.look_FUPDATE]
    by_cases e : a = j
    · subst e
      rw [if_pos rfl] at ha' ⊢
      cases ha'; exact ⟨hj, rfl⟩
    · rw [if_neg e] at ha'
      obtain ⟨h5, h6⟩ := h3 a v ha'
      rw [if_neg (g_temp_ne (by omega) (by omega) e)]
      exact ⟨h5, h6⟩
  · intro n hn
    exact ((_root_.Aux.look_FUPDATE _ _ _).trans (if_neg (hn _))).trans (h20 n hn)

theorem rel_scratch (h : state_rel s t cs2 t0 frame) {j : Nat} (hj : 25 ≤ j) (hj2 : j < 29) (w : word_loc α) :
    state_rel s (set_store (.Temp (HOL.n2w j)) w t) cs2 t0 frame := by
  have k : ∀ m, m ≠ j → m < 32 → HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) w t).store (.Temp (HOL.n2w m)) =
      HOL.FLOOKUP t.store (.Temp (HOL.n2w m)) := by
    intro m h1 h2
    exact (_root_.Aux.look_FUPDATE _ _ _).trans (if_neg (g_temp_ne h2 (by omega) h1))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  have k1 : HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) w t).store TempIn1 = HOL.FLOOKUP t.store TempIn1 :=
    k 31 (by omega) (by omega)
  have k2 : HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) w t).store TempIn2 = HOL.FLOOKUP t.store TempIn2 :=
    k 30 (by omega) (by omega)
  have k3 : HOL.FLOOKUP (set_store (.Temp (HOL.n2w j)) w t).store TempOut = HOL.FLOOKUP t.store TempOut :=
    k 29 (by omega) (by omega)
  refine ⟨h1, ?_, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, k3.trans h19, ?_⟩
  · rw [k1, k2, k3]; exact h2
  · intro a v ha
    have := h3 a v ha
    exact ⟨this.1, (k a (by omega) (by omega)).trans this.2⟩
  · intro n hn
    exact ((_root_.Aux.look_FUPDATE _ _ _).trans (if_neg (hn _))).trans (h20 n hn)

/-! saving and loading registers -/

theorem load_regs (p : wordLang.prog) : ∀ (ns : List Nat) (vs : List (HOL.word α)) (t : wordSem.state α C F),
    ns.Nodup → HOL.LIST_REL (fun n v => t.store.look (.Temp (HOL.n2w n)) = some (.Word v)) ns vs →
    evaluate (LoadRegs ns p, t) =
      evaluate (p, {t with locals := (list_update (ns.map (fun n => n + 2)) (vs.map (fun w => .Word w)) t.locals)})
  | [], [], _, _, _ => rfl
  | n :: ns, v :: vs, t, hn, hr => by
    have hn' := List.nodup_cons.1 hn
    have h1 : evaluate (.Get (n + 2) (.Temp (HOL.n2w n)), t) = (none, set_var (n + 2) (.Word v) t) := by
      rw [evaluate]
      have : get_store (.Temp (HOL.n2w n)) t = some (.Word v) := hr.1
      rw [this]
    show evaluate (.Seq _ (LoadRegs ns p), t) = _
    rw [eval_seq_none _ h1, load_regs p ns vs (set_var (n + 2) (.Word v) t) hn'.2 hr.2]
    have h2 : ∀ (ks : List Nat) (ws : List (word_loc α)) (l : HOL.num_map (word_loc α)) k w, k ∉ ks →
        list_update ks ws (sptree.insert k w l) = sptree.insert k w (list_update ks ws l) := by
      intro ks
      induction ks with
      | nil => intros; rfl
      | cons a ks ih =>
        intro ws l k w hk
        have e1 : a ≠ k := fun e => hk (by simp [e])
        have e2 : k ∉ ks := fun e => hk (by simp [e])
        cases ws <;> simp only [list_update] <;> rw [ih _ _ _ _ e2, _root_.Aux.insert_comm _ _ _ _ _ e1]
    simp only [set_var, List.map_cons, list_update]
    rw [h2 _ _ _ _ _ (by
      intro h; obtain ⟨m, hm, e⟩ := List.mem_map.1 h
      exact hn'.1 (by rw [← show m = n by omega]; exact hm))]
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

theorem save_regs : ∀ (ns : List Nat) (vs : List (HOL.word α)) (t : wordSem.state α C F),
    ns.Nodup → (∀ n ∈ ns, n < 25) → HOL.LIST_REL (fun n v => sptree.lookup (n + 2) t.locals = some (.Word v)) ns vs →
    evaluate (SaveRegs ns, t) = (none, {t with store := list_store ns (vs.map wordSem.word_loc.Word) t.store})
  | [], [], _, _, _, _ => by rw [SaveRegs, evaluate]; rfl
  | n :: ns, v :: vs, t, hn, hl, hr => by
    have hn' := List.nodup_cons.1 hn
    show evaluate (.Seq _ (SaveRegs ns), t) = _
    rw [eval_seq_none _ (ev_set hr.1), save_regs ns vs (set_store (.Temp (HOL.n2w n)) (.Word v) t) hn'.2 (fun m hm => hl m (by simp [hm])) hr.2]
    simp only [set_store, List.map_cons, list_store]
    rw [g_store_update ns _ _ _ _ hn'.1 (hl n (by simp)) (fun m hm => hl m (by simp [hm]))]
    rfl
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim

theorem rel_save (regs : HOL.fmap Nat (HOL.word α)) : ∀ (ns : List Nat) (vs : List (HOL.word α))
    (s : word_bignumProof.state α) (t : wordSem.state α C F) (s3 : word_bignumProof.state α),
    ns.Nodup → (∀ n ∈ ns, n < 25) → HOL.LIST_REL (fun n v => regs.look n = some v) ns vs →
    state_rel s t cs2 t0 frame → copy_vars ns regs s = some s3 →
    state_rel s3 {t with store := list_store ns (vs.map wordSem.word_loc.Word) t.store} cs2 t0 frame
  | [], [], _, _, _, _, _, _, h, hc => by cases hc; exact h
  | n :: ns, v :: vs, s, t, s3, hn, hl, hr, h, hc => by
    have hn' := List.nodup_cons.1 hn
    have h1 := rel_set h (hl n (by simp)) v
    have hc' : copy_vars ns regs (reg_write n (some v) s) = some s3 := by
      have e : HOL.FLOOKUP regs n = some v := hr.1
      rw [copy_vars, e] at hc; exact hc
    have h2 := rel_save regs ns vs _ _ s3 hn'.2 (fun m hm => hl m (by simp [hm])) hr.2 h1 hc'
    simp only [set_store] at h2
    rw [g_store_update ns _ _ _ _ hn'.1 (hl n (by simp)) (fun m hm => hl m (by simp [hm]))] at h2
    exact h2
  | [], _ :: _, _, _, _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, h, _, _ => h.elim

end

end Aux.M12PartD
namespace word_bignumProof
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc
/- HOL4: !prog bits n l i cs p1 l1 i1 cs1. compile bits n l i cs prog = (p1,l1,i1,cs1) ==> code_subset cs cs1 /\ i <= i1 -/
theorem compile_IMP_code_subset (prog : word_bignum.mini) (bits n l i : Nat)
    (cs : Nat × List (word_bignum.mini × Nat × wordLang.prog))
    (p1 : wordLang.prog) (l1 i1 : Nat)
    (cs1 : Nat × List (word_bignum.mini × Nat × wordLang.prog)) :
    word_bignum.compile bits n l i cs prog = (p1, l1, i1, cs1) → code_subset cs cs1 ∧ i ≤ i1 := by
  intro h
  have := Aux.M12PartD.k_mono prog bits n l i cs
  rw [h] at this
  exact this
/- HOL4: state_rel s1 t1 cs2 t0 frame /\ has_compiled p cs = INL x /\ code_subset cs cs2 ==> ?cs0 p1 l1 i1 cs' cs1. compile (dimindex(:'a)) x 2 1 cs' p = (p1,l1,i1,cs1) /\ code_subset cs1 cs2 /\ (?md. lookup x t1.code = SOME (1,Seq p1 (Return 0 [0]),md)) -/
theorem has_compiled_lemma {α C F β : Type} (s1 : state α) (t1 t0 : wordSem.state α C F)
    (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog))
    (cs : Nat × List (word_bignum.mini × Nat × wordLang.prog)) (p : word_bignum.mini)
    (x : Nat) (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) :
    (state_rel s1 t1 cs2 t0 frame ∧ word_bignum.has_compiled p cs = Sum.inl x ∧
      code_subset cs cs2) →
    ∃ cs0 : Nat × List (word_bignum.mini × Nat × wordLang.prog),
      ∃ p1 l1 i1 cs' cs1,
        word_bignum.compile (HOL.dimindex α) x 2 1 cs' p = (p1, l1, i1, cs1) ∧
        code_subset cs1 cs2 ∧
        ∃ md, sptree.lookup x t1.code = some (1, wordLang.prog.Seq p1 (wordLang.prog.Return 0 [0]), md) := by
  rintro ⟨h1, h2, h3⟩
  unfold word_bignum.has_compiled at h2
  split at h2
  · cases h2
  · rename_i index c hl
    cases h2
    obtain ⟨cs1, l2, i2, cs3, e1, e2, e3⟩ := h1.2.2.2.1 p _ _ (h3 _ _ hl)
    exact ⟨cs1, _, _, _, _, _, e1, e3, e2⟩
/- HOL4: state_rel s1 t1 cs2 t0 frame /\ r IN FDOM s1.regs ==> Temp (n2w r) IN FDOM t1.store /\ t1.store ' (Temp (n2w r)) = Word (s1.regs ' r) -/
theorem state_rel_IN_FDOM {α C F β : Type} (s1 : state α) (t1 t0 : wordSem.state α C F)
    (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog))
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) (r : Nat) :
    (state_rel s1 t1 cs2 t0 frame ∧ r ∈ HOL.FDOM s1.regs) →
    .Temp (HOL.n2w r) ∈ HOL.FDOM t1.store ∧
      HOL.FAPPLY t1.store (.Temp (HOL.n2w r)) = .Word (HOL.FAPPLY s1.regs r) := by
  rintro ⟨h1, h2⟩
  have h3 := Aux.M12PartD.rel_look h1 h2
  exact ⟨(Aux.FDOM_iff _ _).2 ⟨_, h3⟩, Aux.FAPPLY_of_look _ _ _ h3⟩
/- HOL4: state_rel s1 t1 cs2 t0 frame /\ eval_exp_pre s1 x /\ good_dimindex (:α) ==> word_exp t1 (compile_exp x) = SOME (Word (eval_exp s1 x)) -/
theorem compile_exp_thm {α C F β : Type} (s1 : state α) (t1 t0 : wordSem.state α C F)
    (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog))
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) (x : wordLang.exp) :
    (state_rel s1 t1 cs2 t0 frame ∧ eval_exp_pre s1 x ∧ misc.good_dimindex α) →
    wordSem.word_exp t1 (word_bignum.compile_exp x) = some (.Word (eval_exp s1 x)) := by
  rintro ⟨h1, h2, h3⟩
  exact Aux.M12PartD.exp_thm h1 h3 x h2
/- HOL4: evaluate (SeqTemp i r p,t) = if Temp (n2w r) IN FDOM t.store then evaluate (p,set_var i (t.store ' (Temp (n2w r))) t) else evaluate (SeqTemp i r p,t) -/
theorem evaluate_SeqTemp {α C F : Type} (i r : Nat) (p : wordLang.prog) (t : wordSem.state α C F) :
    wordSem.evaluate (word_bignum.SeqTemp i r p, t) =
      if .Temp (HOL.n2w r) ∈ HOL.FDOM t.store then
        wordSem.evaluate (p, wordSem.set_var i (HOL.FAPPLY t.store (.Temp (HOL.n2w r))) t)
      else wordSem.evaluate (word_bignum.SeqTemp i r p, t) := by
  exact Aux.M12PartD.ev_seqtemp_iff i r p t
/- HOL4: evaluate (SeqTempImm i ri p,t) = if !r. ri = Reg r ==> Temp (n2w r) IN FDOM t.store then evaluate (p,set_var i (case ri of Imm w => Word (i2w w) | Reg r => t.store ' (Temp (n2w r))) t) else evaluate (SeqTempImm i ri p,t) -/
theorem evaluate_SeqTempImm {α C F : Type} (i : Nat) (ri : asm.reg_imm) (p : wordLang.prog)
    (t : wordSem.state α C F) :
    wordSem.evaluate (word_bignum.SeqTempImm i ri p, t) =
      if ∀ r, ri = .Reg r → .Temp (HOL.n2w r) ∈ HOL.FDOM t.store then
        wordSem.evaluate (p, wordSem.set_var i
          (match ri with | .Imm w => .Word (HOL.i2w w) | .Reg r => HOL.FAPPLY t.store (.Temp (HOL.n2w r))) t)
      else wordSem.evaluate (word_bignum.SeqTempImm i ri p, t) := by
  exact Aux.M12PartD.ev_seqtempimm_iff i ri p t
/- HOL4: i2w (-i - 1) = ~(i2w i:'a word) -/
theorem i2w_not {α : Type} (i : Int) :
    HOL.i2w (-i - 1) = HOL.word_1comp (HOL.i2w i : HOL.word α) := by
  exact Aux.M12PartD.g_i2w_not i
/- HOL4: evaluate (SeqTempImmNot i ri p,t) = if !r. ri = Reg r ==> Temp (n2w r) IN FDOM t.store /\ ?w. t.store ' (Temp (n2w r)) = Word w then evaluate (p,set_var i (case ri of Imm w => Word (~(i2w w)) | Reg r => case t.store ' (Temp (n2w r)) of Word w => Word (~w)) t) else evaluate (SeqTempImmNot i ri p,t) -/
theorem evaluate_SeqTempImmNot {α C F : Type} (i : Nat) (ri : asm.reg_imm) (p : wordLang.prog)
    (t : wordSem.state α C F) :
    wordSem.evaluate (word_bignum.SeqTempImmNot i ri p, t) =
      if ∀ r, ri = .Reg r → .Temp (HOL.n2w r) ∈ HOL.FDOM t.store ∧
          ∃ w, HOL.FAPPLY t.store (.Temp (HOL.n2w r)) = .Word w then
        wordSem.evaluate (p, wordSem.set_var i
          (match ri with
           | .Imm w => .Word (HOL.word_1comp (HOL.i2w w))
           | .Reg r => match HOL.FAPPLY t.store (.Temp (HOL.n2w r)) with
             | .Word w => .Word (HOL.word_1comp w)
             | .Loc _ _ => .Word (HOL.n2w 0)) t)
      else wordSem.evaluate (word_bignum.SeqTempImmNot i ri p, t) := by
  exact Aux.M12PartD.ev_seqtempnot_iff i ri p t
/- HOL4: !xs n. n < LENGTH xs ==> ?ys z zs. xs = ys ++ z::zs /\ LENGTH ys = n -/
theorem LESS_LENGTH_IMP_APPEND {α : Type} (xs : List α) (n : Nat) :
    n < xs.length → ∃ ys z zs, xs = ys ++ z :: zs ∧ ys.length = n := by
  induction xs generalizing n with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    cases n with
    | zero => exact ⟨[], x, xs, by simp, by simp⟩
    | succ n =>
      have hn : n < xs.length := by simpa using h
      obtain ⟨ys,z,zs,hxs,hys⟩ := ih n hn
      refine ⟨x :: ys, z, zs, ?_, ?_⟩
      · simp [hxs, List.cons_append]
      · simp [hys]
/- HOL4: ∀xs ys a. word_list a (xs ++ ys) = word_list a xs * word_list (a + n2w (LENGTH xs) * bytes_in_word) ys -/
theorem word_list_APPEND {α β : Type} (xs ys : List β) (a : HOL.word α) :
    misc.word_list a (xs ++ ys) = set_sep.STAR (misc.word_list a xs)
      (misc.word_list (a + HOL.n2w (LENGTH xs) * HOL.bytes_in_word) ys) := by
  exact Aux.M12PartD.g_word_list_append xs ys a
/- HOL4: good_dimindex (:α) ⇒ (w << (shift (dimindex (:α)) MOD dimword (:α)) = w * bytes_in_word:α word) -/
theorem shift_eq_bytes_in_word {α : Type} (w : HOL.word α) :
    misc.good_dimindex α → HOL.word_lsl w (backend_common.word_shift (HOL.dimindex α) % HOL.dimword α) =
      w * HOL.bytes_in_word := by
  exact Aux.M12PartD.g_shift_bytes w
/- HOL4: b2w b = if b then 1w else 0w -/
theorem b2w_if {α : Type} (b : Prop) : b2w (α := α) b = if b then (1 : HOL.word α) else 0 := by
  by_cases h : b <;> simp [HOL.b2w, h, HOL.n2w, HOL.dimword, HOL.dimindex]
/- HOL4: b2n b = if ~b then 0 else 1 -/
theorem b2n_if (b : Prop) : multiword.b2n b = if ¬ b then 0 else 1 := by
  by_cases h : b <;> simp [multiword.b2n, h]
/- HOL4: !xs ys t. LENGTH xs = LENGTH ys ==> list_update xs ys t = alist_insert xs ys t -/
theorem list_update_alist_insert {α : Type} [Nonempty α] (xs : List Nat) (ys : List α)
    (t : HOL.num_map α) :
    xs.length = ys.length → list_update xs ys t = sptree.alist_insert xs ys t := by
  exact Aux.M12PartD.g_update_alist xs ys t
/- HOL4: !save_regs vals t1. state_rel s1 t1 cs2 t0 frame /\ EVERY (\n. n < max_var_name) save_regs /\ ALL_DISTINCT save_regs /\ EVERY2 (\n v. FLOOKUP s1.regs n = SOME v) save_regs vals ==> evaluate (LoadRegs save_regs p,t1) = evaluate (p,t1 with locals := list_update (MAP (\n. n+2) save_regs) (MAP Word vals) t1.locals) -/
theorem evaluate_LoadRegs {α C F β : Type} (s1 : state α) (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog))
    (t0 t1 : wordSem.state α C F) (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α)))
    (save_regs : List Nat) (vals : List (HOL.word α)) (p : wordLang.prog) :
    (state_rel s1 t1 cs2 t0 frame ∧ HOL.EVERY (fun n => n < max_var_name) save_regs ∧
      HOL.ALL_DISTINCT save_regs ∧
      HOL.EVERY2 (fun n v => HOL.FLOOKUP s1.regs n = some v) save_regs vals) →
    wordSem.evaluate (word_bignum.LoadRegs save_regs p, t1) =
      wordSem.evaluate (p, {t1 with locals := (list_update (save_regs.map (fun n => n + 2)) (vals.map (fun w => .Word w)) t1.locals)}) := by
  rintro ⟨h1, _, h3, h4⟩
  refine Aux.M12PartD.load_regs p save_regs vals t1 ((Aux.ALL_DISTINCT_iff _).1 h3) ?_
  obtain ⟨hl, h5⟩ := (Aux.LIST_REL_iff _ _ _).1 h4
  exact (Aux.LIST_REL_iff _ _ _).2 ⟨hl, fun i hi => (h1.2.2.1 _ _ (h5 i hi)).2⟩
/- HOL4: !xs ys x t. x IN domain (list_update xs ys t) <=> MEM x xs \/ x IN domain t -/
theorem domain_list_update {α : Type} [Nonempty α] (xs : List Nat) (ys : List α)
    (x : Nat) (t : HOL.num_map α) :
    x ∈ sptree.domain (list_update xs ys t) ↔ x ∈ xs ∨ x ∈ sptree.domain t := by
  exact Aux.M12PartD.g_domain_update xs ys x t
/- HOL4: !save_regs st ys. ~MEM h save_regs /\ h < max_var_name /\ EVERY (\n. n < max_var_name) save_regs ==> list_store save_regs ys (st |+ (Temp (n2w h),Word v)) = list_store save_regs ys st |+ (Temp (n2w h),Word v) -/
theorem list_store_FUPDATE {α : Type} [Nonempty α] (save_regs : List Nat)
    (st : HOL.fmap stackLang.store_name (wordSem.word_loc α))
    (ys : List (wordSem.word_loc α)) (h : Nat) (v : HOL.word α) :
    (h ∉ save_regs ∧ h < max_var_name ∧ HOL.EVERY (fun n => n < max_var_name) save_regs) →
    list_store save_regs ys (HOL.FUPDATE st (.Temp (HOL.n2w h), .Word v)) =
      HOL.FUPDATE (list_store save_regs ys st) (.Temp (HOL.n2w h), .Word v) := by
  exact fun ⟨h1, h2, h3⟩ => Aux.M12PartD.g_store_update save_regs st ys h _ h1 h2 ((Aux.EVERY_iff _ _).1 h3)
/- HOL4: !save_regs t7 vals. LIST_REL (\n v. lookup (n+2) t7.locals = SOME (Word v)) save_regs vals /\ ALL_DISTINCT save_regs /\ EVERY (\n. n < max_var_name) save_regs ==> evaluate (SaveRegs save_regs,t7) = (NONE,t7 with store := list_store save_regs (MAP Word vals) t7.store) -/
theorem evaluate_SaveRegs {α C F : Type} (save_regs : List Nat) (t7 : wordSem.state α C F)
    (vals : List (HOL.word α)) :
    (HOL.LIST_REL (fun n v => sptree.lookup (n + 2) t7.locals = some (.Word v)) save_regs vals ∧
      HOL.ALL_DISTINCT save_regs ∧ HOL.EVERY (fun n => n < max_var_name) save_regs) →
    wordSem.evaluate (word_bignum.SaveRegs save_regs, t7) =
      (none, {t7 with store := list_store save_regs (vals.map wordSem.word_loc.Word) t7.store}) := by
  rintro ⟨h1, h2, h3⟩
  exact Aux.M12PartD.save_regs save_regs vals t7 ((Aux.ALL_DISTINCT_iff _).1 h2) ((Aux.EVERY_iff _ _).1 h3) h1
/- HOL4: !save_regs vals st. EVERY (\n. n < max_var_name) save_regs ==> FLOOKUP (list_store save_regs vals st) TempIn1 = FLOOKUP st TempIn1 /\ FLOOKUP (list_store save_regs vals st) TempIn2 = FLOOKUP st TempIn2 /\ FLOOKUP (list_store save_regs vals st) TempOut = FLOOKUP st TempOut /\ !n. (!r. n <> Temp r) ==> FLOOKUP (list_store save_regs vals st) n = FLOOKUP st n -/
theorem FLOOKUP_list_store_ignore {α : Type} [Nonempty α] (save_regs : List Nat)
    (vals : List α) (st : HOL.fmap stackLang.store_name α) :
    HOL.EVERY (fun n => n < max_var_name) save_regs →
    HOL.FLOOKUP (list_store save_regs vals st) word_bignum.TempIn1 = HOL.FLOOKUP st word_bignum.TempIn1 ∧
    HOL.FLOOKUP (list_store save_regs vals st) word_bignum.TempIn2 = HOL.FLOOKUP st word_bignum.TempIn2 ∧
    HOL.FLOOKUP (list_store save_regs vals st) word_bignum.TempOut = HOL.FLOOKUP st word_bignum.TempOut ∧
    ∀ n, (∀ r, n ≠ .Temp r) →
      HOL.FLOOKUP (list_store save_regs vals st) n = HOL.FLOOKUP st n := by
  exact fun h => Aux.M12PartD.g_store_ignore save_regs vals st ((Aux.EVERY_iff _ _).1 h)
/- HOL4: !save_regs s2 s3. copy_vars save_regs s1.regs s2 = SOME s3 ==> s3.clock = s2.clock /\ s3.arrays = s2.arrays -/
theorem copy_vars_const {α : Type} (save_regs : List Nat) (s1 s2 s3 : state α) :
    copy_vars save_regs s1.regs s2 = some s3 → s3.clock = s2.clock ∧ s3.arrays = s2.arrays := by
  induction save_regs generalizing s2 s3 with
  | nil => intro h; simp [copy_vars] at h; cases h; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    intro h
    simp [copy_vars] at h
    split at h <;> try contradiction
    next x hx => exact ih (s2 := reg_write n (some x) s2) (s3 := s3) h
/- HOL4: !save_regs ws. lookup 0 (list_update (MAP (\n. n + 2) save_regs) ws l) = lookup 0 l -/
theorem lookup_list_update_ADD_2 {α : Type} [Nonempty α] (save_regs : List Nat)
    (ws : List α) (l : HOL.num_map α) :
    sptree.lookup 0 (list_update (save_regs.map (fun n => n + 2)) ws l) = sptree.lookup 0 l := by
  exact Aux.M12PartD.g_lookup_update _ _ _ _ (by simp)
/- HOL4: !save_regs regs s2 s3. copy_vars save_regs regs s2 = SOME s3 /\ ~MEM a save_regs /\ a < max_var_name /\ EVERY (\n. n < max_var_name) save_regs ==> s3.regs ' a = s2.regs ' a -/
theorem copy_vars_ignore {α : Type} (save_regs : List Nat)
    (regs : HOL.fmap Nat (HOL.word α)) (s2 s3 : state α) (a : Nat) :
    (copy_vars save_regs regs s2 = some s3 ∧ a ∉ save_regs ∧ a < max_var_name ∧
      HOL.EVERY (fun n => n < max_var_name) save_regs) →
    HOL.FAPPLY s3.regs a = HOL.FAPPLY s2.regs a := by
  intro h
  unfold HOL.FAPPLY
  rw [Aux.M12PartD.g_copy_ignore save_regs regs s2 s3 a h.1 h.2.1]
/- HOL4: !save_regs s2 s3. copy_vars save_regs s1.regs s2 = SOME s3 ==> ?vals. EVERY2 (\n v. FLOOKUP s1.regs n = SOME v) save_regs vals -/
theorem copy_vars_IMP {α : Type} (save_regs : List Nat) (s1 s2 s3 : state α) :
    copy_vars save_regs s1.regs s2 = some s3 →
      ∃ vals : List (HOL.word α),
        HOL.EVERY2 (fun n v => HOL.FLOOKUP s1.regs n = some v) save_regs vals := by
  induction save_regs generalizing s2 s3 with
  | nil => intro h; exact ⟨[], by simp [HOL.EVERY2, HOL.LIST_REL]⟩
  | cons n ns ih =>
    intro h
    simp [copy_vars] at h
    split at h <;> try contradiction
    next x hx =>
      obtain ⟨vals, hvals⟩ := ih (s2 := reg_write n (some x) s2) (s3 := s3) h
      exact ⟨x :: vals, by simp [HOL.EVERY2, HOL.LIST_REL, hx, hvals]⟩
/- HOL4: !xs ys. (!x y. MEM x xs /\ MEM y ys ==> P x y ==> Q x y) ==> LIST_REL P xs ys ==> LIST_REL Q xs ys -/
theorem LIST_REL_lemma {α β : Type} (xs : List α) (ys : List β) (P Q : α → β → Prop) :
    (∀ x y, x ∈ xs → y ∈ ys → P x y → Q x y) →
    HOL.LIST_REL P xs ys → HOL.LIST_REL Q xs ys := by
  intro h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [HOL.LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [HOL.LIST_REL]
    | cons y ys =>
      intro hr
      rcases hr with ⟨hxy, htail⟩
      refine ⟨h x y (by simp) (by simp) hxy, ?_⟩
      apply ih
      · intro a b ha hb hp
        exact h a b (by simp [ha]) (by simp [hb]) hp
      · exact htail
end word_bignumProof
namespace Aux.M12PartD
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc word_bignumProof

/-! one memory cell -/

theorem star_one_read {γ δ : Type} {x : γ} {v : δ} {R : HOL.set (HOL.set (γ × δ))} {m : γ → δ} {d : HOL.set γ}
    (h : set_sep.STAR (set_sep.one (x,v)) R (set_sep.fun2set (m,d))) : d x ∧ m x = v := by
  obtain ⟨u, w, ⟨h1, _⟩, hu, _⟩ := h
  have hu' : u = HOL.INSERT (x,v) HOL.EMPTY := hu
  have h2 : set_sep.fun2set (m,d) (x,v) := by
    rw [← h1]; left; show u (x,v); rw [hu']; exact Or.inl rfl
  obtain ⟨a, h3, h4⟩ := h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨h5, h6⟩ := h3
  subst h5
  exact ⟨h4, h6.symm⟩

theorem star_one_write {γ δ : Type} {x : γ} {v : δ} (v' : δ) {R : HOL.set (HOL.set (γ × δ))} {m : γ → δ}
    {d : HOL.set γ} (h : set_sep.STAR (set_sep.one (x,v)) R (set_sep.fun2set (m,d))) :
    set_sep.STAR (set_sep.one (x,v')) R (set_sep.fun2set (HOL.UPDATE x v' m,d)) := by
  obtain ⟨hd, hm⟩ := star_one_read h
  obtain ⟨u, w, ⟨h1, h2⟩, hu, hw⟩ := h
  have hu' : u = HOL.INSERT (x,v) HOL.EMPTY := hu
  subst hu'
  simp only at h1 h2
  have k1 : ∀ e, w e → set_sep.fun2set (m,d) e := fun e he => by rw [← h1]; exact Or.inr he
  have k2 : ¬ w (x,v) := fun he => by
    have : HOL.INTER (HOL.INSERT (x,v) HOL.EMPTY) w (x,v) := ⟨Or.inl rfl, he⟩
    rw [h2] at this; exact this
  have k3 : ∀ y, ¬ w (x,y) := fun y he => by
    obtain ⟨a, e1, e2⟩ := k1 _ he
    simp only [Prod.mk.injEq] at e1
    obtain ⟨e3, e4⟩ := e1
    subst e3
    rw [hm] at e4; subst e4
    exact k2 he
  refine ⟨HOL.INSERT (x,v') HOL.EMPTY, w, ⟨?_, ?_⟩, rfl, hw⟩
  · funext e
    apply propext
    constructor
    · rintro (he | he)
      · rcases he with he | he
        · exact ⟨x, by rw [he]; simp [HOL.UPDATE], hd⟩
        · exact he.elim
      · obtain ⟨a, e1, e2⟩ := k1 _ he
        refine ⟨a, ?_, e2⟩
        have : x ≠ a := fun e3 => k3 (m a) (by subst e3; rw [← e1]; exact he)
        rw [e1]; simp [HOL.UPDATE, this]
    · rintro ⟨a, e1, e2⟩
      by_cases e3 : x = a
      · subst e3
        left; left; rw [e1]; simp [HOL.UPDATE]
      · right
        have e4 : e = (a, m a) := by rw [e1]; simp [HOL.UPDATE, e3]
        have : HOL.UNION (HOL.INSERT (x,v) HOL.EMPTY) w e := by
          show HOL.UNION _ _ _; rw [h1]; exact ⟨a, e4, e2⟩
        rcases this with (h5 | h5) | h5
        · rw [e4] at h5; simp only [Prod.mk.injEq] at h5; exact absurd h5.1.symm e3
        · exact h5.elim
        · exact h5
  · funext e
    apply propext
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨h3 | h3, h4⟩
    · rw [h3] at h4; exact k3 _ h4
    · exact h3

theorem wl_split {α δ : Type} (xs : List δ) (n : Nat) (h : n < xs.length) (a : HOL.word α) :
    ∃ R, ∀ v, misc.word_list a (xs.set n v) =
      set_sep.STAR (set_sep.one (a + HOL.n2w n * HOL.bytes_in_word, v)) R := by
  obtain ⟨ys, z, zs, rfl, rfl⟩ := LESS_LENGTH_IMP_APPEND xs n h
  refine ⟨set_sep.STAR (misc.word_list a ys)
    (misc.word_list (a + HOL.n2w ys.length * HOL.bytes_in_word + HOL.bytes_in_word) zs), fun v => ?_⟩
  have : (ys ++ z :: zs).set ys.length v = ys ++ v :: zs := by simp
  rw [this, g_word_list_append]
  show set_sep.STAR _ (set_sep.STAR _ _) = _
  rw [← g_star_assoc, g_star_comm (misc.word_list a ys), g_star_assoc]

theorem wl_read {α δ : Type} {xs : List δ} {n : Nat} (h : n < xs.length) {a : HOL.word α}
    {R : HOL.set (HOL.set (HOL.word α × δ))} {m : HOL.word α → δ} {d : HOL.set (HOL.word α)}
    (hs : set_sep.STAR (misc.word_list a xs) R (set_sep.fun2set (m,d))) :
    d (a + HOL.n2w n * HOL.bytes_in_word) ∧ m (a + HOL.n2w n * HOL.bytes_in_word) = xs[n] := by
  obtain ⟨R', hR⟩ := wl_split xs n h a
  have h1 := hR xs[n]
  rw [List.set_getElem_self] at h1
  rw [h1, g_star_assoc] at hs
  exact star_one_read hs

theorem wl_write {α δ : Type} {xs : List δ} {n : Nat} (h : n < xs.length) (v : δ) {a : HOL.word α}
    {R : HOL.set (HOL.set (HOL.word α × δ))} {m : HOL.word α → δ} {d : HOL.set (HOL.word α)}
    (hs : set_sep.STAR (misc.word_list a xs) R (set_sep.fun2set (m,d))) :
    set_sep.STAR (misc.word_list a (xs.set n v)) R
      (set_sep.fun2set (HOL.UPDATE (a + HOL.n2w n * HOL.bytes_in_word) v m,d)) := by
  obtain ⟨R', hR⟩ := wl_split xs n h a
  have h1 := hR xs[n]
  rw [List.set_getElem_self] at h1
  rw [h1, g_star_assoc] at hs
  rw [hR v, g_star_assoc]
  exact star_one_write v hs

theorem star_mid {δ : Type} (p q r : HOL.set (HOL.set δ)) :
    set_sep.STAR (set_sep.STAR p q) r = set_sep.STAR q (set_sep.STAR p r) := by
  rw [g_star_comm p q, g_star_assoc]

section
variable {α C F β : Type}
variable {s : word_bignumProof.state α} {t t0 : wordSem.state α C F}
  {cs2 : β × List (word_bignum.mini × Nat × wordLang.prog)}
  {frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))}

/-- what an instruction leaves alone -/
def St (t t' : wordSem.state α C F) : Prop :=
  t'.stack = t.stack ∧ sptree.lookup 0 t'.locals = sptree.lookup 0 t.locals ∧ t'.code = t.code

theorem St_set {i : Nat} (hi : 0 < i) (v : word_loc α) : St t (set_var i v t) :=
  ⟨rfl, _root_.Aux.lookup_insert_ne _ _ _ _ (by omega), rfl⟩

theorem St_trans {t t' t'' : wordSem.state α C F} (h : St t t') (h' : St t' t'') : St t t'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

/-- the instruction `p` runs without result and ends in a state for `s'` -/
def Runs (p : wordLang.prog) (t : wordSem.state α C F) (s' : word_bignumProof.state α)
    (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog)) (t0 : wordSem.state α C F)
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) : Prop :=
  ∃ t', evaluate (p,t) = (none,t') ∧ state_rel s' t' cs2 t0 frame ∧ St t t'

theorem runs_step {p q : wordLang.prog} {t t' : wordSem.state α C F} {s' : word_bignumProof.state α}
    (h : evaluate (p,t) = evaluate (q,t')) (h1 : St t t') (h2 : Runs q t' s' cs2 t0 frame) :
    Runs p t s' cs2 t0 frame := by
  obtain ⟨t'', e, h3, h4⟩ := h2
  exact ⟨t'', h.trans e, h3, St_trans h1 h4⟩

theorem two_sets (h : state_rel s t cs2 t0 frame) {j1 j2 n1 n2 : Nat} (h1 : j1 < 25) (h2 : j2 < 25)
    {w1 w2 : HOL.word α}
    (l1 : sptree.lookup n1 t.locals = some (.Word w1)) (l2 : sptree.lookup n2 t.locals = some (.Word w2)) :
    Runs (.Seq (.Set (.Temp (HOL.n2w j1)) (.Var n1)) (.Set (.Temp (HOL.n2w j2)) (.Var n2))) t
      (reg_write j2 (some w2) (reg_write j1 (some w1) s)) cs2 t0 frame := by
  refine ⟨set_store (.Temp (HOL.n2w j2)) (.Word w2) (set_store (.Temp (HOL.n2w j1)) (.Word w1) t), ?_, ?_, rfl, rfl, rfl⟩
  · rw [eval_seq_none _ (ev_set l1)]
    exact ev_set l2
  · exact rel_set (rel_set h h1 w1) h2 w2

theorem reg_comm {n1 n2 : Nat} (h : n1 ≠ n2) (a b : HOL.word α) (s : word_bignumProof.state α) :
    reg_write n1 (some a) (reg_write n2 (some b) s) = reg_write n2 (some b) (reg_write n1 (some a) s) := by
  unfold reg_write
  simp only [word_bignumProof.state.mk.injEq, and_true]
  apply _root_.Aux.fmap_ext
  intro k
  simp only [_root_.Aux.look_FUPDATE]
  by_cases e1 : k = n1
  · subst e1; simp [h]
  · simp [e1]

/-! the instructions -/

theorem i_assign (h : state_rel s t cs2 t0 frame) (hd : misc.good_dimindex α) {i j : Nat} (hi : 0 < i) (hj : j < 25)
    {x : wordLang.exp} (hx : eval_exp_pre s x) :
    Runs (.Seq (.Assign i (compile_exp x)) (.Set (.Temp (HOL.n2w j)) (.Var i))) t
      (reg_write j (some (eval_exp s x)) s) cs2 t0 frame := by
  refine runs_step (eval_seq_none _ (ev_assign (exp_thm h hd x hx))) (St_set hi _) ?_
  refine ⟨_, ev_set (_root_.Aux.lookup_insert_same _ _ _), rel_set (t := set_var i _ t) h hj _, rfl, rfl, rfl⟩

theorem add_carry (a b c : HOL.word α) : word_add_carry a b c = HOL.single_add_word a b c := by
  unfold word_add_carry HOL.single_add_word HOL.single_add HOL.b2w
  by_cases h : c = HOL.n2w 0
  · by_cases h2 : HOL.dimword α ≤ HOL.w2n a + HOL.w2n b + 0
    · simp only [h, h2, ne_eq, not_true, if_true, if_false, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_toNat_eq; simp
    · simp only [h, h2, ne_eq, not_true, if_true, if_false, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_toNat_eq; simp
  · by_cases h2 : HOL.dimword α ≤ HOL.w2n a + HOL.w2n b + 1
    · simp only [h, h2, ne_eq, not_false_eq_true, if_true, if_false, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_toNat_eq; simp
    · simp only [h, h2, ne_eq, not_false_eq_true, if_true, if_false, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_toNat_eq; simp

theorem ev_carry {i1 i2 i3 i4 : Nat} {a b c : HOL.word α}
    (h2 : sptree.lookup i2 t.locals = some (.Word a)) (h3 : sptree.lookup i3 t.locals = some (.Word b))
    (h4 : sptree.lookup i4 t.locals = some (.Word c)) :
    evaluate (.Inst (.Arith (.AddCarry i1 i2 i3 i4)), t) =
      (none, set_var i4 (.Word (HOL.single_add_word a b c).2) (set_var i1 (.Word (HOL.single_add_word a b c).1) t)) := by
  rw [evaluate]
  simp only [wordSem.inst, get_vars, get_var, h2, h3, h4, add_carry]

theorem i_addc (h : state_rel s t cs2 t0 frame) {i n1 n2 : Nat} (h1 : n1 < 25) (h2 : n2 < 25) (hn : n1 ≠ n2)
    {a b c : HOL.word α}
    (l2 : sptree.lookup (i + 2) t.locals = some (.Word a)) (l3 : sptree.lookup (i + 3) t.locals = some (.Word b))
    (l4 : sptree.lookup (i + 4) t.locals = some (.Word c)) :
    Runs (.Seq (.Inst (.Arith (.AddCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.Seq (.Set (.Temp (n2w n1)) (.Var (i + 1))) (.Set (.Temp (n2w n2)) (.Var (i + 4))))) t
      (reg_write n1 (some (HOL.single_add_word a b c).1) (reg_write n2 (some (HOL.single_add_word a b c).2) s))
      cs2 t0 frame := by
  refine runs_step (eval_seq_none _ (ev_carry l2 l3 l4)) (St_trans (St_set (by omega) _) (St_set (by omega) _)) ?_
  rw [reg_comm hn]
  refine two_sets (t := set_var (i + 4) _ (set_var (i + 1) _ t)) h h1 h2 ?_ ?_
  · simp [set_var, _root_.Aux.lookup_insert]
  · simp [set_var, _root_.Aux.lookup_insert]

theorem i_add (h : state_rel s t cs2 t0 frame) {i n1 n2 n3 : Nat} {r4 r5 : asm.reg_imm} (h1 : n1 < 25) (h2 : n2 < 25)
    (hn : n1 ≠ n2) (h3 : HOL.FDOM s.regs n3) (h4 : eval_ri_pre s r4) (h5 : eval_ri_pre s r5) :
    Runs (SeqTempImm (i + 4) r5 (SeqTempImm (i + 3) r4 (SeqTemp (i + 2) n3
        (.Seq (.Inst (.Arith (.AddCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.Seq (.Set (.Temp (n2w n1)) (.Var (i + 1))) (.Set (.Temp (n2w n2)) (.Var (i + 4)))))))) t
      (reg_write n1 (some (HOL.single_add_word (HOL.FAPPLY s.regs n3) (eval_ri s r4) (eval_ri s r5)).1)
        (reg_write n2 (some (HOL.single_add_word (HOL.FAPPLY s.regs n3) (eval_ri s r4) (eval_ri s r5)).2) s))
      cs2 t0 frame := by
  refine runs_step (ev_imm h h5 _ _) (St_set (by omega) _) ?_
  refine runs_step (ev_imm (t := set_var _ _ t) h h4 _ _) (St_set (by omega) _) ?_
  refine runs_step (ev_temp _ _ _ (rel_look (t := set_var _ _ (set_var _ _ t)) h h3)) (St_set (by omega) _) ?_
  refine i_addc (t := set_var _ _ (set_var _ _ (set_var _ _ t))) h h1 h2 hn ?_ ?_ ?_ <;>
    simp [set_var, _root_.Aux.lookup_insert]

theorem i_sub (h : state_rel s t cs2 t0 frame) {i n1 n2 n3 : Nat} {r4 r5 : asm.reg_imm} (h1 : n1 < 25) (h2 : n2 < 25)
    (hn : n1 ≠ n2) (h3 : HOL.FDOM s.regs n3) (h4 : eval_ri_pre s r4) (h5 : eval_ri_pre s r5) :
    Runs (SeqTempImm (i + 4) r5 (SeqTempImmNot (i + 3) r4 (SeqTemp (i + 2) n3
        (.Seq (.Inst (.Arith (.AddCarry (i + 1) (i + 2) (i + 3) (i + 4))))
          (.Seq (.Set (.Temp (n2w n1)) (.Var (i + 1))) (.Set (.Temp (n2w n2)) (.Var (i + 4)))))))) t
      (reg_write n1 (some (HOL.single_sub_word (HOL.FAPPLY s.regs n3) (eval_ri s r4) (eval_ri s r5)).1)
        (reg_write n2 (some (HOL.single_sub_word (HOL.FAPPLY s.regs n3) (eval_ri s r4) (eval_ri s r5)).2) s))
      cs2 t0 frame := by
  refine runs_step (ev_imm h h5 _ _) (St_set (by omega) _) ?_
  refine runs_step (ev_not (t := set_var _ _ t) h h4 _ _) (St_set (by omega) _) ?_
  refine runs_step (ev_temp _ _ _ (rel_look (t := set_var _ _ (set_var _ _ t)) h h3)) (St_set (by omega) _) ?_
  refine i_addc (b := ~~~ eval_ri s r4) (t := set_var _ _ (set_var _ _ (set_var _ _ t))) h h1 h2 hn ?_ ?_ ?_ <;>
    simp [set_var, _root_.Aux.lookup_insert]

theorem i_mul (h : state_rel s t cs2 t0 frame) {i n1 n2 n3 n4 : Nat} (hi : 0 < i) (h1 : n1 < 25) (h2 : n2 < 25)
    (h3 : HOL.FDOM s.regs n3) (h4 : HOL.FDOM s.regs n4) :
    Runs (SeqTemp (i + 3) n4 (SeqTemp (i + 2) n3
        (.Seq (.Inst (.Arith (.LongMul i (i + 1) (i + 2) (i + 3))))
          (.Seq (.Set (.Temp (n2w n2)) (.Var i)) (.Set (.Temp (n2w n1)) (.Var (i + 1))))))) t
      (reg_write n1 (some (HOL.single_mul (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (n2w 0)).1)
          (reg_write n2 (some (HOL.single_mul (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (n2w 0)).2) s))
      cs2 t0 frame := by
  refine runs_step (ev_temp _ _ _ (rel_look h h4)) (St_set (by omega) _) ?_
  refine runs_step (ev_temp _ _ _ (rel_look (t := set_var _ _ t) h h3)) (St_set (by omega) _) ?_
  generalize HOL.FAPPLY s.regs n3 = a
  generalize HOL.FAPPLY s.regs n4 = b
  have e : evaluate (.Inst (.Arith (.LongMul i (i + 1) (i + 2) (i + 3))),
      set_var (i + 2) (.Word a) (set_var (i + 3) (.Word b) t)) =
      (none, set_var (i + 1) (.Word (HOL.single_mul a b (n2w 0)).1) (set_var i (.Word (HOL.single_mul a b (n2w 0)).2)
        (set_var (i + 2) (.Word a) (set_var (i + 3) (.Word b) t)))) := by
    rw [evaluate]
    have l2 : sptree.lookup (i + 2) (set_var (i + 2) (.Word a) (set_var (i + 3) (.Word b) t)).locals = some (.Word a) := by
      simp [set_var, _root_.Aux.lookup_insert]
    have l3 : sptree.lookup (i + 3) (set_var (i + 2) (.Word a) (set_var (i + 3) (.Word b) t)).locals = some (.Word b) := by
      simp [set_var, _root_.Aux.lookup_insert]
    simp only [wordSem.inst, get_vars, get_var, l2, l3]
    have e1 : (HOL.n2w (HOL.w2n a * HOL.w2n b) : HOL.word α) = (HOL.single_mul a b (n2w 0)).1 := by
      apply BitVec.eq_of_toNat_eq; simp [HOL.single_mul]
    have e2 : (HOL.n2w (HOL.w2n a * HOL.w2n b / HOL.dimword α) : HOL.word α) = (HOL.single_mul a b (n2w 0)).2 := by
      simp [HOL.single_mul]
    rw [e1, e2]
  refine runs_step (eval_seq_none _ e) (St_trans (St_set (by omega) _) (St_set (by omega) _)) ?_
  refine two_sets (t := set_var _ _ (set_var _ _ (set_var _ _ (set_var _ _ t)))) h h2 h1 ?_ ?_ <;>
    simp [set_var, _root_.Aux.lookup_insert]

theorem i_div (h : state_rel s t cs2 t0 frame) {i n l n1 n2 n3 n4 n5 : Nat} (hi : 0 < i) (h1 : n1 < 25) (h2 : n2 < 25)
    (hn : n1 ≠ n2) (h3 : HOL.FDOM s.regs n3) (h4 : HOL.FDOM s.regs n4) (h5 : HOL.FDOM s.regs n5)
    (hp : HOL.single_div_pre (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5))
    {ret : word_loc α} (h0 : sptree.lookup 0 t.locals = some ret) :
    Runs (SeqTemp (i + 4) n5 (SeqTemp (i + 3) n4 (SeqTemp (i + 2) n3
        (.Seq (DivCode n l i (i + 1) (i + 2) (i + 3) (i + 4))
          (.Seq (.Set (.Temp (n2w n1)) (.Var i)) (.Set (.Temp (n2w n2)) (.Var (i + 1)))))))) t
      (reg_write n1 (some (HOL.single_div (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)).1)
          (reg_write n2 (some (HOL.single_div (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)).2) s))
      cs2 t0 frame := by
  have hc := h.2.2.2.2.1
  have ht := h.2.2.2.2.2.1
  obtain ⟨mx, e⟩ := hc t n l i (i + 1) (i + 2) (i + 3) (i + 4) _ _ _ ret
    ⟨by omega, by omega, by omega, by omega, by omega,
      (_root_.Aux.ALL_DISTINCT_iff _).2 (by simp), rfl, ht, h0, hp⟩
  refine runs_step (ev_temp _ _ _ (rel_look h h5)) (St_set (by omega) _) ?_
  refine runs_step (ev_temp _ _ _ (rel_look (t := set_var _ _ t) h h4)) (St_set (by omega) _) ?_
  refine runs_step (ev_temp _ _ _ (rel_look (t := set_var _ _ (set_var _ _ t)) h h3)) (St_set (by omega) _) ?_
  refine runs_step (eval_seq_none _ e) ⟨rfl, ?_, rfl⟩ ?_
  · refine (_root_.Aux.lookup_insert_same _ _ _).trans ?_
    simp [set_var, _root_.Aux.lookup_insert, h0]
  · rw [reg_comm hn]
    refine two_sets ?_ h1 h2 ?_ ?_
    · exact rel_scratch (t := {t with permute := (fun n => t.permute (n + 1)), locals := HOL.LN, stack_max := mx}) h
        (j := 28) (by omega) (by omega) _
    · have : i ≠ 0 := by omega
      simp [set_var, _root_.Aux.lookup_insert, HOL.single_div, this]
    · simp [set_var, _root_.Aux.lookup_insert, HOL.single_div]

/-! memory instructions -/

def tn : word_bignum.address → store_name
  | .Out => TempOut | .In2 => TempIn2 | .In1 => TempIn1

theorem ev_index (hd : misc.good_dimindex α) {i r : Nat} {a w : HOL.word α} {arr : word_bignum.address}
    (p : wordLang.prog)
    (h1 : t.store.look (tn arr) = some (.Word a))
    (h2 : t.store.look (.Temp (HOL.n2w r)) = some (.Word w)) :
    evaluate (SeqIndex (HOL.dimindex α) i r arr p, t) =
      evaluate (p, set_var i (.Word (a + w * HOL.bytes_in_word)) t) := by
  refine eval_seq_none p (ev_assign ?_)
  have h3 : ¬ (HOL.w2n (HOL.i2w (Int.ofNat (backend_common.word_shift (HOL.dimindex α))) : HOL.word α) ≠ 0 ∧
      HOL.w2n (HOL.i2w (Int.ofNat (backend_common.word_shift (HOL.dimindex α))) : HOL.word α) ≥ HOL.dimindex α) := by
    have h4 : HOL.w2n (HOL.i2w (Int.ofNat (backend_common.word_shift (HOL.dimindex α))) : HOL.word α) ≤ 3 := by
      rw [g_i2w_eq]
      show (BitVec.ofInt _ ((backend_common.word_shift (HOL.dimindex α) : Nat) : Int)).toNat ≤ _
      rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      refine Nat.le_trans (Nat.mod_le _ _) ?_
      unfold backend_common.word_shift; split <;> omega
    rcases hd with hd | hd <;> omega
  have h5 : HOL.w2n (HOL.i2w (Int.ofNat (backend_common.word_shift (HOL.dimindex α))) : HOL.word α) =
      backend_common.word_shift (HOL.dimindex α) % HOL.dimword α := by
    rw [g_i2w_eq]
    show (BitVec.ofInt _ ((backend_common.word_shift (HOL.dimindex α) : Nat) : Int)).toNat = _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]; rfl
  have e1 : word_exp t (.Lookup (tn arr)) = some (.Word a) := by
    rw [word_exp]; exact h1
  have e2 : word_exp t (wordLang.ShiftN .Lsl (.Lookup (.Temp (n2w r))) (backend_common.word_shift (HOL.dimindex α))) =
      some (.Word (w * HOL.bytes_in_word)) := by
    have e3 : word_exp t (.Lookup (.Temp (n2w r))) = some (.Word w) := by rw [word_exp]; exact h2
    unfold wordLang.ShiftN
    simp only [word_exp] at e3 ⊢
    simp only [e3, word_sh, if_neg h3, Option.map_some]
    rw [h5, g_shift_bytes w hd]
  show word_exp t (.Op .Add [.Lookup (tn arr),
    wordLang.ShiftN .Lsl (.Lookup (.Temp (n2w r))) (backend_common.word_shift (HOL.dimindex α))]) = _
  rw [word_exp]
  simp only [List.map_cons, List.map_nil, e1, e2, the_words, word_op, List.foldr, Option.map_some]
  congr 2
  show a + (w * HOL.bytes_in_word + HOL.n2w 0) = _
  rw [show (HOL.n2w 0 : HOL.word α) = 0#_ from rfl, BitVec.add_zero]

theorem arr_read (h : state_rel s t cs2 t0 frame) (arr : word_bignum.address) {n : Nat} (hn : n < (s.arrays arr).length) :
    ∃ a, t.store.look (tn arr) = some (.Word a) ∧
      t.mdomain (a + HOL.n2w n * HOL.bytes_in_word) ∧
      t.memory (a + HOL.n2w n * HOL.bytes_in_word) = .Word (s.arrays arr)[n] := by
  obtain ⟨a1, a2, a3, r1, r2, h1, h2, h3, h4, h5, h6⟩ := h.2.1
  have key : ∀ a R, set_sep.STAR (misc.word_list a ((s.arrays arr).map word_loc.Word)) R (set_sep.fun2set (t.memory,t.mdomain)) →
      t.mdomain (a + HOL.n2w n * HOL.bytes_in_word) ∧
      t.memory (a + HOL.n2w n * HOL.bytes_in_word) = .Word (s.arrays arr)[n] := by
    intro a R hs
    have := wl_read (n := n) (by simpa using hn) hs
    simpa using this
  cases arr with
  | In1 => exact ⟨a1, h1, key a1 _ (by rw [← g_star_assoc]; exact h4)⟩
  | In2 => exact ⟨a2, h2, key a2 _ (by rw [← g_star_assoc]; exact h5)⟩
  | Out => exact ⟨a3, h3, key a3 _ h6⟩

theorem w2n_n2w' (w : HOL.word α) : (HOL.n2w (HOL.w2n w) : HOL.word α) = w := by
  show BitVec.ofNat _ w.toNat = w
  simp

theorem i_load (h : state_rel s t cs2 t0 frame) (hd : misc.good_dimindex α) {i r1 r2 : Nat} (hi : 0 < i)
    (h1 : r1 < 25) {w : HOL.word α} {arr : word_bignum.address} (h2 : HOL.FLOOKUP s.regs r2 = some w)
    (h3 : HOL.w2n w < (s.arrays arr).length) :
    Runs (SeqIndex (HOL.dimindex α) i r2 arr
      (.Seq (.Assign (i + 1) (.Load (.Var i))) (.Set (.Temp (n2w r1)) (.Var (i + 1))))) t
      (reg_write r1 (some (HOL.EL (HOL.w2n w) (s.arrays arr))) s) cs2 t0 frame := by
  obtain ⟨a, k1, k2, k3⟩ := arr_read h arr h3
  rw [w2n_n2w'] at k2 k3
  refine runs_step (ev_index hd _ k1 (h.2.2.1 _ _ h2).2) (St_set hi _) ?_
  have e : word_exp (set_var i (.Word (a + w * HOL.bytes_in_word)) t) (.Load (.Var i)) =
      some (.Word (HOL.EL (HOL.w2n w) (s.arrays arr))) := by
    simp only [word_exp, get_var, set_var, _root_.Aux.lookup_insert_same, mem_load]
    rw [if_pos k2, k3, _root_.Aux.EL_eq _ _ h3]
  refine runs_step (eval_seq_none _ (ev_assign e)) (St_set (by omega) _) ?_
  exact ⟨_, ev_set (_root_.Aux.lookup_insert_same _ _ _), rel_set (t := set_var _ _ (set_var i _ t)) h h1 _, rfl, rfl, rfl⟩

theorem i_store (h : state_rel s t cs2 t0 frame) (hd : misc.good_dimindex α) {i r1 r2 : Nat} (hi : 0 < i)
    {w wr : HOL.word α} (h2 : HOL.FLOOKUP s.regs r2 = some w) (h1 : HOL.FLOOKUP s.regs r1 = some wr)
    (h3 : HOL.w2n w < (s.arrays .Out).length) :
    Runs (SeqTemp i r1 (SeqIndex (HOL.dimindex α) (i + 1) r2 .Out (.Store (.Var (i + 1)) i))) t
      (array_write .Out (HOL.LUPDATE wr (HOL.w2n w) (s.arrays .Out)) s) cs2 t0 frame := by
  have hh := h
  obtain ⟨q1, ⟨a1, a2, a3, rr1, rr2, g1, g2, g3, g4, g5, g6⟩, q3⟩ := h
  have hl : HOL.w2n w < ((s.arrays .Out).map word_loc.Word).length := by simpa using h3
  have k2 := (wl_read hl g6).1
  rw [w2n_n2w'] at k2
  refine runs_step (ev_temp _ _ _ (hh.2.2.1 _ _ h1).2) (St_set hi _) ?_
  refine runs_step (ev_index (t := set_var _ _ t) hd (arr := .Out) (a := a3) _ g3 (hh.2.2.1 _ _ h2).2) (St_set (by omega) _) ?_
  refine ⟨{(set_var (i + 1) (.Word (a3 + w * HOL.bytes_in_word)) (set_var i (.Word wr) t)) with
    memory := (HOL.UPDATE (a3 + w * HOL.bytes_in_word) (.Word wr) t.memory)}, ?_, ?_, rfl, rfl, rfl⟩
  · rw [evaluate]
    simp only [word_exp, get_var, set_var, _root_.Aux.lookup_insert_same,
      _root_.Aux.lookup_insert_ne _ i (i + 1) _ (by omega), mem_store]
    rw [if_pos k2]
  · refine ⟨q1, ⟨a1, a2, a3, rr1, rr2, g1, g2, g3, ?_, ?_, ?_⟩, q3⟩
    all_goals
      simp only [array_write, HOL.UPDATE, reduceCtorEq, if_false, if_true, _root_.Aux.LUPDATE_eq, List.map_set]
    · rw [star_mid] at g4 ⊢
      have := wl_write hl (.Word wr) g4
      rw [w2n_n2w'] at this; exact this
    · rw [star_mid] at g5 ⊢
      have := wl_write hl (.Word wr) g5
      rw [w2n_n2w'] at this; exact this
    · have := wl_write hl (.Word wr) g6
      rw [w2n_n2w'] at this; exact this

theorem i_swap (h : state_rel s t cs2 t0 frame) {i : Nat} (hi : 0 < i) :
    Runs (.Seq (.Assign i (.Lookup TempIn1)) (.Seq (.Set TempIn1 (.Lookup TempIn2)) (.Set TempIn2 (.Var i)))) t
      (array_write .In1 (s.arrays .In2) (array_write .In2 (s.arrays .In1) s)) cs2 t0 frame := by
  obtain ⟨q1, ⟨a1, a2, a3, rr1, rr2, g1, g2, g3, g4, g5, g6⟩, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    q16, q17, q18, q19, q20⟩ := h
  have e1 : word_exp t (.Lookup TempIn1) = some (.Word a1) := by rw [word_exp]; exact g1
  refine runs_step (eval_seq_none _ (ev_assign e1)) (St_set hi _) ?_
  refine runs_step (eval_seq_none _ (ev_set_look (t := set_var i _ t) (w := .Word a2) g2)) ⟨rfl, rfl, rfl⟩ ?_
  refine ⟨_, ev_set (w := .Word a1) (_root_.Aux.lookup_insert_same _ _ _), ?_, rfl, rfl, rfl⟩
  have k : ∀ n : store_name, n ≠ TempIn1 → n ≠ TempIn2 →
      (HOL.FUPDATE (HOL.FUPDATE t.store (TempIn1, word_loc.Word a2)) (TempIn2, word_loc.Word a1)).look n = t.store.look n := by
    intro n n1 n2
    rw [_root_.Aux.look_FUPDATE, if_neg n2, _root_.Aux.look_FUPDATE, if_neg n1]
  have n12 : TempIn1 ≠ TempIn2 := g_temp_ne (a := 31) (b := 30) (by omega) (by omega) (by omega)
  have k1 : (HOL.FUPDATE (HOL.FUPDATE t.store (TempIn1, word_loc.Word a2)) (TempIn2, word_loc.Word a1)).look TempIn1 =
      some (.Word a2) := by
    rw [_root_.Aux.look_FUPDATE, if_neg n12, _root_.Aux.look_FUPDATE, if_pos rfl]
  have k2 : (HOL.FUPDATE (HOL.FUPDATE t.store (TempIn1, word_loc.Word a2)) (TempIn2, word_loc.Word a1)).look TempIn2 =
      some (.Word a1) := by
    rw [_root_.Aux.look_FUPDATE, if_pos rfl]
  have k3 := k TempOut (g_temp_ne (a := 29) (b := 31) (by omega) (by omega) (by omega))
    (g_temp_ne (a := 29) (b := 30) (by omega) (by omega) (by omega))
  refine ⟨q1, ⟨a2, a1, a3, rr2, rr1, k1, k2, k3.trans g3,
      by simp only [array_write, HOL.UPDATE, reduceCtorEq, if_false, if_true]; exact g5,
      by simp only [array_write, HOL.UPDATE, reduceCtorEq, if_false, if_true]; exact g4,
      by simp only [array_write, HOL.UPDATE, reduceCtorEq, if_false]; exact g6⟩, ?_, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
    q15, q16, q17, q18, k3.trans q19, ?_⟩
  · intro a v ha
    obtain ⟨h5, h6⟩ := q3 a v ha
    exact ⟨h5, (k _ (g_temp_ne (b := 31) (by omega) (by omega) (by omega))
      (g_temp_ne (b := 30) (by omega) (by omega) (by omega))).trans h6⟩
  · intro n hn
    exact (k n (hn _) (hn _)).trans (q20 n hn)

end

section
variable {α C F β : Type}
variable {s : word_bignumProof.state α} {t t0 : wordSem.state α C F}
  {cs2 : β × List (word_bignum.mini × Nat × wordLang.prog)}
  {frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))}

/-! calls -/

theorem ev_return {l1 l2 : Nat} (h : sptree.lookup 0 t.locals = some (.Loc l1 l2)) :
    evaluate (.Return 0 [0], t) = (some (.Result (.Loc l1 l2) [.Loc l1 l2]), flush_state False t) := by
  rw [evaluate]
  simp only [get_var, get_vars, h]

/-- the state in which the callee starts -/
def callee (t : wordSem.state α C F) (idx n l : Nat) (names2 : HOL.num_map Unit) : wordSem.state α C F :=
  call_env [.Loc n l] (sptree.lookup idx t.stack_size)
    (push_env (sptree.inter t.locals (HOL.LS ()), sptree.inter t.locals names2) none (wordSem.dec_clock t))

theorem ev_call {idx n l x : Nat} {names2 : HOL.num_map Unit} {body h : wordLang.prog} {md : metadata}
    {ret : word_loc α} {t2 : wordSem.state α C F}
    (h0 : sptree.lookup 0 t.locals = some ret) (hck : t.clock ≠ 0)
    (hn : ∀ k, sptree.domain names2 k → ∃ v, sptree.lookup k t.locals = some v)
    (hcode : sptree.lookup idx t.code = some (1, body, md))
    (hev : evaluate (body, callee t idx n l names2) = evaluate (.Return 0 [0], t2))
    (hs : t2.stack = (callee t idx n l names2).stack)
    (h2 : sptree.lookup 0 t2.locals = some (.Loc n l)) :
    ∃ L, evaluate (.Call (some ([x], (.LS (), names2), h, n, l)) (some idx) [] none, t) =
        evaluate (h, set_var x (.Loc n l) {t2 with locals := L, stack := t.stack, locals_size := t.locals_size}) ∧
      sptree.lookup 0 L = some ret ∧
      ∀ k, sptree.domain names2 k → sptree.lookup k L = sptree.lookup k t.locals := by
  let e1 := sptree.inter t.locals (HOL.LS ())
  let e2 := sptree.inter t.locals names2
  let L := sptree.union (sptree.fromAList (env_to_list e2 t.permute).1) (sptree.fromAList (sptree.toAList e1))
  have hL : ∀ k, sptree.lookup k L = match sptree.lookup k e2 with | some v => some v | none => sptree.lookup k e1 :=
    restored e1 e2 t.permute
  have l1 : sptree.lookup 0 e1 = some ret := by
    show sptree.lookup 0 (sptree.inter _ _) = _
    rw [_root_.Aux.lookup_inter, _root_.Aux.lookup_LS_zero]; exact h0
  have l2 : ∀ k, sptree.lookup k e2 = match sptree.lookup k names2 with | some _ => sptree.lookup k t.locals | none => none := by
    intro k
    show sptree.lookup k (sptree.inter t.locals names2) = _
    rw [_root_.Aux.lookup_inter]
    cases sptree.lookup k names2 <;> rfl
  refine ⟨L, ?_, ?_, ?_⟩
  · have hev2 : fix_clock (callee t idx n l names2) (evaluate (body, callee t idx n l names2)) =
        (some (.Result (.Loc n l) [.Loc n l]), flush_state False t2) := by
      rw [fix_id _ _ (eval_ct _ _), hev, ev_return h2]
    have d1 : sptree.domain (HOL.LS () : HOL.num_map Unit) ≠ HOL.EMPTY := by
      intro e
      have : sptree.domain (HOL.LS () : HOL.num_map Unit) 0 := (_root_.Aux.domain_iff _ _).2 ⟨(), _root_.Aux.lookup_LS_zero _⟩
      rw [e] at this; exact this
    have d2 : HOL.ALL_DISTINCT [x] := (_root_.Aux.ALL_DISTINCT_iff _).2 (by simp)
    have c1 : cut_names (HOL.LS () : HOL.num_map Unit) t.locals = some e1 := by
      refine if_pos (fun k hk => ?_)
      obtain ⟨v, hv⟩ := (_root_.Aux.domain_iff _ _).1 hk
      rcases _root_.Aux.key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact (_root_.Aux.domain_iff _ _).2 ⟨_, h0⟩
      · rw [_root_.Aux.lookup_LS_odd] at hv; cases hv
      · rw [_root_.Aux.lookup_LS_even] at hv; cases hv
    have c2 : cut_names names2 t.locals = some e2 :=
      if_pos (fun k hk => (_root_.Aux.domain_iff _ _).2 (hn k hk))
    have c3 : cut_envs (HOL.LS (), names2) t.locals = some (e1,e2) := by
      unfold cut_envs; simp only [c1, c2]
    have hpop : pop_env (flush_state False t2) =
        some {t2 with locals := L, stack := t.stack, locals_size := t.locals_size} := by
      unfold pop_env flush_state
      rw [if_neg (fun h => h)]
      dsimp only
      rw [hs]
      rfl
    have hdom : sptree.domain L = HOL.UNION (sptree.domain e1) (sptree.domain e2) := by
      funext k
      apply propext
      rw [_root_.Aux.domain_iff]
      show _ ↔ sptree.domain e1 k ∨ sptree.domain e2 k
      rw [_root_.Aux.domain_iff, _root_.Aux.domain_iff, hL]
      cases sptree.lookup k e2 with
      | none => simp
      | some v => simp
    rw [evaluate]
    simp only [get_vars, bad_dest_args, reduceCtorEq, false_and, if_false, add_ret_loc, find_code, hcode,
      List.length_cons, List.length_nil, Nat.zero_add, if_true, d1, d2, not_true, or_self, c3, if_neg hck]
    split
    · rename_i v ys s2 heq
      have heq' := hev2.symm.trans heq
      cases heq'
      simp only [ne_eq, not_true, List.length_cons, List.length_nil, or_self, if_false]
      split
      · rename_i hp; rw [hpop] at hp; cases hp
      · rename_i s1 hp
        rw [hpop] at hp
        cases hp
        rw [if_pos hdom]
        rfl
    all_goals
      rename_i heq
      first
      | (have heq' := hev2.symm.trans heq; cases heq'; done)
      | skip
    rename_i k1 k2 k3 k4
    exact (k1 _ _ _ hev2).elim
  · rw [hL, l1, l2]
    cases sptree.lookup 0 names2 with
    | none => rfl
    | some _ => simp only [h0]
  · intro k hk
    obtain ⟨u, hu⟩ := (_root_.Aux.domain_iff _ _).1 hk
    obtain ⟨v, hv⟩ := hn k hk
    rw [hL, l2, hu]
    simp only [hv]

theorem tail_ne (d : Option Nat) (a : List Nat) (h : Option (Nat × wordLang.prog × Nat × Nat)) (t : wordSem.state α C F) :
    (evaluate (.Call none d a h, t)).1 ≠ none := by
  rw [evaluate]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · dsimp only
        split
        · split
          · simp
          · split
            · simp
            · rename_i hb
              intro e
              exact hb (by rw [show (evaluate _).1 = none from e]; trivial)
        · simp

theorem ev_tail {n : Nat} {body : wordLang.prog} {md : metadata} {ret : word_loc α} {t4 : wordSem.state α C F}
    (h0 : sptree.lookup 0 t.locals = some ret) (hck : t.clock ≠ 0)
    (hcode : sptree.lookup n t.code = some (1, body, md))
    (hev : evaluate (body, call_env [ret] (sptree.lookup n t.stack_size) (wordSem.dec_clock t)) =
      evaluate (.Return 0 [0], t4)) :
    evaluate (.Call none (some n) [0] none, t) = evaluate (.Return 0 [0], t4) := by
  have hb : ¬ bad_fun_return (evaluate (wordLang.prog.Return 0 [0], t4)).1 := by
    rw [evaluate]
    split <;> exact fun h => h
  conv => lhs; rw [evaluate]
  simp only [get_vars, get_var, h0, bad_dest_args, reduceCtorEq, false_and, if_false, add_ret_loc, find_code, hcode,
    List.length_cons, List.length_nil, Nat.zero_add, if_true, if_neg hck, hev, if_neg hb]

/-! the simulation -/

def BodyOK (α : Type) (n : Nat) (body : word_bignum.mini) (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog))
    (code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop :=
  ∃ (l i : Nat) (cs : Cs), 0 < i ∧ syntax_ok_aux body ∧
    code_subset (compile (HOL.dimindex α) n l i cs body).2.2.2 cs2 ∧
    ∃ md, sptree.lookup n code = some (1, .Seq (compile (HOL.dimindex α) n l i cs body).1 (.Return 0 [0]), md)

def Res (n : Nat) (s2 : Sum (word_bignumProof.state α) (word_bignumProof.state α)) (P p9 : wordLang.prog)
    (t1 : wordSem.state α C F) (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog)) (t0 : wordSem.state α C F)
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))) : Prop :=
  ∃ t2, (match s2 with
    | .inr s => evaluate (.Seq P p9, t1) = evaluate (p9, t2) ∧ state_rel s t2 cs2 t0 frame
    | .inl s => evaluate (.Seq P p9, t1) = evaluate (.Call none (some n) [0] none, t2) ∧ state_rel s t2 cs2 t0 frame) ∧
    St t1 t2

theorem seq_congr {P Q : wordLang.prog} {t t' : wordSem.state α C F} (p9 : wordLang.prog)
    (h : evaluate (P,t) = evaluate (Q,t')) : evaluate (.Seq P p9, t) = evaluate (.Seq Q p9, t') := by
  rw [eval_seq, eval_seq, h]

theorem res_step {n : Nat} {s2 : Sum (word_bignumProof.state α) (word_bignumProof.state α)} {P Q p9 : wordLang.prog}
    {t t' : wordSem.state α C F} (h : evaluate (P,t) = evaluate (Q,t')) (h1 : St t t')
    (h2 : Res n s2 Q p9 t' cs2 t0 frame) : Res n s2 P p9 t cs2 t0 frame := by
  obtain ⟨t2, h3, h4⟩ := h2
  refine ⟨t2, ?_, St_trans h1 h4⟩
  cases s2 with
  | inl s => exact ⟨(seq_congr p9 h).trans h3.1, h3.2⟩
  | inr s => exact ⟨(seq_congr p9 h).trans h3.1, h3.2⟩

theorem res_runs {n : Nat} {P : wordLang.prog} (p9 : wordLang.prog) (h : Runs P t s cs2 t0 frame) :
    Res n (.inr s) P p9 t cs2 t0 frame := by
  obtain ⟨t', e, h1, h2⟩ := h
  exact ⟨t', ⟨eval_seq_none p9 e, h1⟩, h2⟩

theorem St_refl (t : wordSem.state α C F) : St t t := ⟨rfl, rfl, rfl⟩

theorem ok_of_aux {p : word_bignum.mini} (h : syntax_ok_aux p) : syntax_ok p := by
  cases p <;> first | exact h | exact h.elim

theorem cmp_eq (c : asm.cmp) (a b : HOL.word α) : wordSem.word_cmp c (.Word a) (.Word b) = some (cmp_words c a b) := by
  cases c <;> rfl

theorem bodyOK_lookup (h : state_rel s t cs2 t0 frame) {body : word_bignum.mini} (hb : syntax_ok_aux body) {x : Nat}
    {c : wordLang.prog} (hl : HOL.ALOOKUP cs2.2 body = some (x,c)) : BodyOK α x body cs2 t.code := by
  obtain ⟨cs1, l2, i2, cs3, h1, ⟨md, h2⟩, h3⟩ := h.2.2.2.1 body x c hl
  refine ⟨2, 1, cs1, by omega, hb, ?_, md, ?_⟩
  · rw [h1]; exact h3
  · rw [h1]; exact h2

theorem lookup_list_insert (ks : List Nat) : ∀ (u : HOL.num_map Unit) (k : Nat),
    sptree.domain (sptree.list_insert ks u) k ↔ k ∈ ks ∨ sptree.domain u k := by
  induction ks with
  | nil => intro u k; simp [sptree.list_insert]
  | cons a ks ih =>
    intro u k
    rw [sptree.list_insert, ih, _root_.Aux.domain_iff, _root_.Aux.domain_iff, _root_.Aux.lookup_insert]
    by_cases e : k = a
    · simp [e]
    · simp [e]

theorem loaded : ∀ (ns : List Nat) (vs : List (HOL.word α)) (l : HOL.num_map (word_loc α)), ns.Nodup →
    ns.length = vs.length →
    HOL.LIST_REL (fun n v => sptree.lookup (n + 2)
      (list_update (ns.map (fun n => n + 2)) (vs.map (fun w => word_loc.Word w)) l) = some (word_loc.Word v)) ns vs
  | [], [], _, _, _ => trivial
  | n :: ns, v :: vs, l, hn, hl => by
    have hn' := List.nodup_cons.1 hn
    refine ⟨_root_.Aux.lookup_insert_same _ _ _, ?_⟩
    refine LIST_REL_lemma ns vs _ _ ?_ (loaded ns vs l hn'.2 (by simpa using hl))
    intro m w hm _ e
    refine (_root_.Aux.lookup_insert_ne _ _ _ _ (show m + 2 ≠ n + 2 from fun e2 => ?_)).trans e
    exact hn'.1 (by rw [← show m = n by omega]; exact hm)

theorem rel_callee (h : state_rel s t cs2 t0 frame) (vs : List Nat) (idx n l : Nat) (names2 : HOL.num_map Unit) :
    state_rel (delete_vars vs (word_bignumProof.dec_clock s)) (callee t idx n l names2) cs2 t0 frame := by
  refine g_rel_delete vs ?_
  obtain ⟨q1, q2⟩ := h
  exact ⟨congrArg (· - 1) q1, q2⟩

def Sim (t0 : wordSem.state α C F) (β : Type) (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α)))
    (rec : Option word_bignum.mini) (s1 : word_bignumProof.state α) (prog : word_bignum.mini)
    (s2 : Sum (word_bignumProof.state α) (word_bignumProof.state α)) : Prop :=
  ∀ (n l i : Nat) (cs : Cs) (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog)) (t1 : wordSem.state α C F)
    (ret : word_loc α) (p9 : wordLang.prog),
    state_rel s1 t1 cs2 t0 frame → 0 < i → syntax_ok prog →
    code_subset (compile (HOL.dimindex α) n l i cs prog).2.2.2 cs2 →
    (∀ body, rec = some body → BodyOK α n body cs2 t1.code) →
    (∀ body, prog = .LoopBody body → p9 = .Return 0 [0] ∧
      ∃ md, sptree.lookup n t1.code = some (1, .Seq (compile (HOL.dimindex α) n l i cs prog).1 (.Return 0 [0]), md)) →
    sptree.lookup 0 t1.locals = some ret →
    Res n s2 (compile (HOL.dimindex α) n l i cs prog).1 p9 t1 cs2 t0 frame

/-- the call of a loop body, up to the return handler -/
theorem run_body {rec : Option word_bignum.mini} {p : word_bignum.mini} {vs : List Nat} {s2 : word_bignumProof.state α}
    (ih : Sim t0 β frame rec (delete_vars vs (word_bignumProof.dec_clock s)) (.LoopBody p) (.inr s2))
    (hrec : ∀ body, rec = some body → body = p) {idx n l x : Nat} {names2 : HOL.num_map Unit} (h : wordLang.prog)
    (hr : state_rel s t cs2 t0 frame) (hck : s.clock ≠ 0) (hb : BodyOK α idx p cs2 t.code) {ret : word_loc α}
    (h0 : sptree.lookup 0 t.locals = some ret)
    (hn : ∀ k, sptree.domain names2 k → ∃ v, sptree.lookup k t.locals = some v) :
    ∃ t3 : wordSem.state α C F, evaluate (.Call (some ([x], (.LS (), names2), h, n, l)) (some idx) [] none, t) =
        evaluate (h, set_var x (.Loc n l) t3) ∧ state_rel s2 t3 cs2 t0 frame ∧ St t t3 ∧
      ∀ k, sptree.domain names2 k → sptree.lookup k t3.locals = sptree.lookup k t.locals := by
  obtain ⟨l', i', cs', b1, b2, b3, md, b4⟩ := id hb
  obtain ⟨t2, ⟨e1, e2⟩, e3⟩ := ih idx l' i' cs' cs2 (callee t idx n l names2) (.Loc n l) (.Return 0 [0])
    (rel_callee hr vs idx n l names2) b1 b2 b3 (fun body e => by rw [hrec body e]; exact hb)
    (fun _ _ => ⟨rfl, md, b4⟩) (_root_.Aux.lookup_insert_same _ _ _)
  obtain ⟨L, g1, g2, g3⟩ := ev_call (x := x) (h := h) h0 (by rw [← hr.1]; exact hck) hn b4 e1 e3.1
    (e3.2.1.trans (_root_.Aux.lookup_insert_same _ _ _))
  exact ⟨_, g1, e2, ⟨rfl, g2.trans h0.symm, e3.2.2⟩, g3⟩

theorem sim (hd : misc.good_dimindex α) {rec : Option word_bignum.mini} {s1 : word_bignumProof.state α}
    {prog : word_bignum.mini} {s2 : Sum (word_bignumProof.state α) (word_bignumProof.state α)}
    (h : Eval rec s1 prog s2) : Sim t0 β frame rec s1 prog s2 := by
  induction h with
  | skip =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 ⟨t1, by show evaluate (.Skip,t1) = _; rw [evaluate], hr, St_refl _⟩
  | «continue» =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact ⟨t1, ⟨eval_seq_some p9 (tail_ne _ _ _ _), hr⟩, St_refl _⟩
  | delete vs =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 ⟨t1, by show evaluate (.Skip,t1) = _; rw [evaluate], g_rel_delete vs hr, St_refl _⟩
  | assign j x hx =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 (i_assign hr hd hi ho.1 hx)
  | seq p1 p2 s2 s3 _ _ ih1 ih2 =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    rw [k_seq] at hs ⊢
    have m1 := k_mono p1 (HOL.dimindex α) n l i cs
    have m2 := k_mono p2 (HOL.dimindex α) n (compile (HOL.dimindex α) n l i cs p1).2.1
      (compile (HOL.dimindex α) n l i cs p1).2.2.1 (compile (HOL.dimindex α) n l i cs p1).2.2.2
    obtain ⟨t2, ⟨e1, e2⟩, e3⟩ := ih1 n l i cs cs2 t1 ret (.Seq (compile (HOL.dimindex α) n
        (compile (HOL.dimindex α) n l i cs p1).2.1 (compile (HOL.dimindex α) n l i cs p1).2.2.1
        (compile (HOL.dimindex α) n l i cs p1).2.2.2 p2).1 p9) hr hi (ok_of_aux ho.1)
      (fun a v ha => hs a v (m2.1 a v ha)) hb (fun body e => by rw [e] at ho; exact ho.1.elim) h0
    obtain ⟨t3, g1, g2⟩ := ih2 n _ _ _ cs2 t2 ret p9 e2 (Nat.lt_of_lt_of_le hi m1.2) (ok_of_aux ho.2) hs
      (fun body e => by rw [e3.2.2]; exact hb body e) (fun body e => by rw [e] at ho; exact ho.2.elim) (e3.2.1.trans h0)
    refine ⟨t3, ?_, St_trans e3 g2⟩
    cases s3 with
    | inl s => exact ⟨((eval_seq_assoc _ _ _ _).symm.trans e1).trans g1.1, g1.2⟩
    | inr s => exact ⟨((eval_seq_assoc _ _ _ _).symm.trans e1).trans g1.1, g1.2⟩
  | @if_ s rec c r ri p1 p2 s2 hr1 hr2 _ ih =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    have m1 := k_mono p1 (HOL.dimindex α) n l i cs
    have m2 := k_mono p2 (HOL.dimindex α) n (compile (HOL.dimindex α) n l i cs p1).2.1
      (compile (HOL.dimindex α) n l i cs p1).2.2.1 (compile (HOL.dimindex α) n l i cs p1).2.2.2
    have hs' : code_subset (compile (HOL.dimindex α) n (compile (HOL.dimindex α) n l i cs p1).2.1
      (compile (HOL.dimindex α) n l i cs p1).2.2.1 (compile (HOL.dimindex α) n l i cs p1).2.2.2 p2).2.2.2 cs2 := by
      cases ri with
      | Reg r2 => rw [k_if_reg] at hs; exact hs
      | Imm w => rw [k_if_imm] at hs; exact hs
    have hi1 := Nat.lt_of_lt_of_le hi m1.2
    have hj := Nat.lt_of_lt_of_le hi1 m2.2
    -- the two branches from any state that differs from `t1` in the locals
    have key : ∀ t' : wordSem.state α C F, state_rel s t' cs2 t0 frame → St t1 t' →
        ∀ (j : Nat) (ri' : asm.reg_imm), get_var j t' = some (.Word (eval_exp s (.Var r))) →
          get_var_imm ri' t' = some (.Word (eval_ri s ri)) →
        Res n s2 (.If c j ri' (compile (HOL.dimindex α) n l i cs p1).1
          (compile (HOL.dimindex α) n (compile (HOL.dimindex α) n l i cs p1).2.1
            (compile (HOL.dimindex α) n l i cs p1).2.2.1 (compile (HOL.dimindex α) n l i cs p1).2.2.2 p2).1) p9 t' cs2 t0 frame := by
      intro t' hr' hst j ri' g1 g2
      by_cases hc : cmp_words c (eval_exp s (.Var r)) (eval_ri s ri)
      · have e : ∀ q1 q2, evaluate (.If c j ri' q1 q2, t') = evaluate (q1, t') := by
          intro q1 q2
          rw [evaluate]
          simp only [g1, g2, cmp_eq]
          rw [if_pos hc]
        refine res_step (e _ _) (St_refl _) ?_
        rw [if_pos hc] at ih
        exact ih n l i cs cs2 t' ret p9 hr' hi (ok_of_aux ho.2.2.1) (fun a v ha => hs' a v (m2.1 a v ha))
          (fun body e => by rw [hst.2.2]; exact hb body e) (fun body e => by rw [e] at ho; exact ho.2.2.1.elim)
          (hst.2.1.trans h0)
      · have e : ∀ q1 q2, evaluate (.If c j ri' q1 q2, t') = evaluate (q2, t') := by
          intro q1 q2
          rw [evaluate]
          simp only [g1, g2, cmp_eq]
          rw [if_neg hc]
        refine res_step (e _ _) (St_refl _) ?_
        rw [if_neg hc] at ih
        exact ih n _ _ _ cs2 t' ret p9 hr' hi1 (ok_of_aux ho.2.2.2) hs'
          (fun body e => by rw [hst.2.2]; exact hb body e) (fun body e => by rw [e] at ho; exact ho.2.2.2.elim)
          (hst.2.1.trans h0)
    cases ri with
    | Reg r2 =>
      rw [k_if_reg]
      dsimp only
      refine res_step (ev_temp _ _ _ (rel_look hr hr1)) (St_set hj _) ?_
      refine res_step (ev_temp _ _ _ (rel_look (t := set_var _ _ t1) hr hr2)) (St_set (by omega) _) ?_
      refine key (set_var _ _ (set_var _ _ t1)) hr (St_trans (St_set hj _) (St_set (by omega) _)) _ _ ?_ ?_
      · exact (_root_.Aux.lookup_insert_ne _ _ _ _ (by omega)).trans (_root_.Aux.lookup_insert_same _ _ _)
      · exact _root_.Aux.lookup_insert_same _ _ _
    | Imm w =>
      rw [k_if_imm]
      dsimp only
      refine res_step (ev_temp _ _ _ (rel_look hr hr1)) (St_set hj _) ?_
      exact key (set_var _ _ t1) hr (St_set hj _) _ _ (_root_.Aux.lookup_insert_same _ _ _) rfl
  | load rec r j a w h1 h2 =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 (i_load hr hd hi ho.1 h1 h2)
  | store rec r j w wr h1 h2 h3 =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 (i_store hr hd hi h1 h2 h3)
  | swap =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 (i_swap hr hi)
  | add n1 n2 n3 r4 r5 r1 r2 h3 h4 h5 _ hn he =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    have := i_add (i := i) hr ho.1 ho.2.1 hn h3 h4 h5
    rw [he] at this
    exact res_runs p9 this
  | sub n1 n2 n3 r4 r5 r1 r2 h3 h4 h5 _ hn he =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    have := i_sub (i := i) hr ho.1 ho.2.1 hn h3 h4 h5
    rw [he] at this
    exact res_runs p9 this
  | mul n1 n2 n3 n4 h3 h4 hn =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 (i_mul hr hi ho.1 ho.2.1 h3 h4)
  | div n1 n2 n3 n4 n5 h3 h4 h5 hn hp =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact res_runs p9 (i_div hr hi ho.1 ho.2.1 hn h3 h4 h5 hp h0)
  | loop f vs p s2 _ hck ih =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    have hrec : ∀ body, (if f then some p else none) = some body → body = p := by
      intro body e; split at e
      · cases e; rfl
      · cases e
    have go : ∀ idx, BodyOK α idx p cs2 t1.code →
        Res n (.inr s2) (.Call (some ([i], (.LS (), .LN), .Skip, n, l)) (some idx) [] none) p9 t1 cs2 t0 frame := by
      intro idx hok
      obtain ⟨t3, g1, g2, g3, _⟩ := run_body ih hrec (n := n) (l := l) (x := i) (names2 := HOL.LN) .Skip hr hck hok h0
        (fun k hk => hk.elim)
      refine res_runs p9 ⟨set_var i (.Loc n l) t3, by rw [g1, evaluate], g2, St_trans g3 (St_set hi _)⟩
    cases hal : HOL.ALOOKUP cs.2 p with
    | some y =>
      obtain ⟨y, c⟩ := y
      rw [k_loop_old f vs hal] at hs ⊢
      exact go y (bodyOK_lookup (body := p) hr ho (hs p _ hal))
    | none =>
      rw [k_loop_new f vs hal] at hs ⊢
      refine go cs.1 (bodyOK_lookup (body := p) hr ho
        (hs p (cs.1, (compile (HOL.dimindex α) cs.1 2 1 (code_acc_next cs) p).1) ?_))
      show HOL.ALOOKUP ((p, _) :: _) p = _
      rw [_root_.Aux.ALOOKUP_cons, if_pos rfl]
  | rec_case ns vs p s2 s3 _ hcp hck ih =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    obtain ⟨vals, hv⟩ := copy_vars_IMP ns _ s2 s3 hcp
    have hnd := (_root_.Aux.ALL_DISTINCT_iff _).1 ho.1
    have hlen := _root_.Aux.LIST_REL_length _ _ _ hv
    have hload := load_regs (.Call (some ([1], (.LS (), sptree.list_insert (ns.map (· + 2)) .LN), SaveRegs ns, n, l))
      (some n) [] none) ns vals t1 hnd (LIST_REL_lemma ns vals _ _ (fun a v _ _ e => (hr.2.2.1 a v e).2) hv)
    have hld := loaded ns vals t1.locals hnd hlen
    have hst : St t1 {t1 with locals := (list_update (ns.map (fun n => n + 2)) (vals.map (fun w => .Word w)) t1.locals)} :=
      ⟨rfl, g_lookup_update _ _ _ _ (by simp), rfl⟩
    refine res_runs p9 (runs_step hload hst ?_)
    have hdm : ∀ k, sptree.domain (sptree.list_insert (ns.map (· + 2)) HOL.LN) k ↔ k ∈ ns.map (· + 2) := by
      intro k; rw [lookup_list_insert]; exact ⟨fun h => h.elim id (fun h => h.elim), Or.inl⟩
    obtain ⟨t3, g1, g2, g3, g4⟩ := run_body (t := {t1 with locals :=
        (list_update (ns.map (fun n => n + 2)) (vals.map (fun w => .Word w)) t1.locals)})
      ih (fun body e => by cases e; rfl) (n := n) (l := l) (x := 1)
      (names2 := sptree.list_insert (ns.map (· + 2)) .LN) (SaveRegs ns) hr hck (hb p rfl) (hst.2.1.trans h0)
      (fun k hk => (_root_.Aux.domain_iff _ _).1 ((g_domain_update _ _ _ _).2 (Or.inl ((hdm k).1 hk))))
    have hsv := save_regs ns vals (set_var 1 (.Loc n l) t3) hnd ho.2 (LIST_REL_lemma ns vals _ _ (by
      intro a v ha _ e
      refine (_root_.Aux.lookup_insert_ne _ _ _ _ (by omega)).trans ?_
      exact (g4 _ ((hdm _).2 (List.mem_map.2 ⟨a, ha, rfl⟩))).trans e) hld)
    refine ⟨_, g1.trans hsv, ?_, St_trans g3 (St_trans (St_set (i := 1) (by omega) (.Loc n l)) ⟨rfl, rfl, rfl⟩)⟩
    exact rel_save _ ns vals s2 (set_var 1 (.Loc n l) t3) s3 hnd ho.2 hv g2 hcp
  | loop_body p s2 _ ih =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    exact ih n l i cs cs2 t1 ret p9 hr hi (ok_of_aux ho) hs hb (fun body e => by rw [e] at ho; exact ho.elim) h0
  | loop_continue p s2 s3 _ hck _ ih1 ih2 =>
    intro n l i cs cs2 t1 ret p9 hr hi ho hs hb hl h0
    obtain ⟨rfl, md, hc⟩ := hl p rfl
    obtain ⟨t2, ⟨e1, e2⟩, e3⟩ := ih1 n l i cs cs2 t1 ret (.Return 0 [0]) hr hi (ok_of_aux ho) hs hb
      (fun body e => by rw [e] at ho; exact ho.elim) h0
    have hr3 : state_rel (word_bignumProof.dec_clock s2)
        (call_env [ret] (sptree.lookup n t2.stack_size) (wordSem.dec_clock t2)) cs2 t0 frame := by
      obtain ⟨q1, q2⟩ := e2
      exact ⟨congrArg (· - 1) q1, q2⟩
    obtain ⟨t4, ⟨g1, g2⟩, g3⟩ := ih2 n l i cs cs2 _ ret (.Return 0 [0]) hr3 hi ho hs
      (fun body e => by
        show BodyOK α n body cs2 t2.code
        rw [e3.2.2]; exact hb body e)
      (fun body e => ⟨rfl, md, by
        show sptree.lookup n t2.code = _
        rw [e3.2.2]; exact hc⟩) (_root_.Aux.lookup_insert_same _ _ _)
    refine ⟨t4, ⟨?_, g2⟩, g3.1.trans e3.1,
      (g3.2.1.trans (_root_.Aux.lookup_insert_same _ _ _)).trans h0.symm, g3.2.2.trans e3.2.2⟩
    refine Eq.trans e1 (ev_tail (md := md) (e3.2.1.trans h0) (by rw [← e2.1]; exact hck) ?_ g1)
    rw [e3.2.2]; exact hc

end

end Aux.M12PartD
namespace word_bignumProof
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc
/- HOL4: !rec s1 prog s2. Eval rec s1 prog s2 ==>!n l i cs p1 l1 i1 cs1 cs2 t1 ret_val p9. compile (dimindex(:'a)) n l i cs prog = (p1,l1,i1,cs1) /\ state_rel s1 t1 cs2 t0 frame /\ 0 < i /\ syntax_ok prog /\ code_subset cs1 cs2 /\ (!body. rec = SOME body ==> ?l i cs p1 l1 i1 cs1. compile (dimindex(:'a)) n l i cs body = (p1,l1,i1,cs1) /\ 0 < i /\ syntax_ok_aux body /\ code_subset cs1 cs2 /\ (?md. lookup n t1.code = SOME (1,Seq p1 (Return 0 [0]),md))) /\ (!body. prog = LoopBody body ==> p9 = Return 0 [0] /\ (?md. lookup n t1.code = SOME (1,Seq p1 (Return 0 [0]),md))) /\ get_var 0 t1 = SOME ret_val /\ good_dimindex(:'a) ==> ?t2 res. evaluate (Seq p1 p9,t1) = res /\ case s2 of INR s => res = evaluate (p9,t2) /\ 0 < i1 /\ t2.stack = t1.stack /\ get_var 0 t2 = SOME ret_val /\ state_rel s t2 cs2 t0 frame /\ t2.code = t1.code | INL s => res = evaluate (Call NONE (SOME n) [0] NONE,t2) /\ 0 < i1 /\ t2.stack = t1.stack /\ get_var 0 t2 = SOME ret_val /\ state_rel s t2 cs2 t0 frame /\ t2.code = t1.code -/
theorem compile_thm {α C F β : Type} {t0 : wordSem.state α C F}
    {frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α))}
    (rec : Option word_bignum.mini) (s1 : state α) (prog : word_bignum.mini)
    (s2 : Sum (state α) (state α)) (n l i : Nat)
    (cs : Nat × List (word_bignum.mini × Nat × wordLang.prog))
    (p1 p9 : wordLang.prog) (l1 i1 : Nat)
    (cs1 : Nat × List (word_bignum.mini × Nat × wordLang.prog))
    (cs2 : β × List (word_bignum.mini × Nat × wordLang.prog))
    (t1 : wordSem.state α C F) (ret_val : wordSem.word_loc α) :
    Eval rec s1 prog s2 →
    (word_bignum.compile (HOL.dimindex α) n l i cs prog = (p1,l1,i1,cs1) ∧
      state_rel s1 t1 cs2 t0 frame ∧ 0 < i ∧ syntax_ok prog ∧ code_subset cs1 cs2 ∧
      (∀ body, rec = some body → ∃ l i cs p1 l1 i1 cs1,
        word_bignum.compile (HOL.dimindex α) n l i cs body = (p1,l1,i1,cs1) ∧
        0 < i ∧ syntax_ok_aux body ∧ code_subset cs1 cs2 ∧
        ∃ md, sptree.lookup n t1.code = some (1, wordLang.prog.Seq p1 (wordLang.prog.Return 0 [0]), md)) ∧
      (∀ body, prog = .LoopBody body →
        p9 = wordLang.prog.Return 0 [0] ∧
        ∃ md, sptree.lookup n t1.code = some (1, wordLang.prog.Seq p1 (wordLang.prog.Return 0 [0]), md)) ∧
      wordSem.get_var 0 t1 = some ret_val ∧ misc.good_dimindex α) →
    ∃ t2 res, wordSem.evaluate (wordLang.prog.Seq p1 p9, t1) = res ∧
      (match s2 with
       | .inr s => res = wordSem.evaluate (p9,t2) ∧ 0 < i1 ∧ t2.stack = t1.stack ∧
           wordSem.get_var 0 t2 = some ret_val ∧ state_rel s t2 cs2 t0 frame ∧ t2.code = t1.code
       | .inl s => res = wordSem.evaluate (wordLang.prog.Call none (some n) [0] none,t2) ∧
           0 < i1 ∧ t2.stack = t1.stack ∧ wordSem.get_var 0 t2 = some ret_val ∧
           state_rel s t2 cs2 t0 frame ∧ t2.code = t1.code) := by
  rintro hev ⟨hcomp, hr, hi, ho, hs, hb, hl, h0, hd⟩
  have hm := Aux.M12PartD.k_mono prog (HOL.dimindex α) n l i cs
  have key := Aux.M12PartD.sim (t0 := t0) (β := β) (frame := frame) hd hev n l i cs cs2 t1 ret_val p9 hr hi ho
    (by rw [hcomp]; exact hs)
    (fun body e => by
      obtain ⟨l', i', cs', p', l2, i2, cs3, e1, e2, e3, e4, e5⟩ := hb body e
      refine ⟨l', i', cs', e2, e3, ?_, ?_⟩
      · rw [e1]; exact e4
      · rw [e1]; exact e5)
    (fun body e => by rw [hcomp]; exact hl body e) h0
  rw [hcomp] at key hm
  obtain ⟨t2, k1, k2⟩ := key
  refine ⟨t2, _, rfl, ?_⟩
  cases s2 with
  | inl s => exact ⟨k1.1, Nat.lt_of_lt_of_le hi hm.2, k2.1, k2.2.1.trans h0, k1.2, k2.2.2⟩
  | inr s => exact ⟨k1.1, Nat.lt_of_lt_of_le hi hm.2, k2.1, k2.2.1.trans h0, k1.2, k2.2.2⟩
/- HOL4: !bits k l1 l2 yy5 code xx1 xx2 xx3 xx5. compile bits k l1 l2 yy5 code = (xx1,xx2,xx3,xx5) ==> !x. MEM x (SND xx5) /\ ~MEM x (SND yy5) ==> mini_size (FST x) < mini_size code -/
theorem compile_LESS_mini_size {β : Type} (bits k l1 l2 : Nat)
    (yy5 : Nat × List (word_bignum.mini × Nat × wordLang.prog)) (code : word_bignum.mini)
    (xx1 : wordLang.prog) (xx2 xx3 : Nat)
    (xx5 : Nat × List (word_bignum.mini × Nat × wordLang.prog)) :
    word_bignum.compile bits k l1 l2 yy5 code = (xx1,xx2,xx3,xx5) →
    ∀ x, x ∈ xx5.2 → x ∉ yy5.2 → word_bignum.mini_size x.1 < word_bignum.mini_size code := by
  intro h
  have := Aux.M12PartD.k_size code bits k l1 l2 yy5
  rw [h] at this
  exact this
/- HOL4: !bits k l1 l2 yy5 code xx1 xx2 xx3 xx5. good_code bits yy5 /\ compile bits k l1 l2 yy5 code = (xx1,xx2,xx3,xx5) ==> good_code bits xx5 -/
theorem MEM_compile (bits k l1 l2 : Nat)
    (yy5 xx5 : Nat × List (word_bignum.mini × Nat × wordLang.prog)) (code : word_bignum.mini)
    (xx1 : wordLang.prog) (xx2 xx3 : Nat) :
    good_code bits yy5 ∧ word_bignum.compile bits k l1 l2 yy5 code = (xx1,xx2,xx3,xx5) →
    good_code bits xx5 := by
  rintro ⟨h1, h2⟩
  have := Aux.M12PartD.k_good code bits k l1 l2 yy5 h1
  rw [h2] at this
  exact this
/- HOL4: compile bits k l1 l2 (l,[]) code = (xx1,xx2,xx3,xx5) ==> !prog n p2. MEM (prog,n,p2) (SND xx5) ==> ?cs1 l2 i2 cs2. compile bits n 2 1 cs1 prog = (p2,l2,i2,cs2) /\ code_subset cs2 xx5 -/
theorem compile_NIL_IMP {β : Type} (bits k l1 l2 l : Nat)
    (xx1 : wordLang.prog) (xx2 xx3 : Nat)
    (xx5 : Nat × List (word_bignum.mini × Nat × wordLang.prog)) (code : word_bignum.mini) :
    word_bignum.compile bits k l1 l2 (l,[]) code = (xx1,xx2,xx3,xx5) →
    ∀ prog n p2, (prog,n,p2) ∈ xx5.2 →
      ∃ cs1 l2' i2 cs2, word_bignum.compile bits n 2 1 cs1 prog = (p2,l2',i2,cs2) ∧ code_subset cs2 xx5 := by
  intro h
  have := Aux.M12PartD.k_good code bits k l1 l2 (l,[]) (fun _ _ _ hm => by cases hm)
  rw [h] at this
  exact this
/- HOL4: Corr Skip s (INR s) T -/
theorem Corr_Skip {α : Type} (s : state α) : Corr .Skip s (.inr s) True := by
  intro _
  exact .skip
/- HOL4: Corr p2 s1 s2 q2 ==> Corr p1 s (INR s1) q1 ==> Corr (Seq p1 p2) s s2 (q1 /\ q2) -/
theorem Corr_Seq {α : Type} (p1 p2 : word_bignum.mini) (s s1 : state α)
    (s2 : Sum (state α) (state α)) (q1 q2 : Prop) :
    Corr p2 s1 s2 q2 → Corr p1 s (.inr s1) q1 → Corr (.Seq p1 p2) s s2 (q1 ∧ q2) := by
  intro h2 h1 hq
  exact .seq p1 p2 s1 s2 (h1 hq.1) (h2 hq.2)
/- HOL4: (b ==> Corr p2 s1 s2 q2) ==> Corr p1 s (INR s1) q1 ==> b ==> Corr (Seq p1 p2) s s2 (q1 /\ q2) -/
theorem Corr_Seq_alt {α : Type} (b : Prop) (p1 p2 : word_bignum.mini) (s s1 : state α)
    (s2 : Sum (state α) (state α)) (q1 q2 : Prop) :
    (b → Corr p2 s1 s2 q2) → Corr p1 s (.inr s1) q1 →
    b → Corr (.Seq p1 p2) s s2 (q1 ∧ q2) := by
  intro h2 h1 hb hq
  exact .seq p1 p2 s1 s2 (h1 hq.1) (h2 hb hq.2)
/- HOL4: Corr Continue s (INL s) T -/
theorem Corr_Continue {α : Type} (s : state α) : Corr .Continue s (.inl s) True := by
  intro _
  exact .continue
/- HOL4: Corr (Assign n x) s (INR (reg_write n (SOME (eval_exp s x)) s)) (eval_exp_pre s x) -/
theorem Corr_Assign {α : Type} (n : Nat) (x : wordLang.exp) (s : state α) :
    Corr (.Assign n x) s (.inr (reg_write n (some (eval_exp s x)) s)) (eval_exp_pre s x) := by
  intro h
  exact .assign n x h
/- HOL4: Corr (Delete vs) s (INR (delete_vars vs s)) T -/
theorem Corr_Delete {α : Type} (vs : List Nat) (s : state α) : Corr (.Delete vs) s (.inr (delete_vars vs s)) True := by
  intro _
  exact .delete vs
/- HOL4: Corr (Load r i a) s (INR (reg_write r (SOME (EL (w2n (s.regs ' i)) (s.arrays a))) s)) (i IN FDOM s.regs /\ w2n (s.regs ' i) < LENGTH (s.arrays a)) -/
theorem Corr_Load {α : Type} (r i : Nat) (a : word_bignum.address) (s : state α) :
    Corr (.Load r i a) s (.inr (reg_write r (some (HOL.EL (HOL.w2n (HOL.FAPPLY s.regs i)) (s.arrays a))) s))
      (HOL.FDOM s.regs i ∧ HOL.w2n (HOL.FAPPLY s.regs i) < (s.arrays a).length) := by
  intro h
  obtain ⟨wi, hwi⟩ := (Aux.FDOM_iff s.regs i).mp h.1
  have hwi' : HOL.FAPPLY s.regs i = wi := Aux.FAPPLY_of_look s.regs i wi hwi
  rw [hwi']
  apply Eval.load none r i a wi hwi
  simpa [hwi'] using h.2
/- HOL4: Corr (Store r i) s (INR (array_write Out (LUPDATE (s.regs ' r) (w2n (s.regs ' i)) (s.arrays Out)) s)) (r IN FDOM s.regs /\ i IN FDOM s.regs /\ w2n (s.regs ' i) < LENGTH (s.arrays Out)) -/
theorem Corr_Store {α : Type} (r i : Nat) (s : state α) :
    Corr (.Store r i) s (.inr (array_write .Out (HOL.LUPDATE (HOL.FAPPLY s.regs r) (HOL.w2n (HOL.FAPPLY s.regs i)) (s.arrays .Out)) s))
      (HOL.FDOM s.regs r ∧ HOL.FDOM s.regs i ∧ HOL.w2n (HOL.FAPPLY s.regs i) < (s.arrays .Out).length) := by
  intro h
  obtain ⟨wi, hwi⟩ := (Aux.FDOM_iff s.regs i).mp h.2.1
  obtain ⟨wr, hwr⟩ := (Aux.FDOM_iff s.regs r).mp h.1
  have hwi' : HOL.FAPPLY s.regs i = wi := by
    exact Aux.FAPPLY_of_look s.regs i wi hwi
  have hwr' : HOL.FAPPLY s.regs r = wr := by
    exact Aux.FAPPLY_of_look s.regs r wr hwr
  have hlen : HOL.w2n wi < (s.arrays .Out).length := by
    rw [← hwi']
    exact h.2.2
  rw [hwi', hwr']
  exact .store none r i wi wr hwi hwr hlen
/- HOL4: Corr Swap s (INR (array_write In1 (s.arrays In2) (array_write In2 (s.arrays In1) s))) T -/
theorem Corr_Swap {α : Type} (s : state α) : Corr .Swap s (.inr (array_write .In1 (s.arrays .In2) (array_write .In2 (s.arrays .In1) s))) True := by
  intro _
  exact .swap
/- HOL4: Corr (Add n1 n2 n3 ri1 ri2) s (INR (reg_write n1 (SOME (FST (single_add_word ...))) ...)) (...) -/
theorem Corr_Add {α : Type} (n1 n2 n3 : Nat) (ri1 ri2 : asm.reg_imm) (s : state α) :
    Corr (.Add n1 n2 n3 ri1 ri2) s
      (.inr (reg_write n1 (some (HOL.single_add_word (HOL.FAPPLY s.regs n3) (eval_ri s ri1) (eval_ri s ri2)).1)
        (reg_write n2 (some (HOL.single_add_word (HOL.FAPPLY s.regs n3) (eval_ri s ri1) (eval_ri s ri2)).2) s)))
      (HOL.FDOM s.regs n3 ∧ eval_ri_pre s ri1 ∧ eval_ri_pre s ri2 ∧
       (eval_ri s ri2 ≠ HOL.n2w 0 → eval_ri s ri2 = HOL.n2w 1) ∧ n1 ≠ n2) := by
  intro h
  let z := HOL.single_add_word (HOL.FAPPLY s.regs n3) (eval_ri s ri1) (eval_ri s ri2)
  refine .add n1 n2 n3 ri1 ri2 z.1 z.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ?_
  exact Prod.ext rfl rfl
/- HOL4: Corr (Sub n1 n2 n3 ri1 ri2) s (INR (reg_write n1 (SOME (FST (single_sub_word ...))) ...)) (...) -/
theorem Corr_Sub {α : Type} (n1 n2 n3 : Nat) (ri1 ri2 : asm.reg_imm) (s : state α) :
    Corr (.Sub n1 n2 n3 ri1 ri2) s
      (.inr (reg_write n1 (some (HOL.single_sub_word (HOL.FAPPLY s.regs n3) (eval_ri s ri1) (eval_ri s ri2)).1)
        (reg_write n2 (some (HOL.single_sub_word (HOL.FAPPLY s.regs n3) (eval_ri s ri1) (eval_ri s ri2)).2) s)))
      (HOL.FDOM s.regs n3 ∧ eval_ri_pre s ri1 ∧ eval_ri_pre s ri2 ∧
       (eval_ri s ri2 ≠ HOL.n2w 0 → eval_ri s ri2 = HOL.n2w 1) ∧ n1 ≠ n2) := by
  intro h
  let z := HOL.single_sub_word (HOL.FAPPLY s.regs n3) (eval_ri s ri1) (eval_ri s ri2)
  refine .sub n1 n2 n3 ri1 ri2 z.1 z.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 ?_
  exact Prod.ext rfl rfl
/- HOL4: Corr (Mul n1 n2 n3 n4) s (INR (...)) (n3 IN FDOM s.regs /\ n4 IN FDOM s.regs /\ n1 <> n2) -/
theorem Corr_Mul {α : Type} (n1 n2 n3 n4 : Nat) (s : state α) :
    Corr (.Mul n1 n2 n3 n4) s
      (.inr (reg_write n1 (some (HOL.single_mul (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.n2w 0)).1)
        (reg_write n2 (some (HOL.single_mul (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.n2w 0)).2) s)))
      (HOL.FDOM s.regs n3 ∧ HOL.FDOM s.regs n4 ∧ n1 ≠ n2) := by
  intro h
  exact .mul n1 n2 n3 n4 h.1 h.2.1 h.2.2
/- HOL4: Corr (Div n1 n2 n3 n4 n5) s (INR (...)) (...) -/
theorem Corr_Div {α : Type} (n1 n2 n3 n4 n5 : Nat) (s : state α) :
    Corr (.Div n1 n2 n3 n4 n5) s
      (.inr (reg_write n1 (some (HOL.single_div (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)).1)
        (reg_write n2 (some (HOL.single_div (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)).2) s)))
      (HOL.FDOM s.regs n3 ∧ HOL.FDOM s.regs n4 ∧ HOL.FDOM s.regs n5 ∧ n1 ≠ n2 ∧
       HOL.single_div_pre (HOL.FAPPLY s.regs n3) (HOL.FAPPLY s.regs n4) (HOL.FAPPLY s.regs n5)) := by
  intro h
  exact .div n1 n2 n3 n4 n5 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
/- HOL4: Corr p1 s f1 q1 /\ Corr p2 s f2 q2 ==> Corr (If c r ri p1 p2) s (if word_cmp c (eval_exp s (Var r)) (eval_ri s ri) then f1 else f2) (r IN FDOM s.regs /\ eval_ri_pre s ri /\ if word_cmp c (eval_exp s (Var r)) (eval_ri s ri) then q1 else q2) -/
theorem Corr_If {α : Type} (c : asm.cmp) (r : Nat) (ri : asm.reg_imm)
    (p1 p2 : word_bignum.mini) (s : state α) (f1 f2 : Sum (state α) (state α)) (q1 q2 : Prop) :
    Corr p1 s f1 q1 ∧ Corr p2 s f2 q2 →
    Corr (.If c r ri p1 p2) s (if cmp_words c (eval_exp s (.Var r)) (eval_ri s ri) then f1 else f2)
      (HOL.FDOM s.regs r ∧ eval_ri_pre s ri ∧ if cmp_words c (eval_exp s (.Var r)) (eval_ri s ri) then q1 else q2) := by
  rintro ⟨h1,h2⟩ h
  rcases h with ⟨hr,hri,hq⟩
  by_cases hc : cmp_words c (eval_exp s (.Var r)) (eval_ri s ri)
  · simp [hc] at hq ⊢
    have he : Eval none s (if cmp_words c (eval_exp s (.Var r)) (eval_ri s ri) then p1 else p2) f1 := by
      simpa [hc] using h1 hq
    simpa [hc] using (.if_ none c r ri p1 p2 f1 hr hri he :
      Eval none s (.If c r ri p1 p2) f1)
  · simp [hc] at hq ⊢
    have he : Eval none s (if cmp_words c (eval_exp s (.Var r)) (eval_ri s ri) then p1 else p2) f2 := by
      simpa [hc] using h2 hq
    simpa [hc] using (.if_ none c r ri p1 p2 f2 hr hri he :
      Eval none s (.If c r ri p1 p2) f2)
/- HOL4: (!s. Corr p s (f s) (q s)) ==> !s. Corr (LoopBody p) s (INR (SHORT_TAILREC (loop_app f q) s)) (SHORT_TAILREC_PRE (loop_app f q) s) -/
theorem Corr_LoopBody {α : Type} (p : word_bignum.mini) (f : state α → Sum (state α) (state α)) (q : state α → Prop) :
    (∀ s, Corr p s (f s) (q s)) → ∀ s, Corr (.LoopBody p) s (.inr (tailrec.SHORT_TAILREC (loop_app f q) s)) (tailrec.SHORT_TAILREC_PRE (loop_app f q) s) := by
  intro h s hp
  refine Aux.M12PartD.pre_induct (P := fun s => Eval none s (.LoopBody p) (.inr (tailrec.SHORT_TAILREC (loop_app f q) s))) ?_ s hp
  intro t h1 h2
  cases hf : f t with
  | inr z =>
    have e : loop_app f q t = (.inr z, q t) := by simp [loop_app, hf]
    rw [e] at h1
    rw [Aux.M12PartD.st_inr (z := z) (by rw [e])]
    exact .loop_body p z (hf ▸ h t h1)
  | inl z =>
    have e : loop_app f q t = (.inl (dec_clock z), q t ∧ z.clock ≠ 0) := by simp [loop_app, hf]
    rw [e] at h1
    rw [Aux.M12PartD.st_inl (t' := dec_clock z) (by rw [e])]
    exact .loop_continue p z _ (hf ▸ h t h1.1) h1.2 (h2 _ (by rw [e]))
/- HOL4: (!s. Corr (LoopBody p) s (INR (f s)) (q s)) ==> Corr (Loop F vs p) s (INR (f (delete_vars vs (dec_clock s)))) (q (delete_vars vs (dec_clock s)) /\ s.clock <> 0) -/
theorem Corr_Loop_lemma {α : Type} (p : word_bignum.mini) (vs : List Nat) (s : state α) (f : state α → state α) (q : state α → Prop) :
    (∀ s, Corr (.LoopBody p) s (.inr (f s)) (q s)) →
    Corr (.Loop False vs p) s (.inr (f (delete_vars vs (dec_clock s)))) (q (delete_vars vs (dec_clock s)) ∧ s.clock ≠ 0) := by
  intro h hq
  exact .loop False vs p _ (by simpa using h _ hq.1) hq.2
/- HOL4: Corr p s f q ==> !f' q'. (q' ==> (f = INR f') /\ q) ==> Corr p s (INR f') q' -/
theorem Corr_STRENGTHEN_TERM {α : Type} (p : word_bignum.mini) (s : state α) (f : Sum (state α) (state α)) (q : Prop) :
    Corr p s f q → ∀ f' q', (q' → f = .inr f' ∧ q) → Corr p s (.inr f') q' := by
  intro h f' q' hq' hp
  rw [← (hq' hp).1]
  exact h (hq' hp).2
/- HOL4: dec_clock s = clock_write (s.clock - 1) s -/
theorem dec_clock_thm {α : Type} (s : state α) : dec_clock s = clock_write (s.clock - 1) s := by rfl
/- HOL4: array_write n (s.arrays n) s = s -/
theorem array_write_cancel {α : Type} (n : word_bignum.address) (s : state α) : array_write n (s.arrays n) s = s := by
  cases s with
  | mk regs arrays clock =>
    change state.mk regs (HOL.UPDATE n (arrays n) arrays) clock = state.mk regs arrays clock
    apply congrArg (fun a : word_bignum.address → List (HOL.word α) => state.mk regs a clock)
    funext m
    by_cases h : n = m
    · simp [array_write, HOL.UPDATE, h]
    · simp [array_write, HOL.UPDATE, h, Ne.symm h]
/- HOL4: (n IN FDOM s.regs ==> reg_write n (SOME (s.regs ' n)) s = s) /\ (~(n IN FDOM s.regs) ==> reg_write n NONE s = s) -/
theorem reg_write_cancel {α : Type} (n : Nat) (s : state α) :
    (HOL.FDOM s.regs n → reg_write n (some (HOL.FAPPLY s.regs n)) s = s) ∧
    (¬ HOL.FDOM s.regs n → reg_write n none s = s) := by
  constructor
  · intro hn
    obtain ⟨v, hv⟩ := (Aux.FDOM_iff s.regs n).mp hn
    have hv' : HOL.FAPPLY s.regs n = v := Aux.FAPPLY_of_look _ _ _ hv
    have hregs : HOL.FUPDATE s.regs (n, HOL.FAPPLY s.regs n) = s.regs := by
      apply Aux.fmap_ext
      intro m
      rw [Aux.look_FUPDATE]
      by_cases hm : m = n
      · subst m; simp [hv, hv']
      · simp [hm]
    cases s
    simp [reg_write, hregs]
  · intro hn
    have hregs : HOL.fdomsub s.regs n = s.regs := by
      apply Aux.fmap_ext
      intro m
      simp [HOL.fdomsub, Aux.look_DRESTRICT, HOL.COMPL, HOL.INSERT, HOL.EMPTY]
      by_cases hm : m = n
      · subst m
        cases hl : s.regs.look n <;> simp [HOL.FDOM, hl] at hn ⊢
      · simp [hm]
    cases s
    simp [reg_write, hregs]
/- HOL4: (s0 = s1) <=> s0.clock = s1.clock /\ FDOM s0.regs = FDOM s1.regs /\ (!n. n IN FDOM s0.regs ==> s0.regs ' n = s1.regs ' n) /\ (!n. s0.arrays n = s1.arrays n) -/
theorem state_eq_lemma {α : Type} (s0 s1 : state α) :
    s0 = s1 ↔ s0.clock = s1.clock ∧ HOL.FDOM s0.regs = HOL.FDOM s1.regs ∧
      (∀ n, HOL.FDOM s0.regs n → HOL.FAPPLY s0.regs n = HOL.FAPPLY s1.regs n) ∧
      (∀ n, s0.arrays n = s1.arrays n) := by
  constructor
  · intro h
    subst s1
    simp
  · rintro ⟨hclock, hdom, happly, harr⟩
    cases s0 with
    | mk regs0 arr0 clock0 =>
      cases s1 with
      | mk regs1 arr1 clock1 =>
        have hregs : regs0 = regs1 := by
          apply Aux.fmap_ext
          intro n
          cases h0 : regs0.look n with
          | none =>
            cases h1 : regs1.look n with
            | none => rfl
            | some v1 =>
              exfalso
              have hd1 : HOL.FDOM regs1 n := by simp [HOL.FDOM, h1]
              have hd0 : HOL.FDOM regs0 n := by simpa [hdom] using hd1
              simp [HOL.FDOM, h0] at hd0
          | some v0 =>
            cases h1 : regs1.look n with
            | none =>
              exfalso
              have hd0 : HOL.FDOM regs0 n := by simp [HOL.FDOM, h0]
              have hd1 : HOL.FDOM regs1 n := by simpa [hdom] using hd0
              simp [HOL.FDOM, h1] at hd1
            | some v1 =>
              have hv := happly n (by simp [HOL.FDOM, h0])
              simpa [HOL.FAPPLY, h0, h1] using hv
        have harr' : arr0 = arr1 := funext harr
        cases hregs
        cases harr'
        simp_all
/- HOL4: (clock_write n s).regs = s.regs /\ (clock_write n s).arrays = s.arrays /\ (clock_write n s).clock = n -/
theorem clock_write_simp {α : Type} (n : Nat) (s : state α) :
    (clock_write n s).regs = s.regs ∧ (clock_write n s).arrays = s.arrays ∧ (clock_write n s).clock = n := by simp [clock_write]
/- HOL4: (dec_clock s).regs = s.regs /\ (dec_clock s).arrays = s.arrays /\ (dec_clock s).clock = s.clock - 1 -/
theorem dec_clock_write_simp {α : Type} (s : state α) :
    (dec_clock s).regs = s.regs ∧ (dec_clock s).arrays = s.arrays ∧ (dec_clock s).clock = s.clock - 1 := by simp [dec_clock]
/- HOL4: (reg_write n NONE s).regs = s.regs \\ n /\ (reg_write n (SOME w) s).regs = s.regs |+ (n,w) /\ (reg_write n v s).arrays = s.arrays /\ (reg_write n v s).clock = s.clock -/
theorem reg_write_simp {α : Type} (n : Nat) (v : Option (HOL.word α)) (s : state α) :
    (reg_write n none s).regs = HOL.fdomsub s.regs n ∧
    (match v with | some w => (reg_write n (some w) s).regs = HOL.FUPDATE s.regs (n,w) | none => True) ∧
    (reg_write n v s).arrays = s.arrays ∧ (reg_write n v s).clock = s.clock := by
  cases v <;> simp [reg_write]
/- HOL4: (reg_write n NONE s).regs ' m = if n = m then FEMPTY ' m else s.regs ' m /\ (reg_write n (SOME w) s).regs ' m = if n = m then w else s.regs ' m /\ FDOM ... -/
theorem reg_write_simp_alt {α : Type} (n m : Nat) (w : HOL.word α) (s : state α) :
    HOL.FAPPLY (reg_write n none s).regs m = (if n = m then HOL.FAPPLY HOL.FEMPTY m else HOL.FAPPLY s.regs m) ∧
    HOL.FAPPLY (reg_write n (some w) s).regs m = (if n = m then w else HOL.FAPPLY s.regs m) ∧
    HOL.FDOM (reg_write n none s).regs = HOL.DELETE (HOL.FDOM s.regs) n ∧
    HOL.FDOM (reg_write n (some w) s).regs = HOL.INSERT n (HOL.FDOM s.regs) := by
  have h1 : ∀ k, (reg_write n none s).regs.look k = if k = n then none else s.regs.look k :=
    fun k => (Aux.M12PartD.g_look_domsub _ _ k).trans (by congr)
  have h2 : ∀ k, (reg_write n (some w) s).regs.look k = if k = n then some w else s.regs.look k :=
    fun k => (Aux.look_FUPDATE _ _ k).trans (by congr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HOL.FAPPLY; rw [h1]
    by_cases h : n = m
    · subst h; simp [HOL.FEMPTY]
    · simp [h, Ne.symm h]
  · unfold HOL.FAPPLY; rw [h2]
    by_cases h : n = m
    · subst h; simp
    · simp [h, Ne.symm h]
  · funext k; unfold HOL.FDOM HOL.DELETE; rw [h1]
    by_cases h : k = n <;> simp [h]
  · funext k; unfold HOL.FDOM HOL.INSERT; rw [h2]
    by_cases h : k = n <;> simp [h]
/- HOL4: (array_write n w s).regs = s.regs /\ (array_write n w s).arrays = (n =+ w) s.arrays /\ (array_write n w s).clock = s.clock -/
theorem array_write_simp {α : Type} (n : word_bignum.address) (w : List (HOL.word α)) (s : state α) :
    (array_write n w s).regs = s.regs ∧ (array_write n w s).arrays = HOL.UPDATE n w s.arrays ∧
    (array_write n w s).clock = s.clock := by simp [array_write]
/- HOL4: !vs. (delete_vars vs s).clock = s.clock /\ (delete_vars vs s).arrays = s.arrays /\ FLOOKUP (delete_vars vs s).regs n = if MEM n vs then NONE else FLOOKUP s.regs n /\ (n IN FDOM (delete_vars vs s).regs = if MEM n vs then F else n IN FDOM s.regs) -/
theorem delete_vars_simp {α : Type} (vs : List Nat) (n : Nat) (s : state α) :
    (delete_vars vs s).clock = s.clock ∧ (delete_vars vs s).arrays = s.arrays ∧
    HOL.FLOOKUP (delete_vars vs s).regs n = (if n ∈ vs then none else HOL.FLOOKUP s.regs n) ∧
    (HOL.FDOM (delete_vars vs s).regs n ↔ if n ∈ vs then False else HOL.FDOM s.regs n) := by
  exact Aux.M12PartD.g_delete_simp vs n s
/- HOL4: FLOOKUP (f \\ n) m = if m = n then NONE else FLOOKUP f m -/
theorem FLOOKUP_DOMSUB {κ α : Type} (f : HOL.fmap κ α) (n m : κ) :
    HOL.FLOOKUP (HOL.fdomsub f n) m = (if m = n then none else HOL.FLOOKUP f m) := by
  simp [HOL.fdomsub, HOL.FLOOKUP, Aux.look_DRESTRICT, HOL.COMPL, HOL.INSERT, HOL.EMPTY]
/- HOL4: !v n. FLOOKUP s.regs n = SOME v ==> n IN FDOM s.regs <=> T -/
theorem reg_read_lemma1 {α : Type} (s : state α) (v : HOL.word α) (n : Nat) :
    HOL.FLOOKUP s.regs n = some v → (HOL.FDOM s.regs n ↔ True) := by
  intro h
  have hl : s.regs.look n = some v := h
  exact ⟨fun _ => True.intro, fun _ => (Aux.FDOM_iff _ _).2 ⟨v, hl⟩⟩
/- HOL4: !v n. FLOOKUP s.regs n = SOME v ==> s.regs ' n = v -/
theorem reg_read_lemma2 {α : Type} (s : state α) (v : HOL.word α) (n : Nat) :
    HOL.FLOOKUP s.regs n = some v → HOL.FAPPLY s.regs n = v := by
  intro h
  exact Aux.FAPPLY_of_look _ _ _ h
/- HOL4: !v n. s.arrays n = v ==> s.arrays n = v -/
theorem array_read_lemma {α : Type} (s : state α) (v : List (HOL.word α)) (n : word_bignum.address) :
    s.arrays n = v → s.arrays n = v := by intro h; exact h
/- HOL4: s.clock = l ==> s.clock = l -/
theorem clock_read_lemma {α : Type} (s : state α) (l : Nat) : s.clock = l → s.clock = l := by intro h; exact h
/- HOL4: (b ==> Corr code s f p) <=> Corr code s f (b /\ p) -/
theorem Corr_move_pre {α : Type} (b : Prop) (code : word_bignum.mini) (s : state α)
    (f : Sum (state α) (state α)) (p : Prop) :
    (b → Corr code s f p) ↔ Corr code s f (b ∧ p) := by
  constructor
  · intro h hp
    exact h hp.1 hp.2
  · intro h hb hp
    exact h ⟨hb, hp⟩
/- HOL4: loop_app f g x = (INR t,T) <=> f x = INR t /\ g x /\ loop_app f g x = (INL t,T) <=> ?x'. f x = INL x' /\ dec_clock x' = t /\ g x /\ x'.clock <> 0 -/
theorem loop_app_EQ {α β : Type} (f : β → Sum (state α) (state α)) (g : β → Prop) (x : β) (t : state α) :
    (loop_app f g x = (.inr t, True) ↔ f x = .inr t ∧ g x) ∧
    (loop_app f g x = (.inl t, True) ↔ ∃ x', f x = .inl x' ∧ dec_clock x' = t ∧ g x ∧ x'.clock ≠ 0) := by
  cases hf : f x <;> simp [loop_app, hf]
/- HOL4: mc_single_mul_pre (...) /\ ... /\ mc_cmp2_pre (...) -/
theorem true_pres {α : Type} (r0 r1 r2 r3 r4 r6 r7 r8 r9 r10 r11 : HOL.word α)
    (xs ys : List (HOL.word α)) :
    mc_multiword.mc_single_mul_pre (r0,r1,r2) ∧ mc_multiword.mc_mul_by_single2_pre (r6,r7,r8) ∧
    mc_multiword.mc_cmp3_pre (r1,r2,r3,r9,r10,r11) ∧ mc_multiword.mc_cmp_mul2_pre (r6,r7,r8,r9,r10,r11) ∧
    mc_multiword.mc_cmp2_pre (r0,r2,r10,r11) ∧ mc_multiword.mc_adj_cmp_pre (r0,r3,r8) ∧
    mc_multiword.mc_idiv_mod_header_pre (r6,r11) ∧ mc_multiword.mc_iadd1_pre (r1,r2,xs,ys) ∧
    mc_multiword.mc_iadd2_pre (r1,r2,r3,r4,xs,ys) ∧ mc_multiword.mc_iadd3_pre (r1,xs,ys) ∧
    mc_multiword.mc_isub_flip_pre (r1,r2) ∧ mc_multiword.mc_imul1_pre (r10,r11) ∧
    mc_multiword.mc_sub1_pre r6 ∧ mc_multiword.mc_cmp2_pre (r0,r2,r10,r11) := by
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, Aux.M12PartD.iadd1_pre _ _,
    Aux.M12PartD.iadd2_pre _ _ _ _, Aux.M12PartD.iadd3_pre _, trivial, Aux.M12PartD.imul1_pre _ _, trivial, trivial⟩
/- HOL4: single_add_word x1 x2 x3 = (y1,y2) ==> y2 <> 0w ==> y2 = 1w -/
theorem single_add_word_imp_0_1 {α : Type} (x1 x2 x3 y1 y2 : HOL.word α) :
    HOL.single_add_word x1 x2 x3 = (y1,y2) → y2 ≠ HOL.n2w 0 → y2 = HOL.n2w 1 := by
  intro h hy
  simp [HOL.single_add_word, HOL.single_add, HOL.b2w] at h
  rcases h with ⟨_, h⟩
  split at h <;> split at h <;> simp_all [HOL.n2w, HOL.dimword, HOL.dimindex]

end word_bignumProof

/-! Helper layer for the `mc_*_corr_thm` theorems: triples over abstract machine states, a symbolic
execution tactic, one triple for each program, and the step from a triple to `Corr`. -/
namespace Aux.M12PartD
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc word_bignumProof

/-! abstract machine states -/

structure Ab (α : Type) where
  f : Nat → Option (HOL.word α)
  xs : List (HOL.word α)
  ys : List (HOL.word α)
  zs : List (HOL.word α)
  c : Nat

def abs {α : Type} (s : state α) : Ab α :=
  ⟨s.regs.look, s.arrays .In1, s.arrays .In2, s.arrays .Out, s.clock⟩

theorem abs_inj {α : Type} {s t : state α} (h : abs s = abs t) : s = t := by
  cases s with
  | mk r a c =>
  cases t with
  | mk r' a' c' =>
    simp only [abs, Ab.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hr : r = r' := _root_.Aux.fmap_ext (fun x => congrFun h1 x)
    have ha : a = a' := by funext x; cases x <;> assumption
    subst hr; subst ha; subst h5; rfl

def wr {α : Type} (k : Nat) (v : Option (HOL.word α)) (f : Nat → Option (HOL.word α)) :
    Nat → Option (HOL.word α) := fun n => bif Nat.beq n k then v else f n

def del {α : Type} : List Nat → (Nat → Option (HOL.word α)) → (Nat → Option (HOL.word α))
  | [], f => f
  | v :: vs, f => wr v none (del vs f)

theorem wr_ite {α : Type} (k : Nat) (v : Option (HOL.word α)) (f : Nat → Option (HOL.word α)) (n : Nat) :
    wr k v f n = if n = k then v else f n := by
  unfold wr
  by_cases h : n = k
  · subst h; simp
  · have : Nat.beq n k = false := by
      cases hb : Nat.beq n k with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
    simp [this, h]

theorem abs_reg_some {α : Type} (k : Nat) (v : HOL.word α) (s : state α) :
    abs (reg_write k (some v) s) = {abs s with f := wr k (some v) (abs s).f} := by
  simp only [abs, reg_write, Ab.mk.injEq, and_true]
  funext n
  rw [wr_ite, _root_.Aux.look_FUPDATE]
  by_cases h : n = k <;> simp [h]

theorem abs_reg_none {α : Type} (k : Nat) (s : state α) :
    abs (reg_write k none s) = {abs s with f := wr k none (abs s).f} := by
  simp only [abs, reg_write, Ab.mk.injEq, and_true]
  funext n
  rw [wr_ite]
  refine (FLOOKUP_DOMSUB s.regs k n).trans ?_
  by_cases h : n = k <;> simp [h, HOL.FLOOKUP]

theorem abs_delete {α : Type} (vs : List Nat) (s : state α) :
    abs (delete_vars vs s) = {abs s with f := del vs (abs s).f} := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [delete_vars, abs_reg_none, ih]; rfl

theorem abs_dec {α : Type} (s : state α) :
    abs (dec_clock s) = {abs s with c := (abs s).c - 1} := rfl

theorem abs_clock {α : Type} (l : Nat) (s : state α) :
    abs (clock_write l s) = {abs s with c := l} := rfl

theorem abs_out {α : Type} (l : List (HOL.word α)) (s : state α) :
    abs (array_write .Out l s) = {abs s with zs := l} := by
  simp [abs, array_write, HOL.UPDATE]
theorem abs_in1 {α : Type} (l : List (HOL.word α)) (s : state α) :
    abs (array_write .In1 l s) = {abs s with xs := l} := by
  simp [abs, array_write, HOL.UPDATE]
theorem abs_in2 {α : Type} (l : List (HOL.word α)) (s : state α) :
    abs (array_write .In2 l s) = {abs s with ys := l} := by
  simp [abs, array_write, HOL.UPDATE]

/-! constants -/

theorem Num_ofNat (n : Nat) : HOL.Num (n : Int) = n := by
  have h : ∃ m : Nat, (if (0:Int) ≤ (n:Int) then (n:Int) = (m:Int) else (n:Int) = -(m:Int)) :=
    ⟨n, by simp⟩
  have := Classical.epsilon_spec h
  rw [if_pos (Int.natCast_nonneg n)] at this
  exact (Int.ofNat.inj this).symm

theorem i2w_ofNat {α : Type} (n : Nat) : (HOL.i2w (n : Int) : HOL.word α) = HOL.n2w n := by
  unfold HOL.i2w
  rw [if_neg (by omega), Num_ofNat]

def cst {α : Type} (w : Int) : HOL.word α := HOL.i2w w
theorem cst0 {α : Type} : (cst 0 : HOL.word α) = HOL.n2w 0 := i2w_ofNat 0
theorem cst1 {α : Type} : (cst 1 : HOL.word α) = HOL.n2w 1 := i2w_ofNat 1
theorem cst2 {α : Type} : (cst 2 : HOL.word α) = HOL.n2w 2 := i2w_ofNat 2
theorem cst4 {α : Type} : (cst 4 : HOL.word α) = HOL.n2w 4 := i2w_ofNat 4
theorem cst5 {α : Type} : (cst 5 : HOL.word α) = HOL.n2w 5 := i2w_ofNat 5

theorem dimindex_pos (α : Type) : 0 < HOL.dimindex α := by
  unfold HOL.dimindex; split <;> omega

theorem w2n_one {α : Type} : HOL.w2n (HOL.i2w (Int.ofNat 1) : HOL.word α) = 1 := by
  have h : (HOL.i2w (Int.ofNat 1) : HOL.word α) = HOL.n2w 1 := i2w_ofNat 1
  rw [h]
  show (BitVec.ofNat _ 1).toNat = 1
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp (dimindex_pos α)))

/-- Expression evaluation on register files. -/
def ev {α : Type} (f : Nat → Option (HOL.word α)) : wordLang.exp → Option (HOL.word α)
  | .Const w => some (cst w)
  | .Var v => f v
  | .Op .Add [x,y] => match ev f x, ev f y with | some a, some b => some (a + b) | _, _ => none
  | .Op .Sub [x,y] => match ev f x, ev f y with | some a, some b => some (a - b) | _, _ => none
  | .Op .And [x,y] => match ev f x, ev f y with | some a, some b => some (a &&& b) | _, _ => none
  | .Op .Xor [x,y] => match ev f x, ev f y with | some a, some b => some (a ^^^ b) | _, _ => none
  | .Shift .Lsl x (.Const (.ofNat 1)) => match ev f x with | some a => some (a <<< 1) | _ => none
  | .Shift .Lsr x (.Const (.ofNat 1)) => match ev f x with | some a => some (a >>> 1) | _ => none
  | _ => none

theorem ev_sound {α : Type} (s : state α) (e : wordLang.exp) :
    ∀ v, ev s.regs.look e = some v → eval_exp_pre s e ∧ eval_exp s e = v := by
  fun_induction ev s.regs.look e with
  | case1 w => intro v h; exact ⟨trivial, Option.some.inj h⟩
  | case2 x =>
    intro v h
    exact ⟨(_root_.Aux.FDOM_iff _ _).2 ⟨v, h⟩, _root_.Aux.FAPPLY_of_look _ _ _ h⟩
  | case3 x y a b h1 h2 ih1 ih2 | case5 x y a b h1 h2 ih1 ih2 | case7 x y a b h1 h2 ih1 ih2
  | case9 x y a b h1 h2 ih1 ih2 =>
    intro v h
    obtain ⟨p1, e1⟩ := ih1 _ (by assumption)
    obtain ⟨p2, e2⟩ := ih2 _ (by assumption)
    refine ⟨⟨p1, p2⟩, ?_⟩
    rw [← Option.some.inj h, ← e1, ← e2]; rfl
  | case11 x a h1 ih1 | case13 x a h1 ih1 =>
    intro v h
    obtain ⟨p1, e1⟩ := ih1 _ h1
    refine ⟨⟨p1, trivial, ?_⟩, ?_⟩
    · show HOL.w2n (HOL.i2w (Int.ofNat 1) : HOL.word α) < 32
      rw [w2n_one]; decide
    · rw [← Option.some.inj h, ← e1]
      show _ = _
      simp only [eval_exp]
      rw [w2n_one]
  | _ => intro v h; simp at h

def rv {α : Type} (f : Nat → Option (HOL.word α)) : reg_imm → Option (HOL.word α)
  | .Reg r => f r
  | .Imm w => some (cst w)

theorem rv_sound {α : Type} (s : state α) (r : reg_imm) (v : HOL.word α)
    (h : rv s.regs.look r = some v) : eval_ri_pre s r ∧ eval_ri s r = v := by
  cases r with
  | Reg r => exact ⟨(_root_.Aux.FDOM_iff _ _).2 ⟨v, h⟩, _root_.Aux.FAPPLY_of_look _ _ _ h⟩
  | Imm w => exact ⟨trivial, Option.some.inj h⟩

/-! weakest-precondition style triples -/

def AWP {α : Type} (p : word_bignum.mini) (a : Ab α) (Q C : Ab α → Prop) : Prop :=
  ∀ s : state α, abs s = a → ∃ r, Eval none s p r ∧
    match r with | .inr t => Q (abs t) | .inl t => C (abs t)

variable {α : Type} {Q C : Ab α → Prop} {f : Nat → Option (HOL.word α)}
  {xs ys zs : List (HOL.word α)} {c : Nat}

theorem AWP_skip (h : Q ⟨f,xs,ys,zs,c⟩) : AWP .Skip ⟨f,xs,ys,zs,c⟩ Q C :=
  fun _ hs => ⟨_, .skip, by rw [← hs] at h; exact h⟩

theorem AWP_continue (h : C ⟨f,xs,ys,zs,c⟩) : AWP .Continue ⟨f,xs,ys,zs,c⟩ Q C :=
  fun _ hs => ⟨_, .continue, by rw [← hs] at h; exact h⟩

theorem AWP_seq {p q : word_bignum.mini} {a : Ab α}
    (h : AWP p a (fun b => AWP q b Q C) (fun _ => False)) : AWP (.Seq p q) a Q C := by
  intro s hs
  obtain ⟨r, he, hr⟩ := h s hs
  cases r with
  | inl t => exact hr.elim
  | inr t =>
    obtain ⟨r', he', hr'⟩ := hr t rfl
    exact ⟨r', .seq _ _ _ _ he he', hr'⟩

theorem AWP_mono {p : word_bignum.mini} {a : Ab α} {Q' C' : Ab α → Prop}
    (h : AWP p a Q' C') (hQ : ∀ b, Q' b → Q b) (hC : ∀ b, C' b → C b) : AWP p a Q C := by
  intro s hs
  obtain ⟨r, he, hr⟩ := h s hs
  refine ⟨r, he, ?_⟩
  cases r with
  | inl t => exact hC _ hr
  | inr t => exact hQ _ hr

theorem AWP_assign {n : Nat} {e : wordLang.exp} {q : word_bignum.mini} {v : HOL.word α}
    (h1 : ev f e = some v) (h : AWP q ⟨wr n (some v) f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Assign n e) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  obtain ⟨hp, he⟩ := ev_sound s e v (by rw [hf]; exact h1)
  refine ⟨_, .assign n e hp, ?_⟩
  show AWP q (abs (reg_write n (some (eval_exp s e)) s)) Q C
  rw [he, abs_reg_some, hs]; exact h

theorem AWP_delete {vs : List Nat} {q : word_bignum.mini}
    (h : AWP q ⟨del vs f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Delete vs) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  refine ⟨_, .delete vs, ?_⟩
  show AWP q (abs (delete_vars vs s)) Q C
  rw [abs_delete, hs]; exact h

theorem AWP_swap {q : word_bignum.mini} (h : AWP q ⟨f,ys,xs,zs,c⟩ Q C) :
    AWP (.Seq .Swap q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  refine ⟨_, .swap, ?_⟩
  show AWP q (abs (array_write .In1 (s.arrays .In2) (array_write .In2 (s.arrays .In1) s))) Q C
  have h1 : s.arrays .In1 = xs := congrArg Ab.xs hs
  have h2 : s.arrays .In2 = ys := congrArg Ab.ys hs
  rw [abs_in1, abs_in2, hs, h1, h2]; exact h

theorem AWP_load_aux {r i : Nat} {a : word_bignum.address} {q : word_bignum.mini} {w : HOL.word α}
    {arr : List (HOL.word α)}
    (ha : ∀ s : state α, abs s = ⟨f,xs,ys,zs,c⟩ → s.arrays a = arr)
    (h1 : f i = some w) (h2 : HOL.w2n w < arr.length)
    (h : AWP q ⟨wr r (some (HOL.EL (HOL.w2n w) arr)) f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Load r i a) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  have hl : HOL.FLOOKUP s.regs i = some w := by rw [← h1, ← hf]; rfl
  refine ⟨_, .load none r i a w hl (by rw [ha s hs]; exact h2), ?_⟩
  show AWP q (abs (reg_write r (some (HOL.EL (HOL.w2n w) (s.arrays a))) s)) Q C
  rw [ha s hs, abs_reg_some, hs]; exact h

theorem AWP_load1 {r i : Nat} {q : word_bignum.mini} {w : HOL.word α}
    (h1 : f i = some w) (h2 : HOL.w2n w < xs.length)
    (h : AWP q ⟨wr r (some (HOL.EL (HOL.w2n w) xs)) f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Load r i .In1) q) ⟨f,xs,ys,zs,c⟩ Q C :=
  AWP_load_aux (fun _ hs => congrArg Ab.xs hs) h1 h2 h
theorem AWP_load2 {r i : Nat} {q : word_bignum.mini} {w : HOL.word α}
    (h1 : f i = some w) (h2 : HOL.w2n w < ys.length)
    (h : AWP q ⟨wr r (some (HOL.EL (HOL.w2n w) ys)) f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Load r i .In2) q) ⟨f,xs,ys,zs,c⟩ Q C :=
  AWP_load_aux (fun _ hs => congrArg Ab.ys hs) h1 h2 h
theorem AWP_load3 {r i : Nat} {q : word_bignum.mini} {w : HOL.word α}
    (h1 : f i = some w) (h2 : HOL.w2n w < zs.length)
    (h : AWP q ⟨wr r (some (HOL.EL (HOL.w2n w) zs)) f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Load r i .Out) q) ⟨f,xs,ys,zs,c⟩ Q C :=
  AWP_load_aux (fun _ hs => congrArg Ab.zs hs) h1 h2 h

theorem AWP_store {r i : Nat} {q : word_bignum.mini} {w v : HOL.word α}
    (h1 : f i = some w) (h0 : f r = some v) (h2 : HOL.w2n w < zs.length)
    (h : AWP q ⟨f,xs,ys,HOL.LUPDATE v (HOL.w2n w) zs,c⟩ Q C) :
    AWP (.Seq (.Store r i) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  have hz : s.arrays .Out = zs := congrArg Ab.zs hs
  have hl : HOL.FLOOKUP s.regs i = some w := by rw [← h1, ← hf]; rfl
  have hl' : HOL.FLOOKUP s.regs r = some v := by rw [← h0, ← hf]; rfl
  refine ⟨_, .store none r i w v hl hl' (by rw [hz]; exact h2), ?_⟩
  show AWP q (abs (array_write .Out (HOL.LUPDATE v (HOL.w2n w) (s.arrays .Out)) s)) Q C
  rw [hz, abs_out, hs]; exact h

theorem fdom_look {s : state α} {n : Nat} {v : HOL.word α} (h : s.regs.look n = some v) :
    HOL.FDOM s.regs n ∧ HOL.FAPPLY s.regs n = v :=
  ⟨(_root_.Aux.FDOM_iff _ _).2 ⟨v, h⟩, _root_.Aux.FAPPLY_of_look _ _ _ h⟩

theorem AWP_add {n1 n2 n3 : Nat} {r4 r5 : reg_imm} {q : word_bignum.mini} {a b d x y : HOL.word α}
    (h3 : f n3 = some a) (h4 : rv f r4 = some b) (h5 : rv f r5 = some d) (hn : n1 ≠ n2)
    (he : HOL.single_add_word a b d = (x, y)) (hd : d ≠ HOL.n2w 0 → d = HOL.n2w 1)
    (h : AWP q ⟨wr n1 (some x) (wr n2 (some y) f),xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Add n1 n2 n3 r4 r5) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  rw [← hf] at h3 h4 h5
  obtain ⟨p3, e3⟩ := fdom_look h3
  obtain ⟨p4, e4⟩ := rv_sound _ _ _ h4
  obtain ⟨p5, e5⟩ := rv_sound _ _ _ h5
  refine ⟨_, .add n1 n2 n3 r4 r5 x y p3 p4 p5 (by rw [e5]; exact hd) hn (by rw [e3, e4, e5]; exact he), ?_⟩
  show AWP q (abs (reg_write n1 (some x) (reg_write n2 (some y) s))) Q C
  rw [abs_reg_some, abs_reg_some, hs]; exact h

theorem AWP_sub {n1 n2 n3 : Nat} {r4 r5 : reg_imm} {q : word_bignum.mini} {a b d x y : HOL.word α}
    (h3 : f n3 = some a) (h4 : rv f r4 = some b) (h5 : rv f r5 = some d) (hn : n1 ≠ n2)
    (he : HOL.single_sub_word a b d = (x, y)) (hd : d ≠ HOL.n2w 0 → d = HOL.n2w 1)
    (h : AWP q ⟨wr n1 (some x) (wr n2 (some y) f),xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Sub n1 n2 n3 r4 r5) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  rw [← hf] at h3 h4 h5
  obtain ⟨p3, e3⟩ := fdom_look h3
  obtain ⟨p4, e4⟩ := rv_sound _ _ _ h4
  obtain ⟨p5, e5⟩ := rv_sound _ _ _ h5
  refine ⟨_, .sub n1 n2 n3 r4 r5 x y p3 p4 p5 (by rw [e5]; exact hd) hn (by rw [e3, e4, e5]; exact he), ?_⟩
  show AWP q (abs (reg_write n1 (some x) (reg_write n2 (some y) s))) Q C
  rw [abs_reg_some, abs_reg_some, hs]; exact h

theorem AWP_mul {n1 n2 n3 n4 : Nat} {q : word_bignum.mini} {a b x y : HOL.word α}
    (h3 : f n3 = some a) (h4 : f n4 = some b) (hn : n1 ≠ n2)
    (he : HOL.single_mul a b (HOL.n2w 0) = (x, y))
    (h : AWP q ⟨wr n1 (some x) (wr n2 (some y) f),xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Mul n1 n2 n3 n4) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  rw [← hf] at h3 h4
  obtain ⟨p3, e3⟩ := fdom_look h3
  obtain ⟨p4, e4⟩ := fdom_look h4
  refine ⟨_, .mul n1 n2 n3 n4 p3 p4 hn, ?_⟩
  show AWP q (abs _) Q C
  rw [e3, e4, he, abs_reg_some, abs_reg_some, hs]; exact h

theorem AWP_div {n1 n2 n3 n4 n5 : Nat} {q : word_bignum.mini} {a b d x y : HOL.word α}
    (h3 : f n3 = some a) (h4 : f n4 = some b) (h5 : f n5 = some d) (hn : n1 ≠ n2)
    (he : HOL.single_div a b d = (x, y)) (hd : HOL.single_div_pre a b d)
    (h : AWP q ⟨wr n1 (some x) (wr n2 (some y) f),xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Div n1 n2 n3 n4 n5) q) ⟨f,xs,ys,zs,c⟩ Q C := by
  apply AWP_seq
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  rw [← hf] at h3 h4 h5
  obtain ⟨p3, e3⟩ := fdom_look h3
  obtain ⟨p4, e4⟩ := fdom_look h4
  obtain ⟨p5, e5⟩ := fdom_look h5
  refine ⟨_, .div n1 n2 n3 n4 n5 p3 p4 p5 hn (by rw [e3, e4, e5]; exact hd), ?_⟩
  show AWP q (abs _) Q C
  rw [e3, e4, e5, he, abs_reg_some, abs_reg_some, hs]; exact h

theorem AWP_if_aux {cc : asm.cmp} {n : Nat} {ri : reg_imm} {p q : word_bignum.mini} {a b : HOL.word α}
    (h1 : f n = some a) (h2 : rv f ri = some b)
    (h : AWP (if asm.word_cmp cc a b then p else q) ⟨f,xs,ys,zs,c⟩ Q C) :
    AWP (.If cc n ri p q) ⟨f,xs,ys,zs,c⟩ Q C := by
  intro s hs
  have hf : s.regs.look = f := congrArg Ab.f hs
  rw [← hf] at h1 h2
  obtain ⟨p3, e3⟩ := fdom_look h1
  obtain ⟨p4, e4⟩ := rv_sound _ _ _ h2
  obtain ⟨r, he, hr⟩ := h s hs
  refine ⟨r, .if_ none cc n ri p q r p3 p4 ?_, hr⟩
  rw [e4]
  show Eval none s (if asm.word_cmp cc (HOL.FAPPLY s.regs n) b then p else q) r
  rw [e3]; exact he

theorem AWP_if_t {cc : asm.cmp} {n : Nat} {ri : reg_imm} {p q : word_bignum.mini} {a b : HOL.word α}
    (h1 : f n = some a) (h2 : rv f ri = some b) (hc : asm.word_cmp cc a b)
    (h : AWP p ⟨f,xs,ys,zs,c⟩ Q C) :
    AWP (.If cc n ri p q) ⟨f,xs,ys,zs,c⟩ Q C :=
  AWP_if_aux h1 h2 (by rw [if_pos hc]; exact h)
theorem AWP_if_f {cc : asm.cmp} {n : Nat} {ri : reg_imm} {p q : word_bignum.mini} {a b : HOL.word α}
    (h1 : f n = some a) (h2 : rv f ri = some b) (hc : ¬ asm.word_cmp cc a b)
    (h : AWP q ⟨f,xs,ys,zs,c⟩ Q C) :
    AWP (.If cc n ri p q) ⟨f,xs,ys,zs,c⟩ Q C :=
  AWP_if_aux h1 h2 (by rw [if_neg hc]; exact h)

/-- What one call of a step function must establish. -/
def Post {τ σ : Type} (emb : τ → Ab α) (fin : σ → Ab α) (Q C : Ab α → Prop) (r : Sum τ σ × Prop) : Prop :=
  r.2 ∧ match r.1 with
    | .inr z => Q (fin z)
    | .inl t => ∀ a : Ab α, a.c ≠ 0 → emb t = ⟨a.f, a.xs, a.ys, a.zs, a.c - 1⟩ → C a

theorem AWP_loop {τ σ : Type} [Nonempty τ] [Nonempty σ] (g : τ → Sum τ σ × Prop)
    (emb : τ → Ab α) (fin : σ → Ab α) {p : word_bignum.mini} {vs : List Nat}
    (hb : ∀ t Q C, Post emb fin Q C (g t) → AWP p (emb t) Q C)
    (t : τ) (hp : tailrec.SHORT_TAILREC_PRE g t) (hc : c ≠ 0)
    (he : emb t = ⟨del vs f,xs,ys,zs,c - 1⟩)
    (hQ : Q (fin (tailrec.SHORT_TAILREC g t))) :
    AWP (.Loop False vs p) ⟨f,xs,ys,zs,c⟩ Q C := by
  have key : ∀ t, tailrec.SHORT_TAILREC_PRE g t →
      ∀ s : state α, abs s = emb t →
        ∃ s', Eval none s (.LoopBody p) (.inr s') ∧ abs s' = fin (tailrec.SHORT_TAILREC g t) := by
    intro t ht
    refine pre_induct (P := fun t => ∀ s : state α, abs s = emb t →
        ∃ s', Eval none s (.LoopBody p) (.inr s') ∧ abs s' = fin (tailrec.SHORT_TAILREC g t)) ?_ t ht
    intro t ht ih s hs
    cases hg : (g t).1 with
    | inr z =>
      obtain ⟨r, hr, hr'⟩ := hb t (fun a => a = fin z) (fun _ => False)
        ⟨ht, by rw [hg]⟩ s hs
      cases r with
      | inl _ => exact hr'.elim
      | inr s' => exact ⟨s', .loop_body _ _ hr, by rw [st_inr hg]; exact hr'⟩
    | inl t' =>
      obtain ⟨r, hr, hr'⟩ := hb t (fun _ => False)
        (fun a => a.c ≠ 0 ∧ emb t' = ⟨a.f, a.xs, a.ys, a.zs, a.c - 1⟩)
        ⟨ht, by rw [hg]; exact fun a h1 h2 => ⟨h1, h2⟩⟩ s hs
      cases r with
      | inr _ => exact hr'.elim
      | inl s' =>
        obtain ⟨s'', h1, h2⟩ := ih t' hg (dec_clock s') hr'.2.symm
        exact ⟨s'', .loop_continue _ _ _ hr hr'.1 h1, by rw [st_inl hg]; exact h2⟩
  intro s hs
  have hs' : abs (delete_vars vs (dec_clock s)) = emb t := by
    rw [abs_delete, abs_dec, hs, he]
  obtain ⟨s', h1, h2⟩ := key t hp _ hs'
  have hcl : s.clock = c := congrArg Ab.c hs
  refine ⟨.inr s', .loop False vs p s' (by rw [if_neg (fun h => h)]; exact h1) (by rw [hcl]; exact hc), ?_⟩
  show Q (abs s')
  rw [h2]; exact hQ

/-- Entry point: from a triple to `Corr`. -/
theorem Corr_of_AWP {p : word_bignum.mini} {s t : state α} {P : Prop}
    (h : P → AWP p (abs s) (fun a => a = abs t) (fun _ => False)) : Corr p s (.inr t) P := by
  intro hP
  obtain ⟨r, he, hr⟩ := h hP s rfl
  cases r with
  | inl _ => exact hr.elim
  | inr t' => rw [abs_inj hr] at he; exact he

/-! symbolic execution -/
open mc_multiword

theorem ab_ext {f f' : Nat → Option (HOL.word α)} (h : ∀ n, f n = f' n) :
    (⟨f,xs,ys,zs,c⟩ : Ab α) = ⟨f',xs,ys,zs,c⟩ := by
  rw [funext h]

/-- the carry condition of a produced carry -/
theorem carry_add (a b d : HOL.word α) :
    (HOL.single_add_word a b d).2 ≠ HOL.n2w 0 → (HOL.single_add_word a b d).2 = HOL.n2w 1 :=
  single_add_word_imp_0_1 a b d _ _ rfl

theorem carry_add' {a b d x y : HOL.word α} (h : HOL.single_add_word a b d = (x,y)) :
    y ≠ HOL.n2w 0 → y = HOL.n2w 1 :=
  single_add_word_imp_0_1 a b d _ _ h

theorem not_zero : (HOL.n2w 0 ^^^ (HOL.n2w 0 - HOL.n2w 1) : HOL.word α) = ~~~(HOL.n2w 0) := by
  show (BitVec.ofNat _ 0 ^^^ (BitVec.ofNat _ 0 - BitVec.ofNat _ 1) : BitVec _) = ~~~(BitVec.ofNat _ 0)
  rw [BitVec.zero_xor, BitVec.zero_sub]
  exact BitVec.neg_one_eq_allOnes.trans BitVec.not_zero.symm

/-- Sequencing with a specified sub-program. -/
theorem AWP_call {p q : word_bignum.mini} {a b : Ab α}
    (h : AWP p a (fun x => x = b) (fun _ => False)) (h' : AWP q b Q C) :
    AWP (.Seq p q) a Q C :=
  AWP_seq (AWP_mono h (fun _ hb => hb ▸ h') (fun _ hb => hb))

theorem AWP_loop' {τ σ : Type} [Nonempty τ] [Nonempty σ] {g : τ → Sum τ σ × Prop}
    (emb : τ → Ab α) (fin : σ → Ab α) {p : word_bignum.mini} {vs : List Nat}
    {t : τ} {z : σ} (hz : tailrec.SHORT_TAILREC g t = z)
    (hp : tailrec.SHORT_TAILREC_PRE g t) (hc : c ≠ 0)
    (he : emb t = ⟨del vs f,xs,ys,zs,c - 1⟩)
    (hb : ∀ t Q C, Post emb fin Q C (g t) → AWP p (emb t) Q C) :
    AWP (.Loop False vs p) ⟨f,xs,ys,zs,c⟩ (fun x => x = fin z) (fun _ => False) :=
  AWP_loop g emb fin hb t hp hc he (by rw [hz])

theorem AWP_assign' {n : Nat} {e : wordLang.exp} {q : word_bignum.mini} {v v' : HOL.word α}
    (h1 : ev f e = some v) (hv : v = v') (h : AWP q ⟨wr n (some v') f,xs,ys,zs,c⟩ Q C) :
    AWP (.Seq (.Assign n e) q) ⟨f,xs,ys,zs,c⟩ Q C :=
  AWP_assign h1 (hv ▸ h)

/-- replace both sides of an equation by their weak head normal forms -/
elab "mc_whnf2" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, a, b) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq? | Lean.throwError "no equation"
  let a' ← Lean.Meta.whnf a
  let b' ← Lean.Meta.whnf b
  let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq a' b')
  let h1 ← Lean.Meta.mkExpectedTypeHint (← Lean.Meta.mkEqRefl a') (← Lean.Meta.mkEq a a')
  let h2 ← Lean.Meta.mkExpectedTypeHint (← Lean.Meta.mkEqRefl b') (← Lean.Meta.mkEq b' b)
  g.assign (← Lean.Meta.mkEqTrans h1 (← Lean.Meta.mkEqTrans g' h2))
  return [g'.mvarId!]

/-- equality of two concrete register files -/
macro "mc_regs" : tactic => `(tactic|
  (intro n
   match n with
   | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 =>
     mc_whnf2; first | rfl | assumption | (symm; assumption)
   | n+22 => mc_whnf2; rfl))

macro "mc_eq" : tactic => `(tactic| (first | with_reducible rfl | (refine ab_ext ?_; mc_regs)))

macro "mc_simp" : tactic => `(tactic| try simp only [cst0, cst1, cst2, cst4, cst5, not_zero])

/-- destruct one conjunction of the context -/
elab "mc_and1" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    if (← Lean.instantiateMVars d.type).consumeMData.isAppOfArity ``_root_.And 2 then
      let gs ← g.cases d.fvarId
      return gs.toList.map (·.mvarId)
  Lean.throwError "no conjunction"

macro "mc_ands" : tactic => `(tactic| repeat mc_and1)

macro "mc_side" : tactic => `(tactic| first
  | assumption
  | exact carry_add _ _ _
  | exact carry_add' (by assumption)
  | exact fun h => absurd rfl h
  | exact fun _ => rfl)

macro "mc_pair" : tactic => `(tactic| first | assumption | exact rfl)

macro "mc_look" : tactic => `(tactic| first | exact rfl | assumption)

macro "mc_norm" : tactic => `(tactic| (mc_simp; exact rfl))

/-- One step of symbolic execution, selected by the head of the program.  A call of `mc_X_code` uses
the theorem `X_spec`; its hypotheses `h<digit>`, `he`, `hp`, `hc` are found by name. -/
elab "mc_step" : tactic => Lean.Elab.Tactic.withMainContext do
  let tgt := (← Lean.Meta.whnfR (← Lean.instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType))).consumeMData
  unless tgt.isAppOfArity ``AWP 5 do Lean.throwError "not a triple"
  let p := (tgt.getArg! 1).consumeMData
  if p.isAppOfArity ``word_bignum.mini.If 5 then
    Lean.Elab.Tactic.evalTactic (← `(tactic| first
      | refine AWP_if_t (by mc_look) (by mc_look) (by simp only [asm.word_cmp, cst0, cst1, cst2, cst4, cst5]; assumption) ?_
      | refine AWP_if_f (by mc_look) (by mc_look) (by simp only [asm.word_cmp, cst0, cst1, cst2, cst4, cst5]; assumption) ?_))
  else
  unless p.isAppOfArity ``word_bignum.mini.Seq 2 do Lean.throwError "no step"
  let some hd := (p.getArg! 0).consumeMData.getAppFn.constName? | Lean.throwError "no step"
  match hd with
  | ``word_bignum.mini.Assign => Lean.Elab.Tactic.evalTactic (← `(tactic| refine AWP_assign' (by mc_look) (by mc_norm) ?_))
  | ``word_bignum.mini.Delete => Lean.Elab.Tactic.evalTactic (← `(tactic| refine AWP_delete ?_))
  | ``word_bignum.mini.Swap => Lean.Elab.Tactic.evalTactic (← `(tactic| refine AWP_swap ?_))
  | ``word_bignum.mini.Load => Lean.Elab.Tactic.evalTactic (← `(tactic| first
      | refine AWP_load1 (by mc_look) (by assumption) ?_
      | refine AWP_load2 (by mc_look) (by assumption) ?_
      | refine AWP_load3 (by mc_look) (by assumption) ?_))
  | ``word_bignum.mini.Store => Lean.Elab.Tactic.evalTactic (← `(tactic| refine AWP_store (by mc_look) (by mc_look) (by assumption) ?_))
  | ``word_bignum.mini.Add => Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine AWP_add (by mc_look) (by mc_look) (by mc_look) (by decide) (by mc_simp; mc_pair) (by mc_simp; mc_side) ?_))
  | ``word_bignum.mini.Sub => Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine AWP_sub (by mc_look) (by mc_look) (by mc_look) (by decide) (by mc_simp; mc_pair) (by mc_simp; mc_side) ?_))
  | ``word_bignum.mini.Mul => Lean.Elab.Tactic.evalTactic (← `(tactic| refine AWP_mul (by mc_look) (by mc_look) (by decide) (by mc_pair) ?_))
  | ``word_bignum.mini.Div => Lean.Elab.Tactic.evalTactic (← `(tactic|
      refine AWP_div (by mc_look) (by mc_look) (by mc_look) (by decide) (by mc_pair) (by assumption) ?_))
  | .str _ s =>
    unless s.startsWith "mc_" && s.endsWith "_code" do Lean.throwError "no step"
    let spec := Lean.Name.str `Aux.M12PartD (((s.drop 3).dropEnd 5).toString ++ "_spec")
    let mut ty := (← Lean.getConstInfo spec).type
    let mut args : Array Lean.Term := #[]
    while ty.isForall do
      if ty.bindingInfo!.isExplicit then
        args := args.push (← match ty.bindingName!.eraseMacroScopes with
          | `he => `(by mc_pair)
          | `hp => `(by mc_side)
          | `hc => `(by assumption)
          | _ => `(by mc_look))
      ty := ty.bindingBody!
    Lean.Elab.Tactic.evalTactic (← `(tactic| refine AWP_call ($(Lean.mkIdent spec) $args*) ?_))
  | _ => Lean.throwError "no step"

macro "mc_run" : tactic => `(tactic| repeat mc_step)

/-- the end of a branch of a loop body -/
macro "mc_done" h:ident : tactic => `(tactic| first
      | (refine AWP_skip (Eq.mp (congrArg _ ?_) $h); mc_eq)
      | (refine AWP_continue ($h _ (by assumption) ?_); mc_eq))

macro "mc_body" h:ident : tactic => `(tactic|
  (try dsimp (config := {etaStruct := .none}) only at $h:ident
   repeat' split at $h:ident
   all_goals (obtain ⟨hp, h'⟩ := $h; dsimp only at hp h'; mc_ands; mc_run; mc_done h')))

/-- the end of straight-line code -/
macro "mc_end" : tactic => `(tactic| (refine AWP_skip ?_; mc_eq))

/-- `p` runs from `a` to `b`. -/
abbrev Sp (p : word_bignum.mini) (a b : Ab α) : Prop := AWP p a (fun x => x = b) (fun _ => False)

/-- What is known after one step of a tail recursion. -/
def Out {τ σ : Type} [Nonempty τ] [Nonempty σ] (g : τ → Sum τ σ × Prop) (z : σ)
    (r : Sum τ σ × Prop) : Prop :=
  r.2 ∧ match r.1 with
      | .inr w => w = z
      | .inl t' => tailrec.SHORT_TAILREC g t' = z

theorem st_out {τ σ : Type} [Nonempty τ] [Nonempty σ] {g : τ → Sum τ σ × Prop} {t : τ} {z : σ}
    (hz : tailrec.SHORT_TAILREC g t = z) (hp : tailrec.SHORT_TAILREC_PRE g t) :
    ∃ g', Out g' z (g t) := by
  refine ⟨g, ?_⟩
  refine ⟨pre_now hp, ?_⟩
  split
  · rename_i w hw; rw [← hz, st_inr hw]
  · rename_i w hw; rw [← hz, st_inl hw]

/-- straight-line programs given by a step function -/
macro "mc_sl" h:ident : tactic => `(tactic|
  (try dsimp (config := {etaStruct := .none}) only at $h:ident
   repeat' split at $h:ident
   all_goals (obtain ⟨hp, h'⟩ := $h; dsimp only at hp h'; mc_ands; cases h'; mc_run; mc_end)))

theorem look_of_fdom {s : state α} {n : Nat} (h : HOL.FDOM s.regs n) :
    (abs s).f n = some (HOL.FAPPLY s.regs n) := by
  obtain ⟨v, hv⟩ := (_root_.Aux.FDOM_iff _ _).1 h
  show s.regs.look n = _
  rw [hv, _root_.Aux.FAPPLY_of_look _ _ _ hv]

/-- In a proof of `mc_X_corr_thm`, `mc_corr` derives the theorem from the triple `X_spec`. -/
elab "mc_corr" : tactic => Lean.Elab.Tactic.withMainContext do
  let some (.str _ thm) ← Lean.Elab.Term.getDeclName? | Lean.throwError "no declaration name"
  unless thm.startsWith "mc_" && thm.endsWith "_corr_thm" do Lean.throwError "not a correspondence theorem"
  let specName := Lean.Name.str `Aux.M12PartD (((thm.drop 3).dropEnd 9).toString ++ "_spec")
  let mut ty := (← Lean.getConstInfo specName).type
  let mut args : Array Lean.Term := #[]
  while ty.isForall do
    if ty.bindingInfo!.isExplicit then
      args := args.push (← match ty.bindingName!.eraseMacroScopes with
        | `he | `hp | `hc => `(by assumption)
        | _ => `(look_of_fdom (by assumption)))
    ty := ty.bindingBody!
  let spec := Lean.mkIdent specName
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    first | split | skip
    refine Corr_of_AWP (fun h => ?_)
    simp only [abs_delete, abs_clock, abs_reg_some, abs_out, abs_in1, abs_in2]
    mc_ands
    exact $spec $args*)))

theorem wr_eta (k : Nat) (v : HOL.word α) (h : f k = some v) : wr k (some v) f = f := by
  funext n
  rw [wr_ite]
  by_cases hn : n = k
  · subst hn; simp [h]
  · simp [hn]

/-! one triple for each program, callees first -/

theorem single_mul_spec {r0 r1 r2 a b d : HOL.word α}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h2 : f 2 = some r2)
    (he : mc_single_mul (r0,r1,r2) = (a,b,d)) :
    Sp mc_single_mul_code ⟨f,xs,ys,zs,c⟩
      ⟨del [4] (wr 0 (some a) (wr 1 (some b) (wr 2 (some d) f))),xs,ys,zs,c⟩ := by
  cases he
  unfold mc_single_mul_code
  mc_run
  mc_end

theorem single_mul_add_spec {r0 r1 r2 r3 a b d e : HOL.word α}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h3 : f 3 = some r3)
    (he : mc_single_mul_add (r0,r1,r2,r3) = (a,b,d,e)) :
    Sp mc_single_mul_add_code ⟨f,xs,ys,zs,c⟩
      ⟨del [4] (wr 0 (some a) (wr 1 (some b) (wr 2 (some d) (wr 3 (some e) f)))),xs,ys,zs,c⟩ := by
  cases he
  unfold mc_single_mul_add_code
  mc_run
  mc_end

theorem add1_spec {r2 r10 r11 r11' : HOL.word α} {l' zs'}
    (h2 : f 2 = some r2) (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_add1 (c - 1,r2,r10,r11,zs) = (l',r11',zs'))
    (hp : mc_add1_pre (c - 1,r2,r10,r11,zs)) (hc : c ≠ 0) :
    Sp mc_add1_code ⟨f,xs,ys,zs,c⟩ ⟨del [0,10,2] (wr 11 (some r11') f),xs,ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r2,r10,r11,zs) => ⟨wr 0 none (wr 2 (some r2) (wr 10 (some r10) (wr 11 (some r11) f))),xs,ys,zs,l⟩)
    (fun (l,r11,zs) => ⟨del [0,10,2] (wr 11 (some r11) f),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r2,r10,r11,zs⟩ Q C h
    unfold mc_add1_step at h
    mc_body h

theorem adj_cmp_spec {r0 r3 r8 a b d : HOL.word α}
    (h0 : f 0 = some r0) (h3 : f 3 = some r3) (h8 : f 8 = some r8)
    (he : mc_adj_cmp (r0,r3,r8) = (a,b,d)) :
    Sp mc_adj_cmp_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 0 (some a) (wr 3 (some b) (wr 8 (some d) f))),xs,ys,zs,c⟩ := by
  unfold mc_adj_cmp at he
  dsimp only at he
  unfold mc_adj_cmp_code
  repeat' split at he
  all_goals (cases he; mc_run; mc_end)

theorem add1_call_spec {r2 r6 r11 a : HOL.word α} {l' zs'}
    (h2 : f 2 = some r2) (h6 : f 6 = some r6) (h11 : f 11 = some r11)
    (he : mc_add1_call (c,r2,r6,r11,zs) = (l',a,zs'))
    (hp : mc_add1_call_pre (c,r2,r6,r11,zs)) :
    Sp mc_add1_call_code ⟨f,xs,ys,zs,c⟩ ⟨del [0,10,6,2] (wr 11 (some a) f),xs,ys,zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_add1_call_step at h
  unfold mc_add1_call_code
  mc_sl h

theorem adjust_aux_spec {r1 r6 r7 r8 r9 r10 r11 r12 a b d e i j : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h6 : f 6 = some r6) (h7 : f 7 = some r7) (h8 : f 8 = some r8)
    (h9 : f 9 = some r9) (h10 : f 10 = some r10) (h11 : f 11 = some r11) (h12 : f 12 = some r12)
    (he : mc_adjust_aux (c - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) = (l',a,b,d,e,i,j,ys',zs'))
    (hp : mc_adjust_aux_pre (c - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs)) (hc : c ≠ 0) :
    Sp mc_adjust_aux_code ⟨f,xs,ys,zs,c⟩
      ⟨del [2,3,0,4,12,1] (wr 6 (some a) (wr 7 (some b) (wr 8 (some d) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f)))))),xs,ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) =>
      ⟨del [2,3,0,4] (wr 1 (some r1) (wr 6 (some r6) (wr 7 (some r7) (wr 8 (some r8) (wr 9 (some r9)
        (wr 10 (some r10) (wr 11 (some r11) (wr 12 (some r12) f)))))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,j,ys',zs') => ⟨del [2,3,0,4,12,1] (wr 6 (some a) (wr 7 (some b) (wr 8 (some d) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f)))))),xs,ys',zs',l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs⟩ Q C h
    unfold mc_adjust_aux_step at h
    mc_body h

theorem imul1_spec {r10 r11 a b d : HOL.word α}
    (h10 : f 10 = some r10) (h11 : f 11 = some r11) (he : mc_imul1 (r10,r11) = (a,b,d)) :
    Sp mc_imul1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 10 (some a) (wr 11 (some b) (wr 13 (some d) f))),xs,ys,zs,c⟩ := by
  obtain ⟨_, h⟩ := st_out he (imul1_pre r10 r11)
  clear he
  unfold mc_imul1_code
  mc_sl h

theorem iadd1_spec {r1 r2 a b d : HOL.word α} {xs' ys'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (he : mc_iadd1 (r1,r2,xs,ys) = (a,b,d,xs',ys')) :
    Sp mc_iadd1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [8] (wr 1 (some a) (wr 2 (some b) (wr 0 (some d) f))),xs',ys',zs,c⟩ := by
  obtain ⟨_, h⟩ := st_out he (iadd1_pre r1 r2)
  clear he
  unfold mc_iadd1_code
  mc_sl h

theorem iadd2_spec {r1 r2 r10 r12 a b d e : HOL.word α} {xs' ys'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h10 : f 10 = some r10) (h12 : f 12 = some r12)
    (he : mc_iadd2 (r1,r2,r10,r12,xs,ys) = (a,b,d,e,xs',ys')) :
    Sp mc_iadd2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [8,10] (wr 1 (some a) (wr 2 (some b) (wr 0 (some d) (wr 12 (some e) f)))),xs',ys',zs,c⟩ := by
  obtain ⟨_, h⟩ := st_out he (iadd2_pre r1 r2 r10 r12)
  clear he
  unfold mc_iadd2_code
  rw [← wr_eta 12 _ h12]
  mc_sl h

theorem iadd3_spec {r0 : HOL.word α} {xs' ys'}
    (h0 : f 0 = some r0) (he : mc_iadd3 (r0,xs,ys) = (xs',ys')) :
    Sp mc_iadd3_code ⟨f,xs,ys,zs,c⟩ ⟨del [0] f,xs',ys',zs,c⟩ := by
  obtain ⟨_, h⟩ := st_out he (iadd3_pre r0)
  clear he
  unfold mc_iadd3_code
  mc_sl h

theorem sub1_spec {r6 : HOL.word α} (h6 : f 6 = some r6) :
    Sp mc_sub1_code ⟨f,xs,ys,zs,c⟩ ⟨del [] (wr 6 (some (mc_sub1 r6)) f),xs,ys,zs,c⟩ := by
  unfold mc_sub1_code mc_sub1
  rw [← wr_eta 6 _ h6]
  split <;> (mc_run; mc_end)

theorem idiv_mod_header_spec {r6 r11 : HOL.word α} (h6 : f 6 = some r6) (h11 : f 11 = some r11) :
    Sp mc_idiv_mod_header_code ⟨f,xs,ys,zs,c⟩
      ⟨del [11] (wr 6 (some (mc_idiv_mod_header (r6,r11))) f),xs,ys,zs,c⟩ := by
  unfold mc_idiv_mod_header_code mc_idiv_mod_header
  dsimp only
  rw [← wr_eta 6 _ h6]
  repeat' split
  all_goals (mc_run; mc_end)

theorem isub_flip_spec {r1 r3 a b : HOL.word α}
    (h1 : f 1 = some r1) (h3 : f 3 = some r3) (he : mc_isub_flip (r1,r3) = (a,b)) :
    Sp mc_isub_flip_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 3 (some b) f)),xs,ys,zs,c⟩ := by
  unfold mc_isub_flip at he
  dsimp only at he
  unfold mc_isub_flip_code
  rw [← wr_eta 1 _ h1]
  split at he <;> (cases he; mc_run; mc_end)

theorem single_div_spec {r0 r2 r9 a b d : HOL.word α}
    (h0 : f 0 = some r0) (h2 : f 2 = some r2) (h9 : f 9 = some r9)
    (he : mc_single_div (r0,r2,r9) = (a,b,d)) (hp : mc_single_div_pre (r0,r2,r9)) :
    Sp mc_single_div_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 0 (some a) (wr 2 (some b) (wr 9 (some d) f))),xs,ys,zs,c⟩ := by
  cases he
  unfold mc_single_div_code
  mc_run
  mc_end

theorem div_r1_spec {r0 r1 r2 a b d : HOL.word α}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h2 : f 2 = some r2)
    (he : mc_div_r1 (r0,r1,r2) = (a,b,d)) (hp : mc_div_r1_pre (r0,r1,r2)) :
    Sp mc_div_r1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 0 (some a) (wr 1 (some b) (wr 2 (some d) f))),xs,ys,zs,c⟩ := by
  unfold mc_div_r1 at he
  unfold mc_div_r1_pre at hp
  dsimp only at he hp
  unfold mc_div_r1_code
  split at he <;> rename_i h
  · rw [if_pos h] at hp
    cases he; mc_run; mc_end
  · cases he; mc_run; mc_end

theorem div_sub_spec {r0 r3 r8 a b d : HOL.word α}
    (h0 : f 0 = some r0) (h3 : f 3 = some r3) (h8 : f 8 = some r8)
    (he : mc_div_sub (r0,r3,r8) = (a,b,d)) (hp : r8 ≠ HOL.n2w 0 → r8 = HOL.n2w 1) :
    Sp mc_div_sub_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 0 (some a) (wr 3 (some b) (wr 8 (some d) f))),xs,ys,zs,c⟩ := by
  cases he
  unfold mc_div_sub_code
  mc_run
  mc_end

theorem cmp2_spec {r0 r2 r10 r11 a b d e i : HOL.word α}
    (h0 : f 0 = some r0) (h2 : f 2 = some r2) (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_cmp2 (r0,r2,r10,r11) = (a,b,d,e,i)) :
    Sp mc_cmp2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 0 (some a) (wr 1 (some b) (wr 2 (some d) (wr 10 (some e) (wr 11 (some i) f))))),xs,ys,zs,c⟩ := by
  unfold mc_cmp2 at he
  dsimp only at he
  unfold mc_cmp2_code
  repeat' split at he
  all_goals (cases he; mc_run; mc_end)

theorem cmp3_spec {r1 r2 r3 r9 r10 r11 a b d e i j k : HOL.word α}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h3 : f 3 = some r3) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_cmp3 (r1,r2,r3,r9,r10,r11) = (a,b,d,e,i,j,k)) :
    Sp mc_cmp3_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 0 (some a) (wr 1 (some b) (wr 2 (some d) (wr 3 (some e) (wr 9 (some i)
        (wr 10 (some j) (wr 11 (some k) f))))))),xs,ys,zs,c⟩ := by
  unfold mc_cmp3 at he
  dsimp only at he
  unfold mc_cmp3_code
  repeat' split at he
  all_goals (cases he; mc_run; mc_end)

theorem mul_by_single2_spec {r6 r7 r8 a b d e i j : HOL.word α}
    (h6 : f 6 = some r6) (h7 : f 7 = some r7) (h8 : f 8 = some r8)
    (he : mc_mul_by_single2 (r6,r7,r8) = (a,b,d,e,i,j)) :
    Sp mc_mul_by_single2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [12,0,4] (wr 1 (some a) (wr 2 (some b) (wr 3 (some d) (wr 6 (some e) (wr 7 (some i)
        (wr 8 (some j) f)))))),xs,ys,zs,c⟩ := by
  unfold mc_mul_by_single2 at he
  dsimp (config := {etaStruct := .none}) only at he
  unfold mc_mul_by_single2_code
  repeat' split at he
  cases he; mc_run; mc_end

theorem cmp_mul2_spec {r6 r7 r8 r9 r10 r11 a b d e i j k : HOL.word α}
    (h6 : f 6 = some r6) (h7 : f 7 = some r7) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_cmp_mul2 (r6,r7,r8,r9,r10,r11) = (a,b,d,e,i,j,k)) :
    Sp mc_cmp_mul2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [3,2,1,12,4] (wr 0 (some a) (wr 6 (some b) (wr 7 (some d) (wr 8 (some e) (wr 9 (some i)
        (wr 10 (some j) (wr 11 (some k) f))))))),xs,ys,zs,c⟩ := by
  unfold mc_cmp_mul2 at he
  dsimp (config := {etaStruct := .none}) only at he
  unfold mc_cmp_mul2_code
  repeat' split at he
  cases he; mc_run; mc_end

theorem calc_d_spec {r1 r2 a : HOL.word α} {l'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2)
    (he : mc_calc_d (c - 1,r1,r2) = (l',a)) (hp : mc_calc_d_pre (c - 1,r1,r2)) (hc : c ≠ 0) :
    Sp mc_calc_d_code ⟨f,xs,ys,zs,c⟩ ⟨del [1] (wr 2 (some a) f),xs,ys,zs,l'⟩ := by
  refine AWP_loop' (fun (l,r1,r2) => ⟨wr 1 (some r1) (wr 2 (some r2) f),xs,ys,zs,l⟩)
    (fun (l,a) => ⟨del [1] (wr 2 (some a) f),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r2⟩ Q C h
    unfold mc_calc_d_step at h
    mc_body h

theorem cmp_spec {r10 a : HOL.word α} {l' xs' ys'}
    (h10 : f 10 = some r10)
    (he : mc_cmp (c - 1,r10,xs,ys) = (l',a,xs',ys')) (hp : mc_cmp_pre (c - 1,r10,xs,ys)) (hc : c ≠ 0) :
    Sp mc_cmp_code ⟨f,xs,ys,zs,c⟩ ⟨del [9,8] (wr 10 (some a) f),xs',ys',zs,l'⟩ := by
  refine AWP_loop' (fun (l,r10,xs,ys) => ⟨del [9,8] (wr 10 (some r10) f),xs,ys,zs,l⟩)
    (fun (l,a,xs,ys) => ⟨del [9,8] (wr 10 (some a) f),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r10,xs,ys⟩ Q C h
    unfold mc_cmp_step at h
    mc_body h

theorem copy_down_spec {r8 r10 r11 : HOL.word α} {l' zs'}
    (h8 : f 8 = some r8) (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_copy_down (c - 1,r8,r10,r11,zs) = (l',zs')) (hp : mc_copy_down_pre (c - 1,r8,r10,r11,zs))
    (hc : c ≠ 0) :
    Sp mc_copy_down_code ⟨f,xs,ys,zs,c⟩ ⟨del [0,11,10,8] f,xs,ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r8,r10,r11,zs) =>
      ⟨del [0] (wr 8 (some r8) (wr 10 (some r10) (wr 11 (some r11) f))),xs,ys,zs,l⟩)
    (fun (l,zs) => ⟨del [0,11,10,8] f,xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r8,r10,r11,zs⟩ Q C h
    unfold mc_copy_down_step at h
    mc_body h

theorem copy_over_spec {r10 : HOL.word α} {l' xs' zs'}
    (h10 : f 10 = some r10)
    (he : mc_copy_over (c - 1,r10,xs,zs) = (l',xs',zs')) (hp : mc_copy_over_pre (c - 1,r10,xs,zs))
    (hc : c ≠ 0) :
    Sp mc_copy_over_code ⟨f,xs,ys,zs,c⟩ ⟨del [0,10] f,xs',ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r10,xs,zs) => ⟨del [0] (wr 10 (some r10) f),xs,ys,zs,l⟩)
    (fun (l,xs,zs) => ⟨del [0,10] f,xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r10,xs,zs⟩ Q C h
    unfold mc_copy_over_step at h
    mc_body h

theorem mul_zero_spec {r0 r10 a : HOL.word α} {l' zs'}
    (h0 : f 0 = some r0) (h10 : f 10 = some r10)
    (he : mc_mul_zero (c - 1,r0,r10,zs) = (l',a,zs')) (hp : mc_mul_zero_pre (c - 1,r0,r10,zs))
    (hc : c ≠ 0) :
    Sp mc_mul_zero_code ⟨f,xs,ys,zs,c⟩ ⟨del [0] (wr 10 (some a) f),xs,ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r0,r10,zs) => ⟨wr 0 (some r0) (wr 10 (some r10) f),xs,ys,zs,l⟩)
    (fun (l,a,zs) => ⟨del [0] (wr 10 (some a) f),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r0,r10,zs⟩ Q C h
    unfold mc_mul_zero_step at h
    mc_body h

theorem fix_spec {r8 r10 a b : HOL.word α} {l' zs'}
    (h8 : f 8 = some r8) (h10 : f 10 = some r10)
    (he : mc_fix (c - 1,r8,r10,zs) = (l',a,b,zs')) (hp : mc_fix_pre (c - 1,r8,r10,zs))
    (hc : c ≠ 0) :
    Sp mc_fix_code ⟨f,xs,ys,zs,c⟩ ⟨del [] (wr 8 (some a) (wr 10 (some b) f)),xs,ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r8,r10,zs) => ⟨wr 8 (some r8) (wr 10 (some r10) f),xs,ys,zs,l⟩)
    (fun (l,a,b,zs) => ⟨del [] (wr 8 (some a) (wr 10 (some b) f)),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r8,r10,zs⟩ Q C h
    unfold mc_fix_step at h
    mc_body h

theorem simple_div_spec {r2 r9 r10 a b d : HOL.word α} {l' xs' zs'}
    (h2 : f 2 = some r2) (h9 : f 9 = some r9) (h10 : f 10 = some r10)
    (he : mc_simple_div (c - 1,r2,r9,r10,xs,zs) = (l',a,b,d,xs',zs'))
    (hp : mc_simple_div_pre (c - 1,r2,r9,r10,xs,zs)) (hc : c ≠ 0) :
    Sp mc_simple_div_code ⟨f,xs,ys,zs,c⟩
      ⟨del [0] (wr 2 (some a) (wr 9 (some b) (wr 10 (some d) f))),xs',ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r2,r9,r10,xs,zs) =>
      ⟨del [0] (wr 2 (some r2) (wr 9 (some r9) (wr 10 (some r10) f))),xs,ys,zs,l⟩)
    (fun (l,r2,r9,r10,xs,zs) =>
      ⟨del [0] (wr 2 (some r2) (wr 9 (some r9) (wr 10 (some r10) f))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r2,r9,r10,xs,zs⟩ Q C h
    unfold mc_simple_div_step at h
    mc_body h

theorem simple_div1_spec {r2 r9 r10 a b d : HOL.word α} {l' zs'}
    (h2 : f 2 = some r2) (h9 : f 9 = some r9) (h10 : f 10 = some r10)
    (he : mc_simple_div1 (c - 1,r2,r9,r10,zs) = (l',a,b,d,zs'))
    (hp : mc_simple_div1_pre (c - 1,r2,r9,r10,zs)) (hc : c ≠ 0) :
    Sp mc_simple_div1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [0] (wr 2 (some a) (wr 9 (some b) (wr 10 (some d) f))),xs,ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,r2,r9,r10,zs) =>
      ⟨del [0] (wr 2 (some r2) (wr 9 (some r9) (wr 10 (some r10) f))),xs,ys,zs,l⟩)
    (fun (l,r2,r9,r10,zs) =>
      ⟨del [0] (wr 2 (some r2) (wr 9 (some r9) (wr 10 (some r10) f))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r2,r9,r10,zs⟩ Q C h
    unfold mc_simple_div1_step at h
    mc_body h

theorem add_loop1_spec {r1 r3 r8 r9 r10 a b d e i : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h3 : f 3 = some r3) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_add_loop1 (c - 1,r1,r3,r8,r9,r10,xs,ys,zs) = (l',a,b,d,e,i,xs',ys',zs'))
    (hp : mc_add_loop1_pre (c - 1,r1,r3,r8,r9,r10,xs,ys,zs)) (hc : c ≠ 0) :
    Sp mc_add_loop1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,xs,ys,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,xs,ys,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r3,r8,r9,r10,xs,ys,zs⟩ Q C h
    unfold mc_add_loop1_step at h
    mc_body h

theorem add_loop2_spec {r1 r3 r8 r9 r10 a b d e i : HOL.word α} {l' xs' zs'}
    (h1 : f 1 = some r1) (h3 : f 3 = some r3) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_add_loop2 (c - 1,r1,r3,r8,r9,r10,xs,zs) = (l',a,b,d,e,i,xs',zs'))
    (hp : mc_add_loop2_pre (c - 1,r1,r3,r8,r9,r10,xs,zs)) (hc : c ≠ 0) :
    Sp mc_add_loop2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,xs,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,xs,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r3,r8,r9,r10,xs,zs⟩ Q C h
    unfold mc_add_loop2_step at h
    mc_body h

theorem sub_loop1_spec {r1 r3 r8 r9 r10 a b d e i : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h3 : f 3 = some r3) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_sub_loop1 (c - 1,r1,r3,r8,r9,r10,xs,ys,zs) = (l',a,b,d,e,i,xs',ys',zs'))
    (hp : mc_sub_loop1_pre (c - 1,r1,r3,r8,r9,r10,xs,ys,zs)) (hc : c ≠ 0) :
    Sp mc_sub_loop1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,xs,ys,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,xs,ys,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r3,r8,r9,r10,xs,ys,zs⟩ Q C h
    mc_body h

theorem sub_loop2_spec {r1 r3 r8 r9 r10 a b d e i : HOL.word α} {l' xs' zs'}
    (h1 : f 1 = some r1) (h3 : f 3 = some r3) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_sub_loop2 (c - 1,r1,r3,r8,r9,r10,xs,zs) = (l',a,b,d,e,i,xs',zs'))
    (hp : mc_sub_loop2_pre (c - 1,r1,r3,r8,r9,r10,xs,zs)) (hc : c ≠ 0) :
    Sp mc_sub_loop2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,xs,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,xs,zs) =>
      ⟨del [] (wr 1 (some a) (wr 3 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r3,r8,r9,r10,xs,zs⟩ Q C h
    mc_body h

theorem div_sub_aux1_spec {r1 r4 r8 r9 r10 a b d e i : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h4 : f 4 = some r4) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_div_sub_aux1 (c - 1,r1,r4,r8,r9,r10,ys,zs) = (l',a,b,d,e,i,ys',zs'))
    (hp : mc_div_sub_aux1_pre (c - 1,r1,r4,r8,r9,r10,ys,zs)) (hc : c ≠ 0) :
    Sp mc_div_sub_aux1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 4 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,ys,zs) =>
      ⟨del [] (wr 1 (some a) (wr 4 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,ys,zs) =>
      ⟨del [] (wr 1 (some a) (wr 4 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r4,r8,r9,r10,ys,zs⟩ Q C h
    mc_body h

theorem mul_by_single_spec {r1 r8 r9 r10 r11 a b d e : HOL.word α} {l' xs' zs'}
    (h1 : f 1 = some r1) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_mul_by_single (c - 1,r1,r8,r9,r10,r11,xs,zs) = (l',a,b,d,e,xs',zs'))
    (hp : mc_mul_by_single_pre (c - 1,r1,r8,r9,r10,r11,xs,zs)) (hc : c ≠ 0) :
    Sp mc_mul_by_single_code ⟨f,xs,ys,zs,c⟩
      ⟨del [3,0,2,4,11] (wr 1 (some a) (wr 8 (some b) (wr 9 (some d) (wr 10 (some e) f)))),xs',ys,zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,xs,zs) =>
      ⟨del [3,0,2,4] (wr 1 (some a) (wr 8 (some b) (wr 9 (some d) (wr 10 (some e) (wr 11 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,xs,zs) =>
      ⟨del [3,0,2,4,11] (wr 1 (some a) (wr 8 (some b) (wr 9 (some d) (wr 10 (some e) f)))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r8,r9,r10,r11,xs,zs⟩ Q C h
    mc_body h

theorem mul_pass_spec {r1 r8 r9 r10 r11 a b d : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_mul_pass (c - 1,r1,r8,r9,r10,r11,ys,zs) = (l',a,b,d,ys',zs'))
    (hp : mc_mul_pass_pre (c - 1,r1,r8,r9,r10,r11,ys,zs)) (hc : c ≠ 0) :
    Sp mc_mul_pass_code ⟨f,xs,ys,zs,c⟩
      ⟨del [0,2,3,4,11,8] (wr 1 (some a) (wr 9 (some b) (wr 10 (some d) f))),xs,ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,ys,zs) =>
      ⟨del [0,2,3,4] (wr 1 (some a) (wr 8 (some b) (wr 9 (some d) (wr 10 (some e) (wr 11 (some i) f))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,ys,zs) =>
      ⟨del [0,2,3,4,11,8] (wr 1 (some a) (wr 9 (some b) (wr 10 (some d) f))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r8,r9,r10,r11,ys,zs⟩ Q C h
    mc_body h

theorem top_two_spec {r0 r1 r3 r8 r9 r11 a b d e i : HOL.word α} {l' ys'}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h3 : f 3 = some r3) (h8 : f 8 = some r8)
    (h9 : f 9 = some r9) (h11 : f 11 = some r11)
    (he : mc_top_two (c - 1,r0,r1,r3,r8,r9,r11,ys) = (l',a,b,d,e,i,ys'))
    (hp : mc_top_two_pre (c - 1,r0,r1,r3,r8,r9,r11,ys)) (hc : c ≠ 0) :
    Sp mc_top_two_code ⟨f,xs,ys,zs,c⟩
      ⟨del [2,4,3] (wr 0 (some a) (wr 1 (some b) (wr 8 (some d) (wr 9 (some e) (wr 11 (some i) f))))),xs,ys',zs,l'⟩ := by
  refine AWP_loop' (fun (l,a,b,j,d,e,i,ys) =>
      ⟨del [2,4] (wr 0 (some a) (wr 1 (some b) (wr 3 (some j) (wr 8 (some d) (wr 9 (some e) (wr 11 (some i) f)))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,ys) =>
      ⟨del [2,4,3] (wr 0 (some a) (wr 1 (some b) (wr 8 (some d) (wr 9 (some e) (wr 11 (some i) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r0,r1,r3,r8,r9,r11,ys⟩ Q C h
    mc_body h

theorem compare_spec {r10 r11 a : HOL.word α} {l' xs' ys'}
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_compare (c,r10,r11,xs,ys) = (l',a,xs',ys')) (hp : mc_compare_pre (c,r10,r11,xs,ys)) :
    Sp mc_compare_code ⟨f,xs,ys,zs,c⟩ ⟨del [9,8,11] (wr 10 (some a) f),xs',ys',zs,l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_compare_step at h
  unfold mc_compare_code
  mc_sl h

theorem add_loop_spec {r1 r2 r8 r9 r10 a b d e i : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_add_loop (c,r1,r2,r8,r9,r10,xs,ys,zs) = (l',a,b,d,e,i,xs',ys',zs'))
    (hp : mc_add_loop_pre (c,r1,r2,r8,r9,r10,xs,ys,zs)) :
    Sp mc_add_loop_code ⟨f,xs,ys,zs,c⟩
      ⟨del [3] (wr 1 (some a) (wr 2 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_add_loop_step at h
  unfold mc_add_loop_code
  rw [← wr_eta 1 _ h1, ← wr_eta 2 _ h2, ← wr_eta 8 _ h8]
  mc_sl h

theorem add_spec {r1 r2 r8 r9 r10 a b d e i : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_add (c,r1,r2,r8,r9,r10,xs,ys,zs) = (l',a,b,d,e,i,xs',ys',zs'))
    (hp : mc_add_pre (c,r1,r2,r8,r9,r10,xs,ys,zs)) :
    Sp mc_add_code ⟨f,xs,ys,zs,c⟩
      ⟨del [3] (wr 1 (some a) (wr 2 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_add_step at h
  unfold mc_add_code
  rw [← wr_eta 1 _ h1, ← wr_eta 2 _ h2]
  mc_sl h

theorem sub_loop_spec {r1 r2 r8 r9 r10 a b d e i : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_sub_loop (c,r1,r2,r8,r9,r10,xs,ys,zs) = (l',a,b,d,e,i,xs',ys',zs'))
    (hp : mc_sub_loop_pre (c,r1,r2,r8,r9,r10,xs,ys,zs)) :
    Sp mc_sub_loop_code ⟨f,xs,ys,zs,c⟩
      ⟨del [3] (wr 1 (some a) (wr 2 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_sub_loop_code
  rw [← wr_eta 1 _ h1, ← wr_eta 2 _ h2, ← wr_eta 8 _ h8]
  mc_sl h

theorem sub_spec {r1 r2 r8 r9 r10 a b d e i : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10)
    (he : mc_sub (c,r1,r2,r8,r9,r10,xs,ys,zs) = (l',a,b,d,e,i,xs',ys',zs'))
    (hp : mc_sub_pre (c,r1,r2,r8,r9,r10,xs,ys,zs)) :
    Sp mc_sub_code ⟨f,xs,ys,zs,c⟩
      ⟨del [3] (wr 1 (some a) (wr 2 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_sub_code
  rw [← wr_eta 1 _ h1, ← wr_eta 2 _ h2]
  mc_sl h

theorem iadd_spec {r1 r2 a : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2)
    (he : mc_iadd (c,r1,r2,xs,ys,zs) = (l',a,xs',ys',zs')) (hp : mc_iadd_pre (c,r1,r2,xs,ys,zs)) :
    Sp mc_iadd_code ⟨f,xs,ys,zs,c⟩
      ⟨del [12,9,11,0,8,3,2,1] (wr 10 (some a) f),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_iadd_code
  rw [← wr_eta 1 _ h1, ← wr_eta 2 _ h2]
  mc_sl h

theorem mul_spec {r7 r9 r10 r12 a : HOL.word α} {l' xs' ys' zs'}
    (h7 : f 7 = some r7) (h9 : f 9 = some r9) (h10 : f 10 = some r10) (h12 : f 12 = some r12)
    (he : mc_mul (c - 1,r7,r9,r10,r12,xs,ys,zs) = (l',a,xs',ys',zs'))
    (hp : mc_mul_pre (c - 1,r7,r9,r10,r12,xs,ys,zs)) (hc : c ≠ 0) :
    Sp mc_mul_code ⟨f,xs,ys,zs,c⟩
      ⟨del [1,0,2,3,4,11,8,12,9,7] (wr 10 (some a) f),xs',ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,r7,r9,r10,r12,xs,ys,zs) =>
      ⟨del [1,0,2,3,4,11,8] (wr 7 (some r7) (wr 9 (some r9) (wr 10 (some r10) (wr 12 (some r12) f)))),xs,ys,zs,l⟩)
    (fun (l,a,xs,ys,zs) => ⟨del [1,0,2,3,4,11,8,12,9,7] (wr 10 (some a) f),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r7,r9,r10,r12,xs,ys,zs⟩ Q C h
    mc_body h

theorem imul_spec {r1 r2 a : HOL.word α} {l' xs' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2)
    (he : mc_imul (c,r1,r2,xs,ys,zs) = (l',a,xs',ys',zs')) (hp : mc_imul_pre (c,r1,r2,xs,ys,zs)) :
    Sp mc_imul_code ⟨f,xs,ys,zs,c⟩
      ⟨del [13,0,3,4,11,8,12,9,7,2,1] (wr 10 (some a) f),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_imul_code
  mc_sl h

theorem div0_spec {r0 r1 r3 a b d : HOL.word α} {l' xs' ys' zs'}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h3 : f 3 = some r3)
    (he : mc_div0 (c,r0,r1,r3,xs,ys,zs) = (l',a,b,d,xs',ys',zs'))
    (hp : mc_div0_pre (c,r0,r1,r3,xs,ys,zs)) :
    Sp mc_div0_code ⟨f,xs,ys,zs,c⟩
      ⟨del [11,10,1] (wr 0 (some a) (wr 3 (some b) (wr 6 (some d) f))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  try unfold mc_div0_step at h
  unfold mc_div0_code
  mc_sl h

theorem div1_spec {r0 r1 r3 a b d : HOL.word α} {l' xs' ys' zs'}
    (h0 : f 0 = some r0) (_h1 : f 1 = some r1) (h3 : f 3 = some r3)
    (he : mc_div1 (c,r0,r1,r3,xs,ys,zs) = (l',a,b,d,xs',ys',zs'))
    (hp : mc_div1_pre (c,r0,r1,r3,xs,ys,zs)) :
    Sp mc_div1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [8,9,10,2,14,1] (wr 0 (some a) (wr 3 (some b) (wr 6 (some d) f))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  try unfold mc_div1_step at h
  unfold mc_div1_code
  mc_sl h

theorem div2_spec {r7 r8 r10 r11 r18 a b d : HOL.word α} {l' xs' ys' zs'}
    (h7 : f 7 = some r7) (h8 : f 8 = some r8) (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (h18 : f 18 = some r18)
    (he : mc_div2 (c,r7,r8,r10,r11,r18,xs,ys,zs) = (l',a,b,d,xs',ys',zs'))
    (hp : mc_div2_pre (c,r7,r8,r10,r11,r18,xs,ys,zs)) :
    Sp mc_div2_code ⟨f,xs,ys,zs,c⟩
      ⟨del [2,9,18,11,10,8,7] (wr 0 (some a) (wr 3 (some b) (wr 6 (some d) f))),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  try unfold mc_div2_step at h
  unfold mc_div2_code
  mc_sl h

theorem div_sub_aux_spec {r1 r8 r9 a b d e i : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (he : mc_div_sub_aux (c,r1,r8,r9,ys,zs) = (l',a,b,d,e,i,ys',zs'))
    (hp : mc_div_sub_aux_pre (c,r1,r8,r9,ys,zs)) :
    Sp mc_div_sub_aux_code ⟨f,xs,ys,zs,c⟩
      ⟨del [] (wr 1 (some a) (wr 4 (some b) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f))))),xs,ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_div_sub_aux_code
  rw [← wr_eta 1 _ h1]
  mc_sl h

theorem div_sub1_spec {r1 r8 r9 a d e i : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (he : mc_div_sub1 (c,r1,r8,r9,ys,zs) = (l',a,d,e,i,ys',zs'))
    (hp : mc_div_sub1_pre (c,r1,r8,r9,ys,zs)) :
    Sp mc_div_sub1_code ⟨f,xs,ys,zs,c⟩
      ⟨del [4] (wr 1 (some a) (wr 8 (some d) (wr 9 (some e) (wr 10 (some i) f)))),xs,ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_div_sub1_code
  mc_sl h

theorem div_sub_call_spec {r1 r2 r6 a : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h2 : f 2 = some r2) (h6 : f 6 = some r6)
    (he : mc_div_sub_call (c,r1,r2,r6,ys,zs) = (l',a,ys',zs'))
    (hp : mc_div_sub_call_pre (c,r1,r2,r6,ys,zs)) :
    Sp mc_div_sub_call_code ⟨f,xs,ys,zs,c⟩
      ⟨del [10,3,9,8,4,2,1] (wr 6 (some a) f),xs,ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_div_sub_call_code
  mc_sl h

theorem div_test_spec {r6 r7 r8 r9 r10 r11 a b d e i j : HOL.word α} {l'}
    (h6 : f 6 = some r6) (h7 : f 7 = some r7) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_div_test (c - 1,r6,r7,r8,r9,r10,r11) = (l',a,b,d,e,i,j))
    (hp : mc_div_test_pre (c - 1,r6,r7,r8,r9,r10,r11)) (hc : c ≠ 0) :
    Sp mc_div_test_code ⟨f,xs,ys,zs,c⟩
      ⟨del [0,3,2,1,12,4] (wr 6 (some a) (wr 7 (some b) (wr 8 (some d) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f)))))),xs,ys,zs,l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,j) =>
      ⟨del [0,3,2,1,12,4] (wr 6 (some a) (wr 7 (some b) (wr 8 (some d) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f)))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,j) =>
      ⟨del [0,3,2,1,12,4] (wr 6 (some a) (wr 7 (some b) (wr 8 (some d) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f)))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r6,r7,r8,r9,r10,r11⟩ Q C h
    try unfold mc_div_test_step at h
    mc_body h

theorem div_guess_spec {r7 r8 r9 r10 r11 a b d e i j : HOL.word α} {l'}
    (h7 : f 7 = some r7) (h8 : f 8 = some r8) (h9 : f 9 = some r9)
    (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_div_guess (c,r7,r8,r9,r10,r11) = (l',a,b,d,e,i,j))
    (hp : mc_div_guess_pre (c,r7,r8,r9,r10,r11)) :
    Sp mc_div_guess_code ⟨f,xs,ys,zs,c⟩
      ⟨del [0,3,2,1,12,4] (wr 6 (some a) (wr 7 (some b) (wr 8 (some d) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f)))))),xs,ys,zs,l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  try unfold mc_div_guess_step at h
  unfold mc_div_guess_code
  mc_sl h

theorem div_adjust_spec {r6 r7 r9 r10 a b e i j : HOL.word α} {l' ys' zs'}
    (h6 : f 6 = some r6) (h7 : f 7 = some r7) (h9 : f 9 = some r9) (h10 : f 10 = some r10)
    (he : mc_div_adjust (c,r6,r7,r9,r10,ys,zs) = (l',a,b,e,i,j,ys',zs'))
    (hp : mc_div_adjust_pre (c,r6,r7,r9,r10,ys,zs)) :
    Sp mc_div_adjust_code ⟨f,xs,ys,zs,c⟩
      ⟨del [8,2,3,0,4,12,1] (wr 6 (some a) (wr 7 (some b) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f))))),xs,ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  try unfold mc_div_adjust_step at h
  unfold mc_div_adjust_code
  mc_sl h

theorem div_sub_loop_spec {r1 r6 r7 r8 r9 r10 r11 r12 a b e i j : HOL.word α} {l' ys' zs'}
    (h1 : f 1 = some r1) (h6 : f 6 = some r6) (h7 : f 7 = some r7) (h8 : f 8 = some r8)
    (h9 : f 9 = some r9) (h10 : f 10 = some r10) (h11 : f 11 = some r11) (h12 : f 12 = some r12)
    (he : mc_div_sub_loop (c - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) = (l',a,b,e,i,j,ys',zs'))
    (hp : mc_div_sub_loop_pre (c - 1,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs)) (hc : c ≠ 0) :
    Sp mc_div_sub_loop_code ⟨f,xs,ys,zs,c⟩
      ⟨del [2,3,0,4,12,8,1] (wr 6 (some a) (wr 7 (some b) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f))))),xs,ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs) =>
      ⟨del [2,3,0,4] (wr 1 (some r1) (wr 6 (some r6) (wr 7 (some r7) (wr 8 (some r8) (wr 9 (some r9)
        (wr 10 (some r10) (wr 11 (some r11) (wr 12 (some r12) f)))))))),xs,ys,zs,l⟩)
    (fun (l,a,b,e,i,j,ys,zs) =>
      ⟨del [2,3,0,4,12,8,1] (wr 6 (some a) (wr 7 (some b) (wr 9 (some e)
        (wr 10 (some i) (wr 11 (some j) f))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r1,r6,r7,r8,r9,r10,r11,r12,ys,zs⟩ Q C h
    try unfold mc_div_sub_loop_step at h
    mc_body h

theorem div_loop_spec {r7 r9 r10 r11 r14 r15 a b d e i j : HOL.word α} {l' ys' zs'}
    (h7 : f 7 = some r7) (h9 : f 9 = some r9) (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (h14 : f 14 = some r14) (h15 : f 15 = some r15)
    (he : mc_div_loop (c - 1,r7,r9,r10,r11,r14,r15,ys,zs) = (l',a,b,d,e,i,j,ys',zs'))
    (hp : mc_div_loop_pre (c - 1,r7,r9,r10,r11,r14,r15,ys,zs)) (hc : c ≠ 0) :
    Sp mc_div_loop_code ⟨f,xs,ys,zs,c⟩
      ⟨del [16,6,2,3,0,4,12,8,1] (wr 7 (some a) (wr 9 (some b) (wr 10 (some d) (wr 11 (some e)
        (wr 14 (some i) (wr 15 (some j) f)))))),xs,ys',zs',l'⟩ := by
  refine AWP_loop' (fun (l,a,b,d,e,i,j,ys,zs) =>
      ⟨del [16,6,2,3,0,4,12,8,1] (wr 7 (some a) (wr 9 (some b) (wr 10 (some d) (wr 11 (some e)
        (wr 14 (some i) (wr 15 (some j) f)))))),xs,ys,zs,l⟩)
    (fun (l,a,b,d,e,i,j,ys,zs) =>
      ⟨del [16,6,2,3,0,4,12,8,1] (wr 7 (some a) (wr 9 (some b) (wr 10 (some d) (wr 11 (some e)
        (wr 14 (some i) (wr 15 (some j) f)))))),xs,ys,zs,l⟩) he hp hc ?_ ?_
  · mc_eq
  · rintro ⟨l,r7,r9,r10,r11,r14,r15,ys,zs⟩ Q C h
    try unfold mc_div_loop_step at h
    mc_body h

theorem div3_spec {r2 r7 r9 r18 r19 a b d : HOL.word α} {l' xs' ys' zs'}
    (h2 : f 2 = some r2) (h7 : f 7 = some r7) (h9 : f 9 = some r9) (h18 : f 18 = some r18)
    (h19 : f 19 = some r19)
    (he : mc_div3 (c,r2,r7,r9,r18,r19,xs,ys,zs) = (l',a,b,d,xs',ys',zs'))
    (hp : mc_div3_pre (c,r2,r7,r9,r18,r19,xs,ys,zs)) :
    Sp mc_div3_code ⟨f,xs,ys,zs,c⟩
      ⟨del [17,15,14,16,4,12,1,11,10,8,19,18,9,7,2] (wr 0 (some a) (wr 3 (some b) (wr 6 (some d) f))),
        xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_div3_code
  mc_sl h

theorem div_spec {r0 r1 r3 a b d : HOL.word α} {l' xs' ys' zs'}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h3 : f 3 = some r3)
    (he : mc_div (c,r0,r1,r3,xs,ys,zs) = (l',a,b,d,xs',ys',zs'))
    (hp : mc_div_pre (c,r0,r1,r3,xs,ys,zs)) :
    Sp mc_div_code ⟨f,xs,ys,zs,c⟩
      ⟨del [17,15,14,16,4,12,11,10,8,19,18,9,7,2,1] (wr 0 (some a) (wr 3 (some b) (wr 6 (some d) f))),
        xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_div_code
  mc_sl h

theorem idiv0_spec {r0 r3 r6 r11 r20 a : HOL.word α} {l' xs' ys' zs'}
    (h0 : f 0 = some r0) (h3 : f 3 = some r3) (h6 : f 6 = some r6) (h11 : f 11 = some r11)
    (h20 : f 20 = some r20)
    (he : mc_idiv0 (c,r0,r3,r6,r11,r20,xs,ys,zs) = (l',a,xs',ys',zs'))
    (hp : mc_idiv0_pre (c,r0,r3,r6,r11,r20,xs,ys,zs)) :
    Sp mc_idiv0_code ⟨f,xs,ys,zs,c⟩
      ⟨del [10,9,8,4,2,1,20,6,3,0] (wr 11 (some a) f),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_idiv0_code
  mc_sl h

theorem idiv_spec {r3 r10 r11 a : HOL.word α} {l' xs' ys' zs'}
    (h3 : f 3 = some r3) (h10 : f 10 = some r10) (h11 : f 11 = some r11)
    (he : mc_idiv (c,r3,r10,r11,xs,ys,zs) = (l',a,xs',ys',zs'))
    (hp : mc_idiv_pre (c,r3,r10,r11,xs,ys,zs)) :
    Sp mc_idiv_code ⟨f,xs,ys,zs,c⟩
      ⟨del [21,17,15,14,16,12,19,18,7,9,8,4,2,1,20,6,0,10,3] (wr 11 (some a) f),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_idiv_code
  rw [← wr_eta 10 _ h10, ← wr_eta 11 _ h11]
  mc_sl h

theorem iop_spec {r0 r1 r3 a : HOL.word α} {l' xs' ys' zs'}
    (h0 : f 0 = some r0) (h1 : f 1 = some r1) (h3 : f 3 = some r3)
    (he : mc_iop (c,r0,r1,r3,xs,ys,zs) = (l',a,xs',ys',zs'))
    (hp : mc_iop_pre (c,r0,r1,r3,xs,ys,zs)) :
    Sp mc_iop_code ⟨f,xs,ys,zs,c⟩
      ⟨del [21,17,15,14,16,19,18,20,6,13,4,11,8,12,9,7,2,3,1,0] (wr 10 (some a) f),xs',ys',zs',l'⟩ := by
  obtain ⟨_, h⟩ := st_out he hp
  clear he hp
  unfold mc_iop_code
  rw [← wr_eta 3 _ h3]
  mc_sl h

end Aux.M12PartD

namespace word_bignumProof
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc

/- HOL4: SND (i2mw i2) <> [] <=> i2 <> 0 -/
theorem i2mw_NOT_NIL {α : Type} (i2 : Int) :
    (HOL.i2mw (α := α) i2).2 ≠ [] ↔ i2 ≠ 0 := by
  show (HOL.n2mw (Int.natAbs i2) : List (HOL.word α)) ≠ [] ↔ _
  rw [Ne, Aux.M12PartD.g_n2mw_nil, Int.natAbs_eq_zero]
/- HOL4: mw_ok (SND (i2mw fg)) -/
namespace multiword
/- HOL4: mw_ok xs ⇔ xs ≠ [] ⇒ LAST xs ≠ 0w -/
def mw_ok {α : Type} (xs : List (HOL.word α)) : Prop := xs ≠ [] → HOL.LAST xs ≠ HOL.n2w 0
end multiword
/- HOL4: mw_ok (SND (i2mw fg)) -/
theorem mw_ok_SND_i2mw {α : Type} (fg : Int) : multiword.mw_ok (HOL.i2mw (α := α) fg).2 := by
  intro h
  exact (Aux.M12PartD.g_mw_last _ (fun e => h ((Aux.M12PartD.g_n2mw_nil _).2 e))).2
/- HOL4: !cs. code_subset cs cs -/
theorem code_subset_refl_1 {κ α β : Type} (cs : α × List (κ × β)) : code_subset cs cs := by
  intro n v h
  exact h
/- HOL4: Corr mc_iop_code s
    (INR ((λ(l,r10,xs,ys,zs).
      delete_vars [21;17;15;14;16;19;18;20;6;13;4;11;8;12;9;7;2;3;1;0]
        (clock_write l (reg_write 10 (SOME r10)
          (array_write In1 xs (array_write In2 ys (array_write Out zs s)))))
      (mc_iop (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out))))
    (0 ∈ FDOM s.regs ∧ 1 ∈ FDOM s.regs ∧ 3 ∈ FDOM s.regs ∧
      mc_iop_pre (s.clock,s.regs⟨0⟩,s.regs⟨1⟩,s.regs⟨3⟩,s.arrays In1,s.arrays In2,s.arrays Out)) -/
theorem mc_iop_corr_thm {α : Type} (s : state α) :
    Corr mc_iop_code s
      (.inr (match mc_multiword.mc_iop
        (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r10,xs,ys,zs) => delete_vars [21,17,15,14,16,19,18,20,6,13,4,11,8,12,9,7,2,3,1,0]
          (clock_write l (reg_write 10 (some r10)
            (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧
       mc_multiword.mc_iop_pre (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1,
         HOL.FAPPLY s.regs 3, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr

end word_bignumProof
namespace Aux.M12PartD
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc word_bignumProof

theorem b_iop_ok : syntax_ok mc_iop_code := by
  show syntax_ok_aux mc_iop_code
  repeat' first
    | exact trivial
    | decide
    | (simp [exp_ok, ShiftN]; done)
    | apply And.intro
    | (intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega)

theorem b_iop_eval {α : Type} (code : word_bignum.mini)
    (f : Nat × HOL.word α × HOL.word α × HOL.word α × List (HOL.word α) × List (HOL.word α) × List (HOL.word α) →
      Nat × HOL.word α × List (HOL.word α) × List (HOL.word α) × List (HOL.word α))
    (fp : Nat × HOL.word α × HOL.word α × HOL.word α × List (HOL.word α) × List (HOL.word α) × List (HOL.word α) → Prop)
    (s0 : word_bignumProof.state α)
    (hc : Corr code s0
      (.inr (match f
        (s0.clock, HOL.FAPPLY s0.regs 0, HOL.FAPPLY s0.regs 1, HOL.FAPPLY s0.regs 3,
          s0.arrays .In1, s0.arrays .In2, s0.arrays .Out) with
        | (l,r10,xs,ys,zs) => delete_vars [21,17,15,14,16,19,18,20,6,13,4,11,8,12,9,7,2,3,1,0]
          (clock_write l (reg_write 10 (some r10)
            (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s0)))))))
      (HOL.FDOM s0.regs 0 ∧ HOL.FDOM s0.regs 1 ∧ HOL.FDOM s0.regs 3 ∧
       fp (s0.clock, HOL.FAPPLY s0.regs 0, HOL.FAPPLY s0.regs 1,
         HOL.FAPPLY s0.regs 3, s0.arrays .In1, s0.arrays .In2, s0.arrays .Out)))
    (l l2 : Nat) (r0 r1 r3 r10 : HOL.word α)
    (xs ys zs xs' ys' zs' : List (HOL.word α))
    (h : f (l, r0, r1, r3, xs, ys, zs) = (l2, r10, xs', ys', zs'))
    (hp : fp (l, r0, r1, r3, xs, ys, zs))
    (q0 : s0.regs.look 0 = some r0) (q1 : s0.regs.look 1 = some r1) (q3 : s0.regs.look 3 = some r3)
    (a1 : s0.arrays .In1 = xs) (a2 : s0.arrays .In2 = ys) (a3 : s0.arrays .Out = zs)
    (a4 : s0.clock = l) :
    Eval none s0 code (.inr
      (delete_vars [21,17,15,14,16,19,18,20,6,13,4,11,8,12,9,7,2,3,1,0]
        (clock_write l2 (reg_write 10 (some r10)
          (array_write .In1 xs' (array_write .In2 ys' (array_write .Out zs' s0))))))) := by
  rw [_root_.Aux.FAPPLY_of_look _ _ _ q0, _root_.Aux.FAPPLY_of_look _ _ _ q1,
    _root_.Aux.FAPPLY_of_look _ _ _ q3, a1, a2, a3, a4, h] at hc
  exact hc ⟨(_root_.Aux.FDOM_iff _ _).2 ⟨_, q0⟩, (_root_.Aux.FDOM_iff _ _).2 ⟨_, q1⟩,
    (_root_.Aux.FDOM_iff _ _).2 ⟨_, q3⟩, hp⟩

set_option maxHeartbeats 1000000 in
theorem b_iop_eval2 {α : Type} (s0 : word_bignumProof.state α)
    (l l2 : Nat) (r0 r1 r3 r10 : HOL.word α)
    (xs ys zs xs' ys' zs' : List (HOL.word α))
    (h : mc_multiword.mc_iop (l, r0, r1, r3, xs, ys, zs) = (l2, r10, xs', ys', zs'))
    (hp : mc_multiword.mc_iop_pre (l, r0, r1, r3, xs, ys, zs))
    (q0 : s0.regs.look 0 = some r0) (q1 : s0.regs.look 1 = some r1) (q3 : s0.regs.look 3 = some r3)
    (a1 : s0.arrays .In1 = xs) (a2 : s0.arrays .In2 = ys) (a3 : s0.arrays .Out = zs)
    (a4 : s0.clock = l) :
    Eval none s0 mc_iop_code (.inr
      (delete_vars [21,17,15,14,16,19,18,20,6,13,4,11,8,12,9,7,2,3,1,0]
        (clock_write l2 (reg_write 10 (some r10)
          (array_write .In1 xs' (array_write .In2 ys' (array_write .Out zs' s0))))))) :=
  b_iop_eval mc_iop_code mc_multiword.mc_iop mc_multiword.mc_iop_pre s0
    (mc_iop_corr_thm s0) l l2 r0 r1 r3 r10 xs ys zs xs' ys' zs' h hp q0 q1 q3 a1 a2 a3 a4

end Aux.M12PartD
namespace word_bignumProof
open HOL wordLang wordSem word_bignum asm stackLang backend_common misc

/- HOL4: ∀i1 i2 l' frame zs t ret_val n l iop p1 l1 i' cs.
    state_rel
      <|regs := FEMPTY⟨3 ↦ int_op_rep iop; 1 ↦ mc_header (i2mw i2); 0 ↦ mc_header (i2mw i1)⟩;
        arrays := (K zs)⦇In1 ↦ SND (i2mw i1); In2 ↦ SND (i2mw i2)⦈; clock := l|> t cs t frame ⇒
    (iop = Div ∨ iop = Mod ⇒ i2 ≠ 0) ⇒
    compile (dimindex (:α)) n l' 1 (n + 1,[]) mc_iop_code = (p1,l1,i',cs) ⇒
    get_var 0 t = SOME ret_val ⇒
    (mc_header (i2mw i2) = 0w ⇔ SND (i2mw i2) = []) ⇒
    (mc_header (i2mw i1) = 0w ⇔ SND (i2mw i1) = []) ⇒
    mc_div_max (SND (i2mw i1)) (SND (i2mw i2)) zs + 2 * LENGTH zs + 2 ≤ l ⇒
    LENGTH (SND (i2mw i1)) + LENGTH (SND (i2mw i2)) < LENGTH zs ⇒
    3 < dimindex (:α) ⇒ LENGTH zs < dimword (:α) DIV 2 ⇒
    iop ≠ Lt ⇒ iop ≠ Eq ⇒ iop ≠ Dec ⇒ good_dimindex (:α) ⇒ ... -/
theorem evaluate_mc_iop {α C F : Type}
    (i1 i2 : Int) (l' : Nat)
    (frame : HOL.set (HOL.set (HOL.word α × wordSem.word_loc α)))
    (zs : List (HOL.word α)) (t : wordSem.state α C F)
    (ret_val : wordSem.word_loc α) (n l : Nat) (iop : multiword.mw_op)
    (p1 : wordLang.prog) (l1 i' : Nat)
    (cs : Nat × List (word_bignum.mini × Nat × wordLang.prog)) :
    let s0 : state α :=
      { regs := HOL.FUPDATE (HOL.FUPDATE (HOL.FUPDATE HOL.FEMPTY
          (3, mc_multiword.int_op_rep iop))
          (1, mc_multiword.mc_header (HOL.i2mw (α := α) i2)))
          (0, mc_multiword.mc_header (HOL.i2mw (α := α) i1))
        arrays := HOL.UPDATE .In2 (HOL.i2mw (α := α) i2).2
          (HOL.UPDATE .In1 (HOL.i2mw (α := α) i1).2 (HOL.K zs))
        clock := l };
    state_rel s0 t cs t frame →
    (iop = .Div ∨ iop = .Mod → i2 ≠ 0) →
    word_bignum.compile (HOL.dimindex α) n l' 1 (n + 1, []) mc_iop_code = (p1,l1,i',cs) →
    wordSem.get_var 0 t = some ret_val →
    (mc_multiword.mc_header (HOL.i2mw (α := α) i2) = HOL.n2w 0 ↔
      (HOL.i2mw (α := α) i2).2 = []) →
    (mc_multiword.mc_header (HOL.i2mw (α := α) i1) = HOL.n2w 0 ↔
      (HOL.i2mw (α := α) i1).2 = []) →
    mc_multiword.mc_div_max (HOL.i2mw (α := α) i1).2 (HOL.i2mw (α := α) i2).2 zs +
        2 * zs.length + 2 ≤ l →
    (HOL.i2mw (α := α) i1).2.length + (HOL.i2mw (α := α) i2).2.length < zs.length →
    3 < HOL.dimindex α → zs.length < HOL.dimword α / 2 →
    iop ≠ .Lt → iop ≠ .Eq → iop ≠ .Dec → misc.good_dimindex α →
    ∃ (zs1 : List (HOL.word α)) (l2 : Nat) (t2 : wordSem.state α C F),
      mc_multiword.mc_iop
          (l, mc_multiword.mc_header (HOL.i2mw (α := α) i1),
            mc_multiword.mc_header (HOL.i2mw (α := α) i2),
            mc_multiword.int_op_rep iop, (HOL.i2mw (α := α) i1).2,
            (HOL.i2mw (α := α) i2).2, zs) =
        (l2, mc_multiword.mc_header (HOL.i2mw (α := α) (multiword.int_op iop i1 i2)),
          (HOL.i2mw (α := α) i1).2, (HOL.i2mw (α := α) i2).2,
          (HOL.i2mw (α := α) (multiword.int_op iop i1 i2)).2 ++ zs1) ∧
      ((HOL.i2mw (α := α) (multiword.int_op iop i1 i2)).2 ++ zs1).length = zs.length ∧
      l ≤ l2 + mc_multiword.mc_div_max (HOL.i2mw (α := α) i1).2
        (HOL.i2mw (α := α) i2).2 zs + 2 * zs.length + 2 ∧
      wordSem.evaluate (wordLang.prog.Seq p1 (wordLang.prog.Return 0 [0]), t) =
        wordSem.evaluate (wordLang.prog.Return 0 [0], t2) ∧
        0 < i' ∧ t2.stack = t.stack ∧ wordSem.get_var 0 t2 = some ret_val ∧
        state_rel
          (delete_vars [21,17,15,14,16,19,18,20,6,13,4,11,8,12,9,7,2,3,1,0]
            (clock_write l2 (reg_write 10
              (some (mc_multiword.mc_header (HOL.i2mw (α := α) (multiword.int_op iop i1 i2))))
              (array_write .In1 (HOL.i2mw (α := α) i1).2
                (array_write .In2 (HOL.i2mw (α := α) i2).2
                  (array_write .Out ((HOL.i2mw (α := α) (multiword.int_op iop i1 i2)).2 ++ zs1) s0))))))
          t2 cs t frame ∧ t2.code = t.code := by
  intro s0 hr hnz hcomp h0 _ _ hl hz hdim hD n1 n2 n3 hd
  obtain ⟨zs1, l2, ⟨h1, hp⟩, h2, h3⟩ :=
    Aux.M12PartD.b_iop (α := α) i1 i2 iop zs l hnz hl hz hdim hD n1 n2 n3
  have hev := Aux.M12PartD.b_iop_eval2 s0 l l2 _ _ _ _ _ _ _ _ _ _ h1 hp
    (by simp [s0, HOL.FUPDATE]) (by simp [s0, HOL.FUPDATE]) (by simp [s0, HOL.FUPDATE])
    (by simp [s0, HOL.UPDATE]) (by simp [s0, HOL.UPDATE]) (by simp [s0, HOL.UPDATE, HOL.K]) rfl
  obtain ⟨t2, res, k1, k2, k3, k4, k5, k6, k7⟩ :=
    compile_thm (t0 := t) (frame := frame) none s0 mc_iop_code _ n l' 1 (n + 1, []) p1
      (.Return 0 [0]) l1 i' cs cs t ret_val hev
      ⟨hcomp, hr, by omega, Aux.M12PartD.b_iop_ok, fun _ _ h => h,
        fun _ e => (by cases e), fun _ e => (by unfold mc_iop_code at e; cases e), h0, hd⟩
  exact ⟨zs1, l2, t2, h1, h2, h3, k1.trans k2, k3, k4, k5, k6, k7⟩
/- HOL4: Corr mc_add1_call_code s (INR ((λ(l,r11,zs). delete_vars [0;10;6;2] (clock_write l (reg_write 11 (SOME r11) (array_write Out zs s)))) (mc_add1_call (s.clock,s.regs⟨2⟩,s.regs⟨6⟩,s.regs⟨11⟩,s.arrays Out)))) (2 ∈ FDOM s.regs ∧ 6 ∈ FDOM s.regs ∧ 11 ∈ FDOM s.regs ∧ mc_add1_call_pre (s.clock,s.regs⟨2⟩,s.regs⟨6⟩,s.regs⟨11⟩,s.arrays Out)) -/
theorem mc_add1_call_corr_thm {α : Type} (s : state α) :
    Corr mc_add1_call_code s
      (.inr (match mc_multiword.mc_add1_call
        (s.clock, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 11, s.arrays .Out) with
        | (l,r11,zs) => delete_vars [0,10,6,2] (clock_write l (reg_write 11 (some r11) (array_write .Out zs s)))))
      (HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_add1_call_pre (s.clock, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 6,
         HOL.FAPPLY s.regs 11, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_add1_code s (INR ((λ(l,r11,zs). delete_vars [0;10;2] (clock_write l (reg_write 11 (SOME r11) (array_write Out zs s)))) (mc_add1 (s.clock−1,s.regs⟨2⟩,s.regs⟨10⟩,s.regs⟨11⟩,s.arrays Out)))) ((2 ∈ FDOM s.regs ∧ 10 ∈ FDOM s.regs ∧ 11 ∈ FDOM s.regs ∧ mc_add1_pre (...)) ∧ s.clock ≠ 0) -/
theorem mc_add1_corr_thm {α : Type} (s : state α) :
    Corr mc_add1_code s
      (.inr (match mc_multiword.mc_add1
        (s.clock - 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .Out) with
        | (l,r11,zs) => delete_vars [0,10,2] (clock_write l (reg_write 11 (some r11) (array_write .Out zs s)))))
      ((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
        mc_multiword.mc_add1_pre (s.clock - 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 11, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_add_code s (INR ((λ(l,r1,r2,r8,r9,r10,xs,ys,zs). delete_vars [3] (clock_write l (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 8 (SOME r8) (reg_write 9 (SOME r9) (reg_write 10 (SOME r10) (array_write In1 xs (array_write In2 ys (array_write Out zs s)))))))))) (mc_add (...))) (1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ 8 ∈ FDOM s.regs ∧ 9 ∈ FDOM s.regs ∧ 10 ∈ FDOM s.regs ∧ mc_add_pre (...)) -/
theorem mc_add_corr_thm {α : Type} (s : state α) :
    Corr mc_add_code s
      (.inr (match mc_multiword.mc_add
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r2,r8,r9,r10,xs,ys,zs) => delete_vars [3] (clock_write l (reg_write 1 (some r1) (reg_write 2 (some r2)
          (reg_write 8 (some r8) (reg_write 9 (some r9) (reg_write 10 (some r10)
            (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
       mc_multiword.mc_add_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_adj_cmp_code s (INR ((λ(r0,r3,r8). delete_vars [] (reg_write 0 (SOME r0) (reg_write 3 (SOME r3) (reg_write 8 (SOME r8) s))) (mc_adj_cmp (...)))) (...) -/
theorem mc_adj_cmp_corr_thm {α : Type} (s : state α) :
    Corr mc_adj_cmp_code s
      (.inr (match mc_multiword.mc_adj_cmp
        (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8) with
        | (r0,r3,r8) => delete_vars [] (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 8 (some r8) s)))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧
       mc_multiword.mc_adj_cmp_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8)) := by mc_corr
/- HOL4: Corr mc_calc_d_code s (INR ((λ(l,r2). delete_vars [1] (clock_write l (reg_write 2 (SOME r2) s))) (mc_calc_d (...)))) ((1 ∈ FDOM s.regs ∧ 2 ∈ FDOM s.regs ∧ mc_calc_d_pre (...)) ∧ s.clock ≠ 0) -/
theorem mc_calc_d_corr_thm {α : Type} (s : state α) :
    Corr mc_calc_d_code s
      (.inr (match mc_multiword.mc_calc_d
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2) with
        | (l,r2) => delete_vars [1] (clock_write l (reg_write 2 (some r2) s))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧
        mc_multiword.mc_calc_d_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_cmp2_code s (INR ((λ(r0,r1,r2,r10,r11). delete_vars [] (reg_write 0 (SOME r0) (reg_write 1 (SOME r1) (reg_write 2 (SOME r2) (reg_write 10 (SOME r10) (reg_write 11 (SOME r11) s))))) (mc_cmp2 (...)))) (...) -/
theorem mc_cmp2_corr_thm {α : Type} (s : state α) :
    Corr mc_cmp2_code s
      (.inr (match mc_multiword.mc_cmp2
        (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11) with
        | (r0,r1,r2,r10,r11) => delete_vars [] (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 2 (some r2)
          (reg_write 10 (some r10) (reg_write 11 (some r11) s)))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_cmp2_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11)) := by mc_corr
/- HOL4: Corr mc_cmp3_code s (INR ((λ(r0,r1,r2,r3,r9,r10,r11). delete_vars [] (...) (mc_cmp3 (...)))) (...)) -/
theorem mc_cmp3_corr_thm {α : Type} (s : state α) :
    Corr mc_cmp3_code s
      (.inr (match mc_multiword.mc_cmp3
        (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11) with
        | (r0,r1,r2,r3,r9,r10,r11) => delete_vars [] (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 2 (some r2)
          (reg_write 3 (some r3) (reg_write 9 (some r9) (reg_write 10 (some r10) (reg_write 11 (some r11) s)))))))) )
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_cmp3_pre (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11)) := by mc_corr
/- HOL4: Corr mc_cmp_code s (INR ((λ(l,r10,xs,ys). delete_vars [9;8] (clock_write l (reg_write 10 (SOME r10) (array_write In1 xs (array_write In2 ys s)))) (mc_cmp (...)))) ((10 ∈ FDOM s.regs ∧ mc_cmp_pre (...)) ∧ s.clock ≠ 0) -/
theorem mc_cmp_corr_thm {α : Type} (s : state α) :
    Corr mc_cmp_code s
      (.inr (match mc_multiword.mc_cmp
        (s.clock - 1, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2) with
        | (l,r10,xs,ys) => delete_vars [9,8] (clock_write l (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys s))))))
      ((HOL.FDOM s.regs 10 ∧ mc_multiword.mc_cmp_pre (s.clock - 1, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_copy_down_code s (INR ((λ(l,zs). delete_vars [0;11;10;8] (clock_write l (array_write Out zs s))) (mc_copy_down (...)))) (...) -/
theorem mc_copy_down_corr_thm {α : Type} (s : state α) :
    Corr mc_copy_down_code s
      (.inr (match mc_multiword.mc_copy_down
        (s.clock - 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .Out) with
        | (l,zs) => delete_vars [0,11,10,8] (clock_write l (array_write .Out zs s))))
      ((HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
        mc_multiword.mc_copy_down_pre (s.clock - 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_copy_over_code s (INR ((λ(l,xs,zs). delete_vars [0;10] (clock_write l (array_write In1 xs (array_write Out zs s))) (mc_copy_over (...)))) (...) -/
theorem mc_copy_over_corr_thm {α : Type} (s : state α) :
    Corr mc_copy_over_code s
      (.inr (match mc_multiword.mc_copy_over
        (s.clock - 1, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .Out) with
        | (l,xs,zs) => delete_vars [0,10] (clock_write l (array_write .In1 xs (array_write .Out zs s)))))
      ((HOL.FDOM s.regs 10 ∧ mc_multiword.mc_copy_over_pre (s.clock - 1, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_compare_code s (INR ((λ(l,r10,xs,ys). delete_vars [9;8;11] (clock_write l (reg_write 10 (SOME r10) (array_write In1 xs (array_write In2 ys s)))) (mc_compare (...)))) (...) -/
theorem mc_compare_corr_thm {α : Type} (s : state α) :
    Corr mc_compare_code s
      (.inr (match mc_multiword.mc_compare
        (s.clock, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .In1, s.arrays .In2) with
        | (l,r10,xs,ys) => delete_vars [9,8,11] (clock_write l (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys s))))))
      (HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_compare_pre (s.clock, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .In1, s.arrays .In2)) := by mc_corr
/- HOL4: Corr mc_div_r1_code s (INR ((λ(r0,r1,r2). delete_vars [] (...) (mc_div_r1 (...)))) (...)) -/
theorem mc_div_r1_corr_thm {α : Type} (s : state α) :
    Corr mc_div_r1_code s
      (.inr (match mc_multiword.mc_div_r1
        (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2) with
        | (r0,r1,r2) => delete_vars [] (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 2 (some r2) s)))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧
       mc_multiword.mc_div_r1_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2)) := by mc_corr
/- HOL4: Corr mc_imul1_code s (INR ((λ(r10,r11,r13). delete_vars [] (...) (mc_imul1 (...)))) (...)) -/
theorem mc_imul1_corr_thm {α : Type} (s : state α) :
    Corr mc_imul1_code s
      (.inr (match mc_multiword.mc_imul1
        (HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11) with
        | (r10,r11,r13) => delete_vars [] (reg_write 10 (some r10) (reg_write 11 (some r11) (reg_write 13 (some r13) s)))))
      (HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_imul1_pre (HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11)) := by mc_corr
/- HOL4: Corr mc_idiv_mod_header_code s (INR (delete_vars [11] (reg_write 6 (SOME (mc_idiv_mod_header (...))) s))) (...) -/
theorem mc_idiv_mod_header_corr_thm {α : Type} (s : state α) :
    Corr mc_idiv_mod_header_code s
      (.inr (delete_vars [11] (reg_write 6 (some (mc_multiword.mc_idiv_mod_header
        (HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 11))) s)))
      (HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_idiv_mod_header_pre (HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 11)) := by mc_corr
/- HOL4: Corr mc_isub_flip_code s (INR ((λ(r1,r3). delete_vars [] (...) (mc_isub_flip (...)))) (...)) -/
theorem mc_isub_flip_corr_thm {α : Type} (s : state α) :
    Corr mc_isub_flip_code s
      (.inr (match mc_multiword.mc_isub_flip
        (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3) with
        | (r1,r3) => delete_vars [] (reg_write 1 (some r1) (reg_write 3 (some r3) s))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧
       mc_multiword.mc_isub_flip_pre (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3)) := by mc_corr
/- HOL4: Corr mc_single_div_code s (INR ((λ(r0,r2,r9). delete_vars [] (...) (mc_single_div (...)))) (...) -/
theorem mc_single_div_corr_thm {α : Type} (s : state α) :
    Corr mc_single_div_code s
      (.inr (match mc_multiword.mc_single_div
        (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9) with
        | (r0,r2,r9) => delete_vars [] (reg_write 0 (some r0) (reg_write 2 (some r2) (reg_write 9 (some r9) s)))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 9 ∧
       mc_multiword.mc_single_div_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9)) := by mc_corr
/- HOL4: Corr mc_single_mul_code s (INR ((λ(r0,r1,r2). delete_vars [4] (...) (mc_single_mul (...)))) (...) -/
theorem mc_single_mul_corr_thm {α : Type} (s : state α) :
    Corr mc_single_mul_code s
      (.inr (match mc_multiword.mc_single_mul
        (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2) with
        | (r0,r1,r2) => delete_vars [4] (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 2 (some r2) s)))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧
       mc_multiword.mc_single_mul_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2)) := by mc_corr
/- HOL4: Corr mc_single_mul_add_code s (INR ((λ(r0,r1,r2,r3). delete_vars [4] (...) (mc_single_mul_add (...)))) (...) -/
theorem mc_single_mul_add_corr_thm {α : Type} (s : state α) :
    Corr mc_single_mul_add_code s
      (.inr (match mc_multiword.mc_single_mul_add
        (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 3) with
        | (r0,r1,r2,r3) => delete_vars [4] (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 3 (some r3) s))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 3 ∧
       mc_multiword.mc_single_mul_add_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 3)) := by mc_corr
/- HOL4: Corr mc_sub1_code s (INR (delete_vars [] (reg_write 6 (SOME (mc_sub1 s.regs⟨6⟩)) s))) (6 IN FDOM s.regs /\ mc_sub1_pre s.regs⟨6⟩) -/
theorem mc_sub1_corr_thm {α : Type} (s : state α) :
    Corr mc_sub1_code s (.inr (delete_vars [] (reg_write 6 (some (mc_multiword.mc_sub1 (HOL.FAPPLY s.regs 6))) s)))
      (HOL.FDOM s.regs 6 ∧ mc_multiword.mc_sub1_pre (HOL.FAPPLY s.regs 6)) := by mc_corr
/- HOL4: Corr mc_mul_by_single2_code s (INR ((λ(r1,r2,r3,r6,r7,r8). delete_vars [12;0;4] (...) (mc_mul_by_single2 (...)))) (...) -/
theorem mc_mul_by_single2_corr_thm {α : Type} (s : state α) :
    Corr mc_mul_by_single2_code s
      (.inr (match mc_multiword.mc_mul_by_single2
        (HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8) with
        | (r1,r2,r3,r6,r7,r8) => delete_vars [12,0,4] (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 3 (some r3)
          (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8) s))))))))
      (HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧
       mc_multiword.mc_mul_by_single2_pre (HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8)) := by mc_corr
/- HOL4: Corr mc_div0_code s (INR ((λ(l,r0,r3,r6,xs,ys,zs). delete_vars [11;10;1] (clock_write l (reg_write 0 (SOME r0) (reg_write 3 (SOME r3) (reg_write 6 (SOME r6) (array_write In1 xs (array_write In2 ys (array_write Out zs s)))))))) (mc_div0 (...)))) (0 IN FDOM s.regs /\ 1 IN FDOM s.regs /\ 3 IN FDOM s.regs /\ mc_div0_pre (...)) -/
theorem mc_div0_corr_thm {α : Type} (s : state α) :
    Corr mc_div0_code s
      (.inr (match mc_multiword.mc_div0
        (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r0,r3,r6,xs,ys,zs) => delete_vars [11,10,1]
          (clock_write l (reg_write 0 (some r0) (reg_write 3 (some r3)
            (reg_write 6 (some r6) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧
       mc_multiword.mc_div0_pre (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1,
         HOL.FAPPLY s.regs 3, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div1_code s (INR ((λ(l,r0,r3,r6,xs,ys,zs). delete_vars [8;9;10;2;14;1] (...) (mc_div1 (...)))) (...)) -/
theorem mc_div1_corr_thm {α : Type} (s : state α) :
    Corr mc_div1_code s
      (.inr (match mc_multiword.mc_div1
        (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r0,r3,r6,xs,ys,zs) => delete_vars [8,9,10,2,14,1]
          (clock_write l (reg_write 0 (some r0) (reg_write 3 (some r3)
            (reg_write 6 (some r6) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧
       mc_multiword.mc_div1_pre (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1,
         HOL.FAPPLY s.regs 3, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div2_code s (INR ((λ(l,r0,r3,r6,xs,ys,zs). delete_vars [2;9;18;11;10;8;7] (...) (mc_div2 (...)))) (...)) -/
theorem mc_div2_corr_thm {α : Type} (s : state α) :
    Corr mc_div2_code s
      (.inr (match mc_multiword.mc_div2
        (s.clock, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 18, s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r0,r3,r6,xs,ys,zs) => delete_vars [2,9,18,11,10,8,7]
          (clock_write l (reg_write 0 (some r0) (reg_write 3 (some r3)
            (reg_write 6 (some r6) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))
      (HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧ HOL.FDOM s.regs 18 ∧
       mc_multiword.mc_div2_pre (s.clock, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 18,
         s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div3_code s (INR ((λ(l,r0,r3,r6,xs,ys,zs). delete_vars [17;15;14;16;4;12;1;11;10;8;19;18;9;7;2] (...) (mc_div3 (...)))) (...)) -/
theorem mc_div3_corr_thm {α : Type} (s : state α) :
    Corr mc_div3_code s
      (.inr (match mc_multiword.mc_div3
        (s.clock, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 18, HOL.FAPPLY s.regs 19, s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r0,r3,r6,xs,ys,zs) => delete_vars [17,15,14,16,4,12,1,11,10,8,19,18,9,7,2]
          (clock_write l (reg_write 0 (some r0) (reg_write 3 (some r3)
            (reg_write 6 (some r6) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))
      (HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 18 ∧ HOL.FDOM s.regs 19 ∧
       mc_multiword.mc_div3_pre (s.clock, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 7,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 18, HOL.FAPPLY s.regs 19,
         s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div_adjust_code s (INR ((λ(l,r6,r7,r9,r10,r11,ys,zs). delete_vars [8;2;3;0;4;12;1] (...) (mc_div_adjust (...)))) (...)) -/
theorem mc_div_adjust_corr_thm {α : Type} (s : state α) :
    Corr mc_div_adjust_code s
      (.inr (match mc_multiword.mc_div_adjust
        (s.clock, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 10, s.arrays .In2, s.arrays .Out) with
        | (l,r6,r7,r9,r10,r11,ys,zs) => delete_vars [8,2,3,0,4,12,1]
          (clock_write l (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 9 (some r9)
            (reg_write 10 (some r10) (reg_write 11 (some r11)
              (array_write .In2 ys (array_write .Out zs s))))))))))
      (HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
       mc_multiword.mc_div_adjust_pre (s.clock, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div_code s (INR ((λ(l,r0,r3,r6,xs,ys,zs). delete_vars [...] (...) (mc_div (...)))) (...)) -/
theorem mc_div_corr_thm {α : Type} (s : state α) :
    Corr mc_div_code s
      (.inr (match mc_multiword.mc_div
        (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r0,r3,r6,xs,ys,zs) => delete_vars [17,15,14,16,4,12,11,10,8,19,18,9,7,2,1]
          (clock_write l (reg_write 0 (some r0) (reg_write 3 (some r3)
            (reg_write 6 (some r6) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧
       mc_multiword.mc_div_pre (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1,
         HOL.FAPPLY s.regs 3, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div_guess_code s (INR ((λ(l,r6,r7,r8,r9,r10,r11). delete_vars [0;3;2;1;12;4] (...) (mc_div_guess (...)))) (...)) -/
theorem mc_div_guess_corr_thm {α : Type} (s : state α) :
    Corr mc_div_guess_code s
      (.inr (match mc_multiword.mc_div_guess
        (s.clock, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11) with
        | (l,r6,r7,r8,r9,r10,r11) => delete_vars [0,3,2,1,12,4]
          (clock_write l (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (reg_write 11 (some r11) s)))))))))
      (HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_div_guess_pre (s.clock, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11)) := by mc_corr
/- HOL4: Corr mc_div_loop_code s (INR ((λ(l,r7,r9,r10,r11,r14,r15,ys,zs). delete_vars [...] (...) (mc_div_loop (...)))) (...)) -/
theorem mc_div_loop_corr_thm {α : Type} (s : state α) :
    Corr mc_div_loop_code s
      (.inr (match mc_multiword.mc_div_loop
        (s.clock - 1, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 14, HOL.FAPPLY s.regs 15,
          s.arrays .In2, s.arrays .Out) with
        | (l,r7,r9,r10,r11,r14,r15,ys,zs) => delete_vars [16,6,2,3,0,4,12,8,1]
          (clock_write l (reg_write 7 (some r7) (reg_write 9 (some r9) (reg_write 10 (some r10)
            (reg_write 11 (some r11) (reg_write 14 (some r14) (reg_write 15 (some r15)
              (array_write .In2 ys (array_write .Out zs s)))))))))))
      ((HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
        HOL.FDOM s.regs 14 ∧ HOL.FDOM s.regs 15 ∧
        mc_multiword.mc_div_loop_pre (s.clock - 1, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 14, HOL.FAPPLY s.regs 15,
          s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_div_sub1_code s (INR ((λ(l,r1,r8,r9,r10,ys,zs). delete_vars [4] (...) (mc_div_sub1 (...)))) (...)) -/
theorem mc_div_sub1_corr_thm {α : Type} (s : state α) :
    Corr mc_div_sub1_code s
      (.inr (match mc_multiword.mc_div_sub1
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r8,r9,r10,ys,zs) => delete_vars [4]
          (clock_write l (reg_write 1 (some r1) (reg_write 8 (some r8) (reg_write 9 (some r9)
            (reg_write 10 (some r10) (array_write .In2 ys (array_write .Out zs s)))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧
       mc_multiword.mc_div_sub1_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div_sub_aux1_code s (INR ((λ(l,r1,r4,r8,r9,r10,ys,zs). delete_vars [] (...) (mc_div_sub_aux1 (...)))) (...)) -/
theorem mc_div_sub_aux1_corr_thm {α : Type} (s : state α) :
    Corr mc_div_sub_aux1_code s
      (.inr (match mc_multiword.mc_div_sub_aux1
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 4, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r4,r8,r9,r10,ys,zs) => delete_vars []
          (clock_write l (reg_write 1 (some r1) (reg_write 4 (some r4) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In2 ys (array_write .Out zs s))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 4 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
        mc_multiword.mc_div_sub_aux1_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 4,
          HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_div_sub_aux_code s (INR ((λ(l,r1,r4,r8,r9,r10,ys,zs). delete_vars [] (...) (mc_div_sub_aux (...)))) (...)) -/
theorem mc_div_sub_aux_corr_thm {α : Type} (s : state α) :
    Corr mc_div_sub_aux_code s
      (.inr (match mc_multiword.mc_div_sub_aux
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r4,r8,r9,r10,ys,zs) => delete_vars []
          (clock_write l (reg_write 1 (some r1) (reg_write 4 (some r4) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In2 ys (array_write .Out zs s))))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧
       mc_multiword.mc_div_sub_aux_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div_sub_call_code s (INR ((λ(l,r6,ys,zs). delete_vars [10;3;9;8;4;2;1] (...) (mc_div_sub_call (...)))) (...)) -/
theorem mc_div_sub_call_corr_thm {α : Type} (s : state α) :
    Corr mc_div_sub_call_code s
      (.inr (match mc_multiword.mc_div_sub_call
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 6, s.arrays .In2, s.arrays .Out) with
        | (l,r6,ys,zs) => delete_vars [10,3,9,8,4,2,1]
          (clock_write l (reg_write 6 (some r6) (array_write .In2 ys (array_write .Out zs s))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 6 ∧
       mc_multiword.mc_div_sub_call_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2,
         HOL.FAPPLY s.regs 6, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_div_sub_code s (INR ((λ(r0,r3,r8). delete_vars [] (...) (mc_div_sub (...)))) (...)) -/
theorem mc_div_sub_corr_thm {α : Type} (s : state α) :
    Corr mc_div_sub_code s
      (.inr (match mc_multiword.mc_div_sub (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8) with
        | (r0,r3,r8) => delete_vars [] (reg_write 0 (some r0) (reg_write 3 (some r3) (reg_write 8 (some r8) s)))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧
       mc_multiword.mc_div_sub_pre (HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8)) := by mc_corr
/- HOL4: Corr mc_div_sub_loop_code s (INR ((λ(l,r6,r7,r9,r10,r11,ys,zs). delete_vars [...] (...) (mc_div_sub_loop (...)))) (...)) -/
theorem mc_div_sub_loop_corr_thm {α : Type} (s : state α) :
    Corr mc_div_sub_loop_code s
      (.inr (match mc_multiword.mc_div_sub_loop
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7,
          HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11,
          HOL.FAPPLY s.regs 12, s.arrays .In2, s.arrays .Out) with
        | (l,r6,r7,r9,r10,r11,ys,zs) => delete_vars [2,3,0,4,12,8,1]
          (clock_write l (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 9 (some r9)
            (reg_write 10 (some r10) (reg_write 11 (some r11) (array_write .In2 ys (array_write .Out zs s))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧
        HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧ HOL.FDOM s.regs 12 ∧
        mc_multiword.mc_div_sub_loop_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 6,
          HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 12, s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_div_test_code s (INR ((λ(l,r6,r7,r8,r9,r10,r11). delete_vars [0;3;2;1;12;4] (...) (mc_div_test (...)))) (...)) -/
theorem mc_div_test_corr_thm {α : Type} (s : state α) :
    Corr mc_div_test_code s
      (.inr (match mc_multiword.mc_div_test
        (s.clock - 1, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11) with
        | (l,r6,r7,r8,r9,r10,r11) => delete_vars [0,3,2,1,12,4]
          (clock_write l (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (reg_write 11 (some r11) s)))))))))
      ((HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
        HOL.FDOM s.regs 11 ∧ mc_multiword.mc_div_test_pre (s.clock - 1, HOL.FAPPLY s.regs 6,
          HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 11)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_fix_code s (INR ((λ(l,r8,r10,zs). delete_vars [] (...) (mc_fix (...)))) (...)) -/
theorem mc_fix_corr_thm {α : Type} (s : state α) :
    Corr mc_fix_code s
      (.inr (match mc_multiword.mc_fix
        (s.clock - 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 10, s.arrays .Out) with
        | (l,r8,r10,zs) => delete_vars [] (clock_write l (reg_write 8 (some r8) (reg_write 10 (some r10) (array_write .Out zs s))))))
      ((HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 10 ∧ mc_multiword.mc_fix_pre
        (s.clock - 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 10, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_iadd1_code s (INR ((λ(r1,r2,r0,xs,ys). delete_vars [8] (...) (mc_iadd1 (...)))) (...)) -/
theorem mc_iadd1_corr_thm {α : Type} (s : state α) :
    Corr mc_iadd1_code s
      (.inr (match mc_multiword.mc_iadd1
        (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, s.arrays .In1, s.arrays .In2) with
        | (r1,r2,r0,xs,ys) => delete_vars [8] (reg_write 1 (some r1) (reg_write 2 (some r2)
          (reg_write 0 (some r0) (array_write .In1 xs (array_write .In2 ys s)))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ mc_multiword.mc_iadd1_pre
        (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, s.arrays .In1, s.arrays .In2)) := by mc_corr
/- HOL4: Corr mc_iadd2_code s (INR ((λ(r1,r2,r0,r12,xs,ys). delete_vars [8;10] (...) (mc_iadd2 (...)))) (...)) -/
theorem mc_iadd2_corr_thm {α : Type} (s : state α) :
    Corr mc_iadd2_code s
      (.inr (match mc_multiword.mc_iadd2
        (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 12,
          s.arrays .In1, s.arrays .In2) with
        | (r1,r2,r0,r12,xs,ys) => delete_vars [8,10] (reg_write 1 (some r1) (reg_write 2 (some r2)
          (reg_write 0 (some r0) (reg_write 12 (some r12) (array_write .In1 xs (array_write .In2 ys s))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 12 ∧
       mc_multiword.mc_iadd2_pre (HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 10,
         HOL.FAPPLY s.regs 12, s.arrays .In1, s.arrays .In2)) := by mc_corr
/- HOL4: Corr mc_iadd3_code s (INR ((λ(xs,ys). delete_vars [0] (...) (mc_iadd3 (...)))) (...)) -/
theorem mc_iadd3_corr_thm {α : Type} (s : state α) :
    Corr mc_iadd3_code s
      (.inr (match mc_multiword.mc_iadd3 (HOL.FAPPLY s.regs 0, s.arrays .In1, s.arrays .In2) with
        | (xs,ys) => delete_vars [0] (array_write .In1 xs (array_write .In2 ys s))))
      (HOL.FDOM s.regs 0 ∧ mc_multiword.mc_iadd3_pre (HOL.FAPPLY s.regs 0, s.arrays .In1, s.arrays .In2)) := by mc_corr
/- HOL4: Corr mc_iadd_code s (INR ((λ(l,r10,xs,ys,zs). delete_vars [12;9;11;0;8;3;2;1] (...) (mc_iadd (...)))) (...)) -/
theorem mc_iadd_corr_thm {α : Type} (s : state α) :
    Corr mc_iadd_code s
      (.inr (match mc_multiword.mc_iadd
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r10,xs,ys,zs) => delete_vars [12,9,11,0,8,3,2,1]
          (clock_write l (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ mc_multiword.mc_iadd_pre
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_idiv0_code s (INR ((λ(l,r11,xs,ys,zs). delete_vars [...] (...) (mc_idiv0 (...)))) (...)) -/
theorem mc_idiv0_corr_thm {α : Type} (s : state α) :
    Corr mc_idiv0_code s
      (.inr (match mc_multiword.mc_idiv0
        (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 6,
          HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 20, s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r11,xs,ys,zs) => delete_vars [10,9,8,4,2,1,20,6,3,0]
          (clock_write l (reg_write 11 (some r11) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))
      (HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 11 ∧ HOL.FDOM s.regs 20 ∧
       mc_multiword.mc_idiv0_pre (s.clock, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 3,
         HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 20, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_idiv_code s (INR ((λ(l,r11,xs,ys,zs). delete_vars [...] (...) (mc_idiv (...)))) (...)) -/
theorem mc_idiv_corr_thm {α : Type} (s : state α) :
    Corr mc_idiv_code s
      (.inr (match mc_multiword.mc_idiv
        (s.clock, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r11,xs,ys,zs) => delete_vars [21,17,15,14,16,12,19,18,7,9,8,4,2,1,20,6,0,10,3]
          (clock_write l (reg_write 11 (some r11) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))
      (HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_idiv_pre (s.clock, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 10,
         HOL.FAPPLY s.regs 11, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_imul_code s (INR ((λ(l,r10,xs,ys,zs). delete_vars [...] (...) (mc_imul (...)))) (...)) -/
theorem mc_imul_corr_thm {α : Type} (s : state α) :
    Corr mc_imul_code s
      (.inr (match mc_multiword.mc_imul
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r10,xs,ys,zs) => delete_vars [13,0,3,4,11,8,12,9,7,2,1]
          (clock_write l (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ mc_multiword.mc_imul_pre
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_mul_by_single_code s (...) -/
theorem mc_mul_by_single_corr_thm {α : Type} (s : state α) :
    Corr mc_mul_by_single_code s
      (.inr (match mc_multiword.mc_mul_by_single
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .In1, s.arrays .Out) with
        | (l,r1,r8,r9,r10,xs,zs) => delete_vars [3,0,2,4,11]
          (clock_write l (reg_write 1 (some r1) (reg_write 8 (some r8) (reg_write 9 (some r9)
            (reg_write 10 (some r10) (array_write .In1 xs (array_write .Out zs s)))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
        mc_multiword.mc_mul_by_single_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .In1, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_mul_code s (...) -/
theorem mc_mul_corr_thm {α : Type} (s : state α) :
    Corr mc_mul_code s
      (.inr (match mc_multiword.mc_mul
        (s.clock - 1, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 12,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r10,xs,ys,zs) => delete_vars [1,0,2,3,4,11,8,12,9,7]
          (clock_write l (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))
      ((HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 12 ∧
        mc_multiword.mc_mul_pre (s.clock - 1, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 12, s.arrays .In1, s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_mul_pass_code s (...) -/
theorem mc_mul_pass_corr_thm {α : Type} (s : state α) :
    Corr mc_mul_pass_code s
      (.inr (match mc_multiword.mc_mul_pass
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          HOL.FAPPLY s.regs 11, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r9,r10,ys,zs) => delete_vars [0,2,3,4,11,8]
          (clock_write l (reg_write 1 (some r1) (reg_write 9 (some r9) (reg_write 10 (some r10)
            (array_write .In2 ys (array_write .Out zs s))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
        mc_multiword.mc_mul_pass_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_mul_zero_code s (...) -/
theorem mc_mul_zero_corr_thm {α : Type} (s : state α) :
    Corr mc_mul_zero_code s
      (.inr (match mc_multiword.mc_mul_zero
        (s.clock - 1, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 10, s.arrays .Out) with
        | (l,r10,zs) => delete_vars [0] (clock_write l (reg_write 10 (some r10) (array_write .Out zs s)))))
      ((HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 10 ∧ mc_multiword.mc_mul_zero_pre
        (s.clock - 1, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 10, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_simple_div1_code s (...) -/
theorem mc_simple_div1_corr_thm {α : Type} (s : state α) :
    Corr mc_simple_div1_code s
      (.inr (match mc_multiword.mc_simple_div1
        (s.clock - 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .Out) with
        | (l,r2,r9,r10,zs) => delete_vars [0]
          (clock_write l (reg_write 2 (some r2) (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .Out zs s)))))))
      ((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ mc_multiword.mc_simple_div1_pre
        (s.clock - 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_simple_div_code s (...) -/
theorem mc_simple_div_corr_thm {α : Type} (s : state α) :
    Corr mc_simple_div_code s
      (.inr (match mc_multiword.mc_simple_div
        (s.clock - 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .Out) with
        | (l,r2,r9,r10,xs,zs) => delete_vars [0]
          (clock_write l (reg_write 2 (some r2) (reg_write 9 (some r9) (reg_write 10 (some r10)
            (array_write .In1 xs (array_write .Out zs s))))))))
      ((HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ mc_multiword.mc_simple_div_pre
        (s.clock - 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_sub_code s (...) -/
theorem mc_sub_corr_thm {α : Type} (s : state α) :
    Corr mc_sub_code s
      (.inr (match mc_multiword.mc_sub
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r2,r8,r9,r10,xs,ys,zs) => delete_vars [3]
          (clock_write l (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
       mc_multiword.mc_sub_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_sub_loop1_code s (...) -/
theorem mc_sub_loop1_corr_thm {α : Type} (s : state α) :
    Corr mc_sub_loop1_code s
      (.inr (match mc_multiword.mc_sub_loop1
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r3,r8,r9,r10,xs,ys,zs) => delete_vars []
          (clock_write l (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
        mc_multiword.mc_sub_loop1_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_sub_loop2_code s (...) -/
theorem mc_sub_loop2_corr_thm {α : Type} (s : state α) :
    Corr mc_sub_loop2_code s
      (.inr (match mc_multiword.mc_sub_loop2
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .Out) with
        | (l,r1,r3,r8,r9,r10,xs,zs) => delete_vars []
          (clock_write l (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .Out zs s))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
        mc_multiword.mc_sub_loop2_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_sub_loop_code s (...) -/
theorem mc_sub_loop_corr_thm {α : Type} (s : state α) :
    Corr mc_sub_loop_code s
      (.inr (match mc_multiword.mc_sub_loop
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r2,r8,r9,r10,xs,ys,zs) => delete_vars [3]
          (clock_write l (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
       mc_multiword.mc_sub_loop_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_top_two_code s (...) -/
theorem mc_top_two_corr_thm {α : Type} (s : state α) :
    Corr mc_top_two_code s
      (.inr (match mc_multiword.mc_top_two
        (s.clock - 1, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 11, s.arrays .In2) with
        | (l,r0,r1,r8,r9,r11,ys) => delete_vars [2,4,3]
          (clock_write l (reg_write 0 (some r0) (reg_write 1 (some r1) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 11 (some r11) (array_write .In2 ys s)))))))))
      ((HOL.FDOM s.regs 0 ∧ HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 11 ∧
        mc_multiword.mc_top_two_pre (s.clock - 1, HOL.FAPPLY s.regs 0, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3,
          HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 11, s.arrays .In2)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_add_loop1_code s (...) -/
theorem mc_add_loop1_corr_thm {α : Type} (s : state α) :
    Corr mc_add_loop1_code s
      (.inr (match mc_multiword.mc_add_loop1
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r3,r8,r9,r10,xs,ys,zs) => delete_vars []
          (clock_write l (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
        mc_multiword.mc_add_loop1_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_add_loop2_code s (...) -/
theorem mc_add_loop2_corr_thm {α : Type} (s : state α) :
    Corr mc_add_loop2_code s
      (.inr (match mc_multiword.mc_add_loop2
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .Out) with
        | (l,r1,r3,r8,r9,r10,xs,zs) => delete_vars []
          (clock_write l (reg_write 1 (some r1) (reg_write 3 (some r3) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .Out zs s))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 3 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
        mc_multiword.mc_add_loop2_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 3, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_add_loop_code s (...) -/
theorem mc_add_loop_corr_thm {α : Type} (s : state α) :
    Corr mc_add_loop_code s
      (.inr (match mc_multiword.mc_add_loop
        (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10,
          s.arrays .In1, s.arrays .In2, s.arrays .Out) with
        | (l,r1,r2,r8,r9,r10,xs,ys,zs) => delete_vars [3]
          (clock_write l (reg_write 1 (some r1) (reg_write 2 (some r2) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (array_write .In1 xs (array_write .In2 ys (array_write .Out zs s)))))))))))
      (HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 2 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧
       mc_multiword.mc_add_loop_pre (s.clock, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 2, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, s.arrays .In1, s.arrays .In2, s.arrays .Out)) := by mc_corr
/- HOL4: Corr mc_adjust_aux_code s (...) -/
theorem mc_adjust_aux_corr_thm {α : Type} (s : state α) :
    Corr mc_adjust_aux_code s
      (.inr (match mc_multiword.mc_adjust_aux
        (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8,
          HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 12,
          s.arrays .In2, s.arrays .Out) with
        | (l,r6,r7,r8,r9,r10,r11,ys,zs) => delete_vars [2,3,0,4,12,1]
          (clock_write l (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (reg_write 11 (some r11)
              (array_write .In2 ys (array_write .Out zs s)))))))))))
      ((HOL.FDOM s.regs 1 ∧ HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧ HOL.FDOM s.regs 12 ∧
        mc_multiword.mc_adjust_aux_pre (s.clock - 1, HOL.FAPPLY s.regs 1, HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7,
          HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11, HOL.FAPPLY s.regs 12,
          s.arrays .In2, s.arrays .Out)) ∧ s.clock ≠ 0) := by mc_corr
/- HOL4: Corr mc_cmp_mul2_code s (...) -/
theorem mc_cmp_mul2_corr_thm {α : Type} (s : state α) :
    Corr mc_cmp_mul2_code s
      (.inr (match mc_multiword.mc_cmp_mul2
        (HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8, HOL.FAPPLY s.regs 9,
          HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11) with
        | (r0,r6,r7,r8,r9,r10,r11) => delete_vars [3,2,1,12,4]
          (reg_write 0 (some r0) (reg_write 6 (some r6) (reg_write 7 (some r7) (reg_write 8 (some r8)
            (reg_write 9 (some r9) (reg_write 10 (some r10) (reg_write 11 (some r11) s)))))))))
      (HOL.FDOM s.regs 6 ∧ HOL.FDOM s.regs 7 ∧ HOL.FDOM s.regs 8 ∧ HOL.FDOM s.regs 9 ∧ HOL.FDOM s.regs 10 ∧ HOL.FDOM s.regs 11 ∧
       mc_multiword.mc_cmp_mul2_pre (HOL.FAPPLY s.regs 6, HOL.FAPPLY s.regs 7, HOL.FAPPLY s.regs 8,
         HOL.FAPPLY s.regs 9, HOL.FAPPLY s.regs 10, HOL.FAPPLY s.regs 11)) := by mc_corr

end word_bignumProof
