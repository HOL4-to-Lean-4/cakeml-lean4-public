import CakeML.Compiler.Backend.StackLang
import CakeML.Misc.Misc
import CakeML.Prelude.PatternMatches

open Classical
noncomputable section

namespace stack_names
open HOL asm stackLang

/- HOL4: Overload find_name = ``tlookup`` -/
abbrev find_name (f : HOL.num_map Nat) (r : Nat) : Nat := misc.tlookup f r

/- HOL4: (ri_find_name f (Reg r) = Reg (find_name f r)) /\
  (ri_find_name f (Imm w) = Imm w) -/
def ri_find_name (f : HOL.num_map Nat) : reg_imm → reg_imm
  | .Reg r => .Reg (find_name f r)
  | .Imm w => .Imm w

/- HOL4: inst_find_name f i = case i of Skip => Skip | Const r w => Const (find_name f r) w | Arith ... -/
def inst_find_name (f : HOL.num_map Nat) : inst → inst
  | .Skip => .Skip
  | .Const r w => .Const (find_name f r) w
  | .Arith (.Binop bop d r ri) => .Arith (.Binop bop (find_name f d) (find_name f r) (ri_find_name f ri))
  | .Arith (.Shift sop d r ri) => .Arith (.Shift sop (find_name f d) (find_name f r) (ri_find_name f ri))
  | .Arith (.Div r1 r2 r3) => .Arith (.Div (find_name f r1) (find_name f r2) (find_name f r3))
  | .Arith (.AddCarry r1 r2 r3 r4) => .Arith (.AddCarry (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4))
  | .Arith (.AddOverflow r1 r2 r3 r4) => .Arith (.AddOverflow (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4))
  | .Arith (.SubOverflow r1 r2 r3 r4) => .Arith (.SubOverflow (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4))
  | .Arith (.LongMul r1 r2 r3 r4) => .Arith (.LongMul (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4))
  | .Arith (.LongDiv r1 r2 r3 r4 r5) => .Arith (.LongDiv (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4) (find_name f r5))
  | .Arith (.IMul rd ra rb ro) => .Arith (.IMul (find_name f rd) (find_name f ra) (find_name f rb) (find_name f ro))
  | .Arith (.IDiv rq rr ra rb) => .Arith (.IDiv (find_name f rq) (find_name f rr) (find_name f ra) (find_name f rb))
  | .Mem mop r (.Addr a w) => .Mem mop (find_name f r) (.Addr (find_name f a) w)
  | .FP (.FPLess r f1 f2) => .FP (.FPLess (find_name f r) f1 f2)
  | .FP (.FPLessEqual r f1 f2) => .FP (.FPLessEqual (find_name f r) f1 f2)
  | .FP (.FPEqual r f1 f2) => .FP (.FPEqual (find_name f r) f1 f2)
  | .FP (.FPMovToReg r1 r2 d) => .FP (.FPMovToReg (find_name f r1) (find_name f r2) d)
  | .FP (.FPMovFromReg d r1 r2) => .FP (.FPMovFromReg d (find_name f r1) (find_name f r2))
  | i => i

/- HOL4: dest_find_name f (INR r) = INR (find_name f r) /\ dest_find_name f x = x -/
def dest_find_name {α : Type} (f : HOL.num_map Nat) : Sum α Nat → Sum α Nat
  | .inr r => .inr (find_name f r)
  | .inl x => .inl x

/- HOL4: comp f p = case p of ... -/
def comp (f : HOL.num_map Nat) : stackLang.prog → stackLang.prog
  | .Halt r => .Halt (find_name f r)
  | .Raise r => .Raise (find_name f r)
  | .Break n => .Break n
  | .Continue n => .Continue n
  | .Return r => .Return (find_name f r)
  | .Inst i => .Inst (inst_find_name f i)
  | .LocValue i l1 l2 => .LocValue (find_name f i) l1 l2
  | .Seq p1 p2 => .Seq (comp f p1) (comp f p2)
  | .If c r ri p1 p2 => .If c (find_name f r) (ri_find_name f ri) (comp f p1) (comp f p2)
  | .Loop p1 => .Loop (comp f p1)
  | .Call ret dest exc =>
      let ret' := match ret with
        | none => none
        | some (p1,lr,l1,l2) => some (comp f p1,find_name f lr,l1,l2)
      let exc' := match exc with
        | none => none
        | some (p2,l1,l2) => some (comp f p2,l1,l2)
      .Call ret' (dest_find_name f dest) exc'
  | .Install r1 r2 r3 r4 r5 r6 =>
      .Install (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4) (find_name f r5) (find_name f r6)
  | .ShMemOp op r (.Addr a w) => .ShMemOp op (find_name f r) (.Addr (find_name f a) w)
  | .FFI i r1 r2 r3 r4 r5 => .FFI i (find_name f r1) (find_name f r2) (find_name f r3) (find_name f r4) (find_name f r5)
  | .JumpLower r1 r2 dest => .JumpLower (find_name f r1) (find_name f r2) dest
  | p => p
termination_by p => stackLang.prog_size p
decreasing_by
  all_goals simp_wf <;> (try simp [stackLang.prog_size])
  all_goals try (cases exc <;> simp [stackLang.prog_size] <;> omega)
  all_goals try (cases ret <;> simp [stackLang.prog_size] <;> omega)
  all_goals omega

/- HOL4: prog_comp f (n,p,md) = (n,comp f p,md) -/
def prog_comp {α β : Type} (f : HOL.num_map Nat) (p : β × stackLang.prog × α) : β × stackLang.prog × α :=
  (p.1, comp f p.2.1, p.2.2)

/- HOL4: compile f prog = MAP (prog_comp f) prog -/
def compile {α β : Type} (f : HOL.num_map Nat) (prog : List (β × stackLang.prog × α)) :=
  prog.map (prog_comp f)

/- HOL4: names_ok names reg_count avoid_regs = let xs = GENLIST (find_name names) (reg_count − LENGTH avoid_regs) in ALL_DISTINCT xs /\ EVERY (λx. x < reg_count /\ ¬MEM x avoid_regs) xs -/
def names_ok (names : HOL.num_map Nat) (reg_count : Nat) (avoid_regs : List Nat) : Prop :=
  let xs := HOL.GENLIST (find_name names) (reg_count - avoid_regs.length)
  HOL.ALL_DISTINCT xs ∧ HOL.EVERY (fun x => x < reg_count ∧ ¬ HOL.MEM x avoid_regs) xs

theorem _root_.Aux.M13PartO.pm_miss {α β γ : Type} [Nonempty γ] {pat : α → β} {g : α → Prop} {rhs : α → γ}
    {i : β} {rs : List (β → Option γ)} {r : γ} (h : ∀ v, pat v = i → False) (hr : r = HOL.PMATCH i rs) :
    r = HOL.PMATCH i (HOL.PMATCH_ROW pat g rhs :: rs) := by
  have e : HOL.PMATCH_ROW pat g rhs i = none := by
    unfold HOL.PMATCH_ROW HOL.option_some
    split
    · rename_i h'
      obtain ⟨v, hv, _⟩ := h'
      exact (h v hv).elim
    · rfl
  rw [HOL.PMATCH, e]; exact hr

theorem _root_.Aux.M13PartO.pm_hit {α β γ : Type} [Nonempty γ] {pat : α → β} {rhs : α → γ}
    {i : β} {rs : List (β → Option γ)} {r : γ} (v : α) (hv : pat v = i)
    (h : ∀ w, pat w = i → rhs w = r) :
    r = HOL.PMATCH i (HOL.PMATCH_ROW pat (fun _ => True) rhs :: rs) := by
  have e : HOL.PMATCH_ROW pat (fun _ => True) rhs i = some r := by
    unfold HOL.PMATCH_ROW HOL.option_some
    split
    · rename_i h'
      have hs := @Classical.epsilon_spec _ (HOL.PMATCH_ROW_COND pat (fun _ => True) i) h'
      exact congrArg some (h _ hs.1)
    · rename_i h'
      exact (h' ⟨v, hv, trivial⟩).elim
  rw [HOL.PMATCH, e]; rfl

/- HOL4: ∀f p. comp f p = PMATCH p
  [PMATCH_ROW (λr. Halt r) (λr. T) (λr. Halt (find_name f r));
   PMATCH_ROW (λr. Raise r) (λr. T) (λr. Raise (find_name f r));
   PMATCH_ROW (λn. Break n) (λn. T) (λn. Break n);
   PMATCH_ROW (λn. Continue n) (λn. T) (λn. Continue n);
   PMATCH_ROW (λr. Return r) (λr. T) (λr. Return (find_name f r));
   PMATCH_ROW (λi. Inst i) (λi. T) (λi. Inst (inst_find_name f i));
   PMATCH_ROW (λ(i,l1,l2). LocValue i l1 l2) (λ(i,l1,l2). T)
     (λ(i,l1,l2). LocValue (find_name f i) l1 l2);
   PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T)
     (λ(p1,p2). Seq (comp f p1) (comp f p2));
   PMATCH_ROW (λ(c,r,ri,p1,p2). If c r ri p1 p2) (λ(c,r,ri,p1,p2). T)
     (λ(c,r,ri,p1,p2). If c (find_name f r) (ri_find_name f ri) (comp f p1) (comp f p2));
   PMATCH_ROW (λp1. Loop p1) (λp1. T) (λp1. Loop (comp f p1));
   PMATCH_ROW (λ(ret,dest,exc). Call ret dest exc) (λ(ret,dest,exc). T)
     (λ(ret,dest,exc). Call
       (PMATCH ret [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. NONE);
         PMATCH_ROW (λ(p1,lr,l1,l2). SOME (p1,lr,l1,l2)) (λ(p1,lr,l1,l2). T)
           (λ(p1,lr,l1,l2). SOME (comp f p1,find_name f lr,l1,l2))])
       (dest_find_name f dest)
       (PMATCH exc [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. NONE);
         PMATCH_ROW (λ(p2,l1,l2). SOME (p2,l1,l2)) (λ(p2,l1,l2). T)
           (λ(p2,l1,l2). SOME (comp f p2,l1,l2))]));
   PMATCH_ROW (λ(r1,r2,r3,r4,r5,r6). Install r1 r2 r3 r4 r5 r6) (λ(r1,r2,r3,r4,r5,r6). T)
     (λ(r1,r2,r3,r4,r5,r6). Install (find_name f r1) (find_name f r2) (find_name f r3)
       (find_name f r4) (find_name f r5) (find_name f r6));
   PMATCH_ROW (λ(op,r,a,w). ShMemOp op r (Addr a w)) (λ(op,r,a,w). T)
     (λ(op,r,a,w). ShMemOp op (find_name f r) (Addr (find_name f a) w));
   PMATCH_ROW (λ(i,r1,r2,r3,r4,r5). FFI i r1 r2 r3 r4 r5) (λ(i,r1,r2,r3,r4,r5). T)
     (λ(i,r1,r2,r3,r4,r5). FFI i (find_name f r1) (find_name f r2) (find_name f r3)
       (find_name f r4) (find_name f r5));
   PMATCH_ROW (λ(r1,r2,dest). JumpLower r1 r2 dest) (λ(r1,r2,dest). T)
     (λ(r1,r2,dest). JumpLower (find_name f r1) (find_name f r2) dest);
   PMATCH_ROW (λp. p) (λp. T) (λp. p)] -/
theorem comp_pmatch (f : HOL.num_map Nat) (p : stackLang.prog) :
    comp f p = HOL.PMATCH p
      [HOL.PMATCH_ROW (fun r => .Halt r) (fun _ => True) (fun r => .Halt (find_name f r)),
       HOL.PMATCH_ROW (fun r => .Raise r) (fun _ => True) (fun r => .Raise (find_name f r)),
       HOL.PMATCH_ROW (fun n => .Break n) (fun _ => True) (fun n => .Break n),
       HOL.PMATCH_ROW (fun n => .Continue n) (fun _ => True) (fun n => .Continue n),
       HOL.PMATCH_ROW (fun r => .Return r) (fun _ => True) (fun r => .Return (find_name f r)),
       HOL.PMATCH_ROW (fun i => .Inst i) (fun _ => True) (fun i => .Inst (inst_find_name f i)),
       HOL.PMATCH_ROW (fun (i,l1,l2) => .LocValue i l1 l2) (fun _ => True)
         (fun (i,l1,l2) => .LocValue (find_name f i) l1 l2),
       HOL.PMATCH_ROW (fun (p1,p2) => .Seq p1 p2) (fun _ => True)
         (fun (p1,p2) => .Seq (comp f p1) (comp f p2)),
       HOL.PMATCH_ROW (fun (c,r,ri,p1,p2) => .If c r ri p1 p2) (fun _ => True)
         (fun (c,r,ri,p1,p2) => .If c (find_name f r) (ri_find_name f ri) (comp f p1) (comp f p2)),
       HOL.PMATCH_ROW (fun p1 => .Loop p1) (fun _ => True) (fun p1 => .Loop (comp f p1)),
       HOL.PMATCH_ROW (fun (ret,dest,exc) => .Call ret dest exc) (fun _ => True)
         (fun (ret,dest,exc) => .Call
           (HOL.PMATCH ret [HOL.PMATCH_ROW (fun (_ : Option (stackLang.prog × Nat × Nat × Nat)) => none)
               (fun _ => True) (fun _ => none),
             HOL.PMATCH_ROW (fun (p1,lr,l1,l2) => some (p1,lr,l1,l2)) (fun _ => True)
               (fun (p1,lr,l1,l2) => some (comp f p1,find_name f lr,l1,l2))])
           (dest_find_name f dest)
           (HOL.PMATCH exc [HOL.PMATCH_ROW (fun (_ : Option (stackLang.prog × Nat × Nat)) => none)
               (fun _ => True) (fun _ => none),
             HOL.PMATCH_ROW (fun (p2,l1,l2) => some (p2,l1,l2)) (fun _ => True)
               (fun (p2,l1,l2) => some (comp f p2,l1,l2))])) ,
       HOL.PMATCH_ROW (fun (r1,r2,r3,r4,r5,r6) => .Install r1 r2 r3 r4 r5 r6) (fun _ => True)
         (fun (r1,r2,r3,r4,r5,r6) => .Install (find_name f r1) (find_name f r2) (find_name f r3)
           (find_name f r4) (find_name f r5) (find_name f r6)),
       HOL.PMATCH_ROW (fun (op,r,a,w) => .ShMemOp op r (.Addr a w)) (fun _ => True)
         (fun (op,r,a,w) => .ShMemOp op (find_name f r) (.Addr (find_name f a) w)),
       HOL.PMATCH_ROW (fun (i,r1,r2,r3,r4,r5) => .FFI i r1 r2 r3 r4 r5) (fun _ => True)
         (fun (i,r1,r2,r3,r4,r5) => .FFI i (find_name f r1) (find_name f r2) (find_name f r3)
           (find_name f r4) (find_name f r5)),
       HOL.PMATCH_ROW (fun (r1,r2,dest) => .JumpLower r1 r2 dest) (fun _ => True)
         (fun (r1,r2,dest) => .JumpLower (find_name f r1) (find_name f r2) dest),
       HOL.PMATCH_ROW (fun p => p) (fun _ => True) (fun p => p)] := by
  cases p
  case ShMemOp op r ad =>
    obtain ⟨a, w⟩ := ad
    repeat (refine _root_.Aux.M13PartO.pm_miss ?_ ?_; focus (intro v h; cases h; done))
    refine _root_.Aux.M13PartO.pm_hit (op,r,a,w) rfl ?_
    rintro ⟨_,_,_,_⟩ h; cases h; simp only [comp]
  all_goals
    repeat (refine _root_.Aux.M13PartO.pm_miss ?_ ?_; focus (intro v h; cases h; done))
  case LocValue a b c =>
    refine _root_.Aux.M13PartO.pm_hit (a,b,c) rfl ?_
    rintro ⟨_,_,_⟩ h; cases h; simp only [comp]
  case Seq a b =>
    refine _root_.Aux.M13PartO.pm_hit (a,b) rfl ?_
    rintro ⟨_,_⟩ h; cases h; simp only [comp]
  case If a b c d e =>
    refine _root_.Aux.M13PartO.pm_hit (a,b,c,d,e) rfl ?_
    rintro ⟨_,_,_,_,_⟩ h; cases h; simp only [comp]
  case Call a b c =>
    refine _root_.Aux.M13PartO.pm_hit (a,b,c) rfl ?_
    rintro ⟨_,_,_⟩ h
    cases h
    rw [comp.eq_def]
    dsimp only
    congr 1
    · symm
      rcases a with _ | ⟨p1, lr, l1, l2⟩
      · exact _root_.Aux.M13PartO.pm_hit none rfl (fun _ _ => rfl)
      · refine _root_.Aux.M13PartO.pm_miss (by intro v h; cases h; done) ?_
        refine _root_.Aux.M13PartO.pm_hit (p1,lr,l1,l2) rfl ?_
        rintro ⟨_,_,_,_⟩ h; cases h; rfl
    · symm
      rcases c with _ | ⟨p2, l1, l2⟩
      · exact _root_.Aux.M13PartO.pm_hit none rfl (fun _ _ => rfl)
      · refine _root_.Aux.M13PartO.pm_miss (by intro v h; cases h; done) ?_
        refine _root_.Aux.M13PartO.pm_hit (p2,l1,l2) rfl ?_
        rintro ⟨_,_,_⟩ h; cases h; rfl
  case Install a b c d e g =>
    refine _root_.Aux.M13PartO.pm_hit (a,b,c,d,e,g) rfl ?_
    rintro ⟨_,_,_,_,_,_⟩ h; cases h; simp only [comp]
  case FFI a b c d e g =>
    refine _root_.Aux.M13PartO.pm_hit (a,b,c,d,e,g) rfl ?_
    rintro ⟨_,_,_,_,_,_⟩ h; cases h; simp only [comp]
  case JumpLower a b c =>
    refine _root_.Aux.M13PartO.pm_hit (a,b,c) rfl ?_
    rintro ⟨_,_,_⟩ h; cases h; simp only [comp]
  all_goals
    refine _root_.Aux.M13PartO.pm_hit _ rfl ?_
    intro w h; cases h; simp only [comp]

end stack_names
