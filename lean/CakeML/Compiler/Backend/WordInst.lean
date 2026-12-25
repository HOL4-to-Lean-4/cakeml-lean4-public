import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordSimp
import CakeML.Prelude.PatternMatches

open Classical
noncomputable section
namespace Aux.M12PartH

theorem pmatch_row_some {α β γ : Type} (pat : α → β) (rhs : α → γ)
    (x : β) (y : γ) (h : ∃ a, pat a = x)
    (hy : ∀ a, pat a = x → rhs a = y) :
    HOL.PMATCH_ROW pat (fun _ => True) rhs x = some y := by
  have hex : ∃ a, HOL.PMATCH_ROW_COND pat (fun _ => True) x a := by
    simpa only [HOL.PMATCH_ROW_COND, and_true] using h
  have hs := Classical.epsilon_spec hex
  unfold HOL.PMATCH_ROW HOL.option_some
  rw [dif_pos hex]
  simp only [Option.map_some, Option.some.injEq]
  exact hy _ hs.1

theorem pmatch_row_none {α β γ : Type} (pat : α → β) (rhs : α → γ)
    (x : β) (h : ¬ ∃ a, pat a = x) :
    HOL.PMATCH_ROW pat (fun _ => True) rhs x = none := by
  simp [HOL.PMATCH_ROW, HOL.option_some, HOL.PMATCH_ROW_COND, h]

theorem pmatch_row_image {α β γ : Type} (pat : α → β) (rhs : α → γ) (a : α)
    (h : ∀ b, pat b = pat a → rhs b = rhs a) :
    HOL.PMATCH_ROW pat (fun _ => True) rhs (pat a) = some (rhs a) :=
  pmatch_row_some pat rhs (pat a) (rhs a) ⟨a, rfl⟩ h

theorem pmatch_hit {α β γ : Type} [Nonempty γ] (x : β) (pat : α → β) (rhs : α → γ)
    (rows : List (β → Option γ)) (y : γ) (h : ∃ a, pat a = x)
    (hy : ∀ a, pat a = x → rhs a = y) :
    HOL.PMATCH x (HOL.PMATCH_ROW pat (fun _ => True) rhs :: rows) = y := by
  rw [HOL.PMATCH, pmatch_row_some pat rhs x y h hy]
  rfl

theorem pmatch_miss {α β γ : Type} [Nonempty γ] (x : β) (pat : α → β) (rhs : α → γ)
    (rows : List (β → Option γ)) (h : ¬ ∃ a, pat a = x) :
    HOL.PMATCH x (HOL.PMATCH_ROW pat (fun _ => True) rhs :: rows) = HOL.PMATCH x rows := by
  rw [HOL.PMATCH, pmatch_row_none pat rhs x h]
  rfl

@[simp] theorem pmatch_row_id {α β : Type} (rhs : α → β) (x : α) :
    HOL.PMATCH_ROW (fun a => a) (fun _ => True) rhs x = some (rhs x) := by
  apply pmatch_row_some _ _ _ _ ⟨x, rfl⟩
  intro a h
  subst a
  rfl

@[simp] theorem pmatch_row_constant {α β γ : Type} [Nonempty α] (p x : β) (y : γ) :
    HOL.PMATCH_ROW (fun _ : α => p) (fun _ => True) (fun _ => y) x =
      if p = x then some y else none := by
  split
  · rename_i h
    exact pmatch_row_some _ _ _ _ ⟨Classical.choice inferInstance, h⟩ (fun _ _ => rfl)
  · apply pmatch_row_none
    simpa

end Aux.M12PartH

namespace word_inst
open HOL wordLang word_simp
open asm (inst arith reg_imm binop cmp memop addr asm_config)
open stackLang (store_name)

/- HOL4: pull_ops op [] acc = acc / pull_ops op (x::xs) acc = ... -/
def pull_ops (op : binop) : List wordLang.exp → List wordLang.exp → List wordLang.exp
  | [], acc => acc
  | x::xs, acc => match x with | .Op op' ls => if op = op' then pull_ops op xs (ls ++ acc) else pull_ops op xs (x::acc) | _ => pull_ops op xs (x::acc)

/- HOL4: is_const (Const w)=T, otherwise F -/
def is_const : wordLang.exp → Prop | .Const _ => True | _ => False
/- HOL4: rm_const (Const w)=w, otherwise 0 -/
def rm_const : wordLang.exp → Int | .Const w => w | _ => 0
/- HOL4: convert_sub equations -/
def convert_sub : List wordLang.exp → wordLang.exp
  | [.Const w1,.Const w2] => .Const (w1-w2)
  | [x,.Const w] => .Op .Add [.Const (-w),x]
  | ls => .Op .Sub ls
/- HOL4: op_consts And=Const(-1), otherwise Const 0 -/
def op_consts : binop → wordLang.exp | .And => .Const (-1) | _ => .Const 0

/- HOL4: reduce_const op w rest = ... -/
def reduce_const (op : binop) (w : Int) (rest : List wordLang.exp) : wordLang.exp :=
  if w = 0 then
    if op = .Add ∨ op = .Or ∨ op = .Xor then match rest with | [] => .Const w | [x] => x | _ => .Op op rest
    else if op = .And then .Const 0 else .Op op (.Const w :: rest)
  else .Op op (.Const w :: rest)

/- HOL4: optimize_consts op ls = ... -/
def optimize_consts (op : binop) (ls : List wordLang.exp) : wordLang.exp :=
  let (c,nc) := HOL.PARTITION is_const ls
  match c with
  | [] => .Op op nc
  | _ => reduce_const op (HOL.THE (int_op op (c.map rm_const))) nc

/- HOL4: pull_exp equations -/
def pull_exp : wordLang.exp → wordLang.exp
  | .Op .Sub ls => convert_sub (ls.map pull_exp)
  | .Op op [] => op_consts op
  | .Op _ [x] => pull_exp x
  | .Op op ls => optimize_consts op (pull_ops op (ls.map pull_exp) [])
  | .Load e => .Load (pull_exp e)
  | .Shift sh e f => .Shift sh (pull_exp e) (pull_exp f)
  | e => e

/- HOL4: flatten_exp equations -/
def flatten_exp : wordLang.exp → wordLang.exp
  | .Op .Sub es => .Op .Sub (es.map flatten_exp)
  | .Op op [] => op_consts op
  | .Op _ [x] => flatten_exp x
  | .Op op (x::xs) => .Op op [flatten_exp (.Op op xs), flatten_exp x]
  | .Load e => .Load (flatten_exp e)
  | .Shift sh e f => .Shift sh (flatten_exp e) (flatten_exp f)
  | e => e

/- HOL4: is_Lookup_CurrHeap (Lookup CurrHeap)=T, otherwise F -/
def is_Lookup_CurrHeap : wordLang.exp → Prop | .Lookup .CurrHeap => True | _ => False

/- HOL4: inst_select_exp equations -/
def inst_select_exp_fuel : Nat → Nat → asm_config → Nat → Nat → wordLang.exp → wordLang.prog
  | 0, _, _, _, _, _ => .Skip
  | fuel + 1, bits, c, tar, temp, e => match e with
  | .Load e => match e with
      | .Op .Add [e',.Const w] => let p := inst_select_exp_fuel fuel bits c temp temp e'; if asm.addr_offset_ok c w then .Seq p (.Inst (.Mem .Load tar (.Addr temp w))) else .Seq (inst_select_exp_fuel fuel bits c temp temp e) (.Inst (.Mem .Load tar (.Addr temp 0)))
      | _ => .Seq (inst_select_exp_fuel fuel bits c temp temp e) (.Inst (.Mem .Load tar (.Addr temp 0)))
  | .Const w => .Inst (.Const tar w)
  | .Var v => .Move 0 [(tar,v)]
  | .Lookup s => .Get tar s
  | .Op op [e1,e2] =>
      if is_Lookup_CurrHeap e2 then .Seq (inst_select_exp_fuel fuel bits c temp temp e1) (.OpCurrHeap op tar temp)
      else if is_Lookup_CurrHeap e1 ∧ op ≠ .Sub then .Seq (inst_select_exp_fuel fuel bits c temp temp e2) (.OpCurrHeap op tar temp)
      else let p1 := inst_select_exp_fuel fuel bits c temp temp e1; match e2 with
        | .Const w => if c.valid_imm (.inl op) w then .Seq p1 (.Inst (.Arith (.Binop op tar temp (.Imm w)))) else if op = .Add ∧ c.valid_imm (.inl .Sub) (-w) then .Seq p1 (.Inst (.Arith (.Binop .Sub tar temp (.Imm (-w))))) else .Seq p1 (.Seq (.Inst (.Const (temp+1) w)) (.Inst (.Arith (.Binop op tar temp (.Reg (temp+1))))))
        | _ => .Seq p1 (.Seq (inst_select_exp_fuel fuel bits c (temp+1) (temp+1) e2) (.Inst (.Arith (.Binop op tar temp (.Reg (temp+1))))))
  | .Shift sh e e1 => match e1 with
      | .Const n => let k := (int_unsigned bits n).natAbs; if k < bits then let p := inst_select_exp_fuel fuel bits c temp temp e; if k=0 then .Seq p (.Move 0 [(tar,temp)]) else .Seq p (.Inst (.Arith (.Shift sh tar temp (.Imm k))) ) else .Inst (.Const tar 0)
      | _ => .Seq (inst_select_exp_fuel fuel bits c temp temp e) (.Seq (inst_select_exp_fuel fuel bits c (temp+1) (temp+1) e1) (.Inst (.Arith (.Shift sh tar temp (.Reg (temp+1))))))
  | _ => .Skip

def inst_select_exp (bits : Nat) (c : asm_config) (tar temp : Nat) (e : wordLang.exp) : wordLang.prog :=
  inst_select_exp_fuel (sizeOf e) bits c tar temp e

/- HOL4: inst_select equations -/
def inst_select_fuel : Nat → Nat → asm_config → Nat → wordLang.prog → wordLang.prog
  | 0, _, _, _, p => p
  | fuel + 1, bits, c, temp, .Assign v e => inst_select_exp bits c v temp (flatten_exp (pull_exp e))
  | fuel + 1, bits, c, temp, .Set s e => .Seq (inst_select_exp bits c temp temp (flatten_exp (pull_exp e))) (.Set s (.Var temp))
  | fuel + 1, bits, c, temp, .Store e v => let e := flatten_exp (pull_exp e); match e with | .Op .Add [e',.Const w] => let p := inst_select_exp bits c temp temp e'; if asm.addr_offset_ok c w then .Seq p (.Inst (.Mem .Store v (.Addr temp w))) else .Seq (inst_select_exp bits c temp temp e) (.Inst (.Mem .Store v (.Addr temp 0))) | _ => .Seq (inst_select_exp bits c temp temp e) (.Inst (.Mem .Store v (.Addr temp 0)))
  | fuel + 1, bits, c, temp, .Seq p q => .Seq (inst_select_fuel fuel bits c temp p) (inst_select_fuel fuel bits c temp q)
  | fuel + 1, bits, c, temp, .MustTerminate p => .MustTerminate (inst_select_fuel fuel bits c temp p)
  | fuel + 1, bits, c, temp, .ShareInst op v e =>
      let e := flatten_exp (pull_exp e)
      match e with
      | .Op .Add [e', .Const w] =>
          if ((op = .Load || op = .Store || op = .Load32 || op = .Store32) && asm.addr_offset_ok c w) ||
             ((op = .Load16 || op = .Store16) && asm.hw_offset_ok c w) ||
             ((op = .Load8 || op = .Store8) && asm.byte_offset_ok c w) then
            .Seq (inst_select_exp bits c temp temp e') (.ShareInst op v (.Op .Add [.Var temp, .Const w]))
          else .Seq (inst_select_exp bits c temp temp e) (.ShareInst op v (.Var temp))
      | _ => .Seq (inst_select_exp bits c temp temp e) (.ShareInst op v (.Var temp))
  | fuel + 1, bits, c, temp, .If cmp r ri p q => .If cmp r ri (inst_select_fuel fuel bits c temp p) (inst_select_fuel fuel bits c temp q)
  | fuel + 1, bits, c, temp, .Call ret dest args h =>
      let ret' := ret.map (fun z => (z.1, z.2.1, inst_select_fuel fuel bits c temp z.2.2.1, z.2.2.2.1, z.2.2.2.2))
      let h' := h.map (fun z => (z.1, inst_select_fuel fuel bits c temp z.2.1, z.2.2.1, z.2.2.2))
      .Call ret' dest args h'
  | fuel + 1, bits, c, temp, .Loop names body exits => .Loop names (inst_select_fuel fuel bits c temp body) exits
  | fuel + 1, _, _, _, p => p

def inst_select (bits : Nat) (c : asm_config) (temp : Nat) (p : wordLang.prog) : wordLang.prog :=
  inst_select_fuel (sizeOf p) bits c temp p

/- HOL4: three_to_two_reg equations -/
def three_to_two_reg_fuel : Nat → wordLang.prog → wordLang.prog
  | 0, p => p
  | fuel + 1, .Inst (.Arith (.Binop bop r1 r2 ri)) => .Seq (.Move 0 [(r1,r2)]) (.Inst (.Arith (.Binop bop r1 r1 ri)))
  | fuel + 1, .Inst (.Arith (.Shift sh r1 r2 n)) => .Seq (.Move 0 [(r1,r2)]) (.Inst (.Arith (.Shift sh r1 r1 n)))
  | fuel + 1, .Inst (.Arith (.AddCarry r1 r2 r3 r4)) => .Seq (.Move 0 [(r1,r2)]) (.Inst (.Arith (.AddCarry r1 r1 r3 r4)))
  | fuel + 1, .Inst (.Arith (.AddOverflow r1 r2 r3 r4)) => .Seq (.Move 0 [(r1,r2)]) (.Inst (.Arith (.AddOverflow r1 r1 r3 r4)))
  | fuel + 1, .Inst (.Arith (.SubOverflow r1 r2 r3 r4)) => .Seq (.Move 0 [(r1,r2)]) (.Inst (.Arith (.SubOverflow r1 r1 r3 r4)))
  | fuel + 1, .Inst (.Arith (.IMul r1 r2 r3 r4)) => .Seq (.Move 0 [(r1,r2)]) (.Inst (.Arith (.IMul r1 r1 r3 r4)))
  | fuel + 1, .OpCurrHeap bop r1 r2 => .Seq (.Move 0 [(r1,r2)]) (.OpCurrHeap bop r1 r1)
  | fuel + 1, .Seq p q => .Seq (three_to_two_reg_fuel fuel p) (three_to_two_reg_fuel fuel q)
  | fuel + 1, .MustTerminate p => .MustTerminate (three_to_two_reg_fuel fuel p)
  | fuel + 1, .If c r ri p q => .If c r ri (three_to_two_reg_fuel fuel p) (three_to_two_reg_fuel fuel q)
  | fuel + 1, .Call ret dest args h =>
      let ret' := ret.map (fun z => (z.1, z.2.1, three_to_two_reg_fuel fuel z.2.2.1, z.2.2.2.1, z.2.2.2.2))
      let h' := h.map (fun z => (z.1, three_to_two_reg_fuel fuel z.2.1, z.2.2.1, z.2.2.2))
      .Call ret' dest args h'
  | fuel + 1, .Loop names body exits => .Loop names (three_to_two_reg_fuel fuel body) exits
  | fuel + 1, p => p

def three_to_two_reg (p : wordLang.prog) : wordLang.prog := three_to_two_reg_fuel (sizeOf p) p

/- HOL4: three_to_two_reg_prog b prog = if b then three_to_two_reg prog else prog -/
def three_to_two_reg_prog (b : Prop) (p : wordLang.prog) := if b then three_to_two_reg p else p

end word_inst

namespace Aux.M12PartH
open wordLang word_inst

theorem exp_fuel_eq (f g bits : Nat) (c : asm.asm_config) (tar temp : Nat) (e : exp)
    (hf : sizeOf e ≤ f) (hg : sizeOf e ≤ g) :
    inst_select_exp_fuel f bits c tar temp e = inst_select_exp_fuel g bits c tar temp e := by
  induction f generalizing g tar temp e with
  | zero => cases e <;> simp at hf
  | succ f ih =>
    cases g with
    | zero => cases e <;> simp at hg
    | succ g =>
      have key : ∀ (a b : Nat) (x : exp), sizeOf x < sizeOf e →
          inst_select_exp_fuel f bits c a b x = inst_select_exp_fuel g bits c a b x :=
        fun a b x hx => ih g a b x (by omega) (by omega)
      clear ih hf hg
      unfold inst_select_exp_fuel
      split
      · split
        · rw [key _ _ _ (by simp; omega), key _ _ _ (by simp)]
        · rw [key _ _ _ (by simp)]
      · rfl
      · rfl
      · rfl
      · rename_i op e1 e2
        have k2 := key (temp+1) (temp+1) e2 (by simp; omega)
        rw [key _ _ e1 (by simp; omega), key temp temp e2 (by simp; omega)]
        cases e2 with
        | Const w => rfl
        | _ => simp only [k2]
      · rename_i sh e1 e2
        have k2 := key (temp+1) (temp+1) e2 (by simp; omega)
        rw [key _ _ e1 (by simp; omega)]
        cases e2 with
        | Const w => rfl
        | _ => simp only [k2]
      · rfl

theorem exp_fuel (bits : Nat) (c : asm.asm_config) (tar temp : Nat) (e : exp) (f : Nat)
    (h : sizeOf e ≤ f) :
    inst_select_exp_fuel f bits c tar temp e = inst_select_exp bits c tar temp e :=
  exp_fuel_eq f (sizeOf e) bits c tar temp e h (Nat.le_refl _)

theorem inst_fuel_eq (f g bits : Nat) (c : asm.asm_config) (temp : Nat) (p : prog)
    (hf : sizeOf p ≤ f) (hg : sizeOf p ≤ g) :
    inst_select_fuel f bits c temp p = inst_select_fuel g bits c temp p := by
  induction f generalizing g p with
  | zero => cases p <;> simp_all
  | succ f ih =>
    cases g with
    | zero => cases p <;> simp_all
    | succ g =>
      cases p <;> simp_all [inst_select_fuel]
      case Call ret dest args handler =>
        rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
          rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all
        all_goals first
          | (apply ih <;> omega)
          | (constructor <;> apply ih <;> omega)
      all_goals first
        | (apply ih <;> omega)
        | (constructor <;> apply ih <;> omega)

theorem two_reg_fuel_eq (f g : Nat) (p : prog)
    (hf : sizeOf p ≤ f) (hg : sizeOf p ≤ g) :
    three_to_two_reg_fuel f p = three_to_two_reg_fuel g p := by
  induction f generalizing g p with
  | zero => cases p <;> simp_all
  | succ f ih =>
    cases g with
    | zero => cases p <;> simp_all
    | succ g =>
      cases p <;> simp_all [three_to_two_reg_fuel]
      case Inst i =>
        cases i <;> try simp only [three_to_two_reg_fuel]
        case Arith a => cases a <;> rfl
      case Call ret dest args handler =>
        rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
          rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all
        all_goals first
          | (apply ih <;> omega)
          | (constructor <;> apply ih <;> omega)
      all_goals first
        | (apply ih <;> omega)
        | (constructor <;> apply ih <;> omega)

end Aux.M12PartH

namespace word_inst
/- HOL4: ⊢ ∀l. convert_sub l = PMATCH l [PMATCH_ROW (λ(w1,w2). [Const w1; Const w2]) (λ(w1,w2). T) (λ(w1,w2). Const (w1 − w2)); PMATCH_ROW (λ(x,w). [x; Const w]) (λ(x,w). T) (λ(x,w). Op Add [Const (-w); x]); PMATCH_ROW (λls. ls) (λls. T) (λls. Op Sub ls)] -/
theorem convert_sub_pmatch : ∀ l,
    convert_sub l = HOL.PMATCH l [
      HOL.PMATCH_ROW (fun (w1,w2) => [.Const w1, .Const w2]) (fun _ => True)
        (fun (w1,w2) => .Const (w1 - w2)),
      HOL.PMATCH_ROW (fun (x,w) => [x, .Const w]) (fun _ => True)
        (fun (x,w) => .Op .Add [.Const (-w), x]),
      HOL.PMATCH_ROW (fun ls => ls) (fun _ => True) (fun ls => .Op .Sub ls)] := by
  intro l
  unfold convert_sub
  split
  · rename_i l w1 w2
    rw [HOL.PMATCH, Aux.M12PartH.pmatch_row_some _ _ _ (.Const (w1-w2)) ⟨(w1,w2), rfl⟩
      (by rintro ⟨a,b⟩ h; simp_all)]
    rfl
  · rename_i l x w h
    rw [HOL.PMATCH, Aux.M12PartH.pmatch_row_none _ _ _
      (by
        rintro ⟨⟨a,b⟩,he⟩
        simp only [List.cons.injEq, wordLang.exp.Const.injEq, and_true] at he
        exact h a he.1.symm)]
    simp only [Option.getD_none, HOL.PMATCH]
    rw [Aux.M12PartH.pmatch_row_some _ _ _ (.Op .Add [.Const (-w),x]) ⟨(x,w), rfl⟩
      (by rintro ⟨a,b⟩ he; simp_all)]
    rfl
  · rename_i l h
    rw [HOL.PMATCH, Aux.M12PartH.pmatch_row_none _ _ _
      (by rintro ⟨⟨a,b⟩,he⟩; exact h (.Const a) b he.symm)]
    simp only [Option.getD_none, HOL.PMATCH]
    rw [Aux.M12PartH.pmatch_row_none _ _ _
      (by rintro ⟨⟨a,b⟩,he⟩; exact h a b he.symm)]
    simp [HOL.PMATCH]
/- HOL4: ⊢ ∀op. op_consts op = PMATCH op [PMATCH_ROW (λ_. And) (λ_. T) (λ_. Const (-1)); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. FALSE_CONST)] -/
theorem op_consts_pmatch : ∀ op,
    op_consts op = HOL.PMATCH op [
      HOL.PMATCH_ROW (α := asm.binop) (β := asm.binop) (γ := wordLang.exp)
        (fun _ => asm.And) (fun _ => True) (fun _ => .Const (-1)),
      HOL.PMATCH_ROW (α := asm.binop) (β := asm.binop) (γ := wordLang.exp)
        (fun x => x) (fun _ => True) (fun _ => .Const 0)] := by
  intro op
  cases op <;> simp [op_consts, HOL.PMATCH, Aux.M12PartH.pmatch_row_constant,
    Aux.M12PartH.pmatch_row_id]
/- HOL4: ⊢ ∀exp. pull_exp exp = PMATCH exp [PMATCH_ROW (λls. Op Sub ls) (λls. T) (λls. (let new_ls = MAP pull_exp ls in convert_sub new_ls)); PMATCH_ROW (λop. Op op []) (λop. T) (λop. op_consts op); PMATCH_ROW (λ(op,x). Op op [x]) (λ(op,x). T) (λ(op,x). pull_exp x); PMATCH_ROW (λ(op,ls). Op op ls) (λ(op,ls). T) (λ(op,ls). (let new_ls = MAP pull_exp ls; pull_ls = pull_ops op new_ls [] in optimize_consts op pull_ls)); PMATCH_ROW (λexp. Load exp) (λexp. T) (λexp. Load (pull_exp exp)); PMATCH_ROW (λ(sh,exp,nexp). Shift sh exp nexp) (λ(sh,exp,nexp). T) (λ(sh,exp,nexp). Shift sh (pull_exp exp) (pull_exp nexp)); PMATCH_ROW (λexp. exp) (λexp. T) (λexp. exp)] -/
theorem pull_exp_pmatch : ∀ exp,
    pull_exp exp = HOL.PMATCH exp [
      HOL.PMATCH_ROW (fun ls => .Op .Sub ls) (fun _ => True)
        (fun ls => convert_sub (ls.map pull_exp)),
      HOL.PMATCH_ROW (fun op => .Op op []) (fun _ => True) (fun op => op_consts op),
      HOL.PMATCH_ROW (fun (op,x) => .Op op [x]) (fun _ => True) (fun (op,x) => pull_exp x),
      HOL.PMATCH_ROW (fun (op,ls) => .Op op ls) (fun _ => True)
        (fun (op,ls) => optimize_consts op (pull_ops op (ls.map pull_exp) [])),
      HOL.PMATCH_ROW (fun exp => .Load exp) (fun _ => True) (fun exp => .Load (pull_exp exp)),
      HOL.PMATCH_ROW (fun (sh,exp,nexp) => .Shift sh exp nexp) (fun _ => True)
        (fun (sh,exp,nexp) => .Shift sh (pull_exp exp) (pull_exp nexp)),
      HOL.PMATCH_ROW (fun exp => exp) (fun _ => True) (fun exp => exp)] := by
  intro e
  conv => lhs; unfold pull_exp
  split <;> symm
  · apply Aux.M12PartH.pmatch_hit _ _ _ _ _ ⟨_, rfl⟩
    intro a h
    simp_all
  · rw [Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all)]
    apply Aux.M12PartH.pmatch_hit _ _ _ _ _ ⟨_, rfl⟩
    intro a h
    simp_all
  · rw [Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all)]
    apply Aux.M12PartH.pmatch_hit _ _ _ _ _ ⟨(_, _), rfl⟩
    rintro ⟨a,b⟩ h
    simp_all
  · rename_i e' op ls hsub hempty hsingle
    rw [Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by
        rintro ⟨⟨a,b⟩,h⟩
        simp only [wordLang.exp.Op.injEq] at h
        exact hsingle b h.2.symm)]
    apply Aux.M12PartH.pmatch_hit _ _ _ _ _ ⟨(_, _), rfl⟩
    rintro ⟨a,b⟩ h
    simp_all
  · iterate 4 rw [Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all)]
    apply Aux.M12PartH.pmatch_hit _ _ _ _ _ ⟨_, rfl⟩
    intro a h
    simp_all
  · iterate 5 rw [Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; simp_all)]
    apply Aux.M12PartH.pmatch_hit _ _ _ _ _ ⟨(_, _, _), rfl⟩
    rintro ⟨a,b,c⟩ h
    simp_all
  · rename_i e' hsub hempty hsingle hop hload hshift
    rw [Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; exact hop _ _ h.symm),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; exact hop _ _ h.symm),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨⟨a,b⟩,h⟩; exact hop _ _ h.symm),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨⟨a,b⟩,h⟩; exact hop _ _ h.symm),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨a,h⟩; exact hload _ h.symm),
      Aux.M12PartH.pmatch_miss _ _ _ _ (by rintro ⟨⟨a,b,c⟩,h⟩; exact hshift _ _ _ h.symm)]
    simp [HOL.PMATCH]
/- HOL4: ⊢ is_Lookup_CurrHeap e ⇔ PMATCH e [PMATCH_ROW (λ_. Lookup CurrHeap) (λ_. T) (λ_. T); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. F)] -/
theorem is_Lookup_CurrHeap_pmatch : ∀ e,
    is_Lookup_CurrHeap e ↔ (HOL.PMATCH e [
      HOL.PMATCH_ROW (α := wordLang.exp) (β := wordLang.exp) (γ := Prop)
        (fun _ => .Lookup .CurrHeap) (fun _ => True) (fun _ => True),
      HOL.PMATCH_ROW (α := wordLang.exp) (β := wordLang.exp) (γ := Prop)
        (fun x => x) (fun _ => True) (fun _ => False)]) := by
  intro e
  cases e <;> simp [is_Lookup_CurrHeap, HOL.PMATCH,
    Aux.M12PartH.pmatch_row_constant, Aux.M12PartH.pmatch_row_id]
  case Lookup s => cases s <;> simp
/- HOL4: ⊢ ∀c tar temp exp. inst_select_exp bits c tar temp exp = PMATCH exp [PMATCH_ROW (λ(exp',w). Load (Op Add [exp'; Const w])) (λ(exp',w). T) (λ(exp',w). if addr_offset_ok c w then (let prog = inst_select_exp bits c temp temp exp' in Seq prog (Inst (Mem Load tar (Addr temp w)))) else (let prog = inst_select_exp bits c temp temp (Op Add [exp'; Const w]) in Seq prog (Inst (Mem Load tar (Addr temp 0))))); PMATCH_ROW (λexp. Load exp) (λexp. T) (λexp. (let prog = inst_select_exp bits c temp temp exp in Seq prog (Inst (Mem Load tar (Addr temp 0))))); PMATCH_ROW (λw. Const w) (λw. T) (λw. Inst (Const tar w)); PMATCH_ROW (λv. Var v) (λv. T) (λv. Move0 [(tar,v)]); PMATCH_ROW (λstore_name. Lookup store_name) (λstore_name. T) (λstore_name. Get tar store_name); PMATCH_ROW (λ(op,e1,e2). Op op [e1; e2]) (λ(op,e1,e2). T) (λ(op,e1,e2). if is_Lookup_CurrHeap e2 then (let p1 = inst_select_exp bits c temp temp e1 in Seq p1 (OpCurrHeap op tar temp)) else if is_Lookup_CurrHeap e1 ∧ op ≠ Sub then (let p2 = inst_select_exp bits c temp temp e2 in Seq p2 (OpCurrHeap op tar temp)) else PMATCH e2 [PMATCH_ROW (λw. Const w) (λw. T) (λw. if c.valid_imm (INL op) w then Seq (inst_select_exp bits c temp temp e1) (Inst (Arith (Binop op tar temp (Imm w)))) else if op = Add ∧ c.valid_imm (INL Sub) (-w) then Seq (inst_select_exp bits c temp temp e1) (Inst (Arith (Binop Sub tar temp (Imm (-w))))) else (let p2 = Inst (Const (temp + 1) w) in Seq (inst_select_exp bits c temp temp e1) (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1)))))))); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. (let p2 = inst_select_exp bits c (temp + 1) (temp + 1) e2 in Seq (inst_select_exp bits c temp temp e1) (Seq p2 (Inst (Arith (Binop op tar temp (Reg (temp + 1))))))))]); PMATCH_ROW (λ(sh,exp,e1). Shift sh exp e1) (λ(sh,exp,e1). T) (λ(sh,exp,e1). case e1 of Const shift_len => (let n = Num (int_unsigned bits shift_len) in if n < bits then (let prog = inst_select_exp bits c temp temp exp in if n = 0 then Seq prog (Move0 [(tar,temp)]) else Seq prog (Inst (Arith (Shift sh tar temp (Imm (&n)))))) else Inst (Const tar 0)) | Var v10 => (let p = inst_select_exp bits c temp temp exp; p1 = inst_select_exp bits c (temp + 1) (temp + 1) e1 in Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1))))))) | Lookup v11 => (let p = inst_select_exp bits c temp temp exp; p1 = inst_select_exp bits c (temp + 1) (temp + 1) e1 in Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1))))))) | Load v12 => (let p = inst_select_exp bits c temp temp exp; p1 = inst_select_exp bits c (temp + 1) (temp + 1) e1 in Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1))))))) | Op v13 v14 => (let p = inst_select_exp bits c temp temp exp; p1 = inst_select_exp bits c (temp + 1) (temp + 1) e1 in Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1))))))) | Shift v15 v16 v17 => (let p = inst_select_exp bits c temp temp exp; p1 = inst_select_exp bits c (temp + 1) (temp + 1) e1 in Seq p (Seq p1 (Inst (Arith (Shift sh tar temp (Reg (temp + 1)))))))); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. Skip)] -/
theorem inst_select_exp_pmatch (bits : Nat) : ∀ (c : asm.asm_config) (tar temp : Nat) (exp : wordLang.exp),
    inst_select_exp bits c tar temp exp =
    match exp with
    | .Load (.Op .Add [exp', .Const w]) =>
        if asm.addr_offset_ok c w then
          let prog := inst_select_exp bits c temp temp exp'
          .Seq prog (.Inst (.Mem .Load tar (.Addr temp w)))
        else
          let prog := inst_select_exp bits c temp temp (.Op .Add [exp', .Const w])
          .Seq prog (.Inst (.Mem .Load tar (.Addr temp 0)))
    | .Load exp =>
        let prog := inst_select_exp bits c temp temp exp
        .Seq prog (.Inst (.Mem .Load tar (.Addr temp 0)))
    | .Const w => .Inst (.Const tar w)
    | .Var v => .Move 0 [(tar, v)]
    | .Lookup store_name => .Get tar store_name
    | .Op op [e1, e2] =>
        if is_Lookup_CurrHeap e2 then
          let p1 := inst_select_exp bits c temp temp e1
          .Seq p1 (.OpCurrHeap op tar temp)
        else if is_Lookup_CurrHeap e1 ∧ op ≠ .Sub then
          let p2 := inst_select_exp bits c temp temp e2
          .Seq p2 (.OpCurrHeap op tar temp)
        else match e2 with
        | .Const w =>
            if c.valid_imm (.inl op) w then
              .Seq (inst_select_exp bits c temp temp e1) (.Inst (.Arith (.Binop op tar temp (.Imm w))))
            else if op = .Add ∧ c.valid_imm (.inl .Sub) (-w) then
              .Seq (inst_select_exp bits c temp temp e1) (.Inst (.Arith (.Binop .Sub tar temp (.Imm (-w)))))
            else
              let p2 := wordLang.Inst (.Const (temp + 1) w)
              .Seq (inst_select_exp bits c temp temp e1) (.Seq p2 (.Inst (.Arith (.Binop op tar temp (.Reg (temp + 1))))))
        | _ =>
            let p2 := inst_select_exp bits c (temp + 1) (temp + 1) e2
            .Seq (inst_select_exp bits c temp temp e1) (.Seq p2 (.Inst (.Arith (.Binop op tar temp (.Reg (temp + 1))))))
    | .Shift sh exp e1 =>
        match e1 with
        | .Const shift_len =>
            let n := (word_simp.int_unsigned bits shift_len).natAbs
            if n < bits then
              let prog := inst_select_exp bits c temp temp exp
              if n = 0 then .Seq prog (.Move 0 [(tar, temp)])
              else .Seq prog (.Inst (.Arith (.Shift sh tar temp (.Imm (Int.ofNat n)))))
            else .Inst (.Const tar 0)
        | _ =>
            let p := inst_select_exp bits c temp temp exp
            let p1 := inst_select_exp bits c (temp + 1) (temp + 1) e1
            .Seq p (.Seq p1 (.Inst (.Arith (.Shift sh tar temp (.Reg (temp + 1))))))
    | _ => .Skip := by
  intro c tar temp e
  conv => lhs; unfold inst_select_exp
  generalize hf : sizeOf e = f
  cases f with
  | zero => cases e <;> simp at hf
  | succ f =>
    have key : ∀ (a b : Nat) (x : wordLang.exp), sizeOf x < sizeOf e →
        inst_select_exp_fuel f bits c a b x = inst_select_exp bits c a b x :=
      fun a b x hx => Aux.M12PartH.exp_fuel bits c a b x f (by omega)
    clear hf
    cases e with
    | Load e =>
      unfold inst_select_exp_fuel
      dsimp only
      split
      · rw [key _ _ _ (by simp; omega), key _ _ _ (by simp)]
      · rename_i h
        rw [key _ _ _ (by simp)]
        split
        · rename_i heq
          cases heq
          exact absurd rfl (h _ _)
        all_goals simp_all
    | Op op es =>
      rcases es with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, es⟩⟩⟩
      · rfl
      · rfl
      · unfold inst_select_exp_fuel
        dsimp only
        have k2 := key (temp+1) (temp+1) e2 (by simp; omega)
        rw [key _ _ e1 (by simp; omega), key temp temp e2 (by simp; omega)]
        cases e2 with
        | Const w => rfl
        | _ => simp only [k2]
      · rfl
    | Shift sh e1 e2 =>
      unfold inst_select_exp_fuel
      dsimp only
      have k2 := key (temp+1) (temp+1) e2 (by simp; omega)
      rw [key _ _ e1 (by simp; omega)]
      cases e2 with
      | Const w => rfl
      | _ => simp only [k2]
    | _ => rfl
/- HOL4: ⊢ ∀c temp prog. inst_select bits c temp prog = PMATCH prog [PMATCH_ROW (λ(v,exp). Assign v exp) (λ(v,exp). T) (λ(v,exp). (inst_select_exp bits c v temp ∘ flatten_exp ∘ pull_exp) exp); PMATCH_ROW (λ(store,exp). Set store exp) (λ(store,exp). T) (λ(store,exp). (let prog = (inst_select_exp bits c temp temp ∘ flatten_exp ∘ pull_exp) exp in Seq prog (Set store (Var temp)))); PMATCH_ROW (λ(exp,var). Store exp var) (λ(exp,var). T) (λ(exp,var). (let exp = (flatten_exp ∘ pull_exp) exp in PMATCH exp [PMATCH_ROW (λ(exp',w). Op Add [exp'; Const w]) (λ(exp',w). T) (λ(exp',w). if addr_offset_ok c w then (let prog = inst_select_exp bits c temp temp exp' in Seq prog (Inst (Mem Store var (Addr temp w)))) else (let prog = inst_select_exp bits c temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0))))); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. (let prog = inst_select_exp bits c temp temp exp in Seq prog (Inst (Mem Store var (Addr temp 0)))))])); PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T) (λ(p1,p2). Seq (inst_select bits c temp p1) (inst_select bits c temp p2)); PMATCH_ROW (λp1. MustTerminate p1) (λp1. T) (λp1. MustTerminate (inst_select bits c temp p1)); PMATCH_ROW (λ(cmp,r1,ri,c1,c2). If cmp r1 ri c1 c2) (λ(cmp,r1,ri,c1,c2). T) (λ(cmp,r1,ri,c1,c2). If cmp r1 ri (inst_select bits c temp c1) (inst_select bits c temp c2)); PMATCH_ROW (λ(op,var,exp). ShareInst op var exp) (λ(op,var,exp). T) (λ(op,var,exp). (let exp = (flatten_exp ∘ pull_exp) exp in PMATCH exp [PMATCH_ROW (λ(exp',w). Op Add [exp'; Const w]) (λ(exp',w). T) (λ(exp',w). if (op = Load ∨ op = Store) ∧ addr_offset_ok c w ∨ (op = Load32 ∨ op = Store32) ∧ addr_offset_ok c w ∨ (op = Load16 ∨ op = Store16) ∧ hw_offset_ok c w ∨ (op = Load8 ∨ op = Store8) ∧ byte_offset_ok c w then (let prog = inst_select_exp bits c temp temp exp' in Seq prog (ShareInst op var (Op Add [Var temp; Const w]))) else (let prog = inst_select_exp bits c temp temp exp in Seq prog (ShareInst op var (Var temp)))); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. (let prog = inst_select_exp bits c temp temp exp in Seq prog (ShareInst op var (Var temp))))])); PMATCH_ROW (λ(ret,dest,args,handler). Call ret dest args handler) (λ(ret,dest,args,handler). T) (λ(ret,dest,args,handler). (let retsel = PMATCH ret [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. NONE); PMATCH_ROW (λ(n,names,ret_handler,l1,l2). SOME (n,names,ret_handler,l1,l2)) (λ(n,names,ret_handler,l1,l2). T) (λ(n,names,ret_handler,l1,l2). SOME (n,names,inst_select bits c temp ret_handler,l1,l2))]; handlersel = PMATCH handler [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. NONE); PMATCH_ROW (λ(n,h,l1,l2). SOME (n,h,l1,l2)) (λ(n,h,l1,l2). T) (λ(n,h,l1,l2). SOME (n,inst_select bits c temp h,l1,l2))] in Call retsel dest args handlersel)); PMATCH_ROW (λ(names,body,exit_names). Loop names body exit_names) (λ(names,body,exit_names). T) (λ(names,body,exit_names). Loop names (inst_select bits c temp body) exit_names); PMATCH_ROW (λprog. prog) (λprog. T) (λprog. prog)] -/
theorem inst_select_pmatch (bits : Nat) : ∀ (c : asm.asm_config) (temp : Nat) (prog : wordLang.prog),
    inst_select bits c temp prog =
    match prog with
    | .Assign v exp => (inst_select_exp bits c v temp ∘ flatten_exp ∘ pull_exp) exp
    | .Set store exp =>
        let prog := (inst_select_exp bits c temp temp ∘ flatten_exp ∘ pull_exp) exp
        .Seq prog (.Set store (.Var temp))
    | .Store exp var =>
        let exp := (flatten_exp ∘ pull_exp) exp
        match exp with
        | .Op .Add [exp', .Const w] =>
            if asm.addr_offset_ok c w then
              let prog := inst_select_exp bits c temp temp exp'
              .Seq prog (.Inst (.Mem .Store var (.Addr temp w)))
            else
              let prog := inst_select_exp bits c temp temp exp
              .Seq prog (.Inst (.Mem .Store var (.Addr temp 0)))
        | _ =>
            let prog := inst_select_exp bits c temp temp exp
            .Seq prog (.Inst (.Mem .Store var (.Addr temp 0)))
    | .Seq p1 p2 => .Seq (inst_select bits c temp p1) (inst_select bits c temp p2)
    | .MustTerminate p1 => .MustTerminate (inst_select bits c temp p1)
    | .If cmp r1 ri c1 c2 => .If cmp r1 ri (inst_select bits c temp c1) (inst_select bits c temp c2)
    | .ShareInst op var exp =>
        let exp := (flatten_exp ∘ pull_exp) exp
        match exp with
        | .Op .Add [exp', .Const w] =>
            if ((op = .Load ∨ op = .Store) ∧ asm.addr_offset_ok c w) ∨
               ((op = .Load32 ∨ op = .Store32) ∧ asm.addr_offset_ok c w) ∨
               ((op = .Load16 ∨ op = .Store16) ∧ asm.hw_offset_ok c w) ∨
               ((op = .Load8 ∨ op = .Store8) ∧ asm.byte_offset_ok c w) then
              let prog := inst_select_exp bits c temp temp exp'
              .Seq prog (.ShareInst op var (.Op .Add [.Var temp, .Const w]))
            else
              let prog := inst_select_exp bits c temp temp exp
              .Seq prog (.ShareInst op var (.Var temp))
        | _ =>
            let prog := inst_select_exp bits c temp temp exp
            .Seq prog (.ShareInst op var (.Var temp))
    | .Call ret dest args handler =>
        let retsel := match ret with
          | none => none
          | some (n, names, ret_handler, l1, l2) => some (n, names, inst_select bits c temp ret_handler, l1, l2)
        let handlersel := match handler with
          | none => none
          | some (n, h, l1, l2) => some (n, inst_select bits c temp h, l1, l2)
        .Call retsel dest args handlersel
    | .Loop names body exit_names => .Loop names (inst_select bits c temp body) exit_names
    | prog => prog := by
  intro c temp p
  unfold inst_select
  generalize hf : sizeOf p = f
  cases f with
  | zero => cases p <;> simp_all
  | succ f =>
    cases p <;> simp_all [inst_select_fuel, Function.comp_def]
    case ShareInst op v e => simp only [or_and_right, or_assoc]
    case Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
        rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all
      all_goals first
        | (apply Aux.M12PartH.inst_fuel_eq <;> omega)
        | (constructor <;> apply Aux.M12PartH.inst_fuel_eq <;> omega)
    all_goals first
      | (apply Aux.M12PartH.inst_fuel_eq <;> omega)
      | (constructor <;> apply Aux.M12PartH.inst_fuel_eq <;> omega)
/- HOL4: ⊢ ∀prog. three_to_two_reg prog = PMATCH prog [PMATCH_ROW (λ(bop,r1,r2,ri). Inst (Arith (Binop bop r1 r2 ri))) (λ(bop,r1,r2,ri). T) (λ(bop,r1,r2,ri). Seq (Move0 [(r1,r2)]) (Inst (Arith (Binop bop r1 r1 ri)))); PMATCH_ROW (λ(l,r1,r2,n). Inst (Arith (Shift l r1 r2 n))) (λ(l,r1,r2,n). T) (λ(l,r1,r2,n). Seq (Move0 [(r1,r2)]) (Inst (Arith (Shift l r1 r1 n)))); PMATCH_ROW (λ(r1,r2,r3,r4). Inst (Arith (AddCarry r1 r2 r3 r4))) (λ(r1,r2,r3,r4). T) (λ(r1,r2,r3,r4). Seq (Move0 [(r1,r2)]) (Inst (Arith (AddCarry r1 r1 r3 r4)))); PMATCH_ROW (λ(r1,r2,r3,r4). Inst (Arith (AddOverflow r1 r2 r3 r4))) (λ(r1,r2,r3,r4). T) (λ(r1,r2,r3,r4). Seq (Move0 [(r1,r2)]) (Inst (Arith (AddOverflow r1 r1 r3 r4)))); PMATCH_ROW (λ(r1,r2,r3,r4). Inst (Arith (SubOverflow r1 r2 r3 r4))) (λ(r1,r2,r3,r4). T) (λ(r1,r2,r3,r4). Seq (Move0 [(r1,r2)]) (Inst (Arith (SubOverflow r1 r1 r3 r4)))); PMATCH_ROW (λ(r1,r2,r3,r4). Inst (Arith (IMul r1 r2 r3 r4))) (λ(r1,r2,r3,r4). T) (λ(r1,r2,r3,r4). Seq (Move0 [(r1,r2)]) (Inst (Arith (IMul r1 r1 r3 r4)))); PMATCH_ROW (λ(bop,r1,r2). OpCurrHeap bop r1 r2) (λ(bop,r1,r2). T) (λ(bop,r1,r2). Seq (Move0 [(r1,r2)]) (OpCurrHeap bop r1 r1)); PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T) (λ(p1,p2). Seq (three_to_two_reg p1) (three_to_two_reg p2)); PMATCH_ROW (λp1. MustTerminate p1) (λp1. T) (λp1. MustTerminate (three_to_two_reg p1)); PMATCH_ROW (λ(cmp,r1,ri,c1,c2). If cmp r1 ri c1 c2) (λ(cmp,r1,ri,c1,c2). T) (λ(cmp,r1,ri,c1,c2). If cmp r1 ri (three_to_two_reg c1) (three_to_two_reg c2)); PMATCH_ROW (λ(ret,dest,args,handler). Call ret dest args handler) (λ(ret,dest,args,handler). T) (λ(ret,dest,args,handler). (let retsel = PMATCH ret [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. NONE); PMATCH_ROW (λ(n,names,ret_handler,l1,l2). SOME (n,names,ret_handler,l1,l2)) (λ(n,names,ret_handler,l1,l2). T) (λ(n,names,ret_handler,l1,l2). SOME (n,names,three_to_two_reg ret_handler,l1,l2))]; handlersel = PMATCH handler [PMATCH_ROW (λ_. NONE) (λ_. T) (λ_. NONE); PMATCH_ROW (λ(n,h,l1,l2). SOME (n,h,l1,l2)) (λ(n,h,l1,l2). T) (λ(n,h,l1,l2). SOME (n,three_to_two_reg h,l1,l2))] in Call retsel dest args handlersel)); PMATCH_ROW (λ(names,body,exit_names). Loop names body exit_names) (λ(names,body,exit_names). T) (λ(names,body,exit_names). Loop names (three_to_two_reg body) exit_names); PMATCH_ROW (λprog. prog) (λprog. T) (λprog. prog)] -/
theorem three_to_two_reg_pmatch : ∀ (prog : wordLang.prog),
    three_to_two_reg prog =
    match prog with
    | .Inst (.Arith (.Binop bop r1 r2 ri)) => .Seq (.Move 0 [(r1, r2)]) (.Inst (.Arith (.Binop bop r1 r1 ri)))
    | .Inst (.Arith (.Shift l r1 r2 n)) => .Seq (.Move 0 [(r1, r2)]) (.Inst (.Arith (.Shift l r1 r1 n)))
    | .Inst (.Arith (.AddCarry r1 r2 r3 r4)) => .Seq (.Move 0 [(r1, r2)]) (.Inst (.Arith (.AddCarry r1 r1 r3 r4)))
    | .Inst (.Arith (.AddOverflow r1 r2 r3 r4)) => .Seq (.Move 0 [(r1, r2)]) (.Inst (.Arith (.AddOverflow r1 r1 r3 r4)))
    | .Inst (.Arith (.SubOverflow r1 r2 r3 r4)) => .Seq (.Move 0 [(r1, r2)]) (.Inst (.Arith (.SubOverflow r1 r1 r3 r4)))
    | .Inst (.Arith (.IMul r1 r2 r3 r4)) => .Seq (.Move 0 [(r1, r2)]) (.Inst (.Arith (.IMul r1 r1 r3 r4)))
    | .OpCurrHeap bop r1 r2 => .Seq (.Move 0 [(r1, r2)]) (.OpCurrHeap bop r1 r1)
    | .Seq p1 p2 => .Seq (three_to_two_reg p1) (three_to_two_reg p2)
    | .MustTerminate p1 => .MustTerminate (three_to_two_reg p1)
    | .If cmp r1 ri c1 c2 => .If cmp r1 ri (three_to_two_reg c1) (three_to_two_reg c2)
    | .Call ret dest args handler =>
        let retsel := match ret with
          | none => none
          | some (n, names, ret_handler, l1, l2) => some (n, names, three_to_two_reg ret_handler, l1, l2)
        let handlersel := match handler with
          | none => none
          | some (n, h, l1, l2) => some (n, three_to_two_reg h, l1, l2)
        .Call retsel dest args handlersel
    | .Loop names body exit_names => .Loop names (three_to_two_reg body) exit_names
    | prog => prog := by
  intro p
  unfold three_to_two_reg
  generalize hf : sizeOf p = f
  cases f with
  | zero => cases p <;> simp_all
  | succ f =>
    cases p <;> simp_all [three_to_two_reg_fuel]
    case Call ret dest args handler =>
      rcases ret with _ | ⟨v, cuts, p, l1, l2⟩ <;>
        rcases handler with _ | ⟨v', q, l1', l2'⟩ <;> simp_all
      all_goals first
        | (apply Aux.M12PartH.two_reg_fuel_eq <;> omega)
        | (constructor <;> apply Aux.M12PartH.two_reg_fuel_eq <;> omega)
    case Inst i =>
      cases i <;> try simp only [three_to_two_reg_fuel]
      case Arith a => cases a <;> rfl
    all_goals first
      | (apply Aux.M12PartH.two_reg_fuel_eq <;> omega)
      | (constructor <;> apply Aux.M12PartH.two_reg_fuel_eq <;> omega)
end word_inst
