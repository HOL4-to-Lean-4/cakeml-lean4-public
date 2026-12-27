import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.DataToWord
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M16PartZD.Pattern

noncomputable section
namespace stack_rawcall
open HOL stackLang

/- HOL4: seq_stack_alloc (p: stackLang$prog) =
    case p of Seq (StackAlloc k) _ => SOME k | _ => NONE -/
def seq_stack_alloc : prog → Option Nat
  | .Seq (.StackAlloc k) _ => some k
  | _ => none

/- HOL4: (collect_info [] f = f) /\
  (collect_info ((n,b:stackLang$prog,md)::xs) f =
     collect_info xs (case seq_stack_alloc b of
                      | NONE => f
                      | SOME k => insert n k f)) -/
def collect_info {α : Type} : List (Nat × prog × α) → num_map Nat → num_map Nat
  | [], f => f
  | (n, b, _) :: xs, f =>
      collect_info xs (match seq_stack_alloc b with
        | none => f
        | some k => sptree.insert n k f)

/- HOL4: dest_case (p1: stackLang$prog) (p2: stackLang$prog) =
    case p1 of
    | StackFree k => (case p2 of Call NONE (INL d) NONE => SOME (k,d) | _ => NONE)
    | _ => NONE -/
def dest_case : prog → prog → Option (Nat × Nat)
  | .StackFree k, .Call none (.inl d) none => some (k, d)
  | _, _ => none

/- HOL4: comp_seq (p1:stackLang$prog) (p2:stackLang$prog) i (default:stackLang$prog) =
  case dest_case p1 p2 of
  | SOME (k,dest) =>
      (case lookup dest i of
       | NONE => default
       | SOME l =>
           if l = k then RawCall dest else
           if l < k then Seq (StackFree (k - l)) (RawCall dest) else
               Seq Tick (Seq (StackAlloc (l - k)) (RawCall dest)))
  | _ => default -/
def comp_seq (p1 p2 : prog) (i : num_map Nat) (fallback : prog) : prog :=
  match dest_case p1 p2 with
  | some (k, dest) =>
      match sptree.lookup dest i with
      | none => fallback
      | some l =>
          if l = k then .RawCall dest
          else if l < k then .Seq (.StackFree (k - l)) (.RawCall dest)
          else .Seq .Tick (.Seq (.StackAlloc (l - k)) (.RawCall dest))
  | none => fallback

/- HOL4: comp i (p:stackLang$prog) =
    case p of
    | Seq p1 p2 => comp_seq p1 p2 i (Seq (comp i p1) (comp i p2))
    | If c r ri p1 p2 => If c r ri (comp i p1) (comp i p2)
    | Loop p1 => Loop (comp i p1)
    | Call (SOME (p1,lr,l1,l2)) dest NONE =>
        Call (SOME (comp i p1,lr,l1,l2)) dest NONE
    | Call (SOME (p1,lr,l1,l2)) dest (SOME (p2,k1,k2)) =>
        Call (SOME (comp i p1,lr,l1,l2)) dest (SOME (comp i p2,k1,k2))
    | _ => p -/
def comp (i : num_map Nat) : prog → prog
  | .Seq p1 p2 => comp_seq p1 p2 i (.Seq (comp i p1) (comp i p2))
  | .If c r ri p1 p2 => .If c r ri (comp i p1) (comp i p2)
  | .Loop p1 => .Loop (comp i p1)
  | .Call (some (p1, lr, l1, l2)) dest none =>
      .Call (some (comp i p1, lr, l1, l2)) dest none
  | .Call (some (p1, lr, l1, l2)) dest (some (p2, k1, k2)) =>
      .Call (some (comp i p1, lr, l1, l2)) dest (some (comp i p2, k1, k2))
  | p => p

/- HOL4: comp_top i (p: stackLang$prog) =
    case p of Seq p1 p2 => Seq (comp i p1) (comp i p2) | _ => comp i p -/
def comp_top (i : num_map Nat) : prog → prog
  | .Seq p1 p2 => .Seq (comp i p1) (comp i p2)
  | p => comp i p

/- HOL4: compile prog =
    let i = collect_info prog LN in
      MAP (\(n,b:stackLang$prog,md). (n,comp_top i b,md)) prog -/
def compile {α : Type} (program : List (Nat × prog × α)) : List (Nat × prog × α) :=
  let i := collect_info program LN
  program.map fun (n, b, md) => (n, comp_top i b, md)

end stack_rawcall
end

/-! ## More theorems of the script -/

namespace stack_rawcall
open Classical
open HOL
open asm (cmp reg_imm)
open stackLang (Call If Loop StackAlloc StackFree prog)

/- HOL4: seq_stack_alloc p =
  PMATCH p
    [PMATCH_ROW (λ(k,_0). Seq (StackAlloc k) _0) (λ(k,_0). T) (λ(k,_0). SOME k);
     PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)] -/
theorem seq_stack_alloc_pmatch (p : prog) :
    seq_stack_alloc p =
      PMATCH p
        [PMATCH_ROW (fun (k, _0) => stackLang.Seq (StackAlloc k) _0) (fun (_, _) => True) fun (k, _) => some k,
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => none] := by
  cases p
  case' Seq p₁ p₂ => cases p₁
  open Aux.M16PartZD in
    all_goals simp [seq_stack_alloc, PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, pairEq]

/- HOL4: dest_case p1 p2 =
  PMATCH p1
    [PMATCH_ROW (λk. StackFree k) (λk. T)
       (λk.
          PMATCH p2
            [PMATCH_ROW (λd. Call NONE (INL d) NONE) (λd. T) (λd. SOME (k,d));
             PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)]); PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. NONE)] -/
theorem dest_case_pmatch (p1 : prog) (p2 : prog) :
    dest_case p1 p2 =
      PMATCH p1
        [PMATCH_ROW (fun k => StackFree k) (fun k => True) fun k =>
            PMATCH p2
              [PMATCH_ROW (fun d => Call none (Sum.inl d) none) (fun d => True) fun d => some (k, d),
                PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => none],
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => none] := by
  cases p1
  case' StackFree k =>
    cases p2
    case' Call ret dest exc => cases ret <;> cases dest <;> cases exc
  open Aux.M16PartZD in
    all_goals simp [dest_case, PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice]

/- HOL4: ∀i p.
    comp i p =
    PMATCH p
      [PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T) (λ(p1,p2). comp_seq p1 p2 i (Seq (comp i p1) (comp i p2)));
       PMATCH_ROW (λ(c,r,ri,p1,p2). If c r ri p1 p2) (λ(c,r,ri,p1,p2). T)
         (λ(c,r,ri,p1,p2). If c r ri (comp i p1) (comp i p2));
       PMATCH_ROW (λp1. Loop p1) (λp1. T) (λp1. Loop (comp i p1));
       PMATCH_ROW (λ(p1,lr,l1,l2,dest). Call (SOME (p1,lr,l1,l2)) dest NONE) (λ(p1,lr,l1,l2,dest). T)
         (λ(p1,lr,l1,l2,dest). Call (SOME (comp i p1,lr,l1,l2)) dest NONE);
       PMATCH_ROW (λ(p1,lr,l1,l2,dest,p2,k1,k2). Call (SOME (p1,lr,l1,l2)) dest (SOME (p2,k1,k2)))
         (λ(p1,lr,l1,l2,dest,p2,k1,k2). T)
         (λ(p1,lr,l1,l2,dest,p2,k1,k2). Call (SOME (comp i p1,lr,l1,l2)) dest (SOME (comp i p2,k1,k2)));
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. p)] -/
theorem comp_pmatch (i : spt Nat) (p : prog) :
    comp i p =
      PMATCH p
        [PMATCH_ROW (fun (p1, p2) => stackLang.Seq p1 p2) (fun (_, _) => True) fun (p1, p2) =>
            comp_seq p1 p2 i (stackLang.Seq (comp i p1) (comp i p2)),
          PMATCH_ROW (fun (c, (r, (ri, (p1, p2)))) => If c r ri p1 p2) (fun (_, (_, (_, (_, _)))) => True)
            fun (c, (r, (ri, (p1, p2)))) => If c r ri (comp i p1) (comp i p2),
          PMATCH_ROW (fun p1 => Loop p1) (fun p1 => True) fun p1 => Loop (comp i p1),
          PMATCH_ROW (fun (p1, (lr, (l1, (l2, dest)))) => Call (some (p1, lr, l1, l2)) dest none)
            (fun (_, (_, (_, (_, _)))) => True) fun (p1, (lr, (l1, (l2, dest)))) =>
            Call (some (comp i p1, lr, l1, l2)) dest none,
          PMATCH_ROW
            (fun (p1, (lr, (l1, (l2, (dest, (p2, (k1, k2))))))) => Call (some (p1, lr, l1, l2)) dest (some (p2, k1, k2)))
            (fun (_, (_, (_, (_, (_, (_, (_, _))))))) => True) fun (p1, (lr, (l1, (l2, (dest, (p2, (k1, k2))))))) =>
            Call (some (comp i p1, lr, l1, l2)) dest (some (comp i p2, k1, k2)),
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => p] := by
  cases p
  case' Call ret dest exc =>
    rcases ret with _ | ⟨q, lr, l₁, l₂⟩ <;> rcases exc with _ | ⟨r, k₁, k₂⟩
  open Aux.M16PartZD in
    all_goals rw [comp] <;> simp [PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, pairEq, and_assoc]

/- HOL4: comp_top i p =
  PMATCH p
    [PMATCH_ROW (λ(p1,p2). Seq p1 p2) (λ(p1,p2). T) (λ(p1,p2). Seq (comp i p1) (comp i p2));
     PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. comp i p)] -/
theorem comp_top_pmatch (i : spt Nat) (p : prog) :
    comp_top i p =
      PMATCH p
        [PMATCH_ROW (fun (p1, p2) => stackLang.Seq p1 p2) (fun (_, _) => True) fun (p1, p2) =>
            stackLang.Seq (comp i p1) (comp i p2),
          PMATCH_ROW (fun _0 => _0) (fun _0 => True) fun _0 => comp i p] := by
  open Aux.M16PartZD in
    cases p <;> simp [comp_top, PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, pairEq]

end stack_rawcall
