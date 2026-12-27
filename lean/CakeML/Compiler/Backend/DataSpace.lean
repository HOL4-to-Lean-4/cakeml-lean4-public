import CakeML.Compiler.Backend.DataLang
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M16PartZD.Pattern

open Classical
noncomputable section
namespace data_space
open HOL dataLang

/- HOL4:
  num_size (n:num) =
    if n < 2**32 then 2:num else 1 + num_size (n DIV 2 ** 32)
-/
def num_size (n : Nat) : Nat :=
  if h : n < 2 ^ 32 then 2 else 1 + num_size (n / 2 ^ 32)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 32) (Nat.le_of_not_gt h))
    (by decide)

/- HOL4:
  part_space_req (W64 s) = 3 ∧
  part_space_req (Int i) =
    (if Num (ABS i) < 2**29 then 0 else num_size (Num (ABS i))) ∧
  part_space_req (Str s) = strlen s DIV 4 + 2 ∧
  part_space_req (Con t ns) =
    let l = LENGTH ns in if l = 0n /\ ~is_exn_tag t then 0 else l+1
-/
def part_space_req : closLang.const_part → Nat
  | .W64 _ => 3
  | .Int i =>
      let n := Num (ABS i)
      if n < 2 ^ 29 then 0 else num_size n
  | .Str s => mlstring.strlen s / 4 + 2
  | .Con t ns =>
      let l := LENGTH ns
      if l = 0 ∧ ¬backend_common.is_exn_tag t then 0 else l + 1

/- HOL4:
  (op_space_req (MemOp Ref) l = l + 1) /\
  (op_space_req (MemOp (MutCons tag k)) l = l+1) /\
  (op_space_req (BlockOp (Cons tag)) l =
    if l = 0n /\ ~is_exn_tag tag then 0 else l+1) /\
  (op_space_req (BlockOp (Build parts)) l = SUM (MAP part_space_req parts)) /\
  (op_space_req (WordOp (WordOpw W64 _)) _ = 3) /\
  (op_space_req (WordOp (WordShift W64 _ _)) _ = 3) /\
  (op_space_req (WordOp (WordShiftVar W64 _)) _ = 3) /\
  (op_space_req (WordOp WordFromInt) _ = 3) /\
  (op_space_req (WordOp WordToInt) _ = 3) /\
  (op_space_req (WordOp (WordFromWord F)) _ = 3) /\
  (op_space_req (WordOp (FP_uop _)) _ = 3) /\
  (op_space_req (WordOp (FP_bop _)) _ = 3) /\
  (op_space_req (WordOp (FP_top _)) _ = 3) /\
  (op_space_req (ThunkOp (AllocThunk _)) l = l + 1) /\
  (op_space_req _ _ = 0)
-/
def op_space_req : closLang.op → Nat → Nat
  | .MemOp .Ref, l | .MemOp (.MutCons _ _), l => l + 1
  | .BlockOp (.Cons tag), l =>
      if l = 0 ∧ ¬backend_common.is_exn_tag tag then 0 else l + 1
  | .BlockOp (.Build parts), _ => SUM (MAP part_space_req parts)
  | .WordOp (.WordOpw .W64 _), _
  | .WordOp (.WordShift .W64 _ _), _
  | .WordOp (.WordShiftVar .W64 _), _
  | .WordOp .WordFromInt, _
  | .WordOp .WordToInt, _ => 3
  | .WordOp (.WordFromWord b), _ => if b then 0 else 3
  | .WordOp (.FP_uop _), _
  | .WordOp (.FP_bop _), _
  | .WordOp (.FP_top _), _ => 3
  | .ThunkOp (.AllocThunk _), l => l + 1
  | _, _ => 0

/- HOL4:
  (pMakeSpace (INL c) = c) /\
  (pMakeSpace (INR (k,names,c)) = Seq (MakeSpace k names) c)
-/
def pMakeSpace : Sum prog (Nat × num_set × prog) → prog
  | .inl c => c
  | .inr (k, names, c) => .Seq (.MakeSpace k names) c

/- HOL4:
  (space (MakeSpace k names) = INR (k,names,Skip)) /\
  (space (Seq c1 c2) =
     let d1 = pMakeSpace (space c1) in
     let x2 = space c2 in
       case x2 of
       | INL c4 =>
          (case c1 of
           | MakeSpace k names => INR (k,names,c4)
           | Skip => INL c4
           | _ => INL (Seq d1 c4))
       | INR (k2,names2,c4) =>
          (case c1 of
           | Skip => INR (k2,names2,c4)
           | MakeSpace k1 names1 => INR (k2,inter names1 names2,c4)
           | Move dest src =>
               INR (k2,insert src () (delete dest names2),
                    Seq (Move dest src) c4)
           | Assign dest op args NONE =>
               INR (op_space_req op (LENGTH args) + k2,
                    list_insert args (delete dest names2),
                    Seq (Assign dest op args NONE) c4)
           | _ => INL (Seq d1 (pMakeSpace x2)))) /\
  (space (If n c2 c3) =
     INL (If n (pMakeSpace (space c2)) (pMakeSpace (space c3)))) /\
  (space c = INL c)
-/
def space : prog → Sum prog (Nat × num_set × prog)
  | .MakeSpace k names => .inr (k, names, .Skip)
  | .Seq c1 c2 =>
      let d1 := pMakeSpace (space c1)
      let x2 := space c2
      match x2 with
      | .inl c4 =>
          match c1 with
          | .MakeSpace k names => .inr (k, names, c4)
          | .Skip => .inl c4
          | _ => .inl (.Seq d1 c4)
      | .inr (k2, names2, c4) =>
          match c1 with
          | .Skip => .inr (k2, names2, c4)
          | .MakeSpace _ names1 => .inr (k2, sptree.inter names1 names2, c4)
          | .Move dest src =>
              .inr (k2, sptree.insert src () (sptree.delete dest names2),
                .Seq (.Move dest src) c4)
          | .Assign dest op args none =>
              .inr (op_space_req op (LENGTH args) + k2,
                sptree.list_insert args (sptree.delete dest names2),
                .Seq (.Assign dest op args none) c4)
          | _ => .inl (.Seq d1 (pMakeSpace x2))
  | .If n c2 c3 => .inl (.If n (pMakeSpace (space c2)) (pMakeSpace (space c3)))
  | c => .inl c

/- HOL4:
  compile c = pMakeSpace (space c)
-/
def compile (c : prog) : prog := pMakeSpace (space c)

end data_space

/-! ## More theorems of the script -/

namespace data_space
open Classical
open HOL
open closLang (op)
open dataLang (Assign If MakeSpace Move Skip prog)
open sptree (delete insert inter list_insert)

/- HOL4: ∀c. space c =
      PMATCH c
        [PMATCH_ROW (λ(k,names). MakeSpace k names) (λ(k,names). T) (λ(k,names). INR (k,names,Skip));
         PMATCH_ROW (λ(c1,c2). Seq c1 c2) (λ(c1,c2). T)
           (λ(c1,c2).
              (let
                 d1 = pMakeSpace (space c1);
                 x2 = space c2
               in
                 PMATCH x2
                   [PMATCH_ROW (λc4. INL c4) (λc4. T)
                      (λc4.
                         PMATCH c1
                           [PMATCH_ROW (λ(k,names). MakeSpace k names) (λ(k,names). T) (λ(k,names). INR (k,names,c4));
                            PMATCH_ROW (λ_. Skip) (λ_. T) (λ_. INL c4);
                            PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. INL (Seq d1 c4))]);
                    PMATCH_ROW (λ(k2,names2,c4). INR (k2,names2,c4)) (λ(k2,names2,c4). T)
                      (λ(k2,names2,c4).
                         PMATCH c1
                           [PMATCH_ROW (λ_. Skip) (λ_. T) (λ_. INR (k2,names2,c4));
                            PMATCH_ROW (λ(k1,names1). MakeSpace k1 names1) (λ(k1,names1). T)
                              (λ(k1,names1). INR (k2,inter names1 names2,c4));
                            PMATCH_ROW (λ(dest,src). Move dest src) (λ(dest,src). T)
                              (λ(dest,src). INR (k2,insert src () (delete dest names2),Seq (Move dest src) c4));
                            PMATCH_ROW (λ(dest,op,args). Assign dest op args NONE) (λ(dest,op,args). T)
                              (λ(dest,op,args).
                                 INR
                                   (op_space_req op (LENGTH args) + k2,list_insert args (delete dest names2),
                                    Seq (Assign dest op args NONE) c4));
                            PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. INL (Seq d1 (pMakeSpace x2)))])]));
         PMATCH_ROW (λ(n,c2,c3). If n c2 c3) (λ(n,c2,c3). T)
           (λ(n,c2,c3). INL (If n (pMakeSpace (space c2)) (pMakeSpace (space c3))));
         PMATCH_ROW (λc. c) (λc. T) (λc. INL c)] -/
theorem space_pmatch (c : prog) :
    space c =
      PMATCH c
        [PMATCH_ROW (fun (k, names) => MakeSpace k names : Nat × spt Unit → prog) (fun (_, _) => True) fun (k, names) =>
            Sum.inr (k, names, Skip),
          PMATCH_ROW (fun (c1, c2) => dataLang.Seq c1 c2 : prog × prog → prog) (fun (_, _) => True) fun (c1, c2) =>
            let d1 := pMakeSpace (space c1);
            let x2 := space c2;
            PMATCH x2
              [PMATCH_ROW (fun (c4 : prog) => (Sum.inl c4 : prog ⊕ Nat × spt Unit × prog)) (fun (c4 : prog) => True)
                  fun (c4 : prog) =>
                  PMATCH c1
                    [PMATCH_ROW (fun (k, names) => MakeSpace k names : Nat × spt Unit → prog) (fun (_, _) => True)
                        fun (k, names) => Sum.inr (k, names, c4),
                      PMATCH_ROW (fun (_ : Unit) => Skip) (fun (_ : Unit) => True) fun (_ : Unit) => Sum.inl c4,
                      PMATCH_ROW (fun (_0 : prog) => _0) (fun (_0 : prog) => True) fun (_0 : prog) =>
                        Sum.inl (dataLang.Seq d1 c4)],
                PMATCH_ROW
                  (fun (k2, (names2, c4)) => Sum.inr (k2, names2, c4) :
                    Nat × spt Unit × prog → prog ⊕ Nat × spt Unit × prog)
                  (fun (_, (_, _)) => True) fun (k2, (names2, c4)) =>
                  PMATCH c1
                    [PMATCH_ROW (fun (_ : Unit) => Skip) (fun (_ : Unit) => True) fun (_ : Unit) =>
                        Sum.inr (k2, names2, c4),
                      PMATCH_ROW (fun (k1, names1) => MakeSpace k1 names1 : Nat × spt Unit → prog) (fun (_, _) => True)
                        fun (_, names1) => Sum.inr (k2, inter names1 names2, c4),
                      PMATCH_ROW (fun (dest, src) => Move dest src : Nat × Nat → prog) (fun (_, _) => True)
                        fun (dest, src) =>
                        Sum.inr (k2, sptree.insert src () (delete dest names2), dataLang.Seq (Move dest src) c4),
                      PMATCH_ROW (fun (dest, (op, args)) => Assign dest op args none : Nat × op × List Nat → prog)
                        (fun (_, (_, _)) => True) fun (dest, (op, args)) =>
                        Sum.inr
                          (op_space_req op (LENGTH args) + k2, list_insert args (delete dest names2),
                            dataLang.Seq (Assign dest op args none) c4),
                      PMATCH_ROW (fun (_0 : prog) => _0) (fun (_0 : prog) => True) fun (_0 : prog) =>
                        Sum.inl (dataLang.Seq d1 (pMakeSpace x2))]],
          PMATCH_ROW (fun (n, (c2, c3)) => If n c2 c3 : Nat × prog × prog → prog) (fun (_, (_, _)) => True)
            fun (n, (c2, c3)) => Sum.inl (If n (pMakeSpace (space c2)) (pMakeSpace (space c3))),
          PMATCH_ROW (fun (c : prog) => c) (fun (c : prog) => True) fun (c : prog) => Sum.inl c] := by
  open Aux.M16PartZD in
    cases c <;> rw [space] <;>
      simp [PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, pairEq]
  case Seq c₁ c₂ =>
    rcases space c₂ with c | ⟨k, names, c⟩ <;> cases c₁
    case' inr.Assign opt => cases opt
    open Aux.M16PartZD in
      all_goals simp [noChoice, eqChoice, unitChoice, pairEq]

end data_space
