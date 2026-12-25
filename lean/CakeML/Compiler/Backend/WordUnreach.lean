import CakeML.Compiler.Backend.WordLang

open Classical
noncomputable section
namespace word_unreach
open HOL wordLang misc

/- HOL4: dest_Seq_Move (wordLang$Move n l) = SOME (n,l,Skip) /\
  dest_Seq_Move (Seq (Move n l) rest) = SOME (n,l,rest) /\
  dest_Seq_Move _ = NONE -/
def dest_Seq_Move : wordLang.prog → Option (Nat × List (Nat × Nat) × wordLang.prog)
  | .Move n l => some (n, l, .Skip)
  | .Seq (.Move n l) rest => some (n, l, rest)
  | _ => none

/- HOL4: merge_moves l1 l2 =
  let l2' = MAP (λ(x,y). case ALOOKUP l1 y of NONE => (x,y) | SOME v => (x,v)) l2 in
    anub (l2' ++ l1) ([]:num list) -/
def merge_moves (l1 l2 : List (Nat × Nat)) : List (Nat × Nat) :=
  let l2' := l2.map (fun (x, y) =>
    match ALOOKUP l1 y with
    | none => (x, y)
    | some v => (x, v))
  anub (l2' ++ l1) []

/- HOL4: SimpSeq p1 p2 =
  let default = Seq p1 p2 in
    if p2 = Skip then p1 else case p1 of
    | Skip => p2 | Raise _ => p1 | Return _ _ => p1 | Break _ => p1 | Continue _ => p1
    | Move n1 l1 => case dest_Seq_Move p2 of NONE => default
      | SOME (n2,l2,rest) => let l = merge_moves l1 l2 in
          if rest = Skip then Move (MAX n1 n2) l else Seq (Move (MAX n1 n2) l) rest
    | _ => default -/
def SimpSeq (p1 p2 : wordLang.prog) : wordLang.prog :=
  let default := .Seq p1 p2
  if p2 = .Skip then p1 else
    match p1 with
    | .Skip => p2
    | .Raise _ | .Return _ _ | .Break _ | .Continue _ => p1
    | .Move n1 l1 =>
        match dest_Seq_Move p2 with
        | none => default
        | some (n2, l2, rest) =>
            let l := merge_moves l1 l2
            if rest = .Skip then .Move (max n1 n2) l
            else .Seq (.Move (max n1 n2) l) rest
    | _ => default

def Seq_assoc_right_fuel : Nat → wordLang.prog → wordLang.prog → wordLang.prog
  | 0, _, acc => acc
  | fuel + 1, .Skip, acc => acc
  | fuel + 1, .Seq q1 q2, acc =>
      Seq_assoc_right_fuel fuel q1 (Seq_assoc_right_fuel fuel q2 acc)
  | fuel + 1, .If v n r q1 q2, acc =>
      SimpSeq (.If v n r (Seq_assoc_right_fuel fuel q1 .Skip)
        (Seq_assoc_right_fuel fuel q2 .Skip)) acc
  | fuel + 1, .MustTerminate q, acc =>
      SimpSeq (.MustTerminate (Seq_assoc_right_fuel fuel q .Skip)) acc
  | fuel + 1, .Call ret dest args handler, acc =>
      match ret with
      | none => .Call ret dest args handler
      | some (x1, x2, q1, x3, x4) =>
          SimpSeq (.Call (some (x1, x2, Seq_assoc_right_fuel fuel q1 .Skip, x3, x4)) dest args
            (handler.map fun (y1, q2, y2, y3) =>
              (y1, Seq_assoc_right_fuel fuel q2 .Skip, y2, y3))) acc
  | fuel + 1, .Loop names body exits, acc =>
      SimpSeq (.Loop names (Seq_assoc_right_fuel fuel body .Skip) exits) acc
  | _, p, acc => SimpSeq p acc

/- HOL4: Seq_assoc_right equations, making every Seq associate to the right -/
def Seq_assoc_right (p acc : wordLang.prog) : wordLang.prog :=
  Seq_assoc_right_fuel (sizeOf p) p acc

/- HOL4: remove_unreach (e:wordLang$prog) = Seq_assoc_right e Skip -/
def remove_unreach (e : wordLang.prog) : wordLang.prog := Seq_assoc_right e .Skip

end word_unreach
