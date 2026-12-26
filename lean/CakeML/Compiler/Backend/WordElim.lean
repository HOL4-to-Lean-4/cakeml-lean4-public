import CakeML.Compiler.Backend.WordLang
import CakeML.Prelude.SptClosure
import CakeML.Prelude.BackendMetadataSizes

open Classical
noncomputable section

namespace word_elim
open HOL wordLang sptree backend_common

/- HOL4: (find_word_loc (name:num, _, _) = name) -/
def find_word_loc {α β : Type} (x : Nat × α × β) : Nat := x.1

/- HOL4: find_word_ref equations for MustTerminate, Call, Seq, If, LocValue, Loop, and the default case -/
def find_word_ref : wordLang.prog → HOL.num_set
  | .MustTerminate p => find_word_ref p
  | .Call ret target _ handler =>
      let targets := match target with
        | none => HOL.LN
        | some n => sptree.insert n () HOL.LN
      let rset := match ret with
        | none => HOL.LN
        | some (_, _, ret_handler, l1, _) =>
            sptree.insert l1 () (find_word_ref ret_handler)
      let hset := match handler with
        | none => HOL.LN
        | some (_, ex_handler, _, _) => find_word_ref ex_handler
      sptree.union targets (sptree.union rset hset)
  | .Seq p1 p2 => sptree.union (find_word_ref p1) (find_word_ref p2)
  | .If _ _ _ p1 p2 => sptree.union (find_word_ref p1) (find_word_ref p2)
  | .LocValue _ n => sptree.insert n () HOL.LN
  | .Loop _ body _ => find_word_ref body
  | _ => HOL.LN
termination_by p => sizeOf p
decreasing_by all_goals simp_wf <;> omega

/- HOL4: analyse_word_code [] = LN; analyse_word_code ((n,args,prog,md)::t) = insert n (find_word_ref prog) (analyse_word_code t) -/
def analyse_word_code {α β : Type} : List (Nat × α × wordLang.prog × β) → HOL.num_map HOL.num_set
  | [] => HOL.LN
  | (n, _, p, _) :: t => sptree.insert n (find_word_ref p) (analyse_word_code t)

/- HOL4: remove_word_code reachable l = FILTER (λx. IS_SOME (lookup (FST x) reachable)) l -/
def remove_word_code {α β : Type} (reachable : HOL.num_map β)
    (l : List (Nat × α)) : List (Nat × α) :=
  l.filter (fun x => (sptree.lookup x.1 reachable).isSome)

/- HOL4: remove_word_prog n code = let t = analyse_word_code code; reachable = closure_spt (insert n () LN) t in remove_word_code reachable code -/
def remove_word_prog {α β : Type} (n : Nat) (code : List (Nat × α × wordLang.prog × β)) :=
  let t := analyse_word_code code
  let reachable := spt_closure.closure_spt (sptree.insert n () HOL.LN) t
  remove_word_code reachable code

end word_elim
