import CakeML.Compiler.Backend.WordLang

open Classical
noncomputable section
namespace word_depth
open HOL

/- HOL4:
  call_tree = Leaf | Unknown | Const num call_tree | Call num call_tree | Branch call_tree call_tree
-/
inductive call_tree where
  | Leaf | Unknown
  | Const : Nat → call_tree → call_tree
  | Call : Nat → call_tree → call_tree
  | Branch : call_tree → call_tree → call_tree
  deriving Inhabited
export call_tree (Leaf Unknown Const Call Branch)

/- HOL4: call_tree_CONS is the datatype representation constructor for call_tree -/
opaque call_tree_CONS : Unit ⊕ Unit ⊕ (Nat × call_tree) ⊕ (Nat × call_tree) ⊕
    (call_tree × call_tree) → call_tree

/- HOL4:
  call_tree_size Leaf = 0 ∧ call_tree_size Unknown = 0 ∧
  (∀a0 a1. call_tree_size (Const a0 a1) = 1 + (a0 + call_tree_size a1)) ∧
  (∀a0 a1. call_tree_size (Call a0 a1) = 1 + (a0 + call_tree_size a1)) ∧
  ∀a0 a1. call_tree_size (Branch a0 a1) = 1 + (call_tree_size a0 + call_tree_size a1)
-/
def call_tree_size : call_tree → Nat
  | .Leaf | .Unknown => 0
  | .Const n t | .Call n t => 1 + (n + call_tree_size t)
  | .Branch t u => 1 + (call_tree_size t + call_tree_size u)

/- HOL4:
  call_tree_CASE Leaf v v0 f f0 f1 = v ∧
  call_tree_CASE Unknown v v0 f f0 f1 = v0 ∧
  call_tree_CASE (Const a0 a1) v v0 f f0 f1 = f a0 a1 ∧
  call_tree_CASE (Call a0 a1) v v0 f f0 f1 = f0 a0 a1 ∧
  call_tree_CASE (Branch a0 a1) v v0 f f0 f1 = f1 a0 a1
-/
def call_tree_CASE {α : Type} (t : call_tree) (v v0 : α)
    (f f0 : Nat → call_tree → α) (f1 : call_tree → call_tree → α) : α :=
  match t with
  | .Leaf => v
  | .Unknown => v0
  | .Const n t => f n t
  | .Call n t => f0 n t
  | .Branch t u => f1 t u

/- HOL4:
  max_depth frame_sizes Leaf = SOME 0 /\
  max_depth frame_sizes Unknown = NONE /\
  max_depth frame_sizes (Const n t) = OPTION_MAP ((+) n) (max_depth frame_sizes t) /\
  max_depth frame_sizes (Branch t1 t2) = OPTION_MAP2 MAX (max_depth frame_sizes t1) (max_depth frame_sizes t2) /\
  max_depth frame_sizes (Call n t) = OPTION_MAP2 (+) (lookup n frame_sizes) (max_depth frame_sizes t)
-/
def max_depth (ss : spt Nat) : call_tree → Option Nat
  | .Leaf => some 0
  | .Unknown => none
  | .Const n t => OPTION_MAP (n + ·) (max_depth ss t)
  | .Branch t u => OPTION_MAP2 MAX (max_depth ss t) (max_depth ss u)
  | .Call n t => OPTION_MAP2 (· + ·) (sptree.lookup n ss) (max_depth ss t)

/- HOL4:
  mk_Branch t1 t2 =
    if t1 = t2 then t1 else if t1 = Leaf then t2 else if t2 = Leaf then t1 else
    if t1 = Unknown then t1 else if t2 = Unknown then t2 else Branch t1 t2
-/
def mk_Branch (t u : call_tree) : call_tree :=
  if t = u then t else if t = Leaf then u else if u = Leaf then t else
  if t = Unknown then t else if u = Unknown then u else Branch t u

namespace Aux
theorem size_mk_BN {α : Type} (l r : spt α) :
    sptree.size (sptree.mk_BN l r) = sptree.size l + sptree.size r := by
  cases l <;> cases r <;> simp [sptree.mk_BN, sptree.size]
theorem size_mk_BS {α : Type} (l : spt α) (a : α) (r : spt α) :
    sptree.size (sptree.mk_BS l a r) = sptree.size l + sptree.size r + 1 := by
  cases l <;> cases r <;> simp [sptree.mk_BS, sptree.size]

theorem size_delete_bounds {α : Type} (t : spt α) (k : Nat) :
    sptree.size (sptree.delete k t) ≤ sptree.size t ∧
    (∀ a, sptree.lookup k t = some a → sptree.size (sptree.delete k t) < sptree.size t) := by
  induction t generalizing k with
  | LN => simp [sptree.delete, sptree.lookup, sptree.size]
  | LS a =>
      by_cases h : k = 0 <;> simp [sptree.delete, sptree.lookup, sptree.size, h]
  | BN l r il ir =>
      by_cases h : k = 0
      · simp [sptree.delete, sptree.lookup, sptree.size, h]
      · by_cases e : EVEN k
        · simp only [sptree.delete, sptree.lookup, h, e, if_false, if_true, size_mk_BN, sptree.size]
          have ih := il ((k - 1) / 2)
          constructor
          · omega
          · intro a ha
            have := ih.2 a ha
            omega
        · simp only [sptree.delete, sptree.lookup, h, e, if_false, size_mk_BN, sptree.size]
          have ih := ir ((k - 1) / 2)
          constructor
          · omega
          · intro a ha
            have := ih.2 a ha
            omega
  | BS l a r il ir =>
      by_cases h : k = 0
      · simp [sptree.delete, sptree.lookup, sptree.size, h]
      · by_cases e : EVEN k
        · simp only [sptree.delete, sptree.lookup, h, e, if_false, if_true, size_mk_BS, sptree.size]
          have ih := il ((k - 1) / 2)
          constructor
          · omega
          · intro a ha
            have := ih.2 a ha
            omega
        · simp only [sptree.delete, sptree.lookup, h, e, if_false, size_mk_BS, sptree.size]
          have ih := ir ((k - 1) / 2)
          constructor
          · omega
          · intro a ha
            have := ih.2 a ha
            omega
end Aux

/- HOL4:
  (call_graph funs n ns total (Seq p1 p2) =
     mk_Branch (call_graph funs n ns total p1) (call_graph funs n ns total p2)) /\
  (call_graph funs n ns total (If _ _ _ p1 p2) =
     mk_Branch (call_graph funs n ns total p1) (call_graph funs n ns total p2)) /\
  (call_graph funs n ns total (Call ret dest args handler) =
     case dest of NONE => Unknown | SOME d =>
       if MEM d ns /\ ret = NONE then Leaf else case lookup d funs of
       | NONE => Unknown
       | SOME (a:num,body,md) => case ret of
         | NONE => (if LENGTH ns < total then
              mk_Branch (Call d Leaf) (call_graph funs d (d::ns) total body) else Leaf)
         | SOME (_,_,ret_prog,_,_) =>
           let new_funs = delete d funs in case handler of
             | NONE => Branch (Call n (Call d Leaf))
                   (mk_Branch (Call n (call_graph new_funs d [d] total body))
                              (call_graph funs n ns total ret_prog))
             | SOME (_,p,_,_) => Branch (Call n (Const 3 (Call d Leaf)))
                (mk_Branch (Call n (Const 3 (call_graph new_funs d [d] total body)))
                (mk_Branch (call_graph funs n ns total p) (call_graph funs n ns total ret_prog)))) /\
  (call_graph funs n ns total (MustTerminate p) = call_graph funs n ns total p) /\
  (call_graph funs n ns total (Alloc _ _) = Call n Leaf) /\
  (call_graph funs n ns total (Install _ _ _ _ _ _) = Unknown) /\
  (call_graph funs n ns total (Loop _ body _) = call_graph funs n ns total body) /\
  (call_graph funs n ns _ _ = Leaf)
-/
def call_graph {α : Type} (funs : spt (Nat × wordLang.prog × α))
    (n : Nat) (ns : List Nat) (total : Nat) (p : wordLang.prog) : call_tree :=
  match p with
  | .Seq p q | .If _ _ _ p q =>
      mk_Branch (call_graph funs n ns total p) (call_graph funs n ns total q)
  | .Call ret dest _ handler =>
      match dest with
      | none => Unknown
      | some d =>
          if d ∈ ns ∧ ret = none then Leaf else
          match hlookup : sptree.lookup d funs with
          | none => Unknown
          | some (_, body, _) =>
              match ret with
              | none => if ns.length < total then
                  mk_Branch (Call d Leaf) (call_graph funs d (d :: ns) total body) else Leaf
              | some (_, _, ret_prog, _, _) =>
                  let new_funs := sptree.delete d funs
                  match handler with
                  | none => Branch (Call n (Call d Leaf))
                      (mk_Branch (Call n (call_graph new_funs d [d] total body))
                        (call_graph funs n ns total ret_prog))
                  | some (_, q, _, _) => Branch (Call n (Const 3 (Call d Leaf)))
                      (mk_Branch (Call n (Const 3 (call_graph new_funs d [d] total body)))
                        (mk_Branch (call_graph funs n ns total q) (call_graph funs n ns total ret_prog)))
  | .MustTerminate p | .Loop _ p _ => call_graph funs n ns total p
  | .Alloc _ _ => Call n Leaf
  | .Install _ _ _ _ _ _ => Unknown
  | _ => Leaf
termination_by (sptree.size funs, total - ns.length, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; exact (Aux.size_delete_bounds _ _).2 _ hlookup)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

/- HOL4:
  full_call_graph n funs = case lookup n funs of NONE => Unknown |
    SOME (a,prog,md) => Branch (Call n Leaf) (call_graph funs n [n] (size funs) prog)
-/
def full_call_graph {α : Type} (n : Nat) (funs : spt (Nat × wordLang.prog × α)) : call_tree :=
  match sptree.lookup n funs with
  | none => Unknown
  | some (_, p, _) => Branch (Call n Leaf) (call_graph funs n [n] (sptree.size funs) p)

/- HOL4:
  max_depth_graphs ss [] all funs all_funs = SOME 0 /\
  max_depth_graphs ss (n::ns) all funs all_funs =
    case lookup n all_funs of NONE => NONE | SOME (a,body,md) =>
      OPTION_MAP2 MAX (lookup n ss)
       (OPTION_MAP2 MAX (max_depth ss (call_graph funs n all (size all_funs) body))
                        (max_depth_graphs ss ns all funs all_funs))
-/
def max_depth_graphs {α β γ : Type} (ss : spt Nat) : List Nat → List Nat →
    spt (Nat × wordLang.prog × α) →
    spt (β × wordLang.prog × γ) → Option Nat
  | [], _, _, _ => some 0
  | n :: ns, all, funs, all_funs =>
      match sptree.lookup n all_funs with
      | none => none
      | some (_, body, _) => OPTION_MAP2 MAX (sptree.lookup n ss)
          (OPTION_MAP2 MAX (max_depth ss (call_graph funs n all (sptree.size all_funs) body))
            (max_depth_graphs ss ns all funs all_funs))

end word_depth
