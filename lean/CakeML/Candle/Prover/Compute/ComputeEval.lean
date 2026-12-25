import CakeML.Candle.Prover.Compute.ComputeSyntax

noncomputable section
open Classical
namespace compute_eval
open HOL mlstring holSyntax compute_syntax ml_monadBase
open holKernel (failwith)

/- HOL4: Overload return[local] = “st_ex_return” -/
local instance : Monad holKernel.M where
  pure := st_ex_return
  bind := st_ex_bind

/- HOL4: Overload error[local] = “raise_Failure «error»”; -/
abbrev error : holKernel.M α := failwith (mlit "error")

/- HOL4: Overload timeout[local] = “raise_Failure «timeout»”; -/
abbrev timeout : holKernel.M α := failwith (mlit "timeout")

/- HOL4: Definition dest_num_def:
  dest_num tm =
    case tm of
      Const n t => if tm = _0 then SOME 0 else NONE
    | Comb (Const nm t) r =>
        (case dest_num r of
        | NONE => NONE
        | SOME n => if Const nm t = _BIT0_TM then SOME (2 * n)
                    else if Const nm t = _BIT1_TM then SOME (2 * n + 1)
                    else NONE)
    | _ => NONE -/
def dest_num : term → Option Nat
  | t@(.Const _ _) => if t = _0 then some 0 else none
  | .Comb (c@(.Const _ _)) r => do
    let n ← dest_num r
    if c = _BIT0_TM then some (2*n) else if c = _BIT1_TM then some (2*n+1) else none
  | _ => none

/- HOL4: Definition dest_numeral_def:
  dest_numeral tm =
    case tm of
      Comb (Const n t) r =>
        if Const n t = _NUMERAL_TM then
          case dest_num r of
          | NONE => failwith «dest_numeral»
          | SOME n => return n
        else
          failwith «dest_numeral»
    | _ => failwith «dest_numeral» -/
def dest_numeral : term → holKernel.M Nat
  | .Comb (c@(.Const _ _)) r =>
    if c = _NUMERAL_TM then
      match dest_num r with
      | some n => pure n
      | none => failwith (mlit "dest_numeral")
    else failwith (mlit "dest_numeral")
  | _ => failwith (mlit "dest_numeral")

/- HOL4: Definition dest_numeral_opt_def:
  dest_numeral_opt tm =
    case tm of
      Comb (Const n t) r =>
        if Const n t = _NUMERAL_TM then
          case dest_num r of
          | NONE => NONE
          | SOME n => SOME n
        else
          NONE
    | _ => NONE -/
def dest_numeral_opt : term → Option Nat
  | .Comb (c@(.Const _ _)) r => if c = _NUMERAL_TM then dest_num r else none
  | _ => none

/- HOL4: Definition dest_binary_def:
  dest_binary tm' tm =
    case tm of
      Comb (Comb (Const n t) l) r =>
        if tm' = Const n t then return (l, r)
        else failwith «dest_binary»
    | _ => failwith «dest_binary» -/
def dest_binary (t : term) : term → holKernel.M (term × term)
  | .Comb (.Comb (c@(.Const _ _)) l) r =>
    if t = c then pure (l,r) else failwith (mlit "dest_binary")
  | _ => failwith (mlit "dest_binary")

/- HOL4: Definition list_dest_comb_def:
  list_dest_comb sofar (Comb f x) = list_dest_comb (x::sofar) f ∧
  list_dest_comb sofar tm = tm::sofar -/
def list_dest_comb (acc : List term) : term → List term
  | .Comb f x => list_dest_comb (x::acc) f
  | t => t::acc

/- HOL4: Definition term_size_alt_def:
  term_size_alt (Comb s t) = term_size_alt s + term_size_alt t ∧
  term_size_alt (Abs s t) = term_size_alt s + term_size_alt t ∧
  term_size_alt _ = 1 -/
def term_size_alt : term → Nat
  | .Comb f x | .Abs f x => term_size_alt f + term_size_alt x
  | _ => 1

/- HOL4: Definition list_term_size_alt_def:
  list_term_size_alt [] = 0 ∧
  list_term_size_alt (x::xs) = term_size_alt x + list_term_size_alt xs -/
def list_term_size_alt : List term → Nat
  | [] => 0
  | x::xs => term_size_alt x + list_term_size_alt xs

/- HOL4: Definition mapOption_def:
  mapOption f [] = SOME [] ∧
  mapOption f (x::xs) =
    case f x of
    | NONE => NONE
    | SOME y =>
        case mapOption f xs of
        | NONE => NONE
        | SOME ys => SOME (y::ys) -/
def mapOption (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x::xs => do
    let y ← f x
    let ys ← mapOption f xs
    return y::ys

namespace Aux

-- An argument on the application spine either came from the accumulator
-- or is a strict subterm of the term being decomposed.
theorem spine_arg (tm : term) {acc : List term} {h : term} {args : List term}
    (eq : list_dest_comb acc tm = h :: args) {x : term} (mem : x ∈ args) :
    x ∈ acc ∨ sizeOf x < sizeOf tm := by
  induction tm generalizing acc with
  | Comb f y ih _ =>
    rw [list_dest_comb] at eq
    rcases ih eq with inAcc | smaller
    · rcases List.mem_cons.mp inAcc with rfl | old
      · right
        simp only [term.Comb.sizeOf_spec]
        omega
      · exact Or.inl old
    · right
      simp only [term.Comb.sizeOf_spec]
      omega
  | _ =>
    simp only [list_dest_comb, List.cons.injEq] at eq
    exact Or.inl (eq.2.symm ▸ mem)

theorem arg_lt {tm h x : term} {args : List term}
    (eq : list_dest_comb [] tm = h :: args) (mem : x ∈ args) :
    sizeOf x < sizeOf tm :=
  (spine_arg tm eq mem).resolve_left (List.not_mem_nil)

end Aux

/- HOL4: Definition dest_cexp_def:
  dest_cexp tm =
    case list_dest_comb [] tm of
    | [Var n ty] => if ty = Cexp then SOME (Var n) else NONE
    | Const n ty :: args =>
        (if Const n ty = _LET_TM then
           (case args of
            | [Abs (Var s ty) y; x] =>
                if ty = Cexp then
                  case dest_cexp x of
                  | NONE => NONE
                  | SOME p =>
                      case dest_cexp y of
                      | NONE => NONE
                      | SOME q => SOME (Let s p q)
                else NONE
            | _ => NONE)
         else let vs = MAP dest_cexp args in
           case vs of
           | [arg] =>
               if Const n ty = _CEXP_NUM_TM then
                 case dest_numeral_opt (HD args) of
                 | NONE => NONE
                 | SOME n => SOME (Num n)
               else if ty = Fun Cexp Cexp then
                 case arg of
                 | NONE => NONE
                 | SOME cv =>
                   if Const n ty = _CEXP_FST_TM then
                     SOME (Uop Fst cv)
                   else if Const n ty = _CEXP_SND_TM then
                     SOME (Uop Snd cv)
                   else if Const n ty = _CEXP_ISPAIR_TM then
                     SOME (Uop Ispair cv)
                   else
                    SOME (App n [cv])
               else
                 NONE
           | [SOME p; SOME q] =>
               if Const n ty = _CEXP_PAIR_TM then
                 SOME (Pair p q)
               else if Const n ty = _CEXP_ADD_TM then
                 SOME (Binop Add p q)
               else if Const n ty = _CEXP_SUB_TM then
                 SOME (Binop Sub p q)
               else if Const n ty = _CEXP_MUL_TM then
                 SOME (Binop Mul p q)
               else if Const n ty = _CEXP_DIV_TM then
                 SOME (Binop Div p q)
               else if Const n ty = _CEXP_MOD_TM then
                 SOME (Binop Mod p q)
               else if Const n ty = _CEXP_LESS_TM then
                 SOME (Binop Less p q)
               else if Const n ty = _CEXP_EQ_TM then
                 SOME (Binop Eq p q)
               else if ty = Fun Cexp (Fun Cexp Cexp) then
                 SOME (App n [p; q])
               else
                 NONE
           | [SOME p; SOME q; SOME r] =>
               if Const n ty = _CEXP_IF_TM then
                 SOME (If p q r)
               else if ty = Fun Cexp (Fun Cexp (Fun Cexp Cexp)) then
                 SOME (App n [p; q; r])
               else
                 NONE
           | args =>
               (case mapOption I args of
               | NONE => NONE
               | SOME cvs =>
                   if ty = app_type (LENGTH cvs) then
                     SOME (App n cvs)
                   else NONE))
    | _ => NONE -/
def dest_cexp (tm : term) : Option compute_exp := do
    match spine : list_dest_comb [] tm with
    | [.Var n t] => if t = Cexp then some (.Var n) else none
    | (c@(.Const n ty))::args =>
      if c = _LET_TM then
        match args with
        | [.Abs (.Var s t) y, x] =>
          if t = Cexp then return .Let s (← dest_cexp x) (← dest_cexp y)
          else none
        | _ => none
      else
        match args.attach.map (fun a => dest_cexp a.val) with
        | [arg] =>
          if c = _CEXP_NUM_TM then return .Num (← dest_numeral_opt (HD args))
          else if ty = Fun Cexp Cexp then
            let v ← arg
            if c = _CEXP_FST_TM then return .Uop .Fst v
            else if c = _CEXP_SND_TM then return .Uop .Snd v
            else if c = _CEXP_ISPAIR_TM then return .Uop .Ispair v
            else return .App n [v]
          else none
        | [some p, some q] =>
          if c = _CEXP_PAIR_TM then return .Pair p q
          else if c = _CEXP_ADD_TM then return .Binop .Add p q
          else if c = _CEXP_SUB_TM then return .Binop .Sub p q
          else if c = _CEXP_MUL_TM then return .Binop .Mul p q
          else if c = _CEXP_DIV_TM then return .Binop .Div p q
          else if c = _CEXP_MOD_TM then return .Binop .Mod p q
          else if c = _CEXP_LESS_TM then return .Binop .Less p q
          else if c = _CEXP_EQ_TM then return .Binop .Eq p q
          else if ty = Fun Cexp (Fun Cexp Cexp) then return .App n [p,q]
          else none
        | [some p, some q, some r] =>
          if c = _CEXP_IF_TM then return .If p q r
          else if ty = Fun Cexp (Fun Cexp (Fun Cexp Cexp)) then return .App n [p,q,r]
          else none
        | vs =>
          let cvs ← mapOption id vs
          if ty = app_type cvs.length then return .App n cvs else none
    | _ => none

termination_by sizeOf tm
decreasing_by
  · apply Aux.arg_lt spine
    simp
  · have lt := Aux.arg_lt spine (x := .Abs (.Var s t) y) (by simp)
    simp only [term.Abs.sizeOf_spec] at lt
    omega
  · rename_i a
    exact Aux.arg_lt spine a.property

/- HOL4: Definition do_arith_def:
  do_arith opn (Num m) (Num n) = return (Num (opn m n)) ∧
  do_arith opn (Num m) _ = return (Num (opn m 0)) ∧
  do_arith opn _ (Num n) = return (Num (opn 0 n)) ∧
  do_arith opn _ _ = return (Num 0) -/
def do_arith (opn : Nat → Nat → Nat) : compute_exp → compute_exp → M σ compute_exp ε
  | .Num m, .Num n => st_ex_return (.Num (opn m n))
  | .Num m, _ => st_ex_return (.Num (opn m 0))
  | _, .Num n => st_ex_return (.Num (opn 0 n))
  | _, _ => st_ex_return (.Num 0)

/- HOL4: Definition do_reln_def:
  do_reln opn (Num m) (Num n) = return (Num (if opn m n then SUC 0 else 0)) ∧
  do_reln opn _ _ = return (Num 0) -/
def do_reln (opn : Nat → Nat → Prop) : compute_exp → compute_exp → M σ compute_exp ε
  | .Num m, .Num n => st_ex_return (.Num (if opn m n then 1 else 0))
  | _, _ => st_ex_return (.Num 0)

/- HOL4: Definition do_eq_def:
  do_eq p q = return (Num (if p = q then SUC 0 else 0)) -/
def do_eq (p q : α) : M σ compute_exp ε := st_ex_return (.Num (if p = q then 1 else 0))

/- HOL4: Definition do_binop_def:
  do_binop Add p q = do_arith $+ p q ∧
  do_binop Sub p q = do_arith $- p q ∧
  do_binop Mul p q = do_arith $* p q ∧
  do_binop Div p q = do_arith $SAFEDIV p q ∧
  do_binop Mod p q = do_arith $SAFEMOD p q ∧
  do_binop Less p q = do_reln $< p q ∧
  do_binop Eq p q = do_eq p q -/
def do_binop : binop → compute_exp → compute_exp → M σ compute_exp ε
  | .Add => do_arith (· + ·)
  | .Sub => do_arith (· - ·)
  | .Mul => do_arith (· * ·)
  | .Div => do_arith SAFEDIV
  | .Mod => do_arith SAFEMOD
  | .Less => do_reln (· < ·)
  | .Eq => do_eq

/- HOL4: Definition do_fst_def:
  do_fst (Pair p q) = return p ∧
  do_fst _ = return (Num 0) -/
def do_fst : compute_exp → M σ compute_exp ε
  | .Pair p _ => st_ex_return p
  | _ => st_ex_return (.Num 0)

/- HOL4: Definition do_snd_def:
  do_snd (Pair p q) = return q ∧
  do_snd _ = return (Num 0) -/
def do_snd : compute_exp → M σ compute_exp ε
  | .Pair _ q => st_ex_return q
  | _ => st_ex_return (.Num 0)

/- HOL4: Definition do_ispair_def:
  do_ispair (Pair p q) = return (Num 1) ∧
  do_ispair _ = return (Num 0) -/
def do_ispair : compute_exp → M σ compute_exp ε
  | .Pair _ _ => st_ex_return (.Num 1)
  | _ => st_ex_return (.Num 0)

/- HOL4: Definition do_uop_def:
  do_uop Fst p = do_fst p ∧
  do_uop Snd p = do_snd p ∧
  do_uop Ispair p = do_ispair p -/
def do_uop : uop → compute_exp → M σ compute_exp ε
  | .Fst => do_fst
  | .Snd => do_snd
  | .Ispair => do_ispair

/- HOL4: Definition map_def:
  map f [] = return [] ∧
  map f (x::xs) =
    do y <- f x;
       ys <- map f xs;
       return (y::ys)
    od -/
def map (f : α → M σ β ε) : List α → M σ (List β) ε
  | [] => st_ex_return []
  | x::xs => st_ex_bind (f x) fun y => st_ex_bind (map f xs) fun ys => st_ex_return (y::ys)

/- HOL4: Definition check_def:
  check P = if P then return () else error -/
def check (p : Prop) : holKernel.M Unit := if p then pure () else error

/- HOL4: Definition option_def:
  option f x = case f x of SOME r => return r | _ => error -/
def option (f : α → Option β) (x : α) : holKernel.M β :=
  match f x with
  | some y => pure y
  | none => error

/- HOL4: Definition subst_def:
  subst env (Var n) =
    (case ALOOKUP env n of
     | NONE => Var n
     | SOME cv => cv) ∧
  subst env (Num n) = Num n ∧
  subst env (Pair p q) = Pair (subst env p) (subst env q) ∧
  subst env (Uop uop p) = Uop uop (subst env p) ∧
  subst env (Binop bop p q) = Binop bop (subst env p) (subst env q) ∧
  subst env (App f cs) = App f (MAP (subst env) cs) ∧
  subst env (If p q r) = If (subst env p) (subst env q) (subst env r) ∧
  subst env (Let s x y) = Let s (subst env x)
                                (subst (FILTER (λ(n,x). n ≠ s) env) y) -/
def subst (env : List (mlstring × compute_exp)) : compute_exp → compute_exp
  | .Var n => (ALOOKUP env n).getD (.Var n)
  | .Num n => .Num n
  | .Pair p q => .Pair (subst env p) (subst env q)
  | .Uop u p => .Uop u (subst env p)
  | .Binop b p q => .Binop b (subst env p) (subst env q)
  | .App f cs => .App f (cs.map (subst env))
  | .If p q r => .If (subst env p) (subst env q) (subst env r)
  | .Let s x y => .Let s (subst env x) (subst (FILTER (fun p => p.1 ≠ s) env) y)

/- HOL4: eqs:(mlstring # mlstring list # compute_exp) list -/
abbrev Equations := List (mlstring × List mlstring × compute_exp)
set_option maxHeartbeats 1000000

mutual
/- HOL4: Definition compute_eval_def:
  compute_eval ck ceqs (Var s) = error ∧
  compute_eval ck ceqs (Num n) = return (Num n) ∧
  compute_eval ck ceqs (Pair p q) =
    do
      x <- compute_eval ck ceqs p;
      y <- compute_eval ck ceqs q;
      return (Pair x y)
    od ∧
  compute_eval ck ceqs (Uop uop p) =
    do x <- compute_eval ck ceqs p;
       do_uop uop x
    od ∧
  compute_eval ck ceqs (Binop bop p q) =
    do
      x <- compute_eval ck ceqs p;
      y <- compute_eval ck ceqs q;
      do_binop bop x y
    od ∧
  compute_eval ck ceqs (App f cs) =
    (if ck = 0 then timeout else
      do
        (args,exp) <- option (ALOOKUP ceqs) f;
        check (LENGTH args = LENGTH cs);
        cs <- compute_eval_list ck ceqs cs;
        compute_eval (ck - 1) ceqs (subst (ZIP (args,cs)) exp)
      od) ∧
  compute_eval ck ceqs (If p q r) =
    do
      x <- compute_eval ck ceqs p;
      case x of
      | Num 0 => compute_eval ck ceqs r
      | Num _ => compute_eval ck ceqs q
      | Pair _ _ => compute_eval ck ceqs r
      | _ => error
    od ∧
  compute_eval ck ceqs (Let s p q) =
    (if ck = 0 then timeout else
      do
        x <- compute_eval ck ceqs p;
        compute_eval (ck - 1) ceqs (subst [s,x] q)
      od) ∧ -/
def compute_eval (ck : Nat) (eqs : Equations) : compute_exp → holKernel.M compute_exp
  | .Var _ => error
  | .Num k => pure (.Num k)
  | .Pair p q => do
    let x ← compute_eval ck eqs p
    let y ← compute_eval ck eqs q
    return .Pair x y
  | .Uop u p => do do_uop u (← compute_eval ck eqs p)
  | .Binop b p q => do
    let x ← compute_eval ck eqs p
    let y ← compute_eval ck eqs q
    do_binop b x y
  | .App f cs => do
    if ck = 0 then timeout else
    let (args,body) ← option (ALOOKUP eqs) f
    check (args.length = cs.length)
    let vs ← compute_eval_list ck eqs cs
    compute_eval (ck-1) eqs (subst (ZIP (args,vs)) body)
  | .If p q r => do
    match ← compute_eval ck eqs p with
    | .Num 0 | .Pair _ _ => compute_eval ck eqs r
    | .Num _ => compute_eval ck eqs q
    | _ => error
  | .Let s p q => do
    if ck = 0 then timeout else
    let x ← compute_eval ck eqs p
    compute_eval (ck-1) eqs (subst [(s,x)] q)
termination_by e => (ck, sizeOf e)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; simp <;> omega

/- HOL4: compute_eval_list ck ceqs [] = return [] ∧
  compute_eval_list ck ceqs (c::cs) =
    do
      x <- compute_eval ck ceqs c;
      xs <- compute_eval_list ck ceqs cs;
      return (x::xs)
    od -/
def compute_eval_list (ck : Nat) (eqs : Equations) : List compute_exp → holKernel.M (List compute_exp)
  | [] => pure []
  | c::cs => do
    let x ← compute_eval ck eqs c
    let xs ← compute_eval_list ck eqs cs
    return x::xs
termination_by es => (ck, sizeOf es)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; simp <;> omega
end

/- HOL4 deletes compute_eval_ind_def after deriving compute_eval_ind_ind.
   The saved induction principle gives no equations for either helper. -/
opaque compute_eval_ind {α : Type} :
    Nat → List (mlstring × List α × compute_exp) → compute_exp → holKernel.M compute_exp :=
  fun _ _ _ => error

opaque compute_eval_ind_list {α : Type} :
    Nat → List (mlstring × List α × compute_exp) → List compute_exp → holKernel.M (List compute_exp) :=
  fun _ _ _ => error

/- HOL4: ∀sofar tm. list_dest_comb sofar tm ≠ [] -/
theorem list_dest_comb_not_nil :
    ∀ sofar tm, list_dest_comb sofar tm ≠ [] := by
  intro sofar tm
  induction tm generalizing sofar <;> simp_all [list_dest_comb]

/- HOL4: ∀sofar tm h t.
    list_dest_comb sofar tm = h::t ⇒
      ∃xs. t = xs ++ sofar ∧
           FOLDL Comb h xs = tm -/
theorem list_dest_comb_folds_back :
    ∀ sofar tm h t,
      list_dest_comb sofar tm = h :: t →
        ∃ xs, t = xs ++ sofar ∧
             FOLDL Comb h xs = tm := by
  intro sofar tm
  induction tm generalizing sofar with
  | Comb f x ih _ =>
    intro h t he
    obtain ⟨xs, ht, hf⟩ := ih (x::sofar) h t he
    refine ⟨xs ++ [x], ?_, ?_⟩
    · simpa [List.append_assoc] using ht
    · simp [FOLDL,List.foldl_append,hf]
  | Var n ty => intros h t he; cases he; exact ⟨[],rfl,rfl⟩
  | Const n ty => intros h t he; cases he; exact ⟨[],rfl,rfl⟩
  | Abs v b _ _ => intros h t he; cases he; exact ⟨[],rfl,rfl⟩

/- HOL4: ∀sofar tm res.
    list_dest_comb sofar tm = res ⇒
      list_term_size_alt res = list_term_size_alt sofar + term_size_alt tm -/
theorem list_dest_comb_term_size :
    ∀ sofar tm res,
      list_dest_comb sofar tm = res →
        list_term_size_alt res = list_term_size_alt sofar + term_size_alt tm := by
  intro sofar tm
  induction tm generalizing sofar with
  | Comb f x ih _ =>
    intro res he
    have h := ih (x::sofar) res he
    simp only [list_term_size_alt,term_size_alt] at h ⊢
    omega
  | Var n t => intros res he; cases he; simp [list_dest_comb,list_term_size_alt,Nat.add_comm]
  | Const n t => intros res he; cases he; simp [list_dest_comb,list_term_size_alt,Nat.add_comm]
  | Abs v b _ _ => intros res he; cases he; simp [list_dest_comb,list_term_size_alt,Nat.add_comm]

/- HOL4: MEM x xs ⇒ term_size_alt x ≤ list_term_size_alt xs -/
theorem list_term_size_MEM (x : term) (xs : List term) :
    MEM x xs → term_size_alt x ≤ list_term_size_alt xs := by
  induction xs with
  | nil => simp [MEM]
  | cons y ys ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | h
    · simp [list_term_size_alt]
    · have := ih h; simp only [list_term_size_alt]; omega

/- HOL4: ∀xs ys f g.
    xs = ys ∧
    (∀x. MEM x xs ⇒ f x = g x) ⇒
      mapOption f xs = mapOption g ys -/
theorem mapOption_CONG {α β : Type} :
    ∀ xs ys (f g : α → Option β),
      xs = ys ∧
      (∀ x, MEM x xs → f x = g x) →
        mapOption f xs = mapOption g ys := by
  rintro xs ys f g ⟨rfl,h⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mapOption,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/- HOL4: ∀xs ys. mapOption f xs = SOME ys ⇒ LENGTH xs = LENGTH ys -/
theorem mapOption_LENGTH {α β : Type} (f : α → Option β) :
    ∀ xs ys, mapOption f xs = some ys → LENGTH xs = LENGTH ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases h; rfl
  | cons x xs ih =>
    intro ys h
    cases hx : f x <;> simp [mapOption,hx] at h
    rename_i y
    cases ht : mapOption f xs <;> simp [ht] at h
    obtain rfl := h
    simp [LENGTH,ih _ ht]

/- HOL4: ∀xs ys f g.
    xs = ys ∧
    (∀x. MEM x xs ⇒ f x = g x) ⇒
      map f xs = map g ys -/
theorem map_CONG {α β σ ε : Type} :
    ∀ xs ys (f g : α → M σ β ε),
      xs = ys ∧
      (∀ x, MEM x xs → f x = g x) →
        map f xs = map g ys := by
  rintro xs ys f g ⟨rfl,h⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [map,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/- HOL4: ∀xs f ys s s'.
    map f xs s = (M_success ys, s') ⇒
      LENGTH xs = LENGTH ys -/
theorem map_LENGTH {α β σ ε : Type} :
    ∀ xs (f : α → M σ β ε) ys s s',
      map f xs s = (M_success ys, s') →
        LENGTH xs = LENGTH ys := by
  intro xs f
  induction xs with
  | nil => intro ys s s' h; cases h; rfl
  | cons x xs ih =>
    intro ys s s' h
    cases hx : f x s with
    | mk r t =>
      cases r <;> simp only [map,st_ex_bind,hx] at h
      case M_failure e => cases h
      case M_success y =>
        cases ht : map f xs t with
        | mk r u =>
          cases r <;> simp only [ht,st_ex_return] at h
          case M_failure e => cases h
          case M_success zs =>
            cases h
            simp [LENGTH,ih _ _ _ ht]

/- HOL4: ∀xs f ys s s'.
    map f xs s = (M_success ys, s') ⇒
      LENGTH xs = LENGTH ys ∧
      ∀n. n < LENGTH xs ⇒ ∃r r'. f (EL n xs) r = (M_success (EL n ys), r') -/
theorem map_thm {α β σ ε : Type} [Nonempty α] [Nonempty β] :
    ∀ xs (f : α → M σ β ε) ys s s',
      map f xs s = (M_success ys, s') →
        LENGTH xs = LENGTH ys ∧
        ∀ n, n < LENGTH xs → ∃ r r', f (EL n xs) r = (M_success (EL n ys), r') := by
  intro xs f
  induction xs with
  | nil => intro ys s s' h; cases h; simp [LENGTH]
  | cons x xs ih =>
    intro ys s s' h
    cases hx : f x s with
    | mk r t =>
      cases r <;> simp only [map,st_ex_bind,hx] at h
      case M_failure e => cases h
      case M_success y =>
        cases ht : map f xs t with
        | mk r u =>
          cases r <;> simp only [ht,st_ex_return] at h
          case M_failure e => cases h
          case M_success zs =>
            cases h
            obtain ⟨hl,hi⟩ := ih _ _ _ ht
            refine ⟨by simp [LENGTH,hl], ?_⟩
            intro n hn
            cases n with
            | zero => exact ⟨s,t,hx⟩
            | succ n =>
              exact hi n (by simpa [LENGTH] using hn)

/- HOL4: subst [] x = x -/
theorem subst_empty (x : compute_exp) :
    subst [] x = x := by
  suffices h : ∀ env, env = [] → subst env x = x from h [] rfl
  intro env
  fun_induction subst env x <;> intro he <;> simp_all [ALOOKUP,FILTER]
  case case6 env f cs ih =>
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs hc =>
      simp only [List.map_cons,ih c List.mem_cons_self]
      rw [hc (fun y hy => ih y (List.mem_cons_of_mem c hy))]

end compute_eval
