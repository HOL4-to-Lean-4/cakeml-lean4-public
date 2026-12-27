import CakeML.Compiler.Backend.Semantics.DataSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_monad
open HOL
open ast (thunk_mode)
open backend_common (metadata)
open bvlSem (ref)
open closLang (op)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick op_requires_names prog)
open dataSem (add_space call_env cut_env cut_state_opt dec_clock dest_thunk dest_thunk_ret do_app find_code flush_state get_var get_vars install_sfs isBool jump_exc pop_env push_env set_var set_vars stack state v)
open semanticPrimitives (Rabort Rerr Rraise Rtimeout_error Rtype_error Rval abort error_result result)
open sptree (lookup)

/- HOL4: ∀s. skip s = (NONE,s) -/
def skip {γ ffi : Type} (s : state γ ffi) : Option (result (List v) v) × state γ ffi := (none, s)

/- HOL4: ∀s. fail s = (SOME (Rerr (Rabort Rtype_error)),s) -/
def fail {γ ffi : Type} (s : state γ ffi) : Option (result (List v) v) × state γ ffi :=
  (some (Rerr (Rabort Rtype_error)), s)

/- HOL4: ∀s. timeout s = (SOME (Rerr (Rabort Rtimeout_error)),s) -/
def timeout {γ ffi : Type} (s : state γ ffi) : Option (result (List v) v) × state γ ffi :=
  (some (Rerr (Rabort Rtimeout_error)), s)

/- HOL4: ∀f g s. bind f g s = case f s of (NONE,s1) => g s1 | (SOME res,s1) => (SOME res,s1) -/
def bind {γ ffi : Type} (f : state γ ffi → Option (result (List v) v) × state γ ffi) (g : state γ ffi → Option (result (List v) v) × state γ ffi) (s : state γ ffi) : Option (result (List v) v) × state γ ffi :=
  match f s with
  | (v, s1) =>
    match v with
    | none => g s1
    | some res => (some res, s1)

/- HOL4: ∀n f g s.
    if_var n f g s =
    case lookup n s.locals of NONE => fail s | SOME v => if isBool T v then f s else if isBool F v then g s else fail s -/
def if_var {γ ffi : Type} (n : Nat) (f : state γ ffi → Option (result (List v) v) × state γ ffi) (g : state γ ffi → Option (result (List v) v) × state γ ffi) (s : state γ ffi) : Option (result (List v) v) × state γ ffi :=
  match lookup n (state.locals s) with
  | none => fail s
  | some v => if isBool True v then f s else if isBool False v then g s else fail s

/- HOL4: ∀ns s. return ns s = case get_vars ns s.locals of NONE => fail s | SOME xs => (SOME (Rval xs),flush_state F s) -/
def «return» {α β : Type} (ns : List Nat) (s : state α β) : Option (result (List v) v) × state α β :=
  match get_vars ns (state.locals s) with
  | none => fail s
  | some xs => (some (Rval xs), flush_state False s)



/- HOL4: ∀k names s.
    makespace k names s =
    case cut_env names s.locals of NONE => fail s | SOME env => (NONE,add_space (s with locals := env) k) -/
def makespace {α β : Type} (k : Nat) (names : spt Unit) (s : state α β) : Option (result (List v) v) × state α β :=
  match cut_env names (state.locals s) with
  | none => fail s
  | some env => (none, add_space { s with locals := env } k)

/- HOL4: ∀dest op args names_opt s.
    (dest :≡ (op,args,names_opt)) s =
    if op_requires_names op ⇔ IS_NONE names_opt then fail s
    else
      case get_vars args s.locals of
        NONE => fail s
      | SOME xs =>
        case cut_state_opt names_opt s of
          NONE => fail s
        | SOME v =>
          case do_app op xs v of
            Rval (v3,v4) => (NONE,set_var dest v3 (install_sfs op v4))
          | Rerr e => (SOME (Rerr e),flush_state T (install_sfs op v)) -/
def assign {α β : Type} : Nat → closLang.op × List Nat × Option (spt Unit) → state α β → Option (result (List v) v) × state α β
  | dest, (op, args, names_opt), s =>
    if op_requires_names op = IS_NONE names_opt then fail s
    else
      match get_vars args (state.locals s) with
      | none => fail s
      | some xs =>
        match cut_state_opt names_opt s with
        | none => fail s
        | some v =>
          match do_app op xs v with
          | .Rval v1 =>
            (match v1 with
            | (v3, v4) => (none, set_var dest v3 (install_sfs op v4)))
          | .Rerr e => (some (Rerr e), flush_state True (install_sfs op v))


/- HOL4: ∀dest src s. move dest src s = case lookup src s.locals of NONE => fail s | SOME v => (NONE,set_var dest v s) -/
def move {α β : Type} (dest : Nat) (src : Nat) (s : state α β) : Option (result (List v) v) × state α β :=
  match lookup src (state.locals s) with
  | none => fail s
  | some v => (none, set_var dest v s)

/- HOL4: ∀s. tick s = if s.clock = 0 then timeout (flush_state T s) else (NONE,dec_clock s) -/
def tick {α β : Type} (s : state α β) : Option (result (List v) v) × state α β :=
  if state.clock s = 0 then timeout (flush_state True s) else (none, dec_clock s)

/- HOL4: ∀n s.
    raise n s =
    case get_var n s.locals of
      NONE => fail s
    | SOME x => case jump_exc s of NONE => fail s | SOME v => (SOME (Rerr (Rraise x)),v) -/
def raise {α β : Type} (n : Nat) (s : state α β) : Option (result (List v) v) × state α β :=
  match get_var n (state.locals s) with
  | none => fail s
  | some x =>
    match jump_exc s with
    | none => fail s
    | some v => (some (Rerr (Rraise x)), v)


/- HOL4: ∀res s. data_safe (res,s) ⇔ s.safe_for_space -/
def data_safe {γ ffi : Type} : Option (result (List v) v) × state γ ffi → Prop
  | (res, s) => state.safe_for_space s

end data_monad

namespace data_monad
open HOL
open ast (thunk_mode)
open backend_common (metadata)
open bvlSem (ref)
open closLang (op)
open dataLang (Assign Call Force If MakeSpace Move Raise Return Skip Tick op_requires_names prog)
open dataSem (add_space call_env cut_env cut_state_opt dec_clock dest_thunk dest_thunk_ret do_app evaluate find_code flush_state get_var get_vars install_sfs isBool jump_exc pop_env push_env set_var set_vars stack state v)
open semanticPrimitives (Rabort Rerr Rraise Rtimeout_error Rtype_error Rval abort error_result result)
open sptree (lookup)







/- HOL4: ∀dest args s.
    tailcall dest args s =
    case get_vars args s.locals of
      NONE => fail s
    | SOME vs =>
      case find_code dest vs s.code s.stack_frame_sizes of
        NONE => fail s
      | SOME (args,prog,ss) =>
        if s.clock = 0 then timeout (flush_state T s)
        else (let (res,s) = evaluate (prog,call_env args ss (dec_clock s)) in if res = NONE then fail s else (res,s)) -/
def tailcall {γ ffi : Type} (dest : Option Nat) (args : List Nat) (s : state γ ffi) : Option (result (List v) v) × state γ ffi :=
  match get_vars args (state.locals s) with
  | none => fail s
  | some vs =>
    match find_code dest vs (state.code s) (state.stack_frame_sizes s) with
    | none => fail s
    | some v =>
      match v with
      | (args, v2) =>
        match v2 with
        | (prog, ss) =>
          if state.clock s = 0 then timeout (flush_state True s)
          else
            let (res, s) := evaluate (prog, call_env args ss (dec_clock s));
            if res = none then fail s else (res, s)

/- HOL4: ∀ns names dest args handler s.
    call (ns,names) dest args handler s =
    case get_vars args s.locals of
      NONE => fail s
    | SOME xs =>
      case find_code dest xs s.code s.stack_frame_sizes of
        NONE => fail s
      | SOME (args1,prog,ss) =>
        if ¬ALL_DISTINCT ns then fail s
        else
          case cut_env names s.locals of
            NONE => fail s
          | SOME env =>
            (let
               s1 = call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s))
             in
               if s.clock = 0 then timeout (s1 with <|stack := []; locals := LN|>)
               else
                 case evaluate (prog,call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s))) of
                   (NONE,s2) => (SOME (Rerr (Rabort Rtype_error)),s2)
                 | (SOME (Rval xs),s2) =>
                   if LENGTH xs = LENGTH ns then
                     case pop_env s2 of NONE => fail s2 | SOME s1 => (NONE,set_vars ns xs s1)
                   else fail s2
                 | (SOME (Rerr (Rraise x)),s2) =>
                   (case handler of NONE => (SOME (Rerr (Rraise x)),s2) | SOME (n,h) => evaluate (h,set_var n x s2))
                 | (SOME (Rerr (Rabort v14)),s2) => (SOME (Rerr (Rabort v14)),s2)) -/
def call {α β : Type} : List Nat × spt Unit → Option Nat → List Nat → Option (Nat × prog) → state α β → Option (result (List v) v) × state α β
  | (ns, names), dest, args, handler, s =>
    match get_vars args (state.locals s) with
    | none => fail s
    | some xs =>
      match find_code dest xs (state.code s) (state.stack_frame_sizes s) with
      | none => fail s
      | some v1 =>
        match v1 with
        | (args1, v4) =>
          match v4 with
          | (prog, ss) =>
            if ¬ALL_DISTINCT ns then fail s
            else
              match cut_env names (state.locals s) with
              | none => fail s
              | some env =>
                let s1 := call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s));
                if state.clock s = 0 then timeout { s1 with locals := LN, stack := [] }
                else
                  match evaluate (prog, call_env args1 ss (push_env env (IS_SOME handler) (dec_clock s))) with
                  | (v3, s2) =>
                    match v3 with
                    | none => (some (Rerr (Rabort Rtype_error)), s2)
                    | some v6 =>
                      match v6 with
                      | .Rval xs =>
                        (if LENGTH xs = LENGTH ns then
                          match pop_env s2 with
                          | none => fail s2
                          | some s1 => (none, set_vars ns xs s1)
                        else fail s2)
                      | .Rerr v10 =>
                        match v10 with
                        | .Rraise x =>
                          (match handler with
                          | none => (some (Rerr (Rraise x)), s2)
                          | some v =>
                            match v with
                            | (n, h) => evaluate (h, set_var n x s2))
                        | .Rabort v14 => (some (Rerr (Rabort v14)), s2)



/- HOL4: ∀ret loc src s.
    force ret loc src s =
    case get_var src s.locals of
      NONE => fail s
    | SOME thunk_v =>
      case dest_thunk thunk_v s.refs of
        BadRef => fail s
      | NotThunk => fail s
      | IsThunk Evaluated v =>
        (case ret of
           NONE => (SOME (Rval [v]),flush_state F s)
         | SOME (dest,names) =>
           case cut_env names s.locals of NONE => fail s | SOME env => (NONE,set_var dest v (s with locals := env)))
      | IsThunk NotEvaluated v =>
        case find_code (SOME loc) [thunk_v; v] s.code s.stack_frame_sizes of
          NONE => fail s
        | SOME (args1,prog,ss) =>
          case ret of
            NONE =>
              if s.clock = 0 then timeout (s with <|stack := []; locals := LN|>)
              else
                (case evaluate (prog,call_env args1 ss (dec_clock s)) of
                   (NONE,s) => fail s
                 | (SOME res,s) => (SOME res,s))
          | SOME (dest,names) =>
            case cut_env names s.locals of
              NONE => fail s
            | SOME env =>
              (let
                 s1 = call_env args1 ss (push_env env F (dec_clock s))
               in
                 if s.clock = 0 then timeout (s1 with <|stack := []; locals := LN|>)
                 else
                   case evaluate (prog,s1) of
                     (NONE,s2) => fail s2
                   | (SOME (Rval xs),s2) =>
                     if LENGTH xs = 1 then
                       case pop_env s2 of NONE => fail s2 | SOME s1 => (NONE,set_var dest (HD xs) s1)
                     else fail s2
                   | (SOME (Rerr v9),s2) => (SOME (Rerr v9),s2)) -/
def force {α β : Type} (ret : Option (Nat × spt Unit)) (loc : Nat) (src : Nat) (s : state α β) : Option (result (List v) v) × state α β :=
  match get_var src (state.locals s) with
  | none => fail s
  | some thunk_v =>
    match dest_thunk thunk_v (state.refs s) with
    | .IsThunk v4 v =>
      (match v4 with
      | .Evaluated =>
        (match ret with
        | none => (some (Rval [v]), flush_state False s)
        | some v1 =>
          match v1 with
          | (dest, names) =>
            match cut_env names (state.locals s) with
            | none => fail s
            | some env => (none, set_var dest v { s with locals := env }))
      | .NotEvaluated =>
        match find_code (some loc) [thunk_v, v] (state.code s) (state.stack_frame_sizes s) with
        | none => fail s
        | some v3 =>
          match v3 with
          | (args1, v6) =>
            match v6 with
            | (prog, ss) =>
              match ret with
              | none =>
                (if state.clock s = 0 then timeout { s with locals := LN, stack := [] }
                else
                  match evaluate (prog, call_env args1 ss (dec_clock s)) with
                  | (v, s) =>
                    match v with
                    | none => fail s
                    | some res => (some res, s))
              | some v1 =>
                match v1 with
                | (dest, names) =>
                  match cut_env names (state.locals s) with
                  | none => fail s
                  | some env =>
                    let s1 := call_env args1 ss (push_env env False (dec_clock s));
                    if state.clock s = 0 then timeout { s1 with locals := LN, stack := [] }
                    else
                      match evaluate (prog, s1) with
                      | (v2, s2) =>
                        match v2 with
                        | none => fail s2
                        | some v5 =>
                          match v5 with
                          | .Rval xs =>
                            (if LENGTH xs = 1 then
                              match pop_env s2 with
                              | none => fail s2
                              | some s1 => (none, set_var dest (HD xs) s1)
                            else fail s2)
                          | .Rerr v9 => (some (Rerr v9), s2))
    | _ => fail s




/- HOL4: to_shallow Skip = skip ∧ to_shallow Tick = tick ∧ (∀src dest. to_shallow (Move dest src) = move dest src) ∧
  (∀n. to_shallow (Raise n) = raise n) ∧ (∀names k. to_shallow (MakeSpace k names) = makespace k names) ∧
  (∀vars op n cutset. to_shallow (Assign n op vars cutset) = n :≡ (op,vars,cutset)) ∧
  (∀p2 p1. to_shallow (Seq p1 p2) = bind (to_shallow p1) (to_shallow p2)) ∧ (∀n. to_shallow (Return n) = return n) ∧
  (∀src ret loc. to_shallow (Force ret loc src) = force ret loc src) ∧
  (∀dest args. to_shallow (Call NONE dest args NONE) = tailcall dest args) ∧
  (∀x dest args. to_shallow (Call NONE dest args (SOME x)) = fail) ∧
  (∀ret handler dest args. to_shallow (Call (SOME ret) dest args handler) = call ret dest args handler) ∧
  ∀p2 p1 n. to_shallow (If n p1 p2) = if_var n (to_shallow p1) (to_shallow p2) -/
def to_shallow {α β : Type} : prog → state α β → Option (result (List v) v) × state α β
  | Skip => skip
  | Tick => tick
  | Move dest src => move dest src
  | Raise n => raise n
  | MakeSpace k names => makespace k names
  | Assign n op vars cutset => assign n (op, vars, cutset)
  | dataLang.Seq p1 p2 => bind (to_shallow p1) (to_shallow p2)
  | Return n => «return» n
  | Force ret loc src => force ret loc src
  | Call none dest args none => tailcall dest args
  | Call none dest args (some x) => fail
  | Call (some ret) dest args handler => call ret dest args handler
  | If n p1 p2 => if_var n (to_shallow p1) (to_shallow p2)


end data_monad

namespace data_monad
open HOL
open dataLang (prog)
open dataSem (evaluate pop_env set_var state v)
open semanticPrimitives (Rerr error_result result)

/- HOL4: OPTION_MAP2 $+ x (SOME 0) = x -/
theorem OPTION_MAP2_ADD_SOME_0 (x : Option Nat) : OPTION_MAP2 HAdd.hAdd x (some 0) = x := by
  cases x <;> rfl

/- HOL4: ∀ast s. evaluate (ast,s) = to_shallow ast s -/
theorem to_shallow_thm {γ ffi : Type} (ast : prog) (s : state γ ffi) : evaluate (ast, s) = to_shallow ast s := by
  induction ast using to_shallow.induct generalizing s <;>
    simp only [dataSem.evaluateEqs, to_shallow, skip, tick, move, raise, makespace,
      «return», assign, bind, force, call, tailcall, if_var, dataSem.get_var, fail, timeout, *]
  all_goals
    repeat' first
      | rfl
      | contradiction
      | split <;> try simp only [*, reduceCtorEq, if_true, if_false]

/- HOL4: ∀p f. data_safe p ∧ (∀x. (SND ∘ f) x = SND x) ⇒ data_safe (f p) -/
theorem data_safe_res {α β : Type} (p : Option (result (List v) v) × state α β) (f : Option (result (List v) v) × state α β → Option (result (List v) v) × state α β) :
    (data_safe p ∧ ∀ (x : Option (result (List v) v) × state α β), (Prod.snd ∘ f) x = Prod.snd x) → data_safe (f p) := by
  rintro ⟨hp, hf⟩
  change (f p).2.safe_for_space
  rw [show (f p).2 = p.2 from hf p]
  exact hp

/- HOL4: ∀f g s. data_safe (f s) ∧ data_safe (g (SND (f s))) ⇒ data_safe (bind f g s) -/
theorem data_safe_bind {α β : Type} (f : state α β → Option (result (List v) v) × state α β) (g : state α β → Option (result (List v) v) × state α β) (s : state α β) :
    data_safe (f s) ∧ data_safe (g (Prod.snd (f s))) → data_safe (bind f g s) := by
  unfold bind
  rcases f s with ⟨_ | r, t⟩
  · exact And.right
  · exact And.left

/- HOL4: ∀s dest src. s.safe_for_space ⇒ data_safe (move dest src s) -/
theorem data_safe_move {α β : Type} (s : state α β) (dest : Nat) (src : Nat) :
    state.safe_for_space s → data_safe (move dest src s) := by
  intro h
  unfold move
  split <;> exact h

/- HOL4: ∀s v x. s.safe_for_space ⇒ (set_var v x s).safe_for_space -/
theorem set_var_safe_for_space {α β : Type} (s : state α β) (v : Nat) (x : dataSem.v) :
    state.safe_for_space s → state.safe_for_space (set_var v x s) := by
  exact id

/- HOL4: ∀s x. s.safe_for_space ∧ pop_env s = SOME x ⇒ x.safe_for_space -/
theorem pop_env_safe_for_space {α β : Type} (s : state α β) (x : state α β) :
    state.safe_for_space s ∧ pop_env s = some x → state.safe_for_space x := by
  rintro ⟨hs, hx⟩
  unfold pop_env at hx
  (repeat' split at hx) <;> cases hx <;> exact hs

/- HOL4: ∀f n s. data_safe (f s) ⇒ data_safe (bind f (return n) s) -/
theorem data_safe_bind_return {α β : Type} (f : state α β → Option (result (List v) v) × state α β) (n : List Nat) (s : state α β) :
    data_safe (f s) → data_safe (bind f («return» n) s) := by
  unfold bind
  rcases f s with ⟨_ | r, t⟩
  · dsimp only [«return»]
    split
    · exact id
    · simp [data_safe, dataSem.flush_state]
  · exact id

/- HOL4: ∀f g s s' err. data_safe (f s) ∧ f s = (SOME (Rerr err),s') ⇒ data_safe (bind f g s) -/
theorem data_safe_bind_error {α β : Type} (f : state α β → Option (result (List v) v) × state α β) (g : state α β → Option (result (List v) v) × state α β) (s : state α β) (s' : state α β) (err : error_result v) :
    data_safe (f s) ∧ f s = (some (Rerr err), s') → data_safe (bind f g s) := by
  rintro ⟨hs, h⟩
  unfold bind
  rw [h] at hs ⊢
  exact hs

/- HOL4: ∀f g s s' err. data_safe (f s) ∧ f s = (SOME err,s') ⇒ data_safe (bind f g s) -/
theorem data_safe_bind_some {α β : Type} (f : state α β → Option (result (List v) v) × state α β) (g : state α β → Option (result (List v) v) × state α β) (s : state α β) (s' : state α β) (err : result (List v) v) :
    data_safe (f s) ∧ f s = (some err, s') → data_safe (bind f g s) := by
  rintro ⟨hs, h⟩
  unfold bind
  rw [h] at hs ⊢
  exact hs

end data_monad
