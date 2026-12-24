import CakeML.Misc.Misc
import CakeML.Prelude.Sptree
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.PatternMatching.PatternComp

/-! Translation of CakeML `compiler/backend/flat_patternScript.sml`: pattern match compilation on flatLang.
flatLang names are opened. The names of `pattern_semantics` and `pattern_common` are written qualified or
with dot notation, since both sides have `Lit`, `TagLenEq` and `If`. -/

open Classical
noncomputable section
namespace flat_pattern
open HOL misc backend_common flatLang
open mlstring (mlstring strlen strsub mlit)
open sptree (insert lookup fromList)
open pattern_semantics (dGuard dTest dTree)
open pattern_common (position)

/- HOL4: config =
  <| pat_heuristic : (* pattern_matching$branch list *) (* unit -> *) num |> -/
structure config where
  pat_heuristic : Nat
  deriving Inhabited

/- HOL4: init_config ph = <| pat_heuristic := ph |> -/
def init_config (ph : Nat) : config := { pat_heuristic := ph }

/- HOL4: sum_string_ords i str = if i < strlen str
    then (ORD (strsub str i) - 35) + sum_string_ords (i + 1) str
    else 0 -/
def sum_string_ords (i : Nat) (str : mlstring) : Nat :=
  if i < strlen str then (ORD (strsub str i) - 35) + sum_string_ords (i + 1) str else 0
termination_by strlen str - i

/- HOL4: dec_name_to_num name = if strlen name < 2 then 0
    else if strsub name 0 = #"." /\ strsub name 1 = #"."
    then sum_string_ords 2 name else 0 -/
def dec_name_to_num (name : mlstring) : Nat :=
  if strlen name < 2 then 0
  else if strsub name 0 = chr '.' ∧ strsub name 1 = chr '.' then sum_string_ords 2 name
  else 0

/- HOL4: enc_num_to_name_aux i xs = if i < 90 then #"." :: #"." :: CHR (i + 35) :: xs
    else enc_num_to_name_aux (i - 90) (CHR 125 :: xs) -/
def enc_num_to_name_aux (i : Nat) (xs : HOL.string) : HOL.string :=
  if i < 90 then chr '.' :: chr '.' :: CHR (i + 35) :: xs
  else enc_num_to_name_aux (i - 90) (CHR 125 :: xs)
termination_by i

/- HOL4: enc_num_to_name i = mlstring$implode (enc_num_to_name_aux i []) -/
def enc_num_to_name (i : Nat) : mlstring := mlstring.implode (enc_num_to_name_aux i [])

/- HOL4: MAPi (\n x. f x) xs = MAP f xs -/
theorem MAPi_eq_MAP {α β : Type} (f : α → β) (xs : List α) :
    MAPi (fun _ x => f x) xs = MAP f xs := by
  induction xs <;> simp [MAPi, MAP, *]

namespace Aux

theorem size_append (xs ys : List pat) :
    flatLang.Aux.pats_size (xs ++ ys) = flatLang.Aux.pats_size xs + flatLang.Aux.pats_size ys := by
  induction xs with
  | nil => simp [flatLang.Aux.pats_size]
  | cons x xs ih => simp [flatLang.Aux.pats_size, ih, Nat.add_assoc]

theorem map_enumerate {β : Type} (g : Nat × pat → β × (pat × Nat × exp)) (hg : ∀ q, (g q).2.1 = q.2) (n : Nat)
    (ps : List pat) : MAP Prod.fst (MAP Prod.snd (MAP g (enumerate n ps))) = ps := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    have := ih (n + 1)
    simp only [MAP, enumerate, List.map_cons, hg] at *
    rw [this]

theorem map_mapi (g : Nat → pat → pat × exp) (hg : ∀ i p, (g i p).1 = p) (ps : List pat) :
    MAP Prod.fst (MAPi g ps) = ps := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    have := ih (fun n => g (n + 1)) (fun i p => hg (i + 1) p)
    simp only [MAP, MAPi, List.map_cons, hg] at *
    rw [this]

theorem sizeOf_append {α : Type} [SizeOf α] (xs ys : List α) :
    sizeOf (xs ++ ys) + 1 = sizeOf xs + sizeOf ys := by
  induction xs with
  | nil => simp; omega
  | cons x xs ih => simp; omega

theorem sizeOf_reverse {α : Type} [SizeOf α] (xs : List α) : sizeOf (REVERSE xs) = sizeOf xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := sizeOf_append xs.reverse [x]
    simp [REVERSE] at *
    omega

end Aux

/- HOL4: compile_pat_bindings _ _ [] exp = (LN, exp) /\
  compile_pat_bindings t i ((Pany, _, _) :: m) exp =
    compile_pat_bindings t i m exp /\
  compile_pat_bindings t i ((Pvar s, k, x) :: m) exp = (
    let (spt, exp2) = compile_pat_bindings t i m exp in
    (insert k () spt, Let t (SOME s) x exp2)) /\
  compile_pat_bindings t i ((Plit _, _, _) :: m) exp =
    compile_pat_bindings t i m exp /\
  compile_pat_bindings t i ((Pcon _ ps, k, x) :: m) exp = (
    let j_nms = MAP (\(j, p). let k = i + 1 + j in
        let nm = enc_num_to_name k in
        ((j, nm), (p, k, Var_local t nm))) (enumerate 0 ps) in
    let (spt, exp2) = compile_pat_bindings t (i + 2 + LENGTH ps)
        (MAP SND j_nms ++ m) exp in
    let j_nms_used = FILTER (\(_, (_, k, _)). IS_SOME (lookup k spt)) j_nms in
    let exp3 = FOLDR (\((j, nm), _) exp.
        flatLang$Let t (SOME nm) (App t (El j) [x]) exp) exp2 j_nms_used in
    let spt2 = if NULL j_nms_used then spt else insert k () spt in
    (spt2, exp3)) /\
  compile_pat_bindings t i ((Pas p v, k, x) :: m) exp = (
    let nm = enc_num_to_name (i + 1) in
    let (spt, exp2) = compile_pat_bindings t (i + 2)
                      ((p, i + 1, Var_local t nm) :: m) exp in
    (insert k () spt, Let t (SOME v) x
                            (Let t (SOME nm) (Var_local t v) exp2))) /\
  compile_pat_bindings t i ((Pref p, k, x) :: m) exp = (
    let nm = enc_num_to_name (i + 1) in
    let (spt, exp2) = compile_pat_bindings t (i + 2)
        ((p, i + 1, Var_local t nm) :: m) exp in
    (insert k () spt, Let t (SOME nm) (App t (El 0) [x]) exp2)) -/
def compile_pat_bindings (t : tra) : Nat → List (pat × Nat × exp) → exp → spt Unit × exp
  | _, [], exp => (spt.LN, exp)
  | i, (.Pany, _, _) :: m, exp => compile_pat_bindings t i m exp
  | i, (.Pvar s, k, x) :: m, exp =>
      let (spt, exp2) := compile_pat_bindings t i m exp
      (insert k () spt, .Let t (some s) x exp2)
  | i, (.Plit _, _, _) :: m, exp => compile_pat_bindings t i m exp
  | i, (.Pcon _ ps, k, x) :: m, exp =>
      let j_nms : List ((Nat × mlstring) × (pat × Nat × flatLang.exp)) :=
        MAP (fun q => ((q.1, enc_num_to_name (i + 1 + q.1)),
          (q.2, i + 1 + q.1, .Var_local t (enc_num_to_name (i + 1 + q.1))))) (enumerate 0 ps)
      let (spt, exp2) := compile_pat_bindings t (i + 2 + LENGTH ps) (MAP Prod.snd j_nms ++ m) exp
      let j_nms_used := FILTER (fun q => IS_SOME (lookup q.2.2.1 spt)) j_nms
      let exp3 := FOLDR (fun q exp => .Let t (some q.1.2) (.App t (.El q.1.1) [x]) exp) exp2 j_nms_used
      let spt2 := if NULL j_nms_used then spt else insert k () spt
      (spt2, exp3)
  | i, (.Pas p v, k, x) :: m, exp =>
      let nm := enc_num_to_name (i + 1)
      let (spt, exp2) := compile_pat_bindings t (i + 2) ((p, i + 1, .Var_local t nm) :: m) exp
      (insert k () spt, .Let t (some v) x (.Let t (some nm) (.Var_local t v) exp2))
  | i, (.Pref p, k, x) :: m, exp =>
      let nm := enc_num_to_name (i + 1)
      let (spt, exp2) := compile_pat_bindings t (i + 2) ((p, i + 1, .Var_local t nm) :: m) exp
      (insert k () spt, .Let t (some nm) (.App t (.El 0) [x]) exp2)
termination_by _ m _ => flatLang.Aux.pats_size (MAP Prod.fst m)
decreasing_by
  all_goals try simp only [MAP, List.map_append, List.map_cons, Aux.size_append, flatLang.Aux.pats_size,
    flatLang.pat_size]
  all_goals first
    | omega
    | (have h := Aux.map_enumerate (fun q => ((q.1, enc_num_to_name (i + 1 + q.1)),
          (q.2, i + 1 + q.1, flatLang.exp.Var_local t (enc_num_to_name (i + 1 + q.1))))) (fun _ => rfl) 0 ps
       simp only [MAP] at h
       rw [h]
       omega)

/- HOL4: compile_pat_rhs t i v (p, exp) =
  SND (compile_pat_bindings t (i + 1) [(p, i, v)] exp) -/
def compile_pat_rhs (t : tra) (i : Nat) (v : exp) (q : pat × exp) : exp :=
  (compile_pat_bindings t (i + 1) [(q.1, i, v)] q.2).2

/- HOL4: decode_pos t v EmptyPos = v /\
  decode_pos t v (Pos i pos) = decode_pos t (App t (El i) [v]) pos -/
def decode_pos (t : tra) : exp → position → exp
  | v, .EmptyPos => v
  | v, .Pos i pos => decode_pos t (.App t (.El i) [v]) pos

/- HOL4: decode_test t (TagLenEq tag l) v = App t (TagLenEq tag l) [v] /\
  decode_test t (LitEq lit) v = App t (Src Equality) [v; Lit t lit] -/
def decode_test (t : tra) (d : dTest) (v : exp) : exp :=
  match d with
  | .TagLenEq tag l => .App t (.TagLenEq tag l) [v]
  | .LitEq lit => .App t (.Src .Equality) [v, .Lit t lit]

/- HOL4: simp_guard (Conj x y) =
    (let v = simp_guard x in
     let w = simp_guard y in
     if v = Not True \/ w = Not True then
       Not True
     else if v = True then w
     else if w = True then v
     else Conj v w) /\
  simp_guard (Disj x y) =
    (let v = simp_guard x in
     let w = simp_guard y in
     if v = True \/ w = True then
       True
     else if v = Not True then w
     else if w = Not True then v
     else Disj v w) /\
  simp_guard (Not x) =
    (let v = simp_guard x in
     case v of
       Not True => True
     | Not w => w
     | _ => Not v) /\
  simp_guard x = x -/
def simp_guard : dGuard → dGuard
  | .Conj x y =>
      let v := simp_guard x
      let w := simp_guard y
      if v = .Not .True ∨ w = .Not .True then .Not .True
      else if v = .True then w
      else if w = .True then v
      else .Conj v w
  | .Disj x y =>
      let v := simp_guard x
      let w := simp_guard y
      if v = .True ∨ w = .True then .True
      else if v = .Not .True then w
      else if w = .Not .True then v
      else .Disj v w
  | .Not x =>
      let v := simp_guard x
      match v with
      | .Not .True => .True
      | .Not w => w
      | _ => .Not v
  | x => x

/- HOL4: decode_guard t v (Not gd) = App t (Src Equality) [decode_guard t v gd; Bool t F] /\
  decode_guard t v (Conj gd1 gd2) = SmartIf t (decode_guard t v gd1)
    (decode_guard t v gd2) (Bool t F) /\
  decode_guard t v (Disj gd1 gd2) = SmartIf t (decode_guard t v gd1) (Bool t T)
    (decode_guard t v gd2) /\
  decode_guard t v True = Bool t T /\
  decode_guard t v (PosTest pos test) = decode_test t test (decode_pos t v pos) -/
def decode_guard (t : tra) (v : exp) : dGuard → exp
  | .Not gd => .App t (.Src .Equality) [decode_guard t v gd, flatLang.Bool t False]
  | .Conj gd1 gd2 => SmartIf t (decode_guard t v gd1) (decode_guard t v gd2) (flatLang.Bool t False)
  | .Disj gd1 gd2 => SmartIf t (decode_guard t v gd1) (flatLang.Bool t True) (decode_guard t v gd2)
  | .True => flatLang.Bool t True
  | .PosTest pos test => decode_test t test (decode_pos t v pos)

/- HOL4: decode_dtree t br_spt v df (Leaf n) = (case lookup n br_spt
    of SOME br => br | NONE => df) /\
  decode_dtree t br_spt v df pattern_semantics$Fail = df /\
  decode_dtree t br_spt v df TypeFail = Var_local t «impossible-case» /\
  decode_dtree t br_spt v df (If guard dt1 dt2) =
  let guard = simp_guard guard in
  let dec1 = decode_dtree t br_spt v df dt1 in
  let dec2 = decode_dtree t br_spt v df dt2 in
  if guard = True then dec1
  else if guard = Not True then dec2
  else SmartIf t (decode_guard t v guard) dec1 dec2 -/
def decode_dtree (t : tra) (br_spt : spt exp) (v df : exp) : dTree → exp
  | .Leaf n =>
      match lookup n br_spt with
      | some br => br
      | none => df
  | .Fail => df
  | .TypeFail => .Var_local t (mlit "impossible-case")
  | .If guard dt1 dt2 =>
      let guard := simp_guard guard
      let dec1 := decode_dtree t br_spt v df dt1
      let dec2 := decode_dtree t br_spt v df dt2
      if guard = .True then dec1
      else if guard = .Not .True then dec2
      else SmartIf t (decode_guard t v guard) dec1 dec2

/- HOL4: encode_pat (flatLang$Pany) = pattern_semantics$Any /\
  encode_pat (Plit l) = Lit l /\
  encode_pat (Pvar _) = Any /\
  encode_pat (flatLang$Pcon stmp ps) = Cons
    (case stmp of NONE => NONE
      | SOME (i, NONE) => SOME (encode_ctor_tag i NONE, NONE)
      | SOME (i, SOME (ty, ctors)) =>
          SOME (encode_ctor_tag i (SOME ty),
            SOME (MAP (\(tag,arity). (encode_ctor_tag tag (SOME ty),arity)) ctors)))
    (MAP encode_pat ps) /\
  encode_pat (Pas p v) = encode_pat p /\
  encode_pat (Pref p) = Ref (encode_pat p) -/
def encode_pat : pat → pattern_semantics.pat
  | .Pany => .Any
  | .Plit l => .Lit l
  | .Pvar _ => .Any
  | .Pcon stmp ps =>
      .Cons
        (match stmp with
          | none => none
          | some (i, none) => some (encode_ctor_tag i none, none)
          | some (i, some (ty, ctors)) =>
              some (encode_ctor_tag i (some ty),
                some (MAP (fun q => (encode_ctor_tag q.1 (some ty), q.2)) ctors)))
        (ps.map fun p => encode_pat p)
  | .Pas p _ => encode_pat p
  | .Pref p => .Ref (encode_pat p)
termination_by p => sizeOf p
decreasing_by hol_decr

/- HOL4: naive_pattern_match t [] = Bool t T /\
  naive_pattern_match t ((flatLang$Pany, _) :: mats) = naive_pattern_match t mats
  /\
  naive_pattern_match t ((Pvar _, _) :: mats) = naive_pattern_match t mats /\
  naive_pattern_match t ((Plit l, v) :: mats) = SmartIf t
    (App t (Src Equality) [v; Lit t l]) (naive_pattern_match t mats) (Bool t F) /\
  naive_pattern_match t ((Pcon NONE ps, v) :: mats) =
    naive_pattern_match t (MAPi (\i p. (p, App t (El i) [v])) ps ++ mats) /\
  naive_pattern_match t ((Pas p i, v) :: mats) =
    naive_pattern_match t ((p, v) :: mats) /\
  naive_pattern_match t ((Pcon (SOME stmp) ps, v) :: mats) =
    SmartIf t (App t (TagLenEq (encode_ctor_tag (FST stmp) (OPTION_MAP FST (SND stmp))) (LENGTH ps)) [v])
      (naive_pattern_match t (MAPi (\i p. (p, App t (El i) [v])) ps ++ mats))
      (Bool t F)
  /\
  naive_pattern_match t ((Pref p, v) :: mats) =
    naive_pattern_match t ((p, App t (El 0) [v]) :: mats) -/
def naive_pattern_match (t : tra) : List (pat × exp) → exp
  | [] => flatLang.Bool t True
  | (.Pany, _) :: mats => naive_pattern_match t mats
  | (.Pvar _, _) :: mats => naive_pattern_match t mats
  | (.Plit l, v) :: mats =>
      SmartIf t (.App t (.Src .Equality) [v, .Lit t l]) (naive_pattern_match t mats) (flatLang.Bool t False)
  | (.Pcon none ps, v) :: mats =>
      naive_pattern_match t (MAPi (fun i p => (p, .App t (.El i) [v])) ps ++ mats)
  | (.Pas p _, v) :: mats => naive_pattern_match t ((p, v) :: mats)
  | (.Pcon (some stmp) ps, v) :: mats =>
      SmartIf t
        (.App t (.TagLenEq (encode_ctor_tag stmp.1 (OPTION_MAP Prod.fst stmp.2)) (LENGTH ps)) [v])
        (naive_pattern_match t (MAPi (fun i p => (p, .App t (.El i) [v])) ps ++ mats))
        (flatLang.Bool t False)
  | (.Pref p, v) :: mats => naive_pattern_match t ((p, .App t (.El 0) [v]) :: mats)
termination_by mats => flatLang.Aux.pats_size (MAP Prod.fst mats)
decreasing_by
  all_goals try simp only [MAP, List.map_append, List.map_cons, Aux.size_append, flatLang.Aux.pats_size,
    flatLang.pat_size]
  all_goals first
    | omega
    | (have h := Aux.map_mapi (fun i p => (p, exp.App t (.El i) [v])) (fun _ _ => rfl) ps
       simp only [MAP] at h
       rw [h]
       omega)

/- HOL4: naive_pattern_matches t v [] dflt_x = dflt_x /\
  naive_pattern_matches t v ((p, x) :: ps) dflt_x =
  SmartIf t (naive_pattern_match t [(p, v)]) x (naive_pattern_matches t v ps dflt_x) -/
def naive_pattern_matches (t : tra) (v : exp) : List (pat × exp) → exp → exp
  | [], dflt_x => dflt_x
  | (p, x) :: ps, dflt_x =>
      SmartIf t (naive_pattern_match t [(p, v)]) x (naive_pattern_matches t v ps dflt_x)

/- HOL4: compile_pats (cfg : config) naive t i v default_x ps =
  let branches = MAP (compile_pat_rhs t i v) ps in
  if naive then
  naive_pattern_matches t v (ZIP (MAP FST ps, branches)) default_x
  else let pats = MAPi (\j (p, _). (encode_pat p, j)) ps in
  let dt = pattern_comp$comp (* cfg.pat_heuristic *) pats
  in decode_dtree t (fromList branches) v default_x dt -/
def compile_pats (_ : config) (naive : Prop) (t : tra) (i : Nat) (v default_x : exp)
    (ps : List (pat × exp)) : exp :=
  let branches := MAP (compile_pat_rhs t i v) ps
  if naive then naive_pattern_matches t v (ZIP (MAP Prod.fst ps, branches)) default_x
  else
    let pats := MAPi (fun j (q : pat × exp) => (encode_pat q.1, j)) ps
    let dt := pattern_comp.comp pats
    decode_dtree t (fromList branches) v default_x dt

/- HOL4: max_dec_name [] = 0 /\
  max_dec_name (nm :: nms) = MAX (dec_name_to_num nm) (max_dec_name nms) -/
def max_dec_name : List mlstring → Nat
  | [] => 0
  | nm :: nms => MAX (dec_name_to_num nm) (max_dec_name nms)

/- HOL4: op_sets_globals (GlobalVarInit n) = T /\
  op_sets_globals _ = F -/
def op_sets_globals : flatLang.op → Prop
  | .GlobalVarInit _ => True
  | _ => False

/- HOL4: op_sets_globals op = (?n. op = GlobalVarInit n) -/
theorem op_sets_globals_EX (op : flatLang.op) :
    op_sets_globals op = (∃ n, op = .GlobalVarInit n) := by
  cases op <;> simp [op_sets_globals]

/- HOL4: (compile_exp cfg (Var_local t vid) =
    (dec_name_to_num vid, F, Var_local t vid)) /\
  (compile_exp cfg (Raise t x) =
    let (i, sg, y) = compile_exp cfg x in
    (i, sg, Raise t y)) /\
  (compile_exp cfg (Handle t x ps) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgp, ps2) = compile_match cfg ps in
    let k = MAX i j + 2 in
    let nm = enc_num_to_name k in
    let v = Var_local t nm in
    let r = Raise t v in
    let exp = compile_pats cfg sgp t k v r ps2 in
    (k, sgx \/ sgp, Handle t y [(Pvar nm, exp)])) /\
  (compile_exp cfg (Con t ts xs) =
    let (i, sg, ys) = compile_exps cfg (REVERSE xs) in
    (i, sg, Con t ts (REVERSE ys))) /\
  (compile_exp cfg (Fun t vs x) =
    let (i, sg, y) = compile_exp cfg x in
    (i, sg, Fun t vs y)) /\
  (compile_exp cfg (App t op xs) =
    let (i, sg, ys) = compile_exps cfg (REVERSE xs) in
    (i, sg \/ op_sets_globals op, App t op (REVERSE ys))) /\
  (compile_exp cfg (Mat t x ps) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgp, ps2) = compile_match cfg ps in
    let k = MAX i j + 2 in
    let nm = enc_num_to_name k in
    let v = Var_local t nm in
    let r = Raise t (Con t (SOME (bind_tag, NONE)) []) in
    let exp = compile_pats cfg sgp t k v r ps2 in
    (k, sgx \/ sgp, Let t (SOME nm) y exp)) /\
  (compile_exp cfg (Let t v x1 x2) =
    let (i, sg1, y1) = compile_exp cfg x1 in
    let (j, sg2, y2) = compile_exp cfg x2 in
    let k = (case v of NONE => 0 | SOME vid => dec_name_to_num vid) in
    (MAX i (MAX j k), sg1 \/ sg2, Let t v y1 y2)) /\
  (compile_exp cfg (flatLang$Letrec t fs x) =
    let ys = MAP (\(a,b,c). (a, b, compile_exp cfg c)) fs in
    let (i, sgx, y) = compile_exp cfg x in
    let j = MAX_LIST (MAP (\(_,_,(j,_,_)). j) ys) in
    let sgfs = EXISTS (\(_,_,(_,sg,_)). sg) ys in
    let fs2 = MAP (\(a, b, (_, _, exp)). (a, b, exp)) ys in
    (MAX i j, sgfs \/ sgx, flatLang$Letrec t fs2 y)) /\
  (compile_exp cfg (If t x1 x2 x3) =
    let (i, sg1, y1) = compile_exp cfg x1 in
    let (j, sg2, y2) = compile_exp cfg x2 in
    let (k, sg3, y3) = compile_exp cfg x3 in
    (MAX i (MAX j k), sg1 \/ sg2 \/ sg3, SmartIf t y1 y2 y3)) /\
  (compile_exp cfg (flatLang$Tick t x) =
    let (i, sg, y) = compile_exp cfg x in
    (i, sg, flatLang$Tick t y)) /\
  (compile_exp cfg exp = (0, F, exp)) /\
  (compile_exps cfg [] = (0, F, [])) /\
  (compile_exps cfg (x::xs) =
    let (i, sgx, y) = compile_exp cfg x in
    let (j, sgy, ys) = compile_exps cfg xs in
    (MAX i j, sgx \/ sgy, y :: ys)) /\
  (compile_match cfg [] = (0, F, [])) /\
  (compile_match cfg ((p, x)::ps) =
    let (i, sgx, y) = compile_exp cfg x in
    let j = max_dec_name (pat_bindings p) in
    let (k, sgp, ps2) = compile_match cfg ps in
    (MAX i (MAX j k), sgx \/ sgp, ((p, y) :: ps2))) -/
mutual
def compile_exp (cfg : config) : exp → Nat × Prop × exp
  | .Var_local t vid => (dec_name_to_num vid, False, .Var_local t vid)
  | .Raise t x =>
      let (i, sg, y) := compile_exp cfg x
      (i, sg, .Raise t y)
  | .Handle t x ps =>
      let (i, sgx, y) := compile_exp cfg x
      let (j, sgp, ps2) := compile_match cfg ps
      let k := MAX i j + 2
      let nm := enc_num_to_name k
      let v := exp.Var_local t nm
      let r := exp.Raise t v
      let exp := compile_pats cfg sgp t k v r ps2
      (k, sgx ∨ sgp, .Handle t y [(.Pvar nm, exp)])
  | .Con t ts xs =>
      let (i, sg, ys) := compile_exps cfg (REVERSE xs)
      (i, sg, .Con t ts (REVERSE ys))
  | .Fun t vs x =>
      let (i, sg, y) := compile_exp cfg x
      (i, sg, .Fun t vs y)
  | .App t op xs =>
      let (i, sg, ys) := compile_exps cfg (REVERSE xs)
      (i, sg ∨ op_sets_globals op, .App t op (REVERSE ys))
  | .Mat t x ps =>
      let (i, sgx, y) := compile_exp cfg x
      let (j, sgp, ps2) := compile_match cfg ps
      let k := MAX i j + 2
      let nm := enc_num_to_name k
      let v := exp.Var_local t nm
      let r := exp.Raise t (.Con t (some (bind_tag, none)) [])
      let exp := compile_pats cfg sgp t k v r ps2
      (k, sgx ∨ sgp, .Let t (some nm) y exp)
  | .Let t v x1 x2 =>
      let (i, sg1, y1) := compile_exp cfg x1
      let (j, sg2, y2) := compile_exp cfg x2
      let k := match v with
        | none => 0
        | some vid => dec_name_to_num vid
      (MAX i (MAX j k), sg1 ∨ sg2, .Let t v y1 y2)
  | .Letrec t fs x =>
      let ys := fs.map fun q => (q.1, q.2.1, compile_exp cfg q.2.2)
      let (i, sgx, y) := compile_exp cfg x
      let j := MAX_LIST (MAP (fun q => q.2.2.1) ys)
      let sgfs := EXISTS (fun q => q.2.2.2.1) ys
      let fs2 := MAP (fun q => (q.1, q.2.1, q.2.2.2.2)) ys
      (MAX i j, sgfs ∨ sgx, .Letrec t fs2 y)
  | .If t x1 x2 x3 =>
      let (i, sg1, y1) := compile_exp cfg x1
      let (j, sg2, y2) := compile_exp cfg x2
      let (k, sg3, y3) := compile_exp cfg x3
      (MAX i (MAX j k), sg1 ∨ sg2 ∨ sg3, SmartIf t y1 y2 y3)
  | .Tick t x =>
      let (i, sg, y) := compile_exp cfg x
      (i, sg, .Tick t y)
  | .Lit t l => (0, False, .Lit t l)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (rw [Aux.sizeOf_reverse]; omega)
    | hol_decr

def compile_exps (cfg : config) : List exp → Nat × Prop × List exp
  | [] => (0, False, [])
  | x :: xs =>
      let (i, sgx, y) := compile_exp cfg x
      let (j, sgy, ys) := compile_exps cfg xs
      (MAX i j, sgx ∨ sgy, y :: ys)
termination_by es => sizeOf es

def compile_match (cfg : config) : List (pat × exp) → Nat × Prop × List (pat × exp)
  | [] => (0, False, [])
  | (p, x) :: ps =>
      let (i, sgx, y) := compile_exp cfg x
      let j := max_dec_name (pat_bindings p)
      let (k, sgp, ps2) := compile_match cfg ps
      (MAX i (MAX j k), sgx ∨ sgp, (p, y) :: ps2)
termination_by ps => sizeOf ps
end

/- HOL4: (!cfg x. let v = compile_exp cfg x in T) /\
  (!cfg xs i sg ys. compile_exps cfg xs = (i, sg, ys) ==>
    LENGTH ys = LENGTH xs) /\
  (!cfg ps i sg ps2. compile_match cfg ps = (i, sg, ps2) ==>
    LENGTH ps2 = LENGTH ps) -/
theorem LENGTH_compile_exps_IMP :
    (∀ (cfg : config) (x : exp), let _v := compile_exp cfg x; True) ∧
    (∀ (cfg : config) (xs : List exp) (i : Nat) (sg : Prop) (ys : List exp),
      compile_exps cfg xs = (i, sg, ys) → LENGTH ys = LENGTH xs) ∧
    (∀ (cfg : config) (ps : List (pat × exp)) (i : Nat) (sg : Prop) (ps2 : List (pat × exp)),
      compile_match cfg ps = (i, sg, ps2) → LENGTH ps2 = LENGTH ps) := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro cfg xs i sg ys h
    have e : LENGTH (compile_exps cfg xs).2.2 = LENGTH xs := by
      clear h
      induction xs <;> simp [compile_exps, LENGTH, *]
    rw [h] at e
    exact e
  · intro cfg ps i sg ps2 h
    have e : LENGTH (compile_match cfg ps).2.2 = LENGTH ps := by
      clear h
      induction ps with
      | nil => simp [compile_match]
      | cons q ps ih => cases q; simp only [compile_match, LENGTH, List.length_cons]; exact congrArg Nat.succ ih
    rw [h] at e
    exact e

/- HOL4: LENGTH (SND (SND (compile_exps cfg xs))) = LENGTH xs /\
  LENGTH (SND (SND (compile_match cfg ps))) = LENGTH ps -/
theorem LENGTH_SND_compile_exps (cfg : config) (xs : List exp) (ps : List (pat × exp)) :
    LENGTH (compile_exps cfg xs).2.2 = LENGTH xs ∧
    LENGTH (compile_match cfg ps).2.2 = LENGTH ps := by
  exact ⟨LENGTH_compile_exps_IMP.2.1 cfg xs _ _ _ rfl,
    LENGTH_compile_exps_IMP.2.2 cfg ps _ _ _ rfl⟩

/- HOL4: compile_dec cfg exp =SND (SND (compile_exp cfg exp)) -/
def compile_dec (cfg : config) (exp : exp) : flatLang.exp := (compile_exp cfg exp).2.2

end flat_pattern
