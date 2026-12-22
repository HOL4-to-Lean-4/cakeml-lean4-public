import CakeML.Characteristic.CfApp

noncomputable section
open Classical
namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise
open ml_translator (types_match no_closures)


variable {α β γ δ ε ζ φ : Type}
abbrev Formula := sem_env v → hprop → (res → hprop) → Prop
abbrev Group := varN × List varN × exp

/- HOL4: Definition cf_bottom_def:
  cf_bottom = \env. local (\H Q. F) -/
def cf_bottom (_ : α) := cfHeaps.local (fun _ _ => False)
/- HOL4: Definition is_bound_Fun_def:
  is_bound_Fun (SOME _: mlstring option) (Fun _ _) = T /\
  is_bound_Fun _ _ = F -/
def is_bound_Fun : Option mlstring → exp → Prop
  | some _, .Fun .. => True
  | _, _ => False
/- HOL4: Definition Fun_body_def:
  Fun_body (Fun _ body) =
    (case Fun_body body of
       | NONE => SOME body
       | SOME body' => SOME body') /\
  Fun_body _ = NONE -/
def Fun_body : exp → Option exp
  | .Fun _ b => some ((Fun_body b).getD b)
  | _ => none
/- HOL4: Definition Fun_params_def:
  Fun_params (Fun n body) =
    n :: (Fun_params body) /\
  Fun_params _ =
    [] -/
def Fun_params : exp → List varN
  | .Fun n b => n :: Fun_params b
  | _ => []
/- HOL4: Definition naryFun_def:
  naryFun [] body = body /\
  naryFun (n::ns) body = Fun n (naryFun ns body) -/
def naryFun (ns : List varN) (b : exp) := ns.foldr ast.Fun b
/- HOL4: Definition letrec_pull_params_def:
  letrec_pull_params [] = [] /\
  letrec_pull_params ((f, n, body)::funs) =
    (case Fun_body body of
       | NONE => (f, [n], body)
       | SOME body' => (f, n::Fun_params body, body')) ::
    (letrec_pull_params funs) -/
def letrec_pull_params (fs : List (α × varN × exp)) : List (α × List varN × exp) :=
  fs.map fun (f,n,b) => match Fun_body b with
    | none => (f,[n],b)
    | some t => (f,n :: Fun_params b,t)
/- HOL4: Definition naryClosure_def:
  naryClosure env (n::ns) body = Closure env n (naryFun ns body) -/
def naryClosure (e : sem_env v) : List varN → exp → v
  | n::ns, b => Closure e n (naryFun ns b)
  | [], b => Classical.choice (inferInstance : Nonempty (sem_env v → exp → v)) e b
/- HOL4: Definition naryRecclosure_def:
  naryRecclosure env naryfuns f =
    Recclosure env
    (MAP (\ (f, ns, body). (f, HD ns, naryFun (TL ns) body)) naryfuns)
    f -/
def naryRecclosure (e : sem_env v) (fs : List Group) (f : varN) :=
  Recclosure e (fs.map fun (g,ns,b) => (g,HD ns,naryFun (TL ns) b)) f
/- HOL4: Definition extend_env_v_def:
  extend_env_v [] [] env_v = env_v /\
  extend_env_v (n::ns) (xv::xvs) env_v =
    extend_env_v ns xvs (nsBind n xv env_v) -/
def extend_env_v : List β → List γ → «namespace» α β γ → «namespace» α β γ
  | [], [], e => e
  | n::ns, x::xs, e => extend_env_v ns xs (nsBind n x e)
  | ns, xs, e => Classical.choice (show Nonempty (List β → List γ → «namespace» α β γ → «namespace» α β γ)
      from ⟨fun _ _ t => t⟩) ns xs e
/- HOL4: Definition extend_env_def:
  extend_env ns xvs (env:'v sem_env) = (env with v := extend_env_v ns xvs env.v) -/
def extend_env (ns : List varN) (xs : List α) (e : sem_env α) :=
  {e with v := extend_env_v ns xs e.v}
/- HOL4: Definition build_rec_env_aux_def:
  build_rec_env_aux funs (fs: (tvarN, tvarN # exp) alist) env add_to_env =
    FOLDR
      (\ (f,x,e) env'. nsBind f (Recclosure env funs f) env')
      add_to_env
      fs -/
def build_rec_env_aux (fs gs : List (varN × varN × exp)) (e : sem_env v) (a : «namespace» α varN v) :=
  gs.foldr (fun g t => nsBind g.1 (Recclosure e fs g.1) t) a
/- HOL4: Definition extend_env_v_rec_def:
  extend_env_v_rec rec_ns rec_xvs ns xvs env_v =
    extend_env_v ns xvs (nsAppend (alist_to_ns (ZIP (rec_ns, rec_xvs))) env_v) -/
def extend_env_v_rec (rs : List β) (ys : List γ) (ns : List β) (xs : List γ) (e : «namespace» α β γ) :=
  extend_env_v ns xs (nsAppend (alist_to_ns (ZIP (rs,ys))) e)
/- HOL4: Definition extend_env_rec_def:
  extend_env_rec rec_ns rec_xvs ns xvs (env:'v sem_env) =
    env with v := extend_env_v_rec rec_ns rec_xvs ns xvs env.v -/
def extend_env_rec (rs : List varN) (ys : List α) (ns : List varN) (xs : List α) (e : sem_env α) :=
  {e with v := extend_env_v_rec rs ys ns xs e.v}

mutual
/- HOL4: Definition pat_wildcards_def:
  pat_wildcards Pany = 1n /\
  pat_wildcards (Pvar _) = 0n /\
  pat_wildcards (Plit _) = 0n /\
  pat_wildcards (Pref _) = 0n /\
  pat_wildcards (Pcon _ args) = pats_wildcards args /\
  pat_wildcards (Ptannot p _) = pat_wildcards p /\
  pat_wildcards (Pas p _) = pat_wildcards p /\

  pats_wildcards [] = 0n /\
  pats_wildcards (p::ps) =
    (pat_wildcards p) + (pats_wildcards ps) -/
def pat_wildcards : pat → Nat
  | .Pany => 1
  | .Pcon _ ps => pats_wildcards ps
  | .Ptannot p _ | .Pas p _ => pat_wildcards p
  | _ => 0
/- HOL4: Definition pat_wildcards_def:
  pat_wildcards Pany = 1n /\
  pat_wildcards (Pvar _) = 0n /\
  pat_wildcards (Plit _) = 0n /\
  pat_wildcards (Pref _) = 0n /\
  pat_wildcards (Pcon _ args) = pats_wildcards args /\
  pat_wildcards (Ptannot p _) = pat_wildcards p /\
  pat_wildcards (Pas p _) = pat_wildcards p /\

  pats_wildcards [] = 0n /\
  pats_wildcards (p::ps) =
    (pat_wildcards p) + (pats_wildcards ps) -/
def pats_wildcards : List pat → Nat
  | [] => 0
  | p::ps => pat_wildcards p + pats_wildcards ps
end
/- HOL4: Definition v_of_matching_pat_aux_measure_def:
  v_of_matching_pat_aux_measure x =
    sum_CASE x
      (\ (_,p,_,_). pat_size p)
      (\ (_,ps,_,_). list_size pat_size ps) -/
def v_of_matching_pat_aux_measure : (α × pat × β × γ) ⊕ (δ × List pat × ε × ζ) → Nat
  | .inl (_,p,_,_) => pat_size p
  | .inr (_,ps,_,_) => list_size pat_size ps

mutual
/- HOL4: Definition v_of_pat_def:
  v_of_pat envC (Pvar x) insts wildcards =
    (case insts of
         xv::rest => SOME (xv, rest, wildcards)
       | _ => NONE) /\
  v_of_pat envC (Pas x p) insts wildcards =
    NONE (* unsupported *) /\
  v_of_pat envC Pany insts wildcards =
    (case wildcards of
         xv::rest => SOME (xv, insts, rest)
       | _ => NONE) /\
  v_of_pat envC (Plit l) insts wildcards =
    SOME (Litv l, insts, wildcards) /\
  v_of_pat envC (Pcon c args) insts wildcards =
    (case v_of_pat_list envC args insts wildcards of
         SOME (argsv, insts_rest, wildcards_rest) =>
         (case c of
              NONE => SOME (Conv NONE argsv, insts_rest, wildcards_rest)
            | SOME id =>
              case nsLookup envC id of
                  NONE => NONE
                | SOME (len, t) =>
                  if len = LENGTH argsv then
                    SOME (Conv (SOME t) argsv, insts_rest, wildcards_rest)
                  else NONE)
      | NONE => NONE) /\
  v_of_pat _ (Pref pat) _ _ =
    NONE (* unsupported *) /\
  v_of_pat envC (Ptannot p _) insts wildcards =
    v_of_pat envC p insts wildcards /\
  v_of_pat _ _ _ _ = NONE /\

  v_of_pat_list _ [] insts wildcards = SOME ([], insts, wildcards) /\
  v_of_pat_list envC (p::argspat) insts wildcards =
    (case v_of_pat envC p insts wildcards of
         SOME (v, insts_rest, wildcards_rest) =>
         (case v_of_pat_list envC argspat insts_rest wildcards_rest of
              SOME (vs, insts_rest', wildcards_rest') =>
                SOME (v::vs, insts_rest', wildcards_rest')
            | NONE => NONE)
       | NONE => NONE) /\
  v_of_pat_list _ _ _ _ = NONE -/
def v_of_pat (c : env_ctor) : pat → List v → List v → Option (v × List v × List v)
  | .Pvar _, x::xs, ws => some (x,xs,ws)
  | .Pany, xs, w::ws => some (w,xs,ws)
  | .Plit l, xs, ws => some (Litv l,xs,ws)
  | .Pcon n ps, xs, ws => do
    let (ys,is,js) ← v_of_pat_list c ps xs ws
    match n with
    | none => some (Conv none ys,is,js)
    | some k =>
      let (l,t) ← nsLookup c k
      if l = ys.length then some (Conv (some t) ys,is,js) else none
  | .Ptannot p _, xs, ws => v_of_pat c p xs ws
  | _, _, _ => none
/- HOL4: Definition v_of_pat_def:
  v_of_pat envC (Pvar x) insts wildcards =
    (case insts of
         xv::rest => SOME (xv, rest, wildcards)
       | _ => NONE) /\
  v_of_pat envC (Pas x p) insts wildcards =
    NONE (* unsupported *) /\
  v_of_pat envC Pany insts wildcards =
    (case wildcards of
         xv::rest => SOME (xv, insts, rest)
       | _ => NONE) /\
  v_of_pat envC (Plit l) insts wildcards =
    SOME (Litv l, insts, wildcards) /\
  v_of_pat envC (Pcon c args) insts wildcards =
    (case v_of_pat_list envC args insts wildcards of
         SOME (argsv, insts_rest, wildcards_rest) =>
         (case c of
              NONE => SOME (Conv NONE argsv, insts_rest, wildcards_rest)
            | SOME id =>
              case nsLookup envC id of
                  NONE => NONE
                | SOME (len, t) =>
                  if len = LENGTH argsv then
                    SOME (Conv (SOME t) argsv, insts_rest, wildcards_rest)
                  else NONE)
      | NONE => NONE) /\
  v_of_pat _ (Pref pat) _ _ =
    NONE (* unsupported *) /\
  v_of_pat envC (Ptannot p _) insts wildcards =
    v_of_pat envC p insts wildcards /\
  v_of_pat _ _ _ _ = NONE /\

  v_of_pat_list _ [] insts wildcards = SOME ([], insts, wildcards) /\
  v_of_pat_list envC (p::argspat) insts wildcards =
    (case v_of_pat envC p insts wildcards of
         SOME (v, insts_rest, wildcards_rest) =>
         (case v_of_pat_list envC argspat insts_rest wildcards_rest of
              SOME (vs, insts_rest', wildcards_rest') =>
                SOME (v::vs, insts_rest', wildcards_rest')
            | NONE => NONE)
       | NONE => NONE) /\
  v_of_pat_list _ _ _ _ = NONE -/
def v_of_pat_list (c : env_ctor) : List pat → List v → List v → Option (List v × List v × List v)
  | [], xs, ws => some ([],xs,ws)
  | p::ps, xs, ws => do
    let (x,is,js) ← v_of_pat c p xs ws
    let (ys,i,j) ← v_of_pat_list c ps is js
    return (x::ys,i,j)
end
/- HOL4: Definition v_of_pat_norest_def:
  v_of_pat_norest envC pat insts wildcards =
    case v_of_pat envC pat insts wildcards of
        SOME (v, [], []) => SOME v
      | _ => NONE -/
def v_of_pat_norest (c : env_ctor) (p : pat) (xs ws : List v) :=
  match v_of_pat c p xs ws with
  | some (x,[],[]) => some x
  | _ => none
/- HOL4: Definition pat_typechecks_def:
  pat_typechecks envC s pat v =
    (pmatch envC s pat v [] <> Match_type_error) -/
def pat_typechecks (c : env_ctor) (s : store v) (p : pat) (x : v) :=
  pmatch c s p x [] ≠ Match_type_error
/- HOL4: Definition pat_without_Pref_Pas_def:
  pat_without_Pref_Pas (Pcon _ args) = EVERY pat_without_Pref_Pas args /\
  pat_without_Pref_Pas (Pref _) = F /\
  pat_without_Pref_Pas (Ptannot p _) = pat_without_Pref_Pas p /\
  pat_without_Pref_Pas (Pas p _) = F /\
  pat_without_Pref_Pas _ = T -/
def pat_without_Pref_Pas : pat → Prop
  | .Pcon _ ps => ∀ p ∈ ps, pat_without_Pref_Pas p
  | .Pref _ | .Pas .. => False
  | .Ptannot p _ => pat_without_Pref_Pas p
  | _ => True
/- HOL4: Definition validate_pat_def:
  validate_pat envC s pat v env =
    (pat_typechecks envC s pat v /\
     pat_without_Pref_Pas pat /\
     ALL_DISTINCT (pat_bindings pat)) -/
def validate_pat (c : env_ctor) (s : store v) (p : pat) (x : v) (_ : α) :=
  pat_typechecks c s p x ∧ pat_without_Pref_Pas p ∧ ALL_DISTINCT (pat_bindings p)
/- HOL4: Definition cf_cases_def:
  cf_cases v nomatch_exn [] env H Q =
    local (\H Q. H ==>> Q (Exn nomatch_exn)) H Q /\
  cf_cases v nomatch_exn ((pat, row_cf)::rows) env H Q =
    local (\H Q.
      ((if (?insts wildcards. v_of_pat_norest env.c pat insts wildcards = SOME v) then
          (!insts wildcards. v_of_pat_norest env.c pat insts wildcards = SOME v ==>
             can_pmatch_all env.c [] (MAP FST rows) v /\
             row_cf (extend_env (REVERSE (pat_bindings pat)) insts env) H Q)
        else cf_cases v nomatch_exn rows env H Q) /\
       (!s. validate_pat env.c s pat v env.v))
    ) H Q -/
def cf_cases (x err : v) : List (pat × Formula) → Formula
  | [], _ => cfHeaps.local fun H Q => SEP_IMP H (Q (Exn err))
  | (p,F)::rs, e => cfHeaps.local fun H Q =>
    ((if ∃ is ws, v_of_pat_norest e.c p is ws = some x then
       ∀ is ws, v_of_pat_norest e.c p is ws = some x →
         can_pmatch_all e.c [] (rs.map Prod.fst) x ∧ F (extend_env (pat_bindings p).reverse is e) H Q
      else cf_cases x err rs e H Q) ∧ ∀ s, validate_pat e.c s p x e.v)
/- HOL4: Definition htriple_valid_def:
  htriple_valid (p:'ffi ffi_proj) e env H Q =
    !st h_i h_k.
      SPLIT (st2heap p st) (h_i, h_k) ==>
      H h_i ==>
      ?r h_f h_g heap.
        SPLIT3 heap (h_f, h_k, h_g) /\ Q r h_f /\
        evaluate_to_heap st env e p heap r -/
def htriple_valid (p : ffi_proj φ) (a : exp) (e : sem_env v) (H : hprop) (Q : res → hprop) :=
  ∀ s i k, SPLIT (st2heap p s) (i,k) → H i →
    ∃ r j g h, SPLIT3 h (j,k,g) ∧ Q r j ∧ evaluate_to_heap s e a p h r
/- HOL4: Definition sound_def:
  sound (p:'ffi ffi_proj) e R =
    !env H Q.
      R env H Q ==>
      htriple_valid p e env H Q -/
def sound (p : ffi_proj φ) (a : exp) (R : Formula) :=
  ∀ e H Q, R e H Q → htriple_valid p a e H Q

local infixr:45 " ⟹ₕ " => set_sep.SEP_IMP
local infixl:68 " ⋆ₕ " => set_sep.STAR
/- HOL4: Definition app_ref_def:
  app_ref (x: v) H Q =
    (∀r. H * r ~~> x ==>> Q (Val r)) -/
def app_ref (x : v) (H : hprop) (Q : res → hprop) :=
  ∀ r, (H ⋆ₕ REF r x) ⟹ₕ Q (Val r)
/- HOL4: Definition app_assign_def:
  app_assign r (x: v) H Q =
    (∃x' F.
       (H ==>> F * r ~~> x') /\
       (F * r ~~> x ==>> Q (Val (Conv NONE [])))) -/
def app_assign (r x : v) (H : hprop) (Q : res → hprop) :=
  ∃ y F, (H ⟹ₕ F ⋆ₕ REF r y) ∧ (F ⋆ₕ REF r x ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_deref_def:
  app_deref r H Q =
    (∃x F.
       (H ==>> F * r ~~> x) /\
       (H ==>> Q (Val x))) -/
def app_deref (r : v) (H : hprop) (Q : res → hprop) :=
  ∃ x F, (H ⟹ₕ F ⋆ₕ REF r x) ∧ (H ⟹ₕ Q (Val x))
/- HOL4: Definition app_aalloc_def:
  app_aalloc (n: int) v H Q =
    (∀a.
       n >= 0 /\
       (H * ARRAY a (REPLICATE (Num n) v) ==>> Q (Val a))) -/
def app_aalloc (n : Int) (x : v) (H : hprop) (Q : res → hprop) :=
  ∀ r, 0 ≤ n ∧ (H ⋆ₕ ARRAY r (REPLICATE (Num n) x) ⟹ₕ Q (Val r))
/- HOL4: Definition app_alength_def:
  app_alength a H Q =
    (∃vs F.
       (H ==>> F * ARRAY a vs) /\
       (H ==>> Q (Val (Litv (IntLit (& LENGTH vs)))))) -/
def app_alength (r : v) (H : hprop) (Q : res → hprop) :=
  ∃ xs F, (H ⟹ₕ F ⋆ₕ ARRAY r xs) ∧ (H ⟹ₕ Q (Val (Litv (IntLit ↑xs.length))))
/- HOL4: Definition app_asub_def:
  app_asub a (i: int) H Q =
    (∃vs F.
       0 <= i /\ (Num i) < LENGTH vs /\
       (H ==>> F * ARRAY a vs) /\
       (H ==>> Q (Val (EL (Num i) vs)))) -/
def app_asub (r : v) (i : Int) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List v), ∃ F, 0 ≤ i ∧ Num i < xs.length ∧ (H ⟹ₕ F ⋆ₕ ARRAY r xs) ∧
    (H ⟹ₕ Q (Val (EL (Num i) xs)))
/- HOL4: Definition app_aupdate_def:
  app_aupdate a (i: int) v H Q =
    (∃vs F.
       0 <= i /\ (Num i) < LENGTH vs /\
       (H ==>> F * ARRAY a vs) /\
       (F * ARRAY a (LUPDATE v (Num i) vs) ==>> Q (Val (Conv NONE [])))) -/
def app_aupdate (r : v) (i : Int) (x : v) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List v), ∃ F, 0 ≤ i ∧ Num i < xs.length ∧ (H ⟹ₕ F ⋆ₕ ARRAY r xs) ∧
    (F ⋆ₕ ARRAY r (LUPDATE x (Num i) xs) ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_aw8alloc_def:
  app_aw8alloc (n: int) w H Q =
    (∀a.
       n >= 0 /\
       (H * W8ARRAY a (REPLICATE (Num n) w) ==>> Q (Val a))) -/
def app_aw8alloc (n : Int) (x : word8) (H : hprop) (Q : res → hprop) :=
  ∀ r, 0 ≤ n ∧ (H ⋆ₕ W8ARRAY r (REPLICATE (Num n) x) ⟹ₕ Q (Val r))
/- HOL4: Definition app_aw8length_def:
  app_aw8length a H Q =
    (∃ws F.
       (H ==>> F * W8ARRAY a ws) /\
       (H ==>> Q (Val (Litv (IntLit (& LENGTH ws)))))) -/
def app_aw8length (r : v) (H : hprop) (Q : res → hprop) :=
  ∃ xs F, (H ⟹ₕ F ⋆ₕ W8ARRAY r xs) ∧ (H ⟹ₕ Q (Val (Litv (IntLit ↑xs.length))))
/- HOL4: Definition app_aw8sub_def:
  app_aw8sub a (i: int) H Q =
    (∃ws F.
       0 <= i /\ (Num i) < LENGTH ws /\
       (H ==>> F * W8ARRAY a ws) /\
       (H ==>> Q (Val (Litv (Word8 (EL (Num i) ws)))))) -/
def app_aw8sub (r : v) (i : Int) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List word8), ∃ F, 0 ≤ i ∧ Num i < xs.length ∧ (H ⟹ₕ F ⋆ₕ W8ARRAY r xs) ∧
    (H ⟹ₕ Q (Val (Litv (Word8 (EL (Num i) xs)))))
/- HOL4: Definition app_aw8update_def:
  app_aw8update a (i: int) w H Q =
    (∃ws F.
       0 <= i /\ (Num i) < LENGTH ws /\
       (H ==>> F * W8ARRAY a ws) /\
       (F * W8ARRAY a (LUPDATE w (Num i) ws) ==>> Q (Val (Conv NONE [])))) -/
def app_aw8update (r : v) (i : Int) (x : word8) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List word8), ∃ F, 0 ≤ i ∧ Num i < xs.length ∧ (H ⟹ₕ F ⋆ₕ W8ARRAY r xs) ∧
    (F ⋆ₕ W8ARRAY r (LUPDATE x (Num i) xs) ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_aw8subbit_def:
  app_aw8subbit a (i: int) H Q =
    (∃ws F.
       0 <= i /\ (Num i) < 8 * LENGTH ws /\
       (H ==>> F * W8ARRAY a ws) /\
       (H ==>> Q (Val (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8)))))) -/
def app_aw8subbit (r : v) (i : Int) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List word8), ∃ F, 0 ≤ i ∧ Num i < 8 * xs.length ∧ (H ⟹ₕ F ⋆ₕ W8ARRAY r xs) ∧
    (H ⟹ₕ Q (Val (Boolv (fcp_index (EL (Num i / 8) xs) (Num i % 8)))))
/- HOL4: Definition app_aw8updatebit_def:
  app_aw8updatebit a (i: int) b H Q =
    (∃ws F.
       0 <= i /\ (Num i) < 8 * LENGTH ws /\
       (H ==>> F * W8ARRAY a ws) /\
       (F * W8ARRAY a (LUPDATE (((Num i MOD 8) :+ b) (EL (Num i DIV 8) ws))
                               (Num i DIV 8) ws)
        ==>> Q (Val (Conv NONE [])))) -/
def app_aw8updatebit (r : v) (i : Int) (x : Prop) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List word8), ∃ F, 0 ≤ i ∧ Num i < 8 * xs.length ∧ (H ⟹ₕ F ⋆ₕ W8ARRAY r xs) ∧
    (F ⋆ₕ W8ARRAY r (LUPDATE (FCP_UPDATE (Num i % 8) x (EL (Num i / 8) xs)) (Num i / 8) xs) ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_copyaw8aw8_def:
  app_copyaw8aw8 s so l d do' H Q =
    (∃ws wd F.
       0 <= do' /\ 0 <= so /\ 0 <= l /\
       (Num do' + Num l) <= LENGTH wd /\ (Num so + Num l) <= LENGTH ws /\
       (H ==>> F * W8ARRAY s ws * W8ARRAY d wd) /\
       (F * W8ARRAY s ws *
            W8ARRAY d (TAKE (Num do') wd ⧺
                       TAKE (Num l) (DROP (Num so) ws) ⧺
                       DROP (Num do' + Num l) wd)
        ==>> Q (Val (Conv NONE [])))) -/
def app_copyaw8aw8 (s : v) (i l : Int) (d : v) (j : Int) (H : hprop) (Q : res → hprop) :=
  ∃ (xs ys : List word8), ∃ F, 0 ≤ j ∧ 0 ≤ i ∧ 0 ≤ l ∧
    Num j + Num l ≤ ys.length ∧ Num i + Num l ≤ xs.length ∧
    (H ⟹ₕ F ⋆ₕ W8ARRAY s xs ⋆ₕ W8ARRAY d ys) ∧
    (F ⋆ₕ W8ARRAY s xs ⋆ₕ W8ARRAY d (ys.take (Num j) ++
      (xs.drop (Num i)).take (Num l) ++
      ys.drop (Num j + Num l)) ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_copystraw8_def:
  app_copystraw8 s so l d do' H Q =
    (∃wd F.
       0 <= do' /\ 0 <= so /\ 0 <= l /\
       (Num do' + Num l) <= LENGTH wd /\ (Num so + Num l) <= strlen s /\
       (H ==>> F * W8ARRAY d wd) /\
       (F * W8ARRAY d (TAKE (Num do') wd ⧺
                       MAP (n2w o ORD) (TAKE (Num l) (DROP (Num so) (explode s))) ⧺
                       DROP (Num do' + Num l) wd)
            ==>> Q (Val (Conv NONE [])))) -/
def app_copystraw8 (s : mlstring) (i l : Int) (d : v) (j : Int) (H : hprop) (Q : res → hprop) :=
  ∃ (ys : List word8), ∃ F, 0 ≤ j ∧ 0 ≤ i ∧ 0 ≤ l ∧
    Num j + Num l ≤ ys.length ∧ Num i + Num l ≤ strlen s ∧
    (H ⟹ₕ F ⋆ₕ W8ARRAY d ys) ∧
    (F ⋆ₕ W8ARRAY d (ys.take (Num j) ++
      (((explode s).drop (Num i)).take (Num l)).map (fun c => n2w (ORD c)) ++
      ys.drop (Num j + Num l)) ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_copyaw8str_def:
  app_copyaw8str s so l H Q =
    (∃ws F.
       0 <= so /\ 0 <= l /\
       (Num so + Num l) <= LENGTH ws /\
       (H ==>> F * W8ARRAY s ws) /\
       (F * W8ARRAY s ws
        ==>> Q (Val (Litv (StrLit (implode (MAP (CHR o w2n) (TAKE (Num l) (DROP (Num so) ws))))))))) -/
def app_copyaw8str (s : v) (i l : Int) (H : hprop) (Q : res → hprop) :=
  ∃ (xs : List word8), ∃ F, 0 ≤ i ∧ 0 ≤ l ∧ Num i + Num l ≤ xs.length ∧
    (H ⟹ₕ F ⋆ₕ W8ARRAY s xs) ∧ (F ⋆ₕ W8ARRAY s xs ⟹ₕ
      Q (Val (Litv (StrLit (implode (((xs.drop (Num i)).take (Num l)).map (fun w => CHR w.toNat)))))))
/- HOL4: Definition app_xoraw8str_def:
  app_xoraw8str s d H Q =
    (∃wd F.
       strlen s ≤ LENGTH wd /\
       (H ==>> F * W8ARRAY d wd) /\
       (F * W8ARRAY d (THE (xor_bytes (MAP (n2w o ORD) (explode s)) wd))
              ==>> Q (Val (Conv NONE [])))) -/
def app_xoraw8str (s : mlstring) (d : v) (H : hprop) (Q : res → hprop) :=
  ∃ (ys : List word8), ∃ F, strlen s ≤ ys.length ∧ (H ⟹ₕ F ⋆ₕ W8ARRAY d ys) ∧
    (F ⋆ₕ W8ARRAY d (THE (xor_bytes ((explode s).map fun c => n2w (ORD c)) ys)) ⟹ₕ Q (Val (Conv none [])))
/- HOL4: Definition app_wordFromInt_W8_def:
  app_wordFromInt_W8 (i: int) H Q =
    (H ==>> Q (Val (Litv (Word8 (i2w i))))) -/
def app_wordFromInt_W8 (i : Int) (H : set (set α)) (Q : res → set (set α)) :=
  H ⟹ₕ Q (Val (Litv (Word8 (i2w i))))
/- HOL4: Definition app_wordFromInt_W64_def:
  app_wordFromInt_W64 (i: int) H Q =
    (H ==>> Q (Val (Litv (Word64 (i2w i))))) -/
def app_wordFromInt_W64 (i : Int) (H : set (set α)) (Q : res → set (set α)) :=
  H ⟹ₕ Q (Val (Litv (Word64 (i2w i))))
/- HOL4: Definition app_wordToInt_def:
  app_wordToInt w H Q =
    (H ==>> Q (Val (Litv (IntLit (& w2n w))))) -/
def app_wordToInt (w : word β) (H : set (set α)) (Q : res → set (set α)) :=
  H ⟹ₕ Q (Val (Litv (IntLit ↑w.toNat)))
/- HOL4: Definition app_arith_def:
  app_arith arith i1 i2 H Q =
    ((if (?r. arith = Div r \/ arith = Mod r) then i2 <> 0 else T) /\
     MEM arith [Add; Sub; Mul; Div TowardsZero; Div RoundDown;
                Mod TowardsZero; Mod RoundDown] /\
     H ==>> Q (Val (Litv (IntLit (case arith of
                                  | Add => i1 + i2
                                  | Sub => i1 - i2
                                  | Mul => i1 * i2
                                  | Div RoundDown => i1 / i2
                                  | Mod RoundDown => i1 % i2
                                  | Div TowardsZero => i1 quot i2
                                  | Mod TowardsZero => i1 rem i2
                                  | _   => 0)))) /\
     Q =~v> POST_F) -/
def app_arith (op : arith) (i j : Int) (H : hprop) (Q : res → hprop) :=
  ((∃ r, op = .Div r ∨ op = .Mod r) → j ≠ 0) ∧
    op ∈ [.Add, .Sub, .Mul, .Div TowardsZero, .Div RoundDown, .Mod TowardsZero, .Mod RoundDown] ∧
    (H ⟹ₕ Q (Val (Litv (IntLit (match op with
      | .Add => i + j
      | .Sub => i - j
      | .Mul => i * j
      | .Div .RoundDown => int_div i j
      | .Mod .RoundDown => int_mod i j
      | .Div .TowardsZero => int_quot i j
      | .Mod .TowardsZero => int_rem i j
      | _ => 0))))) ∧ SEP_IMPPOSTv_inv Q POST_F
/- HOL4: Definition app_int_cmp_def:
  app_int_cmp cmp i1 i2 H Q =
    (H ==>> Q (Val (Boolv (int_cmp cmp i1 i2)))) -/
def app_int_cmp (op : opb) (i j : Int) (H : set (set α)) (Q : res → set (set α)) :=
  H ⟹ₕ Q (Val (Boolv (int_cmp op i j)))
/- HOL4: Definition app_equality_def:
  app_equality v1 v2 H Q =
    (no_closures v1 /\ no_closures v2 /\
     types_match v1 v2 /\
     H ==>> Q (Val (Boolv (v1 = v2)))) -/
def app_equality (x y : v) (H : set (set α)) (Q : res → set (set α)) :=
  no_closures x ∧ no_closures y ∧ types_match x y ∧ (H ⟹ₕ Q (Val (Boolv (x = y))))
/- HOL4: Definition app_ptr_eq_def:
  app_ptr_eq v1 v2 H Q =
    (no_closures v1 /\ no_closures v2 /\
     types_match v1 v2 /\
     !b. (b ==> v1 = v2) ==>
         H ==>> Q (Val (Boolv b))) -/
def app_ptr_eq (x y : v) (H : set (set α)) (Q : res → set (set α)) :=
  no_closures x ∧ no_closures y ∧ types_match x y ∧ ∀ b : Prop, (b → x = y) → (H ⟹ₕ Q (Val (Boolv b)))
/- HOL4: Definition app_fptoword_def:
   app_fptoword fp H Q =
   (H ==>> Q (Val (Litv (Word64 fp)))) -/
def app_fptoword (w : word64) (H : set (set α)) (Q : res → set (set α)) :=
  H ⟹ₕ Q (Val (Litv (Word64 w)))
/- HOL4: Definition app_fpfromword_def:
 app_fpfromword w H Q =
 (H ==>> Q (Val (Litv (Float64 w)))) -/
def app_fpfromword (w : word64) (H : set (set α)) (Q : res → set (set α)) :=
  H ⟹ₕ Q (Val (Litv (Float64 w)))
/- HOL4: Definition app_ffi_def:
  app_ffi ffi_index c a H Q =
    ((?conf ws frame s u ns events.
         MEM ffi_index ns /\
         c = Litv(StrLit(implode (MAP (CHR o w2n) conf))) /\
         (H ==>> frame * W8ARRAY a ws * one (FFI_part s u ns events) *
                 cond (~MEM «» ns)) /\
         (case u ffi_index conf ws s of
            SOME(FFIreturn vs s') =>
             (frame * W8ARRAY a vs * one (FFI_part s' u ns
                 (events ++ [IO_event (ExtCall ffi_index) conf (ZIP (ws, vs))])) *
              cond (~MEM «» ns)) ==>> Q (Val (Conv NONE []))
          | SOME(FFIdiverge) =>
             (frame * W8ARRAY a ws * one (FFI_part s u ns events) *
              cond (~MEM «» ns)) ==>> Q (FFIDiv ffi_index conf ws)
          | NONE => F))) -/
def app_ffi (n : mlstring) (c a : v) (H : hprop) (Q : res → hprop) :=
  ∃ (conf ws : List word8), ∃ frame s u ns events, n ∈ ns ∧
    c = Litv (StrLit (implode (conf.map fun w => CHR w.toNat))) ∧
    (H ⟹ₕ frame ⋆ₕ W8ARRAY a ws ⋆ₕ one (FFI_part s u ns events) ⋆ₕ set_sep.cond (implode [] ∉ ns)) ∧
    match u n conf ws s with
    | some (.FFIreturn vs t) =>
      frame ⋆ₕ W8ARRAY a vs ⋆ₕ one (FFI_part t u ns (events ++ [IO_event (ExtCall n) conf (ZIP (ws,vs))]))
        ⋆ₕ set_sep.cond (implode [] ∉ ns) ⟹ₕ Q (Val (Conv none []))
    | some .FFIdiverge =>
      frame ⋆ₕ W8ARRAY a ws ⋆ₕ one (FFI_part s u ns events) ⋆ₕ set_sep.cond (implode [] ∉ ns) ⟹ₕ Q (FFIDiv n conf ws)
    | none => False

/- HOL4: Definition cf_lit_def:
  cf_lit l = \env: v sem_env. local (\H Q.
    H ==>> Q (Val (Litv l))) -/
def cf_lit (l : lit) : Formula := fun _ => cfHeaps.local fun H Q => H ⟹ₕ Q (Val (Litv l))
/- HOL4: Definition cf_con_def:
  cf_con cn args = \env. local (\H Q.
    (?argsv cv.
       do_con_check env.c cn (LENGTH args) /\
       (build_conv env.c cn argsv = SOME cv) /\
       (exp2v_list env args = SOME argsv) /\
       H ==>> Q (Val cv))) -/
def cf_con (n : Option («namespace».id modN conN)) (xs : List exp) : Formula :=
  fun e => cfHeaps.local fun H Q => ∃ ys z, do_con_check e.c n xs.length ∧
    build_conv e.c n ys = some z ∧ exp2v_list e xs = some ys ∧ (H ⟹ₕ Q (Val z))
/- HOL4: Definition cf_var_def:
  cf_var name = \env. local (\H Q.
    (?v.
       nsLookup env.v name = SOME v /\
       H ==>> Q (Val v))) -/
def cf_var (n : «namespace».id modN varN) : Formula :=
  fun e => cfHeaps.local fun H Q => ∃ x, nsLookup e.v n = some x ∧ (H ⟹ₕ Q (Val x))
/- HOL4: Definition cf_let_def:
  cf_let n F1 F2 = \env. local (\H Q.
    ?Q'. (F1 env H Q' /\ Q' =~v> Q) /\
         (!xv. F2 (env with <| v := nsOptBind n xv env.v |>) (Q' (Val xv)) Q)) -/
def cf_let (n : Option varN) (F G : Formula) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ R, (F e H R ∧ SEP_IMPPOSTv_inv R Q) ∧ ∀ x, G {e with v := nsOptBind n x e.v} (R (Val x)) Q
/- HOL4: Definition cf_app_def:
  cf_app (p:'ffi ffi_proj) f args = \env. local (\H Q.
    ?fv argsv.
      exp2v env f = SOME fv /\
      exp2v_list env args = SOME argsv /\
      app (p:'ffi ffi_proj) fv argsv H Q) -/
def cf_app (p : ffi_proj φ) (f : exp) (xs : List exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ g ys, exp2v e f = some g ∧ exp2v_list e xs = some ys ∧ app p g ys H Q
/- HOL4: Definition cf_fun_def:
  cf_fun (p:'ffi ffi_proj) f ns F1 F2 = \env. local (\H Q.
    !fv.
      curried (p:'ffi ffi_proj) (LENGTH ns) fv /\
      (!xvs H' Q'.
        LENGTH xvs = LENGTH ns ==>
        F1 (extend_env ns xvs env) H' Q' ==>
        app (p:'ffi ffi_proj) fv xvs H' Q')
      ==>
      F2 (env with v := nsBind f fv env.v) H Q) -/
def cf_fun (p : ffi_proj φ) (n : varN) (ns : List varN) (F G : Formula) : Formula :=
  fun e => cfHeaps.local fun H Q =>
    ∀ f, curried p ns.length f ∧
      (∀ (xs : List v) J R, xs.length = ns.length → F (extend_env ns xs e) J R → app p f xs J R) →
      G {e with v := nsBind n f e.v} H Q
/- HOL4: Definition fun_rec_aux_def:
  fun_rec_aux (p:'ffi ffi_proj) fs fvs [] [] [] F2 env H Q =
    (F2 (extend_env_rec fs fvs [] [] env) H Q) /\
  fun_rec_aux (p:'ffi ffi_proj) fs fvs (ns::ns_acc) (fv::fv_acc) (Fbody::Fs) F2 env H Q =
    (curried (p:'ffi ffi_proj) (LENGTH ns) fv /\
     (!xvs H' Q'.
        LENGTH xvs = LENGTH ns ==>
        Fbody (extend_env_rec fs fvs ns xvs env) H' Q' ==>
        app (p:'ffi ffi_proj) fv xvs H' Q')
     ==>
     (fun_rec_aux (p:'ffi ffi_proj) fs fvs ns_acc fv_acc Fs F2 env H Q)) /\
  fun_rec_aux _ _ _ _ _ _ _ _ _ _ = F -/
def fun_rec_aux (p : ffi_proj φ) (fs : List varN) (vs : List v) :
    List (List varN) → List v → List Formula →
    (sem_env v → α → β → Prop) → sem_env v → α → β → Prop
  | [], [], [], G, e, H, Q => G (extend_env_rec fs vs [] [] e) H Q
  | ns::nss, f::gs, F::Fs, G, e, H, Q =>
    curried p ns.length f ∧
      (∀ (xs : List v) J R, xs.length = ns.length → F (extend_env_rec fs vs ns xs e) J R → app p f xs J R) →
    fun_rec_aux p fs vs nss gs Fs G e H Q
  | _, _, _, _, _, _, _ => False
/- HOL4: Definition cf_fun_rec_def:
  cf_fun_rec (p:'ffi ffi_proj) fs_Fs F2 = \env. local (\H Q.
    let fs = MAP (\ (f: (mlstring # mlstring list # exp), _). f) fs_Fs in
    let Fs = MAP (\ (_, F). F) fs_Fs in
    let f_names = MAP (\ (f,_,_). f) fs in
    let f_args = MAP (\ (_,ns,_). ns) fs in
    !(fvs: v list).
      LENGTH fvs = LENGTH fs ==>
      ALL_DISTINCT f_names /\
      fun_rec_aux (p:'ffi ffi_proj) f_names fvs f_args fvs Fs F2 env H Q) -/
def cf_fun_rec (p : ffi_proj φ) (fs : List (Group × Formula)) (G : Formula) : Formula :=
  fun e => cfHeaps.local fun H Q =>
    let ns := fs.map fun z => z.1.1
    ∀ vs : List v, vs.length = fs.length → ALL_DISTINCT ns ∧
      fun_rec_aux p ns vs (fs.map fun z => z.1.2.1) vs (fs.map Prod.snd) G e H Q
/- HOL4: Definition cf_aalloc_empty_def:
  cf_aalloc_empty xu = \env. local (\H Q.
    exp2v env xu = SOME (Conv NONE []) /\
    app_aalloc (&0) (Litv (IntLit &0)) H Q) -/
def cf_aalloc_empty (x : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  exp2v e x = some (Conv none []) ∧ app_aalloc 0 (Litv (IntLit 0)) H Q
/- HOL4: Definition cf_arith_def:
  cf_arith arith x1 x2 = \env. local (\H Q.
    ?i1 i2.
      exp2v env x1 = SOME (Litv (IntLit i1)) /\
      exp2v env x2 = SOME (Litv (IntLit i2)) /\
      app_arith arith i1 i2 H Q) -/
def cf_arith (op : arith) (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some (Litv (IntLit y0)) ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    app_arith op y0 y1 H Q
/- HOL4: Definition cf_int_cmp_def:
  cf_int_cmp cmp x1 x2 = \env. local (\H Q.
    ?i1 i2.
      exp2v env x1 = SOME (Litv (IntLit i1)) /\
      exp2v env x2 = SOME (Litv (IntLit i2)) /\
      app_int_cmp cmp i1 i2 H Q) -/
def cf_int_cmp (op : opb) (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some (Litv (IntLit y0)) ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    app_int_cmp op y0 y1 H Q
/- HOL4: Definition cf_equality_def:
  cf_equality x1 x2 = \env. local (\H Q.
    ?v1 v2.
      exp2v env x1 = SOME v1 /\
      exp2v env x2 = SOME v2 /\
      app_equality v1 v2 H Q) -/
def cf_equality (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some y1 ∧
    app_equality y0 y1 H Q
/- HOL4: Definition cf_ptr_eq_def:
  cf_ptr_eq x1 x2 = \env. local (\H Q.
    ?v1 v2.
      exp2v env x1 = SOME v1 /\
      exp2v env x2 = SOME v2 /\
      app_ptr_eq v1 v2 H Q) -/
def cf_ptr_eq (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some y1 ∧
    app_ptr_eq y0 y1 H Q
/- HOL4: Definition cf_ref_def:
  cf_ref x = \env. local (\H Q.
    ?xv.
      exp2v env x = SOME xv /\
      app_ref xv H Q) -/
def cf_ref (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some y0 ∧
    app_ref y0 H Q
/- HOL4: Definition cf_assign_def:
  cf_assign r x = \env. local (\H Q.
    ?rv xv.
      exp2v env r = SOME rv /\
      exp2v env x = SOME xv /\
      app_assign rv xv H Q) -/
def cf_assign (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some y1 ∧
    app_assign y0 y1 H Q
/- HOL4: Definition cf_deref_def:
  cf_deref r = \env. local (\H Q.
    ?rv.
      exp2v env r = SOME rv /\
      app_deref rv H Q) -/
def cf_deref (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some y0 ∧
    app_deref y0 H Q
/- HOL4: Definition cf_aalloc_def:
  cf_aalloc xn xv = \env. local (\H Q.
    ?n v.
      exp2v env xn = SOME (Litv (IntLit n)) /\
      exp2v env xv = SOME v /\
      app_aalloc n v H Q) -/
def cf_aalloc (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some (Litv (IntLit y0)) ∧
    exp2v e x1 = some y1 ∧
    app_aalloc y0 y1 H Q
/- HOL4: Definition cf_asub_def:
  cf_asub xa xi = \env. local (\H Q.
    ?a i.
      exp2v env xa = SOME a /\
      exp2v env xi = SOME (Litv (IntLit i)) /\
      app_asub a i H Q) -/
def cf_asub (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    app_asub y0 y1 H Q
/- HOL4: Definition cf_alength_def:
  cf_alength xa = \env. local (\H Q.
    ?a.
      exp2v env xa = SOME a /\
      app_alength a H Q) -/
def cf_alength (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some y0 ∧
    app_alength y0 H Q
/- HOL4: Definition cf_aupdate_def:
  cf_aupdate xa xi xv = \env. local (\H Q.
    ?a i v.
      exp2v env xa = SOME a /\
      exp2v env xi = SOME (Litv (IntLit i)) /\
      exp2v env xv = SOME v /\
      app_aupdate a i v H Q) -/
def cf_aupdate (x0 x1 x2 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1 y2, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    exp2v e x2 = some y2 ∧
    app_aupdate y0 y1 y2 H Q
/- HOL4: Definition cf_aw8alloc_def:
  cf_aw8alloc xn xw = \env. local (\H Q.
    ?n w.
      exp2v env xn = SOME (Litv (IntLit n)) /\
      exp2v env xw = SOME (Litv (Word8 w)) /\
      app_aw8alloc n w H Q) -/
def cf_aw8alloc (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some (Litv (IntLit y0)) ∧
    exp2v e x1 = some (Litv (Word8 y1)) ∧
    app_aw8alloc y0 y1 H Q
/- HOL4: Definition cf_aw8sub_def:
  cf_aw8sub xa xi = \env. local (\H Q.
    ?a i.
      exp2v env xa = SOME a /\
      exp2v env xi = SOME (Litv (IntLit i)) /\
      app_aw8sub a i H Q) -/
def cf_aw8sub (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    app_aw8sub y0 y1 H Q
/- HOL4: Definition cf_aw8subbit_def:
  cf_aw8subbit xa xi = \env. local (\H Q.
    ?a i.
      exp2v env xa = SOME a /\
      exp2v env xi = SOME (Litv (IntLit i)) /\
      app_aw8subbit a i H Q) -/
def cf_aw8subbit (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    app_aw8subbit y0 y1 H Q
/- HOL4: Definition cf_aw8length_def:
  cf_aw8length xa = \env. local (\H Q.
    ?a.
      exp2v env xa = SOME a /\
      app_aw8length a H Q) -/
def cf_aw8length (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some y0 ∧
    app_aw8length y0 H Q
/- HOL4: Definition cf_aw8update_def:
  cf_aw8update xa xi xw = \env. local (\H Q.
    ?a i w.
      exp2v env xa = SOME a /\
      exp2v env xi = SOME (Litv (IntLit i)) /\
      exp2v env xw = SOME (Litv (Word8 w)) /\
      app_aw8update a i w H Q) -/
def cf_aw8update (x0 x1 x2 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1 y2, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    exp2v e x2 = some (Litv (Word8 y2)) ∧
    app_aw8update y0 y1 y2 H Q
/- HOL4: Definition cf_aw8updatebit_def:
  cf_aw8updatebit xa xi xb = \env. local (\H Q.
    ?a i b.
      exp2v env xa = SOME a /\
      exp2v env xi = SOME (Litv (IntLit i)) /\
      exp2v env xb = SOME (Boolv b) /\
      app_aw8updatebit a i b H Q) -/
def cf_aw8updatebit (x0 x1 x2 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1 y2, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    exp2v e x2 = some (Boolv y2) ∧
    app_aw8updatebit y0 y1 y2 H Q
/- HOL4: Definition cf_copyaw8aw8_def:
  cf_copyaw8aw8 xs xso xl xd xdo = \env. local (\H Q.
    ?s so l d do'.
      exp2v env xs = SOME s /\
      exp2v env xd = SOME d /\
      exp2v env xl = SOME (Litv (IntLit l)) /\
      exp2v env xso = SOME (Litv (IntLit so)) /\
      exp2v env xdo = SOME (Litv (IntLit do')) /\
      app_copyaw8aw8 s so l d do' H Q) -/
def cf_copyaw8aw8 (x0 x1 x2 x3 x4 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1 y2 y3 y4, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    exp2v e x2 = some (Litv (IntLit y2)) ∧
    exp2v e x3 = some y3 ∧
    exp2v e x4 = some (Litv (IntLit y4)) ∧
    app_copyaw8aw8 y0 y1 y2 y3 y4 H Q
/- HOL4: Definition cf_copystraw8_def:
  cf_copystraw8 xs xso xl xd xdo = \env. local (\H Q.
    ?s so l d do'.
      exp2v env xs = SOME (Litv (StrLit s)) /\
      exp2v env xd = SOME d /\
      exp2v env xl = SOME (Litv (IntLit l)) /\
      exp2v env xso = SOME (Litv (IntLit so)) /\
      exp2v env xdo = SOME (Litv (IntLit do')) /\
      app_copystraw8 s so l d do' H Q) -/
def cf_copystraw8 (x0 x1 x2 x3 x4 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1 y2 y3 y4, exp2v e x0 = some (Litv (StrLit y0)) ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    exp2v e x2 = some (Litv (IntLit y2)) ∧
    exp2v e x3 = some y3 ∧
    exp2v e x4 = some (Litv (IntLit y4)) ∧
    app_copystraw8 y0 y1 y2 y3 y4 H Q
/- HOL4: Definition cf_copyaw8str_def:
  cf_copyaw8str xs xso xl = \env. local (\H Q.
    ?s so l.
      exp2v env xs = SOME s /\
      exp2v env xso = SOME (Litv (IntLit so)) /\
      exp2v env xl = SOME (Litv (IntLit l)) /\
      app_copyaw8str s so l H Q) -/
def cf_copyaw8str (x0 x1 x2 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1 y2, exp2v e x0 = some y0 ∧
    exp2v e x1 = some (Litv (IntLit y1)) ∧
    exp2v e x2 = some (Litv (IntLit y2)) ∧
    app_copyaw8str y0 y1 y2 H Q
/- HOL4: Definition cf_xoraw8str_def:
  cf_xoraw8str xs xd = \env. local (\H Q.
    ?s d.
      exp2v env xs = SOME (Litv (StrLit s)) /\
      exp2v env xd = SOME d /\
      app_xoraw8str s d H Q) -/
def cf_xoraw8str (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some (Litv (StrLit y0)) ∧
    exp2v e x1 = some y1 ∧
    app_xoraw8str y0 y1 H Q
/- HOL4: Definition cf_wordFromInt_W8_def:
  cf_wordFromInt_W8 xi = \env. local (\H Q.
    ?i.
      exp2v env xi = SOME (Litv (IntLit i)) /\
      app_wordFromInt_W8 i H Q) -/
def cf_wordFromInt_W8 (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some (Litv (IntLit y0)) ∧
    app_wordFromInt_W8 y0 H Q
/- HOL4: Definition cf_wordFromInt_W64_def:
  cf_wordFromInt_W64 xi = \env. local (\H Q.
    ?i.
      exp2v env xi = SOME (Litv (IntLit i)) /\
      app_wordFromInt_W64 i H Q) -/
def cf_wordFromInt_W64 (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some (Litv (IntLit y0)) ∧
    app_wordFromInt_W64 y0 H Q
/- HOL4: Definition cf_wordToInt_W8_def:
  cf_wordToInt_W8 xw = \env. local (\H Q.
    ?w.
      exp2v env xw = SOME (Litv (Word8 w)) /\
      app_wordToInt w H Q) -/
def cf_wordToInt_W8 (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some (Litv (Word8 y0)) ∧
    app_wordToInt y0 H Q
/- HOL4: Definition cf_wordToInt_W64_def:
  cf_wordToInt_W64 xw = \env. local (\H Q.
    ?w.
      exp2v env xw = SOME (Litv (Word64 w)) /\
      app_wordToInt w H Q) -/
def cf_wordToInt_W64 (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some (Litv (Word64 y0)) ∧
    app_wordToInt y0 H Q
/- HOL4: Definition cf_fptoword_def:
 cf_fptoword xd = λ env. local ( λ H Q.
   ∃ fp.
   exp2v env xd = SOME (Litv (Float64 fp)) ∧
   app_fptoword fp H Q) -/
def cf_fptoword (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some (Litv (Float64 y0)) ∧
    app_fptoword y0 H Q
/- HOL4: Definition cf_fpfromword_def:
 cf_fpfromword xw = λ env. local (λ H Q.
   ∃ w.
   exp2v env xw = SOME (Litv (Word64 w)) ∧
   app_fpfromword w H Q) -/
def cf_fpfromword (x0 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0, exp2v e x0 = some (Litv (Word64 y0)) ∧
    app_fpfromword y0 H Q
/- HOL4: Definition cf_ffi_def:
  cf_ffi ffi_index c r = \env. local (\H Q.
    ?conf rv.
      exp2v env r = SOME rv /\
      exp2v env c = SOME conf /\
      app_ffi ffi_index conf rv H Q) -/
def cf_ffi (op : mlstring) (x0 x1 : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y0 y1, exp2v e x0 = some y0 ∧
    exp2v e x1 = some y1 ∧
    app_ffi op y0 y1 H Q

/- HOL4: Definition cf_log_def:
  cf_log lop e1 cf2 = \env. local (\H Q.
    ?v b.
      exp2v env e1 = SOME v /\
      BOOL b v /\
      (case (lop, b) of
           (Andalso, T) => cf2 env H Q
         | (Orelse,  F) => cf2 env H Q
         | (Orelse,  T) => (H ==>> Q (Val v))
         | (Andalso, F) => (H ==>> Q (Val v)))) -/
def cf_log (op : lop) (x : exp) (F : Formula) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y b, exp2v e x = some y ∧ ml_translator.BOOL b y ∧
    if (op = Andalso ↔ b) then F e H Q else H ⟹ₕ Q (Val y)
/- HOL4: Definition cf_if_def:
  cf_if cond cf1 cf2 = \env. local (\H Q.
    ?condv b.
      exp2v env cond = SOME condv /\
      BOOL b condv /\
      (b = T ==> cf1 env H Q) /\
      (b = F ==> cf2 env H Q)) -/
def cf_if (x : exp) (F G : Formula) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y b, exp2v e x = some y ∧ ml_translator.BOOL b y ∧ (b → F e H Q) ∧ (¬b → G e H Q)
/- HOL4: Definition cf_match_def:
  cf_match e rows = \env. local (\H Q.
    ?v.
      exp2v env e = SOME v /\
      cf_cases v bind_exn_v rows env H Q) -/
def cf_match (x : exp) (rs : List (pat × Formula)) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y, exp2v e x = some y ∧ cf_cases y bind_exn_v rs e H Q
/- HOL4: Definition cf_raise_def:
  cf_raise e = \env. local (\H Q.
    ?v.
      exp2v env e = SOME v /\
      H ==>> Q (Exn v)) -/
def cf_raise (x : exp) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ y, exp2v e x = some y ∧ (H ⟹ₕ Q (Exn y))
/- HOL4: Definition cf_handle_def:
  cf_handle Fe rows = \env. local (\H Q.
    ?Q'.
      (Fe env H Q' /\ Q' =~e> Q) /\
      (!ev. cf_cases ev ev rows env (Q' (Exn ev)) Q)) -/
def cf_handle (F : Formula) (rs : List (pat × Formula)) : Formula := fun e => cfHeaps.local fun H Q =>
  ∃ R, (F e H R ∧ SEP_IMPPOSTe_inv R Q) ∧ ∀ x, cf_cases x x rs e (R (Exn x)) Q

namespace Aux
theorem body_lt (x y : exp) (h : Fun_body x = some y) : sizeOf y < sizeOf x := by
  cases x <;> try contradiction
  case Fun n b =>
    simp only [Fun_body] at h
    cases t : Fun_body b with
    | none => simp [t] at h; subst y; simp; omega
    | some a =>
      have := body_lt b a t
      simp [t] at h
      subst y
      simp; omega
  all_goals simp [Fun_body] at h
termination_by sizeOf x

theorem group_lt {fs : List (varN × varN × exp)} {g : Group}
    (h : g ∈ letrec_pull_params fs) : sizeOf g.2.2 < sizeOf fs := by
  obtain ⟨⟨f,n,b⟩,hm,rfl⟩ := List.mem_map.mp h
  have := List.sizeOf_lt_of_mem hm
  cases t : Fun_body b with
  | none => simp_all; omega
  | some a => have := body_lt b a t; simp_all; omega
end Aux

set_option maxHeartbeats 3000000 in
/- HOL4: Definition cf_def:
  cf (p:'ffi ffi_proj) (Lit l) = cf_lit l /\
  cf (p:'ffi ffi_proj) (Con opt args) = cf_con opt args /\
  cf (p:'ffi ffi_proj) (Var name) = cf_var name /\
  cf (p:'ffi ffi_proj) (Let opt e1 e2) =
    (if is_bound_Fun opt e1 then
       (case Fun_body e1 of
          | SOME body =>
            cf_fun (p:'ffi ffi_proj) (THE opt) (Fun_params e1)
              (cf (p:'ffi ffi_proj) body) (cf (p:'ffi ffi_proj) e2)
          | NONE => cf_bottom)
     else
       cf_let opt (cf (p:'ffi ffi_proj) e1) (cf (p:'ffi ffi_proj) e2)) /\
  cf (p:'ffi ffi_proj) (Letrec funs e) =
    (cf_fun_rec (p:'ffi ffi_proj)
       (MAP (\x. (x, cf p (SND (SND x)))) (letrec_pull_params funs))
       (cf (p:'ffi ffi_proj) e)) /\
  cf (p:'ffi ffi_proj) (App op args) =
    (case op of
        | Arith arith IntT =>
          (case args of
            | [x1; x2] => cf_arith arith x1 x2
            | _ => cf_bottom)
        | Test (Compare cmp) IntT =>
          (case args of
            | [x1; x2] => cf_int_cmp cmp x1 x2
            | _ => cf_bottom)
        | PtrEq =>
          (case args of
            | [x1; x2] => cf_ptr_eq x1 x2
            | _ => cf_bottom)
        | Equality =>
          (case args of
            | [x1; x2] => cf_equality x1 x2
            | _ => cf_bottom)
        | Opapp =>
          (case dest_opapp (App op args) of
            | SOME (f, xs) => cf_app (p:'ffi ffi_proj) f xs
            | NONE => cf_bottom)
        | Opref =>
          (case args of
             | [x] => cf_ref x
             | _ => cf_bottom)
        | Opassign =>
          (case args of
             | [r; x] => cf_assign r x
             | _ => cf_bottom)
        | Opderef =>
          (case args of
             | [r] => cf_deref r
             | _ => cf_bottom)
        | Aalloc =>
          (case args of
            | [n; v] => cf_aalloc n v
            | _ => cf_bottom)
        | AallocEmpty =>
          (case args of
            | [u] => cf_aalloc_empty u
            | _ => cf_bottom)
        | Asub =>
          (case args of
            | [l; n] => cf_asub l n
            | _ => cf_bottom)
        | Asub_unsafe =>
          (case args of
            | [l; n] => cf_asub l n
            | _ => cf_bottom)
        | Alength =>
          (case args of
            | [l] => cf_alength l
            | _ => cf_bottom)
        | Aupdate =>
          (case args of
            | [l; n; v] => cf_aupdate l n v
            | _ => cf_bottom)
        | Aupdate_unsafe =>
          (case args of
            | [l; n; v] => cf_aupdate l n v
            | _ => cf_bottom)
        | Aw8alloc =>
          (case args of
             | [n; w] => cf_aw8alloc n w
             | _ => cf_bottom)
        | Aw8sub =>
          (case args of
             | [l; n] => cf_aw8sub l n
             | _ => cf_bottom)
        | Aw8sub_unsafe =>
          (case args of
             | [l; n] => cf_aw8sub l n
             | _ => cf_bottom)
        | Aw8subBit =>
          (case args of
             | [l; n] => cf_aw8subbit l n
             | _ => cf_bottom)
        | Aw8subBit_unsafe =>
          (case args of
             | [l; n] => cf_aw8subbit l n
             | _ => cf_bottom)
        | Aw8length =>
          (case args of
             | [l] => cf_aw8length l
             | _ => cf_bottom)
        | Aw8update =>
          (case args of
             | [l; n; w] => cf_aw8update l n w
             | _ => cf_bottom)
        | Aw8update_unsafe =>
          (case args of
             | [l; n; w] => cf_aw8update l n w
             | _ => cf_bottom)
        | Aw8updateBit =>
          (case args of
             | [l; n; b] => cf_aw8updatebit l n b
             | _ => cf_bottom)
        | Aw8updateBit_unsafe =>
          (case args of
             | [l; n; b] => cf_aw8updatebit l n b
             | _ => cf_bottom)
        | CopyAw8Aw8 =>
          (case args of
             | [s; so; l; d; do'] => cf_copyaw8aw8 s so l d do'
             | _ => cf_bottom)
        | CopyStrAw8 =>
          (case args of
             | [s; so; l; d; do'] => cf_copystraw8 s so l d do'
             | _ => cf_bottom)
        | CopyAw8Str =>
          (case args of
             | [s; so; l] => cf_copyaw8str s so l
             | _ => cf_bottom)
        | XorAw8Str_unsafe =>
          (case args of
             | [d; s] => cf_xoraw8str s d
             | _ => cf_bottom)
        | FromTo IntT (WordT W8) =>
          (case args of
             | [i] => cf_wordFromInt_W8 i
             | _ => cf_bottom)
        | FromTo IntT (WordT W64) =>
          (case args of
             | [i] => cf_wordFromInt_W64 i
             | _ => cf_bottom)
        | FromTo (WordT W8) IntT =>
          (case args of
             | [w] => cf_wordToInt_W8 w
             | _ => cf_bottom)
        | FromTo (WordT W64) IntT =>
          (case args of
             | [w] => cf_wordToInt_W64 w
             | _ => cf_bottom)
        | FFI ffi_index =>
          (case args of
             | [c;w] => cf_ffi ffi_index c w
             | _ => cf_bottom)
        | FromTo (WordT W64) Float64T =>
          (case args of
             | [w] => cf_fpfromword w
             | _ => cf_bottom)
        | FromTo Float64T (WordT W64) =>
          (case args of
             | [w] => cf_fptoword w
             | _ => cf_bottom)
        | _ => cf_bottom) /\
  cf (p:'ffi ffi_proj) (Log lop e1 e2) =
    cf_log lop e1 (cf p e2) /\
  cf (p:'ffi ffi_proj) (If cond e1 e2) =
    cf_if cond (cf p e1) (cf p e2) /\
  cf (p:'ffi ffi_proj) (Mat e branches) =
    cf_match e (MAP (\b. (FST b, cf p (SND b))) branches) /\
  cf (p:'ffi ffi_proj) (Raise e) = cf_raise e /\
  cf (p:'ffi ffi_proj) (Handle e branches) =
    cf_handle (cf p e) (MAP (\b. (FST b, cf p (SND b))) branches) /\
  cf (p:'ffi ffi_proj) (Lannot e _) = cf p e /\
  cf (p:'ffi ffi_proj) (Tannot e _) = cf p e /\
  cf _ _ = cf_bottom -/
def cf (p : ffi_proj φ) : exp → Formula
  | .Lit l => cf_lit l
  | .Con n xs => cf_con n xs
  | .Ident n => cf_var n
  | .Let n a b =>
    if is_bound_Fun n a then
      match h : Fun_body a with
      | some t => cf_fun p (THE n) (Fun_params a) (cf p t) (cf p b)
      | none => cf_bottom
    else cf_let n (cf p a) (cf p b)
  | .Letrec fs b => cf_fun_rec p ((letrec_pull_params fs).attach.map fun g => (g.val,cf p g.val.2.2)) (cf p b)
  | .App op xs =>
    match op, xs with
    | .Arith a IntT, [x1, x2] => cf_arith a x1 x2
    | .Test (Compare cmp) IntT, [x1, x2] => cf_int_cmp cmp x1 x2
    | .PtrEq, [x1, x2] => cf_ptr_eq x1 x2
    | .Equality, [x1, x2] => cf_equality x1 x2
    | .Opref, [x] => cf_ref x
    | .Opassign, [r, x] => cf_assign r x
    | .Opderef, [r] => cf_deref r
    | .Aalloc, [n, v] => cf_aalloc n v
    | .AallocEmpty, [u] => cf_aalloc_empty u
    | .Asub, [l, n] => cf_asub l n
    | .Asub_unsafe, [l, n] => cf_asub l n
    | .Alength, [l] => cf_alength l
    | .Aupdate, [l, n, v] => cf_aupdate l n v
    | .Aupdate_unsafe, [l, n, v] => cf_aupdate l n v
    | .Aw8alloc, [n, w] => cf_aw8alloc n w
    | .Aw8sub, [l, n] => cf_aw8sub l n
    | .Aw8sub_unsafe, [l, n] => cf_aw8sub l n
    | .Aw8subBit, [l, n] => cf_aw8subbit l n
    | .Aw8subBit_unsafe, [l, n] => cf_aw8subbit l n
    | .Aw8length, [l] => cf_aw8length l
    | .Aw8update, [l, n, w] => cf_aw8update l n w
    | .Aw8update_unsafe, [l, n, w] => cf_aw8update l n w
    | .Aw8updateBit, [l, n, b] => cf_aw8updatebit l n b
    | .Aw8updateBit_unsafe, [l, n, b] => cf_aw8updatebit l n b
    | .CopyAw8Aw8, [s, so, l, d, do'] => cf_copyaw8aw8 s so l d do'
    | .CopyStrAw8, [s, so, l, d, do'] => cf_copystraw8 s so l d do'
    | .CopyAw8Str, [s, so, l] => cf_copyaw8str s so l
    | .XorAw8Str_unsafe, [d, s] => cf_xoraw8str s d
    | .FromTo IntT (WordT W8), [i] => cf_wordFromInt_W8 i
    | .FromTo IntT (WordT W64), [i] => cf_wordFromInt_W64 i
    | .FromTo (WordT W8) IntT, [w] => cf_wordToInt_W8 w
    | .FromTo (WordT W64) IntT, [w] => cf_wordToInt_W64 w
    | .FFI ffi_index, [c,w] => cf_ffi ffi_index c w
    | .FromTo (WordT W64) Float64T, [w] => cf_fpfromword w
    | .FromTo Float64T (WordT W64), [w] => cf_fptoword w
    | .Opapp, _ => match dest_opapp (App op xs) with
      | some (f,ys) => cf_app p f ys
      | none => cf_bottom
    | _, _ => cf_bottom
  | .Log op a b => cf_log op a (cf p b)
  | .If x a b => cf_if x (cf p a) (cf p b)
  | .Mat a rs => cf_match a (rs.map fun z => (z.1,cf p z.2))
  | .Raise a => cf_raise a
  | .Handle a rs => cf_handle (cf p a) (rs.map fun z => (z.1,cf p z.2))
  | .Lannot a _ | .Tannot a _ => cf p a
  | _ => cf_bottom
termination_by a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have := Aux.body_lt _ _ h; omega
  · have := Aux.group_lt g.property; omega
  all_goals
    rename_i hm
    have := List.sizeOf_lt_of_mem hm
    cases z; simp_all; omega

/- HOL4: !e f args. dest_opapp e = SOME (f, args) ==> args <> [] -/
theorem dest_opapp_not_empty_arglist : ∀ e f args, dest_opapp e = some (f, args) → args ≠ [] := by
  intro e f args h
  cases e <;> try simp [dest_opapp] at h
  case App op es =>
    cases op <;> try simp [dest_opapp] at h
    cases es with
    | nil => simp [dest_opapp] at h
    | cons g rest =>
      cases rest with
      | nil => simp [dest_opapp] at h
      | cons x tail =>
        cases tail with
        | nil =>
          cases hd : dest_opapp g with
          | none =>
            have hh : g = f ∧ [x] = args := by simpa [dest_opapp, hd] using h
            have heq : args = [x] := hh.2.symm
            simp [heq]
          | some pair =>
            cases pair with
            | mk f' ys =>
              have hh : f' = f ∧ ys ++ [x] = args := by simpa [dest_opapp, hd] using h
              have heq : args = ys ++ [x] := hh.2.symm
              simp [heq]
        | cons _ _ => simp [dest_opapp] at h

/- HOL4: !e e'. Fun_body e = SOME e' ==> exp_size e' < exp_size e -/
theorem Fun_body_exp_size : ∀ e e', Fun_body e = some e' → exp_size e' < exp_size e := by
  intro x y h
  cases x <;> try simp [Fun_body] at h
  rename_i n b
  rw [exp_size]
  cases t : Fun_body b with
  | none => simp [t] at h; subst y; omega
  | some a =>
    have := Fun_body_exp_size b a t
    simp [t] at h
    subst y
    omega
termination_by x => sizeOf x

/- HOL4: !opt e. is_bound_Fun opt e ==> (?n body. e = Fun n body) -/
theorem is_bound_Fun_unfold : ∀ opt e, is_bound_Fun opt e → ∃ n body, e = Fun n body := by
  intro opt e h
  cases opt <;> cases e <;> simp_all [is_bound_Fun]

/- HOL4: !e. Fun_body e = NONE ==> Fun_params e = [] -/
theorem Fun_params_Fun_body_NONE : ∀ e, Fun_body e = none → Fun_params e = [] := by
  intro e h
  cases e <;> simp_all [Fun_body, Fun_params]

/- HOL4: !e e'.
    Fun_body e = SOME e' ==>
    naryFun (Fun_params e) e' = e -/
theorem Fun_params_Fun_body_repack : ∀ e e', Fun_body e = some e' → naryFun (Fun_params e) e' = e := by
  intro x y h
  cases x <;> try simp [Fun_body] at h
  rename_i n b
  rw [Fun_params, naryFun, List.foldr_cons]
  cases t : Fun_body b with
  | none =>
    simp [t] at h
    rw [Fun_params_Fun_body_NONE b t, ← h]
    rfl
  | some a =>
    simp [t] at h
    subst y
    exact congrArg (Fun n) (Fun_params_Fun_body_repack b a t)
termination_by x => sizeOf x

/- HOL4: !funs P.
     MAP (\ (f,_,_). P f) (letrec_pull_params funs) =
     MAP (\ (f,_,_). P f) funs -/
theorem letrec_pull_params_names : ∀ (funs : List (α × varN × exp)) (P : α → β),
    MAP (fun (f,_,_) => P f) (letrec_pull_params funs) = MAP (fun (f,_,_) => P f) funs := by
  intro fs P
  simp only [MAP, letrec_pull_params, List.map_map]
  apply List.map_congr_left
  rintro ⟨f,n,b⟩ _
  simp only [Function.comp_apply]
  split <;> rfl

/- HOL4: !funs. LENGTH (letrec_pull_params funs) = LENGTH funs -/
theorem letrec_pull_params_LENGTH : ∀ funs : List (α × varN × exp),
    LENGTH (letrec_pull_params funs) = LENGTH funs := by
  simp [LENGTH, letrec_pull_params]

/- HOL4: !l l'.
     letrec_pull_params (l ++ l') =
     letrec_pull_params l ++ letrec_pull_params l' -/
theorem letrec_pull_params_append : ∀ (l l' : List (α × varN × exp)),
    letrec_pull_params (l ++ l') = letrec_pull_params l ++ letrec_pull_params l' := by
  simp [letrec_pull_params]

/- HOL4: !funs.
     MAP (\ (f,ns,body). (f, HD ns, naryFun (TL ns) body))
         (letrec_pull_params funs) =
     funs -/
theorem letrec_pull_params_cancel : ∀ funs : List (α × varN × exp),
    MAP (fun (f,ns,body) => (f, HD ns, naryFun (TL ns) body)) (letrec_pull_params funs) = funs := by
  intro fs
  induction fs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨f,n,b⟩ := g
    unfold MAP letrec_pull_params at *
    simp only [List.map_cons, ih]
    cases h : Fun_body b with
    | none => rfl
    | some a =>
      exact congrArg (fun t => (f,n,t) :: gs) (Fun_params_Fun_body_repack b a h)

/- HOL4: !funs f ns body.
     MEM (f,ns,body) (letrec_pull_params funs) ==>
     ns <> [] -/
theorem letrec_pull_params_nonnil_params : ∀ (funs : List (α × varN × exp)) f ns body,
    MEM (f,ns,body) (letrec_pull_params funs) → ns ≠ [] := by
  intro fs f ns b h
  obtain ⟨⟨g,n,t⟩,_,he⟩ := List.mem_map.mp h
  cases ht : Fun_body t with
  | none =>
    simp [letrec_pull_params, ht] at he
    have hns : [n] = ns := he.2.1
    rw [← hns]
    simp
  | some body' =>
    simp [letrec_pull_params, ht] at he
    have hns : n :: Fun_params t = ns := he.2.1
    rw [← hns]
    simp

/- HOL4: !funs f n ns body.
     find_recfun f (letrec_pull_params funs) = SOME (n::ns, body) ==>
     find_recfun f funs = SOME (n, naryFun ns body) -/
theorem find_recfun_letrec_pull_params : ∀ funs f n ns body,
    find_recfun f (letrec_pull_params funs) = some (n::ns, body) →
    find_recfun f funs = some (n, naryFun ns body) := by
  intro fs f n ns b h
  have aux : ∀ gs : List Group, find_recfun f gs = some (n::ns,b) →
      find_recfun f (MAP (fun (g,ps,t) => (g,HD ps,naryFun (TL ps) t)) gs) =
        some (n,naryFun ns b) := by
    intro gs
    induction gs with
    | nil => simp [find_recfun]
    | cons g gs ih =>
      obtain ⟨k,ps,t⟩ := g
      by_cases hk : k = f
      · simp [find_recfun, MAP, hk]
        rintro rfl rfl
        exact ⟨rfl,rfl⟩
      · simpa [find_recfun, MAP, hk] using ih
  simpa only [letrec_pull_params_cancel] using aux _ h

/- HOL4: (s with clock := k).clock = k -/
theorem with_clock_clock (s : state φ) (k : Nat) : ({ s with clock := k } : state φ).clock = k := by
  rfl

/- HOL4: ((s with clock := k1) with clock := k2) = s with clock := k2 -/
theorem with_clock_with_clock (s : state φ) (k1 k2 : Nat) :
    { { s with clock := k1 } with clock := k2 } = ({ s with clock := k2 } : state φ) := by
  rfl

/- HOL4: (s with clock := s.clock) = s -/
theorem with_clock_self (s : state φ) : { s with clock := s.clock } = s := by
  rfl

/- HOL4: !ck. (s with clock := ck) = s <=> ck = s.clock -/
theorem with_clock_self_eq (s : state φ) : ∀ ck, { s with clock := ck } = s ↔ ck = s.clock := by
  intro ck
  exact ⟨fun h => congrArg state.clock h, fun h => by rw [h]⟩

/- HOL4: evaluate_to_heap (st with clock := ck) = evaluate_to_heap st -/
theorem evaluate_to_heap_with_clock (st : state φ) (ck : Nat) :
    evaluate_to_heap { st with clock := ck } = evaluate_to_heap st := by
  rfl

/- HOL4: !env n ns x xs body H Q.
     ns <> [] ==> xs <> [] ==>
     app (p:'ffi ffi_proj) (naryClosure env (n::ns) body) (x::xs) H Q ==>
     app (p:'ffi ffi_proj) (naryClosure (env with v := nsBind n x env.v) ns body) xs H Q -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem splitEmpty {i k h : heap} (hs : SPLIT h (i,k)) : SPLIT3 h (i,k,EMPTY) := by
  refine ⟨?_,hs.2,?_,?_⟩
  · rw [← hs.1]; funext z; simp [UNION,EMPTY]
  all_goals funext z; simp [INTER,EMPTY]

theorem appFun {p : ffi_proj φ} {f x : v} {e : sem_env v} {n : varN} {a : exp}
    (hop : do_opapp [f,x] = some (e,Fun n a)) {H : hprop} {Q : res → hprop}
    (hq : ∀ i, H i → Q (Val (Closure e n a)) i) : app_basic p f x H Q := by
  intro i k s hs hi
  refine ⟨e,_,_,i,EMPTY,_,splitEmpty hs,hop,hq i hi,?_⟩
  exact ⟨s.clock,s,by simp [evaluate_ck,evaluate],rfl,rfl,rfl⟩

theorem addArg {p : ffi_proj φ} {f x : v} {e : sem_env v} {n : varN} {a : exp}
    (hop : do_opapp [f,x] = some (e,Fun n a)) {H : hprop} {Q : res → hprop}
    {y : v} {xs : List v} (ha : app p (Closure e n a) (y::xs) H Q) :
    app p f (x::y::xs) H Q := by
  rw [app]
  apply appFun hop
  intro i hi
  refine ⟨H,i,EMPTY,⟨?_,?_⟩,hi,rfl,ha⟩
  · funext z; simp [UNION,EMPTY]
  · funext z; simp [INTER,EMPTY]

theorem takeArg {p : ffi_proj φ} {f x : v} {e : sem_env v} {n : varN} {a : exp}
    {H : hprop} {Q : res → hprop} {y : v} {xs : List v}
    (hop : ∀ e' a', do_opapp [f,x] = some (e',a') → e' = e ∧ a' = Fun n a)
    (ha : app p f (x::y::xs) H Q) : app p (Closure e n a) (y::xs) H Q := by
  rw [app] at ha
  suffices aux : ∀ R, (∀ J, app p (Closure e n a) (y::xs) J Q →
      app_basic p (Closure e n a) y J R) → app_basic p (Closure e n a) y H R by
    cases xs <;> rw [app] <;> apply aux <;> intro J hj <;> rw [app] at hj <;> exact hj
  intro R hr i k s hs hi
  obtain ⟨e',a',r,j,g,h,h3,hd,hq,he⟩ := ha i k s hs hi
  obtain ⟨rfl,rfl⟩ := hop _ _ hd
  cases r <;> try exact False.elim hq.2
  rename_i z
  obtain ⟨ck,t,ht,_,_,rfl⟩ := he
  simp [evaluate_ck,evaluate] at ht
  obtain ⟨rfl,rfl⟩ := ht
  obtain ⟨J,u,w,huw,hj,rfl,happ⟩ := hq
  have uj : u = j := by
    rw [← huw.1]; funext m; simp [UNION,EMPTY]
  subst u
  have hjk : SPLIT (st2heap p s) (j,UNION k g) := by
    refine ⟨?_,?_⟩
    · change UNION j (UNION k g) = st2heap p {s with clock := ck}
      rw [← h3.1]
      funext z; simp [UNION,or_assoc]
    · funext z
      have h1 := congrFun h3.2.1 z
      have h2 := congrFun h3.2.2.2 z
      simp [INTER,UNION,EMPTY] at h1 h2 ⊢
      grind only
  obtain ⟨d,b,r,l,o,t,hs',hd',hq',he'⟩ := hr J happ j _ s hjk hj
  refine ⟨d,b,r,l,UNION g o,t,?_,hd',hq',he'⟩
  obtain ⟨he,h1,h2,h4⟩ := hs'
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    funext z
    have a1 := congrFun he z
    have a2 := congrFun h1 z
    have a3 := congrFun h2 z
    have a4 := congrFun h4 z
    have a5 := congrFun h3.2.2.1 z
    simp only [UNION,INTER,EMPTY] at a1 a2 a3 a4 a5 ⊢
    grind only

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem app_one_naryClosure (p : ffi_proj φ) : ∀ env n ns x xs body H Q,
    ns ≠ [] → xs ≠ [] → app p (naryClosure env (n::ns) body) (x::xs) H Q →
    app p (naryClosure { env with v := nsBind n x env.v } ns body) xs H Q := by
  intro e n ns x xs b H Q hn hx ha
  cases ns <;> cases xs <;> try contradiction
  apply takeArg _ ha
  intro e' a' h
  simp [naryClosure,naryFun,do_opapp] at h
  exact ⟨h.1.symm,h.2.symm⟩

/- HOL4: !env len ns body.
     ns <> [] ==> len = LENGTH ns ==>
     curried (p:'ffi ffi_proj) len (naryClosure env ns body) -/
theorem curried_naryClosure (p : ffi_proj φ) : ∀ env len ns body,
    ns ≠ [] → len = LENGTH ns → curried p len (naryClosure env ns body) := by
  intro e l ns b hn hl
  subst l
  induction ns generalizing e with
  | nil => contradiction
  | cons n ns ih =>
    cases ns with
    | nil => exact (by rw [show LENGTH [n] = 1 from rfl,curried]; trivial)
    | cons m ms =>
      simp only [LENGTH,List.length_cons,curried]
      intro x
      apply appFun (e := {e with v := nsBind n x e.v}) (n := m) (a := naryFun ms b)
        (by simp [do_opapp,naryClosure,naryFun])
      intro i hi
      refine ⟨hi,ih _ (by simp),?_⟩
      intro xs H Q hl ha
      exact app_one_naryClosure p e n (m::ms) x xs b H Q (by simp) (by intro h; simp [h] at hl) ha

/- HOL4: !funs f n ns body x env env' exp.
     find_recfun f (letrec_pull_params funs) = SOME (n::ns, body) ==>
     (do_opapp [naryRecclosure env (letrec_pull_params funs) f; x] =
      SOME (env', exp)
     <=>
     (ALL_DISTINCT (MAP (\ (f,_,_). f) funs) /\
      env' = (env with v := nsBind n x (build_rec_env funs env env.v)) /\
      exp = naryFun ns body)) -/
theorem do_opapp_naryRecclosure : ∀ funs f n ns body x env env' exp,
    find_recfun f (letrec_pull_params funs) = some (n::ns, body) →
    (do_opapp [naryRecclosure env (letrec_pull_params funs) f, x] = some (env', exp) ↔
     ALL_DISTINCT (MAP Prod.fst funs) ∧
     env' = { env with v := nsBind n x (build_rec_env funs env env.v) } ∧
     exp = naryFun ns body) := by
  intro fs f n ns b x e e' a h
  have h' := find_recfun_letrec_pull_params _ _ _ _ _ h
  have rep : naryRecclosure e (letrec_pull_params fs) f = Recclosure e fs f :=
    congrArg (fun gs => Recclosure e gs f) (letrec_pull_params_cancel fs)
  rw [rep, do_opapp]
  change (if ALL_DISTINCT (MAP Prod.fst fs) then _ else _) = _ ↔ _
  split
  · rename_i hd
    rw [h']
    simp only [hd, true_and, Option.some.injEq, Prod.mk.injEq, eq_comm]
  · rename_i hd
    simp [hd]

/- HOL4: !funs f n ns body x xs env H Q.
     ns <> [] ==> xs <> [] ==>
     find_recfun f (letrec_pull_params funs) = SOME (n::ns, body) ==>
     (app (p:'ffi ffi_proj) (naryRecclosure env (letrec_pull_params funs) f) (x::xs) H Q ==>
      app (p:'ffi ffi_proj)
        (naryClosure
          (env with v := nsBind n x (build_rec_env funs env env.v))
          ns body) xs H Q) -/
theorem app_one_naryRecclosure (p : ffi_proj φ) : ∀ funs f n ns body x xs env H Q,
    ns ≠ [] → xs ≠ [] →
    find_recfun f (letrec_pull_params funs) = some (n::ns, body) →
    app p (naryRecclosure env (letrec_pull_params funs) f) (x::xs) H Q →
    app p (naryClosure { env with v := nsBind n x (build_rec_env funs env env.v) }
      ns body) xs H Q := by
  intro fs f n ns b x xs e H Q hn hx hf ha
  cases ns <;> cases xs <;> try contradiction
  apply takeArg _ ha
  intro e' a' h
  exact ((do_opapp_naryRecclosure _ _ _ _ _ _ _ _ _ hf).mp h).2

/- HOL4: !env funs f len ns body.
     ALL_DISTINCT (MAP (\ (f,_,_). f) funs) ==>
     find_recfun f (letrec_pull_params funs) = SOME (ns, body) ==>
     len = LENGTH ns ==>
     curried (p:'ffi ffi_proj) len (naryRecclosure env (letrec_pull_params funs) f) -/
theorem curried_naryRecclosure (p : ffi_proj φ) : ∀ env funs f len ns body,
    ALL_DISTINCT (MAP Prod.fst funs) →
    find_recfun f (letrec_pull_params funs) = some (ns, body) →
    len = LENGTH ns → curried p len (naryRecclosure env (letrec_pull_params funs) f) := by
  intro e fs f l ns b hd hf hl
  subst l
  have hn : ns ≠ [] := by
    apply letrec_pull_params_nonnil_params fs f ns b
    generalize letrec_pull_params fs = gs at *
    induction gs with
    | nil => simp [find_recfun] at hf
    | cons g gs ih =>
      obtain ⟨k,u,t⟩ := g
      rw [find_recfun] at hf
      split at hf
      · simp_all [MEM]
      · exact List.mem_cons_of_mem _ (ih hf)
  match ns with
  | [] => contradiction
  | [n] => rw [show LENGTH [n] = 1 from rfl,curried]; trivial
  | n::m::ms =>
    simp only [LENGTH,List.length_cons,curried]
    intro x
    apply appFun (e := {e with v := nsBind n x (build_rec_env fs e e.v)}) (n := m) (a := naryFun ms b)
      ((do_opapp_naryRecclosure _ _ _ _ _ _ _ _ _ hf).mpr ⟨hd,rfl,rfl⟩)
    intro i hi
    refine ⟨hi,curried_naryClosure p _ _ (m::ms) b (by simp) rfl,?_⟩
    intro xs H Q hl ha
    exact app_one_naryRecclosure p fs f n (m::ms) b x xs e H Q (by simp) (by intro h; simp [h] at hl) hf ha

/- HOL4: !funs f env.
     naryRecclosure env (letrec_pull_params funs) f =
     Recclosure env funs f -/
theorem letrec_pull_params_repack : ∀ funs f env,
    naryRecclosure env (letrec_pull_params funs) f = Recclosure env funs f := by
  intro fs f e
  exact congrArg (fun gs => Recclosure e gs f) (letrec_pull_params_cancel fs)

/- HOL4: !ns xvs n xv env_v.
     LENGTH ns = LENGTH xvs ==>
     extend_env_v (ns ++ [n]) (xvs ++ [xv]) env_v =
     nsBind n xv (extend_env_v ns xvs env_v) -/
theorem extend_env_v_rcons : ∀ ns xvs n xv (env_v : «namespace» α β γ),
    LENGTH ns = LENGTH xvs →
    extend_env_v (ns ++ [n]) (xvs ++ [xv]) env_v = nsBind n xv (extend_env_v ns xvs env_v) := by
  intro ns
  induction ns with
  | nil =>
    intro xvs n xv env_v hlen
    cases xvs with
    | nil => rfl
    | cons x xs => simp [LENGTH] at hlen
  | cons a as ih =>
    intro xvs n xv env_v hlen
    cases xvs with
    | nil => simp [LENGTH] at hlen
    | cons b bs =>
      have htail : LENGTH as = LENGTH bs := by simpa [LENGTH] using congrArg Nat.succ hlen
      simpa [extend_env_v] using ih bs n xv (nsBind a b env_v) htail

/- HOL4: !ns xvs env_v.
    LENGTH ns = LENGTH xvs ==>
    extend_env_v ns xvs env_v = nsAppend (alist_to_ns (ZIP (REVERSE ns, REVERSE xvs))) env_v -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem zip_append (a c : List α) (b d : List β) (h : a.length = b.length) :
    ZIP (a ++ c, b ++ d) = ZIP (a,b) ++ ZIP (c,d) := by
  induction a generalizing b with
  | nil => cases b <;> simp [ZIP] at *
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ZIP, ih ys h]

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem extend_env_v_zip : ∀ ns xvs (env_v : «namespace» α β γ),
    LENGTH ns = LENGTH xvs →
    extend_env_v ns xvs env_v = nsAppend (alist_to_ns (ZIP (REVERSE ns, REVERSE xvs))) env_v := by
  intro ns xs e h
  induction ns generalizing xs e with
  | nil => cases xs <;> cases e <;> simp [LENGTH, extend_env_v, nsAppend, alist_to_ns, ZIP, REVERSE] at *
  | cons n ns ih =>
    cases xs with
    | nil => simp [LENGTH] at h
    | cons x xs =>
      simp [LENGTH] at h
      rw [extend_env_v, ih xs _ h]
      cases e
      simp [REVERSE, zip_append _ [n] _ [x] (by simp [h] : ns.reverse.length = xs.reverse.length),
        ZIP, alist_to_ns, nsAppend, nsBind]

/- HOL4: !(fs: (tvarN, tvarN # exp) alist) funs env env_v.
    nsAppend
    (alist_to_ns
      (ZIP (MAP (\ (f,_,_). f) fs,
         MAP (\ (f,_,_). naryRecclosure env (letrec_pull_params funs) f) fs)))
      env_v =
    FOLDR (\ (f,x,e) env'. nsBind f (Recclosure env funs f) env') env_v fs -/
theorem build_rec_env_zip_aux : ∀ (fs : alist tvarN (tvarN × exp)) funs env
    (env_v : «namespace» α varN v),
    nsAppend (alist_to_ns (ZIP (MAP Prod.fst fs,
      MAP (fun (f,_,_) => naryRecclosure env (letrec_pull_params funs) f) fs))) env_v =
    FOLDR (fun (f,_,_) env' => nsBind f (Recclosure env funs f) env') env_v fs := by
  intro fs funs env e
  induction fs with
  | nil => cases e; simp [nsAppend, alist_to_ns, ZIP, MAP, FOLDR]
  | cons g gs ih =>
    obtain ⟨f,n,b⟩ := g
    simp only [MAP, List.map_cons, ZIP, letrec_pull_params_repack, FOLDR, List.foldr_cons] at *
    rw [← ih]
    cases e
    rfl

/- HOL4: !funs env env_v.
     nsAppend
     (alist_to_ns
       (ZIP (MAP (\ (f,_,_). f) funs,
          MAP (\ (f,_,_). naryRecclosure env (letrec_pull_params funs) f) funs)))
       env_v =
     build_rec_env funs env env_v -/
theorem build_rec_env_zip : ∀ funs env env_v,
    nsAppend (alist_to_ns (ZIP (MAP Prod.fst funs,
      MAP (fun (f,_,_) => naryRecclosure env (letrec_pull_params funs) f) funs))) env_v =
    build_rec_env funs env env_v := by
  exact fun fs e a => build_rec_env_zip_aux fs fs e a

/- HOL4: !funs env env_v.
     extend_env_v_rec
       (MAP (\ (f,_,_). f) funs)
       (MAP (\ (f,_,_). naryRecclosure env (letrec_pull_params funs) f) funs)
       [] [] env_v =
     build_rec_env funs env env_v -/
theorem extend_env_rec_build_rec_env : ∀ funs env env_v,
    extend_env_v_rec (MAP Prod.fst funs)
      (MAP (fun (f,_,_) => naryRecclosure env (letrec_pull_params funs) f) funs)
      [] [] env_v = build_rec_env funs env env_v := by
  intro fs e a
  rw [extend_env_v_rec, extend_env_v, build_rec_env_zip]

/- HOL4: !envC pats insts wildcards vs rest.
      v_of_pat_list envC pats insts wildcards = SOME (vs, rest, wrest) ==>
      LENGTH pats = LENGTH vs -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem cons_result (c : env_ctor) (p : pat) (ps : List pat) (i w : List v)
    (vs : List v) (a b : List v) :
    v_of_pat_list c (p::ps) i w = some (vs,a,b) ↔
    ∃ x xs j k, vs = x::xs ∧ v_of_pat c p i w = some (x,j,k) ∧
      v_of_pat_list c ps j k = some (xs,a,b) := by
  rw [v_of_pat_list]
  rcases h : v_of_pat c p i w with _ | ⟨x,j,k⟩
  · simp
  rcases t : v_of_pat_list c ps j k with _ | ⟨xs,a',b'⟩
  · simp [t]
  simp [t]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨_,_,rfl,_,_,⟨rfl,rfl,rfl⟩,t⟩
  · rintro ⟨_,_,rfl,_,_,⟨rfl,rfl,rfl⟩,ht⟩
    rw [t] at ht
    cases ht
    exact ⟨rfl,rfl,rfl⟩

theorem con_result (c : env_ctor) (n : Option («namespace».id modN conN))
    (ps : List pat) (i w : List v) (x : v) (a b : List v) :
    v_of_pat c (.Pcon n ps) i w = some (x,a,b) ↔
    ∃ ys tag, x = Conv tag ys ∧ v_of_pat_list c ps i w = some (ys,a,b) ∧
      match n, tag with
      | none, none => True
      | some k, some t => nsLookup c k = some (ys.length,t)
      | _, _ => False := by
  rw [v_of_pat]
  rcases h : v_of_pat_list c ps i w with _ | ⟨ys,j,k⟩
  · simp
  cases n with
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨_,_,rfl,⟨rfl,rfl,rfl⟩,trivial⟩
    · rintro ⟨_,_ | t,rfl,⟨rfl,rfl,rfl⟩,ht⟩
      · exact ⟨rfl,rfl,rfl⟩
      · contradiction
  | some name =>
    rcases hn : nsLookup c name with _ | ⟨l,t⟩
    · simp [hn]; intro ys' tag; cases tag <;> simp [hn]
    by_cases hl : l = ys.length
    · subst l
      simp [hn]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨_,_,rfl,⟨rfl,rfl,rfl⟩,hn⟩
      · rintro ⟨_,_ | t',rfl,⟨rfl,rfl,rfl⟩,ht⟩
        · contradiction
        · simp [hn] at ht
          subst t'
          exact ⟨rfl,rfl,rfl⟩
    · simp [hn,hl]
      rintro _ (_ | t') rfl rfl rfl rfl <;> simp [hn,hl]

def Consumes (f : List v → List v → Option (α × List v × List v))
    (m n : Nat) (i w : List v) (x : α) (a b : List v) : Prop :=
  ∃ u z : List v, u.length = m ∧ z.length = n ∧ i = u ++ a ∧ w = z ++ b ∧
    ∀ i' w' a' b', f i' w' = some (x,a',b') ↔ i' = u ++ a' ∧ w' = z ++ b'

mutual
theorem consume (c : env_ctor) (p : pat) (i w : List v) (x : v) (a b : List v)
    (h : v_of_pat c p i w = some (x,a,b)) :
    Consumes (v_of_pat c p) (pat_bindings p).length (pat_wildcards p) i w x a b := by
  cases p with
  | Pany =>
    cases w <;> simp [v_of_pat] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨[],[_],by simp [pat_bindings],by simp [pat_wildcards],rfl,rfl,?_⟩
    intro i w a b
    cases w <;> simp [v_of_pat, and_left_comm]
  | Pvar name =>
    cases i <;> simp [v_of_pat] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨[_],[],by simp [pat_bindings],by simp [pat_wildcards],rfl,rfl,?_⟩
    intro i w a b
    cases i <;> simp [v_of_pat, and_assoc]
  | Plit l =>
    simp [v_of_pat] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨[],[],by simp [pat_bindings],by simp [pat_wildcards],rfl,rfl,by simp [v_of_pat]⟩
  | Pref | Pas => simp [v_of_pat] at h
  | Ptannot p ty =>
    rw [v_of_pat] at h
    simpa only [pat_bindings, pat_wildcards, show v_of_pat c (.Ptannot p ty) = v_of_pat c p from
      by funext i w; rw [v_of_pat]] using consume c p i w x a b h
  | Pcon n ps =>
    obtain ⟨ys,tag,rfl,hy,ht⟩ := (con_result ..).mp h
    obtain ⟨u,z,hu,hz,hi,hw,hrest⟩ := consumeList c ps i w ys a b hy
    rw [pat_bindings, pat_wildcards]
    refine ⟨u,z,hu,hz,hi,hw,?_⟩
    intro i' w' a' b'
    rw [con_result, ← hrest]
    constructor
    · rintro ⟨ys',tag',he,hy',_⟩
      cases he
      exact hy'
    · exact fun h' => ⟨_,_,rfl,h',ht⟩
termination_by sizeOf p

theorem consumeList (c : env_ctor) (ps : List pat) (i w xs a b : List v)
    (h : v_of_pat_list c ps i w = some (xs,a,b)) :
    Consumes (v_of_pat_list c ps) (pats_bindings ps).length (pats_wildcards ps) i w xs a b := by
  cases ps with
  | nil =>
    simp [v_of_pat_list] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨[],[],by simp [pats_bindings],by simp [pats_wildcards],rfl,rfl,by simp [v_of_pat_list]⟩
  | cons p ps =>
    obtain ⟨x,ys,j,k,rfl,hx,hy⟩ := (cons_result ..).mp h
    obtain ⟨u,z,hu,hz,hi,hw,h1⟩ := consume c p i w x j k hx
    obtain ⟨t,r,ht,hr,hj,hk,h2⟩ := consumeList c ps j k ys a b hy
    refine ⟨u ++ t,z ++ r,by simp [pats_bindings,hu,ht,Nat.add_comm],
      by simp [pats_wildcards,hz,hr],by simp [hi,hj],by simp [hw,hk],?_⟩
    intro i' w' a' b'
    rw [cons_result]
    constructor
    · rintro ⟨x',ys',j',k',he,hx',hy'⟩
      cases he
      obtain ⟨rfl,rfl⟩ := (h2 _ _ _ _).mp hy'
      simpa using (h1 _ _ _ _).mp hx'
    · intro he
      exact ⟨_,_,_,_,rfl,(h1 _ _ _ _).mpr (by simpa using he),
        (h2 (t ++ a') (r ++ b') _ _).mpr ⟨rfl,rfl⟩⟩
termination_by sizeOf ps
end

theorem norest_iff (c : env_ctor) (p : pat) (i w : List v) (x : v) :
    v_of_pat_norest c p i w = some x ↔ v_of_pat c p i w = some (x,[],[]) := by
  unfold v_of_pat_norest
  split <;> simp_all

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem v_of_pat_list_length (wrest : List v) : ∀ envC pats insts wildcards vs rest,
    v_of_pat_list envC pats insts wildcards = some (vs, rest, wrest) → LENGTH pats = LENGTH vs := by
  intro c ps
  induction ps with
  | nil => simp [v_of_pat_list, LENGTH]
  | cons p ps ih =>
    intro i w vs a h
    obtain ⟨x,ys,j,k,rfl,_,ht⟩ := (cons_result ..).mp h
    exact congrArg Nat.succ (ih _ _ _ _ ht)

/- HOL4: (!envC pat insts wildcards v insts_rest wildcards_rest.
       v_of_pat envC pat insts wildcards = SOME (v, insts_rest, wildcards_rest) ==>
       (LENGTH insts = LENGTH (pat_bindings pat) + LENGTH insts_rest)) /\
    (!envC pats insts wildcards vs insts_rest wildcards_rest.
       v_of_pat_list envC pats insts wildcards = SOME (vs, insts_rest, wildcards_rest) ==>
       (LENGTH insts = LENGTH (pats_bindings pats) + LENGTH insts_rest)) -/
theorem v_of_pat_insts_length : (∀ envC pat insts wildcards v insts_rest wildcards_rest,
     v_of_pat envC pat insts wildcards = some (v, insts_rest, wildcards_rest) →
     LENGTH insts = LENGTH (pat_bindings pat) + LENGTH insts_rest) ∧
  ∀ envC pats insts wildcards vs insts_rest wildcards_rest,
    v_of_pat_list envC pats insts wildcards = some (vs, insts_rest, wildcards_rest) →
    LENGTH insts = LENGTH (pats_bindings pats) + LENGTH insts_rest := by
  constructor <;> intro c p i w x a b h
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consume c p i w x a b h
    simp [hi,hu,LENGTH]
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consumeList c p i w x a b h
    simp [hi,hu,LENGTH]

/- HOL4: (!envC pat insts wildcards v insts_rest wildcards_rest.
       v_of_pat envC pat insts wildcards = SOME (v, insts_rest, wildcards_rest) ==>
       (LENGTH wildcards = pat_wildcards pat + LENGTH wildcards_rest)) /\
    (!envC pats insts wildcards vs insts_rest wildcards_rest.
       v_of_pat_list envC pats insts wildcards = SOME (vs, insts_rest, wildcards_rest) ==>
       (LENGTH wildcards = pats_wildcards pats + LENGTH wildcards_rest)) -/
theorem v_of_pat_wildcards_count : (∀ envC pat insts wildcards v insts_rest wildcards_rest,
     v_of_pat envC pat insts wildcards = some (v, insts_rest, wildcards_rest) →
     LENGTH wildcards = pat_wildcards pat + LENGTH wildcards_rest) ∧
  ∀ envC pats insts wildcards vs insts_rest wildcards_rest,
    v_of_pat_list envC pats insts wildcards = some (vs, insts_rest, wildcards_rest) →
    LENGTH wildcards = pats_wildcards pats + LENGTH wildcards_rest := by
  constructor <;> intro c p i w x a b h
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consume c p i w x a b h
    simp [hw,hz,LENGTH]
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consumeList c p i w x a b h
    simp [hw,hz,LENGTH]

/- HOL4: (!envC pat insts wildcards v rest wildcards_rest insts'.
       v_of_pat envC pat insts wildcards = SOME (v, rest, wildcards_rest) ==>
       v_of_pat envC pat (insts ++ insts') wildcards = SOME (v, rest ++ insts', wildcards_rest)) /\
    (!envC pats insts wildcards vs rest wildcards_rest insts'.
       v_of_pat_list envC pats insts wildcards = SOME (vs, rest, wildcards_rest) ==>
       v_of_pat_list envC pats (insts ++ insts') wildcards = SOME (vs, rest ++ insts', wildcards_rest)) -/
theorem v_of_pat_extend_insts : (∀ envC pat insts wildcards v rest wildcards_rest insts',
     v_of_pat envC pat insts wildcards = some (v, rest, wildcards_rest) →
     v_of_pat envC pat (insts ++ insts') wildcards = some (v, rest ++ insts', wildcards_rest)) ∧
  ∀ envC pats insts wildcards vs rest wildcards_rest insts',
    v_of_pat_list envC pats insts wildcards = some (vs, rest, wildcards_rest) →
    v_of_pat_list envC pats (insts ++ insts') wildcards = some (vs, rest ++ insts', wildcards_rest) := by
  constructor <;> intro c p i w x a b t h
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consume c p i w x a b h
    rw [hr, hi, hw]; simp
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consumeList c p i w x a b h
    rw [hr, hi, hw]; simp

/- HOL4: (!envC pat insts wildcards v rest wildcards_rest wildcards'.
       v_of_pat envC pat insts wildcards = SOME (v, rest, wildcards_rest) ==>
       v_of_pat envC pat insts (wildcards ++ wildcards') = SOME (v, rest, wildcards_rest ++ wildcards')) /\
    (!envC pats insts wildcards vs rest wildcards_rest wildcards'.
       v_of_pat_list envC pats insts wildcards = SOME (vs, rest, wildcards_rest) ==>
       v_of_pat_list envC pats insts (wildcards ++ wildcards') = SOME (vs, rest, wildcards_rest ++ wildcards')) -/
theorem v_of_pat_extend_wildcards : (∀ envC pat insts wildcards v rest wildcards_rest wildcards',
     v_of_pat envC pat insts wildcards = some (v, rest, wildcards_rest) →
     v_of_pat envC pat insts (wildcards ++ wildcards') = some (v, rest, wildcards_rest ++ wildcards')) ∧
  ∀ envC pats insts wildcards vs rest wildcards_rest wildcards',
    v_of_pat_list envC pats insts wildcards = some (vs, rest, wildcards_rest) →
    v_of_pat_list envC pats insts (wildcards ++ wildcards') = some (vs, rest, wildcards_rest ++ wildcards') := by
  constructor <;> intro c p i w x a b t h
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consume c p i w x a b h
    rw [hr, hi, hw]; simp
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consumeList c p i w x a b h
    rw [hr, hi, hw]; simp

/- HOL4: (!envC pat insts wildcards insts'.
       v_of_pat envC pat insts wildcards = NONE ==>
       LENGTH insts >= LENGTH (pat_bindings pat) ==>
       LENGTH wildcards >= pat_wildcards pat ==>
       v_of_pat envC pat (insts ++ insts') wildcards = NONE) /\
    (!envC pats insts wildcards insts'.
       v_of_pat_list envC pats insts wildcards = NONE ==>
       LENGTH insts >= LENGTH (pats_bindings pats) ==>
       LENGTH wildcards >= pats_wildcards pats ==>
       v_of_pat_list envC pats (insts ++ insts') wildcards = NONE) -/
theorem v_of_pat_NONE_extend_insts : (∀ envC pat insts wildcards insts',
     v_of_pat envC pat insts wildcards = none →
     LENGTH insts ≥ LENGTH (pat_bindings pat) →
     LENGTH wildcards ≥ pat_wildcards pat →
     v_of_pat envC pat (insts ++ insts') wildcards = none) ∧
  ∀ envC pats insts wildcards insts',
    v_of_pat_list envC pats insts wildcards = none →
    LENGTH insts ≥ LENGTH (pats_bindings pats) →
    LENGTH wildcards ≥ pats_wildcards pats →
    v_of_pat_list envC pats (insts ++ insts') wildcards = none := by
  constructor <;> intro c p i w t h hl _
  · rcases he : v_of_pat c p (i ++ t) w with _ | ⟨x,a,b⟩
    · rfl
    obtain ⟨u,z,hu,_,hi,hw,hr⟩ := consume _ _ _ _ _ _ _ he
    have le : u.length ≤ i.length := by rw [hu]; exact hl
    have heq := congrArg (List.take u.length) hi
    simp [List.take_append_of_le_length le] at heq
    have hj : i = u ++ i.drop u.length := by
      calc
        _ = i.take u.length ++ i.drop u.length := (List.take_append_drop ..).symm
        _ = _ := by rw [heq]
    have := (hr i w _ b).mpr ⟨hj,hw⟩
    rw [h] at this
    contradiction
  · rcases he : v_of_pat_list c p (i ++ t) w with _ | ⟨x,a,b⟩
    · rfl
    obtain ⟨u,z,hu,_,hi,hw,hr⟩ := consumeList _ _ _ _ _ _ _ he
    have le : u.length ≤ i.length := by rw [hu]; exact hl
    have heq := congrArg (List.take u.length) hi
    simp [List.take_append_of_le_length le] at heq
    have hj : i = u ++ i.drop u.length := by
      calc
        _ = i.take u.length ++ i.drop u.length := (List.take_append_drop ..).symm
        _ = _ := by rw [heq]
    have := (hr i w _ b).mpr ⟨hj,hw⟩
    rw [h] at this
    contradiction

/- HOL4: (!envC pat insts wildcards v rest wildcards_rest.
       v_of_pat envC pat insts wildcards = SOME (v, rest, wildcards_rest) ==>
       ?insts'.
         insts = insts' ++ rest /\
         LENGTH insts' = LENGTH (pat_bindings pat) /\
         v_of_pat envC pat insts' wildcards = SOME (v, [], wildcards_rest)) /\
    (!envC pats insts wildcards vs rest wildcards_rest.
       v_of_pat_list envC pats insts wildcards = SOME (vs, rest, wildcards_rest) ==>
       ?insts'.
         insts = insts' ++ rest /\
         LENGTH insts' = LENGTH (pats_bindings pats) /\
         v_of_pat_list envC pats insts' wildcards = SOME (vs, [], wildcards_rest)) -/
theorem v_of_pat_remove_rest_insts : (∀ envC pat insts wildcards v rest wildcards_rest,
     v_of_pat envC pat insts wildcards = some (v, rest, wildcards_rest) →
     ∃ insts',
       insts = insts' ++ rest ∧ LENGTH insts' = LENGTH (pat_bindings pat) ∧
       v_of_pat envC pat insts' wildcards = some (v, [], wildcards_rest)) ∧
  ∀ envC pats insts wildcards vs rest wildcards_rest,
    v_of_pat_list envC pats insts wildcards = some (vs, rest, wildcards_rest) →
    ∃ insts',
      insts = insts' ++ rest ∧ LENGTH insts' = LENGTH (pats_bindings pats) ∧
      v_of_pat_list envC pats insts' wildcards = some (vs, [], wildcards_rest) := by
  constructor <;> intro c p i w x a b h
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consume c p i w x a b h
    exact ⟨u,hi,hu,(hr _ _ _ _).mpr ⟨by simp,hw⟩⟩
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consumeList c p i w x a b h
    exact ⟨u,hi,hu,(hr _ _ _ _).mpr ⟨by simp,hw⟩⟩

/- HOL4: (!envC pat insts wildcards rest wildcards_rest v.
       v_of_pat envC pat insts wildcards = SOME (v, rest, wildcards_rest) ==>
       (!insts' wildcards'. v_of_pat envC pat insts' wildcards' = SOME (v, rest, wildcards_rest) <=> (insts' = insts /\ wildcards' = wildcards))) /\
    (!envC pats insts wildcards rest wildcards_rest vs.
       v_of_pat_list envC pats insts wildcards = SOME (vs, rest, wildcards_rest) ==>
       (!insts' wildcards'. v_of_pat_list envC pats insts' wildcards' = SOME (vs, rest, wildcards_rest) <=> (insts' = insts /\ wildcards' = wildcards))) -/
theorem v_of_pat_insts_unique : (∀ envC pat insts wildcards rest wildcards_rest v,
     v_of_pat envC pat insts wildcards = some (v, rest, wildcards_rest) →
     ∀ insts' wildcards',
       v_of_pat envC pat insts' wildcards' = some (v, rest, wildcards_rest) ↔ insts' = insts ∧ wildcards' = wildcards) ∧
  ∀ envC pats insts wildcards rest wildcards_rest vs,
    v_of_pat_list envC pats insts wildcards = some (vs, rest, wildcards_rest) →
    ∀ insts' wildcards',
      v_of_pat_list envC pats insts' wildcards' = some (vs, rest, wildcards_rest) ↔
      insts' = insts ∧ wildcards' = wildcards := by
  constructor <;> intro c p i w a b x h
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consume c p i w x a b h
    intro i' w'; rw [hr,hi,hw]
  · obtain ⟨u,z,hu,hz,hi,hw,hr⟩ := consumeList c p i w x a b h
    intro i' w'; rw [hr,hi,hw]

/- HOL4: !envC pat insts wildcards v.
      v_of_pat_norest envC pat insts wildcards = SOME v ==>
      LENGTH insts = LENGTH (pat_bindings pat) -/
theorem v_of_pat_norest_insts_length : ∀ envC pat insts wildcards v,
    v_of_pat_norest envC pat insts wildcards = some v → LENGTH insts = LENGTH (pat_bindings pat) := by
  intro c p i w x h
  exact v_of_pat_insts_length.1 _ _ _ _ _ _ _ ((norest_iff ..).mp h)

/- HOL4: !envC pat insts wildcards v.
      v_of_pat_norest envC pat insts wildcards = SOME v ==>
      LENGTH wildcards = pat_wildcards pat -/
theorem v_of_pat_norest_wildcards_count : ∀ envC pat insts wildcards v, v_of_pat_norest envC pat insts wildcards = some v → LENGTH wildcards = pat_wildcards pat := by
  intro c p i w x h
  exact v_of_pat_wildcards_count.1 _ _ _ _ _ _ _ ((norest_iff ..).mp h)

/- HOL4: !envC pat insts wildcards v.
      v_of_pat_norest envC pat insts wildcards = SOME v ==>
      (!insts' wildcards'. v_of_pat_norest envC pat insts' wildcards' = SOME v <=> (insts' = insts /\ wildcards' = wildcards)) -/
theorem v_of_pat_norest_insts_unique : ∀ envC pat insts wildcards v,
    v_of_pat_norest envC pat insts wildcards = some v →
    ∀ insts' wildcards', v_of_pat_norest envC pat insts' wildcards' = some v ↔ insts' = insts ∧ wildcards' = wildcards := by
  intro c p i w x h i' w'
  rw [norest_iff] at *
  exact v_of_pat_insts_unique.1 _ _ _ _ _ _ _ h _ _

/- HOL4: same_type r r <=> same_ctor r r -/
theorem same_type_EQ_same_ctor (r : stamp) : same_type r r ↔ same_ctor r r := by
  cases r <;> simp [same_type, same_ctor]

/- HOL4: same_ctor r r -/
theorem same_ctor_REFL (r : stamp) : same_ctor r r := by
  rfl

/- HOL4: (!envC s pat v env_v insts wildcards wildcards_rest.
      v_of_pat envC pat insts wildcards = SOME (v, [], wildcards_rest) ==>
      pmatch envC s pat v env_v = Match
        (ZIP (pat_bindings pat, REVERSE insts) ++ env_v)) /\
    (!envC s pats vs env_v insts wildcards wildcards_rest.
      v_of_pat_list envC pats insts wildcards = SOME (vs, [], wildcards_rest) ==>
      pmatch_list envC s pats vs env_v = Match
        (ZIP (pats_bindings pats, REVERSE insts) ++ env_v)) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

mutual
theorem toMatch : ∀ envC s pat v env_v insts wildcards wildcards_rest,
     v_of_pat envC pat insts wildcards = some (v, [], wildcards_rest) →
     pmatch envC s pat v env_v = Match (ZIP (pat_bindings pat, REVERSE insts) ++ env_v) := by
  intro c s p x e i w b h
  cases p with
  | Pcon n ps =>
    obtain ⟨ys,tag,rfl,hy,ht⟩ := (con_result ..).mp h
    have hl := v_of_pat_list_length _ _ _ _ _ _ _ hy
    have ih := toMatchList c s ps ys e i w b hy
    rw [pat_bindings]
    cases n <;> cases tag <;> try contradiction
    · simpa only [pmatch, if_pos hl] using ih
    · rename_i k t
      change nsLookup c k = some (ys.length,t) at ht
      simp [pmatch,ht, same_type_EQ_same_ctor,same_ctor_REFL,LENGTH] at *
      simpa [hl] using ih
  | Ptannot p ty =>
    rw [v_of_pat] at h
    rw [pat_bindings,pmatch]
    exact toMatch c s p x e i w b h
  | Pvar n =>
    cases i <;> simp [v_of_pat] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [pmatch, pat_bindings, ZIP, REVERSE]
  | Pany =>
    cases w <;> simp [v_of_pat] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [pmatch,pat_bindings,ZIP]
  | Plit l =>
    simp [v_of_pat] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [pmatch,pat_bindings,ZIP]
  | _ => simp [v_of_pat] at h
termination_by c s p => sizeOf p

theorem toMatchList : ∀ envC s pats vs env_v insts wildcards wildcards_rest,
    v_of_pat_list envC pats insts wildcards = some (vs, [], wildcards_rest) →
    pmatch_list envC s pats vs env_v = Match (ZIP (pats_bindings pats, REVERSE insts) ++ env_v) := by
  intro c s p xs e i w b h
  cases p with
  | nil =>
    simp [v_of_pat_list] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [pmatch_list,pats_bindings,ZIP]
  | cons p ps =>
    obtain ⟨x,ys,j,k,rfl,hx,hy⟩ := (cons_result ..).mp h
    obtain ⟨u,rfl,_,hu⟩ := v_of_pat_remove_rest_insts.1 _ _ _ _ _ _ _ hx
    have hl := v_of_pat_insts_length.2 _ _ _ _ _ _ _ hy
    have hz : (pats_bindings ps).length = j.reverse.length := by simpa [LENGTH] using hl.symm
    rw [pmatch_list, toMatch c s p x e u w k hu]
    simp only [pats_bindings, REVERSE,List.reverse_append,zip_append _ _ _ _ hz,List.append_assoc]
    exact toMatchList _ _ _ _ _ _ _ _ hy
termination_by c s p => sizeOf p
end

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem v_of_pat_pmatch : (∀ envC s pat v env_v insts wildcards wildcards_rest,
     v_of_pat envC pat insts wildcards = some (v, [], wildcards_rest) →
     pmatch envC s pat v env_v = Match (ZIP (pat_bindings pat, REVERSE insts) ++ env_v)) ∧
  ∀ envC s pats vs env_v insts wildcards wildcards_rest,
    v_of_pat_list envC pats insts wildcards = some (vs, [], wildcards_rest) →
    pmatch_list envC s pats vs env_v = Match (ZIP (pats_bindings pats, REVERSE insts) ++ env_v) := by
  exact ⟨toMatch,toMatchList⟩

/- HOL4: !envC s pat v env_v insts wildcards.
     v_of_pat_norest envC pat insts wildcards = SOME v ==>
     pmatch envC s pat v env_v = Match
       (ZIP (pat_bindings pat, REVERSE insts) ++ env_v) -/
theorem v_of_pat_norest_pmatch : ∀ envC s pat v env_v insts wildcards,
    v_of_pat_norest envC pat insts wildcards = some v →
    pmatch envC s pat v env_v = Match (ZIP (pat_bindings pat, REVERSE insts) ++ env_v) := by
  intro c s p x e i w h
  exact v_of_pat_pmatch.1 _ _ _ _ _ _ _ _ ((norest_iff ..).mp h)

/- HOL4: (!envC s pat v env_v env_v'.
      pmatch envC s pat v env_v = Match env_v' ==>
      pat_without_Pref_Pas pat ==>
      ?insts wildcards.
        env_v' = ZIP (pat_bindings pat, REVERSE insts) ++ env_v /\
        v_of_pat envC pat insts wildcards = SOME (v, [], [])) /\
    (!envC s pats vs env_v env_v'.
      pmatch_list envC s pats vs env_v = Match env_v' ==>
      EVERY pat_without_Pref_Pas pats ==>
      ?insts wildcards.
        env_v' = ZIP (pats_bindings pats, REVERSE insts) ++ env_v /\
        v_of_pat_list envC pats insts wildcards = SOME (vs, [], [])) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

mutual
theorem fromMatch : ∀ envC s pat v env_v env_v',
     pmatch envC s pat v env_v = Match env_v' →
     pat_without_Pref_Pas pat →
     ∃ insts wildcards,
       env_v' = ZIP (pat_bindings pat, REVERSE insts) ++ env_v ∧ v_of_pat envC pat insts wildcards = some (v, [], []) := by
  intro c s p x e e' h hp
  cases p with
  | Pany =>
    simp [pmatch] at h
    exact ⟨[],[x],by simp [pat_bindings,ZIP,← h],by simp [v_of_pat]⟩
  | Pvar n =>
    simp [pmatch] at h
    exact ⟨[x],[],by simp [pat_bindings,ZIP,REVERSE,← h],by simp [v_of_pat]⟩
  | Plit l =>
    cases x <;> simp [pmatch] at h
    split at h
    · rename_i he
      subst_vars
      cases h
      exact ⟨[],[],by simp [pat_bindings,ZIP],by simp [v_of_pat]⟩
    · split at h <;> contradiction
  | Pref | Pas => simp [pat_without_Pref_Pas] at hp
  | Ptannot p ty =>
    rw [pmatch] at h
    rw [pat_without_Pref_Pas] at hp
    simpa only [pat_bindings,v_of_pat] using fromMatch c s p x e e' h hp
  | Pcon n ps =>
    rw [pat_without_Pref_Pas] at hp
    have hall : EVERY pat_without_Pref_Pas ps := by
      clear h
      induction ps with
      | nil => exact trivial
      | cons p ps ih => exact ⟨hp p (by simp),ih (fun q hq => hp q (by simp [hq]))⟩
    rw [pat_bindings]
    cases x <;> try (cases n <;> simp [pmatch] at h <;> done)
    rename_i tag ys
    cases n <;> cases tag <;> simp [pmatch] at h
    · split at h <;> try contradiction
      obtain ⟨i,w,he,hy⟩ := fromMatchList _ _ _ _ _ _ h hall
      exact ⟨i,w,he,(con_result ..).mpr ⟨_,_,rfl,hy,trivial⟩⟩
    · split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i ht _ he hl
      unfold same_ctor at he
      subst_vars
      obtain ⟨i,w,he,hy⟩ := fromMatchList _ _ _ _ _ _ h hall
      exact ⟨i,w,he,(con_result ..).mpr ⟨_,_,rfl,hy,ht⟩⟩
termination_by c s p => sizeOf p

theorem fromMatchList : ∀ envC s pats vs env_v env_v',
    pmatch_list envC s pats vs env_v = Match env_v' →
    EVERY pat_without_Pref_Pas pats →
    ∃ insts wildcards,
      env_v' = ZIP (pats_bindings pats, REVERSE insts) ++ env_v ∧
      v_of_pat_list envC pats insts wildcards = some (vs, [], []) := by
  intro c s p xs e e' h hp
  cases p <;> cases xs <;> rw [pmatch_list] at h <;> try contradiction
  · cases h
    exact ⟨[],[],by simp [pats_bindings,ZIP],by simp [v_of_pat_list]⟩
  · rename_i p ps x xs
    rw [EVERY] at hp
    split at h
    · split at h <;> contradiction
    · contradiction
    · rename_i mid hm
      obtain ⟨i,w,rfl,hx⟩ := fromMatch c s p x e mid hm hp.1
      obtain ⟨j,k,rfl,hy⟩ := fromMatchList _ _ _ _ _ _ h hp.2
      have hl := v_of_pat_insts_length.2 _ _ _ _ _ _ _ hy
      have hz : (pats_bindings ps).length = j.reverse.length := by simpa [LENGTH] using hl.symm
      refine ⟨i ++ j,w ++ k,?_,(cons_result ..).mpr ⟨_,_,j,k,rfl,?_,hy⟩⟩
      · simp [pats_bindings,REVERSE,zip_append _ _ _ _ hz]
      · have hi := v_of_pat_extend_insts.1 _ _ _ _ _ _ _ j hx
        simpa using v_of_pat_extend_wildcards.1 _ _ _ _ _ _ _ k hi
termination_by c s p => sizeOf p
end

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem pmatch_v_of_pat : (∀ envC s pat v env_v env_v',
     pmatch envC s pat v env_v = Match env_v' →
     pat_without_Pref_Pas pat →
     ∃ insts wildcards,
       env_v' = ZIP (pat_bindings pat, REVERSE insts) ++ env_v ∧ v_of_pat envC pat insts wildcards = some (v, [], [])) ∧
  ∀ envC s pats vs env_v env_v',
    pmatch_list envC s pats vs env_v = Match env_v' →
    EVERY pat_without_Pref_Pas pats →
    ∃ insts wildcards,
      env_v' = ZIP (pats_bindings pats, REVERSE insts) ++ env_v ∧
      v_of_pat_list envC pats insts wildcards = some (vs, [], []) := by
  exact ⟨fromMatch,fromMatchList⟩

/- HOL4: !envC s pat v env_v env_v'.
      pmatch envC s pat v env_v = Match env_v' ==>
      pat_without_Pref_Pas pat ==>
      ?insts wildcards.
        env_v' = ZIP (pat_bindings pat, REVERSE insts) ++ env_v /\
        v_of_pat_norest envC pat insts wildcards = SOME v -/
theorem pmatch_v_of_pat_norest : ∀ envC s pat v env_v env_v',
    pmatch envC s pat v env_v = Match env_v' →
    pat_without_Pref_Pas pat →
    ∃ insts wildcards,
      env_v' = ZIP (pat_bindings pat, REVERSE insts) ++ env_v ∧ v_of_pat_norest envC pat insts wildcards = some v := by
  intro c s p x e e' h hp
  simpa only [norest_iff] using pmatch_v_of_pat.1 c s p x e e' h hp

/- HOL4: !v nomatch_exn rows env.
      is_local (cf_cases v nomatch_exn rows env) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem reassocStar {A B C : hprop} {h : heap} :
    STAR (STAR A B) C h ↔ STAR A (STAR B C) h := by
  constructor
  · rintro ⟨u,c,ho,⟨a,b,hi,ha,hb⟩,hc⟩
    refine ⟨a,UNION b c,⟨?_,?_⟩,ha,b,c,⟨rfl,?_⟩,hb,hc⟩
    all_goals
      funext z
      have h1 := congrFun ho.1 z
      have h2 := congrFun ho.2 z
      have h3 := congrFun hi.1 z
      have h4 := congrFun hi.2 z
      simp [UNION,INTER,EMPTY] at h1 h2 h3 h4 ⊢
      grind only
  · rintro ⟨a,u,ho,ha,b,c,hi,hb,hc⟩
    refine ⟨UNION a b,c,⟨?_,?_⟩,⟨a,b,⟨rfl,?_⟩,ha,hb⟩,hc⟩
    all_goals
      funext z
      have h1 := congrFun ho.1 z
      have h2 := congrFun ho.2 z
      have h3 := congrFun hi.1 z
      have h4 := congrFun hi.2 z
      simp [UNION,INTER,EMPTY] at h1 h2 h3 h4 ⊢
      grind only

theorem localStable (F : hprop → (res → hprop) → Prop) : is_local (cfHeaps.local F) := by
  funext H Q
  apply propext
  constructor
  · intro hf h hh
    refine ⟨H,emp,Q,⟨h,EMPTY,⟨?_,?_⟩,hh,rfl⟩,hf,?_⟩
    · funext z; simp [UNION,EMPTY]
    · funext z; simp [INTER,EMPTY]
    · rintro r i ⟨a,b,hs,ha,_⟩
      exact ⟨a,b,hs,ha,(fun _ => True),trivial⟩
  · intro hf h hh
    obtain ⟨A,B,R,⟨a,b,hs,ha,hb⟩,hl,hq⟩ := hf h hh
    obtain ⟨C,D,S,hcd,hf',hr⟩ := hl a ha
    refine ⟨C,STAR D B,S,reassocStar.mp ⟨a,b,hs,hcd,hb⟩,hf',?_⟩
    intro r i hi
    obtain ⟨t,w,hw,ht,hb'⟩ := reassocStar.mpr (show STAR (S r) (STAR D B) i from hi)
    obtain ⟨j,g,hg,hj,hgc⟩ := hr r t ht
    have hswap : SPLIT t (g,j) := by
      refine ⟨?_,?_⟩
      · rw [← hg.1]; funext z; simp [UNION,or_comm]
      · funext z; simpa [INTER,and_comm] using congrFun hg.2 z
    obtain ⟨g',k,hk,_,hjb⟩ := reassocStar.mp
      (show STAR (STAR GC (R r)) B i from ⟨t,w,hw,⟨g,j,hswap,hgc,hj⟩,hb'⟩)
    have hswap' : SPLIT i (k,g') := by
      refine ⟨?_,?_⟩
      · rw [← hk.1]; funext z; simp [UNION,or_comm]
      · funext z; simpa [INTER,and_comm] using congrFun hk.2 z
    obtain ⟨x,y,hxy,hx,_⟩ := reassocStar.mp
      (show STAR (STAR (Q r) GC) GC i from ⟨k,g',hswap',hq r k hjb,(fun _ => True),trivial⟩)
    exact ⟨x,y,hxy,hx,(fun _ => True),trivial⟩

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem cf_cases_local : ∀ v nomatch_exn rows env, is_local (cf_cases v nomatch_exn rows env) := by
  intro x err rs e
  cases rs <;> rw [cf_cases] <;> exact localStable _

/- HOL4: ∀env exp. do_opapp [fv; argv] = SOME (env,exp) ⇒
   (app_basic p fv argv H Q ⇔ htriple_valid p exp env H Q) -/
theorem app_basic_iff_htriple_valid (fv argv : v) (p : ffi_proj φ) (H : hprop) (Q : res → hprop) : ∀ env exp, do_opapp [fv, argv] = some (env, exp) → (app_basic p fv argv H Q ↔ htriple_valid p exp env H Q) := by
  intro env exp hop
  constructor
  · intro happ st i k hs hi
    obtain ⟨env', exp', r, j, g, h, hsplit, hop', hq, heval⟩ := happ i k st hs hi
    rw [hop] at hop'
    cases hop'
    exact ⟨r, j, g, h, hsplit, hq, heval⟩
  · intro ht i k st hs hi
    obtain ⟨r, j, g, h, hsplit, hq, heval⟩ := ht st i k hs hi
    exact ⟨env, exp, r, j, g, h, hsplit, hop, hq, heval⟩

/- HOL4: app_basic (p:'ffi ffi_proj) (f: v) (x: v) H Q <=>
    case do_opapp [f; x] of
       SOME (env, exp) => htriple_valid p exp env H Q
     | NONE => ∀st h1 h2. SPLIT (st2heap p st) (h1,h2) ⇒ ¬ H h1 -/
theorem app_basic_eq_htriple_valid (p : ffi_proj φ) (f x : v) (H : hprop) (Q : res → hprop) :
    app_basic p f x H Q ↔
    match do_opapp [f, x] with
    | some (env, exp) => htriple_valid p exp env H Q
    | none => ∀ st h1 h2, SPLIT (st2heap p st) (h1,h2) → ¬ H h1 := by
  cases hop : do_opapp [f, x] with
  | some ea => exact app_basic_iff_htriple_valid f x p H Q ea.1 ea.2 hop
  | none =>
    constructor
    · intro happ st i k hs hi
      obtain ⟨env, exp, r, j, g, h, hsplit, hbad, _⟩ := happ i k st hs hi
      simp [hop] at hbad
    · intro ht i k st hs hi
      exact (ht st i k hs hi).elim

/- HOL4: !H1 H2 H3 H4 h1 h2 h3 h4.
    ((H1 * H2) (h1 UNION h2) ==> (H3 * H4) (h3 UNION h4)) ==>
    DISJOINT h1 h2 ==> H1 h1 ==> H2 h2 ==>
    ?u v. H3 u /\ H4 v /\ SPLIT (h3 UNION h4) (u, v) -/
theorem star_split : ∀ (H1 H2 : set (set α)) (H3 H4 : set (set β)) h1 h2 h3 h4,
    (STAR H1 H2 (UNION h1 h2) → STAR H3 H4 (UNION h3 h4)) →
    DISJOINT h1 h2 → H1 h1 → H2 h2 →
    ∃ u v, H3 u ∧ H4 v ∧ SPLIT (UNION h3 h4) (u, v) := by
  intro H1 H2 H3 H4 h1 h2 h3 h4 himp hd hh1 hh2
  obtain ⟨u, v, hs, hu, hv⟩ := himp ⟨h1, h2, ⟨rfl, hd⟩, hh1, hh2⟩
  exact ⟨u, v, hu, hv, hs⟩

/- HOL4: !e R. sound (p:'ffi ffi_proj) e R ==> sound (p:'ffi ffi_proj) e (\env. local (R env)) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem frameIn {s i k u w : heap} (hs : SPLIT s (i,k)) (hi : SPLIT i (u,w)) :
    SPLIT s (u, UNION w k) ∧ DISJOINT w k := by
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals
    funext z
    have h0 := congrFun hs.1 z
    have h1 := congrFun hs.2 z
    have h2 := congrFun hi.1 z
    have h3 := congrFun hi.2 z
    simp only [UNION,INTER,EMPTY] at h0 h1 h2 h3 ⊢
    grind only

theorem frameOut {t j w k g : heap} {Q R : res → hprop} {F : hprop} {r : res}
    (hwk : DISJOINT w k) (hs : SPLIT3 t (j,UNION w k,g)) (hr : R r j) (hw : F w)
    (hq : SEP_IMPPOST (STARPOST R F) (STARPOST Q GC)) :
    ∃ a b, SPLIT3 t (a,k,b) ∧ Q r a := by
  have hj : DISJOINT j w := by
    funext z
    have h := congrFun hs.2.1 z
    simp only [INTER,UNION,EMPTY] at h ⊢
    grind only
  obtain ⟨a,b,hab,ha,_⟩ := hq r (UNION j w) ⟨j,w,⟨rfl,hj⟩,hr,hw⟩
  refine ⟨a,UNION b g,⟨?_,?_,?_,?_⟩,ha⟩
  all_goals
    funext z
    have h0 := congrFun hs.1 z
    have h1 := congrFun hs.2.1 z
    have h2 := congrFun hs.2.2.1 z
    have h3 := congrFun hs.2.2.2 z
    have h4 := congrFun hwk z
    have h5 := congrFun hab.1 z
    have h6 := congrFun hab.2 z
    simp only [UNION,INTER,EMPTY] at h0 h1 h2 h3 h4 h5 h6 ⊢
    grind only

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem sound_local (p : ffi_proj φ) : ∀ e R, sound p e R → sound p e (fun env => cfHeaps.local (R env)) := by
  intro e R hr env H Q hl s i k hs hi
  obtain ⟨A,F,P,⟨u,w,hu,ha,hw⟩,hc,hq⟩ := hl i hi
  obtain ⟨hin,hd⟩ := frameIn hs hu
  obtain ⟨r,j,g,t,h3,hp,he⟩ := hr env A P hc s _ _ hin ha
  obtain ⟨a,b,hout,hq'⟩ := frameOut hd h3 hp hw hq
  exact ⟨r,a,b,t,hout,hq',he⟩

/- HOL4: !e. sound (p:'ffi ffi_proj) e (\env H Q. F) -/
theorem sound_false (p : ffi_proj φ) : ∀ e, sound p e (fun _ _ _ => False) := by
  intro e env H Q h
  exact h.elim

/- HOL4: !e. sound (p:'ffi ffi_proj) e (\env. local (\H Q. F)) -/
theorem sound_local_false (p : ffi_proj φ) : ∀ e, sound p e (fun _ => cfHeaps.local (fun _ _ => False)) := by
  intro e env H Q hlocal st i k hs hi
  unfold cfHeaps.local at hlocal
  obtain ⟨H1, H2, Q1, hstar, hfalse, _⟩ := hlocal i hi
  exact False.elim hfalse

/- HOL4: !clos body x env v H Q.
    do_opapp [clos; x] = SOME (env, body) ==>
    htriple_valid (p:'ffi ffi_proj) body env H Q ==>
    app_basic (p:'ffi ffi_proj) clos x H Q -/
theorem app_basic_of_htriple_valid (p : ffi_proj φ) : ∀ clos body x env (_v : α) H Q,
    do_opapp [clos, x] = some (env, body) →
    htriple_valid p body env H Q → app_basic p clos x H Q := by
  intro clos body x env _v H Q hop ht
  exact (app_basic_iff_htriple_valid clos x p H Q env body hop).mpr ht

/- HOL4: !ns xvs env body H Q.
    ns <> [] ==>
    LENGTH ns = LENGTH xvs ==>
    htriple_valid (p:'ffi ffi_proj) body (extend_env ns xvs env) H Q ==>
    app (p:'ffi ffi_proj) (naryClosure env ns body) xvs H Q -/
theorem app_of_htriple_valid (p : ffi_proj φ) : ∀ ns xvs env body H Q,
    ns ≠ [] → LENGTH ns = LENGTH xvs →
    htriple_valid p body (extend_env ns xvs env) H Q →
    app p (naryClosure env ns body) xvs H Q := by
  intro ns
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rintro (_ | ⟨x,xs⟩) e b H Q _ hl ht
    · simp [LENGTH] at hl
    simp [LENGTH] at hl
    cases ns with
    | nil =>
      simp at hl
      have hx := List.eq_nil_of_length_eq_zero hl.symm
      subst xs
      rw [app]
      refine app_basic_of_htriple_valid p _ b _ {e with v := nsBind n x e.v} () _ _ ?_ ht
      simp [naryClosure,naryFun,do_opapp]
    | cons m ms =>
      cases xs with
      | nil => simp at hl
      | cons y ys =>
        apply addArg (e := {e with v := nsBind n x e.v}) (n := m) (a := naryFun ms b)
          (by simp [do_opapp,naryClosure,naryFun])
        exact ih _ _ _ _ _ (by simp) hl ht

/- HOL4: !f body params xvs funs naryfuns env H Q fvs.
    params <> [] ==>
    LENGTH params = LENGTH xvs ==>
    naryfuns = letrec_pull_params funs ==>
    ALL_DISTINCT (MAP (\ (f,_,_). f) naryfuns) ==>
    find_recfun f naryfuns = SOME (params, body) ==>
    htriple_valid (p:'ffi ffi_proj) body
      (extend_env_rec (MAP (\ (f,_,_). f) naryfuns) fvs params xvs env)
      H Q ==>
    fvs = MAP (\ (f,_,_). naryRecclosure env naryfuns f) naryfuns ==>
    app (p:'ffi ffi_proj) (naryRecclosure env naryfuns f) xvs H Q -/
theorem app_rec_of_htriple_valid_aux (p : ffi_proj φ) :
    ∀ f body params xvs funs naryfuns env H Q fvs,
    params ≠ [] → LENGTH params = LENGTH xvs →
    naryfuns = letrec_pull_params funs →
    ALL_DISTINCT (MAP Prod.fst naryfuns) →
    find_recfun f naryfuns = some (params, body) →
    htriple_valid p body (extend_env_rec (MAP Prod.fst naryfuns) fvs params xvs env) H Q →
    fvs = MAP (fun (f,_,_) => naryRecclosure env naryfuns f) naryfuns →
    app p (naryRecclosure env naryfuns f) xvs H Q := by
  rintro f b ns xs fs _ e H Q _ hn hl rfl hd hf ht rfl
  have h1 : MAP Prod.fst (letrec_pull_params fs) = MAP Prod.fst fs :=
    letrec_pull_params_names fs (fun n => n)
  have h2 := letrec_pull_params_names fs (fun n => naryRecclosure e (letrec_pull_params fs) n)
  rw [h1] at hd
  rw [h1,h2,extend_env_rec,extend_env_v_rec,build_rec_env_zip] at ht
  cases ns with
  | nil => contradiction
  | cons n ns =>
    cases xs with
    | nil => simp [LENGTH] at hl
    | cons x xs =>
      have hop := (do_opapp_naryRecclosure fs f n ns b x e _ _ hf).mpr ⟨hd,rfl,rfl⟩
      rw [extend_env_v] at ht
      simp [LENGTH] at hl
      cases ns with
      | nil =>
        simp at hl
        have hx := List.eq_nil_of_length_eq_zero hl.symm
        subst xs
        rw [app]
        exact app_basic_of_htriple_valid p _ _ _ _ () _ _ hop ht
      | cons m ms =>
        cases xs with
        | nil => simp at hl
        | cons y ys =>
          apply addArg (n := m) (a := naryFun ms b) hop
          exact app_of_htriple_valid p (m::ms) _ _ b _ _ (by simp) hl ht
/- HOL4: !f params body funs xvs env H Q.
    params <> [] ==>
    LENGTH params = LENGTH xvs ==>
    ALL_DISTINCT (MAP (\ (f,_,_). f) funs) ==>
    find_recfun f (letrec_pull_params funs) = SOME (params, body) ==>
    htriple_valid (p:'ffi ffi_proj) body
      (extend_env_rec
         (MAP (\ (f,_,_). f) funs)
         (MAP (\ (f,_,_). naryRecclosure env (letrec_pull_params funs) f) funs)
         params xvs env)
       H Q ==>
    app (p:'ffi ffi_proj) (naryRecclosure env (letrec_pull_params funs) f) xvs H Q -/
theorem app_rec_of_htriple_valid (p : ffi_proj φ) : ∀ f params body funs xvs env H Q,
    params ≠ [] → LENGTH params = LENGTH xvs →
    ALL_DISTINCT (MAP Prod.fst funs) →
    find_recfun f (letrec_pull_params funs) = some (params, body) →
    htriple_valid p body (extend_env_rec (MAP Prod.fst funs)
      (MAP (fun (f,_,_) => naryRecclosure env (letrec_pull_params funs) f) funs)
      params xvs env) H Q →
    app p (naryRecclosure env (letrec_pull_params funs) f) xvs H Q := by
  intro f ns b fs xs e H Q hn hl hd hf ht
  have h1 : MAP Prod.fst (letrec_pull_params fs) = MAP Prod.fst fs :=
    letrec_pull_params_names fs (fun n => n)
  refine app_rec_of_htriple_valid_aux p f b ns xs fs _ e H Q _ hn hl rfl
    (h1.symm ▸ hd) hf ?_ rfl
  rw [h1,letrec_pull_params_names fs (fun n => naryRecclosure e (letrec_pull_params fs) n)]
  exact ht

/- HOL4: SPLIT s (x,{y}) <=> (s = y INSERT x) /\ ~(y IN x) -/
theorem SPLIT_SING_2 (s x : set α) (y : α) :
    SPLIT s (x, INSERT y EMPTY) ↔ s = INSERT y x ∧ y ∉ x := by
  change (UNION x (INSERT y EMPTY) = s ∧ DISJOINT x (INSERT y EMPTY)) ↔ _
  constructor
  · intro h
    rcases h with ⟨hunion, hdisj⟩
    constructor
    · funext z
      apply propext
      have hz := congrFun hunion z
      simpa [UNION, INSERT, EMPTY, eq_comm, or_comm] using hz.symm
    · intro hyx
      have hz := congrFun hdisj y
      have hm : INTER x (INSERT y EMPTY) y := ⟨hyx, Or.inl rfl⟩
      rw [hdisj] at hm
      exact hm
  · rintro ⟨hs, hnot⟩
    subst s
    constructor
    · funext z
      apply propext
      simp [UNION, INSERT, EMPTY, eq_comm, or_comm]
    · unfold DISJOINT INTER EMPTY INSERT
      funext z
      apply propext
      constructor
      · rintro ⟨hz, he | hf⟩
        · subst z
          exact hnot hz
        · exact hf
      · exact False.elim

/- HOL4: !s t x. s SUBSET t /\ x IN s ==> x IN t -/
theorem SUBSET_IN : ∀ (s t : set α) x, SUBSET s t ∧ x ∈ s → x ∈ t := by
  rintro s t x ⟨hsub, hx⟩
  exact hsub x hx

/- HOL4: SPLIT (st2heap p st) (c,{FFI_part s u ns ts}) ==>
    !s1 ts1. ~(FFI_part s1 u ns ts1 IN c) -/
theorem SPLIT_FFI_SET_IMP_DISJOINT : ∀ (p : ffi_proj φ) st c s u ns ts,
    SPLIT (st2heap p st) (c, INSERT (FFI_part s u ns ts) EMPTY) →
    ∀ s1 ts1, FFI_part s1 u ns ts1 ∉ c := by
  intro p st c s u ns ts h t us ht
  have spec : ∀ x ys, FFI_part x u ns ys ∈ st2heap p st →
      ns ≠ [] ∧ ys = FILTER (ffi_has_index_in ns) st.ffi.io_events ∧
      ∀ n ∈ ns, FLOOKUP (p.1 st.ffi.ffi_state) n = some x := by
    intro x ys hm
    rcases hm with hm | hm
    · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ hm)
    unfold ffi2heap at hm
    split at hm
    · rcases hm with he | ⟨_,_,_,_,he,_,hn,hy,hf⟩
      · contradiction
      cases he
      exact ⟨hn,hy,hf⟩
    · rcases hm with he | he <;> contradiction
  obtain ⟨hn,hs,hf⟩ := spec s ts (by rw [← h.1]; exact Or.inr (Or.inl rfl))
  obtain ⟨_,hts,hg⟩ := spec t us (by rw [← h.1]; exact Or.inl ht)
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hn
  have he := Option.some.inj ((hg m hm).symm.trans (hf m hm))
  subst t
  rw [hts,← hs] at ht
  have hh := congrFun h.2 (FFI_part s u ns ts)
  exact Eq.mp hh ⟨ht,Or.inl rfl⟩

/- HOL4: SPLIT (st2heap p st) ({Mem y xs},c) ==>
    !ys. ~(Mem y ys IN c) -/
theorem SPLIT_IMP_Mem_NOT_IN : ∀ (p : ffi_proj φ) st y xs c,
    SPLIT (st2heap p st) (INSERT (Mem y xs) EMPTY, c) → ∀ ys, Mem y ys ∉ c := by
  intro p st y xs c h ys hy
  have spec : ∀ z, Mem y z ∈ st2heap p st → Mem y z ∈ store2heap st.refs := by
    intro z hz
    exact Or.resolve_right hz (Mem_NOT_IN_ffi2heap _ _ _ _)
  have hx := spec xs (by rw [← h.1]; exact Or.inl (Or.inl rfl))
  have he := store2heap_IN_unique_key _ _ _ hx ys (spec ys (by rw [← h.1]; exact Or.inr hy))
  subst ys
  exact Eq.mp (congrFun h.2 (Mem y xs)) ⟨Or.inl rfl,hy⟩

/- HOL4: !ns f. FLOOKUP (f |++ MAP (λn. (n,s)) ns) m =
           if MEM m ns then SOME s else FLOOKUP f m -/
theorem FLOOKUP_FUPDATE_LIST (s : β) (m : α) : ∀ ns f,
    FLOOKUP (FUPDATE_LIST f (MAP (fun n => (n,s)) ns)) m =
      if MEM m ns then some s else FLOOKUP f m := by
  intro ns
  induction ns with
  | nil => simp [FUPDATE_LIST,MAP,MEM]
  | cons n ns ih =>
    intro f
    change FLOOKUP (FUPDATE_LIST (FUPDATE f (n,s)) (MAP _ ns)) m = _
    rw [ih]
    by_cases h : m ∈ ns <;> simp [MEM,h,FUPDATE,FLOOKUP]

/- HOL4: !p2. ALL_DISTINCT (FLAT p2) /\ MEM ns' p2 /\ MEM ns p2 /\
         MEM m ns' /\ MEM m ns ==> ns = ns' -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem flatSplit {a b : List α} (h : ALL_DISTINCT (a ++ b)) :
    ALL_DISTINCT b ∧ ∀ x ∈ a, x ∉ b := by
  induction a with
  | nil => simp_all
  | cons x xs ih =>
    simp only [List.cons_append,ALL_DISTINCT,List.mem_append,not_or] at h
    obtain ⟨hb,ht⟩ := ih h.2
    exact ⟨hb,fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ h.1.2) (ht y)⟩

theorem flatMem {x : α} {a : List α} {l : List (List α)} (h : a ∈ l) (hx : x ∈ a) :
    x ∈ FLAT l := by
  induction l with
  | nil => contradiction
  | cons b bs ih =>
    rw [FLAT,List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (ih h)

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem ALL_DISTINCT_FLAT_MEM_IMP (ns' ns : List α) (m : α) : ∀ p2,
    ALL_DISTINCT (FLAT p2) ∧ MEM ns' p2 ∧ MEM ns p2 ∧ MEM m ns' ∧ MEM m ns → ns = ns' := by
  intro l
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    simp only [FLAT,MEM,List.mem_cons]
    rintro ⟨hd,h1,h2,hx,hy⟩
    obtain ⟨ht,ha⟩ := flatSplit hd
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · exact False.elim (ha m hx (flatMem h2 hy))
    · exact False.elim (ha m hy (flatMem h1 hx))
    · exact ih ⟨ht,h1,h2,hx,hy⟩

/- HOL4: !p2. ALL_DISTINCT (FLAT (MAP FST p2)) /\
         MEM (ns,u') p2 /\ MEM (ns,u) p2 /\ ns <> [] ==> u = u' -/
theorem ALL_DISTINCT_FLAT_FST_IMP (ns : List α) (u' u : β) : ∀ p2,
    ALL_DISTINCT (FLAT (MAP Prod.fst p2)) ∧ MEM (ns,u') p2 ∧ MEM (ns,u) p2 ∧ ns ≠ [] → u = u' := by
  intro l
  induction l with
  | nil => simp [MEM]
  | cons a l ih =>
    simp only [MAP, List.map_cons,FLAT,MEM,List.mem_cons]
    rintro ⟨hd,h1,h2,hn⟩
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨ht,ha⟩ := flatSplit hd
    rcases h1 with rfl | h1 <;> rcases h2 with he | h2
    · exact (Prod.mk.inj he).2
    · exact False.elim (ha m hm (flatMem (List.mem_map_of_mem (f := Prod.fst) h2) hm))
    · subst a
      exact False.elim (ha m hm (flatMem (List.mem_map_of_mem (f := Prod.fst) h1) hm))
    · exact ih ⟨ht,h1,h2,hn⟩

/- HOL4: app_ptr_eq v1 v2 H Q <=>
    no_closures v1 /\ no_closures v2 /\ types_match v1 v2 /\
    (H ==>> Q (Val (Boolv F))) /\
    (v1 = v2 ==> H ==>> Q (Val (Boolv T))) -/
theorem app_ptr_eq_cases (v1 v2 : v) (H : set (set α)) (Q : res → set (set α)) :
    app_ptr_eq v1 v2 H Q ↔
    no_closures v1 ∧ no_closures v2 ∧ types_match v1 v2 ∧
    SEP_IMP H (Q (Val (Boolv False))) ∧ (v1 = v2 → SEP_IMP H (Q (Val (Boolv True)))) := by
  classical
  constructor
  · rintro ⟨hn1, hn2, ht, hb⟩
    exact ⟨hn1, hn2, ht, hb False False.elim, fun he => hb True (fun _ => he)⟩
  · rintro ⟨hn1, hn2, ht, hf, htrue⟩
    refine ⟨hn1, hn2, ht, ?_⟩
    intro b hb
    by_cases h : b
    · have he : b = True := propext (iff_true_intro h)
      rw [he]
      exact htrue (hb h)
    · have he : b = False := propext (iff_false_intro h)
      rw [he]
      exact hf

/- HOL4: no_closures v1 /\ no_closures v2 /\ types_match v1 v2 ==>
  app_ptr_eq v1 v2 H
    (POSTv v. H * &(?b. v = Boolv b /\ (b ==> v1 = v2))) -/
theorem app_ptr_eq_spec (v1 v2 : v) (H : hprop) :
    no_closures v1 ∧ no_closures v2 ∧ types_match v1 v2 →
    app_ptr_eq v1 v2 H (POSTv fun v => STAR H (set_sep.cond (∃ b, v = Boolv b ∧ (b → v1 = v2)))) := by
  intro hprops
  unfold app_ptr_eq
  rcases hprops with ⟨hn1, hn2, hty⟩
  refine ⟨hn1, hn2, hty, ?_⟩
  intro b hb s hs
  refine ⟨s, EMPTY, ?_, hs, ?_⟩
  · change UNION s EMPTY = s ∧ DISJOINT s EMPTY
    constructor
    · funext x
      simp [UNION, EMPTY]
    · unfold DISJOINT INTER EMPTY
      funext x
      simp [INTER, EMPTY]
  · change EMPTY = EMPTY ∧ ∃ b', Boolv b = Boolv b' ∧ (b' → v1 = v2)
    exact ⟨rfl, ⟨b, rfl, hb⟩⟩

/- HOL4: !e. is_local (cf (p:'ffi ffi_proj) e env) -/
theorem cf_local (p : ffi_proj φ) (env : sem_env v) : ∀ e, is_local (cf p e env) := by
  intro x
  cases x <;> rw [cf.eq_def] <;> dsimp only
  all_goals try exact localStable _
  all_goals try exact cf_local p env _
  all_goals split <;> try exact localStable _
  case h_36 =>
    rename_i xs _ _
    rcases dest_opapp (App Opapp xs) with _ | ⟨f,ys⟩ <;> exact localStable _
  case Let.isTrue =>
    rename_i n a b h
    cases Fun_body a <;> exact localStable _
termination_by x => sizeOf x

/- HOL4: !l n.
   n < LENGTH l ==>
   DROP n l = EL n l :: DROP (SUC n) l -/
theorem DROP_EL_CONS [Nonempty α] : ∀ (l : List α) n,
    n < LENGTH l → DROP n l = EL n l :: DROP (n + 1) l := by
  intro l n
  induction n generalizing l with
  | zero =>
    intro hn
    cases l with
    | nil => simp [LENGTH] at hn
    | cons x xs => simp [DROP, EL, HD, TL, LENGTH]
  | succ n ih =>
    intro hn
    cases l with
    | nil => simp [LENGTH] at hn
    | cons x xs =>
      have hn' : n < LENGTH xs := by simpa [LENGTH] using (Nat.lt_of_succ_lt_succ hn)
      simpa [DROP, EL, TL] using ih xs hn'

/- HOL4: (\ (x,_,_). x) = FST -/
theorem FST_rw : (fun (x,_,_) => x) = (Prod.fst : α × β × γ → α) := by
  rfl

/- HOL4: !funs e.
    let naryfuns = letrec_pull_params funs in
    (∀x. MEM x naryfuns ==>
         sound (p:'ffi ffi_proj) (SND (SND x))
           (cf (p:'ffi ffi_proj) (SND (SND x)))) ==>
    sound (p:'ffi ffi_proj) e (cf (p:'ffi ffi_proj) e) ==>
    !fns rest.
      funs = rest ++ fns ==>
      let naryrest = letrec_pull_params rest in
      let naryfns = letrec_pull_params fns in
      sound (p:'ffi ffi_proj) (Letrec funs e)
        (\env H Q.
           let fvs = MAP (\ (f,_,_). naryRecclosure env naryfuns f) naryfuns in
           ALL_DISTINCT (MAP (\ (f,_,_). f) naryfuns) /\
           fun_rec_aux (p:'ffi ffi_proj)
             (MAP (\ (f,_,_). f) naryfuns) fvs
             (MAP (\ (_,ns,_). ns) naryfns)
             (DROP (LENGTH naryrest) fvs)
             (MAP (\x. cf (p:'ffi ffi_proj) (SND (SND x))) naryfns)
             (cf (p:'ffi ffi_proj) e) env H Q) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem lookupMember (gs : List Group) (f : varN) (ns : List varN) (b : exp)
    (hd : ALL_DISTINCT (MAP Prod.fst gs)) (hm : (f,ns,b) ∈ gs) :
    find_recfun f gs = some (ns,b) := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨k,u,a⟩ := g
    simp only [MAP,List.map_cons,ALL_DISTINCT] at hd
    rw [find_recfun]
    rcases List.mem_cons.mp hm with he | htail
    · cases he; simp
    · have hn : k ≠ f := by
        intro h; subst k
        exact hd.1 (List.mem_map_of_mem (f := Prod.fst) htail)
      rw [if_neg hn]
      exact ih hd.2 htail

theorem finishRec (p : ffi_proj φ) (fs : List (varN × varN × exp)) (e : exp)
    (env : sem_env v) (H : hprop) (Q : res → hprop)
    (hd : ALL_DISTINCT (MAP Prod.fst (letrec_pull_params fs)))
    (hs : ∀ x, MEM x (letrec_pull_params fs) → sound p x.2.2 (cf p x.2.2))
    (gs : List Group) (hm : ∀ x ∈ gs, x ∈ letrec_pull_params fs) :
    let all := letrec_pull_params fs
    let vals := fun x : Group => naryRecclosure env all x.1
    fun_rec_aux p (MAP Prod.fst all) (MAP vals all) (MAP (fun x => x.2.1) gs)
      (MAP vals gs) (MAP (fun x => cf p x.2.2) gs) (cf p e) env H Q →
    cf p e {env with v := build_rec_env fs env env.v} H Q := by
  have hn : MAP Prod.fst (letrec_pull_params fs) = MAP Prod.fst fs :=
    letrec_pull_params_names fs (fun n => n)
  induction gs with
  | nil =>
    dsimp only
    simp only [MAP,List.map_nil,fun_rec_aux,extend_env_rec]
    have hv : MAP (fun x => naryRecclosure env (letrec_pull_params fs) x.1) (letrec_pull_params fs) =
        MAP (fun x => naryRecclosure env (letrec_pull_params fs) x.1) fs :=
      letrec_pull_params_names fs (fun n => naryRecclosure env (letrec_pull_params fs) n)
    intro h
    unfold MAP at hn hv
    rw [hn,hv] at h
    have he := extend_env_rec_build_rec_env fs env env.v
    unfold MAP at he
    rw [he] at h
    exact h
  | cons g gs ih =>
    obtain ⟨f,ns,b⟩ := g
    have hmem := hm (f,ns,b) (by simp)
    have hf := lookupMember _ _ _ _ hd hmem
    have hne := letrec_pull_params_nonnil_params _ _ _ _ hmem
    dsimp only
    simp only [MAP,List.map_cons,fun_rec_aux]
    intro h
    apply ih (fun x hx => hm x (by simp [hx]))
    apply h
    constructor
    · exact curried_naryRecclosure p env fs f _ ns b (hn ▸ hd) hf rfl
    · intro xs J R hl hc
      exact app_rec_of_htriple_valid_aux p f b ns xs fs _ env J R _ hne hl.symm rfl hd hf
        (hs _ hmem _ _ _ hc) rfl

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem cf_letrec_sound_aux (p : ffi_proj φ) : ∀ funs e,
    let naryfuns := letrec_pull_params funs
    (∀ x, MEM x naryfuns → sound p x.2.2 (cf p x.2.2)) →
    sound p e (cf p e) →
    ∀ fns rest, funs = rest ++ fns →
    let naryrest := letrec_pull_params rest
    let naryfns := letrec_pull_params fns
    sound p (Letrec funs e) (fun env H Q =>
      let fvs := MAP (fun (f,_,_) => naryRecclosure env naryfuns f) naryfuns
      ALL_DISTINCT (MAP Prod.fst naryfuns) ∧
      fun_rec_aux p (MAP Prod.fst naryfuns) fvs
        (MAP (fun (_,ns,_) => ns) naryfns) (DROP (LENGTH naryrest) fvs)
        (MAP (fun x => cf p x.2.2) naryfns) (cf p e) env H Q) := by
  intro fs e all hs he gs rs hr rest tail env H Q
  dsimp only
  rintro ⟨hd,ha⟩
  have hm : all = rest ++ tail := by
    unfold all rest tail
    rw [hr,letrec_pull_params_append]
  have dropEq : ∀ vfn : Group → v, DROP (LENGTH rest) (MAP vfn all) = MAP vfn tail := by
    intro vfn
    rw [hm]
    simp [DROP,LENGTH,MAP]
  rw [dropEq] at ha
  have hc := finishRec p fs e env H Q hd hs tail (by intro x hx; change x ∈ all; rw [hm]; simp [hx]) ha
  have hn : MAP Prod.fst all = MAP Prod.fst fs := letrec_pull_params_names fs (fun n => n)
  rw [hn] at hd
  intro s i k hsp hi
  obtain ⟨r,j,g,t,h3,hq,hev⟩ := he _ _ _ hc s i k hsp hi
  refine ⟨r,j,g,t,h3,hq,?_⟩
  have eq : ∀ ck, evaluate_ck ck s env [Letrec fs e] =
      evaluate_ck ck s {env with v := build_rec_env fs env env.v} [e] := by
    intro ck
    unfold evaluate_ck
    rw [evaluate,if_pos hd]
  simpa only [evaluate_to_heap,eq] using hev

/- HOL4: !funs e.
   (!x. MEM x (letrec_pull_params funs) ==>
        sound (p:'ffi ffi_proj) (SND (SND x))
          (cf (p:'ffi ffi_proj) (SND (SND x)))) ==>
   sound (p:'ffi ffi_proj) e (cf (p:'ffi ffi_proj) e) ==>
   sound (p:'ffi ffi_proj) (Letrec funs e)
     (\env H Q.
       let fvs = MAP
         (\ (f,_,_). naryRecclosure env (letrec_pull_params funs) f)
         funs in
       ALL_DISTINCT (MAP (\ (f,_,_). f) funs) /\
       fun_rec_aux (p:'ffi ffi_proj)
         (MAP (\ (f,_,_). f) funs) fvs
         (MAP (\ (_,ns,_). ns) (letrec_pull_params funs)) fvs
         (MAP (\x. cf (p:'ffi ffi_proj) (SND (SND x)))
            (letrec_pull_params funs))
         (cf (p:'ffi ffi_proj) e) env H Q) -/
theorem cf_letrec_sound (p : ffi_proj φ) : ∀ funs e,
    (∀ x, MEM x (letrec_pull_params funs) → sound p x.2.2 (cf p x.2.2)) →
    sound p e (cf p e) →
    sound p (Letrec funs e) (fun env H Q =>
      let fvs := MAP (fun (f,_,_) => naryRecclosure env (letrec_pull_params funs) f) funs
      ALL_DISTINCT (MAP Prod.fst funs) ∧
      fun_rec_aux p (MAP Prod.fst funs) fvs
        (MAP (fun (_,ns,_) => ns) (letrec_pull_params funs)) fvs
        (MAP (fun x => cf p x.2.2) (letrec_pull_params funs)) (cf p e) env H Q) := by
  intro fs e hs he env H Q h
  have hn : MAP Prod.fst (letrec_pull_params fs) = MAP Prod.fst fs :=
    letrec_pull_params_names fs (fun n => n)
  apply cf_letrec_sound_aux p fs e hs he fs [] rfl env H Q
  dsimp only
  rw [hn,letrec_pull_params_names fs (fun n => naryRecclosure env (letrec_pull_params fs) n)]
  exact h

/- HOL4: (!envC refs p v env.
    pmatch envC [] p v env <> Match_type_error ==>
    pmatch envC refs p v env = pmatch envC [] p v env) /\
  (!envC refs ps vs env.
    pmatch_list envC [] ps vs env <> Match_type_error ==>
    pmatch_list envC refs ps vs env = pmatch_list envC [] ps vs env) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

mutual
theorem matchEmpty (c : env_ctor) (s : store v) (p : pat) (x : v) (e : List (varN × v))
    (h : pmatch c [] p x e ≠ Match_type_error) :
    pmatch c s p x e = pmatch c [] p x e := by
  cases p with
  | Pany | Pvar => simp [pmatch]
  | Plit => cases x <;> simp [pmatch]
  | Pas p n =>
    rw [pmatch] at h ⊢
    exact matchEmpty _ _ _ _ _ h
  | Ptannot p t =>
    rw [pmatch] at h ⊢
    exact matchEmpty _ _ _ _ _ h
  | Pref =>
    cases x <;> simp [pmatch,store_lookup,LENGTH] at h
  | Pcon n ps =>
    cases x <;> try (cases n <;> simp [pmatch] <;> done)
    rename_i tag ys
    cases n <;> cases tag <;> simp only [pmatch] at h ⊢
    all_goals
      repeat' first | rfl | exact matchEmptyList _ _ _ _ _ h | (split <;> simp_all only [if_true,if_false])
termination_by sizeOf p

theorem matchEmptyList (c : env_ctor) (s : store v) (ps : List pat) (xs : List v) (e : List (varN × v))
    (h : pmatch_list c [] ps xs e ≠ Match_type_error) :
    pmatch_list c s ps xs e = pmatch_list c [] ps xs e := by
  cases ps <;> cases xs <;> simp only [pmatch_list] at h ⊢
  rename_i p ps x xs
  have hn : pmatch c [] p x e ≠ Match_type_error := by
    intro he; rw [he] at h; exact h rfl
  rw [matchEmpty c s p x e hn]
  cases he : pmatch c [] p x e <;> rw [he] at h
  · have ht : pmatch_list c [] ps xs e ≠ Match_type_error := by
      intro he; rw [he] at h; exact h rfl
    rw [matchEmptyList c s ps xs e ht]
  · exact matchEmptyList _ _ _ _ _ h
termination_by sizeOf ps
end

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem pmatch_NIL_IMP : (∀ envC refs p v env, pmatch envC [] p v env ≠ Match_type_error → pmatch envC refs p v env = pmatch envC [] p v env) ∧
  ∀ envC refs ps vs env,
    pmatch_list envC [] ps vs env ≠ Match_type_error → pmatch_list envC refs ps vs env = pmatch_list envC [] ps vs env := by
  exact ⟨matchEmpty,matchEmptyList⟩

/- HOL4: !v env H Q nomatch_exn rows p st h_i h_k.
   EVERY (\b. sound p (SND b) (cf p (SND b))) rows ==>
   cf_cases v nomatch_exn (MAP (\r. (FST r, cf p (SND r))) rows) env H Q ==>
   SPLIT (st2heap p st) (h_i, h_k) ==> H h_i ==>
   ?r h_f h_g heap.
     can_pmatch_all env.c st.refs (MAP FST rows) v /\
     SPLIT3 heap (h_f, h_k, h_g) /\
     Q r h_f /\
     case r of
       | Val v' => ?ck st'.
         evaluate_match (st with clock := ck) env v rows nomatch_exn =
         (st', Rval [v']) /\
         st'.next_type_stamp = st.next_type_stamp /\
         st'.next_exn_stamp = st.next_exn_stamp /\
         st2heap p st' = heap
       | Exn e => ?ck st'.
         evaluate_match (st with clock := ck) env v rows nomatch_exn =
         (st', Rerr (Rraise e)) /\
         st'.next_type_stamp = st.next_type_stamp /\
         st'.next_exn_stamp = st.next_exn_stamp /\
         st2heap p st' = heap
       | FFIDiv name conf bytes => ∃ck st'.
         evaluate_match (st with clock := ck) env v rows nomatch_exn =
         (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes FFI_diverged)))) /\
         st'.next_type_stamp = st.next_type_stamp /\
         st'.next_exn_stamp = st.next_exn_stamp /\
         st2heap p st' = heap
       | Div io =>
         (∀ck. ?st'. evaluate_match (st with clock := ck) env v rows nomatch_exn =
             (st', Rerr (Rabort Rtimeout_error))) /\
         lprefix_lub$lprefix_lub (IMAGE (\ck. fromList (FST(evaluate_match (st with clock := ck) env v rows nomatch_exn)).ffi.io_events) UNIV) io -/
theorem cf_cases_evaluate_match : ∀ v env H Q nomatch_exn (rows : List (pat × exp))
    (p : ffi_proj φ) st h_i h_k,
    EVERY (fun b => sound p b.2 (cf p b.2)) rows →
    cf_cases v nomatch_exn (MAP (fun r => (r.1, cf p r.2)) rows) env H Q →
    SPLIT (st2heap p st) (h_i, h_k) → H h_i →
    ∃ r h_f h_g heap, can_pmatch_all env.c st.refs (MAP Prod.fst rows) v ∧
      SPLIT3 heap (h_f, h_k, h_g) ∧ Q r h_f ∧
      match r with
      | .Val x => ∃ ck st',
          evaluate_match { st with clock := ck } env v rows nomatch_exn = (st', Rval [x]) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .Exn x => ∃ ck st',
          evaluate_match { st with clock := ck } env v rows nomatch_exn = (st', Rerr (Rraise x)) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .FFIDiv name conf bytes => ∃ ck st',
          evaluate_match { st with clock := ck } env v rows nomatch_exn =
            (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes FFI_diverged)))) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .Div io =>
          (∀ ck, ∃ st', evaluate_match { st with clock := ck } env v rows nomatch_exn =
            (st', Rerr (Rabort Rtimeout_error))) ∧
          lprefix_lub (IMAGE (fun ck =>
            llist.fromList (evaluate_match { st with clock := ck } env v rows nomatch_exn).1.ffi.io_events) UNIV) io := by
  intro x env H Q err rows p st i k
  induction rows generalizing H Q i k with
  | nil =>
    intro _ hc hs hi
    rw [show MAP (fun r : pat × exp => (r.1,cf p r.2)) [] = [] from rfl,cf_cases] at hc
    obtain ⟨A,F,P,⟨u,w,hu,ha,hw⟩,hc,hq⟩ := hc i hi
    obtain ⟨hin,hd⟩ := frameIn hs hu
    obtain ⟨a,b,hout,hq'⟩ := frameOut hd (splitEmpty hin) (hc u ha) hw hq
    refine ⟨Exn err,a,b,_,?_,hout,hq',st.clock,st,?_,rfl,rfl,rfl⟩
    · simp [MAP,can_pmatch_all]
    · simp [evaluate_match]
  | cons row rows ih =>
    obtain ⟨pat,e⟩ := row
    intro he hc hs hi
    rw [EVERY] at he
    simp only [MAP,List.map_cons,cf_cases] at hc
    obtain ⟨A,F,P,⟨u,w,hu,ha,hw⟩,⟨ht,hv⟩,hq⟩ := hc i hi
    obtain ⟨hin,hd⟩ := frameIn hs hu
    obtain ⟨hty,hpat,hdist⟩ := hv st.refs
    unfold pat_typechecks at hty
    cases hm : pmatch env.c st.refs pat x [] with
    | Match_type_error => contradiction
    | No_match =>
      have hn : ¬∃ is ws, v_of_pat_norest env.c pat is ws = some x := by
        rintro ⟨is,ws,hsome⟩
        have := v_of_pat_norest_pmatch _ st.refs _ _ [] _ _ hsome
        rw [hm] at this
        contradiction
      rw [if_neg hn] at ht
      obtain ⟨r,j,g,t,hcan,h3,hp,hev⟩ := ih _ _ _ _ he.2 ht hin ha
      obtain ⟨a,b,hout,hq'⟩ := frameOut hd h3 hp hw hq
      refine ⟨r,a,b,t,?_,hout,hq',?_⟩
      · simpa [MAP,can_pmatch_all,hm] using hcan
      · have eq : ∀ ck, evaluate_match {st with clock := ck} env x ((pat,e)::rows) err =
            evaluate_match {st with clock := ck} env x rows err := by
          intro ck
          rw [evaluate_match,if_pos hdist]
          simp only [hm]
        simpa only [eq] using hev
    | Match bs =>
      obtain ⟨is,ws,rfl,hv⟩ := pmatch_v_of_pat_norest _ _ _ _ _ _ hm hpat
      rw [if_pos (show ∃ is ws, v_of_pat_norest env.c pat is ws = some x from ⟨is,ws,hv⟩)] at ht
      obtain ⟨hcan,hrow⟩ := ht _ _ hv
      have hl := v_of_pat_norest_insts_length _ _ _ _ _ hv
      have hz : LENGTH (REVERSE (pat_bindings pat)) = LENGTH is := by
        simp [LENGTH,REVERSE] at hl ⊢
        exact hl.symm
      unfold extend_env at hrow
      rw [extend_env_v_zip _ _ _ hz] at hrow
      simp only [REVERSE,List.reverse_reverse] at hrow
      obtain ⟨r,j,g,t,h3,hp,hev⟩ := he.1 _ _ _ hrow st _ _ hin ha
      obtain ⟨a,b,hout,hq'⟩ := frameOut hd h3 hp hw hq
      refine ⟨r,a,b,t,?_,hout,hq',?_⟩
      · simp [MAP,can_pmatch_all,hm]
        simp only [List.map_map,Function.comp_def] at hcan
        have aux : ∀ ps, can_pmatch_all env.c [] ps x → can_pmatch_all env.c st.refs ps x := by
          intro ps
          induction ps with
          | nil => exact fun _ => trivial
          | cons q qs ih' =>
            intro hh
            rw [can_pmatch_all] at hh ⊢
            split at hh
            · contradiction
            · rename_i hne
              rw [pmatch_NIL_IMP.1 _ _ _ _ _ hne, if_neg hne]
              exact ih' hh
        exact aux _ hcan
      · have eq : ∀ ck, evaluate_match {st with clock := ck} env x ((pat,e)::rows) err =
            evaluate_ck ck st {env with v := nsAppend (alist_to_ns (ZIP (pat_bindings pat, REVERSE is))) env.v} [e] := by
          intro ck
          rw [evaluate_match,if_pos hdist]
          simp only [hm,List.append_nil]
          rfl
        simp only [eq]
        cases r <;> exact hev

/- HOL4: sound (p:'ffi ffi_proj) (App (FFI ffi_index) [c; r]) (\env. local (\H Q.
    ?cv rv. exp2v env r = SOME rv /\
         exp2v env c = SOME cv /\
         app_ffi ffi_index cv rv H Q)) -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

open cfFFIType

theorem byteRound (ws : List word8) :
    MAP (n2w ∘ ORD) (explode (implode (ws.map fun w => CHR w.toNat))) = ws := by
  rw [explode_implode]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h : w.toNat < 256 := by simpa [Aux.dimindex_8] using w.isLt
    simp only [MAP,List.map_cons,Function.comp_apply,CHR,h,dif_pos,ORD] at *
    simpa [n2w] using congrArg (List.cons w) ih

theorem ffiOp (st : state φ) (n : mlstring) (l : Nat) (conf : mlstring) :
    do_app (st.refs,st.ffi) (FFI n) [Litv (StrLit conf),Loc True l] =
      match store_lookup l st.refs with
      | some (W8array ws) =>
        match call_FFI st.ffi (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws with
        | FFI_return t' ws' =>
          match store_assign l (W8array ws') st.refs with
          | some s' => some ((s', t'), Rval (Conv none []))
          | none => none
        | FFI_final outcome => some ((st.refs, st.ffi), Rerr (Rabort (Rffi_error outcome)))
      | _ => none := by rfl

theorem ffiEval (env : sem_env v) (st : state φ) (n : mlstring) (c r : exp)
    (cv rv : v) (hc : exp2v env c = some cv) (hr : exp2v env r = some rv)
    (rs : store v) (f : ffi_state φ) (z : result v v)
    (hop : do_app (st.refs,st.ffi) (FFI n) [cv,rv] = some ((rs,f),z)) :
    evaluate st env [App (FFI n) [c,r]] = ({st with refs := rs,ffi := f},list_result z) := by
  have he := exp2v_list_evaluate [r,c] [rv,cv] env st (by simp [exp2v_list,hc,hr])
  rw [evaluate]
  rw [show REVERSE [c,r] = [r,c] from rfl,he]
  simp [fix_clock, show REVERSE [rv,cv] = [cv,rv] from rfl,hop]

theorem ffiSpec (p : ffi_proj φ) (st : ffi_state φ) (s : cfFFIType.ffi) (u : ffi_next)
    (ns : List mlstring) (ts : List io_event) :
    ffi2heap p st (FFI_part s u ns ts) ↔
    parts_ok st p ∧ (ns,u) ∈ p.2 ∧ ns ≠ [] ∧ ts = FILTER (ffi_has_index_in ns) st.io_events ∧
      ∀ n ∈ ns, FLOOKUP (p.1 st.ffi_state) n = some s := by
  unfold ffi2heap
  split
  · rename_i h
    simp [INSERT,h]
    grind
  · rename_i h
    simp [INSERT,EMPTY,h]

theorem flatEq (l : List (List α)) : l.flatten = FLAT l := by
  induction l <;> simp_all [FLAT]

theorem filterEnd (l : List α) (P : α → Prop) (x : α) :
    FILTER P (l ++ [x]) = FILTER P l ++ (if P x then [x] else []) := by
  induction l with
  | nil => simp [FILTER]
  | cons y ys ih => by_cases h : P y <;> simp [FILTER,h,ih]

theorem splitRight {a b h : heap} (hs : SPLIT h (a,b)) : SPLIT h (b,a) := by
  refine ⟨?_,?_⟩
  · rw [← hs.1]; funext z; simp [UNION,or_comm]
  · funext z; simpa [INTER,and_comm] using congrFun hs.2 z

theorem ffiCells (F : hprop) (rv : v) (ws : List word8) (part : heap_part)
    (P : Prop) (i : heap) :
    STAR (STAR (STAR F (W8ARRAY rv ws)) (one part)) (set_sep.cond P) i ↔
    ∃ l a, rv = Loc True l ∧ F a ∧ P ∧
      i = INSERT part (INSERT (Mem l (W8array ws)) a) ∧
      part ∉ INSERT (Mem l (W8array ws)) a ∧ Mem l (W8array ws) ∉ a := by
  constructor
  · rintro ⟨j,_,hs,⟨b,_,hb,⟨a,d,ha,hf,l,_,_,hd,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl,hp⟩
    have he : i = j := by rw [← hs.1]; funext x; simp [UNION,EMPTY]
    have hh := (SPLIT_SING_2 ..).mp hd
    rw [hh.1] at ha
    obtain ⟨rfl,hm⟩ := (SPLIT_SING_2 ..).mp ha
    obtain ⟨rfl,hn⟩ := (SPLIT_SING_2 ..).mp hb
    exact ⟨l,a,rfl,hf,hp,he,hn,hm⟩
  · rintro ⟨l,a,rfl,hf,hp,rfl,hn,hm⟩
    refine ⟨_,EMPTY,⟨?_,?_⟩,⟨_,_,(SPLIT_SING_2 ..).mpr ⟨rfl,hn⟩,
      ⟨_,_,(SPLIT_SING_2 ..).mpr ⟨rfl,hm⟩,hf,l,EMPTY,_,⟨?_,?_⟩,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl,hp⟩
    all_goals funext z; simp [UNION,INTER,EMPTY]

theorem pullCell {x : heap_part} {a b h : heap} (hs : SPLIT h (INSERT x a,b)) (hx : x ∉ a) :
    SPLIT h (UNION a b, INSERT x EMPTY) ∧ SPLIT (UNION a b) (a,b) := by
  have hd : x ∉ b := fun hb => Eq.mp (congrFun hs.2 x) ⟨Or.inl rfl,hb⟩
  refine ⟨(SPLIT_SING_2 ..).mpr ⟨?_,fun h => Or.elim h hx hd⟩,rfl,?_⟩
  · rw [← hs.1]; funext z; simp [UNION,INSERT,or_assoc]
  · funext z
    have he := congrFun hs.2 z
    simp [INTER,EMPTY,INSERT] at he ⊢
    grind only

theorem changeCells {a b h d f : heap} {x y x' y' : heap_part}
    (hs : SPLIT h (INSERT y (INSERT x a),b)) (hx : x ∉ a) (hy : y ∉ INSERT x a)
    (he : h = UNION d f) (hd : y ∉ d) (hf : x ∉ f)
    (hu : x' ∉ UNION a b) (hv : y' ∉ UNION (INSERT x a) b) (hne : y' ≠ x') :
    SPLIT (UNION (INSERT x' (DELETE d x)) (INSERT y' (DELETE f y)))
      (INSERT y' (INSERT x' a),b) := by
  have h1 : x ∉ b := fun h => Eq.mp (congrFun hs.2 x) ⟨Or.inr (Or.inl rfl),h⟩
  have h2 : y ∉ b := fun h => Eq.mp (congrFun hs.2 y) ⟨Or.inl rfl,h⟩
  change ¬a x at hx
  change ¬(y = x ∨ a y) at hy
  change ¬d y at hd
  change ¬f x at hf
  change ¬b x at h1
  change ¬b y at h2
  change ¬(a x' ∨ b x') at hu
  change ¬((y' = x ∨ a y') ∨ b y') at hv
  constructor <;> funext z
  all_goals
    have hz := congrFun (hs.1.trans he) z
    have hj := congrFun hs.2 z
    simp only [UNION,INTER,EMPTY,INSERT,DELETE] at hz hj ⊢
    grind only

theorem partUpdate (p : ffi_proj φ) (st : ffi_state φ) (s w : cfFFIType.ffi)
    (u : ffi_next) (ns : List mlstring) (ts : List io_event) (n : mlstring)
    (conf ws vs : List word8) (y : φ)
    (hm : FFI_part s u ns ts ∈ ffi2heap p st) (hn : n ∈ ns)
    (hu : FUPDATE_LIST (p.1 st.ffi_state) (ns.map fun m => (m,w)) = p.1 y) :
    let ev := IO_event (ExtCall n) conf (ZIP (ws,vs))
    let t := {st with ffi_state := y,io_events := st.io_events ++ [ev]}
    ffi2heap p t = INSERT (FFI_part w u ns (ts ++ [ev]))
      (DELETE (ffi2heap p st) (FFI_part s u ns ts)) := by
  intro ev t
  obtain ⟨hok,hp,hne,ht,hs⟩ := (ffiSpec ..).mp hm
  have hd := hok.1
  rw [flatEq] at hd
  have diff : ∀ ms v, (ms,v) ∈ p.2 → ms ≠ ns → ∀ m ∈ ms, m ∉ ns := by
    intro ms v hv hne m hx
    exact fun h => False.elim (hne (ALL_DISTINCT_FLAT_MEM_IMP ns ms m _ ⟨hd,
      List.mem_map_of_mem (f := Prod.fst) hp,List.mem_map_of_mem (f := Prod.fst) hv,h,hx⟩))
  have look : ∀ m, FLOOKUP (p.1 y) m =
      if MEM m ns then some w else FLOOKUP (p.1 st.ffi_state) m := by
    intro m
    rw [← hu]
    exact cf.FLOOKUP_FUPDATE_LIST w m ns _
  have hnew : ∀ m ∈ ns, FLOOKUP (p.1 y) m = some w := fun m h => (look m).trans (if_pos h)
  have ok : parts_ok t p := by
    refine ⟨hok.1,?_,?_,hok.2.2.2⟩
    · have he : ffi_has_index_in (p.2.map Prod.fst).flatten ev := by
        change n ∈ (p.2.map Prod.fst).flatten
        rw [flatEq]
        exact flatMem (List.mem_map_of_mem (f := Prod.fst) hp) hn
      have aux : ∀ l, EVERY (ffi_has_index_in (p.2.map Prod.fst).flatten) l →
          EVERY (ffi_has_index_in (p.2.map Prod.fst).flatten) (l ++ [ev]) := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨he,trivial⟩
        | cons a l ih => exact fun h => ⟨h.1,ih h.2⟩
      exact aux _ hok.2.1
    · intro ms v hv
      by_cases h : ms = ns
      · subst ms; exact ⟨w,hnew⟩
      obtain ⟨a,ha⟩ := hok.2.2.1 ms v hv
      exact ⟨a,fun m hx => (look m).trans ((if_neg (diff ms v hv h m hx)).trans (ha m hx))⟩
  funext z
  apply propext
  cases z <;> try (simp [ffi2heap,hok,ok,INSERT,DELETE] <;> done)
  rename_i a v ms es
  simp only [INSERT, DELETE]
  rw [ffiSpec,ffiSpec]
  by_cases h : ms = ns
  · subst ms
    have uniq : ∀ v, (ns,v) ∈ p.2 → v = u := fun v hv =>
      ALL_DISTINCT_FLAT_FST_IMP ns u v _ ⟨hd,hp,hv,hne⟩
    have fe : FILTER (ffi_has_index_in ns) t.io_events = ts ++ [ev] := by
      rw [ht]; simp [t,filterEnd,show ffi_has_index_in ns ev from hn]
    constructor
    · rintro ⟨_,hv,_,rfl,ha⟩
      have he := Option.some.inj ((ha n hn).symm.trans (hnew n hn))
      left
      rw [uniq _ hv,he,fe]
    · rintro (e | ⟨⟨_,hv,_,rfl,ha⟩,hne'⟩)
      · cases e; exact ⟨ok,hp,hne,fe.symm,hnew⟩
      · exfalso
        apply hne'
        rw [uniq _ hv, Option.some.inj ((ha n hn).symm.trans (hs n hn)),ht]
  · have fe : (ms,v) ∈ p.2 → FILTER (ffi_has_index_in ms) t.io_events =
        FILTER (ffi_has_index_in ms) st.io_events := by
      intro hv
      have hh : ¬ffi_has_index_in ms ev := fun hx => diff _ _ hv h n hx hn
      simp [t,filterEnd,hh]
    simp only [ok,hok,true_and,heap_part.FFI_part.injEq,h,and_false,false_and,not_false_eq_true,
      and_true,false_or]
    by_cases hv : (ms,v) ∈ p.2
    · simp only [hv,true_and,fe hv]
      have hl : ∀ m ∈ ms, FLOOKUP (p.1 t.ffi_state) m = FLOOKUP (p.1 st.ffi_state) m :=
        fun m hx => (look m).trans (if_neg (diff _ _ hv h m hx))
      grind only
    · simp [hv]

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

set_option maxHeartbeats 1800000 in
theorem cf_ffi_sound (p : ffi_proj φ) (ffi_index : mlstring) (c r : exp) :
    sound p (App (FFI ffi_index) [c, r]) (fun env => cfHeaps.local (fun H Q =>
      ∃ cv rv, exp2v env r = some rv ∧ exp2v env c = some cv ∧ app_ffi ffi_index cv rv H Q)) := by
  apply sound_local
  rintro env H Q ⟨cv,rv,hr,hc,conf,ws,F,s,u,ns,ts,hn,rfl,hpre,hpost⟩ st i k hs hi
  obtain ⟨l,a,rfl,hf,hne,rfl,hy,hx⟩ := (ffiCells ..).mp (hpre i hi)
  have hno : ffi_index ≠ implode [] := fun h => hne (h ▸ hn)
  have hffi := FFI_part_NOT_IN_store2heap_aux s u ns ts 0 st.refs
  have hmem := Mem_NOT_IN_ffi2heap l (W8array ws) p st.ffi
  have hm : Mem l (W8array ws) ∈ store2heap st.refs := by
    apply Or.resolve_right _ hmem
    change Mem l (W8array ws) ∈ st2heap p st
    rw [← hs.1]
    exact Or.inl (Or.inr (Or.inl rfl))
  have hp : FFI_part s u ns ts ∈ ffi2heap p st.ffi := by
    apply Or.resolve_left _ hffi
    change FFI_part s u ns ts ∈ st2heap p st
    rw [← hs.1]
    exact Or.inl (Or.inl rfl)
  have hl := store2heap_IN_LENGTH _ _ _ hm
  have hel := store2heap_IN_EL _ _ _ hm
  obtain ⟨hok,hu,_,_,hlook⟩ := (ffiSpec ..).mp hp
  have ha : FAPPLY (p.1 st.ffi.ffi_state) ffi_index = s := by
    have he := hlook ffi_index hn
    unfold FLOOKUP at he
    rw [FAPPLY,he]
  cases he : u ffi_index conf ws s with
  | none => rw [he] at hpost; contradiction
  | some res =>
    rw [he] at hpost
    rw [← ha] at he
    cases res with
    | FFIdiverge =>
      have hd := hok.2.2.2.1 _ _ _ _ _ _ ⟨hu,hn,he⟩
      have hop : do_app (st.refs,st.ffi) (FFI ffi_index)
          [Litv (StrLit (implode (conf.map fun w => CHR w.toNat))),Loc True l] =
          some ((st.refs,st.ffi),Rerr (Rabort (Rffi_error
            (Final_event (ExtCall ffi_index) conf ws FFI_diverged)))) := by
        rw [ffiOp]
        simp [store_lookup,hl,hel,byteRound,call_FFI,hno,hd]
      refine ⟨FFIDiv ffi_index conf ws,_,_,_,splitEmpty hs,hpost _ (hpre _ hi),?_⟩
      exact ⟨st.clock,st,ffiEval env st _ _ _ _ _ hc hr _ _ _ hop,rfl,rfl,rfl⟩
    | FFIreturn vs t =>
      obtain ⟨hlen,y,hor,hup⟩ := hok.2.2.2.2 _ _ _ _ _ _ _ _ ⟨hu,hn,he⟩
      let ev := IO_event (ExtCall ffi_index) conf (ZIP (ws,vs))
      let st' := {st with refs := LUPDATE (W8array vs) l st.refs, ffi := {st.ffi with ffi_state := y,io_events := st.ffi.io_events ++ [ev]}}
      have hop : do_app (st.refs,st.ffi) (FFI ffi_index)
          [Litv (StrLit (implode (conf.map fun w => CHR w.toNat))),Loc True l] =
          some ((st'.refs,st'.ffi),Rval (Conv none [])) := by
        have le : LENGTH vs = LENGTH ws := hlen
        rw [ffiOp]
        simp [store_lookup,hl,hel,byteRound,call_FFI,hno,hor,le,store_assign,
          store_v_same_type,st',ev]
      have hv := SPLIT_FFI_SET_IMP_DISJOINT p st _ _ _ _ _ (pullCell hs hy).1 t (ts ++ [ev])
      have hu' : Mem l (W8array vs) ∉ UNION a k := by
        intro h
        have hmem' : Mem l (W8array vs) ∈ store2heap st.refs := by
          refine Or.resolve_right ?_ (Mem_NOT_IN_ffi2heap l (W8array vs) p st.ffi)
          change Mem l (W8array vs) ∈ st2heap p st
          rw [← hs.1]
          exact Or.imp_left (fun ha => Or.inr (Or.inr ha)) h
        have eq := store2heap_IN_unique_key _ _ _ hm _ hmem'
        cases eq
        exact h.elim hx (fun hh => Eq.mp (congrFun hs.2 _) ⟨Or.inr (Or.inl rfl),hh⟩)
      have hout : SPLIT (st2heap p st')
          (INSERT (FFI_part t u ns (ts ++ [ev])) (INSERT (Mem l (W8array vs)) a),k) := by
        unfold st2heap
        rw [store2heap_LUPDATE _ _ _ _ hm,partUpdate p st.ffi s t u ns ts ffi_index conf ws vs y hp hn hup]
        exact changeCells hs hx hy rfl hffi hmem hu' hv (by simp)
      refine ⟨Val (Conv none []),_,_,_,splitEmpty hout,?_,?_⟩
      · apply hpost
        exact (ffiCells ..).mpr ⟨l,a,rfl,hf,hne,rfl,
          fun h => hv (Or.inl (Or.inr (Or.resolve_left h (by simp)))),
          fun h => hu' (Or.inl h)⟩
      · exact ⟨st.clock,st',ffiEval env st _ _ _ _ _ hc hr _ _ _ hop,rfl,rfl,rfl⟩

/- HOL4: !extra p (s: 'ffi semanticPrimitives$state) s' r e.
    evaluate s e p = (s', r) ==>
    r <> Rerr (Rabort Rtimeout_error) ==>
    evaluate (s with clock := s.clock + extra) e p =
    (s' with clock := s'.clock + extra, r) -/
theorem evaluate_add_to_clock_lemma : ∀ extra p (s : state φ) s' r e,
    evaluate s e p = (s', r) → r ≠ Rerr (Rabort Rtimeout_error) →
    evaluate { s with clock := s.clock + extra } e p = ({ s' with clock := s'.clock + extra }, r) := by
  intro extra es s t r e h hr
  exact evaluate_add_to_clock s e es t r extra ⟨h,hr⟩

/- HOL4: !extra (s: 'ffi semanticPrimitives$state) env v rows err_v s' r.
    evaluate_match s env v rows err_v = (s', r) ==>
    r <> Rerr (Rabort Rtimeout_error) ==>
    evaluate_match (s with clock := s.clock + extra) env v rows err_v =
    (s' with clock := s'.clock + extra, r) -/
theorem evaluate_match_add_to_clock_lemma : ∀ extra (s : state φ) env v rows err_v s' r,
    evaluate_match s env v rows err_v = (s', r) → r ≠ Rerr (Rabort Rtimeout_error) →
    evaluate_match { s with clock := s.clock + extra } env v rows err_v =
      ({ s' with clock := s'.clock + extra }, r) := by
  intro extra s e x rows err t r h hr
  exact evaluate_match_add_to_clock s e x rows err t r extra ⟨h,hr⟩

/- HOL4: lprefix_lub$lprefix_lub s l /\ s SUBSET t /\
   (!x. x IN t /\ ~(x IN s) ==> ?y. y IN s /\ LPREFIX x y) ==>
   lprefix_lub$lprefix_lub t l -/
end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {α β γ φ : Type}

theorem finiteTrans {xs ys zs : List α} (h : isPREFIX xs ys) (g : isPREFIX ys zs) :
    isPREFIX xs zs := by
  induction xs generalizing ys zs with
  | nil => exact trivial
  | cons x xs ih =>
    cases ys <;> cases zs <;> simp [isPREFIX] at *
    exact ⟨h.1.trans g.1,ih h.2 g.2⟩

theorem shorterTake {xs ys : List α} {z : llist α} (h : isPREFIX xs ys)
    (g : LTAKE ys.length z = some ys) : LTAKE xs.length z = some xs := by
  induction xs generalizing ys z with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [isPREFIX] at h
      obtain ⟨rfl,h⟩ := h
      rw [List.length_cons,LTAKE] at g ⊢
      split at g <;> try contradiction
      rename_i a ha
      split at g <;> try contradiction
      rename_i t ht
      cases g
      rw [ih h ht]

theorem prefixTrans {x y z : llist α} (h : LPREFIX x y) (g : LPREFIX y z) :
    LPREFIX x z := by
  unfold LPREFIX at *
  cases hx : llist.toList x <;> cases hy : llist.toList y <;> cases hz : llist.toList z <;>
    simp only [hx,hy,hz] at h g ⊢
  all_goals first | exact finiteTrans h g | exact shorterTake h g | grind

theorem consRep (x : α) (t : llist α) (n : Nat) :
    (LCONS x t).rep n = if n = 0 then some x else t.rep (n-1) := by
  unfold LCONS llist_abs
  split
  · rfl
  · rename_i bad
    exfalso
    apply bad
    rintro (_ | i) hi
    · contradiction
    · exact t.ok i hi

theorem tailCons (x : α) (t : llist α) : LTL (LCONS x t) = some t := by
  have hh : LHD (LCONS x t) = some x := consRep _ _ 0
  rw [LTL,hh]
  simp only [llist_rep,consRep,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
  unfold llist_abs
  rw [dif_pos t.ok]

theorem fromRound (xs : List α) : llist.toList (llist.fromList xs) = some xs := by
  have hf : LFINITE (llist.fromList xs) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons x _ ih
  have hr : llength_rel (llist.fromList xs) xs.length := by
    clear hf
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons x _ _ ih
  have unique : ∀ (t : llist α) n, llength_rel t n →
      ∀ m, llength_rel t m → n = m := by
    intro t n hn
    induction hn with
    | nil =>
      intro m hm
      generalize he : (LNIL : llist α) = u at hm
      cases hm with
      | nil => rfl
      | cons y m t ht =>
        have h := congrArg LHD he
        have h1 : LHD (LCONS y t) = some y := consRep _ _ 0
        simp [h1,LHD,LNIL,llist_abs,llist_rep,consRep] at h
    | cons x n t h ih =>
      intro m hm
      generalize he : LCONS x t = u at hm
      cases hm with
      | nil =>
        have h := congrArg LHD he
        simp [LHD,LNIL,llist_abs,llist_rep,consRep] at h
      | cons y m s hs =>
        have h := congrArg LTL he
        rw [tailCons,tailCons] at h
        cases h
        exact congrArg Nat.succ (ih _ hs)
  have hl : LLENGTH (llist.fromList xs) = some xs.length := by
    rw [LLENGTH,if_pos hf]
    exact congrArg some (unique _ _ (Classical.epsilon_spec ⟨_,hr⟩) _ hr)
  rw [llist.toList,if_pos hf,hl]
  clear hf hr hl
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh : LHD (LCONS x (llist.fromList xs)) = some x := consRep _ _ 0
    change LTAKE (xs.length + 1) (LCONS x (llist.fromList xs)) = _
    rw [LTAKE,hh,tailCons]
    simp [THE] at ih ⊢
    rw [ih]

end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

theorem lprefix_lub_subset (s : set (llist α)) (l : llist α) (t : set (llist α)) :
    lprefix_lub s l ∧ SUBSET s t ∧ (∀ x, x ∈ t ∧ x ∉ s → ∃ y, y ∈ s ∧ LPREFIX x y) →
    lprefix_lub t l := by
  rintro ⟨⟨h,least⟩,sub,cover⟩
  constructor
  · intro x hx
    by_cases hs : x ∈ s
    · exact h x hs
    obtain ⟨y,hy,hxy⟩ := cover x ⟨hx,hs⟩
    exact prefixTrans hxy (h y hy)
  · intro ub hub
    exact least ub (fun x hx => hub x (sub x hx))

/- HOL4: LPREFIX (fromList x) (fromList y) = (x ≼ y) -/
theorem LPREFIX_fromList_fromList (x y : List α) :
    LPREFIX (llist.fromList x) (llist.fromList y) ↔ isPREFIX x y := by
  simp [LPREFIX,fromRound]

/- HOL4: !x y z. x ≼ y /\ y ≼ z ==> x ≼ z -/
theorem isPREFIX_TRANS : ∀ x y z : List α, isPREFIX x y ∧ isPREFIX y z → isPREFIX x z := by
  intro x
  induction x with
  | nil => intro y z _; simp [isPREFIX]
  | cons a xs ih =>
    intro y z h
    cases y with
    | nil => simp [isPREFIX] at h
    | cons b ys =>
      cases z with
      | nil => simp [isPREFIX] at h
      | cons c zs =>
        rcases h with ⟨⟨hab, hxy⟩, ⟨hbc, hyz⟩⟩
        exact ⟨hab.trans hbc, ih ys zs ⟨hxy, hyz⟩⟩

/- HOL4: !ps envC v.
    can_pmatch_all envC [] ps v ==>
    ∀refs. can_pmatch_all envC refs ps v -/
theorem can_pmatch_all_NIL_IMP : ∀ ps envC v,
    can_pmatch_all envC [] ps v → ∀ refs, can_pmatch_all envC refs ps v := by
  intro ps
  induction ps with
  | nil => intro envC v _ refs; simp [can_pmatch_all]
  | cons p ps ih =>
    intro envC v h refs
    by_cases heq : pmatch envC [] p v [] = Match_type_error
    · simp [can_pmatch_all, heq] at h
    · have hp : pmatch envC refs p v [] ≠ Match_type_error := by
        rw [(pmatch_NIL_IMP.1 envC refs p v [] heq)]
        exact heq
      have htail : can_pmatch_all envC [] ps v := by
        simpa [can_pmatch_all, heq] using h
      have htail' := ih envC v htail refs
      simpa [can_pmatch_all, heq, hp] using htail'

/-- `Num` on a nonnegative integer (the only case the proofs below use). -/
private theorem num_spec_cf {i : Int} (hp : 0 ≤ i) : i = (Num i : Int) := by
  have h' := Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = (n : Int) else i = -(n : Int))
    ⟨i.toNat, by simp only [if_pos hp]; omega⟩
  simp only [if_pos hp] at h'
  unfold Num; simp only [if_pos hp]; exact h'

/- HOL4: ∀s wd.
    strlen s ≤ LENGTH wd ⇒
    ∃xor_res. xor_bytes (MAP (n2w ∘ ORD) (explode s)) wd = SOME xor_res -/
theorem IMP_xor_bytes_SOME : ∀ s wd, strlen s ≤ LENGTH wd →
    ∃ xor_res, xor_bytes (MAP (n2w ∘ ORD) (explode s)) wd = some xor_res := by
  intro s wd h
  have aux : ∀ xs ys : List word8, xs.length ≤ ys.length → ∃ zs, xor_bytes xs ys = some zs := by
    intro xs
    induction xs with
    | nil => intro ys _; exact ⟨ys,rfl⟩
    | cons x xs ih =>
      rintro (_ | ⟨y,ys⟩) hl
      · simp at hl
      obtain ⟨zs,hz⟩ := ih ys (Nat.le_of_succ_le_succ hl)
      simp [xor_bytes, hz]
  apply aux
  rw [← LENGTH_explode] at h
  simpa [MAP, LENGTH] using h

end cf

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise cf
variable {φ : Type} {p : ffi_proj φ} {s t : state φ} {e : sem_env v} {a b : exp}
  {H : hprop} {Q : res → hprop} {i k j g h : heap} {r : res}

abbrev Execution (φ : Type) := Nat → state φ × result (List v) v

def exprRun (s : state φ) (e : sem_env v) (a : exp) : Execution φ :=
  fun n => evaluate_ck n s e [a]

def Runs (s : state φ) (run : Execution φ) (p : ffi_proj φ) (h : heap) (r : res) :=
  let done := fun z => ∃ k t, run k = (t,z) ∧
    t.next_type_stamp = s.next_type_stamp ∧ t.next_exn_stamp = s.next_exn_stamp ∧ st2heap p t = h
  match r with
  | .Val x => done (Rval [x])
  | .Exn x => done (Rerr (Rraise x))
  | .FFIDiv n c b => done (Rerr (Rabort (Rffi_error (Final_event (ExtCall n) c b FFI_diverged))))
  | .Div l => (∀ k, ∃ t, run k = (t,Rerr (Rabort Rtimeout_error))) ∧
    lprefix_lub (IMAGE (fun k => llist.fromList (run k).1.ffi.io_events) UNIV) l

def Stable (run : Execution φ) :=
  (∀ n u z m, run n = (u,z) → z ≠ Rerr (Rabort Rtimeout_error) →
    run (n+m) = ({u with clock := u.clock + m},z)) ∧
  ∀ n m, isPREFIX (run n).1.ffi.io_events (run (n+m)).1.ffi.io_events

theorem exprStable : Stable (exprRun s e a) :=
  ⟨fun n u z m => evaluate_add_to_clock_lemma m [a] {s with clock := n} u z e,
   fun n m => (evaluate_add_to_clock_io_events_mono.1 {s with clock := n} e [a] m).1⟩

def matchRun (s : state φ) (e : sem_env v) (x : v) (rs : List (pat × exp)) (y : v) :
    Execution φ := fun n => evaluate_match {s with clock := n} e x rs y

theorem matchStable {x y : v} {rs : List (pat × exp)} : Stable (matchRun s e x rs y) :=
  ⟨fun n u z m => evaluate_match_add_to_clock_lemma m {s with clock := n} e x rs y u z,
   fun n m => (evaluate_add_to_clock_io_events_mono.2 {s with clock := n} e x rs y m).1⟩

-- A terminating first step may leave unused clock ticks. Both runs agree
-- after shifting the initial clocks by their respective offsets.
theorem shiftRun {run : Execution φ} (hr : Stable run) (m n : Nat)
    (ht : t.next_type_stamp = s.next_type_stamp) (hx : t.next_exn_stamp = s.next_exn_stamp)
    (eq : ∀ l, exprRun s e a (l+m) = run (l+n))
    (he : Runs t run p h r) : evaluate_to_heap s e a p h r := by
  have hs : Stable (exprRun s e a) := exprStable
  change Runs s (exprRun s e a) p h r
  cases r
  case Div l =>
    obtain ⟨timeout,ub,least⟩ := he
    refine ⟨?_,?_,?_⟩
    · intro k
      cases hk : exprRun s e a k with
      | mk u z =>
        by_cases hz : z = Rerr (Rabort Rtimeout_error)
        · exact ⟨u,by rw [hz]⟩
        have hd := hs.1 _ _ _ m hk hz
        obtain ⟨w,hw⟩ := timeout (k+n)
        rw [eq,hw] at hd
        exact False.elim (hz (congrArg Prod.snd hd.symm))
    · rintro _ ⟨k,rfl,_⟩
      apply prefixTrans ((LPREFIX_fromList_fromList _ _).mpr (hs.2 k m))
      rw [eq]
      exact ub _ ⟨k+n,rfl,trivial⟩
    · intro u hu
      apply least
      rintro _ ⟨k,rfl,_⟩
      apply prefixTrans ((LPREFIX_fromList_fromList _ _).mpr (hr.2 k n))
      rw [← eq]
      exact hu _ ⟨k+m,rfl,trivial⟩
  all_goals
    obtain ⟨l,u,hu,h1,h2,h3⟩ := he
    exact ⟨l+m,_,(eq l).trans (hr.1 _ _ _ n hu (by simp)),h1.trans ht,h2.trans hx,h3⟩

theorem joinFrame (hs : SPLIT3 h (j,k,g)) : SPLIT h (j,UNION k g) := by
  refine ⟨?_,?_⟩
  all_goals
    funext z
    have a := congrFun hs.1 z
    have b := congrFun hs.2.1 z
    have c := congrFun hs.2.2.2 z
    simp only [UNION,INTER,EMPTY] at *
    grind only

theorem dropFrame {w : heap} (hd : DISJOINT k g) (hs : SPLIT3 h (j,UNION k g,w)) :
    SPLIT3 h (j,k,UNION g w) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    funext z
    have a := congrFun hs.1 z
    have b := congrFun hs.2.1 z
    have c := congrFun hs.2.2.1 z
    have d := congrFun hs.2.2.2 z
    have f := congrFun hd z
    simp only [UNION,INTER,EMPTY] at *
    grind only

theorem soundLet (n : Option varN) (ha : sound p a (cf p a)) (hb : sound p b (cf p b)) :
    sound p (Let n a b) (cf_let n (cf p a) (cf p b)) := by
  unfold cf_let
  apply sound_local
  rintro env H Q ⟨R,⟨h,hq⟩,hnext⟩ s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha _ _ _ h s i k hs hi
  cases r with
  | Val x =>
    obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
    obtain ⟨r,w,d,u,hu,hw,hr⟩ :=
      hb _ _ _ (hnext x) t _ _ (joinFrame h3) hj
    refine ⟨r,w,_,u,dropFrame h3.2.2.1 hu,hw,?_⟩
    refine shiftRun (exprStable (s := t) (e := {env with v := nsOptBind n x env.v}) (a := b))
      m t.clock hty hx ?_ hr
    intro l
    have hstep := evaluate_add_to_clock_lemma l [a] {s with clock := m} t _ env ht (by simp)
    simp only [exprRun,evaluate_ck,Nat.add_comm l]
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hstep]
    rfl
  | Exn x =>
    obtain ⟨m,t,ht,hty,hx,hp⟩ := he
    refine ⟨_,j,g,u,h3,hq.1 x j hj,m,t,?_,hty,hx,hp⟩
    unfold evaluate_ck at *
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]
  | FFIDiv f c d =>
    obtain ⟨m,t,ht,hty,hx,hp⟩ := he
    refine ⟨_,j,g,u,h3,hq.2.1 f c d j hj,m,t,?_,hty,hx,hp⟩
    unfold evaluate_ck at *
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]
  | Div l =>
    have eq : exprRun s env (Let n a b) = exprRun s env a := by
      funext m
      obtain ⟨t,ht⟩ := he.1 m
      unfold exprRun evaluate_ck
      unfold evaluate_ck at ht
      rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]
    refine ⟨_,j,g,u,h3,hq.2.2 l j hj,?_⟩
    change Runs s (exprRun s env (Let n a b)) p u (res.Div l)
    rw [eq]
    exact he

theorem soundRows {rs : List (pat × exp)} (hr : ∀ z ∈ rs, sound p z.2 (cf p z.2)) :
    EVERY (fun z => sound p z.2 (cf p z.2)) rs := by
  induction rs with
  | nil => trivial
  | cons a rs ih => exact ⟨hr _ (by simp),ih (fun z hz => hr _ (by simp [hz]))⟩

theorem soundHandle (rs : List (pat × exp)) (ha : sound p a (cf p a))
    (hr : ∀ z ∈ rs, sound p z.2 (cf p z.2)) :
    sound p (Handle a rs) (cf_handle (cf p a) (rs.map fun z => (z.1,cf p z.2))) := by
  unfold cf_handle
  apply sound_local
  rintro env H Q ⟨R,⟨h,hq⟩,hnext⟩ s i k hs hi
  obtain ⟨r,j,g,u,h3,hj,he⟩ := ha _ _ _ h s i k hs hi
  cases r with
  | Exn x =>
    obtain ⟨m,t,ht,hty,hx,rfl⟩ := he
    obtain ⟨r,w,d,u,hcan,hu,hw,hev⟩ :=
      cf_cases_evaluate_match x env _ Q x rs p t _ _ (soundRows hr) (hnext x) (joinFrame h3) hj
    refine ⟨r,w,_,u,dropFrame h3.2.2.1 hu,hw,?_⟩
    refine shiftRun (matchStable (s := t) (e := env) (x := x) (rs := rs) (y := x))
      m t.clock hty hx ?_ hev
    intro l
    have hstep := evaluate_add_to_clock_lemma l [a] {s with clock := m} t _ env ht (by simp)
    simp only [exprRun,evaluate_ck,Nat.add_comm l]
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,hstep]
    simp only [hcan,if_true]
    rfl
  | Val x =>
    obtain ⟨m,t,ht,hty,hx,hp⟩ := he
    refine ⟨_,j,g,u,h3,hq.1 x j hj,m,t,?_,hty,hx,hp⟩
    unfold evaluate_ck at *
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]
  | FFIDiv f c d =>
    obtain ⟨m,t,ht,hty,hx,hp⟩ := he
    refine ⟨_,j,g,u,h3,hq.2.1 f c d j hj,m,t,?_,hty,hx,hp⟩
    unfold evaluate_ck at *
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]
  | Div l =>
    have eq : exprRun s env (Handle a rs) = exprRun s env a := by
      funext m
      obtain ⟨t,ht⟩ := he.1 m
      unfold exprRun evaluate_ck
      unfold evaluate_ck at ht
      rw [evaluate,(fix_clock_evaluate _ _ _ []).1,ht]
    refine ⟨_,j,g,u,h3,hq.2.2 l j hj,?_⟩
    change Runs s (exprRun s env (Handle a rs)) p u (res.Div l)
    rw [eq]
    exact he

def applyArgs (a : exp) (xs : List exp) :=
  xs.foldl (fun f x => App Opapp [f,x]) a

theorem repackArgs (a f : exp) (xs : List exp) (h : dest_opapp a = some (f,xs)) :
    applyArgs f xs = a := by
  induction a using dest_opapp.induct generalizing f xs with
  | case1 g x hd _ =>
    simp [dest_opapp,hd] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | case2 g x b ys hd ih =>
    simp [dest_opapp,hd] at h
    obtain ⟨rfl,rfl⟩ := h
    unfold applyArgs at *
    rw [List.foldl_append,ih _ _ hd]
    rfl
  | case3 => rw [dest_opapp] at h; contradiction; assumption

theorem callStep {x f : v} {m : Nat} {env : sem_env v} {body : exp}
    (hx : exp2v e b = some x) (hf : exprRun s e a m = (t,Rval [f]))
    (hop : do_opapp [f,x] = some (env,body)) (l : Nat) :
    exprRun s e (App Opapp [a,b]) (l+(m+1)) = exprRun t env body (l+t.clock) := by
  have hd := exprStable.1 _ _ _ (l+1) hf (by simp)
  rw [show m+(l+1) = l+(m+1) by omega] at hd
  unfold exprRun evaluate_ck at *
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,show REVERSE [a,b] = [b,a] from rfl,
    evaluate_cons,exp2v_evaluate _ _ _ _ hx]
  simp only [List.cons_append,List.nil_append,if_true]
  rw [hd]
  dsimp only
  rw [show REVERSE [x,f] = [f,x] from rfl,hop]
  simp [dec_clock,Nat.add_comm]

theorem applyMany (xs : List exp) (vs : List v)
    (hx : exp2v_list e xs = some vs)
    (ha : htriple_valid p a e H (POSTv fun f => SEP_EXISTS fun J =>
      STAR J (set_sep.cond (app p f vs J Q)))) :
    htriple_valid p (applyArgs a xs) e H Q := by
  induction xs generalizing a vs with
  | nil =>
    simp [exp2v_list] at hx
    subst vs
    intro s i k hs hi
    obtain ⟨r,j,g,h,h3,hj,_⟩ := ha s i k hs hi
    cases r <;> try exact False.elim hj.2
    obtain ⟨_,_,_,_,_,_,hap⟩ := hj
    rw [app] at hap
    contradiction
  | cons b xs ih =>
    simp [exp2v_list,Option.bind_eq_some_iff] at hx
    obtain ⟨x,hx,ys,hy,rfl⟩ := hx
    change htriple_valid p (applyArgs (App Opapp [a,b]) xs) e H Q
    cases ys
    case' nil =>
      have hlen := exp2v_list_LENGTH _ _ _ hy
      simp [LENGTH] at hlen
      subst xs
      change htriple_valid p (App Opapp [a,b]) e H Q
    case' cons y ys => apply ih _ hy
    all_goals
      intro s i k hs hi
      obtain ⟨r,j,g,h,h3,hj,he⟩ := ha s i k hs hi
      cases r <;> try exact False.elim hj.2
      obtain ⟨m,t,ht,hty,hex,rfl⟩ := he
      obtain ⟨J,u,w,huw,hju,rfl,hap⟩ := hj
      have uj : u = j := by rw [← huw.1]; funext z; simp [UNION,EMPTY]
      subst u
      rw [app] at hap
      obtain ⟨env,body,r,w,d,h,h3',hop,hq,he⟩ := hap _ _ _ (joinFrame h3) hju
      exact ⟨r,w,_,h,dropFrame h3.2.2.1 h3',hq,
        shiftRun (exprStable (s := t) (e := env) (a := body)) (m+1) t.clock hty hex
          (callStep hx (a := a) (m := m) ht hop) he⟩

theorem soundApp {f : exp} {xs : List exp} (hd : dest_opapp a = some (f,xs)) :
    sound p a (cf_app p f xs) := by
  rw [← repackArgs _ _ _ hd]
  unfold cf_app
  apply sound_local
  rintro env H Q ⟨g,ys,hg,hy,hap⟩
  apply applyMany _ _ hy
  intro s i k hs hi
  refine ⟨res.Val g,i,_,_,splitEmpty hs,⟨H,i,EMPTY,⟨?_,?_⟩,hi,rfl,hap⟩,s.clock,s,?_,rfl,rfl,rfl⟩
  · funext z; simp [UNION,EMPTY]
  · funext z; simp [INTER,EMPTY]
  · simpa [evaluate_ck] using exp2v_evaluate _ _ s _ hg

def owns (x : v) (d : store_v v) : hprop :=
  SEP_EXISTS fun l => STAR (set_sep.cond (x = Loc True l)) (cell l d)

theorem ownsIff {F : hprop} {x : v} {d : store_v v} :
    STAR F (owns x d) i ↔ ∃ l a, x = Loc True l ∧ F a ∧
      i = INSERT (Mem l d) a ∧ Mem l d ∉ a := by
  constructor
  · rintro ⟨a,b,hab,hf,l,_,_,hd,⟨rfl,rfl⟩,rfl⟩
    rw [((SPLIT_SING_2 ..).mp hd).1] at hab
    exact ⟨l,a,rfl,hf,(SPLIT_SING_2 ..).mp hab⟩
  · rintro ⟨l,a,rfl,hf,rfl,hn⟩
    refine ⟨_,_,(SPLIT_SING_2 ..).mpr ⟨rfl,hn⟩,hf,l,EMPTY,_,⟨?_,?_⟩,⟨rfl,rfl⟩,rfl⟩
    all_goals funext z; simp [UNION,INTER,EMPTY]

theorem readCell {F : hprop} {x : v} {d : store_v v}
    (hs : SPLIT (st2heap p s) (i,k)) (hp : STAR F (owns x d) i) :
    ∃ l, x = Loc True l ∧ store_lookup l s.refs = some d := by
  obtain ⟨l,a,rfl,_,rfl,_⟩ := ownsIff.mp hp
  have hm : Mem l d ∈ store2heap s.refs := by
    apply Or.resolve_right _ (Mem_NOT_IN_ffi2heap l d p s.ffi)
    change Mem l d ∈ st2heap p s
    rw [← hs.1]
    exact Or.inl (Or.inl rfl)
  exact ⟨l,rfl,by simp [store_lookup,store2heap_IN_LENGTH _ _ _ hm,store2heap_IN_EL _ _ _ hm]⟩

theorem writeCell {F : hprop} {x : v} {d : store_v v}
    (hs : SPLIT (st2heap p s) (i,k)) (hp : STAR F (owns x d) i)
    (d' : store_v v) (ht : store_v_same_type d d') :
    ∃ l j, x = Loc True l ∧ store_lookup l s.refs = some d ∧
      store_assign l d' s.refs = some (LUPDATE d' l s.refs) ∧
      SPLIT (st2heap p {s with refs := LUPDATE d' l s.refs}) (j,k) ∧ STAR F (owns x d') j := by
  obtain ⟨l,a,rfl,hf,rfl,hn⟩ := ownsIff.mp hp
  have hm : Mem l d ∈ store2heap s.refs := by
    apply Or.resolve_right _ (Mem_NOT_IN_ffi2heap l d p s.ffi)
    change Mem l d ∈ st2heap p s
    rw [← hs.1]
    exact Or.inl (Or.inl rfl)
  have hl := store2heap_IN_LENGTH _ _ _ hm
  have he := store2heap_IN_EL _ _ _ hm
  have hu := SPLIT_IMP_Mem_NOT_IN p s l d _ (splitRight (pullCell hs hn).1) d'
  refine ⟨l,INSERT (Mem l d') a,rfl,by simp [store_lookup,hl,he],
    by simp [store_assign,hl,he,ht],?_,ownsIff.mpr ⟨l,a,rfl,hf,rfl,fun h => hu (.inl h)⟩⟩
  change SPLIT (UNION (store2heap (LUPDATE d' l s.refs)) (ffi2heap p s.ffi)) _
  rw [store2heap_LUPDATE _ _ _ _ hm]
  have hk : Mem l d ∉ k := fun h => Eq.mp (congrFun hs.2 _) ⟨Or.inl rfl,h⟩
  have hff := Mem_NOT_IN_ffi2heap l d p s.ffi
  change ¬a (Mem l d) at hn
  change ¬k (Mem l d) at hk
  change ¬ffi2heap p s.ffi (Mem l d) at hff
  change ¬(a (Mem l d') ∨ k (Mem l d')) at hu
  constructor <;> funext z
  all_goals
    have h1 := congrFun hs.1 z
    have h2 := congrFun hs.2 z
    simp only [st2heap,UNION,INSERT,INTER,EMPTY,DELETE] at h1 h2 ⊢
    grind only

theorem allocCell (hs : SPLIT (st2heap p s) (i,k)) (hi : H i) (d : store_v v) :
    ∃ j, SPLIT (st2heap p {s with refs := s.refs ++ [d]}) (j,k) ∧
      STAR H (owns (Loc True (LENGTH s.refs)) d) j := by
  have hn : Mem (LENGTH s.refs) d ∉ UNION i k := by
    rw [hs.1]
    exact fun h => Or.elim h (store2heap_alloc_disjoint _ _) (Mem_NOT_IN_ffi2heap _ _ _ _)
  refine ⟨INSERT (Mem (LENGTH s.refs) d) i,?_,ownsIff.mpr ⟨_,i,rfl,hi,rfl,fun h => hn (.inl h)⟩⟩
  change SPLIT (UNION (store2heap (s.refs ++ [d])) (ffi2heap p s.ffi)) _
  rw [store2heap_append]
  change ¬(i (Mem (LENGTH s.refs) d) ∨ k (Mem (LENGTH s.refs) d)) at hn
  constructor <;> funext z
  all_goals
    have h1 := congrFun hs.1 z
    have h2 := congrFun hs.2 z
    simp only [st2heap,UNION,INSERT,INTER,EMPTY] at h1 h2 ⊢
    grind only

theorem numNat {n : Int} (hn : 0 ≤ n) : Num n = n.toNat := by
  have h : n = ↑(Num n) := num_spec_cf (by omega)
  omega

theorem absNum {n : Int} (hn : 0 ≤ n) : Num (ABS (I n)) = Num n := by
  simp [I,ABS,Int.not_lt.mpr hn]

theorem primitive {o : op} {xs : List exp} {vs : List v} {z : v} {rs : store v}
    (hx : exp2v_list e xs = some vs)
    (hs : SPLIT (st2heap p {s with refs := rs}) (j,k))
    (hq : Q (res.Val z) j)
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ Eval ∧ o ≠ PtrEq)
    (hd : do_app (s.refs,s.ffi) o vs = some ((rs,s.ffi),Rval z)) :
    ∃ r j g h, SPLIT3 h (j,k,g) ∧ Q r j ∧ evaluate_to_heap s e (App o xs) p h r := by
  refine ⟨_,j,_,_,splitEmpty hs,hq,s.clock,{s with refs := rs},?_,rfl,rfl,rfl⟩
  simp only [evaluate_ck]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_list_REVERSE _ _ _ _ hx]
  simp [REVERSE,ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,hd,list_result]

open ml_translator (types_match types_match_list)

mutual
theorem eqMatches (x y : v) (ht : types_match x y) : do_eq x y = Eq_val (x = y) := by
  cases x <;> cases y <;> simp only [types_match] at ht <;> try contradiction
  · simp [do_eq,ht]
  · rename_i a xs b ys
    by_cases h : a = b ∧ LENGTH xs = LENGTH ys
    · obtain ⟨rfl,hl⟩ := h
      simp [do_eq,hl,eqListMatches _ _ (ht.2 rfl)]
    · have hn : ¬(a = b ∧ xs = ys) := fun ⟨ha,he⟩ => h ⟨ha,congrArg LENGTH he⟩
      simp [do_eq,h,ht.1,hn]
  · simp [do_eq,ht.1,ht.2]
termination_by sizeOf x

theorem eqListMatches (xs ys : List v) (ht : types_match_list xs ys) :
    do_eq_list xs ys = Eq_val (xs = ys) := by
  cases xs <;> cases ys <;> simp only [types_match_list] at ht <;> try contradiction
  · simp [do_eq_list]
  · rename_i x xs y ys
    rw [do_eq_list,eqMatches _ _ ht.1]
    by_cases h : x = y <;> simp [h,eqListMatches _ _ ht.2]
termination_by sizeOf xs
end

theorem soundRef (x : exp) : sound p (App Opref [x]) (cf_ref x) := by
  unfold cf_ref
  apply sound_local
  rintro env H Q ⟨y,hy,hpost⟩ s i k hs hi
  obtain ⟨j,hj,hnew⟩ := allocCell hs hi (Refv y)
  exact primitive (vs := [y]) (by simp [exp2v_list,hy]) hj (hpost _ _ hnew) (by simp) rfl

theorem soundAssign (x y : exp) : sound p (App Opassign [x,y]) (cf_assign x y) := by
  unfold cf_assign
  apply sound_local
  rintro env H Q ⟨r,z,hr,hz,w,F,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,j,rfl,_,hw,hj,hnew⟩ := writeCell hs (hpre i hi) (Refv z) trivial
  refine primitive (vs := [Loc True l,z]) (by simp [exp2v_list,hr,hz]) hj
    (hpost _ hnew) (by simp) ?_
  delta do_app
  simp only [hw]

theorem soundEmpty (x : exp) : sound p (App AallocEmpty [x]) (cf_aalloc_empty x) := by
  unfold cf_aalloc_empty
  apply sound_local
  rintro env H Q ⟨hx,hpost⟩ s i k hs hi
  obtain ⟨j,hj,hnew⟩ := allocCell hs hi (Varray [])
  have hp := (hpost (Loc True (LENGTH s.refs))).2
  rw [numNat (n := 0) (by omega)] at hp
  exact primitive (vs := [Conv none []]) (by simp [exp2v_list,hx]) hj (hp _ hnew) (by simp) rfl

theorem soundAalloc (x y : exp) : sound p (App Aalloc [x,y]) (cf_aalloc x y) := by
  unfold cf_aalloc
  apply sound_local
  rintro env H Q ⟨n,z,hn,hz,hpost⟩ s i k hs hi
  obtain ⟨j,hj,hnew⟩ := allocCell hs hi (Varray (REPLICATE (Num n) z))
  obtain ⟨h0,hp⟩ := hpost (Loc True (LENGTH s.refs))
  refine primitive (vs := [Litv (IntLit n),z]) (by simp [exp2v_list,hn,hz]) hj
    (hp _ hnew) (by simp) ?_
  delta do_app
  simp only [if_neg (Int.not_lt.mpr h0),absNum h0,store_alloc]

theorem soundAw8alloc (x y : exp) : sound p (App Aw8alloc [x,y]) (cf_aw8alloc x y) := by
  unfold cf_aw8alloc
  apply sound_local
  rintro env H Q ⟨n,z,hn,hz,hpost⟩ s i k hs hi
  obtain ⟨j,hj,hnew⟩ := allocCell hs hi (W8array (REPLICATE (Num n) z))
  obtain ⟨h0,hp⟩ := hpost (Loc True (LENGTH s.refs))
  refine primitive (vs := [Litv (IntLit n),Litv (Word8 z)]) (by simp [exp2v_list,hn,hz]) hj
    (hp _ hnew) (by simp) ?_
  delta do_app
  simp only [if_neg (Int.not_lt.mpr h0),absNum h0,store_alloc]

theorem soundOpderef (x : exp) :
    sound p (App Opderef [x]) (cf_deref x) := by
  unfold cf_deref
  apply sound_local
  rintro env H Q ⟨r,hr,xs,F,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  refine primitive (vs := [Loc True l]) (rs := s.refs)
    (by simp [exp2v_list,hr]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp only [hlook]

theorem soundAlength (x : exp) :
    sound p (App Alength [x]) (cf_alength x) := by
  unfold cf_alength
  apply sound_local
  rintro env H Q ⟨r,hr,xs,F,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  refine primitive (vs := [Loc True l]) (rs := s.refs)
    (by simp [exp2v_list,hr]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp only [hlook]

theorem soundAw8length (x : exp) :
    sound p (App Aw8length [x]) (cf_aw8length x) := by
  unfold cf_aw8length
  apply sound_local
  rintro env H Q ⟨r,hr,xs,F,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  refine primitive (vs := [Loc True l]) (rs := s.refs)
    (by simp [exp2v_list,hr]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp only [hlook]

theorem soundAsub {o : op} (ho : o = Asub ∨ o = Asub_unsafe) (x y : exp) :
    sound p (App o [x,y]) (cf_asub x y) := by
  unfold cf_asub
  apply sound_local
  rintro env H Q ⟨r,n,hr,hn,xs,F,h0,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  refine primitive (vs := [Loc True l,Litv (IntLit n)]) (rs := s.refs)
    (by simp [exp2v_list,hr,hn]) hs (hpost i hi) (by rcases ho with rfl|rfl <;> simp) ?_
  rcases ho with rfl|rfl <;> delta do_app
  all_goals simp only [hlook,if_neg (Int.not_lt.mpr h0),absNum h0,LENGTH,if_neg (Nat.not_le.mpr hl)]

theorem soundAw8sub {o : op} (ho : o = Aw8sub ∨ o = Aw8sub_unsafe) (x y : exp) :
    sound p (App o [x,y]) (cf_aw8sub x y) := by
  unfold cf_aw8sub
  apply sound_local
  rintro env H Q ⟨r,n,hr,hn,xs,F,h0,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  refine primitive (vs := [Loc True l,Litv (IntLit n)]) (rs := s.refs)
    (by simp [exp2v_list,hr,hn]) hs (hpost i hi) (by rcases ho with rfl|rfl <;> simp) ?_
  rcases ho with rfl|rfl <;> delta do_app
  all_goals simp only [hlook,if_neg (Int.not_lt.mpr h0),absNum h0,LENGTH,if_neg (Nat.not_le.mpr hl)]

theorem soundAw8subBit {o : op} (ho : o = Aw8subBit ∨ o = Aw8subBit_unsafe) (x y : exp) :
    sound p (App o [x,y]) (cf_aw8subbit x y) := by
  unfold cf_aw8subbit
  apply sound_local
  rintro env H Q ⟨r,n,hr,hn,xs,F,h0,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  have hb : 0 ≤ n ∧ n < 8 * (xs.length : Int) := by rw [numNat h0] at hl; omega
  refine primitive (vs := [Loc True l,Litv (IntLit n)]) (rs := s.refs)
    (by simp [exp2v_list,hr,hn]) hs (hpost i hi) (by rcases ho with rfl|rfl <;> simp) ?_
  rcases ho with rfl|rfl <;> delta do_app
  all_goals simp only [hlook,LENGTH,hb.1,hb.2,and_self,if_true]

theorem soundAupdate {o : op} (ho : o = Aupdate ∨ o = Aupdate_unsafe) (x y z : exp) :
    sound p (App o [x,y,z]) (cf_aupdate x y z) := by
  unfold cf_aupdate
  apply sound_local
  rintro env H Q ⟨r,n,u,hr,hn,hu,xs,F,h0,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,j,rfl,hlook,hw,hj,hnew⟩ := writeCell hs (hpre i hi)
    (Varray (LUPDATE u (Num n) xs)) trivial
  refine primitive (vs := [Loc True l,Litv (IntLit n),u])
    (by simp [exp2v_list,hr,hn,hu]) hj (hpost _ hnew) (by rcases ho with rfl|rfl <;> simp) ?_
  rcases ho with rfl|rfl <;> delta do_app
  all_goals simp only [hlook,if_neg (Int.not_lt.mpr h0),absNum h0,LENGTH,if_neg (Nat.not_le.mpr hl),hw]

theorem soundAw8update {o : op} (ho : o = Aw8update ∨ o = Aw8update_unsafe) (x y z : exp) :
    sound p (App o [x,y,z]) (cf_aw8update x y z) := by
  unfold cf_aw8update
  apply sound_local
  rintro env H Q ⟨r,n,u,hr,hn,hu,xs,F,h0,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,j,rfl,hlook,hw,hj,hnew⟩ := writeCell hs (hpre i hi)
    (W8array (LUPDATE u (Num n) xs)) trivial
  refine primitive (vs := [Loc True l,Litv (IntLit n),Litv (Word8 u)])
    (by simp [exp2v_list,hr,hn,hu]) hj (hpost _ hnew) (by rcases ho with rfl|rfl <;> simp) ?_
  rcases ho with rfl|rfl <;> delta do_app
  all_goals simp only [hlook,if_neg (Int.not_lt.mpr h0),absNum h0,LENGTH,if_neg (Nat.not_le.mpr hl),hw]

theorem soundAw8updateBit {o : op} (ho : o = Aw8updateBit ∨ o = Aw8updateBit_unsafe) (x y z : exp) :
    sound p (App o [x,y,z]) (cf_aw8updatebit x y z) := by
  unfold cf_aw8updatebit
  apply sound_local
  rintro env H Q ⟨r,n,u,hr,hn,hu,xs,F,h0,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,j,rfl,hlook,hw,hj,hnew⟩ := writeCell hs (hpre i hi)
    (W8array (LUPDATE (FCP_UPDATE (Num n % 8) u (EL (Num n / 8) xs)) (Num n / 8) xs)) trivial
  have hb : 0 ≤ n ∧ n < 8 * (xs.length : Int) := by rw [numNat h0] at hl; omega
  have hu' : Boolv u = Boolv True ∨ Boolv u = Boolv False := by
    by_cases h : u <;> simp [h]
  have he : (Boolv u = Boolv True) = u := by
    by_cases h : u <;> simp [Boolv,h]
  rw [he] at hu'
  refine primitive (vs := [Loc True l,Litv (IntLit n),Boolv u])
    (by simp [exp2v_list,hr,hn,hu]) hj (hpost _ hnew) (by rcases ho with rfl|rfl <;> simp) ?_
  rcases ho with rfl|rfl <;> delta do_app
  all_goals simp only [hlook,LENGTH,hb.1,hb.2,hu',he,hw,not_true_eq_false,and_self,if_true,if_false]

theorem numAdd {n m : Int} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    Num (ABS (I (n+m))) = Num n + Num m := by
  rw [absNum (by omega),numNat (by omega),numNat hn,numNat hm]
  omega

theorem copyBytes {α : Type} {xs ys : List α} {n m d : Int}
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hx : Num n + Num m ≤ xs.length) (hy : Num d + Num m ≤ ys.length) :
    copy_array (xs,n) m (some (ys,d)) = some
      (ys.take (Num d) ++ (xs.drop (Num n)).take (Num m) ++ ys.drop (Num d + Num m)) := by
  simp [copy_array,numAdd hn hm,numAdd hd hm,absNum hn,absNum hm,absNum hd,
    Int.not_lt.mpr hn,Int.not_lt.mpr hm,Int.not_lt.mpr hd,LENGTH,
    Nat.not_lt.mpr hx,Nat.not_lt.mpr hy,TAKE,DROP]

theorem soundCopy (x y z a b : exp) :
    sound p (App CopyAw8Aw8 [x,y,z,a,b]) (cf_copyaw8aw8 x y z a b) := by
  unfold cf_copyaw8aw8
  apply sound_local
  rintro env H Q ⟨r,n,m,t,d,hr,hn,hm,ht,hd,xs,ys,F,h0,h1,h2,hy,hx,hpre,hpost⟩ s i k hs hi
  obtain ⟨_,_,hs',hp,_⟩ := hpre i hi
  obtain ⟨l,rfl,hlook⟩ := readCell (frameIn hs hs').1 hp
  obtain ⟨u,j,rfl,hu,hw,hj,hnew⟩ := writeCell hs (hpre i hi)
    (W8array (ys.take (Num d) ++ (xs.drop (Num n)).take (Num m) ++ ys.drop (Num d + Num m))) trivial
  refine primitive (vs := [Loc True l,Litv (IntLit n),Litv (IntLit m),Loc True u,Litv (IntLit d)])
    (by simp [exp2v_list,hr,hn,hm,ht,hd]) hj (hpost _ hnew) (by simp) ?_
  delta do_app
  simp only [hlook,hu,copyBytes h1 h2 h0 hx hy,hw]

theorem soundToString (x y z : exp) :
    sound p (App CopyAw8Str [x,y,z]) (cf_copyaw8str x y z) := by
  unfold cf_copyaw8str
  apply sound_local
  rintro env H Q ⟨r,n,m,hr,hn,hm,xs,F,h1,h2,hx,hpre,hpost⟩ s i k hs hi
  obtain ⟨l,rfl,hlook⟩ := readCell hs (hpre i hi)
  refine primitive (vs := [Loc True l,Litv (IntLit n),Litv (IntLit m)]) (rs := s.refs)
    (by simp [exp2v_list,hr,hn,hm]) hs (hpost _ (hpre i hi)) (by simp) ?_
  delta do_app
  simp [hlook,copy_array,numAdd h1 h2,absNum h1,absNum h2,Int.not_lt.mpr h1,
    Int.not_lt.mpr h2,LENGTH,Nat.not_lt.mpr hx,TAKE,DROP,ws_to_chars,MAP,w2n]

theorem soundXor (x y : exp) :
    sound p (App XorAw8Str_unsafe [x,y]) (cf_xoraw8str y x) := by
  unfold cf_xoraw8str
  apply sound_local
  rintro env H Q ⟨str,r,hstr,hr,ys,F,hl,hpre,hpost⟩ s i k hs hi
  obtain ⟨ws,he⟩ := IMP_xor_bytes_SOME str ys hl
  change xor_bytes ((explode str).map fun c => n2w (ORD c)) ys = some ws at he
  rw [he,THE] at hpost
  obtain ⟨l,j,rfl,hu,hw,hj,hnew⟩ := writeCell hs (hpre i hi) (W8array ws) trivial
  refine primitive (vs := [Loc True l,Litv (StrLit str)]) (by simp [exp2v_list,hr,hstr])
    hj (hpost _ hnew) (by simp) ?_
  delta do_app
  simp only [hu,MAP,Function.comp_def,he,hw]

theorem charsRound (cs : List char) : chars_to_ws cs = cs.map (fun c => n2w (ORD c)) := by
  unfold chars_to_ws MAP
  apply List.map_congr_left
  intro c _
  simp [i2w,Int.not_lt.mpr (Int.natCast_nonneg _),numNat (Int.natCast_nonneg _)]

theorem soundFromString (x y z a b : exp) :
    sound p (App CopyStrAw8 [x,y,z,a,b]) (cf_copystraw8 x y z a b) := by
  unfold cf_copystraw8
  apply sound_local
  rintro env H Q ⟨str,n,m,t,d,hr,hn,hm,ht,hd,ys,F,h0,h1,h2,hy,hx,hpre,hpost⟩ s i k hs hi
  let ws : List word8 := ys.take (Num d) ++
    (((explode str).drop (Num n)).take (Num m)).map (fun c => n2w (ORD c)) ++
    ys.drop (Num d + Num m)
  obtain ⟨u,j,rfl,hu,hw,hj,hnew⟩ := writeCell hs (hpre i hi) (W8array ws) trivial
  refine primitive (vs := [Litv (StrLit str),Litv (IntLit n),Litv (IntLit m),Loc True u,Litv (IntLit d)])
    (by simp [exp2v_list,hr,hn,hm,ht,hd]) hj (hpost _ hnew) (by simp) ?_
  rw [← LENGTH_explode] at hx
  have hlen : Num d + Num m ≤ (ws_to_chars ys).length := by simpa [ws_to_chars,MAP] using hy
  have round : (ws_to_chars ys).map (fun c => (n2w (ORD c) : word8)) = ys := by
    have he := byteRound ys
    rw [explode_implode] at he
    exact he
  have he : chars_to_ws ((ws_to_chars ys).take (Num d) ++
      ((explode str).drop (Num n)).take (Num m) ++ (ws_to_chars ys).drop (Num d + Num m)) = ws := by
    rw [charsRound,List.map_append,List.map_append,List.map_take,List.map_drop,round]
  delta do_app
  simp only [hu,copyBytes h1 h2 h0 hx hlen,he,hw]

theorem soundArith (o : arith) (x y : exp) :
    sound p (App (Arith o IntT) [x,y]) (cf_arith o x y) := by
  unfold cf_arith
  apply sound_local
  rintro env H Q ⟨n,m,hn,hm,h0,ho,hpost,_⟩ s i k hs hi
  refine primitive (vs := [Litv (IntLit n),Litv (IntLit m)]) (rs := s.refs)
    (by simp [exp2v_list,hn,hm]) hs (hpost i hi) (by simp) ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp at h0
    delta do_app
    simp [EVERY,check_type,do_arith,MAP,the_Litv_IntLit,h0]

theorem soundCmp (o : opb) (x y : exp) :
    sound p (App (Test (Compare o) IntT) [x,y]) (cf_int_cmp o x y) := by
  unfold cf_int_cmp
  apply sound_local
  rintro env H Q ⟨n,m,hn,hm,hpost⟩ s i k hs hi
  exact primitive (vs := [Litv (IntLit n),Litv (IntLit m)]) (rs := s.refs)
    (by simp [exp2v_list,hn,hm]) hs (hpost i hi) (by simp) rfl

theorem soundEq (x y : exp) : sound p (App Equality [x,y]) (cf_equality x y) := by
  unfold cf_equality
  apply sound_local
  rintro env H Q ⟨n,m,hn,hm,_,_,ht,hpost⟩ s i k hs hi
  refine primitive (vs := [n,m]) (rs := s.refs)
    (by simp [exp2v_list,hn,hm]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp only [eqMatches _ _ ht]

theorem soundPtr (x y : exp) : sound p (App PtrEq [x,y]) (cf_ptr_eq x y) := by
  unfold cf_ptr_eq
  apply sound_local
  rintro env H Q ⟨n,m,hn,hm,_,_,ht,hpost⟩ s i k hs hi
  refine ⟨_,i,_,_,splitEmpty hs,hpost (n = m ∧ s.ptr_eq_oracle 0 0) And.left i hi,
    s.clock,{s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle},
    ?_,rfl,rfl,rfl⟩
  have he := exp2v_list_evaluate [y,x] [m,n] env s (by simp [exp2v_list,hn,hm])
  simp only [evaluate_ck]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,show REVERSE [x,y] = [y,x] from rfl,he]
  simp [REVERSE,eqMatches _ _ ht]

theorem sound_wordFromInt_W8 (x : exp) :
    sound p (App (FromTo IntT (WordT W8)) [x]) (cf_wordFromInt_W8 x) := by
  unfold cf_wordFromInt_W8
  apply sound_local
  rintro env H Q ⟨w,hw,hpost⟩ s i k hs hi
  refine primitive (vs := [Litv (IntLit w)]) (rs := s.refs)
    (by simp [exp2v_list,hw]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp [check_type,do_conversion,the_Litv_IntLit]

theorem sound_wordFromInt_W64 (x : exp) :
    sound p (App (FromTo IntT (WordT W64)) [x]) (cf_wordFromInt_W64 x) := by
  unfold cf_wordFromInt_W64
  apply sound_local
  rintro env H Q ⟨w,hw,hpost⟩ s i k hs hi
  refine primitive (vs := [Litv (IntLit w)]) (rs := s.refs)
    (by simp [exp2v_list,hw]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp [check_type,do_conversion,the_Litv_IntLit]

theorem sound_wordToInt_W8 (x : exp) :
    sound p (App (FromTo (WordT W8) IntT) [x]) (cf_wordToInt_W8 x) := by
  unfold cf_wordToInt_W8
  apply sound_local
  rintro env H Q ⟨w,hw,hpost⟩ s i k hs hi
  refine primitive (vs := [Litv (Word8 w)]) (rs := s.refs)
    (by simp [exp2v_list,hw]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp [check_type,do_conversion,the_Litv_Word8]

theorem sound_wordToInt_W64 (x : exp) :
    sound p (App (FromTo (WordT W64) IntT) [x]) (cf_wordToInt_W64 x) := by
  unfold cf_wordToInt_W64
  apply sound_local
  rintro env H Q ⟨w,hw,hpost⟩ s i k hs hi
  refine primitive (vs := [Litv (Word64 w)]) (rs := s.refs)
    (by simp [exp2v_list,hw]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp [check_type,do_conversion,the_Litv_Word64]

theorem sound_fpfromword (x : exp) :
    sound p (App (FromTo (WordT W64) Float64T) [x]) (cf_fpfromword x) := by
  unfold cf_fpfromword
  apply sound_local
  rintro env H Q ⟨w,hw,hpost⟩ s i k hs hi
  refine primitive (vs := [Litv (Word64 w)]) (rs := s.refs)
    (by simp [exp2v_list,hw]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp [check_type,do_conversion,the_Litv_Word64]

theorem sound_fptoword (x : exp) :
    sound p (App (FromTo Float64T (WordT W64)) [x]) (cf_fptoword x) := by
  unfold cf_fptoword
  apply sound_local
  rintro env H Q ⟨w,hw,hpost⟩ s i k hs hi
  refine primitive (vs := [Litv (Float64 w)]) (rs := s.refs)
    (by simp [exp2v_list,hw]) hs (hpost i hi) (by simp) ?_
  delta do_app
  simp [check_type,do_conversion,the_Litv_Float64]

theorem validOfEval {env : sem_env v}
    (eq : ∀ s : state φ, evaluate s e [a] = evaluate s env [b])
    (hb : htriple_valid p b env H Q) : htriple_valid p a e H Q := by
  intro s i k hs hi
  obtain ⟨r,j,g,h,h3,hj,he⟩ := hb s i k hs hi
  refine ⟨r,j,g,h,h3,hj,?_⟩
  simpa only [evaluate_to_heap,evaluate_ck,eq] using he

theorem soundIf (x : exp) (ha : sound p a (cf p a)) (hb : sound p b (cf p b)) :
    sound p (ast.If x a b) (cf_if x (cf p a) (cf p b)) := by
  unfold cf_if
  apply sound_local
  rintro env H Q ⟨y,c,hy,hc,ht,hf⟩
  change y = Boolv c at hc
  subst y
  by_cases h : c
  · refine validOfEval ?_ (ha _ _ _ (ht h))
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_if (Boolv c) a b = some a by simp [do_if,h]]
  · refine validOfEval ?_ (hb _ _ _ (hf h))
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_if (Boolv c) a b = some b by simp [do_if,h,Boolv]]

theorem soundLog (o : lop) (x : exp) (hb : sound p b (cf p b)) :
    sound p (Log o x b) (cf_log o x (cf p b)) := by
  unfold cf_log
  apply sound_local
  rintro env H Q ⟨y,c,hy,hc,hr⟩
  change y = Boolv c at hc
  subst y
  split at hr
  · refine validOfEval ?_ (hb _ _ _ hr)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_log o (Boolv c) b = some (Exp b) by cases o <;> simp_all [do_log]]
  · intro s i k hs hi
    refine ⟨_,i,_,_,splitEmpty hs,hr i hi,s.clock,s,?_,rfl,rfl,rfl⟩
    simp only [evaluate_ck]
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_log o (Boolv c) b = some (semanticPrimitives.Val (Boolv c)) by
      cases o <;> simp_all [do_log,Boolv]]

theorem soundMat (rs : List (pat × exp)) (hr : ∀ z ∈ rs, sound p z.2 (cf p z.2)) :
    sound p (Mat a rs) (cf_match a (rs.map fun z => (z.1,cf p z.2))) := by
  unfold cf_match
  apply sound_local
  rintro env H Q ⟨y,hy,h⟩ s i k hs hi
  obtain ⟨r,j,g,u,hcan,hu,hj,he⟩ :=
    cf_cases_evaluate_match y env H Q bind_exn_v rs p s _ _ (soundRows hr) h hs hi
  refine ⟨r,j,g,u,hu,hj,?_⟩
  refine shiftRun (matchStable (s := s) (e := env) (x := y) (rs := rs) (y := bind_exn_v))
    0 0 rfl rfl ?_ he
  intro l
  unfold exprRun evaluate_ck
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_evaluate _ _ _ _ hy]
  simp [HD,hcan,matchRun]

theorem soundFun {n : Option varN} {body : exp} (hn : is_bound_Fun n a)
    (ht : Fun_body a = some body) (ha : sound p body (cf p body)) (hb : sound p b (cf p b)) :
    sound p (Let n a b) (cf_fun p (THE n) (Fun_params a) (cf p body) (cf p b)) := by
  obtain ⟨vname,rest,rfl⟩ := is_bound_Fun_unfold _ _ hn
  cases n with
  | none => contradiction
  | some n =>
    have hn' : Fun_params (Fun vname rest) ≠ [] := by simp [Fun_params]
    have he : naryFun (Fun_params rest) body = rest :=
      (ast.exp.Fun.inj (Fun_params_Fun_body_repack _ _ ht)).2
    unfold cf_fun
    apply sound_local
    intro env H Q h
    have hg := h (naryClosure env _ body)
      ⟨curried_naryClosure p env _ _ body hn' rfl,
       fun xs J R hl hh => app_of_htriple_valid p _ _ _ _ _ _ hn' hl.symm (ha _ _ _ hh)⟩
    refine validOfEval ?_ (hb _ _ _ hg)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,evaluate]
    simp [HD,THE,Fun_params,naryClosure,he,nsOptBind]

theorem soundRec (fs : List (varN × varN × exp))
    (hf : ∀ g : {x // x ∈ letrec_pull_params fs}, sound p g.val.2.2 (cf p g.val.2.2))
    (hb : sound p b (cf p b)) :
    sound p (Letrec fs b)
      (cf_fun_rec p ((letrec_pull_params fs).attach.map fun g => (g.val,cf p g.val.2.2)) (cf p b)) := by
  unfold cf_fun_rec
  apply sound_local
  intro env H Q h
  apply cf_letrec_sound p fs b (fun x hx => hf ⟨x,hx⟩) hb env H Q
  have hn : (letrec_pull_params fs).map Prod.fst = fs.map Prod.fst :=
    letrec_pull_params_names fs (fun n => n)
  have hl : (letrec_pull_params fs).length = fs.length := letrec_pull_params_LENGTH fs
  specialize h (fs.map fun z => naryRecclosure env (letrec_pull_params fs) z.1) (by simp [hl])
  have he : ((letrec_pull_params fs).attach.map fun g => (g.val,cf p g.val.2.2)) =
      (letrec_pull_params fs).map (fun g => (g,cf p g.2.2)) := by
    exact List.attach_map_val (f := fun g : Group => (g,cf p g.2.2))
  rw [he] at h
  simpa [MAP,List.map_map,Function.comp_def,hn] using h

theorem soundFFI (n : mlstring) (x y : exp) :
    sound p (App (FFI n) [x,y]) (cf_ffi n x y) := by
  intro env H Q h
  apply cf_ffi_sound p n x y env H Q
  intro i hi
  obtain ⟨A,F,P,hs,⟨u,w,hu,hw,hp⟩,hq⟩ := h i hi
  exact ⟨A,F,P,hs,⟨u,w,hw,hu,hp⟩,hq⟩
end Aux.M5PartD

namespace cf
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfApp cfStore cfNormalise Aux.M5PartD
open ml_translator (types_match no_closures)
variable {α β γ δ ε ζ φ : Type}

/- HOL4: ∀p e. sound (p:'ffi ffi_proj) e (cf (p:'ffi ffi_proj) e) -/
theorem cf_sound : ∀ (p : ffi_proj φ) e, sound p e (cf p e) := by
  intro p e
  induction e using cf.induct with
  | case1 l =>
    rw [cf.eq_1]
    unfold cf_lit
    apply sound_local
    intro env H Q h s i k hs hi
    exact ⟨_,i,_,_,splitEmpty hs,h i hi,s.clock,s,by simp [evaluate_ck,evaluate],rfl,rfl,rfl⟩
  | case2 n xs =>
    rw [cf.eq_2]
    unfold cf_con
    apply sound_local
    rintro env H Q ⟨ys,z,hc,hb,hy,hq⟩ s i k hs hi
    refine ⟨_,i,_,_,splitEmpty hs,hq i hi,s.clock,s,?_,rfl,rfl,rfl⟩
    simp only [evaluate_ck]
    rw [evaluate,if_pos hc,exp2v_list_REVERSE _ _ _ _ hy]
    simp [REVERSE,hb]
  | case3 n =>
    rw [cf.eq_3]
    unfold cf_var
    apply sound_local
    rintro env H Q ⟨x,hx,hq⟩ s i k hs hi
    exact ⟨_,i,_,_,splitEmpty hs,hq i hi,s.clock,s,by simp [evaluate_ck,evaluate,hx],rfl,rfl,rfl⟩
  | case4 n a b h t ht ha hb =>
    rw [cf.eq_4,if_pos h,ht]
    exact soundFun h ht ha hb
  | case5 n a b h ht =>
    rw [cf.eq_4,if_pos h,ht]
    exact sound_local_false p _
  | case6 n a b h ha hb =>
    rw [cf.eq_4,if_neg h]
    exact soundLet n ha hb
  | case7 fs b hf hb =>
    rw [cf.eq_5]
    exact soundRec fs hf hb
  | case8 => rw [cf.eq_6]; apply soundArith
  | case9 => rw [cf.eq_7]; apply soundCmp
  | case10 => rw [cf.eq_8]; apply soundPtr
  | case11 => rw [cf.eq_9]; apply soundEq
  | case12 => rw [cf.eq_10]; apply soundRef
  | case13 => rw [cf.eq_11]; apply soundAssign
  | case14 => rw [cf.eq_12]; apply soundOpderef
  | case15 => rw [cf.eq_13]; apply soundAalloc
  | case16 => rw [cf.eq_14]; apply soundEmpty
  | case17 => rw [cf.eq_15]; apply soundAsub; exact Or.inl rfl
  | case18 => rw [cf.eq_16]; apply soundAsub; exact Or.inr rfl
  | case19 => rw [cf.eq_17]; apply soundAlength
  | case20 => rw [cf.eq_18]; apply soundAupdate; exact Or.inl rfl
  | case21 => rw [cf.eq_19]; apply soundAupdate; exact Or.inr rfl
  | case22 => rw [cf.eq_20]; apply soundAw8alloc
  | case23 => rw [cf.eq_21]; apply soundAw8sub; exact Or.inl rfl
  | case24 => rw [cf.eq_22]; apply soundAw8sub; exact Or.inr rfl
  | case25 => rw [cf.eq_23]; apply soundAw8subBit; exact Or.inl rfl
  | case26 => rw [cf.eq_24]; apply soundAw8subBit; exact Or.inr rfl
  | case27 => rw [cf.eq_25]; apply soundAw8length
  | case28 => rw [cf.eq_26]; apply soundAw8update; exact Or.inl rfl
  | case29 => rw [cf.eq_27]; apply soundAw8update; exact Or.inr rfl
  | case30 => rw [cf.eq_28]; apply soundAw8updateBit; exact Or.inl rfl
  | case31 => rw [cf.eq_29]; apply soundAw8updateBit; exact Or.inr rfl
  | case32 => rw [cf.eq_30]; apply soundCopy
  | case33 => rw [cf.eq_31]; apply soundFromString
  | case34 => rw [cf.eq_32]; apply soundToString
  | case35 => rw [cf.eq_33]; apply soundXor
  | case36 => rw [cf.eq_34]; apply sound_wordFromInt_W8
  | case37 => rw [cf.eq_35]; apply sound_wordFromInt_W64
  | case38 => rw [cf.eq_36]; apply sound_wordToInt_W8
  | case39 => rw [cf.eq_37]; apply sound_wordToInt_W64
  | case40 => rw [cf.eq_38]; apply soundFFI
  | case41 => rw [cf.eq_39]; apply sound_fpfromword
  | case42 => rw [cf.eq_40]; apply sound_fptoword
  | case43 xs f ys hd =>
    rw [cf.eq_41,hd]
    exact soundApp hd
  | case44 xs hd =>
    rw [cf.eq_41,hd]
    exact sound_local_false p _
  | case45 =>
    rw [cf.eq_42] <;> first | assumption | exact sound_local_false p _
  | case46 o x b hb =>
    rw [cf.eq_43]
    exact soundLog o x hb
  | case47 x a b ha hb =>
    rw [cf.eq_44]
    exact soundIf x ha hb
  | case48 a rs hr =>
    rw [cf.eq_45]
    exact soundMat rs hr
  | case49 a =>
    rw [cf.eq_46]
    unfold cf_raise
    apply sound_local
    rintro env H Q ⟨y,hy,hq⟩ s i k hs hi
    refine ⟨_,i,_,_,splitEmpty hs,hq i hi,s.clock,s,?_,rfl,rfl,rfl⟩
    simp only [evaluate_ck]
    rw [evaluate,exp2v_evaluate _ _ _ _ hy]
    rfl
  | case50 a rs ha hr =>
    rw [cf.eq_47]
    exact soundHandle rs ha hr
  | case51 a l ha =>
    rw [cf.eq_48]
    intro env H Q h
    exact validOfEval (fun s => by rw [evaluate]) (ha env H Q h)
  | case52 a t ha =>
    rw [cf.eq_49]
    intro env H Q h
    exact validOfEval (fun s => by rw [evaluate]) (ha env H Q h)
  | case53 =>
    rw [cf.eq_50] <;> first | assumption | exact sound_local_false p _

/- HOL4: !e env H Q st.
     cf (p:'ffi ffi_proj) e env H Q ==> H (st2heap (p:'ffi ffi_proj) st) ==>
     ?r h_f h_g heap.
       SPLIT heap (h_f, h_g) /\
       Q r h_f /\
       case r of
          | Val v => ?ck st'.
            evaluate (st with clock := ck) env [e] = (st', Rval [v]) /\
            st'.next_type_stamp = st.next_type_stamp ∧
            st'.next_exn_stamp = st.next_exn_stamp ∧
            st2heap p st' = heap
          | Exn v => ?ck st'.
            evaluate (st with clock := ck) env [e] = (st', Rerr (Rraise v)) /\
            st'.next_type_stamp = st.next_type_stamp ∧
            st'.next_exn_stamp = st.next_exn_stamp ∧
            st2heap p st' = heap
          | FFIDiv name conf bytes => ∃ck st'.
            evaluate (st with clock := ck) env [e] =
            (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes FFI_diverged)))) /\
            st'.next_type_stamp = st.next_type_stamp ∧
            st'.next_exn_stamp = st.next_exn_stamp ∧
            st2heap p st' = heap
          | Div io =>
            (∀ck. ?st'. evaluate (st with clock := ck) env [e] =
            (st', Rerr (Rabort Rtimeout_error))) /\
            lprefix_lub$lprefix_lub (IMAGE (\ck. fromList (FST(evaluate (st with clock := ck) env [e])).ffi.io_events) UNIV) io -/
theorem cf_sound' (p : ffi_proj φ) : ∀ e env H Q st,
    cf p e env H Q → H (st2heap p st) →
    ∃ r h_f h_g heap, SPLIT heap (h_f, h_g) ∧ Q r h_f ∧
      match r with
      | .Val x => ∃ ck st',
          evaluate { st with clock := ck } env [e] = (st', Rval [x]) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .Exn x => ∃ ck st',
          evaluate { st with clock := ck } env [e] = (st', Rerr (Rraise x)) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .FFIDiv name conf bytes => ∃ ck st',
          evaluate { st with clock := ck } env [e] =
            (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes FFI_diverged)))) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .Div io =>
          (∀ ck, ∃ st', evaluate { st with clock := ck } env [e] =
            (st', Rerr (Rabort Rtimeout_error))) ∧
          lprefix_lub (IMAGE (fun ck =>
            llist.fromList (evaluate { st with clock := ck } env [e]).1.ffi.io_events) UNIV) io := by
  intro e env H Q st hc hh
  have hs : SPLIT (st2heap p st) (st2heap p st,EMPTY) :=
    (SPLIT_emp2 ..).mpr rfl
  obtain ⟨r,j,g,h,h3,hq,he⟩ := cf_sound p e env H Q hc st _ _ hs hh
  refine ⟨r,j,g,h,(SPLIT3_emp3 ..).mp (SPLIT3_swap23 _ _ _ _ h3),hq,?_⟩
  cases r <;> exact he

/- HOL4: !e env H Q h i st.
     cf (p:'ffi ffi_proj) e env H Q ==>
     SPLIT (st2heap (p:'ffi ffi_proj) st) (h, i) ==>
     H h ==>
     ?r h' g heap.
       SPLIT3 heap (h', g, i) /\
       Q r h' /\
       case r of
          | Val v => ?ck st'.
            evaluate (st with clock := ck) env [e] = (st', Rval [v]) /\
            st'.next_type_stamp = st.next_type_stamp ∧
            st'.next_exn_stamp = st.next_exn_stamp ∧
            st2heap p st' = heap
          | Exn v => ?ck st'.
            evaluate (st with clock := ck) env [e] = (st', Rerr (Rraise v)) /\
            st'.next_type_stamp = st.next_type_stamp ∧
            st'.next_exn_stamp = st.next_exn_stamp ∧
            st2heap p st' = heap
          | FFIDiv name conf bytes => ∃ck st'.
            evaluate (st with clock := ck) env [e] =
            (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes FFI_diverged)))) /\
            st'.next_type_stamp = st.next_type_stamp ∧
            st'.next_exn_stamp = st.next_exn_stamp ∧
            st2heap p st' = heap
          | Div io =>
            (∀ck. ?st'. evaluate (st with clock := ck) env [e] =
            (st', Rerr (Rabort Rtimeout_error))) /\
            lprefix_lub$lprefix_lub (IMAGE (\ck. fromList (FST(evaluate (st with clock := ck) env [e])).ffi.io_events) UNIV) io -/
theorem cf_sound_local (p : ffi_proj φ) : ∀ e env H Q h i st,
    cf p e env H Q → SPLIT (st2heap p st) (h, i) → H h →
    ∃ r h' g heap, SPLIT3 heap (h', g, i) ∧ Q r h' ∧
      match r with
      | .Val x => ∃ ck st',
          evaluate { st with clock := ck } env [e] = (st', Rval [x]) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .Exn x => ∃ ck st',
          evaluate { st with clock := ck } env [e] = (st', Rerr (Rraise x)) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .FFIDiv name conf bytes => ∃ ck st',
          evaluate { st with clock := ck } env [e] =
            (st', Rerr (Rabort (Rffi_error (Final_event (ExtCall name) conf bytes FFI_diverged)))) ∧
          st'.next_type_stamp = st.next_type_stamp ∧
          st'.next_exn_stamp = st.next_exn_stamp ∧ st2heap p st' = heap
      | .Div io =>
          (∀ ck, ∃ st', evaluate { st with clock := ck } env [e] =
            (st', Rerr (Rabort Rtimeout_error))) ∧
          lprefix_lub (IMAGE (fun ck =>
            llist.fromList (evaluate { st with clock := ck } env [e]).1.ffi.io_events) UNIV) io := by
  intro e env H Q h i st hc hs hh
  obtain ⟨r,j,g,t,h3,hq,he⟩ := cf_sound p e env H Q hc st _ _ hs hh
  refine ⟨r,j,g,t,SPLIT3_swap23 _ _ _ _ h3,hq,?_⟩
  cases r <;> exact he

/- HOL4: !clos body x env env' v H Q.
     do_opapp [clos; x] = SOME (env', body) ==>
     cf (p:'ffi ffi_proj) body env' H Q ==>
     app_basic (p:'ffi ffi_proj) clos x H Q -/
theorem app_basic_of_cf (p : ffi_proj φ) : ∀ clos body x (_env : α) env' (_v : β) H Q,
    do_opapp [clos, x] = some (env', body) → cf p body env' H Q → app_basic p clos x H Q := by
  intro f b x _ e z H Q hd hc
  exact app_basic_of_htriple_valid p _ _ _ _ z H Q hd (cf_sound p b _ _ _ hc)

/- HOL4: !ns env body xvs H Q.
     ns <> [] ==>
     LENGTH xvs = LENGTH ns ==>
     cf (p:'ffi ffi_proj) body (extend_env ns xvs env) H Q ==>
     app (p:'ffi ffi_proj) (naryClosure env ns body) xvs H Q -/
theorem app_of_cf (p : ffi_proj φ) : ∀ ns env body xvs H Q,
    ns ≠ [] → LENGTH xvs = LENGTH ns →
    cf p body (extend_env ns xvs env) H Q → app p (naryClosure env ns body) xvs H Q := by
  intro ns e b xs H Q hn hl hc
  exact app_of_htriple_valid p ns xs e b H Q hn hl.symm (cf_sound p b _ _ _ hc)
/- HOL4: !f params body funs xvs env H Q.
     params <> [] ==>
     LENGTH params = LENGTH xvs ==>
     ALL_DISTINCT (MAP (\ (f,_,_). f) funs) ==>
     find_recfun f (letrec_pull_params funs) = SOME (params, body) ==>
     cf (p:'ffi ffi_proj) body
       (extend_env_rec
          (MAP (\ (f,_,_). f) funs)
          (MAP (\ (f,_,_). naryRecclosure env (letrec_pull_params funs) f) funs)
          params xvs env)
        H Q ==>
     app (p:'ffi ffi_proj) (naryRecclosure env (letrec_pull_params funs) f) xvs H Q -/
theorem app_rec_of_cf (p : ffi_proj φ) : ∀ f params body funs xvs env H Q,
    params ≠ [] → LENGTH params = LENGTH xvs →
    ALL_DISTINCT (MAP Prod.fst funs) →
    find_recfun f (letrec_pull_params funs) = some (params, body) →
    cf p body (extend_env_rec (MAP Prod.fst funs)
      (MAP (fun (f,_,_) => naryRecclosure env (letrec_pull_params funs) f) funs)
      params xvs env) H Q →
    app p (naryRecclosure env (letrec_pull_params funs) f) xvs H Q := by
  intro f ns b fs xs e H Q hn hl hd hf hc
  exact app_rec_of_htriple_valid p f ns b fs xs e H Q hn hl hd hf (cf_sound p b _ _ _ hc)

end cf
