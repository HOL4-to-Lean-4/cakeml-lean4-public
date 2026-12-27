import CakeML.Candle.Prover.AstExtras

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace perms
open HOL
open ast (Aalloc AallocEmpty AallocFixed AllocThunk Aw8alloc Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Eval FFI Opassign Opref ThunkOp UpdateThunk ast_t dec exp locs lop op pat pat_bindings shape_assert thunk_mode thunk_op)
open ast_extras (every_dec every_exp freevars)
open mlstring (explode mlstring)
open semanticPrimitives (Closure Conv Env Litv Loc Recclosure Refv Varray Vectorv W8array sem_env stamp state store_v v)

inductive permission where
  | FFIWrite (_ : List char)
  | RefMention (_ : Nat)
  | RefUpdate
  | RefAlloc
  | DoFFI
  | W8Alloc
  deriving Inhabited

/- HOL4: ∀ps.
    perms_ok_exp ps =
    every_exp
      (λx.
         case x of
           Raise v32 => T
         | Handle v33 v34 => T
         | Lit v35 => T
         | Con v36 v37 => T
         | Var v38 => T
         | Fun v39 v40 => T
         | App op xs =>
           op ≠ Eval ∧ (op = Opref ⇒ RefAlloc ∈ ps) ∧ (op = Aalloc ⇒ RefAlloc ∈ ps) ∧
           (op = AallocEmpty ⇒ RefAlloc ∈ ps) ∧ (op = AallocFixed ⇒ RefAlloc ∈ ps) ∧ (op = Aw8alloc ⇒ W8Alloc ∈ ps) ∧
           (op = Opassign ⇒ RefUpdate ∈ ps) ∧ (∀chn. op = FFI chn ⇒ FFIWrite (explode chn) ∈ ps ∧ DoFFI ∈ ps) ∧
           (∀m. op = ThunkOp (AllocThunk m) ⇒ RefAlloc ∈ ps) ∧ ∀m. op = ThunkOp (UpdateThunk m) ⇒ RefUpdate ∈ ps
         | Log v43 v44 v45 => T
         | If v46 v47 v48 => T
         | Mat v49 v50 => T
         | Let v51 v52 v53 => T
         | Letrec v54 v55 => T
         | Tannot v56 v57 => T
         | Lannot v58 v59 => T
         | Open v60 v61 => T
         | Assert v62 v63 => T) -/
def perms_ok_exp (ps : permission → Prop) : exp → Prop :=
  every_exp fun x =>
    match x with
    | .App op _ =>
      ¬op = Eval ∧
        (op = Opref → IN permission.RefAlloc ps) ∧
          (op = Aalloc → IN permission.RefAlloc ps) ∧
            (op = AallocEmpty → IN permission.RefAlloc ps) ∧
              (op = AallocFixed → IN permission.RefAlloc ps) ∧
                (op = Aw8alloc → IN permission.W8Alloc ps) ∧
                  (op = Opassign → IN permission.RefUpdate ps) ∧
                    (∀ (chn : mlstring),
                        op = FFI chn → IN (permission.FFIWrite (explode chn)) ps ∧ IN permission.DoFFI ps) ∧
                      (∀ (m : thunk_mode), op = ThunkOp (AllocThunk m) → IN permission.RefAlloc ps) ∧
                        ∀ (m : thunk_mode), op = ThunkOp (UpdateThunk m) → IN permission.RefUpdate ps
    | _ => True

/- HOL4: ∀ps.
    perms_ok_dec ps =
    every_dec
      (λd.
         case d of
           Dlet locs pat exp => perms_ok_exp ps exp
         | Dletrec locs' funs => EVERY (perms_ok_exp ps) (MAP (SND ∘ SND) funs)
         | Dtype v26 v27 => T
         | Dtabbrev v28 v29 v30 v31 => T
         | Dexn v32 v33 v34 => T
         | Dmod v35 v36 => T
         | Dlocal v37 v38 => T
         | Denv v39 => T
         | Dopen v40 v41 => T) -/
def perms_ok_dec (ps : permission → Prop) : dec → Prop :=
  every_dec fun d =>
    match d with
    | .Dlet _ _ exp => perms_ok_exp ps exp
    | .Dletrec _ funs => EVERY (perms_ok_exp ps) (MAP (Prod.snd ∘ Prod.snd) funs)
    | _ => True

/- HOL4: (∀ps opt vs. EVERY (perms_ok ps) vs ⇒ perms_ok ps (Conv opt vs)) ∧
  (∀ps env n x. perms_ok_env ps (freevars x DIFF {Short n}) env ∧ perms_ok_exp ps x ⇒ perms_ok ps (Closure env n x)) ∧
  (∀ps env f n.
     perms_ok_env ps (BIGUNION (set (MAP (λ(fn,vn,x). freevars x DIFF {Short fn; Short vn}) f))) env ∧
     EVERY (perms_ok_exp ps) (MAP (SND ∘ SND) f) ⇒
     perms_ok ps (Recclosure env f n)) ∧ (∀ps vs. EVERY (perms_ok ps) vs ⇒ perms_ok ps (Vectorv vs)) ∧
  (∀ps lit. perms_ok ps (Litv lit)) ∧ (∀ps b loc. RefMention loc ∈ ps ⇒ perms_ok ps (Loc b loc)) ∧
  (∀ps env ns. perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env ⇒ perms_ok ps (Env env ns)) ∧
  ∀ps fvs env. (∀n v. n ∈ fvs ∧ nsLookup env.v n = SOME v ⇒ perms_ok ps v) ⇒ perms_ok_env ps fvs env -/
mutual
inductive perms_ok : (permission → Prop) → v → Prop where
  | rule1 : ∀ (ps : permission → Prop) (opt : Option stamp) (vs : List v),
        (∀ (x : v), x ∈ vs → perms_ok ps x) → perms_ok ps (Conv opt vs)
  | rule2 : ∀ (ps : permission → Prop) (env : sem_env v) (n : mlstring) (x : exp),
        perms_ok_env ps (DIFF (freevars x) (INSERT («namespace».Short n) EMPTY)) env →
          perms_ok_exp ps x → perms_ok ps (Closure env n x)
  | rule3 : ∀ (ps : permission → Prop) (env : sem_env v) (f : List (mlstring × mlstring × exp)) (n : mlstring),
        perms_ok_env ps
            (BIGUNION
              (LIST_TO_SET
                (MAP
                  (fun (fn, (vn, x)) =>
                    DIFF (freevars x) (INSERT («namespace».Short fn) (INSERT («namespace».Short vn) EMPTY)))
                  f)))
            env →
          EVERY (perms_ok_exp ps) (MAP ((Prod.snd : mlstring × exp → exp) ∘ Prod.snd) f) → perms_ok ps (Recclosure env f n)
  | rule4 : ∀ (ps : permission → Prop) (vs : List v), (∀ (x : v), x ∈ vs → perms_ok ps x) → perms_ok ps (Vectorv vs)
  | rule5 : ∀ (ps : permission → Prop) (lit : ast.lit), perms_ok ps (Litv lit)
  | rule6 : ∀ (ps : permission → Prop) (b : Prop) (loc : Nat), IN (permission.RefMention loc) ps → perms_ok ps (Loc b loc)
  | rule7 : ∀ (ps : permission → Prop) (env : sem_env v) (ns : Nat × Nat), perms_ok_env ps UNIV env → perms_ok ps (Env env ns)
inductive perms_ok_env : (permission → Prop) → («namespace».id mlstring mlstring → Prop) → sem_env v → Prop where
  | rule8 : ∀ (ps : permission → Prop) (fvs : «namespace».id mlstring mlstring → Prop) (env : sem_env v),
        (∀ (n : «namespace».id mlstring mlstring) (v : v),
            IN n fvs ∧ «namespace».nsLookup (sem_env.v env) n = some v → perms_ok ps v) →
          perms_ok_env ps fvs env
end

/- HOL4: (∀ps v. perms_ok_ref ps (Refv v) ⇔ perms_ok ps v) ∧ (∀ps vs. perms_ok_ref ps (Varray vs) ⇔ EVERY (perms_ok ps) vs) ∧
  (∀ps ws. perms_ok_ref ps (W8array ws) ⇔ T) ∧ ∀ps v0 v. perms_ok_ref ps (Thunk v0 v) ⇔ perms_ok ps v -/
def perms_ok_ref : (permission → Prop) → store_v semanticPrimitives.v → Prop
  | ps, Refv v => perms_ok ps v
  | ps, Varray vs => EVERY (perms_ok ps) vs
  | ps, W8array ws => True
  | ps, semanticPrimitives.Thunk v0 v => perms_ok ps v

/- HOL4: ∀ps s. perms_ok_state ps s ⇔ ∀n. n < LENGTH s.refs ∧ RefMention n ∈ ps ⇒ perms_ok_ref ps s.refs❲n❳ -/
def perms_ok_state {α : Type} (ps : permission → Prop) (s : state α) : Prop :=
  ∀ (n : Nat), n < LENGTH (state.refs s) ∧ IN (permission.RefMention n) ps → perms_ok_ref ps (EL n (state.refs s))

/- HOL4: (∀x p locs. dfreevars (Dlet locs p x) = freevars x DIFF set (MAP Short (pat_bindings p))) ∧
  (∀locs f. dfreevars (Dletrec locs f) = BIGUNION (set (MAP (λ(fn,vn,x). freevars x DIFF {Short fn; Short vn}) f))) ∧
  (∀mn ds. dfreevars (Dmod mn ds) = BIGUNION (set (MAP dfreevars ds))) ∧
  (∀ds2 ds1. dfreevars (Dlocal ds1 ds2) = BIGUNION (set (MAP dfreevars ds1)) ∪ BIGUNION (set (MAP dfreevars ds2))) ∧
  (∀v6 v5. dfreevars (Dtype v5 v6) = ∅) ∧ (∀v9 v8 v7 v10. dfreevars (Dtabbrev v7 v8 v9 v10) = ∅) ∧
  (∀v13 v12 v11. dfreevars (Dexn v11 v12 v13) = ∅) ∧ (∀v18. dfreevars (Denv v18) = ∅) ∧
  ∀v20 v19. dfreevars (Dopen v19 v20) = ∅ -/
def dfreevars : dec → «namespace».id mlstring mlstring → Prop
  | Dlet locs p x => DIFF (freevars x) (LIST_TO_SET (MAP «namespace».Short (pat_bindings p)))
  | Dletrec locs f =>
    BIGUNION
      (LIST_TO_SET
        (MAP
          (fun (fn, (vn, x)) => DIFF (freevars x) (INSERT («namespace».Short fn) (INSERT («namespace».Short vn) EMPTY)))
          f))
  | Dmod mn ds => BIGUNION (LIST_TO_SET (MAP dfreevars ds))
  | Dlocal ds1 ds2 =>
    UNION (BIGUNION (LIST_TO_SET (MAP dfreevars ds1))) (BIGUNION (LIST_TO_SET (MAP dfreevars ds2)))
  | Dtype v5 v6 => EMPTY
  | Dtabbrev v7 v8 v9 v10 => EMPTY
  | Dexn v11 v12 v13 => EMPTY
  | Denv v18 => EMPTY
  | Dopen v19 v20 => EMPTY

end perms

namespace Aux.M16PartU
open HOL perms semanticPrimitives ast_extras mlstring

theorem all_mem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem store_ok {ps : permission → Prop} {refs : List (store_v v)} {i : Nat} {a : store_v v}
    (h : ∀ n, n < LENGTH refs ∧ IN (.RefMention n) ps → perms_ok_ref ps (EL n refs))
    (hi : IN (.RefMention i) ps) (hl : store_lookup i refs = some a) : perms_ok_ref ps a := by
  unfold store_lookup at hl
  split at hl
  · cases hl
    exact h _ ⟨by assumption, hi⟩
  · contradiction

open ast (pat)
variable {ps : permission → Prop} {ec : env_ctor} {s : List (store_v v)}

abbrev bindings_ok (ps : permission → Prop) (xs : List (mlstring × v)) :=
  EVERY (perms_ok ps) (MAP Prod.snd xs)

mutual
theorem match_ok (p : pat) (x : v) (ws ys : List (mlstring × v))
    (hs : ∀ n, n < LENGTH s ∧ IN (.RefMention n) ps → perms_ok_ref ps (EL n s))
    (h : pmatch ec s p x ws = Match ys) (hx : perms_ok ps x) (hw : bindings_ok ps ws) :
    bindings_ok ps ys := by
  cases p with
  | Pany => cases h; exact hw
  | Pvar => cases h; exact ⟨hx,hw⟩
  | Plit =>
    cases x <;> simp only [pmatch] at h <;> try contradiction
    split at h
    · cases h; exact hw
    · split at h <;> contradiction
  | Pcon opt pats =>
    cases x <;> try (cases opt <;> simp [pmatch] at h)
    rename_i st xs
    cases hx with
    | rule1 _ _ ha =>
      cases opt <;> cases st <;> simp only [pmatch] at h <;>
        repeat' first | contradiction | split at h
      all_goals exact matches_ok pats xs ws ys hs h ((all_mem _ _).mpr ha) hw
  | Pref p =>
    cases x <;> simp only [pmatch] at h <;> try contradiction
    cases hx with
    | rule6 _ _ hl =>
      split at h <;> try contradiction
      rename_i z hz
      exact match_ok p z ws ys hs h (store_ok hs hl hz) hw
  | Pas p i => exact match_ok p x ((i,x)::ws) ys hs h hx ⟨hx,hw⟩
  | Ptannot p _ => exact match_ok p x ws ys hs h hx hw
termination_by sizeOf p

theorem matches_ok (pats : List pat) (xs : List v) (ws ys : List (mlstring × v))
    (hs : ∀ n, n < LENGTH s ∧ IN (.RefMention n) ps → perms_ok_ref ps (EL n s))
    (h : pmatch_list ec s pats xs ws = Match ys) (hx : EVERY (perms_ok ps) xs)
    (hw : bindings_ok ps ws) : bindings_ok ps ys := by
  cases pats with
  | nil => cases xs <;> cases h; exact hw
  | cons p pats =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [pmatch_list] at h
      split at h
      · split at h <;> contradiction
      · contradiction
      · rename_i zs hz
        exact matches_ok pats xs zs ys hs h hx.2 (match_ok p x ws zs hs hz hx.1 hw)
termination_by sizeOf pats
end

theorem list_ok (x : v) (xs : List v) (h : v_to_list x = some xs) (hx : perms_ok ps x) :
    EVERY (perms_ok ps) xs := by
  unfold v_to_list at h
  split at h
  · split at h <;> cases h
    trivial
  · rename_i st a b
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i tail ht
    cases h
    cases hx with
    | rule1 _ _ ha => exact ⟨ha a (by simp), list_ok b tail ht (ha b (by simp))⟩
  · contradiction
termination_by sizeOf x

end Aux.M16PartU

namespace perms
open HOL
open ast (Aalloc AallocEmpty AallocFixed AllocThunk App Assert Aw8alloc Con Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Eval FFI Fun Handle Ident If Lannot Let Letrec Lit Log Mat Opapp Opassign Open Opref Raise Tannot ThunkOp UpdateThunk ast_t dec exp locs lop op pat pat_bindings shape_assert thunk_mode thunk_op)
open ast_extras (freevars)
open Aux.M16PartU
open evaluate (evaluate evaluate_decs evaluate_match list_result)
open ffi (ExtCall IO_event ffi_state ffiname io_event)
open mlstring (explode mlstring)
open semanticPrimitives (Closure Conv Env Litv Loc Match Recclosure Varray Vectorv abort bind_exn_v chr_exn_v div_exn_v do_app do_opapp error_result extend_dec_env match_result open_dec_env pmatch pmatch_list result sem_env source_eval_state stamp state store_lookup store_v sub_exn_v v v_to_list)

/- HOL4: (perms_ok_exp ps (Raise e) ⇔ perms_ok_exp ps e) ∧
  (perms_ok_exp ps (Handle e pes) ⇔ perms_ok_exp ps e ∧ EVERY (perms_ok_exp ps) (MAP SND pes)) ∧
  perms_ok_exp ps (Lit lit) ∧ (perms_ok_exp ps (Con cn es) ⇔ EVERY (perms_ok_exp ps) es) ∧ perms_ok_exp ps (Var n) ∧
  (perms_ok_exp ps (Fun n x) ⇔ perms_ok_exp ps x) ∧
  (perms_ok_exp ps (App op xs) ⇔
   (op ≠ Eval ∧ (op = Opref ⇒ RefAlloc ∈ ps) ∧ (op = Aalloc ⇒ RefAlloc ∈ ps) ∧ (op = AallocEmpty ⇒ RefAlloc ∈ ps) ∧
    (op = AallocFixed ⇒ RefAlloc ∈ ps) ∧ (op = Aw8alloc ⇒ W8Alloc ∈ ps) ∧ (op = Opassign ⇒ RefUpdate ∈ ps) ∧
    (∀chn. op = FFI chn ⇒ FFIWrite (explode chn) ∈ ps ∧ DoFFI ∈ ps) ∧
    (∀m. op = ThunkOp (AllocThunk m) ⇒ RefAlloc ∈ ps) ∧ ∀m. op = ThunkOp (UpdateThunk m) ⇒ RefUpdate ∈ ps) ∧
   EVERY (perms_ok_exp ps) xs) ∧ (perms_ok_exp ps (Log lop x y) ⇔ perms_ok_exp ps x ∧ perms_ok_exp ps y) ∧
  (perms_ok_exp ps (If x y z) ⇔ perms_ok_exp ps x ∧ perms_ok_exp ps y ∧ perms_ok_exp ps z) ∧
  (perms_ok_exp ps (Mat e pes) ⇔ perms_ok_exp ps e ∧ EVERY (perms_ok_exp ps) (MAP SND pes)) ∧
  (perms_ok_exp ps (Let opt x y) ⇔ perms_ok_exp ps x ∧ perms_ok_exp ps y) ∧
  (perms_ok_exp ps (Letrec f x) ⇔ perms_ok_exp ps x ∧ EVERY (perms_ok_exp ps) (MAP (SND ∘ SND) f)) ∧
  (perms_ok_exp ps (Tannot x t) ⇔ perms_ok_exp ps x) ∧ (perms_ok_exp ps (Lannot x l) ⇔ perms_ok_exp ps x) ∧
  (perms_ok_exp ps (Open path x) ⇔ perms_ok_exp ps x) ∧ (perms_ok_exp ps (Assert x sa) ⇔ perms_ok_exp ps x) -/
theorem perms_ok_exp_thm (ps : permission → Prop) (e : exp) (pes : List (pat × exp)) (lit : ast.lit) (cn : Option («namespace».id mlstring mlstring)) (es : List exp) (n : «namespace».id mlstring mlstring) :
    ∀ (n_1 : mlstring) (x : exp) (op : op) (xs : List exp) (lop : lop) (y z : exp) (opt : Option mlstring)
      (f : List (mlstring × mlstring × exp)) (t : ast_t) (l : locs) (path : List mlstring) (sa : shape_assert),
      perms_ok_exp ps (Raise e) = perms_ok_exp ps e ∧
        perms_ok_exp ps (Handle e pes) = (perms_ok_exp ps e ∧ EVERY (perms_ok_exp ps) (MAP Prod.snd pes)) ∧
          perms_ok_exp ps (Lit lit) ∧
            perms_ok_exp ps (Con cn es) = EVERY (perms_ok_exp ps) es ∧
              perms_ok_exp ps (Ident n) ∧
                perms_ok_exp ps (Fun n_1 x) = perms_ok_exp ps x ∧
                  perms_ok_exp ps (App op xs) =
                      ((¬op = Eval ∧
                          (op = Opref → IN permission.RefAlloc ps) ∧
                            (op = Aalloc → IN permission.RefAlloc ps) ∧
                              (op = AallocEmpty → IN permission.RefAlloc ps) ∧
                                (op = AallocFixed → IN permission.RefAlloc ps) ∧
                                  (op = Aw8alloc → IN permission.W8Alloc ps) ∧
                                    (op = Opassign → IN permission.RefUpdate ps) ∧
                                      (∀ (chn : mlstring),
                                          op = FFI chn →
                                            IN (permission.FFIWrite (explode chn)) ps ∧ IN permission.DoFFI ps) ∧
                                        (∀ (m : thunk_mode), op = ThunkOp (AllocThunk m) → IN permission.RefAlloc ps) ∧
                                          ∀ (m : thunk_mode), op = ThunkOp (UpdateThunk m) → IN permission.RefUpdate ps) ∧
                        EVERY (perms_ok_exp ps) xs) ∧
                    perms_ok_exp ps (Log lop x y) = (perms_ok_exp ps x ∧ perms_ok_exp ps y) ∧
                      perms_ok_exp ps (If x y z) = (perms_ok_exp ps x ∧ perms_ok_exp ps y ∧ perms_ok_exp ps z) ∧
                        perms_ok_exp ps (Mat e pes) = (perms_ok_exp ps e ∧ EVERY (perms_ok_exp ps) (MAP Prod.snd pes)) ∧
                          perms_ok_exp ps (Let opt x y) = (perms_ok_exp ps x ∧ perms_ok_exp ps y) ∧
                            perms_ok_exp ps (Letrec f x) =
                                (perms_ok_exp ps x ∧ EVERY (perms_ok_exp ps) (MAP (Prod.snd ∘ Prod.snd) f)) ∧
                              perms_ok_exp ps (Tannot x t) = perms_ok_exp ps x ∧
                                perms_ok_exp ps (Lannot x l) = perms_ok_exp ps x ∧
                                  perms_ok_exp ps (Open path x) = perms_ok_exp ps x ∧
                                    perms_ok_exp ps (Assert x sa) = perms_ok_exp ps x := by
  simp [perms_ok_exp, ast_extras.every_exp]

/- HOL4: (perms_ok_dec ps (Dlet l p e) ⇔ perms_ok_exp ps e) ∧
  (perms_ok_dec ps (Dletrec l f) ⇔ EVERY (perms_ok_exp ps) (MAP (SND ∘ SND) f)) ∧ perms_ok_dec ps (Dtype l tds) ∧
  perms_ok_dec ps (Dtabbrev l ns n t) ∧ perms_ok_dec ps (Dexn l n ts) ∧
  (perms_ok_dec ps (Dmod n ds) ⇔ EVERY (perms_ok_dec ps) ds) ∧
  (perms_ok_dec ps (Dlocal ds1 ds2) ⇔ EVERY (perms_ok_dec ps) ds1 ∧ EVERY (perms_ok_dec ps) ds2) ∧
  perms_ok_dec ps (Dopen l path) ∧ perms_ok_dec ps (Denv n) -/
theorem perms_ok_dec_thm (ps : permission → Prop) (l : locs) (p : pat) (e : exp) (f : List (mlstring × mlstring × exp)) (tds : List (List mlstring × mlstring × List (mlstring × List ast_t))) (ns : List mlstring) (n : mlstring) (t : ast_t) (ts : List ast_t) (ds : List dec) (ds1 : List dec) (ds2 : List dec) (path : List mlstring) :
    perms_ok_dec ps (Dlet l p e) = perms_ok_exp ps e ∧
      perms_ok_dec ps (Dletrec l f) = EVERY (perms_ok_exp ps) (MAP (Prod.snd ∘ Prod.snd) f) ∧
        perms_ok_dec ps (Dtype l tds) ∧
          perms_ok_dec ps (Dtabbrev l ns n t) ∧
            perms_ok_dec ps (Dexn l n ts) ∧
              perms_ok_dec ps (Dmod n ds) = EVERY (perms_ok_dec ps) ds ∧
                perms_ok_dec ps (Dlocal ds1 ds2) = (EVERY (perms_ok_dec ps) ds1 ∧ EVERY (perms_ok_dec ps) ds2) ∧
                  perms_ok_dec ps (Dopen l path) ∧ perms_ok_dec ps (Denv n) := by
  simp [perms_ok_dec, ast_extras.every_dec]

/- HOL4: (perms_ok ps (Litv lit) ⇔ T) ∧ (perms_ok ps (Conv opt vs) ⇔ EVERY (perms_ok ps) vs) ∧
  (perms_ok ps (Closure env n x) ⇔ perms_ok_env ps (freevars x DIFF {Short n}) env ∧ perms_ok_exp ps x) ∧
  (perms_ok ps (Recclosure env f n) ⇔
   perms_ok_env ps (BIGUNION (set (MAP (λ(fn,vn,x). freevars x DIFF {Short fn; Short vn}) f))) env ∧
   EVERY (perms_ok_exp ps) (MAP (SND ∘ SND) f)) ∧ (perms_ok ps (Loc b loc) ⇔ RefMention loc ∈ ps) ∧
  (perms_ok ps (Vectorv vs) ⇔ EVERY (perms_ok ps) vs) ∧
  (perms_ok ps (Env env ns) ⇔ perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env) -/
theorem perms_ok_def (ps : permission → Prop) (lit : ast.lit) (opt : Option stamp) (vs : List v) (env : sem_env v) (n : mlstring) (x : exp) (f : List (mlstring × mlstring × exp)) (b : Prop) (loc : Nat) (ns : Nat × Nat) :
    perms_ok ps (Litv lit) = True ∧
      perms_ok ps (Conv opt vs) = EVERY (perms_ok ps) vs ∧
        perms_ok ps (Closure env n x) =
            (perms_ok_env ps (DIFF (freevars x) (INSERT («namespace».Short n) EMPTY)) env ∧ perms_ok_exp ps x) ∧
          perms_ok ps (Recclosure env f n) =
              (perms_ok_env ps
                  (BIGUNION
                    (LIST_TO_SET
                      (MAP
                        (fun (fn, (vn, x)) =>
                          DIFF (freevars x) (INSERT («namespace».Short fn) (INSERT («namespace».Short vn) EMPTY)))
                        f)))
                  env ∧
                EVERY (perms_ok_exp ps) (MAP (Prod.snd ∘ Prod.snd) f)) ∧
            perms_ok ps (Loc b loc) = IN (permission.RefMention loc) ps ∧
              perms_ok ps (Vectorv vs) = EVERY (perms_ok ps) vs ∧ perms_ok ps (Env env ns) = perms_ok_env ps UNIV env := by
  simp only [all_mem (perms_ok ps)]
  repeat' apply And.intro
  all_goals
    apply propext
    constructor
    · intro h
      cases h <;> first | assumption | exact True.intro | exact ⟨by assumption, by assumption⟩
    · intro h
      constructor <;> first | assumption | exact h.1 | exact h.2

/- HOL4: perms_ok_env ps fvs env ⇔ ∀n v. n ∈ fvs ∧ nsLookup env.v n = SOME v ⇒ perms_ok ps v -/
theorem perms_ok_env_def (ps : permission → Prop) (fvs : «namespace».id mlstring mlstring → Prop) (env : sem_env v) :
    perms_ok_env ps fvs env =
      ∀ (n : «namespace».id mlstring mlstring) (v : v),
        IN n fvs ∧ «namespace».nsLookup (sem_env.v env) n = some v → perms_ok ps v := by
  apply propext
  constructor
  · intro h
    cases h
    assumption
  · exact perms_ok_env.rule8 _ _ _

/- HOL4: perms_ok_env ps (x ∪ y) env ⇔ perms_ok_env ps x env ∧ perms_ok_env ps y env -/
theorem perms_ok_env_UNION (ps : permission → Prop) (x : «namespace».id mlstring mlstring → Prop) (y : «namespace».id mlstring mlstring → Prop) (env : sem_env v) :
    perms_ok_env ps (UNION x y) env = (perms_ok_env ps x env ∧ perms_ok_env ps y env) := by
  simp only [perms_ok_env_def, IN, UNION]
  apply propext
  constructor
  · exact fun h => ⟨fun n w a => h n w ⟨.inl a.1,a.2⟩, fun n w a => h n w ⟨.inr a.1,a.2⟩⟩
  · rintro ⟨h,k⟩ n w ⟨a|a,b⟩
    · exact h n w ⟨a,b⟩
    · exact k n w ⟨a,b⟩

/- HOL4: perms_ok_env ps (BIGUNION xs) env ⇔ ∀x. x ∈ xs ⇒ perms_ok_env ps x env -/
theorem perms_ok_env_BIGUNION (ps : permission → Prop) (xs : («namespace».id mlstring mlstring → Prop) → Prop) (env : sem_env v) :
    perms_ok_env ps (BIGUNION xs) env = ∀ (x : «namespace».id mlstring mlstring → Prop), IN x xs → perms_ok_env ps x env := by
  simp only [perms_ok_env_def, IN, BIGUNION]
  apply propext
  constructor
  · exact fun h x hx n w a => h n w ⟨⟨x,hx,a.1⟩,a.2⟩
  · rintro h n w ⟨⟨x,hx,a⟩,b⟩
    exact h x hx n w ⟨a,b⟩

/- HOL4: perms_ok ps bind_exn_v -/
theorem perms_ok_bind_exn_v (ps : permission → Prop) : perms_ok ps bind_exn_v := by
  apply perms_ok.rule1
  simp

/- HOL4: perms_ok ps div_exn_v -/
theorem perms_ok_div_exn_v (ps : permission → Prop) : perms_ok ps div_exn_v := by
  apply perms_ok.rule1
  simp

/- HOL4: perms_ok ps sub_exn_v -/
theorem perms_ok_sub_exn_v (ps : permission → Prop) : perms_ok ps sub_exn_v := by
  apply perms_ok.rule1
  simp

/- HOL4: perms_ok ps chr_exn_v -/
theorem perms_ok_chr_exn_v (ps : permission → Prop) : perms_ok ps chr_exn_v := by
  apply perms_ok.rule1
  simp

/- HOL4: perms_ok_state ps (s with clock := ck) ⇔ perms_ok_state ps s -/
theorem perms_ok_state_with_clock {α : Type} (ps : permission → Prop) (ck : Nat) (s : state α) :
    perms_ok_state ps { s with clock := ck } = perms_ok_state ps s := by
  rfl

/- HOL4: (∀envC s p v ws env.
     pmatch envC s p v ws = Match env ∧ perms_ok perms v ∧ (RefAlloc ∈ perms ⇒ IMAGE RefMention 𝕌(:num) ⊆ perms) ∧
     (∀n. n < LENGTH s ∧ RefMention n ∈ perms ⇒ perms_ok_ref perms s❲n❳) ∧ EVERY (perms_ok perms) (MAP SND ws) ⇒
     EVERY (perms_ok perms) (MAP SND env)) ∧
  ∀envC s ps vs ws env.
    pmatch_list envC s ps vs ws = Match env ∧ EVERY (perms_ok perms) vs ∧
    (RefAlloc ∈ perms ⇒ IMAGE RefMention 𝕌(:num) ⊆ perms) ∧
    (∀n. n < LENGTH s ∧ RefMention n ∈ perms ⇒ perms_ok_ref perms s❲n❳) ∧ EVERY (perms_ok perms) (MAP SND ws) ⇒
    EVERY (perms_ok perms) (MAP SND env) -/
theorem pmatch_perms_ok (perms : permission → Prop) :
    (∀ (envC : «namespace».namespace mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (p : pat) (v : v)
        (ws env : List (mlstring × semanticPrimitives.v)),
        pmatch envC s p v ws = Match env ∧
            perms_ok perms v ∧
              (IN permission.RefAlloc perms → SUBSET (IMAGE permission.RefMention UNIV) perms) ∧
                (∀ (n : Nat), n < LENGTH s ∧ IN (permission.RefMention n) perms → perms_ok_ref perms (EL n s)) ∧
                  EVERY (perms_ok perms) (MAP Prod.snd ws) →
          EVERY (perms_ok perms) (MAP Prod.snd env)) ∧
      ∀ (envC : «namespace».namespace mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (ps : List pat)
        (vs : List v) (ws env : List (mlstring × v)),
        pmatch_list envC s ps vs ws = Match env ∧
            EVERY (perms_ok perms) vs ∧
              (IN permission.RefAlloc perms → SUBSET (IMAGE permission.RefMention UNIV) perms) ∧
                (∀ (n : Nat), n < LENGTH s ∧ IN (permission.RefMention n) perms → perms_ok_ref perms (EL n s)) ∧
                  EVERY (perms_ok perms) (MAP Prod.snd ws) →
          EVERY (perms_ok perms) (MAP Prod.snd env) := by
  constructor
  · rintro ec s p x ws ys ⟨h,hx,_,hs,hw⟩
    exact match_ok p x ws ys hs h hx hw
  · rintro ec s pats xs ws ys ⟨h,hx,_,hs,hw⟩
    exact matches_ok pats xs ws ys hs h hx hw


/- HOL4: perms_ok_env ps fvs env1 ∧ perms_ok_env ps fvs env ⇒ perms_ok_env ps fvs (env1 +++ env) -/
theorem perms_ok_env_extend_dec_env (ps : permission → Prop) (fvs : «namespace».id mlstring mlstring → Prop) (env1 : sem_env v) (env : sem_env v) :
    perms_ok_env ps fvs env1 ∧ perms_ok_env ps fvs env → perms_ok_env ps fvs (extend_dec_env env1 env) := by
  simp only [perms_ok_env_def, extend_dec_env, namespaceProps.nsLookup_nsAppend_some]
  rintro ⟨h,k⟩ n x ⟨hn, hl|⟨_,hl,_⟩⟩
  · exact h n x ⟨hn,hl⟩
  · exact k n x ⟨hn,hl⟩

/- HOL4: ∀xs. EVERY (λx. perms_ok_env ps (P x) env) xs ⇔ perms_ok_env ps (BIGUNION (set (MAP P xs))) env -/
theorem EVERY_perms_ok_env_BIGUNION {α : Type} (ps : permission → Prop) (P : α → «namespace».id mlstring mlstring → Prop) (env : sem_env v) (xs : List α) :
    EVERY (fun x => perms_ok_env ps (P x) env) xs = perms_ok_env ps (BIGUNION (LIST_TO_SET (MAP P xs))) env := by
  simp [all_mem, perms_ok_env_BIGUNION, IN, LIST_TO_SET, MAP]

/- HOL4: perms_ok_env ps ∅ env -/
theorem perms_ok_env_EMPTY (ps : permission → Prop) (env : sem_env v) : perms_ok_env ps EMPTY env := by
  simp [perms_ok_env_def, IN, EMPTY]

/- HOL4: perms_ok_env ps (fvs ∪ IMAGE (λid. mk_id (path ++ id_to_mods id) (id_to_n id)) fvs) env ∧ open_dec_env path env = SOME opened ⇒
  perms_ok_env ps fvs (opened +++ env) -/
theorem perms_ok_env_lexical_open (ps : permission → Prop) (fvs : «namespace».id mlstring mlstring → Prop) (path : List mlstring) (env : sem_env v) (opened : sem_env v) :
    perms_ok_env ps
          (UNION fvs
            (IMAGE (fun id => «namespace».mk_id (APPEND path («namespace».id_to_mods id)) («namespace».id_to_n id)) fvs))
          env ∧
        open_dec_env path env = some opened →
      perms_ok_env ps fvs (extend_dec_env opened env) := by
  rw [perms_ok_env_UNION]
  rintro ⟨⟨h,k⟩,ho⟩
  apply perms_ok_env_extend_dec_env
  refine ⟨?_,h⟩
  rw [perms_ok_env_def] at k ⊢
  unfold open_dec_env at ho
  split at ho <;> try contradiction
  rename_i o hv
  split at ho <;> try contradiction
  cases ho
  rintro i x ⟨hi,hl⟩
  exact k _ x ⟨⟨i,rfl,hi⟩, (namespaceProps.nsLookup_after_nsOpen path env.v o i hv).symm.trans hl⟩

/- HOL4: ∀ps env path opened.
    perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env ∧ open_dec_env path env = SOME opened ⇒ perms_ok_env ps 𝕌(:(mlstring, mlstring) id) opened -/
theorem perms_ok_env_open_dec_env (ps : permission → Prop) (env : sem_env v) (path : List mlstring) (opened : sem_env v) :
    perms_ok_env ps UNIV env ∧ open_dec_env path env = some opened → perms_ok_env ps UNIV opened := by
  simp only [perms_ok_env_def]
  rintro ⟨h,ho⟩
  unfold open_dec_env at ho
  split at ho <;> try contradiction
  rename_i o hv
  split at ho <;> try contradiction
  cases ho
  rintro i x ⟨_,hl⟩
  exact h _ x ⟨True.intro, (namespaceProps.nsLookup_after_nsOpen path env.v o i hv).symm.trans hl⟩

/- HOL4: ∀v vs. v_to_list v = SOME vs ∧ perms_ok ps v ⇒ EVERY (perms_ok ps) vs -/
theorem perms_ok_v_to_list (ps : permission → Prop) (v : semanticPrimitives.v) (vs : List semanticPrimitives.v) :
    v_to_list v = some vs ∧ perms_ok ps v → EVERY (perms_ok ps) vs := by
  exact fun h => list_ok v vs h.1 h.2

/- HOL4: (∀n. n < LENGTH refs ∧ RefMention n ∈ ps ⇒ perms_ok_ref ps refs❲n❳) ∧ RefMention pointer ∈ ps ∧ store_lookup pointer refs = SOME (Varray values) ⇒
  EVERY (perms_ok ps) values -/
theorem perms_ok_array_lookup (refs : List (store_v v)) (ps : permission → Prop) (pointer : Nat) (values : List v) :
    (∀ (n : Nat), n < LENGTH refs ∧ IN (permission.RefMention n) ps → perms_ok_ref ps (EL n refs)) ∧
        IN (permission.RefMention pointer) ps ∧ store_lookup pointer refs = some (Varray values) →
      EVERY (perms_ok ps) values := by
  rintro ⟨h,hi,hl⟩
  exact store_ok h hi hl

end perms

namespace Aux.M16PartU
open HOL perms semanticPrimitives semanticPrimitivesProps ast_extras mlstring ffi
open ast (exp pat dec)
variable {ps : permission → Prop} {α : Type} {s s' : List (store_v v)} {t t' : ffi_state α}

abbrev Refs (ps : permission → Prop) (s : List (store_v v)) : Prop :=
  ∀ n, n < LENGTH s ∧ IN (.RefMention n) ps → perms_ok_ref ps (EL n s)

abbrev Events (ps : permission → Prop) (t u : ffi_state α) : Prop :=
  ∀ ch out y, MEM (IO_event (ExtCall ch) out y) u.io_events →
    MEM (IO_event (ExtCall ch) out y) t.io_events ∨ IN (.FFIWrite (explode ch)) ps

abbrev NoAlloc (ps : permission → Prop) := ¬IN .RefAlloc ps ∧ ¬IN .W8Alloc ps

theorem elt {β : Type} [Nonempty β] {xs : List β} {n : Nat} (hn : n < xs.length) :
    EL n xs = xs[n] := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [EL, HD] <;> contradiction
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons a xs => simpa [EL, TL] using ih (xs := xs) (by simpa using hn)

theorem el_ok {xs : List v} {n : Nat} (h : EVERY (perms_ok ps) xs) (hn : n < LENGTH xs) :
    perms_ok ps (EL n xs) := by
  rw [elt hn]
  exact (all_mem _ _).mp h _ (List.getElem_mem _)

theorem update_eq {β : Type} (x : β) (n : Nat) (xs : List β) : LUPDATE x n xs = xs.set n x := by
  induction n generalizing xs <;> cases xs <;> simp [LUPDATE, *]

theorem assign_ok {i : Nat} {a : store_v v} (hs : Refs ps s)
    (h : store_assign i a s = some s') (ha : perms_ok_ref ps a) :
    Refs ps s' ∧ LENGTH s' = LENGTH s := by
  unfold store_assign at h
  split at h <;> try contradiction
  cases h
  rw [update_eq]
  refine ⟨?_, List.length_set ..⟩
  rintro n ⟨hn,hp⟩
  have hlt : n < s.length := by simpa [LENGTH] using hn
  rw [elt hn, List.getElem_set]
  split
  · exact ha
  · rw [← elt hlt]
    exact hs _ ⟨hlt,hp⟩

theorem alloc_ok {a : store_v v} (hs : Refs ps s) (ha : perms_ok_ref ps a) : Refs ps (s ++ [a]) := by
  rintro n ⟨hn,hp⟩
  rw [elt hn]
  by_cases h : n < s.length
  · rw [List.getElem_append_left h, ← elt h]
    exact hs _ ⟨h,hp⟩
  · simp [LENGTH] at hn
    have he : n = s.length := by omega
    subst n
    simpa using ha

theorem vec_ok {xs : List v} (h : perms_ok ps (Vectorv xs)) : EVERY (perms_ok ps) xs := by
  cases h with
  | rule4 _ h => exact (all_mem _ _).mpr h

theorem loc_ok {b : Prop} {n : Nat} (h : perms_ok ps (Loc b n)) : IN (.RefMention n) ps := by
  cases h
  assumption

theorem bool_ok (ps : permission → Prop) (b : Prop) : perms_ok ps (Boolv b) := by
  unfold Boolv
  split <;> apply perms_ok.rule1 <;> simp

theorem typed {ty : ast.prim_type} {x : v} (h : check_type ty x) : perms_ok ps x := by
  rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [check_type] at h
  all_goals first
    | (rcases h with ⟨_,rfl⟩; exact .rule5 ..)
    | (rcases h with rfl|rfl <;> exact bool_ok ..)

theorem ex_ok {x : v} (h : x = div_exn_v ∨ x = chr_exn_v) : perms_ok ps x := by
  rcases h with rfl|rfl
  · exact perms_ok_div_exn_v _
  · exact perms_ok_chr_exn_v _

theorem index_exn_ok {a : ast.arith} {xs : List v} {x : v}
    (h : do_unsafe_index_arith s a xs = some (.inl x)) : perms_ok ps x := by
  unfold do_unsafe_index_arith at h
  repeat' first | contradiction | split at h
  all_goals cases h
  all_goals apply ex_ok; apply do_arith_INL; assumption

theorem index_result_ok {a : ast.arith} {xs : List v} {x : v}
    (h : do_unsafe_index_arith s a xs = some (.inr x)) : perms_ok ps x := by
  unfold do_unsafe_index_arith at h
  repeat' first | contradiction | split at h
  all_goals cases h
  all_goals exact .rule5 ..

theorem list_to_ok {xs : List v} (h : EVERY (perms_ok ps) xs) : perms_ok ps (list_to_v xs) := by
  induction xs with
  | nil => apply perms_ok.rule1; simp
  | cons a xs ih =>
    apply perms_ok.rule1
    simp [h.1, ih h.2]

theorem copy_ok {xs ys : List v} {off len : Int} {d : Option (List v × Int)}
    (h : copy_array (xs,off) len d = some ys) (hx : EVERY (perms_ok ps) xs)
    (hd : ∀ zs i, d = some (zs,i) → EVERY (perms_ok ps) zs) :
    EVERY (perms_ok ps) ys := by
  rw [copy_array] at h
  split at h <;> try contradiction
  rw [all_mem] at hx ⊢
  cases d with
  | none =>
    cases h
    exact fun _ hm => hx _ (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  | some q =>
    rcases q with ⟨zs,i⟩
    have hz := (all_mem _ _).mp (hd zs i rfl)
    simp only at h
    split at h <;> try contradiction
    cases h
    intro x hm
    simp only [List.mem_append] at hm
    rcases hm with (hm|hm)|hm
    · exact hz _ (List.mem_of_mem_take hm)
    · exact hx _ (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    · exact hz _ (List.mem_of_mem_drop hm)

theorem updated_ok {xs : List v} {x : v} {i : Nat} (h : EVERY (perms_ok ps) xs) (hx : perms_ok ps x) :
    EVERY (perms_ok ps) (LUPDATE x i xs) := by
  induction i generalizing xs <;> cases xs <;> simp_all [LUPDATE, EVERY]

theorem ffi_ok {name : mlstring} {conf bs bs' : List word8}
    (h : call_FFI t (.ExtCall name) conf bs = FFI_return t' bs')
    (hp : IN (.FFIWrite (explode name)) ps) : Events ps t t' := by
  unfold call_FFI at h
  repeat' first | contradiction | split at h
  all_goals
    cases h
    intro ch out y hm
    simp [MEM] at hm
    grind

def Val (ps : permission → Prop) : result v v → Prop
  | .Rval x | .Rerr (.Rraise x) => perms_ok ps x
  | .Rerr (.Rabort _) => True

def Good (ps : permission → Prop) (s : List (store_v v)) (t : ffi_state α) :
    Option ((List (store_v v) × ffi_state α) × result v v) → Prop
  | none => True
  | some ((s',t'),r) => Refs ps s' ∧ (NoAlloc ps → LENGTH s' = LENGTH s) ∧
      (¬IN .DoFFI ps → t' = t) ∧ Events ps t t' ∧ Val ps r

theorem same {r : result v v} (hs : Refs ps s) (hr : Val ps r) :
    Good ps s t (some ((s,t),r)) :=
  ⟨hs,fun _ => rfl,fun _ => rfl,fun _ _ _ h => .inl h,hr⟩

theorem unit_ok : perms_ok ps (Conv none []) := .rule1 _ _ _ (by simp)

theorem write_ok {i : Nat} {a : store_v v} (hs : Refs ps s)
    (h : store_assign i a s = some s') (ha : perms_ok_ref ps a) :
    Good ps s t (some ((s',t),.Rval (Conv none []))) :=
  ⟨(assign_ok hs h ha).1,fun _ => (assign_ok hs h ha).2,fun _ => rfl,fun _ _ _ m => .inl m,unit_ok⟩

theorem new_ok {a : store_v v} {b : Prop} (hs : Refs ps s) (ha : perms_ok_ref ps a)
    (hp : ¬NoAlloc ps) (hm : SUBSET (IMAGE permission.RefMention UNIV) ps) :
    Good ps s t (some (((store_alloc a s).1,t),.Rval (Loc b (store_alloc a s).2))) :=
  ⟨alloc_ok hs ha,fun h => (hp h).elim,fun _ => rfl,fun _ _ _ m => .inl m,
    perms_ok.rule6 _ _ _ (hm _ ⟨_,rfl,True.intro⟩)⟩

theorem repeat_ok {x : v} (n : Nat) (hx : perms_ok ps x) : EVERY (perms_ok ps) (REPLICATE n x) := by
  induction n <;> simp [REPLICATE, EVERY, *]

theorem both {xs ys : List v} (hx : EVERY (perms_ok ps) xs) (hy : EVERY (perms_ok ps) ys) :
    EVERY (perms_ok ps) (xs ++ ys) := by
  rw [all_mem] at hx hy ⊢
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

theorem app_ffi {i : Nat} {ws : List word8} {name : mlstring} {conf bs : List word8}
    (hs : Refs ps s) (h : store_assign i (W8array ws) s = some s')
    (hf : call_FFI t (.ExtCall name) conf bs = FFI_return t' ws)
    (hp : IN (.FFIWrite (explode name)) ps ∧ IN .DoFFI ps) :
    Good ps s t (some ((s',t'),.Rval (Conv none []))) :=
  ⟨(assign_ok hs h True.intro).1,fun _ => (assign_ok hs h True.intro).2,
    fun hn => (hn hp.2).elim,ffi_ok hf hp.1,unit_ok⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem primitive (o : ast.op) (xs : List v)
    (hv : EVERY (perms_ok ps) xs) (hs : Refs ps s)
    (hr : IN .RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps)
    (hw : IN .W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps)
    (ho : o = .Opref → IN .RefAlloc ps) (ha : o = .Aalloc → IN .RefAlloc ps)
    (he : o = .AallocEmpty → IN .RefAlloc ps) (hx : o = .AallocFixed → IN .RefAlloc ps)
    (hb : o = .Aw8alloc → IN .W8Alloc ps)
    (hf : ∀ n, o = .FFI n → IN (.FFIWrite (explode n)) ps ∧ IN .DoFFI ps)
    (ht : ∀ m, o = .ThunkOp (.AllocThunk m) → IN .RefAlloc ps) :
    Good ps s t (do_app (s,t) o xs) := by
  generalize happ : do_app (s,t) o xs = z
  rcases z with _|⟨u,r⟩
  · exact True.intro
  cases o
  case Arith =>
    obtain ⟨_,_,z,_,_,hd,h⟩ := (Aux.caseArith ..).mp happ
    cases z <;> cases h
    · exact same hs (ex_ok (do_arith_INL _ _ _ _ hd))
    · exact same hs (typed (do_arith_check_type _ _ _ _ hd))
  case UnsafeIndexArith =>
    obtain ⟨_,z,_,hd,h⟩ := (Aux.caseUnsafeIndexArith ..).mp happ
    cases z <;> cases h
    · exact same hs (index_exn_ok hd)
    · exact same hs (index_result_ok hd)
  case UnsafeIndexTest =>
    obtain ⟨_,_,_,_,rfl,rfl⟩ := (Aux.caseUnsafeIndexTest ..).mp happ
    exact same hs (bool_ok ..)
  case FromTo =>
    obtain ⟨_,_,_,_,_,_,h,hc⟩ := (Aux.caseFromTo ..).mp happ
    obtain ⟨z,_,hd,h⟩ := h.resolve_left (not_not_intro hc)
    cases z <;> cases h
    · exact same hs (ex_ok (do_conversion_INL _ _ _ _ hd))
    · exact same hs (typed (do_conversion_check_type _ _ _ _ hd))
  case Equality =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := (Aux.caseEquality ..).mp happ
    exact same hs (bool_ok ..)
  case PolyCompare =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := (Aux.casePolyCompare ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case Test =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩ := (Aux.caseTest ..).mp happ
    exact same hs (bool_ok ..)
  case Opassign =>
    obtain ⟨_,_,_,_,_,rfl,hl,rfl,rfl⟩ := (Aux.caseOpassign ..).mp happ
    exact write_ok hs hl hv.2.1
  case Opref =>
    obtain ⟨_,_,_,_,rfl,hl,rfl,rfl⟩ := (Aux.caseOpref ..).mp happ
    cases hl
    exact new_ok hs hv.1 (fun k => k.1 (ho rfl)) (hr (ho rfl))
  case Opderef =>
    obtain ⟨_,_,_,_,rfl,hl,rfl,rfl⟩ := (Aux.caseOpderef ..).mp happ
    exact same hs (store_ok hs (loc_ok hv.1) hl)
  case Aw8alloc =>
    obtain ⟨_,_,_,_,rfl,h,k⟩ := (Aux.caseAw8alloc ..).mp happ
    rcases h with h|⟨_,rfl,rfl⟩
    · obtain ⟨_,_,_,hl,rfl,rfl⟩ := k.resolve_left h
      cases hl
      exact new_ok hs True.intro (fun k => k.2 (hb rfl)) (hw (hb rfl))
    · exact same hs (perms_ok_sub_exn_v _)
  case Aw8sub =>
    obtain ⟨_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAw8sub ..).mp happ
    rcases h with h|⟨_,_,_,rfl,rfl⟩
    · obtain ⟨_,_,hl,h,k⟩ := k.resolve_left h
      rcases h with hn|⟨rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := k.resolve_left hn
        exact same hs (perms_ok.rule5 _ _)
      · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Aw8length =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := (Aux.caseAw8length ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case Aw8ScanEq =>
    obtain ⟨_,_,_,_,_,_,_,_,_,h,k⟩ := (Aux.caseAw8ScanEq ..).mp happ
    rcases k with ⟨a,b,c,d⟩|⟨rfl,rfl⟩
    · rcases h with h|⟨h,k⟩
      · rcases h with h|h|h|h <;> contradiction
      · rcases h with h|⟨rfl,rfl⟩
        · obtain ⟨rfl,rfl⟩ := k.resolve_left h
          exact same hs (perms_ok.rule5 _ _)
        · exact same hs (perms_ok.rule5 _ _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Aw8ScanNeq =>
    obtain ⟨_,_,_,_,_,_,_,_,_,h,k⟩ := (Aux.caseAw8ScanNeq ..).mp happ
    rcases k with ⟨a,b,c,d⟩|⟨rfl,rfl⟩
    · rcases h with h|⟨h,k⟩
      · rcases h with h|h|h|h <;> contradiction
      · rcases h with h|⟨rfl,rfl⟩
        · obtain ⟨rfl,rfl⟩ := k.resolve_left h
          exact same hs (perms_ok.rule5 _ _)
        · exact same hs (perms_ok.rule5 _ _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Aw8update =>
    obtain ⟨_,_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAw8update ..).mp happ
    rcases h with h|⟨_,_,_,rfl,rfl⟩
    · obtain ⟨_,_,hl,h,k⟩ := k.resolve_left h
      rcases h with hn|⟨rfl,rfl⟩
      · obtain ⟨_,hw',rfl,rfl⟩ := k.resolve_left hn
        exact write_ok hs hw' True.intro
      · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Aw8subBit =>
    obtain ⟨_,_,_,_,_,_,_,h,k⟩ := (Aux.caseAw8subBit ..).mp happ
    rcases k with ⟨a,b⟩|⟨rfl,rfl⟩
    · rcases h with h|⟨rfl,rfl⟩
      · rcases h with h|h <;> contradiction
      · exact same hs (bool_ok ..)
    · exact same hs (perms_ok_sub_exn_v _)
  case Aw8updateBit =>
    obtain ⟨_,_,_,_,_,_,_,h,k⟩ := (Aux.caseAw8updateBit ..).mp happ
    obtain ⟨_,_,_,_,_,h,k⟩ := k.resolve_left (by rintro ⟨h1,h2⟩; exact h.elim h1 h2)
    rcases k with ⟨a,b⟩|⟨rfl,rfl⟩
    · rcases h with h|⟨_,hw',rfl,rfl⟩
      · rcases h with h|h <;> contradiction
      · exact write_ok hs hw' True.intro
    · exact same hs (perms_ok_sub_exn_v _)
  case CopyStrStr =>
    obtain ⟨_,_,_,_,rfl,rfl,h⟩ := (Aux.caseCopyStrStr ..).mp happ
    rcases h with ⟨_,rfl⟩|⟨_,hc,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok.rule5 _ _)
  case CopyStrAw8 =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,hd,h⟩ := (Aux.caseCopyStrAw8 ..).mp happ
    rcases h with ⟨_,rfl,rfl⟩|⟨_,_,hc,hw',rfl,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · exact write_ok hs hw' True.intro
  case CopyAw8Str =>
    obtain ⟨_,_,_,_,_,_,rfl,hl,rfl,h⟩ := (Aux.caseCopyAw8Str ..).mp happ
    rcases h with ⟨_,rfl⟩|⟨_,hc,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok.rule5 _ _)
  case CopyAw8Aw8 =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,hl,hd,h⟩ := (Aux.caseCopyAw8Aw8 ..).mp happ
    rcases h with ⟨_,rfl,rfl⟩|⟨_,_,hc,hw',rfl,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · exact write_ok hs hw' True.intro
  case CopyVecVec =>
    obtain ⟨_,_,_,_,rfl,rfl,h⟩ := (Aux.caseCopyVecVec ..).mp happ
    rcases h with ⟨_,rfl⟩|⟨_,hc,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok.rule4 _ _ ((all_mem _ _).mp (copy_ok hc (vec_ok hv.1) (by simp))))
  case CopyVecArr =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,hd,h⟩ := (Aux.caseCopyVecArr ..).mp happ
    rcases h with ⟨_,rfl,rfl⟩|⟨_,_,hc,hw',rfl,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · refine write_ok hs hw' (copy_ok hc (vec_ok hv.1) ?_)
      rintro zs i hz
      cases hz
      exact store_ok hs (loc_ok hv.2.2.2.1) hd
  case CopyArrVec =>
    obtain ⟨_,_,_,_,_,_,rfl,hl,rfl,h⟩ := (Aux.caseCopyArrVec ..).mp happ
    rcases h with ⟨_,rfl⟩|⟨_,hc,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok.rule4 _ _ ((all_mem _ _).mp (copy_ok hc (store_ok hs (loc_ok hv.1) hl) (by simp))))
  case CopyArrArr =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,hl,hd,h⟩ := (Aux.caseCopyArrArr ..).mp happ
    rcases h with ⟨_,rfl,rfl⟩|⟨_,_,hc,hw',rfl,rfl⟩
    · exact same hs (perms_ok_sub_exn_v _)
    · refine write_ok hs hw' (copy_ok hc (store_ok hs (loc_ok hv.1) hl) ?_)
      rintro zs i hz
      cases hz
      exact store_ok hs (loc_ok hv.2.2.2.1) hd
  case XorAw8Str_unsafe =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hw',rfl,rfl⟩ := (Aux.caseXorAw8Str_unsafe ..).mp happ
    exact write_ok hs hw' True.intro
  case Implode =>
    obtain ⟨_,_,_,_,_,rfl,rfl⟩ := (Aux.caseImplode ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case Explode =>
    obtain ⟨_,_,_,rfl,rfl⟩ := (Aux.caseExplode ..).mp happ
    apply same hs
    apply list_to_ok
    simp only [all_mem, MAP, List.mem_map]
    rintro y ⟨c,_,rfl⟩
    exact .rule5 ..
  case Strsub =>
    obtain ⟨_,_,_,_,rfl,h,k⟩ := (Aux.caseStrsub ..).mp happ
    rcases h with h|⟨_,_,_,rfl,rfl⟩
    · obtain ⟨_,rfl,_,h,k⟩ := k.resolve_left h
      rcases h with hn|⟨rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := k.resolve_left hn
        exact same hs (perms_ok.rule5 _ _)
      · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Strlen =>
    obtain ⟨_,_,_,rfl,rfl⟩ := (Aux.caseStrlen ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case StrScanEq =>
    obtain ⟨_,_,_,_,_,_,_,h,k⟩ := (Aux.caseStrScanEq ..).mp happ
    rcases k with ⟨a,b,c,d⟩|⟨_,rfl,rfl⟩
    · rcases h with h|⟨_,rfl,rfl⟩
      · rcases h with h|h|h|h <;> contradiction
      · exact same hs (perms_ok.rule5 _ _)
    · exact same hs (perms_ok_sub_exn_v _)
  case StrScanNeq =>
    obtain ⟨_,_,_,_,_,_,_,h,k⟩ := (Aux.caseStrScanNeq ..).mp happ
    rcases k with ⟨a,b,c,d⟩|⟨_,rfl,rfl⟩
    · rcases h with h|⟨_,rfl,rfl⟩
      · rcases h with h|h|h|h <;> contradiction
      · exact same hs (perms_ok.rule5 _ _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Strcat =>
    obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := (Aux.caseStrcat ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case VfromList =>
    obtain ⟨_,_,_,rfl,hl,rfl,rfl⟩ := (Aux.caseVfromList ..).mp happ
    exact same hs (perms_ok.rule4 _ _ ((all_mem _ _).mp (list_ok _ _ hl hv.1)))
  case Vsub =>
    obtain ⟨_,_,_,_,rfl,h,k⟩ := (Aux.caseVsub ..).mp happ
    rcases h with h|⟨_,_,_,rfl,rfl⟩
    · obtain ⟨_,rfl,_,h,k⟩ := k.resolve_left h
      rcases h with hn|⟨rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := k.resolve_left hn
        exact same hs (el_ok (vec_ok hv.1) (Nat.lt_of_not_ge hn))
      · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Vlength =>
    obtain ⟨_,_,_,rfl,rfl⟩ := (Aux.caseVlength ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case Aalloc =>
    obtain ⟨_,_,_,_,rfl,h,k⟩ := (Aux.caseAalloc ..).mp happ
    rcases h with h|⟨_,rfl,rfl⟩
    · obtain ⟨_,_,_,hl,rfl,rfl⟩ := k.resolve_left h
      cases hl
      exact new_ok hs (repeat_ok _ hv.2.1) (fun k => k.1 (ha rfl)) (hr (ha rfl))
    · exact same hs (perms_ok_sub_exn_v _)
  case AallocEmpty =>
    obtain ⟨_,_,_,rfl,hl,rfl,rfl⟩ := (Aux.caseAallocEmpty ..).mp happ
    cases hl
    exact new_ok hs True.intro (fun k => k.1 (he rfl)) (hr (he rfl))
  case AallocFixed =>
    obtain ⟨_,_,_,hl,rfl,rfl⟩ := (Aux.caseAallocFixed ..).mp happ
    cases hl
    exact new_ok hs hv (fun k => k.1 (hx rfl)) (hr (hx rfl))
  case Asub =>
    obtain ⟨_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAsub ..).mp happ
    rcases h with h|⟨_,_,_,rfl,rfl⟩
    · obtain ⟨_,_,hl,h,k⟩ := k.resolve_left h
      rcases h with hn|⟨rfl,rfl⟩
      · obtain ⟨rfl,rfl⟩ := k.resolve_left hn
        exact same hs (el_ok (store_ok hs (loc_ok hv.1) hl) (Nat.lt_of_not_ge hn))
      · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Alength =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := (Aux.caseAlength ..).mp happ
    exact same hs (perms_ok.rule5 _ _)
  case Aupdate =>
    obtain ⟨_,_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAupdate ..).mp happ
    rcases h with h|⟨_,_,_,rfl,rfl⟩
    · obtain ⟨_,_,hl,h,k⟩ := k.resolve_left h
      rcases h with hn|⟨rfl,rfl⟩
      · obtain ⟨_,hw',rfl,rfl⟩ := k.resolve_left hn
        exact write_ok hs hw' (updated_ok (store_ok hs (loc_ok hv.1) hl) hv.2.2.1)
      · exact same hs (perms_ok_sub_exn_v _)
    · exact same hs (perms_ok_sub_exn_v _)
  case Strsub_unsafe =>
    obtain ⟨_,_,_,_,rfl,(h|⟨_,rfl,rfl⟩),h0,hn⟩ := (Aux.caseStrsub_unsafe ..).mp happ
    · exact (h.elim (fun f => f h0) (fun f => f hn)).elim
    · exact same hs (perms_ok.rule5 _ _)
  case Vsub_unsafe =>
    obtain ⟨_,_,_,_,rfl,(h|⟨_,rfl,rfl⟩),h0,hn⟩ := (Aux.caseVsub_unsafe ..).mp happ
    · exact (h.elim (fun f => f h0) (fun f => f hn)).elim
    · exact same hs (el_ok (vec_ok hv.1) hn)
  case Asub_unsafe =>
    obtain ⟨_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAsub_unsafe ..).mp happ
    obtain ⟨_,_,hl,hn,k⟩ := k.resolve_left h
    obtain ⟨rfl,rfl⟩ := k.resolve_left hn
    exact same hs (el_ok (store_ok hs (loc_ok hv.1) hl) (Nat.lt_of_not_ge hn))
  case Aupdate_unsafe =>
    obtain ⟨_,_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAupdate_unsafe ..).mp happ
    obtain ⟨_,_,hl,hn,k⟩ := k.resolve_left h
    obtain ⟨_,hw',rfl,rfl⟩ := k.resolve_left hn
    exact write_ok hs hw' (updated_ok (store_ok hs (loc_ok hv.1) hl) hv.2.2.1)
  case Aw8sub_unsafe =>
    obtain ⟨_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAw8sub_unsafe ..).mp happ
    obtain ⟨_,_,hl,hn,k⟩ := k.resolve_left h
    obtain ⟨rfl,rfl⟩ := k.resolve_left hn
    exact same hs (perms_ok.rule5 _ _)
  case Aw8update_unsafe =>
    obtain ⟨_,_,_,_,_,_,rfl,h,k⟩ := (Aux.caseAw8update_unsafe ..).mp happ
    obtain ⟨_,_,hl,hn,k⟩ := k.resolve_left h
    obtain ⟨_,hw',rfl,rfl⟩ := k.resolve_left hn
    exact write_ok hs hw' True.intro
  case Aw8subBit_unsafe =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := (Aux.caseAw8subBit_unsafe ..).mp happ
    exact same hs (bool_ok ..)
  case Aw8updateBit_unsafe =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw',rfl,rfl⟩ := (Aux.caseAw8updateBit_unsafe ..).mp happ
    exact write_ok hs hw' True.intro
  case ThunkOp =>
    obtain ⟨_,hn,h⟩ := (Aux.caseThunkOp ..).mp happ
    cases hn
    unfold semanticPrimitives.thunk_op at h
    split at h
    · split at h <;> try contradiction
      cases h
      exact new_ok hs hv.1 (fun k => k.1 (ht _ rfl)) (hr (ht _ rfl))
    · split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i hw'
      cases h
      exact write_ok hs hw' hv.2.1
    · contradiction
  case ListAppend =>
    obtain ⟨_,_,_,_,_,rfl,h1,h2,rfl,rfl⟩ := (Aux.caseListAppend ..).mp happ
    exact same hs (list_to_ok (both (list_ok _ _ h1 hv.1) (list_ok _ _ h2 hv.2.1)))
  case ConfigGC =>
    obtain ⟨_,_,_,_,rfl,rfl⟩ := (Aux.caseConfigGC ..).mp happ
    exact same hs unit_ok
  case FFI =>
    obtain ⟨_,_,_,_,_,hn,_,_,h⟩ := (Aux.caseFFI ..).mp happ
    cases hn
    split at h
    · rename_i hf'
      split at h <;> try contradiction
      rename_i hw'
      cases h
      exact app_ffi hs hw' hf' (hf _ rfl)
    · cases h
      exact same hs True.intro
  case Env_id =>
    obtain ⟨_,_,rfl,h⟩ := (Aux.caseEnv_id ..).mp happ
    rcases h with ⟨_,_,rfl,rfl,rfl⟩|⟨_,_,_,rfl,rfl,rfl⟩
    · exact same hs hv.1
    · apply same hs
      apply perms_ok.rule1
      simp [nat_to_v,perms_ok.rule5]
  all_goals change (none : Option _) = some (u,r) at happ <;> contradiction

open «namespace»

abbrev Names := «namespace».id mlstring mlstring → Prop

theorem lookup {env : sem_env v} {f : Names} {n} {x}
    (h : perms_ok_env ps f env) (hn : f n) (hl : nsLookup env.v n = some x) : perms_ok ps x := by
  cases h with
  | rule8 _ _ a => exact a n x ⟨hn,hl⟩

theorem restrict_env {env : sem_env v} {f : Names}
    (h : perms_ok_env ps UNIV env) : perms_ok_env ps f env :=
  .rule8 _ _ _ fun _ _ a => lookup h True.intro a.2

theorem bind_ok {env : sem_env v} {f : Names} {n : mlstring} {x}
    (h : perms_ok_env ps (DIFF f (INSERT (Short n) EMPTY)) env) (hx : perms_ok ps x) :
    perms_ok_env ps f {env with v := nsBind n x env.v} := by
  apply perms_ok_env.rule8
  rintro i y ⟨hi,hy⟩
  change nsLookup (nsBind n x env.v) i = some y at hy
  by_cases he : i = Short n
  · subst i
    rw [(namespaceProps.nsLookup_nsBind (δ := Unit) (ε := Unit) (ζ := Unit)).1] at hy
    cases hy
    exact hx
  · rw [(namespaceProps.nsLookup_nsBind (α := Unit) (β := Unit) (γ := Unit)).2 _ _ _ _ he] at hy
    exact lookup h ⟨hi, by simp [INSERT, EMPTY,he]⟩ hy

abbrev RecVars (f : List (mlstring × mlstring × exp)) : Names :=
  BIGUNION (LIST_TO_SET (MAP (fun (fn,vn,x) =>
    DIFF (freevars x) (INSERT (Short fn) (INSERT (Short vn) EMPTY))) f))

abbrev RecExp (ps : permission → Prop) (f : List (mlstring × mlstring × exp)) :=
  EVERY (perms_ok_exp ps) (MAP (Prod.snd ∘ Prod.snd) f)

theorem rec_ok {f : List (mlstring × mlstring × exp)} {env base : sem_env v} {vars : Names}
    (h : perms_ok_env ps (RecVars f) env) (hx : RecExp ps f)
    (hb : perms_ok_env ps (DIFF vars (LIST_TO_SET (MAP (Short ∘ Prod.fst) f))) base) :
    perms_ok_env ps vars {base with v := build_rec_env f env base.v} := by
  apply perms_ok_env.rule8
  rintro i y ⟨hi,hy⟩
  change nsLookup (build_rec_env f env base.v) i = some y at hy
  rw [nsLookup_build_rec_env] at hy
  cases i with
  | Long => exact lookup hb ⟨hi, by simp [LIST_TO_SET, MAP]⟩ hy
  | Short n =>
    simp only at hy
    split at hy
    · cases hy
      exact .rule3 _ _ _ _ h hx
    · rename_i hn
      exact lookup hb ⟨hi, by simpa [LIST_TO_SET,MAP,MEM] using hn⟩ hy

theorem opapp_ok {fv av : v} {env : sem_env v} {e : exp}
    (hf : perms_ok ps fv) (ha : perms_ok ps av) (h : do_opapp [fv,av] = some (env,e)) :
    perms_ok_exp ps e ∧ perms_ok_env ps (freevars e) env := by
  cases hf <;> simp only [do_opapp] at h <;> try contradiction
  · cases h
    exact ⟨by assumption, bind_ok (by assumption) ha⟩
  · rename_i base f name hv he
    split at h <;> try contradiction
    rename_i hd
    split at h <;> try contradiction
    rename_i arg body hb
    cases h
    have hm := (find_recfun_mem _ _ _ _ hd).mp hb
    refine ⟨(all_mem _ _).mp he _ (List.mem_map.mpr ⟨_,hm,rfl⟩), ?_⟩
    apply bind_ok (env := {base with v := build_rec_env f base base.v}) _ ha
    apply rec_ok hv he
    apply perms_ok_env.rule8
    rintro i x ⟨⟨⟨hi,harg⟩,hn⟩,hl⟩
    refine lookup hv ⟨_, List.mem_map.mpr ⟨_,hm,rfl⟩,hi,?_⟩ hl
    rintro (rfl|h')
    · exact hn (List.mem_map.mpr ⟨_,hm,rfl⟩)
    · exact harg h'

end Aux.M16PartU

namespace perms
open HOL Aux.M16PartU
open ast (Aalloc AallocEmpty AallocFixed AllocThunk Aw8alloc Eval FFI Opapp Opassign Opref ThunkOp UpdateThunk dec exp op pat pat_bindings thunk_mode)
open ast_extras (freevars)
open evaluate (evaluate evaluate_decs evaluate_match list_result)
open ffi (ExtCall IO_event ffi_state ffiname io_event)
open mlstring (explode mlstring)
open semanticPrimitives (abort do_app do_opapp error_result result sem_env source_eval_state state store_v v)

/- HOL4: do_app (refs,ffi) op vs = SOME ((refs1,ffi1),res) ∧ op ≠ Opapp ∧ op ≠ Eval ∧ EVERY (perms_ok ps) vs ∧
  (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
  (∀n. n < LENGTH refs ∧ RefMention n ∈ ps ⇒ perms_ok_ref ps refs❲n❳) ∧ (op = Opref ⇒ RefAlloc ∈ ps) ∧
  (op = Aalloc ⇒ RefAlloc ∈ ps) ∧ (op = AallocEmpty ⇒ RefAlloc ∈ ps) ∧ (op = AallocFixed ⇒ RefAlloc ∈ ps) ∧
  (op = Aw8alloc ⇒ W8Alloc ∈ ps) ∧ (op = Opassign ⇒ RefUpdate ∈ ps) ∧
  (∀chn. op = FFI chn ⇒ FFIWrite (explode chn) ∈ ps ∧ DoFFI ∈ ps) ∧ (∀m. op = ThunkOp (AllocThunk m) ⇒ RefAlloc ∈ ps) ∧
  (∀m. op = ThunkOp (UpdateThunk m) ⇒ RefUpdate ∈ ps) ∧ op ≠ Opapp ⇒
  (∀n. n < LENGTH refs1 ∧ RefMention n ∈ ps ⇒ perms_ok_ref ps refs1❲n❳) ∧
  (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH refs1 = LENGTH refs) ∧ (DoFFI ∉ ps ⇒ ffi1 = ffi) ∧
  (∀ch out y.
     MEM (IO_event (ExtCall ch) out y) ffi1.io_events ⇒
     MEM (IO_event (ExtCall ch) out y) ffi.io_events ∨ FFIWrite (explode ch) ∈ ps) ∧
  case list_result res of Rval vs => EVERY (perms_ok ps) vs | Rerr (Rraise v) => perms_ok ps v | Rerr (Rabort err) => T -/
theorem do_app_perms {α : Type} (refs : List (store_v v)) (ffi : ffi_state α) (op : ast.op) (vs : List v) (refs1 : List (store_v v)) (ffi1 : ffi_state α) (res : result v v) (ps : permission → Prop) :
    do_app (refs, ffi) op vs = some ((refs1, ffi1), res) ∧
        ¬op = Opapp ∧
          ¬op = Eval ∧
            EVERY (perms_ok ps) vs ∧
              (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                  (∀ (n : Nat), n < LENGTH refs ∧ IN (permission.RefMention n) ps → perms_ok_ref ps (EL n refs)) ∧
                    (op = Opref → IN permission.RefAlloc ps) ∧
                      (op = Aalloc → IN permission.RefAlloc ps) ∧
                        (op = AallocEmpty → IN permission.RefAlloc ps) ∧
                          (op = AallocFixed → IN permission.RefAlloc ps) ∧
                            (op = Aw8alloc → IN permission.W8Alloc ps) ∧
                              (op = Opassign → IN permission.RefUpdate ps) ∧
                                (∀ (chn : mlstring),
                                    op = FFI chn → IN (permission.FFIWrite (explode chn)) ps ∧ IN permission.DoFFI ps) ∧
                                  (∀ (m : thunk_mode), op = ThunkOp (AllocThunk m) → IN permission.RefAlloc ps) ∧
                                    (∀ (m : thunk_mode), op = ThunkOp (UpdateThunk m) → IN permission.RefUpdate ps) ∧
                                      ¬op = Opapp →
      (∀ (n : Nat), n < LENGTH refs1 ∧ IN (permission.RefMention n) ps → perms_ok_ref ps (EL n refs1)) ∧
        (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH refs1 = LENGTH refs) ∧
          (¬IN permission.DoFFI ps → ffi1 = ffi) ∧
            (∀ (ch : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                MEM (IO_event (ExtCall ch) out y) (ffi_state.io_events ffi1) →
                  MEM (IO_event (ExtCall ch) out y) (ffi_state.io_events ffi) ∨
                    IN (permission.FFIWrite (explode ch)) ps) ∧
              match list_result res with
              | .Rval vs => EVERY (perms_ok ps) vs
              | .Rerr v2 =>
                match v2 with
                | .Rraise v => perms_ok ps v
                | .Rabort _ => True := by
  rintro ⟨h,_,_,hv,hr,hw,hs,ho,ha,he,hx,hb,_,hf,ht,_,_⟩
  have k := primitive (s := refs) (t := ffi) op vs hv hs hr hw ho ha he hx hb hf ht
  rw [h] at k
  rw [Good] at k
  refine ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,?_⟩
  have kr := k.2.2.2.2
  cases res with
  | Rval => exact ⟨kr,True.intro⟩
  | Rerr err => cases err <;> exact kr

/- HOL4: perms_ok ps fv ∧ perms_ok ps av ∧ do_opapp [fv; av] = SOME (env,exp) ⇒
  perms_ok_exp ps exp ∧ perms_ok_env ps (freevars exp) env -/
theorem perms_ok_do_opapp (ps : permission → Prop) (fv : v) (av : v) (env : sem_env v) (exp : ast.exp) :
    perms_ok ps fv ∧ perms_ok ps av ∧ do_opapp [fv, av] = some (env, exp) →
      perms_ok_exp ps exp ∧ perms_ok_env ps (freevars exp) env := by
  exact fun ⟨hf,ha,h⟩ => opapp_ok hf ha h

end perms

namespace Aux.M16PartU
open HOL perms semanticPrimitives semanticPrimitivesProps ast_extras mlstring ffi
open ast (exp pat dec)
variable {ps : permission → Prop} {α : Type} {s s' : List (store_v v)} {t t' : ffi_state α}
open «namespace»
open evaluate
abbrev Permit (ps : permission → Prop) :=
  (IN .RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
  (IN .W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps)

abbrev Flow (ps : permission → Prop) (s t : state α) :=
  (NoAlloc ps → LENGTH t.refs = LENGTH s.refs) ∧
  (¬IN .DoFFI ps → t.ffi = s.ffi) ∧ perms_ok_state ps t ∧ Events ps s.ffi t.ffi

abbrev Move (ps : permission → Prop) (s t : state α) :=
  Flow ps s t ∧ t.next_type_stamp = s.next_type_stamp ∧ t.eval_state = s.eval_state

def Return (ps : permission → Prop) {β : Type} (P : β → Prop) : result β v → Prop
  | .Rval x => P x
  | .Rerr (.Rraise x) => perms_ok ps x
  | .Rerr (.Rabort _) => True

abbrev Out (ps : permission → Prop) (s : state α) (q : state α × result (List v) v) :=
  Move ps s q.1 ∧ Return ps (EVERY (perms_ok ps)) q.2

abbrev DecOut (ps : permission → Prop) (s : state α) (q : state α × result (sem_env v) v) :=
  Flow ps s q.1 ∧ Return ps (perms_ok_env ps UNIV) q.2

variable {a b c : state α}

theorem start (hs : perms_ok_state ps a) : Move ps a a :=
  ⟨⟨fun _ => rfl, fun _ => rfl, hs, fun _ _ _ h => .inl h⟩,rfl,rfl⟩

theorem flow_trans (h : Flow ps a b) (k : Flow ps b c) : Flow ps a c :=
  ⟨fun hn => (k.1 hn).trans (h.1 hn), fun hn => (k.2.1 hn).trans (h.2.1 hn), k.2.2.1,
    fun x y z hm => (k.2.2.2 x y z hm).elim (h.2.2.2 x y z) Or.inr⟩

theorem move_trans (h : Move ps a b) (k : Move ps b c) : Move ps a c :=
  ⟨flow_trans h.1 k.1,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩

theorem chain {q} (h : Move ps a b) (k : Out ps b q) : Out ps a q :=
  ⟨move_trans h k.1,k.2⟩

theorem next_step {q} (h : Move ps a b) (k : Out ps (dec_clock b) q) : Out ps a q :=
  chain h k

theorem backwards {β : Type} {P : β → Prop} {l : List β} (h : EVERY P l) : EVERY P (REVERSE l) := by
  simpa [all_mem, REVERSE] using h

theorem first_ok {env : sem_env v} {e : exp} {xs : List v}
    (h : evaluate a env [e] = (b,Rval xs)) (hx : EVERY (perms_ok ps) xs) : perms_ok ps (HD xs) := by
  have hl := evaluateProps.evaluate_length.1 _ _ _ _ _ h
  cases xs with
  | nil => contradiction
  | cons => exact hx.1

theorem thunk_ok {xs : List v} {m : ast.thunk_mode} {x : v}
    (hs : Refs ps s) (hx : EVERY (perms_ok ps) xs) (hd : dest_thunk xs s = IsThunk m x) :
    perms_ok ps x := by
  unfold dest_thunk at hd
  split at hd <;> try contradiction
  have hl := loc_ok hx.1
  split at hd <;> try contradiction
  all_goals
    rename_i y hy
    split at hd <;> try contradiction
    cases hd
    exact store_ok hs hl hy

theorem force_ok {xs ys : List v} (hs : Refs ps s) (hy : EVERY (perms_ok ps) ys)
    (h : update_thunk xs s ys = some s') : Refs ps s' ∧ LENGTH s' = LENGTH s := by
  unfold update_thunk at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact assign_ok hs h hy.1

theorem conv_ok {ec : env_ctor} {cn} {xs : List v} {x}
    (hx : EVERY (perms_ok ps) xs) (h : build_conv ec cn xs = some x) : perms_ok ps x := by
  unfold build_conv at h
  repeat' first | contradiction | split at h
  all_goals cases h
  all_goals exact .rule1 _ _ _ ((all_mem _ _).mp hx)

theorem alook {xs : List (mlstring × v)} {n : mlstring} {y : v}
    (h : bindings_ok ps xs) (hl : ALOOKUP xs n = some y) : perms_ok ps y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    rw [ALOOKUP] at hl
    split at hl
    · cases hl; exact h.1
    · exact ih h.2 hl

theorem no_key {xs : List (mlstring × v)} {n : mlstring} (hl : ALOOKUP xs n = none) :
    n ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    rw [ALOOKUP] at hl
    split at hl <;> try contradiction
    simp only [List.map_cons, List.mem_cons]
    grind

theorem match_env {env : sem_env v} {x : v} {p : pat} {xs} {vars : Names}
    (hs : Refs ps s) (hx : perms_ok ps x) (hm : pmatch env.c s p x [] = Match xs)
    (he : perms_ok_env ps (DIFF vars (LIST_TO_SET (MAP Short (ast.pat_bindings p)))) env) :
    perms_ok_env ps vars {env with v := nsAppend (alist_to_ns xs) env.v} := by
  have hw := match_ok _ _ _ _ hs hm hx True.intro
  obtain ⟨ys,hy,hb⟩ := Aux.pmatch_ext _ _ _ _ _ _ hm
  simp only [List.append_nil] at hy
  subst ys
  apply perms_ok_env.rule8
  rintro n y ⟨hn,hl⟩
  rw [show ({env with v := nsAppend (alist_to_ns xs) env.v} : sem_env v).v = _ from rfl,
    namespaceProps.nsLookup_nsAppend_some] at hl
  rcases hl with h|⟨h,k,_⟩
  · obtain ⟨_,_,h⟩ := (namespaceProps.nsLookup_alist_to_ns_some ..).mp h
    exact alook hw h
  · refine lookup he ⟨hn,?_⟩ k
    rw [← hb]
    intro hm'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm'
    exact no_key ((namespaceProps.nsLookup_alist_to_ns_none ..).mp h z rfl) hz

abbrev Ready (ps : permission → Prop) (env : sem_env v) (xs : List exp) :=
  EVERY (perms_ok_exp ps) xs ∧ EVERY (fun x => perms_ok_env ps (freevars x) env) xs

abbrev Arm (ps : permission → Prop) (env : sem_env v) (pes : List (pat × exp)) :=
  EVERY (perms_ok_exp ps) (MAP Prod.snd pes) ∧
  EVERY (fun (p,x) => perms_ok_env ps
    (DIFF (freevars x) (LIST_TO_SET (MAP Short (ast.pat_bindings p)))) env) pes

abbrev Run (ps : permission → Prop) (s : state α) (env : sem_env v) (xs : List exp) :=
  Ready ps env xs → perms_ok_state ps s → Out ps s (evaluate s env xs)

abbrev RunMatch (ps : permission → Prop) (s : state α) (env : sem_env v) (x : v)
    (pes : List (pat × exp)) (er : v) :=
  Arm ps env pes → perms_ok_state ps s → perms_ok ps x → perms_ok ps er →
    Out ps s (evaluate_match s env x pes er)

theorem single {env : sem_env v} {e : exp} (h : perms_ok_exp ps e) (k : perms_ok_env ps (freevars e) env) :
    Ready ps env [e] := ⟨⟨h,True.intro⟩,k,True.intro⟩

theorem apply_closure {xs : List v} {env : sem_env v} {e : exp}
    (hv : EVERY (perms_ok ps) xs) (h : do_opapp xs = some (env,e)) : Ready ps env [e] := by
  unfold do_opapp at h
  split at h <;> try contradiction
  · have k := perms_ok_do_opapp _ _ _ _ _ ⟨hv.1,hv.2.1,by simpa [do_opapp] using h⟩
    exact single k.1 k.2
  · have k := perms_ok_do_opapp _ _ _ _ _ ⟨hv.1,hv.2.1,by simpa [do_opapp] using h⟩
    exact single k.1 k.2

theorem app_run (hp : Permit ps) (st : state α) (env : sem_env v) (o : ast.op) (es : List exp)
    (ih : (∀ st' vs env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o = ast.Opapp ∧
            do_opapp (REVERSE vs) = some (env', e) ∧ st'.clock ≠ 0 →
          Run ps (dec_clock st') env' [e]) ∧
       (∀ st' vs x env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o ≠ ast.Opapp ∧ o = ast.ThunkOp ast.ForceThunk ∧
            dest_thunk (REVERSE vs) st'.refs = IsThunk ast.NotEvaluated x ∧
            do_opapp [x, Conv none []] = some (env', e) ∧ st'.clock ≠ 0 →
          Run ps (dec_clock st') env' [e]) ∧ Run ps st env (REVERSE es)) :
    Run ps st env [.App o es] := by
  rintro ⟨⟨hx,_⟩,he,_⟩ hs
  rw [freevars, ← EVERY_perms_ok_env_BIGUNION] at he
  unfold perms_ok_exp at hx
  rw [every_exp] at hx
  obtain ⟨⟨hne,ho,ha,hem,hf,hw,hass,hffi,hta,htu⟩,hx⟩ := hx
  have k := ih.2.2 ⟨backwards hx, backwards he⟩ hs
  rw [evaluate, Aux.fix_clock_eval]
  split
  · rename_i st' vs h
    rw [h] at k
    have hm : Move ps st st' := k.1
    have hr := hm.1.2.2.1
    have hv : EVERY (perms_ok ps) (REVERSE vs) := backwards (l := vs) k.2
    split
    · rename_i hop
      split
      · rename_i env' e hd
        split
        · exact ⟨hm,True.intro⟩
        · exact next_step hm (ih.1 _ _ _ _ ⟨h,hop,hd,by assumption⟩ (apply_closure hv hd) hr)
      · exact ⟨hm,True.intro⟩
    · rename_i hop
      split
      · rename_i ht
        split
        · exact ⟨hm,True.intro⟩
        · exact ⟨hm,True.intro⟩
        · exact ⟨hm,thunk_ok hr hv (by assumption),True.intro⟩
        · rename_i x hd
          split
          · rename_i env' e hdo
            split
            · exact ⟨hm,True.intro⟩
            · have hv' : EVERY (perms_ok ps) [x,Conv none []] :=
                ⟨thunk_ok hr hv hd,unit_ok,True.intro⟩
              have ke := next_step hm (ih.2.1 _ _ _ _ _ ⟨h,hop,ht,hd,hdo,by assumption⟩
                (apply_closure hv' hdo) hr)
              split
              · rename_i st2 vs2 h2
                rw [h2] at ke
                split
                · exact ⟨ke.1,True.intro⟩
                · rename_i refs hu
                  have hh := force_ok ke.1.1.2.2.1 (ys := vs2) ke.2 hu
                  exact ⟨⟨⟨fun hn => hh.2.trans (ke.1.1.1 hn),ke.1.1.2.1,hh.1,
                    ke.1.1.2.2.2⟩,ke.1.2⟩,ke.2⟩
              · rename_i he
                rw [he] at ke
                exact ke
          · exact ⟨hm,True.intro⟩
      · split
        · split
          · split
            · exact ⟨hm,True.intro⟩
            · exact ⟨hm,bool_ok ..,True.intro⟩
          · exact ⟨hm,True.intro⟩
        · split
          · exact ⟨hm,True.intro⟩
          · rename_i refs f r hd
            have hh := do_app_perms _ _ _ _ _ _ _ ps
              ⟨hd,hop,hne,hv,hp.1,hp.2,hr,ho,ha,hem,hf,hw,hass,hffi,hta,htu,hop⟩
            refine chain hm (b := st') ?_
            refine ⟨⟨⟨hh.2.1,hh.2.2.1,hh.1,hh.2.2.2.1⟩,rfl,rfl⟩,?_⟩
            have hh := hh.2.2.2.2
            cases r with
            | Rval => exact hh
            | Rerr err => cases err <;> exact hh
  · exact k

set_option maxHeartbeats 1500000 in
theorem eval_run (hp : Permit ps) :
    (∀ (st : state α) env xs, Run ps st env xs) ∧
    (∀ (st : state α) env x pes er, RunMatch ps st env x pes er) := by
  apply evaluate_ind (Run ps) (RunMatch ps)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,app_run hp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro st env _ hs
    rw [evaluate]
    exact ⟨start hs,True.intro⟩
  · rintro st env e e' es ⟨it,ih⟩ ⟨⟨he,hx⟩,hn,hy⟩ hs
    have k := ih (single he hn) hs
    rw [evaluate, Aux.fix_clock_eval]
    split
    · rename_i st' xs h
      rw [h] at k
      have kt := chain k.1 (it _ _ h ⟨hx,hy⟩ k.1.1.2.2.1)
      split
      · rename_i h'
        rw [h'] at kt
        exact ⟨kt.1,first_ok h k.2,kt.2⟩
      · rename_i h'
        rw [h'] at kt
        exact kt
    · rename_i h
      rw [h] at k
      exact k
  · intro st env l _ hs
    rw [evaluate]
    exact ⟨start hs,perms_ok.rule5 ..,True.intro⟩
  · rintro st env e ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp, every_exp, true_and] at he
    rw [freevars] at hn
    have k := ih (single he hn) hs
    rw [evaluate]
    split
    · rename_i h
      rw [h] at k
      exact ⟨k.1,first_ok h k.2⟩
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env e pes ⟨im,ih⟩ ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars,perms_ok_env_UNION,← EVERY_perms_ok_env_BIGUNION] at hn
    have k := ih (single he.1 hn.1) hs
    rw [evaluate,Aux.fix_clock_eval]
    split
    · rename_i h
      rw [h] at k
      exact k
    · rename_i h
      rw [h] at k
      split
      · exact chain k.1 (im _ _ ⟨h,by assumption⟩ ⟨he.2,hn.2⟩ k.1.1.2.2.1 k.2 k.2)
      · exact ⟨k.1,True.intro⟩
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env cn es ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars,← EVERY_perms_ok_env_BIGUNION] at hn
    rw [evaluate]
    split
    · have k := ih (by assumption) ⟨backwards he,backwards hn⟩ hs
      split
      · rename_i st' xs h
        rw [h] at k
        split
        · exact ⟨k.1,True.intro⟩
        · rename_i hd
          exact ⟨k.1,conv_ok (backwards (l := xs) (P := perms_ok ps) k.2) hd,True.intro⟩
      · rename_i h
        rw [h] at k
        exact k
    · exact ⟨start hs,True.intro⟩
  · rintro st env n ⟨_,hn,_⟩ hs
    rw [freevars] at hn
    rw [evaluate]
    split
    · exact ⟨start hs,True.intro⟩
    · rename_i h
      exact ⟨start hs,lookup hn (.inl rfl) h,True.intro⟩
  · rintro st env n e ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars] at hn
    rw [evaluate]
    exact ⟨start hs,perms_ok.rule2 _ _ _ _ hn he,True.intro⟩
  · rintro st env l x y ⟨it,ih⟩ ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars,perms_ok_env_UNION] at hn
    have k := ih (single he.1 hn.1) hs
    rw [evaluate,Aux.fix_clock_eval]
    split
    · rename_i h
      rw [h] at k
      split
      · exact ⟨k.1,True.intro⟩
      · rename_i hd
        have i := it _ _ _ ⟨h,hd⟩
        unfold do_log at hd
        split at hd
        · cases hd
          exact chain k.1 (i (single he.2 hn.2) k.1.1.2.2.1)
        · split at hd <;> cases hd
      · rename_i hd
        unfold do_log at hd
        split at hd
        · cases hd
        split at hd <;> try contradiction
        cases hd
        exact ⟨k.1,first_ok h k.2,True.intro⟩
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env x y z ⟨it,ih⟩ ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars,perms_ok_env_UNION,perms_ok_env_UNION] at hn
    have k := ih (single he.1 hn.1.1) hs
    rw [evaluate,Aux.fix_clock_eval]
    split
    · rename_i h
      rw [h] at k
      split
      · exact ⟨k.1,True.intro⟩
      · rename_i hd
        have i := it _ _ _ ⟨h,hd⟩
        unfold do_if at hd
        split at hd
        · cases hd
          exact chain k.1 (i (single he.2.1 hn.1.2) k.1.1.2.2.1)
        · split at hd <;> try contradiction
          cases hd
          exact chain k.1 (i (single he.2.2 hn.2) k.1.1.2.2.1)
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env e pes ⟨im,ih⟩ ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars,perms_ok_env_UNION,← EVERY_perms_ok_env_BIGUNION] at hn
    have k := ih (single he.1 hn.1) hs
    rw [evaluate,Aux.fix_clock_eval]
    split
    · rename_i h
      rw [h] at k
      split
      · exact chain k.1 (im _ _ ⟨h,by assumption⟩ ⟨he.2,hn.2⟩ k.1.1.2.2.1
          (first_ok h k.2) (perms_ok_bind_exn_v _))
      · exact ⟨k.1,True.intro⟩
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env opt x y ⟨it,ih⟩ ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars.eq_def] at hn
    simp only [perms_ok_env_UNION] at hn
    have k := ih (single he.1 hn.1) hs
    rw [evaluate,Aux.fix_clock_eval]
    split
    · rename_i h
      rw [h] at k
      refine chain k.1 (it _ _ h (single he.2 ?_) k.1.1.2.2.1)
      cases opt with
      | none =>
        apply perms_ok_env.rule8
        rintro i v ⟨hi,hv⟩
        exact lookup hn.2 ⟨hi,fun h => h⟩ hv
      | some n => exact bind_ok hn.2 (first_ok h k.2)
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env f e ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars,perms_ok_env_UNION] at hn
    rw [evaluate]
    split
    · exact ih (by assumption) (single he.1 (rec_ok hn.1 he.2 hn.2)) hs
    · exact ⟨start hs,True.intro⟩
  · rintro st env e t ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars] at hn
    rw [evaluate]
    exact ih (single he hn) hs
  · rintro st env e l ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars] at hn
    rw [evaluate]
    exact ih (single he hn) hs
  · rintro st env path e ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars] at hn
    rw [evaluate]
    split
    · exact ⟨start hs,True.intro⟩
    · rename_i opened h
      exact ih _ h (single he (perms_ok_env_lexical_open _ _ _ _ _ ⟨hn,h⟩)) hs
  · rintro st env e sa ih ⟨⟨he,_⟩,hn,_⟩ hs
    simp only [perms_ok_exp,every_exp,true_and] at he
    rw [freevars] at hn
    have k := ih (single he hn) hs
    rw [evaluate]
    split
    · rename_i h
      rw [h] at k
      split
      · exact k
      · exact ⟨k.1,True.intro⟩
    · rename_i h
      rw [h] at k
      exact k
  · intro st env x er _ hs _ hr
    rw [evaluate_match]
    exact ⟨start hs,hr⟩
  · rintro st env x p e pes er ⟨im,it⟩ ⟨⟨he,hes⟩,hn,hns⟩ hs hx hr
    rw [evaluate_match]
    split
    · rename_i hd
      split
      · exact it ⟨hd,by assumption⟩ ⟨hes,hns⟩ hs hx hr
      · exact ⟨start hs,True.intro⟩
      · rename_i ys hm
        exact im _ ⟨hd,hm⟩ (single he (match_env hs hx hm hn)) hs
    · exact ⟨start hs,True.intro⟩

theorem empty_env {f : Names} {ec : env_ctor} :
    perms_ok_env ps f {v := nsEmpty, c := ec} := by
  simp [perms_ok_env_def, namespaceProps.nsLookup_nsEmpty]

theorem lift_ok {env : sem_env v} {mn : mlstring} {ec : env_ctor}
    (h : perms_ok_env ps UNIV env) :
    perms_ok_env ps UNIV {v := nsLift mn env.v, c := ec} := by
  apply perms_ok_env.rule8
  rintro i y ⟨_,hy⟩
  simp only [namespaceProps.nsLookup_nsLift] at hy
  split at hy <;> try contradiction
  split at hy <;> try contradiction
  exact lookup h True.intro hy

theorem capture_ok {env : sem_env v} {n : mlstring} {es es' : Option source_eval_state} {y : v}
    (h : perms_ok_env ps UNIV env) (hd : declare_env es env = some (y,es')) :
    perms_ok_env ps UNIV {v := nsSing n y, c := nsEmpty} := by
  apply perms_ok_env.rule8
  rintro i z ⟨_,hz⟩
  simp only [namespaceProps.nsLookup_nsSing] at hz
  split at hz <;> try contradiction
  cases hz
  unfold declare_env at hd
  split at hd <;> try contradiction
  cases hd
  exact .rule7 _ _ _ h

abbrev RunDec (ps : permission → Prop) (st : state α) (env : sem_env v) (ds : List dec) :=
  EVERY (perms_ok_dec ps) ds → perms_ok_state ps st → perms_ok_env ps UNIV env →
    DecOut ps st (evaluate_decs st env ds)

set_option maxHeartbeats 1000000 in
theorem dec_run (hp : Permit ps) : ∀ (st : state α) env ds, RunDec ps st env ds := by
  apply evaluate_decs_ind (RunDec ps)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro st env _ hs _
    rw [evaluate_decs]
    exact ⟨(start hs).1,empty_env⟩
  · rintro st env d d' ds ⟨it,ih⟩ ⟨hd,ht⟩ hs he
    have k := ih ⟨hd,True.intro⟩ hs he
    rw [evaluate_decs,Aux.fix_clock_eval_decs]
    split
    · rename_i st1 env1 h
      rw [h] at k
      have kt := it _ _ h ht k.1.2.2.1 (perms_ok_env_extend_dec_env _ _ _ _ ⟨k.2,he⟩)
      generalize evaluate_decs st1 (extend_dec_env env1 env) (d' :: ds) = q at kt ⊢
      rcases q with ⟨st2,env2|err⟩
      · exact ⟨flow_trans k.1 kt.1,perms_ok_env_extend_dec_env _ _ env2 env1 ⟨kt.2,k.2⟩⟩
      · exact ⟨flow_trans k.1 kt.1,kt.2⟩
    · rename_i h
      rw [h] at k
      exact k
  · rintro st env l p e ⟨hd,_⟩ hs he
    simp only [perms_ok_dec,every_dec] at hd
    have k := (eval_run hp).1 st env [e] (single hd (restrict_env he)) hs
    rw [evaluate_decs]
    split
    · split
      · rename_i st' xs h
        rw [h] at k
        refine ⟨k.1.1,?_⟩
        simp only
        split
        · exact perms_ok_bind_exn_v _
        · exact True.intro
        · rename_i ys hm
          have hw := match_ok _ _ _ _ k.1.1.2.2.1 hm (first_ok h k.2) True.intro
          apply perms_ok_env.rule8
          rintro i y ⟨_,hl⟩
          obtain ⟨_,_,hk⟩ := (namespaceProps.nsLookup_alist_to_ns_some ..).mp hl
          exact alook hw hk
      · rename_i err h
        rw [h] at k
        cases err <;> exact ⟨k.1.1,k.2⟩
    · exact ⟨(start hs).1,True.intro⟩
  · rintro st env l f ⟨hd,_⟩ hs he
    simp only [perms_ok_dec,every_dec] at hd
    rw [evaluate_decs]
    split
    · exact ⟨(start hs).1,rec_ok (f := f) (base := {v := nsEmpty,c := nsEmpty})
        (restrict_env he) hd empty_env⟩
    · exact ⟨(start hs).1,True.intro⟩
  · intro st env l tds _ hs _
    rw [evaluate_decs]
    split
    · exact ⟨(start hs).1,empty_env⟩
    · exact ⟨(start hs).1,True.intro⟩
  · intro st env l ns n t _ hs _
    rw [evaluate_decs]
    exact ⟨(start hs).1,empty_env⟩
  · intro st env n _ hs he
    rw [evaluate_decs]
    split
    · exact ⟨(start hs).1,True.intro⟩
    · rename_i h
      exact ⟨(start hs).1,capture_ok he h⟩
  · intro st env l cn ts _ hs _
    rw [evaluate_decs]
    exact ⟨(start hs).1,empty_env⟩
  · intro st env l path _ hs he
    rw [evaluate_decs]
    split
    · exact ⟨(start hs).1,True.intro⟩
    · rename_i h
      exact ⟨(start hs).1,perms_ok_env_open_dec_env _ _ _ _ ⟨he,h⟩⟩
  · rintro st env mn ds ih ⟨hd,_⟩ hs he
    simp only [perms_ok_dec,every_dec,true_and] at hd
    have k := ih hd hs he
    rw [evaluate_decs]
    generalize evaluate_decs st env ds = q at k ⊢
    rcases q with ⟨st',env'|err⟩
    · exact ⟨k.1,lift_ok (env := env') k.2⟩
    · exact k
  · rintro st env lds ds ⟨it,ih⟩ ⟨hd,_⟩ hs he
    simp only [perms_ok_dec,every_dec,true_and] at hd
    have k := ih hd.1 hs he
    rw [evaluate_decs,Aux.fix_clock_eval_decs]
    split
    · rename_i h
      rw [h] at k
      have kt := it _ _ h hd.2 k.1.2.2.1 (perms_ok_env_extend_dec_env _ _ _ _ ⟨k.2,he⟩)
      exact ⟨flow_trans k.1 kt.1,kt.2⟩
    · rename_i h
      rw [h] at k
      exact k

end Aux.M16PartU

namespace perms
open HOL Aux.M16PartU
open ast (Aalloc AallocEmpty AallocFixed AllocThunk Aw8alloc Eval FFI Opapp Opassign Opref ThunkOp UpdateThunk dec exp op pat pat_bindings thunk_mode)
open ast_extras (freevars)
open evaluate (evaluate evaluate_decs evaluate_match list_result)
open ffi (ExtCall IO_event ffi_state ffiname io_event)
open mlstring (explode mlstring)
open semanticPrimitives (abort do_app do_opapp error_result result sem_env source_eval_state state store_v v)

/- HOL4: (∀s env xs s' res.
     EVERY (perms_ok_exp ps) xs ∧ EVERY (λx. perms_ok_env ps (freevars x) env) xs ∧ perms_ok_state ps s ∧
     (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
     evaluate s env xs = (s',res) ⇒
     (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH s'.refs = LENGTH s.refs) ∧ s'.next_type_stamp = s.next_type_stamp ∧
     s'.eval_state = s.eval_state ∧ (DoFFI ∉ ps ⇒ s'.ffi = s.ffi) ∧ perms_ok_state ps s' ∧
     (∀ffi out y.
        MEM (IO_event (ExtCall ffi) out y) s'.ffi.io_events ⇒
        MEM (IO_event (ExtCall ffi) out y) s.ffi.io_events ∨ FFIWrite (explode ffi) ∈ ps) ∧
     case res of Rval vs => EVERY (perms_ok ps) vs | Rerr (Rraise v) => perms_ok ps v | Rerr (Rabort v8) => T) ∧
  (∀s env v pes errv s' res.
     EVERY (perms_ok_exp ps) (MAP SND pes) ∧
     EVERY (λ(p,x). perms_ok_env ps (freevars x DIFF set (MAP Short (pat_bindings p))) env) pes ∧ perms_ok_state ps s ∧
     perms_ok ps v ∧ perms_ok ps errv ∧ (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
     (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ evaluate_match s env v pes errv = (s',res) ⇒
     (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH s'.refs = LENGTH s.refs) ∧ s'.next_type_stamp = s.next_type_stamp ∧
     s'.eval_state = s.eval_state ∧ (DoFFI ∉ ps ⇒ s'.ffi = s.ffi) ∧ perms_ok_state ps s' ∧
     (∀ffi out y.
        MEM (IO_event (ExtCall ffi) out y) s'.ffi.io_events ⇒
        MEM (IO_event (ExtCall ffi) out y) s.ffi.io_events ∨ FFIWrite (explode ffi) ∈ ps) ∧
     case res of Rval vs => EVERY (perms_ok ps) vs | Rerr (Rraise v) => perms_ok ps v | Rerr (Rabort v8) => T) ∧
  ∀s env ds s' res.
    EVERY (perms_ok_dec ps) ds ∧ perms_ok_state ps s ∧ perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env ∧
    (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
    evaluate_decs s env ds = (s',res) ⇒
    (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH s'.refs = LENGTH s.refs) ∧ (DoFFI ∉ ps ⇒ s'.ffi = s.ffi) ∧
    perms_ok_state ps s' ∧
    (∀ffi out y.
       MEM (IO_event (ExtCall ffi) out y) s'.ffi.io_events ⇒
       MEM (IO_event (ExtCall ffi) out y) s.ffi.io_events ∨ FFIWrite (explode ffi) ∈ ps) ∧
    case res of
      Rval env1 => perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env1
    | Rerr (Rraise v) => perms_ok ps v
    | Rerr (Rabort v8) => T -/
theorem evaluate_perms_ok {ffiT : Type} (ps : permission → Prop) :
    (∀ (s : state ffiT) (env : sem_env v) (xs : List exp) (s' : state ffiT) (res : result (List v) v),
        EVERY (perms_ok_exp ps) xs ∧
            EVERY (fun x => perms_ok_env ps (freevars x) env) xs ∧
              perms_ok_state ps s ∧
                (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                  (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                    evaluate s env xs = (s', res) →
          (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH (state.refs s') = LENGTH (state.refs s)) ∧
            state.next_type_stamp s' = state.next_type_stamp s ∧
              state.eval_state s' = state.eval_state s ∧
                (¬IN permission.DoFFI ps → state.ffi s' = state.ffi s) ∧
                  perms_ok_state ps s' ∧
                    (∀ (ffi : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                        MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s')) →
                          MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s)) ∨
                            IN (permission.FFIWrite (explode ffi)) ps) ∧
                      match res with
                      | .Rval vs => EVERY (perms_ok ps) vs
                      | .Rerr v4 =>
                        match v4 with
                        | .Rraise v => perms_ok ps v
                        | .Rabort _ => True) ∧
      (∀ (s : state ffiT) (env : sem_env v) (v : v) (pes : List (pat × exp)) (errv : semanticPrimitives.v)
          (s' : state ffiT) (res : result (List semanticPrimitives.v) semanticPrimitives.v),
          EVERY (perms_ok_exp ps) (MAP Prod.snd pes) ∧
              EVERY
                  (fun (p, x) =>
                    perms_ok_env ps (DIFF (freevars x) (LIST_TO_SET (MAP «namespace».Short (pat_bindings p)))) env)
                  pes ∧
                perms_ok_state ps s ∧
                  perms_ok ps v ∧
                    perms_ok ps errv ∧
                      (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                        (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                          evaluate_match s env v pes errv = (s', res) →
            (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH (state.refs s') = LENGTH (state.refs s)) ∧
              state.next_type_stamp s' = state.next_type_stamp s ∧
                state.eval_state s' = state.eval_state s ∧
                  (¬IN permission.DoFFI ps → state.ffi s' = state.ffi s) ∧
                    perms_ok_state ps s' ∧
                      (∀ (ffi : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                          MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s')) →
                            MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s)) ∨
                              IN (permission.FFIWrite (explode ffi)) ps) ∧
                        match res with
                        | .Rval vs => EVERY (perms_ok ps) vs
                        | .Rerr v4 =>
                          match v4 with
                          | .Rraise v => perms_ok ps v
                          | .Rabort _ => True) ∧
        ∀ (s : state ffiT) (env : sem_env v) (ds : List dec) (s' : state ffiT) (res : result (sem_env v) v),
          EVERY (perms_ok_dec ps) ds ∧
              perms_ok_state ps s ∧
                perms_ok_env ps UNIV env ∧
                  (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                    (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                      evaluate_decs s env ds = (s', res) →
            (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH (state.refs s') = LENGTH (state.refs s)) ∧
              (¬IN permission.DoFFI ps → state.ffi s' = state.ffi s) ∧
                perms_ok_state ps s' ∧
                  (∀ (ffi : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                      MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s')) →
                        MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s)) ∨
                          IN (permission.FFIWrite (explode ffi)) ps) ∧
                    match res with
                    | .Rval env1 => perms_ok_env ps UNIV env1
                    | .Rerr v4 =>
                      match v4 with
                      | .Rraise v => perms_ok ps v
                      | .Rabort _ => True := by
  refine ⟨?_,?_,?_⟩
  · rintro st env xs u r ⟨hx,he,hs,hr,hw,h⟩
    have k := (eval_run (ps := ps) ⟨hr,hw⟩).1 st env xs ⟨hx,he⟩ hs
    rw [h] at k
    exact ⟨k.1.1.1,k.1.2.1,k.1.2.2,k.1.1.2.1,k.1.1.2.2.1,k.1.1.2.2.2,
      by cases r with
         | Rval => exact k.2
         | Rerr err => cases err <;> exact k.2⟩
  · rintro st env x pes er u r ⟨hx,he,hs,hv,her,hr,hw,h⟩
    have k := (eval_run (ps := ps) ⟨hr,hw⟩).2 st env x pes er ⟨hx,he⟩ hs hv her
    rw [h] at k
    exact ⟨k.1.1.1,k.1.2.1,k.1.2.2,k.1.1.2.1,k.1.1.2.2.1,k.1.1.2.2.2,
      by cases r with
         | Rval => exact k.2
         | Rerr err => cases err <;> exact k.2⟩
  · rintro st env ds u r ⟨hd,hs,he,hr,hw,h⟩
    have k := dec_run (ps := ps) ⟨hr,hw⟩ st env ds hd hs he
    rw [h] at k
    exact ⟨k.1.1,k.1.2.1,k.1.2.2.1,k.1.2.2.2,
      by cases r with
         | Rval => exact k.2
         | Rerr err => cases err <;> exact k.2⟩

/- HOL4: ∀s ps exp env s' res.
    perms_ok_exp ps exp ∧ perms_ok_env ps (freevars exp) env ∧ perms_ok_state ps s ∧
    (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
    evaluate s env [exp] = (s',res) ⇒
    (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH s'.refs = LENGTH s.refs) ∧ s'.next_type_stamp = s.next_type_stamp ∧
    s'.eval_state = s.eval_state ∧ (DoFFI ∉ ps ⇒ s'.ffi = s.ffi) ∧ perms_ok_state ps s' ∧
    (∀ffi out y.
       MEM (IO_event (ExtCall ffi) out y) s'.ffi.io_events ⇒
       MEM (IO_event (ExtCall ffi) out y) s.ffi.io_events ∨ FFIWrite (explode ffi) ∈ ps) ∧
    case res of Rval vs => EVERY (perms_ok ps) vs | Rerr (Rraise v) => perms_ok ps v | Rerr (Rabort v8) => T -/
theorem evaluate_perms_ok_exp {ffiT : Type} (s : state ffiT) (ps : permission → Prop) (exp : ast.exp) (env : sem_env v) (s' : state ffiT) (res : result (List v) v) :
    perms_ok_exp ps exp ∧
        perms_ok_env ps (freevars exp) env ∧
          perms_ok_state ps s ∧
            (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
              (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                evaluate s env [exp] = (s', res) →
      (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH (state.refs s') = LENGTH (state.refs s)) ∧
        state.next_type_stamp s' = state.next_type_stamp s ∧
          state.eval_state s' = state.eval_state s ∧
            (¬IN permission.DoFFI ps → state.ffi s' = state.ffi s) ∧
              perms_ok_state ps s' ∧
                (∀ (ffi : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                    MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s')) →
                      MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s)) ∨
                        IN (permission.FFIWrite (explode ffi)) ps) ∧
                  match res with
                  | .Rval vs => EVERY (perms_ok ps) vs
                  | .Rerr v4 =>
                    match v4 with
                    | .Rraise v => perms_ok ps v
                    | .Rabort _ => True := by
  rintro ⟨hx,he,h⟩
  exact (evaluate_perms_ok ps).1 s env [exp] s' res ⟨⟨hx,True.intro⟩,⟨he,True.intro⟩,h⟩

/- HOL4: ∀v s ps p env e errv s' res.
    perms_ok_exp ps e ∧ perms_ok_env ps (freevars e DIFF set (MAP Short (pat_bindings p))) env ∧ perms_ok_state ps s ∧
    perms_ok ps v ∧ perms_ok ps errv ∧ (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
    (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ evaluate_match s env v [(p,e)] errv = (s',res) ⇒
    (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH s'.refs = LENGTH s.refs) ∧ s'.next_type_stamp = s.next_type_stamp ∧
    s'.eval_state = s.eval_state ∧ (DoFFI ∉ ps ⇒ s'.ffi = s.ffi) ∧ perms_ok_state ps s' ∧
    (∀ffi out y.
       MEM (IO_event (ExtCall ffi) out y) s'.ffi.io_events ⇒
       MEM (IO_event (ExtCall ffi) out y) s.ffi.io_events ∨ FFIWrite (explode ffi) ∈ ps) ∧
    case res of Rval vs => EVERY (perms_ok ps) vs | Rerr (Rraise v) => perms_ok ps v | Rerr (Rabort v8) => T -/
theorem evaluate_perms_ok_pat {ffiT : Type} (v : semanticPrimitives.v) (s : state ffiT) (ps : permission → Prop) (p : pat) (env : sem_env semanticPrimitives.v) (e : exp) (errv : semanticPrimitives.v) (s' : state ffiT) (res : result (List semanticPrimitives.v) semanticPrimitives.v) :
    perms_ok_exp ps e ∧
        perms_ok_env ps (DIFF (freevars e) (LIST_TO_SET (MAP «namespace».Short (pat_bindings p)))) env ∧
          perms_ok_state ps s ∧
            perms_ok ps v ∧
              perms_ok ps errv ∧
                (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                  (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                    evaluate_match s env v [(p, e)] errv = (s', res) →
      (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH (state.refs s') = LENGTH (state.refs s)) ∧
        state.next_type_stamp s' = state.next_type_stamp s ∧
          state.eval_state s' = state.eval_state s ∧
            (¬IN permission.DoFFI ps → state.ffi s' = state.ffi s) ∧
              perms_ok_state ps s' ∧
                (∀ (ffi : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                    MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s')) →
                      MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s)) ∨
                        IN (permission.FFIWrite (explode ffi)) ps) ∧
                  match res with
                  | .Rval vs => EVERY (perms_ok ps) vs
                  | .Rerr v4 =>
                    match v4 with
                    | .Rraise v => perms_ok ps v
                    | .Rabort _ => True := by
  rintro ⟨hx,he,h⟩
  exact (evaluate_perms_ok ps).2.1 s env v [(p,e)] errv s' res ⟨⟨hx,True.intro⟩,⟨he,True.intro⟩,h⟩

/- HOL4: ∀s ps env dec s' res.
    perms_ok_dec ps dec ∧ perms_ok_state ps s ∧ perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env ∧
    (RefAlloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧ (W8Alloc ∈ ps ⇒ IMAGE RefMention 𝕌(:num) ⊆ ps) ∧
    evaluate_decs s env [dec] = (s',res) ⇒
    (RefAlloc ∉ ps ∧ W8Alloc ∉ ps ⇒ LENGTH s'.refs = LENGTH s.refs) ∧ (DoFFI ∉ ps ⇒ s'.ffi = s.ffi) ∧
    perms_ok_state ps s' ∧
    (∀ffi out y.
       MEM (IO_event (ExtCall ffi) out y) s'.ffi.io_events ⇒
       MEM (IO_event (ExtCall ffi) out y) s.ffi.io_events ∨ FFIWrite (explode ffi) ∈ ps) ∧
    case res of
      Rval env1 => perms_ok_env ps 𝕌(:(mlstring, mlstring) id) env1
    | Rerr (Rraise v) => perms_ok ps v
    | Rerr (Rabort v8) => T -/
theorem evaluate_perms_ok_dec {ffiT : Type} (s : state ffiT) (ps : permission → Prop) (env : sem_env v) (dec : ast.dec) (s' : state ffiT) (res : result (sem_env v) v) :
    perms_ok_dec ps dec ∧
        perms_ok_state ps s ∧
          perms_ok_env ps UNIV env ∧
            (IN permission.RefAlloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
              (IN permission.W8Alloc ps → SUBSET (IMAGE permission.RefMention UNIV) ps) ∧
                evaluate_decs s env [dec] = (s', res) →
      (¬IN permission.RefAlloc ps ∧ ¬IN permission.W8Alloc ps → LENGTH (state.refs s') = LENGTH (state.refs s)) ∧
        (¬IN permission.DoFFI ps → state.ffi s' = state.ffi s) ∧
          perms_ok_state ps s' ∧
            (∀ (ffi : mlstring) (out : List (word (Fin 8))) (y : List (word (Fin 8) × word (Fin 8))),
                MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s')) →
                  MEM (IO_event (ExtCall ffi) out y) (ffi_state.io_events (state.ffi s)) ∨
                    IN (permission.FFIWrite (explode ffi)) ps) ∧
              match res with
              | .Rval env1 => perms_ok_env ps UNIV env1
              | .Rerr v4 =>
                match v4 with
                | .Rraise v => perms_ok ps v
                | .Rabort _ => True := by
  rintro ⟨hd,h⟩
  exact (evaluate_perms_ok ps).2.2 s env [dec] s' res ⟨⟨hd,True.intro⟩,h⟩

end perms
