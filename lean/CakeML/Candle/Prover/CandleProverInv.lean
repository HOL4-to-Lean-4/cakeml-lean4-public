import CakeML.Candle.Prover.CandleKernelVals

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace candle_prover_inv
open HOL
open ast (FFI ast_t dec exp locs lop op pat shape_assert thunk_mode)
open ast_extras (do_partial_app every_dec every_exp)
open candle_kernel_vals (inferred kernel_ctors kernel_ffi kernel_locs kernel_types ok_event)
open ffi (ffi_state io_event)
open holKernel (hol_refs thm)
open holKernelProof (STATE)
open holSyntax (type update)
open ml_hol_kernel_funsProg (THM_TYPE TYPE_TYPE UPDATE_TYPE the_axioms the_context the_term_constants the_type_constants)
open ml_translator (LIST_TYPE NUM PAIR_TYPE STRING_TYPE)
open mlstring (mlstring)
open semanticPrimitives (Closure Conv Env Litv Loc Recclosure Refv TypeStamp Varray Vectorv W8array sem_env source_eval_state stamp state store_v v)

/- HOL4: safe_exp =
  every_exp
    (λx.
       case x of
         Raise v32 => T
       | Handle v33 v34 => T
       | Lit v35 => T
       | Con opt xs => ∀id. opt = SOME id ⇒ id_to_n id ∉ kernel_ctors
       | Var v38 => T
       | Fun v39 v40 => T
       | App op xs' => op ≠ FFI kernel_ffi
       | Log v43 v44 v45 => T
       | If v46 v47 v48 => T
       | Mat v49 v50 => T
       | Let v51 v52 v53 => T
       | Letrec v54 v55 => T
       | Tannot v56 v57 => T
       | Lannot v58 v59 => T
       | Open v60 v61 => T
       | Assert v62 v63 => T) -/
def safe_exp : exp → Prop :=
  every_exp fun x =>
    match x with
    | .Con opt _ => ∀ (id : «namespace».id mlstring mlstring), opt = some id → ¬IN («namespace».id_to_n id) kernel_ctors
    | .App op _ => ¬op = FFI kernel_ffi
    | _ => True

/- HOL4: safe_dec =
  every_dec
    (λd.
       case d of
         Dlet locs pat x => safe_exp x
       | Dletrec locs' funs => EVERY safe_exp (MAP (SND ∘ SND) funs)
       | Dtype v26 v27 => T
       | Dtabbrev v28 v29 v30 v31 => T
       | Dexn v32 v33 v34 => T
       | Dmod v35 v36 => T
       | Dlocal v37 v38 => T
       | Denv v39 => T
       | Dopen v40 v41 => T) -/
def safe_dec : dec → Prop :=
  every_dec fun d =>
    match d with
    | .Dlet _ _ x => safe_exp x
    | .Dletrec _ funs => EVERY safe_exp (MAP (Prod.snd ∘ Prod.snd) funs)
    | _ => True

/- HOL4: (∀ctxt v. inferred ctxt v ⇒ kernel_vals ctxt v) ∧
  (∀ctxt f v g. kernel_vals ctxt f ∧ v_ok ctxt v ∧ do_partial_app f v = SOME g ⇒ kernel_vals ctxt g) ∧
  (∀ctxt v. kernel_vals ctxt v ⇒ v_ok ctxt v) ∧
  (∀ctxt opt vs.
     EVERY (v_ok ctxt) vs ∧ (∀tag x pos. opt = SOME (TypeStamp tag x pos) ⇒ x ∉ kernel_types) ⇒ v_ok ctxt (Conv opt vs)) ∧
  (∀ctxt env n x. env_ok ctxt env ∧ safe_exp x ⇒ v_ok ctxt (Closure env n x)) ∧
  (∀ctxt env f n. env_ok ctxt env ∧ EVERY safe_exp (MAP (SND ∘ SND) f) ⇒ v_ok ctxt (Recclosure env f n)) ∧
  (∀ctxt vs. EVERY (v_ok ctxt) vs ⇒ v_ok ctxt (Vectorv vs)) ∧ (∀ctxt lit. v_ok ctxt (Litv lit)) ∧
  (∀ctxt loc b. loc ∉ kernel_locs ⇒ v_ok ctxt (Loc b loc)) ∧ (∀ctxt env ns. env_ok ctxt env ⇒ v_ok ctxt (Env env ns)) ∧
  ∀ctxt env.
    (∀id len tag tn pos.
       nsLookup env.c id = SOME (len,TypeStamp tag tn pos) ∧ tn ∈ kernel_types ⇒ id_to_n id ∈ kernel_ctors) ∧
    (∀n v. nsLookup env.v n = SOME v ⇒ v_ok ctxt v) ⇒
    env_ok ctxt env -/
mutual
inductive kernel_vals : List update → v → Prop where
  | rule1 : ∀ (ctxt : List update) (v : v), inferred ctxt v → kernel_vals ctxt v
  | rule2 : ∀ (ctxt : List update) (f v g : semanticPrimitives.v),
        kernel_vals ctxt f → v_ok ctxt v → do_partial_app f v = some g → kernel_vals ctxt g
inductive v_ok : List update → v → Prop where
  | rule3 : ∀ (ctxt : List update) (v : v), kernel_vals ctxt v → v_ok ctxt v
  | rule4 : ∀ (ctxt : List update) (opt : Option stamp) (vs : List v),
        (∀ (x : v), x ∈ vs → v_ok ctxt x) →
          (∀ (tag : mlstring) (x pos : Nat), opt = some (TypeStamp tag x pos) → ¬IN x kernel_types) →
            v_ok ctxt (Conv opt vs)
  | rule5 : ∀ (ctxt : List update) (env : sem_env v) (n : mlstring) (x : exp),
        env_ok ctxt env → safe_exp x → v_ok ctxt (Closure env n x)
  | rule6 : ∀ (ctxt : List update) (env : sem_env v) (f : List (mlstring × mlstring × exp)) (n : mlstring),
        env_ok ctxt env →
          EVERY safe_exp (MAP ((Prod.snd : mlstring × exp → exp) ∘ Prod.snd) f) → v_ok ctxt (Recclosure env f n)
  | rule7 : ∀ (ctxt : List update) (vs : List v), (∀ (x : v), x ∈ vs → v_ok ctxt x) → v_ok ctxt (Vectorv vs)
  | rule8 : ∀ (ctxt : List update) (lit : ast.lit), v_ok ctxt (Litv lit)
  | rule9 : ∀ (ctxt : List update) (loc : Nat) (b : Prop), ¬IN loc kernel_locs → v_ok ctxt (Loc b loc)
  | rule10 : ∀ (ctxt : List update) (env : sem_env v) (ns : Nat × Nat), env_ok ctxt env → v_ok ctxt (Env env ns)
inductive env_ok : List update → sem_env v → Prop where
  | rule11 : ∀ (ctxt : List update) (env : sem_env v),
        (∀ (id : «namespace».id mlstring mlstring) (len : Nat) (tag : mlstring) (tn pos : Nat),
            «namespace».nsLookup (sem_env.c env) id = some (len, TypeStamp tag tn pos) ∧ IN tn kernel_types →
              IN («namespace».id_to_n id) kernel_ctors) →
          (∀ (n : «namespace».id mlstring mlstring) (v : v),
              «namespace».nsLookup (sem_env.v env) n = some v → v_ok ctxt v) →
            env_ok ctxt env
end

/- HOL4: (∀ctxt vs. ref_ok ctxt (Varray vs) ⇔ EVERY (v_ok ctxt) vs) ∧ (∀ctxt v. ref_ok ctxt (Refv v) ⇔ v_ok ctxt v) ∧
  (∀ctxt vs. ref_ok ctxt (W8array vs) ⇔ T) ∧ ∀ctxt m v. ref_ok ctxt (Thunk m v) ⇔ v_ok ctxt v -/
def ref_ok : List update → store_v semanticPrimitives.v → Prop
  | ctxt, Varray vs => EVERY (v_ok ctxt) vs
  | ctxt, Refv v => v_ok ctxt v
  | ctxt, W8array vs => True
  | ctxt, semanticPrimitives.Thunk m v => v_ok ctxt v

/- HOL4: ∀s loc refs.
    kernel_loc_ok s loc refs ⇔
    ∃v. LLOOKUP refs loc = SOME (Refv v) ∧
        (the_type_constants = Loc T loc ⇒ LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) s.the_type_constants v) ∧
        (the_term_constants = Loc T loc ⇒ LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) s.the_term_constants v) ∧
        (the_axioms = Loc T loc ⇒ LIST_TYPE THM_TYPE s.the_axioms v) ∧
        (the_context = Loc T loc ⇒ LIST_TYPE UPDATE_TYPE s.the_context v) -/
def kernel_loc_ok (s : hol_refs) (loc : Nat) (refs : List (store_v v)) : Prop :=
  ∃ v,
    oEL loc refs = some (Refv v) ∧
      (the_type_constants = Loc True loc → LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) (hol_refs.the_type_constants s) v) ∧
        (the_term_constants = Loc True loc →
            LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE) (hol_refs.the_term_constants s) v) ∧
          (the_axioms = Loc True loc → LIST_TYPE THM_TYPE (hol_refs.the_axioms s) v) ∧
            (the_context = Loc True loc → LIST_TYPE UPDATE_TYPE (hol_refs.the_context s) v)

/- HOL4: (eval_state_ok NONE ⇔ T) ∧ ∀s. eval_state_ok (SOME s) ⇔ ∀v ds. s.decode_decs v = SOME ds ⇒ EVERY safe_dec ds -/
def eval_state_ok : Option source_eval_state → Prop
  | none => True
  | some s => ∀ (v : v) (ds : List dec), source_eval_state.decode_decs s v = some ds → EVERY safe_dec ds

/- HOL4: ∀ctxt s.
    state_ok ctxt s ⇔
    (∀n. n ∈ kernel_types ⇒ n < s.next_type_stamp) ∧ EVERY ok_event s.ffi.io_events ∧ eval_state_ok s.eval_state ∧
    ∃state.
      STATE ctxt state ∧ (∀loc. loc ∈ kernel_locs ⇒ kernel_loc_ok state loc s.refs) ∧
      ∀loc r. loc ∉ kernel_locs ∧ LLOOKUP s.refs loc = SOME r ⇒ ref_ok ctxt r -/
def state_ok {α : Type} (ctxt : List update) (s : state α) : Prop :=
  (∀ (n : Nat), IN n kernel_types → n < state.next_type_stamp s) ∧
    EVERY ok_event (ffi_state.io_events (state.ffi s)) ∧
      eval_state_ok (state.eval_state s) ∧
        ∃ state,
          STATE ctxt state ∧
            (∀ (loc : Nat), IN loc kernel_locs → kernel_loc_ok state loc (semanticPrimitives.state.refs s)) ∧
              ∀ (loc : Nat) (r : store_v v),
                ¬IN loc kernel_locs ∧ oEL loc (semanticPrimitives.state.refs s) = some r → ref_ok ctxt r

/- HOL4: ∀v cn vs. MEM v vs ⇒ sub_conv v (Conv cn vs) -/
inductive sub_conv : v → v → Prop where
  | rule1 : ∀ (v : v) (cn : Option stamp) (vs : List semanticPrimitives.v), MEM v vs → sub_conv v (Conv cn vs)

end candle_prover_inv

namespace candle_prover_inv
open HOL
open ast (App Assert Con Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype FFI Fun Handle Ident If Lannot Let Letrec Lit Log Mat Open Raise Tannot ast_t dec exp locs lop op pat shape_assert)
open ast_extras (do_partial_app)
open candle_kernel_vals (LIST_TYPE_HEAD PAIR_TYPE_HEAD TERM_TYPE_HEAD THM_TYPE_HEAD TYPE_TYPE_HEAD inferred kernel_ctors kernel_ffi kernel_locs kernel_types)
open evaluate (dec_clock)
open holKernel (hol_refs thm)
open holKernelProof (TERM THM TYPE)
open holSyntax (term type update)
open ml_hol_kernel_funsProg (TERM_TYPE THM_TYPE TYPE_TYPE UPDATE_TYPE)
open ml_prog (empty_env init_env merge_env write write_cons write_mod)
open ml_translator (BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE)
open mlstring (implode mlstring)
open perms (permission perms_ok)
open semanticPrimitives (Closure Conv Env ExnStamp Litv Loc Recclosure TypeStamp Varray Vectorv bind_exn_v chr_exn_v div_exn_v extend_dec_env sem_env stamp state store_lookup store_v sub_exn_v v)

/- HOL4: (safe_exp (Raise e) ⇔ safe_exp e) ∧ (safe_exp (Handle e pes) ⇔ safe_exp e ∧ EVERY safe_exp (MAP SND pes)) ∧
  safe_exp (Lit lit) ∧ (safe_exp (Con opt xs) ⇔ (∀id. opt = SOME id ⇒ id_to_n id ∉ kernel_ctors) ∧ EVERY safe_exp xs) ∧
  safe_exp (Var n) ∧ (safe_exp (Fun n x) ⇔ safe_exp x) ∧
  (safe_exp (App op xs) ⇔ op ≠ FFI kernel_ffi ∧ EVERY safe_exp xs) ∧
  (safe_exp (Log lop x y) ⇔ safe_exp x ∧ safe_exp y) ∧ (safe_exp (If x y z) ⇔ safe_exp x ∧ safe_exp y ∧ safe_exp z) ∧
  (safe_exp (Mat e pes) ⇔ safe_exp e ∧ EVERY safe_exp (MAP SND pes)) ∧
  (safe_exp (Let opt x y) ⇔ safe_exp x ∧ safe_exp y) ∧
  (safe_exp (Letrec f x) ⇔ safe_exp x ∧ EVERY safe_exp (MAP (SND ∘ SND) f)) ∧ (safe_exp (Tannot e t) ⇔ safe_exp e) ∧
  (safe_exp (Lannot e l) ⇔ safe_exp e) ∧ (safe_exp (Open path e) ⇔ safe_exp e) ∧ (safe_exp (Assert e sa) ⇔ safe_exp e) -/
theorem safe_exp_simps (e : exp) (pes : List (pat × exp)) (lit : ast.lit) (opt : Option («namespace».id mlstring mlstring)) (xs : List exp) (n : «namespace».id mlstring mlstring) :
    ∀ (n_1 : mlstring) (x : exp) (op : op) (lop : lop) (y z : exp) (opt_1 : Option mlstring)
      (f : List (mlstring × mlstring × exp)) (t : ast_t) (l : locs) (path : List mlstring) (sa : shape_assert),
      safe_exp (Raise e) = safe_exp e ∧
        safe_exp (Handle e pes) = (safe_exp e ∧ EVERY safe_exp (MAP Prod.snd pes)) ∧
          safe_exp (Lit lit) ∧
            safe_exp (Con opt xs) =
                ((∀ (id : «namespace».id mlstring mlstring), opt = some id → ¬IN («namespace».id_to_n id) kernel_ctors) ∧
                  EVERY safe_exp xs) ∧
              safe_exp (Ident n) ∧
                safe_exp (Fun n_1 x) = safe_exp x ∧
                  safe_exp (App op xs) = (¬op = FFI kernel_ffi ∧ EVERY safe_exp xs) ∧
                    safe_exp (Log lop x y) = (safe_exp x ∧ safe_exp y) ∧
                      safe_exp (If x y z) = (safe_exp x ∧ safe_exp y ∧ safe_exp z) ∧
                        safe_exp (Mat e pes) = (safe_exp e ∧ EVERY safe_exp (MAP Prod.snd pes)) ∧
                          safe_exp (Let opt_1 x y) = (safe_exp x ∧ safe_exp y) ∧
                            safe_exp (Letrec f x) = (safe_exp x ∧ EVERY safe_exp (MAP (Prod.snd ∘ Prod.snd) f)) ∧
                              safe_exp (Tannot e t) = safe_exp e ∧
                                safe_exp (Lannot e l) = safe_exp e ∧
                                  safe_exp (Open path e) = safe_exp e ∧ safe_exp (Assert e sa) = safe_exp e := by
  intro n_1 x op lop y z opt_1 f t l path sa
  simp [safe_exp, ast_extras.every_exp]

/- HOL4: (safe_dec (Dlet l p x) ⇔ safe_exp x) ∧ (safe_dec (Dletrec l f) ⇔ EVERY safe_exp (MAP (SND ∘ SND) f)) ∧
  safe_dec (Dtype l tds) ∧ safe_dec (Dtabbrev l ns n t) ∧ safe_dec (Dexn l n ts) ∧
  (safe_dec (Dmod mn ds) ⇔ EVERY safe_dec ds) ∧ (safe_dec (Dlocal ds1 ds2) ⇔ EVERY safe_dec ds1 ∧ EVERY safe_dec ds2) ∧
  safe_dec (Dopen l path) ∧ safe_dec (Denv n) -/
theorem safe_dec_simps (l : locs) (p : pat) (x : exp) (f : List (mlstring × mlstring × exp)) (tds : List (List mlstring × mlstring × List (mlstring × List ast_t))) (ns : List mlstring) (n : mlstring) (t : ast_t) (ts : List ast_t) (mn : mlstring) (ds : List dec) (ds1 : List dec) (ds2 : List dec) (path : List mlstring) :
    safe_dec (Dlet l p x) = safe_exp x ∧
      safe_dec (Dletrec l f) = EVERY safe_exp (MAP (Prod.snd ∘ Prod.snd) f) ∧
        safe_dec (Dtype l tds) ∧
          safe_dec (Dtabbrev l ns n t) ∧
            safe_dec (Dexn l n ts) ∧
              safe_dec (Dmod mn ds) = EVERY safe_dec ds ∧
                safe_dec (Dlocal ds1 ds2) = (EVERY safe_dec ds1 ∧ EVERY safe_dec ds2) ∧
      safe_dec (Dopen l path) ∧ safe_dec (Denv n) := by
  simp [safe_dec, ast_extras.every_dec, safe_exp, ast_extras.every_exp]

/- HOL4: ¬kernel_vals ctxt (Vectorv vs) -/
theorem kernel_vals_Vectorv (ctxt : List update) (vs : List v) : ¬kernel_vals ctxt (Vectorv vs) := by
  intro h
  cases h with
  | rule1 _ hi => exact candle_kernel_vals.inferred_Vectorv ctxt vs hi
  | rule2 _ _ _ _ _ happ =>
    unfold do_partial_app at happ
    split at happ <;> try contradiction
    split at happ <;> cases happ

/- HOL4: ¬kernel_vals ctxt1 (Env env id) -/
theorem kernel_vals_Env (ctxt1 : List update) (env : sem_env v) (id : Nat × Nat) :
    ¬kernel_vals ctxt1 (Env env id) := by
  intro h
  cases h with
  | rule1 _ hi => exact candle_kernel_vals.inferred_Env ctxt1 env id hi
  | rule2 _ _ _ _ _ happ =>
    unfold do_partial_app at happ
    split at happ <;> try contradiction
    split at happ <;> cases happ

/- HOL4: kernel_vals ctxt (Conv (SOME stamp) vs) ⇒ ∃tag m pos. stamp = TypeStamp tag m pos ∧ m ∈ kernel_types -/
theorem kernel_vals_Conv (ctxt : List update) (stamp : semanticPrimitives.stamp) (vs : List v) :
    kernel_vals ctxt (Conv (some stamp) vs) → ∃ tag m pos, stamp = TypeStamp tag m pos ∧ IN m kernel_types := by
  intro h
  cases h with
  | rule1 _ hi => exact candle_kernel_vals.inferred_Conv ctxt stamp vs hi
  | rule2 _ _ _ _ _ happ =>
    unfold do_partial_app at happ
    split at happ <;> try contradiction
    split at happ <;> cases happ

/- HOL4: ¬kernel_vals ctxt (Conv NONE vs) -/
theorem kernel_vals_Conv_NONE (ctxt : List update) (vs : List v) : ¬kernel_vals ctxt (Conv none vs) := by
  intro h
  cases h with
  | rule1 _ hi => exact candle_kernel_vals.inferred_Conv_NONE ctxt vs hi
  | rule2 _ _ _ _ _ happ =>
    unfold do_partial_app at happ
    split at happ <;> try contradiction
    split at happ <;> cases happ

/- HOL4: ¬kernel_vals ctxt (Loc b loc) -/
theorem kernel_vals_Loc (ctxt : List update) (b : Prop) (loc : Nat) : ¬kernel_vals ctxt (Loc b loc) := by
  intro h
  cases h with
  | rule1 _ hi => exact candle_kernel_vals.inferred_Loc ctxt b loc hi
  | rule2 _ _ _ _ _ happ =>
    unfold do_partial_app at happ
    split at happ <;> try contradiction
    split at happ <;> cases happ

/- HOL4: (v_ok ctxt (Conv opt vs) ⇔
   kernel_vals ctxt (Conv opt vs) ∨
   EVERY (v_ok ctxt) vs ∧ ∀tag x pos. opt = SOME (TypeStamp tag x pos) ⇒ x ∉ kernel_types) ∧
  (v_ok ctxt (Closure env n x) ⇔ kernel_vals ctxt (Closure env n x) ∨ env_ok ctxt env ∧ safe_exp x) ∧
  (v_ok ctxt (Recclosure env f n) ⇔
   kernel_vals ctxt (Recclosure env f n) ∨ env_ok ctxt env ∧ EVERY safe_exp (MAP (SND ∘ SND) f)) ∧
  (v_ok ctxt (Vectorv vs) ⇔ EVERY (v_ok ctxt) vs) ∧ (v_ok ctxt (Litv lit) ⇔ T) ∧
  (v_ok ctxt (Loc b loc) ⇔ loc ∉ kernel_locs) ∧ (v_ok ctxt (Env env ns) ⇔ env_ok ctxt env) -/
theorem v_ok_def (ctxt : List update) (opt : Option stamp) (vs : List v) (env : sem_env v) (n : mlstring) (x : exp) (f : List (mlstring × mlstring × exp)) (lit : ast.lit) (b : Prop) (loc : Nat) (ns : Nat × Nat) :
    v_ok ctxt (Conv opt vs) =
        (kernel_vals ctxt (Conv opt vs) ∨
          EVERY (v_ok ctxt) vs ∧
            ∀ (tag : mlstring) (x pos : Nat), opt = some (TypeStamp tag x pos) → ¬IN x kernel_types) ∧
      v_ok ctxt (Closure env n x) = (kernel_vals ctxt (Closure env n x) ∨ env_ok ctxt env ∧ safe_exp x) ∧
        v_ok ctxt (Recclosure env f n) =
            (kernel_vals ctxt (Recclosure env f n) ∨ env_ok ctxt env ∧ EVERY safe_exp (MAP (Prod.snd ∘ Prod.snd) f)) ∧
          v_ok ctxt (Vectorv vs) = EVERY (v_ok ctxt) vs ∧
            v_ok ctxt (Litv lit) = True ∧
              v_ok ctxt (Loc b loc) = ¬IN loc kernel_locs ∧ v_ok ctxt (Env env ns) = env_ok ctxt env := by
  refine ⟨propext ?_, propext ?_, propext ?_, propext ?_, propext ?_, propext ?_, propext ?_⟩
  · constructor
    · intro h
      exact match h with
      | .rule3 _ _ hk => Or.inl hk
      | .rule4 _ _ _ hv hs => Or.inr ⟨(Aux.EVERY_iff _ _).mpr hv, hs⟩
    · rintro (hk | ⟨hv, hs⟩)
      · exact v_ok.rule3 _ _ hk
      · exact v_ok.rule4 _ _ _ ((Aux.EVERY_iff _ _).mp hv) hs
  · constructor
    · intro h
      exact match h with
      | .rule3 _ _ hk => Or.inl hk
      | .rule5 _ _ _ _ he hx => Or.inr ⟨he, hx⟩
    · rintro (hk | ⟨he, hx⟩)
      · exact v_ok.rule3 _ _ hk
      · exact v_ok.rule5 _ _ _ _ he hx
  · constructor
    · intro h
      exact match h with
      | .rule3 _ _ hk => Or.inl hk
      | .rule6 _ _ _ _ he hf => Or.inr ⟨he, hf⟩
    · rintro (hk | ⟨he, hf⟩)
      · exact v_ok.rule3 _ _ hk
      · exact v_ok.rule6 _ _ _ _ he hf
  · constructor
    · intro h
      exact match h with
      | .rule3 _ _ hk => False.elim (kernel_vals_Vectorv ctxt vs hk)
      | .rule7 _ _ hv => (Aux.EVERY_iff _ _).mpr hv
    · exact fun hv => v_ok.rule7 _ _ ((Aux.EVERY_iff _ _).mp hv)
  · exact ⟨fun _ => trivial, fun _ => v_ok.rule8 _ _⟩
  · constructor
    · intro h
      exact match h with
      | .rule3 _ _ hk => False.elim (kernel_vals_Loc ctxt b loc hk)
      | .rule9 _ _ _ hl => hl
    · exact v_ok.rule9 _ _ _
  · constructor
    · intro h
      exact match h with
      | .rule3 _ _ hk => False.elim (kernel_vals_Env ctxt env ns hk)
      | .rule10 _ _ _ he => he
    · exact v_ok.rule10 _ _ _

/- HOL4: v_ok ctxt div_exn_v -/
theorem v_ok_div_exn_v (ctxt : List update) : v_ok ctxt div_exn_v := by
  apply v_ok.rule4
  · simp
  · intro tag x pos h; cases h

/- HOL4: v_ok ctxt chr_exn_v -/
theorem v_ok_chr_exn_v (ctxt : List update) : v_ok ctxt chr_exn_v := by
  apply v_ok.rule4
  · simp
  · intro tag x pos h; cases h

/- HOL4: v_ok ctxt bind_exn_v -/
theorem v_ok_bind_exn_v (ctxt : List update) : v_ok ctxt bind_exn_v := by
  apply v_ok.rule4
  · simp
  · intro tag x pos h; cases h

/- HOL4: v_ok ctxt sub_exn_v -/
theorem v_ok_sub_exn_v (ctxt : List update) : v_ok ctxt sub_exn_v := by
  apply v_ok.rule4
  · simp
  · intro tag x pos h; cases h

/- HOL4: env_ok ctxt env ⇔
  (∀id len tag tn pos.
     nsLookup env.c id = SOME (len,TypeStamp tag tn pos) ∧ tn ∈ kernel_types ⇒ id_to_n id ∈ kernel_ctors) ∧
  ∀n v. nsLookup env.v n = SOME v ⇒ v_ok ctxt v -/
theorem env_ok_def (ctxt : List update) (env : sem_env v) :
    env_ok ctxt env =
      ((∀ (id : «namespace».id mlstring mlstring) (len : Nat) (tag : mlstring) (tn pos : Nat),
          «namespace».nsLookup (sem_env.c env) id = some (len, TypeStamp tag tn pos) ∧ IN tn kernel_types →
            IN («namespace».id_to_n id) kernel_ctors) ∧
        ∀ (n : «namespace».id mlstring mlstring) (v : v), «namespace».nsLookup (sem_env.v env) n = some v → v_ok ctxt v) := by
  apply propext
  constructor
  · intro h
    cases h with
    | rule11 _ a b => exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    exact env_ok.rule11 ctxt env a b

/- HOL4: ∀P. (∀ctxt v. inferred ctxt v ⇒ P ctxt v) ∧ (∀ctxt f v g. P ctxt f ∧ do_partial_app f v = SOME g ⇒ P ctxt g) ⇒
      ∀a0 a1. kernel_vals a0 a1 ⇒ P a0 a1 -/
theorem kernel_vals_ind (P : List update → v → Prop) :
    ((∀ (ctxt : List update) (v : v), inferred ctxt v → P ctxt v) ∧
        ∀ (ctxt : List update) (f v g : semanticPrimitives.v), P ctxt f ∧ do_partial_app f v = some g → P ctxt g) →
      ∀ (a0 : List update) (a1 : v), kernel_vals a0 a1 → P a0 a1 := by
  rintro ⟨h1, h2⟩ ctxt v hv
  exact kernel_vals.rec
    (motive_1 := fun v _ => P ctxt v)
    (motive_2 := fun _ _ => True)
    (motive_3 := fun _ _ => True)
    (fun v hi => h1 ctxt v hi)
    (fun f v g hf hv he ihf ihv => h2 ctxt f v g ⟨ihf, he⟩)
    (fun _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ => trivial)
    (fun _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    hv

/- HOL4: (∀loc r. loc ∉ kernel_locs ∧ LLOOKUP refs loc = SOME r ⇒ ref_ok ctxt r) ∧ pointer ∉ kernel_locs ∧
  store_lookup pointer refs = SOME (Varray values) ⇒
  EVERY (v_ok ctxt) values -/
theorem ref_ok_array_lookup (refs : List (store_v v)) (ctxt : List update) (pointer : Nat) (values : List v) :
    (∀ (loc : Nat) (r : store_v v), ¬IN loc kernel_locs ∧ oEL loc refs = some r → ref_ok ctxt r) ∧
        ¬IN pointer kernel_locs ∧ store_lookup pointer refs = some (Varray values) →
      EVERY (v_ok ctxt) values := by
  rintro ⟨hall, hp, hl⟩
  unfold store_lookup at hl
  split at hl
  · have he : EL pointer refs = Varray values := Option.some.inj hl
    apply hall pointer (Varray values)
    refine ⟨hp, ?_⟩
    rw [← he]
    rw [Aux.oEL_eq]
    rw [List.getElem?_eq_getElem (by omega)]
    exact congrArg some ((Aux.EL_eq pointer refs (by omega)).symm)
  · contradiction

/- HOL4: kernel_loc_ok st loc refs ⇒ loc < LENGTH refs -/
theorem kernel_loc_ok_LENGTH (st : hol_refs) (loc : Nat) (refs : List (store_v v)) :
    kernel_loc_ok st loc refs → loc < LENGTH refs := by
  rintro ⟨v, h, _⟩
  have aux : ∀ (refs : List (store_v semanticPrimitives.v)) (loc : Nat), oEL loc refs = some (semanticPrimitives.Refv v) → loc < LENGTH refs := by
    intro rs
    induction rs with
    | nil => intro n hn; simp [oEL] at hn
    | cons a rs ih =>
        intro n hn
        cases n with
        | zero => simp [LENGTH]
        | succ n =>
            simp [oEL] at hn
            exact Nat.succ_lt_succ (ih n hn)
  exact aux refs loc h

/- HOL4: kernel_loc_ok st loc refs ∧ n ≠ loc ⇒ kernel_loc_ok st loc refs❲n ↦ v❳ -/
theorem kernel_loc_ok_LUPDATE1 (st : hol_refs) (loc : Nat) (refs : List (store_v v)) (n : Nat) (v : store_v semanticPrimitives.v) :
    kernel_loc_ok st loc refs ∧ ¬n = loc → kernel_loc_ok st loc (LUPDATE v n refs) := by
  rintro ⟨⟨w, hw, h1, h2, h3, h4⟩, hn⟩
  refine ⟨w, ?_, h1, h2, h3, h4⟩
  rw [Aux.oEL_eq] at hw ⊢
  rw [Aux.LUPDATE_eq]
  simpa [List.getElem?_set, hn] using hw

/- HOL4: state_ok ctxt (dec_clock s) ⇔ state_ok ctxt s -/
theorem state_ok_dec_clock {α : Type} (ctxt : List update) (s : state α) :
    state_ok ctxt (dec_clock s) = state_ok ctxt s := by
  rfl

/- HOL4: env_ok ctxt env1 ∧ env_ok ctxt env2 ⇒ env_ok ctxt (env1 +++ env2) -/
theorem env_ok_extend_dec_env (ctxt : List update) (env1 : sem_env v) (env2 : sem_env v) :
    env_ok ctxt env1 ∧ env_ok ctxt env2 → env_ok ctxt (extend_dec_env env1 env2) := by
  rintro ⟨h1, h2⟩
  apply env_ok.rule11
  · intro id len tag tn pos hx
    simp [extend_dec_env] at hx
    have hh := (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mp hx.1
    rcases hh with hh | ⟨_, hh, _⟩
    · exact (env_ok_def ctxt env1).mp h1 |>.1 id len tag tn pos ⟨hh, hx.2⟩
    · exact (env_ok_def ctxt env2).mp h2 |>.1 id len tag tn pos ⟨hh, hx.2⟩
  · intro n x hx
    simp [extend_dec_env] at hx
    have hh := (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mp hx
    rcases hh with hh | ⟨_, hh, _⟩
    · exact (env_ok_def ctxt env1).mp h1 |>.2 n x hh
    · exact (env_ok_def ctxt env2).mp h2 |>.2 n x hh

/- HOL4: env_ok ctxt env ∧ (t ∈ kernel_types ⇒ nm ∈ kernel_ctors) ⇒ env_ok ctxt (write_cons nm (n,TypeStamp s t pos) env) -/
theorem env_ok_write_cons (ctxt : List update) (env : sem_env v) (t : Nat) (nm : mlstring) (n : Nat) (s : mlstring) (pos : Nat) :
    env_ok ctxt env ∧ (IN t kernel_types → IN nm kernel_ctors) → env_ok ctxt (write_cons nm (n, TypeStamp s t pos) env) := by
  rintro ⟨henv, hnm⟩
  obtain ⟨hc, hv⟩ := (env_ok_def ctxt env).mp henv
  refine env_ok.rule11 _ _ ?_ hv
  rintro id len tag tn i ⟨hlookup, ht⟩
  simp only [write_cons, namespaceProps.nsAppend_nsSing, namespaceProps.Aux.nsLookup_nsBind_eq] at hlookup
  split at hlookup
  · subst id
    cases hlookup
    exact hnm ht
  · exact hc id len tag tn i ⟨hlookup, ht⟩

/- HOL4: env_ok ctxt env ⇒ env_ok ctxt (write_cons nm (n,ExnStamp m) env) -/
theorem env_ok_write_Exn (ctxt : List update) (env : sem_env v) (nm : mlstring) (n : Nat) (m : Nat) :
    env_ok ctxt env → env_ok ctxt (write_cons nm (n, ExnStamp m) env) := by
  intro henv
  obtain ⟨hc, hv⟩ := (env_ok_def ctxt env).mp henv
  refine env_ok.rule11 _ _ ?_ hv
  rintro id len tag tn i ⟨hlookup, ht⟩
  simp only [write_cons, namespaceProps.nsAppend_nsSing, namespaceProps.Aux.nsLookup_nsBind_eq] at hlookup
  split at hlookup
  · cases hlookup
  · exact hc id len tag tn i ⟨hlookup, ht⟩

/- HOL4: env_ok ctxt env1 ∧ env_ok ctxt env2 ⇒ env_ok ctxt (write_mod mn env1 env2) -/
theorem env_ok_write_mod (ctxt : List update) (env1 : sem_env v) (env2 : sem_env v) (mn : mlstring) :
    env_ok ctxt env1 ∧ env_ok ctxt env2 → env_ok ctxt (write_mod mn env1 env2) := by
  rintro ⟨h1, h2⟩
  let lifted : sem_env v :=
    { c := «namespace».nsLift mn env1.c, v := «namespace».nsLift mn env1.v }
  refine env_ok_extend_dec_env ctxt lifted env2 ⟨?_, h2⟩
  obtain ⟨hc, hv⟩ := (env_ok_def ctxt env1).mp h1
  apply env_ok.rule11
  · rintro id len tag tn pos ⟨hlookup, ht⟩
    simp only [lifted, namespaceProps.nsLookup_nsLift] at hlookup
    cases id with
    | Short _ => cases hlookup
    | Long m i =>
      by_cases hm : mn = m
      · exact hc i len tag tn pos ⟨by simpa [hm] using hlookup, ht⟩
      · simp [hm] at hlookup
  · intro id val hlookup
    simp only [lifted, namespaceProps.nsLookup_nsLift] at hlookup
    cases id with
    | Short _ => cases hlookup
    | Long m i =>
      by_cases hm : mn = m
      · exact hv i val (by simpa [hm] using hlookup)
      · simp [hm] at hlookup

/- HOL4: env_ok ctxt env ∧ v_ok ctxt v ⇒ env_ok ctxt (write nm v env) -/
theorem env_ok_write (ctxt : List update) (env : sem_env v) (v : semanticPrimitives.v) (nm : mlstring) :
    env_ok ctxt env ∧ v_ok ctxt v → env_ok ctxt (write nm v env) := by
  rintro ⟨henv, hv⟩
  apply env_ok.rule11
  · simpa [write] using (env_ok_def ctxt env).mp henv |>.1
  · intro n x hx
    by_cases he : n = «namespace».Short nm
    · subst n
      have hxv : x = v := by simpa [write, namespaceProps.Aux.nsLookup_nsBind_eq] using hx.symm
      subst x
      exact hv
    · have hx' : «namespace».nsLookup (sem_env.v env) n = some x := by
        simpa [write, namespaceProps.Aux.nsLookup_nsBind_eq, he] using hx
      exact (env_ok_def ctxt env).mp henv |>.2 n x hx'

/- HOL4: env_ok ctxt env1 ∧ env_ok ctxt env2 ⇒ env_ok ctxt (merge_env env1 env2) -/
theorem env_ok_merge_env (ctxt : List update) (env1 : sem_env v) (env2 : sem_env v) :
    env_ok ctxt env1 ∧ env_ok ctxt env2 → env_ok ctxt (merge_env env1 env2) := by
  exact env_ok_extend_dec_env ctxt env1 env2

/- HOL4: env_ok ctxt (env1 with c := env.c) ⇒ env_ok ctxt (env with v := env1.v) -/
theorem env_ok_with {α : Type} (ctxt : List update) (env : sem_env α) (env1 : sem_env v) :
    env_ok ctxt { env1 with c := sem_env.c env } → env_ok ctxt { env with v := sem_env.v env1 } := by
  intro h
  apply env_ok.rule11
  · exact (env_ok_def ctxt { env1 with c := sem_env.c env }).mp h |>.1
  · intro n x hx
    exact (env_ok_def ctxt { env1 with c := sem_env.c env }).mp h |>.2 n x hx

/- HOL4: v_ok ctxt v ∧ env_ok ctxt (env2 with c := env.c) ⇒ env_ok ctxt (env with v := nsBind n v env2.v) -/
theorem env_ok_with_nsBind {α : Type} (ctxt : List update) (v : semanticPrimitives.v) (env : sem_env α) (env2 : sem_env semanticPrimitives.v) (n : mlstring) :
    v_ok ctxt v ∧ env_ok ctxt { env2 with c := sem_env.c env } →
      env_ok ctxt { env with v := «namespace».nsBind n v (sem_env.v env2) } := by
  intro h
  have hb : env_ok ctxt { env with v := sem_env.v env2 } := env_ok_with ctxt env env2 h.2
  have hw := env_ok_write ctxt ({ env with v := sem_env.v env2 } : sem_env semanticPrimitives.v) v n ⟨hb, by exact h.1⟩
  simpa [write] using hw

/- HOL4: env_ok ctxt <|v := nsEmpty; c := nsEmpty|> -/
theorem env_ok_nsEmpty (ctxt : List update) :
    env_ok ctxt { v := «namespace».nsEmpty, c := «namespace».nsEmpty : sem_env v } := by
  apply env_ok.rule11
  · intro id len tag tn pos h
    rw [namespaceProps.nsLookup_nsEmpty] at h
    cases h.1
  · intro n val h
    rw [namespaceProps.nsLookup_nsEmpty] at h
    cases h

/- HOL4: env_ok ctxt empty_env -/
theorem env_ok_empty_env (ctxt : List update) : env_ok ctxt empty_env := by
  simpa [empty_env] using env_ok_nsEmpty ctxt

/- HOL4: env_ok ctxt init_env -/
theorem env_ok_init_env (ctxt : List update) : env_ok ctxt init_env := by
  have h0 := env_ok_write_Exn ctxt empty_env (mlstring.mlit "Bind") 0 0 (env_ok_empty_env ctxt)
  have h1 := env_ok_write_Exn ctxt _ (mlstring.mlit "Chr") 0 1 h0
  have h2 := env_ok_write_Exn ctxt _ (mlstring.mlit "Div") 0 2 h1
  have h3 := env_ok_write_Exn ctxt _ (mlstring.mlit "Subscript") 0 3 h2
  have hbool : ¬IN 0 kernel_types := by simp [kernel_types, IN, INSERT, EMPTY]
  have hlist : ¬IN 1 kernel_types := by simp [kernel_types, IN, INSERT, EMPTY]
  have h4 := env_ok_write_cons ctxt _ 0 (mlstring.mlit "False") 0 (mlstring.mlit "False") 0
    ⟨h3, fun h => (hbool h).elim⟩
  have h5 := env_ok_write_cons ctxt _ 0 (mlstring.mlit "True") 0 (mlstring.mlit "True") 1
    ⟨h4, fun h => (hbool h).elim⟩
  have h6 := env_ok_write_cons ctxt _ 1 (mlstring.mlit "[]") 0 (mlstring.mlit "[]") 0
    ⟨h5, fun h => (hlist h).elim⟩
  exact env_ok_write_cons ctxt _ 1 (mlstring.mlit "::") 2 (mlstring.mlit "::") 1
    ⟨h6, fun h => (hlist h).elim⟩

/- HOL4: v_ok ctxt (Conv (SOME (TypeStamp «::» 1 1)) [x; y]) ⇔ v_ok ctxt x ∧ v_ok ctxt y -/
theorem v_ok_Cons (ctxt : List update) (x : v) (y : v) :
    v_ok ctxt (Conv (some (TypeStamp (implode (lit "::")) 1 1)) [x, y]) = (v_ok ctxt x ∧ v_ok ctxt y) := by
  apply propext
  constructor
  · intro h
    exact match h with
    | .rule3 _ _ hk =>
        False.elim (by
          have hc := kernel_vals_Conv ctxt (TypeStamp (implode (lit "::")) 1 1) [x, y] hk
          rcases hc with ⟨tag, m, pos, hs, hm⟩
          cases hs
          simp [kernel_types, IN, INSERT, EMPTY] at hm)
    | .rule4 _ _ _ hv hc => ⟨hv x (by simp), hv y (by simp)⟩
  · rintro ⟨hx, hy⟩
    apply v_ok.rule4
    · intro z hz
      simp at hz
      rcases hz with hz | hz
      · subst z; exact hx
      · subst z; exact hy
    · intro tag m pos hs
      cases hs
      simp [kernel_types, IN, INSERT, EMPTY]

/- HOL4: v_ok ctxt (Conv NONE ls) ⇔ EVERY (v_ok ctxt) ls -/
theorem v_ok_Conv_NONE (ctxt : List update) (ls : List v) : v_ok ctxt (Conv none ls) = EVERY (v_ok ctxt) ls := by
  apply propext
  constructor
  · intro h
    exact match h with
    | .rule3 _ _ hk => False.elim (kernel_vals_Conv_NONE ctxt ls hk)
    | .rule4 _ _ _ hv hc => (Aux.EVERY_iff _ _).mpr hv
  · intro h
    apply v_ok.rule4
    · intro x hx
      exact (Aux.EVERY_iff _ _).mp h x hx
    · simp

/- HOL4: NUM x v ⇒ v_ok ctxt v -/
theorem NUM_v_ok (x : Nat) (v : semanticPrimitives.v) (ctxt : List update) : NUM x v → v_ok ctxt v := by
  intro h; rw [h]; exact v_ok.rule8 _ _

/- HOL4: BOOL x v ⇒ v_ok ctxt v -/
theorem BOOL_v_ok (x : Prop) (v : semanticPrimitives.v) (ctxt : List update) : BOOL x v → v_ok ctxt v := by
  intro hv
  unfold BOOL ml_translator.BOOL_v at hv
  subst v
  by_cases hx : x <;> simp [semanticPrimitives.Boolv, hx]
  all_goals apply v_ok.rule4 <;> simp [kernel_types, semanticPrimitives.bool_type_num, HOL.IN, HOL.INSERT, HOL.EMPTY]

/- HOL4: STRING_TYPE x v ⇒ v_ok ctxt v -/
theorem STRING_TYPE_v_ok (x : mlstring) (v : semanticPrimitives.v) (ctxt : List update) :
    STRING_TYPE x v → v_ok ctxt v := by
  intro h; rw [h]; exact v_ok.rule8 _ _

/- HOL4: PAIR_TYPE A B p v ∧ (∀v. A (FST p) v ⇒ v_ok ctxt v) ∧ (∀v. B (SND p) v ⇒ v_ok ctxt v) ⇒ v_ok ctxt v -/
theorem PAIR_TYPE_v_ok {α β : Type} (A : α → v → Prop) (B : β → v → Prop) (p : α × β) (v : semanticPrimitives.v) (ctxt : List update) :
    (PAIR_TYPE A B p v ∧
        (∀ (v : semanticPrimitives.v), A (Prod.fst p) v → v_ok ctxt v) ∧
          ∀ (v : semanticPrimitives.v), B (Prod.snd p) v → v_ok ctxt v) →
      v_ok ctxt v := by
  rintro ⟨hp, haok, hbok⟩
  rcases hp with ⟨x, y, hv, hax, hby⟩
  subst v
  apply v_ok.rule4
  · intro z hz
    simp at hz
    rcases hz with hz | hz
    · subst z; exact haok x hax
    · subst z; exact hbok y hby
  · simp

/- HOL4: ∀A ls v. LIST_TYPE A ls v ∧ EVERY (λx. ∀v. A x v ⇒ v_ok ctxt v) ls ⇒ v_ok ctxt v -/
theorem LIST_TYPE_v_ok {α : Type} (ctxt : List update) (A : α → v → Prop) (ls : List α) (v : semanticPrimitives.v) :
    LIST_TYPE A ls v ∧ EVERY (fun x => ∀ (v : semanticPrimitives.v), A x v → v_ok ctxt v) ls → v_ok ctxt v := by
  induction ls generalizing v with
  | nil =>
    intro h
    simp [LIST_TYPE] at h
    rw [h.1]
    apply v_ok.rule4
    · simp
    · intro tag x pos hs
      simp_all [kernel_types, IN, INSERT, EMPTY]
      omega
  | cons x xs ih =>
    intro h
    rcases h with ⟨hlist, hall⟩
    have hall' : (∀ (v : semanticPrimitives.v), A x v → v_ok ctxt v) ∧
        EVERY (fun x => ∀ (v : semanticPrimitives.v), A x v → v_ok ctxt v) xs := by
      simpa [EVERY] using hall
    simp only [LIST_TYPE] at hlist
    rcases hlist with ⟨y, z, hv, hay, hrest⟩
    rw [hv]
    apply v_ok.rule4
    · intro q hq
      simp at hq
      rcases hq with rfl | rfl
      · exact hall'.1 _ hay
      · apply ih _
        exact ⟨hrest, hall'.2⟩
    · intro tag m pos hs
      simp_all [kernel_types, IN, INSERT, EMPTY]
      omega

/- HOL4: TYPE ctxt th ∧ TYPE_TYPE th v ⇒ v_ok ctxt v -/
theorem TYPE_IMP_v_ok (ctxt : List update) (th : type) (v : semanticPrimitives.v) :
    TYPE ctxt th ∧ TYPE_TYPE th v → v_ok ctxt v := by
  rintro ⟨ht, hv⟩
  exact v_ok.rule3 ctxt v (kernel_vals.rule1 ctxt v (inferred.rule2 ctxt th v ⟨ht, hv⟩))

/- HOL4: TERM ctxt th ∧ TERM_TYPE th v ⇒ v_ok ctxt v -/
theorem TERM_IMP_v_ok (ctxt : List update) (th : term) (v : semanticPrimitives.v) :
    TERM ctxt th ∧ TERM_TYPE th v → v_ok ctxt v := by
  rintro ⟨ht, hv⟩
  exact v_ok.rule3 ctxt v (kernel_vals.rule1 ctxt v (inferred.rule3 ctxt th v ⟨ht, hv⟩))

/- HOL4: THM ctxt th ∧ THM_TYPE th v ⇒ v_ok ctxt v -/
theorem THM_IMP_v_ok (ctxt : List update) (th : thm) (v : semanticPrimitives.v) :
    THM ctxt th ∧ THM_TYPE th v → v_ok ctxt v := by
  rintro ⟨ht, hv⟩
  exact v_ok.rule3 ctxt v (kernel_vals.rule1 ctxt v (inferred.rule4 ctxt th v ⟨ht, hv⟩))

/- HOL4: v_ok ctxt v ∧ THM_TYPE_HEAD v ⇒ ∃th. THM_TYPE th v -/
theorem v_ok_THM_TYPE_HEAD (ctxt : List update) (v : semanticPrimitives.v) :
    v_ok ctxt v ∧ THM_TYPE_HEAD v → ∃ th, THM_TYPE th v := by
  rintro ⟨hok, ⟨tag, pos, vs, hv⟩⟩
  rw [hv] at hok
  have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp tag 43 pos)) (vs := vs)
    (env := default) (n := default) (x := default) (f := default) (lit := default)
    (b := default) (loc := default) (ns := default)).1
  rw [hvdef] at hok
  rcases hok with hk | hrest
  · cases hk with
    | rule1 =>
      rename_i a
      cases a with
      | rule1 =>
        rename_i hin
        exact False.elim (candle_kernel_vals.Conv_NOT_IN_kernel_funs _ _ (by simpa [hv] using hin))
      | rule2 => rename_i ty h; exact False.elim (by
          cases ty <;> simp [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v] at h <;> omega)
      | rule3 => rename_i tm h; exact False.elim (by
          cases tm <;> simp [TERM_TYPE, hv] at h)
      | rule4 => rename_i h; exact ⟨_, by simpa [hv] using h.2⟩
    | rule2 =>
      rename_i x g hk1 hk2 hdo
      exfalso
      have hn : ¬ ∃ o vs, v = Conv o vs := by
        intro hg
        cases x <;> simp [do_partial_app] at hdo
        split at hdo <;> simp_all
      exact hn ⟨_, _, hv⟩
  · exfalso
    have hn := hrest.2 tag 43 pos rfl
    exact hn (by simp [kernel_types, IN, INSERT, EMPTY])

/- HOL4: v_ok ctxt v ∧ TERM_TYPE_HEAD v ⇒ ∃tm. TERM_TYPE tm v -/
theorem v_ok_TERM_TYPE_HEAD (ctxt : List update) (v : semanticPrimitives.v) :
    v_ok ctxt v ∧ TERM_TYPE_HEAD v → ∃ tm, TERM_TYPE tm v := by
  rintro ⟨hok, ⟨tag, pos, vs, hv⟩⟩
  rw [hv] at hok
  have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp tag 42 pos)) (vs := vs)
    (env := default) (n := default) (x := default) (f := default) (lit := default)
    (b := default) (loc := default) (ns := default)).1
  rw [hvdef] at hok
  rcases hok with hk | hrest
  · cases hk with
    | rule1 =>
      rename_i a
      cases a with
      | rule1 =>
        rename_i hin
        exact False.elim (candle_kernel_vals.Conv_NOT_IN_kernel_funs _ _ (by simpa [hv] using hin))
      | rule2 => rename_i ty h; exact False.elim (by
          cases ty <;> simp [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v] at h <;> omega)
      | rule3 => rename_i h; exact ⟨_, by simpa [hv] using h.2⟩
      | rule4 => rename_i th h; exact False.elim (by
          cases th <;> simp [THM_TYPE, hv] at h)
    | rule2 =>
      rename_i x g hk1 hk2 hdo
      exfalso
      have hn : ¬ ∃ o vs, v = Conv o vs := by
        intro hg
        cases x <;> simp [do_partial_app] at hdo
        split at hdo <;> simp_all
      exact hn ⟨_, _, hv⟩
  · exfalso
    have hn := hrest.2 tag 42 pos rfl
    exact hn (by simp [kernel_types, IN, INSERT, EMPTY])

/- HOL4: v_ok ctxt v ∧ TYPE_TYPE_HEAD v ⇒ ∃ty. TYPE_TYPE ty v -/
theorem v_ok_TYPE_TYPE_HEAD (ctxt : List update) (v : semanticPrimitives.v) :
    v_ok ctxt v ∧ TYPE_TYPE_HEAD v → ∃ ty, TYPE_TYPE ty v := by
  rintro ⟨hok, ⟨tag, pos, vs, hv⟩⟩
  rw [hv] at hok
  have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp tag 41 pos)) (vs := vs)
    (env := default) (n := default) (x := default) (f := default) (lit := default)
    (b := default) (loc := default) (ns := default)).1
  rw [hvdef] at hok
  rcases hok with hk | hrest
  · cases hk with
    | rule1 =>
      rename_i a
      cases a with
      | rule1 =>
        rename_i hin
        exact False.elim (candle_kernel_vals.Conv_NOT_IN_kernel_funs _ _ (by simpa [hv] using hin))
      | rule2 => rename_i h; exact ⟨_, by simpa [hv] using h.2⟩
      | rule3 => rename_i tm h; exact False.elim (by
          cases tm <;> simp [TERM_TYPE, hv] at h)
      | rule4 => rename_i th h; exact False.elim (by
          cases th <;> simp [THM_TYPE, hv] at h)
    | rule2 =>
      rename_i x g hk1 hk2 hdo
      exfalso
      have hn : ¬ ∃ o vs, v = Conv o vs := by
        intro hg
        cases x <;> simp [do_partial_app] at hdo
        split at hdo <;> simp_all
      exact hn ⟨_, _, hv⟩
  · exfalso
    have hn := hrest.2 tag 41 pos rfl
    exact hn (by simp [kernel_types, IN, INSERT, EMPTY])

/- HOL4: v_ok ctxt v ∧ (∀v. v_ok ctxt v ∧ A_HEAD v ⇒ ∃a. A a v) ∧ LIST_TYPE_HEAD A_HEAD v ⇒ ∃tms. LIST_TYPE A tms v -/
theorem v_ok_LIST_TYPE_HEAD {α : Type} (ctxt : List update) (v : semanticPrimitives.v) (A_HEAD : semanticPrimitives.v → Prop) (A : α → semanticPrimitives.v → Prop) :
    v_ok ctxt v ∧ (∀ (v : semanticPrimitives.v), v_ok ctxt v ∧ A_HEAD v → ∃ a, A a v) ∧ LIST_TYPE_HEAD A_HEAD v →
      ∃ tms, LIST_TYPE A tms v := by
  rintro ⟨hok, hex, hhead⟩
  rcases hhead with ⟨ls, hls⟩
  have child_ok : ∀ (w x y : semanticPrimitives.v),
      v_ok ctxt w → w = Conv (some (TypeStamp (mlstring.mlit "::") 1 1)) [x, y] →
        v_ok ctxt x ∧ v_ok ctxt y := by
    intro w x y hw hwy
    rw [hwy] at hw
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp (mlstring.mlit "::") 1 1)) (vs := [x, y])
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hw
    rcases hw with hk | hr
    · exact False.elim (by
        rcases kernel_vals_Conv ctxt (TypeStamp (mlstring.mlit "::") 1 1) [x, y] hk with ⟨tag, m, pos, hs, hm⟩
        simp_all [kernel_types, IN, INSERT, EMPTY]
        omega)
    · simpa [EVERY] using hr.1
  induction ls generalizing v with
  | nil =>
    simp only [LIST_TYPE] at hls
    exact ⟨[], hls⟩
  | cons u us ih =>
    simp only [LIST_TYPE] at hls
    rcases hls with ⟨x, y, hv, hxu, hys⟩
    have hxy := child_ok v x y hok hv
    obtain ⟨a, ha⟩ := hex x ⟨hxy.1, by simpa [K] using hxu⟩
    have htail : ∃ ts, LIST_TYPE A ts y := ih y hxy.2 hys
    rcases htail with ⟨ts, hts⟩
    exact ⟨a :: ts, ⟨x, y, hv, ha, hts⟩⟩

/- HOL4: v_ok ctxt v ∧ LIST_TYPE_HEAD TERM_TYPE_HEAD v ⇒ ∃tms. LIST_TYPE TERM_TYPE tms v -/
theorem v_ok_LIST_TERM_TYPE_HEAD (ctxt : List update) (v : semanticPrimitives.v) :
    v_ok ctxt v ∧ LIST_TYPE_HEAD TERM_TYPE_HEAD v → ∃ tms, LIST_TYPE TERM_TYPE tms v := by
  rintro ⟨hok, hhead⟩
  apply v_ok_LIST_TYPE_HEAD ctxt v TERM_TYPE_HEAD TERM_TYPE
  exact ⟨hok, by
    intro w hw
    exact v_ok_TERM_TYPE_HEAD ctxt w hw, hhead⟩

/- HOL4: v_ok ctxt v ∧ LIST_TYPE_HEAD THM_TYPE_HEAD v ⇒ ∃ths. LIST_TYPE THM_TYPE ths v -/
theorem v_ok_LIST_THM_TYPE_HEAD (ctxt : List update) (v : semanticPrimitives.v) :
    v_ok ctxt v ∧ LIST_TYPE_HEAD THM_TYPE_HEAD v → ∃ ths, LIST_TYPE THM_TYPE ths v := by
  rintro ⟨hok, hhead⟩
  apply v_ok_LIST_TYPE_HEAD ctxt v THM_TYPE_HEAD THM_TYPE
  exact ⟨hok, by
    intro w hw
    exact v_ok_THM_TYPE_HEAD ctxt w hw, hhead⟩

/- HOL4: v_ok ctxt v ∧ (∀v. v_ok ctxt v ∧ A_HEAD v ⇒ ∃a. A a v) ∧ (∀v. v_ok ctxt v ∧ B_HEAD v ⇒ ∃b. B b v) ∧
  PAIR_TYPE_HEAD A_HEAD B_HEAD v ⇒
  ∃p. PAIR_TYPE A B p v -/
theorem v_ok_PAIR_TYPE_HEAD {α β : Type} [Nonempty α] [Nonempty β] (ctxt : List update) (v : semanticPrimitives.v) (A_HEAD : semanticPrimitives.v → Prop) (A : α → semanticPrimitives.v → Prop) (B_HEAD : semanticPrimitives.v → Prop) (B : β → semanticPrimitives.v → Prop) :
    v_ok ctxt v ∧
        (∀ (v : semanticPrimitives.v), v_ok ctxt v ∧ A_HEAD v → ∃ a, A a v) ∧
          (∀ (v : semanticPrimitives.v), v_ok ctxt v ∧ B_HEAD v → ∃ b, B b v) ∧ PAIR_TYPE_HEAD A_HEAD B_HEAD v →
      ∃ p, PAIR_TYPE A B p v := by
  rintro ⟨hok, hexA, hexB, hpair⟩
  rcases hpair with ⟨x, y, hv, hax, hby⟩
  have hchildren : v_ok ctxt x ∧ v_ok ctxt y := by
    rw [hv] at hok
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := none) (vs := [x, y])
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hok
    rcases hok with hk | hr
    · exact False.elim (kernel_vals_Conv_NONE ctxt [x, y] hk)
    · simpa [EVERY] using hr.1
  obtain ⟨a, ha⟩ := hexA x ⟨hchildren.1, by simpa [K] using hax⟩
  obtain ⟨b, hb⟩ := hexB y ⟨hchildren.2, by simpa [K] using hby⟩
  exact ⟨(a, b), x, y, hv, ha, hb⟩

/- HOL4: v_ok ctxt v ∧ (∀v. v_ok ctxt v ∧ A_HEAD v ⇒ ∃a. A a v) ∧ (∀v. v_ok ctxt v ∧ B_HEAD v ⇒ ∃b. B b v) ∧
  LIST_TYPE_HEAD (PAIR_TYPE_HEAD A_HEAD B_HEAD) v ⇒
  ∃ls. LIST_TYPE (PAIR_TYPE A B) ls v -/
theorem v_ok_LIST_PAIR_TYPE_HEAD {α β : Type} (ctxt : List update) (v : semanticPrimitives.v) (A_HEAD : semanticPrimitives.v → Prop) (A : α → semanticPrimitives.v → Prop) (B_HEAD : semanticPrimitives.v → Prop) (B : β → semanticPrimitives.v → Prop) :
    v_ok ctxt v ∧
        (∀ (v : semanticPrimitives.v), v_ok ctxt v ∧ A_HEAD v → ∃ a, A a v) ∧
          (∀ (v : semanticPrimitives.v), v_ok ctxt v ∧ B_HEAD v → ∃ b, B b v) ∧
            LIST_TYPE_HEAD (PAIR_TYPE_HEAD A_HEAD B_HEAD) v →
      ∃ ls, LIST_TYPE (PAIR_TYPE A B) ls v := by
  rintro ⟨hok, hexA, hexB, hhead⟩
  apply v_ok_LIST_TYPE_HEAD ctxt v (PAIR_TYPE_HEAD A_HEAD B_HEAD) (PAIR_TYPE A B)
  refine ⟨hok, ?_, hhead⟩
  intro w hw
  rcases hw with ⟨hwok, hwhead⟩
  rcases hwhead with ⟨x, y, hv, hax, hby⟩
  have hchildren : v_ok ctxt x ∧ v_ok ctxt y := by
    rw [hv] at hwok
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := none) (vs := [x, y])
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hwok
    rcases hwok with hk | hr
    · exact False.elim (kernel_vals_Conv_NONE ctxt [x, y] hk)
    · simpa [EVERY] using hr.1
  obtain ⟨a, ha⟩ := hexA x ⟨hchildren.1, by simpa [K] using hax⟩
  obtain ⟨b, hb⟩ := hexB y ⟨hchildren.2, by simpa [K] using hby⟩
  exact ⟨(a, b), x, y, hv, ha, hb⟩

/- HOL4: v_ok ctxt v ∧ TYPE_TYPE ty v ⇒ TYPE ctxt ty -/
theorem v_ok_TYPE (ctxt : List update) (v : semanticPrimitives.v) (ty : type) :
    v_ok ctxt v ∧ TYPE_TYPE ty v → TYPE ctxt ty := by
  rintro ⟨hok, hty⟩
  have hconv : ∃ tag pos vs, v = Conv (some (TypeStamp tag 41 pos)) vs := by
    cases ty with
    | Tyvar n => exact ⟨_, 0, _, by simpa [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v] using hty⟩
    | Tyapp n ts => exact ⟨_, 1, _, by simpa [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v] using hty⟩
  have hi : inferred ctxt v := by
    rcases hconv with ⟨tag, pos, vs, hv⟩
    rw [hv] at hok
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp tag 41 pos)) (vs := vs)
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hok
    rcases hok with hk | hrest
    · cases hk with
      | rule1 =>
        rename_i a
        cases a with
        | rule1 =>
          rename_i hin
          exfalso
          apply candle_kernel_vals.Conv_NOT_IN_kernel_funs (some (TypeStamp tag 41 pos)) vs
          simpa [hv] using hin
        | rule2 => rename_i h; simpa [hv] using inferred.rule2 _ _ _ h
        | rule3 => rename_i h; simpa [hv] using inferred.rule3 _ _ _ h
        | rule4 => rename_i h; simpa [hv] using inferred.rule4 _ _ _ h
      | rule2 =>
        rename_i x g hk1 hk2 hdo
        exfalso
        have hn : ¬ ∃ o vs, v = Conv o vs := by
          intro hg
          cases x <;> simp [do_partial_app] at hdo
          split at hdo <;> simp_all
        exact hn ⟨_, _, hv⟩
    · exfalso
      have hn := hrest.2 tag 41 pos rfl
      exact hn (by simp [kernel_types, IN, INSERT, EMPTY])
  exact candle_kernel_vals.TYPE_from_TYPE_TYPE ctxt v ty ⟨hi, hty⟩

/- HOL4: v_ok ctxt v ∧ TERM_TYPE tm v ⇒ TERM ctxt tm -/
theorem v_ok_TERM (ctxt : List update) (v : semanticPrimitives.v) (tm : term) :
    v_ok ctxt v ∧ TERM_TYPE tm v → TERM ctxt tm := by
  rintro ⟨hok, htm⟩
  have hconv : ∃ tag pos vs, v = Conv (some (TypeStamp tag 42 pos)) vs := by
    cases tm <;> simp [TERM_TYPE] at htm
    all_goals rcases htm with ⟨a, b, hv, _, _⟩; exact ⟨_, _, _, hv⟩
  have hi : inferred ctxt v := by
    rcases hconv with ⟨tag, pos, vs, hv⟩
    rw [hv] at hok
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp tag 42 pos)) (vs := vs)
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hok
    rcases hok with hk | hrest
    · cases hk with
      | rule1 =>
        rename_i a
        cases a with
        | rule1 =>
          rename_i hin
          exfalso
          apply candle_kernel_vals.Conv_NOT_IN_kernel_funs (some (TypeStamp tag 42 pos)) vs
          simpa [hv] using hin
        | rule2 => rename_i h; simpa [hv] using inferred.rule2 _ _ _ h
        | rule3 => rename_i h; simpa [hv] using inferred.rule3 _ _ _ h
        | rule4 => rename_i h; simpa [hv] using inferred.rule4 _ _ _ h
      | rule2 =>
        rename_i x g hk1 hk2 hdo
        exfalso
        have hn : ¬ ∃ o vs, v = Conv o vs := by
          intro hg
          cases x <;> simp [do_partial_app] at hdo
          split at hdo <;> simp_all
        exact hn ⟨_, _, hv⟩
    · exfalso
      have hn := hrest.2 tag 42 pos rfl
      exact hn (by simp [kernel_types, IN, INSERT, EMPTY])
  exact candle_kernel_vals.TERM_from_TERM_TYPE ctxt v tm ⟨hi, htm⟩

/- HOL4: v_ok ctxt v ∧ THM_TYPE th v ⇒ THM ctxt th -/
theorem v_ok_THM (ctxt : List update) (v : semanticPrimitives.v) (th : thm) :
    v_ok ctxt v ∧ THM_TYPE th v → THM ctxt th := by
  rintro ⟨hok, hth⟩
  have hconv : ∃ tag pos vs, v = Conv (some (TypeStamp tag 43 pos)) vs := by
    cases th with
    | Sequent l t => simp [THM_TYPE] at hth; rcases hth with ⟨a, b, hv, _, _⟩; exact ⟨_, _, _, hv⟩
  have hi : inferred ctxt v := by
    rcases hconv with ⟨tag, pos, vs, hv⟩
    rw [hv] at hok
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp tag 43 pos)) (vs := vs)
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hok
    rcases hok with hk | hrest
    · cases hk with
      | rule1 =>
        rename_i a
        cases a with
        | rule1 =>
          rename_i hin
          exfalso
          apply candle_kernel_vals.Conv_NOT_IN_kernel_funs (some (TypeStamp tag 43 pos)) vs
          simpa [hv] using hin
        | rule2 => rename_i h; simpa [hv] using inferred.rule2 _ _ _ h
        | rule3 => rename_i h; simpa [hv] using inferred.rule3 _ _ _ h
        | rule4 => rename_i h; simpa [hv] using inferred.rule4 _ _ _ h
      | rule2 =>
        rename_i x g hk1 hk2 hdo
        exfalso
        have hn : ¬ ∃ o vs, v = Conv o vs := by
          intro hg
          cases x <;> simp [do_partial_app] at hdo
          split at hdo <;> simp_all
        exact hn ⟨_, _, hv⟩
    · exfalso
      have hn := hrest.2 tag 43 pos rfl
      exact hn (by simp [kernel_types, IN, INSERT, EMPTY])
  exact candle_kernel_vals.THM_from_THM_TYPE ctxt v th ⟨hi, hth⟩

/- HOL4: (∀x v. A_TYPE x v ∧ v_ok ctxt v ⇒ A ctxt x) ⇒ ∀ls v. LIST_TYPE A_TYPE ls v ∧ v_ok ctxt v ⇒ EVERY (A ctxt) ls -/
theorem v_ok_LIST {α : Type} [Nonempty α] (A_TYPE : α → v → Prop) (ctxt : List update) (A : List update → α → Prop) :
    (∀ (x : α) (v : v), A_TYPE x v ∧ v_ok ctxt v → A ctxt x) →
      ∀ (ls : List α) (v : v), LIST_TYPE A_TYPE ls v ∧ v_ok ctxt v → EVERY (A ctxt) ls := by
  intro hA ls w h
  have child_ok : ∀ (w x y : semanticPrimitives.v),
      v_ok ctxt w → w = Conv (some (TypeStamp (mlstring.mlit "::") 1 1)) [x, y] →
        v_ok ctxt x ∧ v_ok ctxt y := by
    intro w x y hw hwy
    rw [hwy] at hw
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := some (TypeStamp (mlstring.mlit "::") 1 1)) (vs := [x, y])
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hw
    rcases hw with hk | hr
    · exact False.elim (by
        rcases kernel_vals_Conv ctxt (TypeStamp (mlstring.mlit "::") 1 1) [x, y] hk with ⟨tag, m, pos, hs, hm⟩
        simp_all [kernel_types, IN, INSERT, EMPTY]
        omega)
    · simpa [EVERY] using hr.1
  induction ls generalizing w with
  | nil => simp [LIST_TYPE, EVERY] at h ⊢
  | cons x xs ih =>
    rcases h with ⟨hlist, hw⟩
    simp only [LIST_TYPE] at hlist
    rcases hlist with ⟨y, z, hv, hxy, hrest⟩
    have hyz := child_ok w y z hw hv
    have hx := hA x y ⟨hxy, hyz.1⟩
    have htail := ih z ⟨hrest, hyz.2⟩
    simpa [EVERY] using And.intro hx htail

/- HOL4: ∀tms v ctxt. LIST_TYPE TERM_TYPE tms v ∧ v_ok ctxt v ⇒ EVERY (TERM ctxt) tms -/
theorem v_ok_LIST_TERM (tms : List term) (v : semanticPrimitives.v) (ctxt : List update) :
    LIST_TYPE TERM_TYPE tms v ∧ v_ok ctxt v → EVERY (TERM ctxt) tms := by
  intro h
  exact v_ok_LIST TERM_TYPE ctxt (fun c tm => TERM c tm)
    (fun x w hx => v_ok_TERM ctxt w x ⟨hx.2, hx.1⟩) tms v h

/- HOL4: ∀ths v ctxt. LIST_TYPE THM_TYPE ths v ∧ v_ok ctxt v ⇒ EVERY (THM ctxt) ths -/
theorem v_ok_LIST_THM (ths : List thm) (v : semanticPrimitives.v) (ctxt : List update) :
    LIST_TYPE THM_TYPE ths v ∧ v_ok ctxt v → EVERY (THM ctxt) ths := by
  intro h
  exact v_ok_LIST THM_TYPE ctxt (fun c th => THM c th)
    (fun x w hx => v_ok_THM ctxt w x ⟨hx.2, hx.1⟩) ths v h

/- HOL4: ∀tms v ctxt. LIST_TYPE TYPE_TYPE tms v ∧ v_ok ctxt v ⇒ EVERY (TYPE ctxt) tms -/
theorem v_ok_LIST_TYPE (tms : List type) (v : semanticPrimitives.v) (ctxt : List update) :
    LIST_TYPE TYPE_TYPE tms v ∧ v_ok ctxt v → EVERY (TYPE ctxt) tms := by
  intro h
  exact v_ok_LIST TYPE_TYPE ctxt (fun c ty => TYPE c ty)
    (fun x w hx => v_ok_TYPE ctxt w x ⟨hx.2, hx.1⟩) tms v h

/- HOL4: (∀x v. A_TYPE x v ∧ v_ok ctxt v ⇒ A ctxt x) ∧ (∀x v. B_TYPE x v ∧ v_ok ctxt v ⇒ B ctxt x) ∧
  PAIR_TYPE A_TYPE B_TYPE x v ∧ v_ok ctxt v ⇒
  (λctxt p. A ctxt (FST p) ∧ B ctxt (SND p)) ctxt x -/
theorem v_ok_PAIR {α β : Type} [Nonempty α] [Nonempty β] (A_TYPE : α → v → Prop) (ctxt : List update) (A : List update → α → Prop) (B_TYPE : β → v → Prop) (B : List update → β → Prop) (x : α × β) (v : semanticPrimitives.v) :
    (∀ (x : α) (v : semanticPrimitives.v), A_TYPE x v ∧ v_ok ctxt v → A ctxt x) ∧
        (∀ (x : β) (v : semanticPrimitives.v), B_TYPE x v ∧ v_ok ctxt v → B ctxt x) ∧
          PAIR_TYPE A_TYPE B_TYPE x v ∧ v_ok ctxt v →
      (fun ctxt p => A ctxt (Prod.fst p) ∧ B ctxt (Prod.snd p)) ctxt x := by
  rintro ⟨hA, hB, hpair, hvok⟩
  rcases hpair with ⟨y, z, hv, hy, hz⟩
  have hchildren : v_ok ctxt y ∧ v_ok ctxt z := by
    rw [hv] at hvok
    have hvdef := (v_ok_def (ctxt := ctxt) (opt := none) (vs := [y, z])
      (env := default) (n := default) (x := default) (f := default) (lit := default)
      (b := default) (loc := default) (ns := default)).1
    rw [hvdef] at hvok
    rcases hvok with hk | hr
    · exact False.elim (kernel_vals_Conv_NONE ctxt [y, z] hk)
    · simpa [EVERY] using hr.1
  exact ⟨hA x.1 y ⟨hy, hchildren.1⟩, hB x.2 z ⟨hz, hchildren.2⟩⟩

/- HOL4: ∀xs xsv. (∀x v. A x v ∧ MEM x xs ⇒ perms_ok ps v) ∧ LIST_TYPE A xs xsv ⇒ perms_ok ps xsv -/
theorem LIST_TYPE_perms_ok {α : Type} [Nonempty α] (A : α → v → Prop) (ps : permission → Prop) (xs : List α) (xsv : v) :
    (∀ (x : α) (v : v), A x v ∧ MEM x xs → perms_ok ps v) ∧ LIST_TYPE A xs xsv → perms_ok ps xsv := by
  intro h
  induction xs generalizing xsv with
  | nil =>
    simp [LIST_TYPE] at h
    rw [h]
    apply perms_ok.rule1
    simp
  | cons x xs ih =>
    rcases h with ⟨hall, hlist⟩
    simp only [LIST_TYPE] at hlist
    rcases hlist with ⟨y, z, hv, hay, hrest⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact hall x _ ⟨hay, by simp⟩
    · apply ih _
      refine ⟨?_, hrest⟩
      intro a w haw
      exact hall a w ⟨haw.1, by simp [haw.2]⟩

/- HOL4: (∀x v. A x v ⇒ perms_ok ps v) ∧ (∀x v. B x v ⇒ perms_ok ps v) ∧ PAIR_TYPE A B x v ⇒ perms_ok ps v -/
theorem PAIR_TYPE_perms_ok {α β : Type} [Nonempty α] [Nonempty β] (A : α → v → Prop) (ps : permission → Prop) (B : β → v → Prop) (x : α × β) (v : semanticPrimitives.v) :
    (∀ (x : α) (v : semanticPrimitives.v), A x v → perms_ok ps v) ∧
        (∀ (x : β) (v : semanticPrimitives.v), B x v → perms_ok ps v) ∧ PAIR_TYPE A B x v →
      perms_ok ps v := by
  rintro ⟨hA, hB, ⟨y, z, hv, hy, hz⟩⟩
  rw [hv]
  apply perms_ok.rule1
  intro q hq
  simp at hq
  rcases hq with rfl | rfl
  · exact hA x.1 _ hy
  · exact hB x.2 _ hz

/- HOL4: ∀u v. UNIT_TYPE u v ⇒ perms_ok ps v -/
theorem UNIT_TYPE_perms_ok (ps : permission → Prop) (u : Unit) (v : semanticPrimitives.v) :
    UNIT_TYPE u v → perms_ok ps v := by
  intro h
  rw [h]
  apply perms_ok.rule1
  simp

/- HOL4: ∀s v. INT s v ⇒ perms_ok ps v -/
theorem INT_perms_ok (ps : permission → Prop) (s : Int) (v : semanticPrimitives.v) : INT s v → perms_ok ps v := by
  intro h
  rw [h]
  exact perms_ok.rule5 ps _

/- HOL4: ∀s v. NUM s v ⇒ perms_ok ps v -/
theorem NUM_perms_ok (ps : permission → Prop) (s : Nat) (v : semanticPrimitives.v) : NUM s v → perms_ok ps v := by
  intro h
  rw [h]
  exact perms_ok.rule5 ps _

/- HOL4: ∀s v. STRING_TYPE s v ⇒ perms_ok ps v -/
theorem STRING_TYPE_perms_ok (ps : permission → Prop) (s : mlstring) (v : semanticPrimitives.v) :
    STRING_TYPE s v → perms_ok ps v := by
  intro h
  rw [h]
  exact perms_ok.rule5 ps _

/- HOL4: ∀ty v. TYPE_TYPE ty v ⇒ perms_ok ps v -/
theorem TYPE_TYPE_perms_ok (ps : permission → Prop) (ty : type) (v : semanticPrimitives.v) :
    TYPE_TYPE ty v → perms_ok ps v := by
  let rec go (s : Sum type (List type)) :
      perms_ok ps (match s with
        | Sum.inl t => ml_hol_kernel_funsProg.TYPE_v t
        | Sum.inr xs => ml_translator.LIST_v id (xs.map ml_hol_kernel_funsProg.TYPE_v)) := by
    cases s with
    | inl ty =>
      cases ty with
      | Tyvar n =>
        simp [ml_hol_kernel_funsProg.TYPE_v]
        apply perms_ok.rule1
        intro q hq
        simp at hq
        rcases hq with rfl
        exact perms_ok.rule5 ps _
      | Tyapp n ts =>
        simp [ml_hol_kernel_funsProg.TYPE_v]
        apply perms_ok.rule1
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact perms_ok.rule5 ps _
        · exact go (Sum.inr ts)
    | inr xs =>
      cases xs with
      | nil => simp [ml_translator.LIST_v]; apply perms_ok.rule1; simp
      | cons t ts =>
        simp [ml_translator.LIST_v]
        apply perms_ok.rule1
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact go (Sum.inl t)
        · exact go (Sum.inr ts)
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega
  intro h
  exact h ▸ go (Sum.inl ty)

/- HOL4: ∀tm v. TERM_TYPE tm v ⇒ perms_ok ps v -/
theorem TERM_TYPE_perms_ok (ps : permission → Prop) (tm : term) (v : semanticPrimitives.v) :
    TERM_TYPE tm v → perms_ok ps v := by
  let rec go (s : Sum term (List term)) :
      match s with
      | Sum.inl t => ∀ w, TERM_TYPE t w → perms_ok ps w
      | Sum.inr xs => ∀ w, LIST_TYPE TERM_TYPE xs w → perms_ok ps w := by
    cases s with
    | inl tm =>
      cases tm with
      | Var n ty | Const n ty =>
        intro w h
        rcases h with ⟨a, b, hv, hs, ht⟩
        rw [hv]
        apply perms_ok.rule1
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact STRING_TYPE_perms_ok ps _ _ hs
        · exact TYPE_TYPE_perms_ok ps ty _ ht
      | Comb a b | Abs a b =>
        intro w h
        rcases h with ⟨x, y, hv, ha, hb⟩
        rw [hv]
        apply perms_ok.rule1
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact go (Sum.inl a) _ ha
        · exact go (Sum.inl b) _ hb
    | inr xs =>
      cases xs with
      | nil =>
        intro w h
        simp [LIST_TYPE] at h
        rw [h]
        apply perms_ok.rule1
        simp
      | cons t ts =>
        intro w h
        rcases h with ⟨a, b, hv, ha, hb⟩
        rw [hv]
        apply perms_ok.rule1
        intro q hq
        simp at hq
        rcases hq with rfl | rfl
        · exact go (Sum.inl t) _ ha
        · exact go (Sum.inr ts) _ hb
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega
  exact go (Sum.inl tm) v

/- HOL4: ∀th v. THM_TYPE th v ⇒ perms_ok ps v -/
theorem THM_TYPE_perms_ok (ps : permission → Prop) (th : thm) (v : semanticPrimitives.v) :
    THM_TYPE th v → perms_ok ps v := by
  cases th with
  | Sequent l t =>
    intro h
    rcases h with ⟨a, b, hv, hl, ht⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · apply LIST_TYPE_perms_ok TERM_TYPE ps l _
      refine ⟨(fun x w hx => TERM_TYPE_perms_ok ps x w hx.1), hl⟩
    · exact TERM_TYPE_perms_ok ps t _ ht

/- HOL4: ∀tm v. LIST_TYPE TERM_TYPE tm v ⇒ perms_ok ps v -/
theorem LIST_TERM_TYPE_perms_ok (ps : permission → Prop) (tm : List term) (v : semanticPrimitives.v) :
    LIST_TYPE TERM_TYPE tm v → perms_ok ps v := by
  intro h
  apply LIST_TYPE_perms_ok TERM_TYPE ps tm v
  refine ⟨(fun x w hx => TERM_TYPE_perms_ok ps x w hx.1), h⟩

/- HOL4: ∀tm v. LIST_TYPE TYPE_TYPE tm v ⇒ perms_ok ps v -/
theorem LIST_TYPE_TYPE_perms_ok (ps : permission → Prop) (tm : List type) (v : semanticPrimitives.v) :
    LIST_TYPE TYPE_TYPE tm v → perms_ok ps v := by
  intro h
  apply LIST_TYPE_perms_ok TYPE_TYPE ps tm v
  refine ⟨(fun x w hx => TYPE_TYPE_perms_ok ps x w hx.1), h⟩

/- HOL4: ∀tm v. LIST_TYPE THM_TYPE th v ⇒ perms_ok ps v -/
theorem LIST_TYPE_THM_perms_ok {α : Type} (th : List thm) (ps : permission → Prop) (tm : α) (v : semanticPrimitives.v) :
    LIST_TYPE THM_TYPE th v → perms_ok ps v := by
  intro h
  apply LIST_TYPE_perms_ok THM_TYPE ps th v
  refine ⟨(fun x w hx => THM_TYPE_perms_ok ps x w hx.1), h⟩

/- HOL4: ∀u v. UPDATE_TYPE u v ⇒ perms_ok ps v -/
theorem UPDATE_TYPE_perms_ok (ps : permission → Prop) (u : update) (v : semanticPrimitives.v) :
    UPDATE_TYPE u v → perms_ok ps v := by
  cases u with
  | ConstSpec ls tm =>
    intro h
    rcases h with ⟨a, b, hv, hl, ht⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · apply LIST_TYPE_perms_ok (PAIR_TYPE STRING_TYPE TERM_TYPE) ps ls _
      refine ⟨(fun p w hp => ?_), hl⟩
      exact PAIR_TYPE_perms_ok STRING_TYPE ps TERM_TYPE p w
        ⟨(fun _ _ h => STRING_TYPE_perms_ok ps _ _ h),
         (fun _ _ h => TERM_TYPE_perms_ok ps _ _ h), hp.1⟩
    · exact TERM_TYPE_perms_ok ps tm _ ht
  | TypeDefn name tm name0 name1 =>
    intro h
    rcases h with ⟨a, b, c, d, hv, ha, hb, hc, hd⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact STRING_TYPE_perms_ok ps _ _ ha
    · exact TERM_TYPE_perms_ok ps tm _ hb
    · exact STRING_TYPE_perms_ok ps _ _ hc
    · exact STRING_TYPE_perms_ok ps _ _ hd
  | NewType name n =>
    intro h
    rcases h with ⟨a, b, hv, ha, hb⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact STRING_TYPE_perms_ok ps _ _ ha
    · exact NUM_perms_ok ps _ _ hb
  | NewConst name ty =>
    intro h
    rcases h with ⟨a, b, hv, ha, hb⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact STRING_TYPE_perms_ok ps _ _ ha
    · exact TYPE_TYPE_perms_ok ps ty _ hb
  | NewAxiom tm =>
    intro h
    rcases h with ⟨a, hv, ha⟩
    rw [hv]
    apply perms_ok.rule1
    intro q hq
    simp at hq
    rcases hq with rfl
    exact TERM_TYPE_perms_ok ps tm _ ha

/- HOL4: v_ok ctxt (Conv (SOME stamp) vs) ⇒ EVERY (v_ok ctxt) vs -/
theorem v_ok_Conv_alt (ctxt : List update) (stamp : semanticPrimitives.stamp) (vs : List v) :
    v_ok ctxt (Conv (some stamp) vs) → EVERY (v_ok ctxt) vs := by
  let children_ok : semanticPrimitives.v → Prop := fun w =>
    match w with
    | Conv _ xs => EVERY (v_ok ctxt) xs
    | _ => True
  have list_type_generated : ∀ ts : List type,
      LIST_TYPE TYPE_TYPE ts (ml_translator.LIST_v id (ts.map ml_hol_kernel_funsProg.TYPE_v)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => exact ⟨_, _, rfl, rfl, ih⟩
  let rec type_good (s : Sum type (List type)) :
      match s with
      | Sum.inl ty => ∀ w, TYPE ctxt ty → TYPE_TYPE ty w → children_ok w
      | Sum.inr ts => ∀ w, (∀ t, t ∈ ts → TYPE ctxt t) → LIST_TYPE TYPE_TYPE ts w → v_ok ctxt w := by
    cases s with
    | inl ty =>
      cases ty with
      | Tyvar n =>
        intro w _ h
        simp [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v] at h
        subst w
        simp [children_ok, EVERY]
        exact STRING_TYPE_v_ok n _ ctxt rfl
      | Tyapp n ts =>
        intro w hctx h
        simp [TYPE_TYPE, ml_hol_kernel_funsProg.TYPE_v] at h
        rcases h with rfl
        have hrel := list_type_generated ts
        have hctx' := hctx
        simp [TYPE, holSyntax.type_ok] at hctx'
        have hall : ∀ t, t ∈ ts → TYPE ctxt t := by
          intro t ht
          have ht' := Aux.PartA.everyMem.mp hctx'.2 t ht
          simpa [TYPE] using ht'
        have hlist : v_ok ctxt (ml_translator.LIST_v id (ts.map ml_hol_kernel_funsProg.TYPE_v)) :=
          type_good (Sum.inr ts) _ hall hrel
        simp [children_ok, EVERY]
        exact ⟨STRING_TYPE_v_ok n _ ctxt rfl, hlist⟩
    | inr ts =>
      intro w hall h
      apply LIST_TYPE_v_ok ctxt TYPE_TYPE ts w
      refine ⟨h, ?_⟩
      apply Aux.PartA.everyMem.mpr
      intro t ht
      intro wt
      intro ht'
      exact TYPE_IMP_v_ok ctxt t wt ⟨hall t ht, ht'⟩
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega
  let rec term_good (s : Sum term (List term)) :
      match s with
      | Sum.inl tm => ∀ w, TERM ctxt tm → TERM_TYPE tm w → children_ok w
      | Sum.inr ts => ∀ w, (∀ t, t ∈ ts → TERM ctxt t) → LIST_TYPE TERM_TYPE ts w → v_ok ctxt w := by
    cases s with
    | inl tm =>
      cases tm with
      | Var n ty =>
        intro w hctx h
        rcases h with ⟨a, b, hw, hs, ht⟩
        subst w
        have hty : TYPE ctxt ty := by
          simpa [TERM, holSyntax.term_ok] using hctx
        simp [children_ok, EVERY]
        exact ⟨STRING_TYPE_v_ok n a ctxt hs, TYPE_IMP_v_ok ctxt ty b ⟨hty, ht⟩⟩
      | Const n ty =>
        intro w hctx h
        rcases h with ⟨a, b, hw, hs, ht⟩
        subst w
        rcases hctx with ⟨ty0, _, hty, _⟩
        have hty' : TYPE ctxt ty := by simpa [TERM, holSyntax.term_ok] using hty
        simp [children_ok, EVERY]
        exact ⟨STRING_TYPE_v_ok n a ctxt hs, TYPE_IMP_v_ok ctxt ty b ⟨hty', ht⟩⟩
      | Comb a b =>
        intro w hctx h
        rcases h with ⟨x, y, hw, ha, hb⟩
        subst w
        have hctx' := hctx
        simp [TERM, holSyntax.term_ok] at hctx'
        simp [children_ok, EVERY]
        exact ⟨TERM_IMP_v_ok ctxt a x ⟨hctx'.1, ha⟩,
          TERM_IMP_v_ok ctxt b y ⟨hctx'.2.1, hb⟩⟩
      | Abs a b =>
        intro w hctx h
        rcases h with ⟨x, y, hw, ha, hb⟩
        subst w
        rcases hctx with ⟨n, ty, rfl, hty, hbctx⟩
        have hac : TERM ctxt (holSyntax.term.Var n ty) := by simpa [TERM, holSyntax.term_ok] using hty
        simp [children_ok, EVERY]
        exact ⟨TERM_IMP_v_ok ctxt (holSyntax.term.Var n ty) x ⟨hac, ha⟩,
          TERM_IMP_v_ok ctxt b y ⟨hbctx, hb⟩⟩
    | inr ts =>
      intro w hall h
      apply LIST_TYPE_v_ok ctxt TERM_TYPE ts w
      refine ⟨h, ?_⟩
      apply Aux.PartA.everyMem.mpr
      intro t ht
      intro wt
      intro ht'
      exact TERM_IMP_v_ok ctxt t wt ⟨hall t ht, ht'⟩
  termination_by sizeOf s
  decreasing_by all_goals simp_wf; omega
  let thm_good (th : thm) (w : v) (hctx : THM ctxt th) (h : THM_TYPE th w) : children_ok w := by
    cases th with
    | Sequent ls tm =>
      rcases h with ⟨a, b, hw, hl, ht⟩
      subst w
      have hp := holSyntaxExtra.proves_term_ok (holSyntax.thyof ctxt, ls) tm hctx
      have hall : ∀ t, t ∈ tm :: ls → TERM ctxt t := by
        intro t ht'
        have ht'' := Aux.PartA.everyMem.mp hp.2 t ht'
        exact ht''.1
      simp [children_ok, EVERY]
      exact ⟨term_good (Sum.inr ls) a (fun t ht => hall t (by simp [ht])) hl,
        TERM_IMP_v_ok ctxt tm b ⟨hall tm (by simp), ht⟩⟩
  intro hv
  have hvdef := (v_ok_def (ctxt := ctxt) (opt := some stamp) (vs := vs)
    (env := default) (n := default) (x := default) (f := default) (lit := default)
    (b := default) (loc := default) (ns := default)).1
  rw [hvdef] at hv
  rcases hv with hk | hr
  · cases hk with
    | rule1 =>
      rename_i a
      cases a with
      | rule1 =>
        rename_i hfun
        exact False.elim ((candle_kernel_vals.Conv_NOT_IN_kernel_funs (some stamp) vs) hfun)
      | rule2 =>
        rename_i hty
        exact type_good (Sum.inl _) _ hty.1 hty.2
      | rule3 =>
        rename_i htm
        exact term_good (Sum.inl _) _ htm.1 htm.2
      | rule4 =>
        rename_i hth
        exact thm_good _ _ hth.1 hth.2
    | rule2 =>
      rename_i x g hk1 hk2 hdo
      exfalso
      have hn : ¬ ∃ o xs, Conv (some stamp) vs = Conv o xs := by
        intro h
        cases x <;> simp [do_partial_app] at hdo
        split at hdo <;> simp_all
      exact hn ⟨_, _, rfl⟩
  · exact hr.1

/- HOL4: ∀v w. sub_conv v w ⇒ v_ok ctxt w ⇒ v_ok ctxt v -/
theorem sub_conv_ok (ctxt : List update) (v : semanticPrimitives.v) (w : semanticPrimitives.v) :
    sub_conv v w → v_ok ctxt w → v_ok ctxt v := by
  intro hsub hw
  cases hsub with
  | rule1 =>
    rename_i cn vs hmem
    cases cn with
    | none =>
      have hvdef := (v_ok_def (ctxt := ctxt) (opt := none) (vs := vs)
        (env := default) (n := default) (x := default) (f := default) (lit := default)
        (b := default) (loc := default) (ns := default)).1
      rw [hvdef] at hw
      rcases hw with hk | hr
      · exact False.elim (kernel_vals_Conv_NONE ctxt vs hk)
      · exact (Aux.PartA.everyMem.mp hr.1) v hmem
    | some stamp =>
      exact (Aux.PartA.everyMem.mp (v_ok_Conv_alt ctxt stamp vs hw)) v hmem

end candle_prover_inv
