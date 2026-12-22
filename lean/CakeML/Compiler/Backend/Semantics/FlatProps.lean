import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.Semantics.FlatSem
import CakeML.Prelude.PrefixLub
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Prelude.BagOrder
import CakeML.Aux.M4PartA.Patterns
import CakeML.Aux.M4PartA.Monotone
import CakeML.Aux.M4PartA.Effects
import CakeML.Aux.M4PartA.Replay
import CakeML.Aux.M4PartA.Limits

open Classical
noncomputable section
namespace flatProps
open HOL flatLang flatSem backend_common ffi
open ast (varN)
open semanticPrimitives (store_v result Rval Rerr Rraise Rabort Rtype_error
  Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

variable {κ κ' φ : Type}

/- HOL4: bind_locals_list ts ks = list$MAP2 (λt x. (flatLang$Var_local t x)) ts ks -/
def bind_locals_list (ts : List tra) (ks : List varN) := MAP2 Var_local ts ks

/- HOL4: eval_sim ffi pe ds1 ds2 ec ec2 rel allow_fail =
    !k res1 s2.
      evaluate_decs (initial_state ffi k ec pe) ds1 =
        (s2, res1) /\
      (allow_fail \/ res1 <> SOME (Rabort Rtype_error)) /\
      rel ds1 ds2
      ==>
      ?ck res2 t2.
        evaluate_decs (initial_state ffi (k + ck) ec2 pe) ds2 =
          (t2, res2) /\
        s2.ffi = t2.ffi /\
        (res1 = NONE ==> res2 = NONE) /\
        (!v. res1 = SOME (Rraise v) ==> ?v1. res2 = SOME (Rraise v1)) /\
        (!a. res1 = SOME (Rabort a) ==> res2 = SOME (Rabort a)) -/
def eval_sim (io : ffi_state φ) (pe : Nat → Nat → Prop) (ds1 ds2 : List exp)
    (ec : install_config κ) (ec2 : install_config κ') (rel : List exp → List exp → Prop)
    (allow_fail : Prop) : Prop :=
  ∀ k res1 s2, evaluate_decs (initial_state io k ec pe) ds1 = (s2, res1) ∧
    (allow_fail ∨ res1 ≠ some (Rabort Rtype_error)) ∧ rel ds1 ds2 →
    ∃ ck res2 t2, evaluate_decs (initial_state io (k + ck) ec2 pe) ds2 = (t2, res2) ∧
      s2.ffi = t2.ffi ∧ (res1 = none → res2 = none) ∧
      (∀ x, res1 = some (Rraise x) → ∃ y, res2 = some (Rraise y)) ∧
      (∀ a, res1 = some (Rabort a) → res2 = some (Rabort a))

/- HOL4: op_gbag (GlobalVarInit n) = BAG_INSERT n {||} /\
  op_gbag _ = {||} -/
def op_gbag : op → bag Nat
  | GlobalVarInit n => BAG_INSERT n EMPTY_BAG
  | _ => EMPTY_BAG

namespace Aux
theorem row_sizes (ps : List (pat × exp)) :
    sizeOf (MAP Prod.snd ps) ≤ sizeOf ps := by
  induction ps with
  | nil => simp [MAP]
  | cons p ps ih => cases p; simp [MAP] at *; omega

theorem fun_sizes (fs : List (varN × varN × exp)) :
    sizeOf (MAP (Prod.snd ∘ Prod.snd) fs) ≤ sizeOf fs := by
  induction fs with
  | nil => simp [MAP]
  | cons f fs ih =>
    obtain ⟨_, _, _⟩ := f
    simp [MAP] at *
    omega
end Aux

/- HOL4: (set_globals (Raise t e) = set_globals e) /\
  (set_globals (Handle t e pes) = set_globals e ⊎ elist_globals (MAP SND pes)) /\
  (set_globals (Con t id es) = elist_globals es) /\
  (set_globals (Fun t v e) = set_globals e) /\
  (set_globals (App t op es) = elist_globals es ⊎ op_gbag op) /\
  (set_globals (If t e1 e2 e3) =
    set_globals e1 ⊎ set_globals e2 ⊎ set_globals e3) /\
  (set_globals (Mat t e pes) = set_globals e ⊎ elist_globals (MAP SND pes)) /\
  (set_globals (Let t v e1 e2) = set_globals e1 ⊎ set_globals e2) /\
  (set_globals (Letrec t fs e) =
    set_globals e ⊎ elist_globals (MAP (SND o SND) fs)) /\
  (set_globals (Tick t e) = set_globals e) /\
  (set_globals _ = {||}) /\
  (elist_globals [] = {||}) /\
  (elist_globals (e::es) = set_globals e ⊎ elist_globals es) -/
mutual
def set_globals : exp → bag Nat
  | Raise _ e | Fun _ _ e | Tick _ e => set_globals e
  | Handle _ e ps | Mat _ e ps => BAG_UNION (set_globals e) (elist_globals (MAP Prod.snd ps))
  | Con _ _ es => elist_globals es
  | App _ o es => BAG_UNION (elist_globals es) (op_gbag o)
  | If _ x y z => BAG_UNION (BAG_UNION (set_globals x) (set_globals y)) (set_globals z)
  | Let _ _ x y => BAG_UNION (set_globals x) (set_globals y)
  | Letrec _ fs e => BAG_UNION (set_globals e) (elist_globals (MAP (Prod.snd ∘ Prod.snd) fs))
  | _ => EMPTY_BAG
termination_by e => sizeOf e
decreasing_by
  all_goals
    (try have hr := Aux.row_sizes ps)
    (try have hf := Aux.fun_sizes fs)
    simp_wf
    omega

/- HOL4: (elist_globals [] = {||}) /\
  (elist_globals (e::es) = set_globals e ⊎ elist_globals es) -/
def elist_globals : List exp → bag Nat
  | [] => EMPTY_BAG
  | e :: es => BAG_UNION (set_globals e) (elist_globals es)
termination_by es => sizeOf es
decreasing_by all_goals simp_wf; omega
end

/- HOL4: (esgc_free (Raise t e) <=> esgc_free e) /\
  (esgc_free (Handle t e pes) <=>
    esgc_free e /\ EVERY esgc_free (MAP SND pes)) /\
  (esgc_free (Con t id es) <=> EVERY esgc_free es) /\
  (esgc_free (Fun t v e) <=> set_globals e = {||}) /\
  (esgc_free (App t op es) <=> EVERY esgc_free es) /\
  (esgc_free (If t e1 e2 e3) <=>
    esgc_free e1 /\ esgc_free e2 /\ esgc_free e3) /\
  (esgc_free (Mat t e pes) <=> esgc_free e /\ EVERY esgc_free (MAP SND pes)) /\
  (esgc_free (Let t v e1 e2) <=> esgc_free e1 /\ esgc_free e2) /\
  (esgc_free (Letrec t fs e) <=>
    esgc_free e /\ elist_globals (MAP (SND o SND) fs) = {||}) /\
  (esgc_free (Tick t e) <=> esgc_free e) /\
  (esgc_free _ <=> T) -/
def esgc_free : exp → Prop
  | Raise _ e | Tick _ e => esgc_free e
  | Handle _ e ps | Mat _ e ps => esgc_free e ∧ ∀ p ∈ ps, esgc_free p.2
  | Con _ _ es | App _ _ es => ∀ e ∈ es, esgc_free e
  | Fun _ _ e => set_globals e = EMPTY_BAG
  | If _ x y z => esgc_free x ∧ esgc_free y ∧ esgc_free z
  | Let _ _ x y => esgc_free x ∧ esgc_free y
  | Letrec _ fs e => esgc_free e ∧ elist_globals (MAP (Prod.snd ∘ Prod.snd) fs) = EMPTY_BAG
  | _ => True
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: isClosure exp = (
    (?vs n x. exp = Closure vs n x) \/
    (?vs fs x. exp = Recclosure vs fs x)) -/
def isClosure (x : v) : Prop :=
  (∃ env n e, x = Closure env n e) ∨ ∃ env fs n, x = Recclosure env fs n

/- HOL4: (simple_basic_val_rel (Litv l) v = (v = Litv l)) /\
  (simple_basic_val_rel (Loc b i) v = (v = Loc b i)) /\
  (simple_basic_val_rel (Conv stmp vs1) v = (?vs2. v = Conv stmp vs2)) /\
  (simple_basic_val_rel (Vectorv vs1) v = (?vs2. v = Vectorv vs2)) /\
  (simple_basic_val_rel (Closure vs nm exp) v = F) /\
  (simple_basic_val_rel (Recclosure vs exps nm) v = F) -/
def simple_basic_val_rel : v → v → Prop
  | Litv l, y => y = Litv l
  | Loc b i, y => y = Loc b i
  | Conv c _, y => ∃ ys, y = Conv c ys
  | Vectorv _, y => ∃ ys, y = Vectorv ys
  | Closure .., _ | Recclosure .., _ => False

/- HOL4: v_container_xs (Litv _) = [] /\
  v_container_xs (Loc _ _) = [] /\
  v_container_xs (Conv _ vs) = vs /\
  v_container_xs (Vectorv vs) = vs /\
  v_container_xs (Closure vs nm exp) = [] /\
  v_container_xs (Recclosure vs exps nm) = [] -/
def v_container_xs : v → List v
  | Conv _ xs | Vectorv xs => xs
  | _ => []

/- HOL4: simple_val_rel vr = ((!v1 v2. (vr v1 v2 ==> isClosure v1 = isClosure v2))
    /\ (!v1 v2. ~ isClosure v1 ==> vr v1 v2 = (simple_basic_val_rel v1 v2
        /\ LIST_REL vr (v_container_xs v1) (v_container_xs v2)))) -/
def simple_val_rel (vr : v → v → Prop) : Prop :=
  (∀ x y, vr x y → isClosure x = isClosure y) ∧
  (∀ x y, ¬isClosure x → (vr x y ↔
    simple_basic_val_rel x y ∧ LIST_REL vr (v_container_xs x) (v_container_xs y)))

/- HOL4: simple_state_rel vr sr <=>
    (!s t. sr s t ==> LIST_REL (sv_rel vr) s.refs t.refs) /\
    (!s t srefs trefs. sr s t /\ LIST_REL (sv_rel vr) srefs trefs
        ==> sr (s with refs := srefs) (t with refs := trefs)) /\
    (!s t. sr s t ==> LIST_REL (OPTREL vr) s.globals t.globals) /\
    (!s t sglob tglob. sr s t /\ LIST_REL (OPTREL vr) sglob tglob
        ==> sr (s with globals := sglob) (t with globals := tglob)) /\
    (!s t. sr s t ==> s.ffi = t.ffi) /\
    (!s t sffi tffi. sr s t /\ sffi = tffi
        ==> sr (s with ffi := sffi) (t with ffi := tffi)) /\
    (!s t. sr s t ==> s.ptr_eq_oracle = t.ptr_eq_oracle) /\
    (!s t pe. sr s t
        ==> sr (s with ptr_eq_oracle := pe) (t with ptr_eq_oracle := pe)) -/
def simple_state_rel (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop) : Prop :=
  (∀ s t, sr s t → LIST_REL (sv_rel vr) s.refs t.refs) ∧
  (∀ s t xs ys, sr s t ∧ LIST_REL (sv_rel vr) xs ys →
    sr { s with refs := xs } { t with refs := ys }) ∧
  (∀ s t, sr s t → LIST_REL (OPTREL vr) s.globals t.globals) ∧
  (∀ s t xs ys, sr s t ∧ LIST_REL (OPTREL vr) xs ys →
    sr { s with globals := xs } { t with globals := ys }) ∧
  (∀ s t, sr s t → s.ffi = t.ffi) ∧
  (∀ s t a b, sr s t ∧ a = b → sr { s with ffi := a } { t with ffi := b }) ∧
  (∀ s t, sr s t → s.ptr_eq_oracle = t.ptr_eq_oracle) ∧
  (∀ s t pe, sr s t → sr { s with ptr_eq_oracle := pe } { t with ptr_eq_oracle := pe })

/- HOL4: evaluate_match env s v pes err_v =
    case pmatch_rows pes s v of
    | Match_type_error => (s, Rerr (Rabort Rtype_error))
    | No_match => (s, Rerr (Rraise err_v))
    | Match (env', p', e') =>
        if ALL_DISTINCT (pat_bindings p')
        then evaluate (env with v := env' ++ env.v) s [e']
        else (s, Rerr (Rabort Rtype_error)) -/
def evaluate_match (env : environment v) (s : state κ φ) (x : v) (pes : List (pat × exp)) (err_v : v) :=
  match pmatch_rows pes s x with
  | Match_type_error => (s, Rerr (Rabort Rtype_error))
  | No_match => (s, Rerr (Rraise err_v))
  | Match (bs, p, e) =>
    if ALL_DISTINCT (pat_bindings p) then evaluate ⟨bs ++ env.v⟩ s [e]
    else (s, Rerr (Rabort Rtype_error))

/- HOL4: store_v_vs (Varray vs) = vs /\
  store_v_vs (Refv v) = [v] /\
  store_v_vs (Thunk m v) = [v] /\
  store_v_vs (W8array xs) = [] -/
def store_v_vs {α : Type} : store_v α → List α
  | .Varray xs => xs
  | .Refv x | .Thunk _ x => [x]
  | .W8array _ => []

/- HOL4: result_vs (Rval xs) = xs /\
  result_vs (Rerr (Rraise x)) = [x] /\
  result_vs (Rerr (Rabort y)) = [] -/
def result_vs {α : Type} : result (List α) α → List α
  | Rval xs => xs
  | Rerr (Rraise x) => [x]
  | Rerr (Rabort _) => []

/- HOL4: (no_Mat (flatLang$Raise t e) <=> no_Mat e) /\
  (no_Mat (Lit t l) <=> T) /\
  (no_Mat (Var_local t v) <=> T) /\
  (no_Mat (Con t n es) <=> EVERY no_Mat es) /\
  (no_Mat (App t op es) <=> EVERY no_Mat es) /\
  (no_Mat (Fun t v e) <=> no_Mat e) /\
  (no_Mat (If t x1 x2 x3) <=> no_Mat x1 /\ no_Mat x2 /\ no_Mat x3) /\
  (no_Mat (Let t vo e1 e2) <=> no_Mat e1 /\ no_Mat e2) /\
  (no_Mat (Mat t e pes) <=> F) /\
  (no_Mat (Handle t e pes) <=> no_Mat e /\ EVERY no_Mat (MAP SND pes) /\
    (case pes of [(Pvar _, _)] => T | _ => F)) /\
  (no_Mat (Letrec t funs e) <=> EVERY no_Mat (MAP (SND o SND) funs) /\ no_Mat e) /\
  (no_Mat (Tick t e) <=> no_Mat e) -/
def no_Mat : exp → Prop
  | Raise _ e | Fun _ _ e | Tick _ e => no_Mat e
  | Lit .. | Var_local .. => True
  | Con _ _ es | App _ _ es => ∀ e ∈ es, no_Mat e
  | If _ x y z => no_Mat x ∧ no_Mat y ∧ no_Mat z
  | Let _ _ x y => no_Mat x ∧ no_Mat y
  | Mat .. => False
  | Handle _ e ps => no_Mat e ∧ (∀ p ∈ ps, no_Mat p.2) ∧
      (match ps with | [(Pvar _, _)] => True | _ => False)
  | Letrec _ fs e => (∀ f ∈ fs, no_Mat f.2.2) ∧ no_Mat e
termination_by e => sizeOf e
decreasing_by hol_decr

/- HOL4: no_Mat_decs [] = T /\
  no_Mat_decs (e::xs) = (no_Mat e /\ no_Mat_decs xs) -/
def no_Mat_decs : List exp → Prop
  | [] => True
  | e :: xs => no_Mat e ∧ no_Mat_decs xs

/- HOL4: mk_flat_install_conf cc co =
    <| compile := cc ; compile_oracle := co |> : 'c flatSem$install_config -/
def mk_flat_install_conf (cc : κ → List exp → Option (mlstring.mlstring × List word64 × κ))
    (co : Nat → κ × List exp) : install_config κ := ⟨cc, co⟩

/- HOL4: ∀c1 c2. ctor_same_type c1 c2 ⇔ OPTREL (inv_image $= SND) c1 c2 -/
theorem ctor_same_type_OPTREL {α β : Type} :
    ∀ c1 c2 : Option (α × β), ctor_same_type c1 c2 ↔ OPTREL (inv_image Eq Prod.snd) c1 c2 := by
  intro x y
  cases x <;> cases y <;> simp [ctor_same_type, OPTREL, inv_image]

/- HOL4: ∀ps. pats_bindings ps = FLAT (REVERSE (MAP (λp. pat_bindings p) ps)) -/
theorem pats_bindings_FLAT_MAP :
    ∀ ps, pats_bindings ps = FLAT (REVERSE (MAP (fun p => pat_bindings p) ps)) := by
  have flat (a b : List (List varN)) : FLAT (a ++ b) = FLAT a ++ FLAT b := by
    induction a <;> simp_all [FLAT]
  intro ps
  induction ps <;> simp_all [pats_bindings, FLAT, REVERSE, MAP, flat]

/- HOL4: (∀ ^st p v l ^st' res .
    pmatch st p v l = res ∧
    st.refs = st'.refs
  ⇒ pmatch st' p v l = res) ∧
  (∀ ^st p vs l ^st' res .
    pmatch_list st p vs l = res ∧
    st.refs = st'.refs
  ⇒ pmatch_list st' p vs l = res) -/
theorem pmatch_state :
    (∀ (st : state κ φ) p x l (st' : state κ' φ) res,
      pmatch st p x l = res ∧ st.refs = st'.refs → pmatch st' p x l = res) ∧
    (∀ (st : state κ φ) ps vs l (st' : state κ' φ) res,
      pmatch_list st ps vs l = res ∧ st.refs = st'.refs → pmatch_list st' ps vs l = res) := by
  constructor
  · rintro s p x bs t _ ⟨rfl, eq⟩
    have h := (Aux.M4PartA.pm_sim s t eq []).1 p x bs
    rw [List.append_nil] at h
    rw [← h]
    cases pmatch s p x bs <;> simp [semanticPrimitivesProps.map_match, C, APPEND]
  · rintro s p x bs t _ ⟨rfl, eq⟩
    have h := (Aux.M4PartA.pm_sim s t eq []).2 p x bs
    rw [List.append_nil] at h
    rw [← h]
    cases pmatch_list s p x bs <;> simp [semanticPrimitivesProps.map_match, C, APPEND]

/- HOL4: (! ^s p v env env' env''.
    pmatch s p v env = Match env'
    ⇒
    ?env''. env' = env'' ++ env ∧ MAP FST env'' = pat_bindings p) ∧
   (! ^s ps vs env env' env''.
    pmatch_list s ps vs env = Match env'
    ⇒
    ?env''. env' = env'' ++ env ∧ MAP FST env'' = pats_bindings ps) -/
theorem pmatch_extend {α β : Type} [Nonempty α] [Nonempty β] :
    (∀ (s : state κ φ) p x env env' (_env'' : α), pmatch s p x env = Match env' →
      ∃ env'', env' = env'' ++ env ∧ MAP Prod.fst env'' = pat_bindings p) ∧
    (∀ (s : state κ φ) ps vs env env' (_env'' : β), pmatch_list s ps vs env = Match env' →
      ∃ env'', env' = env'' ++ env ∧ MAP Prod.fst env'' = pats_bindings ps) := by
  exact ⟨fun s p x bs r _ => (Aux.M4PartA.pm_ext s).1 p x bs r,
    fun s ps xs bs r _ => (Aux.M4PartA.pm_ext s).2 ps xs bs r⟩

/- HOL4: (∀ ^s p v env r.
      flatSem$pmatch s p v env = Match r
      ⇒
      MAP FST r = pat_bindings p ++ MAP FST env) ∧
   ∀ ^s ps vs env r.
     flatSem$pmatch_list s ps vs env = Match r
     ⇒
     MAP FST r = pats_bindings ps ++ MAP FST env -/
theorem pmatch_bindings :
    (∀ (s : state κ φ) p x env r, pmatch s p x env = Match r →
      MAP Prod.fst r = pat_bindings p ++ MAP Prod.fst env) ∧
    ∀ (s : state κ φ) ps vs env r, pmatch_list s ps vs env = Match r →
      MAP Prod.fst r = pats_bindings ps ++ MAP Prod.fst env := by
  constructor
  · intro s p x bs r h
    obtain ⟨ys, rfl, hy⟩ := (Aux.M4PartA.pm_ext s).1 p x bs r h
    simp [← hy, MAP]
  · intro s p x bs r h
    obtain ⟨ys, rfl, hy⟩ := (Aux.M4PartA.pm_ext s).2 p x bs r h
    simp [← hy, MAP]

/- HOL4: ∀ ^s p v env r.
      flatSem$pmatch s p v env = Match r
      ⇒
      LENGTH r = LENGTH (pat_bindings p) + LENGTH env -/
theorem pmatch_length :
    ∀ (s : state κ φ) p x env r, pmatch s p x env = Match r →
      LENGTH r = LENGTH (pat_bindings p) + LENGTH env := by
  intro s p x bs r h
  simpa [MAP, LENGTH] using congrArg List.length (pmatch_bindings.1 s p x bs r h)

/- HOL4: (∀ ^s p v env env'. pmatch s p v env = Match env' ⇒
       ∀env. ∃env'. pmatch s p v env = Match env') ∧
    (∀ ^s ps vs env env'. pmatch_list s ps vs env = Match env' ⇒
       ∀env. ∃env'. pmatch_list s ps vs env = Match env') -/
theorem pmatch_any_match :
    (∀ (s : state κ φ) p x env env', pmatch s p x env = Match env' →
      ∀ env, ∃ env', pmatch s p x env = Match env') ∧
    (∀ (s : state κ φ) ps vs env env', pmatch_list s ps vs env = Match env' →
      ∀ env, ∃ env', pmatch_list s ps vs env = Match env') := by
  constructor
  · intro s p x bs r h ys
    have hb := (Aux.M4PartA.pm_sim s s rfl bs).1 p x []
    have hy := (Aux.M4PartA.pm_sim s s rfl ys).1 p x []
    rw [List.nil_append] at hb hy
    rw [← hb] at h
    rw [← hy]
    generalize pmatch s p x [] = a at h ⊢
    cases a <;> simp [semanticPrimitivesProps.map_match] at h ⊢
  · intro s p x bs r h ys
    have hb := (Aux.M4PartA.pm_sim s s rfl bs).2 p x []
    have hy := (Aux.M4PartA.pm_sim s s rfl ys).2 p x []
    rw [List.nil_append] at hb hy
    rw [← hb] at h
    rw [← hy]
    generalize pmatch_list s p x [] = a at h ⊢
    cases a <;> simp [semanticPrimitivesProps.map_match] at h ⊢

/- HOL4: (∀ ^s p v env. pmatch s p v env = No_match ⇒
       ∀env. pmatch s p v env = No_match) ∧
    (∀ ^s ps vs env. pmatch_list s ps vs env = No_match ⇒
       ∀env. pmatch_list s ps vs env = No_match) -/
theorem pmatch_any_no_match :
    (∀ (s : state κ φ) p x env, pmatch s p x env = No_match →
      ∀ env, pmatch s p x env = No_match) ∧
    (∀ (s : state κ φ) ps vs env, pmatch_list s ps vs env = No_match →
      ∀ env, pmatch_list s ps vs env = No_match) := by
  constructor
  · intro s p x bs h ys
    have hb := (Aux.M4PartA.pm_sim s s rfl bs).1 p x []
    have hy := (Aux.M4PartA.pm_sim s s rfl ys).1 p x []
    rw [List.nil_append] at hb hy
    rw [← hb] at h
    rw [← hy]
    generalize pmatch s p x [] = a at h ⊢
    cases a <;> simp [semanticPrimitivesProps.map_match] at h ⊢
  · intro s p x bs h ys
    have hb := (Aux.M4PartA.pm_sim s s rfl bs).2 p x []
    have hy := (Aux.M4PartA.pm_sim s s rfl ys).2 p x []
    rw [List.nil_append] at hb hy
    rw [← hb] at h
    rw [← hy]
    generalize pmatch_list s p x [] = a at h ⊢
    cases a <;> simp [semanticPrimitivesProps.map_match] at h ⊢

/- HOL4: (∀ ^s p v env. pmatch s p v env = Match_type_error ⇒
       ∀env. pmatch s p v env = Match_type_error) ∧
   (∀ ^s ps vs env. pmatch_list s ps vs env = Match_type_error ⇒
       ∀env. pmatch_list s ps vs env = Match_type_error) -/
theorem pmatch_any_match_error :
    (∀ (s : state κ φ) p x env, pmatch s p x env = Match_type_error →
      ∀ env, pmatch s p x env = Match_type_error) ∧
    (∀ (s : state κ φ) ps vs env, pmatch_list s ps vs env = Match_type_error →
      ∀ env, pmatch_list s ps vs env = Match_type_error) := by
  constructor
  · intro s p x bs h ys
    have hb := (Aux.M4PartA.pm_sim s s rfl bs).1 p x []
    have hy := (Aux.M4PartA.pm_sim s s rfl ys).1 p x []
    rw [List.nil_append] at hb hy
    rw [← hb] at h
    rw [← hy]
    generalize pmatch s p x [] = a at h ⊢
    cases a <;> simp [semanticPrimitivesProps.map_match] at h ⊢
  · intro s p x bs h ys
    have hb := (Aux.M4PartA.pm_sim s s rfl bs).2 p x []
    have hy := (Aux.M4PartA.pm_sim s s rfl ys).2 p x []
    rw [List.nil_append] at hb hy
    rw [← hb] at h
    rw [← hy]
    generalize pmatch_list s p x [] = a at h ⊢
    cases a <;> simp [semanticPrimitivesProps.map_match] at h ⊢

/- HOL4: ∀ps vs ^s env env'.
     pmatch_list s ps vs env = Match env' ⇒
     EVERY2 (λp v. ∀env. ∃env'. pmatch s p v env = Match env') ps vs -/
theorem pmatch_list_pairwise :
    ∀ ps vs (s : state κ φ) env env', pmatch_list s ps vs env = Match env' →
      LIST_REL (fun p x => ∀ env, ∃ env', pmatch s p x env = Match env') ps vs := by
  intro ps
  induction ps with
  | nil => intro vs s bs r h; cases vs <;> simp_all [pmatch_list, LIST_REL]
  | cons p ps ih =>
    intro vs s bs r h
    cases vs with
    | nil => contradiction
    | cons x xs =>
      rw [pmatch_list] at h
      split at h
      · contradiction
      · rename_i hp
        exact ⟨pmatch_any_match.1 s p x bs _ hp, ih _ _ _ _ h⟩
      · split at h <;> contradiction

/- HOL4: ∀p ps v vs ^s env.
      (pmatch_list s [] (SNOC v vs) env = Match_type_error) ∧
      (pmatch_list s (SNOC p ps) [] env = Match_type_error) -/
theorem pmatch_list_snoc_nil :
    ∀ p ps x vs (s : state κ φ) env,
      pmatch_list s [] (SNOC x vs) env = Match_type_error ∧
      pmatch_list s (SNOC p ps) [] env = Match_type_error := by
  intro p ps x vs s bs
  cases ps <;> cases vs <;> exact ⟨rfl, rfl⟩

/- HOL4: ∀ps vs ps' vs' s env. LENGTH ps = LENGTH vs ⇒
      pmatch_list s (ps ++ ps') (vs ++ vs') env =
      case pmatch_list s ps vs env of
      | Match env' => pmatch_list s ps' vs' env'
      | Match_type_error => Match_type_error
      | No_match =>
          case pmatch_list s ps' vs' env of
          | Match_type_error => Match_type_error
          | _ => No_match -/
theorem pmatch_list_append :
    ∀ (ps : List pat) (vs : List v) ps' vs' (s : state κ φ) env, LENGTH ps = LENGTH vs →
      pmatch_list s (ps ++ ps') (vs ++ vs') env =
        match pmatch_list s ps vs env with
        | Match env' => pmatch_list s ps' vs' env'
        | Match_type_error => Match_type_error
        | No_match =>
          match pmatch_list s ps' vs' env with
          | Match_type_error => Match_type_error
          | _ => No_match := by
  intro ps
  induction ps with
  | nil =>
    intro vs ps' vs' s bs h
    cases vs <;> simp_all [LENGTH, pmatch_list]
  | cons p ps ih =>
    intro vs ps' vs' s bs h
    cases vs with
    | nil => simp [LENGTH] at h
    | cons x xs =>
      simp only [LENGTH, List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, pmatch_list, ih xs ps' vs' s _ h]
      have herr (ys) : pmatch_list s ps' vs' ys = Match_type_error ↔
          pmatch_list s ps' vs' bs = Match_type_error :=
        ⟨fun e => pmatch_any_match_error.2 s _ _ _ e bs,
         fun e => pmatch_any_match_error.2 s _ _ _ e ys⟩
      cases pmatch s p x bs with
      | Match_type_error => rfl
      | Match ys =>
        simp only
        cases pmatch_list s ps xs ys <;> try rfl
        specialize herr ys
        cases ht : pmatch_list s ps' vs' ys <;> cases hu : pmatch_list s ps' vs' bs <;> try rfl
        all_goals simp [ht, hu] at herr ⊢
      | No_match =>
        cases pmatch_list s ps xs bs with
        | Match_type_error => rfl
        | No_match => cases pmatch_list s ps' vs' bs <;> rfl
        | Match ys =>
          specialize herr ys
          cases ht : pmatch_list s ps' vs' ys <;> cases hu : pmatch_list s ps' vs' bs <;> try rfl
          all_goals simp [ht, hu] at herr ⊢

/- HOL4: ∀ps vs p v ^s env. LENGTH ps = LENGTH vs ⇒
      pmatch_list s (SNOC p ps) (SNOC v vs) env =
      case pmatch_list s ps vs env of
      | Match env' => pmatch s p v env'
      | Match_type_error => Match_type_error
      | No_match =>
          case pmatch s p v env of
          | Match_type_error => Match_type_error
          | _ => No_match -/
theorem pmatch_list_snoc :
    ∀ ps vs p x (s : state κ φ) env, LENGTH ps = LENGTH vs →
      pmatch_list s (SNOC p ps) (SNOC x vs) env =
        match pmatch_list s ps vs env with
        | Match env' => pmatch s p x env'
        | Match_type_error => Match_type_error
        | No_match =>
          match pmatch s p x env with
          | Match_type_error => Match_type_error
          | _ => No_match := by
  intro ps vs p x s bs h
  rw [Aux.M4PartA.snoc_eq, Aux.M4PartA.snoc_eq, pmatch_list_append _ _ _ _ _ _ h]
  cases pmatch_list s ps vs bs with
  | Match_type_error => rfl
  | Match ys => simp only [pmatch_list]; cases pmatch s p x ys <;> rfl
  | No_match => simp only [pmatch_list]; cases pmatch s p x bs <;> rfl

/- HOL4: map_match f v = (case v of Match m => Match (f m) | _ => v) -/
theorem map_match_eq_case {α : Type} (f : α → α) (x : semanticPrimitives.match_result α) :
    semanticPrimitivesProps.map_match f x = (match x with | Match m => Match (f m) | _ => x) := by
  cases x <;> rfl

/- HOL4: (∀ ^s p v env pred_env.
      map_match (combin$C APPEND tail_env) (pmatch s p v env) =
        pmatch s p v (env ++ tail_env)) ∧
    (∀ ^s ps vs env n.
      map_match (combin$C APPEND tail_env) (pmatch_list s ps vs env) =
       pmatch_list s ps vs (env ++ tail_env)) -/
theorem pmatch_append {α β : Type} [Nonempty α] [Nonempty β] (tail_env : List (varN × v)) :
    (∀ (s : state κ φ) p x env (_pred_env : α),
      semanticPrimitivesProps.map_match (C APPEND tail_env) (pmatch s p x env) =
        pmatch s p x (env ++ tail_env)) ∧
    (∀ (s : state κ φ) ps vs env (_n : β),
      semanticPrimitivesProps.map_match (C APPEND tail_env) (pmatch_list s ps vs env) =
        pmatch_list s ps vs (env ++ tail_env)) := by
  exact ⟨fun s p x bs _ => (Aux.M4PartA.pm_sim s s rfl tail_env).1 p x bs,
    fun s ps xs bs _ => (Aux.M4PartA.pm_sim s s rfl tail_env).2 ps xs bs⟩

/- HOL4: (∀v tail_env s p. pmatch s p v tail_env = map_match (flip $++ tail_env) (pmatch s p v [])) ∧
  ∀vs tail_env s ps. pmatch_list s ps vs tail_env = map_match (flip $++ tail_env) (pmatch_list s ps vs []) -/
theorem pmatch_nil :
    (∀ x tail_env (s : state κ φ) p, pmatch s p x tail_env =
      semanticPrimitivesProps.map_match (C APPEND tail_env) (pmatch s p x [])) ∧
    ∀ vs tail_env (s : state κ φ) ps, pmatch_list s ps vs tail_env =
      semanticPrimitivesProps.map_match (C APPEND tail_env) (pmatch_list s ps vs []) := by
  exact ⟨fun x bs s p => ((Aux.M4PartA.pm_sim s s rfl bs).1 p x []).symm,
    fun xs bs s ps => ((Aux.M4PartA.pm_sim s s rfl bs).2 ps xs []).symm⟩

/- HOL4: pmatch (s with clock := s') p v env = pmatch s p v env ∧
  pmatch_list (s with clock := s') ps vs env =
    pmatch_list s ps vs env -/
theorem pmatch_ignore_clock (s : state κ φ) (s' : Nat) (p : pat) (x : v)
    (env : List (varN × v)) (ps : List pat) (vs : List v) :
    pmatch { s with clock := s' } p x env = pmatch s p x env ∧
    pmatch_list { s with clock := s' } ps vs env = pmatch_list s ps vs env := by
  exact ⟨pmatch_state.1 s p x env _ _ ⟨rfl, rfl⟩, pmatch_state.2 s ps vs env _ _ ⟨rfl, rfl⟩⟩

/- HOL4: !pes s v c.
    pmatch_rows pes (s with clock := c) v = pmatch_rows pes s v -/
theorem pmatch_rows_ignore_clock {α : Type} :
    ∀ (pes : List (pat × α)) (s : state κ φ) x c,
      pmatch_rows pes { s with clock := c } x = pmatch_rows pes s x := by
  intro pes s x c
  induction pes with
  | nil => rfl
  | cons pe pes ih =>
    obtain ⟨p,e⟩ := pe
    simp only [pmatch_rows, (pmatch_ignore_clock s c p x [] [] []).1, ih]

/- HOL4: pmatch_rows pes s v = Match (env',p',e') ==>
  pmatch s p' v [] = Match env' /\ MEM (p',e') pes -/
theorem pmatch_rows_IMP_pmatch {α : Type} (pes : List (pat × α)) (s : state κ φ)
    (x : v) (env' : List (varN × v)) (p' : pat) (e' : α) :
    pmatch_rows pes s x = Match (env', p', e') →
      pmatch s p' x [] = Match env' ∧ MEM (p', e') pes := by
  induction pes with
  | nil => simp [pmatch_rows]
  | cons pe pes ih =>
    obtain ⟨p,e⟩ := pe
    rw [pmatch_rows]
    split
    · simp
    · intro h
      exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
    · split <;> simp [MEM] <;> rintro rfl rfl rfl <;> simp_all

/- HOL4: ∀funs env funs'.
  FOLDR (λ(f,x,e) env'. (f, flatSem$Recclosure env funs' f)::env') env' funs =
  MAP (λ(fn,n,e). (fn, Recclosure env funs' fn)) funs ++ env' -/
theorem build_rec_env_help_lem {α β : Type} (env' : List (varN × v)) :
    ∀ (funs : List (varN × α × β)) env funs',
      FOLDR (fun p acc => (p.1, Recclosure env funs' p.1) :: acc) env' funs =
        MAP (fun p => (p.1, Recclosure env funs' p.1)) funs ++ env' := by
  intro fs env fs'
  induction fs <;> simp_all [FOLDR, MAP]

/- HOL4: ∀funs funs' env env'.
    build_rec_env funs env env' =
    MAP (λ(fn,n,e). (fn, Recclosure env funs fn)) funs ++ env' -/
theorem build_rec_env_merge {α : Type} [Nonempty α] :
    ∀ funs (_funs' : α) env env', build_rec_env funs env env' =
      MAP (fun p => (p.1, Recclosure env funs p.1)) funs ++ env' := by
  intro fs _ env env'
  exact build_rec_env_help_lem env' fs env fs

/- HOL4: (∀env ^s ls s' vs.
      evaluate env s ls = (s',Rval vs) ⇒ LENGTH vs = LENGTH ls) -/
theorem evaluate_length :
    ∀ env (s : state κ φ) ls s' vs,
      evaluate env s ls = (s', Rval vs) → LENGTH vs = LENGTH ls := by
  have ind := flatSem.evaluate_ind (κ := κ) (φ := φ)
    (fun env s ls => ∀ s' vs, evaluate env s ls = (s', Rval vs) → LENGTH vs = LENGTH ls)
    (fun _ _ => True) (fun _ _ => True)
  refine (ind ?_).1
  clear ind
  have lr (r : result v v) (vs : List v) (he : evaluate.list_result r = Rval vs) : vs.length = 1 := by
    cases r <;> simp [evaluate.list_result] at he; subst vs; rfl
  rcases (flatSem.evaluate_def (κ := κ) (φ := φ)) with
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rw [e1] at *; grind
  · intros; rw [e2] at *; grind
  · intros; rw [e3] at *; grind
  · intros; rw [e4] at *; grind
  · intros; rw [e5] at *; grind
  · intros; rw [e6] at *; grind
  · intros; rw [e7] at *; grind
  · intros; rw [e8] at *; grind
  · intros; rw [e9] at *; grind
  · intros; rw [e10] at *; grind
  · intros; rw [e11] at *; grind
  · intros; rw [e12] at *; grind
  · intros; rw [e13] at *; grind
  · intros; rw [e14] at *; grind
  · intros; rw [e15] at *; grind
  all_goals intros; trivial

/- HOL4: flatSem$evaluate env s (e::es) =
   (case evaluate env s [e] of
    | (s,Rval v) =>
      (case evaluate env s es of
       | (s,Rval vs) => (s,Rval (v++vs))
       | r => r)
    | r => r) -/
theorem evaluate_cons (env : environment v) (s : state κ φ) (e : exp) (es : List exp) :
    evaluate env s (e :: es) =
      match evaluate env s [e] with
      | (s, Rval xs) =>
        match evaluate env s es with
        | (s, Rval vs) => (s, Rval (xs ++ vs))
        | r => r
      | r => r := by
  cases es with
  | nil =>
    split <;> simp_all [flatSem.evaluate_def.1]
  | cons x xs =>
    rw [flatSem.evaluate_def.2.1]
    cases he : evaluate env s [e] with
    | mk t r =>
      cases r with
      | Rerr => rfl
      | Rval ys =>
        have hy := evaluate_length env s [e] t ys he
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hy
        simp only
        cases evaluate env t (x :: xs) with
        | mk _ r => cases r <;> rfl

/- HOL4: (evaluate env s [e] = (s',Rval vs) ⇒ ∃y. vs = [y]) -/
theorem evaluate_sing (env : environment v) (s : state κ φ) (e : exp) (s' : state κ φ)
    (vs : List v) :
    evaluate env s [e] = (s', Rval vs) → ∃ y, vs = [y] := by
  intro h
  exact List.length_eq_one_iff.mp (evaluate_length env s [e] s' vs h)

/- HOL4: evaluate env s (l1 ++ l2) =
   case evaluate env s l1 of
   | (s,Rval v1) =>
     (case evaluate env s l2 of
      | (s,Rval v2) => (s,Rval(v1++v2))
      | r => r)
   | r => r -/
theorem evaluate_append (env : environment v) (s : state κ φ) (l1 l2 : List exp) :
    evaluate env s (l1 ++ l2) =
      match evaluate env s l1 with
      | (s, Rval v1) =>
        match evaluate env s l2 with
        | (s, Rval v2) => (s, Rval (v1 ++ v2))
        | r => r
      | r => r := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append, flatSem.evaluate_def.1]
    cases evaluate env s l2 with
    | mk _ r => cases r <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, evaluate_cons, evaluate_cons env s x xs]
    cases evaluate env s [x] with
    | mk t r =>
      cases r with
      | Rerr => rfl
      | Rval ys =>
        simp only [ih]
        cases evaluate env t xs with
        | mk u q =>
          cases q with
          | Rerr => rfl
          | Rval zs =>
            simp only
            cases evaluate env u l2 with
            | mk _ z => cases z <;> simp [List.append_assoc]

/- HOL4: !c s op vs s' r. do_app s op vs = SOME (s', r) ⇒
     s'.eval_config = s.eval_config -/
theorem do_app_state_unchanged {α : Type} [Nonempty α] :
    ∀ (_c : α) (s : state κ φ) op vs s' r, do_app s op vs = some (s', r) →
      s'.eval_config = s.eval_config := by
  intro _ s o vs t r h
  exact ((Aux.M4PartA.effects s o vs 0).2 t r h).1

/- HOL4: !s op vs s' r. do_app s op vs = SOME (s', r) ∧ op ≠ Src PtrEq ⇒
     s'.ptr_eq_oracle = s.ptr_eq_oracle -/
theorem do_app_ptr_eq_oracle :
    ∀ (s : state κ φ) op vs s' r, do_app s op vs = some (s', r) ∧ op ≠ Src ast.PtrEq →
      s'.ptr_eq_oracle = s.ptr_eq_oracle := by
  rintro s o vs t r ⟨h,ho⟩
  exact ((Aux.M4PartA.effects s o vs 0).2 t r h).2.1 ho

/- HOL4: !s ds1 s1 s2 r ds2.
    evaluate_decs s (ds1++ds2) =
    (case evaluate_decs s ds1 of
      | (s1, NONE) => evaluate_decs s1 ds2
      | (s1, SOME err) => (s1, SOME err)) -/
theorem evaluate_decs_append {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ (s : state κ φ) (ds1 : List exp) (_s1' : α) (_s2 : β) (_r : γ) (ds2 : List exp),
      evaluate_decs s (ds1 ++ ds2) =
        match evaluate_decs s ds1 with
        | (s1, none) => evaluate_decs s1 ds2
        | (s1, some err) => (s1, some err) := by
  intro s ds
  induction ds generalizing s with
  | nil => intros; simp [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  | cons d ds ih =>
    intro a b c ys
    rw [List.cons_append, flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s ds d]
    split
    · apply ih _ a b c
    · rfl

/- HOL4: do_app ^s op es = SOME (t, r)
   ==>
   do_app (s with clock := s.clock + k) op es =
     SOME (t with clock := t.clock + k, r) -/
theorem do_app_add_to_clock (s : state κ φ) (op : flatLang.op) (es : List v)
    (t : state κ φ) (r : result v v) (k : Nat) :
    do_app s op es = some (t, r) →
    do_app { s with clock := s.clock + k } op es = some ({ t with clock := t.clock + k }, r) := by
  intro h
  rw [(Aux.M4PartA.effects s op es k).1, h]
  rfl

/- HOL4: do_app ^s op es = NONE
   ==>
   do_app (s with clock := s.clock + k) op es = NONE -/
theorem do_app_add_to_clock_NONE (s : state κ φ) (op : flatLang.op) (es : List v) (k : Nat) :
    do_app s op es = none → do_app { s with clock := s.clock + k } op es = none := by
  intro h
  rw [(Aux.M4PartA.effects s op es k).1, h]
  rfl

/- HOL4: (∀env ^s es s' r.
       evaluate env s es = (s',r) ∧
       r ≠ Rerr (Rabort Rtimeout_error) ⇒
       evaluate env (s with clock := s.clock + extra) es =
         (s' with clock := s'.clock + extra,r)) ∧
   (∀^s d s' r.
       evaluate_dec s d = (s',r) ∧
       r ≠ SOME (Rabort Rtimeout_error) ⇒
       evaluate_dec (s with clock := s.clock + extra) d =
         (s' with clock := s'.clock + extra,r)) ∧
   (∀^s ds s' r.
       evaluate_decs s ds = (s',r) ∧
       r ≠ SOME (Rabort Rtimeout_error) ⇒
       evaluate_decs (s with clock := s.clock + extra) ds =
         (s' with clock := s'.clock + extra,r)) -/
theorem evaluate_add_to_clock (extra : Nat) :
    (∀ env (s : state κ φ) es s' r,
      evaluate env s es = (s', r) ∧ r ≠ Rerr (Rabort semanticPrimitives.Rtimeout_error) →
      evaluate env { s with clock := s.clock + extra } es =
        ({ s' with clock := s'.clock + extra }, r)) ∧
    (∀ (s : state κ φ) d s' r,
      evaluate_dec s d = (s', r) ∧ r ≠ some (Rabort semanticPrimitives.Rtimeout_error) →
      evaluate_dec { s with clock := s.clock + extra } d =
        ({ s' with clock := s'.clock + extra }, r)) ∧
    (∀ (s : state κ φ) ds s' r,
      evaluate_decs s ds = (s', r) ∧ r ≠ some (Rabort semanticPrimitives.Rtimeout_error) →
      evaluate_decs { s with clock := s.clock + extra } ds =
        ({ s' with clock := s'.clock + extra }, r)) := by
  obtain ⟨es,d,ds⟩ := Aux.M4PartA.replay_all (κ := κ) (φ := φ) extra pmatch_rows_ignore_clock
  exact ⟨fun env s xs => Aux.M4PartA.replay_done (es env s xs),
    fun s x => Aux.M4PartA.replay_done (d s x),
    fun s xs => Aux.M4PartA.replay_done (ds s xs)⟩

/- HOL4: ∀decs s s' r.
   r ≠ SOME (Rabort Rtimeout_error) ∧
   evaluate_decs s decs = (s',r) ⇒
   evaluate_decs (s with clock := s.clock + extra) decs =
   (s' with clock := s'.clock + extra,r) -/
theorem evaluate_decs_add_to_clock (extra : Nat) :
    ∀ decs (s : state κ φ) s' r,
      r ≠ some (Rabort semanticPrimitives.Rtimeout_error) ∧ evaluate_decs s decs = (s', r) →
      evaluate_decs { s with clock := s.clock + extra } decs =
        ({ s' with clock := s'.clock + extra }, r) := by
  rintro ds s t r ⟨h, e⟩
  exact (evaluate_add_to_clock extra).2.2 s ds t r ⟨e,h⟩

/- HOL4: do_app ^s op vs = SOME (t, r) ⇒
   s.ffi.io_events ≼ t.ffi.io_events -/
theorem do_app_io_events_mono (s : state κ φ) (op : flatLang.op) (vs : List v)
    (t : state κ φ) (r : result v v) :
    do_app s op vs = some (t, r) → isPREFIX s.ffi.io_events t.ffi.io_events := by
  intro h
  exact ((Aux.M4PartA.effects s op vs 0).2 t r h).2.2

/- HOL4: (∀env ^s es.
      s.ffi.io_events ≼ (FST (evaluate env s es)).ffi.io_events) ∧
   (∀^s d.
      s.ffi.io_events ≼ (FST (evaluate_dec s d)).ffi.io_events) ∧
   (∀^s ds.
      s.ffi.io_events ≼ (FST (evaluate_decs s ds)).ffi.io_events) -/
theorem evaluate_io_events_mono :
    (∀ env (s : state κ φ) es, isPREFIX s.ffi.io_events (evaluate env s es).1.ffi.io_events) ∧
    (∀ (s : state κ φ) d, isPREFIX s.ffi.io_events (evaluate_dec s d).1.ffi.io_events) ∧
    (∀ (s : state κ φ) ds, isPREFIX s.ffi.io_events (evaluate_decs s ds).1.ffi.io_events) := by
  exact ⟨fun env s es => (Aux.M4PartA.io_mono s).1 env s es (evaluateProps.Aux.isPREFIX_refl _),
    fun s d => (Aux.M4PartA.io_mono s).2.1 s d (evaluateProps.Aux.isPREFIX_refl _),
    fun s ds => (Aux.M4PartA.io_mono s).2.2 s ds (evaluateProps.Aux.isPREFIX_refl _)⟩

/- HOL4: (evaluate env s es = (s', r) ==>
      s.ffi.io_events ≼ s'.ffi.io_events) ∧
   (evaluate_dec s d = (s', r') ==>
      s.ffi.io_events ≼ s'.ffi.io_events) ∧
   (evaluate_decs s ds = (s', r'') ==>
      s.ffi.io_events ≼ s'.ffi.io_events) -/
theorem evaluate_io_events_mono_IMP (env : environment v) (s : state κ φ) (es : List exp)
    (s' : state κ φ) (r : result (List v) v) (d : exp) (r' : Option (semanticPrimitives.error_result v))
    (ds : List exp) (r'' : Option (semanticPrimitives.error_result v)) :
    (evaluate env s es = (s', r) → isPREFIX s.ffi.io_events s'.ffi.io_events) ∧
    (evaluate_dec s d = (s', r') → isPREFIX s.ffi.io_events s'.ffi.io_events) ∧
    (evaluate_decs s ds = (s', r'') → isPREFIX s.ffi.io_events s'.ffi.io_events) := by
  obtain ⟨h,hd,hds⟩ := evaluate_io_events_mono (κ := κ) (φ := φ)
  exact ⟨fun e => by simpa only [e] using h env s es,
    fun e => by simpa only [e] using hd s d,
    fun e => by simpa only [e] using hds s ds⟩

/- HOL4: (s with clock := k).ffi = s.ffi -/
theorem with_clock_ffi (s : state κ φ) (k : Nat) :
    ({ s with clock := k } : state κ φ).ffi = s.ffi := by
  rfl

/- HOL4: (∀env ^s es.
       (FST (evaluate env s es)).ffi.io_events ≼
       (FST (evaluate env (s with clock := s.clock + extra) es)).ffi.io_events)
   ∧
   (∀^s d.
       (FST (evaluate_dec s d)).ffi.io_events ≼
       (FST (evaluate_dec (s with clock := s.clock + extra) d)).ffi.io_events) ∧
   (∀^s ds.
       (FST (evaluate_decs s ds)).ffi.io_events ≼
       (FST (evaluate_decs (s with clock := s.clock + extra) ds)).ffi.io_events) -/
theorem evaluate_add_to_clock_io_events_mono (extra : Nat) :
    (∀ env (s : state κ φ) es, isPREFIX (evaluate env s es).1.ffi.io_events
      (evaluate env { s with clock := s.clock + extra } es).1.ffi.io_events) ∧
    (∀ (s : state κ φ) d, isPREFIX (evaluate_dec s d).1.ffi.io_events
      (evaluate_dec { s with clock := s.clock + extra } d).1.ffi.io_events) ∧
    (∀ (s : state κ φ) ds, isPREFIX (evaluate_decs s ds).1.ffi.io_events
      (evaluate_decs { s with clock := s.clock + extra } ds).1.ffi.io_events) := by
  obtain ⟨es,d,ds⟩ := Aux.M4PartA.replay_all (κ := κ) (φ := φ) extra pmatch_rows_ignore_clock
  exact ⟨fun env s xs => Aux.M4PartA.replay_events (es env s xs),
    fun s x => Aux.M4PartA.replay_events (d s x),
    fun s xs => Aux.M4PartA.replay_events (ds s xs)⟩

/- HOL4: ∀z y.
     y.ffi.io_events ≼ (FST (evaluate_dec y z)).ffi.io_events -/
theorem evaluate_dec_io_events_mono :
    ∀ z (y : state κ φ), isPREFIX y.ffi.io_events (evaluate_dec y z).1.ffi.io_events := by
  exact fun d s => evaluate_io_events_mono.2.1 s d

/- HOL4: ∀prog ^s extra.
   (FST (evaluate_dec s prog)).ffi.io_events ≼
   (FST (evaluate_dec (s with clock := s.clock + extra) prog)).ffi.io_events -/
theorem evaluate_dec_add_to_clock_io_events_mono :
    ∀ prog (s : state κ φ) extra, isPREFIX (evaluate_dec s prog).1.ffi.io_events
      (evaluate_dec { s with clock := s.clock + extra } prog).1.ffi.io_events := by
  exact fun d s k => (evaluate_add_to_clock_io_events_mono k).2.1 s d

/- HOL4: ∀ds ^s s' y. evaluate_decs s ds = (s',y) ⇒
   s.ffi.io_events ≼ s'.ffi.io_events -/
theorem evaluate_decs_io_events_mono :
    ∀ ds (s : state κ φ) s' y, evaluate_decs s ds = (s', y) →
      isPREFIX s.ffi.io_events s'.ffi.io_events := by
  intro ds s t r e
  simpa only [e] using evaluate_io_events_mono.2.2 s ds

/- HOL4: ∀ds ^s extra.
     (FST (evaluate_decs s ds)).ffi.io_events ≼
     (FST (evaluate_decs (s with clock := s.clock + extra) ds)).ffi.io_events -/
theorem evaluate_decs_add_to_clock_io_events_mono :
    ∀ ds (s : state κ φ) extra, isPREFIX (evaluate_decs s ds).1.ffi.io_events
      (evaluate_decs { s with clock := s.clock + extra } ds).1.ffi.io_events := by
  exact fun ds s k => (evaluate_add_to_clock_io_events_mono k).2.2 s ds

/- HOL4: MAP (ALOOKUP env.v) xs = MAP SOME vs ⇒
  evaluate env s (MAP (Var_local t) xs) = (s, Rval vs) -/
theorem evaluate_MAP_Var_local (env : environment v) (xs : List varN) (vs : List v)
    (s : state κ φ) (t : tra) :
    MAP (ALOOKUP env.v) xs = MAP some vs →
      evaluate env s (MAP (Var_local t) xs) = (s, Rval vs) := by
  induction xs generalizing vs with
  | nil =>
    cases vs <;> simp [MAP, flatSem.evaluate_def.1]
  | cons x xs ih =>
    cases vs with
    | nil => simp [MAP]
    | cons y ys =>
      simp only [MAP, List.map_cons, List.cons.injEq]
      rintro ⟨hx,ht⟩
      rw [evaluate_cons, flatSem.evaluate_def.2.2.2.2.2.2.2.1, hx]
      simp only [ih ys ht, List.singleton_append]

/- HOL4: !env s kvs env' ks vs ts.
    ALL_DISTINCT (MAP FST kvs) ∧
    DISJOINT (set (MAP FST kvs)) (set (MAP FST env')) ∧
    env.v = env' ++ kvs ∧ ks = MAP FST kvs ∧ vs = MAP SND kvs ∧
    LENGTH ts = LENGTH ks
    ⇒
    evaluate env s (bind_locals_list ts ks) = (s,Rval vs) -/
theorem evaluate_vars :
    ∀ (env : environment v) (s : state κ φ) (kvs env' : List (varN × v)) ks vs ts,
      ALL_DISTINCT (MAP Prod.fst kvs) ∧
      DISJOINT (LIST_TO_SET (MAP Prod.fst kvs)) (LIST_TO_SET (MAP Prod.fst env')) ∧
      env.v = env' ++ kvs ∧ ks = MAP Prod.fst kvs ∧ vs = MAP Prod.snd kvs ∧
      LENGTH ts = LENGTH ks →
      evaluate env s (bind_locals_list ts ks) = (s, Rval vs) := by
  intro env s kvs prev ks vs ts
  rintro ⟨hd,hdis,he,rfl,rfl,hl⟩
  have hh (x : varN) (hx : x ∈ MAP Prod.fst kvs) : x ∉ MAP Prod.fst prev := by
    intro hp
    have hf := congrFun hdis x
    exact Eq.mp hf ⟨hx,hp⟩
  clear hdis
  induction kvs generalizing prev ts with
  | nil =>
    cases ts <;> simp_all [MAP, LENGTH, bind_locals_list, MAP2, flatSem.evaluate_def.1]
  | cons a xs ih =>
    obtain ⟨k,x⟩ := a
    cases ts with
    | nil => simp [LENGTH, MAP] at hl
    | cons t ts =>
      simp only [MAP, List.map_cons, ALL_DISTINCT, LENGTH, List.length_cons, Nat.succ.injEq] at hd hl hh
      have hk := hh k (by simp)
      have lookup : ALOOKUP env.v k = some x := by
        rw [he]
        clear he ih hh
        induction prev with
        | nil => simp [ALOOKUP]
        | cons p ps ip =>
          obtain ⟨j,y⟩ := p
          simp only [List.map_cons, List.mem_cons, not_or] at hk
          simp [ALOOKUP, Ne.symm hk.1, ip hk.2]
      have tail := ih (prev ++ [(k,x)]) ts hd.2 (by simp [he]) hl (by
        intro j hj
        have hne : j ≠ k := by rintro rfl; exact hd.1 hj
        simp [MAP, hne, hh j (by simp [hj])])
      simp only [bind_locals_list, MAP, List.map_cons, MAP2] at tail ⊢
      rw [evaluate_cons, flatSem.evaluate_def.2.2.2.2.2.2.2.1, lookup]
      simp [tail]

/- HOL4: !xs vs. LENGTH xs = LENGTH vs ⇒
  pmatch_list s (MAP Pvar xs) vs [] = Match (REVERSE (ZIP (xs,vs))) -/
theorem pmatch_list_MAP_Pvar (s : state κ φ) :
    ∀ xs vs, LENGTH xs = LENGTH vs →
      pmatch_list s (MAP Pvar xs) vs [] = Match (REVERSE (ZIP (xs, vs))) := by
  intro xs
  induction xs with
  | nil => intro vs h; cases vs <;> simp_all [LENGTH, pmatch_list, ZIP, REVERSE, MAP]
  | cons x xs ih =>
    intro vs h
    cases vs with
    | nil => simp [LENGTH] at h
    | cons y ys =>
      simp only [LENGTH, List.length_cons, Nat.succ.injEq] at h
      rw [show MAP Pvar (x :: xs) = Pvar x :: MAP Pvar xs from rfl, pmatch_list, pmatch]
      change pmatch_list s (MAP Pvar xs) ys [(x,y)] = _
      rw [pmatch_nil.2, ih ys h]
      simp [ZIP, REVERSE, semanticPrimitivesProps.map_match, C, APPEND]

/- HOL4: r ≠ SOME (Rabort Rtimeout_error) ∧
   evaluate_decs (initial_state ffi k ec pe) decs = (s',r) ⇒
   evaluate_decs (initial_state ffi (ck + k) ec pe) decs =
   (s' with clock := s'.clock + ck,r) -/
theorem evaluate_decs_add_to_clock_initial_state (r : Option (semanticPrimitives.error_result v))
    (io : ffi_state φ) (k : Nat) (ec : install_config κ) (pe : Nat → Nat → Prop)
    (decs : List exp) (s' : state κ φ) (ck : Nat) :
    r ≠ some (Rabort semanticPrimitives.Rtimeout_error) ∧
      evaluate_decs (initial_state io k ec pe) decs = (s', r) →
    evaluate_decs (initial_state io (ck + k) ec pe) decs =
      ({ s' with clock := s'.clock + ck }, r) := by
  intro h
  rw [Nat.add_comm ck k]
  exact evaluate_decs_add_to_clock ck decs (initial_state io k ec pe) s' r h

/- HOL4: evaluate_decs (initial_state ffi k ec pe) prog = (s',r) ==>
   s'.ffi.io_events ≼
   (FST (evaluate_decs (initial_state ffi (k+ck) ec pe) prog)).ffi.io_events -/
theorem evaluate_decs_add_to_clock_initial_state_io_events_mono (io : ffi_state φ) (k : Nat)
    (ec : install_config κ) (pe : Nat → Nat → Prop) (prog : List exp) (s' : state κ φ)
    (r : Option (semanticPrimitives.error_result v)) (ck : Nat) :
    evaluate_decs (initial_state io k ec pe) prog = (s', r) →
      isPREFIX s'.ffi.io_events (evaluate_decs (initial_state io (k + ck) ec pe) prog).1.ffi.io_events := by
  intro h
  have m := evaluate_decs_add_to_clock_io_events_mono prog (initial_state io k ec pe) ck
  rw [h] at m
  exact m

/- HOL4: (initial_state ffi k ec pe with clock := (initial_state ffi k ec pe).clock + ck) =
   initial_state ffi (k + ck) ec pe -/
theorem initial_state_with_clock (io : ffi_state φ) (k : Nat) (ec : install_config κ)
    (pe : Nat → Nat → Prop) (ck : Nat) :
    { initial_state io k ec pe with clock := (initial_state io k ec pe).clock + ck } =
      initial_state io (k + ck) ec pe := by
  rfl

/- HOL4: (SND x) = y <=> ?y1. x = (y1, y) -/
theorem SND_SND_lemma {α β : Type} (x : α × β) (y : β) :
    x.2 = y ↔ ∃ y1, x = (y1, y) := by
  cases x; simp

/- HOL4: eval_sim ffi pe ds1 ds2 ec ec2 rel F /\
   semantics ec (ffi:'ffi ffi_state) pe ds1 <> Fail ==>
   rel ds1 ds2 ==>
   semantics ec ffi pe ds1 =
   semantics ec2 ffi pe ds2 -/
theorem IMP_semantics_eq (io : ffi_state φ) (pe : Nat → Nat → Prop) (ds1 ds2 : List exp)
    (ec : install_config κ) (ec2 : install_config κ') (rel : List exp → List exp → Prop) :
    eval_sim io pe ds1 ds2 ec ec2 rel False ∧ semantics ec io pe ds1 ≠ Fail →
    rel ds1 ds2 → semantics ec io pe ds1 = semantics ec2 io pe ds2 := by
  rintro ⟨sim,hf⟩ hr
  refine Aux.M4PartA.semantics_runs ec ec2 io pe ds1 ds2 _ _ rfl rfl ?_ ?_ ?_
  · intro k
    generalize h : evaluate_decs (initial_state io k ec pe) ds1 = sr
    obtain ⟨s,r⟩ := sr
    have hn : r ≠ some (Rabort Rtype_error) := by
      intro e
      apply hf
      unfold semantics
      exact if_pos ⟨k,by rw [h]; exact e⟩
    obtain ⟨j,q,t,g,eq,ok,rais,ab⟩ := sim k r s ⟨h,Or.inr hn,hr⟩
    refine ⟨j,?_⟩
    rw [g]
    refine ⟨eq,fun a => ⟨ab a,?_⟩⟩
    change q = _ → r = _
    intro he
    rcases r with _ | (x | b)
    · rw [ok rfl] at he; cases he
    · obtain ⟨y,hy⟩ := rais x rfl
      rw [hy] at he; cases he
    · rw [ab b rfl] at he
      exact he
  · intro k j hn
    have e := evaluate_decs_add_to_clock j ds2 (initial_state io k ec2 pe) _ _ ⟨hn,rfl⟩
    rw [initial_state_with_clock] at e
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro k j
    exact evaluate_decs_add_to_clock_io_events_mono ds2 (initial_state io k ec2 pe) j

/- HOL4: semantics ec ffi pe ds = Fail ⇔
  ∃k. SND (evaluate_decs (initial_state ffi k ec pe) ds) = SOME (Rabort Rtype_error) -/
theorem semantics_Fail (ec : install_config κ) (io : ffi_state φ) (pe : Nat → Nat → Prop)
    (ds : List exp) :
    semantics ec io pe ds = Fail ↔
      ∃ k, (evaluate_decs (initial_state io k ec pe) ds).2 = some (Rabort Rtype_error) := by
  have notFail (P : behaviour → Prop) (h : ∀ r, P r → r ≠ Fail) (r : behaviour)
      (hr : option_some P = some r) : r ≠ Fail := by
    unfold option_some at hr
    split at hr
    · rename_i hex
      cases hr
      exact h _ (Classical.epsilon_spec hex)
    · contradiction
  unfold semantics
  split
  · simp_all
  · rename_i h
    rw [iff_false_intro h]
    simp only [iff_false]
    split
    · rename_i he
      refine notFail _ ?_ _ he
      rintro _ ⟨_,_,_,_,_,_,rfl⟩
      simp
    · simp

/- HOL4: eval_sim ffi pe ds1 ds2 ec ec2 rel T /\ rel ds1 ds2 ==>
   semantics ec (ffi:'ffi ffi_state) pe ds1 =
   semantics ec2 ffi pe ds2 -/
theorem IMP_semantics_eq_no_fail (io : ffi_state φ) (pe : Nat → Nat → Prop) (ds1 ds2 : List exp)
    (ec : install_config κ) (ec2 : install_config κ') (rel : List exp → List exp → Prop) :
    eval_sim io pe ds1 ds2 ec ec2 rel True ∧ rel ds1 ds2 →
      semantics ec io pe ds1 = semantics ec2 io pe ds2 := by
  rintro ⟨hs,hr⟩
  by_cases hf : semantics ec io pe ds1 = Fail
  · obtain ⟨k,hk⟩ := (semantics_Fail _ _ _ _).mp hf
    cases he : evaluate_decs (initial_state io k ec pe) ds1 with
    | mk s r =>
      rw [he] at hk
      change r = _ at hk
      subst r
      obtain ⟨j,r,t,ht,_,_,_,ha⟩ := hs k _ s ⟨he,Or.inl trivial,hr⟩
      rw [hf, eq_comm, semantics_Fail]
      exact ⟨k+j,by rw [ht]; exact ha Rtype_error rfl⟩
  · refine IMP_semantics_eq io pe ds1 ds2 ec ec2 rel ⟨?_,hf⟩ hr
    exact fun k r s h => hs k r s ⟨h.1, Or.inl trivial,h.2.2⟩

/- HOL4: (∀t e. esgc_free (Raise t e) ⇔ esgc_free e) ∧
  (∀t pes e. esgc_free (Handle t e pes) ⇔ esgc_free e ∧ EVERY esgc_free (MAP SND pes)) ∧
  (∀t id es. esgc_free (Con t id es) ⇔ EVERY esgc_free es) ∧ (∀v t e. esgc_free (Fun t v e) ⇔ set_globals e = {||}) ∧
  (∀t op es. esgc_free (App t op es) ⇔ EVERY esgc_free es) ∧
  (∀t e3 e2 e1. esgc_free (If t e1 e2 e3) ⇔ esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3) ∧
  (∀t pes e. esgc_free (Mat t e pes) ⇔ esgc_free e ∧ EVERY esgc_free (MAP SND pes)) ∧
  (∀v t e2 e1. esgc_free (Let t v e1 e2) ⇔ esgc_free e1 ∧ esgc_free e2) ∧
  (∀t fs e. esgc_free (Letrec t fs e) ⇔ esgc_free e ∧ elist_globals (MAP (SND ∘ SND) fs) = {||}) ∧
  (∀t e. esgc_free (Tick t e) ⇔ esgc_free e) ∧ (∀v7 v6. esgc_free (Lit v6 v7)) ∧ ∀v12 v11. esgc_free (Var_local v11 v12) -/
theorem esgc_free_def :
    (∀ t e, esgc_free (Raise t e) ↔ esgc_free e) ∧
    (∀ t pes e, esgc_free (Handle t e pes) ↔ esgc_free e ∧ EVERY esgc_free (MAP Prod.snd pes)) ∧
    (∀ t id es, esgc_free (Con t id es) ↔ EVERY esgc_free es) ∧
    (∀ x t e, esgc_free (Fun t x e) ↔ set_globals e = EMPTY_BAG) ∧
    (∀ t op es, esgc_free (App t op es) ↔ EVERY esgc_free es) ∧
    (∀ t e3 e2 e1, esgc_free (If t e1 e2 e3) ↔ esgc_free e1 ∧ esgc_free e2 ∧ esgc_free e3) ∧
    (∀ t pes e, esgc_free (Mat t e pes) ↔ esgc_free e ∧ EVERY esgc_free (MAP Prod.snd pes)) ∧
    (∀ x t e2 e1, esgc_free (Let t x e1 e2) ↔ esgc_free e1 ∧ esgc_free e2) ∧
    (∀ t fs e, esgc_free (Letrec t fs e) ↔
      esgc_free e ∧ elist_globals (MAP (Prod.snd ∘ Prod.snd) fs) = EMPTY_BAG) ∧
    (∀ t e, esgc_free (Tick t e) ↔ esgc_free e) ∧
    (∀ v7 v6, esgc_free (Lit v6 v7)) ∧
    ∀ v12 v11, esgc_free (Var_local v11 v12) := by
  have h (xs : List exp) : EVERY esgc_free xs ↔ ∀ x ∈ xs, esgc_free x := by
    induction xs <;> simp_all [EVERY]
  simp [esgc_free, h, MAP]
  grind

/- HOL4: elist_globals l = {||} ⇔ ∀e. MEM e l ⇒ set_globals e = {||} -/
theorem elist_globals_eq_empty (l : List exp) :
    elist_globals l = EMPTY_BAG ↔ ∀ e, MEM e l → set_globals e = EMPTY_BAG := by
  have he (a b : bag Nat) : BAG_UNION a b = EMPTY_BAG ↔ a = EMPTY_BAG ∧ b = EMPTY_BAG := by
    unfold bag at *
    simp [funext_iff, BAG_UNION, EMPTY_BAG, Nat.add_eq_zero_iff, forall_and]
  induction l <;> simp_all [elist_globals, he, MEM]

/- HOL4: elist_globals (xs ++ ys) = elist_globals xs ⊎ elist_globals ys -/
theorem elist_globals_append (xs ys : List exp) :
    elist_globals (xs ++ ys) = BAG_UNION (elist_globals xs) (elist_globals ys) := by
  induction xs with
  | nil => funext n; simp [elist_globals, BAG_UNION, EMPTY_BAG]
  | cons x xs ih =>
    rw [List.cons_append, elist_globals, ih, elist_globals]
    funext n
    exact (Nat.add_assoc _ _ _).symm

/- HOL4: elist_globals es = FOLDR BAG_UNION {||} (MAP set_globals es) -/
theorem elist_globals_FOLDR (es : List exp) :
    elist_globals es = FOLDR BAG_UNION EMPTY_BAG (MAP set_globals es) := by
  induction es <;> simp_all [elist_globals, FOLDR, MAP]

/- HOL4: elist_globals (REVERSE es) = elist_globals es -/
theorem elist_globals_REVERSE (es : List exp) :
    elist_globals (REVERSE es) = elist_globals es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    simp only [REVERSE, List.reverse_cons, elist_globals_append, elist_globals] at *
    rw [ih]
    funext n
    simp [BAG_UNION, EMPTY_BAG, Nat.add_comm]

/- HOL4: (initial_state ffi k ec pe).clock = k /\
  ((initial_state ffi k ec pe with clock := k1) = initial_state ffi k1 ec pe) -/
theorem initial_state_clock (io : ffi_state φ) (k : Nat) (ec : install_config κ)
    (pe : Nat → Nat → Prop) (k1 : Nat) :
    (initial_state io k ec pe).clock = k ∧
    { initial_state io k ec pe with clock := k1 } = initial_state io k1 ec pe := by
  exact ⟨rfl, rfl⟩

/- HOL4: build_rec_env funs cl_env env =
  MAP (\(f,x,e). (f,Recclosure cl_env funs f)) funs ++ env -/
theorem build_rec_env_eq_MAP (funs : List (varN × varN × exp)) (cl_env : environment v)
    (env : List (varN × v)) :
    build_rec_env funs cl_env env =
      MAP (fun p => (p.1, Recclosure cl_env funs p.1)) funs ++ env := by
  exact build_rec_env_help_lem env funs cl_env funs

/- HOL4: evaluate_decs ^s ds = (s1,res) /\
    evaluate_decs (s with clock := s.clock + extra) ds = (s2,res2) ==>
    s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_decs_add_to_clock_io_events_mono_alt (s : state κ φ) (ds : List exp)
    (s1 : state κ φ) (res : Option (semanticPrimitives.error_result v)) (extra : Nat)
    (s2 : state κ φ) (res2 : Option (semanticPrimitives.error_result v)) :
    evaluate_decs s ds = (s1, res) ∧
    evaluate_decs { s with clock := s.clock + extra } ds = (s2, res2) →
      isPREFIX s1.ffi.io_events s2.ffi.io_events := by
  rintro ⟨ha,hb⟩
  have h := evaluate_decs_add_to_clock_io_events_mono ds s extra
  rw [ha,hb] at h
  exact h

/- HOL4: ¬isClosure (Litv l) ∧ ¬isClosure (Conv o' l) ∧ isClosure (Closure e m e0) ∧ isClosure (Recclosure e l m) ∧
  ¬isClosure (Loc b n) ∧ ¬isClosure (Vectorv l) -/
theorem isClosure_simps (l : ast.lit) (o' : Option (ctor_id × type_id)) (vs : List v)
    (e : environment v) (m : varN) (e0 : exp) (fs : List (varN × varN × exp)) (b : Prop) (n : Nat) :
    ¬isClosure (Litv l) ∧ ¬isClosure (Conv o' vs) ∧ isClosure (Closure e m e0) ∧
    isClosure (Recclosure e fs m) ∧ ¬isClosure (Loc b n) ∧ ¬isClosure (Vectorv vs) := by
  simp [isClosure]

/- HOL4: simple_val_rel vr ⊢ ∀v1 v2. ¬isClosure v1 ⇒ (vr v1 v2 ⇔ simple_basic_val_rel v1 v2 ∧ LIST_REL vr (v_container_xs v1) (v_container_xs v2)) -/
theorem simple_val_rel_rew (vr : v → v → Prop) :
    simple_val_rel vr → ∀ v1 v2, ¬isClosure v1 →
      (vr v1 v2 ↔ simple_basic_val_rel v1 v2 ∧ LIST_REL vr (v_container_xs v1) (v_container_xs v2)) := by
  exact fun h => h.2

/- HOL4: (simple_val_rel vr ⇒
   ∀v2. vr (Litv l) v2 ⇔ simple_basic_val_rel (Litv l) v2 ∧ LIST_REL vr (v_container_xs (Litv l)) (v_container_xs v2)) ∧
  (simple_val_rel vr ⇒
   ∀v2.
     vr (Conv o' l) v2 ⇔
     simple_basic_val_rel (Conv o' l) v2 ∧ LIST_REL vr (v_container_xs (Conv o' l)) (v_container_xs v2)) ∧
  (simple_val_rel vr ⇒
   ∀v2. vr (Loc b n) v2 ⇔ simple_basic_val_rel (Loc b n) v2 ∧ LIST_REL vr (v_container_xs (Loc b n)) (v_container_xs v2)) ∧
  (simple_val_rel vr ⇒
   ∀v2.
     vr (Vectorv l) v2 ⇔
     simple_basic_val_rel (Vectorv l) v2 ∧ LIST_REL vr (v_container_xs (Vectorv l)) (v_container_xs v2)) -/
theorem simple_val_rel_simps (vr : v → v → Prop) (l : ast.lit) (o' : Option (ctor_id × type_id))
    (vs : List v) (b : Prop) (n : Nat) :
    (simple_val_rel vr → ∀ v2, vr (Litv l) v2 ↔
      simple_basic_val_rel (Litv l) v2 ∧ LIST_REL vr (v_container_xs (Litv l)) (v_container_xs v2)) ∧
    (simple_val_rel vr → ∀ v2, vr (Conv o' vs) v2 ↔
      simple_basic_val_rel (Conv o' vs) v2 ∧ LIST_REL vr (v_container_xs (Conv o' vs)) (v_container_xs v2)) ∧
    (simple_val_rel vr → ∀ v2, vr (Loc b n) v2 ↔
      simple_basic_val_rel (Loc b n) v2 ∧ LIST_REL vr (v_container_xs (Loc b n)) (v_container_xs v2)) ∧
    (simple_val_rel vr → ∀ v2, vr (Vectorv vs) v2 ↔
      simple_basic_val_rel (Vectorv vs) v2 ∧ LIST_REL vr (v_container_xs (Vectorv vs)) (v_container_xs v2)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro h y <;> apply h.2 <;> simp [isClosure]

/- HOL4: simple_val_rel vr /\ vr x y ==> (isClosure x = isClosure y) -/
theorem simple_val_rel_isClosure (vr : v → v → Prop) (x y : v) :
    simple_val_rel vr ∧ vr x y → (isClosure x ↔ isClosure y) := by
  exact fun ⟨h,r⟩ => Iff.of_eq (h.1 x y r)

/- HOL4: LIST_REL R xs ys ⇒ (NULL xs ⇔ NULL ys) -/
theorem LIST_REL_NULL {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) :
    LIST_REL R xs ys → (NULL xs ↔ NULL ys) := by
  cases xs <;> cases ys <;> simp [NULL, LIST_REL]

/- HOL4: (!x1 y1 x2 y2 b. simple_val_rel vr /\
  do_cmp x1 y1 = Cmp_val b /\
  vr x1 x2 /\ vr y1 y2
  ==>
  do_cmp x2 y2 = Cmp_val b) /\
  (!x1 y1 x2 y2 b. simple_val_rel vr /\
  do_cmp_list x1 y1 = Cmp_val b /\
  LIST_REL vr x1 x2 /\ LIST_REL vr y1 y2
  ==>
  do_cmp_list x2 y2 = Cmp_val b) -/
theorem simple_do_cmp_thm_ind (vr : v → v → Prop) :
    (∀ x1 y1 x2 y2 b, simple_val_rel vr ∧ do_cmp x1 y1 = semanticPrimitives.Cmp_val b ∧
      vr x1 x2 ∧ vr y1 y2 → do_cmp x2 y2 = semanticPrimitives.Cmp_val b) ∧
    (∀ x1 y1 x2 y2 b, simple_val_rel vr ∧ do_cmp_list x1 y1 = semanticPrimitives.Cmp_val b ∧
      LIST_REL vr x1 x2 ∧ LIST_REL vr y1 y2 → do_cmp_list x2 y2 = semanticPrimitives.Cmp_val b) := by
  let C := semanticPrimitives.Cmp_val
  let P (x : v) := ∀ y x' y' b, simple_val_rel vr ∧ do_cmp x y = C b ∧
      vr x x' ∧ vr y y' → do_cmp x' y' = C b
  let Q (xs : List v) := ∀ ys xs' ys' b, simple_val_rel vr ∧ do_cmp_list xs ys = C b ∧
      LIST_REL vr xs xs' ∧ LIST_REL vr ys ys' → do_cmp_list xs' ys' = C b
  have nil : Q [] := by
    rintro ys as bs b ⟨h,e,ha,hb⟩
    cases as <;> cases ys <;> cases bs <;> first | contradiction | exact e
  have cons : ∀ x xs, P x → Q xs → Q (x :: xs) := by
    rintro x xs ih it ys as bs b ⟨h,e,ha,hb⟩
    cases as with
    | nil => contradiction
    | cons a as =>
      cases ys with
      | nil => cases bs <;> first | contradiction | exact e
      | cons y ys =>
        cases bs with
        | nil => contradiction
        | cons z bs =>
          rw [do_cmp_list] at e ⊢
          split at e <;> try contradiction
          rename_i n hn
          rw [ih y a z n ⟨h,hn,ha.1,hb.1⟩]
          simp only [C]
          split at e
          · rw [if_pos (by assumption)]
            exact it ys as bs b ⟨h,e,ha.2,hb.2⟩
          · rw [if_neg (by assumption)]
            exact e
  have clo (x : v) (hc : isClosure x) : P x := by
    rintro y a z b ⟨h,e,ha,hz⟩
    have hy : isClosure y := by
      rcases hc with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> cases y <;>
        simp [do_cmp, C, isClosure] at e ⊢
    have h1 := (simple_val_rel_isClosure vr _ _ ⟨h,ha⟩).mp hc
    have h2 := (simple_val_rel_isClosure vr _ _ ⟨h,hz⟩).mp hy
    rcases hc with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;>
      rcases hy with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;>
      rcases h1 with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;>
      rcases h2 with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact e
  have hp : ∀ x, P x := by
    refine v.rec (motive_1 := P) (motive_2 := Q) (motive_3 := fun _ => True)
      (motive_4 := fun _ => True) (motive_5 := fun _ => True) ?_ ?_ ?_ ?_ ?_ ?_ nil cons
      (by intros; trivial) trivial (by intros; trivial) (by intros; trivial)
    · rintro l y a z b ⟨h,e,ha,hz⟩
      cases y <;> simp only [C, do_cmp] at e <;> try contradiction
      have aa := ((h.2 _ _ (by simp [isClosure])).mp ha).1
      have zz := ((h.2 _ _ (by simp [isClosure])).mp hz).1
      simp only [simple_basic_val_rel] at aa zz
      rw [aa,zz]; exact e
    · rintro c xs ih y a z b ⟨h,e,ha,hz⟩
      cases y <;> simp only [C, do_cmp] at e <;> try contradiction
      rename_i d ys
      obtain ⟨⟨as,rfl⟩,ra⟩ := (h.2 _ _ (by simp [isClosure])).mp ha
      obtain ⟨⟨bs,rfl⟩,rb⟩ := (h.2 _ _ (by simp [isClosure])).mp hz
      simp only [v_container_xs] at ra rb
      simp only [do_cmp]
      rw [← LIST_REL_NULL _ _ _ ra, ← LIST_REL_NULL _ _ _ rb,
        show LENGTH as = LENGTH xs from (Aux.PartB_LIST_REL_length _ _ _ ra).symm,
        show LENGTH bs = LENGTH ys from (Aux.PartB_LIST_REL_length _ _ _ rb).symm]
      split at e <;> rename_i h1
      · rw [if_pos h1]; exact e
      rw [if_neg h1]
      split at e <;> rename_i h2
      · rw [if_pos h2]; exact ih ys as bs b ⟨h,e,ra,rb⟩
      · rw [if_neg h2]; exact e
    · intro _ _ _ _; apply clo; simp [isClosure]
    · intro _ _ _ _; apply clo; simp [isClosure]
    · rintro f i y a z b ⟨h,e,ha,hz⟩
      cases y <;> simp only [C, do_cmp] at e <;> try contradiction
      have aa := ((h.2 _ _ (by simp [isClosure])).mp ha).1
      have zz := ((h.2 _ _ (by simp [isClosure])).mp hz).1
      simp only [simple_basic_val_rel] at aa zz
      rw [aa,zz]; exact e
    · rintro xs ih y a z b ⟨h,e,ha,hz⟩
      cases y <;> simp only [C, do_cmp] at e <;> try contradiction
      rename_i ys
      obtain ⟨⟨as,rfl⟩,ra⟩ := (h.2 _ _ (by simp [isClosure])).mp ha
      obtain ⟨⟨bs,rfl⟩,rb⟩ := (h.2 _ _ (by simp [isClosure])).mp hz
      simp only [v_container_xs] at ra rb
      rw [do_cmp, show LENGTH as = LENGTH xs from (Aux.PartB_LIST_REL_length _ _ _ ra).symm,
        show LENGTH bs = LENGTH ys from (Aux.PartB_LIST_REL_length _ _ _ rb).symm]
      split at e <;> rename_i h1
      · rw [if_pos h1]; exact ih ys as bs b ⟨h,e,ra,rb⟩
      · rw [if_neg h1]; exact e
  refine ⟨hp, ?_⟩
  intro xs
  induction xs with
  | nil => exact nil
  | cons x xs ih => exact cons x xs (hp x) ih

/- HOL4: ∀x1 y1 x2 y2 b. simple_val_rel vr ∧ do_cmp x1 y1 = Cmp_val b ∧ vr x1 x2 ∧ vr y1 y2 ⇒ do_cmp x2 y2 = Cmp_val b -/
theorem simple_do_cmp_thm (vr : v → v → Prop) :
    ∀ x1 y1 x2 y2 b, simple_val_rel vr ∧ do_cmp x1 y1 = semanticPrimitives.Cmp_val b ∧
      vr x1 x2 ∧ vr y1 y2 → do_cmp x2 y2 = semanticPrimitives.Cmp_val b := by
  exact (simple_do_cmp_thm_ind vr).1

/- HOL4: simple_state_rel vr sr /\
  store_assign lnum x s.refs = SOME srefs' /\
  sr s t /\ sv_rel vr x y ==>
  ?trefs'. store_assign lnum y t.refs = SOME trefs' /\
  sr (s with refs := srefs') (t with refs := trefs') -/
theorem simple_state_rel_store_assign (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (lnum : Nat) (x : store_v v) (s : state κ φ) (srefs' : List (store_v v))
    (t : state κ' φ) (y : store_v v) :
    simple_state_rel vr sr ∧ semanticPrimitives.store_assign lnum x s.refs = some srefs' ∧
      sr s t ∧ sv_rel vr x y →
    ∃ trefs', semanticPrimitives.store_assign lnum y t.refs = some trefs' ∧
      sr { s with refs := srefs' } { t with refs := trefs' } := by
  rintro ⟨hs,ha,hst,hr⟩
  obtain ⟨ys,hy,hrel⟩ := semanticPrimitivesProps.LIST_REL_sv_rel_store_assign vr _ _ _ _ _ _
    ⟨hs.1 s t hst, hr, ha⟩
  exact ⟨ys,hy,hs.2.1 _ _ _ _ ⟨hst,hrel⟩⟩

/- HOL4: simple_state_rel vr sr /\
  store_alloc x s.refs = (srefs', lnum) /\
  sr s t /\ sv_rel vr x y ==>
  ?trefs'. store_alloc y t.refs = (trefs', lnum) /\
  sr (s with refs := srefs') (t with refs := trefs') -/
theorem simple_state_rel_store_alloc (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (x : store_v v) (s : state κ φ) (srefs' : List (store_v v)) (lnum : Nat)
    (t : state κ' φ) (y : store_v v) :
    simple_state_rel vr sr ∧ semanticPrimitives.store_alloc x s.refs = (srefs', lnum) ∧
      sr s t ∧ sv_rel vr x y →
    ∃ trefs', semanticPrimitives.store_alloc y t.refs = (trefs', lnum) ∧
      sr { s with refs := srefs' } { t with refs := trefs' } := by
  rintro ⟨hs,ha,hst,hr⟩
  cases ha
  have h := hs.1 s t hst
  refine ⟨t.refs ++ [y], Prod.ext rfl (Aux.PartB_LIST_REL_length _ _ _ h).symm, ?_⟩
  exact hs.2.1 _ _ _ _ ⟨hst, Aux.LIST_REL_append _ _ _ [x] [y] h ⟨hr, trivial⟩⟩

/- HOL4: simple_state_rel vr sr /\
  store_lookup lnum s.refs = SOME x /\
  sr s t ==>
  ?y. store_lookup lnum t.refs = SOME y /\ sv_rel vr x y -/
theorem simple_state_rel_store_lookup (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (lnum : Nat) (s : state κ φ) (x : store_v v) (t : state κ' φ) :
    simple_state_rel vr sr ∧ semanticPrimitives.store_lookup lnum s.refs = some x ∧ sr s t →
      ∃ y, semanticPrimitives.store_lookup lnum t.refs = some y ∧ sv_rel vr x y := by
  rintro ⟨hs,ha,hst⟩
  exact semanticPrimitivesProps.LIST_REL_sv_rel_store_lookup vr _ _ _ _ ⟨hs.1 s t hst,ha⟩

/- HOL4: simple_val_rel vr ==>
   ∀x y ls. vr x y ∧ v_to_char_list x = SOME ls ⇒ v_to_char_list y = SOME ls -/
theorem simple_v_to_char_list_v_rel (vr : v → v → Prop) :
    simple_val_rel vr →
      ∀ x y ls, vr x y ∧ v_to_char_list x = some ls → v_to_char_list y = some ls := by
  intro h x
  induction x using v_to_char_list.induct <;> rintro y ls ⟨hr,hx⟩
  · obtain ⟨⟨ys,rfl⟩,hs⟩ := (h.2 _ _ (by simp [isClosure])).mp hr
    cases ys <;> first | exact hx | contradiction
  · simp_all [v_to_char_list]
  · rename_i c t a x cond ih
    obtain ⟨⟨ys,rfl⟩,hs⟩ := (h.2 _ _ (by simp [isClosure])).mp hr
    rcases ys with _ | ⟨b,_ | ⟨z,_ | ⟨w,ws⟩⟩⟩ <;> simp [v_container_xs, LIST_REL] at hs
    have hb : b = Litv (.Char a) := ((h.2 _ _ (by simp [isClosure])).mp hs.1).1
    subst b
    rw [v_to_char_list] at hx ⊢
    rw [if_pos cond] at hx
    cases ex : v_to_char_list x <;> simp [ex, OPTION_MAP] at hx
    rw [if_pos (by assumption), ih z _ ⟨hs.2, ex⟩]
    exact congrArg some hx
  · simp_all [v_to_char_list]
  · unfold v_to_char_list at hx
    split at hx <;> grind

/- HOL4: simple_val_rel vr ==>
   ∀x y ls. vr x y ∧ v_to_list x = SOME ls ⇒
   ∃ls'. v_to_list y = SOME ls' /\ LIST_REL vr ls ls' -/
theorem simple_v_to_list_v_rel (vr : v → v → Prop) :
    simple_val_rel vr → ∀ x y ls, vr x y ∧ v_to_list x = some ls →
      ∃ ls', v_to_list y = some ls' ∧ LIST_REL vr ls ls' := by
  intro h x
  induction x using v_to_list.induct <;> rintro y ls ⟨hr,hx⟩
  · obtain ⟨⟨ys,rfl⟩,hs⟩ := (h.2 _ _ (by simp [isClosure])).mp hr
    cases ys <;> try contradiction
    refine ⟨ls, hx, ?_⟩
    rw [v_to_list] at hx
    rw [if_pos (by assumption)] at hx
    cases hx; trivial
  · simp_all [v_to_list]
  · rename_i c t a x cond ih
    obtain ⟨⟨ys,rfl⟩,hs⟩ := (h.2 _ _ (by simp [isClosure])).mp hr
    rcases ys with _ | ⟨b,_ | ⟨z,_ | ⟨w,ws⟩⟩⟩ <;> simp [v_container_xs, LIST_REL] at hs
    rw [v_to_list] at hx
    rw [if_pos cond] at hx
    cases ex : v_to_list x <;> simp [ex, OPTION_MAP] at hx
    obtain ⟨zs,hz,rel⟩ := ih z _ ⟨hs.2,ex⟩
    subst ls
    exact ⟨b :: zs, by rw [v_to_list, if_pos (by assumption), hz]; rfl, hs.1,rel⟩
  · simp_all [v_to_list]
  · unfold v_to_list at hx
    split at hx <;> grind

/- HOL4: simple_val_rel vr ==>
   ∀x y. LIST_REL vr x y ==> vr (list_to_v x) (list_to_v y) -/
theorem simple_v_rel_list_to_v (vr : v → v → Prop) :
    simple_val_rel vr → ∀ x y, LIST_REL vr x y → vr (list_to_v x) (list_to_v y) := by
  intro h xs
  induction xs with
  | nil =>
    intro ys hr
    cases ys <;> simp_all [LIST_REL, list_to_v]
    exact (h.2 _ _ (by simp [isClosure])).2 ⟨⟨[],rfl⟩,trivial⟩
  | cons x xs ih =>
    intro ys hr
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [list_to_v, list_to_v]
      exact (h.2 _ _ (by simp [isClosure])).2
        ⟨⟨_,rfl⟩,hr.1,ih ys hr.2,trivial⟩

/- HOL4: simple_val_rel vr ==>
   ∀vs ws str. LIST_REL vr vs ws ∧ vs_to_string vs = SOME str ==>
   vs_to_string ws = SOME str -/
theorem simple_vs_to_string_v_rel (vr : v → v → Prop) :
    simple_val_rel vr → ∀ vs ws str, LIST_REL vr vs ws ∧ vs_to_string vs = some str →
      vs_to_string ws = some str := by
  intro h xs
  induction xs using vs_to_string.induct <;> rintro ys str ⟨hr,he⟩
  · cases ys <;> first | exact he | contradiction
  · simp_all [vs_to_string]
  · rename_i s xs s2 hs ih
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hy : y = Litv (.StrLit s) := ((h.2 _ _ (by simp [isClosure])).mp hr.1).1
      subst y
      rw [vs_to_string] at he ⊢
      rw [hs] at he
      rw [ih ys _ ⟨hr.2,hs⟩]
      exact he
  · unfold vs_to_string at he
    split at he <;> grind

/- HOL4: simple_val_rel vr ==>
   ∀x y ws. vr x y ∧ v_to_words x = SOME ws ⇒
   v_to_words y = SOME ws -/
theorem simple_val_rel_v_to_words (vr : v → v → Prop) :
    simple_val_rel vr → ∀ x y ws, vr x y ∧ v_to_words x = some ws → v_to_words y = some ws := by
  intro h x y ws
  rintro ⟨hr,hw⟩
  have spec (P : List word64 → Prop) (he : option_some P = some ws) : P ws := by
    unfold option_some at he
    split at he
    · rename_i hex
      cases he
      exact Classical.epsilon_spec hex
    · contradiction
  have hx : v_to_list x = some (MAP (Litv ∘ ast.Word64) ws) := spec _ hw
  obtain ⟨ys,hy,hs⟩ := simple_v_to_list_v_rel vr h x y _ ⟨hr,hx⟩
  have eq : ys = MAP (Litv ∘ ast.Word64) ws := by
    clear hw hx hy spec
    induction ws generalizing ys with
    | nil => cases ys <;> first | rfl | contradiction
    | cons w ws ih =>
      cases ys with
      | nil => contradiction
      | cons z zs =>
        have hz : z = Litv (ast.Word64 w) :=
          ((h.2 _ _ (by simp [isClosure])).mp hs.1).1
        rw [hz, ih zs hs.2]; rfl
  unfold v_to_words at *
  rw [eq] at hy
  simpa only [hx,hy] using hw

/- HOL4: simple_val_rel vr ==>
   ∀x y s. vr x y ∧ v_to_mlstring x = SOME s ⇒
   v_to_mlstring y = SOME s -/
theorem simple_val_rel_v_to_mlstring (vr : v → v → Prop) :
    simple_val_rel vr → ∀ x y s, vr x y ∧ v_to_mlstring x = some s → v_to_mlstring y = some s := by
  intro h x y s
  rintro ⟨hr,hx⟩
  unfold v_to_mlstring at hx
  split at hx <;> try contradiction
  have he := ((h.2 _ _ (by simp [isClosure])).mp hr).1
  simp only [simple_basic_val_rel] at he
  subst y
  exact hx

/- HOL4: LIST_REL vr vs1 vs2 ∧
  EVERY (check_type ty) (MAP flat_to_v vs1) ∧
  simple_val_rel vr ⇒
  vs2 = vs1 -/
theorem check_type_LIST_REL_same (vr : v → v → Prop) (vs1 vs2 : List v) (ty : ast.prim_type) :
    LIST_REL vr vs1 vs2 ∧ EVERY (semanticPrimitives.check_type ty) (MAP flat_to_v vs1) ∧
      simple_val_rel vr → vs2 = vs1 := by
  have bad : ¬ semanticPrimitives.check_type ty (.Vectorv []) := by
    cases ty <;> try simp [semanticPrimitives.check_type, semanticPrimitives.Boolv]
    rename_i w
    cases w <;> simp [semanticPrimitives.check_type]
  induction vs1 generalizing vs2 with
  | nil => cases vs2 <;> simp [LIST_REL]
  | cons x xs ih =>
    cases vs2 with
    | nil => simp [LIST_REL]
    | cons y ys =>
      rintro ⟨⟨hr,ht⟩,⟨hc,hcs⟩,h⟩
      rw [ih ys ⟨ht,hcs,h⟩]
      apply congrArg (fun z => z :: xs)
      cases x <;> try exact (bad hc).elim
      · exact ((h.2 _ _ (by simp [isClosure])).mp hr).1
      · rename_i tag xs
        obtain ⟨⟨zs,rfl⟩,hs⟩ := (h.2 _ _ (by simp [isClosure])).mp hr
        simp only [flat_to_v] at hc
        split at hc <;> try split at hc <;> try contradiction
        all_goals
          rename_i he
          simp [Boolv] at he
          obtain ⟨_,rfl⟩ := he
          cases zs <;> first | rfl | contradiction

/- HOL4: simple_val_rel vr /\ simple_state_rel vr sr /\
  sr s1 s2 /\ vr v1 v2 /\
  index_witness_length s1.refs v1 = SOME n
  ==>
  index_witness_length s2.refs v2 = SOME n -/
theorem simple_index_witness_length (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (s1 : state κ φ) (s2 : state κ' φ) (v1 v2 : v) (n : Nat) :
    simple_val_rel vr ∧ simple_state_rel vr sr ∧ sr s1 s2 ∧ vr v1 v2 ∧
      index_witness_length s1.refs v1 = some n →
      index_witness_length s2.refs v2 = some n := by
  rintro ⟨h,hs,hr,hv,he⟩
  cases v1 <;> simp only [index_witness_length] at he <;> try contradiction
  · rename_i l
    have e : v2 = Litv l := ((h.2 _ _ (by simp [isClosure])).mp hv).1
    subst v2; cases l <;> exact he
  · rename_i b i
    have e : v2 = Loc b i := ((h.2 _ _ (by simp [isClosure])).mp hv).1
    subst v2
    rw [index_witness_length]
    split at he <;> try contradiction
    all_goals
      rename_i hx
      obtain ⟨y,hy,rel⟩ := simple_state_rel_store_lookup vr sr i s1 _ s2 ⟨hs,hx,hr⟩
      rw [hy]
      cases y <;> simp [sv_rel] at rel <;> first
        | rw [← rel]; exact he
        | simp only [LENGTH, ← Aux.PartB_LIST_REL_length _ _ _ rel]; exact he
  · obtain ⟨⟨ys,rfl⟩,rel⟩ := (h.2 _ _ (by simp [isClosure])).mp hv
    rw [index_witness_length, show LENGTH ys = _ from (Aux.PartB_LIST_REL_length _ _ _ rel).symm]
    exact he

/- HOL4: simple_val_rel vr /\ simple_state_rel vr sr /\ sr s1 s2 /\
  LIST_REL vr witnesses1 witnesses2 /\
  unsafe_index_bound (index_witness_length s1.refs) witnesses1 = SOME bound
  ==>
  unsafe_index_bound (index_witness_length s2.refs) witnesses2 = SOME bound -/
theorem simple_unsafe_index_bound (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (s1 : state κ φ) (s2 : state κ' φ) (witnesses1 witnesses2 : List v) (bound : Option Nat) :
    simple_val_rel vr ∧ simple_state_rel vr sr ∧ sr s1 s2 ∧ LIST_REL vr witnesses1 witnesses2 ∧
      backendProps.unsafe_index_bound (index_witness_length s1.refs) witnesses1 = some bound →
      backendProps.unsafe_index_bound (index_witness_length s2.refs) witnesses2 = some bound := by
  rintro ⟨h,hs,hr,rel,he⟩
  rcases witnesses1 with _ | ⟨x,_ | ⟨a,xs⟩⟩
  · cases witnesses2 <;> first | exact he | contradiction
  · rcases witnesses2 with _ | ⟨y,_ | ⟨b,ys⟩⟩ <;> simp only [LIST_REL, and_false] at rel <;> try contradiction
    rw [backendProps.unsafe_index_bound] at he ⊢
    cases hx : index_witness_length s1.refs x <;> rw [hx] at he <;> try contradiction
    rw [simple_index_witness_length vr sr s1 s2 x y _ ⟨h,hs,hr,rel.1,hx⟩]
    exact he
  · contradiction

end flatProps

namespace Aux.M4PartA
open Classical HOL flatLang flatSem flatProps ffi
open semanticPrimitives (store_v result Rval Rerr Rraise Rabort store_lookup store_assign store_alloc)
open semanticPrimitivesProps (sv_rel result_rel)
variable {κ κ' φ : Type} {vr : v → v → Prop} {sr : state κ φ → state κ' φ → Prop}

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def moves (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (a : Option (state κ φ × result v v)) (b : Option (state κ' φ × result v v)) :=
  ∀ u r, a = some (u,r) → ∃ w q, result_rel vr vr r q ∧ sr u w ∧ b = some (w,q)

theorem valMove {s : state κ φ} {t : state κ' φ} {x y}
    (st : sr s t) (h : vr x y) : moves vr sr (some (s,Rval x)) (some (t,Rval y)) := by
  rintro _ _ e
  cases e
  exact ⟨t,Rval y,h,st,rfl⟩

theorem raiseMove {s : state κ φ} {t : state κ' φ} {x y}
    (st : sr s t) (h : vr x y) :
    moves vr sr (some (s,Rerr (Rraise x))) (some (t,Rerr (Rraise y))) := by
  rintro _ _ e
  cases e
  exact ⟨t,Rerr (Rraise y),h,st,rfl⟩

theorem noneMove {b} : moves vr sr none b := by intros _ _ e; cases e

theorem args_nil {ys} (h : LIST_REL vr [] ys) : ys = [] := by
  cases ys <;> first | rfl | contradiction

theorem args_cons {x xs ys} (h : LIST_REL vr (x::xs) ys) :
    ∃ y zs, ys = y::zs ∧ vr x y ∧ LIST_REL vr xs zs := by
  cases ys with
  | nil => contradiction
  | cons y zs => exact ⟨_,_,rfl,h⟩

theorem related_el {α : Type} [Nonempty α] {R : α → α → Prop} {xs ys} (h : LIST_REL R xs ys)
    {n : Nat} (hn : n < LENGTH xs) : R (EL n xs) (EL n ys) := by
  have hl := Aux.PartB_LIST_REL_length _ _ _ h
  have hm : n < ys.length := hl ▸ (show n < xs.length from hn)
  rw [Aux.PartB_EL_eq n _ hn,Aux.PartB_EL_eq n _ hm]
  exact ((Aux.PartB_LIST_REL_iff _ _ _).mp h).2 _ hn hm

theorem related_rep {α : Type} {R : α → α → Prop} {x y} (h : R x y) (n : Nat) :
    LIST_REL R (REPLICATE n x) (REPLICATE n y) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h,ih⟩

theorem literal (hv : simple_val_rel vr) (l) : vr (Litv l) (Litv l) :=
  (hv.2 _ _ (by simp [isClosure])).mpr ⟨rfl,trivial⟩

theorem location (hv : simple_val_rel vr) (b n) : vr (Loc b n) (Loc b n) :=
  (hv.2 _ _ (by simp [isClosure])).mpr ⟨rfl,trivial⟩

theorem constructorV (hv : simple_val_rel vr) (c) : vr (Conv c []) (Conv c []) :=
  (hv.2 _ _ (by simp [isClosure])).mpr ⟨⟨_,rfl⟩,trivial⟩

theorem vectorV (hv : simple_val_rel vr) {xs ys} (h : LIST_REL vr xs ys) :
    vr (Vectorv xs) (Vectorv ys) :=
  (hv.2 _ _ (by simp [isClosure])).mpr ⟨⟨_,rfl⟩,h⟩

theorem flatV (hv : simple_val_rel vr) (x) : vr (v_to_flat x) (v_to_flat x) := by
  cases x <;> simp only [v_to_flat]
  all_goals repeat' split
  all_goals first | exact literal hv _ | exact constructorV hv _ | exact vectorV hv trivial

theorem lit_eq (hv : simple_val_rel vr) {l y} (h : vr (Litv l) y) : y = Litv l :=
  ((hv.2 _ _ (by simp [isClosure])).mp h).1

theorem loc_eq (hv : simple_val_rel vr) {b n y} (h : vr (Loc b n) y) : y = Loc b n :=
  ((hv.2 _ _ (by simp [isClosure])).mp h).1

theorem con_eq (hv : simple_val_rel vr) {c xs y} (h : vr (Conv c xs) y) :
    ∃ ys, y = Conv c ys ∧ LIST_REL vr xs ys := by
  obtain ⟨⟨ys,rfl⟩,rel⟩ := (hv.2 _ _ (by simp [isClosure])).mp h
  exact ⟨ys,rfl,rel⟩

theorem vec_eq (hv : simple_val_rel vr) {xs y} (h : vr (Vectorv xs) y) :
    ∃ ys, y = Vectorv ys ∧ LIST_REL vr xs ys := by
  obtain ⟨⟨ys,rfl⟩,rel⟩ := (hv.2 _ _ (by simp [isClosure])).mp h
  exact ⟨ys,rfl,rel⟩

theorem bool_eq (hv : simple_val_rel vr) {x y} (h : vr x y) (p : Prop) :
    (x = Boolv p) = (y = Boolv p) := by
  apply propext
  constructor
  · rintro rfl
    obtain ⟨ys,rfl,rel⟩ := con_eq hv h
    rw [args_nil rel]; rfl
  · rintro rfl
    have hn : ¬ isClosure x := by rw [hv.1 _ _ h]; simp [isClosure,Boolv]
    have hr := (hv.2 _ _ hn).mp h
    cases x <;> simp [simple_basic_val_rel, v_container_xs, Boolv] at hr ⊢
    rename_i c xs
    cases xs <;> simp_all [LIST_REL]

theorem assignMove (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    {s t} (st : sr s t) (n : Nat) {x y} (h : sv_rel vr x y) :
    moves vr sr
      (match store_assign n x s.refs with
      | none => none | some a => some ({s with refs := a},Rval Unitv))
      (match store_assign n y t.refs with
      | none => none | some b => some ({t with refs := b},Rval Unitv)) := by
  cases e : store_assign n x s.refs with
  | none => exact noneMove
  | some a =>
    obtain ⟨b,g,rel⟩ := simple_state_rel_store_assign vr sr n _ s _ t _ ⟨hs,e,st,h⟩
    rw [g]
    exact valMove rel (constructorV hv _)

theorem allocMove (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    {s t} (st : sr s t) (b : Prop) {x y} (h : sv_rel vr x y) :
    moves vr sr
      (some ({s with refs := (store_alloc x s.refs).1},Rval (Loc b (store_alloc x s.refs).2)))
      (some ({t with refs := (store_alloc y t.refs).1},Rval (Loc b (store_alloc y t.refs).2))) := by
  obtain ⟨a,g,rel⟩ := simple_state_rel_store_alloc vr sr x s _ _ t y ⟨hs,rfl,st,h⟩
  rw [g]
  exact valMove rel (location hv _ _)

theorem lookupW (hs : simple_state_rel vr sr) {s t} (st : sr s t) {n xs}
    (e : store_lookup n s.refs = some (.W8array xs)) :
    store_lookup n t.refs = some (.W8array xs) := by
  obtain ⟨y,g,h⟩ := simple_state_rel_store_lookup vr sr n s _ t ⟨hs,e,st⟩
  cases y <;> simp [sv_rel] at h
  subst xs; exact g

theorem lookupA (hs : simple_state_rel vr sr) {s t} (st : sr s t) {n xs}
    (e : store_lookup n s.refs = some (.Varray xs)) :
    ∃ ys, store_lookup n t.refs = some (.Varray ys) ∧ LIST_REL vr xs ys := by
  obtain ⟨y,g,h⟩ := simple_state_rel_store_lookup vr sr n s _ t ⟨hs,e,st⟩
  cases y <;> simp [sv_rel] at h
  exact ⟨_,g,h⟩

theorem typed_eq (hv : simple_val_rel vr) {x y} (h : vr x y) (ty : ast.prim_type)
    (hc : check_type ty x) : y = x := by
  cases ty <;> simp only [check_type] at hc
  all_goals first
    | rcases hc with rfl | rfl <;> first | exact (Iff.of_eq (bool_eq hv h True)).mp rfl | exact (Iff.of_eq (bool_eq hv h False)).mp rfl
    | obtain ⟨_,rfl⟩ := hc; exact lit_eq hv h
    | rename_i w; cases w <;> obtain ⟨_,rfl⟩ := hc <;> exact lit_eq hv h

theorem dest_eq (hv : simple_val_rel vr) {x y} (h : vr x y) :
    dest_Litv y = dest_Litv x := by
  cases x
  · rw [lit_eq hv h]
  · obtain ⟨_,rfl,_⟩ := con_eq hv h; rfl
  all_goals
    first
    | rw [loc_eq hv h]
    | obtain ⟨_,rfl,_⟩ := vec_eq hv h; rfl
    | have hc := (Iff.of_eq (hv.1 _ _ h)).mp (by simp [isClosure])
      cases y <;> simp_all [isClosure,dest_Litv]

theorem test_move (hv : simple_val_rel vr) {x y z w} (h : vr x y) (g : vr z w)
    (a : ast.test) (ty : ast.prim_type) (b)
    (e : do_test a ty x z = semanticPrimitives.Eq_val b) :
    do_test a ty y w = semanticPrimitives.Eq_val b := by
  cases a
  · rw [do_test] at e
    split at e
    · rename_i p
      rw [typed_eq hv h ty p.1,typed_eq hv g ty p.2,do_test]
      rw [if_pos p]; exact e
    · contradiction
  all_goals simp only [do_test,dest_eq hv h,dest_eq hv g] at e ⊢; exact e

theorem good_thunk (hv : simple_val_rel vr) (hs : simple_state_rel vr sr) {s t} (st : sr s t)
    {x y} (h : vr x y) (m) (e : ¬bad_thunk_update m x s.refs) :
    ¬bad_thunk_update m y t.refs := by
  rintro ⟨rfl,hb⟩
  apply hb
  have hx : dest_thunk [x] s.refs = NotThunk := by
    apply Classical.byContradiction
    intro hn
    exact e ⟨rfl,hn⟩
  cases x
  · rw [lit_eq hv h]; rfl
  · obtain ⟨_,rfl,_⟩ := con_eq hv h; rfl
  · have hc := (Iff.of_eq (hv.1 _ _ h)).mp (by simp [isClosure])
    cases y <;> simp [isClosure,dest_thunk] at hc ⊢
  · have hc := (Iff.of_eq (hv.1 _ _ h)).mp (by simp [isClosure])
    cases y <;> simp [isClosure,dest_thunk] at hc ⊢
  · rename_i b n
    rw [loc_eq hv h]
    have rel := semanticPrimitivesProps.LIST_REL_OPTREL_store_lookup _ _ _ n (hs.1 s t st)
    simp only [dest_thunk] at hx ⊢
    cases a : store_lookup n s.refs <;> cases d : store_lookup n t.refs <;>
      simp only [a,d,OPTREL] at hx rel <;> try contradiction
    rename_i x z
    cases x <;> cases z <;> simp [sv_rel] at rel <;> try rfl
    rename_i m _ _ _
    cases m <;> simp_all <;> split at hx <;> contradiction
  · obtain ⟨_,rfl,_⟩ := vec_eq hv h; rfl

theorem assignSome (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    {s t} (st : sr s t) (n : Nat) {x y} (h : sv_rel vr x y) :
    moves vr sr
      (match store_assign n x s.refs with
      | some a => some ({s with refs := a},Rval Unitv) | none => none)
      (match store_assign n y t.refs with
      | some b => some ({t with refs := b},Rval Unitv) | none => none) := by
  cases e : store_assign n x s.refs with
  | none => exact noneMove
  | some a =>
    obtain ⟨b,g,rel⟩ := simple_state_rel_store_assign vr sr n _ s _ t _ ⟨hs,e,st,h⟩
    rw [g]
    exact valMove rel (constructorV hv _)

theorem assignDefault (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    {s t} (st : sr s t) (n : Nat) {x y} (h : sv_rel vr x y) :
    moves vr sr
      (match store_assign n x s.refs with
      | some a => some ({s with refs := a},Rval Unitv) | _ => none)
      (match store_assign n y t.refs with
      | some b => some ({t with refs := b},Rval Unitv) | _ => none) := by
  cases e : store_assign n x s.refs with
  | none => exact noneMove
  | some a =>
    obtain ⟨b,g,rel⟩ := simple_state_rel_store_assign vr sr n _ s _ t _ ⟨hs,e,st,h⟩
    rw [g]
    exact valMove rel (constructorV hv _)


theorem copyVector (hv : simple_val_rel vr) {s t} (st : sr s t)
    {a b : Option (List v)} :
    OPTREL (LIST_REL vr) a b →
    moves vr sr
      (some (s,match a with | none => Rerr (Rraise subscript_exn_v) | some xs => Rval (Vectorv xs)))
      (some (t,match b with | none => Rerr (Rraise subscript_exn_v) | some ys => Rval (Vectorv ys))) := by
  intro h
  cases a <;> cases b <;> try contradiction
  · exact raiseMove st (constructorV hv _)
  · exact valMove st (vectorV hv h)

theorem copyArray (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    {s t} (st : sr s t) (n : Nat) {a b : Option (List v)} :
    OPTREL (LIST_REL vr) a b →
    moves vr sr
      (match a with
      | none => some (s,Rerr (Rraise subscript_exn_v))
      | some xs => match store_assign n (.Varray xs) s.refs with
        | some refs => some ({s with refs := refs}, Rval Unitv)
        | _ => none)
      (match b with
      | none => some (t,Rerr (Rraise subscript_exn_v))
      | some ys => match store_assign n (.Varray ys) t.refs with
        | some refs => some ({t with refs := refs}, Rval Unitv)
        | _ => none) := by
  intro h
  cases a <;> cases b <;> try contradiction
  · exact raiseMove st (constructorV hv _)
  · simp only
    apply assignDefault hv hs st
    exact h


theorem simulate (hv : simple_val_rel vr) (hs : simple_state_rel vr sr)
    (s : state κ φ) (t : state κ' φ) (st : sr s t) (o : op) (vs ys : List v)
    (ls : LIST_REL vr vs ys) : moves vr sr (do_app s o vs) (do_app t o ys) := by
  cases o
  case' Src a => cases a
  case' ThunkOp m => cases m
  all_goals try exact noneMove
  case Equality | PolyCompare =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · exact noneMove
    · rename_i b hb
      rw [simple_do_cmp_thm vr _ _ _ _ _ ⟨hv,hb,h0,h1⟩]
      first | exact valMove st (literal hv _) | exact valMove st (constructorV hv _)
  case PtrEq =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · exact noneMove
    · rename_i b hb
      rw [simple_do_cmp_thm vr _ _ _ _ _ ⟨hv,hb,h0,h1⟩, hs.2.2.2.2.2.2.1 s t st]
      exact valMove (hs.2.2.2.2.2.2.2 s t _ st) (constructorV hv _)
  case Test =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · exact noneMove
    · rename_i b hb
      rw [test_move hv h0 h1 _ _ _ hb]
      exact valMove st (constructorV hv _)
  case Arith =>
    delta do_app
    try dsimp only
    split
    · rename_i hty
      rw [check_type_LIST_REL_same vr _ _ _ ⟨ls,hty,hv⟩,if_pos hty]
      repeat' split
      all_goals first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | exact valMove st (flatV hv _)
    · exact noneMove
  case FromTo =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · rename_i hty
      have he := check_type_LIST_REL_same vr [x0] [y0] _ ⟨⟨h0,trivial⟩,⟨hty,trivial⟩,hv⟩
      rw [(List.cons.inj he).1,if_pos hty]
      repeat' split
      all_goals first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | exact valMove st (flatV hv _)
    · exact noneMove
  case UnsafeIndexArith | UnsafeIndexTest =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    delta do_app
    try dsimp only
    split
    · exact noneMove
    · rename_i b hb
      rw [simple_unsafe_index_bound vr sr s t _ _ _ ⟨hv,hs,st,tail2,hb⟩]
      simp only
      repeat' split
      all_goals first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | exact valMove st (flatV hv _)
  case Opref =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    exact allocMove hv hs st _ (show sv_rel vr (.Refv x0) (.Refv y0) from h0)
  case Id =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    exact valMove st h0
  case Strsub | Strsub_unsafe | ConfigGC =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    repeat' split
    all_goals first
      | exact noneMove
      | exact valMove st (literal hv _)
      | exact valMove st (constructorV hv _)
      | exact raiseMove st (constructorV hv _)
      | exact valMove st (flatV hv _)
  case Strlen =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    repeat' split
    all_goals first
      | exact noneMove
      | exact valMove st (literal hv _)
      | exact valMove st (constructorV hv _)
      | exact raiseMove st (constructorV hv _)
      | exact valMove st (flatV hv _)
  case StrScanEq | StrScanNeq =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    rename_i x3 ys4
    cases x3 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys4 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain ⟨y3,_,rfl,h3,tail4⟩ := args_cons tail3
    obtain rfl := lit_eq hv h3
    obtain rfl := args_nil tail4
    delta do_app
    try dsimp only
    repeat' split
    all_goals first
      | exact noneMove
      | exact valMove st (literal hv _)
      | exact valMove st (constructorV hv _)
      | exact raiseMove st (constructorV hv _)
      | exact valMove st (flatV hv _)
  case CopyStrStr =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain rfl := args_nil tail3
    delta do_app
    try dsimp only
    repeat' split
    all_goals first
      | exact noneMove
      | exact valMove st (literal hv _)
      | exact valMove st (constructorV hv _)
      | exact raiseMove st (constructorV hv _)
      | exact valMove st (flatV hv _)
  case Vlength =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨zs,rfl,hz⟩ := vec_eq hv h0
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
    rw [← len]
    first | exact valMove st (literal hv _) | exact valMove st (constructorV hv _)
  case LenEq =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨zs,rfl,hz⟩ := con_eq hv h0
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
    rw [← len]
    first | exact valMove st (literal hv _) | exact valMove st (constructorV hv _)
  case TagLenEq =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i tag args
    cases tag <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨zs,rfl,hz⟩ := con_eq hv h0
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
    rw [← len]
    exact valMove st (constructorV hv _)
  case Vsub | Vsub_unsafe =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨zs,rfl,hz⟩ := vec_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
    rw [← len]
    repeat' split
    all_goals first
      | exact noneMove
      | exact raiseMove st (constructorV hv _)
      | apply valMove st; apply related_el hz; first | exact (by assumption : _ ∧ _).2 | apply Nat.lt_of_not_ge; assumption
  case Opassign =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    exact assignSome hv hs st _ (show sv_rel vr (.Refv x1) (.Refv y1) from h1)
  case AallocFixed =>
    delta do_app
    try dsimp only
    exact allocMove hv hs st _ (show sv_rel vr (.Varray vs) (.Varray ys) from ls)
  case Aalloc =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · exact raiseMove st (constructorV hv _)
    · apply allocMove hv hs st
      exact related_rep h1 _
  case Aw8alloc =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · exact raiseMove st (constructorV hv _)
    · apply allocMove hv hs st
      rfl
  case Implode =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · rename_i e
      rw [simple_v_to_char_list_v_rel vr hv _ _ _ ⟨h0,e⟩]
      exact valMove st (literal hv _)
    · exact noneMove
  case Explode =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · rw [lit_eq hv h0]
      apply valMove st
      apply simple_v_rel_list_to_v vr hv
      generalize mlstring.explode _ = cs
      induction cs with
      | nil => trivial
      | cons c cs ih => exact ⟨literal hv _,ih⟩
    · exact noneMove
  case Strcat | VfromList =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · rename_i e
      obtain ⟨ws,hw,rel⟩ := simple_v_to_list_v_rel vr hv _ _ _ ⟨h0,e⟩
      rw [hw]
      first
      | exact valMove st (vectorV hv rel)
      | simp only
        split
        · rename_i he
          rw [simple_vs_to_string_v_rel vr hv _ _ _ ⟨rel,he⟩]
          exact valMove st (literal hv _)
        · exact noneMove
    · exact noneMove
  case ListAppend =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · rename_i e f
      obtain ⟨ws,hw,rel⟩ := simple_v_to_list_v_rel vr hv _ _ _ ⟨h0,e⟩
      obtain ⟨zs,hz,rel'⟩ := simple_v_to_list_v_rel vr hv _ _ _ ⟨h1,f⟩
      rw [hw,hz]
      exact valMove st (simple_v_rel_list_to_v vr hv _ _ (Aux.LIST_REL_append _ _ _ _ _ rel rel'))
    · exact noneMove
  case AllocThunk =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · exact noneMove
    · rename_i he
      rw [if_neg (good_thunk hv hs st h0 _ he)]
      apply allocMove hv hs st
      exact And.intro rfl h0
  case UpdateThunk =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · exact noneMove
    · rename_i he
      rw [if_neg (not_or.mpr ⟨(not_or.mp he).1,good_thunk hv hs st h1 _ (not_or.mp he).2⟩)]
      apply assignSome hv hs st
      exact And.intro rfl h1
  case Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | XorAw8Str_unsafe =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · rename_i hw
      rw [lookupW hs st hw]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case Aw8ScanEq | Aw8ScanNeq =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    rename_i x3 ys4
    cases x3 <;> try exact noneMove
    cases ys4 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain ⟨y3,_,rfl,h3,tail4⟩ := args_cons tail3
    obtain rfl := loc_eq hv h3
    obtain rfl := args_nil tail4
    delta do_app
    try dsimp only
    split
    · rename_i hw
      rw [lookupW hs st hw]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case Aw8length =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · rename_i hw
      rw [lookupW hs st hw]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case Aw8update | Aw8update_unsafe | CopyAw8Str =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain rfl := args_nil tail3
    delta do_app
    try dsimp only
    split
    · rename_i hw
      rw [lookupW hs st hw]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case Aw8updateBit | Aw8updateBit_unsafe =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases ys3 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := args_nil tail3
    delta do_app
    try dsimp only
    rw [← bool_eq hv h2 True,← bool_eq hv h2 False]
    split
    · rename_i hw
      rw [lookupW hs st hw]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case CopyStrAw8 =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    rename_i x3 ys4
    cases x3 <;> try exact noneMove
    cases ys4 <;> try exact noneMove
    rename_i x4 ys5
    cases x4 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys5 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain ⟨y3,_,rfl,h3,tail4⟩ := args_cons tail3
    obtain rfl := loc_eq hv h3
    obtain ⟨y4,_,rfl,h4,tail5⟩ := args_cons tail4
    obtain rfl := lit_eq hv h4
    obtain rfl := args_nil tail5
    delta do_app
    try dsimp only
    split
    · rename_i hw
      rw [lookupW hs st hw]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case CopyAw8Aw8 =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    rename_i x3 ys4
    cases x3 <;> try exact noneMove
    cases ys4 <;> try exact noneMove
    rename_i x4 ys5
    cases x4 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys5 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain ⟨y3,_,rfl,h3,tail4⟩ := args_cons tail3
    obtain rfl := loc_eq hv h3
    obtain ⟨y4,_,rfl,h4,tail5⟩ := args_cons tail4
    obtain rfl := lit_eq hv h4
    obtain rfl := args_nil tail5
    delta do_app
    try dsimp only
    split
    · rename_i hwa hwb
      rw [lookupW hs st hwa, lookupW hs st hwb]
      simp only
      repeat' first
        | exact noneMove
        | exact valMove st (literal hv _)
        | exact valMove st (constructorV hv _)
        | exact raiseMove st (constructorV hv _)
        | apply assignMove hv hs st; rfl
        | apply assignSome hv hs st; rfl
        | apply assignDefault hv hs st; rfl
        | split
    · exact noneMove
  case FFI =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := lit_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := loc_eq hv h1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · rename_i hw
      rw [lookupW hs st hw,hs.2.2.2.2.1 s t st]
      simp only
      split
      · split
        · rename_i ha
          obtain ⟨b,hb,rel⟩ := simple_state_rel_store_assign vr sr _ _ s _ t _ ⟨hs,ha,st,show sv_rel vr (.W8array _) (.W8array _) from rfl⟩
          rw [hb]
          exact valMove (hs.2.2.2.2.2.1 _ _ _ _ ⟨rel,rfl⟩) (constructorV hv _)
        · exact noneMove
      · rintro _ _ e
        cases e
        exact ⟨_,_,by rfl,st,rfl⟩
    · exact noneMove
  case Asub | Asub_unsafe =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain rfl := args_nil tail2
    delta do_app
    try dsimp only
    split
    · rename_i hw
      obtain ⟨zs,hw',hz⟩ := lookupA hs st hw
      rw [hw']
      simp only
      have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
      rw [← len]
      repeat' first
        | exact noneMove
        | exact raiseMove st (constructorV hv _)
        | exact valMove st (literal hv _)
        | apply valMove st; apply related_el hz; apply Nat.lt_of_not_ge; assumption
        | split
    · exact noneMove
  case Alength =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    split
    · rename_i hw
      obtain ⟨zs,hw',hz⟩ := lookupA hs st hw
      rw [hw']
      simp only
      have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
      rw [← len]
      repeat' first
        | exact noneMove
        | exact raiseMove st (constructorV hv _)
        | exact valMove st (literal hv _)
        | apply valMove st; apply related_el hz; apply Nat.lt_of_not_ge; assumption
        | split
    · exact noneMove
  case Aupdate | Aupdate_unsafe =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases ys3 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := args_nil tail3
    delta do_app
    try dsimp only
    split
    · rename_i hw
      obtain ⟨zs,hw',hz⟩ := lookupA hs st hw
      rw [hw']
      simp only
      have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
      rw [← len]
      repeat' first
        | exact noneMove
        | exact raiseMove st (constructorV hv _)
        | exact valMove st (literal hv _)
        | apply valMove st; apply related_el hz; apply Nat.lt_of_not_ge; assumption
        | apply assignMove hv hs st; exact Aux.LIST_REL_LUPDATE vr _ _ h2 _ _ _ hz
        | split
    · exact noneMove
  case GlobalVarAlloc =>
    cases vs <;> try exact noneMove
    obtain rfl := args_nil ls
    delta do_app
    try dsimp only
    apply valMove _ (constructorV hv _)
    apply hs.2.2.2.1
    exact ⟨st,Aux.LIST_REL_append _ _ _ _ _ (hs.2.2.1 s t st)
      (related_rep (show OPTREL vr none none from trivial) _)⟩
  case GlobalVarInit =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases ys1 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := args_nil tail1
    delta do_app
    try dsimp only
    have rel := hs.2.2.1 s t st
    have len : LENGTH s.globals = LENGTH t.globals := Aux.PartB_LIST_REL_length _ _ _ rel
    rw [← len]
    split
    · rename_i h
      have he := related_el rel h.1
      rename_i n
      have eq : IS_NONE (EL n t.globals) := by
        have ha := h.2
        revert ha
        generalize EL _ s.globals = a at he ⊢
        generalize EL _ t.globals = b at he ⊢
        cases a <;> cases b <;> simp [OPTREL,IS_NONE] at *
      rw [if_pos ⟨h.1,eq⟩]
      apply valMove _ (constructorV hv _)
      exact hs.2.2.2.1 _ _ _ _ ⟨st,Aux.LIST_REL_LUPDATE (OPTREL vr) (some x0) (some y0) h0 _ _ _ rel⟩
    · exact noneMove
  case GlobalVarLookup =>
    cases vs <;> try exact noneMove
    obtain rfl := args_nil ls
    delta do_app
    try dsimp only
    have rel := hs.2.2.1 s t st
    have len : LENGTH s.globals = LENGTH t.globals := Aux.PartB_LIST_REL_length _ _ _ rel
    rw [← len]
    split
    · rename_i h
      have he := related_el rel h.1
      have ha := h.2
      rw [if_pos (show _ ∧ _ from ⟨h.1,by
        revert ha
        generalize EL _ s.globals = a at he ⊢
        generalize EL _ t.globals = b at he ⊢
        cases a <;> cases b <;> simp [OPTREL,IS_SOME] at *⟩)]
      apply valMove st
      generalize EL _ s.globals = a at he ha ⊢
      generalize EL _ t.globals = b at he ⊢
      cases a <;> cases b <;> first | exact he | contradiction | simp [IS_SOME] at ha
    · exact noneMove
  case CopyVecVec =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨zs,rfl,hz⟩ := vec_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain rfl := args_nil tail3
    delta do_app
    try dsimp only
    apply copyVector hv st
    exact semanticPrimitivesProps.LIST_REL_copy_array vr _ _ _ _ _ _ ⟨hz,trivial⟩
  case CopyArrVec =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain rfl := args_nil tail3
    delta do_app
    try dsimp only
    split
    · rename_i hw
      obtain ⟨zs,hw',hz⟩ := lookupA hs st hw
      rw [hw']
      simp only
      apply copyVector hv st
      exact semanticPrimitivesProps.LIST_REL_copy_array vr _ _ _ _ _ _ ⟨hz,trivial⟩
    · exact noneMove
  case CopyVecArr =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    rename_i x3 ys4
    cases x3 <;> try exact noneMove
    cases ys4 <;> try exact noneMove
    rename_i x4 ys5
    cases x4 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys5 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain ⟨zs,rfl,hz⟩ := vec_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain ⟨y3,_,rfl,h3,tail4⟩ := args_cons tail3
    obtain rfl := loc_eq hv h3
    obtain ⟨y4,_,rfl,h4,tail5⟩ := args_cons tail4
    obtain rfl := lit_eq hv h4
    obtain rfl := args_nil tail5
    delta do_app
    try dsimp only
    split
    · rename_i hw
      obtain ⟨ds,hw',hd⟩ := lookupA hs st hw
      rw [hw']
      simp only
      apply copyArray hv hs st
      exact semanticPrimitivesProps.LIST_REL_copy_array vr _ _ _ _ _ _ ⟨hz,And.intro rfl hd⟩
    · exact noneMove
  case CopyArrArr =>
    cases vs <;> try exact noneMove
    rename_i x0 ys1
    cases x0 <;> try exact noneMove
    cases ys1 <;> try exact noneMove
    rename_i x1 ys2
    cases x1 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys2 <;> try exact noneMove
    rename_i x2 ys3
    cases x2 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys3 <;> try exact noneMove
    rename_i x3 ys4
    cases x3 <;> try exact noneMove
    cases ys4 <;> try exact noneMove
    rename_i x4 ys5
    cases x4 <;> try exact noneMove
    rename_i lit
    cases lit <;> try exact noneMove
    cases ys5 <;> try exact noneMove
    obtain ⟨y0,_,rfl,h0,tail1⟩ := args_cons ls
    obtain rfl := loc_eq hv h0
    obtain ⟨y1,_,rfl,h1,tail2⟩ := args_cons tail1
    obtain rfl := lit_eq hv h1
    obtain ⟨y2,_,rfl,h2,tail3⟩ := args_cons tail2
    obtain rfl := lit_eq hv h2
    obtain ⟨y3,_,rfl,h3,tail4⟩ := args_cons tail3
    obtain rfl := loc_eq hv h3
    obtain ⟨y4,_,rfl,h4,tail5⟩ := args_cons tail4
    obtain rfl := lit_eq hv h4
    obtain rfl := args_nil tail5
    delta do_app
    try dsimp only
    split
    · rename_i ha hb
      obtain ⟨zs,ha',hz⟩ := lookupA hs st ha
      obtain ⟨ds,hb',hd⟩ := lookupA hs st hb
      rw [ha',hb']
      simp only
      apply copyArray hv hs st
      exact semanticPrimitivesProps.LIST_REL_copy_array vr _ _ _ _ _ _ ⟨hz,And.intro rfl hd⟩
    · exact noneMove
  case El =>
    cases vs <;> try exact noneMove
    rename_i x xs
    cases x <;> try exact noneMove
    · cases xs <;> try exact noneMove
      obtain ⟨y,_,rfl,hy,ht⟩ := args_cons ls
      obtain rfl := args_nil ht
      obtain ⟨zs,rfl,hz⟩ := con_eq hv hy
      delta do_app
      dsimp only
      have len : LENGTH _ = LENGTH zs := Aux.PartB_LIST_REL_length _ _ _ hz
      rw [← len]
      split
      · exact valMove st (related_el hz (by assumption))
      · exact noneMove
    · cases xs <;> try exact noneMove
      obtain ⟨y,_,rfl,hy,ht⟩ := args_cons ls
      obtain rfl := args_nil ht
      obtain rfl := loc_eq hv hy
      delta do_app
      dsimp only
      split
      · exact noneMove
      split
      · rename_i he
        obtain ⟨z,hz,hr⟩ := simple_state_rel_store_lookup vr sr _ s _ t ⟨hs,he,st⟩
        rw [hz]
        cases z <;> simp [sv_rel] at hr
        exact valMove st hr
      · exact noneMove

end Aux.M4PartA

namespace flatProps
open HOL flatLang flatSem backend_common ffi
open ast (varN)
open semanticPrimitives (store_v result Rval Rerr Rraise Rabort Rtype_error
  Match No_match Match_type_error)
open semanticPrimitivesProps (sv_rel)

variable {κ κ' φ : Type}

/- HOL4: simple_val_rel vr /\
  simple_state_rel vr sr ==>
  !s1 vs1 t1 r1 s2 vs2.
  do_app s1 op vs1 = SOME (t1, r1) ==>
  sr s1 s2 /\ LIST_REL vr vs1 vs2
  ==>
  ?t2 r2. result_rel vr vr r1 r2 /\
  sr t1 t2 /\ do_app s2 op vs2 = SOME (t2, r2) -/
theorem simple_do_app_thm (vr : v → v → Prop) (sr : state κ φ → state κ' φ → Prop)
    (op : flatLang.op) :
    simple_val_rel vr ∧ simple_state_rel vr sr →
    ∀ s1 vs1 t1 r1 s2 vs2, do_app s1 op vs1 = some (t1, r1) →
      sr s1 s2 ∧ LIST_REL vr vs1 vs2 →
      ∃ t2 r2, semanticPrimitivesProps.result_rel vr vr r1 r2 ∧
        sr t1 t2 ∧ do_app s2 op vs2 = some (t2, r2) := by
  rintro ⟨hv,hs⟩ s xs u r t ys h ⟨st,ls⟩
  exact Aux.M4PartA.simulate hv hs s t st op xs ys ls u r h

/- HOL4: evaluate env s [Mat tra e pes] =
  case evaluate env s [e] of
  | (s, Rval v) =>
      if pmatch_rows pes s (HD v) <> Match_type_error
      then evaluate_match env s (HD v) pes bind_exn_v
      else (s,Rerr (Rabort Rtype_error))
  | res => res -/
theorem evaluate_Mat (env : environment v) (s : state κ φ) (t : tra) (e : exp) (pes : List (pat × exp)) :
    evaluate env s [Mat t e pes] =
      match evaluate env s [e] with
      | (s, Rval xs) =>
        if pmatch_rows pes s (HD xs) ≠ Match_type_error
        then evaluate_match env s (HD xs) pes bind_exn_v
        else (s, Rerr (Rabort Rtype_error))
      | res => res := by
  rw [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1]
  unfold evaluate_match
  split <;> simp <;> split <;> simp_all

/- HOL4: evaluate env s [Handle _ e pes] =
  case evaluate env s [e] of
  | (s, Rerr (Rraise v)) =>
      if pmatch_rows pes s v <> Match_type_error
      then evaluate_match env s v pes v
      else (s,Rerr (Rabort Rtype_error))
  | res => res -/
theorem evaluate_Handle (env : environment v) (s : state κ φ) (t : tra) (e : exp) (pes : List (pat × exp)) :
    evaluate env s [Handle t e pes] =
      match evaluate env s [e] with
      | (s, Rerr (Rraise x)) =>
        if pmatch_rows pes s x ≠ Match_type_error
        then evaluate_match env s x pes x
        else (s, Rerr (Rabort Rtype_error))
      | res => res := by
  rw [flatSem.evaluate_def.2.2.2.2.1]
  unfold evaluate_match
  split <;> simp <;> split <;> simp_all

/- HOL4: evaluate_match env s v [] err_v =
    (s, Rerr(Rraise err_v)) -/
theorem evaluate_match_NIL (env : environment v) (s : state κ φ) (x err_v : v) :
    evaluate_match env s x [] err_v = (s, Rerr (Rraise err_v)) := by
  rfl

/- HOL4: evaluate_match env s v ((p,e)::pes) err_v =
    case pmatch s p v [] of
    | No_match => evaluate_match env s v pes err_v
    | Match_type_error => (s, Rerr(Rabort Rtype_error))
    | Match env_v' =>
        if ALL_DISTINCT (pat_bindings p) /\
           pmatch_rows pes s v <> Match_type_error
        then evaluate (env with v := env_v' ++ env.v) s [e]
        else (s, Rerr(Rabort Rtype_error)) -/
theorem evaluate_match_CONS (env : environment v) (s : state κ φ) (x : v) (p : pat) (e : exp)
    (pes : List (pat × exp)) (err_v : v) :
    evaluate_match env s x ((p, e) :: pes) err_v =
      match pmatch s p x [] with
      | No_match => evaluate_match env s x pes err_v
      | Match_type_error => (s, Rerr (Rabort Rtype_error))
      | Match env_v' =>
        if ALL_DISTINCT (pat_bindings p) ∧ pmatch_rows pes s x ≠ Match_type_error
        then evaluate { env with v := env_v' ++ env.v } s [e]
        else (s, Rerr (Rabort Rtype_error)) := by
  unfold evaluate_match
  rw [pmatch_rows]
  cases pmatch s p x [] <;> cases pmatch_rows pes s x <;> simp

/- HOL4: (∀s env. evaluate env s [] = (s,Rval [])) ∧
  (∀s es env e2 e1.
     evaluate env s (e1::e2::es) =
     case evaluate env s [e1] of
       (s',Rval v) =>
         (case evaluate env s' (e2::es) of (s'',Rval vs) => (s'',Rval (HD v::vs)) | (s'',Rerr v8) => (s'',Rerr v8))
     | (s',Rerr v10) => (s',Rerr v10)) ∧ (∀v0 s l env. evaluate env s [Lit v0 l] = (s,Rval [Litv l])) ∧
  (∀v1 s env e.
     evaluate env s [Raise v1 e] =
     case evaluate env s [e] of (s',Rval v) => (s',Rerr (Rraise (HD v))) | (s',Rerr v8) => (s',Rerr v8)) ∧
  (∀v3 s es env.
     evaluate env s [Con v3 NONE es] =
     case evaluate env s (REVERSE es) of
       (s',Rval vs) => (s',Rval [Conv NONE (REVERSE vs)])
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v4 s es env cn.
     evaluate env s [Con v4 (SOME cn) es] =
     case evaluate env s (REVERSE es) of
       (s',Rval vs) => (s',Rval [Conv (SOME cn) (REVERSE vs)])
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v5 s n env.
     evaluate env s [Var_local v5 n] =
     (s,case ALOOKUP env.v n of NONE => Rerr (Rabort Rtype_error) | SOME v => Rval [v])) ∧
  (∀v6 s n env e. evaluate env s [Fun v6 n e] = (s,Rval [Closure env n e])) ∧
  (∀v7 s op es env.
     evaluate env s [App v7 op es] =
     case evaluate env s (REVERSE es) of
       (s',Rval vs) =>
         if op = Src Opapp then
           case do_opapp (REVERSE vs) of
             NONE => (s',Rerr (Rabort Rtype_error))
           | SOME (env',e) =>
             if s'.clock = 0 then (s',Rerr (Rabort Rtimeout_error)) else evaluate env' (dec_clock s') [e]
         else if op = Src Eval then
           case do_eval (REVERSE vs) s'.eval_config of
             NONE => (s',Rerr (Rabort Rtype_error))
           | SOME (decs,eval_config,retv) =>
             (let
                s'' = s' with <|eval_config := eval_config; ptr_eq_oracle := shift_seq 1 s'.ptr_eq_oracle|>
              in
                if s''.clock = 0 then (s'',Rerr (Rabort Rtimeout_error))
                else
                  case evaluate_decs (dec_clock s'') decs of
                    (s'³',NONE) => (s'³',Rval [retv])
                  | (s'³',SOME e) => (s'³',Rerr e))
         else if op = Src (ThunkOp ForceThunk) then
           case dest_thunk vs s'.refs of
             BadRef => (s',Rerr (Rabort Rtype_error))
           | NotThunk => (s',Rerr (Rabort Rtype_error))
           | IsThunk Evaluated v => (s',Rval [v])
           | IsThunk NotEvaluated v =>
             case evaluate <|v := [(«f»,v)]|> s' [AppUnit (Var_local None «f»)] of
               (s'',Rval vs2) =>
                 (case update_thunk vs s''.refs vs2 of
                    NONE => (s'',Rerr (Rabort Rtype_error))
                  | SOME refs => (s'' with refs := refs,Rval vs2))
             | (s'',Rerr e) => (s'',Rerr e)
         else
           (case do_app s' op (REVERSE vs) of
              NONE => (s',Rerr (Rabort Rtype_error))
            | SOME (s',r) => (s',list_result r))
     | (s',Rerr v11) => (s',Rerr v11)) ∧
  (∀v8 s env e3 e2 e1.
     evaluate env s [If v8 e1 e2 e3] =
     case evaluate env s [e1] of
       (s',Rval vs) =>
         (case do_if (HD vs) e2 e3 of NONE => (s',Rerr (Rabort Rtype_error)) | SOME e => evaluate env s' [e])
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v10 s n env e2 e1.
     evaluate env s [Let v10 n e1 e2] =
     case evaluate env s [e1] of
       (s',Rval vs) => evaluate (env with v updated_by opt_bind n (HD vs)) s' [e2]
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀v11 s funs env e.
     evaluate env s [Letrec v11 funs e] =
     if ALL_DISTINCT (MAP FST funs) then evaluate (env with v := build_rec_env funs env env.v) s [e]
     else (s,Rerr (Rabort Rtype_error))) ∧
  (∀v12 s env e.
     evaluate env s [Tick v12 e] =
     case evaluate env s [e] of
       (s',Rval vs) => if s'.clock = 0 then (s',Rerr (Rabort Rtimeout_error)) else (dec_clock s',Rval vs)
     | (s',Rerr v7) => (s',Rerr v7)) ∧
  (∀s e.
     evaluate_dec s e =
     case evaluate <|v := []|> s [e] of
       (s',Rval [Unitv]) => (s',NONE)
     | (s',Rval x) => (s',SOME (Rabort Rtype_error))
     | (s',Rerr e) => (s',SOME e)) ∧ (∀s. evaluate_decs s [] = (s,NONE)) ∧
  (∀s ds d.
     evaluate_decs s (d::ds) = case evaluate_dec s d of (s',NONE) => evaluate_decs s' ds | (s',SOME e) => (s',SOME e)) ∧
  (∀s pes env e _0.
     evaluate env s [Handle _0 e pes] =
     case evaluate env s [e] of
       (s,Rval v7) => (s,Rval v7)
     | (s,Rerr (Rraise v)) =>
       if pmatch_rows pes s v ≠ Match_type_error then evaluate_match env s v pes v else (s,Rerr (Rabort Rtype_error))
     | (s,Rerr (Rabort v12)) => (s,Rerr (Rabort v12))) ∧
  (∀tra s pes env e.
     evaluate env s [Mat tra e pes] =
     case evaluate env s [e] of
       (s,Rval v) =>
         if pmatch_rows pes s (HD v) ≠ Match_type_error then evaluate_match env s (HD v) pes bind_exn_v
         else (s,Rerr (Rabort Rtype_error))
     | (s,Rerr v8) => (s,Rerr v8)) ∧ (∀v s err_v env. evaluate_match env s v [] err_v = (s,Rerr (Rraise err_v))) ∧
  ∀v s pes p err_v env e.
    evaluate_match env s v ((p,e)::pes) err_v =
    case pmatch s p v [] of
      No_match => evaluate_match env s v pes err_v
    | Match_type_error => (s,Rerr (Rabort Rtype_error))
    | Match env_v' =>
      if ALL_DISTINCT (pat_bindings p) ∧ pmatch_rows pes s v ≠ Match_type_error then
        evaluate (env with v := env_v' ++ env.v) s [e]
      else (s,Rerr (Rabort Rtype_error)) -/
theorem flat_evaluate_def {φ' : Type} :
    (∀ (s : state κ φ) env, evaluate env s [] = (s, Rval [])) ∧
    (∀ (s : state κ φ) es env e2 e1,
      evaluate env s (e1 :: e2 :: es) =
        match evaluate env s [e1] with
        | (s', Rval xs) =>
          match evaluate env s' (e2 :: es) with
          | (s'', Rval vs) => (s'', Rval (HD xs :: vs))
          | (s'', Rerr err) => (s'', Rerr err)
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) l env, evaluate env s [Lit t l] = (s, Rval [Litv l])) ∧
    (∀ t (s : state κ φ) env e,
      evaluate env s [Raise t e] =
        match evaluate env s [e] with
        | (s', Rval xs) => (s', Rerr (Rraise (HD xs)))
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) es env,
      evaluate env s [Con t none es] =
        match evaluate env s (REVERSE es) with
        | (s', Rval vs) => (s', Rval [Conv none (REVERSE vs)])
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) es env cn,
      evaluate env s [Con t (some cn) es] =
        match evaluate env s (REVERSE es) with
        | (s', Rval vs) => (s', Rval [Conv (some cn) (REVERSE vs)])
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) n env,
      evaluate env s [Var_local t n] =
        (s, match ALOOKUP env.v n with
            | none => Rerr (Rabort Rtype_error)
            | some x => Rval [x])) ∧
    (∀ t (s : state κ φ) n env e, evaluate env s [Fun t n e] = (s, Rval [Closure env n e])) ∧
    (∀ t (s : state κ φ) op es env,
      evaluate env s [App t op es] =
        match evaluate env s (REVERSE es) with
        | (s', Rval vs) =>
          if op = Src ast.Opapp then
            match do_opapp (REVERSE vs) with
            | none => (s', Rerr (Rabort Rtype_error))
            | some (env', e) =>
              if s'.clock = 0 then (s', Rerr (Rabort semanticPrimitives.Rtimeout_error))
              else evaluate env' (dec_clock s') [e]
          else if op = Src ast.Eval then
            match do_eval (REVERSE vs) s'.eval_config with
            | none => (s', Rerr (Rabort Rtype_error))
            | some (decs, ec, retv) =>
              let s'' := { s' with eval_config := ec, ptr_eq_oracle := misc.shift_seq 1 s'.ptr_eq_oracle }
              if s''.clock = 0 then (s'', Rerr (Rabort semanticPrimitives.Rtimeout_error))
              else
                match evaluate_decs (dec_clock s'') decs with
                | (u, none) => (u, Rval [retv])
                | (u, some e) => (u, Rerr e)
          else if op = Src (ast.ThunkOp ast.ForceThunk) then
            match dest_thunk vs s'.refs with
            | BadRef => (s', Rerr (Rabort Rtype_error))
            | NotThunk => (s', Rerr (Rabort Rtype_error))
            | IsThunk ast.Evaluated x => (s', Rval [x])
            | IsThunk ast.NotEvaluated x =>
              match evaluate ⟨[(mlstring.mlit "f", x)]⟩ s' [AppUnit (Var_local .None (mlstring.mlit "f"))] with
              | (s'', Rval vs2) =>
                match update_thunk vs s''.refs vs2 with
                | none => (s'', Rerr (Rabort Rtype_error))
                | some refs => ({ s'' with refs := refs }, Rval vs2)
              | (s'', Rerr e) => (s'', Rerr e)
          else
            match do_app s' op (REVERSE vs) with
            | none => (s', Rerr (Rabort Rtype_error))
            | some (u, r) => (u, evaluate.list_result r)
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) env e3 e2 e1,
      evaluate env s [If t e1 e2 e3] =
        match evaluate env s [e1] with
        | (s', Rval vs) =>
          match do_if (HD vs) e2 e3 with
          | none => (s', Rerr (Rabort Rtype_error))
          | some e => evaluate env s' [e]
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) n env e2 e1,
      evaluate env s [Let t n e1 e2] =
        match evaluate env s [e1] with
        | (s', Rval vs) => evaluate { env with v := misc.opt_bind n (HD vs) env.v } s' [e2]
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ t (s : state κ φ) funs env e,
      evaluate env s [Letrec t funs e] =
        if ALL_DISTINCT (MAP Prod.fst funs) then
          evaluate { env with v := build_rec_env funs env env.v } s [e]
        else (s, Rerr (Rabort Rtype_error))) ∧
    (∀ t (s : state κ φ) env e,
      evaluate env s [Tick t e] =
        match evaluate env s [e] with
        | (s', Rval vs) =>
          if s'.clock = 0 then (s', Rerr (Rabort semanticPrimitives.Rtimeout_error))
          else (dec_clock s', Rval vs)
        | (s', Rerr err) => (s', Rerr err)) ∧
    (∀ (s : state κ φ) e,
      evaluate_dec s e =
        match evaluate ⟨[]⟩ s [e] with
        | (s', Rval xs) => if xs = [Unitv] then (s', none) else (s', some (Rabort Rtype_error))
        | (s', Rerr err) => (s', some err)) ∧
    (∀ s : state κ φ, evaluate_decs s [] = (s, none)) ∧
    (∀ (s : state κ φ) ds d,
      evaluate_decs s (d :: ds) =
        match evaluate_dec s d with
        | (s', none) => evaluate_decs s' ds
        | (s', some e) => (s', some e)) ∧
    (∀ (s : state κ' φ') pes env e t,
      evaluate env s [Handle t e pes] =
        match evaluate env s [e] with
        | (s, Rval xs) => (s, Rval xs)
        | (s, Rerr (Rraise x)) =>
          if pmatch_rows pes s x ≠ Match_type_error then evaluate_match env s x pes x
          else (s, Rerr (Rabort Rtype_error))
        | (s, Rerr (Rabort a)) => (s, Rerr (Rabort a))) ∧
    (∀ t (s : state κ' φ') pes env e,
      evaluate env s [Mat t e pes] =
        match evaluate env s [e] with
        | (s, Rval xs) =>
          if pmatch_rows pes s (HD xs) ≠ Match_type_error then
            evaluate_match env s (HD xs) pes bind_exn_v
          else (s, Rerr (Rabort Rtype_error))
        | (s, Rerr err) => (s, Rerr err)) ∧
    (∀ x (s : state κ' φ') err_v env, evaluate_match env s x [] err_v = (s, Rerr (Rraise err_v))) ∧
    ∀ x (s : state κ' φ') pes p err_v env e,
      evaluate_match env s x ((p, e) :: pes) err_v =
        match pmatch s p x [] with
        | No_match => evaluate_match env s x pes err_v
        | Match_type_error => (s, Rerr (Rabort Rtype_error))
        | Match env_v' =>
          if ALL_DISTINCT (pat_bindings p) ∧ pmatch_rows pes s x ≠ Match_type_error
          then evaluate { env with v := env_v' ++ env.v } s [e]
          else (s, Rerr (Rabort Rtype_error)) := by
  refine ⟨flatSem.evaluate_def.1,
    flatSem.evaluate_def.2.1,
    flatSem.evaluate_def.2.2.1,
    flatSem.evaluate_def.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro s pes env e t
    rw [evaluate_Handle]
    cases evaluate env s [e] with
    | mk _ r =>
      cases r with
      | Rval => rfl
      | Rerr a => cases a <;> rfl
  · intro t s pes env e
    rw [evaluate_Mat]
    cases evaluate env s [e] with
    | mk _ r => cases r <;> rfl
  · intros; rfl
  · intros; apply evaluate_match_CONS

end flatProps
