import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.ClosMti
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Aux.M10PartD.FiniteMap
import CakeML.Aux.M10PartD.Thunk
import CakeML.Aux.M10PartF.Sim

open Classical
noncomputable section
namespace clos_mtiProof
open HOL closLang closSem closProps backend_common backendProps clos_mti
set_option maxHeartbeats 4000000

/- HOL4: Definition code_rel_def:
  code_rel max_app e1 e2 <=>
    EVERY no_mti e1 /\ (e2 = intro_multi max_app e1) -/
def code_rel (m : Nat) (xs ys : List exp) := EVERY no_mti xs ∧ ys = intro_multi m xs
/- HOL4: Definition mk_Fns_def:
  mk_Fns [] e = e /\
  mk_Fns (t::ts) e = Fn t NONE NONE 1 (mk_Fns ts e) -/
def mk_Fns (ts : List mlstring.mlstring) (e : exp) := ts.foldr (fun t x => Fn t none none 1 x) e
/- HOL4: Definition f_rel_def:
  f_rel max_app (a1,e1) (a2,e2) <=>
    ?b1 ts.
      code_rel max_app [b1] [e2] /\ a2 <= max_app /\ no_mti b1 /\
      a1 = 1n /\ e1 = mk_Fns ts b1 /\ a2 = LENGTH ts + 1 -/
def f_rel (m : Nat) (x y : Nat × exp) :=
  ∃ b ts, code_rel m [b] [y.2] ∧ y.1 ≤ m ∧ no_mti b ∧ x.1 = 1 ∧ x.2 = mk_Fns ts b ∧ y.1 = ts.length+1
mutual
/- HOL4: Inductive v_rel:
  (!i. v_rel (max_app:num) (Number i) (closSem$Number i)) /\
  (!w. v_rel max_app (Word64 w) (Word64 w)) /\
  (!w. v_rel max_app (ByteVector w) (ByteVector w)) /\
  (!n b. v_rel max_app (RefPtr b n) (RefPtr b n)) /\
  (!tag xs ys.
     LIST_REL (v_rel max_app) xs ys ==>
     v_rel max_app (Block tag xs) (Block tag ys)) /\
  (!args1 args2 env1 env2 arg_count e1 ts e2.
     1 + LENGTH ts + LENGTH args1 = arg_count /\
     code_rel max_app [e1] [e2] /\
     LIST_REL (v_rel max_app) env1 env2 /\
     LIST_REL (v_rel max_app) args1 args2 ==>
     v_rel max_app
       (Closure NONE [] (args1 ++ env1) 1 (mk_Fns ts e1))
       (Closure NONE args2 env2 arg_count e2)) /\
  (!env1 funs1 env2 funs2 n.
     LIST_REL (f_rel max_app) funs1 funs2 /\
     LIST_REL (v_rel max_app) env1 env2 /\
     n < LENGTH funs2 ==>
     v_rel max_app
       (Recclosure NONE [] env1 funs1 n)
       (Recclosure NONE [] env2 funs2 n)) /\
  (!args1 env1 funs1 args2 env2 funs2 n recc ts e1 e2 arg_count.
     LIST_REL (f_rel max_app) funs1 funs2 /\
     LIST_REL (v_rel max_app) env1 env2 /\
     LIST_REL (v_rel max_app) args1 args2 /\ args2 <> [] /\
     n < LENGTH funs2 /\ EL n funs2 = (arg_count,e2) /\
     1 + LENGTH ts + LENGTH args1 = arg_count /\
     code_rel max_app [e1] [e2] /\
     LIST_REL (v_rel max_app) recc
          (GENLIST (Recclosure NONE [] env2 funs2) (LENGTH funs2)) ==>
     v_rel max_app
       (Closure NONE [] (args1 ++ recc ++ env1) 1 (mk_Fns ts e1))
       (Recclosure NONE args2 env2 funs2 n)) -/
inductive v_rel (m : Nat) : v → v → Prop where
  | num (i) : v_rel m (.Number i) (.Number i)
  | word (w) : v_rel m (.Word64 w) (.Word64 w)
  | block {xs ys} (t) : Aux.vs m xs ys → v_rel m (.Block t xs) (.Block t ys)
  | bytes (ws) : v_rel m (.ByteVector ws) (.ByteVector ws)
  | ptr (b n) : v_rel m (.RefPtr b n) (.RefPtr b n)
  | closure {xs ys es fs : List v} {n x y} (ts : List mlstring.mlstring) :
      1+ts.length+xs.length = n → code_rel m [x] [y] → Aux.vs m es fs → Aux.vs m xs ys →
      v_rel m (.Closure none [] (xs++es) 1 (mk_Fns ts x)) (.Closure none ys fs n y)
  | recclosure {es fs u w i} : LIST_REL (f_rel m) u w → Aux.vs m es fs → i < w.length →
      v_rel m (.Recclosure none [] es u i) (.Recclosure none [] fs w i)
  | applied {xs ys es fs rs : List v} {u w i n x y} (ts : List mlstring.mlstring) :
      LIST_REL (f_rel m) u w → Aux.vs m es fs → Aux.vs m xs ys → ys ≠ [] → i < w.length →
      EL i w = (n,y) → 1+ts.length+xs.length = n → code_rel m [x] [y] →
      Aux.vs m rs (GENLIST (Recclosure none [] fs w) w.length) →
      v_rel m (.Closure none [] (xs++rs++es) 1 (mk_Fns ts x)) (.Recclosure none ys fs w i)
/- HOL4: LIST_REL (v_rel m) -/
inductive Aux.vs (m : Nat) : List v → List v → Prop where
  | nil : Aux.vs m [] []
  | cons {x y xs ys} : v_rel m x y → Aux.vs m xs ys → Aux.vs m (x::xs) (y::ys)
end
/- HOL4: Definition v_rel_opt_def:
  (v_rel_opt max_app NONE NONE <=> T) /\
  (v_rel_opt max_app (SOME x) (SOME y) <=> v_rel max_app x y) /\
  (v_rel_opt max_app _ _ = F) -/
def v_rel_opt (m : Nat) := OPTREL (v_rel m)
/- HOL4: Inductive ref_rel:
  (!bs. ref_rel max_app (ByteArray bs) (ByteArray bs)) /\
  (!xs ys.
    LIST_REL (v_rel max_app) xs ys ==>
    ref_rel max_app (ValueArray xs) (ValueArray ys)) /\
  (!m v w.
    v_rel max_app v w ==>
    ref_rel max_app (Thunk m v) (Thunk m w)) -/
inductive ref_rel (m₀ : Nat) : ref v → ref v → Prop where
  | bytes (bs) : ref_rel m₀ (.ByteArray bs) (.ByteArray bs)
  | array {xs ys} : LIST_REL (v_rel m₀) xs ys → ref_rel m₀ (.ValueArray xs) (.ValueArray ys)
  | thunk {x y} (m) : v_rel m₀ x y → ref_rel m₀ (.Thunk m x) (.Thunk m y)
/- HOL4: Definition FMAP_REL_def:
  FMAP_REL r f1 f2 <=>
    FDOM f1 = FDOM f2 /\
    !k v. FLOOKUP f1 k = SOME v ==>
          ?v2. FLOOKUP f2 k = SOME v2 /\ r v v2 -/
def FMAP_REL {α β γ : Type} (R : β → γ → Prop) (f : fmap α β) (g : fmap α γ) :=
  FDOM f = FDOM g ∧ ∀ k x, FLOOKUP f k = some x → ∃ y, FLOOKUP g k = some y ∧ R x y
/- HOL4: Definition state_rel_def:
  state_rel (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = [] /\
         EVERY no_mti (FST (SND (s.compile_oracle n)))) /\
    s.code = FEMPTY /\ t.code = FEMPTY /\
    t.max_app = s.max_app /\ 1 <= s.max_app /\
    t.clock = s.clock /\
    t.ffi = s.ffi /\
    LIST_REL (v_rel_opt s.max_app) s.globals t.globals /\
    FMAP_REL (ref_rel s.max_app) s.refs t.refs /\
    s.compile = pure_cc (clos_mti$compile_inc s.max_app) t.compile /\
    t.compile_oracle = pure_co (clos_mti$compile_inc s.max_app) o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s t : state κ φ) :=
  (∀ n, (s.compile_oracle n).2.2 = [] ∧ EVERY no_mti (s.compile_oracle n).2.1) ∧
  s.code = FEMPTY ∧ t.code = FEMPTY ∧ t.max_app = s.max_app ∧ 1 ≤ s.max_app ∧
  t.clock = s.clock ∧ t.ffi = s.ffi ∧ LIST_REL (v_rel_opt s.max_app) s.globals t.globals ∧
  FMAP_REL (ref_rel s.max_app) s.refs t.refs ∧ s.compile = pure_cc (compile_inc s.max_app) t.compile ∧
  t.compile_oracle = pure_co (compile_inc s.max_app) ∘ s.compile_oracle ∧ t.ptr_eq_oracle = s.ptr_eq_oracle
/- HOL4: Definition mk_Apps_def:
  mk_Apps e [] = e /\
  mk_Apps e ((t,other)::ts) = App t NONE (mk_Apps e ts) [other] -/
def mk_Apps (e : exp) : List (tra × exp) → exp
  | [] => e
  | (t,x)::ts => .App t none (mk_Apps e ts) [x]
/- HOL4: Definition evaluate_apps_def:
  evaluate_apps f [] s = (Rval [f], s) /\
  evaluate_apps f (x::xs) s =
    case evaluate_apps f xs s of
    | (Rval [v], s1) => evaluate_app NONE v [x] s1
    | res => res -/
def evaluate_apps {κ φ : Type} (f : v) : List v → state κ φ → semanticPrimitives.result (List v) v × state κ φ
  | [],s => (.Rval [f],s)
  | x::xs,s =>
    match evaluate_apps f xs s with
    | (.Rval [w],s₁) => evaluate_app none w [x] s₁
    | r => r

/- HOL4: (∀t n. no_mti (Var t n) ⇔ T) ∧ (∀t e3 e2 e1. no_mti (If t e1 e2 e3) ⇔ no_mti e1 ∧ no_mti e2 ∧ no_mti e3) ∧
  (∀t es e. no_mti (Let t es e) ⇔ EVERY no_mti es ∧ no_mti e) ∧ (∀t e. no_mti (Raise t e) ⇔ no_mti e) ∧
  (∀t e2 e1. no_mti (Handle t e1 e2) ⇔ no_mti e1 ∧ no_mti e2) ∧ (∀t e. no_mti (Tick t e) ⇔ no_mti e) ∧
  (∀ticks t n es. no_mti (Call t ticks n es) ⇔ F) ∧
  (∀t opt es e. no_mti (App t opt e es) ⇔ LENGTH es = 1 ∧ opt = NONE ∧ EVERY no_mti es ∧ no_mti e) ∧
  (∀t opt2 opt1 num_args e. no_mti (Fn t opt1 opt2 num_args e) ⇔ num_args = 1 ∧ opt1 = NONE ∧ opt2 = NONE ∧ no_mti e) ∧
  (∀t opt2 opt1 funs e.
     no_mti (Letrec t opt1 opt2 funs e) ⇔
     no_mti e ∧ opt1 = NONE ∧ opt2 = NONE ∧ EVERY (λx. FST x = 1 ∧ no_mti (SND x)) funs) ∧
  ∀t op es. no_mti (Op t op es) ⇔ EVERY no_mti es -/
theorem no_mti_def :
    (∀t n, no_mti (Var t n) ↔ True) ∧ (∀t e3 e2 e1, no_mti (If t e1 e2 e3) ↔ no_mti e1 ∧ no_mti e2 ∧ no_mti e3) ∧
      (∀t es e, no_mti (Let t es e) ↔ EVERY no_mti es ∧ no_mti e) ∧ (∀t e, no_mti (Raise t e) ↔ no_mti e) ∧
      (∀t e2 e1, no_mti (Handle t e1 e2) ↔ no_mti e1 ∧ no_mti e2) ∧ (∀t e, no_mti (Tick t e) ↔ no_mti e) ∧
      (∀ticks t n es, no_mti (Call t ticks n es) ↔ False) ∧
      (∀t opt es e, no_mti (App t opt e es) ↔ LENGTH es = 1 ∧ opt = none ∧ EVERY no_mti es ∧ no_mti e) ∧
      (∀t opt2 opt1 num_args e, no_mti (Fn t opt1 opt2 num_args e) ↔ num_args = 1 ∧ opt1 = none ∧ opt2 = none ∧ no_mti e) ∧
      (∀t opt2 opt1 funs e,
         no_mti (Letrec t opt1 opt2 funs e) ↔
         no_mti e ∧ opt1 = none ∧ opt2 = none ∧ EVERY (fun x => Prod.fst x = 1 ∧ no_mti (Prod.snd x)) funs) ∧
      ∀t op es, no_mti (Op t op es) ↔ EVERY no_mti es := by
  have ev {α : Type} (P : α → Prop) (xs : List α) : EVERY P xs ↔ ∀ x ∈ xs, P x := by
    induction xs <;> simp_all [EVERY]
  simp [no_mti, ev]

/- HOL4: code_rel max_app xs ys ==> LENGTH ys = LENGTH xs -/
theorem code_rel_IMP_LENGTH (max_app : Nat) (xs ys : List exp) :
    code_rel max_app xs ys → LENGTH ys = LENGTH xs := by
  rintro ⟨_, rfl⟩
  exact List.length_map _

/- HOL4: [HD (intro_multi max_app [e2])] = intro_multi max_app [e2] -/
theorem HD_intro_multi (max_app : Nat) (e2 : exp) :
    [HD (intro_multi max_app [e2])] = intro_multi max_app [e2] := by
  rfl

/- HOL4: !xs x. intro_multi m (x::xs) = HD (intro_multi m [x]) :: intro_multi m xs -/
theorem intro_multi_cons (m : Nat) :
    ∀xs x, intro_multi m (x::xs) = HD (intro_multi m [x])::intro_multi m xs := by
  intros
  rfl

/- HOL4: code_rel m (x1::x2::xs) (y1::y2::ys) <=>
    code_rel m [x1] [y1] /\ code_rel m (x2::xs) (y2::ys) -/
theorem code_rel_CONS_CONS (m : Nat) (x1 x2 y1 y2 : exp) (xs ys : List exp) :
    code_rel m (x1::x2::xs) (y1::y2::ys) ↔ code_rel m [x1] [y1] ∧ code_rel m (x2::xs) (y2::ys) := by
  simp [code_rel, intro_multi, EVERY, and_assoc, and_left_comm, and_comm]

/- HOL4: (ref_rel max_app (ValueArray vs) x ⇔ ∃ys. x = ValueArray ys ∧ LIST_REL (v_rel max_app) vs ys) ∧
  (ref_rel max_app (ByteArray bs) x ⇔ x = ByteArray bs) ∧
  (ref_rel max_app (Thunk m v) x ⇔ ∃w. x = Thunk m w ∧ v_rel max_app v w) -/
theorem ref_rel_simps (max_app : Nat) (vs : List v) (x : ref v) (bs : List word8) (m : ast.thunk_mode) (v : v) :
    (ref_rel max_app (ValueArray vs) x ↔ ∃ys, x = ValueArray ys ∧ LIST_REL (v_rel max_app) vs ys) ∧
      (ref_rel max_app (ByteArray bs) x ↔ x = ByteArray bs) ∧
      (ref_rel max_app (.Thunk m v) x ↔ ∃w, x = .Thunk m w ∧ v_rel max_app v w) := by
  constructor
  · constructor
    · intro h
      cases h with
      | array h => exact ⟨_, rfl, h⟩
    · rintro ⟨ys, rfl, h⟩
      exact ref_rel.array h
  · constructor
    · constructor
      · intro h
        cases h
        rfl
      · rintro rfl
        exact ref_rel.bytes _
    · constructor
      · intro h
        cases h with
        | thunk _ h => exact ⟨_, rfl, h⟩
      · rintro ⟨w, rfl, h⟩
        exact ref_rel.thunk _ h

/- HOL4: SND (clos_mti$compile_inc max_app p) = [] -/
theorem SND_compile_inc {α β : Type} (max_app : Nat) (p : List exp × α) :
    Prod.snd (compile_inc (β := β) max_app p) = [] := by rfl

/- HOL4: state_rel s t ⇒ s.max_app = t.max_app ∧ 1 ≤ t.max_app -/
theorem state_rel_max_app {κ φ : Type} (s t : state κ φ) :
    state_rel s t → s.max_app = t.max_app ∧ 1 ≤ t.max_app := by
  intro h
  exact ⟨h.2.2.2.1.symm, h.2.2.2.1 ▸ h.2.2.2.2.1⟩

/- HOL4: state_rel s t ⇒ s.clock = t.clock -/
theorem state_rel_clocks {κ φ : Type} (s t : state κ φ) :
    state_rel s t → s.clock = t.clock := by
  intro h
  exact h.2.2.2.2.2.1.symm

/- HOL4: !max_app k e1 num_args e2.
      collect_args max_app k e1 = (num_args,e2) /\ k <= max_app ==>
      k <= num_args /\ num_args <= max_app -/
theorem collect_args_IMP :
    ∀max_app k e1 num_args e2, collect_args max_app k e1 = (num_args,e2) ∧ k ≤ max_app → k ≤ num_args ∧ num_args ≤ max_app := by
  intro m k e
  fun_induction collect_args m k e <;> intros <;> simp_all <;> omega

/- HOL4: !max_app k e num_args e2.
      collect_args max_app k e = (num_args,e2) /\ no_mti e ==>
      ?ts. e = mk_Fns ts e2 ∧ num_args = k + LENGTH ts /\ no_mti e2 -/
theorem collect_args_ok_IMP :
    ∀max_app k e num_args e2,
        collect_args max_app k e = (num_args,e2) ∧ no_mti e → ∃ts, e = mk_Fns ts e2 ∧ num_args = k + LENGTH ts ∧ no_mti e2 := by
  intro m k e
  fun_induction collect_args m k e
  · rename_i t n x h ih
    rintro na e2 ⟨he, hm⟩
    have hx : n = 1 ∧ no_mti x := by simpa [no_mti] using hm
    rcases ih _ _ ⟨he, hx.2⟩ with ⟨ts, rfl, rfl, hno⟩
    exact ⟨t::ts, by simp [mk_Fns, hx.1], by simp [LENGTH, hx.1]; omega, hno⟩
  all_goals
    rintro na e2 ⟨he, hm⟩
    cases he
    exact ⟨[], rfl, by simp [LENGTH], hm⟩

/- HOL4: dest_closure max_app loc_opt f2 xs = SOME x ==>
    (?loc arg_env clo_env num_args e. f2 = Closure loc arg_env clo_env num_args e) \/
    (?loc arg_env clo_env fns i. f2 = Recclosure loc arg_env clo_env fns i) -/
theorem dest_closure_SOME_IMP (max_app : Nat) (loc_opt : Option Nat) (f2 : v) (xs : List v) (x : app_kind) :
    dest_closure max_app loc_opt f2 xs = some x →
      (∃loc arg_env clo_env num_args e, f2 = Closure loc arg_env clo_env num_args e) ∨
      ∃loc arg_env clo_env fns i, f2 = Recclosure loc arg_env clo_env fns i := by
  cases f2 <;> simp [dest_closure]

/- HOL4: !max_app acc e res s.
      collect_apps max_app acc e = (res,s) ==>
      ?other. res = acc ++ other -/
theorem collect_apps_acc :
    ∀max_app acc e res s,
          collect_apps max_app acc e = (res,s) →
          ∃other, res = acc ++ other := by
  intro m acc e
  fun_induction collect_apps m acc e
  · intro res s h
    rename_i ih
    rcases ih _ _ h with ⟨other, ho⟩
    exact ⟨_ ++ other, ho.trans (List.append_assoc _ _ _)⟩
  all_goals
    intro res s h
    cases h
    exact ⟨[], by simp⟩

/- HOL4: !e1 m ys other e2.
      collect_apps (m+LENGTH ys) ys e1 = (ys ++ other,e2) <=>
      collect_apps m [] e1 = (other,e2) -/
theorem collect_apps_cons_lemma :
    ∀e1 m ys other e2,
          collect_apps (m+LENGTH ys) ys e1 = (ys ++ other,e2) ↔
          collect_apps m [] e1 = (other,e2) := by
  have pre (m : Nat) (acc : List exp) (e : exp) :
      ∀ prexs, collect_apps (m + prexs.length) (prexs ++ acc) e =
        let p := collect_apps m acc e
        (prexs ++ p.1, p.2) := by
    fun_induction collect_apps m acc e
    · rename_i args t x xs hc ih
      intro prexs
      have hh : (prexs ++ args).length + xs.length ≤ m + prexs.length := by
        simp only [List.length_append]
        omega
      rw [collect_apps, if_pos hh]
      simpa [List.append_assoc] using ih prexs
    · rename_i args t x xs hc
      intro prexs
      have hh : ¬ (prexs ++ args).length + xs.length ≤ m + prexs.length := by
        simp only [List.length_append]
        omega
      rw [collect_apps, if_neg hh]
    · rename_i args x hn
      intro prexs
      rw [collect_apps]
      exact hn
  intro e m ys other e2
  have hh := pre m [] e ys
  simp only [List.append_nil] at hh
  rw [hh]
  cases collect_apps m [] e
  simp [LENGTH]

/- HOL4: !e1 m x other e2.
      collect_apps m [x] e1 = (x::other,e2) /\ m <> 0 ==>
      collect_apps (m-1) [] e1 = (other,e2) -/
theorem collect_apps_cons :
    ∀e1 m x other e2,
          collect_apps m [x] e1 = (x::other,e2) ∧ m ≠ 0 →
          collect_apps (m-1) [] e1 = (other,e2) := by
  rintro e m x other e2 ⟨he, hm⟩
  apply (collect_apps_cons_lemma e (m-1) [x] other e2).mp
  have hh : m - 1 + LENGTH [x] = m := by simp [LENGTH]; omega
  rw [hh]
  exact he

/- HOL4: !e max_app (acc:closLang$exp list) other e3.
      collect_apps max_app [] e = (other,e3) /\ no_mti e ==>
      ?ts. e = mk_Apps e3 (ZIP (ts, other)) /\ LENGTH other = LENGTH ts /\
           LENGTH other <= max_app -/
theorem collect_apps_IMP_mk_Apps :
    ∀e max_app (acc : List exp) other e3,
        collect_apps max_app [] e = (other,e3) ∧ no_mti e →
        ∃ts, e = mk_Apps e3 (ZIP (ts,other)) ∧ LENGTH other = LENGTH ts ∧ LENGTH other ≤ max_app := by
  have aux : ∀ m args e other e3,
      collect_apps m args e = (other,e3) → no_mti e → args.length ≤ m →
      ∃ ps : List (tra × exp), e = mk_Apps e3 ps ∧
        other = args ++ ps.map Prod.snd ∧ other.length ≤ m := by
    intro m args e
    fun_induction collect_apps m args e
    · rename_i args t x xs hc ih
      intro other e3 he hn hb
      rw [no_mti] at hn
      have hn' : xs.length = 1 ∧ no_mti x := ⟨hn.1,hn.2.2.2⟩
      cases xs with
      | nil => simp at hn'
      | cons z zs =>
        have hz : zs = [] := List.length_eq_zero_iff.mp (by simpa using hn'.1)
        subst zs
        obtain ⟨ps,hx,ho,hb'⟩ := ih other e3 he hn'.2 (by simpa using hc)
        exact ⟨(t,z)::ps,by simp only [mk_Apps,← hx],by simpa [List.append_assoc] using ho,hb'⟩
    all_goals
      intro other e3 he hn hb
      cases he
      exact ⟨[],rfl,by simp,hb⟩
  rintro e m acc other e3 ⟨he,hn⟩
  obtain ⟨ps,hx,ho,hb⟩ := aux m [] e other e3 he hn (Nat.zero_le m)
  simp only [List.nil_append] at ho
  have hz : ∀ qs : List (tra × exp), ZIP (qs.map Prod.fst,qs.map Prod.snd) = qs := by
    intro qs
    induction qs with
    | nil => simp [ZIP]
    | cons p ps ih => rcases p with ⟨t,x⟩; simpa [ZIP] using congrArg (List.cons (t,x)) ih
  refine ⟨ps.map Prod.fst,?_,?_,hb⟩
  · rw [ho,hz]
    exact hx
  · simp [LENGTH,ho]

/- HOL4: ∀ts other env1 s1 e3.
      evaluate (other,env1,s1) = (Rerr e2,s2) /\
      LENGTH other = LENGTH ts ==>
      evaluate ([mk_Apps e3 (ZIP (ts,other))],env1,s1) = (Rerr e2,s2) -/
theorem mk_Apps_err_1 {κ φ : Type} (s2 : state κ φ) (e2 : semanticPrimitives.error_result v) :
    ∀ts other env1 s1 e3,
          evaluate (other,env1,s1) = (semanticPrimitives.Rerr e2,s2) ∧
          LENGTH other = LENGTH ts →
          evaluate ([mk_Apps e3 (ZIP (ts,other))],env1,s1) = (semanticPrimitives.Rerr e2,s2) := by
  intro ts
  induction ts with
  | nil =>
    rintro other env s e ⟨he,hl⟩
    have hn : other = [] := List.length_eq_zero_iff.mp hl
    subst other
    simp [evaluate_def] at he
  | cons t ts ih =>
    rintro other env s e ⟨he,hl⟩
    cases other with
    | nil => simp [LENGTH] at hl
    | cons x xs =>
      have hl' : LENGTH xs = LENGTH ts := by simpa [LENGTH] using hl
      cases xs with
      | nil =>
        have hn : ts = [] := List.length_eq_zero_iff.mp hl'.symm
        subst ts
        simp [ZIP,mk_Apps,evaluate_def,LENGTH,he]
      | cons y ys =>
        rw [evaluate_def.2.1] at he
        cases hx : evaluate ([x],env,s) with
        | mk res s3 =>
          rw [hx] at he
          cases res with
          | Rerr err =>
            cases he
            simp [ZIP,mk_Apps,evaluate_def,LENGTH,hx]
          | Rval ws =>
            dsimp only at he
            have hy : evaluate (y::ys,env,s3) = (semanticPrimitives.Rerr e2,s2) := by
              cases ht : evaluate (y::ys,env,s3) with
              | mk r u =>
                rw [ht] at he
                cases r with
                | Rval zs => cases he
                | Rerr err => simpa using he
            have ht := ih (y::ys) env s3 e ⟨hy,hl'⟩
            simp [ZIP,mk_Apps,evaluate_def,LENGTH,hx,ht]

/- HOL4: ∀ts other env1 s1 e3 vs.
      evaluate ([e3],env1,s2) = (Rerr e2,s2') /\
      evaluate (other,env1,s1) = (Rval vs,s2) /\
      LENGTH other = LENGTH ts ==>
      evaluate ([mk_Apps e3 (ZIP (ts,other))],env1,s1) = (Rerr e2,s2') -/
theorem mk_Apps_err_2 {κ φ : Type} (s2 s2' : state κ φ) (e2 : semanticPrimitives.error_result v) :
    ∀ts other env1 s1 e3 vs,
          evaluate ([e3],env1,s2) = (semanticPrimitives.Rerr e2,s2') ∧
          evaluate (other,env1,s1) = (semanticPrimitives.Rval vs,s2) ∧
          LENGTH other = LENGTH ts →
          evaluate ([mk_Apps e3 (ZIP (ts,other))],env1,s1) = (semanticPrimitives.Rerr e2,s2') := by
  intro ts
  induction ts with
  | nil =>
    rintro other env s e vs ⟨hf,he,hl⟩
    have hn : other = [] := List.length_eq_zero_iff.mp hl
    subst other
    simp only [evaluate_def.1,Prod.mk.injEq] at he
    cases he.2
    simpa [ZIP,mk_Apps] using hf
  | cons t ts ih =>
    rintro other env s e vs ⟨hf,he,hl⟩
    cases other with
    | nil => simp [LENGTH] at hl
    | cons x xs =>
      have hl' : LENGTH xs = LENGTH ts := by simpa [LENGTH] using hl
      cases xs with
      | nil =>
        have hn : ts = [] := List.length_eq_zero_iff.mp hl'.symm
        subst ts
        simp [ZIP,mk_Apps,evaluate_def,LENGTH,he,hf]
      | cons y ys =>
        rw [evaluate_def.2.1] at he
        cases hx : evaluate ([x],env,s) with
        | mk res s3 =>
          rw [hx] at he
          cases res with
          | Rerr err => cases he
          | Rval ws =>
            dsimp only at he
            cases hy : evaluate (y::ys,env,s3) with
            | mk res s4 =>
              rw [hy] at he
              cases res with
              | Rerr err => cases he
              | Rval zs =>
                have he' := Prod.mk.inj he
                cases he'.2
                have ht := ih (y::ys) env s3 e zs ⟨hf,hy,hl'⟩
                simp [ZIP,mk_Apps,evaluate_def,LENGTH,hx,ht]

/- HOL4: !k aux e res e1.
      collect_apps k aux e = (res,e1) /\
      no_mti e /\ EVERY no_mti aux ==>
      EVERY no_mti res /\ no_mti e1 -/
theorem collect_apps_no_mti :
    ∀k aux e res e1, collect_apps k aux e = (res,e1) ∧ no_mti e ∧ EVERY no_mti aux → EVERY no_mti res ∧ no_mti e1 := by
  have ev (xs : List exp) : EVERY no_mti xs ↔ ∀ x ∈ xs, no_mti x := by
    induction xs <;> simp_all [EVERY]
  intro m es e
  fun_induction collect_apps m es e
  · rename_i args t x xs hc ih
    rintro es' e' ⟨he, hb, ha⟩
    have hb' : (∀ y ∈ xs, no_mti y) ∧ no_mti x := by
      have hh := hb
      rw [no_mti] at hh
      exact hh.2.2
    apply ih _ _ ⟨he, hb'.2, ?_⟩
    rw [ev] at ha ⊢
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ha _ hy
    · exact hb'.1 _ hy
  all_goals rintro _ _ ⟨he, hb, ha⟩; simp_all

/- HOL4: !other ts env1 s1 vs.
      evaluate (other,env1,s1) = (Rval vs,s3) /\
      evaluate ([e],env1,s3) = (Rerr e3,s2') /\
      LENGTH other = LENGTH ts ==>
      evaluate ([mk_Apps e (ZIP (ts,other))],env1,s1) = (Rerr e3,s2') -/
theorem evaluate_mk_Apps_err {κ φ : Type} (s3 s2' : state κ φ) (e : exp) (e3 : semanticPrimitives.error_result v) :
    ∀other ts env1 s1 vs,
          evaluate (other,env1,s1) = (semanticPrimitives.Rval vs,s3) ∧
          evaluate ([e],env1,s3) = (semanticPrimitives.Rerr e3,s2') ∧
          LENGTH other = LENGTH ts →
          evaluate ([mk_Apps e (ZIP (ts,other))],env1,s1) = (semanticPrimitives.Rerr e3,s2') := by
  rintro other ts env s vs ⟨he,hf,hl⟩
  exact mk_Apps_err_2 s3 s2' e3 ts other env s e vs ⟨hf,he,hl⟩

/- HOL4: !other ts env1 s1 vs.
      evaluate ([e],env1,s3) = (Rval [f],s2') /\
      evaluate (other,env1,s1) = (Rval vs,s3) /\
      LENGTH other = LENGTH ts ==>
      evaluate ([mk_Apps e (ZIP (ts,other))],env1,s1) =
      evaluate_apps f vs s2' -/
theorem evaluate_mk_Apps_ok {κ φ : Type} (s3 s2' : state κ φ) (e : exp) (f : v) :
    ∀other ts env1 s1 vs,
          evaluate ([e],env1,s3) = (semanticPrimitives.Rval [f],s2') ∧
          evaluate (other,env1,s1) = (semanticPrimitives.Rval vs,s3) ∧
          LENGTH other = LENGTH ts →
          evaluate ([mk_Apps e (ZIP (ts,other))],env1,s1) =
          evaluate_apps f vs s2' := by
  have sing (ws : List v) (hl : LENGTH ws = 1) : ∃ w, ws = [w] := by
    cases ws with
    | nil => simp [LENGTH] at hl
    | cons w ws =>
      have ht : ws = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hl)
      exact ⟨w,by rw [ht]⟩
  have shape (g : v) (ws : List v) (s : state κ φ) :
      ∀ zs u, evaluate_apps g ws s = (semanticPrimitives.Rval zs,u) → LENGTH zs = 1 := by
    induction ws with
    | nil => rintro zs u h; cases h; rfl
    | cons w ws ih =>
      intro zs u h
      rw [evaluate_apps] at h
      cases hp : evaluate_apps g ws s with
      | mk r t =>
        rw [hp] at h
        cases r with
        | Rerr err => cases h
        | Rval vs =>
          obtain ⟨v,rfl⟩ := sing vs (ih _ _ hp)
          exact evaluate_app_IMP_LENGTH h
  intro other
  induction other with
  | nil =>
    rintro ts env s vs ⟨hf,he,hl⟩
    have hn : ts = [] := List.length_eq_zero_iff.mp hl.symm
    subst ts
    simp only [evaluate_def.1,Prod.mk.injEq,semanticPrimitives.result.Rval.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    simpa [ZIP,mk_Apps,evaluate_apps] using hf
  | cons x xs ih =>
    rintro ts env s vs ⟨hf,he,hl⟩
    cases ts with
    | nil => simp [LENGTH] at hl
    | cons t ts =>
      simp only [List.length_cons] at hl
      have hl' : LENGTH xs = LENGTH ts := Nat.succ.inj hl
      cases xs with
      | nil =>
        have hn : ts = [] := List.length_eq_zero_iff.mp hl'.symm
        subst ts
        obtain ⟨w,rfl⟩ := sing vs (by rw [← evaluate_IMP_LENGTH he]; rfl)
        simp [ZIP,mk_Apps,evaluate_def,LENGTH,he,hf,HD,evaluate_apps]
      | cons y ys =>
        rw [evaluate_def.2.1] at he
        cases hx : evaluate ([x],env,s) with
        | mk res u =>
          rw [hx] at he
          cases res with
          | Rerr err => cases he
          | Rval ws =>
            obtain ⟨w,rfl⟩ := sing ws (by rw [← evaluate_IMP_LENGTH hx]; rfl)
            dsimp only at he
            cases hy : evaluate (y::ys,env,u) with
            | mk res u1 =>
              rw [hy] at he
              cases res with
              | Rerr err => cases he
              | Rval zs =>
                simp only [HD,semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at he
                rcases he with ⟨rfl,rfl⟩
                have ht := ih ts env u zs ⟨hf,hy,hl'⟩
                cases hp : evaluate_apps f zs s2' with
                | mk rr u2 =>
                  cases rr with
                  | Rerr err => simp [ZIP,mk_Apps,evaluate_def,LENGTH,hx,ht,evaluate_apps,hp]
                  | Rval vals =>
                    obtain ⟨v,rfl⟩ := sing vals (shape f zs s2' vals u2 hp)
                    simp [ZIP,mk_Apps,evaluate_def,LENGTH,hx,ht,evaluate_apps,hp,HD]

/- HOL4: !xs f1 s1.
      dest_closure s1.max_app NONE f1 [LAST xs] = NONE /\ xs <> [] ==>
      evaluate_apps f1 xs s1 = (Rerr (Rabort Rtype_error),s1) -/
theorem dest_closure_NONE_IMP_apps {κ φ : Type} :
    ∀xs f1 (s1 : state κ φ),
          dest_closure s1.max_app none f1 [LAST xs] = none ∧ xs ≠ [] →
          evaluate_apps f1 xs s1 = (semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error),s1) := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro f s h
    cases xs with
    | nil =>
      have hd : dest_closure s.max_app none f [x] = none := by simpa [LAST] using h.1
      simp only [evaluate_apps]
      rw [evaluate_app]
      simp [hd]
      split <;> simp_all
    | cons y ys =>
      have hd : dest_closure s.max_app none f [LAST (y::ys)] = none := by
        simpa [LAST] using h.1
      have hh := ih f s ⟨hd,by simp⟩
      rw [evaluate_apps,hh]

/- HOL4: !xs x f s.
      evaluate_apps f (SNOC x xs) s =
      case evaluate_app NONE f [x] s of
      | (Rval [v], s) => evaluate_apps v xs s
      | res => res -/
theorem evaluate_apps_SNOC {κ φ : Type} :
    ∀xs x f (s : state κ φ),
          evaluate_apps f (SNOC x xs) s =
          match evaluate_app none f [x] s with
          | (semanticPrimitives.Rval [v], s) => evaluate_apps v xs s
          | res => res := by
  intro xs
  induction xs with
  | nil => intros; simp [SNOC,evaluate_apps]; split <;> first | assumption | rfl
  | cons a xs ih =>
    intro x f s
    simp only [SNOC,evaluate_apps,ih]
    rcases he : evaluate_app none f [x] s with ⟨r,u⟩
    cases r with
    | Rerr err => rfl
    | Rval vs =>
      cases vs with
      | nil => rfl
      | cons z zs => cases zs <;> rfl

end clos_mtiProof

namespace Aux.M10PartD
open HOL closLang closSem closProps clos_mtiProof

theorem list_snoc_induction {α : Type} {P : List α → Prop}
    (hn : P []) (hs : ∀ xs x, P xs → P (xs ++ [x])) (xs : List α) : P xs := by
  have h : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hn
    | cons x rs ih => simpa using hs rs.reverse x ih
  simpa using h xs.reverse

theorem apply_unary_closure {κ φ : Type} (s : state κ φ) (env : List v)
    (e : exp) (a : v) (hm : 1 ≤ s.max_app) :
    evaluate_app none (.Closure none [] env 1 e) [a] s =
      if s.clock = 0 then
        (semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error),
          {s with clock := 0})
      else evaluate ([e], a :: env, dec_clock 1 s) := by
  rw [evaluate_app_rw _ _ _ _ (by simp)]
  simp only [dest_closure, check_loc, LENGTH, List.length_cons, List.length_nil]
  simp only [hm, Nat.zero_lt_succ, and_self, Nat.add_zero, Nat.lt_irrefl,
    not_false_eq_true, ↓reduceIte, Nat.sub_zero, REVERSE, TAKE, DROP,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append]
  by_cases hz : s.clock = 0
  · simp [hz]
  · have hp : ¬ s.clock < 1 := by omega
    simp only [List.length_nil, Nat.sub_zero, Nat.zero_add, hp, hz, ↓reduceIte]
    generalize evaluate ([e], a :: env, dec_clock 1 s) = res
    rcases res with ⟨r,t⟩
    cases r with
    | Rerr err => rfl
    | Rval vs =>
      cases vs with
      | nil => rfl
      | cons w ws => cases ws <;> simp [evaluate_app_NIL]

end Aux.M10PartD

namespace clos_mtiProof
open HOL closLang closSem closProps backend_common backendProps clos_mti

/- HOL4: !ys ts s1 e1 env.
      s1.clock < LENGTH ys /\ LENGTH ys <= LENGTH ts /\
      1 ≤ s1.max_app ==>
      evaluate_apps (Closure NONE [] env 1 (mk_Fns ts e1))
        ys s1 = (Rerr (Rabort Rtimeout_error),s1 with clock := 0) -/
theorem evaluate_apps_Clos_timeout {κ φ : Type} :
    ∀ys ts (s1 : state κ φ) e1 env,
          s1.clock < LENGTH ys ∧ LENGTH ys ≤ LENGTH ts ∧
          1 ≤ s1.max_app →
          evaluate_apps (Closure none [] env 1 (mk_Fns ts e1))
            ys s1 = (semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error),{s1 with clock := 0}) := by
  intro ys
  induction ys using _root_.Aux.M10PartD.list_snoc_induction with
  | hn => intros; simp_all [LENGTH]
  | hs ys y ih =>
    rintro ts s e env ⟨hc, hl, hm⟩
    simp only [LENGTH, List.length_append, List.length_cons, List.length_nil] at hc hl
    cases ts with
    | nil => simp [LENGTH] at hl
    | cons t ts =>
      simp only [List.length_cons] at hl
      rw [← _root_.Aux.SNOC_eq, evaluate_apps_SNOC]
      rw [_root_.Aux.M10PartD.apply_unary_closure s env (mk_Fns (t::ts) e) y hm]
      by_cases hz : s.clock = 0
      · simp [hz]
      · have hc' : (dec_clock 1 s).clock < LENGTH ys := by
          change s.clock - 1 < ys.length
          omega
        have hl' : LENGTH ys ≤ LENGTH ts := by
          change ys.length ≤ ts.length
          omega
        simp only [hz, ↓reduceIte, mk_Fns, List.foldr_cons, evaluate_def]
        simp only [dec_clock, hm, Nat.one_ne_zero, and_true, ↓reduceIte]
        simpa [dec_clock] using ih ts (dec_clock 1 s) e (y::env) ⟨hc',hl',hm⟩

/- HOL4: !ys ts s1 e1 env.
      s1.clock <= LENGTH ts /\ LENGTH ts < LENGTH ys /\
      1 ≤ s1.max_app ==>
      evaluate_apps (Closure NONE [] env 1 (mk_Fns ts e1))
        ys s1 = (Rerr (Rabort Rtimeout_error),s1 with clock := 0) -/
theorem evaluate_apps_Clos_timeout_alt {κ φ : Type} :
    ∀ys ts (s1 : state κ φ) e1 env,
          s1.clock ≤ LENGTH ts ∧ LENGTH ts < LENGTH ys ∧
          1 ≤ s1.max_app →
          evaluate_apps (Closure none [] env 1 (mk_Fns ts e1))
            ys s1 = (semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtimeout_error),{s1 with clock := 0}) := by
  intro ys
  induction ys using _root_.Aux.M10PartD.list_snoc_induction with
  | hn => intros; simp_all [LENGTH]
  | hs ys y ih =>
    rintro ts s e env ⟨hc, hl, hm⟩
    simp only [LENGTH, List.length_append, List.length_cons, List.length_nil] at hc hl
    rw [← _root_.Aux.SNOC_eq, evaluate_apps_SNOC]
    rw [_root_.Aux.M10PartD.apply_unary_closure s env (mk_Fns ts e) y hm]
    by_cases hz : s.clock = 0
    · simp [hz]
    · cases ts with
      | nil => simp_all
      | cons t ts =>
        simp only [List.length_cons] at hc hl
        have hc' : (dec_clock 1 s).clock ≤ LENGTH ts := by
          change s.clock - 1 ≤ ts.length
          omega
        have hl' : LENGTH ts < LENGTH ys := by
          change ts.length < ys.length
          omega
        simp only [hz, ↓reduceIte, mk_Fns, List.foldr_cons, evaluate_def]
        simp only [dec_clock, hm, Nat.one_ne_zero, and_true, ↓reduceIte]
        simpa [dec_clock] using ih ts (dec_clock 1 s) e (y::env) ⟨hc',hl',hm⟩

/- HOL4: !ys ts s1 e1 env.
      LENGTH ys <= s1.clock /\ LENGTH ys <= LENGTH ts /\
      1 ≤ s1.max_app ==>
      evaluate_apps (Closure NONE [] env 1 (mk_Fns ts e1)) ys s1 =
         (Rval [Closure NONE [] (ys ++ env) 1
                   (mk_Fns (DROP (LENGTH ys) ts) e1)],
          dec_clock (LENGTH ys) s1) -/
theorem evaluate_apps_Clos_short {κ φ : Type} :
    ∀ys ts (s1 : state κ φ) e1 env,
          LENGTH ys ≤ s1.clock ∧ LENGTH ys ≤ LENGTH ts ∧
          1 ≤ s1.max_app →
          evaluate_apps (Closure none [] env 1 (mk_Fns ts e1)) ys s1 =
             (semanticPrimitives.Rval [Closure none [] (ys ++ env) 1
                       (mk_Fns (DROP (LENGTH ys) ts) e1)],
              dec_clock (LENGTH ys) s1) := by
  intro ys
  induction ys using _root_.Aux.M10PartD.list_snoc_induction with
  | hn => intros; simp [evaluate_apps, DROP, dec_clock]
  | hs ys y ih =>
    rintro ts s e env ⟨hc, hl, hm⟩
    simp only [LENGTH, List.length_append, List.length_cons, List.length_nil] at hc hl
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      simp only [List.length_cons] at hl
      have hz : s.clock ≠ 0 := by omega
      have hc' : LENGTH ys ≤ (dec_clock 1 s).clock := by
        change ys.length ≤ s.clock - 1
        omega
      have hl' : LENGTH ys ≤ LENGTH ts := by
        change ys.length ≤ ts.length
        omega
      rw [← _root_.Aux.SNOC_eq, evaluate_apps_SNOC]
      rw [_root_.Aux.M10PartD.apply_unary_closure s env (mk_Fns (t::ts) e) y hm]
      simp only [hz, ↓reduceIte, mk_Fns, List.foldr_cons, evaluate_def]
      simp only [dec_clock, hm, Nat.one_ne_zero, and_true, ↓reduceIte]
      simpa [SNOC, DROP, LENGTH, dec_clock, _root_.Aux.SNOC_eq,
        List.append_assoc, Nat.sub_sub, Nat.add_comm] using
        ih ts (dec_clock 1 s) e (y::env) ⟨hc',hl',hm⟩

/- HOL4: !ys ts s1 e1 env.
      LENGTH ts < s1.clock /\ LENGTH ts < LENGTH ys /\
      1 ≤ s1.max_app ==>
      evaluate_apps (Closure NONE [] env 1 (mk_Fns ts e1)) ys s1 =
        case evaluate ([e1],REVERSE (TAKE (1+LENGTH ts) (REVERSE ys)) ++ env,
                dec_clock (1+LENGTH ts) s1) of
        | (Rval [v],s) =>
             evaluate_apps v (REVERSE (DROP (1+LENGTH ts) (REVERSE ys))) s
        | res => res -/
theorem evaluate_apps_Clos_long {κ φ : Type} :
    ∀ys ts (s1 : state κ φ) e1 env,
          LENGTH ts < s1.clock ∧ LENGTH ts < LENGTH ys ∧
          1 ≤ s1.max_app →
          evaluate_apps (Closure none [] env 1 (mk_Fns ts e1)) ys s1 =
            match evaluate ([e1],REVERSE (TAKE (1+LENGTH ts) (REVERSE ys)) ++ env,
                    dec_clock (1+LENGTH ts) s1) with
            | (semanticPrimitives.Rval [v],s) =>
                 evaluate_apps v (REVERSE (DROP (1+LENGTH ts) (REVERSE ys))) s
            | res => res := by
  intro ys
  induction ys using _root_.Aux.M10PartD.list_snoc_induction with
  | hn => intros; simp_all [LENGTH]
  | hs ys y ih =>
    rintro ts s e env ⟨hc, hl, hm⟩
    simp only [LENGTH, List.length_append, List.length_cons, List.length_nil] at hc hl
    have hz : s.clock ≠ 0 := by omega
    rw [← _root_.Aux.SNOC_eq, evaluate_apps_SNOC]
    rw [_root_.Aux.M10PartD.apply_unary_closure s env (mk_Fns ts e) y hm]
    simp only [hz, ↓reduceIte]
    cases ts with
    | nil =>
      simp [mk_Fns, _root_.Aux.SNOC_eq, REVERSE, TAKE, DROP, dec_clock]
    | cons t ts =>
      simp only [List.length_cons] at hc hl
      have hc' : LENGTH ts < (dec_clock 1 s).clock := by
        change ts.length < s.clock - 1
        omega
      have hl' : LENGTH ts < LENGTH ys := by
        change ts.length < ys.length
        omega
      simp only [mk_Fns, List.foldr_cons, evaluate_def]
      simp only [dec_clock, hm, Nat.one_ne_zero, and_true, ↓reduceIte]
      simpa [mk_Fns, _root_.Aux.SNOC_eq, REVERSE, TAKE, DROP, LENGTH,
        dec_clock, List.append_assoc, Nat.sub_sub, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using ih ts (dec_clock 1 s) e (y::env) ⟨hc',hl',hm⟩

/- HOL4: !fns funs1. LIST_REL (f_rel max_app) funs1 fns ==> !x. ~(MEM (0,x) fns) -/
theorem LIST_REL_f_rel_IMP (max_app : Nat) :
    ∀fns funs1, LIST_REL (f_rel max_app) funs1 fns → ∀x, ¬(MEM (0,x) fns) := by
  intro fns
  induction fns with
  | nil => simp [MEM]
  | cons f fs ih =>
    intro gs hr x hx
    cases gs with
    | nil => cases hr
    | cons g gs =>
      rcases List.mem_cons.mp hx with he | ht
      · subst f
        rcases hr.1 with ⟨b, ts, _, _, _, _, _, hcount⟩
        simp at hcount
      · exact ih gs hr.2 x ht

/- HOL4: (∀x n max_app. v_rel max_app x (Number n) ⇔ x = Number n) ∧
  (∀x p n max_app. v_rel max_app x (Block n p) ⇔ ∃xs. x = Block n xs ∧ LIST_REL (v_rel max_app) xs p) ∧
  (∀x p max_app. v_rel max_app x (Word64 p) ⇔ x = Word64 p) ∧
  (∀x p max_app. v_rel max_app x (ByteVector p) ⇔ x = ByteVector p) ∧
  (∀x p max_app b. v_rel max_app x (RefPtr b p) ⇔ x = RefPtr b p) ∧
  (∀x5 x4 x3 x2 x1 x max_app.
     v_rel max_app x (Closure x1 x2 x3 x4 x5) ⇔
     ∃args1 env1 e1 ts.
       x = Closure NONE [] (args1 ++ env1) 1 (mk_Fns ts e1) ∧ x1 = NONE ∧ x4 = 1 + LENGTH ts + LENGTH args1 ∧
       code_rel max_app [e1] [x5] ∧ LIST_REL (v_rel max_app) env1 x3 ∧ LIST_REL (v_rel max_app) args1 x2) ∧
  (∀y5 y4 y3 y2 y1 x max_app.
     v_rel max_app x (Recclosure y1 y2 y3 y4 y5) ⇔
     (∃env1 funs1.
        x = Recclosure NONE [] env1 funs1 y5 ∧ y1 = NONE ∧ y2 = [] ∧ LIST_REL (f_rel max_app) funs1 y4 ∧
        LIST_REL (v_rel max_app) env1 y3 ∧ y5 < LENGTH y4) ∨
     ∃args1 env1 funs1 recc ts e1 e2.
       x = Closure NONE [] (args1 ++ recc ++ env1) 1 (mk_Fns ts e1) ∧ y1 = NONE ∧ LIST_REL (f_rel max_app) funs1 y4 ∧
       LIST_REL (v_rel max_app) env1 y3 ∧ LIST_REL (v_rel max_app) args1 y2 ∧ y2 ≠ [] ∧ y5 < LENGTH y4 ∧
       y4❲y5❳ = (1 + LENGTH ts + LENGTH args1,e2) ∧ code_rel max_app [e1] [e2] ∧
       LIST_REL (v_rel max_app) recc (GENLIST (Recclosure NONE [] y3 y4) (LENGTH y4))) ∧
  (∀x max_app b. v_rel max_app x (Boolv b) ⇔ x = Boolv b) ∧ ∀x max_app. v_rel max_app x Unit ⇔ x = Unit -/
theorem v_rel_simps :
    (∀x n max_app, v_rel max_app x (Number n) ↔ x = Number n) ∧
      (∀x p n max_app, v_rel max_app x (Block n p) ↔ ∃xs, x = Block n xs ∧ LIST_REL (v_rel max_app) xs p) ∧
      (∀x p max_app, v_rel max_app x (Word64 p) ↔ x = Word64 p) ∧
      (∀x p max_app, v_rel max_app x (ByteVector p) ↔ x = ByteVector p) ∧
      (∀x p max_app b, v_rel max_app x (RefPtr b p) ↔ x = RefPtr b p) ∧
      (∀x5 x4 x3 x2 x1 x max_app,
         v_rel max_app x (Closure x1 x2 x3 x4 x5) ↔
         ∃args1 env1 e1 ts,
           x = Closure none [] (args1 ++ env1) 1 (mk_Fns ts e1) ∧ x1 = none ∧ x4 = 1 + LENGTH ts + LENGTH args1 ∧
           code_rel max_app [e1] [x5] ∧ LIST_REL (v_rel max_app) env1 x3 ∧ LIST_REL (v_rel max_app) args1 x2) ∧
      (∀y5 y4 y3 y2 y1 x max_app,
         v_rel max_app x (Recclosure y1 y2 y3 y4 y5) ↔
         (∃env1 funs1,
            x = Recclosure none [] env1 funs1 y5 ∧ y1 = none ∧ y2 = [] ∧ LIST_REL (f_rel max_app) funs1 y4 ∧
            LIST_REL (v_rel max_app) env1 y3 ∧ y5 < LENGTH y4) ∨
         ∃args1 env1 funs1 recc ts e1 e2,
           x = Closure none [] (args1 ++ recc ++ env1) 1 (mk_Fns ts e1) ∧ y1 = none ∧ LIST_REL (f_rel max_app) funs1 y4 ∧
           LIST_REL (v_rel max_app) env1 y3 ∧ LIST_REL (v_rel max_app) args1 y2 ∧ y2 ≠ [] ∧ y5 < LENGTH y4 ∧
           (EL y5 y4) = (1 + LENGTH ts + LENGTH args1,e2) ∧ code_rel max_app [e1] [e2] ∧
           LIST_REL (v_rel max_app) recc (GENLIST (Recclosure none [] y3 y4) (LENGTH y4))) ∧
      (∀x max_app b, v_rel max_app x (Boolv b) ↔ x = Boolv b) ∧ ∀x max_app, v_rel max_app x closSem.Unit ↔ x = closSem.Unit := by
  have vsiff (m : Nat) (xs ys : List v) : Aux.vs m xs ys ↔ LIST_REL (v_rel m) xs ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => trivial, fun _ => Aux.vs.nil⟩
      | cons y ys => constructor <;> intro h <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => constructor <;> intro h <;> cases h
      | cons y ys =>
        constructor
        · intro h; cases h with | cons hx hs => exact ⟨hx, (ih _).mp hs⟩
        · rintro ⟨hx,hs⟩; exact Aux.vs.cons hx ((ih _).mpr hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n m
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  · intro x p n m
    constructor
    · intro h; cases h with | block _ h => exact ⟨_,rfl,(vsiff _ _ _).mp h⟩
    · rintro ⟨xs,rfl,h⟩; exact v_rel.block _ ((vsiff _ _ _).mpr h)
  · intro x w m
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · intro x ws m
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · intro x p m b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · intro c n env vals loc x m
    constructor
    · intro h
      cases h with
      | closure ts hn hc he hx =>
        exact ⟨_,_,_,ts,rfl,rfl,hn.symm,hc,(vsiff _ _ _).mp he,(vsiff _ _ _).mp hx⟩
    · rintro ⟨args,env,e,ts,rfl,rfl,rfl,hc,he,hx⟩
      exact v_rel.closure ts rfl hc ((vsiff _ _ _).mpr he) ((vsiff _ _ _).mpr hx)
  · intro idx fs env vals loc x m
    constructor
    · intro h
      cases h with
      | recclosure hf he hi =>
        exact Or.inl ⟨_,_,rfl,rfl,rfl,hf,(vsiff _ _ _).mp he,hi⟩
      | applied ts hf he hx hne hi hel hn hc hrs =>
        exact Or.inr ⟨_,_,_,_,ts,_,_,rfl,rfl,hf,(vsiff _ _ _).mp he,
          (vsiff _ _ _).mp hx,hne,hi,by simpa [← hn] using hel,hc,(vsiff _ _ _).mp hrs⟩
    · intro h
      rcases h with ⟨env,fs,rfl,rfl,rfl,hf,he,hi⟩ |
        ⟨args,env,fs,recc,ts,e1,e2,rfl,rfl,hf,he,hx,hne,hi,hel,hc,hrs⟩
      · exact v_rel.recclosure hf ((vsiff _ _ _).mpr he) hi
      · exact v_rel.applied ts hf ((vsiff _ _ _).mpr he) ((vsiff _ _ _).mpr hx)
          hne hi hel rfl hc ((vsiff _ _ _).mpr hrs)
  · intro x m b
    constructor
    · intro h; cases h with | block _ h => cases h; rfl
    · rintro rfl; exact v_rel.block _ Aux.vs.nil
  · intro x m
    constructor
    · intro h; cases h with | block _ h => cases h; rfl
    · rintro rfl; exact v_rel.block _ Aux.vs.nil

/- HOL4: v_rel_opt m = OPTREL (v_rel m) -/
theorem v_rel_opt_thm (m : Nat) :
    v_rel_opt m = OPTREL (v_rel m) := by rfl

/- HOL4: simple_val_rel (v_rel max_app_n) -/
theorem simple_val_rel (max_app_n : Nat) :
    closProps.simple_val_rel (v_rel max_app_n) := by
  have vsiff (xs ys : List v) : Aux.vs max_app_n xs ys ↔ LIST_REL (v_rel max_app_n) xs ys := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => trivial, fun _ => Aux.vs.nil⟩
      | cons y ys => constructor <;> intro h <;> cases h
    | cons x xs ih =>
      cases ys with
      | nil => constructor <;> intro h <;> cases h
      | cons y ys =>
        constructor
        · intro h; cases h with | cons hx hs => exact ⟨hx, (ih _).mp hs⟩
        · rintro ⟨hx, hs⟩; exact Aux.vs.cons hx ((ih _).mpr hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.num _
  · intro x p n
    constructor
    · intro h; cases h with | block _ h => exact ⟨_, rfl, (vsiff _ _).mp h⟩
    · rintro ⟨xs, rfl, h⟩; exact v_rel.block _ ((vsiff _ _).mpr h)
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.word _
  · intro x p
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.bytes _
  · intro x p b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact v_rel.ptr _ _
  · intro x5 x4 x3 x2 x1 x h
    cases h <;> trivial
  · intro y5 y4 y3 y2 y1 x h
    cases h <;> trivial

/- HOL4: simple_state_rel (v_rel max_app_n)
     (\s t. s.max_app = max_app_n ∧ state_rel s t) -/
theorem simple_state_rel {κ φ : Type} (max_app_n : Nat) :
    closProps.simple_state_rel (v_rel max_app_n) (fun (s : state κ φ) t => s.max_app = max_app_n ∧ state_rel s t) := by
  have lookup (s t : state κ φ) (h : state_rel s t) (p : Nat) :=
    _root_.Aux.M10PartD.fmap_lookup_optrel (ref_rel s.max_app) s.refs t.refs
      h.2.2.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.2.2.1.2 p
  have upd (s t : state κ φ) (p : Nat) (x y : ref v)
      (h : FMAP_REL (ref_rel s.max_app) s.refs t.refs) (hr : ref_rel s.max_app x y) :
      FMAP_REL (ref_rel s.max_app) (FUPDATE s.refs (p,x)) (FUPDATE t.refs (p,y)) := by
    constructor
    · funext k
      by_cases hk : k = p
      · simp [FDOM, FUPDATE, hk]
      · simpa [FDOM, FUPDATE, hk] using congrFun h.1 k
    · intro k z hz
      by_cases hk : k = p
      · simp [FLOOKUP, FUPDATE, hk] at hz
        subst z
        exact ⟨y, by simp [FLOOKUP, FUPDATE, hk], hr⟩
      · simp [FLOOKUP, FUPDATE, hk] at hz ⊢
        exact h.2 k z hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s t p ⟨hp,hm,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
  · rintro w t s p ⟨hp,hm,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
    cases hh
    rfl
  · rintro w t s p ⟨hp,hm,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
    cases hh with
    | array hr => exact ⟨_, rfl, hr⟩
  · rintro m x t s p ⟨hp,hm,h⟩
    have hh := lookup s t h p
    cases hs : FLOOKUP s.refs p <;> simp_all [OPTREL]
    cases hh with
    | thunk _ hr => exact ⟨_, rfl, hr⟩
  · rintro s t ⟨hm,h⟩
    exact ⟨h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.1,
      by simpa [v_rel_opt, hm] using h.2.2.2.2.2.2.2.1⟩
  · rintro f s t ⟨hm,h⟩
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,f,rfl,h,i,j,k,l⟩
  · rintro bs s t p ⟨hm,h⟩
    have hr := upd s t p _ _ h.2.2.2.2.2.2.2.2.1 (ref_rel.bytes bs)
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,f,g,h,hr,j,k,l⟩
  · rintro s t p xs ys ⟨⟨hm,h⟩,hh⟩
    have hr := upd s t p _ _ h.2.2.2.2.2.2.2.2.1 (ref_rel.array (hm ▸ hh))
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,f,g,h,hr,j,k,l⟩
  · rintro s t p m x y ⟨⟨hm,h⟩,hh⟩
    have hr := upd s t p _ _ h.2.2.2.2.2.2.2.2.1 (ref_rel.thunk m (hm ▸ hh))
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,f,g,h,hr,j,k,l⟩
  · rintro s t xs ys ⟨⟨hm,h⟩,hh⟩
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,f,g,hm ▸ hh,i,j,k,l⟩
  · rintro s t ⟨hm,h⟩
    exact h.2.2.2.2.2.2.2.2.2.2.2.symm
  · rintro s t pe ⟨hm,h⟩
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,f,g,h,i,j,k,rfl⟩

/- HOL4: (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 ⇒
     ∃r2. FLOOKUP s2.refs n = r2 ∧ OPTREL (ref_rel s1.max_app) r1 r2) ∧
  (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 ⇒
     ∃r1. FLOOKUP s1.refs n = r1 ∧ OPTREL (ref_rel s1.max_app) r1 r2) -/
theorem state_rel_opt_rel_refs {κ φ : Type} (s1 s2 : state κ φ) (n : Nat) (r1 r2 : Option (ref v)) :
    (state_rel s1 s2 ∧ FLOOKUP s1.refs n = r1 →
         ∃r2, FLOOKUP s2.refs n = r2 ∧ OPTREL (ref_rel s1.max_app) r1 r2) ∧
      (state_rel s1 s2 ∧ FLOOKUP s2.refs n = r2 →
         ∃r1, FLOOKUP s1.refs n = r1 ∧ OPTREL (ref_rel s1.max_app) r1 r2) := by
  have rel (h : state_rel s1 s2) :=
    _root_.Aux.M10PartD.fmap_lookup_optrel (ref_rel s1.max_app) s1.refs s2.refs
      h.2.2.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.2.2.1.2 n
  constructor
  · rintro ⟨h, he⟩
    exact ⟨_, rfl, he ▸ rel h⟩
  · rintro ⟨h, he⟩
    exact ⟨_, rfl, he ▸ rel h⟩

/- HOL4: state_rel s1 s2 ∧
  LIST_REL (v_rel s1.max_app) vs ys ⇒
    (update_thunk [RefPtr v ptr] s2.refs ys = NONE ⇒
       update_thunk [RefPtr v ptr] s1.refs vs = NONE) ∧
    (update_thunk [RefPtr v ptr] s2.refs ys = SOME refs2 ⇒
       ∃refs1. update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ∧
               state_rel (s1 with refs := refs1) (s2 with refs := refs2)) -/
theorem rel_update_thunk {κ φ : Type} (s1 s2 : state κ φ) (vs ys : List v) (v : Prop) (ptr : Nat) (refs2 : fmap Nat (ref closSem.v)) :
    state_rel s1 s2 ∧
      LIST_REL (v_rel s1.max_app) vs ys →
        (update_thunk [RefPtr v ptr] s2.refs ys = none →
           update_thunk [RefPtr v ptr] s1.refs vs = none) ∧
        (update_thunk [RefPtr v ptr] s2.refs ys = some refs2 →
           ∃refs1, update_thunk [RefPtr v ptr] s1.refs vs = some refs1 ∧
                   state_rel {s1 with refs := refs1} {s2 with refs := refs2}) := by
  rintro ⟨hs,hl⟩
  have h := _root_.Aux.M10PartD.update_thunk_rel
    (simple_val_rel s1.max_app) (simple_state_rel s1.max_app) ⟨rfl,hs⟩ hl v ptr
  cases ha : update_thunk [RefPtr v ptr] s1.refs vs <;>
    cases hb : update_thunk [RefPtr v ptr] s2.refs ys <;> simp_all
  rintro rfl
  exact h

/- HOL4: state_rel s (t:('c,'ffi) closSem$state) /\ LIST_REL (v_rel s.max_app) xs ys ==>
    case do_app opp ys t of
    | Rerr err2 => (?err1. do_app opp xs s = Rerr err1 /\
                           exc_rel (v_rel s.max_app) err1 err2)
    | Rval (y,t1) => ?x s1. v_rel s.max_app x y /\ state_rel s1 t1 /\
                            do_app opp xs s = Rval (x,s1) -/
theorem do_app_lemma {κ φ : Type} (s t : state κ φ) (xs ys : List v) (opp : op) :
    state_rel s t ∧ LIST_REL (v_rel s.max_app) xs ys →
      match do_app opp ys t with
      | semanticPrimitives.Rval (y,t1) => ∃x s1, v_rel s.max_app x y ∧ state_rel s1 t1 ∧ do_app opp xs s = semanticPrimitives.Rval (x,s1)
      | semanticPrimitives.Rerr err2 => ∃err1, do_app opp xs s = semanticPrimitives.Rerr err1 ∧ semanticPrimitivesProps.exc_rel (v_rel s.max_app) err1 err2 := by
  rintro ⟨hs,hl⟩
  have h := closProps.simple_val_rel_do_app_rev (opp := opp)
    ⟨simple_val_rel s.max_app, simple_state_rel s.max_app⟩ ⟨⟨rfl,hs⟩,hl⟩
  cases he : do_app opp ys t with
  | Rerr err => simpa [he] using h
  | Rval y =>
    rcases y with ⟨y,t1⟩
    simp only [he] at h
    obtain ⟨x,s1,hv,hs1,he1⟩ := h
    exact ⟨x,s1,hv,hs1.2,he1⟩

/- HOL4: v_rel max_app x y ==> v_to_mlstring y = v_to_mlstring x -/
theorem v_rel_IMP_v_to_mlstring (max_app : Nat) (x y : v) :
    v_rel max_app x y → closSem.v_to_mlstring y = closSem.v_to_mlstring x := by
  intro h
  cases h <;> rfl

/- HOL4: v_rel max_app x y ==> v_to_words y = v_to_words x -/
theorem v_rel_IMP_v_to_words (max_app : Nat) (x y : v) :
    v_rel max_app x y → closSem.v_to_words y = closSem.v_to_words x := by
  intro h
  exact (closProps.simple_val_rel_v_to_words x y ⟨simple_val_rel max_app, h⟩).symm

/- HOL4: state_rel s t /\ LIST_REL (v_rel s.max_app) xs ys ==>
    case do_install xs s of
      | (Rerr err1, s1) => ?err2 t1. do_install ys t = (Rerr err2, t1) /\
                            exc_rel (v_rel s.max_app) err1 err2 /\
                            s1.max_app = s.max_app /\ state_rel s1 t1
      | (Rval exps1, s1) => ?exps2 t1. (s1.max_app = s.max_app /\
                               state_rel s1 t1) /\ (~ (exps1 = [])) /\
                               code_rel s.max_app exps1 exps2 /\
                               do_install ys t = (Rval exps2, t1) -/
theorem do_install_lemma {κ φ : Type} (s t : state κ φ) (xs ys : List v) :
    state_rel s t ∧ LIST_REL (v_rel s.max_app) xs ys →
        match do_install xs s with
          | (semanticPrimitives.Rerr err1, s1) => ∃err2 t1, do_install ys t = (semanticPrimitives.Rerr err2, t1) ∧
                                semanticPrimitivesProps.exc_rel (v_rel s.max_app) err1 err2 ∧
                                s1.max_app = s.max_app ∧ state_rel s1 t1
          | (semanticPrimitives.Rval exps1, s1) => ∃exps2 t1, (s1.max_app = s.max_app ∧
                                   state_rel s1 t1) ∧ (¬ (exps1 = [])) ∧
                                   code_rel s.max_app exps1 exps2 ∧
                                   do_install ys t = (semanticPrimitives.Rval exps2, t1) := by
  have H (m : Nat) : closProps.simple_compile_state_rel (v_rel m)
      (fun (s : state κ φ) t => s.max_app = m ∧ state_rel s t)
      (compile_inc m) (code_rel m) := by
    refine ⟨simple_state_rel m,?_⟩
    rintro u w ⟨hm,hu⟩
    rcases hu with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    refine ⟨f,by simpa only [hm] using j,by simpa only [hm] using k,?_,fun n => (a n).1,?_⟩
    · intro n exps res p aux hp hc
      cases hc
      have hn : EVERY no_mti p := by simpa only [hp] using (a n).2
      exact ⟨rfl,code_rel_IMP_LENGTH m p (intro_multi m p) ⟨hn,rfl⟩,hn,rfl⟩
    · intro n
      refine ⟨hm,?_,b,c,d,e,rfl,g,h,i,j,?_,l⟩
      · intro q
        exact a (q+1)
      · rw [k]
        rfl
  intro hs
  have h := closProps.simple_val_rel_do_install (compile_inc s.max_app)
    ⟨simple_val_rel s.max_app,H s.max_app⟩ ⟨⟨rfl,hs.1⟩,hs.2⟩
  exact h

/- HOL4: ∀max_app es. intro_multi max_app es = [] ⇔ es = [] -/
theorem intro_multi_EQ_NIL :
    ∀max_app es, intro_multi max_app es = [] ↔ es = [] := by
  intros
  simp [intro_multi]

/- HOL4: intro_multi x [] = [] -/
theorem intro_multi_nil (x : Nat) :
    intro_multi x [] = [] := by rfl

/- HOL4: result_rel P P' x (Rval v') = (?v. x = Rval v /\ P v v') -/
theorem result_rel_Rval2 {α β γ δ : Type} (P : α → β → Prop) (P' : γ → δ → Prop)
    (x : semanticPrimitives.result α γ) (v' : β) :
    semanticPrimitivesProps.result_rel P P' x (semanticPrimitives.Rval v') ↔ ∃v, x = semanticPrimitives.Rval v ∧ P v v' := by
  cases x <;> simp [semanticPrimitivesProps.result_rel]

end clos_mtiProof

namespace Aux.M10PartF
open HOL closLang closSem closProps clos_mtiProof
open semanticPrimitives (result Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open clos_mti (collect_args collect_apps intro_multi)

/-! ### The multi-argument transformation, one constructor at a time -/

theorem mti_attach (m : Nat) (xs : List exp) :
    (xs.attach.map fun z => clos_mti.Aux.multi m z.val) = intro_multi m xs := by
  simp [intro_multi]

theorem mti_attach_map {α β : Type} (f : α → β) (xs : List α) : (xs.attach.map fun z => f z.val) = xs.map f := by
  have h : xs.attach.map Subtype.val = xs := List.unattach_attach
  have hh := congrArg (List.map f) h
  rw [List.map_map] at hh
  exact hh

theorem mti_every {α : Type} (P : α → Prop) (xs : List α) : EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

theorem mti_f_rel {m : Nat} (hm : 1 ≤ m) (f : Nat × exp) (h : f.1 = 1 ∧ no_mti f.2) :
    f_rel m f ((collect_args m f.1 f.2).1,clos_mti.Aux.multi m (collect_args m f.1 f.2).2) := by
  rcases f with ⟨n,e⟩
  obtain ⟨h1,h2⟩ := h
  dsimp only at h1 h2 ⊢
  subst h1
  obtain ⟨ts,he,hl,hn⟩ := collect_args_ok_IMP m 1 e _ _ ⟨rfl,h2⟩
  have hb := collect_args_IMP m 1 e _ _ ⟨rfl,hm⟩
  exact ⟨_,ts,⟨⟨hn,trivial⟩,rfl⟩,hb.2,hn,rfl,he,by rw [hl]; exact Nat.add_comm _ _⟩

theorem mti_fs {m : Nat} (hm : 1 ≤ m) (fs : List (Nat × exp)) (h : ∀ f ∈ fs, f.1 = 1 ∧ no_mti f.2) :
    LIST_REL (f_rel m) fs (fs.map fun f => ((collect_args m f.1 f.2).1,clos_mti.Aux.multi m (collect_args m f.1 f.2).2)) := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨mti_f_rel hm f (h f (by simp)),ih fun g hg => h g (by simp [hg])⟩

inductive MShape (m : Nat) : exp → exp → Prop where
  | var (t n) : MShape m (.Var t n) (.Var t n)
  | ite (t) {a b c} : no_mti a → no_mti b → no_mti c →
      MShape m (.If t a b c) (.If t (clos_mti.Aux.multi m a) (clos_mti.Aux.multi m b) (clos_mti.Aux.multi m c))
  | lets (t) {xs y} : EVERY no_mti xs → no_mti y → MShape m (.Let t xs y) (.Let t (intro_multi m xs) (clos_mti.Aux.multi m y))
  | raise (t) {x} : no_mti x → MShape m (.Raise t x) (.Raise t (clos_mti.Aux.multi m x))
  | handle (t) {x y} : no_mti x → no_mti y →
      MShape m (.Handle t x y) (.Handle t (clos_mti.Aux.multi m x) (clos_mti.Aux.multi m y))
  | tick (t) {x} : no_mti x → MShape m (.Tick t x) (.Tick t (clos_mti.Aux.multi m x))
  | op (t o) {xs} : EVERY no_mti xs → MShape m (.Op t o xs) (.Op t o (intro_multi m xs))
  | app (t ts) {y xs} : xs.length = ts.length → 0 < xs.length → xs.length ≤ m → EVERY no_mti xs → no_mti y →
      MShape m (mk_Apps y (ZIP (ts,xs))) (.App t none (clos_mti.Aux.multi m y) (intro_multi m xs))
  | fn (t ts) {b n} : no_mti b → n = 1 + ts.length → n ≤ m →
      MShape m (.Fn t none none 1 (mk_Fns ts b)) (.Fn t none none n (clos_mti.Aux.multi m b))
  | letrec (t) {fs gs y} : LIST_REL (f_rel m) fs gs → no_mti y →
      MShape m (.Letrec t none none fs y) (.Letrec t none none gs (clos_mti.Aux.multi m y))

theorem mti_shape {m : Nat} (hm : 1 ≤ m) (e : exp) (h : no_mti e) : MShape m e (clos_mti.Aux.multi m e) := by
  have D := no_mti_def
  cases e with
  | Var t n => rw [clos_mti.Aux.multi]; exact .var t n
  | If t a b c =>
    have h := (D.2.1 _ _ _ _).mp h
    rw [clos_mti.Aux.multi]; exact .ite t h.1 h.2.1 h.2.2
  | Let t xs y =>
    have h := (D.2.2.1 _ _ _).mp h
    rw [clos_mti.Aux.multi,mti_attach]; exact .lets t h.1 h.2
  | Raise t x =>
    have h := (D.2.2.2.1 _ _).mp h
    rw [clos_mti.Aux.multi]; exact .raise t h
  | Handle t x y =>
    have h := (D.2.2.2.2.1 _ _ _).mp h
    rw [clos_mti.Aux.multi]; exact .handle t h.1 h.2
  | Tick t x =>
    have h := (D.2.2.2.2.2.1 _ _).mp h
    rw [clos_mti.Aux.multi]; exact .tick t h
  | Call t a b xs => exact ((D.2.2.2.2.2.2.1 _ _ _ _).mp h).elim
  | App t l x xs =>
    have h' := (D.2.2.2.2.2.2.2.1 _ _ _ _).mp h
    obtain ⟨h1,rfl,h3,h4⟩ := h'
    have h1' : xs.length = 1 := h1
    rw [clos_mti.Aux.multi,mti_attach]
    have hc : collect_apps m [] (.App t none x xs) = collect_apps m xs x := by
      rw [collect_apps,if_pos (by simp only [List.length_nil]; omega)]; rfl
    obtain ⟨ts,he,hl,hb⟩ := collect_apps_IMP_mk_Apps _ m [] _ _ ⟨hc,h⟩
    obtain ⟨h5,h6⟩ := collect_apps_no_mti m xs x _ _ ⟨rfl,h4,h3⟩
    obtain ⟨other,ho⟩ := collect_apps_acc m xs x _ _ rfl
    rw [he]
    exact .app t ts hl (by rw [ho,List.length_append]; omega) hb h5 h6
  | Fn t l w n x =>
    obtain ⟨rfl,rfl,rfl,hx⟩ := (D.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp h
    rw [clos_mti.Aux.multi]
    obtain ⟨ts,he,hl,hn⟩ := collect_args_ok_IMP m 1 x _ _ ⟨rfl,hx⟩
    have hb := collect_args_IMP m 1 x _ _ ⟨rfl,hm⟩
    have hh := MShape.fn (m := m) t ts hn hl hb.2
    rw [← he] at hh
    exact hh
  | Letrec t l w fs x =>
    obtain ⟨hx,rfl,rfl,hf⟩ := (D.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _).mp h
    rw [clos_mti.Aux.multi]
    have hh := MShape.letrec t (mti_fs hm fs ((mti_every _ _).mp hf)) hx
    rw [← mti_attach_map] at hh
    exact hh
  | Op t o xs =>
    have h := (D.2.2.2.2.2.2.2.2.2.2 _ _ _).mp h
    rw [clos_mti.Aux.multi,mti_attach]; exact .op t o h

/-! ### Relations -/

theorem mti_vs {m : Nat} {xs ys : List v} (h : LIST_REL (v_rel m) xs ys) : clos_mtiProof.Aux.vs m xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact clos_mtiProof.Aux.vs.nil
    | cons y ys => exact h.elim
  | cons x xs ih => cases ys with
    | nil => exact h.elim
    | cons y ys => exact clos_mtiProof.Aux.vs.cons h.1 (ih h.2)

theorem mti_vs' {m : Nat} {xs ys : List v} (h : clos_mtiProof.Aux.vs m xs ys) : LIST_REL (v_rel m) xs ys := by
  induction xs generalizing ys with
  | nil => cases h; trivial
  | cons x xs ih => cases h with
    | cons hx hs => exact ⟨hx,ih hs⟩

theorem mti_genlist_length {α : Type} (f : Nat → α) (n : Nat) : (GENLIST f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [GENLIST,_root_.Aux.SNOC_eq]; simp [ih]

abbrev MR {κ φ : Type} (m : Nat) (s t : state κ φ) : Prop := s.max_app = m ∧ state_rel s t

theorem mti_good {κ φ : Type} (m : Nat) : Good (v_rel m) (MR m : state κ φ → state κ φ → Prop) where
  val := simple_val_rel m
  st := simple_state_rel m
  clock := fun s t h => h.2.2.2.2.2.2.1.symm
  setClock := by
    rintro s t n ⟨hm,a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨hm,a,b,c,d,e,rfl,g,h,i,j,k,l⟩

theorem code_one {m : Nat} {x y : exp} (h : code_rel m [x] [y]) : no_mti x ∧ y = clos_mti.Aux.multi m x :=
  ⟨h.1.1,(List.cons.inj h.2).1⟩

theorem code_mk {m : Nat} {x : exp} (h : no_mti x) : code_rel m [x] [clos_mti.Aux.multi m x] := ⟨⟨h,trivial⟩,rfl⟩

/-! ### Applications -/

/-- An unapplied recursive closure behaves like the plain closure of its body. -/
theorem apps_recc {κ φ : Type} {m : Nat} (hm : 1 ≤ m) {es : List v} {u : List (Nat × exp)} {i : Nat} {e : exp} (hi : i < u.length)
    (he : EL i u = (1,e)) (as : List v) (hne : as ≠ []) (s : state κ φ) (hs : s.max_app = m) :
    evaluate_apps (.Recclosure none [] es u i) as s =
      evaluate_apps (.Closure none [] (GENLIST (Recclosure none [] es u) u.length ++ es) 1 e) as s := by
  have h1 (x : v) : evaluate_app none (.Recclosure none [] es u i) [x] s =
      evaluate_app none (.Closure none [] (GENLIST (Recclosure none [] es u) u.length ++ es) 1 e) [x] s := by
    rw [evaluate_app_rw _ _ _ _ (by simp),evaluate_app_rw _ _ _ _ (by simp)]
    have hd : dest_closure s.max_app none (.Recclosure none [] es u i) [x] =
        dest_closure s.max_app none (.Closure none [] (GENLIST (Recclosure none [] es u) u.length ++ es) 1 e) [x] := by
      simp [dest_closure,he,hs,check_loc,OPTION_MAP,hm,Nat.not_le.mpr hi,LENGTH]
    rw [hd]
  rcases List.eq_nil_or_concat as with h | ⟨xs,x,rfl⟩
  · exact absurd h hne
  · rw [List.concat_eq_append,← _root_.Aux.SNOC_eq,evaluate_apps_SNOC,evaluate_apps_SNOC,h1]

theorem mti_dest {κ φ : Type} {m : Nat} (hm : 1 ≤ m) {f g : v} {as bs : List v} (hf : v_rel m f g)
    (hl : LIST_REL (v_rel m) as bs) (hne : as ≠ []) (hb : as.length ≤ m) :
    (dest_closure m none g bs = none ∧ dest_closure m none f [LAST as] = none) ∨
    ∃ env ts b, (∀ s : state κ φ, s.max_app = m → evaluate_apps f as s = evaluate_apps (.Closure none [] env 1 (mk_Fns ts b)) as s) ∧
      no_mti b ∧
      ((as.length ≤ ts.length ∧ ∃ w, dest_closure m none g bs = some (.Partial_app w) ∧
        v_rel m (.Closure none [] (as ++ env) 1 (mk_Fns (ts.drop as.length) b)) w) ∨
      (ts.length < as.length ∧ ∃ env', dest_closure m none g bs =
          some (.Full_app (clos_mti.Aux.multi m b) env' (bs.reverse.drop (1+ts.length)).reverse) ∧
        LIST_REL (v_rel m) ((as.reverse.take (1+ts.length)).reverse ++ env) env')) := by
  have hlen := _root_.Aux.M10PartD.list_rel_length hl
  have hr := _root_.Aux.M10PartD.list_rel_reverse hl
  have htake (n : Nat) := _root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_take hr n)
  cases hf with
  | @closure xs ys es fs n x y ts hn hc he hx =>
    right
    have he' := mti_vs' he
    have hx' := mti_vs' hx
    have hxl := _root_.Aux.M10PartD.list_rel_length hx'
    obtain ⟨hno,rfl⟩ := code_one hc
    refine ⟨xs++es,ts,x,fun _ _ => rfl,hno,?_⟩
    have hsub : n - ys.length = 1 + ts.length := by omega
    simp only [dest_closure,check_loc,LENGTH,REVERSE,TAKE,DROP]
    rw [if_pos ⟨by omega,by omega⟩,hsub]
    by_cases hz : as.length ≤ ts.length
    · left
      refine ⟨hz,_,if_neg (by omega),?_⟩
      rw [← List.append_assoc]
      exact v_rel.closure _ (by simp only [List.length_drop,List.length_append]; omega) hc he
        (mti_vs (_root_.Aux.M10PartD.list_rel_append hl hx'))
    · right
      refine ⟨by omega,_,if_pos (by omega),?_⟩
      rw [← List.append_assoc]
      exact _root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append (htake _) hx') he'
  | @recclosure es fs u w i hfs he hi =>
    right
    have he' := mti_vs' he
    have hul := _root_.Aux.M10PartD.list_rel_length hfs
    have hi' : i < u.length := by rw [hul]; exact hi
    have hel := _root_.Aux.M10PartD.list_rel_el hfs i hi'
    obtain ⟨x,ts,hc,h2,h3,h4,h5,h6⟩ := hel
    obtain ⟨hno,hy⟩ := code_one hc
    have hrs : LIST_REL (v_rel m) (GENLIST (Recclosure none [] es u) u.length) (GENLIST (Recclosure none [] fs w) w.length) := by
      rw [hul]
      exact _root_.Aux.M10PartD.list_rel_genlist _ _ _ fun j hj => v_rel.recclosure hfs he hj
    refine ⟨GENLIST (Recclosure none [] es u) u.length ++ es,ts,x,
      fun s hs => apps_recc hm hi' (Prod.ext h4 h5) as hne s hs,hno,?_⟩
    simp only [dest_closure,check_loc,OPTION_MAP,LENGTH,REVERSE,TAKE,DROP,List.length_nil,Nat.sub_zero]
    rw [if_neg (by omega),h6,hy,Nat.add_comm ts.length 1]
    by_cases hz : as.length ≤ ts.length
    · left
      refine ⟨hz,_,if_neg (by omega),?_⟩
      rw [← List.append_assoc,List.append_nil]
      refine v_rel.applied (n := (EL i w).1) (y := (EL i w).2) _ hfs he (mti_vs hl) ?_ hi rfl ?_ hc (mti_vs hrs)
      · intro h; subst h; exact hne (List.length_eq_zero_iff.mp hlen)
      · rw [h6]; simp only [List.length_drop]; omega
    · right
      refine ⟨by omega,_,if_pos (by omega),?_⟩
      rw [← List.append_assoc,List.append_nil]
      exact _root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append (htake _) hrs) he'
  | @applied xs ys es fs rs u w i n x y ts hfs he hx hys hi hel hn hc hrs =>
    right
    have he' := mti_vs' he
    have hx' := mti_vs' hx
    have hrs' := mti_vs' hrs
    have hxl := _root_.Aux.M10PartD.list_rel_length hx'
    obtain ⟨hno,rfl⟩ := code_one hc
    refine ⟨xs++rs++es,ts,x,fun _ _ => rfl,hno,?_⟩
    have hsub : n - ys.length = 1 + ts.length := by omega
    simp only [dest_closure,check_loc,OPTION_MAP,LENGTH,REVERSE,TAKE,DROP,hel]
    rw [if_neg (by omega),hsub]
    by_cases hz : as.length ≤ ts.length
    · left
      refine ⟨hz,_,if_neg (by omega),?_⟩
      rw [show as ++ (xs++rs++es) = (as++xs)++rs++es by simp only [List.append_assoc]]
      exact v_rel.applied _ hfs he (mti_vs (_root_.Aux.M10PartD.list_rel_append hl hx')) (by simp [hys]) hi hel
        (by simp only [List.length_drop,List.length_append]; omega) hc hrs
    · right
      refine ⟨by omega,_,if_pos (by omega),?_⟩
      simp only [← List.append_assoc]
      exact _root_.Aux.M10PartD.list_rel_append (_root_.Aux.M10PartD.list_rel_append
        (_root_.Aux.M10PartD.list_rel_append (htake _) hx') hrs') he'
  | _ => left; exact ⟨rfl,rfl⟩

/-! ### The simulation -/

abbrev MSim {κ φ : Type} (m : Nat) (p q : result (List v) v × state κ φ) := Sim False (v_rel m) (MR m) p q

def MP {κ φ : Type} (m : Nat) (x : List exp × List v × state κ φ) : Prop :=
  ∀ xs env s, x.1 = intro_multi m xs → EVERY no_mti xs → LIST_REL (v_rel m) env x.2.1 → MR m s x.2.2 →
    MSim m (evaluate (xs,env,s)) (evaluate x)

theorem MP.one {κ φ : Type} {m : Nat} {x : exp} {env' : List v} {t : state κ φ}
    (h : MP m ([clos_mti.Aux.multi m x],env',t)) {env : List v} {s : state κ φ} (hx : no_mti x)
    (he : LIST_REL (v_rel m) env env') (hs : MR m s t) :
    MSim m (evaluate ([x],env,s)) (evaluate ([clos_mti.Aux.multi m x],env',t)) :=
  h [x] env s rfl ⟨hx,trivial⟩ he hs

theorem MP.mk1 {κ φ : Type} {m : Nat} {y : exp} {env' : List v} {t : state κ φ}
    (h : ∀ x env s, MShape m x y → LIST_REL (v_rel m) env env' → MR m s t →
      MSim m (evaluate ([x],env,s)) (evaluate ([y],env',t))) : MP m ([y],env',t) := by
  intro xs env s h1 h2 h3 h4
  dsimp only at *
  have hm : 1 ≤ m := by have := h4.2.2.2.2.2.1; rw [h4.1] at this; exact this
  rcases xs with _ | ⟨x,_ | ⟨x',xs⟩⟩
  · simp [intro_multi] at h1
  · have hy : y = clos_mti.Aux.multi m x := (List.cons.inj h1).1
    exact h x env s (by rw [hy]; exact mti_shape hm x h2.1) h3 h4
  · simp [intro_multi] at h1

theorem mti_app_unit (m : Nat) : [AppUnit (.Var .None 0)] = intro_multi m [AppUnit (.Var .None 0)] := by
  simp [AppUnit,intro_multi,clos_mti.Aux.multi,collect_apps]

theorem mti_sim {κ φ : Type} (m : Nat) :
    (∀ x : List exp × List v × state κ φ, MP m x) ∧
    ∀ l g bs (t : state κ φ), l = none → ∀ f as s, v_rel m f g → LIST_REL (v_rel m) as bs → MR m s t → as.length ≤ m →
      MSim m (evaluate_apps f as s) (evaluate_app l g bs t) := by
  have G := mti_good (κ := κ) (φ := φ) m
  apply evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env' t xs env s h1 _ _ hs
    cases xs with
    | nil => exact sim_nil hs
    | cons x xs => simp [intro_multi] at h1
  · rintro y y' ys env' t ⟨ih2,ih1⟩ xs env s h1 h2 he hs
    dsimp only at *
    cases xs with
    | nil => simp [intro_multi] at h1
    | cons x xs =>
      obtain ⟨hy,hys⟩ := List.cons.inj h1
      subst hy
      exact sim_cons (ih1.one h2.1 he hs) fun a b s' t' _ e2 hs' => ih2 _ _ _ ⟨e2,rfl⟩ xs env s' hys h2.2 he hs'
  · intro k n env' t
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx
    have hl := _root_.Aux.M10PartD.list_rel_length he
    rw [evaluate_def.2.2.1,evaluate_def.2.2.1]
    by_cases hn : n < env.length
    · rw [if_pos hn,if_pos (show n < env'.length by omega)]
      exact Sim.val1 (_root_.Aux.M10PartD.list_rel_el he n hn) hs
    · rw [if_neg hn,if_neg (show ¬ n < env'.length by omega)]
      exact Sim.abort hs
  · rintro k x1 x2 x3 env' t ⟨ih3,ih2,ih1⟩
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | ite _ ha hb hc =>
      exact sim_if G (ih1.one ha he hs)
        (fun a b s' t' _ e2 hs' _ h => (ih2 _ _ _ ⟨e2,rfl,h⟩).one hb he hs')
        (fun a b s' t' _ e2 hs' _ h _ h' => (ih3 _ _ _ ⟨e2,rfl,h,h'⟩).one hc he hs')
  · rintro k ys y env' t ⟨ih2,ih1⟩
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | lets _ ha hb =>
      exact sim_let (ih1 _ env s rfl ha he hs) fun vs ws s' t' _ e2 hv hs' =>
        (ih2 _ _ _ ⟨e2,rfl⟩).one hb (_root_.Aux.M10PartD.list_rel_append hv he) hs'
  · rintro k y env' t ih
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | raise _ ha => exact sim_raise (ih.one ha he hs)
  · rintro k y y' env' t ⟨ih2,ih1⟩
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | handle _ ha hb =>
      exact sim_handle (ih1.one ha he hs) fun a b s' t' _ e2 hv hs' =>
        (ih2 _ _ _ _ ⟨e2,rfl,rfl⟩).one hb ⟨hv,he⟩ hs'
  · rintro k o ys env' t ⟨ihI,ihT,ih1⟩
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | op _ _ ha =>
      refine sim_op G (ih1 _ env s rfl ha he hs) ?_ ?_
      · intro vs ws s' t' _ e2 hv hs' ho
        have hd := do_install_lemma s' t' (REVERSE vs) (REVERSE ws)
          ⟨hs'.2,by rw [hs'.1]; exact _root_.Aux.M10PartD.list_rel_reverse hv⟩
        rcases d1 : do_install (REVERSE vs) s' with ⟨r | r,u⟩
        · rw [d1] at hd
          obtain ⟨es,w,⟨h1,h2⟩,h3,h4,d2⟩ := hd
          rw [hs'.1] at h1 h4
          rw [d2]
          exact Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,h3,
            ihI _ _ _ _ _ _ ⟨e2,rfl,ho,d2,rfl⟩ r [] u h4.2 h4.1 trivial ⟨h1,h2⟩⟩)
        · rw [d1] at hd
          obtain ⟨f,w,d2,h1,h2,h3⟩ := hd
          rw [hs'.1] at h1 h2
          rw [d2]
          exact Or.inr (Or.inl ⟨_,_,_,_,rfl,rfl,h1,h2,h3⟩)
      · intro vs ws s' t' a b _ e2 hv hs' ho _ d2 hab
        exact ihT _ _ _ _ _ ⟨e2,rfl,by rw [ho]; simp,ho,d2,rfl⟩ [AppUnit (.Var .None 0)] [a] s' (mti_app_unit m)
          (by simp [AppUnit,EVERY,no_mti]) ⟨hab,trivial⟩ hs'
  · intro nm loc ns n y env' t
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | fn _ ts hb hn hle =>
      have hm : t.max_app = m := hs.2.2.2.2.1.trans hs.1
      rw [evaluate_def.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.1,hm,hs.1,
        if_pos ⟨by omega,by omega⟩,if_pos ⟨by omega,by omega⟩]
      exact Sim.val1 (v_rel.closure (xs := []) ts (by simp only [List.length_nil]; omega) (code_mk hb) (mti_vs he) clos_mtiProof.Aux.vs.nil) hs
  · intro nm loc ns gs y env' t ih
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | @letrec _ fs _ y hf hb =>
      have hm : t.max_app = m := hs.2.2.2.2.1.trans hs.1
      have hm1 : 1 ≤ m := by have := hs.2.2.2.2.2.1; rw [hs.1] at this; exact this
      have hl := _root_.Aux.M10PartD.list_rel_length hf
      have hev : EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) fs ∧ EVERY (fun p : Nat × exp => p.1 ≤ m ∧ p.1 ≠ 0) gs := by
        clear ih hl
        induction fs generalizing gs with
        | nil => cases gs with
          | nil => exact ⟨trivial,trivial⟩
          | cons g gs => exact hf.elim
        | cons f fs ihf => cases gs with
          | nil => exact hf.elim
          | cons g gs =>
            obtain ⟨⟨b,ts,_,h2,_,h4,_,h6⟩,ht⟩ := hf
            obtain ⟨i1,i2⟩ := ihf gs ht
            exact ⟨⟨⟨by omega,by omega⟩,i1⟩,⟨⟨h2,by omega⟩,i2⟩⟩
      rw [evaluate_def.2.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.1,hm,hs.1,if_pos hev.1,if_pos hev.2]
      dsimp only [LENGTH]
      refine (ih _ _ _ ⟨by rw [hm]; exact hev.2,rfl,rfl,rfl⟩).one hb (_root_.Aux.M10PartD.list_rel_append ?_ he) hs
      dsimp only [LENGTH]
      rw [hl]
      exact _root_.Aux.M10PartD.list_rel_genlist _ _ _ fun j hj => v_rel.recclosure hf (mti_vs he) hj
  · rintro k loc y ys env' t ⟨ih3,ih2,ih1⟩
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | @app _ ts y xs hlt h0 hle ha hb =>
      have hp : LENGTH (intro_multi m xs) > 0 := by simpa [intro_multi] using h0
      rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1,if_pos hp]
      rcases (ih1 hp xs env s rfl ha he hs).elim with ⟨h,_⟩ | ⟨vs,ws,s',t',e1,e2,hv,hs'⟩ | ⟨e,f,s',t',e1,e2,hv,hs'⟩
      · exact h.elim
      · rw [e2]
        dsimp only
        rcases ((ih2 _ _ _ ⟨hp,e2,rfl⟩).one hb he hs').elim1 with ⟨h,_⟩ | ⟨a,b,s'',t'',e3,e4,hab,hs''⟩ | ⟨e,f,s'',t'',e3,e4,hab,hs''⟩
        · exact h.elim
        · rw [e4,evaluate_mk_Apps_ok s' s'' y a xs ts env s vs ⟨e3,e1,hlt⟩]
          exact ih3 _ _ _ _ _ _ ⟨hp,e2,rfl,e4,rfl⟩ rfl a vs s'' hab hv hs''
            (by have hh : xs.length = vs.length := evaluate_IMP_LENGTH e1
                omega)
        · rw [e4,mk_Apps_err_2 s' s'' e ts xs env s y vs ⟨e3,e1,hlt⟩]
          exact Sim.err hab hs''
      · rw [e2,mk_Apps_err_1 s' e ts xs env s y ⟨e1,hlt⟩]
        exact Sim.err hv hs'
  · rintro k y env' t ih
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx with
    | tick _ ha => exact sim_tick G hs fun _ hz => (ih hz).one ha he (G.dec hs 1)
  · rintro k n d ys env' t _
    refine MP.mk1 fun x env s hx he hs => ?_
    cases hx
  · intro l g t _ f as s hf hl hs _
    cases as with
    | nil => rw [evaluate_app_NIL]; exact Sim.val1 hf hs
    | cons a as => exact hl.elim
  · rintro l g b bs t ⟨ih2,ih1⟩ rfl f as s hf hl hs hle
    have hm : t.max_app = m := hs.2.2.2.2.1.trans hs.1
    have hm1 : 1 ≤ m := by have := hs.2.2.2.2.2.1; rw [hs.1] at this; exact this
    have hlen := _root_.Aux.M10PartD.list_rel_length hl
    have hck := G.clock _ _ hs
    have hne : as ≠ [] := by intro h; subst h; exact hl.elim
    rw [evaluate_app_rw _ _ _ _ (by simp)]
    have hdc := congrArg (fun k => dest_closure k none g (b::bs)) hm
    dsimp only at hdc
    rcases mti_dest (κ := κ) (φ := φ) hm1 hf hl hne hle with ⟨d1,d2⟩ | ⟨env,ts,x,heq,hno,⟨hz,w,d,hw⟩ | ⟨hz,env',d,henv⟩⟩
    · rw [hdc.trans d1,dest_closure_NONE_IMP_apps as f s ⟨by rw [hs.1]; exact d2,hne⟩]
      exact Sim.abort hs
    · rw [hdc.trans d,heq s hs.1]
      dsimp only [LENGTH] at hlen ⊢
      rw [← hlen]
      by_cases hc : s.clock < as.length
      · rw [if_pos (hck ▸ hc),evaluate_apps_Clos_timeout as ts s x env ⟨hc,hz,by rw [hs.1]; exact hm1⟩]
        exact Sim.abort (G.setClock _ _ _ hs)
      · rw [if_neg (hck ▸ hc),evaluate_apps_Clos_short as ts s x env ⟨Nat.not_lt.mp hc,hz,by rw [hs.1]; exact hm1⟩]
        exact Sim.val1 hw (G.dec hs _)
    · have hk : LENGTH (b::bs) - LENGTH ((b::bs).reverse.drop (1+ts.length)).reverse = 1 + ts.length := by
        dsimp only [LENGTH]
        rw [List.length_reverse,List.length_drop,List.length_reverse]; omega
      have d' := hdc.trans d
      have ih1 := fun h => ih1 _ _ _ _ ⟨d',rfl,h⟩
      rw [d',heq s hs.1]
      dsimp only
      rw [hk] at ih1 ⊢
      by_cases hc : s.clock < 1 + ts.length
      · rw [if_pos (hck ▸ hc),evaluate_apps_Clos_timeout_alt as ts s x env
          ⟨show s.clock ≤ ts.length by omega,hz,by rw [hs.1]; exact hm1⟩]
        exact Sim.abort (G.setClock _ _ _ hs)
      · have hc' : ¬ t.clock < 1 + ts.length := hck ▸ hc
        rw [if_neg hc',evaluate_apps_Clos_long as ts s x env
          ⟨show ts.length < s.clock by omega,hz,by rw [hs.1]; exact hm1⟩]
        dsimp only [LENGTH,TAKE,DROP,REVERSE]
        rcases (MP.one (ih1 hc') hno henv (G.dec hs _)).elim1 with ⟨h,_⟩ | ⟨a,b',s',t',e1,e2,hab,hs'⟩ | ⟨e,f,s',t',e1,e2,hv,hs'⟩
        · exact h.elim
        · rw [e1,e2]
          exact ih2 _ _ _ _ _ _ _ _ _ ⟨d',rfl,by rw [hk]; exact hc',by rw [hk]; exact e2,rfl,rfl,rfl⟩ rfl a _ s' hab
            (_root_.Aux.M10PartD.list_rel_reverse (_root_.Aux.M10PartD.list_rel_drop (_root_.Aux.M10PartD.list_rel_reverse hl) _)) hs'
            (by rw [List.length_reverse,List.length_drop,List.length_reverse]; omega)
        · rw [e1,e2]; exact Sim.err hv hs'

end Aux.M10PartF

namespace clos_mtiProof
open HOL closLang closSem closProps backend_common backendProps clos_mti

/- HOL4: (!ys env2 (t1:('c,'ffi) closSem$state) env1 t2 s1 res2 xs.
     (evaluate (ys,env2,t1) = (res2,t2)) /\
     EVERY2 (v_rel s1.max_app) env1 env2 /\
     state_rel s1 t1 /\ code_rel s1.max_app xs ys ==>
     ?res1 s2.
        (evaluate (xs,env1,s1) = (res1,s2)) /\
        result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res1 res2 /\
        state_rel s2 t2) /\
   (!loc_opt f2 args2 (t1:('c,'ffi) closSem$state) res2 t2 f1 args1 s1.
     (evaluate_app loc_opt f2 args2 t1 = (res2,t2)) /\ loc_opt = NONE /\
     v_rel s1.max_app f1 f2 /\ EVERY2 (v_rel s1.max_app) args1 args2 /\
     state_rel s1 t1 /\ LENGTH args1 <= s1.max_app ==>
     ?res1 s2.
       (evaluate_apps f1 args1 s1 = (res1,s2)) /\
       result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res1 res2 /\
       state_rel s2 t2) -/
theorem evaluate_intro_multi {κ φ : Type} :
    (∀ys env2 (t1 : state κ φ) env1 t2 (s1 : state κ φ) res2 xs,
         evaluate (ys,env2,t1) = (res2,t2) ∧ LIST_REL (v_rel s1.max_app) env1 env2 ∧ state_rel s1 t1 ∧
         code_rel s1.max_app xs ys →
         ∃res1 s2,
           evaluate (xs,env1,s1) = (res1,s2) ∧ semanticPrimitivesProps.result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res1 res2 ∧
           state_rel s2 t2) ∧
      ∀loc_opt f2 args2 (t1 : state κ φ) res2 t2 f1 args1 (s1 : state κ φ),
        evaluate_app loc_opt f2 args2 t1 = (res2,t2) ∧ loc_opt = none ∧ v_rel s1.max_app f1 f2 ∧
        LIST_REL (v_rel s1.max_app) args1 args2 ∧ state_rel s1 t1 ∧ LENGTH args1 ≤ s1.max_app →
        ∃res1 s2,
          evaluate_apps f1 args1 s1 = (res1,s2) ∧ semanticPrimitivesProps.result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res1 res2 ∧
          state_rel s2 t2 := by
  constructor
  · rintro ys env2 t1 env1 t2 s1 res2 xs ⟨h1,h2,h3,h4,h5⟩
    have h := (_root_.Aux.M10PartF.mti_sim s1.max_app).1 (ys,env2,t1) xs env1 s1 h5 h4 h2 ⟨rfl,h3⟩
    rw [h1] at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · exact h.elim
    · exact ⟨_,_,rfl,h,h'.2⟩
  · rintro l f2 args2 t1 res2 t2 f1 args1 s1 ⟨h1,hl,h2,h3,h4,h5⟩
    have h := (_root_.Aux.M10PartF.mti_sim s1.max_app).2 l f2 args2 t1 hl f1 args1 s1 h2 h3 ⟨rfl,h4⟩ h5
    rw [h1] at h
    rcases h with ⟨h,_⟩ | ⟨h,h'⟩
    · exact h.elim
    · exact ⟨_,_,rfl,h,h'.2⟩

/- HOL4: !xs env1 (s1:('c,'ffi) closSem$state) res1 s2 env2 t2 t1.
      evaluate (xs,env1,s1) = (res1,s2) /\ EVERY no_mti xs /\
      LIST_REL (v_rel s1.max_app) env1 env2 /\ state_rel s1 t1 ==>
      ?res2 t2.
        evaluate (intro_multi s1.max_app xs,env2,t1) = (res2,t2) /\
        result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res1
          res2 /\ state_rel s2 t2 -/
theorem intro_multi_correct {α κ φ : Type} :
    ∀xs env1 (s1 : state κ φ) res1 s2 env2 (t2 : α) t1,
        evaluate (xs,env1,s1) = (res1,s2) ∧ EVERY no_mti xs ∧ LIST_REL (v_rel s1.max_app) env1 env2 ∧ state_rel s1 t1 →
        ∃res2 t2,
          evaluate (intro_multi s1.max_app xs,env2,t1) = (res2,t2) ∧
          semanticPrimitivesProps.result_rel (LIST_REL (v_rel s1.max_app)) (v_rel s1.max_app) res1 res2 ∧ state_rel s2 t2 := by
  rintro xs env s res u env' _ t ⟨he,hm,hl,hs⟩
  rcases ht : evaluate (intro_multi s.max_app xs,env',t) with ⟨res',u'⟩
  obtain ⟨res0,u0,he0,hr,hs0⟩ := evaluate_intro_multi.1
    (intro_multi s.max_app xs) env' t env u' s res' xs ⟨ht,hl,hs,hm,rfl⟩
  rw [he] at he0
  cases he0
  exact ⟨res',u',rfl,hr,hs0⟩

/- HOL4: ∀m x y a b. collect_args m x y = (a,b) ⇒
    (contains_App_SOME m [y] ⇔ contains_App_SOME m [b]) -/
theorem contains_App_SOME_collect_args :
    ∀m x y a b, collect_args m x y = (a,b) → (contains_App_SOME m [y] ↔ contains_App_SOME m [b]) := by
  intro m x y
  fun_induction collect_args m x y <;> intros <;> simp_all [contains_App_SOME]

/- HOL4: ∀max_app x y a b. collect_apps max_app x y = (a,b) ⇒
    (max_app < LENGTH x ∨ contains_App_SOME max_app x ∨ contains_App_SOME max_app [y] ⇔
     max_app < LENGTH a ∨ contains_App_SOME max_app a ∨ contains_App_SOME max_app [b]) -/
theorem contains_App_SOME_collect_apps :
    ∀max_app x y a b,
        collect_apps max_app x y = (a,b) →
        (max_app < LENGTH x ∨ contains_App_SOME max_app x ∨ contains_App_SOME max_app [y] ↔
         max_app < LENGTH a ∨ contains_App_SOME max_app a ∨ contains_App_SOME max_app [b]) := by
  intro m xs e
  have ha (a b : List exp) : contains_App_SOME m (a ++ b) ↔
      contains_App_SOME m a ∨ contains_App_SOME m b := by
    rw [contains_App_SOME_EXISTS (a ++ b), contains_App_SOME_EXISTS a,
      contains_App_SOME_EXISTS b]
    induction a <;> simp_all [EXISTS, or_assoc]
  fun_induction collect_apps m xs e
  · rename_i args t x ys hc ih
    intro a b he
    have hh := ih a b he
    rw [ha] at hh
    simp [contains_App_SOME, IS_SOME, LENGTH, List.length_append] at hh ⊢
    apply Iff.trans ?_ hh
    have h1 : ¬ m < args.length := by omega
    have h2 : ¬ m < ys.length := by omega
    have h3 : ¬ m < args.length + ys.length := by omega
    simp [h1, h2, h3, or_assoc, or_comm, or_left_comm]
  all_goals intros; simp_all

/- HOL4: ∀max_app es. contains_App_SOME max_app (intro_multi max_app es) ⇔ contains_App_SOME max_app es -/
theorem contains_App_SOME_intro_multi :
    ∀max_app es, contains_App_SOME max_app (intro_multi max_app es) ↔ contains_App_SOME max_app es := by
  intro m es
  have mapEq {α : Type} (xs : List α) (f g : α → exp)
      (h : ∀ x ∈ xs, contains_App_SOME m [f x] ↔ contains_App_SOME m [g x]) :
      contains_App_SOME m (xs.map f) ↔ contains_App_SOME m (xs.map g) := by
    rw [contains_App_SOME_EXISTS, contains_App_SOME_EXISTS]
    induction xs <;> simp_all [EXISTS]
  have mapAttach (xs : List exp)
      (h : ∀ z : {x // x ∈ xs}, contains_App_SOME m [clos_mti.Aux.multi m z.val] ↔ contains_App_SOME m [z.val]) :
      contains_App_SOME m (xs.attach.map fun z => clos_mti.Aux.multi m z.val) ↔ contains_App_SOME m xs := by
    simpa using mapEq xs.attach (fun z => clos_mti.Aux.multi m z.val) (fun z => z.val)
      (fun z _ => h z)
  have one (e : exp) : contains_App_SOME m [clos_mti.Aux.multi m e] ↔ contains_App_SOME m [e] := by
    fun_induction clos_mti.Aux.multi m e <;> simp_all [contains_App_SOME, mapAttach, IS_SOME, LENGTH]
    case case8 =>
      rename_i t x xs p ihf ihs
      simpa [LENGTH, or_assoc, or_comm, or_left_comm] using
        (contains_App_SOME_collect_apps m xs x p.1 p.2 rfl).symm
    case case10 =>
      rename_i t n x p ih
      exact (contains_App_SOME_collect_args m n x p.1 p.2 rfl).symm
    case case12 =>
      rename_i t fs x ihs ihx
      have hh := mapEq fs.attach
        (fun z => clos_mti.Aux.multi m (collect_args m z.val.1 z.val.2).2)
        (fun z => z.val.2) (by
          intro z hz
          rcases z with ⟨⟨n,e⟩, he⟩
          exact (ihs n e he).trans (contains_App_SOME_collect_args m n e _ _ rfl).symm)
      have hm : fs.attach.map (fun z => z.val.2) = fs.map Prod.snd := List.attach_map_val
      rw [hm] at hh
      simpa [Function.comp_def, MAP] using or_congr hh (Iff.rfl : contains_App_SOME m [x] ↔ _)
    case case14 =>
      rename_i t o xs ih
      cases o <;> try simp_all [contains_App_SOME]
      rename_i th
      cases th <;> simp_all [contains_App_SOME, mapAttach]
  simpa [intro_multi] using mapEq es (clos_mti.Aux.multi m) id (fun x _ => one x)

/- HOL4: ∀do_mti es. contains_App_SOME max_app (clos_mti$compile do_mti max_app es) ⇔ contains_App_SOME max_app es -/
theorem contains_App_SOME_compile (max_app : Nat) :
    ∀do_mti es, contains_App_SOME max_app (compile do_mti max_app es) ↔ contains_App_SOME max_app es := by
  intro b es
  by_cases h : b <;> simp [compile, h, contains_App_SOME_intro_multi]

/- HOL4: ∀max_app n e n' e'. collect_args max_app n e = (n',e') ∧
                       esgc_free e ⇒ esgc_free e' -/
theorem collect_args_preserves_esgc_free :
    ∀max_app n e n' e', collect_args max_app n e = (n',e') ∧ esgc_free e → esgc_free e' := by
  intro m n e
  fun_induction collect_args m n e
  · rename_i t k x hc ih
    rintro n' e' ⟨he, hf⟩
    have hh : set_globals x = EMPTY_BAG := by simpa [esgc_free] using hf
    exact ih _ _ ⟨he, set_globals_empty_esgc_free hh⟩
  all_goals rintro _ _ ⟨he, hf⟩; cases he; exact hf

/- HOL4: ∀max_app es e x y. collect_apps max_app es e = (x,y) ⇒
  (every_Fn_vs_NONE x ∧ every_Fn_vs_NONE [y] ⇔
   every_Fn_vs_NONE es ∧ every_Fn_vs_NONE [e]) -/
theorem every_Fn_vs_NONE_collect_apps :
    ∀max_app es e x y, collect_apps max_app es e = (x,y) →
      (every_Fn_vs_NONE x ∧ every_Fn_vs_NONE [y] ↔
       every_Fn_vs_NONE es ∧ every_Fn_vs_NONE [e]) := by
  intro m es e
  fun_induction collect_apps m es e <;> intros <;>
    simp_all [every_Fn_vs_NONE, every_Fn_vs_NONE_APPEND, and_assoc, and_comm, and_left_comm]

/- HOL4: ∀max_app es e x y. collect_args max_app es e = (x,y) ⇒
    (every_Fn_vs_NONE [y] ⇔ every_Fn_vs_NONE [e]) -/
theorem every_Fn_vs_NONE_collect_args :
    ∀max_app es e x y, collect_args max_app es e = (x,y) →
        (every_Fn_vs_NONE [y] ↔ every_Fn_vs_NONE [e]) := by
  intro m es e
  fun_induction collect_args m es e <;> intros <;>
    simp_all [every_Fn_vs_NONE, IS_NONE]

/- HOL4: ∀max_app es. every_Fn_vs_NONE (intro_multi max_app es) = every_Fn_vs_NONE es -/
theorem every_Fn_vs_NONE_intro_multi :
    ∀max_app es, every_Fn_vs_NONE (intro_multi max_app es) ↔ every_Fn_vs_NONE es := by
  intro m es
  have mapEq {α : Type} (xs : List α) (f g : α → exp)
      (h : ∀ x ∈ xs, every_Fn_vs_NONE [f x] ↔ every_Fn_vs_NONE [g x]) :
      every_Fn_vs_NONE (xs.map f) ↔ every_Fn_vs_NONE (xs.map g) := by
    rw [every_Fn_vs_NONE_EVERY, every_Fn_vs_NONE_EVERY]
    induction xs <;> simp_all [EVERY]
  have mapAttach (xs : List exp)
      (h : ∀ z : {x // x ∈ xs}, every_Fn_vs_NONE [clos_mti.Aux.multi m z.val] ↔ every_Fn_vs_NONE [z.val]) :
      every_Fn_vs_NONE (xs.attach.map fun z => clos_mti.Aux.multi m z.val) ↔ every_Fn_vs_NONE xs := by
    simpa using mapEq xs.attach (fun z => clos_mti.Aux.multi m z.val) (fun z => z.val)
      (fun z _ => h z)
  have one (e : exp) : every_Fn_vs_NONE [clos_mti.Aux.multi m e] ↔ every_Fn_vs_NONE [e] := by
    fun_induction clos_mti.Aux.multi m e <;> simp_all [every_Fn_vs_NONE, mapAttach, IS_NONE]
    case case8 =>
      rename_i t x xs p ihf ihs
      simpa [and_comm] using every_Fn_vs_NONE_collect_apps m xs x p.1 p.2 rfl
    case case10 =>
      rename_i t n x p ih
      exact every_Fn_vs_NONE_collect_args m n x p.1 p.2 rfl
    case case12 =>
      rename_i t fs x ihs ihx
      intro hx
      have hh := mapEq fs.attach
        (fun z => clos_mti.Aux.multi m (collect_args m z.val.1 z.val.2).2)
        (fun z => z.val.2) (by
          intro z hz
          rcases z with ⟨⟨n,e⟩, he⟩
          exact (ihs n e he).trans (every_Fn_vs_NONE_collect_args m n e _ _ rfl))
      have hm : fs.attach.map (fun z => z.val.2) = fs.map Prod.snd := List.attach_map_val
      rw [hm] at hh
      simpa [Function.comp_def, MAP] using hh
  simpa [intro_multi] using mapEq es (clos_mti.Aux.multi m) id (fun x _ => one x)

/- HOL4: ∀do_mti es. clos_mti$compile do_mti max_app es = [] ⇔ es = [] -/
theorem compile_EQ_NIL (max_app : Nat) :
    ∀do_mti es, compile do_mti max_app es = [] ↔ es = [] := by
  intros b es
  by_cases h : b <;> simp [compile, h, intro_multi]

/- HOL4: LENGTH (clos_mti$compile do_mti max_app es) = LENGTH es -/
theorem compile_length (max_app : Nat) (do_mti : Prop) (es : List exp) :
    LENGTH (compile do_mti max_app es) = LENGTH es := by
  by_cases h : do_mti <;> simp [compile, h, intro_multi, LENGTH]

/- HOL4: EVERY P l ∧ l ≠ [] ⇒ P (HD l) -/
theorem EVERY_HD {α : Type} [Nonempty α] (P : α → Prop) (l : List α) :
    EVERY P l ∧ l ≠ [] → P (HD l) := by
  cases l <;> simp [EVERY, HD]
  exact fun hp _ => hp

/- HOL4: ∀max_app es e es' e'.
     collect_apps max_app es e = (es',e') ⇒
     elist_globals es ⊎ set_globals e = elist_globals es' ⊎ set_globals e' -/
theorem collect_apps_preserves_set_globals :
    ∀max_app es e es' e',
        collect_apps max_app es e = (es',e') → BAG_UNION (elist_globals es) (set_globals e) = BAG_UNION (elist_globals es') (set_globals e') := by
  intro m es e
  fun_induction collect_apps m es e
  · rename_i args t x xs hc ih
    intro es' e' he
    have hh := ih _ _ he
    rw [← hh, set_globals, elist_globals_append]
    funext n
    simp [BAG_UNION, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  all_goals intro es' e' he; cases he; rfl

/- HOL4: ∀max_app es e es' e'.
     collect_apps max_app es e = (es',e') ∧ EVERY esgc_free es ∧ esgc_free e ⇒
     EVERY esgc_free es' ∧ esgc_free e' -/
theorem collect_apps_preserves_esgc_free :
    ∀max_app es e es' e',
        collect_apps max_app es e = (es',e') ∧ EVERY esgc_free es ∧ esgc_free e → EVERY esgc_free es' ∧ esgc_free e' := by
  have ev (xs : List exp) : EVERY esgc_free xs ↔ ∀ x ∈ xs, esgc_free x := by
    induction xs <;> simp_all [EVERY]
  intro m es e
  fun_induction collect_apps m es e
  · rename_i args t x xs hc ih
    rintro es' e' ⟨he, ha, hb⟩
    have hb' : esgc_free x ∧ ∀ y ∈ xs, esgc_free y := by simpa [esgc_free] using hb
    apply ih _ _ ⟨he, ?_, hb'.1⟩
    rw [ev] at ha ⊢
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ha _ hy
    · exact hb'.2 _ hy
  all_goals rintro _ _ ⟨he, ha, hb⟩; simp_all

/- HOL4: ∀max_app n e n' e'. collect_args max_app n e = (n',e') ⇒ set_globals e' = set_globals e -/
theorem collect_args_preserves_set_globals :
    ∀max_app n e n' e', collect_args max_app n e = (n',e') → set_globals e' = set_globals e := by
  intro m n e
  fun_induction collect_args m n e <;> intros <;> simp_all [set_globals]

/- HOL4: ∀max_app es. elist_globals (intro_multi max_app es) = elist_globals es -/
theorem intro_multi_preserves_elist_globals :
    ∀max_app es, elist_globals (intro_multi max_app es) = elist_globals es := by
  intro m es
  have mapEq {α : Type} (xs : List α) (f g : α → exp)
      (h : ∀ x ∈ xs, set_globals (f x) = set_globals (g x)) :
      elist_globals (xs.map f) = elist_globals (xs.map g) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, elist_globals]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  have mapAttach (xs : List exp)
      (h : ∀ z : {x // x ∈ xs}, set_globals (clos_mti.Aux.multi m z.val) = set_globals z.val) :
      elist_globals (xs.attach.map fun z => clos_mti.Aux.multi m z.val) = elist_globals xs := by
    simpa using mapEq xs.attach (fun z => clos_mti.Aux.multi m z.val) (fun z => z.val) (by
      intro z hz; exact h z)
  have one (e : exp) : set_globals (clos_mti.Aux.multi m e) = set_globals e := by
    fun_induction clos_mti.Aux.multi m e <;> simp_all [set_globals, mapAttach]
    case case8 =>
      rename_i t x xs p ihf ihs
      have hh := collect_apps_preserves_set_globals m xs x p.1 p.2 rfl
      funext n
      have hn := congrFun hh n
      simp only [BAG_UNION] at hn ⊢
      omega
    case case10 =>
      rename_i t n x p ih
      exact collect_args_preserves_set_globals m n x p.1 p.2 rfl
    case case12 =>
      rename_i t fs x ihs ihx
      apply congrArg (BAG_UNION (set_globals x))
      have hh := mapEq fs.attach
        (fun z => clos_mti.Aux.multi m (collect_args m z.val.1 z.val.2).2)
        (fun z => z.val.2) (by
          intro z hz
          rcases z with ⟨⟨n,e⟩, he⟩
          dsimp only
          rw [ihs n e he]
          exact collect_args_preserves_set_globals m n e _ _ rfl)
      have hm : fs.attach.map (fun z => z.val.2) = fs.map Prod.snd := by
        exact List.attach_map_val
      rw [hm] at hh
      exact hh
  induction es with
  | nil => rfl
  | cons e es ih => simpa [intro_multi, elist_globals, one] using congrArg (BAG_UNION (set_globals e)) ih

/- HOL4: ∀max_app es. EVERY esgc_free es ⇒ EVERY esgc_free (intro_multi max_app es) -/
theorem intro_multi_preserves_esgc_free :
    ∀max_app es, EVERY esgc_free es → EVERY esgc_free (intro_multi max_app es) := by
  intro m xs
  have ev (es : List exp) : EVERY esgc_free es ↔ ∀ x ∈ es, esgc_free x := by
    induction es <;> simp_all [EVERY]
  have hg (e : exp) : set_globals (clos_mti.Aux.multi m e) = set_globals e := by
    have hh := intro_multi_preserves_elist_globals m [e]
    simpa [intro_multi, elist_globals, BAG_UNION, EMPTY_BAG] using hh
  have one (e : exp) : esgc_free e → esgc_free (clos_mti.Aux.multi m e) := by
    fun_induction clos_mti.Aux.multi m e <;> intro h <;> simp_all [esgc_free, hg]
    case case8 =>
      rename_i t x es p ihf ihs
      have hc := collect_apps_preserves_esgc_free m es x p.1 p.2 ⟨rfl, (ev _).mpr h.2, h.1⟩
      exact ⟨ihf hc.2, fun a ha => ihs a ha ((ev _).mp hc.1 a ha)⟩
    case case10 =>
      rename_i t n x p ih
      rw [collect_args_preserves_set_globals m n x p.1 p.2 rfl]
      exact h
    case case12 =>
      rename_i t fs x ihs ihx
      have hh := hg (.Letrec t none none fs x)
      rw [clos_mti.Aux.multi, set_globals, set_globals, hg] at hh
      funext n
      have hn := congrFun hh n
      have hz := congrFun h.1 n
      simp only [BAG_UNION, EMPTY_BAG, MAP, List.map_map] at *
      omega
  induction xs with
  | nil => simp [intro_multi, EVERY]
  | cons x xs ih =>
    rintro ⟨hx, hs⟩
    exact ⟨one x hx, ih hs⟩

/- HOL4: ∀do_mti es. elist_globals (clos_mti$compile do_mti max_app es) = elist_globals es -/
theorem compile_preserves_elist_globals (max_app : Nat) :
    ∀do_mti es, elist_globals (compile do_mti max_app es) = elist_globals es := by
  intro b es
  by_cases h : b <;> simp [compile, h, intro_multi_preserves_elist_globals]

/- HOL4: ∀do_mti es. EVERY esgc_free es ⇒
               EVERY esgc_free (clos_mti$compile do_mti max_app es) -/
theorem compile_preserves_esgc_free (max_app : Nat) :
    ∀do_mti es, EVERY esgc_free es → EVERY esgc_free (compile do_mti max_app es) := by
  intro b es h
  by_cases hb : b
  · simpa [compile, hb] using intro_multi_preserves_esgc_free max_app es h
  · simpa [compile, hb] using h

/- HOL4: !m xs. EVERY P (intro_multi m xs) = EVERY (\x. P (HD (intro_multi m [x]))) xs -/
theorem EVERY_intro_multi (P : exp → Prop) :
    ∀m xs, EVERY P (intro_multi m xs) ↔ EVERY (fun x => P (HD (intro_multi m [x]))) xs := by
  intro m xs
  induction xs <;> simp_all [intro_multi, EVERY, HD]

/- HOL4: !m xs. m ≠ 0 /\ EVERY no_mti xs ==>
   EVERY (obeys_max_app m) (intro_multi m xs) -/
theorem intro_multi_obeys_max_app :
    ∀m xs, m ≠ 0 ∧ EVERY no_mti xs → EVERY (obeys_max_app m) (intro_multi m xs) := by
  intro m xs ⟨hm, hx⟩
  have ev (es : List exp) : EVERY no_mti es ↔ ∀ x ∈ es, no_mti x := by
    induction es <;> simp_all [EVERY]
  have ca (n : Nat) (e : exp) : no_mti e → no_mti (collect_args m n e).2 := by
    fun_induction collect_args m n e <;> intro h <;> simp_all [no_mti]
  have cp (es : List exp) (e : exp) :
      es.length ≤ m → (∀ x ∈ es, no_mti x) → no_mti e →
      (collect_apps m es e).1.length ≤ m ∧
      (∀ x ∈ (collect_apps m es e).1, no_mti x) ∧ no_mti (collect_apps m es e).2 := by
    fun_induction collect_apps m es e
    · rename_i args t x ys hc ih
      intro hl ha he
      rw [no_mti] at he
      apply ih (by simpa using hc)
      · intro a ha'
        rcases List.mem_append.mp ha' with hh | hh
        · exact ha _ hh
        · exact he.2.2.1 _ hh
      · exact he.2.2.2
    all_goals intros; simp_all
  have one (e : exp) : no_mti e → obeys_max_app m (clos_mti.Aux.multi m e) := by
    fun_induction clos_mti.Aux.multi m e <;> intro h <;>
      simp_all [no_mti, obeys_max_app, LENGTH]
    case case8 =>
      rename_i t x es p ihf ihs
      have hh := cp es x (by omega) h.2.1 h.2.2
      exact ⟨hh.1, ihf hh.2.2, fun a ha => ihs a ha (hh.2.1 a ha)⟩
    case case10 =>
      rename_i t n x p ih
      exact ih (ca n x h.2)
    case case12 =>
      rename_i t fs x ihs ihx
      intro a b n e he ha hb
      rw [← hb]
      exact ihs n e he (ca n e (h.2 n e he).2)
  rw [ev] at hx
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨one x (hx x (by simp)), ih (fun y hy => hx y (by simp [hy]))⟩

/- HOL4: !m es e es' e'.
      collect_apps m es e = (es',e') /\ EVERY no_Labels es /\ no_Labels e ==>
      EVERY no_Labels es' /\ no_Labels e' -/
theorem collect_apps_no_Labels :
    ∀m es e es' e', collect_apps m es e = (es',e') ∧ EVERY no_Labels es ∧ no_Labels e → EVERY no_Labels es' ∧ no_Labels e' := by
  have ev (xs : List exp) : EVERY no_Labels xs ↔ ∀ x ∈ xs, no_Labels x := by
    induction xs <;> simp_all [EVERY]
  intro m es e
  fun_induction collect_apps m es e
  · rename_i args t x xs hc ih
    rintro es' e' ⟨he, ha, hb⟩
    have hb' : no_Labels x ∧ ∀ y ∈ xs, no_Labels y := by simpa [no_Labels] using hb
    apply ih _ _ ⟨he, ?_, hb'.1⟩
    rw [ev] at ha ⊢
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ha _ hy
    · exact hb'.2 _ hy
  all_goals rintro _ _ ⟨he, ha, hb⟩; simp_all

/- HOL4: !m na e es' e'.
      collect_args m na e = (es',e') /\ no_Labels e ==> no_Labels e' -/
theorem collect_args_no_Labels :
    ∀m na e es' e', collect_args m na e = (es',e') ∧ no_Labels e → no_Labels e' := by
  intro m na e
  fun_induction collect_args m na e <;> rintro _ _ ⟨he, hn⟩ <;> simp_all [no_Labels]

/- HOL4: !m xs. EVERY no_Labels xs ==> EVERY no_Labels (intro_multi m xs) -/
theorem intro_multi_no_Labels :
    ∀m xs, EVERY no_Labels xs → EVERY no_Labels (intro_multi m xs) := by
  intro m xs
  have ev (es : List exp) : EVERY no_Labels es ↔ ∀ x ∈ es, no_Labels x := by
    induction es <;> simp_all [EVERY]
  have one (e : exp) : no_Labels e → no_Labels (clos_mti.Aux.multi m e) := by
    fun_induction clos_mti.Aux.multi m e <;> intro h <;> simp_all [no_Labels]
    case case8 =>
      rename_i t x es p ihf ihs
      have hc := collect_apps_no_Labels m es x p.1 p.2 ⟨rfl, (ev _).mpr h.2, h.1⟩
      exact ⟨ihf hc.2, fun a ha => ihs a ha ((ev _).mp hc.1 a ha)⟩
    case case10 =>
      rename_i t n x p ih
      exact ih (collect_args_no_Labels m n x p.1 p.2 ⟨rfl, h⟩)
    case case12 =>
      rename_i t fs x ihs ihx
      intro a b n e he _ hb
      rw [← hb]
      exact ihs n e he (collect_args_no_Labels m n e _ _ ⟨rfl, h.1 n e he⟩)
    case case13 => exact h.1
  induction xs with
  | nil => simp [intro_multi, EVERY]
  | cons x xs ih =>
    rintro ⟨hx, hs⟩
    exact ⟨one x hx, ih hs⟩

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc (clos_mti$compile_inc max_app) cc) pe xs <> Fail ==>
   (∀n. SND (SND (co n)) = [] ∧ EVERY no_mti (FST (SND (co n)))) ∧
   1 <= max_app /\ EVERY no_mti xs ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (pure_co (compile_inc max_app) ∘ co) cc pe
     (intro_multi max_app xs) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc (clos_mti$compile_inc max_app) cc) pe xs -/
theorem semantics_intro_multi {κ φ : Type} (io : ffi.ffi_state φ) (max_app : Nat)
    (co : clos_co κ) (cc : clos_cc κ)
    (pe : Nat → Nat → Prop) (xs : List exp) :
    semantics io max_app FEMPTY co (pure_cc (compile_inc max_app : clos_prog → clos_prog) cc) pe xs ≠ ffi.Fail →
      (∀n, Prod.snd (Prod.snd (co n)) = [] ∧ EVERY no_mti (Prod.fst (Prod.snd (co n)))) ∧ 1 ≤ max_app ∧ EVERY no_mti xs →
      semantics io max_app FEMPTY (pure_co (compile_inc max_app : clos_prog → clos_prog) ∘ co) cc pe (intro_multi max_app xs) =
      semantics io max_app FEMPTY co (pure_cc (compile_inc max_app : clos_prog → clos_prog) cc) pe xs := by
  rintro hn ⟨ho,hm,hx⟩
  have hi (k : Nat) : state_rel
      (initial_state io max_app FEMPTY co (pure_cc (compile_inc max_app) cc) pe k)
      (initial_state io max_app FEMPTY (pure_co (compile_inc max_app) ∘ co) cc pe k) := by
    refine ⟨ho,rfl,rfl,rfl,hm,rfl,rfl,?_,?_,rfl,rfl,rfl⟩
    · simp [initial_state,LIST_REL]
    · simp [initial_state,FMAP_REL,FEMPTY,FDOM,FLOOKUP]
  apply closProps.IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) ⟨?_,hn⟩ trivial
  rintro k res s ⟨he,_,_⟩
  obtain ⟨res',t,ht,hr,hs⟩ := intro_multi_correct xs [] _ res s [] () _ ⟨he,hx,by simp [LIST_REL],hi k⟩
  refine ⟨0,res',t,by simpa [initial_state] using ht,?_,hs.2.2.2.2.2.2.1.symm⟩
  cases res with
  | Rval vs => cases res' <;> simp_all [semanticPrimitivesProps.result_rel]
  | Rerr err =>
    cases res' with
    | Rval vs => simp [semanticPrimitivesProps.result_rel] at hr
    | Rerr err' =>
      cases err <;> cases err' <;> simp_all [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]

/- HOL4: semantics ffi max_app FEMPTY co cc1 pe xs ≠ Fail ∧
   cc1 = (if do_mti then pure_cc (clos_mti$compile_inc max_app) else I) cc ∧
   co1 = (if do_mti then pure_co (clos_mti$compile_inc max_app) else I) o co ∧
   (do_mti ⇒ (∀n. SND (SND (co n)) = [] ∧ EVERY no_mti (FST (SND (co n)))) ∧
        1 ≤ max_app ∧ EVERY no_mti xs) ⇒
   semantics ffi max_app FEMPTY co1 cc pe (compile do_mti max_app xs) =
   semantics ffi max_app FEMPTY co cc1 pe xs -/
theorem semantics_compile {κ φ : Type} (io : ffi.ffi_state φ) (max_app : Nat)
    (co : clos_co κ) (cc : clos_cc κ)
    (pe : Nat → Nat → Prop) (xs : List exp) (do_mti : Prop) (cc1 : clos_cc κ) (co1 : clos_co κ) :
    semantics io max_app FEMPTY co cc1 pe xs ≠ ffi.Fail ∧ cc1 = (if do_mti then pure_cc (compile_inc max_app : clos_prog → clos_prog) else I) cc ∧
      co1 = (if do_mti then pure_co (compile_inc max_app : clos_prog → clos_prog) else I) ∘ co ∧
      (do_mti → (∀n, Prod.snd (Prod.snd (co n)) = [] ∧ EVERY no_mti (Prod.fst (Prod.snd (co n)))) ∧ 1 ≤ max_app ∧ EVERY no_mti xs) →
      semantics io max_app FEMPTY co1 cc pe (compile do_mti max_app xs) = semantics io max_app FEMPTY co cc1 pe xs := by
  rintro ⟨hn, hc, ho, h⟩
  by_cases hb : do_mti
  · simp only [if_pos hb] at hc ho
    subst cc1
    subst co1
    simpa [compile, hb] using semantics_intro_multi io max_app co cc pe xs hn (h hb)
  · simp only [if_neg hb, I] at hc ho
    subst cc1
    subst co1
    simp [compile, hb, Function.comp_def, HOL.I]

end clos_mtiProof
