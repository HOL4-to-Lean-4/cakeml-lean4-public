import CakeML.Candle.Prover.Compute.ComputeExec
import CakeML.Candle.Prover.Compute.ComputeEvalProof

noncomputable section
open Classical
namespace Aux.M15PartB
open HOL

theorem lookup_filter_ne {α β : Type} (xs : List (α × β)) (s x : α) :
    ALOOKUP (FILTER (fun p => p.1 ≠ s) xs) x =
      if x = s then none else ALOOKUP xs x := by
  induction xs with
  | nil => simp [FILTER,ALOOKUP]
  | cons p xs ih =>
    rcases p with ⟨n,v⟩
    by_cases hn : n = s <;> by_cases hx : x = s <;>
      by_cases hnx : n = x <;> simp_all [FILTER,ALOOKUP]

theorem lookup_append {α β : Type} (xs ys : List (α × β)) (x : α) :
    ALOOKUP (xs ++ ys) x = (ALOOKUP xs x).or (ALOOKUP ys x) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨n,v⟩
    by_cases h : n = x <;> simp [ALOOKUP,h,ih]

theorem filter_append {α : Type} (p : α → Prop) (xs ys : List α) :
    FILTER p (xs ++ ys) = FILTER p xs ++ FILTER p ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [FILTER,h,ih]

theorem every_filter {α : Type} (p q : α → Prop) (xs : List α)
    (h : EVERY p xs) : EVERY p (FILTER q xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    by_cases hq : q x <;> simp_all [EVERY,FILTER]

theorem lookup_every {α β : Type} (p : β → Prop) (xs : List (α × β))
    (h : EVERY (fun x => p x.2) xs) (n : α) (v : β)
    (he : ALOOKUP xs n = some v) : p v := by
  induction xs with
  | nil => cases he
  | cons a xs ih =>
    rcases a with ⟨k,w⟩
    by_cases hk : k = n
    · simp [ALOOKUP,hk] at he; subst v; exact h.1
    · simp [ALOOKUP,hk] at he; exact ih h.2 he

theorem lookup_none {α β : Type} (xs : List (α × β)) (n : α)
    (h : n ∉ xs.map Prod.fst) : ALOOKUP xs n = none := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [ALOOKUP,Ne.symm h.1,ih h.2]

theorem lookup_reverse {α β : Type} (xs : List (α × β))
    (h : ALL_DISTINCT (xs.map Prod.fst)) :
    ALOOKUP xs.reverse = ALOOKUP xs := by
  funext n
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k,v⟩
    have hd : ¬ k ∈ xs.map Prod.fst ∧ ALL_DISTINCT (xs.map Prod.fst) := h
    simp only [List.reverse_cons,lookup_append,ih hd.2]
    by_cases hk : k = n
    · subst n
      rw [lookup_none xs k hd.1]
      simp [ALOOKUP]
    · simp [ALOOKUP,hk]

theorem every_imp {α : Type} (p q : α → Prop) (xs : List α)
    (hpq : ∀ x, p x → q x) (h : EVERY p xs) : EVERY q xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨hpq x h.1,ih h.2⟩

theorem findi_split {α : Type} (x : α) (xs : List α) (hx : x ∈ xs) :
    ∃ pre post, xs = pre ++ x::post ∧ x ∉ pre ∧ findi x xs = pre.length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    by_cases ha : x = a
    · subst a
      exact ⟨[],xs,rfl,List.not_mem_nil,by simp [findi]⟩
    · obtain ⟨pre,post,hxs,hpre,hn⟩ := ih ((List.mem_cons.mp hx).resolve_left ha)
      refine ⟨a::pre,post,by simp [hxs],by simp [ha,hpre],?_⟩
      simp [findi,ha,hn,Nat.add_comm]

theorem findi_pair {α β : Type} [Nonempty α] [Nonempty β]
    (xs : List (α × β)) (x : α) (v : β)
    (hd : ALL_DISTINCT (xs.map Prod.fst)) (hm : (x,v) ∈ xs) :
    findi x (xs.map Prod.fst) < xs.length ∧
    EL (findi x (xs.map Prod.fst)) xs = (x,v) ∧
    ∀ k, k < findi x (xs.map Prod.fst) → (EL k xs).1 ≠ x := by
  induction xs with
  | nil => cases hm
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    have hd' : a ∉ xs.map Prod.fst ∧ ALL_DISTINCT (xs.map Prod.fst) := hd
    rcases List.mem_cons.mp hm with hp | hmem
    · cases hp
      simp [findi,EL,HD]
    · have ha : x ≠ a := by
        intro h
        subst a
        exact hd'.1 (List.mem_map.mpr ⟨(x,v),hmem,rfl⟩)
      obtain ⟨hn,he,hprev⟩ := ih hd'.2 hmem
      simp only [List.map_cons,findi,if_neg ha,List.length_cons]
      refine ⟨by omega,?_,?_⟩
      · rw [Nat.add_comm 1]
        exact he
      · intro k hk
        cases k with
        | zero => exact Ne.symm ha
        | succ k => exact hprev k (by omega)

theorem map_el_bounded {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β) (xs : List α) (n : Nat) (hn : n < xs.length) :
    EL n (xs.map f) = f (EL n xs) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (by simpa using hn)

theorem el_mem_bounded {α : Type} [Nonempty α] (xs : List α) (n : Nat)
    (hn : n < xs.length) : EL n xs ∈ xs := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem x (ih n (by simpa using hn))

end Aux.M15PartB
namespace compute_execProof
open HOL mlstring ml_monadBase compute_exec compute_syntaxProof
open compute_syntax (compute_exp)
open compute_eval (Equations)

/- HOL4: Definition from_cv_def[simp]:
  from_cv ((Num n):cv) = (Num n : compute_exp) ∧
  from_cv (Pair x y) = Pair (from_cv x) (from_cv y) -/
def from_cv : cv → compute_exp
  | .Num n => .Num n
  | .Pair x y => .Pair (from_cv x) (from_cv y)

/- HOL4: Definition from_res_def[simp]:
  from_res f (M_success v) = M_success (f v) ∧
  from_res f (M_failure e) = M_failure e -/
def from_res (f : α → β) : exc α ε → exc β ε
  | .M_success x => .M_success (f x)
  | .M_failure e => .M_failure e

/- HOL4: Inductive code_rel:
  (∀eqs v1 n v2.
     ~MEM n v1 ⇒
     code_rel eqs (v1 ++ [n] ++ v2) ((Var n):compute_exp) ((Var (LENGTH v1)):ce)) ∧
  (∀eqs vars n.
     code_rel eqs vars (Num n) (Const n)) ∧
  (∀eqs vars x y x1 y1.
     code_rel eqs vars x x1 ∧
     code_rel eqs vars y y1 ⇒
     code_rel eqs vars (Pair x y) (Binop Pair x1 y1)) ∧
  (∀eqs vars x y z x1 y1 z1.
     code_rel eqs vars x x1 ∧
     code_rel eqs vars y y1 ∧
     code_rel eqs vars z z1 ⇒
     code_rel eqs vars (If x y z) (If x1 y1 z1)) ∧
  (∀eqs vars s x y x1 y1.
     code_rel eqs vars x x1 ∧
     code_rel eqs (s::vars) y y1 ⇒
     code_rel eqs vars (Let s x y) (Let x1 y1)) ∧
  (∀eqs vars xs xs1 f l body n.
     LIST_REL (code_rel eqs vars) xs xs1 ∧
     n < LENGTH eqs ∧ EL n eqs = (f,l,body) ∧
     LENGTH l = LENGTH xs ∧
     (∀k. k < n ⇒ FST (EL k eqs) ≠ f) ⇒
     code_rel eqs vars (App f xs) (App n xs1)) ∧
  (∀eqs vars x x1 m.
     code_rel eqs vars x x1 ⇒
     code_rel eqs vars (Uop m x) (Monop (monop m) x1)) ∧
  (∀eqs vars x y x1 y1 b.
     code_rel eqs vars x x1 ∧
     code_rel eqs vars y y1 ⇒
     code_rel eqs vars (Binop b x y) (Binop (binop b) x1 y1)) -/
inductive code_rel {α β : Type} [Nonempty β] (eqs : List (mlstring × List α × β)) :
    List mlstring → compute_exp → ce → Prop
  | var {v1 v2 : List mlstring} {n} : n ∉ v1 →
      code_rel eqs (v1 ++ [n] ++ v2) (.Var n) (.Var v1.length)
  | num {vs n} : code_rel eqs vs (.Num n) (.Const n)
  | pair {vs x y a b} : code_rel eqs vs x a → code_rel eqs vs y b →
      code_rel eqs vs (.Pair x y) (.Binop cv.Pair a b)
  | ite {vs x y z a b c} : code_rel eqs vs x a → code_rel eqs vs y b → code_rel eqs vs z c →
      code_rel eqs vs (.If x y z) (.If a b c)
  | letE {vs s x y a b} : code_rel eqs vs x a → code_rel eqs (s::vs) y b →
      code_rel eqs vs (.Let s x y) (.Let a b)
  | app {vs} {xs : List compute_exp} {ys : List ce} {f l body n} :
      xs.length = ys.length → (∀ j, j < xs.length → code_rel eqs vs (EL j xs) (EL j ys)) →
      n < eqs.length → EL n eqs = (f,l,body) → l.length = xs.length →
      (∀ k, k < n → (EL k eqs).1 ≠ f) → code_rel eqs vs (.App f xs) (.App n ys)
  | un {vs x a m} : code_rel eqs vs x a → code_rel eqs vs (.Uop m x) (.Monop (monop m) a)
  | bin {vs x y a b op} : code_rel eqs vs x a → code_rel eqs vs y b →
      code_rel eqs vs (.Binop op x y) (.Binop (binop op) a b)

/- HOL4: Definition eqs_ok_def:
  eqs_ok eqs ⇔
    EVERY (λ(n,args,body).
             cexp_vars body ⊆ set args ∧ ALL_DISTINCT args ∧
             code_rel eqs (REVERSE args) body (compile_to_ce eqs (n,args,body))) eqs -/
def eqs_ok (eqs : Equations) :=
  EVERY (fun (n,args,body) =>
    SUBSET (cexp_vars body) (LIST_TO_SET args) ∧ ALL_DISTINCT args ∧
    code_rel eqs args.reverse body (compile_to_ce eqs (n,args,body))) eqs

open compute_eval (option compute_eval compute_eval_list do_uop do_binop subst)
open compute_evalProof (cexp_consts_ok)

/- HOL4: ∀eqs n f l body s.
    n < LENGTH eqs ∧
    EL n eqs = (f,l,body) ∧
    (∀k. k < n ⇒ FST (EL k eqs) ≠ f) ⇒
    option (ALOOKUP eqs) f s = (M_success (l,body),s) -/
theorem option_ALOOKUP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] :
    ∀ (eqs : List (α × β × γ)) n f l body s,
      n < LENGTH eqs ∧
      EL n eqs = (f, l, body) ∧
      (∀ k, k < n → Prod.fst (EL k eqs) ≠ f) →
      option (ALOOKUP eqs) f s = (M_success (l, body), s) := by
  intro eqs
  induction eqs with
  | nil => intro n f l body s h; simp [LENGTH] at h
  | cons p ps ih =>
    rintro n f l body s ⟨hn,he,hfirst⟩
    rcases p with ⟨g,a,b⟩
    cases n with
    | zero =>
      simp only [EL,HD] at he
      cases he
      simp [option,ALOOKUP,compute_eval.instMonadM,st_ex_return]
    | succ n =>
      have hgf : g ≠ f := hfirst 0 (by omega)
      have hr := ih n f l body s ⟨by simpa [LENGTH] using hn, he,
        fun k hk => hfirst (k+1) (by omega)⟩
      simpa [option,ALOOKUP,hgf] using hr

/- HOL4: ∀xs n. n < LENGTH xs ⇒ env_lookup n xs = EL n xs -/
theorem LESS_LENGTH_env_lookup :
    ∀ xs n, n < LENGTH xs → env_lookup n xs = EL n xs := by
  intro xs
  induction xs with
  | nil => simp [LENGTH]
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => simpa [env_lookup,EL,TL] using ih n (by simpa [LENGTH] using h)

/- HOL4: ∀x s ck eqs. compute_eval ck eqs (from_cv x) s = (M_success (from_cv x),s) -/
theorem compute_eval_from_cv :
    ∀ x s ck eqs, compute_eval ck eqs (from_cv x) s = (M_success (from_cv x), s) := by
  intro x
  induction x with
  | Num n => intros; simp [from_cv,compute_eval,compute_eval.instMonadM,st_ex_return]
  | Pair a b iha ihb =>
    intros
    simp [from_cv,compute_eval,compute_eval.instMonadM,st_ex_bind,st_ex_return,iha,ihb]

/- HOL4: ∀cvs xs ck ceqs s s'.
    compute_eval_list ck ceqs cvs s = (M_success xs,s') ⇒ LENGTH xs = LENGTH cvs -/
theorem compile_eval_list_length :
    ∀ cvs xs ck ceqs s s',
      compute_eval_list ck ceqs cvs s = (M_success xs, s') → LENGTH xs = LENGTH cvs := by
  intro cvs
  induction cvs with
  | nil =>
    intro xs ck ceqs s s' h
    simp only [compute_eval_list,compute_eval.instMonadM,st_ex_return] at h
    cases h; rfl
  | cons e es ih =>
    intro xs ck ceqs s s' h
    simp only [compute_eval_list,compute_eval.instMonadM,st_ex_bind] at h
    cases he : compute_eval ck ceqs e s with
    | mk r t =>
      cases r <;> simp only [he] at h
      case M_failure err => cases h
      case M_success y =>
        cases ht : compute_eval_list ck ceqs es t with
        | mk r u =>
          cases r <;> simp only [ht,st_ex_return] at h
          case M_failure err => cases h
          case M_success ys => cases h; simp [LENGTH,ih _ _ _ _ _ ht]

/- HOL4: ∀y. cexp_value (from_cv y) -/
theorem cexp_value_from_cv :
    ∀ y, compute_syntax.cexp_value (from_cv y) := by
  intro y
  induction y <;> simp_all [from_cv,compute_syntax.cexp_value]

/- HOL4: (∀n. cexp_vars (Num n) = ∅) ∧ (∀s. cexp_vars (Var s) = {s}) ∧
  (∀p q. cexp_vars (Pair p q) = cexp_vars p ∪ cexp_vars q) ∧ (∀uop p. cexp_vars (Uop uop p) = cexp_vars p) ∧
  (∀bop p q. cexp_vars (Binop bop p q) = cexp_vars p ∪ cexp_vars q) ∧
  (∀p q r. cexp_vars (If p q r) = cexp_vars p ∪ cexp_vars q ∪ cexp_vars r) ∧
  (∀s p q. cexp_vars (Let s p q) = cexp_vars p ∪ (cexp_vars q DIFF {s})) ∧
  ∀s cs. cexp_vars (App s cs) = BIGUNION (set (MAP cexp_vars cs)) -/
theorem cexp_vars_def :
    (∀ n, cexp_vars (.Num n) = EMPTY) ∧
    (∀ s, cexp_vars (.Var s) = INSERT s EMPTY) ∧
    (∀ p q, cexp_vars (.Pair p q) = UNION (cexp_vars p) (cexp_vars q)) ∧
    (∀ uop p, cexp_vars (.Uop uop p) = cexp_vars p) ∧
    (∀ bop p q, cexp_vars (.Binop bop p q) = UNION (cexp_vars p) (cexp_vars q)) ∧
    (∀ p q r, cexp_vars (.If p q r) = UNION (UNION (cexp_vars p) (cexp_vars q)) (cexp_vars r)) ∧
    (∀ s p q, cexp_vars (.Let s p q) = UNION (cexp_vars p) (DIFF (cexp_vars q) (INSERT s EMPTY))) ∧
    ∀ s cs, cexp_vars (.App s cs) = BIGUNION (LIST_TO_SET (MAP cexp_vars cs)) := by
  have he : (fun _ : mlstring => False) = (EMPTY : set mlstring) := rfl
  have hs : ∀ s : mlstring, (fun x => x = s) = INSERT s EMPTY := by
    intro s; funext x; exact propext (by simp [HOL.INSERT,HOL.EMPTY,HOL.IN])
  simp only [cexp_vars,he,hs]
  simp

/- HOL4: do_uop uop (from_cv a) s = (M_success (from_cv (monop uop a)),s) -/
theorem do_uop_from_cv {σ ε : Type} (uop : compute_syntax.uop) (a : cv) (s : σ) :
    (do_uop uop (from_cv a) : M σ compute_exp ε) s = (M_success (from_cv (monop uop a)), s) := by
  cases uop <;> cases a <;>
    rfl

/- HOL4: ∀x y. from_cv x = from_cv y ⇔ x = y -/
theorem from_cv_11 :
    ∀ x y, from_cv x = from_cv y ↔ x = y := by
  intro x
  induction x with
  | Num n => intro y; cases y <;> simp [from_cv]
  | Pair a b iha ihb => intro y; cases y <;> simp [from_cv,iha,ihb]

/- HOL4: do_binop bop (from_cv a) (from_cv b) s = (M_success (from_cv (binop bop a b)),s) -/
theorem do_binop_from_cv {σ ε : Type} (bop : compute_syntax.binop) (a b : cv) (s : σ) :
    (do_binop bop (from_cv a) (from_cv b) : M σ compute_exp ε) s = (M_success (from_cv (binop bop a b)), s) := by
  cases bop <;> cases a <;> cases b <;>
    simp [do_binop,compute_eval.do_arith,compute_eval.do_reln,compute_eval.do_eq,
      binop,binop_add,binop_sub,binop_mul,binop_div,binop_mod,binop_eq,binop_less,
      to_num,from_cv,from_cv_11,st_ex_return,cv_T,cv_F,
      compute_syntax.SAFEDIV,compute_syntax.SAFEMOD]
  all_goals split <;> rfl

/- HOL4: ∀v1 env s v2.
    MAP FST env = v1 ++ [s] ++ v2 ∧ ¬MEM s v1 ⇒
    ∃z.
      ALOOKUP (MAP (λ(x,y). (x,from_cv y)) env) s = SOME (from_cv z) ∧
      env_lookup (LENGTH v1) (MAP SND env) = z -/
theorem env_lookup_lemma {α : Type} :
    ∀ (v1 : List α) env s v2,
      MAP Prod.fst env = v1 ++ [s] ++ v2 ∧ ¬MEM s v1 →
      ∃ z,
        ALOOKUP (MAP (fun (x, y) => (x, from_cv y)) env) s = some (from_cv z) ∧
        env_lookup (LENGTH v1) (MAP Prod.snd env) = z := by
  intro v1
  induction v1 with
  | nil =>
    intro env s v2 h
    cases env with
    | nil => simp [MAP] at h
    | cons p ps =>
      rcases p with ⟨n,v⟩
      have hn : n = s := (List.cons.inj h.1).1
      subst n
      exact ⟨v, by simp [MAP,ALOOKUP], rfl⟩
  | cons n ns ih =>
    rintro env s v2 ⟨he,hn⟩
    cases env with
    | nil => simp [MAP] at he
    | cons p ps =>
      rcases p with ⟨m,v⟩
      obtain ⟨rfl,ht⟩ := List.cons.inj he
      have hns : m ≠ s := by intro h; subst m; exact hn List.mem_cons_self
      obtain ⟨z,hz,hl⟩ := ih ps s v2 ⟨ht,fun h => hn (List.mem_cons_of_mem _ h)⟩
      refine ⟨z,?_,?_⟩
      · simpa [MAP,ALOOKUP,hns] using hz
      · simpa [LENGTH,MAP,env_lookup] using hl

/- HOL4: ∀v xs. subst xs (from_cv v) = from_cv v -/
theorem subst_from_cv :
    ∀ v xs, subst xs (from_cv v) = from_cv v := by
  intro v
  induction v <;> intros <;> simp_all [from_cv,subst]

/- HOL4: ∀e xs ys.
    EVERY (λx. ∃v. SND x = from_cv v) ys ⇒
    subst xs (subst ys e) = subst (ys ++ xs) e -/
theorem subst_subst :
    ∀ e xs ys,
      EVERY (fun x => ∃ v, Prod.snd x = from_cv v) ys →
      subst xs (subst ys e) = subst (ys ++ xs) e := by
  intro e xs ys h
  fun_induction subst ys e generalizing xs <;> simp only [subst]
  case case1 env n =>
    rw [Aux.M15PartB.lookup_append]
    cases he : ALOOKUP env n with
    | none => simp [subst]
    | some v =>
      obtain ⟨w,rfl⟩ := Aux.M15PartB.lookup_every (fun t => ∃ v, t = from_cv v) _ h n v he
      exact subst_from_cv _ _
  case case3 => congr 1 <;> solve | apply_assumption <;> assumption
  case case4 => congr 1; apply_assumption; assumption
  case case5 => congr 1 <;> solve | apply_assumption <;> assumption
  case case6 env f cs ih =>
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro x hx
    exact ih x hx xs h
  case case7 => congr 1 <;> solve | apply_assumption <;> assumption
  case case8 env s x y ih1 ih2 =>
    congr 1
    · exact ih1 xs h
    · rw [Aux.M15PartB.filter_append]
      exact ih2 _ (Aux.M15PartB.every_filter _ _ _ h)

/- HOL4: ∀e xs ys.
    ALOOKUP xs = ALOOKUP ys ⇒
    subst xs e = subst ys e -/
theorem alookup_subst :
    ∀ e xs ys,
      ALOOKUP xs = ALOOKUP ys →
      subst xs e = subst ys e := by
  intro e xs ys h
  fun_induction subst xs e generalizing ys <;> simp only [subst]
  case case1 => rw [h]
  case case3 => congr 1 <;> apply_assumption <;> assumption
  case case4 => congr 1; apply_assumption; assumption
  case case5 => congr 1 <;> apply_assumption <;> assumption
  case case6 env f cs ih =>
    congr 1
    apply List.map_congr_left
    intro x hx
    exact ih x hx _ h
  case case7 => congr 1 <;> apply_assumption <;> assumption
  case case8 env s x y ih1 ih2 =>
    congr 1
    · exact ih1 _ h
    · apply ih2
      funext n
      simp only [Aux.M15PartB.lookup_filter_ne,h]

/- HOL4: subst [(s,from_cv a)]
    (subst
       (FILTER (λ(n,x). n ≠ s) (MAP (λ(x,y). (x,from_cv y)) env)) e2) =
  subst (MAP (λ(x,y). (x,from_cv y)) ((s,a)::env)) e2 -/
theorem subst_cons_lemma (s : mlstring) (a : cv) (env : List (mlstring × cv)) (e2 : compute_exp) :
    subst [(s, from_cv a)]
      (subst
         (FILTER (fun (n, x) => n ≠ s) (MAP (fun (x, y) => (x, from_cv y)) env)) e2) =
    subst (MAP (fun (x, y) => (x, from_cv y)) ((s, a) :: env)) e2 := by
  have hv : EVERY (fun x => ∃ v, x.2 = from_cv v)
      (MAP (fun (x,y) => (x,from_cv y)) env) := by
    induction env with
    | nil => trivial
    | cons p ps ih => exact ⟨⟨p.2,rfl⟩,ih⟩
  rw [subst_subst _ _ _ (Aux.M15PartB.every_filter _ _ _ hv)]
  apply alookup_subst
  funext n
  rw [Aux.M15PartB.lookup_append,Aux.M15PartB.lookup_filter_ne]
  by_cases hn : n = s
  · subst n; simp [MAP,ALOOKUP]
  · simp [MAP,ALOOKUP,hn,Ne.symm hn]

/- HOL4: ∀s xs ys.
    ALL_DISTINCT (MAP FST xs) ∧ xs = REVERSE ys ⇒
    subst xs s = subst ys s -/
theorem subst_eq_subst_lemma :
    ∀ s xs ys,
      ALL_DISTINCT (MAP Prod.fst xs) ∧ xs = REVERSE ys →
      subst xs s = subst ys s := by
  rintro s xs ys ⟨hd,he⟩
  have hr : ys = xs.reverse := by simpa [he,REVERSE]
  subst ys
  apply alookup_subst
  exact (Aux.M15PartB.lookup_reverse xs hd).symm

/- HOL4: (∀ck eqs e res env e1 s s1.
    compute_eval ck eqs (subst (MAP (λ(x,y). (x, from_cv y)) env) e) s = (res,s1) ∧
    cexp_vars e SUBSET set (MAP FST env) ∧ eqs_ok eqs ∧
    code_rel eqs (MAP FST env) e e1 ⇒
    ∃res1.
      exec (build_funs eqs) (MAP SND env) ck e1 s = (res1,s1) ∧
      res = from_res from_cv res1) ∧
  (∀ck eqs e res env e1 s s1 acc.
    compute_eval_list ck eqs (MAP (subst (MAP (λ(x,y). (x, from_cv y)) env)) e) s = (res,s1) ∧
    EVERY (λe. cexp_vars e SUBSET set (MAP FST env)) e ∧ eqs_ok eqs ∧
    LIST_REL (code_rel eqs (MAP FST env)) e e1 ⇒
    ∃res1.
      exec_list (build_funs eqs) (MAP SND env) ck e1 acc s = (res1,s1) ∧
      from_res (λxs. REVERSE xs ++ MAP from_cv acc) res = from_res (MAP from_cv) res1) -/
end compute_execProof

namespace Aux.M15PartB
open HOL mlstring ml_monadBase compute_exec compute_syntaxProof compute_execProof
open compute_syntax (compute_exp)
open compute_eval (Equations compute_eval compute_eval_list subst map)

def mapped {α β σ ε : Type} (f : α → β) (m : ml_monadBase.M σ α ε) :
    ml_monadBase.M σ β ε := fun s => (from_res f (m s).1,(m s).2)

theorem mapped_return {α β σ ε : Type} (f : α → β) (a : α) :
    mapped f (st_ex_return a : ml_monadBase.M σ α ε) = st_ex_return (f a) := rfl

theorem mapped_eq_bind {α β σ ε : Type} (f : α → β) (m : ml_monadBase.M σ α ε) :
    mapped f m = st_ex_bind m (fun a => st_ex_return (f a)) := by
  funext s
  cases hm : m s with
  | mk r t => cases r <;> simp [mapped,st_ex_bind,st_ex_return,hm,from_res]

theorem bind_return_left {α β σ ε : Type} (a : α) (g : α → ml_monadBase.M σ β ε) :
    st_ex_bind (st_ex_return a) g = g a := rfl

theorem map_comp {α β γ σ ε : Type} (f : β → ml_monadBase.M σ γ ε)
    (g : α → β) (xs : List α) : map f (xs.map g) = map (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,map,ih]

theorem mapped_bind {α β γ σ ε : Type} (f : β → γ) (m : ml_monadBase.M σ α ε)
    (g : α → ml_monadBase.M σ β ε) :
    mapped f (st_ex_bind m g) = st_ex_bind m (fun a => mapped f (g a)) := by
  funext s
  cases hm : m s with
  | mk r t => cases r <;> simp [mapped,st_ex_bind,hm,from_res]

theorem bind_mapped {α β γ σ ε : Type} (f : α → β) (m : ml_monadBase.M σ α ε)
    (g : β → ml_monadBase.M σ γ ε) :
    st_ex_bind (mapped f m) g = st_ex_bind m (fun a => g (f a)) := by
  funext s
  cases hm : m s with
  | mk r t => cases r <;> simp [mapped,st_ex_bind,hm,from_res]

theorem map_pointwise {α β γ δ σ ε : Type} [Nonempty α] [Nonempty β]
    (f : α → ml_monadBase.M σ γ ε) (g : β → ml_monadBase.M σ δ ε) (k : δ → γ)
    (xs : List α) (ys : List β) (hlen : xs.length = ys.length)
    (hf : ∀ j, j < xs.length → f (EL j xs) = mapped k (g (EL j ys))) :
    map f xs = mapped (List.map k) (map g ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rw [map,map,mapped_return]; rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hhead : f x = mapped k (g y) := hf 0 (by simp)
      have htail := ih ys (by simpa using hlen) (fun j hj => hf (j+1) (by simp; omega))
      simp only [map,hhead,htail,bind_mapped,mapped_bind,mapped_return]
      rfl

theorem exec_list_map (funs : regexp_compiler.vector ce) (env : List cv) (ck : Nat)
    (es : List ce) (acc : List cv) :
    exec_list funs env ck es acc =
      mapped (fun xs => xs.reverse ++ acc) (map (exec funs env ck) es) := by
  induction es generalizing acc with
  | nil => rw [exec_list,map,mapped_return]; rfl
  | cons e es ih =>
    simp only [exec_list,compute_exec.instMonadM,map,ih,mapped_bind,mapped_return,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    simp only [mapped_eq_bind]

theorem compute_eval_list_map (ck : Nat) (eqs : Equations) (es : List compute_exp) :
    compute_eval_list ck eqs es = map (compute_eval ck eqs) es := by
  induction es with
  | nil => rw [compute_eval_list,map]; rfl
  | cons e es ih => simp only [compute_eval_list,map,compute_eval.instMonadM,ih]

theorem rel_pointwise {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop)
    (xs : List α) (ys : List β) (h : LIST_REL R xs ys) :
    xs.length = ys.length ∧ ∀ j, j < xs.length → R (EL j xs) (EL j ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨hlen,hrel⟩ := ih ys h.2
      refine ⟨by simp [hlen],?_⟩
      intro j hj
      cases j with
      | zero => exact h.1
      | succ j => exact hrel j (by simpa using hj)

theorem zip_env (names : List mlstring) (vs : List cv) (hlen : names.length = vs.length) :
    (names.zip vs).map Prod.fst = names ∧
    (names.zip vs).map Prod.snd = vs ∧
    (names.zip vs).map (fun p => (p.1,from_cv p.2)) = names.zip (vs.map from_cv) := by
  induction names generalizing vs with
  | nil => cases vs <;> simp_all
  | cons n names ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨ha,hb,hc⟩ := ih vs (by simpa using hlen)
      simp [ha,hb,hc]

theorem every_el {α : Type} [Nonempty α] (p : α → Prop) (xs : List α)
    (h : EVERY p xs) (n : Nat) (hn : n < xs.length) : p (EL n xs) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih => cases n with
    | zero => exact h.1
    | succ n => exact ih h.2 n (by simpa using hn)

theorem el_map {α β : Type} [Nonempty α] [Nonempty β] (f : α → β)
    (xs : List α) (n : Nat) (hn : n < xs.length) :
    EL n (xs.map f) = f (EL n xs) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih => cases n with
    | zero => rfl
    | succ n => exact ih n (by simpa using hn)

theorem zip_eq {α β : Type} (xs : List α) (ys : List β) :
    ZIP (xs,ys) = xs.zip ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [ZIP]

theorem exec_core : ∀ ck eqs vars e e1, code_rel eqs vars e e1 →
    ∀ (env : List (mlstring × cv)), MAP Prod.fst env = vars → eqs_ok eqs →
      compute_eval ck eqs (subst (MAP (fun (x,y) => (x,from_cv y)) env) e) =
        mapped from_cv (exec (build_funs eqs) (MAP Prod.snd env) ck e1) := by
  intro ck
  induction ck using Nat.strongRecOn with
  | ind ck ihck =>
    intro eqs vars e e1 hc
    induction hc with
    | @var pre post n hn =>
      intro env hkeys hq
      obtain ⟨v,hlookup,henv⟩ := env_lookup_lemma pre env n post ⟨hkeys,hn⟩
      simp only [subst,hlookup,Option.getD_some,exec,compute_exec.instMonadM,henv,mapped_return]
      funext s
      exact compute_eval_from_cv v s ck eqs
    | num =>
      intros
      simp only [subst,compute_eval,exec,compute_eval.instMonadM,compute_exec.instMonadM,mapped_return,from_cv]
    | @pair vars x y a b hx hy ihx ihy =>
      intro env hkeys hq
      simp only [subst,compute_eval,exec,compute_eval.instMonadM,compute_exec.instMonadM,
        ihx env hkeys hq,ihy env hkeys hq,mapped_bind,bind_mapped,mapped_return,from_cv]
    | @un vars x a op hx ihx =>
      intro env hkeys hq
      simp only [subst,compute_eval,exec,compute_eval.instMonadM,compute_exec.instMonadM,
        ihx env hkeys hq,mapped_bind,bind_mapped,mapped_return]
      congr 1
      funext v s
      exact do_uop_from_cv op v s
    | @bin vars x y a b op hx hy ihx ihy =>
      intro env hkeys hq
      simp only [subst,compute_eval,exec,compute_eval.instMonadM,compute_exec.instMonadM,
        ihx env hkeys hq,ihy env hkeys hq,mapped_bind,bind_mapped,mapped_return]
      congr 1
      funext v
      congr 1
      funext w s
      exact do_binop_from_cv op v w s
    | @ite vars x y z a b c hx hy hz ihx ihy ihz =>
      intro env hkeys hq
      simp only [subst,compute_eval,exec,compute_eval.instMonadM,compute_exec.instMonadM,
        ihx env hkeys hq,mapped_bind,bind_mapped]
      congr 1
      funext v
      cases v with
      | Pair u w => exact ihz env hkeys hq
      | Num n =>
        cases n with
        | zero => exact ihz env hkeys hq
        | succ n => exact ihy env hkeys hq
    | @letE vars n x y a b hx hy ihx ihy =>
      intro env hkeys hq
      by_cases hz : ck = 0
      · simp only [subst,compute_eval,exec,hz,if_true,compute_eval.timeout,
          compute_eval.instMonadM,holKernel.failwith,mapped,from_res]
        rfl
      · simp only [subst,compute_eval,exec,hz,if_false,compute_eval.instMonadM,
          compute_exec.instMonadM,ihx env hkeys hq,mapped_bind,bind_mapped]
        congr 1
        funext v
        rw [subst_cons_lemma]
        exact ihck (ck-1) (by omega) eqs (n::vars) y b hy ((n,v)::env)
          (by simpa [MAP] using congrArg (List.cons n) hkeys) hq
    | @app vars xs ys f args body n hlen hrel hn he hargs hfirst ihargs =>
      intro env hkeys hq
      by_cases hz : ck = 0
      · simp only [subst,compute_eval,exec,hz,if_true,compute_eval.timeout,
          compute_eval.instMonadM,holKernel.failwith,mapped,from_res]
        rfl
      · have hlookup : compute_eval.option (ALOOKUP eqs) f = st_ex_return (args,body) := by
          funext s
          exact option_ALOOKUP eqs n f args body s ⟨hn,he,hfirst⟩
        have hcode : get_code n (build_funs eqs) =
            st_ex_return (compile_to_ce eqs (f,args,body)) := by
          simp only [get_code,build_funs,regexp_compiler.length,List.length_map,hn,if_true,
            regexp_compiler.sub]
          rw [el_map _ _ _ hn,he]
          rfl
        have hmap := map_pointwise
          (fun e => compute_eval ck eqs (subst (MAP (fun (x,y) => (x,from_cv y)) env) e))
          (exec (build_funs eqs) (MAP Prod.snd env) ck) from_cv xs ys hlen
          (fun j hj => ihargs j hj env hkeys hq)
        have hbody := every_el _ _ hq n hn
        rw [he] at hbody
        simp only [subst,compute_eval,exec,hz,if_false,compute_eval.instMonadM,
          compute_exec.instMonadM,hlookup,bind_return_left]
        simp only [List.length_map,← hargs,compute_eval.check,if_true,
          compute_eval.instMonadM,bind_return_left]
        rw [compute_eval_list_map]
        rw [map_comp]
        change st_ex_bind (map (fun e => compute_eval ck eqs
            (subst (MAP (fun (x,y) => (x,from_cv y)) env) e)) xs) _ = _
        rw [hmap,bind_mapped,exec_list_map]
        simp only [bind_mapped,hcode,bind_return_left,List.append_nil]
        funext s
        cases hm : map (exec (build_funs eqs) (MAP Prod.snd env) ck) ys s with
        | mk r t =>
          cases r with
          | M_failure ex => simp [st_ex_bind,mapped,hm,from_res]
          | M_success vs =>
            have hvlen : args.length = vs.length := hargs.trans
              (hlen.trans (compute_eval.map_LENGTH _ _ _ _ _ hm))
            have hzipped := zip_env args vs hvlen
            have henvkeys : MAP Prod.fst ((args.zip vs).reverse) = args.reverse := by
              simp only [MAP,List.map_reverse,hzipped.1]
            have henvvals : MAP Prod.snd ((args.zip vs).reverse) = vs.reverse := by
              simp only [MAP,List.map_reverse,hzipped.2.1]
            have hsub : subst (ZIP (args,vs.map from_cv)) body =
                subst (MAP (fun (x,y) => (x,from_cv y)) ((args.zip vs).reverse)) body := by
              apply alookup_subst
              simp only [MAP,List.map_reverse,hzipped.2.2,zip_eq]
              apply (lookup_reverse _ ?_).symm
              have hf := zip_env args vs hvlen
              have hkeys2 : (args.zip (vs.map from_cv)).map Prod.fst = args := by
                rw [← hzipped.2.2,List.map_map]
                exact hzipped.1
              rw [hkeys2]
              exact hbody.2.1
            have hi := ihck (ck-1) (by omega) eqs args.reverse body
              (compile_to_ce eqs (f,args,body)) hbody.2.2
              ((args.zip vs).reverse) henvkeys hq
            simp only [henvvals] at hi
            simpa only [st_ex_bind,hm,mapped,from_res,hsub] using congrFun hi t

end Aux.M15PartB

namespace compute_execProof
open HOL mlstring ml_monadBase compute_exec compute_syntaxProof
open compute_syntax (compute_exp)
open compute_eval (Equations option compute_eval compute_eval_list do_uop do_binop subst)
open compute_evalProof (cexp_consts_ok)

theorem exec_thm :
    (∀ ck eqs e res env e1 s s1,
      compute_eval ck eqs (subst (MAP (fun (x, y) => (x, from_cv y)) env) e) s = (res, s1) ∧
      SUBSET (cexp_vars e) (LIST_TO_SET (MAP Prod.fst env)) ∧ eqs_ok eqs ∧
      code_rel eqs (MAP Prod.fst env) e e1 →
      ∃ res1,
        exec (build_funs eqs) (MAP Prod.snd env) ck e1 s = (res1, s1) ∧
        res = from_res from_cv res1) ∧
    (∀ ck eqs e res env e1 s s1 acc,
      compute_eval_list ck eqs (MAP (subst (MAP (fun (x, y) => (x, from_cv y)) env)) e) s = (res, s1) ∧
      EVERY (fun e => SUBSET (cexp_vars e) (LIST_TO_SET (MAP Prod.fst env))) e ∧ eqs_ok eqs ∧
      LIST_REL (code_rel eqs (MAP Prod.fst env)) e e1 →
      ∃ res1,
        exec_list (build_funs eqs) (MAP Prod.snd env) ck e1 acc s = (res1, s1) ∧
        from_res (fun xs => REVERSE xs ++ MAP from_cv acc) res = from_res (MAP from_cv) res1) := by
  constructor
  · rintro ck eqs e res env e1 s s1 ⟨he,_,hq,hc⟩
    have hh := congrFun (Aux.M15PartB.exec_core ck eqs _ e e1 hc env rfl hq) s
    rw [he] at hh
    cases hr : exec (build_funs eqs) (MAP Prod.snd env) ck e1 s with
    | mk r t =>
      simp only [Aux.M15PartB.mapped,hr] at hh
      cases hh
      exact ⟨r,rfl,rfl⟩
  · rintro ck eqs es res env es1 s s1 acc ⟨he,_,hq,hc⟩
    obtain ⟨hlen,hrel⟩ := Aux.M15PartB.rel_pointwise _ _ _ hc
    have hh := Aux.M15PartB.map_pointwise
      (fun e => compute_eval ck eqs (subst (MAP (fun (x,y) => (x,from_cv y)) env) e))
      (exec (build_funs eqs) (MAP Prod.snd env) ck) from_cv es es1 hlen
      (fun j hj => Aux.M15PartB.exec_core ck eqs _ _ _ (hrel j hj) env rfl hq)
    rw [Aux.M15PartB.compute_eval_list_map,Aux.M15PartB.map_comp,hh] at he
    cases hr : compute_eval.map (exec (build_funs eqs) (MAP Prod.snd env) ck) es1 s with
    | mk r t =>
      simp only [Aux.M15PartB.mapped,hr] at he
      cases he
      refine ⟨from_res (fun xs => xs.reverse ++ acc) r,?_,?_⟩
      · simp only [Aux.M15PartB.exec_list_map,Aux.M15PartB.mapped,hr]
      · cases r <;> simp [from_res,MAP,REVERSE,List.map_reverse,List.map_append]

/- HOL4: compute_eval ck eqs e s = (res,s1) ∧ cexp_vars e ⊆ ∅ ∧ eqs_ok eqs ∧ code_rel eqs [] e (to_ce eqs [] e) ⇒
  ∃res1. exec (build_funs eqs) [] ck (to_ce eqs [] e) s = (res1,s1) ∧ res = from_res from_cv res1 -/
theorem exec_lemma :
    ∀ ck eqs e s res s1,
      compute_eval ck eqs e s = (res, s1) ∧ SUBSET (cexp_vars e) EMPTY ∧
      eqs_ok eqs ∧ code_rel eqs [] e (to_ce eqs [] e) →
      ∃ res1, exec (build_funs eqs) [] ck (to_ce eqs [] e) s = (res1, s1) ∧ res = from_res from_cv res1 := by
  rintro ck eqs e s res s1 ⟨he,hv,hq,hc⟩
  apply exec_thm.1 ck eqs e res [] _ s s1
  refine ⟨?_,?_,hq,hc⟩
  · simpa [MAP,compute_eval.subst_empty] using he
  · intro x hx
    exact False.elim (hv x hx)

/- HOL4: ∀xs. LIST_REL R xs (MAP f xs) = EVERY (λx. R x (f x)) xs -/
theorem LIST_REL_MAP_lemma {α β : Type} (R : α → β → Prop) (f : α → β) :
    ∀ xs, LIST_REL R xs (MAP f xs) = EVERY (fun x => R x (f x)) xs := by
  intro xs
  induction xs <;> simp_all [LIST_REL,MAP,EVERY]

/- HOL4: ∀e vars eqs.
    cexp_vars e ⊆ set vars ∧ cexp_consts_ok eqs e ∧
    EVERY (λ(n,args,body). cexp_vars body ⊆ set args ∧ cexp_consts_ok eqs body) eqs ∧
    ALL_DISTINCT (MAP FST eqs) ⇒
    code_rel eqs vars e (to_ce eqs vars e) -/
theorem code_rel_to_ce :
    ∀ e vars eqs,
      SUBSET (cexp_vars e) (LIST_TO_SET vars) ∧ cexp_consts_ok eqs e ∧
      EVERY (fun (n, args, body) => SUBSET (cexp_vars body) (LIST_TO_SET args) ∧ cexp_consts_ok eqs body) eqs ∧
      ALL_DISTINCT (MAP Prod.fst eqs) →
      code_rel eqs vars e (to_ce eqs vars e) := by
  intro e vars eqs
  fun_induction to_ce eqs vars e with
  | case1 vars v =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,_,_,_⟩
    obtain ⟨pre,post,he,hpre,hn⟩ := Aux.M15PartB.findi_split v vars (hv v rfl)
    simp only [to_ce,hn]
    rw [he]
    simpa only [List.append_assoc,List.singleton_append] using
      (code_rel.var (eqs := eqs) (v2 := post) hpre)
  | case2 vars n => intros; exact code_rel.num
  | case3 vars x y ihx ihy =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,hc,he,hd⟩
    exact code_rel.pair
      (ihx ⟨fun v h => hv v (Or.inl h),hc.1,he,hd⟩)
      (ihy ⟨fun v h => hv v (Or.inr h),hc.2,he,hd⟩)
  | case4 vars x y z ihx ihy ihz =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,hc,he,hd⟩
    exact code_rel.ite
      (ihx ⟨fun v h => hv v (Or.inl (Or.inl h)),hc.1,he,hd⟩)
      (ihy ⟨fun v h => hv v (Or.inl (Or.inr h)),hc.2.1,he,hd⟩)
      (ihz ⟨fun v h => hv v (Or.inr h),hc.2.2,he,hd⟩)
  | case5 vars s x y ihx ihy =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,hc,he,hd⟩
    apply code_rel.letE (ihx ⟨fun v h => hv v (Or.inl h),hc.1,he,hd⟩)
    apply ihy ⟨?_,hc.2,he,hd⟩
    intro v h
    by_cases hv' : v = s
    · subst v; exact List.mem_cons_self
    · exact List.mem_cons_of_mem s (hv v (Or.inr ⟨h,hv'⟩))
  | case6 vars m x ih =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,hc,he,hd⟩
    exact code_rel.un (ih ⟨hv,hc,he,hd⟩)
  | case7 vars b x y ihx ihy =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,hc,he,hd⟩
    exact code_rel.bin
      (ihx ⟨fun v h => hv v (Or.inl h),hc.1,he,hd⟩)
      (ihy ⟨fun v h => hv v (Or.inr h),hc.2,he,hd⟩)
  | case8 vars f xs ih =>
    simp only [cexp_vars,cexp_consts_ok]
    rintro ⟨hv,hc,he,hd⟩
    obtain ⟨⟨g,args,body⟩,hm,hpair⟩ := List.mem_map.mp hc.1
    obtain ⟨rfl,hlen⟩ := Prod.mk.inj hpair
    obtain ⟨hn,hentry,hprev⟩ := Aux.M15PartB.findi_pair eqs g (args,body) hd hm
    apply code_rel.app (ys := xs.map (to_ce eqs vars)) (by simp) ?_ hn hentry hlen hprev
    intro j hj
    rw [Aux.M15PartB.map_el_bounded _ _ j hj]
    have hjmem := Aux.M15PartB.el_mem_bounded xs j hj
    apply ih _ hjmem ⟨?_,hc.2 _ hjmem,he,hd⟩
    intro v hvar
    exact hv v ⟨cexp_vars (EL j xs),List.mem_map.mpr ⟨EL j xs,hjmem,rfl⟩,hvar⟩

/- HOL4: cexp_vars e = ∅ ∧
  cexp_consts_ok eqs e ∧
  ALL_DISTINCT (MAP FST eqs) ∧
  EVERY (λ(n,args,body).
    ALL_DISTINCT args ∧
    cexp_vars body ⊆ set args ∧
    cexp_consts_ok eqs body) eqs
  ⇒
  compute_eval ck eqs e s =
    let (r,s1) = exec (build_funs eqs) [] ck (to_ce eqs [] e) s in
      (from_res from_cv r, s1) -/
theorem compute_eval_eq_exec (e : compute_exp) (eqs : Equations) (ck : Nat) (s : holKernel.hol_refs) :
    cexp_vars e = EMPTY ∧
    cexp_consts_ok eqs e ∧
    ALL_DISTINCT (MAP Prod.fst eqs) ∧
    EVERY (fun (n, args, body) =>
      ALL_DISTINCT args ∧
      SUBSET (cexp_vars body) (LIST_TO_SET args) ∧
      cexp_consts_ok eqs body) eqs →
    compute_eval ck eqs e s =
      let (r, s1) := exec (build_funs eqs) [] ck (to_ce eqs [] e) s
      (from_res from_cv r, s1) := by
  rintro ⟨hv,hc,hd,hb⟩
  have hbody : EVERY (fun (_n,args,body) =>
      SUBSET (cexp_vars body) (LIST_TO_SET args) ∧ cexp_consts_ok eqs body) eqs :=
    Aux.M15PartB.every_imp _ _ _ (fun _ h => h.2) hb
  have hq : eqs_ok eqs := by
    apply Aux.M15PartB.every_imp _ _ _ ?_ hb
    rintro ⟨n,args,body⟩ ⟨ha,hv,hc⟩
    refine ⟨hv,ha,?_⟩
    apply code_rel_to_ce
    refine ⟨?_,hc,hbody,hd⟩
    intro x hx
    exact List.mem_reverse.mpr (hv x hx)
  have hvars : SUBSET (cexp_vars e) EMPTY := by
    rw [hv]; exact fun _ h => h
  have hcode : code_rel eqs [] e (to_ce eqs [] e) := by
    apply code_rel_to_ce
    refine ⟨?_,hc,hbody,hd⟩
    intro x hx; exact False.elim (hvars x hx)
  cases he : compute_eval ck eqs e s with
  | mk res t =>
    obtain ⟨r,hr,hres⟩ := exec_lemma ck eqs e s res t ⟨he,hvars,hq,hcode⟩
    rw [hr,hres]

end compute_execProof
