import CakeML.Compiler.Bootstrap.Translation.Decls.V
import Lean

open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace M22D
variable {φ : Type} {s0 s : state φ} {p : List dec} {B E E' : sem_env v} {d : dec}

theorem next {u : state φ} {b : sem_env v} (h : Decls B s0 p E s)
    (hd : Decls (merge_env E B) s [d] b u) (hE : E' = merge_env b E) :
    Decls B s0 (p ++ [d]) E' u := hE ▸ (Decls_APPEND ..).mpr ⟨E,b,s,h,hd,rfl⟩

theorem stepFun {l : locs} {f n : mlstring} {body : exp} (h : Decls B s0 p E s)
    (hd : d = Dlet l (Pvar f) (Fun n body))
    (hE : E' = merge_env (write f (Closure (merge_env E B) n body) empty_env) E) :
    Decls B s0 (p ++ [d]) E' s := by
  refine next h ?_ hE
  subst hd
  refine (Decls_Dlet ..).mpr ⟨?_,_,⟨rfl,0,0,evaluate.eq_8 _ _ _ _⟩,rfl⟩
  rw [evaluateProps.no_ptr_eq]; trivial

theorem stepRec {l : locs} {fs : List (varN × varN × exp)} (h : Decls B s0 p E s)
    (hd : d = Dletrec l fs) (hu : ALL_DISTINCT (MAP Prod.fst fs))
    (hE : E' = merge_env (write_rec fs (merge_env E B) empty_env) E) :
    Decls B s0 (p ++ [d]) E' s := by
  refine next h ?_ hE
  subst hd
  exact (Decls_Dletrec ..).mpr ⟨rfl,hu,rfl⟩

theorem mergeCons (n : mlstring) (x) (a b : sem_env v) :
    merge_env (write_cons n x a) b = write_cons n x (merge_env a b) := by
  simp [merge_env,write_cons,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc]

theorem mergeConses (l) (a b : sem_env v) : merge_env (write_conses l a) b = write_conses l (merge_env a b) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨n,x⟩ := c
    show merge_env (write_cons n x (write_conses l a)) b = write_cons n x (write_conses l (merge_env a b))
    rw [mergeCons, ih]

theorem mergeTdefs (tds : List (List tvarN × typeN × List (conN × List ast_t))) (k : Nat) (a b : sem_env v) :
    merge_env (write_tdefs k tds a) b = write_tdefs k tds (merge_env a b) := by
  induction tds generalizing k a with
  | nil => rfl
  | cons c l ih => obtain ⟨x,y,cs⟩ := c; simp only [write_tdefs, ih, mergeConses]

theorem mergeEmpty (b : sem_env v) : merge_env empty_env b = b := by
  simp [merge_env,empty_env,(namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

theorem wc {a a' : mlstring} {x x' : Nat × stamp} {e e' : sem_env v} (h1 : a = a') (h2 : x = x') (h3 : e = e') :
    write_cons a x e = write_cons a' x' e' := by subst h1 h2 h3; rfl

theorem stepType {l : locs} {tds : List (List tvarN × typeN × List (conN × List ast_t))} {k : Nat}
    (h : Decls B s0 p E s) (hd : d = Dtype l tds) (hu : EVERY check_dup_ctors tds)
    (hk : s.next_type_stamp = k)
    (hE : E' = write_tdefs k tds E) :
    Decls B s0 (p ++ [d]) E' {s with next_type_stamp := k + tds.length} := by
  refine next h (b := write_tdefs k tds empty_env) ?_ (by rw [mergeTdefs, mergeEmpty]; exact hE)
  subst hd hk
  exact (Decls_Dtype ..).mpr ⟨hu,rfl,rfl⟩

theorem stepExn {l : locs} {n : mlstring} {ts : List ast_t} {k : Nat}
    (h : Decls B s0 p E s) (hd : d = Dexn l n ts) (hk : s.next_exn_stamp = k)
    (hE : E' = merge_env (write_cons n (ts.length, ExnStamp k) empty_env) E) :
    Decls B s0 (p ++ [d]) E' {s with next_exn_stamp := k + 1} := by
  refine next h ?_ hE
  subst hd hk
  exact (Decls_Dexn ..).mpr ⟨rfl,rfl⟩

theorem stepDenv {n : mlstring} {w : v} {es : Option source_eval_state} (h : Decls B s0 p E s)
    (hd : d = Denv n) (hw : declare_env_rel s (merge_env E B) {s with eval_state := es} w)
    (hE : E' = write n w E) : Decls B s0 (p ++ [d]) E' {s with eval_state := es} := by
  obtain ⟨es', h1, h2⟩ := hw
  refine next h (b := write n w empty_env) ?_ (hE.trans (by
    simp [merge_env,empty_env,write_cons,write,namespaceProps.nsAppend_nsBind,namespaceProps.nsAppend_assoc,
      (namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]))
  subst hd
  exact (Decls_Denv ..).mpr ⟨w,es',h1,h2,rfl⟩


theorem stepVal {l : locs} {n : mlstring} {e : exp} {x : v} (h : Decls B s0 p E s)
    (hd : d = Dlet l (Pvar n) e) (hv : ∀ s : state φ, Decls (merge_env E B) s [Dlet l (Pvar n) e] (write n x empty_env) s)
    (hE : E' = merge_env (write n x empty_env) E) : Decls B s0 (p ++ [d]) E' s := by
  refine next h ?_ hE
  subst hd
  exact hv s

theorem stepMod {u : state φ} {mn : modN} {ds : List dec} {Em : sem_env v} (h : Decls B s0 p E s)
    (hm : Decls (merge_env E B) s ds Em u) (hd : d = Dmod mn ds) (hE : E' = write_mod mn Em E) :
    Decls B s0 (p ++ [d]) E' u := by
  refine next h (b := write_mod mn Em empty_env) ?_ (hE.trans ?_)
  · subst hd; exact (Decls_Dmod ..).mpr ⟨u,Em,hm,rfl,rfl⟩
  · simp [write_mod,merge_env,empty_env,namespaceProps.nsAppend_assoc,(namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

theorem stepLocal {s2 u : state φ} {lds ds : List dec} {El Em : sem_env v} (h : Decls B s0 p E s)
    (hl : Decls (merge_env E B) s lds El s2) (hm : Decls (merge_env El (merge_env E B)) s2 ds Em u)
    (hd : d = Dlocal lds ds) (hE : E' = merge_env Em E) : Decls B s0 (p ++ [d]) E' u := by
  refine next h ?_ hE
  subst hd
  exact Decls_Dlocal _ _ _ _ _ _ _ _ hl hm

theorem nil (B : sem_env v) (s : state φ) : Decls B s [] empty_env s :=
  (Decls_NIL (α := Unit) (β := Unit) B s () () _ _).mpr ⟨rfl,rfl⟩
end M22D

namespace M22V
mutual
def isPure : exp → Bool
  | .Lit _ | .Ident _ | .Fun .. => true
  | .Con _ es => isPureL es
  | .App (.Arith ..) es | .App (.Test ..) es | .App .VfromList es => isPureL es
  | .Let _ a b => isPure a && isPure b
  | .Lannot a _ | .Tannot a _ => isPure a
  | .If a b c => isPure a && isPure b && isPure c
  | _ => false
def isPureL : List exp → Bool
  | [] => true
  | e :: es => isPure e && isPureL es
end
mutual
theorem pure_of : ∀ e : exp, isPure e = true → Pure e
  | .Lit l, _ => .lit l
  | .Ident n, _ => .ident n
  | .Fun x e, _ => .fn x e
  | .Con cn es, h => .con cn es (pureL_of es (by simpa only [isPure] using h))
  | .App (.Arith a ty) es, h => .arith a ty es (pureL_of es (by simpa only [isPure] using h))
  | .App (.Test a ty) es, h => .test a ty es (pureL_of es (by simpa only [isPure] using h))
  | .App .VfromList es, h => .vfrom es (pureL_of es (by simpa only [isPure] using h))
  | .Let x a b, h => by
    simp only [isPure, Bool.and_eq_true] at h
    exact .letp x a b (pure_of a h.1) (pure_of b h.2)
  | .If a b c, h => by
    simp only [isPure, Bool.and_eq_true] at h
    exact .ifp a b c (pure_of a h.1.1) (pure_of b h.1.2) (pure_of c h.2)
  | .Lannot a l, h => .lannot a l (pure_of a (by simpa only [isPure] using h))
  | .Tannot a t, h => .tannot a t (pure_of a (by simpa only [isPure] using h))
theorem pureL_of : ∀ es : List exp, isPureL es = true → ∀ e ∈ es, Pure e
  | [], _ => by simp
  | a :: es, h => by
    simp only [isPureL, Bool.and_eq_true] at h
    exact List.forall_mem_cons.mpr ⟨pure_of a h.1, pureL_of es h.2⟩
end
theorem every_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → EVERY P l
  | [], _ => by simp [EVERY]
  | a :: l, h => by
    simp only [EVERY]
    exact ⟨h a (by simp), every_of (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
theorem noPtr {e : exp} (h : Pure e) : evaluateProps.no_ptr_eq e := by
  induction h with
  | con cn es _ ih => rw [evaluateProps.no_ptr_eq]; exact every_of ih
  | arith a ty es _ ih => rw [evaluateProps.no_ptr_eq]; exact ⟨by simp, by simp, by simp, by simp, every_of ih⟩
  | test a ty es _ ih => rw [evaluateProps.no_ptr_eq]; exact ⟨by simp, by simp, by simp, by simp, every_of ih⟩
  | vfrom es _ ih => rw [evaluateProps.no_ptr_eq]; exact ⟨by simp, by simp, by simp, by simp, every_of ih⟩
  | letp x a b _ _ iha ihb => rw [evaluateProps.no_ptr_eq]; exact ⟨iha, ihb⟩
  | ifp a b c _ _ _ iha ihb ihc => rw [evaluateProps.no_ptr_eq]; exact ⟨iha, ihb, ihc⟩
  | lannot a l _ ih => rw [evaluateProps.no_ptr_eq]; exact ih
  | tannot a t _ ih => rw [evaluateProps.no_ptr_eq]; exact ih
  | _ => simp [evaluateProps.no_ptr_eq]

theorem valStep' {φ ψ : Type} {env : sem_env v} {e : exp} {x : v} {l : locs} {n : mlstring} (hp : isPure e = true)
    (h : ∃ (s1 s2 : state ψ), eval_rel s1 env e s2 x) (s : state φ) :
    Decls env s [Dlet l (Pvar n) e] (write n x empty_env) s :=
  valStep (pure_of e hp) (noPtr (pure_of e hp)) h s
end M22V

deriving instance DecidableEq for mlstring.mlstring
theorem M22D.adOf {α : Type} : ∀ {l : List α}, l.Nodup → HOL.ALL_DISTINCT l
  | [], _ => by simp [HOL.ALL_DISTINCT]
  | a :: l, h => by
    rw [List.nodup_cons] at h
    simp only [HOL.ALL_DISTINCT]
    exact ⟨h.1, M22D.adOf h.2⟩
theorem M22D.foldrNames {β : Type} (l : List (mlstring × β)) :
    HOL.FOLDR (fun (n, _ts) x2 => if True then n :: x2 else x2) [] l = l.map Prod.fst := by
  induction l with
  | nil => simp [HOL.FOLDR]
  | cons a l ih => simp [HOL.FOLDR] at ih ⊢
theorem M22D.dupOk : ∀ (tds : List (List tvarN × mlstring × List (mlstring × List ast_t))),
    (∀ td ∈ tds, (td.2.2.map Prod.fst).Nodup) → HOL.EVERY check_dup_ctors tds
  | [], _ => by simp [HOL.EVERY]
  | td :: l, h => by
    simp only [HOL.EVERY]
    refine ⟨?_, M22D.dupOk l (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
    obtain ⟨tvs, tn, cs⟩ := td
    rw [check_dup_ctors]
    dsimp only
    rw [M22D.foldrNames]
    exact M22D.adOf (h _ List.mem_cons_self)

/-- closes `a = b` with `Eq.refl a`; only the kernel checks it -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

theorem M22D.mergeWrite (n : mlstring) (x : v) (E : sem_env v) :
    merge_env (write n x empty_env) E = write n x E := by
  simp [merge_env,empty_env,write,namespaceProps.nsAppend_nsBind,(namespaceProps.nsAppend_nsEmpty _).1,(namespaceProps.nsAppend_nsEmpty _).2]

theorem M22D.stepFunW {φ : Type} {s0 s : state φ} {p : List dec} {B E E' : sem_env v} {d : dec} {x : v}
    {l : locs} {f n : mlstring} {body : exp} (h : Decls B s0 p E s)
    (hd : d = Dlet l (Pvar f) (Fun n body)) (hx : x = Closure (merge_env E B) n body)
    (hE : E' = write f x E) : Decls B s0 (p ++ [d]) E' s :=
  M22D.stepFun h hd (hE.trans (hx ▸ (M22D.mergeWrite f x E).symm))

theorem M22D.mergeWriteRec (fs : List (varN × varN × exp)) (a E : sem_env v) :
    merge_env (write_rec fs a empty_env) E = write_rec fs a E := by
  unfold write_rec
  generalize hg : (fun (f : varN × varN × exp) (e : sem_env v) => write f.1 (Recclosure a fs f.1) e) = g
  have hw : ∀ f e, merge_env (g f e) E = g f (merge_env e E) := by
    intro f e; subst hg
    simp [merge_env,write,namespaceProps.nsAppend_nsBind]
  clear hg
  suffices h : ∀ l : List (varN × varN × exp), merge_env (l.foldr g empty_env) E = l.foldr g E from h fs
  intro l
  induction l with
  | nil => exact M22D.mergeEmpty E
  | cons f l ih => rw [List.foldr_cons, List.foldr_cons, hw, ih]

theorem M22D.stepRecW {φ : Type} {s0 s : state φ} {p : List dec} {B E E' : sem_env v} {d : dec}
    {l : locs} {fs : List (varN × varN × exp)} (h : Decls B s0 p E s)
    (hd : d = Dletrec l fs) (hu : ALL_DISTINCT (MAP Prod.fst fs))
    (hE : E' = write_rec fs (merge_env E B) E) : Decls B s0 (p ++ [d]) E' s :=
  M22D.stepRec h hd hu (hE.trans (M22D.mergeWriteRec _ _ _).symm)

open Lean Meta Elab Tactic in
/-- unfolds the constants of the program text (and `mlit`) in the goal -/
elab "unf_dec" : tactic => do
  let g ← getMainGoal
  let t ← Meta.transform (← instantiateMVars (← g.getType)) (post := fun e => do
    if let .const n _ := e then
      if (`Aux.M22Programs).isPrefixOf n || n == `mlstring.mlit then
        return .visit (← getConstInfo n).value!
    if let .letE _ _ val b _ := e then return .visit (b.instantiate1 val)
    if e.isAppOfArity ``HOL.lit 1 then
      if let .lit (.strVal "") := e.appArg! then
        return .done (mkApp (mkConst ``List.nil [.zero]) (mkConst ``HOL.char))
    if e.isHeadBetaTarget then return .visit e.headBeta
    return .done e)
  replaceMainGoal [← g.replaceTargetDefEq t]

theorem M22D.stepValW {φ : Type} {s0 s : state φ} {p : List dec} {B E E' : sem_env v} {d : dec} {x : v}
    {l : locs} {n : mlstring} {e : exp} (h : Decls B s0 p E s)
    (hd : d = Dlet l (Pvar n) e) (hv : ∀ s : state φ, Decls (merge_env E B) s [Dlet l (Pvar n) e] (write n x empty_env) s)
    (hE : E' = write n x E) : Decls B s0 (p ++ [d]) E' s :=
  M22D.stepVal h hd hv (hE.trans (M22D.mergeWrite n x E).symm)
