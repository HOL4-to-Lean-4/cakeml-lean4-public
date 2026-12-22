import CakeML.Translator.MlTranslator
import CakeML.Semantics.SemanticPrimitives
import CakeML.Characteristic.CfHeapsBase
import CakeML.Characteristic.CfHeaps
import CakeML.Characteristic.CfStore
import CakeML.Characteristic.CfNormalise
import CakeML.Characteristic.CfApp
import CakeML.Semantics.Evaluate
import CakeML.Characteristic.Cf
import CakeML.Translator.StdPrelude
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.BasisOperations
import CakeML.Semantics.Proofs.EvaluateProps

noncomputable section
namespace Aux.M6PartB
open HOL Aux.M5PartC
variable {α β : Type}

theorem tlCons (a : α) (b : llist α) : LTL (LCONS a b) = some b := by
  unfold LTL LHD llist_rep
  simp only [consRep, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  unfold llist_abs
  rw [dif_pos b.ok]

theorem nthRep (n : Nat) (xs : llist α) : LNTH n xs = xs.rep n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [LNTH]
    rcases splitLL xs with rfl | ⟨a,b,rfl⟩
    · have h : LTL (LNIL : llist α) = none := by simp [LTL,LHD,llist_rep,nilRep]
      rw [h,nilRep]; rfl
    · rw [tlCons, OPTION_MAP, OPTION_JOIN, ih, consRep]
      simp

theorem unfoldRep (f : β → Option (β × α)) (x : β) (n : Nat) :
    (LUNFOLD f x).rep n =
    OPTION_MAP Prod.snd (FUNPOW (fun m => OPTION_BIND m (fun p => f p.1)) n (f x)) := by
  unfold LUNFOLD llist_abs
  rw [dif_pos]
  · intro k
    generalize f x = a
    induction k generalizing a with
    | zero => cases a <;> simp [FUNPOW, OPTION_MAP, OPTION_BIND]
    | succ k ih => exact ih _

theorem unfoldStep (f : β → Option (β × α)) (x : β) :
    LUNFOLD f x = match f x with
      | none => LNIL
      | some (y,a) => LCONS a (LUNFOLD f y) := by
  apply lext
  intro n
  rw [unfoldRep]
  cases hx : f x with
  | none =>
    rw [nilRep]
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | some z =>
    obtain ⟨y,a⟩ := z
    simp only [consRep, unfoldRep]
    cases n with
    | zero => rfl
    | succ n => simp [FUNPOW, OPTION_BIND]

theorem genRep (f : Nat → α) (n : Nat) :
    (LGENLIST f none).rep n = some (f n) := by
  unfold LGENLIST
  rw [unfoldRep]
  simp only [reduceCtorEq, if_false]
  suffices ∀ k : Nat, OPTION_MAP Prod.snd
      (FUNPOW (fun m => OPTION_BIND m (fun p : Nat × α => some (p.1+1,f p.1))) n
      (some (k+1,f k))) = some (f (k+n)) by simpa using this 0
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [show k+n.succ = k+1+n by omega]
    exact ih (k+1)

theorem appendNil (y : llist α) : LAPPEND LNIL y = y := by
  apply lext
  intro n
  induction n generalizing y with
  | zero =>
    unfold LAPPEND
    rw [unfoldRep]
    rcases splitLL y with rfl | ⟨a,b,rfl⟩ <;>
      simp [FUNPOW,LHD,llist_rep,nilRep,consRep,tlCons,OPTION_MAP]
  | succ n ih =>
    rcases splitLL y with rfl | ⟨a,b,rfl⟩
    · unfold LAPPEND
      rw [unfoldStep]; simp [LHD,llist_rep,nilRep]
    · have step : LAPPEND LNIL (LCONS a b) = LCONS a (LAPPEND LNIL b) := by
        unfold LAPPEND
        rw [unfoldStep]
        simp [LHD,llist_rep,nilRep,consRep,tlCons]
      rw [step]
      simp [consRep,ih]

theorem appendCons (a : α) (x y : llist α) :
    LAPPEND (LCONS a x) y = LCONS a (LAPPEND x y) := by
  unfold LAPPEND
  rw [unfoldStep]
  simp [LHD,llist_rep,consRep,tlCons]

theorem appendNth (x y z : llist α) (n : Nat)
    (h : ∀ k, k ≤ n → y.rep k = z.rep k) :
    (LAPPEND x y).rep n = (LAPPEND x z).rep n := by
  induction n generalizing x with
  | zero =>
    rcases splitLL x with rfl|⟨a,b,rfl⟩
    · rw [appendNil,appendNil,h 0 (by omega)]
    · simp [appendCons,consRep]
  | succ n ih =>
    rcases splitLL x with rfl|⟨a,b,rfl⟩
    · rw [appendNil,appendNil,h _ (by omega)]
    · simp only [appendCons,consRep,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact ih b (fun k hk => h k (by omega))

open cfHeapsBase cfStore semanticPrimitives

theorem eventsImage {φ : Type} (st : state φ) (p : ffi_proj φ) (es : List ffi.io_event)
    (h : parts_ok st.ffi p) (h' : parts_ok {st.ffi with io_events := es} p) :
    st2heap p {st with ffi := {st.ffi with io_events := es}} =
    IMAGE (fun x => match x with
      | .FFI_part s u ns _ => FFI_part s u ns (FILTER (ffi_has_index_in ns) es)
      | _ => x) (st2heap p st) := by
  unfold st2heap ffi2heap
  simp only [if_pos h, if_pos h']
  funext x
  apply propext
  constructor
  · rintro (hx|hx|⟨s,u,ns,ts,rfl,hm,hn,rfl,hf⟩)
    · refine ⟨x,?_,Or.inl hx⟩
      cases x <;> first | rfl | exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ hx)
    · subst x
      exact ⟨FFI_split,rfl,Or.inr (Or.inl rfl)⟩
    · exact ⟨FFI_part s u ns (FILTER (ffi_has_index_in ns) st.ffi.io_events),
        rfl,Or.inr (Or.inr ⟨s,u,ns,_,rfl,hm,hn,rfl,hf⟩)⟩
  · rintro ⟨y,rfl,hy|hy|⟨s,u,ns,ts,rfl,hm,hn,_,hf⟩⟩
    · left
      cases y <;> first | exact hy | exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ hy)
    · subst y
      exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨s,u,ns,_,rfl,hm,hn,rfl,hf⟩)

open Classical

theorem minWitness (P : Nat → Prop) (h : ∃ n, P n) :
    P (LEAST P) ∧ ∀ m, m < LEAST P → ¬P m := by
  rw [LEAST, if_pos h]
  apply Classical.epsilon_spec (p := fun n => P n ∧ ∀ m, m < n → ¬P m)
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,hm,hp⟩ := e
      exact ih m hm hp
    · exact ⟨n, hn, fun m hm hp => e ⟨m,hm,hp⟩⟩

theorem searchEq (P : Nat → Prop) (n : Nat) (h : ¬P n) (l : ∀ m, m < n → P m) :
    OWHILE P Nat.succ 0 = some n := by
  have pow (k j : Nat) : FUNPOW Nat.succ k j = j + k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [FUNPOW, ih]; omega
  simp only [OWHILE, pow, Nat.zero_add]
  have ex : ∃ k, ¬P k := ⟨n,h⟩
  rw [OLEAST, if_pos ex]
  obtain ⟨a,b⟩ := minWitness _ ex
  have he : LEAST (fun k => ¬P k) = n :=
    Nat.le_antisymm (Nat.le_of_not_gt fun lt => b n lt h) (Nat.le_of_not_gt fun lt => a (l _ lt))
  simp [he]

theorem searchSkip (P Q : Nat → Prop) (z : P 0) (s : ∀ n, P (n+1) = Q n) :
    OWHILE P Nat.succ 0 = (OWHILE Q Nat.succ 0).map Nat.succ := by
  by_cases ex : ∃ k, ¬Q k
  · obtain ⟨a,b⟩ := minWitness _ ex
    rw [searchEq Q _ a (fun m hm => not_not.mp (b m hm)),
      searchEq P (LEAST (fun k => ¬Q k) + 1) (by rw [s]; exact a)]
    · rfl
    · intro m hm
      cases m with
      | zero => exact z
      | succ m => rw [s]; exact not_not.mp (b m (by omega))
  · have hq (n) : Q n := by exact not_not.mp fun h => ex ⟨n,h⟩
    have hp (n) : P n := by cases n with
      | zero => exact z
      | succ n => rw [s]; exact hq n
    simp [OWHILE, OLEAST, hp, hq]

theorem nthCons (a : α) (x : llist α) (n : Nat) :
    LNTH (n+1) (LCONS a x) = LNTH n x := by simp [nthRep, consRep]

theorem nthHead (a : α) (x : llist α) : LNTH 0 (LCONS a x) = some a := by
  simp [nthRep, consRep]

theorem flatEmpty (x : llist (llist α)) :
    LFLATTEN (LCONS LNIL x) = LFLATTEN x := by
  unfold LFLATTEN
  rw [unfoldStep, unfoldStep _ x]
  have h := searchSkip (fun i => LNTH i (LCONS LNIL x) = some LNIL)
    (fun i => LNTH i x = some LNIL) (nthHead _ _) (by intro n; simp only [nthCons])
  simp only [h]
  cases OWHILE (fun i => LNTH i x = some LNIL) Nat.succ 0 with
  | none => rfl
  | some i =>
    simp only [Option.map_some,Option.bind_some,nthCons,
      LFLATTEN.skip,tlCons, Option.getD_some]

theorem flatNil : LFLATTEN (LNIL : llist (llist α)) = LNIL := by
  unfold LFLATTEN
  rw [unfoldStep]
  simp [nthRep,nilRep]

theorem flatCell (a : α) (r : llist α) (x : llist (llist α)) :
    LFLATTEN (LCONS (LCONS a r) x) = LCONS a (LFLATTEN (LCONS r x)) := by
  have ne : LCONS a r ≠ LNIL := by
    intro e
    simpa [consRep,nilRep] using congrArg (fun y => y.rep 0) e
  have h := searchEq (fun i => LNTH i (LCONS (LCONS a r) x) = some LNIL) 0
    (by simp [nthHead,ne]) (by simp)
  unfold LFLATTEN
  rw [unfoldStep]
  simp [h,nthHead,LHD,llist_rep,consRep,tlCons,LFLATTEN.skip]

theorem flatRow (r : llist α) (x : llist (llist α)) :
    LFLATTEN (LCONS r x) = LAPPEND r (LFLATTEN x) := by
  apply lext
  intro n
  induction n generalizing r with
  | zero =>
    rcases splitLL r with rfl|⟨a,t,rfl⟩
    · rw [flatEmpty, appendNil]
    · simp [flatCell,appendCons,consRep]
  | succ n ih =>
    rcases splitLL r with rfl|⟨a,t,rfl⟩
    · rw [flatEmpty, appendNil]
    · simp [flatCell,appendCons,consRep,ih]

theorem appAssoc (x y z : llist α) :
    LAPPEND (LAPPEND x y) z = LAPPEND x (LAPPEND y z) := by
  apply lext
  intro n
  induction n generalizing x with
  | zero =>
    rcases splitLL x with rfl|⟨a,t,rfl⟩
    · rw [appendNil, appendNil]
    · simp [appendCons,consRep]
  | succ n ih =>
    rcases splitLL x with rfl|⟨a,t,rfl⟩
    · rw [appendNil, appendNil]
    · simp [appendCons,consRep,ih]

theorem fromApp (x y : List α) :
    LAPPEND (llist.fromList x) (llist.fromList y) = llist.fromList (x ++ y) := by
  induction x with
  | nil => simp [llist.fromList,appendNil]
  | cons a x ih => simp [llist.fromList,appendCons,ih]

theorem boundFinite (x : llist α) (h : LFINITE x) : ∃ n, x.rep n = none := by
  induction h with
  | nil => exact ⟨0, nilRep _⟩
  | cons a t _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, by simp [consRep, hn]⟩

theorem boundRight (x y : llist α) (n : Nat) (h : (LAPPEND x y).rep n = none) :
    ∃ m, m ≤ n ∧ y.rep m = none := by
  induction n generalizing x with
  | zero =>
    rcases splitLL x with rfl | ⟨a,t,rfl⟩
    · exact ⟨0, Nat.le_refl _, by rwa [appendNil] at h⟩
    · simp [appendCons, consRep] at h
  | succ n ih =>
    rcases splitLL x with rfl | ⟨a,t,rfl⟩
    · exact ⟨n+1, Nat.le_refl _, by rwa [appendNil] at h⟩
    · simp [appendCons, consRep] at h
      obtain ⟨m,hm,e⟩ := ih t h
      exact ⟨m,by omega,e⟩

theorem listRepApp (x : List α) (y : llist α) (n : Nat) :
    (LAPPEND (llist.fromList x) y).rep n =
      if n < x.length then x[n]? else y.rep (n - x.length) := by
  induction x generalizing n with
  | nil => simp [llist.fromList,appendNil]
  | cons a x ih =>
    cases n <;> simp [llist.fromList,appendCons,consRep,ih]

theorem repeatRep (x : List α) (n : Nat) :
    (LREPEAT x).rep n = x[n % x.length]? := by
  let step := fun i : Nat => (x[i % x.length]?).map (fun a => (i+1,a))
  suffices ∀ i, (LUNFOLD step i).rep n = x[(i+n) % x.length]? by
    simpa [LREPEAT,step] using this 0
  induction n with
  | zero =>
    intro i
    rw [unfoldStep]
    unfold step
    cases e : x[i % x.length]? <;> simp [e,nilRep,consRep]
  | succ n ih =>
    intro i
    rw [unfoldStep]
    by_cases h : x.length = 0
    · simp [step, List.eq_nil_of_length_eq_zero h, nilRep]
    · have he := Nat.mod_lt i (Nat.pos_of_ne_zero h)
      have hs : step i = some (i+1,x[i % x.length]) := by simp [step,List.getElem?_eq_getElem he]
      rw [hs]
      simp [consRep,ih,show i+n.succ = i+1+n by omega]

open ast «namespace» mlstring

theorem evalRecName {φ : Type} (st : state φ) (env : sem_env v) (n x : mlstring) (body : exp) :
    evaluate.evaluate st env [Letrec [(n,x,body)] (Var (Short n))] =
      (st, Rval [Recclosure env [(n,x,body)] n]) := by
  rw [evaluate.evaluate]
  simp [MAP, ALL_DISTINCT]
  rw [evaluate.evaluate]
  cases env with
  | mk vs c => cases vs; simp [build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP]

end Aux.M6PartB

open Classical
namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀e. mk_inl e = Let (SOME «x») e (Con (SOME (Short «Inl»)) [Var (Short «x»)]) -/
def mk_inl (e : exp) := ast.Let (some (mlit "x")) e (Con (some (Short (mlit "Inl"))) [Var (Short (mlit "x"))])
/- HOL4: ∀e. mk_inr e = Let (SOME «x») e (Con (SOME (Short «Inr»)) [Var (Short «x»)]) -/
def mk_inr (e : exp) := ast.Let (some (mlit "x")) e (Con (some (Short (mlit "Inr"))) [Var (Short (mlit "x"))])
/- HOL4: cause_type_error = App (FromTo CharT IntT) [Lit (IntLit 0)] -/
def cause_type_error := App (FromTo CharT IntT) [Lit (IntLit 0)]
/- HOL4: ∀e. then_tyerr e = Let NONE e cause_type_error -/
def then_tyerr (e : exp) := ast.Let none e cause_type_error
mutual
/- HOL4: (∀fname e allow_fname.
     mk_single_app fname allow_fname (Raise e) = do e' <- mk_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Handle e pes) =
     do
       e' <- mk_single_app fname F e;
       pes' <- mk_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (mk_inr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     mk_single_app fname allow_fname (Lit l) = if allow_fname then SOME (mk_inr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     mk_single_app fname allow_fname (Con c es) =
     do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     mk_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (mk_inr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     mk_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (mk_inr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     mk_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- mk_single_app fname' F e; if allow_fname then SOME (mk_inr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname F e2;
       if allow_fname then SOME (mk_inr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     mk_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname allow_fname e2;
       e3' <- mk_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Mat e pes) =
     do e' <- mk_single_app fname F e; pes' <- mk_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     mk_single_app fname allow_fname (Tannot e ty) = do e' <- mk_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     mk_single_app fname allow_fname (Lannot e l) = do e' <- mk_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     mk_single_app fname allow_fname (Open path e) = SOME (if allow_fname then mk_inr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     mk_single_app fname allow_fname (Assert e sa) = SOME (if allow_fname then mk_inr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname' allow_fname e2; SOME (Let (SOME x) e1' e2') od)) ∧
  (∀recfuns fname e allow_fname.
     mk_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- mk_single_appr fname' F recfuns;
          e' <- mk_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     mk_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Raise v38,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- mk_single_app fname F arg; SOME (mk_inl arg') od else NONE
       else
         do
           arg' <- mk_single_app fname F arg;
           if allow_fname then SOME (mk_inr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e allow_fname.
     mk_single_apps fname allow_fname (e::es) =
     do e' <- mk_single_app fname allow_fname e; es' <- mk_single_apps fname allow_fname es; SOME (e'::es') od) ∧
  (∀fname allow_fname. mk_single_apps fname allow_fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     mk_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- mk_single_app fname' allow_fname e;
          pes' <- mk_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. mk_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e allow_fname.
     mk_single_appr fname allow_fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e' <- mk_single_app fname allow_fname e;
          recfun <- mk_single_appr fname allow_fname recfuns;
          SOME ((f,x,e')::recfuns)
        od)) ∧ ∀fname allow_fname. mk_single_appr fname allow_fname [] = SOME [] -/
def mk_single_app (f : Option mlstring) (a : Prop) (e : exp) : Option exp :=
  let wrap := fun y => if a then mk_inr y else y
  match e with
  | .Raise x => do return Raise (← mk_single_app f False x)
  | .Handle x ps => do return Handle (wrap (← mk_single_app f False x)) (← mk_single_appps f a ps)
  | .Lit _ | .Open .. | .Assert .. | .Ident (.Long ..) => some (wrap e)
  | .Con c xs => do return wrap (Con c (← mk_single_apps f False xs))
  | .Ident (.Short x) => if some x = f then none else some (wrap e)
  | .Fun x y => do return wrap (Fun x (← mk_single_app (if some x = f then none else f) False y))
  | .Log o x y => do return wrap (Log o (← mk_single_app f False x) (← mk_single_app f False y))
  | .If x y r => do return ast.If (← mk_single_app f False x) (← mk_single_app f a y) (← mk_single_app f a r)
  | .Mat x ps => do return Mat (← mk_single_app f False x) (← mk_single_appps f a ps)
  | .Tannot x ty => do return Tannot (← mk_single_app f a x) ty
  | .Lannot x lo => do return Lannot (← mk_single_app f a x) lo
  | .Let n x y => do return ast.Let n (← mk_single_app f False x) (← mk_single_app (if n = f then none else f) a y)
  | .Letrec rs y =>
    let g := if ∃ r ∈ rs, some r.1 = f then none else f
    do return Letrec (← mk_single_appr g False rs) (← mk_single_app g a y)
  | .App .Opapp [.Ident (.Short x), y] =>
    if some x = f then
      if a then (do return mk_inl (← mk_single_app f False y)) else none
    else do return wrap (App Opapp [Var (Short x), ← mk_single_app f False y])
  | .App o xs => do return wrap (App o (← mk_single_apps f False xs))
/- HOL4: (∀fname e allow_fname.
     mk_single_app fname allow_fname (Raise e) = do e' <- mk_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Handle e pes) =
     do
       e' <- mk_single_app fname F e;
       pes' <- mk_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (mk_inr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     mk_single_app fname allow_fname (Lit l) = if allow_fname then SOME (mk_inr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     mk_single_app fname allow_fname (Con c es) =
     do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     mk_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (mk_inr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     mk_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (mk_inr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     mk_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- mk_single_app fname' F e; if allow_fname then SOME (mk_inr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname F e2;
       if allow_fname then SOME (mk_inr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     mk_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname allow_fname e2;
       e3' <- mk_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Mat e pes) =
     do e' <- mk_single_app fname F e; pes' <- mk_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     mk_single_app fname allow_fname (Tannot e ty) = do e' <- mk_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     mk_single_app fname allow_fname (Lannot e l) = do e' <- mk_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     mk_single_app fname allow_fname (Open path e) = SOME (if allow_fname then mk_inr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     mk_single_app fname allow_fname (Assert e sa) = SOME (if allow_fname then mk_inr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname' allow_fname e2; SOME (Let (SOME x) e1' e2') od)) ∧
  (∀recfuns fname e allow_fname.
     mk_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- mk_single_appr fname' F recfuns;
          e' <- mk_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     mk_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Raise v38,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- mk_single_app fname F arg; SOME (mk_inl arg') od else NONE
       else
         do
           arg' <- mk_single_app fname F arg;
           if allow_fname then SOME (mk_inr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e allow_fname.
     mk_single_apps fname allow_fname (e::es) =
     do e' <- mk_single_app fname allow_fname e; es' <- mk_single_apps fname allow_fname es; SOME (e'::es') od) ∧
  (∀fname allow_fname. mk_single_apps fname allow_fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     mk_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- mk_single_app fname' allow_fname e;
          pes' <- mk_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. mk_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e allow_fname.
     mk_single_appr fname allow_fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e' <- mk_single_app fname allow_fname e;
          recfun <- mk_single_appr fname allow_fname recfuns;
          SOME ((f,x,e')::recfuns)
        od)) ∧ ∀fname allow_fname. mk_single_appr fname allow_fname [] = SOME [] -/
def mk_single_apps (f : Option mlstring) (a : Prop) : List exp → Option (List exp)
  | [] => some []
  | x::xs => do return (← mk_single_app f a x) :: (← mk_single_apps f a xs)
/- HOL4: (∀fname e allow_fname.
     mk_single_app fname allow_fname (Raise e) = do e' <- mk_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Handle e pes) =
     do
       e' <- mk_single_app fname F e;
       pes' <- mk_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (mk_inr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     mk_single_app fname allow_fname (Lit l) = if allow_fname then SOME (mk_inr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     mk_single_app fname allow_fname (Con c es) =
     do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     mk_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (mk_inr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     mk_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (mk_inr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     mk_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- mk_single_app fname' F e; if allow_fname then SOME (mk_inr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname F e2;
       if allow_fname then SOME (mk_inr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     mk_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname allow_fname e2;
       e3' <- mk_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Mat e pes) =
     do e' <- mk_single_app fname F e; pes' <- mk_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     mk_single_app fname allow_fname (Tannot e ty) = do e' <- mk_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     mk_single_app fname allow_fname (Lannot e l) = do e' <- mk_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     mk_single_app fname allow_fname (Open path e) = SOME (if allow_fname then mk_inr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     mk_single_app fname allow_fname (Assert e sa) = SOME (if allow_fname then mk_inr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname' allow_fname e2; SOME (Let (SOME x) e1' e2') od)) ∧
  (∀recfuns fname e allow_fname.
     mk_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- mk_single_appr fname' F recfuns;
          e' <- mk_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     mk_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Raise v38,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- mk_single_app fname F arg; SOME (mk_inl arg') od else NONE
       else
         do
           arg' <- mk_single_app fname F arg;
           if allow_fname then SOME (mk_inr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e allow_fname.
     mk_single_apps fname allow_fname (e::es) =
     do e' <- mk_single_app fname allow_fname e; es' <- mk_single_apps fname allow_fname es; SOME (e'::es') od) ∧
  (∀fname allow_fname. mk_single_apps fname allow_fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     mk_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- mk_single_app fname' allow_fname e;
          pes' <- mk_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. mk_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e allow_fname.
     mk_single_appr fname allow_fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e' <- mk_single_app fname allow_fname e;
          recfun <- mk_single_appr fname allow_fname recfuns;
          SOME ((f,x,e')::recfuns)
        od)) ∧ ∀fname allow_fname. mk_single_appr fname allow_fname [] = SOME [] -/
def mk_single_appps (f : Option mlstring) (a : Prop) : List (pat × exp) → Option (List (pat × exp))
  | [] => some []
  | (p,x)::xs =>
    let g := if ∃ n ∈ pat_bindings p, some n = f then none else f
    do return (p, ← mk_single_app g a x) :: (← mk_single_appps f a xs)
/- HOL4: (∀fname e allow_fname.
     mk_single_app fname allow_fname (Raise e) = do e' <- mk_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Handle e pes) =
     do
       e' <- mk_single_app fname F e;
       pes' <- mk_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (mk_inr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     mk_single_app fname allow_fname (Lit l) = if allow_fname then SOME (mk_inr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     mk_single_app fname allow_fname (Con c es) =
     do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     mk_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (mk_inr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     mk_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (mk_inr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     mk_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- mk_single_app fname' F e; if allow_fname then SOME (mk_inr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname F e2;
       if allow_fname then SOME (mk_inr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     mk_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- mk_single_app fname F e1;
       e2' <- mk_single_app fname allow_fname e2;
       e3' <- mk_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     mk_single_app fname allow_fname (Mat e pes) =
     do e' <- mk_single_app fname F e; pes' <- mk_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     mk_single_app fname allow_fname (Tannot e ty) = do e' <- mk_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     mk_single_app fname allow_fname (Lannot e l) = do e' <- mk_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     mk_single_app fname allow_fname (Open path e) = SOME (if allow_fname then mk_inr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     mk_single_app fname allow_fname (Assert e sa) = SOME (if allow_fname then mk_inr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     mk_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e1' <- mk_single_app fname F e1; e2' <- mk_single_app fname' allow_fname e2; SOME (Let (SOME x) e1' e2') od)) ∧
  (∀recfuns fname e allow_fname.
     mk_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- mk_single_appr fname' F recfuns;
          e' <- mk_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     mk_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Raise v38,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- mk_single_app fname F arg; SOME (mk_inl arg') od else NONE
       else
         do
           arg' <- mk_single_app fname F arg;
           if allow_fname then SOME (mk_inr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- mk_single_apps fname F es; if allow_fname then SOME (mk_inr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e allow_fname.
     mk_single_apps fname allow_fname (e::es) =
     do e' <- mk_single_app fname allow_fname e; es' <- mk_single_apps fname allow_fname es; SOME (e'::es') od) ∧
  (∀fname allow_fname. mk_single_apps fname allow_fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     mk_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- mk_single_app fname' allow_fname e;
          pes' <- mk_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. mk_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e allow_fname.
     mk_single_appr fname allow_fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e' <- mk_single_app fname allow_fname e;
          recfun <- mk_single_appr fname allow_fname recfuns;
          SOME ((f,x,e')::recfuns)
        od)) ∧ ∀fname allow_fname. mk_single_appr fname allow_fname [] = SOME [] -/
def mk_single_appr (f : Option mlstring) (a : Prop) : List (mlstring × mlstring × exp) → Option (List (mlstring × mlstring × exp))
  | [] => some []
  | (n,x,y)::rs => do
    let y' ← mk_single_app f a y
    let _ ← mk_single_appr f a rs
    return (n,x,y') :: rs
end
/- HOL4: mk_stepfun_closure env fname farg fbody =
  do
    gbody <- mk_single_app (SOME fname) T fbody;
    SOME (let benv = build_rec_env [(fname,farg,fbody)] env env.v in Closure (env with v := benv) farg gbody)
  od -/
def mk_stepfun_closure (env : sem_env v) (n x : mlstring) (y : exp) : Option v := do
  let g ← mk_single_app (some n) True y
  return Closure {env with v := build_rec_env [(n,x,y)] env env.v} x g
private def tailrecBody : List (mlstring × mlstring × exp) :=
  [((mlit "tailrec"),(mlit "f"), Fun (mlit "x") (Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))]) (Mat (Var (Short (mlit " v0"))) [(Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "x")], App Opapp [App Opapp [Var (Short (mlit "tailrec")), Var (Short (mlit "f"))], Var (Short (mlit "x"))]), (Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "y")],Var (Short (mlit "y")))])))]
/- HOL4: mk_tailrec_closure (Recclosure env [(fname,farg,fbody)] name2) =
  do
    gclosure <- mk_stepfun_closure env fname farg fbody;
    SOME
      (Closure (env with v := nsBind fname gclosure env.v) farg
         (App Opapp
            [App Opapp
               [Letrec
                  [(«tailrec»,«f»,
                    Fun «x»
                      (Let (SOME « v0») (App Opapp [Var (Short «f»); Var (Short «x»)])
                         (Mat (Var (Short « v0»))
                            [(Pcon (SOME (Short «Inl»)) [Pvar «x»],
                              App Opapp [App Opapp [Var (Short «tailrec»); Var (Short «f»)]; Var (Short «x»)]);
                             (Pcon (SOME (Short «Inr»)) [Pvar «y»],Var (Short «y»))])))] (Var (Short «tailrec»));
                Var (Short fname)]; Var (Short farg)]))
  od ∧ mk_tailrec_closure (Litv v) = NONE ∧ mk_tailrec_closure (Conv v1 v2) = NONE ∧
  mk_tailrec_closure (Closure v3 v4 v5) = NONE ∧ mk_tailrec_closure (Recclosure v6 [] v8) = NONE ∧
  mk_tailrec_closure (Recclosure v6 (v28::v32::v33) v8) = NONE ∧ mk_tailrec_closure (Loc v9 v10) = NONE ∧
  mk_tailrec_closure (Vectorv v11) = NONE ∧ mk_tailrec_closure (Env v12 v13) = NONE -/
def mk_tailrec_closure : v → Option v
  | .Recclosure env [(n,x,y)] _ => do
    let g ← mk_stepfun_closure env n x y
    return Closure {env with v := nsBind n g env.v} x
      (App Opapp [App Opapp [Letrec tailrecBody (Var (Short (mlit "tailrec"))), Var (Short n)], Var (Short x)])
  | _ => none
/- HOL4: ∀env.
    some_tailrec_clos env =
    Recclosure env
      [(«tailrec»,«f»,
        Fun «x»
          (Let (SOME « v0») (App Opapp [Var (Short «f»); Var (Short «x»)])
             (Mat (Var (Short « v0»))
                [(Pcon (SOME (Short «Inl»)) [Pvar «x»],
                  App Opapp [App Opapp [Var (Short «tailrec»); Var (Short «f»)]; Var (Short «x»)]);
                 (Pcon (SOME (Short «Inr»)) [Pvar «y»],Var (Short «y»))])))] «tailrec» -/
def some_tailrec_clos (env : sem_env v) := Recclosure env tailrecBody (mlit "tailrec")
mutual
/- HOL4: (∀fname e allow_fname.
     make_single_app fname allow_fname (Raise e) = do e' <- make_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Handle e pes) =
     do
       e' <- make_single_app fname F e;
       pes' <- make_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (then_tyerr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     make_single_app fname allow_fname (Lit l) = if allow_fname then SOME (then_tyerr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     make_single_app fname allow_fname (Con c es) =
     do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     make_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (then_tyerr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     make_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (then_tyerr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     make_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname' F e; if allow_fname then SOME (then_tyerr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname F e2;
       if allow_fname then SOME (then_tyerr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     make_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname allow_fname e2;
       e3' <- make_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Mat e pes) =
     do e' <- make_single_app fname F e; pes' <- make_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     make_single_app fname allow_fname (Tannot e ty) =
     do e' <- make_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     make_single_app fname allow_fname (Lannot e l) =
     do e' <- make_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     make_single_app fname allow_fname (Open path e) =
     SOME (if allow_fname then then_tyerr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     make_single_app fname allow_fname (Assert e sa) =
     SOME (if allow_fname then then_tyerr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- make_single_app fname F e1; e2' <- make_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e1' <- make_single_app fname F e1;
          e2' <- make_single_app fname' allow_fname e2;
          SOME (Let (SOME x) e1' e2')
        od)) ∧
  (∀recfuns fname e allow_fname.
     make_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- make_single_appr fname' recfuns;
          e' <- make_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     make_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do
           es' <- make_single_apps fname es;
           if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es')
         od
     | SOME (Raise v38,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- make_single_app fname F arg; SOME arg' od else NONE
       else
         do
           arg' <- make_single_app fname F arg;
           if allow_fname then SOME (then_tyerr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e.
     make_single_apps fname (e::es) =
     do e' <- make_single_app fname F e; es' <- make_single_apps fname es; SOME (e'::es') od) ∧
  (∀fname. make_single_apps fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     make_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- make_single_app fname' allow_fname e;
          pes' <- make_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. make_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e.
     make_single_appr fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname F e; recfun <- make_single_appr fname recfuns; SOME ((f,x,e')::recfuns) od)) ∧
  ∀fname. make_single_appr fname [] = SOME [] -/
def make_single_app (f : Option mlstring) (a : Prop) (e : exp) : Option exp :=
  let wrap := fun y => if a then then_tyerr y else y
  match e with
  | .Raise x => do return Raise (← make_single_app f False x)
  | .Handle x ps => do return Handle (wrap (← make_single_app f False x)) (← make_single_appps f a ps)
  | .Lit _ | .Open .. | .Assert .. | .Ident (.Long ..) => some (wrap e)
  | .Con c xs => do return wrap (Con c (← make_single_apps f xs))
  | .Ident (.Short x) => if some x = f then none else some (wrap e)
  | .Fun x y => do return wrap (Fun x (← make_single_app (if some x = f then none else f) False y))
  | .Log o x y => do return wrap (Log o (← make_single_app f False x) (← make_single_app f False y))
  | .If x y r => do return ast.If (← make_single_app f False x) (← make_single_app f a y) (← make_single_app f a r)
  | .Mat x ps => do return Mat (← make_single_app f False x) (← make_single_appps f a ps)
  | .Tannot x ty => do return Tannot (← make_single_app f a x) ty
  | .Lannot x lo => do return Lannot (← make_single_app f a x) lo
  | .Let n x y => do return ast.Let n (← make_single_app f False x) (← make_single_app (if n = f then none else f) a y)
  | .Letrec rs y =>
    let g := if ∃ r ∈ rs, some r.1 = f then none else f
    do return Letrec (← make_single_appr g rs) (← make_single_app g a y)
  | .App .Opapp [.Ident (.Short x), y] =>
    if some x = f then
      if a then (do return id (← make_single_app f False y)) else none
    else do return wrap (App Opapp [Var (Short x), ← make_single_app f False y])
  | .App o xs => do return wrap (App o (← make_single_apps f xs))
/- HOL4: (∀fname e allow_fname.
     make_single_app fname allow_fname (Raise e) = do e' <- make_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Handle e pes) =
     do
       e' <- make_single_app fname F e;
       pes' <- make_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (then_tyerr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     make_single_app fname allow_fname (Lit l) = if allow_fname then SOME (then_tyerr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     make_single_app fname allow_fname (Con c es) =
     do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     make_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (then_tyerr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     make_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (then_tyerr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     make_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname' F e; if allow_fname then SOME (then_tyerr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname F e2;
       if allow_fname then SOME (then_tyerr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     make_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname allow_fname e2;
       e3' <- make_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Mat e pes) =
     do e' <- make_single_app fname F e; pes' <- make_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     make_single_app fname allow_fname (Tannot e ty) =
     do e' <- make_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     make_single_app fname allow_fname (Lannot e l) =
     do e' <- make_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     make_single_app fname allow_fname (Open path e) =
     SOME (if allow_fname then then_tyerr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     make_single_app fname allow_fname (Assert e sa) =
     SOME (if allow_fname then then_tyerr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- make_single_app fname F e1; e2' <- make_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e1' <- make_single_app fname F e1;
          e2' <- make_single_app fname' allow_fname e2;
          SOME (Let (SOME x) e1' e2')
        od)) ∧
  (∀recfuns fname e allow_fname.
     make_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- make_single_appr fname' recfuns;
          e' <- make_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     make_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do
           es' <- make_single_apps fname es;
           if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es')
         od
     | SOME (Raise v38,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- make_single_app fname F arg; SOME arg' od else NONE
       else
         do
           arg' <- make_single_app fname F arg;
           if allow_fname then SOME (then_tyerr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e.
     make_single_apps fname (e::es) =
     do e' <- make_single_app fname F e; es' <- make_single_apps fname es; SOME (e'::es') od) ∧
  (∀fname. make_single_apps fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     make_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- make_single_app fname' allow_fname e;
          pes' <- make_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. make_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e.
     make_single_appr fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname F e; recfun <- make_single_appr fname recfuns; SOME ((f,x,e')::recfuns) od)) ∧
  ∀fname. make_single_appr fname [] = SOME [] -/
def make_single_apps (f : Option mlstring) : List exp → Option (List exp)
  | [] => some []
  | x::xs => do return (← make_single_app f False x) :: (← make_single_apps f xs)
/- HOL4: (∀fname e allow_fname.
     make_single_app fname allow_fname (Raise e) = do e' <- make_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Handle e pes) =
     do
       e' <- make_single_app fname F e;
       pes' <- make_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (then_tyerr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     make_single_app fname allow_fname (Lit l) = if allow_fname then SOME (then_tyerr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     make_single_app fname allow_fname (Con c es) =
     do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     make_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (then_tyerr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     make_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (then_tyerr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     make_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname' F e; if allow_fname then SOME (then_tyerr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname F e2;
       if allow_fname then SOME (then_tyerr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     make_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname allow_fname e2;
       e3' <- make_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Mat e pes) =
     do e' <- make_single_app fname F e; pes' <- make_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     make_single_app fname allow_fname (Tannot e ty) =
     do e' <- make_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     make_single_app fname allow_fname (Lannot e l) =
     do e' <- make_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     make_single_app fname allow_fname (Open path e) =
     SOME (if allow_fname then then_tyerr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     make_single_app fname allow_fname (Assert e sa) =
     SOME (if allow_fname then then_tyerr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- make_single_app fname F e1; e2' <- make_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e1' <- make_single_app fname F e1;
          e2' <- make_single_app fname' allow_fname e2;
          SOME (Let (SOME x) e1' e2')
        od)) ∧
  (∀recfuns fname e allow_fname.
     make_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- make_single_appr fname' recfuns;
          e' <- make_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     make_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do
           es' <- make_single_apps fname es;
           if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es')
         od
     | SOME (Raise v38,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- make_single_app fname F arg; SOME arg' od else NONE
       else
         do
           arg' <- make_single_app fname F arg;
           if allow_fname then SOME (then_tyerr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e.
     make_single_apps fname (e::es) =
     do e' <- make_single_app fname F e; es' <- make_single_apps fname es; SOME (e'::es') od) ∧
  (∀fname. make_single_apps fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     make_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- make_single_app fname' allow_fname e;
          pes' <- make_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. make_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e.
     make_single_appr fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname F e; recfun <- make_single_appr fname recfuns; SOME ((f,x,e')::recfuns) od)) ∧
  ∀fname. make_single_appr fname [] = SOME [] -/
def make_single_appps (f : Option mlstring) (a : Prop) : List (pat × exp) → Option (List (pat × exp))
  | [] => some []
  | (p,x)::xs =>
    let g := if ∃ n ∈ pat_bindings p, some n = f then none else f
    do return (p, ← make_single_app g a x) :: (← make_single_appps f a xs)
/- HOL4: (∀fname e allow_fname.
     make_single_app fname allow_fname (Raise e) = do e' <- make_single_app fname F e; SOME (Raise e') od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Handle e pes) =
     do
       e' <- make_single_app fname F e;
       pes' <- make_single_appps fname allow_fname pes;
       if allow_fname then SOME (Handle (then_tyerr e') pes') else SOME (Handle e' pes')
     od) ∧
  (∀l fname allow_fname.
     make_single_app fname allow_fname (Lit l) = if allow_fname then SOME (then_tyerr (Lit l)) else SOME (Lit l)) ∧
  (∀fname es c allow_fname.
     make_single_app fname allow_fname (Con c es) =
     do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (Con c es')) else SOME (Con c es') od) ∧
  (∀v fname allow_fname.
     make_single_app fname allow_fname (Var (Short v)) =
     if SOME v = fname then NONE else if allow_fname then SOME (then_tyerr (Var (Short v))) else SOME (Var (Short v))) ∧
  (∀v78 v77 fname allow_fname.
     make_single_app fname allow_fname (Var (Long v77 v78)) =
     if allow_fname then SOME (then_tyerr (Var (Long v77 v78))) else SOME (Var (Long v77 v78))) ∧
  (∀x fname e allow_fname.
     make_single_app fname allow_fname (Fun x e) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname' F e; if allow_fname then SOME (then_tyerr (Fun x e')) else SOME (Fun x e') od)) ∧
  (∀lop fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Log lop e1 e2) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname F e2;
       if allow_fname then SOME (then_tyerr (Log lop e1' e2')) else SOME (Log lop e1' e2')
     od) ∧
  (∀fname e3 e2 e1 allow_fname.
     make_single_app fname allow_fname (If e1 e2 e3) =
     do
       e1' <- make_single_app fname F e1;
       e2' <- make_single_app fname allow_fname e2;
       e3' <- make_single_app fname allow_fname e3;
       SOME (If e1' e2' e3')
     od) ∧
  (∀pes fname e allow_fname.
     make_single_app fname allow_fname (Mat e pes) =
     do e' <- make_single_app fname F e; pes' <- make_single_appps fname allow_fname pes; SOME (Mat e' pes') od) ∧
  (∀ty fname e allow_fname.
     make_single_app fname allow_fname (Tannot e ty) =
     do e' <- make_single_app fname allow_fname e; SOME (Tannot e' ty) od) ∧
  (∀l fname e allow_fname.
     make_single_app fname allow_fname (Lannot e l) =
     do e' <- make_single_app fname allow_fname e; SOME (Lannot e' l) od) ∧
  (∀path fname e allow_fname.
     make_single_app fname allow_fname (Open path e) =
     SOME (if allow_fname then then_tyerr (Open path e) else Open path e)) ∧
  (∀sa fname e allow_fname.
     make_single_app fname allow_fname (Assert e sa) =
     SOME (if allow_fname then then_tyerr (Assert e sa) else Assert e sa)) ∧
  (∀fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let NONE e1 e2) =
     do e1' <- make_single_app fname F e1; e2' <- make_single_app fname allow_fname e2; SOME (Let NONE e1' e2') od) ∧
  (∀x fname e2 e1 allow_fname.
     make_single_app fname allow_fname (Let (SOME x) e1 e2) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do
          e1' <- make_single_app fname F e1;
          e2' <- make_single_app fname' allow_fname e2;
          SOME (Let (SOME x) e1' e2')
        od)) ∧
  (∀recfuns fname e allow_fname.
     make_single_app fname allow_fname (Letrec recfuns e) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (MAP FST recfuns) then NONE else fname
      in
        do
          recfuns' <- make_single_appr fname' recfuns;
          e' <- make_single_app fname' allow_fname e;
          SOME (Letrec recfuns' e')
        od)) ∧
  (∀op fname es allow_fname.
     make_single_app fname allow_fname (App op es) =
     case dest_opapp (App op es) of
       NONE =>
         do
           es' <- make_single_apps fname es;
           if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es')
         od
     | SOME (Raise v38,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Handle v39 v40,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lit v41,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Con v42 v43,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[]) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Short f),[arg]) =>
       if SOME f = fname then if allow_fname then do arg' <- make_single_app fname F arg; SOME arg' od else NONE
       else
         do
           arg' <- make_single_app fname F arg;
           if allow_fname then SOME (then_tyerr (App op [Var (Short f); arg'])) else SOME (App op [Var (Short f); arg'])
         od
     | SOME (Var (Short f),arg::v82::v83) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Var (Long v74 v75),v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Fun v45 v46,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (App v47 v48,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Log v49 v50 v51,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (If v52 v53 v54,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Mat v55 v56,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Let v57 v58 v59,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Letrec v60 v61,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Tannot v62 v63,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Lannot v64 v65,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Open v66 v67,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od
     | SOME (Assert v68 v69,v5) =>
       do es' <- make_single_apps fname es; if allow_fname then SOME (then_tyerr (App op es')) else SOME (App op es') od) ∧
  (∀fname es e.
     make_single_apps fname (e::es) =
     do e' <- make_single_app fname F e; es' <- make_single_apps fname es; SOME (e'::es') od) ∧
  (∀fname. make_single_apps fname [] = SOME []) ∧
  (∀pes p fname e allow_fname.
     make_single_appps fname allow_fname ((p,e)::pes) =
     (let
        fname' = if EXISTS ($= fname ∘ SOME) (pat_bindings p) then NONE else fname
      in
        do
          e' <- make_single_app fname' allow_fname e;
          pes' <- make_single_appps fname allow_fname pes;
          SOME ((p,e')::pes')
        od)) ∧ (∀fname allow_fname. make_single_appps fname allow_fname [] = SOME []) ∧
  (∀x recfuns fname f e.
     make_single_appr fname ((f,x,e)::recfuns) =
     (let
        fname' = if SOME x = fname then NONE else fname
      in
        do e' <- make_single_app fname F e; recfun <- make_single_appr fname recfuns; SOME ((f,x,e')::recfuns) od)) ∧
  ∀fname. make_single_appr fname [] = SOME [] -/
def make_single_appr (f : Option mlstring) : List (mlstring × mlstring × exp) → Option (List (mlstring × mlstring × exp))
  | [] => some []
  | (n,x,y)::rs => do
    let y' ← make_single_app f False y
    let _ ← make_single_appr f rs
    return (n,x,y') :: rs
end
/- HOL4: ∀env fname farg fbody.
    make_stepfun_closure env fname farg fbody =
    do
      gbody <- make_single_app (SOME fname) T fbody;
      SOME (let benv = build_rec_env [(fname,farg,fbody)] env env.v in Closure (env with v := benv) farg gbody)
    od -/
def make_stepfun_closure (env : sem_env v) (n x : mlstring) (y : exp) : Option v := do
  let g ← make_single_app (some n) True y
  return Closure {env with v := build_rec_env [(n,x,y)] env env.v} x g
private def repeatBody : List (mlstring × mlstring × exp) :=
  [((mlit "repeat"),(mlit "f"), Fun (mlit "x") (Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))]) (App Opapp [App Opapp [Var (Short (mlit "repeat")), Var (Short (mlit "f"))], Var (Short (mlit " v0"))])))]
/- HOL4: make_repeat_closure (Recclosure env [(fname,farg,fbody)] name2) =
  do
    gclosure <- make_stepfun_closure env fname farg fbody;
    SOME
      (Closure (env with v := nsBind fname gclosure env.v) farg
         (App Opapp
            [App Opapp
               [Letrec
                  [(«repeat»,«f»,
                    Fun «x»
                      (Let (SOME « v0») (App Opapp [Var (Short «f»); Var (Short «x»)])
                         (App Opapp [App Opapp [Var (Short «repeat»); Var (Short «f»)]; Var (Short « v0»)])))]
                  (Var (Short «repeat»)); Var (Short fname)]; Var (Short farg)]))
  od ∧ make_repeat_closure (Litv v) = NONE ∧ make_repeat_closure (Conv v1 v2) = NONE ∧
  make_repeat_closure (Closure v3 v4 v5) = NONE ∧ make_repeat_closure (Recclosure v6 [] v8) = NONE ∧
  make_repeat_closure (Recclosure v6 (v28::v32::v33) v8) = NONE ∧ make_repeat_closure (Loc v9 v10) = NONE ∧
  make_repeat_closure (Vectorv v11) = NONE ∧ make_repeat_closure (Env v12 v13) = NONE -/
def make_repeat_closure : v → Option v
  | .Recclosure env [(n,x,y)] _ => do
    let g ← make_stepfun_closure env n x y
    return Closure {env with v := nsBind n g env.v} x
      (App Opapp [App Opapp [Letrec repeatBody (Var (Short (mlit "repeat"))), Var (Short n)], Var (Short x)])
  | _ => none
/- HOL4: ∀env.
    some_repeat_clos env =
    Recclosure env
      [(«repeat»,«f»,
        Fun «x»
          (Let (SOME « v0») (App Opapp [Var (Short «f»); Var (Short «x»)])
             (App Opapp [App Opapp [Var (Short «repeat»); Var (Short «f»)]; Var (Short « v0»)])))] «repeat» -/
def some_repeat_clos (env : sem_env v) := Recclosure env repeatBody (mlit "repeat")
/- HOL4: mk_inr_res (Rval vs) = Rval (MAP (λv. Conv (SOME (TypeStamp «Inr» 4 1)) [v]) vs) ∧ mk_inr_res (Rerr v2) = Rerr v2 -/
def mk_inr_res : result (List v) α → result (List v) α
  | .Rval xs => Rval (xs.map fun y => Conv (some (TypeStamp (mlit "Inr") 4 1)) [y])
  | .Rerr e => Rerr e
/- HOL4: dest_inr_v (Conv (SOME (TypeStamp txt n pos')) [v]) = (if txt = «Inr» ∧ n = 4 ∧ pos' = 1 then SOME v else NONE) ∧
  dest_inr_v (Litv v1) = NONE ∧ dest_inr_v (Conv v2 []) = NONE ∧ dest_inr_v (Conv NONE (v29::v30)) = NONE ∧
  dest_inr_v (Conv (SOME (TypeStamp v35 v36 v37)) (v29::v43::v44)) = NONE ∧
  dest_inr_v (Conv (SOME (ExnStamp v38)) (v29::v30)) = NONE ∧ dest_inr_v (Closure v4 v5 v6) = NONE ∧
  dest_inr_v (Recclosure v7 v8 v9) = NONE ∧ dest_inr_v (Loc v10 v11) = NONE ∧ dest_inr_v (Vectorv v12) = NONE ∧
  dest_inr_v (Env v13 v14) = NONE -/
def dest_inr_v : v → Option v
  | .Conv (some (.TypeStamp s 4 1)) [x] => if s = mlit "Inr" then some x else none
  | _ => none
/- HOL4: mk_inl_res (Rval vs) = Rval (MAP (λv. Conv (SOME (TypeStamp «Inl» 4 0)) [v]) vs) ∧ mk_inl_res (Rerr v2) = Rerr v2 -/
def mk_inl_res : result (List v) α → result (List v) α
  | .Rval xs => Rval (xs.map fun y => Conv (some (TypeStamp (mlit "Inl") 4 0)) [y])
  | .Rerr e => Rerr e
/- HOL4: dest_inl_v (Conv (SOME (TypeStamp txt n pos')) [v]) = (if txt = «Inl» ∧ n = 4 ∧ pos' = 0 then SOME v else NONE) ∧
  dest_inl_v (Litv v1) = NONE ∧ dest_inl_v (Conv v2 []) = NONE ∧ dest_inl_v (Conv NONE (v29::v30)) = NONE ∧
  dest_inl_v (Conv (SOME (TypeStamp v35 v36 v37)) (v29::v43::v44)) = NONE ∧
  dest_inl_v (Conv (SOME (ExnStamp v38)) (v29::v30)) = NONE ∧ dest_inl_v (Closure v4 v5 v6) = NONE ∧
  dest_inl_v (Recclosure v7 v8 v9) = NONE ∧ dest_inl_v (Loc v10 v11) = NONE ∧ dest_inl_v (Vectorv v12) = NONE ∧
  dest_inl_v (Env v13 v14) = NONE -/
def dest_inl_v : v → Option v
  | .Conv (some (.TypeStamp s 4 0)) [x] => if s = mlit "Inl" then some x else none
  | _ => none
/- HOL4: mk_tyerr_res (Rerr e) = Rerr e ∧ mk_tyerr_res (Rval v) = Rerr (Rabort Rtype_error) -/
def mk_tyerr_res : result α β → result γ β
  | .Rerr e => Rerr e
  | .Rval _ => Rerr (Rabort Rtype_error)
/- HOL4: ∀states st i. get_index st states i = if i = 0 then (i,st) else (i,states (get_index st states (i − 1))) -/
def get_index (s : α) (f : Nat × α → α) : Nat → Nat × α
  | 0 => (0,s)
  | n+1 => (n+1, f (get_index s f n))
/- HOL4: ∀ns proj parts. limited_parts ns (proj,parts) ⇔ ns = FLAT (MAP FST parts) -/
def limited_parts (ns : List mlstring) (p : cfHeapsBase.ffi_proj φ) := ns = (p.2.map Prod.fst).flatten
/- HOL4: ∀R. (∀x. llist_upto R x x) ∧ (∀x y. R x y ⇒ llist_upto R x y) ∧
      (∀x y z. llist_upto R x y ∧ llist_upto R y z ⇒ llist_upto R x z) ∧
      ∀x y z. llist_upto R x y ⇒ llist_upto R (z ++ₗ x) (z ++ₗ y) -/
inductive llist_upto (R : llist α → llist α → Prop) : llist α → llist α → Prop
  | refl x : llist_upto R x x
  | base {x y} : R x y → llist_upto R x y
  | trans {x y z} : llist_upto R x y → llist_upto R y z → llist_upto R x z
  | append {x y} (z) : llist_upto R x y → llist_upto R (LAPPEND z x) (LAPPEND z y)
/- HOL4: (∀st fv env. partially_evaluates_to fv env st [] ⇔ T) ∧
  ∀st r fv env e2 e1.
    partially_evaluates_to fv env st ((e1,e2)::r) ⇔
    case evaluate st env [e1] of
      (st',Rval v1) =>
        (∃v. dest_inr_v (HD v1) = SOME v ∧ evaluate st env [e2] = (st',Rval [v]) ∧ partially_evaluates_to fv env st' r) ∨
        ∃v st'' res.
          dest_inl_v (HD v1) = SOME v ∧ evaluate st env [e2] = (st'',res) ∧
          case do_opapp [fv; v] of
            NONE => res = Rerr (Rabort Rtype_error)
          | SOME (env',e3) =>
            if st'.clock = 0 then st'' = st' ∧ res = Rerr (Rabort Rtimeout_error)
            else
              evaluate (dec_clock st') env' [e3] = (st'',res) ∧
              case res of Rval v2 => partially_evaluates_to fv env st'' r | Rerr v3 => T
    | (st',Rerr v9) => evaluate st env [e2] = (st',Rerr v9) -/
def partially_evaluates_to (fv : v) (env : sem_env v) (st : state φ) : List (exp × exp) → Prop
  | [] => True
  | (x,y) :: rest =>
    match evaluate st env [x] with
    | (s, .Rval xs) =>
      (∃ u, dest_inr_v (HD xs) = some u ∧ evaluate st env [y] = (s,Rval [u]) ∧ partially_evaluates_to fv env s rest) ∨
      ∃ u s'' res, dest_inl_v (HD xs) = some u ∧ evaluate st env [y] = (s'',res) ∧
        match do_opapp [fv,u] with
        | none => res = Rerr (Rabort Rtype_error)
        | some (env',e) =>
          if s.clock = 0 then s'' = s ∧ res = Rerr (Rabort Rtimeout_error)
          else evaluate (dec_clock s) env' [e] = (s'',res) ∧ (match res with | .Rval _ => partially_evaluates_to fv env s'' rest | _ => True)
    | (s, .Rerr e) => evaluate st env [y] = (s,Rerr e)
/- HOL4: ∀fv mv err_v env st pr1 pr2.
    partially_evaluates_to_match fv mv err_v env st (pr1,pr2) ⇔
    case evaluate_match st env mv pr1 err_v of
      (st',Rval v1) =>
        (∃v. dest_inr_v (HD v1) = SOME v ∧ evaluate_match st env mv pr2 err_v = (st',Rval [v])) ∨
        ∃v st'' res.
          dest_inl_v (HD v1) = SOME v ∧ evaluate_match st env mv pr2 err_v = (st'',res) ∧
          case do_opapp [fv; v] of
            NONE => res = Rerr (Rabort Rtype_error)
          | SOME (env',e3) =>
            if st'.clock = 0 then st'' = st' ∧ res = Rerr (Rabort Rtimeout_error)
            else evaluate (dec_clock st') env' [e3] = (st'',res)
    | (st',Rerr v7) => evaluate_match st env mv pr2 err_v = (st',Rerr v7) -/
def partially_evaluates_to_match (fv mv err : v) (env : sem_env v) (st : state φ) : (List (pat × exp) × List (pat × exp)) → Prop
  | (x,y) =>
    match evaluate_match st env mv x err with
    | (s, .Rval xs) =>
      (∃ u, dest_inr_v (HD xs) = some u ∧ evaluate_match st env mv y err = (s,Rval [u])) ∨
      ∃ u s'' res, dest_inl_v (HD xs) = some u ∧ evaluate_match st env mv y err = (s'',res) ∧
        match do_opapp [fv,u] with
        | none => res = Rerr (Rabort Rtype_error)
        | some (env',e) =>
          if s.clock = 0 then s'' = s ∧ res = Rerr (Rabort Rtimeout_error)
          else evaluate (dec_clock s) env' [e] = (s'',res)
    | (s, .Rerr e) => evaluate_match st env mv y err = (s,Rerr e)
/- HOL4: ∀fv env st e1 e2.
    part_evaluates_to fv env st (e1,e2) ⇔
    case evaluate st env [e1] of
      (st',Rval v1) =>
        ∃st'' res.
          evaluate st env [e2] = (st'',res) ∧
          case do_opapp [fv; HD v1] of
            NONE => res = Rerr (Rabort Rtype_error)
          | SOME (env',e3) =>
            if st'.clock = 0 then st'' = st' ∧ res = Rerr (Rabort Rtimeout_error)
            else evaluate (dec_clock st') env' [e3] = (st'',res)
    | (st',Rerr (Rraise v8)) => evaluate st env [e2] = (st',Rerr (Rraise v8))
    | (st',Rerr (Rabort Rtype_error)) => ∃res. evaluate st env [e2] = (st',res)
    | (st',Rerr (Rabort Rtimeout_error)) => evaluate st env [e2] = (st',Rerr (Rabort Rtimeout_error))
    | (st',Rerr (Rabort (Rffi_error v11))) => evaluate st env [e2] = (st',Rerr (Rabort (Rffi_error v11))) -/
def part_evaluates_to (fv : v) (env : sem_env v) (st : state φ) : exp × exp → Prop
  | (x,y) =>
    match evaluate st env [x] with
    | (s, .Rval xs) =>
      ∃ s'' res, evaluate st env [y] = (s'',res) ∧
        match do_opapp [fv,HD xs] with
        | none => res = Rerr (Rabort Rtype_error)
        | some (env',e) =>
          if s.clock = 0 then s'' = s ∧ res = Rerr (Rabort Rtimeout_error)
          else evaluate (dec_clock s) env' [e] = (s'',res)
    | (s, .Rerr (.Rabort .Rtype_error)) => ∃ res, evaluate st env [y] = (s,res)
    | (s, .Rerr e) => evaluate st env [y] = (s,Rerr e)
/- HOL4: ∀fv mv err_v env st pr1 pr2.
    part_evaluates_to_match fv mv err_v env st (pr1,pr2) ⇔
    case evaluate_match st env mv pr1 err_v of
      (st',Rval v1) =>
        ∃st'' res.
          evaluate_match st env mv pr2 err_v = (st'',res) ∧
          case do_opapp [fv; HD v1] of
            NONE => res = Rerr (Rabort Rtype_error)
          | SOME (env',e3) =>
            if st'.clock = 0 then st'' = st' ∧ res = Rerr (Rabort Rtimeout_error)
            else evaluate (dec_clock st') env' [e3] = (st'',res)
    | (st',Rerr (Rraise v8)) => evaluate_match st env mv pr2 err_v = (st',Rerr (Rraise v8))
    | (st',Rerr (Rabort Rtype_error)) => ∃res. evaluate_match st env mv pr2 err_v = (st',res)
    | (st',Rerr (Rabort Rtimeout_error)) => evaluate_match st env mv pr2 err_v = (st',Rerr (Rabort Rtimeout_error))
    | (st',Rerr (Rabort (Rffi_error v11))) => evaluate_match st env mv pr2 err_v = (st',Rerr (Rabort (Rffi_error v11))) -/
def part_evaluates_to_match (fv mv err : v) (env : sem_env v) (st : state φ) : (List (pat × exp) × List (pat × exp)) → Prop
  | (x,y) =>
    match evaluate_match st env mv x err with
    | (s, .Rval xs) =>
      ∃ s'' res, evaluate_match st env mv y err = (s'',res) ∧
        match do_opapp [fv,HD xs] with
        | none => res = Rerr (Rabort Rtype_error)
        | some (env',e) =>
          if s.clock = 0 then s'' = s ∧ res = Rerr (Rabort Rtimeout_error)
          else evaluate (dec_clock s) env' [e] = (s'',res)
    | (s, .Rerr (.Rabort .Rtype_error)) => ∃ res, evaluate_match st env mv y err = (s,res)
    | (s, .Rerr e) => evaluate_match st env mv y err = (s,Rerr e)
/- HOL4: repeat_v =
  Recclosure (merge_env std_prelude_env_26 init_env)
    [(«repeat»,«f»,
      Fun «x»
        (Let (SOME « v0») (App Opapp [Var (Short «f»); Var (Short «x»)])
           (App Opapp [App Opapp [Var (Short «repeat»); Var (Short «f»)]; Var (Short « v0»)])))] «repeat» -/
def repeat_v : v :=
  Recclosure (merge_env std_prelude_env_26 init_env) [((mlit "repeat"),(mlit "f"), ast.Fun (mlit "x") (ast.Let (some (mlit " v0")) (ast.App Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "x"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "repeat")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit " v0"))])))] (mlit "repeat")
/- HOL4: cfDiv_env = write «repeat» repeat_v std_prelude_env_26 -/
def cfDiv_env : sem_env v :=
  write (mlit "repeat") repeat_v std_prelude_env_26


open cfHeapsBase cfApp cfStore cfNormalise set_sep

/- HOL4: $POSTd Q r h <=> ?io1. r = Div io1 /\ Q io1 /\ emp h -/
theorem POSTd_eq (Q : llist ffi.io_event → Prop) (r : res) (h : heap) :
    POSTd Q r h ↔ ∃ io1, r = cfHeapsBase.Div io1 ∧ Q io1 ∧ emp h := by
  cases r <;> simp [POSTd, POST, set_sep.cond, emp, and_comm]

/- HOL4: !tm f arg. dest_opapp tm = SOME(f,arg)
   ==> list_size exp_size arg < exp_size tm -/
theorem dest_opapp_exp_size :
    ∀ tm f arg, dest_opapp tm = some (f, arg) → list_size exp_size arg < exp_size tm := by
  have hadd (l : List exp) (x : exp) :
      list_size exp_size (l ++ [x]) = list_size exp_size l + 1 + exp_size x := by
    induction l with
    | nil => simp [list_size]
    | cons a l ih => rw [List.cons_append,list_size,ih,list_size]; omega
  intro tm
  induction tm using dest_opapp.induct with
  | case1 a b h =>
    intro f l he
    rw [dest_opapp,h] at he
    cases he
    rw [show exp_size (App Opapp [a,b]) =
      1 + (op_size Opapp + (1 + exp_size a + (1 + exp_size b + 0))) from rfl]
    simp only [list_size]; omega
  | case2 a b g xs h ih =>
    intro f l he
    rw [dest_opapp,h] at he
    cases he
    have := ih _ _ h
    rw [hadd,show exp_size (App Opapp [a,b]) =
      1 + (op_size Opapp + (1 + exp_size a + (1 + exp_size b + 0))) from rfl]
    omega
  | case3 e h =>
    intro f l he
    rw [dest_opapp] at he
    contradiction
    exact h

/- HOL4: dest_opapp(exp) = SOME(f,[])
   ==> F -/
theorem dest_opapp_eq_nil_IMP (e f : exp) : dest_opapp e = some (f, []) → False := by
  intro h
  unfold dest_opapp at h
  split at h
  · split at h <;> simp at h
  · contradiction

/- HOL4: dest_opapp(App op exps) = SOME(f,[arg])
   ==> op = Opapp /\ exps = [f;arg] -/
theorem dest_opapp_eq_single_IMP (op : ast.op) (exps : List exp) (f arg : exp) :
    dest_opapp (App op exps) = some (f, [arg]) → op = Opapp ∧ exps = [f, arg] := by
  intro h
  unfold dest_opapp at h
  split at h
  · split at h
    · simp_all
    · rename_i g xs he
      cases xs with
      | nil => exact False.elim (dest_opapp_eq_nil_IMP _ _ he)
      | cons a xs => simp at h
  · contradiction

/- HOL4: !funs env env' fname.
    EVERY (λx. fname ≠ x) (MAP FST funs)
    ==>
    nsLookup(build_rec_env funs env' env.v) (Short fname) =
    nsLookup env.v (Short fname) -/
theorem nsLookup_build_rec_env_fresh :
    ∀ (funs : List (varN × varN × exp)) (env env' : sem_env v) fname,
      EVERY (fun x => fname ≠ x) (List.map Prod.fst funs) →
      nsLookup (build_rec_env funs env' env.v) (Short fname) = nsLookup env.v (Short fname) := by
  intro funs env env' fname
  unfold build_rec_env FOLDR
  generalize funs = fs at * 
  suffices ∀ l : List (varN × varN × exp), EVERY (fun x => fname ≠ x) (l.map Prod.fst) →
      nsLookup (l.foldr (fun (f,_,_) e => nsBind f (Recclosure env' fs f) e) env.v)
        (Short fname) = nsLookup env.v (Short fname) from this fs
  intro l
  induction l with
  | nil => intros; rfl
  | cons x xs ih =>
    obtain ⟨k,a,b⟩ := x
    rintro ⟨hn,h⟩
    rw [List.foldr_cons, ← ih h]
    generalize xs.foldr _ _ = t
    cases t
    simp [nsBind, nsLookup, ALOOKUP, show k ≠ fname from Ne.symm hn]

/- HOL4: !l fname.
    EVERY (λx. fname ≠ x) (MAP FST l)
    ==>
    nsLookup(alist_to_ns l) (Short fname) = NONE -/
theorem nsLookup_alist_to_ns_fresh :
    ∀ (l : List (α × β)) (fname : α),
      EVERY (fun x => fname ≠ x) (List.map Prod.fst l) →
      nsLookup (alist_to_ns (m := γ) l) (Short fname) = none := by
  intro l fname
  change EVERY _ _ → ALOOKUP l fname = none
  induction l with
  | nil => intros; rfl
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    rintro ⟨hn,h⟩
    rw [ALOOKUP, if_neg (Ne.symm hn)]
    exact ih h

/- HOL4: (!fname allow_fname e e'. mk_single_app fname allow_fname e = SOME e'
               /\ allow_fname = F ==> e = e') /\
   (!fname allow_fname es es'. mk_single_apps fname allow_fname es = SOME es'
               /\ allow_fname = F ==> es = es') /\
   (!fname allow_fname pes pes'. mk_single_appps fname allow_fname pes = SOME pes'
                /\ allow_fname = F ==> pes = pes') /\
   (!fname allow_fname recfuns recfuns'. mk_single_appr fname allow_fname recfuns = SOME recfuns'
                /\ allow_fname = F ==> recfuns = recfuns') -/
theorem mk_single_app_F_unchanged_gen :
    (∀ fname allow_fname e e', mk_single_app fname allow_fname e = some e' ∧
      allow_fname = False → e = e') ∧
    (∀ fname allow_fname es es', mk_single_apps fname allow_fname es = some es' ∧
      allow_fname = False → es = es') ∧
    (∀ fname allow_fname pes pes', mk_single_appps fname allow_fname pes = some pes' ∧
      allow_fname = False → pes = pes') ∧
    (∀ fname allow_fname recfuns recfuns', mk_single_appr fname allow_fname recfuns = some recfuns' ∧
      allow_fname = False → recfuns = recfuns') := by
  suffices h : (∀ f a e t, mk_single_app f a e = some t ∧ a = False → e = t) ∧
      (∀ f a e t, mk_single_appr f a e = some t ∧ a = False → e = t) ∧
      (∀ f a e t, mk_single_apps f a e = some t ∧ a = False → e = t) ∧
      (∀ f a e t, mk_single_appps f a e = some t ∧ a = False → e = t) from
    ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
  apply mk_single_app.mutual_induct
  all_goals
    intros
    simp only [*, if_false, mk_single_app, mk_single_apps, mk_single_appps, mk_single_appr,
      bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at * <;> grind

/- HOL4: (∀fname e e'. mk_single_app fname F e = SOME e' ⇒ e = e') ∧
  (∀fname es es'. mk_single_apps fname F es = SOME es' ⇒ es = es') ∧
  (∀fname pes pes'. mk_single_appps fname F pes = SOME pes' ⇒ pes = pes') ∧
  ∀fname recfuns recfuns'. mk_single_appr fname F recfuns = SOME recfuns' ⇒ recfuns = recfuns' -/
theorem mk_single_app_F_unchanged :
    (∀ fname e e', mk_single_app fname False e = some e' → e = e') ∧
    (∀ fname es es', mk_single_apps fname False es = some es' → es = es') ∧
    (∀ fname pes pes', mk_single_appps fname False pes = some pes' → pes = pes') ∧
    (∀ fname recfuns recfuns', mk_single_appr fname False recfuns = some recfuns' → recfuns = recfuns') := by
  obtain ⟨h1,h2,h3,h4⟩ := mk_single_app_F_unchanged_gen
  exact ⟨fun f e t h => h1 f False e t ⟨h,rfl⟩,
    fun f e t h => h2 f False e t ⟨h,rfl⟩,
    fun f e t h => h3 f False e t ⟨h,rfl⟩,
    fun f e t h => h4 f False e t ⟨h,rfl⟩⟩

/- HOL4: !e1 v. dest_inr_v e1 = SOME v ==> e1 = Conv (SOME (TypeStamp «Inr» 4 1)) [v] -/
theorem dest_inr_v_IMP : ∀ e1 w, dest_inr_v e1 = some w →
    e1 = Conv (some (TypeStamp (mlit "Inr") 4 1)) [w] := by
  intro e w h
  unfold dest_inr_v at h
  split at h
  · split at h <;> simp_all
  · contradiction

/- HOL4: !e1 v. dest_inl_v e1 = SOME v ==> e1 = Conv (SOME (TypeStamp «Inl» 4 0)) [v] -/
theorem dest_inl_v_IMP : ∀ e1 w, dest_inl_v e1 = some w →
    e1 = Conv (some (TypeStamp (mlit "Inl") 4 0)) [w] := by
  intro e w h
  unfold dest_inl_v at h
  split at h
  · split at h <;> simp_all
  · contradiction

/- HOL4: do_con_check env.c (SOME (Short «Inl»)) 1 = T /\
    (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v]))
    ==> evaluate st env [mk_inl e] =
        case evaluate st env [e] of
            (st,Rval v) => (st,mk_inl_res(Rval v))
          | (st,rerr) => (st,rerr) -/
theorem evaluate_inl (env : sem_env v) (st : state φ) (e : exp) :
    do_con_check env.c (some (Short (mlit "Inl"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) →
    evaluate st env [mk_inl e] = (match evaluate st env [e] with
      | (s, .Rval vs) => (s, mk_inl_res (Rval vs))
      | (s, err) => (s, err)) := by
  rintro ⟨hc,hb⟩
  unfold mk_inl
  rw [evaluate, (fix_clock_evaluate _ _ _ []).1]
  generalize he : evaluate st env [e] = z
  obtain ⟨t,r⟩ := z
  cases r with
  | Rerr err => rfl
  | Rval vs =>
    obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
    simp only
    rw [evaluate]
    simp only [LENGTH, List.length_cons, List.length_nil, hc, ↓reduceIte,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
    rw [evaluate]
    cases env with
    | mk vs c =>
      cases vs
      simp [nsOptBind,nsBind,nsLookup,ALOOKUP,HD,hb,mk_inl_res]

/- HOL4: !env const v consname stamp n.
  (∀v. build_conv env (SOME const) [v] =
   SOME (Conv (SOME stamp) [v])) /\
  do_con_check env (SOME const) n
  ==> nsLookup env const = SOME(n,stamp) -/
theorem build_conv_check_IMP_nsLookup :
    ∀ env c (_v : α) (_consname : β) stamp n,
      (∀ w, build_conv env (some c) [w] = some (Conv (some stamp) [w])) ∧
      do_con_check env (some c) n → nsLookup env c = some (n, stamp) := by
  rintro env c a b st n ⟨h, hc⟩
  specialize h (Conv none [])
  cases he : nsLookup env c with
  | none => simp [do_con_check, he] at hc
  | some pair =>
    obtain ⟨k, t⟩ := pair
    simp [do_con_check, build_conv, he] at hc h
    simp [hc, h]

/- HOL4: do_con_check env.c (SOME (Short «Inl»)) 1 = T /\
    (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
    evaluate st env [e] = (st',res)
    ==> evaluate st env [mk_inl e] = (st',mk_inl_res res) -/
theorem evaluate_IMP_inl (env : sem_env v) (st : state φ) (e : exp) (st' : state φ) (res : result (List v) v) :
    do_con_check env.c (some (Short (mlit "Inl"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    evaluate st env [e] = (st', res) →
    evaluate st env [mk_inl e] = (st', mk_inl_res res) := by
  rintro ⟨hc,hb,he⟩
  rw [evaluate_inl env st e ⟨hc,hb⟩, he]
  cases res <;> rfl

/- HOL4: do_con_check env.c (SOME (Short «Inr»)) 1 = T /\
    (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    ==> evaluate st env [mk_inr e] =
        case evaluate st env [e] of
            (st,Rval v) => (st,mk_inr_res(Rval v))
          | (st,rerr) => (st,rerr) -/
theorem evaluate_inr (env : sem_env v) (st : state φ) (e : exp) :
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) →
    evaluate st env [mk_inr e] = (match evaluate st env [e] with
      | (s, .Rval vs) => (s, mk_inr_res (Rval vs))
      | (s, err) => (s, err)) := by
  rintro ⟨hc,hb⟩
  unfold mk_inr
  rw [evaluate, (fix_clock_evaluate _ _ _ []).1]
  generalize he : evaluate st env [e] = z
  obtain ⟨t,r⟩ := z
  cases r with
  | Rerr err => rfl
  | Rval vs =>
    obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
    simp only
    rw [evaluate]
    simp only [LENGTH, List.length_cons, List.length_nil, hc, ↓reduceIte,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append]
    rw [evaluate]
    cases env with
    | mk vs c =>
      cases vs
      simp [nsOptBind,nsBind,nsLookup,ALOOKUP,HD,hb,mk_inr_res]

/- HOL4: do_con_check env.c (SOME (Short «Inr»)) 1 = T /\
    (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
    evaluate ^st env [e] = (st',res)
    ==> evaluate st env [mk_inr e] = (st',mk_inr_res res) -/
theorem evaluate_IMP_inr (env : sem_env v) (st : state φ) (e : exp) (st' : state φ) (res : result (List v) v) :
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    evaluate st env [e] = (st', res) →
    evaluate st env [mk_inr e] = (st', mk_inr_res res) := by
  rintro ⟨hc,hb,he⟩
  rw [evaluate_inr env st e ⟨hc,hb⟩, he]
  cases res <;> rfl

/- HOL4: !pes x b pes'.
    mk_single_appps x b pes = SOME pes' ==>
    MAP FST pes = MAP FST pes' -/
theorem mk_single_appps_MAP_FST :
    ∀ pes x b pes', mk_single_appps x b pes = some pes' →
      List.map Prod.fst pes = List.map Prod.fst pes' := by
  intro pes x b
  induction pes with
  | nil => simp [mk_single_appps]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    intro ys h
    rw [mk_single_appps] at h
    simp only [bind, Option.bind, pure] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i zs hzs
    dsimp only at h
    cases h
    simp [ih zs hzs]

/- HOL4: (!^st env es es'. mk_single_apps NONE T es = SOME es'
    /\ do_con_check env.c (SOME (Short «Inr»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    ==> evaluate st env es'
        = case evaluate st env es of
           (st',res) => (st', mk_inr_res res)
   ) /\
   (!^st env v pes err_v pes'. mk_single_appps NONE T pes = SOME pes'
    /\ do_con_check env.c (SOME (Short «Inr»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    ==> evaluate_match st env v pes' err_v
        = case evaluate_match st env v pes err_v of
           (st',res) => (st', mk_inr_res res)
   ) -/
theorem mk_single_app_NONE_evaluate :
    (∀ (st : state φ) (env : sem_env v) es es',
    mk_single_apps none True es = some es' ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) →
    evaluate st env es' =
      (match evaluate st env es with | (s, r) => (s, mk_inr_res r))) ∧
    (∀ (st : state φ) (env : sem_env v) w pes err_v pes',
    mk_single_appps none True pes = some pes' ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) →
    evaluate_match st env w pes' err_v =
      (match evaluate_match st env w pes err_v with | (s, r) => (s, mk_inr_res r))) := by
  let OK (env : sem_env v) := do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w]))
  have wrap (s : state φ) (env : sem_env v) (e : exp) (ok : OK env) :
      evaluate.evaluate s env [mk_inr e] =
        (match evaluate.evaluate s env [e] with | (t,r) => (t,mk_inr_res r)) := by
    rw [evaluate_inr _ _ _ ok]
    generalize evaluate.evaluate s env [e] = z
    obtain ⟨_,r⟩ := z
    cases r <;> rfl
  suffices h : (∀ fname allow_fname e e' (st : state φ) (env : sem_env v),
      mk_single_app fname allow_fname e = some e' ∧ allow_fname ∧
      fname = none ∧ OK env →
      evaluate.evaluate st env [e'] =
        (match evaluate.evaluate st env [e] with | (s, r) => (s, mk_inr_res r))) ∧
    (∀ fname a recfuns recfuns', mk_single_appr fname a recfuns = some recfuns' → True) ∧
    (∀ fname a es es', mk_single_apps fname a es = some es' → True) ∧
    (∀ fname allow_fname pes pes' (st : state φ) (env : sem_env v) w err_v,
      mk_single_appps fname allow_fname pes = some pes' ∧ allow_fname ∧
      fname = none ∧ OK env →
      evaluate_match st env w pes' err_v =
        (match evaluate_match st env w pes err_v with | (s, r) => (s, mk_inr_res r))) by
    constructor
    · intro s env es
      induction es generalizing s with
      | nil =>
        rintro es' ⟨he,_⟩
        simp [mk_single_apps] at he
        subst es'
        rw [evaluate.evaluate]
        rfl
      | cons a es ih =>
        rintro es' ⟨he,ok⟩
        simp only [mk_single_apps,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
        obtain ⟨a',ha,t,ht,rfl⟩ := he
        rw [evaluateProps.evaluate_cons, evaluateProps.evaluate_cons _ _ a es,
          h.1 _ _ _ _ s env ⟨ha,trivial,rfl,ok⟩]
        generalize evaluate.evaluate s env [a] = z
        obtain ⟨s',r⟩ := z
        cases r with
        | Rerr => rfl
        | Rval vs =>
          simp only [mk_inr_res]
          rw [ih s' t ⟨ht,ok⟩]
          generalize evaluate.evaluate s' env es = q
          obtain ⟨_,r'⟩ := q
          cases r' <;> simp [mk_inr_res]
    · rintro s env w ps err ps' ⟨hp,ok⟩
      exact h.2.2.2 _ _ _ _ s env w err ⟨hp,trivial,rfl,ok⟩
  obtain ⟨same,ls,_,rs⟩ := mk_single_app_F_unchanged
  apply mk_single_app.mutual_induct
  all_goals
    intros
    try trivial
  all_goals
    rename_i h
    obtain ⟨he,ha,hf,ok⟩ := h
    try contradiction
  all_goals
    subst_vars
    simp only [mk_single_app,mk_single_appps,ha,if_true,if_false,
      reduceCtorEq, bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq] at he
    repeat' first | contradiction | (obtain ⟨_,_,he⟩ := he)
  all_goals
    try subst_vars
    try rfl
  all_goals
    try exact wrap _ _ _ ok
  all_goals
    try
      apply Eq.trans (wrap _ _ _ ok)
      congr 2
      grind
  case case1 =>
    rename_i _ h
    rw [← same _ _ _ h,evaluate.evaluate]
    split <;> rfl
  case case2 =>
    rename_i ih _ h _ hp
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate.eq_5,evaluate.evaluate.eq_5,
      (fix_clock_evaluate _ _ _ []).1,(fix_clock_evaluate _ _ _ []).1,wrap _ _ _ ok,
      MAP,MAP,← mk_single_appps_MAP_FST _ _ _ _ hp]
    generalize evaluate.evaluate _ _ [_] = z
    obtain ⟨st,r⟩ := z
    cases r with
    | Rval => rfl
    | Rerr err =>
      cases err with
      | Rabort => rfl
      | Rraise =>
        simp only [mk_inr_res]
        split
        · exact ih _ _ _ _ _ ⟨hp,trivial,rfl,ok⟩
        · rfl
  case case12 =>
    rename_i _ h _ hy _ hz
    rw [← same _ _ _ h,evaluate.evaluate.eq_11,evaluate.evaluate.eq_11,
      (fix_clock_evaluate _ _ _ []).1]
    split
    · rename_i t xs he
      by_cases h1 : HD xs = Boolv True
      · simp only [do_if]; grind
      by_cases h2 : HD xs = Boolv False
      · simp only [do_if]; grind
      · unfold do_if; rw [if_neg h1,if_neg h2,if_neg h1,if_neg h2]; rfl
    · rfl
  case case13 =>
    rename_i _ h _ hp
    rw [← same _ _ _ h,evaluate.evaluate.eq_12,evaluate.evaluate.eq_12,
      (fix_clock_evaluate _ _ _ []).1, MAP,MAP,← mk_single_appps_MAP_FST _ _ _ _ hp]
    split
    · split
      · grind
      · rfl
    · rfl
  case case14 => rw [evaluate.evaluate,evaluate.evaluate]; grind
  case case15 => rw [evaluate.evaluate,evaluate.evaluate]; grind
  case case16 =>
    unfold OK at *
    rename_i _ h _ hy
    rw [← same _ _ _ h,evaluate.evaluate,evaluate.evaluate,
      (fix_clock_evaluate _ _ _ []).1]
    split
    · grind
    · rfl
  case case17 =>
    unfold OK at *
    rename_i _ h _ hy
    rw [← rs _ _ _ h,evaluate.evaluate,evaluate.evaluate]
    split
    · grind
    · rfl
  case case22 => rw [evaluate_match]; rfl
  case case23 =>
    unfold OK at *
    simp only [ite_self, and_false, exists_false] at *
    rw [evaluate_match,evaluate_match]
    split
    · split <;> first | rfl | grind
    · rfl

/- HOL4: (!^st env e e'. mk_single_app NONE T e = SOME e'
    /\ do_con_check env.c (SOME (Short «Inr»)) 1
    /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    ==> evaluate st env [e']
        = case evaluate st env [e] of
           (st',res) => (st', mk_inr_res res)
   ) -/
theorem mk_single_app_NONE_evaluate_single :
    ∀ (st : state φ) (env : sem_env v) e e',
    mk_single_app none True e = some e' ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) →
    evaluate st env [e'] =
      (match evaluate st env [e] with | (s, r) => (s, mk_inr_res r)) := by
  rintro s env e e' ⟨h,hc,hb⟩
  apply mk_single_app_NONE_evaluate.1
  exact ⟨by rw [mk_single_apps, h, mk_single_apps]; rfl, eq_true hc,hb⟩

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

def callStep (s : state φ) (fv u : v) :=
  match do_opapp [fv,u] with
  | none => (s, Rerr (Rabort Rtype_error))
  | some (env,e) =>
    if s.clock = 0 then (s, Rerr (Rabort Rtimeout_error))
    else evaluate.evaluate (dec_clock s) env [e]

def simStep (done : result (List v) v → result (List v) v) (next : v → v)
    (fv : v) (a b : state φ × result (List v) v) :=
  a = (b.1, done b.2) ∨ ∃ s u, a = (s,Rval [next u]) ∧ b = callStep s fv u

def boundF (f : Option mlstring) (env : sem_env v) (fv : v) :=
  ∀ n, f = some n → nsLookup env.v (Short n) = some fv

theorem freshEvery {xs : List mlstring} {n : mlstring} (h : n ∉ xs) :
    EVERY (fun x => n ≠ x) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    exact ⟨h.1,ih h.2⟩

theorem boundLet {f env fv} (h : boundF f env fv) (n : Option mlstring) (u : v) :
    boundF (if n = f then none else f) {env with v := nsOptBind n u env.v} fv := by
  intro m hm
  split at hm
  · contradiction
  · rename_i hn
    subst f
    specialize h m rfl
    cases n with
    | none => exact h
    | some k =>
      cases env with
      | mk vs c => cases vs; simpa [nsOptBind, nsLookup, nsBind, ALOOKUP, show k ≠ m by simpa using hn] using h

theorem boundRec {f env fv} (h : boundF f env fv) (rs : List (varN × varN × exp)) :
    boundF (if ∃ r ∈ rs, some r.1 = f then none else f)
      {env with v := build_rec_env rs env env.v} fv := by
  intro m hm
  split at hm
  · contradiction
  · rename_i hn
    subst f
    rw [show ({env with v := build_rec_env rs env env.v} : sem_env v).v = _ from rfl,
      nsLookup_build_rec_env_fresh rs env env m (freshEvery (by simpa using hn))]
    exact h m rfl

theorem boundPat {f env fv} (h : boundF f env fv) {p x refs vs}
    (hp : pmatch env.c refs p x [] = Match vs) :
    boundF (if ∃ n ∈ pat_bindings p, some n = f then none else f)
      {env with v := nsAppend (alist_to_ns vs) env.v} fv := by
  intro m hm
  split at hm
  · contradiction
  · rename_i hn
    subst f
    obtain ⟨l,rfl,hl⟩ := Aux.pmatch_ext _ _ _ _ _ _ hp
    have hf : m ∉ l.map Prod.fst := by unfold MAP at hl; rw [hl]; simpa using hn
    specialize h m rfl
    rw [List.append_nil]
    clear hl hp hn
    induction l with
    | nil => cases env with | mk vs c => cases vs; exact h
    | cons b l ih =>
      obtain ⟨a,b⟩ := b
      simp only [List.map_cons,List.mem_cons,not_or] at hf
      specialize ih hf.2
      cases env with
      | mk vs c => cases vs; simpa [nsLookup,nsAppend,alist_to_ns,ALOOKUP,Ne.symm hf.1] using ih

theorem runVarApp (s : state φ) (env : sem_env v) (n : mlstring) (fv : v) (y : exp)
    (hl : nsLookup env.v (Short n) = some fv) :
    evaluate.evaluate s env [App Opapp [Var (Short n),y]] =
    match evaluate.evaluate s env [y] with
    | (t,Rval vs) => callStep t fv (HD vs)
    | (t,Rerr err) => (t,Rerr err) := by
  rw [evaluate.evaluate.eq_9, (fix_clock_evaluate _ _ _ []).1,
    show REVERSE [Var (Short n),y] = [y,Var (Short n)] from rfl, evaluateProps.evaluate_cons]
  generalize he : evaluate.evaluate s env [y] = z
  obtain ⟨t,r⟩ := z
  cases r with
  | Rerr => rfl
  | Rval vs =>
    obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
    have hv : evaluate.evaluate t env [Var (Short n)] = (t,Rval [fv]) := by
      rw [evaluate.evaluate,hl]
    simp only [if_true]
    rw [hv]
    simp only
    unfold callStep
    rw [show REVERSE ([x] ++ [fv]) = [fv,x] from rfl]
    simp only [HD]; cases do_opapp [fv,x] <;> rfl

def tagsOK (env : sem_env v) :=
  (do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    ∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
  (do_con_check env.c (some (Short (mlit "Inl"))) 1 = True ∧
    ∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w]))

def leftTag (w : v) := Conv (some (TypeStamp (mlit "Inl") 4 0)) [w]

theorem simTail :
    (∀ f a e e' (s : state φ) env fv, mk_single_app f a e = some e' → a →
      boundF f env fv → tagsOK env →
      simStep mk_inr_res leftTag fv (evaluate.evaluate s env [e']) (evaluate.evaluate s env [e])) ∧
    (∀ f a rs rs', mk_single_appr f a rs = some rs' → True) ∧
    (∀ f a es es', mk_single_apps f a es = some es' → True) ∧
    (∀ f a ps ps' (s : state φ) env fv w err, mk_single_appps f a ps = some ps' → a →
      boundF f env fv → tagsOK env →
      simStep mk_inr_res leftTag fv (evaluate_match s env w ps' err) (evaluate_match s env w ps err)) := by
  have wrap (s : state φ) (env : sem_env v) (e : exp) (ok : tagsOK env) :
      evaluate.evaluate s env [mk_inr e] =
      ((evaluate.evaluate s env [e]).1,mk_inr_res (evaluate.evaluate s env [e]).2) := by
    rw [evaluate_inr _ _ _ ok.1]
    generalize evaluate.evaluate s env [e] = z
    obtain ⟨_,r⟩ := z
    cases r <;> rfl
  obtain ⟨same,ls,_,rs⟩ := mk_single_app_F_unchanged
  apply mk_single_app.mutual_induct
  all_goals
    intros
    try trivial
  all_goals
    rename_i he ha hl ok
    try contradiction

    simp only [mk_single_app,mk_single_appps,ha,if_true,
      reduceCtorEq, bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
    repeat' first | contradiction | (obtain ⟨_,_,he⟩ := he)
  all_goals
    try subst_vars
    try exact Or.inl (wrap _ _ _ ok)
    try
      apply Or.inl
      rw [wrap _ _ _ ok]
      congr 4 <;> grind
  case case9 =>
    split at he <;> try contradiction
    cases he
    exact Or.inl (wrap _ _ _ ok)
  case case20 =>
    split at he <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨_,h,rfl⟩ := he
    rw [← same _ _ _ h]
    exact Or.inl (wrap _ _ _ ok)
  case case1 =>
    rename_i _ h
    rw [← same _ _ _ h,evaluate.evaluate]
    split <;> exact Or.inl rfl
  case case2 =>
    rename_i ih _ _ _ _ h _ hp
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate.eq_5,evaluate.evaluate.eq_5,
      (fix_clock_evaluate _ _ _ []).1,(fix_clock_evaluate _ _ _ []).1,wrap _ _ _ ok,
      MAP,MAP,← mk_single_appps_MAP_FST _ _ _ _ hp]
    generalize evaluate.evaluate _ _ [_] = z
    obtain ⟨st,r⟩ := z
    cases r with
    | Rval => exact Or.inl rfl
    | Rerr err =>
      cases err with
      | Rabort => exact Or.inl rfl
      | Rraise =>
        simp only [mk_inr_res]
        split
        · exact ih _ _ _ _ _ _ hp trivial hl ok
        · exact Or.inl rfl
  case case12 =>
    rename_i iy iz _ _ _ _ h _ hy _ hz
    rw [eq_true ha] at iy iz
    rw [← same _ _ _ h,evaluate.evaluate.eq_11,evaluate.evaluate.eq_11,
      (fix_clock_evaluate _ _ _ []).1]
    split
    · rename_i t xs he
      by_cases h1 : HD xs = Boolv True
      · unfold do_if; rw [if_pos h1,if_pos h1]; exact iy _ _ _ _ hy trivial hl ok
      by_cases h2 : HD xs = Boolv False
      · unfold do_if; rw [if_neg h1,if_pos h2,if_neg h1,if_pos h2]; exact iz _ _ _ _ hz trivial hl ok
      · unfold do_if; rw [if_neg h1,if_neg h2,if_neg h1,if_neg h2]; exact Or.inl rfl
    · exact Or.inl rfl
  case case13 =>
    rename_i ih _ _ _ _ h _ hp
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate.eq_12,evaluate.evaluate.eq_12,
      (fix_clock_evaluate _ _ _ []).1, MAP,MAP,← mk_single_appps_MAP_FST _ _ _ _ hp]
    split
    · split
      · exact ih _ _ _ _ _ _ hp trivial hl ok
      · exact Or.inl rfl
    · exact Or.inl rfl
  case case14 =>
    rename_i ih _ _ _ _ h
    rw [eq_true ha] at ih
    rw [evaluate.evaluate,evaluate.evaluate]
    exact ih _ _ _ _ h trivial hl ok
  case case15 =>
    rename_i ih _ _ _ _ h
    rw [eq_true ha] at ih
    rw [evaluate.evaluate,evaluate.evaluate]
    exact ih _ _ _ _ h trivial hl ok
  case case16 =>
    rename_i ih _ _ _ _ h _ hy
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate,evaluate.evaluate,(fix_clock_evaluate _ _ _ []).1]
    split
    · exact ih _ _ _ _ hy trivial (boundLet hl _ _) ok
    · exact Or.inl rfl
  case case17 =>
    rename_i ih _ _ _ _ h _ hy
    rw [eq_true ha] at ih
    rw [← rs _ _ _ h,evaluate.evaluate,evaluate.evaluate]
    split
    · exact ih _ _ _ _ hy trivial (boundRec hl _) ok
    · exact Or.inl rfl
  case case18 =>
    rename_i _ h
    rw [← same _ _ _ h,runVarApp _ _ _ _ _ (hl _ rfl),evaluate_inl _ _ _ ok.2]
    generalize he : evaluate.evaluate _ _ [_] = z
    obtain ⟨t,r⟩ := z
    cases r with
    | Rerr => exact Or.inl rfl
    | Rval vs =>
      obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
      exact Or.inr ⟨t,x,rfl,rfl⟩
  case case22 => rw [evaluate_match]; exact Or.inl rfl
  case case23 =>
    rename_i ix is _ _ _ _ _ _ hx _ hs
    rw [eq_true ha] at ix is
    rw [evaluate_match,evaluate_match]
    split
    · split
      · exact is _ _ _ _ _ _ hs trivial hl ok
      · exact Or.inl rfl
      · rename_i hp
        exact ix _ _ _ _ hx trivial (boundPat hl hp) ok
    · exact Or.inl rfl

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (!^st env es es' fname fv. mk_single_apps (SOME fname) T es = SOME es'
    /\ do_con_check env.c (SOME (Short «Inr»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    /\ do_con_check env.c (SOME (Short «Inl»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v]))
    /\ nsLookup env.v (Short fname) = SOME fv
    ==> partially_evaluates_to fv env st (ZIP(es',es))
   ) /\
   (!^st env v pes err_v pes' fname fv. mk_single_appps (SOME fname) T pes = SOME pes'
    /\ do_con_check env.c (SOME (Short «Inr»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    /\ do_con_check env.c (SOME (Short «Inl»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v]))
    /\ nsLookup env.v (Short fname) = SOME fv
    ==> partially_evaluates_to_match fv v err_v env st (pes',pes)
   ) -/
theorem mk_single_app_evaluate :
    (∀ (st : state φ) (env : sem_env v) es es' fname fv,
    mk_single_apps (some fname) True es = some es' ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    nsLookup env.v (Short fname) = some fv →
    partially_evaluates_to fv env st (ZIP (es', es))) ∧
    (∀ (st : state φ) (env : sem_env v) w pes err_v pes' fname fv,
    mk_single_appps (some fname) True pes = some pes' ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    nsLookup env.v (Short fname) = some fv →
    partially_evaluates_to_match fv w err_v env st (pes', pes)) := by
  constructor
  · intro s env es
    induction es generalizing s with
    | nil =>
      rintro es' fname fv ⟨he,_⟩
      simp [mk_single_apps] at he
      subst es'
      simp [ZIP,partially_evaluates_to]
    | cons a es ih =>
      rintro es' fname fv ⟨he,hr,hb,hl,hc,hf⟩
      simp only [mk_single_apps,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
      obtain ⟨a',ha,t,ht,rfl⟩ := he
      have h := simTail.1 _ _ _ _ s env fv ha trivial
        (by rintro n hn; cases hn; exact hf) ⟨⟨hr,hb⟩,hl,hc⟩
      have rest := fun z => ih z t fname fv ⟨ht,hr,hb,hl,hc,hf⟩
      rw [ZIP,partially_evaluates_to]
      rcases h with h | ⟨u,y,h,g⟩
      · rw [h]
        generalize he : evaluate.evaluate s env [a] = z
        obtain ⟨u,r⟩ := z
        cases r with
        | Rerr => rfl
        | Rval vs =>
          obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
          exact Or.inl ⟨x,by simp [HD,dest_inr_v],rfl,rest u⟩
      · rw [h,g]
        refine Or.inr ⟨y,_,_,by simp [leftTag,HD,dest_inl_v],rfl,?_⟩
        cases do_opapp [fv,y] with
        | none => rfl
        | some z =>
          obtain ⟨e,b⟩ := z
          simp only
          split
          · exact ⟨rfl,rfl⟩
          · exact ⟨rfl,by split <;> first | apply rest | trivial⟩
  · rintro s env w ps err ps' fname fv ⟨hp,hr,hb,hl,hc,hf⟩
    have h := simTail.2.2.2 _ _ _ _ s env fv w err hp trivial
      (by rintro n hn; cases hn; exact hf) ⟨⟨hr,hb⟩,hl,hc⟩
    rw [partially_evaluates_to_match]
    rcases h with h | ⟨u,y,h,g⟩
    · rw [h]
      generalize he : evaluate_match s env w ps err = z
      obtain ⟨u,r⟩ := z
      cases r with
      | Rerr => rfl
      | Rval vs =>
        have len := evaluateProps.evaluate_length.2.1 _ _ _ _ _ _ _ he
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
        exact Or.inl ⟨x,by simp [HD,dest_inr_v],rfl⟩
    · rw [h,g]
      refine Or.inr ⟨y,_,_,by simp [leftTag,HD,dest_inl_v],rfl,?_⟩
      cases do_opapp [fv,y] with
      | none => rfl
      | some z =>
        obtain ⟨e,b⟩ := z
        simp only
        split
        · exact ⟨rfl,rfl⟩
        · rfl

/- HOL4: !^st env e e' fname fv. mk_single_app (SOME fname) T e = SOME e'
    /\ do_con_check env.c (SOME (Short «Inr»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
    /\ do_con_check env.c (SOME (Short «Inl»)) 1 = T
    /\ (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v]))
    /\ nsLookup env.v (Short fname) = SOME fv
    ==> partially_evaluates_to fv env st [(e',e)] -/
theorem mk_single_app_evaluate_single :
    ∀ (st : state φ) (env : sem_env v) e e' fname fv,
    mk_single_app (some fname) True e = some e' ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 = True ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    nsLookup env.v (Short fname) = some fv →
    partially_evaluates_to fv env st [(e', e)] := by
  rintro s env e e' fname fv ⟨h,hc,hb,hd,hf,hl⟩
  rw [show [(e',e)] = ZIP ([e'],[e]) by simp [ZIP]]
  apply mk_single_app_evaluate.1 s env [e] [e'] fname fv
  exact ⟨by rw [mk_single_apps,h,mk_single_apps]; rfl,hc,hb,hd,hf,hl⟩

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

def loopName (b : Bool) := if b then mlit "tailrec" else mlit "repeat"
def jump (b : Bool) (n : mlstring) :=
  App Opapp [App Opapp [Var (Short (loopName b)), Var (Short (mlit "f"))], Var (Short n)]
def branch (b : Bool) :=
  if b then
    Mat (Var (Short (mlit " v0")))
      [(Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "x")],jump true (mlit "x")),
       (Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "y")],Var (Short (mlit "y")))]
  else jump false (mlit " v0")
def loopCode (b : Bool) :=
  ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))]) (branch b)
def loopFuns (b : Bool) := [(loopName b,mlit "f",Fun (mlit "x") (loopCode b))]
def loopEnv (b : Bool) (base : sem_env v) (vs : env_val) (f w : v) : sem_env v :=
  {base with v := nsBind (mlit "x") w (nsBind (mlit "f") f (build_rec_env (loopFuns b) base vs))}
def runLoop (b : Bool) (base : sem_env v) (vs : env_val) (f w : v) (s : state φ) :=
  evaluate.evaluate s (loopEnv b base vs f w) [loopCode b]
def afterJump (b : Bool) (base : sem_env v) (f w : v) (s : state φ) :=
  if s.clock < 2 then ({s with clock := 0},Rerr (Rabort Rtimeout_error))
  else runLoop b base base.v f w {s with clock := s.clock - 2}

theorem appArg (s : state φ) (e : sem_env v) (fn : exp) (n : mlstring) (u : v)
    (h : nsLookup e.v (Short n) = some u) :
    evaluate.evaluate s e [App Opapp [fn,Var (Short n)]] =
    match evaluate.evaluate s e [fn] with
    | (t,Rval vs) => callStep t (HD vs) u
    | (t,Rerr err) => (t,Rerr err) := by
  have hv : evaluate.evaluate s e [Var (Short n)] = (s,Rval [u]) := by rw [evaluate.evaluate,h]
  rw [evaluate.evaluate.eq_9, (fix_clock_evaluate _ _ _ []).1,
    show REVERSE [fn,Var (Short n)] = [Var (Short n),fn] from rfl, evaluateProps.evaluate_cons,hv]
  simp only [if_true]
  generalize he : evaluate.evaluate s e [fn] = z
  obtain ⟨t,r⟩ := z
  cases r with
  | Rerr => rfl
  | Rval vs =>
    obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
    simp only [callStep,HD]
    rw [show REVERSE ([u] ++ [x]) = [x,u] from rfl]
    cases do_opapp [x,u] <;> rfl

theorem runPair (b : Bool) (base e : sem_env v) (s : state φ) (fn : exp)
    (m n : mlstring) (f w : v)
    (hr : evaluate.evaluate s e [fn] = (s,Rval [Recclosure base (loopFuns b) (loopName b)]))
    (hf : nsLookup e.v (Short m) = some f) (hw : nsLookup e.v (Short n) = some w) :
    evaluate.evaluate s e [App Opapp [App Opapp [fn,Var (Short m)],Var (Short n)]] =
    afterJump b base f w s := by
  rw [appArg _ _ _ _ _ hw,appArg _ _ _ _ _ hf,hr]
  simp only [HD,callStep,do_opapp,loopFuns,MAP,ALL_DISTINCT,List.map_cons,List.map_nil,
    List.not_mem_nil,not_false_eq_true,and_self,find_recfun,if_true]
  unfold afterJump
  by_cases h : s.clock = 0
  · rw [if_pos h]
    rw [if_pos (by omega),show ({s with clock := 0} : state φ) = s by rw [← h]]
  · rw [if_neg h,evaluate.evaluate.eq_8]
    simp only
    split
    · rename_i h'
      simp only [dec_clock] at h'
      rw [if_pos (by omega)]
      simp only [dec_clock,h']
    · rename_i h'
      simp only [dec_clock] at h'
      rw [if_neg (by omega)]
      simp only [dec_clock,Nat.sub_sub]; rfl

def stepEnv (b : Bool) (base : sem_env v) (vs : env_val) (f w u : v) : sem_env v :=
  {base with v := nsBind (mlit " v0") u (loopEnv b base vs f w).v}

theorem loopStep (b : Bool) (base : sem_env v) (vs : env_val) (f w : v) (s : state φ) :
    runLoop b base vs f w s =
    match callStep s f w with
    | (t,Rval us) => evaluate.evaluate t (stepEnv b base vs f w (HD us)) [branch b]
    | (t,Rerr err) => (t,Rerr err) := by
  have hx : nsLookup (loopEnv b base vs f w).v (Short (mlit "x")) = some w := by
    cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP]
  have hf : nsLookup (loopEnv b base vs f w).v (Short (mlit "f")) = some f := by
    cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP,show mlit "x" ≠ mlit "f" by (intro he; cases he)]
  unfold runLoop loopCode
  rw [evaluate.evaluate.eq_13,(fix_clock_evaluate _ _ _ []).1,runVarApp _ _ _ _ _ hf,evaluate.evaluate,hx]
  simp only [HD]
  cases callStep s f w with
  | mk t r => cases r <;> rfl

def rightTag (u : v) := Conv (some (TypeStamp (mlit "Inr") 4 1)) [u]
def tagged (b : Bool) (u : v) := if b then leftTag u else u

theorem branchNext (b : Bool) (base : sem_env v) (vs : env_val) (f w u : v) (s : state φ)
    (h : b = true → tagsOK base) :
    evaluate.evaluate s (stepEnv b base vs f w (tagged b u)) [branch b] = afterJump b base f u s := by
  cases b
  · apply runPair
    · rw [evaluate.evaluate]
      cases vs; simp [stepEnv,loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP,loopName,
        show mlit " v0" ≠ mlit "repeat" by (intro he; cases he),show mlit "x" ≠ mlit "repeat" by (intro he; cases he),
        show mlit "f" ≠ mlit "repeat" by (intro he; cases he)]
    · cases vs; simp [stepEnv,loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP,
        show mlit " v0" ≠ mlit "f" by (intro he; cases he),show mlit "x" ≠ mlit "f" by (intro he; cases he)]
    · cases vs; simp [stepEnv,loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP,tagged]
  · specialize h rfl
    have hr := build_conv_check_IMP_nsLookup base.c _ () () _ _ ⟨h.1.2,of_eq_true h.1.1⟩
    have hl := build_conv_check_IMP_nsLookup base.c _ () () _ _ ⟨h.2.2,of_eq_true h.2.1⟩
    have hv : nsLookup (stepEnv true base vs f w (tagged true u)).v (Short (mlit " v0")) =
        some (leftTag u) := by
      cases vs; simp [stepEnv,loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP,tagged]
    simp only [branch,if_true]
    rw [evaluate.evaluate.eq_12,(fix_clock_evaluate _ _ _ []).1,evaluate.evaluate,hv]
    simp [stepEnv,HD,MAP,leftTag,can_pmatch_all,pmatch,pmatch_list,hr,hl,same_type,same_ctor,LENGTH,
      evaluate_match,pat_bindings,pats_bindings,ALL_DISTINCT]
    apply runPair
    · rw [evaluate.evaluate]
      cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP,loopName,
        show mlit " v0" ≠ mlit "tailrec" by (intro he; cases he),show mlit "x" ≠ mlit "tailrec" by (intro he; cases he),
        show mlit "f" ≠ mlit "tailrec" by (intro he; cases he)]
    · cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP,
        show mlit " v0" ≠ mlit "f" by (intro he; cases he),show mlit "x" ≠ mlit "f" by (intro he; cases he)]
    · cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP]

theorem branchDone (base : sem_env v) (vs : env_val) (f w u : v) (s : state φ)
    (h : tagsOK base) :
    evaluate.evaluate s (stepEnv true base vs f w (rightTag u)) [branch true] = (s,Rval [u]) := by
    have hr := build_conv_check_IMP_nsLookup base.c _ () () _ _ ⟨h.1.2,of_eq_true h.1.1⟩
    have hl := build_conv_check_IMP_nsLookup base.c _ () () _ _ ⟨h.2.2,of_eq_true h.2.1⟩
    have hv : nsLookup (stepEnv true base vs f w (rightTag u)).v (Short (mlit " v0")) =
        some (rightTag u) := by
      cases vs; simp [stepEnv,loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP]
    simp only [branch,if_true]
    rw [evaluate.evaluate.eq_12,(fix_clock_evaluate _ _ _ []).1,evaluate.evaluate,hv]
    simp [stepEnv,HD,MAP,rightTag,can_pmatch_all,pmatch,pmatch_list,hr,hl,same_type,same_ctor,LENGTH,
      evaluate_match,pat_bindings,pats_bindings,ALL_DISTINCT]
    rw [evaluate.evaluate]
    cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP]

structure LoopData where
  b : Bool
  env : sem_env v
  n : mlstring
  a : mlstring
  src : exp
  dst : exp
  x : v

namespace LoopData
def recFn (d : LoopData) := Recclosure d.env [(d.n,d.a,d.src)] d.n
def clos (d : LoopData) := Closure {d.env with v := nsBind d.n d.recFn d.env.v} d.a d.dst
def base (d : LoopData) : sem_env v :=
  {d.env with v := nsBind d.a d.x (nsBind d.n d.clos d.env.v)}
def localEnv (d : LoopData) (w : v) : sem_env v :=
  {d.env with v := nsBind d.a w (nsBind d.n d.recFn d.env.v)}
def srcRun (d : LoopData) (w : v) (s : state φ) (k : Nat) :=
  evaluate_ck k s (d.localEnv w) [d.src]
def dstRun (d : LoopData) (vs : env_val) (w : v) (s : state φ) (k : Nat) :=
  runLoop d.b d.base vs d.clos w {s with clock := k}
def done (d : LoopData) (r : result (List v) v) :=
  if d.b then mk_inr_res r else mk_tyerr_res r
def finish (d : LoopData) (r : result (List v) v) : result (List v) v :=
  if d.b then r else mk_tyerr_res r
def valid (d : LoopData) (φ : Type) :=
  (d.b = true → tagsOK d.env) ∧
  ∀ w (s : state φ), simStep d.done (tagged d.b) d.recFn
    (evaluate.evaluate s (d.localEnv w) [d.dst]) (evaluate.evaluate s (d.localEnv w) [d.src])

variable {d : LoopData}
theorem tailValid (env : sem_env v) (n a : mlstring) (e g : exp) (x : v)
    (hm : mk_single_app (some n) True e = some g) (hne : n ≠ a) (ok : tagsOK env) :
    valid ⟨true,env,n,a,e,g,x⟩ φ := by
  refine ⟨fun _ => ok,fun w s => simTail.1 _ _ _ _ s _ _ hm trivial ?_ ok⟩
  rintro m h
  cases h
  cases env with
  | mk vs c => cases vs; simp [localEnv,nsBind,nsLookup,ALOOKUP,Ne.symm hne]

theorem oneStep (h : d.valid φ) (vs : env_val) (w : v) (s : state φ) (k : Nat) :
    (∃ t r, d.srcRun w s k = (t,r) ∧ d.dstRun vs w s (k+1) = (t,d.finish r)) ∨
    ∃ (t : state φ) (y : v), t.clock ≤ k ∧
      (∀ c, ∃ j, (c = t.clock → j = k) ∧
        d.srcRun w s j = (if c = 0 then ({t with clock := 0}, Rerr (Rabort Rtimeout_error))
                         else d.srcRun y t (c-1)) ∧
        d.dstRun vs w s (j+1) = (if c < 2 then ({t with clock := 0}, Rerr (Rabort Rtimeout_error))
                         else d.dstRun d.base.v y t (c-2))) := by
  have dst (j : Nat) : d.dstRun vs w s (j+1) =
      match evaluate_ck j s (d.localEnv w) [d.dst] with
      | (t,Rval us) => evaluate.evaluate t (stepEnv d.b d.base vs d.clos w (HD us)) [branch d.b]
      | (t,Rerr err) => (t,Rerr err) := by
    rw [dstRun,loopStep]
    simp only [clos,callStep,do_opapp, Nat.succ_ne_zero,if_false,dec_clock,Nat.add_sub_cancel]
    rfl
  rcases h.2 w {s with clock := k} with hg | ⟨t,y,hg,_⟩
  · left
    generalize he : evaluate.evaluate {s with clock := k} (d.localEnv w) [d.src] = z at hg
    obtain ⟨t,r⟩ := z
    refine ⟨t,r,he,?_⟩
    rw [dst,evaluate_ck,hg]
    cases r with
    | Rerr err => simp [done,finish,mk_inr_res,mk_tyerr_res]
    | Rval us =>
      obtain ⟨u,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
      by_cases hb : d.b = true
      · simp only [done,finish,hb,if_true,mk_inr_res,List.map_cons,List.map_nil,HD]
        exact branchDone _ _ _ _ _ _ (h.1 hb)
      · simp [done,finish,hb,mk_tyerr_res]
  · right
    refine ⟨t,y,evaluate_clock.1 _ _ _ _ _ hg,?_⟩
    intro c
    have choose : ∃ j, (c = t.clock → j = k) ∧
        evaluate_ck j s (d.localEnv w) [d.dst] = ({t with clock := c},Rval [tagged d.b y]) := by
      by_cases hc : c = t.clock
      · exact ⟨k,fun _ => rfl,by rw [hc]; exact hg⟩
      obtain ⟨j,hj⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨hg,by intro h; cases h⟩ c
      exact ⟨j,fun e => (hc e).elim,hj⟩
    obtain ⟨j,hjk,hj⟩ := choose
    refine ⟨j,hjk,?_,?_⟩
    · have hs := h.2 w {s with clock := j}
      unfold evaluate_ck at hj
      rcases hs with hs | ⟨u,z,hu,hz⟩
      · rw [hj] at hs
        have bad := (Prod.mk.inj hs).2
        unfold done at bad
        split at bad
        · rename_i hb
          rw [tagged,if_pos hb] at bad
          generalize (evaluate.evaluate _ _ _).2 = r at bad
          cases r with
          | Rerr => contradiction
          | Rval l => cases l <;> simp [mk_inr_res,leftTag] at bad
        · generalize (evaluate.evaluate _ _ _).2 = r at bad
          cases r <;> contradiction
      · rw [hj] at hu
        have inj : Function.Injective (tagged d.b) := by
          intro a b he
          unfold tagged at he
          split at he <;> simp_all only [leftTag,v.Conv.injEq,List.cons.injEq,true_and,and_true]
        obtain ⟨rfl,he⟩ := Prod.mk.inj hu
        have := inj (List.cons.inj (result.Rval.inj he)).1
        subst z
        rw [srcRun,evaluate_ck,hz]
        simp [callStep,recFn,do_opapp,ALL_DISTINCT,MAP,find_recfun,build_rec_env,FOLDR]
        split
        · rename_i hc; rw [hc]
        · rfl
    · rw [dst,hj]
      simp only [HD]
      rw [branchNext d.b d.base vs d.clos w y _ h.1]
      rfl

theorem zeroRun (d : LoopData) (vs : env_val) (w : v) (s : state φ) :
    d.dstRun vs w s 0 = ({s with clock := 0},Rerr (Rabort Rtimeout_error)) := by
  rw [dstRun,loopStep]
  simp [clos,callStep,do_opapp]

theorem forward (h : d.valid φ) (vs : env_val) (w : v) (s : state φ) (k : Nat) :
    ∀ t r, d.srcRun w s k = (t,r) → ∃ j, d.dstRun vs w s j = (t,d.finish r) := by
  induction k using Nat.strongRecOn generalizing s w vs with
  | ind k ih =>
    intro u r he
    rcases oneStep h vs w s k with ⟨t,z,ht,hd⟩ | ⟨t,y,hk,step⟩
    · rw [he] at ht
      cases ht
      exact ⟨_,hd⟩
    obtain ⟨j,hj,src,dst⟩ := step t.clock
    rw [hj rfl,he] at src
    by_cases hz : t.clock = 0
    · rw [if_pos hz] at src
      cases src
      refine ⟨j+1,?_⟩
      rw [dst,if_pos (by omega)]
      simp [finish,mk_tyerr_res]
    rw [if_neg hz] at src
    obtain ⟨m,hm⟩ := ih (t.clock-1) (by omega) d.base.v y t u r src.symm
    obtain ⟨l,_,_,hl⟩ := step (m+2)
    exact ⟨l+1,by rw [hl,if_neg (by omega),Nat.add_sub_cancel,hm]⟩

theorem backward (h : d.valid φ) (vs : env_val) (w : v) (s : state φ) (k : Nat) :
    ∀ u, d.dstRun vs w s (k+1) = (u,Rerr (Rabort Rtimeout_error)) →
      ∃ j, d.srcRun w s j = (u,Rerr (Rabort Rtimeout_error)) := by
  induction k using Nat.strongRecOn generalizing s w vs with
  | ind k ih =>
    intro u he
    rcases oneStep h vs w s k with ⟨t,z,ht,hd⟩ | ⟨t,y,hk,step⟩
    · rw [he] at hd
      obtain ⟨rfl,hz⟩ := Prod.mk.inj hd
      refine ⟨k,?_⟩
      rw [ht]
      cases z <;> cases hb : d.b <;> simp [finish,hb,mk_tyerr_res] at hz ⊢ <;> grind
    obtain ⟨j,hj,_,dst⟩ := step t.clock
    rw [hj rfl,he] at dst
    by_cases hz : t.clock ≤ 2
    · have eq : ((u,Rerr (Rabort Rtimeout_error)) : state φ × result (List v) v) =
          ({t with clock := 0},Rerr (Rabort Rtimeout_error)) := by
        rw [dst]
        split
        · rfl
        · rw [show t.clock-2 = 0 by omega,zeroRun]
      obtain ⟨l,_,hl,_⟩ := step 0
      exact ⟨l,by rw [hl,if_pos rfl,eq]⟩
    rw [if_neg (by omega),show t.clock-2 = t.clock-3+1 by omega] at dst
    obtain ⟨m,hm⟩ := ih (t.clock-3) (by omega) d.base.v y t u dst.symm
    obtain ⟨l,_,hl,_⟩ := step (m+1)
    exact ⟨l,by rw [hl,if_neg (by omega),Nat.add_sub_cancel,hm]⟩

theorem diverge (h : d.valid φ) (vs : env_val) (w : v) (s : state φ)
    (hd : ∀ j, ∃ t, d.dstRun vs w s j = (t,Rerr (Rabort Rtimeout_error))) (k : Nat) :
    ∃ t, d.srcRun w s k = (t,Rerr (Rabort Rtimeout_error)) := by
  generalize he : d.srcRun w s k = z
  obtain ⟨t,r⟩ := z
  obtain ⟨j,hj⟩ := forward h vs w s k _ _ he
  obtain ⟨u,hu⟩ := hd j
  rw [hj] at hu
  have hr := (Prod.mk.inj hu).2
  exact ⟨t,by cases r <;> cases hb : d.b <;> simp [finish,hb,mk_tyerr_res] at hr ⊢ <;> grind⟩

theorem complete (h : d.valid φ) (hb : d.b = true) (vs : env_val) (w : v) (s : state φ) (k : Nat) :
    ∀ u r, r ≠ Rerr (Rabort Rtimeout_error) → d.dstRun vs w s k = (u,r) →
      ∃ j, d.srcRun w s k = ({u with clock := j},r) := by
  induction k using Nat.strongRecOn generalizing s w vs with
  | ind k ih =>
    intro u r hr he
    cases k with
    | zero => rw [zeroRun] at he; cases he; contradiction
    | succ k =>
      suffices small : ∃ j, d.srcRun w s k = ({u with clock := j},r) by
        obtain ⟨j,hj⟩ := small
        exact ⟨j+1,evaluateProps.evaluate_add_to_clock _ _ _ _ _ 1 ⟨hj,hr⟩⟩
      rcases oneStep h vs w s k with ⟨t,z,ht,hd⟩ | ⟨t,y,hk,step⟩
      · rw [he,finish,if_pos hb] at hd
        cases hd
        exact ⟨_,ht⟩
      obtain ⟨j,hj,src,dst⟩ := step t.clock
      rw [hj rfl,he] at dst
      split at dst
      · cases dst; contradiction
      · obtain ⟨m,hm⟩ := ih (t.clock-2) (by omega) d.base.v y t u r hr dst.symm
        rw [hj rfl,if_neg (by omega),show t.clock-1 = (t.clock-2)+1 by omega] at src
        rw [src]
        exact ⟨m+1,evaluateProps.evaluate_add_to_clock _ _ _ _ _ 1 ⟨hm,hr⟩⟩

def outer (d : LoopData) :=
  App Opapp [App Opapp [Letrec (loopFuns d.b) (Var (Short (loopName d.b))),Var (Short d.n)],Var (Short d.a)]

theorem enter (d : LoopData) (hne : d.n ≠ d.a) (s : state φ) (k : Nat) :
    evaluate_ck k s d.base [d.outer] =
      if k < 2 then ({s with clock := 0}, Rerr (Rabort Rtimeout_error))
      else d.dstRun d.base.v d.x s (k-2) := by
  apply runPair d.b d.base d.base {s with clock := k} _ d.n d.a d.clos d.x
  · rw [evaluate.evaluate]
    simp [loopFuns,ALL_DISTINCT,MAP,evaluate.evaluate.eq_7,Var]
    generalize d.base = e
    cases e with
    | mk vs c => cases vs; simp [build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP]
  · cases d with
    | mk b e => cases e with | mk vs c => cases vs; simp [base,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  · cases d with
    | mk b e => cases e with | mk vs c => cases vs; simp [base,nsBind,nsLookup,ALOOKUP]

theorem outerComplete (h : d.valid φ) (hb : d.b = true) (hne : d.n ≠ d.a)
    (s : state φ) (k : Nat) (u : state φ) (r : result (List v) v)
    (hr : r ≠ Rerr (Rabort Rtimeout_error)) (he : evaluate_ck k s d.base [d.outer] = (u,r)) :
    ∃ j, d.srcRun d.x s k = ({u with clock := j},r) := by
  rw [enter d hne] at he
  split at he
  · cases he; contradiction
  · obtain ⟨m,hm⟩ := complete h hb _ _ _ _ _ _ hr he
    rw [show k = (k-2)+2 by omega]
    exact ⟨m+2,evaluateProps.evaluate_add_to_clock _ _ _ _ _ 2 ⟨hm,hr⟩⟩

end LoopData

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: !ck fbody gbody env env' ^st farg x v fname st' res.
   mk_single_app (SOME fname) T fbody = SOME gbody /\
   do_con_check env.c (SOME (Short «Inr»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inr»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
   do_con_check env.c (SOME (Short «Inl»)) 1 /\
   res <> Rerr(Rabort(Rtimeout_error)) /\
   (∀v.
        build_conv env.c (SOME (Short «Inl»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
   fname <> farg /\
   evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^tailrec_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^tailrec_body] = (st',res) ==>
   ∃ck'.
       evaluate_ck ck ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st' with clock := ck',res) -/
theorem evaluate_tailrec_ind_lemma :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname (st' : state φ) res,
    mk_single_app (some fname) True fbody = some gbody ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    res ≠ Rerr (Rabort Rtimeout_error) ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧
    evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env tailrecBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (Mat (Var (Short (mlit " v0")))
          [(Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "x")],
            App Opapp [App Opapp [Var (Short (mlit "tailrec")), Var (Short (mlit "f"))],
              Var (Short (mlit "x"))]),
           (Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "y")], Var (Short (mlit "y")))])] = (st', res) →
    ∃ ck', evaluate_ck ck st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      ({st' with clock := ck'}, res) := by
  rintro k e g env vs s a x w n t r ⟨hm,hr,hb,hl,hne,hc,hn,he⟩
  have h := LoopData.tailValid (φ := φ) env n a e g x hm hn ⟨⟨eq_true hr,hb⟩,eq_true hl,hc⟩
  exact LoopData.complete h rfl vs w s k t r hne he

/- HOL4: !ck fbody gbody env ^st farg x fname st' res.
   mk_single_app (SOME fname) T fbody = SOME gbody /\
   do_con_check env.c (SOME (Short «Inr»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inr»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
   do_con_check env.c (SOME (Short «Inl»)) 1 /\
   res <> Rerr(Rabort(Rtimeout_error)) /\
   (∀v.
        build_conv env.c (SOME (Short «Inl»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
   fname <> farg /\
   evaluate_ck ck ^st
      (env with
            v :=
              nsBind farg x
                [HOL4 proof text removed]
                   (Closure
                      (env with
                       v := build_rec_env [(fname,farg,fbody)] env env.v)
                      farg gbody) env.v))
    [App Opapp
        [App Opapp
           [Letrec ^tailrec_clos (Var(Short «tailrec»));
            Var(Short fname)]; Var (Short farg)]] = (st',res) ==>
    ∃ck'.evaluate_ck ck ^st
         (env with
          v := nsBind farg x (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st' with clock := ck',res) -/
theorem evaluate_tailrec_lemma :
    ∀ ck fbody gbody (env : sem_env v) (st : state φ) farg x fname (st' : state φ) res,
    mk_single_app (some fname) True fbody = some gbody ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    res ≠ Rerr (Rabort Rtimeout_error) ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧
    evaluate_ck ck st
      {env with v := nsBind farg x (nsBind fname
        (Closure {env with v := build_rec_env [(fname, farg, fbody)] env env.v} farg gbody) env.v)}
      [App Opapp [App Opapp [Letrec tailrecBody (Var (Short (mlit "tailrec"))),
        Var (Short fname)], Var (Short farg)]] = (st', res) →
    ∃ ck', evaluate_ck ck st
      {env with v := nsBind farg x (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      ({st' with clock := ck'}, res) := by
  rintro k e g env s a x n t r ⟨hm,hr,hb,hl,hne,hc,hn,he⟩
  have h := LoopData.tailValid (φ := φ) env n a e g x hm hn ⟨⟨eq_true hr,hb⟩,eq_true hl,hc⟩
  exact LoopData.outerComplete h rfl hn s k t r hne he

/- HOL4: !fname fbody gbody ^st st' ck1 env farg ck2 x v.
    mk_single_app (SOME fname) T fbody = SOME gbody /\
    evaluate (^st with clock := ck1)
               (env with
                v :=
                  nsBind farg x
                    [HOL4 proof text removed]
                       env.v)) [gbody] =
             (st' with clock := 0,mk_inl_res(Rval [v])) /\
    do_con_check env.c (SOME (Short «Inr»)) 1 /\
    (∀v.
      build_conv env.c (SOME (Short «Inr»)) [v] =
     SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
    do_con_check env.c (SOME (Short «Inl»)) 1 /\
    (∀v.
      build_conv env.c (SOME (Short «Inl»)) [v] =
     SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
    fname ≠ farg
    ==>
    evaluate (^st with clock := ck1 + ck2 + 1)
             (env with
                  v :=
              nsBind farg x
                     (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) env.v))
             [fbody] =
   evaluate (st' with clock := ck2)
            (env with
                 v :=
             nsBind farg v
                    (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) env.v))
            [fbody] -/
theorem mk_single_app_unroll_lemma :
    ∀ fname fbody gbody (st st' : state φ) ck1 (env : sem_env v) farg ck2 x w,
    mk_single_app (some fname) True fbody = some gbody ∧
    evaluate {st with clock := ck1}
      {env with v := nsBind farg x (nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v)} [gbody] =
      ({st' with clock := 0}, mk_inl_res (Rval [w])) ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg →
    evaluate {st with clock := ck1 + ck2 + 1}
      {env with v := nsBind farg x (nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v)} [fbody] =
    evaluate {st' with clock := ck2}
      {env with v := nsBind farg w (nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v)} [fbody] := by
  rintro fname fbody gbody st st' ck1 env farg ck2 x w ⟨hm,he,hr,hb,hl,hc,hne⟩
  let f := Recclosure env [(fname,farg,fbody)] fname
  let E : sem_env v := {env with v := nsBind farg x (nsBind fname f env.v)}
  have lookup : nsLookup E.v (Short fname) = some f := by
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  have more := evaluateProps.evaluate_add_to_clock _ _ _ _ _ (ck2+1) ⟨he,by intro h; cases h⟩
  let s : state φ := {st with clock := ck1+ck2+1}
  let t : state φ := {st' with clock := ck2+1}
  have ev : evaluate.evaluate s E [gbody] = (t,mk_inl_res (Rval [w])) := by
    simpa only [s,E,f,t,Nat.add_assoc,Nat.zero_add] using more
  have sim := mk_single_app_evaluate_single s E fbody gbody fname f
    ⟨hm,eq_true hr,hb,eq_true hl,hc,lookup⟩
  rw [partially_evaluates_to,ev] at sim
  simp [mk_inl_res,HD,dest_inr_v,dest_inl_v] at sim
  obtain ⟨s'',res,heq,step⟩ := sim
  change evaluate.evaluate s E [fbody] = _
  rw [heq]
  simp [f, do_opapp, ALL_DISTINCT, MAP, find_recfun, t, build_rec_env, FOLDR, dec_clock] at step
  exact step.1.symm

/- HOL4: !ck fbody gbody env env' ^st farg x v fname.
   mk_single_app (SOME fname) T fbody = SOME gbody /\
   do_con_check env.c (SOME (Short «Inr»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inr»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
   do_con_check env.c (SOME (Short «Inl»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inl»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
   fname <> farg /\
   (!ck. ?st'. evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^tailrec_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^tailrec_body] = (st',Rerr(Rabort(Rtimeout_error)))) ==>
   ?st'.
       evaluate_ck ck ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st',Rerr(Rabort(Rtimeout_error))) -/
theorem evaluate_tailrec_diverge_lemma :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname,
    mk_single_app (some fname) True fbody = some gbody ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧
    (∀ ck, ∃ st', evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env tailrecBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (Mat (Var (Short (mlit " v0")))
          [(Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "x")],
            App Opapp [App Opapp [Var (Short (mlit "tailrec")), Var (Short (mlit "f"))],
              Var (Short (mlit "x"))]),
           (Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "y")], Var (Short (mlit "y")))])] = (st', Rerr (Rabort Rtimeout_error))) →
    ∃ st', evaluate_ck ck st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      (st', Rerr (Rabort Rtimeout_error)) := by
  rintro k e g env vs s a x w n ⟨hm,hr,hb,hl,hc,hn,he⟩
  have h := LoopData.tailValid (φ := φ) env n a e g x hm hn ⟨⟨eq_true hr,hb⟩,eq_true hl,hc⟩
  exact LoopData.diverge h vs w s he k

/- HOL4: !ck fbody gbody env env' ^st farg x v fname st' res.
   mk_single_app (SOME fname) T fbody = SOME gbody /\
   do_con_check env.c (SOME (Short «Inr»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inr»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
   do_con_check env.c (SOME (Short «Inl»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inl»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
   fname <> farg /\
   ck > 0 /\
   evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^tailrec_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^tailrec_body] = (st',Rerr(Rabort(Rtimeout_error))) ==>
   ∃ck'.
       evaluate_ck ck' ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st',Rerr(Rabort(Rtimeout_error))) -/
theorem evaluate_tailrec_div_ind_lemma :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname st' (_res : α),
    mk_single_app (some fname) True fbody = some gbody ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧
    ck > 0 ∧
    evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env tailrecBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (Mat (Var (Short (mlit " v0")))
          [(Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "x")],
            App Opapp [App Opapp [Var (Short (mlit "tailrec")), Var (Short (mlit "f"))],
              Var (Short (mlit "x"))]),
           (Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "y")], Var (Short (mlit "y")))])] = (st', Rerr (Rabort Rtimeout_error)) →
    ∃ ck', evaluate_ck ck' st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      (st', Rerr (Rabort Rtimeout_error)) := by
  rintro k e g env vs s a x w n t _ ⟨hm,hr,hb,hl,hc,hn,hk,he⟩
  have h := LoopData.tailValid (φ := φ) env n a e g x hm hn ⟨⟨eq_true hr,hb⟩,eq_true hl,hc⟩
  cases k with
  | zero => omega
  | succ k => exact LoopData.backward h vs w s k t he

/- HOL4: !ck fbody gbody env env' ^st farg x v fname st' res.
   mk_single_app (SOME fname) T fbody = SOME gbody /\
   do_con_check env.c (SOME (Short «Inr»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inr»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) /\
   do_con_check env.c (SOME (Short «Inl»)) 1 /\
   (∀v.
        build_conv env.c (SOME (Short «Inl»)) [v] =
        SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) /\
   fname <> farg /\
   evaluate_ck ck ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st',Rerr(Rabort(Rtimeout_error))) ==>
   ?ck. evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^tailrec_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^tailrec_body] = (st',Rerr(Rabort(Rtimeout_error))) -/
theorem evaluate_tailrec_div_ind_lemma2 :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname st' (_res : α),
    mk_single_app (some fname) True fbody = some gbody ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧
    evaluate_ck ck st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      (st', Rerr (Rabort Rtimeout_error)) →
    ∃ ck, evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env tailrecBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (Mat (Var (Short (mlit " v0")))
          [(Pcon (some (Short (mlit "Inl"))) [Pvar (mlit "x")],
            App Opapp [App Opapp [Var (Short (mlit "tailrec")), Var (Short (mlit "f"))],
              Var (Short (mlit "x"))]),
           (Pcon (some (Short (mlit "Inr"))) [Pvar (mlit "y")], Var (Short (mlit "y")))])] = (st', Rerr (Rabort Rtimeout_error)) := by
  rintro k e g env vs s a x w n t _ ⟨hm,hr,hb,hl,hc,hn,he⟩
  have h := LoopData.tailValid (φ := φ) env n a e g x hm hn ⟨⟨eq_true hr,hb⟩,eq_true hl,hc⟩
  obtain ⟨j,hj⟩ := LoopData.forward h vs w s k t (Rerr (Rabort Rtimeout_error)) he
  exact ⟨j,hj⟩

/- HOL4: !f i k.
 (!i. LPREFIX (f i) (f(i + 1)))
 ==> LPREFIX (f i) (f(i + (k:num))) -/
theorem lprefix_mono_lprefix_stale :
    ∀ (f : Nat → llist α) (i k : Nat),
      (∀ i, LPREFIX (f i) (f (i + 1))) → LPREFIX (f i) (f (i + k)) := by
  intro f i k h
  simp only [Aux.M5PartC.belowIff] at *
  induction k with
  | zero => exact fun _ _ hx => hx
  | succ k ih => exact fun n x hx => h (i+k) n x (ih n x hx)

/- HOL4: !g n.
 (!i. g i < g (i +1))
 ==> ?k (i:num). g i = (n:num) + k -/
theorem gify_stale :
    ∀ (g : Nat → Nat) n, (∀ i, g i < g (i + 1)) → ∃ k i, g i = n + k := by
  intro g n h
  have hn : n ≤ g n := by
    induction n with
    | zero => omega
    | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (h n)
  exact ⟨g n - n, n, by omega⟩

/- HOL4: (!i. LPREFIX (f i) (f(i + 1))) /\
  (!i. g i < g(i+1)) /\
  lprefix_lub (IMAGE (\i. f i) (UNIV:num set)) l
  ==>
  lprefix_lub (IMAGE (\i. f (g i)) (UNIV:num set)) l -/
theorem lprefix_lub_unskip (f : Nat → llist α) (g : Nat → Nat) (l : llist α) :
    (∀ i, LPREFIX (f i) (f (i + 1))) ∧ (∀ i, g i < g (i + 1)) ∧
    lprefix_lub (IMAGE (fun i => f i) UNIV) l →
    lprefix_lub (IMAGE (fun i => f (g i)) UNIV) l := by
  rintro ⟨hf,hg,hu,hl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i,rfl,_⟩
    exact hu _ ⟨g i,rfl,trivial⟩
  · intro ub hb
    apply hl
    rintro _ ⟨i,rfl,_⟩
    obtain ⟨k,j,hj⟩ := gify_stale g i hg
    have h := lprefix_mono_lprefix_stale f i k hf
    rw [← hj] at h
    have h' := hb _ ⟨j,rfl,trivial⟩
    simp only [Aux.M5PartC.belowIff] at h h' ⊢
    exact fun n x hx => h' n x (h n x hx)

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

theorem clockPrefix (s : state φ) (e : sem_env v) (a : exp) (k m : Nat) (h : k ≤ m) :
    LPREFIX (llist.fromList (evaluate_ck k s e [a]).1.ffi.io_events)
      (llist.fromList (evaluate_ck m s e [a]).1.ffi.io_events) := by
  rw [cf.LPREFIX_fromList_fromList]
  have hm := (evaluateProps.evaluate_add_to_clock_io_events_mono.1
    {s with clock := k} e [a] (m-k)).1
  dsimp only at hm
  rw [Nat.add_sub_of_le h] at hm
  exact hm

theorem LoopData.transfer (d : LoopData) (h : d.valid φ) (hn : d.n ≠ d.a)
    (s : state φ) (p : ffi_proj φ) (heap : cfHeapsBase.heap) (r : res)
    (hb : d.b = true ∨ ∃ io, r = cfHeapsBase.Div io)
    (he : evaluate_to_heap s d.base d.outer p heap r) :
    evaluate_to_heap s (d.localEnv d.x) d.src p heap r := by
  have done (z : result (List v) v) (hne : z ≠ Rerr (Rabort Rtimeout_error)) (ht : d.b = true)
      (hh : ∃ k t, evaluate_ck k s d.base [d.outer] = (t,z) ∧
        t.next_type_stamp = s.next_type_stamp ∧ t.next_exn_stamp = s.next_exn_stamp ∧ st2heap p t = heap) :
      ∃ k t, evaluate_ck k s (d.localEnv d.x) [d.src] = (t,z) ∧
        t.next_type_stamp = s.next_type_stamp ∧ t.next_exn_stamp = s.next_exn_stamp ∧ st2heap p t = heap := by
    obtain ⟨k,t,hk,hty,hex,hheap⟩ := hh
    obtain ⟨j,hj⟩ := LoopData.outerComplete h ht hn s k t z hne hk
    exact ⟨k,_,hj,hty,hex,hheap⟩
  cases r with
  | Div io =>
    obtain ⟨hd,upper,least⟩ := he
    have ev (k : Nat) :
        evaluate_ck (k+2) s d.base [d.outer] = d.dstRun d.base.v d.x s k := by
      rw [LoopData.enter d hn,if_neg (by omega),Nat.add_sub_cancel]
    have inf (k : Nat) := LoopData.diverge h d.base.v d.x s (fun j => by rw [← ev]; exact hd _) k
    refine ⟨inf,?_,?_⟩
    · rintro _ ⟨k,rfl,_⟩
      obtain ⟨t,ht⟩ := inf k
      obtain ⟨j,hj⟩ := LoopData.forward h d.base.v d.x s k _ _ ht
      have hu := upper _ ⟨j+2,rfl,trivial⟩
      dsimp only at hu ⊢
      rw [ev,hj] at hu
      unfold LoopData.srcRun at ht
      rw [ht]
      exact hu
    · intro z hz
      apply least
      rintro _ ⟨k,rfl,_⟩
      apply Aux.M5PartD.prefixTrans (clockPrefix s d.base d.outer k ((k+1)+2) (by omega))
      obtain ⟨t,ht⟩ := hd ((k+1)+2)
      rw [ev] at ht
      obtain ⟨j,hj⟩ := LoopData.backward h d.base.v d.x s k t ht
      have hu := hz _ ⟨j,rfl,trivial⟩
      unfold LoopData.srcRun at hj
      dsimp only at hu
      rw [hj] at hu
      rw [ev,ht]
      exact hu
  | _ =>
    simp only [reduceCtorEq,exists_false,or_false] at hb
    exact done _ (by intro h; cases h) hb he

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: !fv env . mk_tailrec_closure(Recclosure env [(fname,farg,fbody)] fname) = SOME fv
   /\ do_con_check env.c (SOME (Short «Inr»)) 1
   /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
   /\ do_con_check env.c (SOME (Short «Inl»)) 1
   /\ (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
          SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v]))
   /\ fname <> farg
   /\ app_basic (p:'ffi ffi_proj) fv x H Q
   ==> app_basic p (Recclosure env [(fname,farg,fbody)] fname) x H Q -/
theorem mk_tailrec_closure_sound_basic (fname farg : mlstring) (fbody : exp)
    (p : ffi_proj φ) (x : v) (H : hprop) (Q : res → hprop) :
    ∀ fv env,
    mk_tailrec_closure (Recclosure env [(fname, farg, fbody)] fname) = some fv ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧ app_basic p fv x H Q →
    app_basic p (Recclosure env [(fname, farg, fbody)] fname) x H Q := by
  rintro fv env ⟨hm,hr,hb,hl,hc,hn,ha⟩
  simp only [mk_tailrec_closure,mk_stepfun_closure,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hm
  obtain ⟨_,⟨g,hg,rfl⟩,rfl⟩ := hm
  let d : LoopData := ⟨true,env,fname,farg,fbody,g,x⟩
  have hv : d.valid φ := LoopData.tailValid env fname farg fbody g x hg hn ⟨⟨eq_true hr,hb⟩,eq_true hl,hc⟩
  intro i k s hs hi
  obtain ⟨e,a,r,j,l,z,hz,hop,hq,he⟩ := ha i k s hs hi
  change some (d.base,d.outer) = some (e,a) at hop
  cases hop
  refine ⟨d.localEnv x,fbody,r,j,l,z,hz,?_,hq,LoopData.transfer d hv hn s p z r ?_ he⟩
  · simp [LoopData.localEnv,LoopData.recFn,d,do_opapp,ALL_DISTINCT,MAP,build_rec_env,FOLDR,find_recfun]
  · exact Or.inl rfl

/- HOL4: !fv env . mk_tailrec_closure(Recclosure env [(fname,farg,fbody)] fname) = SOME fv
   /\ do_con_check env.c (SOME (Short «Inr»)) 1
   /\ (!v. build_conv env.c (SOME (Short «Inr»)) [v] =
           SOME(Conv (SOME (TypeStamp «Inr» 4 1)) [v]))
   /\ do_con_check env.c (SOME (Short «Inl»)) 1
   /\ (!v. build_conv env.c (SOME (Short «Inl»)) [v] =
          SOME(Conv (SOME (TypeStamp «Inl» 4 0)) [v]))
   /\ fname <> farg
   /\ app p fv [x] H Q
   ==> app p (Recclosure env [(fname,farg,fbody)] fname) [x] H Q -/
theorem mk_tailrec_closure_sound (fname farg : mlstring) (fbody : exp)
    (p : ffi_proj φ) (x : v) (H : hprop) (Q : res → hprop) :
    ∀ fv env,
    mk_tailrec_closure (Recclosure env [(fname, farg, fbody)] fname) = some fv ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧
    fname ≠ farg ∧ app p fv [x] H Q →
    app p (Recclosure env [(fname, farg, fbody)] fname) [x] H Q := by
  intro fv env h
  simp only [app] at h ⊢
  exact mk_tailrec_closure_sound_basic _ _ _ _ _ _ _ fv env h

/- HOL4: $POSTv Q r h <=> ?v. r = Val v /\ Q v h -/
theorem POSTv_eq (Q : v → hprop) (r : res) (h : heap) :
    POSTv Q r h ↔ ∃ w, r = cfHeapsBase.Val w ∧ Q w h := by
  cases r <;> simp [POSTv, POST, set_sep.cond]

/- HOL4: FFI_full io ∈ st2heap p s ==> s.ffi.io_events = io -/
theorem FFI_full_IN_st2heap_IMP (io : List ffi.io_event) (p : ffi_proj φ) (s : state φ) :
    FFI_full io ∈ st2heap p s → s.ffi.io_events = io := by
  rintro (h|h)
  · exact False.elim (FFI_full_NOT_IN_store2heap_aux _ _ _ h)
  unfold ffi2heap at h
  split at h
  · rcases h with h|⟨_,_,_,_,h,_⟩ <;> cases h
  · rcases h with h|h
    · cases h; rfl
    · exact False.elim h

/- HOL4: evaluate_ck ck st env exps = (st1,Rerr (Rabort Rtimeout_error)) /\
    ck0 <= ck ==>
    ?st2. evaluate_ck ck0 st env exps = (st2,Rerr (Rabort Rtimeout_error)) -/
theorem evaluate_ck_timeout_error_IMP (ck ck0 : Nat) (st st1 : state φ)
    (env : sem_env v) (exps : List exp) :
    evaluate_ck ck st env exps = (st1, Rerr (Rabort Rtimeout_error)) ∧ ck0 ≤ ck →
    ∃ st2, evaluate_ck ck0 st env exps = (st2, Rerr (Rabort Rtimeout_error)) := by
  rintro ⟨h, le⟩
  generalize he : evaluate_ck ck0 st env exps = tr
  obtain ⟨t,r⟩ := tr
  by_cases hr : r = Rerr (Rabort Rtimeout_error)
  · exact ⟨t, by rw [hr]⟩
  have h' := evaluateProps.evaluate_add_to_clock {st with clock := ck0} env exps t r (ck - ck0) ⟨he, hr⟩
  dsimp only at h'
  rw [Nat.add_sub_of_le le] at h'
  unfold evaluate_ck at h
  rw [h] at h'
  exact False.elim (hr (congrArg Prod.snd h'.symm))

/- HOL4: !f i k.
  (!i. LPREFIX (f i) (f(i + 1)))
  ==> LPREFIX (f i) (f(i + (k:num))) -/
theorem lprefix_mono_lprefix :
    ∀ (f : Nat → llist α) (i k : Nat),
      (∀ i, LPREFIX (f i) (f (i + 1))) → LPREFIX (f i) (f (i + k)) := by
  exact lprefix_mono_lprefix_stale

/- HOL4: !g n.
  (!i. g i < g (i +1))
  ==> ?k (i:num). g i = (n:num) + k -/
theorem gify :
    ∀ (g : Nat → Nat) n, (∀ i, g i < g (i + 1)) → ∃ k i, g i = n + k := by
  exact gify_stale

/- HOL4: (!i. LPREFIX (f i) (f(i + 1))) /\
   (!i. g i < g(i+1)) /\
   lprefix_lub (IMAGE (\i. f (g i)) (UNIV:num set)) l
   ==>
   lprefix_lub (IMAGE (\i. f i) (UNIV:num set)) l -/
theorem lprefix_lub_skip (f : Nat → llist α) (g : Nat → Nat) (l : llist α) :
    (∀ i, LPREFIX (f i) (f (i + 1))) ∧ (∀ i, g i < g (i + 1)) ∧
    lprefix_lub (IMAGE (fun i => f (g i)) UNIV) l →
    lprefix_lub (IMAGE (fun i => f i) UNIV) l := by
  rintro ⟨hf,hg,hu,hl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i,rfl,_⟩
    obtain ⟨k,j,hj⟩ := gify g i hg
    have h := lprefix_mono_lprefix f i k hf
    rw [← hj] at h
    have h' := hu _ ⟨j,rfl,trivial⟩
    simp only [Aux.M5PartC.belowIff] at h h' ⊢
    exact fun n x hx => h' n x (h n x hx)
  · intro ub hb
    apply hl
    rintro _ ⟨i,rfl,_⟩
    exact hb _ ⟨g i,rfl,trivial⟩

/- HOL4: SUM (GENLIST f (SUC n)) = f n + SUM (GENLIST f n) -/
theorem SUM_GENLIST_SUC (f : Nat → Nat) (n : Nat) :
    SUM (GENLIST f (n + 1)) = f n + SUM (GENLIST f n) := by
  rw [GENLIST]
  generalize f n = x
  induction GENLIST f n with
  | nil => simp [SNOC, SUM]
  | cons a l ih => simp only [SNOC, SUM, ih]; omega

/- HOL4: !n m f. n <= m ==> SUM (GENLIST f n) <= SUM (GENLIST f m) -/
theorem SUM_GENLIST_LESS_EQ :
    ∀ n m (f : Nat → Nat), n ≤ m → SUM (GENLIST f n) ≤ SUM (GENLIST f m) := by
  intro n m f h
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [SUM_GENLIST_SUC]; omega

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

def iterVal (b : Bool) (env : sem_env v) := Recclosure env (loopFuns b) (loopName b)

theorem iterApp (p : ffi_proj φ) (b : Bool) (env : sem_env v) (f x : v) (H : hprop) (Q : res → hprop)
    (h : ∀ i k s, SPLIT (st2heap p s) (i,k) → H i →
      ∃ r j g z, SPLIT3 z (j,k,g) ∧ Q r j ∧
        evaluate_to_heap s (loopEnv b env env.v f x) (loopCode b) p z r) :
    app p (iterVal b env) [f,x] H Q := by
  rw [app]
  intro i k s hs hi
  let e := {env with v := nsBind (mlit "f") f (build_rec_env (loopFuns b) env env.v)}
  let g := Closure e (mlit "x") (loopCode b)
  refine ⟨e,Fun (mlit "x") (loopCode b),cfHeapsBase.Val g,i,EMPTY,st2heap p s,
    SPLIT3_of_SPLIT_emp3 _ _ _ hs,?_,?_,?_⟩
  · simp [iterVal,e,loopFuns,do_opapp,ALL_DISTINCT,MAP,find_recfun]
  · apply (POSTv_eq _ _ _).mpr
    refine ⟨g,rfl,H,i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,?_⟩
    rw [app]
    intro i' k' s' hs' hi'
    obtain ⟨r,j,l,z,hz,hq,he⟩ := h i' k' s' hs' hi'
    exact ⟨_,_,r,j,l,z,hz,rfl,hq,he⟩
  · refine ⟨s.clock,s,?_,rfl,rfl,rfl⟩
    rw [evaluate_ck,evaluate.evaluate]

theorem starMem (p : ffi_proj φ) (s : state φ) (a : heap_part) (i k : heap) (P : hprop)
    (hs : SPLIT (st2heap p s) (i,k)) (hi : STAR P (one a) i) : a ∈ st2heap p s := by
  obtain ⟨l,r,h,_,hr⟩ := hi
  unfold one at hr
  rw [← hs.1]
  left
  rw [← h.1]
  right
  rw [hr]
  exact Or.inl rfl

theorem iterNext (p : ffi_proj φ) (b : Bool) (env : sem_env v) (tag : v → v)
    (jumpOk : ∀ w y (t : state φ) f,
      evaluate.evaluate t (stepEnv b env env.v f w (tag y)) [branch b] = afterJump b env f y t)
    (f w : v) (H J : hprop) (P : v → Prop)
    (step : app p f [w] H (POSTv fun u => STAR (set_sep.cond (∃ y, u = tag y ∧ P y)) J))
    (s : state φ) (i k : heap) (hs : SPLIT (st2heap p s) (i,k)) (hi : H i) :
    ∃ (y : v) (t : state φ) (j g : heap), P y ∧ J j ∧ SPLIT3 (st2heap p t) (j,k,g) ∧
      t.next_type_stamp = s.next_type_stamp ∧ t.next_exn_stamp = s.next_exn_stamp ∧
      ∀ m, ∃ n, m < n ∧ evaluate_ck n s (loopEnv b env env.v f w) [loopCode b] =
        evaluate_ck m t (loopEnv b env env.v f y) [loopCode b] := by
  rw [app] at step
  obtain ⟨e,a,r,j,g,z,hz,hop,hq,he⟩ := step i k s hs hi
  obtain ⟨u,rfl,l,j',hl,⟨rfl,y,rfl,hy⟩,hj⟩ := (POSTv_eq _ _ _).mp hq
  obtain rfl := (SPLIT_emp1 _ _).mp hl
  obtain ⟨c,t,ht,h1,h2,rfl⟩ := he
  refine ⟨y,t,_,g,hy,hj,hz,h1,h2,?_⟩
  intro m
  obtain ⟨n,hn⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨ht,by intro h; cases h⟩ (m+2)
  have le := evaluate_clock.1 _ _ _ _ _ hn
  change m+2 ≤ n at le
  refine ⟨n+1,by omega,?_⟩
  change runLoop b env env.v f w {s with clock := n+1} = _
  rw [loopStep]
  have heq : callStep {s with clock := n+1} f w = ({t with clock := m+2},Rval [tag y]) := by
    simp only [callStep,hop,Nat.succ_ne_zero,if_false]
    exact hn
  rw [heq]
  simp only [HD]
  rw [jumpOk,afterJump]
  simp only [if_neg (show ¬m+2 < 2 by omega),Nat.add_sub_cancel]
  rfl

theorem iterDiv (p : ffi_proj φ) (b : Bool) (env : sem_env v) (tag : v → v)
    (jumpOk : ∀ w y (t : state φ) f,
      evaluate.evaluate t (stepEnv b env env.v f w (tag y)) [branch b] = afterJump b env f y t)
    (f x : v) (H : hprop) (Q : llist ffi.io_event → Prop)
    (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v → Prop)
    (io : llist ffi.io_event) (hx : vs 0 x) (hh : SEP_IMP H (Hs 0))
    (mem : ∀ n (s : state φ) i k, SPLIT (st2heap p s) (i,k) → Hs n i → s.ffi.io_events = events n)
    (step : ∀ n w, vs n w → app p f [w] (Hs n)
      (POSTv fun u => STAR (set_sep.cond (∃ y, u = tag y ∧ vs (n+1) y)) (Hs (n+1))))
    (lub : lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io) (hq : Q io) :
    app p (iterVal b env) [f,x] H (POSTd Q) := by
  apply iterApp
  intro i k s hs hi
  refine ⟨cfHeapsBase.Div io,EMPTY,EMPTY,k,?_,(POSTd_eq _ _ _).mpr ⟨io,rfl,hq,rfl⟩,?_⟩
  · exact SPLIT3_of_SPLIT_emp3 _ _ _ ((SPLIT_emp1 _ _).mpr rfl)
  have trace (l n : Nat) (w : v) (t : state φ) (j g : heap) (hw : vs n w)
      (ht : SPLIT (st2heap p t) (j,g)) (hj : Hs n j) :
      ∃ m u, l ≤ m ∧ evaluate_ck m t (loopEnv b env env.v f w) [loopCode b] =
        (u,Rerr (Rabort Rtimeout_error)) ∧ u.ffi.io_events = events (n+l) := by
    induction l generalizing n w t j g with
    | zero =>
      refine ⟨0,{t with clock := 0},Nat.le_refl _,?_,mem n t j g ht hj⟩
      change runLoop b env env.v f w {t with clock := 0} = _
      rw [loopStep]
      have st := step n w hw
      rw [app] at st
      obtain ⟨_,_,_,_,_,_,_,hop,_⟩ := st j g t ht hj
      simp [callStep,hop]
    | succ l ih =>
      obtain ⟨y,t',j',g',hy,hj',ht',_,_,run⟩ :=
        iterNext p b env tag jumpOk f w _ _ _ (step n w hw) t j g ht hj
      obtain ⟨m,u,le,he,hu⟩ := ih (n+1) y t' j' _ hy (SPLIT_of_SPLIT3_2u3 _ _ _ _ ht') hj'
      obtain ⟨m',lt,hm⟩ := run m
      exact ⟨m',u,by omega,hm.trans he,by rw [show n+l.succ = n+1+l by omega]; exact hu⟩
  have tr := fun l => trace l 0 x s i k hx hs (hh i hi)
  simp only [Nat.zero_add] at tr
  refine ⟨?_,?_,?_⟩
  · intro m
    obtain ⟨k',t,le,he,_⟩ := tr m
    exact evaluate_ck_timeout_error_IMP _ _ _ _ _ _ ⟨he,le⟩
  · rintro _ ⟨m,rfl,_⟩
    obtain ⟨k',t,le,he,ht⟩ := tr m
    apply Aux.M5PartD.prefixTrans (clockPrefix _ _ _ _ _ le)
    rw [he]
    simp only [ht]
    exact lub.1 _ ⟨m,rfl,trivial⟩
  · intro z hz
    apply lub.2
    rintro _ ⟨m,rfl,_⟩
    obtain ⟨k',t,_,he,ht⟩ := tr m
    have hu := hz _ ⟨k',rfl,trivial⟩
    simpa only [he,ht,Function.comp_apply] using hu

theorem inlJump (env : sem_env v) (inr inl : stamp)
    (hr : nsLookup env.c (Short (mlit "Inr")) = some (1,inr))
    (hl : nsLookup env.c (Short (mlit "Inl")) = some (1,inl))
    (ht : same_type inr inl) (hn : inr ≠ inl) (w u : v) (s : state φ) (f : v) :
    evaluate.evaluate s (stepEnv true env env.v f w (Conv (some inl) [u])) [branch true] =
      afterJump true env f u s := by
    have self : same_type inl inl := by cases inl <;> simp [same_type]
    generalize env.v = vs
    have hv : nsLookup (stepEnv true env vs f w (Conv (some inl) [u])).v (Short (mlit " v0")) =
        some (Conv (some inl) [u]) := by
      cases vs; simp [stepEnv,loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsLookup,ALOOKUP]
    simp only [branch,if_true]
    rw [evaluate.evaluate.eq_12,(fix_clock_evaluate _ _ _ []).1,evaluate.evaluate,hv]
    simp [stepEnv,HD,MAP,ht,hn,self,can_pmatch_all,pmatch,pmatch_list,hr,hl,same_ctor,LENGTH,
      evaluate_match,pat_bindings,pats_bindings,ALL_DISTINCT]
    apply runPair
    · rw [evaluate.evaluate]
      cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP,loopName,
        show mlit " v0" ≠ mlit "tailrec" by (intro he; cases he),show mlit "x" ≠ mlit "tailrec" by (intro he; cases he),
        show mlit "f" ≠ mlit "tailrec" by (intro he; cases he)]
    · cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP,
        show mlit " v0" ≠ mlit "f" by (intro he; cases he),show mlit "x" ≠ mlit "f" by (intro he; cases he)]
    · cases vs; simp [loopEnv,loopFuns,build_rec_env,FOLDR,nsBind,nsAppend,alist_to_ns,nsLookup,ALOOKUP]

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: !p env fv xv H Q.
      nsLookup env.c (Short «Inr») = SOME (1,inr) /\ same_type inr inl /\
      nsLookup env.c (Short «Inl») = SOME (1,inl) /\ inr <> inl /\
      (?Hs events vs io.
         vs 0 = xv /\ H ==>> Hs 0 /\
         (!i. ?P. Hs i = P * one (FFI_full (events i))) /\
         (!i.
            (app p fv [vs i] (Hs i)
               (POSTv v'. &(v' = Conv (SOME inl) [vs (SUC i)]) *
                          Hs (SUC i)))) /\
         lprefix_lub (IMAGE (fromList o events) UNIV) io /\
         Q io)
      ==>
      app p (some_tailrec_clos env) [fv; xv] H ($POSTd Q) -/
theorem tailrec_POSTd (inr inl : stamp) :
    ∀ (p : ffi_proj φ) (env : sem_env v) fv xv H (Q : llist ffi.io_event → Prop),
    nsLookup env.c (Short (mlit "Inr")) = some (1, inr) ∧ same_type inr inl ∧
    nsLookup env.c (Short (mlit "Inl")) = some (1, inl) ∧ inr ≠ inl ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v) (io : llist ffi.io_event),
      vs 0 = xv ∧ SEP_IMP H (Hs 0) ∧
      (∀ i, ∃ P, Hs i = STAR P (one (FFI_full (events i)))) ∧
      (∀ i, app p fv [vs i] (Hs i)
        (POSTv fun w => STAR (set_sep.cond (w = Conv (some inl) [vs (i + 1)])) (Hs (i + 1)))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p (some_tailrec_clos env) [fv, xv] H (POSTd Q) := by
  rintro p env fv xv H Q ⟨hr,ht,hl,hn,Hs,events,vs,io,hx,hh,mem,step,lub,hq⟩
  refine iterDiv p true env (fun y => Conv (some inl) [y]) (inlJump env inr inl hr hl ht hn)
    fv xv H Q Hs events (fun n w => w = vs n) io hx.symm hh ?_ ?_ lub hq
  · intro n s j k hs hj
    obtain ⟨P,hp⟩ := mem n
    rw [hp] at hj
    exact FFI_full_IN_st2heap_IMP _ _ _ (starMem _ _ _ _ _ P hs hj)
  · rintro n w rfl
    simpa only [exists_eq_right] using step n

/- HOL4: !body f args env x arg1v fv argsv arg1 arg2 arg1v' arg2v H P.
  (!st:'ffi semanticPrimitives$state.
    evaluate st (env with v := nsBind x arg1v env.v) [f] = (st,Rval [fv])) /\
  (!st:'ffi semanticPrimitives$state.
    evaluate st (env with v := nsBind x arg1v env.v) [arg1] = (st,Rval [arg1v'])) /\
  (!st:'ffi semanticPrimitives$state.
    evaluate st (env with v := nsBind x arg1v env.v) [arg2] = (st,Rval [arg2v])) /\
  app p fv [arg1v';arg2v] H P
  ==>
  app (p:'ffi ffi_proj)
      (Closure env x (App Opapp [App Opapp [f; arg1]; arg2])) [arg1v] H P -/
theorem app_opapp_intro (p : ffi_proj φ) :
    ∀ (_body : α) f (_args : β) (env : sem_env v) x arg1v fv (_argsv : γ) arg1 arg2 arg1v' arg2v H P,
    (∀ st : state φ, evaluate st {env with v := nsBind x arg1v env.v} [f] = (st, Rval [fv])) ∧
    (∀ st : state φ, evaluate st {env with v := nsBind x arg1v env.v} [arg1] = (st, Rval [arg1v'])) ∧
    (∀ st : state φ, evaluate st {env with v := nsBind x arg1v env.v} [arg2] = (st, Rval [arg2v])) ∧
    app p fv [arg1v', arg2v] H P →
    app p (Closure env x (App Opapp [App Opapp [f, arg1], arg2])) [arg1v] H P := by
  rintro _ f _ env x y fv _ a b av bv H P ⟨hf,ha,hb,happ⟩
  simp only [app] at happ
  rw [app]
  intro i k s hs hi
  obtain ⟨e,d,r,j,g,h,sp,op,post,ev⟩ := happ i k s hs hi
  obtain ⟨w,rfl,J,j',z,hj,hJ,happ'⟩ := (POSTv_eq _ _ _).mp post
  obtain ⟨rfl,call⟩ := happ'
  have heq := (SPLIT_emp2 _ _).mp hj
  subst j'
  obtain ⟨m,t,ht,hnt,hex,rfl⟩ := ev
  have sp' : SPLIT (st2heap p t) (j, UNION k g) := by
    obtain ⟨he,hd,hg,hj⟩ := sp
    constructor
    · rw [← he]; funext u; simp [UNION,or_assoc]
    · funext u
      have h1 := congrFun hd u
      have h2 := congrFun hj u
      simp only [EMPTY, INTER, UNION] at h1 h2 ⊢
      grind
  obtain ⟨e',d',r',j',g',h',sp2,op2,post2,ev2⟩ := call j _ t sp' hJ
  let E : sem_env v := {env with v := nsBind x y env.v}
  let body := App Opapp [App Opapp [f,a],b]
  refine ⟨E,body,r',j',UNION g g',h',?_,rfl,post2,?_⟩
  · obtain ⟨he,hd,hg,hj⟩ := sp2
    have hkg := sp.2.2.1
    refine ⟨?_,?_,?_,?_⟩ <;> funext u <;>
      have h1 := congrFun he u <;> have h2 := congrFun hd u <;>
      have h3 := congrFun hg u <;> have h4 := congrFun hj u <;>
      have h5 := congrFun hkg u <;>
      simp only [UNION,INTER,EMPTY] at h1 h2 h3 h4 h5 ⊢ <;> grind
  obtain ⟨c,hc⟩ := evaluateProps.evaluate_set_clock {s with clock := m} e [d] t _
    ⟨ht,by intro h; cases h⟩ 0
  let shift := fun n => c + (n+1) + 1
  have run (n : Nat) : evaluate_ck (shift n) s E [body] = evaluate_ck n t e' [d'] := by
    have step := evaluateProps.evaluate_add_to_clock _ _ _ _ _ (n+1) ⟨hc,by intro h; cases h⟩
    simp only [Nat.zero_add] at step
    have inner (u : state φ) :
        evaluate.evaluate {u with clock := shift n} E [App Opapp [f,a]] =
        evaluate.evaluate {u with clock := c+(n+1)} e [d] := by
      rw [evaluate.evaluate, (fix_clock_evaluate _ _ _ []).1]
      rw [show REVERSE [f,a] = [a,f] by rfl,evaluate.evaluate.eq_2,
        (fix_clock_evaluate _ _ _ []).1]
      unfold E
      rw [ha]
      simp only [HD]
      rw [hf]
      simp [REVERSE,op,shift,dec_clock]
    unfold evaluate_ck body
    rw [evaluate.evaluate, (fix_clock_evaluate _ _ _ []).1,
      show REVERSE [App Opapp [f,a],b] = [b,App Opapp [f,a]] by rfl,
      evaluate.evaluate.eq_2, (fix_clock_evaluate _ _ _ []).1]
    have hb' (u : state φ) : evaluate.evaluate u E [b] = (u,Rval [bv]) := hb u
    rw [hb']
    simp only [HD]
    rw [inner,step]
    simp [REVERSE,op2,dec_clock]
  cases r' <;> simp only [evaluate_to_heap] at ev2 ⊢
  all_goals try
    obtain ⟨n,u,hu,h1,h2,h3⟩ := ev2
    exact ⟨shift n,u,(run n).trans hu,h1.trans hnt,h2.trans hex,h3⟩
  obtain ⟨timeouts,lub⟩ := ev2
  constructor
  · intro n
    obtain ⟨u,hu⟩ := timeouts n
    exact evaluate_ck_timeout_error_IMP (shift n) n s u E [body] ⟨(run n).trans hu,by unfold shift; omega⟩
  · apply lprefix_lub_skip _ shift
    refine ⟨?_,by intro n; unfold shift; omega,?_⟩
    · intro n
      have hp := (evaluateProps.evaluate_add_to_clock_io_events_mono.1
        {s with clock := n} E [body] 1).1
      suffices ∀ l l' : List ffi.io_event, isPREFIX l l' →
          LPREFIX (llist.fromList l) (llist.fromList l') from this _ _ hp
      intro l
      induction l with
      | nil =>
        intro l' _
        apply (Aux.M5PartC.belowIff _ _).mpr
        simp [Aux.M5PartC.below,llist.fromList,Aux.M5PartC.nilRep]
      | cons a l ih =>
        rintro (_|⟨b,l'⟩) pref
        · cases pref
        obtain ⟨rfl,pref⟩ := pref
        have h := (Aux.M5PartC.belowIff _ _).mp (ih l' pref)
        apply (Aux.M5PartC.belowIff _ _).mpr
        intro i
        cases i <;> simp [llist.fromList,Aux.M5PartC.consRep]
        exact h _
    · simpa only [run] using lub

/- HOL4: mk_stepfun_closure env fname farg fbody = SOME stepv /\
    nsLookup env.c (Short «Inr») = SOME (1,TypeStamp «Inr» 4 1) /\
    nsLookup env.c (Short «Inl») = SOME (1,TypeStamp «Inl» 4 0) /\
    do_con_check env.c (SOME (Short «Inr»)) 1 ∧
    (∀v. build_conv env.c (SOME (Short «Inr»)) [v] =
         SOME (Conv (SOME (TypeStamp «Inr» 4 1)) [v])) ∧
    do_con_check env.c (SOME (Short «Inl»)) 1 ∧
    (∀v. build_conv env.c (SOME (Short «Inl»)) [v] =
         SOME (Conv (SOME (TypeStamp «Inl» 4 0)) [v])) ∧ fname ≠ farg ∧
    (∃Hs events vs io.
         vs 0 = xv ∧ H ==>> Hs 0 * one (FFI_full (events 0)) ∧
         (∀i.
              app p stepv [vs i] (Hs i * one (FFI_full (events i)))
                (POSTv v'.
                     &(v' = Conv (SOME (TypeStamp «Inl» 4 0))
                              [vs (SUC i)]) *
                   Hs (SUC i) * one (FFI_full (events (SUC i))))) ∧
         lprefix_lub (IMAGE (fromList ∘ events) univ(:num)) io ∧ Q io) ⇒
    app p (Recclosure env [(fname,farg,fbody)] fname) [xv] H ($POSTd Q) -/
theorem IMP_app_POSTd_old (env : sem_env v) (fname farg : mlstring) (fbody : exp)
    (stepv xv : v) (H : hprop) (p : ffi_proj φ) (Q : llist ffi.io_event → Prop) :
    mk_stepfun_closure env fname farg fbody = some stepv ∧
    nsLookup env.c (Short (mlit "Inr")) = some (1, TypeStamp (mlit "Inr") 4 1) ∧
    nsLookup env.c (Short (mlit "Inl")) = some (1, TypeStamp (mlit "Inl") 4 0) ∧
    do_con_check env.c (some (Short (mlit "Inr"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inr"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inr") 4 1)) [w])) ∧
    do_con_check env.c (some (Short (mlit "Inl"))) 1 ∧
    (∀ w, build_conv env.c (some (Short (mlit "Inl"))) [w] =
      some (Conv (some (TypeStamp (mlit "Inl") 4 0)) [w])) ∧ fname ≠ farg ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v) (io : llist ffi.io_event),
      vs 0 = xv ∧ SEP_IMP H (STAR (Hs 0) (one (FFI_full (events 0)))) ∧
      (∀ i, app p stepv [vs i] (STAR (Hs i) (one (FFI_full (events i))))
        (POSTv fun w => STAR (STAR
          (set_sep.cond (w = Conv (some (TypeStamp (mlit "Inl") 4 0)) [vs (i + 1)]))
          (Hs (i + 1))) (one (FFI_full (events (i + 1)))))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p (Recclosure env [(fname, farg, fbody)] fname) [xv] H (POSTd Q) := by
  rintro ⟨hs, hr,hl,cr,br,cl,bl, hne, inv⟩
  let E : sem_env v := {env with v := nsBind fname stepv env.v}
  let D : sem_env v := {E with v := nsBind farg xv E.v}
  have sound := mk_tailrec_closure_sound fname farg fbody p xv H (POSTd Q)
  have ex : ∃ fv, mk_tailrec_closure (Recclosure env [(fname,farg,fbody)] fname) = some fv := by
    rw [mk_tailrec_closure, hs]
    exact ⟨_,rfl⟩
  obtain ⟨fv,hfv⟩ := ex
  refine sound fv env ⟨hfv, cr,br,cl,bl, hne, ?_⟩
  simp only [mk_tailrec_closure, hs, bind, Option.bind_some, pure, Option.some.injEq] at hfv
  subst fv
  apply app_opapp_intro p () _ () E farg xv (some_tailrec_clos D) () _ _ stepv xv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st
    apply Aux.M6PartB.evalRecName
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP]
  · obtain ⟨Hs,events,vs,io,v0,h0,step,lub,q⟩ := inv
    refine tailrec_POSTd (TypeStamp (mlit "Inr") 4 1) (TypeStamp (mlit "Inl") 4 0) p D stepv xv H Q ⟨hr,rfl,hl,by simp,?_⟩
    refine ⟨fun i => STAR (Hs i) (one (FFI_full (events i))), events, vs, io,
      v0, h0, fun i => ⟨Hs i,rfl⟩, ?_, lub, q⟩
    simpa only [Aux.M5PartB.starAssoc] using step

/- HOL4: evaluate s env [cause_type_error] = (s,Rerr (Rabort Rtype_error)) -/
theorem evaluate (s : state φ) (env : sem_env v) :
    evaluate.evaluate s env [cause_type_error] = (s, Rerr (Rabort Rtype_error)) := by
  unfold cause_type_error
  rw [evaluate.evaluate, (fix_clock_evaluate _ _ _ []).1, REVERSE, List.reverse_singleton, evaluate.evaluate]
  simp only [REVERSE,List.reverse_singleton, reduceCtorEq, ↓reduceIte]
  cases h : do_app (s.refs,s.ffi) (FromTo CharT IntT) [Litv (IntLit 0)] with
  | none => rfl
  | some p =>
    obtain ⟨z,r⟩ := p
    obtain ⟨_,_,_,_,he,hv,_,ht⟩ := (Aux.caseFromTo _ _ _ _ _).mp h
    cases he
    cases hv
    simp [check_type] at ht

/- HOL4: (!fname allow_fname e e'. make_single_app fname allow_fname e = SOME e'
               /\ allow_fname = F ==> e = e') /\
   (!fname es es'. make_single_apps fname es = SOME es'
               ==> es = es') /\
   (!fname allow_fname pes pes'. make_single_appps fname allow_fname pes = SOME pes'
               /\ allow_fname = F ==> pes = pes') /\
   (!fname recfuns recfuns'. make_single_appr fname recfuns = SOME recfuns'
               ==> recfuns = recfuns') -/
theorem make_single_app_F_unchanged_gen :
    (∀ fname allow_fname e e', make_single_app fname allow_fname e = some e' ∧
      allow_fname = False → e = e') ∧
    (∀ fname es es', make_single_apps fname es = some es' → es = es') ∧
    (∀ fname allow_fname pes pes', make_single_appps fname allow_fname pes = some pes' ∧
      allow_fname = False → pes = pes') ∧
    (∀ fname recfuns recfuns', make_single_appr fname recfuns = some recfuns' → recfuns = recfuns') := by
  suffices h : (∀ f a e t, make_single_app f a e = some t ∧ a = False → e = t) ∧
      (∀ f e t, make_single_appr f e = some t → e = t) ∧
      (∀ f e t, make_single_apps f e = some t → e = t) ∧
      (∀ f a e t, make_single_appps f a e = some t ∧ a = False → e = t) from
    ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
  apply make_single_app.mutual_induct
  all_goals
    intros
    simp only [*, if_false, make_single_app, make_single_apps, make_single_appps, make_single_appr,
      bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at * <;> grind

/- HOL4: (∀fname e e'. make_single_app fname F e = SOME e' ⇒ e = e') ∧
  (∀fname es es'. make_single_apps fname es = SOME es' ⇒ es = es') ∧
  (∀fname pes pes'. make_single_appps fname F pes = SOME pes' ⇒ pes = pes') ∧
  ∀fname recfuns recfuns'. make_single_appr fname recfuns = SOME recfuns' ⇒ recfuns = recfuns' -/
theorem make_single_app_F_unchanged :
    (∀ fname e e', make_single_app fname False e = some e' → e = e') ∧
    (∀ fname es es', make_single_apps fname es = some es' → es = es') ∧
    (∀ fname pes pes', make_single_appps fname False pes = some pes' → pes = pes') ∧
    (∀ fname recfuns recfuns', make_single_appr fname recfuns = some recfuns' → recfuns = recfuns') := by
  obtain ⟨h1,h2,h3,h4⟩ := make_single_app_F_unchanged_gen
  exact ⟨fun f e t h => h1 f False e t ⟨h,rfl⟩,
    h2,
    fun f e t h => h3 f False e t ⟨h,rfl⟩,
    h4⟩

/- HOL4: evaluate st env [then_tyerr e] =
  case evaluate st env [e] of (st,res) => (st,mk_tyerr_res res) -/
theorem evaluate_then_tyerr (st : state φ) (env : sem_env v) (e : exp) :
    evaluate.evaluate st env [then_tyerr e] =
      (match evaluate.evaluate st env [e] with | (s, r) => (s, mk_tyerr_res r)) := by
  unfold then_tyerr
  rw [evaluate.evaluate, (fix_clock_evaluate _ _ _ []).1]
  generalize evaluate.evaluate st env [e] = z
  obtain ⟨t,r⟩ := z
  cases r
  · exact evaluate _ _
  · rfl

/- HOL4: dest_opapp f <> SOME (x,[]) -/
theorem dest_opapp_not_NIL (f x : exp) : dest_opapp f ≠ some (x, []) := by
  exact dest_opapp_eq_nil_IMP f x

/- HOL4: !pes x b pes'.
    make_single_appps x b pes = SOME pes' ==>
    MAP FST pes = MAP FST pes' -/
theorem make_single_appps_MAP_FST :
    ∀ pes x b pes', make_single_appps x b pes = some pes' →
      List.map Prod.fst pes = List.map Prod.fst pes' := by
  intro pes x b
  induction pes with
  | nil => simp [make_single_appps]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    intro ys h
    rw [make_single_appps] at h
    simp only [bind, Option.bind, pure] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i zs hzs
    dsimp only at h
    cases h
    simp [ih zs hzs]

/- HOL4: (!fname allow_fname e e' ^st env.
      make_single_app fname allow_fname e = SOME e' /\ allow_fname
      /\ fname = NONE
      ==> evaluate st env [e']
                = case evaluate st env [e] of
                  (st',res) => (st', mk_tyerr_res res)) /\
   (!fname es es'.
      make_single_apps fname es = SOME es'
      ==> T) /\
   (!fname allow_fname pes pes' ^st env v err_v.
      make_single_appps fname allow_fname pes = SOME pes' /\ allow_fname
      /\ fname = NONE
      ==> evaluate_match st env v pes' err_v
                = case evaluate_match st env v pes err_v of
                  (st',res) => (st', mk_tyerr_res res)) /\
   (!fname recfuns recfuns'.
      make_single_appr fname recfuns = SOME recfuns'
      ==> T) -/
theorem make_single_app_NONE_evaluate :
    (∀ fname allow_fname e e' (st : state φ) (env : sem_env v),
      make_single_app fname allow_fname e = some e' ∧ allow_fname ∧
      fname = none →
      evaluate.evaluate st env [e'] =
        (match evaluate.evaluate st env [e] with | (s, r) => (s, mk_tyerr_res r))) ∧
    (∀ fname es es', make_single_apps fname es = some es' → True) ∧
    (∀ fname allow_fname pes pes' (st : state φ) (env : sem_env v) w err_v,
      make_single_appps fname allow_fname pes = some pes' ∧ allow_fname ∧
      fname = none →
      evaluate_match st env w pes' err_v =
        (match evaluate_match st env w pes err_v with | (s, r) => (s, mk_tyerr_res r))) ∧
    (∀ fname recfuns recfuns', make_single_appr fname recfuns = some recfuns' → True) := by
  suffices h : (∀ fname allow_fname e e' (st : state φ) (env : sem_env v),
      make_single_app fname allow_fname e = some e' ∧ allow_fname ∧
      fname = none →
      evaluate.evaluate st env [e'] =
        (match evaluate.evaluate st env [e] with | (s, r) => (s, mk_tyerr_res r))) ∧
    (∀ fname recfuns recfuns', make_single_appr fname recfuns = some recfuns' → True) ∧
    (∀ fname es es', make_single_apps fname es = some es' → True) ∧
    (∀ fname allow_fname pes pes' (st : state φ) (env : sem_env v) w err_v,
      make_single_appps fname allow_fname pes = some pes' ∧ allow_fname ∧
      fname = none →
      evaluate_match st env w pes' err_v =
        (match evaluate_match st env w pes err_v with | (s, r) => (s, mk_tyerr_res r))) from ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
  obtain ⟨same,ls,_,rs⟩ := make_single_app_F_unchanged
  apply make_single_app.mutual_induct
  all_goals
    intros
    try trivial
  all_goals
    rename_i h
    obtain ⟨he,ha,hf⟩ := h
    try contradiction
  all_goals
    subst_vars
    simp only [make_single_app,make_single_appps,ha,if_true,if_false,
      reduceCtorEq, bind,pure,Option.bind_eq_some_iff,
      Option.some.injEq] at he
    repeat' first | contradiction | (obtain ⟨_,_,he⟩ := he)
  all_goals
    try subst_vars
    try rfl
  all_goals
    try exact evaluate_then_tyerr _ _ _
  all_goals
    try
      apply Eq.trans (evaluate_then_tyerr _ _ _)
      congr 2
      grind
  case case1 =>
    rename_i _ h
    rw [← same _ _ _ h,evaluate.evaluate]
    split <;> rfl
  case case2 =>
    rename_i ih _ h _ hp
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate.eq_5,evaluate.evaluate.eq_5,
      (fix_clock_evaluate _ _ _ []).1,(fix_clock_evaluate _ _ _ []).1,evaluate_then_tyerr,
      MAP,MAP,← make_single_appps_MAP_FST _ _ _ _ hp]
    generalize evaluate.evaluate _ _ [_] = z
    obtain ⟨st,r⟩ := z
    cases r with
    | Rval => rfl
    | Rerr err =>
      cases err with
      | Rabort => rfl
      | Rraise =>
        simp only [mk_tyerr_res]
        split
        · exact ih _ _ _ _ _ ⟨hp,trivial,rfl⟩
        · rfl
  case case12 =>
    rename_i _ h _ hy _ hz
    rw [← same _ _ _ h,evaluate.evaluate.eq_11,evaluate.evaluate.eq_11,
      (fix_clock_evaluate _ _ _ []).1]
    split
    · rename_i t xs he
      by_cases h1 : HD xs = Boolv True
      · simp only [do_if]; grind
      by_cases h2 : HD xs = Boolv False
      · simp only [do_if]; grind
      · unfold do_if; rw [if_neg h1,if_neg h2,if_neg h1,if_neg h2]; rfl
    · rfl
  case case13 =>
    rename_i _ h _ hp
    rw [← same _ _ _ h,evaluate.evaluate.eq_12,evaluate.evaluate.eq_12,
      (fix_clock_evaluate _ _ _ []).1, MAP,MAP,← make_single_appps_MAP_FST _ _ _ _ hp]
    split
    · split
      · grind
      · rfl
    · rfl
  case case14 => rw [evaluate.evaluate,evaluate.evaluate]; grind
  case case15 => rw [evaluate.evaluate,evaluate.evaluate]; grind
  case case16 =>
    rename_i _ h _ hy
    rw [← same _ _ _ h,evaluate.evaluate,evaluate.evaluate,
      (fix_clock_evaluate _ _ _ []).1]
    split
    · grind
    · rfl
  case case17 =>
    rename_i _ h _ hy
    rw [← rs _ _ _ h,evaluate.evaluate,evaluate.evaluate]
    split
    · grind
    · rfl
  case case22 => rw [evaluate_match]; rfl
  case case23 =>
    simp only [ite_self, and_false, exists_false] at *
    rw [evaluate_match,evaluate_match]
    split
    · split <;> first | rfl | grind
    · rfl

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

theorem simRepeat :
    (∀ f a e e' (s : state φ) env fv, make_single_app f a e = some e' → a →
      boundF f env fv → True →
      simStep mk_tyerr_res _root_.id fv (evaluate.evaluate s env [e']) (evaluate.evaluate s env [e])) ∧
    (∀ f rs rs', make_single_appr f rs = some rs' → True) ∧
    (∀ f es es', make_single_apps f es = some es' → True) ∧
    (∀ f a ps ps' (s : state φ) env fv w err, make_single_appps f a ps = some ps' → a →
      boundF f env fv → True →
      simStep mk_tyerr_res _root_.id fv (evaluate_match s env w ps' err) (evaluate_match s env w ps err)) := by
  have wrap (s : state φ) (env : sem_env v) (e : exp) (_ok : True) :
      evaluate.evaluate s env [then_tyerr e] =
      ((evaluate.evaluate s env [e]).1,mk_tyerr_res (evaluate.evaluate s env [e]).2) := by
    rw [evaluate_then_tyerr]
  obtain ⟨same,ls,_,rs⟩ := make_single_app_F_unchanged
  apply make_single_app.mutual_induct
  all_goals
    intros
    try trivial
  all_goals
    rename_i he ha hl ok
    try contradiction

    simp only [make_single_app,make_single_appps,ha,if_true,
      reduceCtorEq, bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
    repeat' first | contradiction | (obtain ⟨_,_,he⟩ := he)
  all_goals
    try subst_vars
    try exact Or.inl (wrap _ _ _ ok)
    try
      apply Or.inl
      rw [wrap _ _ _ ok]
      congr 4 <;> grind
  case case9 =>
    split at he <;> try contradiction
    cases he
    exact Or.inl (wrap _ _ _ ok)
  case case20 =>
    split at he <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨_,h,rfl⟩ := he
    rw [← same _ _ _ h]
    exact Or.inl (wrap _ _ _ ok)
  case case1 =>
    rename_i _ h
    rw [← same _ _ _ h,evaluate.evaluate]
    split <;> exact Or.inl rfl
  case case2 =>
    rename_i ih _ _ _ _ h _ hp
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate.eq_5,evaluate.evaluate.eq_5,
      (fix_clock_evaluate _ _ _ []).1,(fix_clock_evaluate _ _ _ []).1,wrap _ _ _ ok,
      MAP,MAP,← make_single_appps_MAP_FST _ _ _ _ hp]
    generalize evaluate.evaluate _ _ [_] = z
    obtain ⟨st,r⟩ := z
    cases r with
    | Rval => exact Or.inl rfl
    | Rerr err =>
      cases err with
      | Rabort => exact Or.inl rfl
      | Rraise =>
        simp only [mk_tyerr_res]
        split
        · exact ih _ _ _ _ _ _ hp trivial hl ok
        · exact Or.inl rfl
  case case12 =>
    rename_i iy iz _ _ _ _ h _ hy _ hz
    rw [eq_true ha] at iy iz
    rw [← same _ _ _ h,evaluate.evaluate.eq_11,evaluate.evaluate.eq_11,
      (fix_clock_evaluate _ _ _ []).1]
    split
    · rename_i t xs he
      by_cases h1 : HD xs = Boolv True
      · unfold do_if; rw [if_pos h1,if_pos h1]; exact iy _ _ _ _ hy trivial hl ok
      by_cases h2 : HD xs = Boolv False
      · unfold do_if; rw [if_neg h1,if_pos h2,if_neg h1,if_pos h2]; exact iz _ _ _ _ hz trivial hl ok
      · unfold do_if; rw [if_neg h1,if_neg h2,if_neg h1,if_neg h2]; exact Or.inl rfl
    · exact Or.inl rfl
  case case13 =>
    rename_i ih _ _ _ _ h _ hp
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate.eq_12,evaluate.evaluate.eq_12,
      (fix_clock_evaluate _ _ _ []).1, MAP,MAP,← make_single_appps_MAP_FST _ _ _ _ hp]
    split
    · split
      · exact ih _ _ _ _ _ _ hp trivial hl ok
      · exact Or.inl rfl
    · exact Or.inl rfl
  case case14 =>
    rename_i ih _ _ _ _ h
    rw [eq_true ha] at ih
    rw [evaluate.evaluate,evaluate.evaluate]
    exact ih _ _ _ _ h trivial hl ok
  case case15 =>
    rename_i ih _ _ _ _ h
    rw [eq_true ha] at ih
    rw [evaluate.evaluate,evaluate.evaluate]
    exact ih _ _ _ _ h trivial hl ok
  case case16 =>
    rename_i ih _ _ _ _ h _ hy
    rw [eq_true ha] at ih
    rw [← same _ _ _ h,evaluate.evaluate,evaluate.evaluate,(fix_clock_evaluate _ _ _ []).1]
    split
    · exact ih _ _ _ _ hy trivial (boundLet hl _ _) ok
    · exact Or.inl rfl
  case case17 =>
    rename_i ih _ _ _ _ h _ hy
    rw [eq_true ha] at ih
    rw [← rs _ _ _ h,evaluate.evaluate,evaluate.evaluate]
    split
    · exact ih _ _ _ _ hy trivial (boundRec hl _) ok
    · exact Or.inl rfl
  case case18 =>
    rename_i _ h
    simp only [_root_.id]
    rw [← same _ _ _ h,runVarApp _ _ _ _ _ (hl _ rfl)]
    generalize he : evaluate.evaluate _ _ [_] = z
    obtain ⟨t,r⟩ := z
    cases r with
    | Rerr => exact Or.inl rfl
    | Rval vs =>
      obtain ⟨x,rfl⟩ := evaluateProps.evaluate_sing _ _ _ _ _ he
      exact Or.inr ⟨t,x,rfl,rfl⟩
  case case22 => rw [evaluate_match]; exact Or.inl rfl
  case case23 =>
    rename_i ix is _ _ _ _ _ _ hx _ hs
    rw [eq_true ha] at ix is
    rw [evaluate_match,evaluate_match]
    split
    · split
      · exact is _ _ _ _ _ _ hs trivial hl ok
      · exact Or.inl rfl
      · rename_i hp
        exact ix _ _ _ _ hx trivial (boundPat hl hp) ok
    · exact Or.inl rfl

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (!fname allow_fname e e' ^st env f fv.
      make_single_app fname allow_fname e = SOME e' /\ allow_fname
      /\ fname = SOME f /\ nsLookup env.v (Short f) = SOME fv
      ==> part_evaluates_to fv env st (e',e)) /\
   (!fname es es'.
      make_single_apps fname es = SOME es'
      ==> T) /\
   (!fname allow_fname pes pes' ^st env v err_v f fv.
      make_single_appps fname allow_fname pes = SOME pes' /\ allow_fname
      /\ fname = SOME f /\ nsLookup env.v (Short f) = SOME fv
      ==> part_evaluates_to_match fv v err_v env st (pes',pes)) /\
   (!fname recfuns recfuns'.
      make_single_appr fname recfuns = SOME recfuns'
      ==> T) -/
theorem make_single_app_SOME_evaluate :
    (∀ fname allow_fname e e' (st : state φ) (env : sem_env v) f fv,
      make_single_app fname allow_fname e = some e' ∧ allow_fname ∧
      fname = some f ∧ nsLookup env.v (Short f) = some fv →
      part_evaluates_to fv env st (e', e)) ∧
    (∀ fname es es', make_single_apps fname es = some es' → True) ∧
    (∀ fname allow_fname pes pes' (st : state φ) (env : sem_env v) w err_v f fv,
      make_single_appps fname allow_fname pes = some pes' ∧ allow_fname ∧
      fname = some f ∧ nsLookup env.v (Short f) = some fv →
      part_evaluates_to_match fv w err_v env st (pes', pes)) ∧
    (∀ fname recfuns recfuns', make_single_appr fname recfuns = some recfuns' → True) := by
  refine ⟨?_,fun _ _ _ _ => trivial,?_,fun _ _ _ _ => trivial⟩
  · rintro _ a e e' s env f fv ⟨hm,ha,rfl,hl⟩
    have h := simRepeat.1 _ _ _ _ s env fv hm ha (by rintro n hn; cases hn; exact hl) trivial
    rw [part_evaluates_to]
    rcases h with h | ⟨u,y,h,g⟩
    · rw [h]
      generalize evaluate.evaluate s env [e] = z
      obtain ⟨u,r⟩ := z
      cases r with
      | Rval => exact ⟨_,rfl⟩
      | Rerr err =>
        cases err with
        | Rraise => rfl
        | Rabort err => cases err <;> first | rfl | exact ⟨_,rfl⟩
    · rw [h,g]
      refine ⟨_,_,rfl,?_⟩
      simp only [_root_.id,HD]
      cases do_opapp [fv,y] with
      | none => rfl
      | some z =>
        obtain ⟨e,b⟩ := z
        simp only
        split
        · exact ⟨rfl,rfl⟩
        · rfl
  · rintro _ a e e' s env w err f fv ⟨hm,ha,rfl,hl⟩
    have h := simRepeat.2.2.2 _ _ _ _ s env fv w err hm ha (by rintro n hn; cases hn; exact hl) trivial
    rw [part_evaluates_to_match]
    rcases h with h | ⟨u,y,h,g⟩
    · rw [h]
      generalize evaluate_match s env w e err = z
      obtain ⟨u,r⟩ := z
      cases r with
      | Rval => exact ⟨_,rfl⟩
      | Rerr err =>
        cases err with
        | Rraise => rfl
        | Rabort err => cases err <;> first | rfl | exact ⟨_,rfl⟩
    · rw [h,g]
      refine ⟨_,_,rfl,?_⟩
      simp only [_root_.id,HD]
      cases do_opapp [fv,y] with
      | none => rfl
      | some z =>
        obtain ⟨e,b⟩ := z
        simp only
        split
        · exact ⟨rfl,rfl⟩
        · rfl

/- HOL4: !fname fbody gbody ^st st' ck1 env farg ck2 x v.
    make_single_app (SOME fname) T fbody = SOME gbody /\
    evaluate (^st with clock := ck1)
               (env with
                v :=
                  nsBind farg x
                    [HOL4 proof text removed]
                       env.v)) [gbody] =
             (st' with clock := 0,Rval [v]) /\
    fname ≠ farg
    ==>
    evaluate (^st with clock := ck1 + ck2 + 1)
             (env with
                  v :=
              nsBind farg x
                     (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) env.v))
             [fbody] =
   evaluate (st' with clock := ck2)
            (env with
                 v :=
             nsBind farg v
                    (nsBind fname (Recclosure env [(fname,farg,fbody)] fname) env.v))
            [fbody] -/
theorem make_single_app_unroll_lemma :
    ∀ fname fbody gbody (st st' : state φ) ck1 (env : sem_env v) farg ck2 x w,
    make_single_app (some fname) True fbody = some gbody ∧
    evaluate.evaluate {st with clock := ck1}
      {env with v := nsBind farg x (nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v)} [gbody] =
      ({st' with clock := 0}, Rval [w]) ∧
    fname ≠ farg →
    evaluate.evaluate {st with clock := ck1 + ck2 + 1}
      {env with v := nsBind farg x (nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v)} [fbody] =
    evaluate.evaluate {st' with clock := ck2}
      {env with v := nsBind farg w (nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v)} [fbody] := by
  rintro fname fbody gbody st st' ck1 env farg ck2 x w ⟨hm,he,hne⟩
  let f := Recclosure env [(fname,farg,fbody)] fname
  let E : sem_env v := {env with v := nsBind farg x (nsBind fname f env.v)}
  have lookup : nsLookup E.v (Short fname) = some f := by
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  have more := evaluateProps.evaluate_add_to_clock _ _ _ _ _ (ck2+1) ⟨he,by intro h; cases h⟩
  let s : state φ := {st with clock := ck1+ck2+1}
  let t : state φ := {st' with clock := ck2+1}
  have ev : evaluate.evaluate s E [gbody] = (t,Rval [w]) := by
    simpa only [s,E,f,t,Nat.add_assoc,Nat.zero_add] using more
  have sim := make_single_app_SOME_evaluate.1 _ _ _ _ s E fname f ⟨hm,trivial,rfl,lookup⟩
  rw [part_evaluates_to,ev] at sim
  obtain ⟨s'',res,heq,step⟩ := sim
  change evaluate.evaluate s E [fbody] = _
  rw [heq]
  simp [HD, f, do_opapp, ALL_DISTINCT, MAP, find_recfun, t, build_rec_env, FOLDR, dec_clock] at step
  exact step.symm

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

theorem LoopData.repeatValid (env : sem_env v) (n a : mlstring) (e g : exp) (x : v)
    (hm : make_single_app (some n) True e = some g) (hne : n ≠ a) :
    LoopData.valid ⟨false,env,n,a,e,g,x⟩ φ := by
  refine ⟨by simp,fun w s => simRepeat.1 _ _ _ _ s _ _ hm trivial ?_ trivial⟩
  rintro m h
  cases h
  cases env with
  | mk vs c => cases vs; simp [LoopData.localEnv,nsBind,nsLookup,ALOOKUP,Ne.symm hne]

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: !ck fbody gbody env env' ^st farg x v fname.
   make_single_app (SOME fname) T fbody = SOME gbody /\
   fname <> farg /\
   (!ck. ?st'. evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^repeat_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^repeat_body] = (st',Rerr(Rabort Rtimeout_error))) ==>
   ?st' res2.
       evaluate_ck ck ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st',Rerr(Rabort Rtimeout_error)) -/
theorem evaluate_repeat_diverge_lemma [Nonempty α] :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname,
    make_single_app (some fname) True fbody = some gbody ∧
    fname ≠ farg ∧
    (∀ ck, ∃ st', evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env repeatBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (App Opapp [App Opapp [Var (Short (mlit "repeat")), Var (Short (mlit "f"))],
          Var (Short (mlit " v0"))])] = (st', Rerr (Rabort Rtimeout_error))) →
    ∃ (st' : state φ) (_res2 : α), evaluate_ck ck st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      (st', Rerr (Rabort Rtimeout_error)) := by
  rintro k e g env vs s a x w n ⟨hm,hn,he⟩
  have h := LoopData.repeatValid (φ := φ) env n a e g x hm hn
  obtain ⟨t,ht⟩ := LoopData.diverge h vs w s he k
  exact ⟨t,Classical.choice (inferInstance : Nonempty α),ht⟩

/- HOL4: !ck fbody gbody env env' ^st farg x v fname st' res.
   make_single_app (SOME fname) T fbody = SOME gbody /\
   fname <> farg /\
   ck > 0 /\
   evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^repeat_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^repeat_body] = (st',Rerr(Rabort(Rtimeout_error))) ==>
   ∃ck'.
       evaluate_ck ck' ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st',Rerr(Rabort Rtimeout_error)) -/
theorem evaluate_repeat_div_ind_lemma :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname st' (_res : α),
    make_single_app (some fname) True fbody = some gbody ∧
    fname ≠ farg ∧
    ck > 0 ∧
    evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env repeatBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (App Opapp [App Opapp [Var (Short (mlit "repeat")), Var (Short (mlit "f"))],
          Var (Short (mlit " v0"))])] = (st', Rerr (Rabort Rtimeout_error)) →
    ∃ ck', evaluate_ck ck' st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      (st', Rerr (Rabort Rtimeout_error)) := by
  rintro k e g env vs s a x w n t _ ⟨hm,hn,hk,he⟩
  have h := LoopData.repeatValid (φ := φ) env n a e g x hm hn
  cases k with
  | zero => omega
  | succ k => exact LoopData.backward h vs w s k t he

/- HOL4: !ck fbody gbody env env' ^st farg x v fname st' res.
   make_single_app (SOME fname) T fbody = SOME gbody /\
   fname <> farg /\
   evaluate_ck ck ^st
         (env with
          v := nsBind farg v (build_rec_env [(fname,farg,fbody)] env env.v))
         [fbody] = (st',Rerr(Rabort(Rtimeout_error))) ==>
   ?ck res2. evaluate_ck ck ^st
     (env with
      v :=
        nsBind «x» v
          (nsBind «f»
             (Closure
                (env with
                 v :=
                   nsBind fname (Recclosure env [(fname,farg,fbody)] fname)
                     env.v) farg gbody)
             (build_rec_env
                ^repeat_clos
                (env with
                 v :=
                   nsBind farg x
                     [HOL4 proof text removed]
                        (Closure
                           (env with
                            v :=
                              nsBind fname
                                (Recclosure env [(fname,farg,fbody)] fname)
                                env.v) farg gbody) env.v))
                env')))
     [^repeat_body] = (st',Rerr(Rabort res2)) /\
     (res2 <> Rtimeout_error ==> res2 = Rtype_error) -/
theorem evaluate_repeat_div_ind_lemma2 :
    ∀ ck fbody gbody (env : sem_env v) env' (st : state φ) farg x w fname st' (_res : α),
    make_single_app (some fname) True fbody = some gbody ∧
    fname ≠ farg ∧
    evaluate_ck ck st
      {env with v := nsBind farg w (build_rec_env [(fname, farg, fbody)] env env.v)} [fbody] =
      (st', Rerr (Rabort Rtimeout_error)) →
    ∃ ck res2, evaluate_ck ck st
      {env with v := nsBind (mlit "x") w (nsBind (mlit "f")
        (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody)
        (build_rec_env repeatBody
          {env with v := nsBind farg x (nsBind fname
            (Closure {env with v := nsBind fname (Recclosure env [(fname, farg, fbody)] fname) env.v} farg gbody) env.v)}
          env'))}
      [ast.Let (some (mlit " v0")) (App Opapp [Var (Short (mlit "f")), Var (Short (mlit "x"))])
        (App Opapp [App Opapp [Var (Short (mlit "repeat")), Var (Short (mlit "f"))],
          Var (Short (mlit " v0"))])] = (st', Rerr (Rabort res2)) ∧
      (res2 ≠ Rtimeout_error → res2 = Rtype_error) := by
  rintro k e g env vs s a x w n t _ ⟨hm,hn,he⟩
  have h := LoopData.repeatValid (φ := φ) env n a e g x hm hn
  obtain ⟨j,hj⟩ := LoopData.forward h vs w s k t (Rerr (Rabort Rtimeout_error)) he
  exact ⟨j,Rtimeout_error,hj,fun h => (h rfl).elim⟩

/- HOL4: !fv env .
     make_repeat_closure(Recclosure env [(fname,farg,fbody)] fname) = SOME fv
     /\ fname <> farg
     /\ app_basic (p:'ffi ffi_proj) fv x H ($POSTd Q)
     ==> app_basic p (Recclosure env [(fname,farg,fbody)] fname) x H ($POSTd Q) -/
theorem make_repeat_closure_sound_basic (fname farg : mlstring) (fbody : exp)
    (p : ffi_proj φ) (x : v) (H : hprop) (Q : llist ffi.io_event → Prop) :
    ∀ fv env,
    make_repeat_closure (Recclosure env [(fname, farg, fbody)] fname) = some fv ∧
    fname ≠ farg ∧ app_basic p fv x H (POSTd Q) →
    app_basic p (Recclosure env [(fname, farg, fbody)] fname) x H (POSTd Q) := by
  rintro fv env ⟨hm,hn,ha⟩
  simp only [make_repeat_closure,make_stepfun_closure,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hm
  obtain ⟨_,⟨g,hg,rfl⟩,rfl⟩ := hm
  let d : LoopData := ⟨false,env,fname,farg,fbody,g,x⟩
  have hv : d.valid φ := LoopData.repeatValid env fname farg fbody g x hg hn
  intro i k s hs hi
  obtain ⟨e,a,r,j,l,z,hz,hop,hq,he⟩ := ha i k s hs hi
  change some (d.base,d.outer) = some (e,a) at hop
  cases hop
  refine ⟨d.localEnv x,fbody,r,j,l,z,hz,?_,hq,LoopData.transfer d hv hn s p z r ?_ he⟩
  · simp [LoopData.localEnv,LoopData.recFn,d,do_opapp,ALL_DISTINCT,MAP,build_rec_env,FOLDR,find_recfun]
  · obtain ⟨io,hi,_⟩ := (POSTd_eq _ _ _).mp hq
    exact Or.inr ⟨io,hi⟩

/- HOL4: !fv env .
    make_repeat_closure(Recclosure env [(fname,farg,fbody)] fname) = SOME fv
    /\ fname <> farg
    /\ app p fv [x] H ($POSTd Q)
    ==> app p (Recclosure env [(fname,farg,fbody)] fname) [x] H ($POSTd Q) -/
theorem make_repeat_closure_sound (fname farg : mlstring) (fbody : exp)
    (p : ffi_proj φ) (x : v) (H : hprop) (Q : llist ffi.io_event → Prop) :
    ∀ fv env,
    make_repeat_closure (Recclosure env [(fname, farg, fbody)] fname) = some fv ∧
    fname ≠ farg ∧ app p fv [x] H (POSTd Q) →
    app p (Recclosure env [(fname, farg, fbody)] fname) [x] H (POSTd Q) := by
  intro fv env h
  simp only [app] at h ⊢
  exact make_repeat_closure_sound_basic _ _ _ _ _ _ _ fv env h

/- HOL4: !p env fv xv H Q.
      (?Hs events vs io.
         vs 0 = xv /\ H ==>> Hs 0 /\
         (!i. ?P. Hs i = P * one (FFI_full (events i))) /\
         (!i.
            (app p fv [vs i] (Hs i)
                             (POSTv v'. &(v' = vs (SUC i)) * Hs (SUC i)))) /\
         lprefix_lub (IMAGE (fromList o events) UNIV) io /\
         Q io)
      ==>
      app p (some_repeat_clos env) [fv; xv] H ($POSTd Q) -/
theorem repeat_POSTd0 :
    ∀ (p : ffi_proj φ) env fv xv H (Q : llist ffi.io_event → Prop),
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v)
       (io : llist ffi.io_event),
      vs 0 = xv ∧ SEP_IMP H (Hs 0) ∧
      (∀ i, ∃ P, Hs i = STAR P (one (FFI_full (events i)))) ∧
      (∀ i, app p fv [vs i] (Hs i)
        (POSTv fun w => STAR (set_sep.cond (w = vs (i + 1))) (Hs (i + 1)))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p (some_repeat_clos env) [fv, xv] H (POSTd Q) := by
  rintro p env fv xv H Q ⟨Hs,events,vs,io,hx,hh,mem,step,lub,hq⟩
  refine iterDiv p false env _root_.id (fun w y t f => branchNext false env env.v f w y t (by simp))
    fv xv H Q Hs events (fun n w => w = vs n) io hx.symm hh ?_ ?_ lub hq
  · intro n s j k hs hj
    obtain ⟨P,hp⟩ := mem n
    rw [hp] at hj
    exact FFI_full_IN_st2heap_IMP _ _ _ (starMem _ _ _ _ _ P hs hj)
  · rintro n w rfl
    simpa only [exists_eq_right] using step n

/- HOL4: make_stepfun_closure env fname farg fbody = SOME stepv /\
    fname ≠ farg ∧
    (∃Hs events vs io.
         vs 0 = xv ∧ H ==>> Hs 0 * one (FFI_full (events 0)) ∧
         (∀i.
              app p stepv [vs i] (Hs i * one (FFI_full (events i)))
                (POSTv v'. &(v' = vs (SUC i)) *
                           Hs (SUC i) * one (FFI_full (events (SUC i))))) ∧
         lprefix_lub (IMAGE (fromList ∘ events) univ(:num)) io ∧ Q io) ⇒
    app p (Recclosure env [(fname,farg,fbody)] fname) [xv] H ($POSTd Q) -/
theorem IMP_app_POSTd (env : sem_env v) (fname farg : mlstring) (fbody : exp)
    (stepv xv : v) (H : hprop) (p : ffi_proj φ) (Q : llist ffi.io_event → Prop) :
    make_stepfun_closure env fname farg fbody = some stepv ∧ fname ≠ farg ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v)
       (io : llist ffi.io_event),
      vs 0 = xv ∧ SEP_IMP H (STAR (Hs 0) (one (FFI_full (events 0)))) ∧
      (∀ i, app p stepv [vs i] (STAR (Hs i) (one (FFI_full (events i))))
        (POSTv fun w => STAR (STAR (set_sep.cond (w = vs (i + 1))) (Hs (i + 1)))
          (one (FFI_full (events (i + 1)))))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p (Recclosure env [(fname, farg, fbody)] fname) [xv] H (POSTd Q) := by
  rintro ⟨hs, hne, inv⟩
  let E : sem_env v := {env with v := nsBind fname stepv env.v}
  let D : sem_env v := {E with v := nsBind farg xv E.v}
  have sound := make_repeat_closure_sound fname farg fbody p xv H Q
  have ex : ∃ fv, make_repeat_closure (Recclosure env [(fname,farg,fbody)] fname) = some fv := by
    rw [make_repeat_closure, hs]
    exact ⟨_,rfl⟩
  obtain ⟨fv,hfv⟩ := ex
  refine sound fv env ⟨hfv, hne, ?_⟩
  simp only [make_repeat_closure, hs, bind, Option.bind_some, pure, Option.some.injEq] at hfv
  subst fv
  apply app_opapp_intro p () _ () E farg xv (some_repeat_clos D) () _ _ stepv xv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st
    apply Aux.M6PartB.evalRecName
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP]
  · obtain ⟨Hs,events,vs,io,v0,h0,step,lub,q⟩ := inv
    apply repeat_POSTd0
    refine ⟨fun i => STAR (Hs i) (one (FFI_full (events i))), events, vs, io,
      v0, h0, fun i => ⟨Hs i,rfl⟩, ?_, lub, q⟩
    simpa only [Aux.M5PartB.starAssoc] using step

/- HOL4: FFI_part s u ns events ∈ st2heap p st ==>
  FILTER (ffi_has_index_in ns) st.ffi.io_events = events -/
theorem FFI_part_IN_st2heap_IMP (s : cfFFIType.ffi) (u : ffi_next) (ns : List mlstring)
    (events : List ffi.io_event) (p : ffi_proj φ) (st : state φ) :
    FFI_part s u ns events ∈ st2heap p st →
    FILTER (ffi_has_index_in ns) st.ffi.io_events = events := by
  rintro (h|h)
  · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ h)
  unfold ffi2heap at h
  split at h
  · rcases h with h|⟨_,_,_,_,h,_,_,he,_⟩
    · cases h
    · cases h; exact he.symm
  · rcases h with h|h
    · cases h
    · exact False.elim h

/- HOL4: limited_parts ns p ==>
  FFI_part s u ns events ∈ st2heap p st ==>
  st.ffi.io_events = events -/
theorem limited_FFI_part_IN_st2heap_IMP (s : cfFFIType.ffi) (u : ffi_next) (ns : List mlstring)
    (events : List ffi.io_event) (p : ffi_proj φ) (st : state φ) :
    limited_parts ns p → FFI_part s u ns events ∈ st2heap p st → st.ffi.io_events = events := by
  intro hl h
  rw [← FFI_part_IN_st2heap_IMP _ _ _ _ _ _ h]
  have ok : parts_ok st.ffi p := by
    rcases h with h|h
    · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ h)
    unfold ffi2heap at h
    split at h
    · assumption
    · rcases h with h|h
      · cases h
      · exact False.elim h
  have he : EVERY (ffi_has_index_in ns) st.ffi.io_events := by
    rw [show ns = _ from hl]
    exact ok.2.1
  clear h ok
  generalize st.ffi.io_events = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [FILTER, if_pos he.1, ← ih he.2]

/- HOL4: !p env fv xv H Q ns.
      limited_parts ns p /\
      (?Hs events vs ss u io.
         vs 0 xv /\ H ==>> Hs 0 /\
         (!i. ?P. Hs i = P * one (FFI_part (ss i) u ns (events i))) /\
         (!i xv. vs i xv ==>
            (app p fv [xv] (Hs i)
                             (POSTv v'. &(vs (SUC i) v') * Hs (SUC i)))) /\
         lprefix_lub (IMAGE (fromList o events) UNIV) io /\
         Q io)
      ==>
      app p (some_repeat_clos env) [fv; xv] H ($POSTd Q) -/
theorem repeat_POSTd_one_FFI_part :
    ∀ (p : ffi_proj φ) env fv xv H (Q : llist ffi.io_event → Prop) ns,
    limited_parts ns p ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v → Prop)
       (ss : Nat → cfFFIType.ffi) (u : ffi_next) (io : llist ffi.io_event),
      vs 0 xv ∧ SEP_IMP H (Hs 0) ∧
      (∀ i, ∃ P, Hs i = STAR P (one (FFI_part (ss i) u ns (events i)))) ∧
      (∀ i y, vs i y → app p fv [y] (Hs i)
        (POSTv fun w => STAR (set_sep.cond (vs (i + 1) w)) (Hs (i + 1)))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p (some_repeat_clos env) [fv, xv] H (POSTd Q) := by
  rintro p env fv xv H Q ns ⟨lim,Hs,events,vs,ss,u,io,hx,hh,mem,step,lub,hq⟩
  refine iterDiv p false env _root_.id (fun w y t f => branchNext false env env.v f w y t (by simp))
    fv xv H Q Hs events vs io hx hh ?_ ?_ lub hq
  · intro n s j k hs hj
    obtain ⟨P,hp⟩ := mem n
    rw [hp] at hj
    exact limited_FFI_part_IN_st2heap_IMP _ _ _ _ _ _ lim (starMem _ _ _ _ _ P hs hj)
  · intro n w hw
    simpa [_root_.id] using step n w hw

/- HOL4: make_stepfun_closure env fname farg fbody = SOME stepv /\
    fname ≠ farg ∧
    limited_parts ns p ∧
    (∃Hs events vs ss u io.
         vs 0 xv ∧ H ==>> Hs 0 * one (FFI_part (ss 0) u ns (events 0)) ∧
         (∀i xv'.
              vs i xv' ==>
              app p stepv [xv'] (Hs i * one (FFI_part (ss i) u ns (events i)))
                (POSTv v'. &(vs (SUC i) v') *
                           Hs (SUC i) * one (FFI_part (ss (SUC i)) u ns (events (SUC i))))) ∧
         lprefix_lub (IMAGE (fromList ∘ events) univ(:num)) io ∧ Q io) ⇒
    app p (Recclosure env [(fname,farg,fbody)] fname) [xv] H ($POSTd Q) -/
theorem IMP_app_POSTd_one_FFI_part (env : sem_env v) (fname farg : mlstring) (fbody : exp)
    (stepv xv : v) (H : hprop) (p : ffi_proj φ) (Q : llist ffi.io_event → Prop) (ns : List mlstring) :
    make_stepfun_closure env fname farg fbody = some stepv ∧ fname ≠ farg ∧
    limited_parts ns p ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v → Prop)
       (ss : Nat → cfFFIType.ffi) (u : ffi_next) (io : llist ffi.io_event),
      vs 0 xv ∧ SEP_IMP H (STAR (Hs 0) (one (FFI_part (ss 0) u ns (events 0)))) ∧
      (∀ i y, vs i y → app p stepv [y] (STAR (Hs i) (one (FFI_part (ss i) u ns (events i))))
        (POSTv fun w => STAR (STAR (set_sep.cond (vs (i + 1) w)) (Hs (i + 1)))
          (one (FFI_part (ss (i + 1)) u ns (events (i + 1)))))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p (Recclosure env [(fname, farg, fbody)] fname) [xv] H (POSTd Q) := by
  rintro ⟨hs, hne, lim, inv⟩
  let E : sem_env v := {env with v := nsBind fname stepv env.v}
  let D : sem_env v := {E with v := nsBind farg xv E.v}
  have sound := make_repeat_closure_sound fname farg fbody p xv H Q
  have ex : ∃ fv, make_repeat_closure (Recclosure env [(fname,farg,fbody)] fname) = some fv := by
    rw [make_repeat_closure, hs]
    exact ⟨_,rfl⟩
  obtain ⟨fv,hfv⟩ := ex
  refine sound fv env ⟨hfv, hne, ?_⟩
  simp only [make_repeat_closure, hs, bind, Option.bind_some, pure, Option.some.injEq] at hfv
  subst fv
  apply app_opapp_intro p () _ () E farg xv (some_repeat_clos D) () _ _ stepv xv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st
    apply Aux.M6PartB.evalRecName
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP]
  · obtain ⟨Hs,events,vs,ss,u,io,v0,h0,step,lub,q⟩ := inv
    refine repeat_POSTd_one_FFI_part p D stepv xv H Q ns ⟨lim,?_⟩
    refine ⟨fun i => STAR (Hs i) (one (FFI_part (ss i) u ns (events i))), events, vs, ss,u, io,
      v0, h0, fun i => ⟨Hs i,rfl⟩, ?_, lub, q⟩
    simpa only [Aux.M5PartB.starAssoc] using step

/- HOL4: evaluate s e exp = (t,res) ==> io_events_mono s.ffi t.ffi -/
theorem evaluate_IMP_io_events_mono (s : state φ) (e : sem_env v) (es : List exp)
    (t : state φ) (r : result (List v) v) :
    evaluate.evaluate s e es = (t, r) → evaluateProps.io_events_mono s.ffi t.ffi := by
  exact (evaluateProps.evaluate_io_events_mono_imp (β := φ) (γ := φ)).1 s e es t r

/- HOL4: !p fv xv H Q.
      (?Hs events vs io.
         vs 0 = xv /\ H ==>> Hs 0 /\
         (!i. ?P. Hs i = P * one (FFI_full (events i))) /\
         (!i.
            (app p fv [vs i] (Hs i)
                             (POSTv v'. &(v' = vs (SUC i)) * Hs (SUC i)))) /\
         lprefix_lub (IMAGE (fromList o events) UNIV) io /\
         Q io)
      ==>
      app p repeat_v [fv; xv] H ($POSTd Q) -/
theorem repeat_POSTd :
    ∀ (p : ffi_proj φ) fv xv H (Q : llist ffi.io_event → Prop),
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v)
       (io : llist ffi.io_event),
      vs 0 = xv ∧ SEP_IMP H (Hs 0) ∧
      (∀ i, ∃ P, Hs i = STAR P (one (FFI_full (events i)))) ∧
      (∀ i, app p fv [vs i] (Hs i)
        (POSTv fun w => STAR (set_sep.cond (w = vs (i + 1))) (Hs (i + 1)))) ∧
      lprefix_lub (IMAGE (llist.fromList ∘ events) UNIV) io ∧ Q io) →
    app p repeat_v [fv, xv] H (POSTd Q) := by
  intro p fv xv H Q
  exact repeat_POSTd0 p (merge_env std_prelude_env_26 init_env) fv xv H Q

/- HOL4: !(p: 'ffi ffi_proj) fv xv H Q.
    (?Hs vs j.
        vs 0 = xv /\ H ==>> Hs 0 /\
        (!i. i < j ==>
          app p fv [vs i] (Hs i) (POSTv v. &(v = vs (SUC i)) * Hs (SUC i))) /\
        app p fv [vs j] (Hs j) ($POSTe Q)) ==>
          app p repeat_v [fv; xv] H ($POSTe Q) -/
theorem repeat_POSTe :
    ∀ (p : ffi_proj φ) fv xv H Q,
    (∃ (Hs : Nat → hprop) (vs : Nat → v) (j : Nat),
      vs 0 = xv ∧ SEP_IMP H (Hs 0) ∧
      (∀ i, i < j → app p fv [vs i] (Hs i)
        (POSTv fun w => STAR (set_sep.cond (w = vs (i + 1))) (Hs (i + 1)))) ∧
      app p fv [vs j] (Hs j) (POSTe Q)) →
    app p repeat_v [fv, xv] H (POSTe Q) := by
  rintro p f x H Q ⟨Hs,vs,j,rfl,hh,step,stop⟩
  let env := merge_env std_prelude_env_26 init_env
  apply iterApp p false env f (vs 0)
  intro i k s hs hi
  suffices go : ∀ l n, n+l = j → ∀ i k (s : state φ), SPLIT (st2heap p s) (i,k) → Hs n i →
      ∃ r a g z, SPLIT3 z (a,k,g) ∧ POSTe Q r a ∧
        evaluate_to_heap s (loopEnv false env env.v f (vs n)) (loopCode false) p z r from
    go j 0 (Nat.zero_add _) i k s hs (hh i hi)
  clear hi hs i k s
  intro l
  induction l with
  | zero =>
    intro n he i k s hs hi
    rw [Nat.add_zero] at he
    subst n
    rw [app] at stop
    obtain ⟨e,a,r,u,g,z,hz,hop,hq,hev⟩ := stop i k s hs hi
    cases r <;> simp [POSTe,POST,set_sep.cond] at hq
    rename_i y
    refine ⟨cfHeapsBase.Exn y,u,g,z,hz,hq,?_⟩
    obtain ⟨m,t,ht,h1,h2,h3⟩ := hev
    refine ⟨m+1,t,?_,h1,h2,h3⟩
    change runLoop false env env.v f (vs j) {s with clock := m+1} = _
    rw [loopStep]
    have heq : callStep {s with clock := m+1} f (vs j) = (t,Rerr (Rraise y)) := by
      simp only [callStep,hop,Nat.succ_ne_zero,if_false]
      exact ht
    rw [heq]
  | succ l ih =>
    intro n he i k s hs hi
    have next := iterNext p false env _root_.id (fun w y t f => branchNext false env env.v f w y t (by simp))
      f (vs n) (Hs n) (Hs (n+1)) (fun y => y = vs (n+1)) (by simpa using step n (by omega)) s i k hs hi
    obtain ⟨_,t,j',g',rfl,hj,ht,h1,h2,run⟩ := next
    obtain ⟨r,u,g,z,hz,hq,hev⟩ := ih (n+1) (by omega) j' _ t (SPLIT_of_SPLIT3_2u3 _ _ _ _ ht) hj
    refine ⟨r,u,_,z,Aux.M5PartD.dropFrame ht.2.2.1 hz,hq,?_⟩
    cases r <;> simp [POSTe,POST,set_sep.cond] at hq
    obtain ⟨m,t',ht',h1',h2',h3'⟩ := hev
    obtain ⟨n',_,hn⟩ := run m
    exact ⟨n',t',hn.trans ht',h1'.trans h1,h2'.trans h2,h3'⟩

/- HOL4: ∀ll1 ll2 R.
    R ll1 ll2 ∧
    (∀ll3 ll4.
      R ll3 ll4 ⇒
      ll3 = [||] ∧ ll4 = [||] ∨
      LHD ll3 = LHD ll4 ∧
      llist_upto R (THE (LTL ll3)) (THE (LTL ll4)))
  ==> ll1 = ll2 -/
theorem LLIST_BISIM_UPTO :
    ∀ (ll1 ll2 : llist α) (R : llist α → llist α → Prop),
    R ll1 ll2 ∧ (∀ ll3 ll4, R ll3 ll4 →
      ll3 = LNIL ∧ ll4 = LNIL ∨
      LHD ll3 = LHD ll4 ∧ llist_upto R (THE (LTL ll3)) (THE (LTL ll4))) →
    ll1 = ll2 := by
  intro x y R
  rintro ⟨hr,hs⟩
  apply Aux.M5PartC.lext
  intro n
  suffices ∀ z w, llist_upto R z w → z.rep n = w.rep n from this x y (.base hr)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z w hz
    induction hz with
    | refl => rfl
    | trans _ _ ha hb => exact ha.trans hb
    | append a h hh =>
      apply Aux.M6PartB.appendNth
      intro k hk
      by_cases he : k = n
      · subst k; exact hh
      exact ih k (by omega) _ _ h
    | @base a b h =>
      rcases hs a b h with ⟨rfl,rfl⟩ | ⟨he,ht⟩
      · rfl
      cases n with
      | zero => exact he
      | succ k =>
        rcases Aux.M5PartC.splitLL a with rfl|⟨u,v,rfl⟩ <;>
          rcases Aux.M5PartC.splitLL b with rfl|⟨s,t,rfl⟩ <;>
          simp [LHD,llist_rep,Aux.M5PartC.nilRep,Aux.M5PartC.consRep] at he ⊢
        rw [Aux.M5PartC.tailCons, Aux.M5PartC.tailCons] at ht
        exact ih k (by omega) _ _ ht

/- HOL4: !l.
  LFLATTEN(fromList(MAP fromList l)) = fromList(FLAT l) -/
theorem LFLATTEN_fromList : ∀ l : List (List α),
    LFLATTEN (llist.fromList (List.map llist.fromList l)) = llist.fromList l.flatten := by
  intro l
  induction l with
  | nil => exact Aux.M6PartB.flatNil
  | cons a l ih =>
    rw [List.map_cons, llist.fromList, Aux.M6PartB.flatRow, ih,
      Aux.M6PartB.fromApp, List.flatten_cons]

/- HOL4: parts_ok st.ffi (q,r)
  ==> parts_ok (st.ffi with io_events := []) (q,r) -/
theorem parts_ok_remove_events (st : state φ) (q : φ → fmap mlstring cfFFIType.ffi)
    (r : List (List mlstring × ffi_next)) :
    parts_ok st.ffi (q, r) → parts_ok {st.ffi with io_events := []} (q, r) := by
  rintro ⟨ha, _, hb⟩
  exact ⟨ha, trivial, hb⟩

/- HOL4: (!(st:'ffi semanticPrimitives$state) env ck exp st' res l. evaluate_ck ck (st with ffi := st.ffi with io_events := l) env exp = (st',res)
  ==> evaluate_ck ck st env exp = (st' with ffi := st'.ffi with io_events := st.ffi.io_events ++ DROP (LENGTH l) st'.ffi.io_events, res)) -/
theorem evaluate_ck_history_irrelevance :
    ∀ (st : state φ) env ck es (st' : state φ) r l,
    evaluate_ck ck {st with ffi := {st.ffi with io_events := l}} env es = (st', r) →
    evaluate_ck ck st env es =
      ({st' with ffi := {st'.ffi with io_events := st.ffi.io_events ++ st'.ffi.io_events.drop l.length}}, r) := by
  intro st env ck es t r l h
  unfold evaluate_ck at h
  obtain ⟨ys,he,hy⟩ := evaluateProps.evaluate_history_irrelevance.1 _ _ _ _ _ h
  change t.ffi.io_events = l ++ ys at he
  rw [he, List.drop_left]
  exact hy st.ffi.io_events

/- HOL4: parts_ok st.ffi p ==>
st2heap p (st with ffi := st.ffi with io_events := []) =
IMAGE (\x. case x of FFI_part s u ns l => FFI_part s u ns []
                   | _ => x) (st2heap p st) -/
theorem remove_events_IMAGE (st : state φ) (p : ffi_proj φ) :
    parts_ok st.ffi p →
    st2heap p {st with ffi := {st.ffi with io_events := []}} =
    IMAGE (fun x => match x with
      | .FFI_part s u ns _ => FFI_part s u ns []
      | _ => x) (st2heap p st) := by
  intro h
  exact Aux.M6PartB.eventsImage st p [] h (parts_ok_remove_events st p.1 p.2 h)

/- HOL4: parts_ok st.ffi p /\
  EVERY (ffi_has_index_in (FLAT (MAP FST (SND p)))) es ==>
  parts_ok (st.ffi with io_events := es) p -/
theorem parts_ok_swap_events (st : state φ) (p : ffi_proj φ) (es : List ffi.io_event) :
    parts_ok st.ffi p ∧ EVERY (ffi_has_index_in (p.2.map Prod.fst).flatten) es →
    parts_ok {st.ffi with io_events := es} p := by
  rintro ⟨⟨ha, _, hb⟩, he⟩
  exact ⟨ha, he, hb⟩

/- HOL4: FFI_part s u ns es ∈ st2heap p st'
  ==>
  EVERY (ffi_has_index_in (FLAT (MAP FST (SND p)))) es -/
theorem FFI_part_has_index_in (s : cfFFIType.ffi) (u : ffi_next) (ns : List mlstring)
    (es : List ffi.io_event) (p : ffi_proj φ) (st' : state φ) :
    FFI_part s u ns es ∈ st2heap p st' →
    EVERY (ffi_has_index_in (p.2.map Prod.fst).flatten) es := by
  intro h
  rw [← FFI_part_IN_st2heap_IMP _ _ _ _ _ _ h]
  rcases h with h|h
  · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ h)
  unfold ffi2heap at h
  split at h
  · rename_i ok
    have he := ok.2.1
    clear h ok
    generalize st'.ffi.io_events = xs at *
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      rw [FILTER]
      split
      · exact ⟨he.1, ih he.2⟩
      · exact ih he.2
  · rcases h with h|h
    · cases h
    · exact False.elim h

/- HOL4: parts_ok st.ffi p /\
parts_ok (st.ffi with io_events := es) p
==>
st2heap p (st with ffi := st.ffi with io_events := es) =
IMAGE (\x. case x of FFI_part s u ns l => FFI_part s u ns (FILTER (ffi_has_index_in ns) es)
                   | _ => x) (st2heap p st) -/
theorem remove_events_IMAGE2 (st : state φ) (p : ffi_proj φ) (es : List ffi.io_event) :
    parts_ok st.ffi p ∧ parts_ok {st.ffi with io_events := es} p →
    st2heap p {st with ffi := {st.ffi with io_events := es}} =
    IMAGE (fun x => match x with
      | .FFI_part s u ns _ => FFI_part s u ns (FILTER (ffi_has_index_in ns) es)
      | _ => x) (st2heap p st) := by
  rintro ⟨h,h'⟩
  exact Aux.M6PartB.eventsImage st p es h h'

/- HOL4: !P ll. every P ll <=> !n e. LNTH n ll = SOME e ==> P e -/
theorem every_LNTH :
    ∀ (P : α → Prop) ll, llist.every P ll ↔ ∀ n e, LNTH n ll = some e → P e := by
  exact fun _ _ => Iff.rfl

/- HOL4: !n f g x.
   LNTH n (LUNFOLD (\x. SOME(f x, g x)) x) =
   SOME(g(FUNPOW f n x)) -/
theorem LNTH_LUNFOLD_SOME :
    ∀ n (f : α → α) (g : α → β) x,
    LNTH n (LUNFOLD (fun y => some (f y, g y)) x) = some (g (FUNPOW f n x)) := by
  intro n f g x
  rw [Aux.M6PartB.nthRep,Aux.M6PartB.unfoldRep]
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

/- HOL4: every P (LGENLIST f NONE)
  = !x. P(f x) -/
theorem every_LGENLIST (P : α → Prop) (f : Nat → α) :
    llist.every P (LGENLIST f none) = (∀ x, P (f x)) := by
  apply propext
  simp [llist.every, Aux.M6PartB.nthRep, Aux.M6PartB.genRep]

/- HOL4: !l1 ll2.
  LFLATTEN(LAPPEND (fromList l1) ll2) = LAPPEND (LFLATTEN(fromList l1)) (LFLATTEN ll2) -/
theorem LFLATTEN_LAPPEND_fromList :
    ∀ (l1 : List (llist α)) ll2, LFLATTEN (LAPPEND (llist.fromList l1) ll2) =
      LAPPEND (LFLATTEN (llist.fromList l1)) (LFLATTEN ll2) := by
  intro l x
  induction l with
  | nil => simp [llist.fromList, Aux.M6PartB.appendNil, Aux.M6PartB.flatNil]
  | cons r l ih =>
    rw [llist.fromList, Aux.M6PartB.appendCons, Aux.M6PartB.flatRow, ih,
      Aux.M6PartB.flatRow, Aux.M6PartB.appAssoc]

/- HOL4: LGENLIST f NONE = f 0:::LGENLIST(f o $+ 1) NONE -/
theorem LGENLIST_NONE_UNFOLD (f : Nat → α) :
    LGENLIST f none = LCONS (f 0) (LGENLIST (f ∘ (fun i => 1 + i)) none) := by
  apply Aux.M5PartC.lext
  intro n
  simp only [Aux.M5PartC.consRep, Aux.M6PartB.genRep]
  cases n <;> simp [Nat.add_comm]

/- HOL4: !l ll ll'.
  LAPPEND (fromList l) ll = LAPPEND (fromList l) ll'
  ==> ll = ll' -/
theorem LAPPEND_fromList_EQ :
    ∀ (l : List α) ll ll', LAPPEND (llist.fromList l) ll = LAPPEND (llist.fromList l) ll' →
    ll = ll' := by
  intro l
  induction l with
  | nil => simp [llist.fromList,Aux.M6PartB.appendNil]
  | cons a l ih =>
    intro x y h
    rw [llist.fromList,Aux.M6PartB.appendCons,Aux.M6PartB.appendCons] at h
    apply ih
    simpa only [Aux.M6PartB.tlCons,Option.some.injEq] using congrArg LTL h

/- HOL4: LFLATTEN ll <> [||]
  ==>
  ?n ll2. LNTH n ll = SOME ll2 /\ ll2 <> [||] -/
theorem LFLATTEN_NOT_NIL_IMP (ll : llist (llist α)) :
    LFLATTEN ll ≠ LNIL → ∃ n ll2, LNTH n ll = some ll2 ∧ ll2 ≠ LNIL := by
  intro h
  apply Classical.byContradiction
  intro hn
  apply h
  unfold LFLATTEN
  rw [Aux.M6PartB.unfoldStep]
  simp only
  split
  · rfl
  · rename_i _ _ he
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨i,_,row,hr,x,hx,_⟩ := he
    have heq : row = LNIL := Classical.byContradiction fun ne => hn ⟨i,row,hr,ne⟩
    simp [heq,LHD,llist_rep,Aux.M5PartC.nilRep] at hx

/- HOL4: LFINITE(LFLATTEN(LGENLIST f NONE))
  ==>
  ?n. LFLATTEN(LGENLIST (f o $+ n) NONE) = [||] -/
theorem LFINITE_LFLATTEN_LGENERATE (f : Nat → llist α) :
    LFINITE (LFLATTEN (LGENLIST f none)) →
    ∃ n, LFLATTEN (LGENLIST (f ∘ (fun i => n + i)) none) = LNIL := by
  intro h
  obtain ⟨n,e⟩ := Aux.M6PartB.boundFinite _ h
  clear h
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases z : LFLATTEN (LGENLIST f none) = LNIL
    · exact ⟨0, by simpa [Function.comp_def] using z⟩
    obtain ⟨k,r,hr,ne⟩ := LFLATTEN_NOT_NIL_IMP _ z
    rw [Aux.M6PartB.nthRep, Aux.M6PartB.genRep, Option.some.injEq] at hr
    clear z
    induction k generalizing f with
    | _ =>
      rw [LGENLIST_NONE_UNFOLD, Aux.M6PartB.flatRow] at e
      rcases Aux.M5PartC.splitLL (f 0) with he|⟨a,t,he⟩
      · rw [he, Aux.M6PartB.appendNil] at e
        first
        | exact False.elim (ne (hr.symm.trans he))
        | rename_i k hk
          obtain ⟨m,hm⟩ := hk (f ∘ (fun i => 1+i)) e (by simpa [Nat.add_comm] using hr)
          exact ⟨1+m, by simpa [Function.comp_def,Nat.add_assoc] using hm⟩
      · rw [he, Aux.M6PartB.appendCons, Aux.M5PartC.consRep] at e
        dsimp only at e
        split at e
        · contradiction
        · obtain ⟨j,hj,ej⟩ := Aux.M6PartB.boundRight _ _ _ e
          obtain ⟨m,hm⟩ := ih j (by omega) _ ej
          exact ⟨1+m, by simpa [Function.comp_def,Nat.add_assoc] using hm⟩

/- HOL4: l1 = l2 ==> LENGTH l1 = LENGTH l2 -/
theorem list_length_eq (l1 l2 : List α) : l1 = l2 → l1.length = l2.length := by
  exact congrArg List.length

/- HOL4: l1 = l2 ==> LENGTH(FLAT(MAP FST l1)) = LENGTH(FLAT(MAP FST l2)) -/
theorem list_length_eq2 (l1 l2 : List (List α × β)) :
    l1 = l2 → (l1.map Prod.fst).flatten.length = (l2.map Prod.fst).flatten.length := by
  intro h; rw [h]

/- HOL4: MEM (FLAT (MAP FST r),u) r
  /\
  ALL_DISTINCT(FLAT (MAP FST r))
  /\
  MEM (ns, u') r
  /\
  ns <> []
  ==>
  ns = FLAT(MAP FST r) /\ u' = u -/
theorem MEM_FLAT_MAP_FST_SING (r : List (List α × β)) (u u' : β) (ns : List α) :
    MEM ((r.map Prod.fst).flatten, u) r ∧ ALL_DISTINCT (r.map Prod.fst).flatten ∧
    MEM (ns, u') r ∧ ns ≠ [] → ns = (r.map Prod.fst).flatten ∧ u' = u := by
  rintro ⟨hm,_,hs,hn⟩
  generalize he : (r.map Prod.fst).flatten = l at *
  obtain ⟨a,b,hr⟩ := List.append_of_mem hm
  subst r
  simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons] at he
  have hh := congrArg List.length he
  simp only [List.length_append] at hh
  have ha : (a.map Prod.fst).flatten = [] := List.length_eq_zero_iff.mp (by omega)
  have hb : (b.map Prod.fst).flatten = [] := List.length_eq_zero_iff.mp (by omega)
  have aux (t : List (List α × β)) (ht : (t.map Prod.fst).flatten = []) (h : (ns,u') ∈ t) : False := by
    obtain ⟨x,y,hy⟩ := List.append_of_mem h
    subst t
    simp at ht
    grind
  rcases List.mem_append.mp hs with h|h
  · exact False.elim (aux a ha h)
  · rcases List.mem_cons.mp h with h|h
    · exact Prod.mk.inj h
    · exact False.elim (aux b hb h)

/- HOL4: limited_parts ns p /\
  FFI_part s u ns events ∈ st2heap p st /\
  FFI_part s' u' ns' events' ∈ st2heap p st
  ==>
  s = s' /\ u = u' /\ ns = ns' /\ events = events' -/
theorem limited_parts_unique_part (ns ns' : List mlstring) (p : ffi_proj φ) (s s' : cfFFIType.ffi)
    (u u' : ffi_next) (events events' : List ffi.io_event) (st : state φ) :
    limited_parts ns p ∧ FFI_part s u ns events ∈ st2heap p st ∧
    FFI_part s' u' ns' events' ∈ st2heap p st →
    s = s' ∧ u = u' ∧ ns = ns' ∧ events = events' := by
  rintro ⟨hl,h1,h2⟩
  have aux : ∀ a b c d, FFI_part a b c d ∈ st2heap p st →
      parts_ok st.ffi p ∧ (c,b) ∈ p.2 ∧ c ≠ [] ∧
      d = FILTER (ffi_has_index_in c) st.ffi.io_events ∧
      ∀ n ∈ c, FLOOKUP (p.1 st.ffi.ffi_state) n = some a := by
    rintro a b c d (h|h)
    · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ h)
    unfold ffi2heap at h
    split at h
    · rcases h with h|⟨_,_,_,_,h,ht⟩
      · cases h
      · cases h; exact ⟨by assumption,ht⟩
    · rcases h with h|h
      · cases h
      · exact False.elim h
  obtain ⟨ok,hm,hn,rfl,ha⟩ := aux _ _ _ _ h1
  obtain ⟨_,hm',hn',rfl,hb⟩ := aux _ _ _ _ h2
  unfold limited_parts at hl
  subst ns
  obtain ⟨rfl,rfl⟩ := MEM_FLAT_MAP_FST_SING _ _ _ _ ⟨hm,ok.1,hm',hn'⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨Option.some.inj ((ha x hx).symm.trans (hb x hx)),rfl,rfl,rfl⟩

/- HOL4: (!s u ns es. FFI_part s u ns es ∉ h)
  ==>
  IMAGE
      (λx.
           case x of
             Mem v7 v8 => x
           | FFI_split => x
           | FFI_part s u ns l => FFI_part s u ns []
           | FFI_full v13 => x) h = h -/
theorem IMAGE_purge_parts_no_parts (h : heap) :
    (∀ s u ns es, FFI_part s u ns es ∉ h) →
    IMAGE (fun x => match x with
      | .FFI_part s u ns _ => FFI_part s u ns []
      | _ => x) h = h := by
  intro h0
  funext x
  apply propext
  constructor
  · rintro ⟨y, rfl, hy⟩
    cases y <;> first | exact hy | exact False.elim (h0 _ _ _ _ hy)
  · intro hx
    refine ⟨x, ?_, hx⟩
    cases x <;> first | rfl | exact False.elim (h0 _ _ _ _ hx)

/- HOL4: (!s u ns es. FFI_part s u ns es ∉ h)
  ==>
  IMAGE
      (λx.
           case x of
             Mem v7 v8 => x
           | FFI_split => x
           | FFI_part s u ns l => FFI_part s u ns (f ns)
           | FFI_full v13 => x) h = h -/
theorem IMAGE_purge_parts_no_parts2 (h : heap) (f : List mlstring → List ffi.io_event) :
    (∀ s u ns es, FFI_part s u ns es ∉ h) →
    IMAGE (fun x => match x with
      | .FFI_part s u ns _ => FFI_part s u ns (f ns)
      | _ => x) h = h := by
  intro h0
  funext x
  apply propext
  constructor
  · rintro ⟨y, rfl, hy⟩
    cases y <;> first | exact hy | exact False.elim (h0 _ _ _ _ hy)
  · intro hx
    refine ⟨x, ?_, hx⟩
    cases x <;> first | rfl | exact False.elim (h0 _ _ _ _ hx)

/- HOL4: LFLATTEN (fromList (REPLICATE a1 [||])) = [||] -/
theorem LFLATTEN_fromList_REPLICATE_LNIL (a1 : Nat) :
    LFLATTEN (llist.fromList (REPLICATE a1 (LNIL : llist α))) = LNIL := by
  induction a1 with
  | zero => exact Aux.M6PartB.flatNil
  | succ n ih => rw [REPLICATE, llist.fromList, Aux.M6PartB.flatEmpty, ih]

end cfDiv

open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude cfDiv cfHeapsBase cfApp cfStore cfNormalise set_sep
namespace Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

def chunks (f : Nat → List α) : Nat → List α
  | 0 => []
  | n+1 => chunks f n ++ f n

theorem fromIndex (xs : List α) (i : Nat) : (llist.fromList xs).rep i = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [llist.fromList, Aux.M5PartC.nilRep]
  | cons x xs ih => cases i <;> simp [llist.fromList, Aux.M5PartC.consRep,ih]

theorem chunkLimit (f : Nat → List α) :
    lprefix_lub (IMAGE (llist.fromList ∘ (fun n => chunks f (n+1))) UNIV)
      (LFLATTEN (LGENLIST (llist.fromList ∘ f) none)) := by
  let tail := fun n => LFLATTEN (LGENLIST (fun i => llist.fromList (f (n+i))) none)
  have decomp (n : Nat) : LFLATTEN (LGENLIST (llist.fromList ∘ f) none) =
      LAPPEND (llist.fromList (chunks f n)) (tail n) := by
    induction n with
    | zero => simp [chunks,tail,Function.comp_def,llist.fromList,appendNil]
    | succ n ih =>
      rw [ih,chunks,← fromApp,appAssoc]
      unfold tail
      rw [LGENLIST_NONE_UNFOLD,flatRow]
      simp [Function.comp_def,Nat.add_assoc]
  simp only [lprefix_lub,Aux.M5PartC.belowIff]
  constructor
  · rintro _ ⟨n,rfl,_⟩ i a h
    simp only [Function.comp_apply,fromIndex] at h
    rw [decomp (n+1),listRepApp,if_pos (List.getElem?_eq_some_iff.mp h).choose,h]
  · intro ub hu i a ha
    suffices long : ∃ n, i < (chunks f (n+1)).length by
      obtain ⟨n,hn⟩ := long
      rw [decomp (n+1),listRepApp,if_pos hn] at ha
      apply hu _ ⟨n,rfl,trivial⟩ i a
      simpa only [Function.comp_apply,fromIndex] using ha
    apply Classical.byContradiction
    intro bound
    have mono (n m : Nat) : (chunks f n).length ≤ (chunks f (n+m)).length := by
      induction m with
      | zero => exact Nat.le_refl _
      | succ m ih => rw [← Nat.add_assoc,chunks,List.length_append]; omega
    have top : ∃ n, ∀ m, (chunks f (n+m)).length = (chunks f n).length := by
      apply Classical.byContradiction
      intro h
      have grow (k : Nat) : ∃ n, k ≤ (chunks f n).length := by
        induction k with
        | zero => exact ⟨0,Nat.zero_le _⟩
        | succ k ih =>
          obtain ⟨n,hn⟩ := ih
          have ne : ∃ m, (chunks f (n+m)).length ≠ (chunks f n).length :=
            Classical.byContradiction fun hh => h ⟨n,fun m => Classical.byContradiction fun bad => hh ⟨m,bad⟩⟩
          obtain ⟨m,hm⟩ := ne
          have := mono n m
          exact ⟨n+m,by omega⟩
      obtain ⟨n,hn⟩ := grow (i+1)
      have := mono n 1
      exact bound ⟨n,by omega⟩
    obtain ⟨n,hn⟩ := top
    have empty (m : Nat) : f (n+m) = [] := by
      have := hn (m+1)
      rw [← Nat.add_assoc,chunks,List.length_append,hn] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have z : tail n = LNIL := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨k,row,hk,ne⟩ := LFLATTEN_NOT_NIL_IMP _ bad
      rw [nthRep,genRep,Option.some.injEq] at hk
      exact ne (by rw [← hk,empty]; rfl)
    have small : (chunks f n).length ≤ i := Nat.le_trans (mono n 1) (Nat.le_of_not_lt fun h => bound ⟨n,h⟩)
    rw [decomp n,listRepApp,if_neg (by omega),z,Aux.M5PartC.nilRep] at ha
    contradiction

theorem swapLog (p : ffi_proj φ) (st : state φ) (ns : List mlstring) (lim : limited_parts ns p)
    (a : cfFFIType.ffi) (u : ffi_next) (old es : List ffi.io_event) (H : hprop) (i k : heap)
    (hs : SPLIT (st2heap p st) (i,k)) (hi : STAR H (one (FFI_part a u ns old)) i)
    (good : EVERY (ffi_has_index_in ns) es) :
    st.ffi.io_events = old ∧ EVERY (ffi_has_index_in ns) old ∧
      ∃ j, SPLIT (st2heap p {st with ffi := {st.ffi with io_events := es}}) (j,k) ∧
        STAR H (one (FFI_part a u ns es)) j := by
  have mem := starMem p st _ i k H hs hi
  have eq := limited_FFI_part_IN_st2heap_IMP _ _ _ _ _ _ lim mem
  have ok : parts_ok st.ffi p := by
    rcases mem with h|h
    · exact False.elim (FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ h)
    unfold ffi2heap at h
    split at h
    · assumption
    · rcases h with h|h
      · cases h
      · exact False.elim h
  refine ⟨eq,by rw [← eq,show ns = _ from lim]; exact ok.2.1,?_⟩
  have repack (P : hprop) : STAR (STAR H P) (SEP_EQ k) = STAR P (STAR H (SEP_EQ k)) := by
    rw [Aux.M5PartB.starComm H P,Aux.M5PartB.starAssoc]
  have all : STAR (STAR H (one (FFI_part a u ns old))) (SEP_EQ k) (st2heap p st) :=
    ⟨i,k,hs,hi,rfl⟩
  rw [repack] at all
  obtain ⟨l,r,⟨he,hd⟩,hl,hr⟩ := all
  unfold one at hl
  subst l
  have none : ∀ s v names ev, FFI_part s v names ev ∉ r := by
    intro s v names ev hm
    have m : FFI_part s v names ev ∈ st2heap p st := by rw [← he]; exact Or.inr hm
    obtain ⟨rfl,rfl,rfl,rfl⟩ := limited_parts_unique_part _ _ _ _ _ _ _ _ _ _ ⟨lim,mem,m⟩
    have bad : INTER (INSERT (FFI_part a u ns old) EMPTY) r (FFI_part a u ns old) :=
      ⟨Or.inl rfl,hm⟩
    rw [show INTER _ _ = EMPTY from hd] at bad
    exact bad
  have ok' := parts_ok_swap_events st p es ⟨ok,by rw [← show ns = _ from lim]; exact good⟩
  have changed : STAR (STAR H (one (FFI_part a u ns es))) (SEP_EQ k)
      (st2heap p {st with ffi := {st.ffi with io_events := es}}) := by
    rw [repack,remove_events_IMAGE2 st p es ⟨ok,ok'⟩,← he]
    refine ⟨INSERT (FFI_part a u ns es) EMPTY,r,⟨?_,?_⟩,rfl,hr⟩
    · have filt : FILTER (ffi_has_index_in ns) es = es := by
        clear ok'
        induction es with
        | nil => rfl
        | cons e es ih => rw [FILTER,if_pos good.1,ih good.2]
      funext x
      apply propext
      constructor
      · rintro ((rfl|h)|hx)
        · exact ⟨FFI_part a u ns old,by simp [filt],Or.inl (Or.inl rfl)⟩
        · exact False.elim h
        · refine ⟨x,?_,Or.inr hx⟩
          cases x <;> first | rfl | exact False.elim (none _ _ _ _ hx)
      · rintro ⟨z,rfl,(rfl|h)|hx⟩
        · simp only [filt]; exact Or.inl (Or.inl rfl)
        · exact False.elim h
        · cases z <;> first | exact Or.inr hx | exact False.elim (none _ _ _ _ hx)
    · funext x
      apply propext
      exact ⟨by rintro ⟨rfl|h,hx⟩; exact none _ _ _ _ hx; exact h,fun h => False.elim h⟩
  obtain ⟨j,k',hj,hj',hk⟩ := changed
  unfold SEP_EQ at hk
  subst k'
  exact ⟨j,hj,hj'⟩

end Aux.M6PartB

namespace cfDiv
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog std_prelude
open cfHeapsBase cfApp cfStore cfNormalise set_sep Aux.M6PartB
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: !p env fv xv H Q ns.
      limited_parts ns p /\
      (?Hs events vs ss u io.
         vs 0 xv /\ H ==>> Hs 0 * one (FFI_part (ss 0) u ns (events 0)) /\
         (!i xv. vs i xv ==>
            (app p fv [xv] (Hs i * one (FFI_part (ss i) u ns []))
                             (POSTv v'. &(vs (SUC i) v') * Hs (SUC i)
                              * one (FFI_part (ss(SUC i)) u ns (events(SUC i)))))) /\
         Q(LFLATTEN(LGENLIST (fromList o events) NONE)))
      ==>
      app p (some_repeat_clos env) [fv; xv] H ($POSTd Q) -/
theorem repeat_POSTd_one_FFI_part_FLATTEN [Nonempty α] :
    ∀ (p : ffi_proj φ) env fv xv H (Q : llist ffi.io_event → Prop) ns,
    limited_parts ns p ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v → Prop)
       (ss : Nat → cfFFIType.ffi) (u : ffi_next) (_io : α),
      vs 0 xv ∧ SEP_IMP H (STAR (Hs 0) (one (FFI_part (ss 0) u ns (events 0)))) ∧
      (∀ i y, vs i y → app p fv [y] (STAR (Hs i) (one (FFI_part (ss i) u ns [])))
        (POSTv fun w => STAR (STAR (set_sep.cond (vs (i + 1) w)) (Hs (i + 1)))
          (one (FFI_part (ss (i + 1)) u ns (events (i + 1)))))) ∧
      Q (LFLATTEN (LGENLIST (llist.fromList ∘ events) none))) →
    app p (some_repeat_clos env) [fv, xv] H (POSTd Q) := by
  rintro p env fv xv H Q ns ⟨lim,Hs,events,vs,ss,u,_,hx,hh,step,hq⟩
  let J := fun n => STAR (Hs n) (one (FFI_part (ss n) u ns (chunks events (n+1))))
  refine repeat_POSTd_one_FFI_part p env fv xv H Q ns
    ⟨lim,J,fun n => chunks events (n+1),vs,ss,u,_,hx,?_,fun n => ⟨Hs n,rfl⟩,?_,chunkLimit events,hq⟩
  · simpa [J,chunks] using hh
  intro n w hw
  have h := step n w hw
  rw [app] at h ⊢
  intro i k s hs hi
  obtain ⟨eq,good,j,hj,hj'⟩ := swapLog p s ns lim (ss n) u (chunks events (n+1)) []
    (Hs n) i k hs hi (by trivial)
  obtain ⟨e,a,r,l,g,z,hz,hop,hpost,he⟩ := h j k _ hj hj'
  obtain ⟨y,rfl,hq'⟩ := (POSTv_eq _ _ _).mp hpost
  obtain ⟨m,t,ht,hty,hex,rfl⟩ := he
  have ht' := evaluate_ck_history_irrelevance s e m [a] t _ [] ht
  simp only [eq,List.length_nil,List.drop_zero] at ht'
  have hk := SPLIT_of_SPLIT3_2u3 _ _ _ _ hz
  have hgood := (swapLog p t ns lim (ss (n+1)) u (events (n+1)) [] _ _ _ hk hq' (by trivial)).2.1
  have happ : EVERY (ffi_has_index_in ns) (chunks events (n+1) ++ events (n+1)) := by
    generalize chunks events (n+1) = xs at good ⊢
    clear eq ht'
    induction xs with
    | nil => exact hgood
    | cons a xs ih => exact ⟨good.1,ih good.2⟩
  obtain ⟨et,_,j',hs',hj''⟩ := swapLog p t ns lim (ss (n+1)) u (events (n+1)) _ _ _ _ hk hq' happ
  rw [et] at ht'
  refine ⟨e,a,cfHeapsBase.Val y,j',g,_,?_,hop,(POSTv_eq _ _ _).mpr ⟨y,rfl,?_⟩,m,_,ht',hty,hex,rfl⟩
  · have h3 := Aux.M5PartD.dropFrame hz.2.2.1 (SPLIT3_of_SPLIT_emp3 _ _ _ hs')
    simpa only [Aux.M5PartB.emptyR] using h3
  · rw [Aux.M5PartB.starAssoc] at hj''
    exact hj''

/- HOL4: LFLATTEN(LGENLIST (\x. fromList l) NONE) = LREPEAT l -/
theorem LFLATTEN_LGENLIST_REPEAT (l : List α) :
    LFLATTEN (LGENLIST (fun _ => llist.fromList l) none) = LREPEAT l := by
  by_cases h : l.length = 0
  · have z : LFLATTEN (LGENLIST (fun _ => llist.fromList l) none) = LNIL := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,r,he,hn⟩ := LFLATTEN_NOT_NIL_IMP _ ne
      rw [Aux.M6PartB.nthRep, Aux.M6PartB.genRep, Option.some.injEq] at he
      exact hn (he.symm.trans (by rw [List.eq_nil_of_length_eq_zero h]; rfl))
    rw [z]
    apply Aux.M5PartC.lext
    intro n
    simp [Aux.M6PartB.repeatRep,Aux.M5PartC.nilRep,List.eq_nil_of_length_eq_zero h]
  apply Aux.M5PartC.lext
  intro n
  rw [Aux.M6PartB.repeatRep]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [LGENLIST_NONE_UNFOLD, Aux.M6PartB.flatRow, Aux.M6PartB.listRepApp]
    split
    · rename_i lt
      rw [Nat.mod_eq_of_lt lt]
    · rename_i ge
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt ge)]
      exact ih _ (by omega)

/- HOL4: make_stepfun_closure env fname farg fbody = SOME stepv /\
    fname ≠ farg ∧
    limited_parts ns p /\
    (?Hs events vs ss u io.
       vs 0 xv /\ H ==>> Hs 0 * one (FFI_part (ss 0) u ns (events 0)) /\
       (!i xv. vs i xv ==>
          (app p stepv [xv] (Hs i * one (FFI_part (ss i) u ns []))
                           (POSTv v'. &(vs (SUC i) v') * Hs (SUC i)
                            * one (FFI_part (ss(SUC i)) u ns (events(SUC i)))))) /\
       Q(LFLATTEN(LGENLIST (fromList o events) NONE)))
      ==>
    app p (Recclosure env [(fname,farg,fbody)] fname) [xv] H ($POSTd Q) -/
theorem IMP_app_POSTd_one_FFI_part_FLATTEN [Nonempty α] (env : sem_env v) (fname farg : mlstring) (fbody : exp)
    (stepv xv : v) (H : hprop) (p : ffi_proj φ) (Q : llist ffi.io_event → Prop) (ns : List mlstring) :
    make_stepfun_closure env fname farg fbody = some stepv ∧ fname ≠ farg ∧
    limited_parts ns p ∧
    (∃ (Hs : Nat → hprop) (events : Nat → List ffi.io_event) (vs : Nat → v → Prop)
       (ss : Nat → cfFFIType.ffi) (u : ffi_next) (_io : α),
      vs 0 xv ∧ SEP_IMP H (STAR (Hs 0) (one (FFI_part (ss 0) u ns (events 0)))) ∧
      (∀ i y, vs i y → app p stepv [y] (STAR (Hs i) (one (FFI_part (ss i) u ns [])))
        (POSTv fun w => STAR (STAR (set_sep.cond (vs (i + 1) w)) (Hs (i + 1)))
          (one (FFI_part (ss (i + 1)) u ns (events (i + 1)))))) ∧
      Q (LFLATTEN (LGENLIST (llist.fromList ∘ events) none))) →
    app p (Recclosure env [(fname, farg, fbody)] fname) [xv] H (POSTd Q) := by
  rintro ⟨hs, hne, lim, inv⟩
  let E : sem_env v := {env with v := nsBind fname stepv env.v}
  let D : sem_env v := {E with v := nsBind farg xv E.v}
  have sound := make_repeat_closure_sound fname farg fbody p xv H Q
  have ex : ∃ fv, make_repeat_closure (Recclosure env [(fname,farg,fbody)] fname) = some fv := by
    rw [make_repeat_closure, hs]
    exact ⟨_,rfl⟩
  obtain ⟨fv,hfv⟩ := ex
  refine sound fv env ⟨hfv, hne, ?_⟩
  simp only [make_repeat_closure, hs, bind, Option.bind_some, pure, Option.some.injEq] at hfv
  subst fv
  apply app_opapp_intro p () _ () E farg xv (some_repeat_clos D) () _ _ stepv xv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st
    apply Aux.M6PartB.evalRecName
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP,Ne.symm hne]
  · intro st
    rw [evaluate.evaluate]
    cases env with
    | mk vs c => cases vs; simp [E,nsBind,nsLookup,ALOOKUP]
  · exact repeat_POSTd_one_FFI_part_FLATTEN (α := α) p D stepv xv H Q ns ⟨lim,inv⟩

end cfDiv
