/-
  Auxiliary (part M15C): evaluation of the declarations of a translated program, one after the other.
  `Run E s acc ds R t`: in the environment `merge_env acc E` and the state `s` the declarations `ds` lead to the state `t`,
  and they extend the new declarations `acc` to `R`.
-/
import CakeML.Aux.M7PartB.Initializers
import CakeML.Basis.BasisProg

noncomputable section
open Classical
namespace Aux.M15PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog
open _root_.Aux.M7PartC (getName lookup)
open _root_.Aux.M7PartB (namesOk distinctNames ctorCheck initApp)
set_option maxRecDepth 8000

variable {φ : Type} {E acc acc' R L M a : sem_env v} {s s' t : state φ} {ds xs ys : List dec} {d : dec}

def Run (E : sem_env v) (s : state φ) (acc : sem_env v) (ds : List dec) (R : sem_env v) (t : state φ) : Prop :=
  ∃ e, Decls (merge_env acc E) s ds e t ∧ R = merge_env e acc

theorem run_nil : Run E s acc [] acc s :=
  ⟨empty_env, (Decls_NIL _ _ () () _ _).mpr ⟨rfl,rfl⟩, ((merge_env_empty_env acc).2).symm⟩

theorem run_cons (h : Decls (merge_env acc E) s [d] a s') (r : Run E s' acc' ds R t) (h' : acc' = merge_env a acc) :
    Run E s acc (d::ds) R t := by
  subst h'
  obtain ⟨e,h1,rfl⟩ := r
  exact ⟨merge_env e a, (Decls_CONS ..).mpr ⟨a,e,s',h,by rw [merge_env_assoc]; exact h1,rfl⟩, merge_env_assoc ..⟩

theorem merge_write (n : mlstring) (w : v) : merge_env (write n w empty_env) acc = write n w acc := by
  cases acc with | mk c v => cases c; cases v; rfl

theorem merge_write_cons (n : mlstring) (w : Nat × stamp) :
    merge_env (write_cons n w empty_env) acc = write_cons n w acc := by
  cases acc with | mk c v => cases c; cases v; rfl

theorem merge_write_rec (fs : List (varN × varN × exp)) (e : sem_env v) :
    merge_env (write_rec fs e empty_env) acc = write_rec fs e acc := by
  unfold write_rec
  generalize fs = gs
  suffices ∀ l : List (varN × varN × exp), merge_env (l.foldr (fun f r => write f.1 (Recclosure e gs f.1) r) empty_env) acc =
      l.foldr (fun f r => write f.1 (Recclosure e gs f.1) r) acc from this gs
  intro l
  induction l with
  | nil => exact (merge_env_empty_env acc).2
  | cons f l ih =>
    simp only [List.foldr_cons, ← ih]
    generalize List.foldr _ empty_env l = m
    cases m with | mk c v => cases acc with | mk c' v' => cases v; cases v'; cases c; cases c'; rfl

/-- a function -/
theorem run_fun {f : mlstring → v → dec} {n x : mlstring} {b : exp} {w : v} {l : locs}
    (hd : f n w = Dlet l (Pvar n) (Fun x b)) (hw : w = Closure (merge_env acc E) x b)
    (r : Run E s acc' ds R t) (h' : acc' = write n w acc) : Run E s acc (f n w :: ds) R t := by
  rw [hd]
  refine run_cons (a := write n w empty_env) ((Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq],_,⟨rfl,0,0,?_⟩,rfl⟩) r
    (h'.trans (merge_write n w).symm)
  rw [hw]; simp [evaluate]

/-- recursive functions -/
theorem run_rec {f : mlstring → v → dec} {n k : mlstring} {w : v} {l : locs} {fs : List (varN × varN × exp)}
    (hd : f n w = Dletrec l fs) (_ : w =Recclosure (merge_env acc E) fs k) (hn : namesOk (fs.map Prod.fst) = true)
    (r : Run E s acc' ds R t) (h' : acc' = write_rec fs (merge_env acc E) acc) : Run E s acc (f n w :: ds) R t := by
  rw [hd]
  exact run_cons ((Decls_Dletrec ..).mpr ⟨rfl,distinctNames _ hn,rfl⟩) r (h'.trans (merge_write_rec ..).symm)

/-- local declarations at the end -/
theorem run_local (hR : R = merge_env M acc) (h2 : Run (merge_env L (merge_env acc E)) s' empty_env ys M t)
    (h1 : Run (merge_env acc E) s empty_env xs L s') : Run E s acc [Dlocal xs ys] R t := by
  obtain ⟨e,p,rfl⟩ := h1
  obtain ⟨e',q,rfl⟩ := h2
  simp only [merge_env_empty_env] at p q hR
  exact ⟨e', Decls_Dlocal _ _ _ _ _ _ _ _ p q, hR⟩

/-- a type -/
theorem run_type {l : locs} {ts : List (List tvarN × mlstring × List (mlstring × List ast_t))}
    (hc : ts.all (fun d => namesOk (d.2.2.map Prod.fst)) = true)
    (r : Run E s' acc' ds R t) (hs : s' = {s with next_type_stamp := s.next_type_stamp + LENGTH ts})
    (h' : acc' = write_tdefs s.next_type_stamp ts acc) : Run E s acc (Dtype l ts :: ds) R t := by
  refine run_cons ((Decls_Dtype ..).mpr ⟨ctorCheck _ hc,hs,rfl⟩) r (h'.trans ?_)
  rw [merge_env_write_tdefs, (merge_env_empty_env acc).2]

/-- an exception -/
theorem run_exn {l : locs} {n : mlstring} {ts : List ast_t}
    (r : Run E s' acc' ds R t) (hs : s' = {s with next_exn_stamp := s.next_exn_stamp + 1})
    (h' : acc' = write_cons n (LENGTH ts,ExnStamp s.next_exn_stamp) acc) : Run E s acc (Dexn l n ts :: ds) R t :=
  run_cons ((Decls_Dexn ..).mpr ⟨hs,rfl⟩) r (h'.trans (merge_write_cons ..).symm)

/-! constants -/

/-- the expression `x` has the value `w` in every state -/
def Val (e : sem_env v) (x : exp) (w : v) : Prop :=
  no_ptr_eq x ∧ ∀ {ψ : Type} (s : state ψ), evaluate s e [x] = (s, Rval [w])

variable {e : sem_env v} {x y : exp} {u w : v} {i : mlstring} {st : stamp}

theorem val_lit {l : lit} : Val e (Lit l) (Litv l) :=
  ⟨by simp [no_ptr_eq], fun s => by simp [evaluate_def.2.2.1]⟩
theorem val_con0 (hc : getName e.c i = some (0,st)) : Val e (Con (some (Short i)) []) (Conv (some st) []) :=
  have hc := (lookup _ _).trans hc
  ⟨by simp [no_ptr_eq, EVERY], fun s => by
    simp [evaluate_def.1, evaluate_def.2.2.2.2.2.1, do_con_check, hc, LENGTH, REVERSE, build_conv]⟩
theorem val_con1 (hc : getName e.c i = some (1,st)) (hx : Val e x u) :
    Val e (Con (some (Short i)) [x]) (Conv (some st) [u]) :=
  have hc := (lookup _ _).trans hc
  ⟨by simp [no_ptr_eq, EVERY, hx.1], fun s => by
    simp [evaluate_def.2.2.2.2.2.1, do_con_check, hc, LENGTH, REVERSE, build_conv, hx.2]⟩
theorem val_con2 (hc : getName e.c i = some (2,st)) (hx : Val e x u) (hy : Val e y w) :
    Val e (Con (some (Short i)) [x,y]) (Conv (some st) [u,w]) :=
  have hc := (lookup _ _).trans hc
  ⟨by simp [no_ptr_eq, EVERY, hx.1, hy.1], fun s => by
    simp [evaluate_def.2.1, evaluate_def.2.2.2.2.2.1, do_con_check, hc, LENGTH, REVERSE, build_conv, hx.2, hy.2, HD]⟩
theorem val_pair (hx : Val e x u) (hy : Val e y w) : Val e (Con none [x,y]) (Conv none [u,w]) :=
  ⟨by simp [no_ptr_eq, EVERY, hx.1, hy.1], fun s => by
    simp [evaluate_def.2.1, evaluate_def.2.2.2.2.2.1, do_con_check, LENGTH, REVERSE, build_conv, hx.2, hy.2, HD]⟩

/-- a constant -/
theorem run_val {l : locs} {n : mlstring} (hx : Val (merge_env acc E) x u) (hu : u = w)
    (r : Run E s acc' ds R t) (h' : acc' = write n w acc) : Run E s acc (Dlet l (Pvar n) x :: ds) R t := by
  subst hu
  exact run_cons ((Decls_Dlet ..).mpr ⟨hx.1,_,⟨rfl,0,0,hx.2 _⟩,rfl⟩) r (h'.trans (merge_write ..).symm)

/-- a reference -/
theorem run_ref {l : locs} {n m : mlstring} (hx : getName (merge_env acc E).v m = some w)
    (r : Run E s' acc' ds R t) (hs : s' = {s with refs := s.refs ++ [Refv w]})
    (h' : acc' = write n (Loc True s.refs.length) acc) :
    Run E s acc (Dlet l (Pvar n) (App Opref [ast.Ident (Short m)]) :: ds) R t := by
  subst hs
  have hx := (lookup _ _).trans hx
  refine run_cons ((Decls_Dlet (merge_env acc E) s n _ {s with refs := s.refs ++ [Refv w]} _ l).mpr
    ⟨by simp [no_ptr_eq, EVERY],_,⟨rfl,0,0,?_⟩,rfl⟩) r (h'.trans (merge_write ..).symm)
  refine initApp (s := {s with clock := 0}) (rs := s.refs ++ [Refv w]) (vs := [w])
    (by simp [evaluate_def.2.2.2.2.2.2.1, hx]) (by simp) ?_
  delta do_app
  simp [store_alloc, LENGTH]
end Aux.M15PartC

namespace Aux.M15PartC.Meta
open Lean Meta Elab Tactic

/-- close an equation by computation; metavariables are assigned -/
def closeRfl (g : MVarId) : MetaM Unit := g.withContext do
  let some (_,a,b) := (← instantiateMVars (← g.getType)).eq? | throwError "run: no equation{indentD g}"
  unless ← isDefEq a b do throwError "run: not equal{indentD g}"
  g.assign (← mkEqRefl a)

/-- evaluate the declarations; the equations about the environments are solved at the end -/
def runDecls : Nat → MVarId → MetaM (List MVarId)
  | 0, g => return [g]
  | k+1, g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let ds ← whnfR t.getAppArgs[4]!
    if ds.isAppOf ``List.nil then
      let [] ← g.apply (mkConst ``run_nil) | throwError "run: nil"
      return []
    let mut d := ds.getAppArgs[1]!
    if let .fvar x := d then d := (← x.getValue?).getD d
    if d.isAppOf ``ast.dec.Dlocal then
      let r::h2::h1::_ ←g.apply (mkConst ``run_local) | throwError "run: local"
      closeRfl r
      return (← runDecls k h2) ++ (← runDecls k h1)
    if d.isAppOf ``ast.dec.Dlet || d.isAppOf ``ast.dec.Dtype || d.isAppOf ``ast.dec.Dexn then return [g]
    let w ← whnfCore ((← delta? d.appArg!).getD d.appArg!)
    if w.isAppOf ``semanticPrimitives.v.Closure then
      let hd::hw::r::h::_ ←g.apply (mkConst ``run_fun) | throwError "run: fun"
      closeRfl hd; closeRfl hw
      return (← runDecls k r) ++ [h]
    let hd::hw::hn::r::h::_ ←g.apply (mkConst ``run_rec) | throwError "run: rec"
    closeRfl hd; closeRfl hw
    return hn :: (← runDecls k r) ++ [h]

elab "run_decls" : tactic => liftMetaTactic (runDecls 1000)
end Aux.M15PartC.Meta
