/-
  Auxiliary (milestone 24, part D): the declarations of a program, one after the other.
-/
import CakeML.Aux.M7PartB.Initializers
import CakeML.Aux.M7PartE.Cert
import CakeML.Translator.MlProg

noncomputable section
open Classical
namespace Aux.M24PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate evaluateProps ml_prog
open Aux.M7PartE (getName getName_eq pick pick_ok nodup nodup_ok)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! expressions with a value that do not change the state -/

def PureE (e : sem_env v) (a : exp) (x : v) : Prop :=
  no_ptr_eq a ∧ ∀ (φ : Type) (s : state φ), evaluate s e [a] = (s,Rval [x])

section
variable {e : sem_env v} {a b : exp} {x y : v} {n : «namespace».id mlstring mlstring} {t : stamp}

theorem pureCast (h : PureE e a x) (k : x = y) : PureE e a y := k ▸ h

theorem pureLit (l : ast.lit) : PureE e (Lit l) (Litv l) :=
  ⟨by simp [no_ptr_eq], fun _ _ => by simp [evaluate_def.2.2.1]⟩

theorem pureVar (h : getName e.v n = some x) : PureE e (ast.Ident n) x := by
  rw [getName_eq] at h
  exact ⟨by simp [no_ptr_eq], fun _ _ => by rw [evaluate_def.2.2.2.2.2.2.1, h]⟩

theorem pureCon0 (h : getName e.c n = some (0,t)) : PureE e (Con (some n) []) (Conv (some t) []) := by
  rw [getName_eq] at h
  exact ⟨by simp [no_ptr_eq,EVERY], fun _ _ => by
    simp [evaluate_def.1,evaluate_def.2.2.2.2.2.1,do_con_check,h,LENGTH,REVERSE,build_conv]⟩

theorem pureCon1 (h : getName e.c n = some (1,t)) (ha : PureE e a x) :
    PureE e (Con (some n) [a]) (Conv (some t) [x]) := by
  rw [getName_eq] at h
  exact ⟨by simp [no_ptr_eq,EVERY,ha.1], fun φ s => by
    simp [evaluate_def.2.2.2.2.2.1,do_con_check,h,LENGTH,REVERSE,build_conv,ha.2 φ]⟩

theorem pureCon2 (h : getName e.c n = some (2,t)) (ha : PureE e a x) (hb : PureE e b y) :
    PureE e (Con (some n) [a,b]) (Conv (some t) [x,y]) := by
  rw [getName_eq] at h
  exact ⟨by simp [no_ptr_eq,EVERY,ha.1,hb.1], fun φ s => by
    simp [evaluate_def.2.1,evaluate_def.2.2.2.2.2.1,do_con_check,h,LENGTH,REVERSE,build_conv,ha.2 φ,hb.2 φ,HD]⟩

theorem purePair (ha : PureE e a x) (hb : PureE e b y) :
    PureE e (Con none [a,b]) (Conv none [x,y]) :=
  ⟨by simp [no_ptr_eq,EVERY,ha.1,hb.1], fun φ s => by
    simp [evaluate_def.2.1,evaluate_def.2.2.2.2.2.1,do_con_check,REVERSE,build_conv,ha.2 φ,hb.2 φ,HD]⟩

theorem pureMat {ps : List (pat × exp)} {bs : List (varN × v)} {d : exp} (ha : PureE e a x)
    (hn : EVERY (fun p => no_ptr_eq p.2) ps) (hp : pick e.c x ps = some (bs,d))
    (hd : PureE (Aux.M7PartE.bindAll bs e) d y) : PureE e (Mat a ps) y := by
  refine ⟨by simpa [no_ptr_eq] using And.intro ha.1 hn, fun φ s => ?_⟩
  obtain ⟨h1,h2⟩ := pick_ok e s x bs d ps hp
  have h3 := h2 s.clock
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1, ha.2 φ]
  simp only [HD]
  rw [if_pos h1]
  exact h3.trans (hd.2 φ s)
end

/-! declarations: `Rest e s a ds out u` continues after declarations with the result `a` -/

def Rest {φ : Type} (e : sem_env v) (s : state φ) (a : sem_env v) (ds : List dec) (out : sem_env v)
    (u : state φ) : Prop :=
  ∀ s0 ds0, Decls e s0 ds0 a s → Decls e s0 (ds0 ++ ds) out u

section
variable {φ : Type} {e a a' b c out : sem_env v} {s t u : state φ} {ds l1 l2 : List dec} {d : dec}
  {n f : mlstring} {body x : exp} {w : v} {l : locs}

theorem restNil : Rest e s a [] a s := by
  intro s0 ds0 h
  rw [List.append_nil]
  exact h

theorem restCons (h : Decls (merge_env a e) s [d] b t) (hb : merge_env b a = a') (r : Rest e t a' ds out u) :
    Rest e s a (d :: ds) out u := by
  intro s0 ds0 k
  have := r s0 (ds0 ++ [d]) ((Decls_APPEND ..).mpr ⟨a,b,s,k,h,hb.symm⟩)
  rwa [List.append_assoc] at this

theorem restRun (r : Rest e s empty_env ds out u) : Decls e s ds out u :=
  r s [] ((Decls_NIL _ _ () () _ _).mpr ⟨rfl,rfl⟩)

theorem mergeEmpty (a : sem_env v) : merge_env empty_env a = a := by
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

theorem mergeWrite (a : sem_env v) : merge_env (write n w empty_env) a = write n w a := by
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

theorem writeMerge (a b : sem_env v) : merge_env (write n w b) a = write n w (merge_env b a) := by
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩; rcases b with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

theorem mergeRec (fs : List (varN × varN × exp)) (a : sem_env v) :
    merge_env (write_rec fs e empty_env) a = write_rec fs e a := by
  unfold write_rec
  have key : ∀ gs : List (varN × varN × exp),
      merge_env (gs.foldr (fun f r => write f.1 (Recclosure e fs f.1) r) empty_env) a =
        gs.foldr (fun f r => write f.1 (Recclosure e fs f.1) r) a := by
    intro gs
    induction gs with
    | nil => exact mergeEmpty a
    | cons g gs ih => rw [List.foldr_cons, List.foldr_cons, writeMerge, ih]
  exact key fs

/-- a function; `v` is the value in the certificate theorems -/
theorem restFun (a' : sem_env v) (hw : w = Closure (merge_env a e) n body) (ha : write f w a = a')
    (r : Rest e s a' ds out u) : Rest e s a (Dlet l (Pvar f) (Fun n body) :: ds) out u := by
  refine restCons (b := write f w empty_env) (t := s) ?_ ((mergeWrite a).trans ha) r
  subst hw
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq],_,⟨rfl,0,0,evaluate.eq_8 _ _ _ _⟩,rfl⟩

theorem restRec {fs : List (varN × varN × exp)} (a' : sem_env v)
    (hd : nodup (fs.map Prod.fst) = true) (ha : write_rec fs (merge_env a e) a = a')
    (r : Rest e s a' ds out u) : Rest e s a (Dletrec l fs :: ds) out u :=
  restCons ((Decls_Dletrec ..).mpr ⟨rfl,nodup_ok _ hd,rfl⟩) ((mergeRec fs a).trans ha) r

theorem restVal (a' : sem_env v) (h : PureE (merge_env a e) x w) (ha : write f w a = a')
    (r : Rest e s a' ds out u) : Rest e s a (Dlet l (Pvar f) x :: ds) out u := by
  refine restCons (b := write f w empty_env) (t := s) ?_ ((mergeWrite a).trans ha) r
  exact (Decls_Dlet ..).mpr ⟨h.1,w,⟨rfl,0,0,h.2 φ _⟩,rfl⟩

/-- allocation of a reference -/
theorem restRef {n : «namespace».id mlstring mlstring} (a' : sem_env v) (k : Nat)
    (h : getName (merge_env a e).v n = some w) (hk : s.refs.length = k)
    (ha : write f (Loc True k) a = a')
    (r : Rest e {s with refs := s.refs ++ [Refv w]} a' ds out u) :
    Rest e s a (Dlet l (Pvar f) (App Opref [ast.Ident n]) :: ds) out u := by
  refine restCons (b := write f (Loc True k) empty_env) ?_ ((mergeWrite a).trans ha) r
  refine (Decls_Dlet ..).mpr ⟨by simp [no_ptr_eq,EVERY],_,⟨rfl,0,0,?_⟩,rfl⟩
  refine Aux.M7PartB.initApp (s := {s with clock := 0}) (rs := s.refs ++ [Refv w]) (vs := [w])
    ((pureVar h).2 φ _) (by simp) ?_
  subst hk
  delta do_app
  simp [store_alloc,LENGTH]

theorem restLocal (h1 : Rest (merge_env a e) s empty_env l1 b t)
    (h2 : Rest (merge_env b (merge_env a e)) t empty_env l2 c u) (hc : merge_env c a = out) :
    Rest e s a [Dlocal l1 l2] out u :=
  restCons (Decls_Dlocal _ _ _ _ _ _ _ _ (restRun h1) (restRun h2)) hc restNil

theorem restMod (h1 : Rest (merge_env a e) s empty_env l1 b u)
    (hc : merge_env (write_mod n b empty_env) a = out) : Rest e s a [Dmod n l1] out u :=
  restCons ((Decls_Dmod ..).mpr ⟨_,_,restRun h1,rfl,rfl⟩) hc restNil

/-- types, exceptions and abbreviations -/
theorem restType {tds : List (List tvarN × mlstring × List (mlstring × List ast_t))} (a' : sem_env v)
    (hd : tds.all (fun d => Aux.M7PartB.namesOk (d.2.2.map Prod.fst)) = true)
    (ha : merge_env (write_tdefs s.next_type_stamp tds empty_env) a = a')
    (r : Rest e {s with next_type_stamp := s.next_type_stamp + LENGTH tds} a' ds out u) :
    Rest e s a (Dtype l tds :: ds) out u :=
  restCons ((Decls_Dtype ..).mpr ⟨Aux.M7PartB.ctorCheck tds hd,rfl,rfl⟩) ha r

theorem restExn {ts : List ast_t} (a' : sem_env v)
    (ha : merge_env (write_cons n (LENGTH ts,ExnStamp s.next_exn_stamp) empty_env) a = a')
    (r : Rest e {s with next_exn_stamp := s.next_exn_stamp + 1} a' ds out u) :
    Rest e s a (Dexn l n ts :: ds) out u :=
  restCons ((Decls_Dexn ..).mpr ⟨rfl,rfl⟩) ha r

theorem restAbbrev {ts : List tvarN} {ty : ast_t} (r : Rest e s a ds out u) :
    Rest e s a (Dtabbrev l ts n ty :: ds) out u :=
  restCons ((Decls_Dtabbrev ..).mpr ⟨rfl,rfl⟩) (mergeEmpty a) r
end

end Aux.M24PartD
