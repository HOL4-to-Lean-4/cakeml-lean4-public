import CakeML.Characteristic.Cf
import CakeML.Basis.ListProg
import CakeML.Basis.MlbasicsProg
import CakeML.Basis.Word8Prog

noncomputable section
open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
namespace Aux.M6PartC
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ α : Type} {p : ffi_proj φ} {e : sem_env v} {H : hprop} {Q : res → hprop}

def sameName : mlstring → mlstring → Bool
  | .implode x, .implode y => decide (x = y)

theorem sameName_iff (x y : mlstring) : sameName x y = true ↔ x = y := by
  cases x; cases y; simp [sameName]

def findName (n : mlstring) : List (mlstring × α) → Option α
  | [] => none
  | (k,x)::l => if sameName k n then some x else findName n l

theorem lookupName (l : List (mlstring × α)) (n : mlstring) : ALOOKUP l n = findName n l := by
  induction l with
  | nil => rfl
  | cons k l ih => cases k; simp [ALOOKUP,findName,sameName_iff,ih]

def lookup : «namespace» mlstring mlstring α → «namespace».id mlstring mlstring → Option α
  | .Bind l _, Short n => findName n l
  | .Bind _ m, Long k n => (findName k m).bind fun t => lookup t n

theorem lookup_eq (ns : «namespace» mlstring mlstring α) (n) : nsLookup ns n = lookup ns n := by
  induction n generalizing ns with
  | Short n => cases ns; simp [nsLookup,lookup,lookupName]
  | Long k n ih =>
    cases ns with
    | Bind l m =>
      simp only [nsLookup,lookup,lookupName]
      cases findName k m <;> simp [ih]

theorem useApp {args : List exp} {fv : v} {xs : List v} {n : «namespace».id modN varN}
    {es : List exp} (ha : app p fv xs H Q)
    (hd : dest_opapp (App Opapp es) = some (Var n,args))
    (hf : lookup e.v n = some fv) (hx : exp2v_list e args = some xs) :
    cf p (App Opapp es) e H Q := by
  rw [cf]
  simp only [hd]
  apply local_elim
  exact ⟨fv,xs,(lookup_eq _ _).trans hf,hx,ha⟩

theorem bindApp {n : Option varN} {es : List exp} {b : exp} {P : v → Prop} {K : hprop}
    (ha : cf p (App Opapp es) e H (POSTv fun x => STAR (set_sep.cond (P x)) K))
    (hb : ∀ x, P x → cf p b {e with v := nsOptBind n x e.v} K Q) :
    cf p (Let n (App Opapp es) b) e H Q := by
  rw [cf,if_neg (by cases n <;> simp [is_bound_Fun])]
  apply local_elim
  refine ⟨_,⟨ha,⟨fun _ _ h => h.2.elim,fun _ _ _ _ h => h.2.elim,fun _ _ h => h.2.elim⟩⟩,?_⟩
  intro x
  change cf p b _ (STAR (set_sep.cond (P x)) K) Q
  rw [Aux.M5PartB.starComm]
  exact local_intro_prop _ _ _ _ (cf_local _ _ _) (hb x)

theorem recOne {f n : mlstring} {b : exp} {x : v}
    (h : cf p b {e with v := nsBind n x (build_rec_env [(f,n,b)] e e.v)} H Q) :
    app p (Recclosure e [(f,n,b)] f) [x] H Q := by
  rw [app]
  exact app_basic_of_cf p _ _ _ () _ () H Q (by simp [do_opapp,find_recfun,ALL_DISTINCT,MAP]) h


theorem appCons {f x y z : v} {u a b : mlstring} {d t : exp}
    (op : do_opapp [f,x] = some (e, Mat (Var (Short u))
      [(Pcon (some (Short (mlit "[]"))) [],d),
       (Pcon (some (Short (mlit "::"))) [Pvar a,Pvar b],t)]))
    (hv : lookup e.v (Short u) = some (Conv (some (TypeStamp (mlit "::") 1 1)) [y,z]))
    (hn : lookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : lookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hab : a ≠ b)
    (ht : cf p t {e with v := nsAppend (alist_to_ns [(b,z),(a,y)]) e.v} H Q) :
    app p f [x] H Q := by
  rw [app,app_basic_iff_htriple_valid _ _ _ _ _ _ _ op]
  intro st i k sp hi
  obtain ⟨r,j,g,h,hs,hq,he⟩ := cf_sound p t _ _ _ ht st i k sp hi
  refine ⟨r,j,g,h,hs,hq,?_⟩
  have ev (s : state φ) :
      evaluate s e [Mat (Var (Short u))
      [(Pcon (some (Short (mlit "[]"))) [],d),
       (Pcon (some (Short (mlit "::"))) [Pvar a,Pvar b],t)]] =
      evaluate s {e with v := nsAppend (alist_to_ns [(b,z),(a,y)]) e.v} [t] := by
    have hvar := exp2v_evaluate (Var (Short u)) e s _ ((lookup_eq _ _).trans hv)
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,hvar]
    simp [can_pmatch_all,MAP,HD,pmatch,pmatch_list,lookup_eq,hn,hc,same_type,same_ctor,
      LENGTH,evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT,Ne.symm hab]
  cases r <;> simp only [evaluate_to_heap,evaluate_ck,ev] at * <;> exact he

theorem retVar {n : «namespace».id modN varN} {x : v} {P : v → Prop}
    (hx : P x) (hn : lookup e.v n = some x) :
    cf p (Var n) e H (POSTv fun y => STAR (set_sep.cond (P y)) H) := by
  rw [cf]
  apply local_elim
  refine ⟨_,(lookup_eq _ _).trans hn,fun i hi => ?_⟩
  exact ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,hx⟩,hi⟩


open ml_translator hiding Eq And
open Word8Prog mlbasicsProg

theorem purePost {P : v → Prop} {x : v} (h : P x) :
    SEP_IMP H (STAR (set_sep.cond (P x)) H) :=
  fun i hi => ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,h⟩,hi⟩

theorem closeCF {n : varN} {x : v} {b : exp}
    (h : cf p b {e with v := nsBind n x e.v} H Q) :
    app p (Closure e n b) [x] H Q := by
  rw [app]
  exact app_basic_of_cf p _ _ _ () _ () H Q rfl h

theorem wordLit (w : word8) (x : v) : WORD8 w x ↔ x = Litv (Word8 w) := by
  have hw : (w2w w : word8) = w := by
    apply BitVec.eq_of_toNat_eq
    simp [w2w,n2w,w2n]
  simp [WORD8,WORD,WORD_v,Aux.dimindex_fin 8 (by decide),hw]

theorem toNum (p : ffi_proj φ) (H : hprop) {w : word8} {x : v} (h : WORD8 w x) :
    app p word8_toint_v [x] H (POSTv fun y => STAR (set_sep.cond (NUM (w2n w) y)) H) := by
  rw [(wordLit _ _).mp h]
  apply closeCF
  rw [cf]
  apply local_elim
  exact ⟨w,(lookup_eq _ _).trans rfl,purePost (H := H) (P := NUM (w2n w)) rfl⟩

theorem fromNum (p : ffi_proj φ) (H : hprop) (n : Nat) :
    app p word8_fromint_v [NUM_v n] H
      (POSTv fun y => STAR (set_sep.cond (WORD8 (n2w n) y)) H) := by
  apply closeCF
  rw [cf]
  apply local_elim
  refine ⟨(n : Int),(lookup_eq _ _).trans rfl,purePost (P := WORD8 (n2w n))
    (x := Litv (Word8 (i2w n))) ?_⟩
  have hn : Num (↑n) = n := by
    exact (Int.ofNat_inj.mp (Classical.epsilon_spec
      (p := fun m : Nat => (n : Int) = m) ⟨n,rfl⟩)).symm
  simp [wordLit,i2w,hn,Int.not_lt.mpr (Int.natCast_nonneg n)]

theorem recMore {f n m : mlstring} {b : exp} {x y : v} {xs : List v}
    (h : app p (Closure {e with v := nsBind n x (build_rec_env [(f,n,Fun m b)] e e.v)} m b)
      (y::xs) H Q) :
    app p (Recclosure e [(f,n,Fun m b)] f) (x::y::xs) H Q := by
  exact Aux.M5PartD.addArg (by simp [do_opapp,find_recfun,ALL_DISTINCT,MAP]) h

theorem closeMore {n m : mlstring} {b : exp} {x y : v} {xs : List v}
    (h : app p (Closure {e with v := nsBind n x e.v} m b) (y::xs) H Q) :
    app p (Closure e n (Fun m b)) (x::y::xs) H Q :=
  Aux.M5PartD.addArg rfl h

theorem sumNum (p : ffi_proj φ) (H : hprop) (m n : Nat) :
    app p plus_v [NUM_v m, NUM_v n] H
      (POSTv fun y => STAR (set_sep.cond (NUM (m + n) y)) H) := by
  apply closeMore
  apply closeCF
  rw [cf]
  apply local_elim
  refine ⟨(m : Int),(n : Int),(lookup_eq _ _).trans rfl,(lookup_eq _ _).trans rfl,
    by simp,by simp,?_,fun _ _ h => h.2.elim,fun _ _ _ _ h => h.2.elim,fun _ _ h => h.2.elim⟩
  intro i hi
  refine ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,?_⟩,hi⟩
  simp [NUM,NUM_v]

theorem mulNum (p : ffi_proj φ) (H : hprop) (m : Nat) :
    app p times_v [NUM_v m, NUM_v 256] H
      (POSTv fun y => STAR (set_sep.cond (NUM (256 * m) y)) H) := by
  apply closeMore
  apply closeCF
  rw [cf]
  apply local_elim
  refine ⟨(m : Int),(256 : Int),(lookup_eq _ _).trans rfl,(lookup_eq _ _).trans rfl,
    by simp,by simp,?_,fun _ _ h => h.2.elim,fun _ _ _ _ h => h.2.elim,fun _ _ h => h.2.elim⟩
  intro i hi
  refine ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,?_⟩,hi⟩
  simp [NUM,NUM_v,Nat.mul_comm]

theorem divNum (p : ffi_proj φ) (H : hprop) (m : Nat) :
    app p div_1_v [NUM_v m, NUM_v 256] H
      (POSTv fun y => STAR (set_sep.cond (NUM (m / 256) y)) H) := by
  apply closeMore
  apply closeCF
  rw [cf]
  apply local_elim
  refine ⟨(m : Int),(256 : Int),(lookup_eq _ _).trans rfl,(lookup_eq _ _).trans rfl,
    by simp,by simp,?_,fun _ _ h => h.2.elim,fun _ _ _ _ h => h.2.elim,fun _ _ h => h.2.elim⟩
  intro i hi
  refine ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,?_⟩,hi⟩
  simp [NUM,NUM_v,int_div,Int.fdiv_eq_ediv_of_nonneg]

end Aux.M6PartC
