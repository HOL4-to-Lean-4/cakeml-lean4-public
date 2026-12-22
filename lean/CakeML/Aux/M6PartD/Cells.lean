import CakeML.Characteristic.Cf

namespace Aux.M6PartD
open HOL semanticPrimitives set_sep cfHeapsBase cfStore cfApp

theorem withEmp {H : hprop} {i : heap} (h : H i) : STAR emp H i :=
  ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,rfl,h⟩

theorem fromEmp {H : hprop} {i : heap} (h : STAR emp H i) : H i := by
  obtain ⟨a,b,hs,ha,hb⟩ := h
  change a = EMPTY at ha
  subst a
  rwa [← (SPLIT_emp1 _ _).mp hs]

open ast «namespace» cf cfNormalise Classical

theorem appOp {φ : Type} {p : ffi_proj φ} {e : sem_env v} {x : varN} {a : v}
    {o : op} {xs : List exp} {vs : List v} {H : hprop} {Q : res → hprop}
    (hx : exp2v_list {e with v := nsBind x a e.v} xs = some vs)
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ Eval ∧ o ≠ PtrEq)
    (step : ∀ i k s, SPLIT (st2heap p s) (i,k) → H i →
      ∃ rs j z, SPLIT (st2heap p {s with refs := rs}) (j,k) ∧
        Q (.Val z) j ∧ do_app (s.refs,s.ffi) o vs = some ((rs,s.ffi),Rval z)) :
    app p (Closure e x (App o xs)) [a] H Q := by
  rw [app]
  intro i k s hs hi
  obtain ⟨rs,j,z,hj,hz,hd⟩ := step i k s hs hi
  obtain ⟨r,j',g,h,sp,hq,ev⟩ := Aux.M5PartD.primitive hx hj hz ho hd
  exact ⟨_,_,r,j',g,h,sp,rfl,hq,ev⟩

theorem bindLookup (e : «namespace» modN varN v) (x y : varN) (u : v) :
    nsLookup (nsBind x u e) (Short y) = if y = x then some u else nsLookup e (Short y) := by
  cases e
  simp [nsLookup,nsBind,ALOOKUP,eq_comm]

open evaluate evaluateProps

theorem appUpdateErr {φ : Type} {p : ffi_proj φ} {e : sem_env v} {x : varN} {a : v}
    {xs : List exp} {vs : List v} {H : hprop} {Q : res → hprop}
    (hx : exp2v_list {e with v := nsBind x a e.v} xs = some vs)
    (step : ∀ i k s, SPLIT (st2heap p s) (i,k) → H i →
      Q (.Exn sub_exn_v) i ∧ do_app (s.refs,s.ffi) Aupdate vs =
        some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))) :
    app p (Closure e x (App Aupdate xs)) [a] H Q := by
  rw [app]
  intro i k s hs hi
  obtain ⟨hq,hd⟩ := step i k s hs hi
  refine ⟨{e with v := nsBind x a e.v},App Aupdate xs,.Exn sub_exn_v,i,EMPTY,_,
    SPLIT3_of_SPLIT_emp3 _ _ _ hs,rfl,hq,s.clock,s,?_,rfl,rfl,rfl⟩
  simp only [evaluate_ck]
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_list_REVERSE _ _ _ _ hx]
  simp [REVERSE,hd,list_result]

end Aux.M6PartD
