import CakeML.Aux.M17PartW.Prim
import CakeML.Aux.M17PartW.Branch
open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

variable {m : Model} {s s' : B α β} {t u w : D α β} {n i j : Nat}
  {env vs : List W} {live corr ks js : Names} {r : BR} {tail : Prop}
  {p q : dataLang.prog} {d : DR} {x y z : bvi.exp} {xs : List bvi.exp}
open closLang (IntOp WordOp WordTest FFI)
open dataLang (op_requires_names op_space_reset)
variable {op : closLang.op} {zs : List V} {names : Option (spt Unit)}

def Applied (m : Model) (s : B α β) (op : closLang.op) (zs : List V) (r : BR) (s' : B α β) :=
  (∃ v, bviSem.do_app op (zs.map m.val) s = Rval (v,s') ∧ r = Rval [v]) ∨
  (∃ i e, op = FFI i ∧ bviSem.do_app op (zs.map m.val) s = Rerr (Rabort (Rffi_error e)) ∧
    r = Rerr (Rabort (Rffi_error e)) ∧ s' = s)

theorem assignCore (ops : Ops m α β) (h : Rel m s u) (fr : Frame t u ks n)
    (ha : Has t.locals ks) (no : Normal op) (app : Applied m s op zs r s')
    (hv : dataSem.get_vars js t.locals = some zs) (cut : dataSem.cut_state_opt names t = some u)
    (ok : op_requires_names op ≠ IS_NONE names)
    (space : data_space.op_space_req op zs.length ≤ u.space) :
    Run m False t ks r s' (.Assign n op js names) [n] (n+1) := by
  rcases app with ⟨v,e,rfl⟩ | ⟨i,x,rfl,e,rfl,rfl⟩
  · obtain ⟨w,z,f,rfl,hr⟩ := appPrim ops h no zs v e space
    obtain ⟨hs,hh,hl,_⟩ := dataProps.do_app_const _ _ _ _ _ f
    have fw : Frame t (dataSem.install_sfs op w) ks n := by
      change Frame t _ _ _
      refine ⟨⟨fr.same.1.trans hs.symm,fr.same.2.trans hh.symm⟩,?_,?_⟩
      · change Keep t.locals w.locals ks; rw [hl]; exact fr.keep
      · change Bound w.locals n; rw [hl]; exact fr.bound
    exact Run.val (u := dataSem.set_var n z (dataSem.install_sfs op w)) hr (by simp)
      (by rw [dataSem.evaluate,if_neg ok]; simp only [hv,cut,f]) (fw.write ha z) (written _ _ _)
  · have f := ops.ffiErr i zs _ u x ⟨h,e⟩
    exact Run.done (Rel.flush (t := dataSem.install_sfs (FFI i) u) h True)
      (by rw [dataSem.evaluate,if_neg ok]; simp only [hv,cut,f]) (.abort _)

theorem namedSpace (h : op_requires_names op) (n : Nat) : data_space.op_space_req op n = 0 := by
  unfold op_requires_names at h
  rcases h with h|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl|⟨_,rfl⟩|rfl|rfl|⟨_,_,rfl⟩|rfl <;> try rfl
  cases op <;> first | rfl | contradiction | (rename_i z; cases z <;> first | rfl | contradiction)

theorem fetchLength {l : Loc} (h : dataSem.get_vars js l = some zs) : zs.length = js.length := by
  induction js generalizing zs with
  | nil => cases h; rfl
  | cons k ks ih =>
    rw [dataSem.get_vars] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    next e => cases h; simp [ih e]

end Aux.M17PartW
