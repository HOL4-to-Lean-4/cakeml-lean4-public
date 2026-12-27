import CakeML.Aux.M17PartW.Compare
import CakeML.Aux.M17PartW.Copy
import CakeML.Aux.M17PartW.CopyTarget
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
open closLang (Install IntOp WordOp MemOp ThunkOp FFI)

theorem copyPrim (ops : Ops m α β) (h : Rel m s t) (zs : List V) (v : W)
    (e : bviSem.do_app copyOp (zs.map m.val) s = Rval (v,s')) :
    ∃ u x, dataSem.do_app_aux copyOp zs t = Rval (x,u) ∧ v = m.val x ∧ Rel m s' u := by
  obtain ⟨b,c,src,dst,i,len,j,f,g,ws,ds,ds',eq,hs,hd,hc,rfl,rfl⟩ := copySource _ _ e
  rcases zs with _|⟨a,_|⟨b',_|⟨c',_|⟨d,_|⟨e',_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;>
    simp [ops.number,ops.refptr] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨_,_,copyTarget b c src dst i len j f g ws ds ds' (lookupBytes ops h hs)
    (lookupBytes ops h hd) hc,ops.unit.symm,updateBytes ops h dst g ds'⟩

def Normal (op : closLang.op) := op ≠ IntOp .Greater ∧ op ≠ IntOp .GreaterEq ∧
  op ≠ WordOp (.WordTest .W8 (.Compare .Gt)) ∧ op ≠ WordOp (.WordTest .W8 (.Compare .Geq))

theorem appPrim (ops : Ops m α β) (h : Rel m s t) {op : closLang.op} (no : Normal op)
    (zs : List V) (v : W) (e : bviSem.do_app op (zs.map m.val) s = Rval (v,s'))
    (space : data_space.op_space_req op zs.length ≤ t.space) :
    ∃ u x, dataSem.do_app op zs t = Rval (x,u) ∧ v = m.val x ∧ Rel m s' u := by
  rw [dataSem.do_app]
  split
  next hi =>
    subst op
    exact install ops (t := {t with stack_max := none, stack_frame_sizes := LN}) h _ _ e
  next hi =>
    obtain ⟨n₁,n₂,n₃,n₄⟩ := no
    have nh : ¬ IN op (LIST_TO_SET [IntOp .Greater, IntOp .GreaterEq]) := by
      simp [IN,LIST_TO_SET,n₁,n₂]
    rw [if_neg nh]
    have hs : ∃ u, dataSem.do_space op zs t = some u ∧ Rel m s u := by
      unfold dataSem.do_space
      split
      · exact ⟨_,rfl,h⟩
      split
      · exact ⟨_,rfl,h⟩
      rw [dataSem.consume_space,if_neg (Nat.not_lt.mpr space)]
      exact ⟨_,rfl,h⟩
    obtain ⟨u,hu,rel⟩ := hs
    rw [hu]
    have h' : Rel m s (dataSem.do_stack op zs (dataSem.do_lim_safe u op zs)) := rel
    by_cases c : op = copyOp
    · subst op; exact copyPrim ops h' _ _ e
    by_cases f : op = ThunkOp .ForceThunk
    · subst op; rw [forceBad] at e; contradiction
    exact ops.prim op _ _ _ _ _ ⟨hi,n₁,n₂,n₃,n₄,c,f,h',e⟩

end Aux.M17PartW
