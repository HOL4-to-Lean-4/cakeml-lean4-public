import CakeML.Aux.M17PartW.Install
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
open semanticPrimitives (copy_array)
abbrev copyOp := closLang.MemOp (.CopyByte False)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem forceBad (vs : List W) (s : B α β) :
    bviSem.do_app (.ThunkOp .ForceThunk) vs s = Rerr (Rabort Rtype_error) := by
  rw [bviSem.do_app,if_neg (by simp)]
  have aux : bviSem.do_app_aux (.ThunkOp .ForceThunk) vs s = some none := rfl
  rw [aux]
  have lower : bvlSem.do_app (.ThunkOp .ForceThunk) vs (bviSem.bvi_to_bvl s) = bvlSem.Error := by
    simp [bvlSem.do_app]
  rw [lower]

theorem copySource (vs : List W) (v : W) (e : bviSem.do_app copyOp vs s = Rval (v,s')) :
    ∃ b c src dst i len j f g ws ds ds',
      vs = [.RefPtr b src,.Number i,.Number len,.RefPtr c dst,.Number j] ∧
      FLOOKUP s.refs src = some (.ByteArray f ws) ∧ FLOOKUP s.refs dst = some (.ByteArray g ds) ∧
      copy_array (ws,i) len (some (ds,j)) = some ds' ∧ v = bvlSem.Unit ∧
      s' = {s with refs := FUPDATE s.refs (dst,.ByteArray g ds')} := by
  rw [bviSem.do_app,if_neg (by simp [copyOp])] at e
  have aux : bviSem.do_app_aux copyOp vs s = some none := rfl
  rw [aux] at e
  simp only [bvlSem.do_app] at e
  split at e
  all_goals try contradiction
  rename_i val t eq
  cases e
  split at eq <;> try contradiction
  all_goals
    rename_i heq
    cases heq
    rw [if_neg (by simp)] at eq
    try contradiction
  split at eq <;> try contradiction
  rename_i hs hd
  split at eq <;> try contradiction
  rename_i hc
  cases eq
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,hs,hd,hc,rfl,rfl⟩

end Aux.M17PartW
