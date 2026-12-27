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
set_option maxHeartbeats 1200000

theorem copyTarget (b c : Prop) (src dst : Nat) (i len j : Int) (f g : Prop)
    (ws ds ds' : List (word (Fin 8)))
    (hs : lookup src t.refs = some (.ByteArray f ws))
    (hd : lookup dst t.refs = some (.ByteArray g ds))
    (hc : copy_array (ws,i) len (some (ds,j)) = some ds') :
    dataSem.do_app_aux (.MemOp (.CopyByte False))
      [.RefPtr b src,.Number i,.Number len,.RefPtr c dst,.Number j] t =
      Rval (dataSem.Unit,{t with refs := sptree.insert dst (.ByteArray g ds') t.refs}) := by
  simp only [dataSem.do_app_aux,↓reduceIte,hs,hd,hc]

theorem lookupBytes (ops : Ops m α β) (h : Rel m s t) {k b ds}
    (hk : FLOOKUP s.refs k = some (.ByteArray b ds)) : lookup k t.refs = some (.ByteArray b ds) := by
  rw [h.2.2.2.2.2.1 k,Aux.lookup_map] at hk
  obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp hk
  rw [hr,(ops.bytes _ _ _).mp he]

theorem updateBytes (ops : Ops m α β) (h : Rel m s t) (k b ds) :
    Rel m {s with refs := FUPDATE s.refs (k,.ByteArray b ds)}
      {t with refs := sptree.insert k (.ByteArray b ds) t.refs} := by
  obtain ⟨a,c,d,e,f,g,i,j,l⟩ := h
  refine ⟨a,c,d,e,f,?_,i,j,l⟩
  intro n
  simp only [FLOOKUP,Aux.look_FUPDATE,Aux.lookup_map,Aux.lookup_insert]
  split
  · exact congrArg some ((ops.bytes _ _ _).mpr rfl).symm
  · have := g n
    rw [Aux.lookup_map] at this
    exact this

end Aux.M17PartW
