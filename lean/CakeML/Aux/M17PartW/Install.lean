import CakeML.Aux.M17PartW.Spec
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
open sptree (wf insert union fromAList domain)
open closLang (Install IntOp WordOp MemOp ThunkOp FFI)

structure Ops (m : Model) (α β : Type) : Prop where
  number : ∀ x i, m.val x = .Number i ↔ x = .Number i
  refptr : ∀ x b i, m.val x = .RefPtr b i ↔ x = .RefPtr b i
  code : ∀ i, m.val (.CodePtr i) = .CodePtr i
  unit : m.val dataSem.Unit = bvlSem.Unit
  bytes : ∀ r b ds, m.ref r = .ByteArray b ds ↔ r = .ByteArray b ds
  words : ∀ x, bvlSem.v_to_words (m.val x) = dataSem.v_to_words x
  string : ∀ refs rs, (∀ k, FLOOKUP refs k = lookup k (sptree.map m.ref rs)) →
    ∀ x, bvlSem.v_to_mlstring refs (m.val x) = dataSem.v_to_mlstring rs x
  ffiErr : ∀ i zs (s : B α β) t e, Rel m s t ∧
    bviSem.do_app (FFI i) (zs.map m.val) s = Rerr (Rabort (Rffi_error e)) →
    dataSem.do_app (FFI i) zs t = Rerr (Rabort (Rffi_error e))
  prim : ∀ op (t : D α β) s (zs : List V) v s',
    op ≠ Install ∧ op ≠ IntOp .Greater ∧ op ≠ IntOp .GreaterEq ∧
    op ≠ WordOp (.WordTest .W8 (.Compare .Gt)) ∧ op ≠ WordOp (.WordTest .W8 (.Compare .Geq)) ∧
    op ≠ MemOp (.CopyByte False) ∧ op ≠ ThunkOp .ForceThunk ∧ Rel m s t ∧
    bviSem.do_app op (zs.map m.val) s = Rval (v,s') →
    ∃ u x, dataSem.do_app_aux op zs t = Rval (x,u) ∧ v = m.val x ∧ Rel m s' u

variable {X : Type}
theorem inserted (x : X) (t : spt X) (k : Nat) : insert k x t ≠ LN := by
  intro e
  have h := Aux.lookup_insert_same x k t
  rw [e,Aux.lookup_LN] at h; contradiction

theorem wfIns (x : X) (t : spt X) (k : Nat) (h : wf t) : wf (insert k x t) := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · cases t <;> simp_all [Aux.insert_zero,wf]
    · have h' := ih j (by omega)
      cases t <;> simp_all [Aux.insert_odd,wf,sptree.isEmpty,inserted]
    · have h' := ih j (by omega)
      cases t <;> simp_all [Aux.insert_even,wf,sptree.isEmpty,inserted]

theorem wfList (xs : List (Nat × X)) : wf (fromAList xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact wfIns _ _ _ ih

theorem unEmpty (a b : spt X) : union a b = LN ↔ a = LN ∧ b = LN := by
  cases a <;> cases b <;> simp [union]

theorem wfUnion (a b : spt X) (h : wf a) (g : wf b) : wf (union a b) := by
  induction a generalizing b <;> cases b <;> simp_all [union,wf,sptree.isEmpty,unEmpty] <;> grind

abbrev Part := Nat × Nat × bvi.exp × backend_common.metadata
def convert (p : Nat × bvi.exp × backend_common.metadata) := (p.1,compile_exp p.1 p.2.1,p.2.2)

theorem Codes.extend {c d} (h : Codes c d) (ps : List Part) :
    Codes (union c (fromAList ps)) (union d (fromAList (compile_prog ps))) := by
  have atKey (k : Nat) : lookup k d = (lookup k c).map convert := by
    cases e : lookup k c with
    | none =>
      cases f : lookup k d with
      | none => rfl
      | some x =>
        have hd := (Aux.domain_iff _ _).mpr ⟨x,f⟩
        rw [← h.2.2.1,Aux.domain_iff] at hd
        simp [e] at hd
    | some a => exact h.2.2.2 _ _ _ _ e
  have listKey (k : Nat) : ALOOKUP (compile_prog ps) k = (ALOOKUP ps k).map convert := by
    induction ps with
    | nil => rfl
    | cons a ps ih =>
      obtain ⟨i,n,x,md⟩ := a
      simp only [compile_prog,MAP,List.map_cons,compile_part,ALOOKUP] at *
      split <;> first | exact ih | rfl
  have both (k : Nat) :
      lookup k (union d (fromAList (compile_prog ps))) =
      (lookup k (union c (fromAList ps))).map convert := by
    rw [Aux.lookup_union,Aux.lookup_union,Aux.lookup_fromAList,Aux.lookup_fromAList,atKey,listKey]
    cases lookup k c <;> rfl
  refine ⟨wfUnion _ _ h.1 (wfList _),wfUnion _ _ h.2.1 (wfList _),?_,?_⟩
  · funext k; apply propext
    rw [Aux.domain_iff,Aux.domain_iff,both]
    cases lookup k (union c (fromAList ps)) <;> simp
  · intro k x n md e; rw [both,e]; rfl

theorem install (ops : Ops m α β) (h : Rel m s t) (zs : List V) (v : W)
    (e : bviSem.do_app Install (zs.map m.val) s = Rval (v,s')) :
    ∃ u x, dataSem.do_install (α := V) zs t = Rval (x,u) ∧ v = m.val x ∧ Rel m s' u := by
  obtain ⟨clk,aw,codes,oracle,comp,refs,ffi,gl,ptr⟩ := h
  rw [bviSem.do_app,if_pos rfl] at e
  unfold bviSem.do_install at e
  rcases zs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩⟩ <;> simp only [List.map_cons,List.map_nil] at e <;> try contradiction
  ·
    simp only [ops.words,ops.string _ _ refs,ne_eq,ops.number,comp] at e
    rw [dataSem.do_install]
    simp only [oracle,Function.comp_apply,PAIR_MAP,I,misc.shift_seq,ptr]
    cases h₁ : dataSem.v_to_mlstring t.refs a <;> simp only [h₁] at e ⊢
    · contradiction
    cases h₂ : dataSem.v_to_words b <;> simp only [h₂] at e ⊢
    · contradiction
    split at e
    · contradiction
    next hn =>
      split
      next he => exact (hn he).elim
      cases hor : s.compile_oracle 0 with
      | mk cfg ps =>
        simp only [hor] at e ⊢
        split at e
        next =>
          cases hc : t.compile cfg (compile_prog ps) <;> simp only [hc] at e ⊢
          · cases ps <;> contradiction
          cases ps with
          | nil => contradiction
          | cons p ps =>
            obtain ⟨k,n,x,md⟩ := p
            simp only [compile_prog,MAP,List.map_cons,compile_part]
            rename_i triple
            obtain ⟨bs,ds,cfg'⟩ := triple
            simp only at e
            split at e
            next yes =>
              cases e
              rw [if_pos yes]
              refine ⟨_,_,rfl,(ops.code k).symm,clk,aw,codes.extend ((k,n,x,md)::ps),?_,rfl,refs,ffi,gl,rfl⟩
              rfl
            · contradiction
        · contradiction


end Aux.M17PartW
