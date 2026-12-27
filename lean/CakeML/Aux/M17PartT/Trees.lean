import CakeML.Aux.PartA.Spt
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.BviToData

namespace Aux.M17PartT
open HOL sptree

theorem insert_present (k : Nat) (t : spt Unit) (h : lookup k t = some ()) :
    sptree.insert k () t = t := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · cases t <;> simp_all [lookup, insert_zero]
    · cases t <;> simp only [lookup_LN, lookup_LS_odd, lookup_BN_odd, lookup_BS_odd,
        insert_odd] at * <;> try contradiction
      all_goals rw [ih m (by omega) _ h]
    · cases t <;> simp only [lookup_LN, lookup_LS_even, lookup_BN_even, lookup_BS_even,
        insert_even] at * <;> try contradiction
      all_goals rw [ih m (by omega) _ h]

theorem wf_ins {α : Type} (k : Nat) (v : α) (t : spt α) (h : wf t) :
    wf (sptree.insert k v t) := by
  have ne (n : Nat) (s : spt α) : sptree.insert n v s ≠ LN := by
    intro e
    have q := lookup_insert_same v n s
    rw [e, lookup_LN] at q
    contradiction
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    rcases key_cases k with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · cases t <;> simp_all [insert_zero, wf]
    · specialize ih m (by omega)
      have h0 := ih LN True.intro
      cases t <;> simp [wf, insert_odd, isEmpty, ne, h0] at h ⊢ <;> grind [wf]
    · specialize ih m (by omega)
      have h0 := ih LN True.intro
      cases t <;> simp [wf, insert_even, isEmpty, ne, h0] at h ⊢ <;> grind [wf]

theorem wf_alist {α : Type} (ps : List (Nat × α)) : wf (fromAList ps) := by
  induction ps with
  | nil => exact True.intro
  | cons p ps ih => exact wf_ins p.1 p.2 _ ih

theorem omap {α β : Type} (f : α → β) (x : Option α) : OPTION_MAP f x = x.map f := by
  cases x <;> rfl

theorem update {α β : Type} {f : α → β} {r : fmap Nat β} {s : spt α}
    (h : ∀ n, FLOOKUP r n = OPTION_MAP f (lookup n s)) (k : Nat) (v : α) :
    ∀ n, FLOOKUP (FUPDATE r (k, f v)) n = OPTION_MAP f (lookup n (sptree.insert k v s)) := by
  intro n
  rw [lookup_insert]
  by_cases e : n = k <;> simp [FLOOKUP, FUPDATE, e, OPTION_MAP] <;> exact h n

theorem remove {α β : Type} {f : α → β} {r : fmap Nat β} {s : spt α}
    (h : ∀ n, FLOOKUP r n = OPTION_MAP f (lookup n s)) (k : Nat) :
    ∀ n, FLOOKUP (fdomsub r k) n = OPTION_MAP f (lookup n (delete k s)) := by
  intro n
  rw [lookup_delete]
  by_cases e : n = k <;>
    simp [FLOOKUP, fdomsub, DRESTRICT, COMPL, INSERT, EMPTY, e, OPTION_MAP] <;> exact h n

end Aux.M17PartT

namespace Aux.M17PartT
open HOL sptree
theorem alookup_compile {α : Type} (ps : List (Nat × Nat × bvi.exp × α)) (k : Nat) :
  ALOOKUP (bvi_to_data.compile_prog ps) k =
    OPTION_MAP (fun (n,e,md) => (n,bvi_to_data.compile_exp n e,md)) (ALOOKUP ps k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,n,e,md⟩
    simp only [bvi_to_data.compile_prog, MAP, List.map_cons, bvi_to_data.compile_part,
      ALOOKUP]
    split <;> simp_all [bvi_to_data.compile_prog, MAP, OPTION_MAP]
end Aux.M17PartT
