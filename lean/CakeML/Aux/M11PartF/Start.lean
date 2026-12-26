import CakeML.Aux.M11PartF.Stubs
import CakeML.Aux.M11PartF.Pipeline

/-! Facts about the initial target code of BVL-to-BVI. -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvi backend_common bvl_to_bvi

theorem stub_lookups (s kk : Nat) (code : List (Nat × Nat × bvi.exp × metadata)) :
    sptree.lookup AllocGlobal_location (sptree.fromAList (stubs s kk ++ code)) =
      some (AllocGlobal_code.1, AllocGlobal_code.2, Metadata (mlstring.mlit "AllocGlobal") [Stub]) ∧
    sptree.lookup ListLength_location (sptree.fromAList (stubs s kk ++ code)) =
      some (ListLength_code.1, ListLength_code.2, Metadata (mlstring.mlit "ListLength") [Stub]) ∧
    sptree.lookup FromListByte_location (sptree.fromAList (stubs s kk ++ code)) =
      some (FromListByte_code.1, FromListByte_code.2, Metadata (mlstring.mlit "FromListByte") [Stub]) ∧
    sptree.lookup ToListByte_location (sptree.fromAList (stubs s kk ++ code)) =
      some (ToListByte_code.1, ToListByte_code.2, Metadata (mlstring.mlit "ToListByte") [Stub]) ∧
    sptree.lookup SumListLength_location (sptree.fromAList (stubs s kk ++ code)) =
      some (SumListLength_code.1, SumListLength_code.2, Metadata (mlstring.mlit "SumListLength") [Stub]) ∧
    sptree.lookup ConcatByte_location (sptree.fromAList (stubs s kk ++ code)) =
      some (ConcatByte_code.1, ConcatByte_code.2, Metadata (mlstring.mlit "ConcatByte") [Stub]) := by
  simp only [Aux.lookup_fromAList, stubs, List.cons_append, ALOOKUP]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]

theorem mem_dom {α : Type} (l : List (Nat × α)) (k : Nat) :
    sptree.domain (sptree.fromAList l) k ↔ k ∈ l.map Prod.fst := by
  rw [Aux.domain_iff, Aux.lookup_fromAList]
  have h := Aux.ALOOKUP_none_iff l k
  cases hl : ALOOKUP l k with
  | none => simp only [reduceCtorEq, exists_false, false_iff]; exact h.1 hl
  | some v =>
    refine ⟨fun _ => ?_, fun _ => ⟨v, rfl⟩⟩
    exact List.mem_map.2 ⟨(k, v), Aux.ALOOKUP_some_mem _ _ _ hl, rfl⟩

/-- The target code of a program: names, entries, installed auxiliary code. -/
theorem start_code {s kk n m : Nat} {prog : List (Nat × Nat × bvl.exp × metadata)}
    {c : misc.app_list (Nat × Nat × bvi.exp × metadata)}
    (h : compile_list n prog = (c, m)) :
    (∀ v, sptree.domain (sptree.fromAList (stubs s kk ++ misc.append c)) v → 80 ≤ v →
      (∃ k, sptree.domain (sptree.fromAList prog) k ∧ v = 80 + 4 * k) ∨ (∃ k, v = 80 + 4 * k + 1 ∧ k < m)) ∧
    (∀ name arity exp md, sptree.lookup name (sptree.fromAList prog) = some (arity, exp, md) →
      ∃ n0 c0 aux n1, compile_exps n0 [exp] = ([c0], aux, n1) ∧
        sptree.lookup (nm name) (sptree.fromAList (stubs s kk ++ misc.append c)) =
          some (arity, bvi_let.compile_exp c0, md) ∧
        IS_SUBLIST ((stubs s kk ++ misc.append c).map (fun (n, a, b, _) => (n, a, b))) (misc.append aux) ∧
        exp ∈ prog.map (fun p => p.2.2.1)) := by
  constructor
  · intro v hv h80
    rw [mem_dom, List.map_append] at hv
    rcases List.mem_append.1 hv with hv | hv
    · have := (mem_stubs _ _ _).1 hv; omega
    · rcases ((compile_list_rel h).names v).1 hv with ⟨k, hk, e⟩ | ⟨k, e, _, hk⟩
      · exact .inl ⟨k, (mem_dom _ _).2 hk, e⟩
      · exact .inr ⟨k, e, hk⟩
  · intro name arity exp md hl
    rw [Aux.lookup_fromAList] at hl
    obtain ⟨n0, c0, aux, n1, h1, h2, h3⟩ := list_imp prog n c m name arity exp md h hl
    refine ⟨n0, c0, aux, n1, h1, ?_, ?_, ?_⟩
    · rw [Aux.lookup_fromAList, alookup_skip]
      · exact h2
      · intro hx; have := (mem_stubs _ _ _).1 hx; rw [nm_eq] at this; omega
    · rw [List.map_append]; exact sublist_append_left _ _ _ h3
    · exact List.mem_map.2 ⟨_, Aux.ALOOKUP_some_mem _ _ _ hl, rfl⟩

end Aux.M11PartF
