import CakeML.Compiler.Backend.Proofs.DataToWordProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.DataProps

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open sptree (lookup domain)
open backend_common (metadata)

/-- Choose a preimage for each value while preserving the exact tree shape.
The predicate may depend on the address, even when two leaves hold equal values. -/
theorem liftTree {A B : Type} (f : A → B) (t : spt B) (P : Nat → A → Prop)
    (h : ∀ i x, lookup i t = some x → ∃ y, f y = x ∧ P i y) :
    ∃ u, sptree.map f u = t ∧ ∀ i y, lookup i u = some y → P i y := by
  induction t generalizing P with
  | LN => exact ⟨LN, rfl, by simp [Aux.lookup_LN]⟩
  | LS x =>
    obtain ⟨y, rfl, hy⟩ := h 0 x (Aux.lookup_LS_zero x)
    refine ⟨LS y, rfl, ?_⟩
    intro i v hv
    by_cases e : i = 0
    · subst i; rw [Aux.lookup_LS_zero] at hv; cases hv; exact hy
    · simp [lookup, e] at hv
  | BN l r il ir =>
    obtain ⟨a, ha, pa⟩ := il (fun i => P (2*i+2))
      (fun i x e => h _ x ((Aux.lookup_BN_even i l r).trans e))
    obtain ⟨b, hb, pb⟩ := ir (fun i => P (2*i+1))
      (fun i x e => h _ x ((Aux.lookup_BN_odd i l r).trans e))
    refine ⟨BN a b, by rw [sptree.map, ha, hb], ?_⟩
    intro i v hv
    rcases Aux.key_cases i with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [Aux.lookup_BN_zero] at hv; contradiction
    · exact pb j v ((Aux.lookup_BN_odd j a b).symm.trans hv)
    · exact pa j v ((Aux.lookup_BN_even j a b).symm.trans hv)
  | BS l x r il ir =>
    obtain ⟨y, rfl, hy⟩ := h 0 x (Aux.lookup_BS_zero l x r)
    obtain ⟨a, ha, pa⟩ := il (fun i => P (2*i+2))
      (fun i x e => h _ x ((Aux.lookup_BS_even i l _ r).trans e))
    obtain ⟨b, hb, pb⟩ := ir (fun i => P (2*i+1))
      (fun i x e => h _ x ((Aux.lookup_BS_odd i l _ r).trans e))
    refine ⟨BS a y b, by rw [sptree.map, ha, hb], ?_⟩
    intro i v hv
    rcases Aux.key_cases i with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [Aux.lookup_BS_zero] at hv; cases hv; exact hy
    · exact pb j v ((Aux.lookup_BS_odd j a y b).symm.trans hv)
    · exact pa j v ((Aux.lookup_BS_even j a y b).symm.trans hv)

open word_to_word (full_compile_single compile_single)
open Aux.M13PartJ (rmC)

theorem liftCode (bits : Nat) (s l : spt (Nat × wordLang.prog × metadata))
    (hd : domain s = domain l)
    (hc : ∀ n v, lookup n s = some v →
      ∃ t k a c col, asm.isa_bits c = bits ∧
        lookup n l = some (full_compile_single bits t k a c ((n,v),col)).2) :
    ∃ u, word_to_wordProof.code_rel bits s u ∧ domain s = domain u ∧ sptree.map rmC u = l := by
  let P := fun n (y : Nat × wordLang.prog × metadata) =>
    ∀ v, lookup n s = some v → ∃ col t k a c, asm.isa_bits c = bits ∧
      y = (compile_single bits t k a c ((n,v),col)).2
  have hl (n x) (hx : lookup n l = some x) : ∃ y, rmC y = x ∧ P n y := by
    obtain ⟨v, hv⟩ := (Aux.mem_domain s n).mp (hd.symm ▸ (Aux.mem_domain l n).mpr ⟨x,hx⟩)
    obtain ⟨t,k,a,c,col,hb,he⟩ := hc n v hv
    refine ⟨(compile_single bits t k a c ((n,v),col)).2, Option.some.inj (he.symm.trans hx), ?_⟩
    intro w hw
    cases Option.some.inj (hv.symm.trans hw)
    exact ⟨col,t,k,a,c,hb,rfl⟩
  obtain ⟨u, hu, hp⟩ := liftTree rmC l P hl
  have hdu := hd.trans ((congrArg domain hu.symm).trans (Aux.M13PartJ.domain_map rmC u))
  refine ⟨u, ?_, hdu, hu⟩
  intro n v hv
  obtain ⟨y, hy⟩ := (Aux.mem_domain u n).mp (hdu ▸ (Aux.mem_domain s n).mpr ⟨v,hv⟩)
  obtain ⟨col,t,k,a,c,hb,e⟩ := hp n y hy v hv
  exact ⟨col,t,k,a,c,hb,hy.trans (congrArg some e)⟩

end Aux.M19PartN
