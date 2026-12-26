import CakeML.Compiler.Backend.WordToStack

/- Facts for the initial state: lookups in sptree.mapi, frame size of compile_prog. -/
open Classical
noncomputable section
namespace Aux.M13PartN
open HOL

theorem lookup_mk_BN {β : Type} (a b : spt β) (n : Nat) :
    sptree.lookup n (sptree.mk_BN a b) = sptree.lookup n (.BN a b) := by
  cases a <;> cases b <;> simp [sptree.mk_BN, sptree.lookup]

theorem lookup_mk_BS {β : Type} (a b : spt β) (x : β) (n : Nat) :
    sptree.lookup n (sptree.mk_BS a x b) = sptree.lookup n (.BS a x b) := by
  cases a <;> cases b <;> simp [sptree.mk_BS, sptree.lookup]

theorem lookup_mapi0 {α β : Type} (g : α → β) (t : spt α) : ∀ i n,
    sptree.lookup n (sptree.mapi0 (fun _ => g) i t) = (sptree.lookup n t).map g := by
  induction t with
  | LN => intro i n; simp [sptree.mapi0, sptree.lookup]
  | LS a => intro i n; by_cases h : n = 0 <;> simp [sptree.mapi0, sptree.lookup, h]
  | BN a b iha ihb =>
    intro i n
    simp only [sptree.mapi0, lookup_mk_BN, sptree.lookup]
    by_cases h : n = 0
    · simp [h]
    · by_cases e : EVEN n <;> simp [h, e, iha, ihb]
  | BS a x b iha ihb =>
    intro i n
    simp only [sptree.mapi0, lookup_mk_BS, sptree.lookup]
    by_cases h : n = 0
    · simp [h]
    · by_cases e : EVEN n <;> simp [h, e, iha, ihb]

theorem lookup_mapi {α β : Type} (g : α → β) (t : spt α) (n : Nat) :
    sptree.lookup n (sptree.mapi (fun _ => g) t) = (sptree.lookup n t).map g :=
  lookup_mapi0 g t 0 n

theorem prog_size (ac : asm.asm_config) (perf : Bool) (p : wordLang.prog) (n k : Nat)
    (bs bs' : misc.app_list Nat × Nat) :
    (word_to_stack.compile_prog ac perf p n k bs).2.1 =
      (word_to_stack.compile_prog ac perf p n k bs').2.1 := rfl

theorem alookup_in {β : Type} : ∀ (l : List (Nat × β)) (n : Nat) (v : β),
    ALOOKUP l n = some v → (n,v) ∈ l
  | [], n, v, h => by simp [ALOOKUP] at h
  | (a,b)::l, n, v, h => by
    rw [ALOOKUP] at h
    by_cases e : a = n
    · rw [if_pos e] at h
      cases h
      rw [e]
      exact List.mem_cons_self
    · rw [if_neg e] at h
      exact List.mem_cons_of_mem _ (alookup_in l n v h)

end Aux.M13PartN
