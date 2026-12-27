import CakeML.Aux.M20PartF.Simple
import CakeML.Aux.M20PartF.Move
noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
open wordSem (Word Loc word_loc)
open backend_common (metadata)
open sptree (lookup fromAList toAList)
namespace Aux.M20PartF
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {α C F : Type} {e : Params α C} {s t : state α C F}
    {R : fmap Nat (word_loc α)} {p q : prog} {r : Option (result α)}

def offZero (A B : fmap Nat (word_loc α)) :=
  ∀ j v, j ≠ 0 → FLOOKUP A j = some v → FLOOKUP B j = some v

theorem off_upd {A B : fmap Nat (word_loc α)} (h : offZero A B) (k : Nat) (u : word_loc α) :
    offZero (FUPDATE A (k,u)) (FUPDATE B (k,u)) := by
  intro j v hj hv
  rw [lookup_update] at hv ⊢
  by_cases he : j = k <;> simp only [he, ↓reduceIte] at hv ⊢
  · exact hv
  · exact h _ _ hj hv

theorem off_sub {A B : fmap Nat (word_loc α)} (h : offZero A B) : SUBMAP (fdomsub A 0) B := by
  intro j hj
  obtain ⟨x,hx⟩ := in_dom hj
  have ha : j ≠ 0 ∧ FLOOKUP A j = some x := by
    by_cases e : j = 0 <;> simp [FLOOKUP,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,e] at hx ⊢
    exact hx
  have hb := h j x ha.1 ha.2
  exact ⟨dom_of hb,by unfold FLOOKUP at hx hb; simp [FAPPLY,hx,hb]⟩

theorem store_sim (i j : Nat) (ho : OK e s) (hr : offZero s.regs R)
    (he : store_const_sem i j s = (r,t)) (hn : r ≠ some .Error) :
    r = none ∧ t.clock = s.clock ∧ OK e t ∧
    ∃ T, SUBMAP t.regs T ∧ FLOOKUP T 0 = FLOOKUP R 0 ∧
      evaluate (.StoreConsts i j none,transState e s R) = (none,transState e t T) := by
  unfold store_const_sem at he
  split at he <;> try cases he; contradiction
  rename_i hdist
  split at he <;> try cases he; contradiction
  rename_i a b c ha hb hc
  split at he <;> try cases he; contradiction
  rename_i x m hm
  simp only [if_pos ho.2.2.2.1] at he
  cases he
  have h1 := hr 1 _ (by decide) ha
  have h2 := hr 2 _ (by decide) hb
  have h3 := hr 3 _ (by decide) hc
  have hd := not_not.mp hdist
  simp at hd
  have hi : 0 ≠ i := by omega
  have hj : 0 ≠ j := by omega
  refine ⟨rfl,rfl,ho,_,off_sub (off_upd (off_upd (off_upd (off_upd hr 2 (Word x)) 1 (Word 1))
    j (Word 1)) i (Word 1)),?_,?_⟩
  · simp [lookup_update,hi,hj]
  · simp only [evaluate,transState,not_true_eq_false,Option.isSome_none,Bool.false_eq_true,
      check_store_consts_opt,or_self,and_false,↓reduceIte,store_const_sem,if_neg hdist,
      get_var,h1,h2,h3,hm,set_var,unset_var]

theorem sim_store (n l i j : Nat) (stub : Option Nat) :
    Sim e (.StoreConsts i j stub) (comp n l (.StoreConsts i j stub)).1 s := by
  intro r t R ho hr he hn
  rw [evaluate] at he
  split at he <;> try cases he; contradiction
  rename_i hok
  have hsub : offZero s.regs R := fun k _ _ hk => grow_var hr (v := k) hk
  cases stub with
  | none =>
    obtain ⟨rfl,_,ht,T,hT,_,he'⟩ := store_sim i j ho hsub he hn
    simp [comp]
    exact post_zero ht hT he'
  | some k =>
    have hk : check_store_consts_opt i j (some k) s.code := by
      exact not_not.mp (fun h => hok (.inr (.inr h)))
    rw [check_store_consts_opt] at hk
    obtain ⟨⟨p,md⟩,hlookup,hp⟩ := Option.map_eq_some_iff.mp hk
    change p = _ at hp
    subst p
    have hf := ok_code (e := e) (R := R) ho.1 hlookup
    simp only [comp] at hf
    let S := FUPDATE R (0,Loc n l)
    have hs : offZero s.regs S := by
      intro a x h hx
      rw [lookup_update,if_neg h]
      exact hsub _ _ h hx
    obtain ⟨rfl,hclock,ht,T,hT,h0,hev⟩ := store_sim i j ho hs he hn
    refine ⟨ht,T,1,hT,?_⟩
    rw [comp]
    have h0' : FLOOKUP T 0 = some (Loc n l) := h0.trans (by simp [S,lookup_update])
    let u := extra (transState e s R) 1
    have hfind : find_code (.inl k) (fdomsub u.regs 0) u.code =
        some (.Seq (.StoreConsts i j none) (.Return 0)) := by
      rw [find_code]
      exact Option.map_eq_some_iff.mpr ⟨_,hf,rfl⟩
    change evaluate (.Call _ _ _,u) = _
    rw [eval_call,hfind]
    simp only [if_neg (show u.clock ≠ 0 from Nat.succ_ne_zero _)]
    have hc : callStart u 0 n l = transState e s S := rfl
    rw [hc,evaluate,fix_clock_evaluate,hev]
    have hret : get_var 0 (transState e t T) = some (Loc n l) := h0'
    simp [afterCall,evaluate,hret]
end Aux.M20PartF
