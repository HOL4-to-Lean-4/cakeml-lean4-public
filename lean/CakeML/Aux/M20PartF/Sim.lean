import CakeML.Aux.M20PartF.Inst
import CakeML.Aux.M20PartF.NoGC
import CakeML.Aux.M20PartF.Eval
import CakeML.Aux.M12PartA.Trees

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
open wordSem (Word Loc word_loc)
open backend_common (metadata)
open sptree (lookup fromAList toAList)
namespace Aux.M20PartF
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false

structure Params (α C : Type) where
  conf : data_to_word.config
  aw : asm.arch_width
  cc : C → List (Nat × prog × metadata) → Option (List (word (Fin 8)) × C)
  gc : wordSem.gc_fun_type α store_name

def okCode (code : spt (prog × metadata)) :=
  ∀ k p, lookup k code = some p → k ≠ gc_stub_location ∧ alloc_arg p.1

def OK {α C F : Type} (e : Params α C) (s : state α C F) :=
  okCode s.code ∧
  (∀ n k p md, MEM (k,p,md) (s.compile_oracle n).2.1 → k ≠ gc_stub_location ∧ alloc_arg p) ∧
  s.gc_fun = word_gcFunctions.word_gc_fun e.conf ∧ s.use_alloc = true ∧ s.use_stack = true ∧
  s.compile = (fun c => e.cc c ∘ MAP prog_comp) ∧ asm.arch_width_bits e.aw = dimindex α ∧
  s.bitmaps.length + s.data_buffer.buffer.length + s.data_buffer.space_left < dimword α - 1 ∧
  s.stack.length * (dimindex α / 8) < dimword α

def transState {α C F : Type} (e : Params α C) (s : state α C F) (R : fmap Nat (word_loc α)) :=
  {s with
    regs := R, compile := e.cc, compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ s.compile_oracle,
    gc_fun := e.gc, use_stack := true, use_store := true, use_alloc := false,
    code := fromAList (compile e.aw e.conf (toAList s.code))}

def extra {α C F : Type} (s : state α C F) (d : Nat) := {s with clock := s.clock + d}

def Post {α C F : Type} (e : Params α C) (q : prog) (s : state α C F) (R : fmap Nat (word_loc α))
    (r : Option (result α)) (t : state α C F) :=
  OK e t ∧ ∃ R' d, SUBMAP t.regs R' ∧
    evaluate (q,extra (transState e s R) d) = (r,transState e t R')

def Sim {α C F : Type} (e : Params α C) (p q : prog) (s : state α C F) :=
  ∀ {r t R}, OK e s → SUBMAP s.regs R → evaluate (p,s) = (r,t) → r ≠ some .Error → Post e q s R r t

variable {α C F : Type} {e : Params α C} {s t : state α C F}
    {R : fmap Nat (word_loc α)} {p q : prog} {r : Option (result α)}

theorem extend_read (e : Params α C) (h : SUBMAP s.regs R) {j v} (hv : get_var j s = some v) :
    get_var j (transState e s R) = some v := grow_var h hv

theorem read_extra (e : Params α C) (h : SUBMAP s.regs R) {j v} (hv : get_var j s = some v) (d : Nat) :
    get_var j (extra (transState e s R) d) = some v := grow_var h hv

theorem imm_extra (e : Params α C) (h : SUBMAP s.regs R) {j v} (hv : get_var_imm j s = some v) (d : Nat) :
    get_var_imm j (extra (transState e s R) d) = some v := by
  cases j
  · exact read_extra e h hv d
  · exact hv

theorem post_zero {R' : fmap Nat (word_loc α)} (h : OK e t) (hr : SUBMAP t.regs R')
    (he : evaluate (q,transState e s R) = (r,transState e t R')) : Post e q s R r t :=
  ⟨h,R',0,hr,he⟩

theorem ok_empty (h : OK e s) : OK e (empty_env s) := by
  unfold OK at *
  simp only [empty_env,List.length_nil,Nat.zero_mul,Nat.zero_lt_succ] 
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1,Nat.pow_pos (by decide)⟩

theorem sim_inst (i : asm.inst) : Sim e (.Inst i) (.Inst i) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he
  · rename_i u hi
    cases he
    obtain ⟨r',hi',hs⟩ := grow_inst hr i hi
    have ht : OK e t := by
      obtain ⟨_,_,_,rfl⟩ := Aux.M13PartO.inst_frame hi
      exact h
    apply post_zero ht hs
    rw [evaluate]
    let g := fun v : state α C F => transState e v v.regs
    have hev := Aux.M13PartO.inst_upd g i {s with regs := R} rfl (fun _ => rfl)
    rw [hi'] at hev
    change inst i (transState e s R) = some (transState e t r') at hev
    rw [hev]
  · cases he; contradiction

theorem ok_code {k : Nat} {p : prog × metadata} (h : okCode s.code) (hk : lookup k s.code = some p) :
    lookup k (transState e s R).code = some ((comp k (next_lab p.1 2) p.1).1,p.2) := by
  simp only [transState,compile,stubs,List.singleton_append,Aux.lookup_fromAList,ALOOKUP,
    if_neg (Ne.symm (h _ _ hk).1),alook_comp,Aux.M12PartE.ALOOKUP_toAList,hk,Option.map_some]

theorem ok_loc {ls} (h : okCode s.code) (hl : loc_check s.code ls) :
    loc_check (transState e s R).code ls := by
  rcases hl with ⟨hz,hd⟩ | ⟨k,p,he,hl⟩
  · obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hd
    exact Or.inl ⟨hz,(Aux.domain_iff _ _).mpr ⟨_,ok_code h hv⟩⟩
  · obtain ⟨⟨q,md⟩,hq,rfl⟩ := Option.map_eq_some_iff.mp he
    exact Or.inr ⟨_,_,Option.map_eq_some_iff.mpr ⟨_,ok_code h hq,rfl⟩,labels _ _ q _ hl⟩

theorem sim_seq {x y : prog} (hp : Sim e p q s)
    (hx : ∀ u : state α C F, u.clock ≤ s.clock → Sim e x y u) :
    Sim e (.Seq p x) (.Seq q y) s := by
  intro r t R h hr he hn
  rw [evaluate,fix_clock_evaluate] at he
  cases h₁ : evaluate (p,s) with
  | mk a u =>
    simp only [h₁] at he
    by_cases ha : a = none
    · subst a
      rw [if_pos rfl] at he
      obtain ⟨hu,S,d,hS,hd⟩ := hp h hr h₁ (by simp)
      obtain ⟨ht,T,f,hT,hf⟩ := hx u (evaluate_clock _ _ _ _ h₁) hu hS he hn
      refine ⟨ht,T,d+f,hT,?_⟩
      have hd' := evaluate_add_clock _ _ _ _ f hd (by simp)
      simp only [extra,Nat.add_assoc] at hd'
      unfold extra
      rw [evaluate,fix_clock_evaluate,hd']
      exact hf
    · rw [if_neg ha] at he
      cases he
      obtain ⟨ht,T,d,hT,hd⟩ := hp h hr h₁ hn
      refine ⟨ht,T,d,hT,?_⟩
      rw [evaluate,fix_clock_evaluate,hd]
      simp [ha]

theorem sim_if {x y : prog} (c : asm.cmp) (j : Nat) (v : asm.reg_imm)
    (hp : Sim e p q s) (hx : Sim e x y s) : Sim e (.If c j v p x) (.If c j v q y) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he <;> try cases he; contradiction
  rename_i a ha
  split at he <;> try cases he; contradiction
  rename_i b hb
  split at he <;> try cases he; contradiction
  rename_i z hz
  split at he
  · rename_i hpos
    obtain ⟨ht,T,d,hT,hd⟩ := hp h hr he hn
    refine ⟨ht,T,d,hT,?_⟩
    rw [evaluate,read_extra e hr ha,imm_extra e hr hb]
    simp only [hz,if_pos hpos,hd]
  · rename_i hneg
    obtain ⟨ht,T,d,hT,hd⟩ := hx h hr he hn
    refine ⟨ht,T,d,hT,?_⟩
    rw [evaluate,read_extra e hr ha,imm_extra e hr hb]
    simp only [hz,if_neg hneg,hd]

theorem cont_ne {r : Option (result α)} (h : cont_loop r) :
    r ≠ some .Error ∧ r ≠ some .TimeOut := by
  constructor <;> rintro rfl <;> contradiction

theorem sim_loop (hp : Sim e p q s)
    (next : ∀ u : state α C F, u.clock < s.clock → Sim e (.Loop p) (.Loop q) u) :
    Sim e (.Loop p) (.Loop q) s := by
  intro r t R h hr he hn
  rw [evaluate,fix_clock_evaluate] at he
  cases h₁ : evaluate (p,s) with
  | mk a u =>
    simp only [h₁] at he
    have hne : a ≠ some .Error := by
      rintro rfl
      simp [cont_loop,exit_loop] at he
      exact hn he.1.symm
    obtain ⟨hu,S,d,hS,hd⟩ := hp h hr h₁ hne
    split at he
    · rename_i hc
      split at he
      · rename_i hz
        cases he
        refine ⟨ok_empty hu,FEMPTY,d,empty_sub _,?_⟩
        rw [evaluate,fix_clock_evaluate,hd]
        simp [hc,transState,hz,empty_env]
      · rename_i hz
        have hlt : (dec_clock u).clock < s.clock := by
          have := evaluate_clock _ _ _ _ h₁
          simp only [dec_clock]; omega
        obtain ⟨ht,T,f,hT,hf⟩ := next _ hlt hu hS he hn
        refine ⟨ht,T,d+f,hT,?_⟩
        have hd' := evaluate_add_clock _ _ _ _ f hd (cont_ne hc).2
        simp only [extra,Nat.add_assoc] at hd'
        unfold extra
        rw [evaluate,fix_clock_evaluate,hd']
        have hu' : (transState e u S).clock ≠ 0 := hz
        simp only [if_pos hc,if_neg (show (transState e u S).clock + f ≠ 0 by omega)]
        have heq : dec_clock {transState e u S with clock := (transState e u S).clock + f} =
            extra (transState e (dec_clock u) S) f := by
          simp [dec_clock,extra,transState]
          omega
        rw [heq]; exact hf
    · rename_i hc
      cases he
      refine ⟨hu,S,d,hS,?_⟩
      rw [evaluate,fix_clock_evaluate,hd]
      simp only [if_neg hc]

theorem keep_code {dest : Nat ⊕ Nat} {f g : fmap Nat (word_loc α)}
    (hok : okCode s.code) (hr : SUBMAP f g) (he : find_code dest f s.code = some p) :
    ∃ n, alloc_arg p ∧
      find_code dest g (transState e s R).code = some (comp n (next_lab p 2) p).1 := by
  have direct {k : Nat} (hd : (lookup k s.code).map Prod.fst = some p) :
      alloc_arg p ∧ (lookup k (transState e s R).code).map Prod.fst =
        some (comp k (next_lab p 2) p).1 := by
    obtain ⟨⟨p,md⟩,hk,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨(hok _ _ hk).2,Option.map_eq_some_iff.mpr ⟨_,ok_code hok hk,rfl⟩⟩
  cases dest with
  | inl k => exact ⟨k,direct he⟩
  | inr j =>
    rw [find_code] at he
    split at he <;> try contradiction
    rename_i k hk
    have hg : FLOOKUP g j = some (Loc k 0) :=
      grow_var (s := {s with regs := f}) hr hk
    refine ⟨k,(direct he).1,?_⟩
    rw [find_code,hg]
    exact (direct he).2

end Aux.M20PartF
