import CakeML.Aux.M20PartI.Memory
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Aux.M13PartM.CompMisc

noncomputable section
namespace Aux.M20PartI
open HOL set_sep misc stackSem stackLang stack_remove
open asm (arch_width arch_bytes arch_width_bits)
open wordSem (word_loc Word)
open Aux.M5PartB
variable {α β C F : Type}

theorem writeCell {m : α → β} {d : set α} {a : α} {x : β}
    {p : set (set (α × β))} (y : β)
    (h : STAR (one (a,x)) p (fun2set (m,d))) :
    d a ∧ STAR (one (a,y)) p (fun2set (UPDATE a y m,d)) := by
  obtain ⟨u,v,⟨e,dis⟩,hu,hv⟩ := h
  change u = INSERT (a,x) EMPTY at hu
  subst u
  change UNION _ v = _ at e
  have ⟨hx,hd⟩ := (graphMem m d a x).mp (by rw [← e]; exact Or.inl (Or.inl rfl))
  have miss (b : β) (hb : v (a,b)) : False := by
    have eq := ((graphMem m d a b).mp (by rw [← e]; exact Or.inr hb)).1.trans hx.symm
    subst b
    exact (disjointIff ..).mp dis _ (Or.inl rfl) hb
  refine ⟨hd, _,v,⟨?_,?_⟩,rfl,hv⟩
  · funext ⟨b,z⟩
    have he := congrFun e (b,z)
    simp only [UNION, INSERT, EMPTY, or_false, Prod.mk.injEq, graphMem] at he ⊢
    by_cases hb : a = b
    · subst b
      have hn : ¬v (a,z) := miss z
      simp [UPDATE, hd, hn]
    · simp [Ne.symm hb, hb, UPDATE] at he ⊢
      exact he
  · apply (disjointIff ..).mpr
    rintro z (rfl | h) hv'
    · exact miss _ hv'
    · exact h

theorem seqStep (s s' : state α C F) (p q : prog)
    (ev : evaluate (p,s) = (none,s')) (clk : s'.clock = s.clock) :
    evaluate (.Seq p q,s) = evaluate (q,s') := by
  rw [evaluate, ev]
  simp [fix_clock, ← clk]

theorem addExp (s : state α C F) (a : Nat) (w : word α) (i : Int)
    (h : get_var a s = some (Word w)) :
    word_exp s (.Op .Add [.Var a, .Const i]) = some (w + i2w i) := by
  simp [word_exp, h, wordSem.word_op, word_add, n2w]

theorem storeAndAdd (aw : arch_width) (a r : Nat) (w : word α) (v : word_loc α)
    (s : state α C F) (ha : get_var a s = some (Word w)) (hr : get_var r s = some v)
    (hd : s.mdomain w) (hw : arch_width_bits aw = dimindex α) :
    evaluate (.Seq (store_inst r a) (add_bytes_in_word_inst aw a),s) =
    (none,{s with regs := FUPDATE s.regs (a,Word (w + bytes_in_word)), memory := UPDATE w v s.memory}) := by
  let z := {s with memory := UPDATE w v s.memory}
  have store : evaluate (store_inst r a,s) = (none,z) := by
    rw [evaluate]
    simp [inst, addExp _ _ _ _ ha, hr, M13PartM.i2w_zero, mem_store, hd, z]
  have hz : get_var a z = some (Word w) := ha
  have eq : (i2w (Int.ofNat (arch_bytes aw)) : word α) = bytes_in_word := by
    rw [M13PartM.i2w_nat, bytes_in_word]
    have e : arch_bytes aw = dimindex α / 8 := by rw [← hw]; cases aw <;> rfl
    rw [e]
  rw [seqStep _ _ _ _ store rfl, evaluate]
  simp only [inst, assign, addExp _ _ _ _ hz, eq]
  rfl


def pairRegs (g : fmap Nat (word_loc α)) (a t : Nat) (w : word α) (v : word_loc α) :=
  FUPDATE (FUPDATE g (a,Word w)) (t,v)

theorem pairStart (s : state α C F) (a t : Nat) (w : word α)
    (ha : get_var a s = some (Word w)) (ht : IN t (FDOM s.regs)) :
    ∃ v, s.regs = pairRegs s.regs a t w v := by
  change s.regs.look a = _ at ha
  change (s.regs.look t).isSome at ht
  cases h : s.regs.look t with
  | none => simp [h] at ht
  | some v =>
    refine ⟨v, ?_⟩
    change HOL.fmap.mk s.regs.look s.regs.finite = _
    unfold pairRegs FUPDATE
    congr 1
    funext i
    by_cases it : i = t
    · simp [it, h]
    by_cases ia : i = a
    · subst i; simp [it,ha]
    · simp [ia,it]

def cell (g : fmap Nat (word_loc α)) : Int ⊕ Nat → word_loc α
  | .inl i => Word (i2w i)
  | .inr n => FAPPLY g n

def allowed (g : fmap Nat (word_loc α)) (a t : Nat) (x : Int ⊕ Nat) :=
  ∀ n, Sum.inr n = x → ¬ n = a ∧ ¬ n = t ∧ IN n (FDOM g)

theorem row (s : state α C F) (g : fmap Nat (word_loc α)) (aw : arch_width)
    (a t : Nat) (w : word α) (v : word_loc α) (x : Int ⊕ Nat) (xs : List (Int ⊕ Nat))
    (hs : s.regs = pairRegs g a t w v)
    (hat : a ≠ t) (hw : arch_width_bits aw = dimindex α) (hd : s.mdomain w)
    (hx : allowed g a t x) :
    ∃ v', evaluate (store_list_code aw a t (x :: xs),s) =
      evaluate (store_list_code aw a t xs,
        {s with regs := pairRegs g a t (w + bytes_in_word) v',
                memory := UPDATE w (cell g x) s.memory}) := by
  have ha : get_var a s = some (Word w) := by simp [get_var, FLOOKUP, hs, pairRegs, FUPDATE, hat]
  cases x with
  | inl i =>
    let z := set_var t (Word (i2w i)) s
    have hc : evaluate (const_inst t i,s) = (none,z) := by
      rw [evaluate]
      simp [inst,assign,word_exp,set_word,z]
    have hza : get_var a z = some (Word w) := by
      simp [get_var, z, set_var, FLOOKUP, FUPDATE, hat, hs, pairRegs]
    have hzt : get_var t z = some (Word (i2w i)) := by simp [get_var,z,set_var,FLOOKUP,FUPDATE]
    have he := storeAndAdd aw a t _ _ z hza hzt hd hw
    rw [← seqStep _ _ _ _ hc rfl] at he
    refine ⟨Word (i2w i), ?_⟩
    rw [store_list_code, list_Seq, list_Seq, list_Seq, seqStep _ _ _ _ he rfl]
    have er : FUPDATE z.regs (a,Word (w + bytes_in_word)) =
        pairRegs g a t (w + bytes_in_word) (Word (i2w i)) := by
      simp only [z,set_var,hs,pairRegs,FUPDATE]
      congr 1
      funext j
      by_cases ja : j = a
      · simp [ja,hat]
      · by_cases jt : j = t <;> simp [ja,jt, Ne.symm hat]
    rw [er]
    rfl
  | inr n =>
    obtain ⟨hna,hnt,hn⟩ := hx n rfl
    have hn' : get_var n s = some (FAPPLY g n) := by
      change (g.look n).isSome at hn
      simp only [get_var, FLOOKUP, hs, pairRegs, FUPDATE, hna, hnt, if_false, FAPPLY]
      cases e : g.look n <;> simp_all
    have he := storeAndAdd aw a n _ _ s ha hn' hd hw
    refine ⟨v, ?_⟩
    rw [store_list_code, list_Seq, list_Seq, seqStep _ _ _ _ he rfl]
    have er : FUPDATE s.regs (a,Word (w + bytes_in_word)) =
        pairRegs g a t (w + bytes_in_word) v := by
      simp only [hs,pairRegs,FUPDATE]
      congr 1
      funext j
      by_cases ja : j = a <;> simp [ja,hat]
    rw [er]
    rfl

theorem rows (g : fmap Nat (word_loc α)) (aw : arch_width) (a t : Nat)
    (hat : a ≠ t) (hw : arch_width_bits aw = dimindex α)
    (xs : List (Int ⊕ Nat)) (ys : List (word_loc α)) (s : state α C F) (w : word α)
    (v : word_loc α) (p : set (set (word α × word_loc α)))
    (hs : s.regs = pairRegs g a t w v)
    (h : STAR (word_list w ys) p (fun2set (s.memory,s.mdomain)))
    (he : ys.length = xs.length) (hx : EVERY (allowed g a t) xs) :
    ∃ r m, STAR (word_list w (xs.map (cell g))) p (fun2set (m,s.mdomain)) ∧
      evaluate (store_list_code aw a t xs,s) =
        (none,{s with regs := pairRegs g a t (word_add w (word_mul (n2w xs.length) bytes_in_word)) r,
                      memory := m}) := by
  induction xs generalizing ys s w v p with
  | nil =>
    cases ys with
    | cons => simp at he
    | nil =>
      refine ⟨v,s.memory,h,?_⟩
      rw [store_list_code, evaluate, List.length_nil, offsetZero, ← hs]
  | cons x xs ih =>
    cases ys with
    | nil => simp at he
    | cons y ys =>
      rw [EVERY] at hx
      rw [word_list, starAssoc] at h
      obtain ⟨hd,h'⟩ := writeCell (cell g x) h
      rw [← starAssoc, rotate] at h'
      obtain ⟨v',ev⟩ := row s g aw a t w v x xs hs hat hw hd hx.1
      let z := {s with regs := pairRegs g a t (w + bytes_in_word) v',
                       memory := UPDATE w (cell g x) s.memory}
      obtain ⟨r,m,hm,hr⟩ := ih ys z (w + bytes_in_word) v' _ rfl h' (Nat.succ.inj he) hx.2
      refine ⟨r,m,?_,?_⟩
      · rw [List.map_cons, word_list, rotate]
        exact hm
      · rw [ev, List.length_cons, step]
        exact hr
end Aux.M20PartI
