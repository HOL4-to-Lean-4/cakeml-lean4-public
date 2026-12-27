import CakeML.Aux.M20PartL.Arith

open Classical HOL stackSem
open labSem (asm_inst upd_reg upd_fp_reg read_fp_reg fp_upd arith_upd)
namespace Aux.M20PartL

variable {α β γ : Type} {R : state α β γ → labSem.state α β γ → Prop}
  {s u : state α β γ} {t : labSem.state α β γ}

theorem addr {r : Nat} {k : Int} {a : word α} (h : Laws R s t)
    (he : word_exp s (.Op .Add [.Var r,.Const k]) = some a) :
    labSem.addr (.Addr r k) t = some a := by
  obtain ⟨x,y,hx,hy,ho⟩ := opArgs he
  rw [labSem.addr,getW h hx]
  simp [word_exp] at hy
  subst y
  simpa [wordSem.word_op] using ho

theorem memSim (h : Laws R s t) (op : asm.memop) (r : Nat) (a : asm.addr)
    (he : inst (.Mem op r a) s = some u) : R u (asm_inst (.Mem op r a) t) := by
  cases a
  cases op <;> simp only [inst] at he <;> try contradiction
  all_goals rw [asm_inst,labSem.mem_op]
  case Load =>
    obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
    unfold mem_load at hx
    split at hx
    · rename_i hm
      cases hx
      rw [labSem.mem_load, addr h hw]
      simp only [h.mem,h.dom]
      rw [check _ ⟨h.align _ hm,hm⟩]
      exact h.write h.rel
    · contradiction
  case Store =>
    split at he
    · rename_i w x hw hx
      simp only [Option.map_id_fun] at he
      unfold mem_store at he
      split at he
      · rename_i hm
        cases he
        rw [labSem.mem_store,addr h hw]
        simp only [h.read hx,h.dom]
        rw [check _ ⟨h.align _ hm,hm⟩]
        unfold labSem.upd_mem
        rw [h.mem]
        exact h.store _
      · contradiction
    · contradiction
  case Load8 | Load32 =>
    obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
    first | rw [labSem.mem_load_byte] | rw [labSem.mem_load32]
    simp only [addr h hw,h.mem,h.dom,h.be,hx]
    exact h.write h.rel
  case Store8 | Store32 =>
    split at he
    · rename_i w x hw hx
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp he
      first | rw [labSem.mem_store_byte] | rw [labSem.mem_store32]
      simp only [addr h hw,h.read hx,h.mem,h.dom,h.be,hm]
      simpa only [h.dom,h.be] using h.store m
    · contradiction

theorem simulate (h : Laws R s t) (i : asm.inst) (he : inst i s = some u) :
    R u (asm_inst i t) := by
  cases i with
  | Skip => simp [inst] at he; subst u; exact h.rel
  | Const r k =>
    simp [inst,assign,word_exp] at he
    subst u
    exact h.write h.rel
  | Arith a => exact arithSim h a he
  | Mem op r a => exact memSim h op r a he
  | FP f => exact fpSim h f he

end Aux.M20PartL
