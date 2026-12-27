import CakeML.Aux.M20PartQ.Base

noncomputable section
namespace Aux.M20PartQ
open Classical HOL stackSem stackLang stackProps stack_rawcall
open backend_common (metadata)
open sptree (lookup domain)
variable {α C F : Type} {b : Code} {i : spt Nat} {s u : state α C F} {p q : prog}
  {r : Option (result α)}

def Lift (z z' : Option (result α) × state α C F) :=
  ∃ c, Codes z.2.code c ∧ z' = (z.1,{z.2 with code := c})

theorem gcCode (s : state α C F) (b : Code) :
    gc {s with code := b} = (gc s).map (fun t => {t with code := b}) := by
  simp only [gc]
  repeat' first | rfl | split
  all_goals cases dec_stack _ _ _ <;> rfl

theorem allocLift (h : Codes s.code b) (w : word α) :
    Lift (alloc w s) (alloc w {s with code := b}) := by
  have hc := (alloc_const w s _ _ (Prod.eta _).symm).2.2.2.2.2.1
  refine ⟨b,hc.symm ▸ h,?_⟩
  have e : gc (set_store .AllocSize (.Word w) {s with code := b}) =
      (gc (set_store .AllocSize (.Word w) s)).map (fun t => {t with code := b}) :=
    gcCode (set_store .AllocSize (.Word w) s) b
  unfold alloc
  rw [e]
  cases gc (set_store .AllocSize (.Word w) s) with
  | none => rfl
  | some t =>
    simp only [Option.map_some]
    repeat' first | rfl | split

theorem constLift (h : Codes s.code b) (a d : Nat) :
    Lift (store_const_sem a d s) (store_const_sem a d {s with code := b}) := by
  have hc := (store_const_sem_const (β := α) a d s _ _ (Prod.eta _).symm).2.2.2.2.2.1
  refine ⟨b,hc.symm ▸ h,?_⟩
  simp only [store_const_sem,get_var]
  repeat' first | rfl | split

theorem shmLift (h : Codes s.code b) (op : asm.memop) (v : Nat) (a : word α) :
    Lift (sh_mem_op op v a s) (sh_mem_op op v a {s with code := b}) := by
  have hc := M13PartO.sh_mem_op_frame op v a s
  obtain ⟨_,_,e,_⟩ := hc
  refine ⟨b,by rw [e]; exact h,?_⟩
  cases op <;>
    simp only [sh_mem_op, sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte,
      sh_mem_load16, sh_mem_store16, sh_mem_load32, sh_mem_store32, get_var]
  all_goals repeat' first | rfl | split

theorem locCode (D : Facts) (h : Codes s.code b) (ls : Nat × Nat) (e : loc_check s.code ls) :
    loc_check b ls := by
  rcases e with h0 | ⟨n,p,hp,hls⟩
  · exact Or.inl (by rw [h.1]; exact h0)
  obtain ⟨j,_,hj⟩ := codesMap h hp
  exact Or.inr ⟨n,_,hj,by rw [D.labels]; exact hls⟩

theorem checkCode (h : Codes s.code b) (a d : Nat) (stub : Option Nat)
    (e : check_store_consts_opt a d stub s.code) : check_store_consts_opt a d stub b := by
  cases stub with
  | none => trivial
  | some n =>
    rw [check_store_consts_opt] at e ⊢
    obtain ⟨j,_,hj⟩ := codesMap h e
    simpa only [comp_top,comp] using hj

def atomic : prog → Prop
  | .Seq _ _ | .Loop _ | .If _ _ _ _ _ | .RawCall _ | .JumpLower _ _ _ | .Call _ _ _ => False
  | _ => True

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem atomicLift (D : Facts) (h : Codes s.code b) (p : prog) (hp : atomic p)
    (ne : (evaluate (p,s)).1 ≠ some .Error) :
    Lift (evaluate (p,s)) (evaluate (p,{s with code := b})) := by
  have ev (y) : word_exp {s with code := b} y = word_exp s y :=
    M13PartO.word_exp_congr {s with code := b} s rfl rfl rfl rfl y
  have gv (v) : get_var v {s with code := b} = get_var v s := rfl
  cases p <;> try exact False.elim hp
  case' ShMemOp op v addr => cases addr
  all_goals rw [evaluate] at ne; rw [evaluate,evaluate]
  case Inst i =>
    have e := M13PartO.inst_upd (fun t : state α C F => {t with code := b}) i s rfl (fun _ => rfl)
    rw [e]
    cases hi : inst i s with
    | none => exact ⟨b,h,rfl⟩
    | some t =>
      have hc := (inst_const _ _ _ hi).2.2.2.2.2.1
      exact ⟨b,show Codes t.code b from hc.symm ▸ h,rfl⟩
  case StoreConsts a d stub =>
    split at ne
    · exact (ne rfl).elim
    · rename_i hn
      have hh := checkCode h a d stub (by
        exact Classical.byContradiction fun e => hn (.inr (.inr e)))
      simp only
      rw [if_neg hn,if_neg (by
        rintro (z|z|z)
        · exact hn (.inl z)
        · exact hn (.inr (.inl z))
        · exact z hh)]
      exact constLift h a d
  case LocValue v x y =>
    split at ne
    · rename_i e
      simp only [e,locCode D h _ e,if_true]
      exact ⟨b,h,rfl⟩
    · exact (ne rfl).elim
  case ShMemOp =>
    simp only [ev]
    split
    · split
      · exact ⟨b,h,rfl⟩
      · exact shmLift (s := dec_clock s) h _ _ _
    · exact ⟨b,h,rfl⟩
  case Alloc n =>
    simp only [gv]
    repeat' first | exact ⟨b,h,rfl⟩ | exact allocLift h _ | split
  case Install =>
    simp only [gv]
    repeat' first | exact ⟨b,h,rfl⟩ | exact ⟨_,codesUnion D h _,rfl⟩ | split
  all_goals
    try simp only [gv,ev]
    repeat' first | exact ⟨b,h,rfl⟩ | split

theorem simAtomic (D : Facts) (h : Codes s.code b) (p : prog) (hp : atomic p) : Sim s b p p := by
  intro r u e ne
  have l := atomicLift D h p hp (by rw [e]; exact ne)
  rw [e] at l
  obtain ⟨c,hc,ec⟩ := l
  exact ⟨0,c,u.stack_space,hc,ec,fun _ => rfl⟩

end Aux.M20PartQ
end
