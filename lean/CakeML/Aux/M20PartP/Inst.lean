import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackNames
import CakeML.Prelude.M16Library

noncomputable section
namespace Aux.M20PartP
open Classical HOL stackLang stackSem stack_names misc
open backend_common (metadata)
open wordSem (word_loc)

variable {α C F : Type} {f : spt Nat} {R : state α C F → state α C F}

structure RegFacts (f : spt Nat) (R : state α C F → state α C F) : Prop where
  bij : BIJ (tlookup f) UNIV UNIV
  get : ∀ i s, get_var (tlookup f i) (R s) = get_var i s
  put : ∀ i w s, R (set_var i w s) = set_var (tlookup f i) w (R s)
  getFP : ∀ i s, get_fp_var i (R s) = get_fp_var i s
  putFP : ∀ i w s, R (set_fp_var i w s) = set_fp_var i w (R s)
  memory : ∀ s, (R s).memory = s.memory
  dom : ∀ s, (R s).mdomain = s.mdomain
  be : ∀ s, (R s).be = s.be
  mem : ∀ s m, R {s with memory := m} = {R s with memory := m}

theorem imageEq (h : BIJ (tlookup f) UNIV UNIV) (i j : Nat) :
    tlookup f i = tlookup f j ↔ i = j :=
  ⟨h.1.2 i j trivial trivial, congrArg _⟩

theorem mapBind {A B D : Type} (g : B → D) (x : Option A) (k : A → Option B) :
    (x.bind k).map g = x.bind (fun a => (k a).map g) := by
  cases x <;> rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem instMap (H : RegFacts f R) (i : asm.inst) (s : state α C F) :
    inst (inst_find_name f i) (R s) = (inst i s).map R := by
  have ml (a) : mem_load a (R s) = mem_load a s := by simp only [mem_load,H.memory,H.dom]
  have changeMem (m) := (H.mem s m).symm
  dsimp only at changeMem
  have ms (a w) : mem_store a w (R s) = (mem_store a w s).map R := by
    simp only [mem_store,H.memory,H.dom]
    split
    · simp only [H.dom] at changeMem
      exact congrArg some (changeMem _)
    · rfl
  simp only [H.dom,H.be] at changeMem
  cases i
  case' Arith op =>
    cases op
    case' Binop b _ _ ri => cases b <;> cases ri
    case' Shift _ _ _ ri => cases ri
  case' Mem m _ a => cases a <;> cases m
  case' FP fp => cases fp
  all_goals
    simp only [inst_find_name, inst, ri_find_name, find_name, assign, set_word,
      word_exp, List.map_cons, List.map_nil, get_vars, H.get, H.getFP,
      H.memory, H.dom, H.be, ml, ms, imageEq H.bij, Option.map_id_fun,
      mapBind, Option.map_map, Function.comp_def, Option.map_none, Option.map_some,
      H.put, H.putFP]
  all_goals
    repeat' first
    | rfl
    | (simp only [Option.map_map, Function.comp_def, H.put, H.putFP,
        Option.map_some])
    | split
  all_goals
    first
    | rw [mapBind]
      congr 1
      funext x
      cases x <;> simp [H.putFP]
    | exact congrArg (fun g => Option.map g _) (funext fun m => (changeMem m))
end Aux.M20PartP
