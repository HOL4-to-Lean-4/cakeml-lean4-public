import CakeML.Aux.M20PartJ.Prefix
open Classical HOL asm backend_common stackLang stack_remove misc stackSem
open wordSem (word_loc Word)
noncomputable section
namespace Aux.M20PartJ
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {α C F : Type}

def initialStore (gg : Prop) (k : Nat) (r : Regs α) : fmap store_name (word_loc α) :=
  FUPDATE_LIST FEMPTY
    (MAP (fun n => match store_init gg k n with
                   | .inl w => (n,Word (i2w w))
                   | .inr i => (n,FAPPLY r i)) (CurrHeap :: store_list))

def value (r : Regs α) : Int ⊕ Nat → word_loc α
  | .inl w => Word (i2w w)
  | .inr n => FAPPLY r n

theorem lookupUpdates {A B : Type} (xs : List A) (n : A) (f : A → B) (r : fmap A B)
    (h : n ∈ xs ∨ FLOOKUP r n = some (f n)) :
    FLOOKUP (FUPDATE_LIST r (MAP (fun a => (a,f a)) xs)) n = some (f n) := by
  induction xs generalizing r with
  | nil => exact h.resolve_left (by simp)
  | cons x xs ih =>
    apply ih
    by_cases e : n = x
    · right; simp [FLOOKUP,FUPDATE,e]
    · simp only [List.mem_cons,e,false_or] at h
      simpa [FLOOKUP,FUPDATE,e] using h

theorem storeLookup (r : Regs α) (gg : Prop) (k : Nat) (n : store_name)
    (h : n ∈ CurrHeap :: store_list) :
    FLOOKUP (initialStore gg k r) n = some (value r (store_init gg k n)) := by
  unfold initialStore
  have e : (fun n => match store_init gg k n with
                 | .inl w => (n, Word (i2w w))
                 | .inr i => (n, FAPPLY r i)) =
      (fun n => (n,value r (store_init gg k n))) := by
    funext x; cases store_init gg k x <;> rfl
  rw [e]
  exact lookupUpdates _ _ (fun n => value r (store_init gg k n)) _ (Or.inl h)

theorem apply_eq (r : Regs α) (n : Nat) (v : word_loc α) (e : FLOOKUP r n = some v) :
    FAPPLY r n = v := by
  unfold FLOOKUP at e
  simp [FAPPLY, e]

theorem registerCase (gg : Prop) (k : Nat) (n : store_name) (i : Nat)
    (h : store_init gg k n = .inr i) :
    i = k+2 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  cases n <;> simp [store_init, misc.UPDATE_LIST, FOLDL, C, UNCURRY, UPDATE, K] at h <;> grind

theorem table (r : Regs α) (gg : Prop) (k h : Nat) (x e bp d de c ce : word α)
    (hi : Inputs r x e bp d de c ce k) (hh : (e-x) >>> 1 = n2w h * bw) :
    let st := initialStore gg k r
    let other := atWord x h
    FLOOKUP st CurrHeap = some (Word x) ∧
    FLOOKUP st NextFree = some (Word x) ∧
    FLOOKUP st TriggerGC = some (Word (if gg then x else other)) ∧
    FLOOKUP st EndOfHeap = some (Word other) ∧
    FLOOKUP st OtherHeap = some (Word other) ∧
    FLOOKUP st BitmapBase = some (Word (bp >>> sh α)) ∧
    FLOOKUP st HeapLength = some (Word (n2w h * bw)) ∧
    FLOOKUP st ProgStart = some (Word (n2w 0)) ∧
    FLOOKUP st AllocSize = some (Word (n2w 0)) ∧
    FLOOKUP st Globals = some (Word (n2w 0)) ∧
    FLOOKUP st GlobReal = some (Word x) ∧
    FLOOKUP st Handler = some (Word (n2w 0)) ∧
    FLOOKUP st GenStart = some (Word (n2w 0)) ∧
    FLOOKUP st CodeBuffer = some (Word c) ∧
    FLOOKUP st CodeBufferEnd = some (Word ce) ∧
    FLOOKUP st BitmapBuffer = some (Word d) ∧
    FLOOKUP st BitmapBufferEnd = some (Word de) := by
  obtain ⟨a,b,f,i,j,l,o,p⟩ := hi
  rw [hh] at b f
  rw [BitVec.mul_comm] at f
  have a' := apply_eq _ _ _ a
  have b' := apply_eq _ _ _ b
  have f' := apply_eq _ _ _ f
  have i' := apply_eq _ _ _ i
  have j' := apply_eq _ _ _ j
  have l' := apply_eq _ _ _ l
  have o' := apply_eq _ _ _ o
  have p' := apply_eq _ _ _ p
  have zero : (i2w 0 : word α) = n2w 0 := fromNat 0
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [storeLookup _ _ _ _ (by simp [store_list])]
  all_goals simp only [store_init, misc.UPDATE_LIST, FOLDL, List.foldl_cons, List.foldl_nil,
    C, UNCURRY, UPDATE, K]
  all_goals simp [value, a',b',f',i',j',l',o',p', zero, atWord]
  split <;> simp_all [atWord]

def actions (gg : Prop) (k : Nat) := MAP (store_init gg k) (REVERSE store_list)

theorem actionLength (gg : Prop) (k : Nat) : LENGTH (actions gg k) = 48 := by
  simp [actions, store_list]

theorem inDom (r : Regs α) (n : Nat) (v : word_loc α) (e : FLOOKUP r n = some v) :
    IN n (FDOM r) := by
  unfold FLOOKUP at e
  simp [IN,FDOM,e]

theorem validActions (r : Regs α) (gg : Prop) (k : Nat) (x e bp d de c ce : word α)
    (hk : 8 ≤ k) (hi : Inputs r x e bp d de c ce k) :
    EVERY (fun y => ∀ n, Sum.inr n = y → ¬n = k+1 ∧ ¬n = 0 ∧ IN n (FDOM r)) (actions gg k) := by
  obtain ⟨a,b,f,i,j,l,o,p⟩ := hi
  suffices h : ∀ xs : List store_name, EVERY
      (fun y => ∀ n, Sum.inr n = y → ¬n = k+1 ∧ ¬n = 0 ∧ IN n (FDOM r))
      (MAP (store_init gg k) xs) from h _
  intro xs
  induction xs with
  | nil => trivial
  | cons name xs ih =>
    refine ⟨?_,ih⟩
    intro u hu
    rcases registerCase gg k name u hu.symm with h|h|h|h|h|h|h|h <;> subst u <;>
      refine ⟨by omega,by omega,?_⟩
    all_goals first
      | exact inDom _ _ _ a
      | exact inDom _ _ _ p
      | exact inDom _ _ _ f
      | exact inDom _ _ _ i
      | exact inDom _ _ _ j
      | exact inDom _ _ _ b
      | exact inDom _ _ _ l
      | exact inDom _ _ _ o

def afterRegs (r : Regs α) (k : Nat) (e : word α) (v : word_loc α) :=
  FUPDATE (FUPDATE_LIST r [(k+1, Word (atWord e 48)), (0,v)]) (0, .Loc 1 0)

theorem afterLookup (r : Regs α) (k : Nat) (e : word α) (v : word_loc α) (n : Nat) :
    FLOOKUP (afterRegs r k e v) n =
    if n = 0 then some (.Loc 1 0) else if n = k+1 then some (Word (atWord e 48)) else FLOOKUP r n := by
  by_cases h : n = 0 <;> by_cases h' : n = k+1 <;>
    simp [afterRegs, FLOOKUP, FUPDATE_LIST, FUPDATE,h,h']

theorem finalRegs (r : Regs α) (k : Nat) (x z e bp d de c ce : word α) (v : word_loc α)
    (hk : 8 ≤ k) (hr : Ready r x z e bp d de c ce k) :
    let u := afterRegs r k e v
    Inputs u x e bp d de c ce k ∧ FLOOKUP u k = some (Word (z-bw)) ∧
    FLOOKUP u (k+1) = some (Word (atWord e 48)) ∧ FLOOKUP u 0 = some (.Loc 1 0) := by
  obtain ⟨⟨a,b,f,i,j,l,o,p⟩,h,_⟩ := hr
  simp (disch := omega) only [Inputs,afterLookup, if_pos,if_neg,eq_self,if_true,
    a,b,f,i,j,l,o,p,h,and_self,true_and,and_true]

theorem storeValues (r : Regs α) (k : Nat) (e : word α) (v : word_loc α) (gg : Prop)
    (hk : 8 ≤ k) (f : Int ⊕ Nat → word_loc α) (hf : ∀ i, f i = value r i) :
    REVERSE (MAP f (actions gg k)) =
    MAP (fun name => match FLOOKUP (initialStore gg k (afterRegs r k e v)) name with
       | none => Word (n2w 0)
       | some w => w) store_list := by
  simp only [actions, REVERSE, MAP, List.map_reverse, List.reverse_reverse, List.map_map]
  apply List.map_congr_left
  intro n hn
  rw [storeLookup _ _ _ _ (List.mem_cons_of_mem _ hn), Function.comp_apply, hf]
  cases h : store_init gg k n with
  | inl w => rfl
  | inr i =>
    have he := registerCase gg k n i h
    have hlookup := afterLookup r k e v i
    rw [if_neg (by omega),if_neg (by omega)] at hlookup
    unfold FLOOKUP at hlookup
    simp [value,FAPPLY,hlookup]

end Aux.M20PartJ
