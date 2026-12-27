import CakeML.Compiler.Bootstrap.Translation.Ag32Prog

noncomputable section
namespace Aux.M16PartY
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog ml_translator Aux.M5PartA
open ml_translator (Eval)
open Classical

structure Slot where
  key : Nat
  name : String
  ty : Nat
  tag : Nat
  arity : Nat

def Slot.st (s : Slot) := TypeStamp (mlit s.name) s.ty s.tag
def label (i : Nat) := implode (List.replicate (i+3) (CHR 0))
def Slot.id (s : Slot) : «namespace».id modN conN := Short (label s.key)

def Supports (env : sem_env v) (s : Slot) :=
  nsLookup env.c s.id = some (s.arity, s.st)

def bindings : List Slot → List (mlstring × Nat × stamp)
  | [] => []
  | s :: ss => (label s.key, s.arity, s.st) :: bindings ss

def context (ss : List Slot) : sem_env v :=
  { v := nsEmpty,
    c := alist_to_ns ((mlit "[]", 0, TypeStamp (mlit "[]") 1 0) ::
     (mlit "::", 2, TypeStamp (mlit "::") 1 1) :: bindings ss) }

theorem label_inj (i j : Nat) : label i = label j ↔ i = j := by
  constructor
  · intro h
    have := congrArg List.length (mlstring.implode.inj h)
    simpa using this
  · exact congrArg label

theorem lookupSlot (ss : List Slot) (s : Slot) (i : Nat)
    (h : ss[i]? = some s) (keys : ss.map Slot.key = List.range ss.length) :
    Supports (context ss) s := by
  have hl (xs : List Slot) (hd : (xs.map Slot.key).Nodup) (hm : s ∈ xs) :
      ALOOKUP (bindings xs) (label s.key) = some (s.arity, s.st) := by
    induction xs with
    | nil => simp at hm
    | cons a xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hd
      rw [bindings, ALOOKUP, label_inj]
      rcases List.mem_cons.mp hm with rfl | hm
      · simp
      · rw [if_neg (show a.key ≠ s.key from fun he => hd.1 (by rw [he]; exact List.mem_map_of_mem hm))]
        exact ih hd.2 hm
  have hn (x : String) (hh : (lit x).length = 2) : mlit x ≠ label s.key := by
    intro he
    have hl' := congrArg List.length (mlstring.implode.inj he)
    simp [hh] at hl'
  unfold Supports context Slot.id
  rw [alist_to_ns, nsLookup, ALOOKUP, if_neg (hn "[]" rfl), ALOOKUP, if_neg (hn "::" rfl)]
  exact hl ss (by rw [keys]; exact List.nodup_range) (List.mem_of_getElem? h)

variable {env : sem_env v} {a b c : exp} {P Q : v → Prop} {s t : Slot}

def node (s : Slot) (xs : List v) := Conv (some s.st) xs
def HasSlot (s : Slot) (P : v → Prop) :=
  ∀ w, P w → ∃ xs, w = node s xs ∧ xs.length = s.arity

def anyPat (s : Slot) := Pcon (some s.id) (List.replicate s.arity Pany)
def branch (s : Slot) (a b c : exp) := Mat a [(anyPat s, b), (Pany, c)]

theorem anyNames (n : Nat) : pats_bindings (List.replicate n Pany) = [] := by
  induction n <;> simp_all [List.replicate_succ, pats_bindings, pat_bindings]

theorem anyList (xs : List v) (rs : store v) (bs : List (varN × v)) :
    pmatch_list env.c rs (List.replicate xs.length Pany) xs bs = Match bs := by
  induction xs <;> simp_all [pmatch_list, pmatch, List.replicate_succ]

theorem branchEval (hs : Supports env s) (ht : HasSlot t P) (ty : s.ty = t.ty)
    (unique : s.st = t.st → s = t)
    (ha : Eval env a P) (hb : Eval env (if s.st = t.st then b else c) Q) :
    Eval env (branch s a b c) Q := by
  apply matEval ha
  intro w hw state
  obtain ⟨xs, rfl, len⟩ := ht w hw
  have hm (rs : store v) : pmatch env.c rs (anyPat s) (node t xs) [] =
      if s.st = t.st then Match [] else No_match := by
    unfold anyPat node
    rw [pmatch, hs]
    have he : same_type s.st t.st := by simp [Slot.st, same_type, ty]
    by_cases h : s.st = t.st
    · have heq := unique h
      subst t
      simp [he, LENGTH, same_ctor, ← len, anyList]
    · simp [he, LENGTH, same_ctor, h]
  have hnil : nsAppend (alist_to_ns []) env.v = env.v := by
    cases env.v; rfl
  refine ⟨?_, env, _, hb, ?_⟩
  · by_cases h : s.st = t.st <;> simp [MAP, can_pmatch_all, hm, h, pmatch]
  · intro j
    have had : ALL_DISTINCT (pat_bindings (anyPat s)) := by
      simp [anyPat, pat_bindings, anyNames, ALL_DISTINCT]
    by_cases h : s.st = t.st <;>
      simp [evaluate_match, had, hm, h, pmatch, hnil, ALL_DISTINCT, pat_bindings]

def projection (s : Slot) (a : exp) (ps : List pat) :=
  Mat a [(Pcon (some s.id) ps, Var (Short (mlit "x")))]

theorem projectEval {ps : List pat} (hs : Supports env s) (ha : Eval env a P)
    (hlen : ps.length = s.arity)
    (had : pats_bindings ps = [mlit "x"])
    (h : ∀ w, P w → ∃ xs z, w = node s xs ∧ xs.length = s.arity ∧ Q z ∧
      ∀ rs, pmatch_list env.c rs ps xs [] = Match [(mlit "x", z)]) :
    Eval env (projection s a ps) Q := by
  apply matEval ha
  intro w hw st
  obtain ⟨xs,z,rfl,hx,hz,hp⟩ := h w hw
  have hm (rs : store v) :
      pmatch env.c rs (Pcon (some s.id) ps) (node s xs) [] = Match [(mlit "x",z)] := by
    unfold node
    rw [pmatch, hs]
    have he : same_type s.st s.st := by simp [Slot.st, same_type]
    simp [LENGTH, he, same_ctor, hlen, hx, hp]
  refine ⟨by simp [MAP, can_pmatch_all, hm], write (mlit "x") z env, Var (Short (mlit "x")), ?_, ?_⟩
  · apply varIff.mpr
    refine ⟨z, ?_, hz⟩
    simp only [write]
    cases env.v
    simp [nsBind, nsLookup, ALOOKUP]
  · intro j
    have he : nsAppend (alist_to_ns [(mlit "x",z)]) env.v = nsBind (mlit "x") z env.v := by
      cases env.v; rfl
    simp [evaluate_match, pat_bindings, had, ALL_DISTINCT, hm, he, write]

theorem branchHit (hs : Supports env s) (ht : HasSlot s P)
    (ha : Eval env a P) (hb : Eval env b Q) : Eval env (branch s a b c) Q :=
  branchEval hs ht rfl (fun _ => rfl) ha (by simpa)

theorem branchMiss (hs : Supports env s) (ht : HasSlot t P) (ty : s.ty = t.ty)
    (hne : s.tag ≠ t.tag) (ha : Eval env a P) (hc : Eval env c Q) :
    Eval env (branch s a b c) Q := by
  have h : s.st ≠ t.st := by simp [Slot.st, hne]
  exact branchEval hs ht ty (fun he => (h he).elim) ha (by simpa [h])

end Aux.M16PartY
