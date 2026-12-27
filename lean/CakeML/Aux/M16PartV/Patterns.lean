import CakeML.Aux.M16PartV.Observations

noncomputable section
open Classical
namespace Aux.M16PartV
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_translator ag32Prog x64_target
open ml_translator (Eval)
set_option maxHeartbeats 2000000

/- The constructor environment uses distinct local names for each stamp. -/
def key (n : Nat) := implode (List.replicate n (CHR 97))

def entries : List (Nat × stamp) :=
  [(0, TypeStamp (mlit "[]") 1 0), (2, TypeStamp (mlit "::") 1 1),
   (0, TypeStamp (mlit "Equal_1") 60 0),
   (0, TypeStamp (mlit "Lower") 60 1),
   (0, TypeStamp (mlit "Less_1") 60 2),
   (0, TypeStamp (mlit "Test") 60 3),
   (0, TypeStamp (mlit "Notequal") 60 4),
   (0, TypeStamp (mlit "Notlower") 60 5),
   (0, TypeStamp (mlit "Notless") 60 6),
   (0, TypeStamp (mlit "Nottest") 60 7),
   (2, TypeStamp (mlit "Addr") 64 0),
   (0, TypeStamp (mlit "Add") 59 0),
   (0, TypeStamp (mlit "Sub") 59 1),
   (0, TypeStamp (mlit "And") 59 2),
   (0, TypeStamp (mlit "Or") 59 3),
   (0, TypeStamp (mlit "Xor") 59 4),
   (1, TypeStamp (mlit "Reg_1") 61 0),
   (1, TypeStamp (mlit "Imm_1") 61 1),
   (4, TypeStamp (mlit "Binop") 62 0),
   (4, TypeStamp (mlit "Shift_1") 62 1),
   (3, TypeStamp (mlit "Div_1") 62 2),
   (4, TypeStamp (mlit "Longmul") 62 3),
   (5, TypeStamp (mlit "Longdiv") 62 4),
   (4, TypeStamp (mlit "Addcarry") 62 5),
   (4, TypeStamp (mlit "Addoverflow") 62 6),
   (4, TypeStamp (mlit "Suboverflow") 62 7),
   (4, TypeStamp (mlit "Imul") 62 8),
   (4, TypeStamp (mlit "Idiv") 62 9),
   (3, TypeStamp (mlit "Fpless") 65 0),
   (3, TypeStamp (mlit "Fplessequal") 65 1),
   (3, TypeStamp (mlit "Fpequal") 65 2),
   (2, TypeStamp (mlit "Fpabs") 65 3),
   (2, TypeStamp (mlit "Fpneg") 65 4),
   (2, TypeStamp (mlit "Fpsqrt") 65 5),
   (3, TypeStamp (mlit "Fpadd") 65 6),
   (3, TypeStamp (mlit "Fpsub") 65 7),
   (3, TypeStamp (mlit "Fpmul") 65 8),
   (3, TypeStamp (mlit "Fpdiv") 65 9),
   (3, TypeStamp (mlit "Fpfma") 65 10),
   (2, TypeStamp (mlit "Fpmov") 65 11),
   (3, TypeStamp (mlit "Fpmovtoreg") 65 12),
   (3, TypeStamp (mlit "Fpmovfromreg") 65 13),
   (2, TypeStamp (mlit "Fptoint") 65 14),
   (2, TypeStamp (mlit "Fpfromint") 65 15),
   (0, TypeStamp (mlit "Load") 63 0),
   (0, TypeStamp (mlit "Load8") 63 1),
   (0, TypeStamp (mlit "Load16") 63 2),
   (0, TypeStamp (mlit "Load32") 63 3),
   (0, TypeStamp (mlit "Store") 63 4),
   (0, TypeStamp (mlit "Store8") 63 5),
   (0, TypeStamp (mlit "Store16") 63 6),
   (0, TypeStamp (mlit "Store32") 63 7),
   (0, TypeStamp (mlit "Skip") 66 0),
   (2, TypeStamp (mlit "Const_1") 66 1),
   (1, TypeStamp (mlit "Arith") 66 2),
   (3, TypeStamp (mlit "Mem") 66 3),
   (1, TypeStamp (mlit "Fp") 66 4),
   (1, TypeStamp (mlit "Inst") 67 0),
   (1, TypeStamp (mlit "Jump_1") 67 1),
   (4, TypeStamp (mlit "Jumpcmp") 67 2),
   (1, TypeStamp (mlit "Call") 67 3),
   (1, TypeStamp (mlit "Jumpreg") 67 4),
   (2, TypeStamp (mlit "Loc") 67 5),
   (0, TypeStamp (mlit "Lsl") 26 0),
   (0, TypeStamp (mlit "Lsr") 26 1),
   (0, TypeStamp (mlit "Asr") 26 2),
   (0, TypeStamp (mlit "Ror") 26 3)]

def numbered {A : Type} : Nat → List A → List (mlstring × A)
  | _, [] => []
  | n, a :: as => (key n, a) :: numbered (n+1) as

theorem numbered_lookup {A : Type} (xs : List A) (n i : Nat) :
    ALOOKUP (numbered n xs) (key (n+i)) = xs[i]? := by
  induction xs generalizing n i with
  | nil => simp [numbered, ALOOKUP]
  | cons a xs ih =>
    cases i with
    | zero => simp [numbered, ALOOKUP]
    | succ i =>
      have hn : key n ≠ key (n+i.succ) := by
        intro h
        have := congrArg (fun x => (explode x).length) h
        simp [key, explode_implode] at this
      rw [numbered, ALOOKUP, if_neg hn, show n+i.succ = n+1+i by omega]
      exact ih _ _

def Ready (ρ : sem_env v) :=
  ∀ i a t, entries[i]? = some (a,t) → lookup_cons (Short (key i)) ρ = some (a,t)

def initial : sem_env v := ⟨Bind [] [], Bind (numbered 0 entries) []⟩

theorem ready_write (n : mlstring) (u : v) : Ready (write n u initial) := by
  intro i a t h
  change ALOOKUP (numbered 0 entries) (key i) = _
  simpa only [Nat.zero_add] using (numbered_lookup entries 0 i).trans h

def byteLit (w : word8) : exp :=
  Lit (if dimindex (Fin 8) ≤ 8 then Word8 (word_lsl (w2w w) (8 - dimindex (Fin 8)))
       else Word64 (word_lsl (w2w w) (64 - dimindex (Fin 8))))

def bytesExp : List word8 → exp
  | [] => Con (some (Short (key 0))) []
  | x :: xs => Con (some (Short (key 1))) [byteLit x, bytesExp xs]

theorem bytes_eval {ρ : sem_env v} (r : Ready ρ) (xs : List word8) :
    Eval ρ (bytesExp xs) (LIST_TYPE WORD xs) := by
  induction xs with
  | nil =>
    apply Eval_Con _ _ _ [] (TypeStamp (mlit "[]") 1 0)
    refine ⟨r 0 _ _ rfl, trivial, ?_⟩
    intro vs hv
    cases vs <;> simp_all only [LIST_REL, LIST_TYPE]
  | cons x xs ih =>
    apply Eval_Con _ _ _ [(WORD x, byteLit x), (LIST_TYPE WORD xs, bytesExp xs)]
      (TypeStamp (mlit "::") 1 1)
    refine ⟨r 1 _ _ rfl, ⟨Eval_Val_WORD _ x (by rw [Aux.dimindex_fin 8 (by decide)]; decide),
      ih, trivial⟩, ?_⟩
    intro vs hv
    match vs with
    | [a,b] => exact ⟨a,b,rfl,hv.1,hv.2.1⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [LIST_REL] at hv

structure Shape where
  idx : Nat
  names : List mlstring
  tag : stamp
  deriving Nonempty

def patternFor (f : Nat → exp) (c : Shape) :=
  (Short (m := modN) (key c.idx), c.names, f c.idx, c.tag)

def Checked (cs : List Shape) :=
  ALL_DISTINCT (cs.map Shape.tag) ∧
  EVERY (fun c => ALL_DISTINCT (pats_bindings (c.names.map Pvar)) ∧
    entries[c.idx]? = some (c.names.length, c.tag)) cs ∧
  EVERY (fun c => same_type (HD cs).tag c.tag) cs

theorem checked_cases {cs : List Shape} (hc : Checked cs) (f : Nat → exp)
    {ρ : sem_env v} (r : Ready ρ) :
    ALL_DISTINCT (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) (cs.map (patternFor f))) ∧
    good_cons_env (cs.map (patternFor f)) ρ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [MAP, List.map_map, Function.comp_def, patternFor] using hc.1
  · have hs := hc.2.1
    clear hc
    induction cs with
    | nil => trivial
    | cons c cs ih => exact ⟨⟨hs.1.1, r _ _ _ hs.1.2⟩, ih hs.2⟩
  · have hs := hc.2.2
    cases cs with
    | nil => trivial
    | cons c cs =>
      suffices ∀ ds : List Shape, EVERY (fun d => same_type c.tag d.tag) ds →
          EVERY (fun p => same_type c.tag p.2.2.2) (ds.map (patternFor f)) from this _ hs
      intro ds
      induction ds with
      | nil => exact fun _ => trivial
      | cons d ds ih => exact fun h => ⟨h.1, ih h.2⟩

def inspect (cs : List Shape) (e : exp) (f : Nat → exp) :=
  Mat e (Mat_cases (.inr (cs.map (patternFor f))))

theorem inspect_eval {cs : List Shape} {e : exp} {ρ : sem_env v}
    {P Q : v → Prop} (hc : Checked cs) (r : Ready ρ) (he : Eval ρ e P)
    (f : Nat → exp) (step : ∀ u, P u → ∃ c ∈ cs, ∃ vs,
      u = Conv (some c.tag) vs ∧ LENGTH vs = LENGTH c.names ∧
      Eval (write_list (ZIP (c.names,vs)) ρ) (f c.idx) Q) :
    Eval ρ (inspect cs e f) Q := by
  apply IMP_Eval_Mat_cases (β := Unit) (γ := Unit) (fun _ : Unit => P) () _ _ _
    (.inr (cs.map (patternFor f)))
  refine ⟨he, (checked_cases hc f r).1, (checked_cases hc f r).2, ?_⟩
  intro u hu
  obtain ⟨c, hm, vs, eq, len, hb⟩ := step u hu
  exact ⟨_, vs, _, _, _, eq, List.mem_map_of_mem hm, len, hb⟩

end Aux.M16PartV
