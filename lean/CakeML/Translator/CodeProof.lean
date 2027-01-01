import CakeML.Translator.MlProg
import CakeML.Translator.MlPmatch
import CakeML.Prelude.Specification
/-! # Direct proofs that generated CakeML code computes its HOL function

HOL4's translator makes such a proof while it writes the code. The tactic `code_proof` (`CodeProofTac.lean`) makes one from the finished code: it walks through the code and the
function together. This file has the lemmas it uses, one for each kind of expression. An environment is written `EV L E`: `L` lists the local variables, `E` is the environment in which
the closure was made. Lookups in `E` are decided by the kernel with functions that compute (`look`), because `ALOOKUP` compares with a classical test. -/
set_option linter.unusedSimpArgs false
open HOL mlstring ast semanticPrimitives ml_translator ml_prog «namespace» evaluate
namespace Aux.CodeProof

def eqL : List HOL.char → List HOL.char → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a.val b.val && eqL l m
  | _, _ => false
theorem eqL_iff : ∀ l m, eqL l m = true ↔ l = m
  | [], [] => by simp [eqL]
  | [], _ :: _ => by simp [eqL]
  | _ :: _, [] => by simp [eqL]
  | a :: l, b :: m => by
    simp only [eqL, eqL_iff l m, Bool.and_eq_true, Nat.beq_eq, List.cons.injEq]
    exact and_congr_left fun _ => ⟨fun h => by cases a; cases b; simp_all [Fin.ext_iff], fun h => h ▸ rfl⟩
def eqS : mlstring → mlstring → Bool
  | .implode a, .implode b => eqL a b
theorem eqS_iff (a b : mlstring) : eqS a b = true ↔ a = b := by
  cases a; cases b; simp [eqS, eqL_iff]
theorem eqS_false {a b : mlstring} (h : eqS a b = false) : a ≠ b := by
  intro e; rw [(eqS_iff a b).mpr e] at h; cases h

def alook {β : Type} : List (mlstring × β) → mlstring → Option β
  | [], _ => none
  | (a, b) :: l, x => match eqS a x with | true => some b | false => alook l x
theorem alook_eq {β : Type} (l : List (mlstring × β)) (x : mlstring) : ALOOKUP l x = alook l x := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨a, b⟩ := h
    cases e : eqS a x
    · simp [ALOOKUP, alook, e, eqS_false e, ih]
    · simp only [ALOOKUP, alook, e, if_pos ((eqS_iff _ _).mp e)]
def look {β : Type} : «namespace» mlstring mlstring β → «namespace».id mlstring mlstring → Option β
  | .Bind v _, .Short n => alook v n
  | .Bind _ m, .Long mn i => match alook m mn with | none => none | some e => look e i
theorem look_eq {β : Type} (e : «namespace» mlstring mlstring β) (i : «namespace».id mlstring mlstring) : nsLookup e i = look e i := by
  induction i generalizing e with
  | Short n => cases e; simp [nsLookup, look, alook_eq]
  | Long mn i ih => cases e with | Bind v m => simp only [nsLookup, look, alook_eq, ih]; cases alook m mn <;> rfl

def hasMod {β : Type} : «namespace» mlstring mlstring β → «namespace».id mlstring mlstring → Bool
  | .Bind _ m, .Long mn _ => match alook m mn with | some _ => true | none => false
  | _, .Short _ => false
theorem alook_app {β : Type} (l m : List (mlstring × β)) (x : mlstring) : alook (l ++ m) x = match alook l x with | some b => some b | none => alook m x := by
  induction l with
  | nil => rfl
  | cons h t ih => obtain ⟨a, b⟩ := h; simp only [List.cons_append, alook]; split <;> simp_all
/-- what the first environment has hides the second one -/
theorem look_l {β : Type} {a b : «namespace» mlstring mlstring β} {i w} (h : look a i = some w) : look (nsAppend a b) i = some w := by
  cases a; cases b; cases i <;> simp only [nsAppend, look, alook_app] at h ⊢
  · rw [h]
  · split at h
    · cases h
    · rename_i e he; rw [he]; exact h
theorem look_r {β : Type} {a b : «namespace» mlstring mlstring β} {i w} (h : look a i = none) (k : hasMod a i = false) (g : look b i = some w) : look (nsAppend a b) i = some w := by
  cases a; cases b; cases i <;> simp only [nsAppend, look, alook_app, hasMod] at h k g ⊢
  · rw [h]; exact g
  · split at k <;> simp_all
theorem mc_l {a b : sem_env v} {i w} (h : look a.c i = some w) : look (merge_env a b).c i = some w := look_l h
theorem mc_r {a b : sem_env v} {i w} (h : look a.c i = none) (k : hasMod a.c i = false) (g : look b.c i = some w) : look (merge_env a b).c i = some w := look_r h k g
theorem mv_l {a b : sem_env v} {i w} (h : look a.v i = some w) : look (merge_env a b).v i = some w := look_l h
theorem mv_r {a b : sem_env v} {i w} (h : look a.v i = none) (k : hasMod a.v i = false) (g : look b.v i = some w) : look (merge_env a b).v i = some w := look_r h k g

/-! Names as numbers. Comparing two names written `lit "…"` is slow in the kernel, because Lean decodes the string each time. In a table with a number in place of each
name (its characters as digits to the base 256) a comparison is one step. -/
def dec : Nat → Nat → List Char
  | 0, _ => []
  | f+1, n => match n with | 0 => [] | _+1 => Char.ofNat (n % 256) :: dec f (n / 256)
def nm (n : Nat) : mlstring := .implode (HOL.lit (String.ofList (dec 100 n)))
def tab {β : Type} (t : List (Nat × β)) : List (mlstring × β) := t.map fun p => (nm p.1, p.2)
def big : Nat := 256 ^ 100
def nlook {β : Type} : List (Nat × β) → Nat → Option β
  | [], _ => none
  | (a, b) :: l, x => match Nat.beq a x with
    | true => some b
    | false => match Nat.blt a big with | true => nlook l x | false => none
theorem ofNat_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : HOL.CHR (Char.ofNat a).toNat = HOL.CHR (Char.ofNat b).toNat) : a = b := by
  have key : ∀ c, c < 256 → (Char.ofNat c).toNat = c := fun c h => by
    have v : c.isValidChar := Or.inl (by omega)
    simp [Char.ofNat, v, Char.toNat, Char.ofNatAux]
  rw [key a ha, key b hb] at h
  simpa [HOL.CHR, ha, hb] using h
theorem dec_inj : ∀ (f : Nat) {a b : Nat}, a < 256 ^ f → b < 256 ^ f →
    (dec f a).map (fun c => HOL.CHR c.toNat) = (dec f b).map (fun c => HOL.CHR c.toNat) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | f+1, a, b, ha, hb, h => by
    cases a with
    | zero => cases b with
      | zero => rfl
      | succ b => simp [dec] at h
    | succ a => cases b with
      | zero => simp [dec] at h
      | succ b =>
        simp only [dec, List.map_cons, List.cons.injEq] at h
        have h1 := ofNat_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h.1
        rw [Nat.pow_succ] at ha hb
        have h2 := dec_inj f (by omega) (by omega) h.2
        omega
theorem nlook_ok {β : Type} (t : List (Nat × β)) (n : Nat) (w : β) (hn : Nat.blt n big = true) (h : nlook t n = some w) : alook (tab t) (nm n) = some w := by
  induction t with
  | nil => cases h
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [nlook] at h
    simp only [tab, List.map_cons, alook]
    split at h
    · rename_i e
      have e := Nat.eq_of_beq_eq_true e
      subst e; rw [(eqS_iff _ _).mpr rfl]; exact h
    · rename_i e
      split at h
      · rename_i g
        have : eqS (nm a) (nm n) = false := by
          cases q : eqS (nm a) (nm n) with
          | false => rfl
          | true =>
            have q := (eqS_iff _ _).mp q
            simp only [nm, mlstring.implode.injEq, HOL.lit, String.toList_ofList] at q
            have := dec_inj 100 (Nat.blt_eq.mp g) (Nat.blt_eq.mp hn) q
            subst this; rw [Nat.beq_refl] at e; cases e
        rw [this]; exact ih h
      · cases h
theorem look_tab {β : Type} (e : «namespace» mlstring mlstring β) (t : List (Nat × β)) (m) (he : e = .Bind (tab t) m) (n : Nat) (w : β) (hn : Nat.blt n big = true)
    (h : nlook t n = some w) : look e (.Short (nm n)) = some w := by
  subst he; exact nlook_ok t n w hn h

def nmiss {β : Type} : List (Nat × β) → Nat → Bool
  | [], _ => true
  | (a, _) :: l, x => match Nat.beq a x with
    | true => false
    | false => match Nat.blt a big with | true => nmiss l x | false => false
theorem nmiss_ok {β : Type} (t : List (Nat × β)) (n : Nat) (hn : Nat.blt n big = true) (h : nmiss t n = true) : alook (tab t) (nm n) = none := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [nmiss] at h
    simp only [tab, List.map_cons, alook]
    split at h
    · cases h
    · rename_i e
      split at h
      · rename_i g
        have : eqS (nm a) (nm n) = false := by
          cases q : eqS (nm a) (nm n) with
          | false => rfl
          | true =>
            have q := (eqS_iff _ _).mp q
            simp only [nm, mlstring.implode.injEq, HOL.lit, String.toList_ofList] at q
            have := dec_inj 100 (Nat.blt_eq.mp g) (Nat.blt_eq.mp hn) q
            subst this; rw [Nat.beq_refl] at e; cases e
        rw [this]; exact ih h
      · cases h
theorem look_miss {β : Type} (e : «namespace» mlstring mlstring β) (t : List (Nat × β)) (m) (he : e = .Bind (tab t) m) (n : Nat) (hn : Nat.blt n big = true)
    (h : nmiss t n = true) : look e (.Short (nm n)) = none := by
  subst he; exact nmiss_ok t n hn h

/-- local variables `L` in front of the environment `E` -/
def EV (L : List (varN × v)) (E : sem_env v) : sem_env v := {v := nsAppend (alist_to_ns L) E.v, c := E.c}
theorem EV_nil (E : sem_env v) : EV [] E = E := by
  cases E with | mk a b => cases a; rfl
theorem EV_write (n x L) (E : sem_env v) : write n x (EV L E) = EV ((n, x) :: L) E := by
  unfold write EV alist_to_ns; cases E.v; rfl
theorem EV_opt (n : varN) (x L) (E : sem_env v) : {EV L E with v := nsOptBind (some n) x (EV L E).v} = EV ((n, x) :: L) E := EV_write n x L E
theorem EV_app (M L) (E : sem_env v) : {EV L E with v := nsAppend (alist_to_ns M) (EV L E).v} = EV (M ++ L) E := by
  unfold EV alist_to_ns; cases E.v; simp [nsAppend]

theorem closure {E : sem_env v} {n : mlstring} {e : exp} {P : v → Prop} (h : Eval (EV [] E) (Fun n e) P) : P (Closure E n e) := by
  rw [EV_nil] at h; exact Aux.M5PartA.funIff.mp h
theorem value {E : sem_env v} {e : exp} {P : v → Prop} {w : v} (h : Eval (EV [] E) e P)
    (g : ∀ s : state Unit, evaluate s E [e] = (s, Rval [w])) : P w := by
  rw [EV_nil] at h
  obtain ⟨x, m, p, ⟨_, i, j, he⟩, hx⟩ := h [] (fun _ _ => False)
  rw [g] at he
  cases he; exact hx

theorem fn {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β} {L E n e}
    (h : ∀ x w, a x w → Eval (EV ((n, w) :: L) E) e (b (f x))) : Eval (EV L E) (Fun n e) (Arrow a b f) :=
  Eval_Fun _ _ _ _ _ _ fun w x hx => EV_write n w L E ▸ h x w hx
/-- a `Let`: afterwards the value is known only through its representation -/
theorem letE {α : Type} {A : α → v → Prop} {F : α → v → Prop} {s : α} {L E n a b}
    (h : Eval (EV L E) a (A s)) (g : ∀ x w, A x w → Eval (EV ((n, w) :: L) E) b (F x)) : Eval (EV L E) (Let (some n) a b) (F s) :=
  Aux.M5PartA.letEval h fun w hw => EV_opt n w L E ▸ g s w hw
theorem letEE {α : Type} {A : α → v → Prop} {F : α → v → Prop} {s : α} {L E n a b}
    (h : Eval (EV L E) a (A s)) (g : ∀ x w, A x w → s = x → Eval (EV ((n, w) :: L) E) b (F x)) : Eval (EV L E) (Let (some n) a b) (F s) :=
  letE (A := fun x w => s = x ∧ A x w) (Aux.M5PartA.weaken h fun _ hw => ⟨rfl, hw⟩) fun x w ⟨e, hw⟩ => g x w hw e
theorem app {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β} {x : α} {L E e d}
    (h : Eval (EV L E) e (Arrow a b f)) (g : Eval (EV L E) d (a x)) : Eval (EV L E) (App Opapp [e, d]) (b (f x)) :=
  Eval_Arrow a b f _ _ _ x h g
theorem cast {α : Type} {A : α → v → Prop} {x y : α} {env e} (h : Eval env e (A x)) (g : x = y) : Eval env e (A y) := g ▸ h
theorem castP {P Q : v → Prop} {env e} (h : Eval env e P) (g : P = Q) : Eval env e Q := g ▸ h
theorem loc {P : v → Prop} {L E n w} (h : alook L n = some w) (g : P w) : Eval (EV L E) (Ident (Short n)) P := by
  refine Aux.M5PartA.varIff.mpr ⟨w, ?_, g⟩
  show nsLookup (nsAppend (alist_to_ns L) E.v) (Short n) = _
  cases E.v with
  | Bind a m =>
    show ALOOKUP (L ++ a) n = some w
    rw [alook_eq]
    induction L with
    | nil => cases h
    | cons p t ih => obtain ⟨x, y⟩ := p; simp only [alook, List.cons_append] at h ⊢; split <;> simp_all
theorem glob {P : v → Prop} {L E n w} (h : alook L n = none) (k : look E.v (Short n) = some w) (g : P w) : Eval (EV L E) (Ident (Short n)) P := by
  refine Aux.M5PartA.varIff.mpr ⟨w, ?_, g⟩
  show nsLookup (nsAppend (alist_to_ns L) E.v) (Short n) = _
  cases e : E.v with
  | Bind a m =>
    rw [e] at k
    show ALOOKUP (L ++ a) n = some w
    rw [alook_eq]
    induction L with
    | nil => exact k
    | cons p t ih => obtain ⟨x, y⟩ := p; simp only [alook, List.cons_append] at h ⊢; split <;> simp_all
theorem globL {P : v → Prop} {L E m i w} (k : look E.v (Long m i) = some w) (g : P w) : Eval (EV L E) (Ident (Long m i)) P := by
  refine Aux.M5PartA.varIff.mpr ⟨w, ?_, g⟩
  show nsLookup (nsAppend (alist_to_ns L) E.v) (Long m i) = _
  rw [← k, ← look_eq]
  cases E.v; rfl

theorem ite {p : Prop} {Q : v → Prop} {L E a b c} (h : Eval (EV L E) a (BOOL p))
    (g : p → Eval (EV L E) b Q) (f : ¬p → Eval (EV L E) c Q) : Eval (EV L E) (If a b c) Q := Aux.M5PartA.ifBool h g f

/-! ## Constructors -/
/-- the arguments `es` give values `vs` for which `K vs` holds; `K` is built up argument by argument -/
def Args (env : sem_env v) (es : List exp) (Q : List v → Prop) : Prop :=
  ∃ ps : List ((v → Prop) × exp), MAP Prod.snd ps = es ∧ EVERY (fun (p, x) => Eval env x p) ps ∧ ∀ vs, LIST_REL (fun (p, _) v => p v) ps vs → Q vs
theorem Args.nil {env} {Q : List v → Prop} (h : Q []) : Args env [] Q :=
  ⟨[], rfl, trivial, fun vs hv => by cases vs with | nil => exact h | cons => exact hv.elim⟩
theorem Args.cons {env e es} {P : v → Prop} {Q : List v → Prop} (h : Eval env e P) (g : Args env es fun l => ∀ w, P w → Q (w :: l)) : Args env (e :: es) Q := by
  obtain ⟨ps, hp, he, hq⟩ := g
  refine ⟨(P, e) :: ps, by simp [MAP] at hp ⊢; exact hp, ⟨h, he⟩, fun vs hv => ?_⟩
  cases vs with
  | nil => exact hv.elim
  | cons w l => exact hq l hv.2 w hv.1
theorem con {L E n es t} {Q : v → Prop} (k : look E.c n = some (LENGTH es, t)) (h : Args (EV L E) es fun l => Q (Conv (some t) l)) :
    Eval (EV L E) (Con (some n) es) Q := by
  obtain ⟨ps, rfl, he, hq⟩ := h
  refine Eval_Con _ _ _ ps t ⟨?_, he, hq⟩
  rw [show LENGTH (MAP Prod.snd ps) = LENGTH ps by simp [MAP, LENGTH]] at k
  exact (look_eq _ _).trans k
theorem tup {L E es} {Q : v → Prop} (h : Args (EV L E) es fun l => Q (Conv none l)) : Eval (EV L E) (Con none es) Q := by
  obtain ⟨ps, rfl, he, hq⟩ := h
  exact Eval_Con_NONE _ _ ps ⟨he, hq⟩

/-! ## Pattern matching -/
def eqId : «namespace».id mlstring mlstring → «namespace».id mlstring mlstring → Bool
  | .Short a, .Short b => eqS a b
  | .Long a i, .Long b j => eqS a b && eqId i j
  | _, _ => false
theorem eqId_iff : ∀ i j, eqId i j = true ↔ i = j
  | .Short a, .Short b => by simp [eqId, eqS_iff]
  | .Long a i, .Long b j => by simp [eqId, eqS_iff, eqId_iff i j]
  | .Short _, .Long _ _ => by simp [eqId]
  | .Long _ _, .Short _ => by simp [eqId]
abbrev Tbl := List («namespace».id mlstring mlstring × Nat × mlstring × Nat × Nat)
/-- the constructors that the patterns use, with what the environment says about them -/
def Ok (c : «namespace» mlstring mlstring (Nat × stamp)) : Tbl → Prop
  | [] => True
  | (i, l, n, t, k) :: r => look c i = some (l, TypeStamp n t k) ∧ Ok c r
def tlook : Tbl → «namespace».id mlstring mlstring → Option (Nat × mlstring × Nat × Nat)
  | [], _ => none
  | (i, d) :: r, x => match eqId i x with | true => some d | false => tlook r x
theorem tlook_ok {c} : ∀ {T : Tbl} {i l n t k}, Ok c T → tlook T i = some (l, n, t, k) → nsLookup c i = some (l, TypeStamp n t k)
  | [], _, _, _, _, _, _, h => by cases h
  | (j, d, m, u, q) :: r, i, l, n, t, k, ⟨a, b⟩, h => by
    unfold tlook at h; split at h
    · rename_i e; cases h; rw [← (eqId_iff _ _).mp e, look_eq]; exact a
    · exact tlook_ok b h
/-- matching as a function that computes: `none` for a type error or a pattern that it doesn't cover, `some none` for no match -/
inductive Res where | err | no | yes (l : List (varN × v))
mutual
def pm (T : Tbl) : pat → v → List (varN × v) → Res
  | .Pany, _, e => .yes e
  | .Pvar x, w, e => .yes ((x, w) :: e)
  | .Pas p i, w, e => pm T p w ((i, w) :: e)
  | .Pcon (some n) ps, w, e => match w with
    | .Conv (some (.TypeStamp m u q)) vs => match tlook T n with
      | some (l, m', t, k) => match Nat.beq t u, Nat.beq (List.length ps) l with
        | true, true => match Nat.beq k q && eqS m' m, Nat.beq (List.length vs) l with
          | true, true => pms T ps vs e
          | true, false => .err
          | false, _ => .no
        | _, _ => .err
      | none => .err
    | _ => .err
  | .Pcon none ps, w, e => match w with
    | .Conv none vs => match Nat.beq (List.length ps) (List.length vs) with | true => pms T ps vs e | false => .err
    | _ => .err
  | _, _, _ => .err
def pms (T : Tbl) : List pat → List v → List (varN × v) → Res
  | [], [], e => .yes e
  | p :: ps, x :: xs, e => match pm T p x e with
    | .yes e' => pms T ps xs e'
    | .no => match pms T ps xs e with | .err => .err | _ => .no
    | .err => .err
  | _, _, _ => .err
end
def toR : Res → match_result (List (varN × v))
  | .err => Match_type_error | .no => No_match | .yes l => Match l
mutual
theorem pm_ok {c s} {T : Tbl} (ok : Ok c T) : ∀ (p : pat) (w : v) (e : List (varN × v)), pm T p w e ≠ .err → pmatch c s p w e = toR (pm T p w e)
  | .Pany, w, e, _ => by cases w <;> simp [pmatch, pm, toR]
  | .Pvar x, w, e, _ => by cases w <;> simp [pmatch, pm, toR]
  | .Pas p i, w, e, h => by
    rw [pm] at h ⊢; rw [← pm_ok (s := s) ok p w _ h]; cases w <;> simp [pmatch]
  | .Pcon (some n) ps, w, e, h => by
    unfold pm at h ⊢
    split at h
    · rename_i m u q vs
      split at h
      · rename_i l m' t k hk
        have hn := tlook_ok ok hk
        split at h
        · rename_i ht hl
          have ht := Nat.eq_of_beq_eq_true ht
          have hl := Nat.eq_of_beq_eq_true hl
          subst ht; subst hl
          split at h
          · rename_i a b
            obtain ⟨a1, a2⟩ := (Bool.and_eq_true _ _).mp a
            have a1 := Nat.eq_of_beq_eq_true a1
            have a2 := (eqS_iff _ _).mp a2
            have b := Nat.eq_of_beq_eq_true b
            subst a1; subst a2
            simp only [pmatch, hn, same_type, same_ctor, LENGTH, b, and_self, if_true, hk, Nat.beq_refl, (eqS_iff _ _).mpr rfl, Bool.and_self]
            exact pms_ok ok ps vs e h
          · exact absurd rfl h
          · rename_i a
            have : ¬ (k = q ∧ m' = m) := by
              rintro ⟨rfl, rfl⟩
              rw [Nat.beq_refl, (eqS_iff _ _).mpr rfl] at a; cases a
            simp only [pmatch, hn, same_type, same_ctor, LENGTH, and_self, if_true, hk, Nat.beq_refl, a, toR]
            rw [if_neg]
            intro g; cases g; exact this ⟨rfl, rfl⟩
        · exact absurd rfl h
      · exact absurd rfl h
    · exact absurd rfl h
  | .Pcon none ps, w, e, h => by
    unfold pm at h ⊢
    split at h
    · rename_i vs
      split at h
      · rename_i hl
        have hl' := Nat.eq_of_beq_eq_true hl
        simp only [pmatch, LENGTH, hl', if_true, Nat.beq_refl]
        exact pms_ok ok ps vs e h
      · exact absurd rfl h
    · exact absurd rfl h
  | .Plit _, _, _, h => absurd (by rw [pm] <;> simp) h
  | .Pref _, _, _, h => absurd (by rw [pm] <;> simp) h
  | .Ptannot _ _, _, _, h => absurd (by rw [pm] <;> simp) h
theorem pms_ok {c s} {T : Tbl} (ok : Ok c T) : ∀ (p : List pat) (w : List v) (e : List (varN × v)), pms T p w e ≠ .err → pmatch_list c s p w e = toR (pms T p w e)
  | [], [], e, _ => by simp [pmatch_list, pms, toR]
  | [], _ :: _, e, h => absurd (by simp [pms]) h
  | _ :: _, [], e, h => absurd (by simp [pms]) h
  | p :: ps, x :: xs, e, h => by
    rw [pms] at h ⊢
    rw [pmatch_list]
    split at h
    · rename_i e' he
      rw [pm_ok ok p x e (by rw [he]; intro g; cases g), he]; exact pms_ok ok ps xs e' h
    · rename_i he
      rw [pm_ok ok p x e (by rw [he]; intro g; cases g), he]
      split at h
      · exact absurd rfl h
      · rename_i hh
        rw [pms_ok ok ps xs e hh]
        cases hr : pms T ps xs e <;> simp [toR]; exact hh hr
    · exact absurd rfl h
end
/-- the first row that matches, if no row has a type error and each binds different names -/
def safe (T : Tbl) (w : v) : List (pat × exp) → Bool
  | [] => true
  | (p, _) :: r => match pm T p w [] with | .err => false | _ => safe T w r
def sel (T : Tbl) (w : v) : List (pat × exp) → Option (List (varN × v) × exp)
  | [] => none
  | (p, d) :: r => match pm T p w [] with | .err => none | .no => sel T w r | .yes l => match safe T w r with | true => some (l, d) | false => none
def dist : List mlstring → Bool
  | [] => true
  | x :: l => l.all (fun y => !eqS x y) && dist l
theorem dist_ok : ∀ {l}, dist l = true → ALL_DISTINCT l
  | [], _ => by simp [ALL_DISTINCT]
  | x :: l, h => by
    simp only [dist, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun hm => ?_, dist_ok h.2⟩
    have := h.1 x hm
    rw [(eqS_iff _ _).mpr rfl] at this; cases this
def dists : List (pat × exp) → Bool
  | [] => true
  | (p, _) :: r => dist (pat_bindings p) && dists r
theorem safe_ok {c s} {T : Tbl} {w} (ok : Ok c T) : ∀ {r}, safe T w r = true → can_pmatch_all c s (MAP Prod.fst r) w
  | [], _ => trivial
  | (p, d) :: r, h => by
    unfold safe at h
    have hp : pm T p w [] ≠ .err := by intro g; rw [g] at h; cases h
    have hr : safe T w r = true := by revert h; cases pm T p w [] <;> simp
    show can_pmatch_all c s (p :: MAP Prod.fst r) w
    rw [can_pmatch_all, pm_ok ok p w [] hp, if_neg]
    · exact safe_ok ok hr
    · cases hh : pm T p w [] <;> simp [toR]; exact hp hh
theorem sel_ok {T : Tbl} {w L' d} {env : sem_env v} (ok : Ok env.c T) (b : v) : ∀ {r}, sel T w r = some (L', d) → dists r = true → ∀ s : state Unit,
    can_pmatch_all env.c s.refs (MAP Prod.fst r) w ∧ evaluate_match s env w r b = evaluate s {env with v := nsAppend (alist_to_ns L') env.v} [d]
  | [], h, _, _ => by cases h
  | (p, e) :: r, h, k, s => by
    simp only [dists, Bool.and_eq_true] at k
    unfold sel at h
    have hd := dist_ok k.1
    have hp : pm T p w [] ≠ .err := by intro g; rw [g] at h; cases h
    show can_pmatch_all env.c s.refs (p :: MAP Prod.fst r) w ∧ _
    rw [can_pmatch_all, evaluate_match_def.2, if_pos hd, pm_ok ok p w [] hp]
    split at h
    · cases h
    · rename_i hh; rw [hh]; simp only [toR]; rw [if_neg (by simp)]; exact sel_ok ok b h k.2 s
    · rename_i l hh; rw [hh]; simp only [toR]; rw [if_neg (by simp)]
      split at h
      · rename_i hs; cases h; exact ⟨safe_ok ok hs, rfl⟩
      · cases h
theorem mat {α : Type} {A : α → v → Prop} {F : α → v → Prop} {s : α} {L E a r} (T : Tbl) (ok : Ok E.c T) (k : dists r = true)
    (h : Eval (EV L E) a (A s)) (g : ∀ x w, A x w → ∃ L' d, sel T w r = some (L', d) ∧ Eval (EV (L' ++ L) E) d (F x)) :
    Eval (EV L E) (Mat a r) (F s) := by
  refine Aux.M5PartA.matEval h fun w hw t => ?_
  obtain ⟨L', d, hs, he⟩ := g s w hw
  refine ⟨(sel_ok (env := EV L E) ok bind_exn_v hs k t).1, _, d, EV_app L' L E ▸ he, fun j => ?_⟩
  exact (sel_ok (env := EV L E) ok bind_exn_v hs k {t with clock := j}).2
/-- the same, and the new variable's value stays known -/
theorem matE {α : Type} {A : α → v → Prop} {F : α → v → Prop} {s : α} {L E a r} (T : Tbl) (ok : Ok E.c T) (k : dists r = true)
    (h : Eval (EV L E) a (A s)) (g : ∀ x w, A x w → s = x → ∃ L' d, sel T w r = some (L', d) ∧ Eval (EV (L' ++ L) E) d (F x)) :
    Eval (EV L E) (Mat a r) (F s) :=
  mat (A := fun x w => s = x ∧ A x w) T ok k (Aux.M5PartA.weaken h fun _ hw => ⟨rfl, hw⟩) fun x w ⟨e, hw⟩ => g x w hw e
/-- a `Mat` on a variable: what is known about its value stays usable -/
theorem matV {L E n w r} {Q : v → Prop} (T : Tbl) (ok : Ok E.c T) (k : dists r = true) (h : alook L n = some w)
    (g : ∃ L' d, sel T w r = some (L', d) ∧ Eval (EV (L' ++ L) E) d Q) : Eval (EV L E) (Mat (Ident (Short n)) r) Q := by
  refine mat (α := Unit) (A := fun _ x => x = w) (F := fun _ => Q) (s := ()) T ok k (loc h rfl) ?_
  rintro _ _ rfl; exact g
/-- a `Mat` on a tuple of variables -/
theorem matT {L E a w r} {Q : v → Prop} (T : Tbl) (ok : Ok E.c T) (k : dists r = true) (h : Eval (EV L E) a fun x => x = w)
    (g : ∃ L' d, sel T w r = some (L', d) ∧ Eval (EV (L' ++ L) E) d Q) : Eval (EV L E) (Mat a r) Q := by
  refine mat (α := Unit) (A := fun _ x => x = w) (F := fun _ => Q) (s := ()) T ok k h ?_
  rintro _ _ rfl; exact g
theorem tvVar {L E n w} (h : alook L n = some w) : Eval (EV L E) (Ident (Short n)) fun x => x = w := loc h rfl
theorem tvPair {L E a b w u} (h : Eval (EV L E) a fun x => x = w) (g : Eval (EV L E) b fun x => x = u) :
    Eval (EV L E) (Con none [a, b]) fun x => x = Conv none [w, u] :=
  tup (.cons h (.cons g (.nil (by rintro _ rfl _ rfl; rfl))))
theorem row {T w r L L' M d E} {Q : v → Prop} (h : sel T w r = some (L', d)) (e : L' ++ L = M) (g : Eval (EV M E) d Q) :
    ∃ L' d, sel T w r = some (L', d) ∧ Eval (EV (L' ++ L) E) d Q := ⟨L', d, h, e ▸ g⟩

/-! ### Recursive functions -/
/-- the function with name `n` in a group of recursive functions -/
def frec : List (varN × varN × exp) → varN → Option (varN × exp)
  | [], _ => none
  | (f, x, e) :: l, n => match eqS f n with | true => some (x, e) | false => frec l n
theorem frec_eq : ∀ (l : List (varN × varN × exp)) (n : varN), find_recfun n l = frec l n
  | [], n => by simp [find_recfun, frec]
  | (f, x, e) :: l, n => by
    rw [find_recfun, frec, frec_eq l n]
    cases h : eqS f n with
    | true => rw [if_pos ((eqS_iff _ _).1 h)]
    | false => rw [if_neg (eqS_false h)]
/-- the names of the group with their values -/
def recL (E : sem_env v) (funs : List (varN × varN × exp)) : List (varN × v) := funs.map fun p => (p.1, Recclosure E funs p.1)
theorem write_rec_EV (E : sem_env v) (funs : List (varN × varN × exp)) : write_rec funs E E = EV (recL E funs) E := by
  unfold write_rec recL
  suffices ∀ l : List (varN × varN × exp), l.foldr (fun f e => write f.1 (Recclosure E funs f.1) e) E = EV (l.map fun p => (p.1, Recclosure E funs p.1)) E from this funs
  intro l
  induction l with
  | nil => exact (EV_nil E).symm
  | cons p l ih => rw [List.foldr_cons, ih, List.map_cons]; exact EV_write _ _ _ _
/-- a recursive function: its body is proved for every argument; `L` is `recL E funs` with short names for the values -/
theorem recur {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β} {E : sem_env v} {funs : List (varN × varN × exp)} {n x : varN} {e : exp}
    (L : List (varN × v)) (hd : dist (funs.map Prod.fst) = true) (hf : frec funs n = some (x, e)) (hL : recL E funs = L)
    (h : ∀ y w, a y w → Eval (EV ((x, w) :: L) E) e (b (f y))) : Arrow a b f (Recclosure E funs n) := by
  subst hL
  intro y w hw rs po
  have k := h y w hw
  rw [← EV_write, ← write_rec_EV] at k
  -- the variable `n` in an environment that holds only this value
  have q := Eval_Recclosure_ALT a b f (write n (Recclosure E funs n) E) E y funs n x e (dist_ok hd)
    (fun w hw => by have k := h y w hw; rwa [← EV_write, ← write_rec_EV] at k)
    (by simp only [LOOKUP_VAR, lookup_var, write]; cases E.v; simp [nsBind, nsLookup, HOL.ALOOKUP]) (by rw [frec_eq, hf])
  obtain ⟨u, hu, pu⟩ := Aux.M5PartA.varIff.mp q
  have : u = Recclosure E funs n := by simp only [write] at hu; revert hu; cases E.v; simp [nsBind, nsLookup, HOL.ALOOKUP]; exact fun h => h.symm
  subst this
  exact pu y w ⟨rfl, hw⟩ rs po
theorem recurEq {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β} {E : sem_env v} {funs : List (varN × varN × exp)} {n x : varN} {e : exp} {y : α}
    (L : List (varN × v)) (hd : dist (funs.map Prod.fst) = true) (hf : frec funs n = some (x, e)) (hL : recL E funs = L)
    (h : ∀ w, a y w → Eval (EV ((x, w) :: L) E) e (b (f y))) : Arrow (ml_translator.Eq a y) b f (Recclosure E funs n) :=
  recur L hd hf hL fun _ w ⟨k, hw⟩ => k ▸ h w (k ▸ hw)
theorem fnEq {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β} {y : α} {L E n e}
    (h : ∀ w, a y w → Eval (EV ((n, w) :: L) E) e (b (f y))) : Eval (EV L E) (Fun n e) (Arrow (ml_translator.Eq a y) b f) :=
  Eval_Fun_Eq _ _ _ _ _ _ _ fun w hw => EV_write n w L E ▸ h w hw
/-- from every single argument to all of them -/
theorem unEq {α β : Type} {a : α → v → Prop} {b : β → v → Prop} {f : α → β} {w : v} (h : ∀ x, Arrow (ml_translator.Eq a x) b f w) : Arrow a b f w := by
  exact fun x u hu rs po => h x x u ⟨rfl, hu⟩ rs po
/-- the same for a later argument -/
theorem unEq' {α β γ : Type} [Nonempty γ] {a : α → v → Prop} {b : γ → β → v → Prop} {c : β → v → Prop} {f : α → β} {w : v}
    (h : ∀ y, Arrow a (b y) f w) (g : ∀ k u, (∀ y, b y k u) → c k u) : Arrow a c f w := by
  have k : Arrow a (FUN_FORALL b) f w := by rw [← FUN_QUANT_SIMP.2.1]; exact h
  intro y u hu rs po
  obtain ⟨e, t, m, p, z, hd, he, hz⟩ := k y u hu rs po
  exact ⟨e, t, m, p, z, hd, he, g _ _ hz⟩

theorem orE {p q : Prop} {L E a b} (h : Eval (EV L E) a (BOOL p)) (g : ¬p → Eval (EV L E) b (BOOL q)) : Eval (EV L E) (Log Orelse a b) (BOOL (p ∨ q)) := by
  refine Aux.M5PartA.logEval h ?_
  rintro _ rfl
  by_cases hp : p
  · exact .inr ⟨by simp [BOOL_v, do_log, hp, Aux.M5PartA.boolNe], by simp [BOOL, hp]⟩
  · exact .inl ⟨by simp [BOOL_v, do_log, hp], by simpa [hp] using g hp⟩
theorem andE {p q : Prop} {L E a b} (h : Eval (EV L E) a (BOOL p)) (g : p → Eval (EV L E) b (BOOL q)) : Eval (EV L E) (Log Andalso a b) (BOOL (p ∧ q)) := by
  refine Aux.M5PartA.logEval h ?_
  rintro _ rfl
  by_cases hp : p
  · exact .inl ⟨by simp [BOOL_v, do_log, hp], by simpa [hp] using g hp⟩
  · exact .inr ⟨by simp [BOOL_v, do_log, hp, Ne.symm Aux.M5PartA.boolNe], by simp [BOOL, hp]⟩
theorem str {L E} (s : mlstring) : Eval (EV L E) (Lit (StrLit s)) (STRING_TYPE s) := Eval_Val_STRING _ _
theorem num {L E} (n : Nat) : Eval (EV L E) (Lit (IntLit (n : Int))) (NUM n) := Eval_Val_NUM _ _
theorem Eval_n2w64 (env : sem_env v) (x : exp) (n : Nat) (h : Eval env x (NUM n)) : Eval env (App (FromTo IntT (WordT W64)) [x]) (WORD (n2w n : word64)) := by
  have he : (i2w (n : Int) : word64) = n2w n := by simp [i2w, show ¬ (n : Int) < 0 by omega, Aux.M5PartA.numCast]
  rw [← he]; exact Aux.M5PartA.makeWord64 h
/-! Constants: the code has one value, whatever the state is. -/
def Ev (E : sem_env v) (e : exp) (w : v) : Prop := ∀ st : state Unit, evaluate st E [e] = (st, Rval [w])
def EvL (E : sem_env v) (es : List exp) (ws : List v) : Prop := List.Forall₂ (Ev E) es ws
theorem EvL.nil {E} : EvL E [] [] := List.Forall₂.nil
theorem EvL.cons {E e w es ws} (h : Ev E e w) (t : EvL E es ws) : EvL E (e :: es) (w :: ws) := List.Forall₂.cons h t
theorem EvL.app {E es ws es' ws'} (h : EvL E es ws) (g : EvL E es' ws') : EvL E (es ++ es') (ws ++ ws') := by
  induction h with
  | nil => exact g
  | cons a _ i => exact .cons a i
theorem EvL.rev {E es ws} (h : EvL E es ws) : EvL E es.reverse ws.reverse := by
  induction h with
  | nil => exact .nil
  | cons a _ i => simpa using i.app (.cons a .nil)
theorem EvL.run {E es ws} (h : EvL E es ws) : ∀ st : state Unit, evaluate st E es = (st, Rval ws) := by
  induction h with
  | nil => intro st; simp [(evaluate.evaluate_def (φ := Unit)).1]
  | @cons e w es ws a g i =>
    intro st
    cases g with
    | nil => exact a st
    | cons b g' => rw [(evaluate.evaluate_def (φ := Unit)).2.1, a st]; simp [i st, HOL.HD]
theorem evTup {E es ws} (h : EvL E es ws) : Ev E (Con none es) (Conv none ws) := by
  intro st; simp [(evaluate.evaluate_def (φ := Unit)).2.2.2.2.2.1, do_con_check, build_conv, HOL.REVERSE, h.rev.run st]
theorem evCon {E n s es ws a} (h : look E.c n = some (a, s)) (g : EvL E es ws) (l : a = es.length) : Ev E (Con (some n) es) (Conv (some s) ws) := by
  rw [← look_eq] at h
  intro st; subst l; simp [(evaluate.evaluate_def (φ := Unit)).2.2.2.2.2.1, do_con_check, build_conv, HOL.LENGTH, HOL.REVERSE, h, g.rev.run st]
theorem evLit {E l} : Ev E (Lit l) (Litv l) := by intro st; simp [(evaluate.evaluate_def (φ := Unit)).2.2.1]
theorem evVar {E n w} (h : look E.v n = some w) : Ev E (Ident n) w := by
  rw [← look_eq] at h
  intro st; simp [(evaluate.evaluate_def (φ := Unit)).2.2.2.2.2.2.1, h]
theorem evFalse {E : sem_env v} : Ev E (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]) (Boolv False) := by
  intro st
  have a : EvL E [Lit (IntLit 0), Lit (IntLit 0)] [Litv (IntLit 0), Litv (IntLit 0)] := .cons evLit (.cons evLit .nil)
  rw [(evaluate.evaluate_def (φ := Unit)).2.2.2.2.2.2.2.2.1]
  simp [a.run st, HOL.REVERSE, Aux.M5PartA.testApp, do_test, dest_Litv, semanticPrimitives.int_cmp, HOL.int_of_num, list_result]
/-- a long text: Lean's kernel writes out `"…"` as `String.ofList [...]` in one step, but `String.toList` is slow in it -/
theorem lit_eq (l : List Char) (m : List HOL.char) (h : eqL (l.map fun c => HOL.CHR c.toNat) m = true) : implode m = implode (HOL.lit (String.ofList l)) := by
  rw [HOL.lit, String.toList_ofList, (eqL_iff _ _).mp h]
-- `N` is `no_change_refs e`. It is general, so that Lean's kernel needn't compare the two copies of a long code.
/-- a constant that HOL4 introduces with `new_specification` -/
theorem const {E : sem_env v} {e : exp} {P : v → Prop} {w : v} {p : v → Prop} {N : Prop} (h : Eval (EV [] E) e P) (g : Ev E e w)
    (hp : ∀ x, p x = (P x ∧ ∀ refs po, ∃ refs' po', eval_rel (build_state refs po) E e (build_state (HOL.APPEND refs refs') po') x ∧ (N → refs' = []))) :
    P (HOL.Aux.specPick p).1 := by
  have q : p (HOL.Aux.specPick p).1 := (HOL.Aux.specPick p).property ⟨w, by
    rw [hp]
    refine ⟨value h g, fun refs po => ⟨[], po, ⟨rfl, 0, 0, ?_⟩, fun _ => rfl⟩⟩
    have e : HOL.APPEND refs [] = refs := by simp [HOL.APPEND]
    rw [e]; exact g _⟩
  rw [hp] at q; exact q.1

/-- a row of a `match` that no value reaches -/
theorem raiseF {env : sem_env v} {x : exp} {P : v → Prop} (h : False) : Eval env (Raise x) P := h.elim
theorem word8 {env : sem_env v} (w : HOL.word8) : Eval env (Lit (ast.lit.Word8 w)) (WORD w) := by
  apply Aux.M5PartA.litEval
  exact (Aux.M5PartA.word8Eq w _).mpr rfl
/-- `MEM c [a, b, ..]` as the code tests it -/
def memL (c : HOL.char) : List HOL.char → Prop
  | [] => False
  | [x] => c = x
  | x :: y :: l => c = x ∨ memL c (y :: l)
theorem memL_iff (c : HOL.char) : ∀ l, memL c l ↔ c ∈ l
  | [] => by simp [memL]
  | [x] => by simp [memL]
  | x :: y :: l => by rw [memL, memL_iff c (y :: l), List.mem_cons (a := c) (b := x)]
theorem memLit (c : HOL.char) (l : List Char) (m : List HOL.char) (h : eqL (l.map fun c => HOL.CHR c.toNat) m = true) :
    memL c m = HOL.MEM c (HOL.lit (String.ofList l)) := by
  rw [HOL.lit, String.toList_ofList, (eqL_iff _ _).mp h]; exact propext (memL_iff c m)

end Aux.CodeProof
