import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Semantics

noncomputable section
open Classical
namespace Aux.M5PartC
open HOL

variable {α : Type}

theorem lext {a b : llist α} (h : ∀ n, a.rep n = b.rep n) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem nilRep (n : Nat) : (LNIL : llist α).rep n = none := by
  simp [LNIL, llist_abs]

theorem consRep (a : α) (b : llist α) :
    (LCONS a b).rep = fun n => if n = 0 then some a else b.rep (n-1) := by
  unfold LCONS llist_abs
  rw [dif_pos]
  · rfl
  · intro n
    cases n with
    | zero => simp
    | succ n => simpa [llist_rep] using b.ok n

theorem splitLL (l : llist α) : l = LNIL ∨ ∃ a b, l = LCONS a b := by
  cases h : l.rep 0 with
  | none =>
    left
    apply lext
    intro i
    rw [nilRep]
    induction i with
    | zero => exact h
    | succ i ih => exact l.ok i ih
  | some a =>
    refine .inr ⟨a, ⟨fun n => l.rep (n+1), fun n => l.ok (n+1)⟩, lext ?_⟩
    intro n
    cases n <;> simp [consRep, h]

theorem tailCons (a : α) (b : llist α) : THE (LTL (LCONS a b)) = b := by
  simp [LTL, LHD, llist_rep, consRep, THE, llist_abs]
  rw [dif_pos b.ok]

theorem takeCons (a : α) (b : llist α) (n : Nat) :
    LTAKE (n+1) (LCONS a b) = (LTAKE n b).map (a :: ·) := by
  have hh : LHD (LCONS a b) = some a := by simp [LHD, llist_rep, consRep]
  rw [LTAKE, hh, tailCons]
  cases LTAKE n b <;> rfl

theorem finList {l : llist α} (h : LFINITE l) :
    ∃ xs, l = llist.fromList xs := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons a t _ ih =>
    obtain ⟨xs, rfl⟩ := ih
    exact ⟨a :: xs, rfl⟩

theorem roundTrip (xs : List α) : llist.toList (llist.fromList xs) = some xs := by
  have fin : LFINITE (llist.fromList xs) := by
    induction xs with
    | nil => exact .nil
    | cons a t ih => exact .cons a _ ih
  have ex : ∃ n, llength_rel (llist.fromList xs) n := by
    clear fin
    induction xs with
    | nil => exact ⟨0, .nil⟩
    | cons a t ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, .cons a _ _ hn⟩
  have rep (ys : List α) (i : Nat) : (llist.fromList ys).rep i = ys[i]? := by
    induction ys generalizing i with
    | nil => simp [llist.fromList, nilRep]
    | cons a t ih => cases i <;> simp [llist.fromList, consRep, ih]
  have aux {l : llist α} {n : Nat} (h : llength_rel l n) :
      ∃ ys, l = llist.fromList ys ∧ LTAKE n l = some ys := by
    induction h with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons a k t _ ih =>
      obtain ⟨ys, rfl, ht⟩ := ih
      exact ⟨a :: ys, rfl, by rw [takeCons, ht]; rfl⟩
  obtain ⟨ys, he, ht⟩ := aux (Classical.epsilon_spec ex)
  have eq : xs = ys := by
    apply List.ext_getElem?
    intro i
    rw [← rep, ← rep, he]
  subst ys
  simpa [llist.toList, LLENGTH, fin, THE] using ht

def below (x y : llist α) := ∀ n a, x.rep n = some a → y.rep n = some a

theorem belowTake (xs : List α) (y : llist α) :
    below (llist.fromList xs) y ↔ LTAKE xs.length y = some xs := by
  induction xs generalizing y with
  | nil => simp [below, llist.fromList, nilRep, LTAKE]
  | cons a t ih =>
    rcases splitLL y with rfl | ⟨b, z, rfl⟩
    · have h : LHD (LNIL : llist α) = none := nilRep 0
      simp [llist.fromList, LTAKE, h]
      intro hb
      have := hb 0 a (by simp [consRep])
      simp [nilRep] at this
    · rw [List.length_cons, takeCons, llist.fromList]
      constructor
      · intro h
        have e := h 0 a (by simp [consRep])
        simp [consRep] at e
        have ht : below (llist.fromList t) z := by
          intro n x hx
          simpa [consRep] using h (n+1) x (by simpa [consRep] using hx)
        rw [(ih z).mp ht, e]
        rfl
      · cases h : LTAKE t.length z with
        | none => simp
        | some u =>
          simp
          rintro rfl rfl n x hx
          cases n with
          | zero => simpa [consRep] using hx
          | succ n => simpa [consRep] using (ih z).mpr h n x (by simpa [consRep] using hx)

theorem belowList (xs ys : List α) :
    below (llist.fromList xs) (llist.fromList ys) ↔ isPREFIX xs ys := by
  rw [belowTake]
  induction xs generalizing ys with
  | nil => simp [isPREFIX, LTAKE]
  | cons a t ih =>
    cases ys with
    | nil =>
      have h : LHD (LNIL : llist α) = none := nilRep 0
      simp [llist.fromList, isPREFIX, LTAKE, h]
    | cons b u =>
      rw [List.length_cons, llist.fromList, takeCons, isPREFIX, ← ih]
      cases LTAKE t.length (llist.fromList u) <;> simp [eq_comm]

theorem belowIff (x y : llist α) : LPREFIX x y ↔ below x y := by
  unfold LPREFIX
  by_cases hx : LFINITE x
  · obtain ⟨xs, rfl⟩ := finList hx
    rw [roundTrip]
    by_cases hy : LFINITE y
    · obtain ⟨ys, rfl⟩ := finList hy
      rw [roundTrip, belowList]
    · simp [llist.toList, hy, belowTake]
  · simp only [llist.toList, if_neg hx]
    constructor
    · rintro rfl n a h
      exact h
    · intro h
      apply lext
      intro n
      have fin (l : llist α) (i : Nat) (hi : l.rep i = none) : LFINITE l := by
        induction i generalizing l with
        | zero =>
          rcases splitLL l with rfl | ⟨a,t,rfl⟩
          · exact .nil
          simp [consRep] at hi
        | succ i ih =>
          rcases splitLL l with rfl | ⟨a,t,rfl⟩
          · exact .nil
          exact .cons a t (ih t (by simpa [consRep] using hi))
      cases hn : x.rep n with
      | none => exact (hx (fin _ _ hn)).elim
      | some a => exact (h n a hn).symm

theorem lubExists (s : set (llist α)) (hc : lprefix_chain s) : ∃ l, lprefix_lub s l := by
  let P := fun n a => ∃ l, s l ∧ l.rep n = some a
  let f := fun n => if h : ∃ a, P n a then some h.choose else none
  have spec (n a) : f n = some a ↔ P n a := by
    unfold f
    split
    next h =>
      have hp := h.choose_spec
      refine ⟨fun e => Option.some.inj e ▸ hp, ?_⟩
      rintro ⟨l,hl,he⟩
      obtain ⟨m,hm,hm'⟩ := hp
      rcases hc l m hl hm with h | h
      · exact hm'.symm.trans ((belowIff _ _).mp h _ _ he)
      · exact ((belowIff _ _).mp h _ _ hm').symm.trans he
    next h => exact ⟨by simp, fun ha => (h ⟨a,ha⟩).elim⟩
  have ok (n) (hn : f n = none) : f (n+1) = none := by
    cases h : f (n+1) with
    | none => rfl
    | some a =>
      obtain ⟨l,hl,he⟩ := (spec _ _).mp h
      cases e : l.rep n with
      | none => rw [l.ok n e] at he; contradiction
      | some b => rw [(spec n b).mpr ⟨l,hl,e⟩] at hn; contradiction
  refine ⟨⟨f,ok⟩, fun l hl => (belowIff _ _).mpr ?_, fun u hu => (belowIff _ _).mpr ?_⟩
  · exact fun n a he => (spec n a).mpr ⟨l,hl,he⟩
  · intro n a he
    obtain ⟨l,hl,e⟩ := (spec n a).mp he
    exact (belowIff _ _).mp (hu l hl) n a e

end Aux.M5PartC
open semanticPrimitives hiding state

namespace semanticsProps
open HOL mlstring semantics typeSoundInvariants ffi


/- HOL4: Definition state_invariant_def:
  state_invariant st ⇔
  ?ctMap tenvS.
    FRANGE ((SND ∘ SND) o_f ctMap) ⊆ st.type_ids ∧
    type_sound_invariant st.sem_st st.sem_env ctMap tenvS {} st.tenv -/
def state_invariant {φ : Type} (s : semantics.state φ) : Prop :=
  ∃ cm ts, SUBSET (FRANGE (o_f (fun x => x.2.2) cm)) s.type_ids ∧
    type_sound_invariant s.sem_st s.sem_env cm ts EMPTY s.tenv
/- HOL4: Definition extend_with_resource_limit_def:
  extend_with_resource_limit behaviours =
  behaviours ∪
  { Terminate Resource_limit_hit io_list
    | io_list | ∃t l. Terminate t l ∈ behaviours ∧ io_list ≼ l } ∪
  { Terminate Resource_limit_hit io_list
    | io_list | ∃ll. Diverge ll ∈ behaviours ∧ LPREFIX (fromList io_list) ll } -/
def extend_with_resource_limit (b : set behaviour) : set behaviour :=
  UNION (UNION b (fun x => ∃ io, x = Terminate Resource_limit_hit io ∧
    ∃ t l, Terminate t l ∈ b ∧ isPREFIX io l))
    (fun x => ∃ io, x = Terminate Resource_limit_hit io ∧
      ∃ l, Diverge l ∈ b ∧ LPREFIX (llist.fromList io) l)
/- HOL4: Definition extend_with_resource_limit'_def:
  extend_with_resource_limit' precise behaviours =
    if precise then behaviours else
      extend_with_resource_limit behaviours -/
def extend_with_resource_limit' (precise : Prop) (b : set behaviour) :=
  if precise then b else extend_with_resource_limit b
/- HOL4: Definition implements_def:
  implements x y <=>
    (~(Fail IN y) ==> x SUBSET extend_with_resource_limit y) -/
def implements (x y : set behaviour) := Fail ∉ y → SUBSET x (extend_with_resource_limit y)
/- HOL4: Definition implements'_def:
  implements' precise x y ⇔ Fail ∉ y ⇒ x ⊆ extend_with_resource_limit' precise y -/
def implements' (p : Prop) (x y : set behaviour) := Fail ∉ y → SUBSET x (extend_with_resource_limit' p y)
/- HOL4: Definition sem_satisfies_def:
  sem_satisfies s P ⇔ s ≠ {} ∧ ∀b:behaviour. b ∈ s ⇒ P b -/
def sem_satisfies (s : set behaviour) (P : behaviour → Prop) :=
  s ≠ EMPTY ∧ ∀ b ∈ s, P b

/- HOL4: !st env k p k'.
   LENGTH((FST(evaluate_prog_with_clock st env k p)).io_events)
   = LENGTH((FST(evaluate_prog_with_clock st env k' p)).io_events) ==>
   (FST(evaluate_prog_with_clock st env k p)).io_events
    = (FST(evaluate_prog_with_clock st env k' p)).io_events -/
theorem evaluate_prog_events_determ {φ : Type} :
    ∀ (st : semanticPrimitives.state φ) env k p k',
      LENGTH (evaluate_prog_with_clock st env k p).1.io_events =
      LENGTH (evaluate_prog_with_clock st env k' p).1.io_events →
      (evaluate_prog_with_clock st env k p).1.io_events = (evaluate_prog_with_clock st env k' p).1.io_events := by
  intro st env k p k' h
  have aux (x y : List io_event) (he : LENGTH x = LENGTH y) (hp : isPREFIX x y) : x = y := by
    induction x generalizing y with
    | nil => cases y <;> simp_all [LENGTH]
    | cons a t ih =>
      cases y with
      | nil => contradiction
      | cons b u =>
        rw [isPREFIX] at hp
        rw [hp.1, ih u (Nat.succ.inj he) hp.2]
  rcases Nat.le_total k k' with hle | hle
  · exact aux _ _ h (evaluateProps.evaluate_decs_ffi_mono_clock _ _ st env p hle).1
  · exact (aux _ _ h.symm (evaluateProps.evaluate_decs_ffi_mono_clock _ _ st env p hle).1).symm

/- HOL4: lprefix_chain (IMAGE (λk. fromList (FST (evaluate_prog_with_clock st env k prog)).io_events) UNIV) -/
theorem evaluate_prog_io_events_chain {φ : Type} (st : semanticPrimitives.state φ) :
    ∀ env prog, lprefix_chain (IMAGE (fun k => llist.fromList (evaluate_prog_with_clock st env k prog).1.io_events) UNIV) := by
  rintro env p _ _ ⟨i,rfl,_⟩ ⟨j,rfl,_⟩
  rcases Nat.le_total i j with h | h
  · left
    rw [Aux.M5PartC.belowIff, Aux.M5PartC.belowList]
    exact (evaluateProps.evaluate_decs_ffi_mono_clock _ _ st env p h).1
  · right
    rw [Aux.M5PartC.belowIff, Aux.M5PartC.belowList]
    exact (evaluateProps.evaluate_decs_ffi_mono_clock _ _ st env p h).1

/- HOL4: ∀s e p. ∃b. semantics_determ s e p b -/
theorem semantics_determ_total {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) e p, ∃ b, semantics_determ s e p b := by
  intro s e p
  by_cases ht : ∀ k, (evaluate_prog_with_clock s e k p).2 = Rerr (Rabort Rtimeout_error)
  · obtain ⟨l,hl⟩ := Aux.M5PartC.lubExists _ (evaluate_prog_io_events_chain s e p)
    refine ⟨Diverge l, ?_⟩
    rw [semantics_determ]
    exact ⟨fun k => ⟨_, Prod.ext rfl (ht k)⟩,hl⟩
  · obtain ⟨k,hk⟩ := Classical.not_forall.mp ht
    cases he : evaluate_prog_with_clock s e k p with
    | mk f r =>
      rw [he] at hk
      by_cases h : r = Rerr (Rabort Rtype_error)
      · exact ⟨Fail, by rw [semantics_determ]; exact ⟨k, by rw [he]; exact h⟩⟩
      · let oc := match r with
          | Rerr (Rabort (Rffi_error o)) => FFI_outcome o
          | _ => Success
        refine ⟨Terminate oc f.io_events, ?_⟩
        rw [semantics_determ]
        refine ⟨k,f,r,he,?_,rfl,h⟩
        dsimp [oc]
        split <;> simp_all

/- HOL4: ∀s e p. ∃b. semantics_prog s e p b -/
theorem semantics_prog_total {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) e p, ∃ b, semantics_prog s e p b := by
  intro s e p
  obtain ⟨b,h⟩ := semantics_determ_total s e p
  exact ⟨b, s.ptr_eq_oracle, s.eval_oracle, h⟩

/- HOL4: semantics_determ (s with ptr_eq_oracle := po) e p ⊆ semantics_prog s e p -/
theorem semantics_determ_SUBSET_semantics_prog {φ : Type} (s : semanticPrimitives.state φ) :
    ∀ po e p, SUBSET (semantics_determ {s with ptr_eq_oracle := po} e p) (semantics_prog s e p) := by
  exact fun po _ _ _ h => ⟨po, s.eval_oracle, h⟩

/- HOL4: (s with clock := x).ffi = s.ffi -/
theorem with_clock_ffi {φ : Type} (s : semanticPrimitives.state φ) (x : Nat) :
    ({s with clock := x}).ffi = s.ffi := by
  rfl

/- HOL4: ∀s e p b b'.
    semantics_determ s e p b ∧
    semantics_determ s e p b' ⇒
    b = b' -/
theorem semantics_determ_deterministic {φ : Type} :
    ∀ (s : semanticPrimitives.state φ) e p b b', semantics_determ s e p b ∧ semantics_determ s e p b' → b = b' := by
  rintro s e p b b' ⟨hb,hb'⟩
  let run := fun k => evaluate_prog_with_clock s e k p
  let out := fun k =>
    match (run k).2 with
    | Rerr (Rabort Rtype_error) => Fail
    | Rerr (Rabort (Rffi_error o)) => Terminate (FFI_outcome o) (run k).1.io_events
    | _ => Terminate Success (run k).1.io_events
  have stable (i j : Nat) (hi : (run i).2 ≠ Rerr (Rabort Rtimeout_error)) (hij : i ≤ j) :
      run j = run i := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    cases he : evaluate.evaluate_decs {s with clock := i} e p with
    | mk st r =>
      simp only [run, evaluate_prog_with_clock, he] at hi
      have h := evaluateProps.evaluate_decs_add_to_clock {s with clock := i} e p st r d ⟨he,hi⟩
      change evaluate.evaluate_decs {s with clock := i+d} e p = _ at h
      simp only [run, evaluate_prog_with_clock, he,h]
  have classify (a : behaviour) (ha : semantics_determ s e p a) :
      (∃ k, (run k).2 ≠ Rerr (Rabort Rtimeout_error) ∧ out k = a) ∨
      (∃ l, a = Diverge l ∧ (∀ k, (run k).2 = Rerr (Rabort Rtimeout_error)) ∧
        lprefix_lub (IMAGE (fun k => llist.fromList (run k).1.io_events) UNIV) l) := by
    cases a <;> rw [semantics_determ] at ha
    · rename_i l
      exact .inr ⟨l,rfl,fun k => by obtain ⟨_,h⟩ := ha.1 k; exact congrArg Prod.snd h,ha.2⟩
    · obtain ⟨k,f,r,hk,h,rfl,ht⟩ := ha
      refine .inl ⟨k,?_⟩
      change run k = _ at hk
      simp only [out,hk]
      split at h <;> simp_all
    · obtain ⟨k,hk⟩ := ha
      change (run k).2 = _ at hk
      exact .inl ⟨k,by simp [out,hk]⟩
  rcases classify b hb with ⟨i,hi,rfl⟩ | ⟨l,rfl,ht,hl⟩ <;>
    rcases classify b' hb' with ⟨j,hj,rfl⟩ | ⟨m,rfl,hu,hm⟩
  · have h := (stable i (max i j) hi (Nat.le_max_left ..)).symm.trans
      (stable j _ hj (Nat.le_max_right ..))
    simp only [out,h]
  · exact (hi (hu i)).elim
  · exact (hj (ht j)).elim
  · have h := (Aux.M5PartC.belowIff _ _).mp (hl.2 _ hm.1)
    have g := (Aux.M5PartC.belowIff _ _).mp (hm.2 _ hl.1)
    apply congrArg Diverge
    apply Aux.M5PartC.lext
    intro n
    cases he : l.rep n with
    | some a => exact (h n a he).symm
    | none =>
      cases hf : m.rep n with
      | none => rfl
      | some a => exact he.symm.trans (g n a hf)

/- HOL4: semantics_determ s e p (Terminate x y) ⇒
    ¬semantics_determ s e p Fail ∧
    semantics_determ s e p = {Terminate x y} -/
theorem semantics_determ_Terminate_not_Fail {φ : Type} (s : semanticPrimitives.state φ) :
    ∀ e p x y, semantics_determ s e p (Terminate x y) →
      ¬ semantics_determ s e p Fail ∧ semantics_determ s e p = INSERT (Terminate x y) EMPTY := by
  intro e p x y h
  constructor
  · intro hf
    cases semantics_determ_deterministic s e p _ _ ⟨h,hf⟩
  · funext b
    apply propext
    exact ⟨fun hb => .inl (semantics_determ_deterministic s e p _ _ ⟨hb,h⟩),
      fun hb => hb.elim (fun eq => eq.symm ▸ h) False.elim⟩

/- HOL4: semantics_determ s e p (Diverge y) ⇒
    ¬semantics_determ s e p Fail ∧
    semantics_determ s e p = {Diverge y} -/
theorem semantics_determ_Diverge_not_Fail {φ : Type} (s : semanticPrimitives.state φ) :
    ∀ e p y, semantics_determ s e p (Diverge y) →
      ¬ semantics_determ s e p Fail ∧ semantics_determ s e p = INSERT (Diverge y) EMPTY := by
  intro e p y h
  constructor
  · intro hf
    cases semantics_determ_deterministic s e p _ _ ⟨h,hf⟩
  · funext b
    apply propext
    exact ⟨fun hb => .inl (semantics_determ_deterministic s e p _ _ ⟨hb,h⟩),
      fun hb => hb.elim (fun eq => eq.symm ▸ h) False.elim⟩

/- HOL4: ((x with clock := c).clock = c) ∧
   (((x with clock := c) with clock := d) = (x with clock := d)) ∧
   (x with clock := x.clock = x) -/
theorem clock_lemmas {φ : Type} (x : semanticPrimitives.state φ) (c d : Nat) :
    ({x with clock := c}).clock = c ∧ { {x with clock := c} with clock := d } = {x with clock := d} ∧ {x with clock := x.clock} = x := by
  exact ⟨rfl,rfl,rfl⟩

/- HOL4: state_invariant st ⇒
   semantics st prelude inp = Execute bs
   ⇒ bs ≠ ∅ ∧ Fail ∉ bs -/
theorem semantics_deterministic {φ : Type} (st : semantics.state φ) :
    ∀ prel inp bs, state_invariant st → semantics st prel inp = Execute bs → bs ≠ EMPTY ∧ Fail ∉ bs := by
  rintro prel inp bs ⟨cm,ts,hs,ht,he,⟨_,hb⟩,ha,hv⟩ h
  unfold semantics.semantics at h
  split at h
  · contradiction
  next p _ =>
    split at h
    · rename_i hc
      cases h
      obtain ⟨ids,env,hd,ty⟩ := hc
      constructor
      · obtain ⟨b,hb⟩ := semantics_prog_total st.sem_st st.sem_env (prel ++ p)
        intro eq
        rw [eq] at hb
        exact hb
      · intro hf
        refine typeSound.semantics_type_sound _ _ _ _ _ cm ts _ _ _ ⟨hf,ty,ht,he,⟨?_,hb⟩,ha,hv⟩ rfl
        funext x
        apply propext
        refine ⟨fun h => ?_, fun h => False.elim h⟩
        have h' : INTER st.type_ids ids x := ⟨hs x h.2,h.1⟩
        unfold DISJOINT at hd
        rw [hd] at h'
        exact h'
    · contradiction

/- HOL4: x ∈ extend_with_resource_limit y ∧ Fail ∉ y ⇒ x ≠ Fail -/
theorem extend_with_resource_limit_not_fail :
    ∀ x y, x ∈ extend_with_resource_limit y ∧ Fail ∉ y → x ≠ Fail := by
  rintro _ y ⟨h,hf⟩ rfl
  rcases h with (h | ⟨_,h,_⟩) | ⟨_,h,_⟩
  · exact hf h
  · contradiction
  · contradiction

/- HOL4: Terminate Success e ∈ extend_with_resource_limit {Terminate Success io} ⇒
  e = io -/
theorem Terminate_Success_extend_with_resource_limit :
    ∀ e io, Terminate Success e ∈ extend_with_resource_limit (INSERT (Terminate Success io) EMPTY) → e = io := by
  rintro e io (((h | h) | ⟨_,h,_⟩) | ⟨_,h,_⟩)
  · exact (behaviour.Terminate.inj h).2
  · exact h.elim
  · cases h
  · cases h

/- HOL4: (b /\ x <> Fail ==> y = x) ==> b ==> implements {y} {x} -/
theorem implements_intro :
    ∀ (b : Prop) x y, (b ∧ x ≠ Fail → y = x) → b → implements (INSERT y EMPTY) (INSERT x EMPTY) := by
  rintro b x y h hb hf _ (rfl | h')
  · exact .inl (.inl (Or.inl (h ⟨hb, fun e => hf (.inl e.symm)⟩)))
  · exact False.elim h'

/- HOL4: (y = x) ==> implements {y} {x} -/
theorem implements_trivial_intro :
    ∀ y x, y = x → implements (INSERT y EMPTY) (INSERT x EMPTY) := by
  rintro y x rfl
  exact implements_intro True _ _ (fun _ => rfl) trivial

/- HOL4: (b /\ x <> Fail ==> y IN extend_with_resource_limit {x}) ==>
    b ==> implements {y} {x} -/
theorem implements_intro_ext :
    ∀ (b : Prop) x y, (b ∧ x ≠ Fail → y ∈ extend_with_resource_limit (INSERT x EMPTY)) → b → implements (INSERT y EMPTY) (INSERT x EMPTY) := by
  rintro b x y h hb hf _ (rfl | h')
  · exact h ⟨hb, fun e => hf (.inl e.symm)⟩
  · exact False.elim h'

/- HOL4: !xs ys. isPREFIX xs ys ==> LPREFIX (fromList xs) (fromList ys) -/
theorem isPREFIX_IMP_LPREFIX {α : Type} :
    ∀ xs ys : List α, isPREFIX xs ys → LPREFIX (llist.fromList xs) (llist.fromList ys) := by
  intro xs ys
  rw [Aux.M5PartC.belowIff, Aux.M5PartC.belowList]
  exact id

/- HOL4: implements y z ==> implements x y ==> implements x z -/
theorem implements_trans :
    ∀ x y z, implements y z → implements x y → implements x z := by
  intro x y z hy hx hf a ha
  have hs := hy hf
  have hfy : Fail ∉ y :=
    fun h => extend_with_resource_limit_not_fail _ _ ⟨hs _ h,hf⟩ rfl
  have trans (i j k : llist io_event) (h : LPREFIX i j) (g : LPREFIX j k) : LPREFIX i k := by
    simp only [Aux.M5PartC.belowIff] at *
    exact fun n b e => g n b (h n b e)
  rcases hx hfy a ha with (h | ⟨io,rfl,t,l,hl,hp⟩) | ⟨io,rfl,l,hl,hp⟩
  · exact hs _ h
  · rcases hs _ hl with (h | ⟨j,e,t',k,hk,hq⟩) | ⟨j,e,k,hk,hq⟩
    · exact .inl (.inr ⟨io,rfl,t,l,h,hp⟩)
    · cases e
      have h := trans _ _ _ (isPREFIX_IMP_LPREFIX _ _ hp) (isPREFIX_IMP_LPREFIX _ _ hq)
      rw [Aux.M5PartC.belowIff, Aux.M5PartC.belowList] at h
      exact .inl (.inr ⟨io,rfl,t',k,hk,h⟩)
    · cases e
      exact .inr ⟨io,rfl,k,hk,trans _ _ _ (isPREFIX_IMP_LPREFIX _ _ hp) hq⟩
  · rcases hs _ hl with (h | ⟨_,e,_⟩) | ⟨_,e,_⟩
    · exact .inr ⟨io,rfl,l,h,hp⟩
    · contradiction
    · contradiction

/- HOL4: implements' F = implements -/
theorem implements'_F :
    implements' False = implements := by
  funext x y
  simp [implements', implements, extend_with_resource_limit']

/- HOL4: !x y z b.
    implements' b y z /\
    implements' b x y ==>
    implements' b x z -/
theorem implements'_trans :
    ∀ x y z b, implements' b y z ∧ implements' b x y → implements' b x z := by
  rintro x y z b ⟨hy,hx⟩
  by_cases h : b
  · simp only [implements', extend_with_resource_limit', if_pos h] at *
    exact fun hf a ha => hy hf a (hx (fun f => hf (hy hf _ f)) a ha)
  · simp only [implements', extend_with_resource_limit', if_neg h] at *
    exact implements_trans x y z hy hx

/- HOL4: !b b' x y. (b' ==> b) /\ implements' b x y ==> implements' b' x y -/
theorem implements'_strengthen :
    ∀ (b b' : Prop) x y, (b' → b) ∧ implements' b x y → implements' b' x y := by
  rintro b b' x y ⟨h,hx⟩ hf a ha
  have he := hx hf a ha
  unfold extend_with_resource_limit' at *
  split
  · next hb => simpa [h hb] using he
  · split at he
    · exact .inl (.inl he)
    · exact he

/- HOL4: implements' b x y ==> implements x y -/
theorem implements'_IMP_implements :
    ∀ b x y, implements' b x y → implements x y := by
  intro b x y h
  rw [← implements'_F]
  exact implements'_strengthen _ _ _ _ ⟨False.elim,h⟩

/- HOL4: extend_with_resource_limit' b s SUBSET
  extend_with_resource_limit s -/
theorem extend_with_resource_limit'_SUBSET :
    ∀ b s, SUBSET (extend_with_resource_limit' b s) (extend_with_resource_limit s) := by
  intro b s a h
  unfold extend_with_resource_limit' at h
  split at h
  · exact .inl (.inl h)
  · exact h

/- HOL4: s SUBSET t ==>
  extend_with_resource_limit' b s SUBSET extend_with_resource_limit' b t -/
theorem extend_with_resource_limit'_MONO :
    ∀ b s t, SUBSET s t → SUBSET (extend_with_resource_limit' b s) (extend_with_resource_limit' b t) := by
  intro b s t h
  unfold extend_with_resource_limit'
  split
  · exact h
  · rintro a ((hs | ⟨io,e,o,l,hl,hp⟩) | ⟨io,e,l,hl,hp⟩)
    · exact .inl (.inl (h _ hs))
    · exact .inl (.inr ⟨io,e,o,l,h _ hl,hp⟩)
    · exact .inr ⟨io,e,l,h _ hl,hp⟩

end semanticsProps
