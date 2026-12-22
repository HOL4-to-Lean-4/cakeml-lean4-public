import CakeML.Characteristic.Cf
import CakeML.Translator.MlPmatch
import CakeML.Translator.Monadic.MonadBase.MlMonadBase

noncomputable section
open Classical
namespace ml_monad_translatorBase
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfStore


variable {α φ : Type}
/- HOL4: Definition REF_REL_def:
  REF_REL TYPE r x = SEP_EXISTS v. REF r v * &TYPE x v -/
def REF_REL (T : α → v → Prop) (r : v) (x : α) :=
  SEP_EXISTS fun y => STAR (REF r y) (set_sep.cond (T x y))
/- HOL4: Definition REFS_PRED_def:
  REFS_PRED (h,p:'ffi ffi_proj) refs s = (h refs * GC) (st2heap p s) -/
def REFS_PRED (P : (α → hprop) × ffi_proj φ) (x : α) (s : state φ) :=
  STAR (P.1 x) GC (st2heap P.2 s)
/- HOL4: Definition VALID_REFS_PRED_def:
  VALID_REFS_PRED ^H = ?(s : 'ffi state) refs. REFS_PRED H refs s -/
def VALID_REFS_PRED (P : (α → hprop) × ffi_proj φ) := ∃ s x, REFS_PRED P x s
/- HOL4: Definition REFS_PRED_FRAME_def:
  REFS_PRED_FRAME ro (h,p:'ffi ffi_proj) (refs1, s1) (refs2, s2) <=>
    (ro ==> ?refs po. s2 = s1 with <|refs := refs; ptr_eq_oracle := po|>) /\
    s2.next_type_stamp = s1.next_type_stamp /\
    s2.next_exn_stamp = s1.next_exn_stamp /\
    !F. (h refs1 * F) (st2heap p s1) ==> (h refs2 * F * GC) (st2heap p s2) -/
def REFS_PRED_FRAME (ro : Prop) (P : (α → hprop) × ffi_proj φ) (a b : α × state φ) :=
  (ro → ∃ rs po, b.2 = {a.2 with refs := rs, ptr_eq_oracle := po}) ∧
  b.2.next_type_stamp = a.2.next_type_stamp ∧ b.2.next_exn_stamp = a.2.next_exn_stamp ∧
  ∀ F, STAR (P.1 a.1) F (st2heap P.2 a.2) → STAR (STAR (P.1 b.1) F) GC (st2heap P.2 b.2)
/- HOL4: Definition ARRAY_REL_def:
  ARRAY_REL TYPE rv l = SEP_EXISTS av. ARRAY rv av * &LIST_REL TYPE l av -/
def ARRAY_REL (T : α → v → Prop) (r : v) (l : List α) :=
  SEP_EXISTS fun a => STAR (ARRAY r a) (set_sep.cond (LIST_REL T l a))
/- HOL4: Definition RARRAY_def:
  RARRAY rv av = SEP_EXISTS arv. REF rv arv * ARRAY arv av -/
def RARRAY (r : v) (a : List v) := SEP_EXISTS fun x => STAR (REF r x) (ARRAY x a)
/- HOL4: Definition RARRAY_REL_def:
  RARRAY_REL TYPE rv l = SEP_EXISTS av. RARRAY rv av * &LIST_REL TYPE l av -/
def RARRAY_REL (T : α → v → Prop) (r : v) (l : List α) :=
  SEP_EXISTS fun a => STAR (RARRAY r a) (set_sep.cond (LIST_REL T l a))
/- HOL4: Definition RW8ARRAY_def:
  RW8ARRAY rv av = SEP_EXISTS arv. REF rv arv * W8ARRAY arv av -/
def RW8ARRAY (r : v) (a : List word8) := SEP_EXISTS fun x => STAR (REF r x) (W8ARRAY x a)
/- HOL4: Definition RBITARRAY_def:
  RBITARRAY rv bs = SEP_EXISTS ws. RW8ARRAY rv ws * &BITS_BYTES bs ws -/
def RBITARRAY (r : v) (bs : List Prop) :=
  SEP_EXISTS fun ws => STAR (RW8ARRAY r ws) (set_sep.cond (BITS_BYTES bs ws))

/- HOL4: (s with refs := s.refs) = s -/
theorem with_same_refs (s : state φ) : { s with refs := s.refs } = s := by
  rfl

/- HOL4: (s with ffi := s.ffi) = s -/
theorem with_same_ffi (s : state φ) : { s with ffi := s.ffi } = s := by
  rfl

/- HOL4: (s with clock := s.clock) = s -/
theorem with_same_clock (s : state φ) : { s with clock := s.clock } = s := by
  rfl

/- HOL4: st2heap p (s with <|refs := refs; ptr_eq_oracle := po|>) =
  st2heap p (s with refs := refs) -/
theorem st2heap_refs_ptr_eq_oracle (p : ffi_proj φ) (s : state φ) (refs : store v) (po : Nat → Nat → Prop) :
    st2heap p { s with refs := refs, ptr_eq_oracle := po } = st2heap p { s with refs := refs } := by
  rfl

/- HOL4: REFS_PRED H st (s with <|refs := refs; ptr_eq_oracle := po|>) =
  REFS_PRED H st (s with refs := refs) -/
theorem REFS_PRED_refs_ptr_eq_oracle (H : (α → hprop) × ffi_proj φ) (st : α) (s : state φ)
    (refs : store v) (po : Nat → Nat → Prop) :
    REFS_PRED H st { s with refs := refs, ptr_eq_oracle := po } ↔ REFS_PRED H st { s with refs := refs } := by
  rfl

/- HOL4: REFS_PRED_FRAME ro H (refs1,s1)
    (refs2,s2 with <|refs := refs; ptr_eq_oracle := po|>) =
  REFS_PRED_FRAME ro H (refs1,s1) (refs2,s2 with refs := refs) -/
theorem REFS_PRED_FRAME_refs_ptr_eq_oracle (ro : Prop) (H : (α → hprop) × ffi_proj φ)
    (refs1 : α) (s1 : state φ) (refs2 : α) (s2 : state φ) (refs : store v) (po : Nat → Nat → Prop) :
    REFS_PRED_FRAME ro H (refs1, s1) (refs2, { s2 with refs := refs, ptr_eq_oracle := po }) ↔
    REFS_PRED_FRAME ro H (refs1, s1) (refs2, { s2 with refs := refs }) := by
  constructor
  · rintro ⟨h,hr⟩
    refine ⟨fun hr' => ?_,hr⟩
    obtain ⟨rs,q,he⟩ := h hr'
    exact ⟨rs,s2.ptr_eq_oracle,congrArg (fun s : state φ => {s with ptr_eq_oracle := s2.ptr_eq_oracle}) he⟩
  · rintro ⟨h,hr⟩
    refine ⟨fun hr' => ?_,hr⟩
    obtain ⟨rs,q,he⟩ := h hr'
    exact ⟨rs,po,congrArg (fun s : state φ => {s with ptr_eq_oracle := po}) he⟩

/- HOL4: REFS_PRED_FRAME ro H
    (refs1,s1 with <|refs := refs; ptr_eq_oracle := po|>) (refs2,s2) =
  REFS_PRED_FRAME ro H (refs1,s1 with refs := refs) (refs2,s2) -/
theorem REFS_PRED_FRAME_refs_ptr_eq_oracle_input (ro : Prop) (H : (α → hprop) × ffi_proj φ)
    (refs1 : α) (s1 : state φ) (refs2 : α) (s2 : state φ) (refs : store v) (po : Nat → Nat → Prop) :
    REFS_PRED_FRAME ro H (refs1, { s1 with refs := refs, ptr_eq_oracle := po }) (refs2, s2) ↔
    REFS_PRED_FRAME ro H (refs1, { s1 with refs := refs }) (refs2, s2) := by
  rfl

/- HOL4: !H. emp * H = H -/
theorem EMP_STAR_GC : ∀ H : set (set α), STAR emp H = H := by
  intro H
  funext h
  apply propext
  constructor
  · rintro ⟨u, v, hs, hu, hv⟩
    simp [emp] at hu
    subst u
    have heq : v = h := by
      funext x
      have hx := congrFun hs.1 x
      simpa [UNION, EMPTY] using hx
    simpa [heq] using hv
  · intro hh
    refine ⟨EMPTY, h, ?_, rfl, hh⟩
    constructor
    · funext x
      simp [UNION, EMPTY]
    · funext x
      simp [DISJOINT, INTER, EMPTY]

/- HOL4: !h. GC h -/
theorem SAT_GC : ∀ h, GC h := by
  intro h
  exact ⟨fun _ => True, trivial⟩

/- HOL4: !refs1 s1 H refs2 s2.
   REFS_PRED ^H refs1 s1 ==>
   REFS_PRED_FRAME ro H (refs1, s1) (refs2, s2) ==> REFS_PRED H refs2 s2 -/
/- HOL4: REFS_PRED_FRAME ro ^H (refs1, s1) (refs2, s2) ==>
   REFS_PRED_FRAME ro H (refs2, s2) (refs3, s3) ==>
   REFS_PRED_FRAME ro H (refs1, s1) (refs3, s3) -/
end ml_monad_translatorBase

namespace Aux.M5PartD
open HOL set_sep cfHeapsBase ml_monad_translatorBase

theorem swapSplit {s a b : heap} (h : SPLIT s (a,b)) : SPLIT s (b,a) := by
  obtain ⟨he,hd⟩ := h
  constructor
  · rw [← he]; funext x; simp [UNION,or_comm]
  · funext x
    simpa [INTER,and_comm] using congrFun hd x

theorem rotateSplit {s a b u v : heap} (h : SPLIT s (a,b)) (j : SPLIT a (u,v)) :
    SPLIT s (u,UNION v b) ∧ SPLIT (UNION v b) (v,b) := by
  obtain ⟨he,hd⟩ := h
  obtain ⟨hj,hj'⟩ := j
  rw [← hj] at he hd
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · rw [← he]; funext x; simp [UNION,or_assoc]
  · funext x
    have h1 := congrFun hd x
    have h2 := congrFun hj' x
    simp [UNION,INTER,EMPTY] at *
    grind
  · funext x
    have h1 := congrFun hd x
    simp [UNION,INTER,EMPTY] at *
    grind

theorem dropGC {A B : hprop} {s : heap} (h : STAR (STAR A B) GC s) : STAR A GC s := by
  obtain ⟨_,_,ho,⟨_,_,hi,ha,_⟩,_⟩ := h
  exact ⟨_,_,(rotateSplit ho hi).1,ha,SAT_GC _⟩

theorem regroup {A B C : hprop} {s : heap} (h : STAR (STAR A B) C s) :
    STAR A (STAR B C) s := by
  obtain ⟨_,_,ho,⟨_,_,hi,ha,hb⟩,hc⟩ := h
  obtain ⟨h1,h2⟩ := rotateSplit ho hi
  exact ⟨_,_,h1,ha,_,_,h2,hb,hc⟩

theorem regroupBack {A B C : hprop} {s : heap} (h : STAR A (STAR B C) s) :
    STAR (STAR A B) C s := by
  obtain ⟨_,_,ho,ha,_,_,hi,hb,hc⟩ := h
  obtain ⟨h1,h2⟩ := rotateSplit (swapSplit ho) (swapSplit hi)
  exact ⟨_,_,swapSplit h1,⟨_,_,swapSplit h2,ha,hb⟩,hc⟩

end Aux.M5PartD

namespace ml_monad_translatorBase
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfStore Aux.M5PartD
variable {α φ : Type}

theorem REFS_PRED_FRAME_trans (ro : Prop) (H : (α → hprop) × ffi_proj φ)
    (refs1 : α) (s1 : state φ) (refs2 : α) (s2 : state φ) (refs3 : α) (s3 : state φ) :
    REFS_PRED_FRAME ro H (refs1, s1) (refs2, s2) →
    REFS_PRED_FRAME ro H (refs2, s2) (refs3, s3) →
    REFS_PRED_FRAME ro H (refs1, s1) (refs3, s3) := by
  rintro ⟨h1,t1,e1,f1⟩ ⟨h2,t2,e2,f2⟩
  refine ⟨?_,t2.trans t1,e2.trans e1,?_⟩
  · intro hr
    obtain ⟨rs,q,h⟩ := h1 hr
    obtain ⟨ts,p,g⟩ := h2 hr
    exact ⟨ts,p,g.trans (congrArg (fun s : state φ => {s with refs := ts, ptr_eq_oracle := p}) h)⟩
  · intro F hf
    exact dropGC (A := STAR (H.1 refs3) F) (B := GC) (show STAR (STAR (STAR (H.1 refs3) F) GC) GC _ from by
      obtain ⟨a,b,hs,ha,hb⟩ := f2 _ (regroup (f1 F hf))
      exact ⟨a,b,hs,regroupBack ha,hb⟩)

/- HOL4: H s ==> (H * GC) s -/
theorem H_STAR_GC_SAT_IMP (H : hprop) (s : heap) : H s → STAR H GC s := by
  intro hs
  refine ⟨s, EMPTY, ?_, hs, SAT_GC EMPTY⟩
  constructor
  · funext x
    simp [UNION, EMPTY]
  · unfold DISJOINT INTER EMPTY
    funext x
    simp

/- HOL4: !H st s. REFS_PRED_FRAME ro H (st,s) (st,s) -/
theorem REFS_PRED_FRAME_same (ro : Prop) :
    ∀ (H : (α → hprop) × ffi_proj φ) st s, REFS_PRED_FRAME ro H (st, s) (st, s) := by
  intro H st s
  unfold REFS_PRED_FRAME
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro _
    exact ⟨s.refs, s.ptr_eq_oracle, rfl⟩
  · intro F hF
    exact H_STAR_GC_SAT_IMP _ _ hF

/- HOL4: !s n x. x IN (store2heap_aux n s) ==> ?n' v. x = Mem n' v -/
theorem store2heap_aux_Mem : ∀ s n x, x ∈ store2heap_aux n s → ∃ n' v, x = Mem n' v := by
  intro s n x h
  induction s generalizing n x with
  | nil => exact False.elim h
  | cons y ys ih =>
    rw [store2heap_aux] at h
    rcases h with h|h
    · cases h
      exact ⟨n, y, rfl⟩
    · exact ih (n+1) x h

/- HOL4: !s r x n. Mem r x IN (store2heap_aux n s) ==> r < n + LENGTH s -/
theorem store2heap_aux_IN_LENGTH : ∀ s r x n, Mem r x ∈ store2heap_aux n s → r < n + LENGTH s := by
  intro s r x n h
  have hb := Aux.M5PartD.store_bounds s n r x h
  simpa [Nat.add_comm] using hb.2

/- HOL4: !A B. ~A \/ ~B <=> A /\ B ==> F -/
theorem NEG_DISJ_TO_IMP : ∀ A B : Prop, (¬ A ∨ ¬ B) ↔ (A ∧ B → False) := by
  intro A B
  constructor
  · rintro (ha | hb) ⟨ha', hb'⟩
    · exact ha ha'
    · exact hb hb'
  · intro h
    by_cases ha : A
    · right
      intro hb
      exact h ⟨ha, hb⟩
    · exact Or.inl ha

/- HOL4: !n s1 s2. DISJOINT (store2heap_aux n s1) (store2heap_aux (n + LENGTH s1) s2) -/
theorem store2heap_aux_DISJOINT :
    ∀ n s1 s2,
    DISJOINT (store2heap_aux n s1) (store2heap_aux (n + LENGTH s1) s2) := by
  intro n s1 s2
  unfold DISJOINT INTER EMPTY
  funext z
  apply propext
  simp only [iff_false]
  intro hz
  rcases hz with ⟨h1, h2⟩
  obtain ⟨r, x, hz⟩ := store2heap_aux_Mem s1 n z h1
  subst z
  have hb1 := Aux.M5PartD.store_bounds s1 n r x h1
  have hb2 := Aux.M5PartD.store_bounds s2 (n + LENGTH s1) r x h2
  have hlt : r < n + LENGTH s1 := by simpa [Nat.add_comm] using hb1.2
  exact Nat.not_lt_of_ge hb2.1 hlt

/- HOL4: !s1 s2 n. SPLIT (store2heap_aux n (s1 ++ s2))
                 (store2heap_aux n s1, store2heap_aux (n + LENGTH s1) s2) -/
theorem store2heap_aux_SPLIT :
    ∀ s1 s2 n,
    SPLIT (store2heap_aux n (s1 ++ s2)) (store2heap_aux n s1, store2heap_aux (n + LENGTH s1) s2) := by
  intro s1 s2 n
  have hUnion : UNION (store2heap_aux n s1) (store2heap_aux (n + LENGTH s1) s2) =
      store2heap_aux n (s1 ++ s2) := by
    induction s1 generalizing n with
    | nil =>
      funext z
      simp [store2heap_aux, LENGTH, UNION, EMPTY]
    | cons x xs ih =>
      simp only [store2heap_aux, List.cons_append, LENGTH, List.length_cons]
      rw [show n + (xs.length + 1) = (n + 1) + xs.length by omega]
      have ih' := ih (n+1)
      change UNION (store2heap_aux (n+1) xs)
          (store2heap_aux (n+1+xs.length) s2) =
        store2heap_aux (n+1) (xs ++ s2) at ih'
      rw [← ih']
      funext z
      simp [UNION, INSERT, or_assoc]
  exact ⟨hUnion, store2heap_aux_DISJOINT n s1 s2⟩

/- HOL4: DISJOINT (store2heap s1) (store2heap_aux (LENGTH s1) s2) -/
theorem store2heap_DISJOINT (s1 s2 : store v) :
    DISJOINT (store2heap s1) (store2heap_aux (LENGTH s1) s2) := by
  simpa [store2heap] using store2heap_aux_DISJOINT 0 s1 s2

/- HOL4: !s1 s2. SPLIT (store2heap (s1 ++ s2))
                 (store2heap s1, store2heap_aux (LENGTH s1) s2) -/
theorem store2heap_SPLIT :
    ∀ s1 s2,
    SPLIT (store2heap (s1 ++ s2)) (store2heap s1, store2heap_aux (LENGTH s1) s2) := by
  intro s1 s2
  simpa [store2heap] using store2heap_aux_SPLIT s1 s2 0

/- HOL4: SPLIT s1 (s2, s3) ==> SPLIT s2 (u, v) ==> SPLIT s1 (u, v UNION s3) -/
theorem SPLIT_DECOMPOSWAP (s1 s2 s3 u v : set α) :
    SPLIT s1 (s2, s3) → SPLIT s2 (u, v) → SPLIT s1 (u, UNION v s3) := by
  intro h1 h2
  rcases h1 with ⟨he1, hd23⟩
  rcases h2 with ⟨he2, hduv⟩
  have hUnion : UNION u (UNION v s3) = s1 := by
    calc
      UNION u (UNION v s3) = UNION (UNION u v) s3 := by
        funext x
        simp [UNION, or_assoc]
      _ = UNION s2 s3 := by rw [he2]
      _ = s1 := he1
  refine ⟨hUnion, ?_⟩
  unfold DISJOINT INTER EMPTY
  funext x
  apply propext
  simp only [iff_false]
  intro hx
  rcases hx with ⟨hu, hv | hs3⟩
  · have hUV : ¬ (u x ∧ v x) := by
      intro h
      have h' : (u x ∧ v x) = False := by simpa [INTER, EMPTY] using congrFun hduv x
      exact h' ▸ h
    exact hUV ⟨hu, hv⟩
  · have hu2 : s2 x := by
      rw [← congrFun he2 x]
      exact Or.inl hu
    have h23 : ¬ (s2 x ∧ s3 x) := by
      intro h
      have h' : (s2 x ∧ s3 x) = False := by simpa [INTER, EMPTY] using congrFun hd23 x
      exact h' ▸ h
    exact h23 ⟨hu2, hs3⟩

/- HOL4: !H s junk. H (store2heap s) ==> (H * GC) (store2heap (s ++ junk)) -/
theorem STORE_APPEND_JUNK :
    ∀ (H : hprop) s junk,
    H (store2heap s) → STAR H GC (store2heap (s ++ junk)) := by
  intro H s junk h
  exact ⟨_,_,store2heap_SPLIT s junk,h,SAT_GC _⟩

/- HOL4: !f st. SPLIT ((store2heap st.refs) UNION (ffi2heap f st.ffi))
                (store2heap st.refs, ffi2heap f st.ffi) -/
theorem st2heap_SPLIT_FFI :
    ∀ (f : ffi_proj φ) (st : state φ),
    SPLIT (UNION (store2heap st.refs) (ffi2heap f st.ffi)) (store2heap st.refs, ffi2heap f st.ffi) := by
  intro f st
  unfold SPLIT
  constructor
  · rfl
  · unfold DISJOINT INTER EMPTY
    funext z
    apply propext
    simp only [iff_false]
    intro hz
    rcases hz with ⟨hs, hf⟩
    obtain ⟨r, x, hx⟩ := store2heap_aux_Mem st.refs 0 z (by simpa [store2heap] using hs)
    subst z
    exact cfStore.Mem_NOT_IN_ffi2heap r x f st.ffi hf

/- HOL4: !h h1 h2 h3. SPLIT3 h (h1, h2, h3) = SPLIT3 h (h2, h1, h3) -/
theorem SPLIT3_swap12 : ∀ h h1 h2 h3 : set α, SPLIT3 h (h1, h2, h3) ↔ SPLIT3 h (h2, h1, h3) := by
  intro h h1 h2 h3
  have union_swap : UNION h1 h2 = UNION h2 h1 := by
    funext x
    simp [UNION, or_comm]
  have disj_swap : ∀ a b : set α, DISJOINT a b ↔ DISJOINT b a := by
    intro a b
    unfold DISJOINT INTER EMPTY
    constructor <;> intro hh <;> funext x <;> simpa [and_comm] using congrFun hh x
  change (UNION (UNION h1 h2) h3 = h ∧ DISJOINT h1 h2 ∧ DISJOINT h2 h3 ∧ DISJOINT h1 h3) ↔
    (UNION (UNION h2 h1) h3 = h ∧ DISJOINT h2 h1 ∧ DISJOINT h1 h3 ∧ DISJOINT h2 h3)
  constructor
  · rintro ⟨he, h12, h23, h13⟩
    exact ⟨(congrArg (fun t => UNION t h3) union_swap).symm.trans he,
      (disj_swap h1 h2).mp h12, h13, h23⟩
  · rintro ⟨he, h21, h13, h23⟩
    exact ⟨(congrArg (fun t => UNION t h3) union_swap).trans he,
      (disj_swap h2 h1).mp h21, h23, h13⟩

/- HOL4: ∀h h1 h2 h3. SPLIT3 h (h1,h2,h3) ⇒ SPLIT h (h2, h1 ∪ h3) -/
theorem SPLIT_of_SPLIT3_1u3 :
    ∀ h h1 h2 h3 : set α, SPLIT3 h (h1, h2, h3) → SPLIT h (h2, UNION h1 h3) := by
  intro h h1 h2 h3 hs
  rcases hs with ⟨he, hd12, hd23, hd13⟩
  change UNION h2 (UNION h1 h3) = h ∧ DISJOINT h2 (UNION h1 h3)
  constructor
  · funext x
    apply propext
    simp only [UNION]
    rw [← he]
    simp [UNION, or_assoc, or_comm, or_left_comm]
  · change DISJOINT h2 (UNION h1 h3)
    change INTER h1 h2 = EMPTY at hd12
    change INTER h2 h3 = EMPTY at hd23
    change INTER h2 (UNION h1 h3) = EMPTY
    unfold INTER EMPTY at hd12 hd23 ⊢
    funext x
    apply propext
    constructor
    · rintro ⟨h2x, h1x | h3x⟩
      · have hmem : h1 x ∧ h2 x := ⟨h1x, h2x⟩
        rw [congrFun hd12 x] at hmem
        exact hmem.elim
      · have hmem : h2 x ∧ h3 x := ⟨h2x, h3x⟩
        rw [congrFun hd23 x] at hmem
        exact hmem.elim
    · intro hfalse
      exact hfalse.elim

/- HOL4: SPLIT s1 (s2, t3) /\ SPLIT s2 (t1, t2) ==> SPLIT3 s1 (t1, t2, t3) -/
theorem SPLIT2_SPLIT3 (s1 s2 t3 t1 t2 : set α) :
    SPLIT s1 (s2, t3) ∧ SPLIT s2 (t1, t2) → SPLIT3 s1 (t1, t2, t3) := by
  rintro ⟨hs1, hs2⟩
  change UNION s2 t3 = s1 ∧ DISJOINT s2 t3 at hs1
  change UNION t1 t2 = s2 ∧ DISJOINT t1 t2 at hs2
  rcases hs1 with ⟨he1, hd1⟩
  rcases hs2 with ⟨he2, hd2⟩
  have ht1 : SUBSET t1 s2 := by
    intro x hx
    rw [← he2]
    simp [UNION, hx]
  have ht2 : SUBSET t2 s2 := by
    intro x hx
    rw [← he2]
    simp [UNION, hx]
  have disj_mono_left : ∀ a b c : set α, SUBSET a b → DISJOINT b c → DISJOINT a c := by
    intro a b c hab hbc
    change (∀ x, a x → b x) at hab
    change INTER b c = EMPTY at hbc
    change INTER a c = EMPTY
    unfold INTER EMPTY at hbc ⊢
    funext x
    apply propext
    constructor
    · rintro ⟨ha, hc⟩
      have hb := hab x ha
      have hmem : b x ∧ c x := ⟨hb, hc⟩
      rw [congrFun hbc x] at hmem
      exact hmem.elim
    · intro hfalse
      exact hfalse.elim
  have hd2t3 : DISJOINT t2 t3 := disj_mono_left t2 s2 t3 ht2 hd1
  have hd1t3 : DISJOINT t1 t3 := disj_mono_left t1 s2 t3 ht1 hd1
  refine ⟨?_, hd2, hd2t3, hd1t3⟩
  calc
    UNION (UNION t1 t2) t3 = UNION s2 t3 := by rw [he2]
    _ = s1 := he1

/- HOL4: SPLIT s (s1, s2) = SPLIT s (s2, s1) -/
theorem SPLIT_SYM (s s1 s2 : set α) : SPLIT s (s1, s2) ↔ SPLIT s (s2, s1) := by
  have union_swap : UNION s1 s2 = UNION s2 s1 := by
    funext x
    simp [UNION, or_comm]
  have disj_swap : DISJOINT s1 s2 ↔ DISJOINT s2 s1 := by
    unfold DISJOINT INTER EMPTY
    constructor <;> intro hh <;> funext x <;> simpa [and_comm] using congrFun hh x
  change (UNION s1 s2 = s ∧ DISJOINT s1 s2) ↔ (UNION s2 s1 = s ∧ DISJOINT s2 s1)
  constructor
  · rintro ⟨he, hd⟩
    exact ⟨union_swap.symm.trans he, disj_swap.mp hd⟩
  · rintro ⟨he, hd⟩
    exact ⟨union_swap.trans he, disj_swap.mpr hd⟩

/- HOL4: !H p s refs junk. H (st2heap p (s with refs := refs)) ==>
  (H * GC) (st2heap p (s with refs := refs ++ junk)) -/
theorem STATE_APPEND_JUNK :
    ∀ (H : hprop) (p : ffi_proj φ) (s : state φ) refs junk,
    H (st2heap p { s with refs := refs }) → STAR H GC (st2heap p { s with refs := refs ++ junk }) := by
  intro H p s a b h
  have hs := st2heap_SPLIT_FFI p {s with refs := a ++ b}
  have ht := rotateSplit hs (swapSplit (store2heap_SPLIT a b))
  exact ⟨_,_,swapSplit ht.1,h,SAT_GC _⟩

/- HOL4: !a b p s. SPLIT (st2heap p (s with refs := a ++ b))
  ((st2heap p (s with refs := a)), (store2heap_aux (LENGTH a) b)) -/
theorem STATE_SPLIT_REFS :
    ∀ a b (p : ffi_proj φ) (s : state φ),
    SPLIT (st2heap p { s with refs := a ++ b }) (st2heap p { s with refs := a }, store2heap_aux (LENGTH a) b) := by
  intro a b p s
  have hs := st2heap_SPLIT_FFI p {s with refs := a ++ b}
  exact swapSplit (rotateSplit hs (swapSplit (store2heap_SPLIT a b))).1

/- HOL4: !H refs s. REFS_PRED H refs s ==>
              REFS_PRED ^H refs (s with refs := s.refs ++ junk) -/
theorem REFS_PRED_append (junk : store v) :
    ∀ (H : (α → hprop) × ffi_proj φ) refs s,
    REFS_PRED H refs s → REFS_PRED H refs { s with refs := s.refs ++ junk } := by
  intro H x s h
  exact dropGC (STATE_APPEND_JUNK _ H.2 s s.refs junk h : STAR (STAR (H.1 x) GC) GC _)

/- HOL4: ∀H refs s.
     REFS_PRED H refs s ⇒
     !junk.
     REFS_PRED H refs (s with refs := s.refs ⧺ junk) -/
theorem REFS_PRED_qappend :
    ∀ (H : (α → hprop) × ffi_proj φ) refs s,
    REFS_PRED H refs s → ∀ junk, REFS_PRED H refs { s with refs := s.refs ++ junk } := by
  exact fun H x s h j => REFS_PRED_append j H x s h

/- HOL4: !H refs s. REFS_PRED_FRAME ro ^H (refs, s) (refs, s with refs := s.refs ++ junk) -/
theorem REFS_PRED_FRAME_append (ro : Prop) (junk : store v) :
    ∀ (H : (α → hprop) × ffi_proj φ) refs s,
    REFS_PRED_FRAME ro H (refs, s) (refs, { s with refs := s.refs ++ junk }) := by
  intro H x s
  exact ⟨fun _ => ⟨_,_,rfl⟩,rfl,rfl,fun F hf => STATE_APPEND_JUNK _ H.2 s s.refs junk hf⟩

/- HOL4: (l ~~>> rv * H) h ==> Mem l rv IN h -/
theorem HEAP_LOC_MEM : ∀ l rv H h, STAR (cell l rv) H h → Mem l rv ∈ h := by
  intro l rv H h hs
  rcases hs with ⟨u, v, hsplit, hcell, _⟩
  change UNION u v = h ∧ DISJOINT u v at hsplit
  change u = INSERT (Mem l rv) EMPTY at hcell
  have hmem : Mem l rv ∈ u := by
    rw [hcell]
    change (Mem l rv = Mem l rv ∨ False)
    exact Or.inl rfl
  rw [← hsplit.1]
  change u (Mem l rv) ∨ v (Mem l rv)
  exact Or.inl hmem

/- HOL4: (l ~~>> rv * H) (st2heap p s) ==> Mem l rv IN (store2heap s.refs) -/
theorem st2heap_CELL_MEM : ∀ l rv H (p : ffi_proj φ) s,
    STAR (cell l rv) H (st2heap p s) → Mem l rv ∈ store2heap s.refs := by
  intro l rv H p s hs
  have hm := HEAP_LOC_MEM l rv H (st2heap p s) hs
  have hm' : Mem l rv ∈ store2heap s.refs ∨ Mem l rv ∈ ffi2heap p s.ffi := by
    simpa [st2heap, UNION] using hm
  rcases hm' with hm | hm
  · exact hm
  · exact False.elim (cfStore.Mem_NOT_IN_ffi2heap l rv p s.ffi hm)

/- HOL4: (Loc T l ~~> xv * H) (st2heap p s) ==> Mem l (Refv xv) IN (store2heap s.refs) -/
theorem st2heap_REF_MEM : ∀ l xv H (p : ffi_proj φ) s,
    STAR (REF (Loc True l) xv) H (st2heap p s) → Mem l (Refv xv) ∈ store2heap s.refs := by
  intro l xv H p s hs
  rcases hs with ⟨u, w, houter, href, _⟩
  change UNION u w = st2heap p s ∧ DISJOINT u w at houter
  change ∃ k, STAR (set_sep.cond (Loc True l = Loc True k)) (cell k (Refv xv)) u at href
  rcases href with ⟨k, hinner⟩
  rcases hinner with ⟨a, b, hin, hc, hcell⟩
  change UNION a b = u ∧ DISJOINT a b at hin
  change a = EMPTY ∧ Loc True l = Loc True k at hc
  have hloc : l = k := by injection hc.2
  subst k
  change b = INSERT (Mem l (Refv xv)) EMPTY at hcell
  have hb : Mem l (Refv xv) ∈ b := by
    rw [hcell]
    change (Mem l (Refv xv) = Mem l (Refv xv) ∨ False)
    exact Or.inl rfl
  have hu : Mem l (Refv xv) ∈ u := by
    rw [← hin.1]
    change a (Mem l (Refv xv)) ∨ b (Mem l (Refv xv))
    exact Or.inr hb
  have hwhole : Mem l (Refv xv) ∈ st2heap p s := by
    rw [← houter.1]
    change u (Mem l (Refv xv)) ∨ w (Mem l (Refv xv))
    exact Or.inl hu
  have hparts : Mem l (Refv xv) ∈ store2heap s.refs ∨ Mem l (Refv xv) ∈ ffi2heap p s.ffi := by
    simpa [st2heap, UNION] using hwhole
  rcases hparts with hmem | hmem
  · exact hmem
  · exact False.elim (cfStore.Mem_NOT_IN_ffi2heap l (Refv xv) p s.ffi hmem)

/- HOL4: (ARRAY (Loc T l) av * H) (st2heap p s) ==> Mem l (Varray av) IN (store2heap s.refs) -/
theorem st2heap_ARRAY_MEM : ∀ l av H (p : ffi_proj φ) s,
    STAR (ARRAY (Loc True l) av) H (st2heap p s) → Mem l (Varray av) ∈ store2heap s.refs := by
  intro l av H p s hs
  rcases hs with ⟨u, w, houter, href, _⟩
  change UNION u w = st2heap p s ∧ DISJOINT u w at houter
  change ∃ k, STAR (set_sep.cond (Loc True l = Loc True k)) (cell k (Varray av)) u at href
  rcases href with ⟨k, hinner⟩
  rcases hinner with ⟨a, b, hin, hc, hcell⟩
  change UNION a b = u ∧ DISJOINT a b at hin
  change a = EMPTY ∧ Loc True l = Loc True k at hc
  have hloc : l = k := by injection hc.2
  subst k
  change b = INSERT (Mem l (Varray av)) EMPTY at hcell
  have hb : Mem l (Varray av) ∈ b := by
    rw [hcell]
    change (Mem l (Varray av) = Mem l (Varray av) ∨ False)
    exact Or.inl rfl
  have hu : Mem l (Varray av) ∈ u := by
    rw [← hin.1]
    change a (Mem l (Varray av)) ∨ b (Mem l (Varray av))
    exact Or.inr hb
  have hwhole : Mem l (Varray av) ∈ st2heap p s := by
    rw [← houter.1]
    change u (Mem l (Varray av)) ∨ w (Mem l (Varray av))
    exact Or.inl hu
  have hparts : Mem l (Varray av) ∈ store2heap s.refs ∨ Mem l (Varray av) ∈ ffi2heap p s.ffi := by
    simpa [st2heap, UNION] using hwhole
  rcases hparts with hmem | hmem
  · exact hmem
  · exact False.elim (cfStore.Mem_NOT_IN_ffi2heap l (Varray av) p s.ffi hmem)

/- HOL4: !l rv H n s. (l ~~>> rv * H) (store2heap_aux n s) ==>
                Mem l rv IN (store2heap_aux n s) -/
theorem store2heap_aux_LOC_MEM : ∀ l rv H n s,
    STAR (cell l rv) H (store2heap_aux n s) → Mem l rv ∈ store2heap_aux n s := by
  intro l rv H n s hs
  exact HEAP_LOC_MEM l rv H (store2heap_aux n s) hs

/- HOL4: !l rv H s. (l ~~>> rv * H) (store2heap s) ==> Mem l rv IN (store2heap s) -/
theorem store2heap_LOC_MEM : ∀ l rv H s,
    STAR (cell l rv) H (store2heap s) → Mem l rv ∈ store2heap s := by
  intro l rv H s hs
  exact HEAP_LOC_MEM l rv H (store2heap s) hs

/- HOL4: !l s. isPREFIX (TAKE l s) s -/
theorem isPREFIX_TAKE : ∀ l (s : List α), isPREFIX (TAKE l s) s := by
  intro l s
  induction s generalizing l with
  | nil => simp [TAKE, isPREFIX]
  | cons x xs ih =>
    cases l with
    | zero => simp [TAKE, isPREFIX]
    | succ l => simpa [TAKE, isPREFIX] using ih l

/- HOL4: !a1 a2 b1 b2.
     LENGTH a1 = LENGTH a2 ==>
     (isPREFIX (a1 ++ b1) (a2 ++ b2) <=> a2 = a1 /\ isPREFIX b1 b2) -/
theorem isPREFIX_APPEND_EQ : ∀ a1 a2 b1 b2 : List α, LENGTH a1 = LENGTH a2 →
    (isPREFIX (a1 ++ b1) (a2 ++ b2) ↔ a2 = a1 ∧ isPREFIX b1 b2) := by
  intro a1
  induction a1 with
  | nil =>
    intro a2 b1 b2 hlen
    cases a2 <;> simp [LENGTH] at hlen ⊢
  | cons x xs ih =>
    intro a2 b1 b2 hlen
    cases a2 with
    | nil => simp [LENGTH] at hlen
    | cons y ys =>
      have hlen' : LENGTH xs = LENGTH ys := by simpa [LENGTH] using Nat.succ.inj hlen
      change (x = y ∧ isPREFIX (xs ++ b1) (ys ++ b2)) ↔
        (y :: ys = x :: xs ∧ isPREFIX b1 b2)
      constructor
      · rintro ⟨hxy, hpref⟩
        rcases (ih ys b1 b2 hlen').mp hpref with ⟨hys, hbs⟩
        exact ⟨by simp [hxy, hys], hbs⟩
      · rintro ⟨heq, hbs⟩
        rcases List.cons.inj heq with ⟨hyx, hys⟩
        subst x
        subst ys
        exact ⟨rfl, (ih xs b1 b2 hlen').mpr ⟨rfl, hbs⟩⟩

/- HOL4: !l rv H p s. (l ~~>> rv * H) (st2heap p s) ==>
                ?ps. ((ps ++ [rv]) ≼ s.refs) /\ LENGTH ps = l -/
theorem STATE_DECOMPOS_FROM_HPROP : ∀ l rv H (p : ffi_proj φ) s,
    STAR (cell l rv) H (st2heap p s) →
    ∃ ps, isPREFIX (ps ++ [rv]) s.refs ∧ LENGTH ps = l := by
  intro l rv H p s hs
  have hm : Mem l rv ∈ store2heap s.refs := st2heap_CELL_MEM l rv H p s hs
  have hlen : l < LENGTH s.refs := cfStore.store2heap_IN_LENGTH s.refs l rv hm
  have hval : EL l s.refs = rv := cfStore.store2heap_IN_EL s.refs l rv hm
  have htail : isPREFIX [rv] (DROP l s.refs) := by
    rw [cf.DROP_EL_CONS s.refs l hlen, hval]
    simp [isPREFIX]
  have hprefix : isPREFIX (TAKE l s.refs ++ [rv]) (TAKE l s.refs ++ DROP l s.refs) := by
    exact (isPREFIX_APPEND_EQ (TAKE l s.refs) (TAKE l s.refs) [rv] (DROP l s.refs) rfl).2
      ⟨rfl, htail⟩
  have htake : TAKE l s.refs ++ DROP l s.refs = s.refs := by
    simpa [TAKE, DROP] using List.take_append_drop l s.refs
  refine ⟨TAKE l s.refs, ?_, ?_⟩
  · simpa [htake] using hprefix
  · simp [LENGTH, TAKE, Nat.min_eq_left (Nat.le_of_lt hlen)]

/- HOL4: !l xv H p s. (REF (Loc T l) xv * H) (st2heap p s) ==>
                ?ps. ((ps ++ [Refv xv]) ≼ s.refs) /\ LENGTH ps = l -/
theorem STATE_DECOMPOS_FROM_HPROP_REF : ∀ l xv H (p : ffi_proj φ) s,
    STAR (REF (Loc True l) xv) H (st2heap p s) →
    ∃ ps, isPREFIX (ps ++ [Refv xv]) s.refs ∧ LENGTH ps = l := by
  intro l xv H p s hs
  have hm : Mem l (Refv xv) ∈ store2heap s.refs := st2heap_REF_MEM l xv H p s hs
  have hlen : l < LENGTH s.refs := cfStore.store2heap_IN_LENGTH s.refs l (Refv xv) hm
  have hval : EL l s.refs = Refv xv := cfStore.store2heap_IN_EL s.refs l (Refv xv) hm
  have htail : isPREFIX [Refv xv] (DROP l s.refs) := by
    rw [cf.DROP_EL_CONS s.refs l hlen, hval]
    simp [isPREFIX]
  have hprefix : isPREFIX (TAKE l s.refs ++ [Refv xv]) (TAKE l s.refs ++ DROP l s.refs) := by
    exact (isPREFIX_APPEND_EQ (TAKE l s.refs) (TAKE l s.refs) [Refv xv] (DROP l s.refs) rfl).2
      ⟨rfl, htail⟩
  have htake : TAKE l s.refs ++ DROP l s.refs = s.refs := by
    simpa [TAKE, DROP] using List.take_append_drop l s.refs
  refine ⟨TAKE l s.refs, ?_, ?_⟩
  · simpa [htake] using hprefix
  · simp [LENGTH, TAKE, Nat.min_eq_left (Nat.le_of_lt hlen)]

/- HOL4: !l av H p s. (ARRAY (Loc T l) av * H) (st2heap p s) ==>
                ?ps. ((ps ++ [Varray av]) ≼ s.refs) /\ LENGTH ps = l -/
theorem STATE_DECOMPOS_FROM_HPROP_ARRAY : ∀ l av H (p : ffi_proj φ) s,
    STAR (ARRAY (Loc True l) av) H (st2heap p s) →
    ∃ ps, isPREFIX (ps ++ [Varray av]) s.refs ∧ LENGTH ps = l := by
  intro l av H p s hs
  have hm : Mem l (Varray av) ∈ store2heap s.refs := st2heap_ARRAY_MEM l av H p s hs
  have hlen : l < LENGTH s.refs := cfStore.store2heap_IN_LENGTH s.refs l (Varray av) hm
  have hval : EL l s.refs = Varray av := cfStore.store2heap_IN_EL s.refs l (Varray av) hm
  have htail : isPREFIX [Varray av] (DROP l s.refs) := by
    rw [cf.DROP_EL_CONS s.refs l hlen, hval]
    simp [isPREFIX]
  have hprefix : isPREFIX (TAKE l s.refs ++ [Varray av]) (TAKE l s.refs ++ DROP l s.refs) := by
    exact (isPREFIX_APPEND_EQ (TAKE l s.refs) (TAKE l s.refs) [Varray av] (DROP l s.refs) rfl).2
      ⟨rfl, htail⟩
  have htake : TAKE l s.refs ++ DROP l s.refs = s.refs := by
    simpa [TAKE, DROP] using List.take_append_drop l s.refs
  refine ⟨TAKE l s.refs, ?_, ?_⟩
  · simpa [htake] using hprefix
  · simp [LENGTH, TAKE, Nat.min_eq_left (Nat.le_of_lt hlen)]

/- HOL4: !l rv H p s. (l ~~>> rv * H) (st2heap p s) ==>
  !junk. EL l (s.refs ++ junk) = rv -/
theorem STATE_EXTRACT_FROM_HPROP : ∀ l rv H (p : ffi_proj φ) s,
    STAR (cell l rv) H (st2heap p s) → ∀ junk, EL l (s.refs ++ junk) = rv := by
  intro l rv H p s hs junk
  have hm : Mem l rv ∈ store2heap s.refs := st2heap_CELL_MEM l rv H p s hs
  have hlen : l < LENGTH s.refs := cfStore.store2heap_IN_LENGTH s.refs l rv hm
  have hval : EL l s.refs = rv := cfStore.store2heap_IN_EL s.refs l rv hm
  have el_append : ∀ (xs ys : store v) n, n < xs.length → EL n (xs ++ ys) = EL n xs := by
    intro xs
    induction xs with
    | nil => intro ys n hn; simp at hn
    | cons x xs ih =>
      intro ys n hn
      cases n with
      | zero => simp [EL, HD, TL]
      | succ n =>
        have hn' : n < xs.length := Nat.lt_of_succ_lt_succ (by simpa using hn)
        simpa [EL, TL] using ih ys n hn'
  calc
    EL l (s.refs ++ junk) = EL l s.refs := el_append s.refs junk l (by simpa [LENGTH] using hlen)
    _ = rv := hval

/- HOL4: !l xv H p s. ((Loc T l) ~~> xv * H) (st2heap p s) ==>
  !junk. EL l (s.refs ++ junk) = Refv xv -/
theorem STATE_EXTRACT_FROM_HPROP_REF : ∀ l xv H (p : ffi_proj φ) s,
    STAR (REF (Loc True l) xv) H (st2heap p s) → ∀ junk, EL l (s.refs ++ junk) = Refv xv := by
  intro l xv H p s hs junk
  have hm : Mem l (Refv xv) ∈ store2heap s.refs := st2heap_REF_MEM l xv H p s hs
  have hlen : l < LENGTH s.refs := cfStore.store2heap_IN_LENGTH s.refs l (Refv xv) hm
  have hval : EL l s.refs = Refv xv := cfStore.store2heap_IN_EL s.refs l (Refv xv) hm
  have el_append : ∀ (xs ys : store v) n, n < xs.length → EL n (xs ++ ys) = EL n xs := by
    intro xs
    induction xs with
    | nil => intro ys n hn; simp at hn
    | cons x xs ih =>
      intro ys n hn
      cases n with
      | zero => simp [EL, HD, TL]
      | succ n =>
        have hn' : n < xs.length := Nat.lt_of_succ_lt_succ (by simpa using hn)
        simpa [EL, TL] using ih ys n hn'
  calc
    EL l (s.refs ++ junk) = EL l s.refs := el_append s.refs junk l (by simpa [LENGTH] using hlen)
    _ = Refv xv := hval

/- HOL4: !l av H p s. (ARRAY (Loc T l) av * H) (st2heap p s) ==>
  !junk. EL l (s.refs ++ junk) = Varray av -/
theorem STATE_EXTRACT_FROM_HPROP_ARRAY : ∀ l av H (p : ffi_proj φ) s,
    STAR (ARRAY (Loc True l) av) H (st2heap p s) → ∀ junk, EL l (s.refs ++ junk) = Varray av := by
  intro l av H p s hs junk
  have hm : Mem l (Varray av) ∈ store2heap s.refs := st2heap_ARRAY_MEM l av H p s hs
  have hlen : l < LENGTH s.refs := cfStore.store2heap_IN_LENGTH s.refs l (Varray av) hm
  have hval : EL l s.refs = Varray av := cfStore.store2heap_IN_EL s.refs l (Varray av) hm
  have el_append : ∀ (xs ys : store v) n, n < xs.length → EL n (xs ++ ys) = EL n xs := by
    intro xs
    induction xs with
    | nil => intro ys n hn; simp at hn
    | cons x xs ih =>
      intro ys n hn
      cases n with
      | zero => simp [EL, HD, TL]
      | succ n =>
        have hn' : n < xs.length := Nat.lt_of_succ_lt_succ (by simpa using hn)
        simpa [EL, TL] using ih ys n hn'
  calc
    EL l (s.refs ++ junk) = EL l s.refs := el_append s.refs junk l (by simpa [LENGTH] using hlen)
    _ = Varray av := hval

/- HOL4: !s0 x s1. SPLIT3 (store2heap (s0 ++ [x] ++ s1))
                    (store2heap s0, {Mem (LENGTH s0) x},
                     store2heap_aux (LENGTH s0 + 1) s1) -/
theorem SEPARATE_STORE_ELEM_IN_HEAP : ∀ s0 x s1,
    SPLIT3 (store2heap (s0 ++ [x] ++ s1))
      (store2heap s0, INSERT (Mem (LENGTH s0) x) EMPTY, store2heap_aux (LENGTH s0 + 1) s1) := by
  intro a x b
  have h := store2heap_SPLIT (a ++ [x]) b
  simp only [LENGTH,List.length_append,List.length_singleton] at h
  apply SPLIT2_SPLIT3
  refine ⟨h,?_⟩
  simpa [store2heap_aux] using store2heap_SPLIT a [x]

/- HOL4: !l xv s. (l ~~>> xv) s <=> s = {Mem l xv} -/
theorem CELL_HPROP_SAT_EQ : ∀ l rv s, cell l rv s ↔ s = INSERT (Mem l rv) EMPTY := by
  simp [cell, one, INSERT, EMPTY]

/- HOL4: !l xv s. REF (Loc T l) xv s <=> s = {Mem l (Refv xv)} -/
theorem REF_HPROP_SAT_EQ : ∀ l xv s, REF (Loc True l) xv s ↔ s = INSERT (Mem l (Refv xv)) EMPTY := by
  intro l x s
  change (∃ k, STAR (set_sep.cond (Loc True l = Loc True k)) (cell k (Refv x)) s) ↔ _
  constructor
  · rintro ⟨k,a,b,hs,⟨rfl,he⟩,hb⟩
    cases he
    have hh := hs.1
    rw [show UNION EMPTY b = b by funext z; simp [UNION,EMPTY]] at hh
    exact hh.symm.trans ((CELL_HPROP_SAT_EQ ..).mp hb)
  · intro h
    refine ⟨l,EMPTY,s,⟨?_,?_⟩,⟨rfl,rfl⟩,(CELL_HPROP_SAT_EQ ..).mpr h⟩
    · funext x; simp [UNION,EMPTY]
    · funext x; simp [INTER,EMPTY]

/- HOL4: !l av s. ARRAY (Loc T l) av s <=> s = {Mem l (Varray av)} -/
theorem ARRAY_HPROP_SAT_EQ : ∀ l av s, ARRAY (Loc True l) av s ↔ s = INSERT (Mem l (Varray av)) EMPTY := by
  intro l x s
  change (∃ k, STAR (set_sep.cond (Loc True l = Loc True k)) (cell k (Varray x)) s) ↔ _
  constructor
  · rintro ⟨k,a,b,hs,⟨rfl,he⟩,hb⟩
    cases he
    have hh := hs.1
    rw [show UNION EMPTY b = b by funext z; simp [UNION,EMPTY]] at hh
    exact hh.symm.trans ((CELL_HPROP_SAT_EQ ..).mp hb)
  · intro h
    refine ⟨l,EMPTY,s,⟨?_,?_⟩,⟨rfl,rfl⟩,(CELL_HPROP_SAT_EQ ..).mpr h⟩
    · funext x; simp [UNION,EMPTY]
    · funext x; simp [INTER,EMPTY]

/- HOL4: SPLIT s (u, v) ==> (SPLIT s (u, v') <=> v' = v) -/
theorem SPLIT_UNICITY_R (s u v v' : set α) : SPLIT s (u, v) → (SPLIT s (u, v') ↔ v' = v) := by
  intro hs
  change UNION u v = s ∧ DISJOINT u v at hs
  rcases hs with ⟨he, hd⟩
  change INTER u v = EMPTY at hd
  constructor
  · intro hs'
    change UNION u v' = s ∧ DISJOINT u v' at hs'
    rcases hs' with ⟨he', hd'⟩
    change INTER u v' = EMPTY at hd'
    unfold INTER EMPTY at hd hd'
    funext x
    apply propext
    constructor
    · intro hv
      have hnotu : ¬ u x := by
        intro hu
        have hmem : u x ∧ v' x := ⟨hu, hv⟩
        rw [congrFun hd' x] at hmem
        exact hmem.elim
      have hmems : s x := by
        rw [← he']
        exact Or.inr hv
      have hmem : u x ∨ v x := by
        rw [← he] at hmems
        simpa [UNION] using hmems
      rcases hmem with hu | hv'
      · exact (hnotu hu).elim
      · exact hv'
    · intro hv'
      have hnotu : ¬ u x := by
        intro hu
        have hmem : u x ∧ v x := ⟨hu, hv'⟩
        rw [congrFun hd x] at hmem
        exact hmem.elim
      have hmems : s x := by
        rw [← he]
        exact Or.inr hv'
      have hmem : u x ∨ v' x := by
        rw [← he'] at hmems
        simpa [UNION] using hmems
      rcases hmem with hu | hv
      · exact (hnotu hu).elim
      · exact hv
  · intro hv
    subst v'
    exact ⟨he, hd⟩

/- HOL4: DISJOINT s2 s3 ==>
  (s1 UNION s2) DIFF s3 = (s1 DIFF s3) UNION s2 -/
theorem DIFF_UNION_COMM (s2 s3 s1 : set α) :
    DISJOINT s2 s3 → DIFF (UNION s1 s2) s3 = UNION (DIFF s1 s3) s2 := by
  intro hd
  unfold DISJOINT INTER EMPTY at hd
  funext x
  apply propext
  unfold DIFF UNION
  have hnot : ¬ (s2 x ∧ s3 x) := by
    have heq := congrFun hd x
    intro hmem
    exact heq ▸ hmem
  constructor
  · rintro ⟨h1 | h2, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr h2
  · intro h
    rcases h with h1 | h2
    · exact ⟨Or.inl h1.1, h1.2⟩
    · exact ⟨Or.inr h2, fun h3 => hnot ⟨h2, h3⟩⟩

/- HOL4: !p s s0 rv s1 H.
     ((LENGTH s0) ~~>> rv * H) (st2heap p (s with refs := s0 ++ [rv] ++ s1)) <=>
     H ((store2heap s0) UNION
       (store2heap_aux (LENGTH s0 + 1) s1) UNION
       (ffi2heap p s.ffi)) -/
theorem STATE_SAT_CELL_STAR_H_EQ : ∀ (p : ffi_proj φ) (s : state φ) s0 rv s1 H,
    STAR (cell (LENGTH s0) rv) H (st2heap p { s with refs := s0 ++ [rv] ++ s1 }) ↔
    H (UNION (UNION (store2heap s0) (store2heap_aux (LENGTH s0 + 1) s1)) (ffi2heap p s.ffi)) := by
  intro p s a x b H
  have hs := SPLIT_DECOMPOSWAP _ _ _ _ _
    (st2heap_SPLIT_FFI p {s with refs := a ++ [x] ++ b})
    (SPLIT_of_SPLIT3_1u3 _ _ _ _ (SEPARATE_STORE_ELEM_IN_HEAP a x b))
  constructor
  · rintro ⟨u,w,h,hu,hw⟩
    rw [(CELL_HPROP_SAT_EQ ..).mp hu] at h
    rw [← (SPLIT_UNICITY_R _ _ _ _ hs).mp h]
    exact hw
  · exact fun h => ⟨_,_,hs,(CELL_HPROP_SAT_EQ ..).mpr rfl,h⟩

/- HOL4: !p s s0 xv s1 H.
     (Loc T (LENGTH s0) ~~> xv * H)
        (st2heap p (s with refs := s0 ++ [Refv xv] ++ s1)) <=>
     H ((store2heap s0) UNION
        (store2heap_aux (LENGTH s0 + 1) s1) UNION (ffi2heap p s.ffi)) -/
theorem STATE_SAT_REF_STAR_H_EQ : ∀ (p : ffi_proj φ) (s : state φ) s0 xv s1 H,
    STAR (REF (Loc True (LENGTH s0)) xv) H (st2heap p { s with refs := s0 ++ [Refv xv] ++ s1 }) ↔
    H (UNION (UNION (store2heap s0) (store2heap_aux (LENGTH s0 + 1) s1)) (ffi2heap p s.ffi)) := by
  intro p s a x b H
  have he : ∀ z, REF (Loc True (LENGTH a)) z = cell (LENGTH a) (Refv z) := by
    intro z; funext u; exact propext ((REF_HPROP_SAT_EQ ..).trans (CELL_HPROP_SAT_EQ ..).symm)
  rw [he,STATE_SAT_CELL_STAR_H_EQ]

/- HOL4: !p s s0 av s1 H.
     (ARRAY (Loc T (LENGTH s0)) av * H)
        (st2heap p (s with refs := s0 ++ [Varray av] ++ s1)) <=>
     H ((store2heap s0) UNION
        (store2heap_aux (LENGTH s0 + 1) s1) UNION (ffi2heap p s.ffi)) -/
theorem STATE_SAT_ARRAY_STAR_H_EQ : ∀ (p : ffi_proj φ) (s : state φ) s0 av s1 H,
    STAR (ARRAY (Loc True (LENGTH s0)) av) H (st2heap p { s with refs := s0 ++ [Varray av] ++ s1 }) ↔
    H (UNION (UNION (store2heap s0) (store2heap_aux (LENGTH s0 + 1) s1)) (ffi2heap p s.ffi)) := by
  intro p s a x b H
  have he : ∀ z, ARRAY (Loc True (LENGTH a)) z = cell (LENGTH a) (Varray z) := by
    intro z; funext u; exact propext ((ARRAY_HPROP_SAT_EQ ..).trans (CELL_HPROP_SAT_EQ ..).symm)
  rw [he,STATE_SAT_CELL_STAR_H_EQ]

/- HOL4: (l ~~>> rv * H) (st2heap p s) ==> (l ~~>> rv' * H)
    (st2heap p (s with refs := (LUPDATE rv' l s.refs))) -/
theorem STATE_UPDATE_HPROP_CELL : ∀ l rv H (p : ffi_proj φ) s rv',
    STAR (cell l rv) H (st2heap p s) →
    STAR (cell l rv') H (st2heap p { s with refs := LUPDATE rv' l s.refs }) := by
  intro l x H p s y h
  obtain ⟨a,ha,rfl⟩ := STATE_DECOMPOS_FROM_HPROP l x H p s h
  have aux : ∀ u w : store v, isPREFIX u w → ∃ b, w = u ++ b := by
    intro u
    induction u with
    | nil => intro w _; exact ⟨w,rfl⟩
    | cons z u ih =>
      rintro (_ | ⟨r,w⟩) hp
      · contradiction
      rw [isPREFIX] at hp
      obtain ⟨b,rfl⟩ := ih w hp.2
      exact ⟨b,by rw [hp.1]; rfl⟩
  obtain ⟨b,hb⟩ := aux _ _ ha
  have upd : LUPDATE y (LENGTH a) (a ++ [x] ++ b) = a ++ [y] ++ b := by
    clear ha hb h
    induction a <;> simp_all [LUPDATE,LENGTH]
  rw [hb,upd,STATE_SAT_CELL_STAR_H_EQ]
  apply (STATE_SAT_CELL_STAR_H_EQ p s a x b H).mp
  rw [← hb]
  exact h

/- HOL4: (Loc T l ~~> xv * H) (st2heap p s) ==> (Loc T l ~~> xv' * H)
     (st2heap p (s with refs := (LUPDATE (Refv xv') l s.refs))) -/
theorem STATE_UPDATE_HPROP_REF : ∀ l xv H (p : ffi_proj φ) s xv',
    STAR (REF (Loc True l) xv) H (st2heap p s) →
    STAR (REF (Loc True l) xv') H (st2heap p { s with refs := LUPDATE (Refv xv') l s.refs }) := by
  intro l x H p s y
  have he : ∀ z, REF (Loc True l) z = cell l (Refv z) := by
    intro z; funext u; exact propext ((REF_HPROP_SAT_EQ ..).trans (CELL_HPROP_SAT_EQ ..).symm)
  rw [he,he]
  exact STATE_UPDATE_HPROP_CELL _ _ _ _ _ _

/- HOL4: (ARRAY (Loc T l) av * H) (st2heap p s) ==> (ARRAY (Loc T l) av' * H)
     (st2heap p (s with refs := (LUPDATE (Varray av') l s.refs))) -/
theorem STATE_UPDATE_HPROP_ARRAY : ∀ l av H (p : ffi_proj φ) s av',
    STAR (ARRAY (Loc True l) av) H (st2heap p s) →
    STAR (ARRAY (Loc True l) av') H (st2heap p { s with refs := LUPDATE (Varray av') l s.refs }) := by
  intro l x H p s y
  have he : ∀ z, ARRAY (Loc True l) z = cell l (Varray z) := by
    intro z; funext u; exact propext ((ARRAY_HPROP_SAT_EQ ..).trans (CELL_HPROP_SAT_EQ ..).symm)
  rw [he,he]
  exact STATE_UPDATE_HPROP_CELL _ _ _ _ _ _

/- HOL4: RARRAY (Loc T l) av s <=>
  ?l'. s = {Mem l' (Varray av); Mem l (Refv (Loc T l'))} -/
theorem RARRAY_HPROP_SAT_EQ (l : Nat) (av : List v) (s : heap) :
    RARRAY (Loc True l) av s ↔
    ∃ l', s = INSERT (Mem l' (Varray av)) (INSERT (Mem l (Refv (Loc True l'))) EMPTY) := by
  constructor
  · rintro ⟨x,u,w,hs,hu,k,a,b,hi,⟨ha,he⟩,hb⟩
    subst x
    have hw : ARRAY (Loc True k) av w := ⟨k,a,b,hi,⟨ha,rfl⟩,hb⟩
    have eq := hs.1
    rw [(REF_HPROP_SAT_EQ ..).mp hu,(ARRAY_HPROP_SAT_EQ ..).mp hw] at eq
    refine ⟨k,eq.symm.trans ?_⟩
    funext z; simp [UNION,INSERT,EMPTY,or_comm]
  · rintro ⟨k,rfl⟩
    refine ⟨Loc True k,_,_,⟨?_,?_⟩,(REF_HPROP_SAT_EQ ..).mpr rfl,(ARRAY_HPROP_SAT_EQ ..).mpr rfl⟩
    · funext z; simp [UNION,INSERT,EMPTY,or_comm]
    · funext z; simp [INTER,INSERT,EMPTY]; grind

/- HOL4: !A B s. (A * B * GC) s ==> (A * GC) s -/
theorem GC_ABSORB_L : ∀ A B s, STAR (STAR A B) GC s → STAR A GC s := by
  intro A B s hs
  obtain ⟨u, v, houter, hAB, hGC⟩ := hs
  obtain ⟨a, b, hinner, hA, hB⟩ := hAB
  refine ⟨a, UNION b v, SPLIT_DECOMPOSWAP s u v a b houter hinner, hA, ?_⟩
  exact SAT_GC (UNION b v)

theorem REFS_PRED_FRAME_imp (ro : Prop) :
    ∀ refs1 s1 (H : (α → hprop) × ffi_proj φ) refs2 s2,
    REFS_PRED H refs1 s1 → REFS_PRED_FRAME ro H (refs1, s1) (refs2, s2) → REFS_PRED H refs2 s2 := by
  intro refs1 s1 H refs2 s2 hpred hframe
  unfold REFS_PRED at hpred ⊢
  exact GC_ABSORB_L _ _ _ (hframe.2.2.2 GC hpred)

/- HOL4: SPLIT (st2heap ffi (s with refs := s.refs ++ junk))
        (st2heap ffi s, store2heap_aux (LENGTH s.refs) junk) -/
theorem st2heap_SPLIT (ffi : ffi_proj φ) (s : state φ) (junk : store v) :
    SPLIT (st2heap ffi { s with refs := s.refs ++ junk })
      (st2heap ffi s, store2heap_aux (LENGTH s.refs) junk) := by
  exact STATE_SPLIT_REFS s.refs junk ffi s

/- HOL4: REFS_PRED_FRAME ro H (n_st,s1 with refs := s1.refs ⧺ junk) (st2,s2) ==>
  REFS_PRED_FRAME ro H (n_st,s1) (st2,s2) -/
theorem REFS_PRED_FRAME_remove_junk (ro : Prop) (H : (α → hprop) × ffi_proj φ)
    (n_st : α) (s1 : state φ) (junk : store v) (st2 : α) (s2 : state φ) :
    REFS_PRED_FRAME ro H (n_st, { s1 with refs := s1.refs ++ junk }) (st2,s2) →
    REFS_PRED_FRAME ro H (n_st,s1) (st2,s2) := by
  intro h
  exact REFS_PRED_FRAME_trans ro H _ _ _ _ _ _ (REFS_PRED_FRAME_append ro junk H n_st s1) h

end ml_monad_translatorBase
