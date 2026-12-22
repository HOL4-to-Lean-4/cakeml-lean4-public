import CakeML.Translator.MlTranslator
import CakeML.Characteristic.CfHeapsBase
import CakeML.Characteristic.CfStore
import CakeML.Prelude.Numerals

noncomputable section
open Classical
namespace cfLetAuto
open HOL cfHeapsBase set_sep semanticPrimitives mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀s. HEAP_FROM_STATE s ⇔ ∃f st. s = st2heap f st -/
def HEAP_FROM_STATE (s : heap) := ∃ (p : ffi_proj cfFFIType.ffi), ∃ st, s = cfStore.st2heap p st
/- HOL4: ∀s. VALID_HEAP s ⇔ ∃f st. s ⊆ st2heap f st -/
def VALID_HEAP (s : heap) := ∃ (p : ffi_proj cfFFIType.ffi), ∃ st, SUBSET s (cfStore.st2heap p st)
/- HOL4: ∀H1 H2 PF. HPROP_INJ H1 H2 PF ⇔ ∀s. VALID_HEAP s ⇒ ∀G1 G2. (H1 * G1) s ⇒ ((H2 * G2) s ⇔ (&PF * H1 * G2) s) -/
def HPROP_INJ (h k : hprop) (p : Prop) := ∀ s, VALID_HEAP s → ∀ g t, STAR h g s → (STAR k t s ↔ STAR (cond p) (STAR h t) s)
/- HOL4: ∀A. InjectiveRel A ⇔ ∀x1 y1 x2 y2. A x1 y1 ∧ A x2 y2 ⇒ (x1 = x2 ⇔ y1 = y2) -/
def InjectiveRel (a : α → β → Prop) := ∀ x y z w, a x y ∧ a z w → (x = z ↔ y = w)


open ml_translator hiding Eq And

/- HOL4: !(x:num) (y:num).(&x) + &y = &(x+y) -/
theorem INT_OF_NUM_ADD : ∀ x y : Nat, int_of_num x + int_of_num y = int_of_num (x + y) := by
  simp [int_of_num]

/- HOL4: !(x:num) (y:num).(&x) * &y = &(x*y) -/
theorem INT_OF_NUM_TIMES : ∀ x y : Nat, int_of_num x * int_of_num y = int_of_num (x * y) := by
  simp [int_of_num]

/- HOL4: !(x:num) (y:num). (&x <= (&y):int) = (x <= y) -/
theorem INT_OF_NUM_LE : ∀ x y : Nat, int_of_num x ≤ int_of_num y ↔ x ≤ y := by
  intros; unfold int_of_num; omega

/- HOL4: !(x:num) (y:num). (&x < (&y):int) = (x < y) -/
theorem INT_OF_NUM_LESS : ∀ x y : Nat, int_of_num x < int_of_num y ↔ x < y := by
  intros; unfold int_of_num; omega

/- HOL4: !(x:num) (y:num). (&x >= (&y):int) = (x >= y) -/
theorem INT_OF_NUM_GE : ∀ x y : Nat, int_of_num x ≥ int_of_num y ↔ x ≥ y := by
  intros; unfold int_of_num; omega

/- HOL4: !(x:num) (y:num). (&x > (&y):int) = (x > y) -/
theorem INT_OF_NUM_GREAT : ∀ x y : Nat, int_of_num x > int_of_num y ↔ x > y := by
  intros; unfold int_of_num; omega

/- HOL4: !(x:num) (y:num). (&x = (&y):int) = (x = y) -/
theorem INT_OF_NUM_EQ : ∀ x y : Nat, int_of_num x = int_of_num y ↔ x = y := by
  intros; unfold int_of_num; omega

/- HOL4: !(x:num) (y:num) (z:num). (&x - (&y):int = &z) <=> (x - y = z) /\ y <= x -/
theorem INT_OF_NUM_SUBS :
    ∀ x y z : Nat, int_of_num x - int_of_num y = int_of_num z ↔ x - y = z ∧ y ≤ x := by
  intros; unfold int_of_num; omega

/- HOL4: !(x:num) (y:num). y <= x ==> (&x - (&y):int = &(x - y)) -/
theorem INT_OF_NUM_SUBS_2 :
    ∀ x y : Nat, y ≤ x → int_of_num x - int_of_num y = int_of_num (x - y) := by
  intros; unfold int_of_num; omega

/- HOL4: SPLIT s (u, v) ==> u SUBSET s /\ v SUBSET s -/
theorem SPLIT_SUBSET (s u v : set α) : SPLIT s (u, v) → SUBSET u s ∧ SUBSET v s := by
  rintro ⟨e, _⟩
  change UNION u v = s at e
  subst s
  exact ⟨fun _ h => Or.inl h, fun _ h => Or.inr h⟩

/- HOL4: VALID_HEAP s1 ==> s2 SUBSET s1 ==> VALID_HEAP s2 -/
theorem VALID_HEAP_SUBSET (s1 s2 : heap) : VALID_HEAP s1 → SUBSET s2 s1 → VALID_HEAP s2 := by
  rintro ⟨p,st,h⟩ g
  exact ⟨p,st,fun x hx => h x (g x hx)⟩

/- HOL4: ((&A * H) s <=> A /\ H s) /\ ((H * &A) s <=> H s /\ A) /\ ((H * &A * H') s <=> (H * H') s /\ A) -/
theorem HCOND_EXTRACT (A : Prop) (H H' : set (set α)) (s : set α) :
    (STAR (set_sep.cond A) H s ↔ A ∧ H s) ∧
    (STAR H (set_sep.cond A) s ↔ H s ∧ A) ∧
    (STAR H (STAR (set_sep.cond A) H') s ↔ STAR H H' s ∧ A) := by
  have left (K : set (set α)) (u : set α) : STAR (set_sep.cond A) K u ↔ A ∧ K u := by
    constructor
    · rintro ⟨a,b,⟨e,_⟩,⟨rfl,h⟩,k⟩
      have : b = u := by funext x; simpa [UNION, EMPTY] using congrFun e x
      exact ⟨h,this ▸ k⟩
    · rintro ⟨h,k⟩
      exact ⟨EMPTY,u,⟨by funext x; simp [UNION, EMPTY],by unfold DISJOINT; funext x; simp [INTER, EMPTY]⟩,⟨rfl,h⟩,k⟩
  refine ⟨left H s, ?_, ?_⟩
  · constructor
    · rintro ⟨a,b,⟨e,_⟩,k,⟨rfl,h⟩⟩
      have : a = s := by funext x; simpa [UNION, EMPTY] using congrFun e x
      exact ⟨this ▸ k,h⟩
    · rintro ⟨k,h⟩
      exact ⟨s,EMPTY,⟨by funext x; simp [UNION, EMPTY],by unfold DISJOINT; funext x; simp [INTER, EMPTY]⟩,k,⟨rfl,h⟩⟩
  · constructor
    · rintro ⟨a,b,e,k,g⟩
      exact ⟨⟨a,b,e,k,((left H' b).mp g).2⟩,((left H' b).mp g).1⟩
    · rintro ⟨⟨a,b,e,k,g⟩,h⟩
      exact ⟨a,b,e,k,(left H' b).mpr ⟨h,g⟩⟩

/- HOL4: !s l xv H. (l ~~>> xv * H) s ==> Mem l xv IN s -/
theorem PTR_MEM_LEM : ∀ s l xv H, STAR (cell l xv) H s → Mem l xv ∈ s := by
  rintro s l xv H ⟨a,b,e,rfl,_⟩
  exact (SPLIT_SUBSET _ _ _ e).1 _ (Or.inl rfl)

/- HOL4: !s s' H. s SUBSET s' ==> H s ==> (H * GC) s' -/
theorem HEAP_SUBSET_GC : ∀ s s' (H : hprop), SUBSET s s' → H s → STAR H GC s' := by
  intro s t H h g
  refine ⟨s,DIFF t s,⟨?_,?_⟩,g,fun _ => True,trivial⟩
  · change UNION s (DIFF t s) = t
    funext x
    apply propext
    exact ⟨fun e => e.elim (h x) And.left, fun ht => by
      by_cases hs : s x
      · exact Or.inl hs
      · exact Or.inr ⟨ht,hs⟩⟩
  · unfold DISJOINT; funext x; simp [INTER, DIFF, EMPTY, ← and_assoc]; exact fun a _ => a

/- HOL4: !s. HEAP_FROM_STATE s ==> !l xv xv' H H'. (l ~~>> xv * H) s /\ (l ~~>> xv' * H') s ==> xv' = xv -/
theorem UNIQUE_PTRS_HFS :
    ∀ s, HEAP_FROM_STATE s → ∀ l xv xv' H H',
      STAR (cell l xv) H s ∧ STAR (cell l xv') H' s → xv' = xv := by
  rintro s ⟨p,st,rfl⟩ l x y H K ⟨a,b⟩
  have ha := PTR_MEM_LEM _ _ _ _ a
  have hb := PTR_MEM_LEM _ _ _ _ b
  exact cfStore.store2heap_IN_unique_key st.refs l y
    (Or.resolve_right hb (cfStore.Mem_NOT_IN_ffi2heap _ _ _ _)) x
    (Or.resolve_right ha (cfStore.Mem_NOT_IN_ffi2heap _ _ _ _))

/- HOL4: !s. VALID_HEAP s ==> !l xv xv' H H'. (l ~~>> xv * H) s /\ (l ~~>> xv' * H') s ==> xv' = xv -/
theorem UNIQUE_PTRS :
    ∀ s, VALID_HEAP s → ∀ l xv xv' H H',
      STAR (cell l xv) H s ∧ STAR (cell l xv') H' s → xv' = xv := by
  rintro s ⟨p,st,h⟩ l x y H K ⟨⟨a,b,e,hx,_⟩,⟨c,d,f,hy,_⟩⟩
  apply UNIQUE_PTRS_HFS _ ⟨p,st,rfl⟩ l x y GC GC
  exact ⟨HEAP_SUBSET_GC a _ _ (fun i hi => h i ((SPLIT_SUBSET _ _ _ e).1 i hi)) hx,
    HEAP_SUBSET_GC c _ _ (fun i hi => h i ((SPLIT_SUBSET _ _ _ f).1 i hi)) hy⟩

/- HOL4: !l xv H s. (REF (Loc T l) xv * H) s ==> Mem l (Refv xv) IN s -/
theorem PTR_IN_HEAP :
    ∀ l xv H s, STAR (REF (Loc True l) xv) H s → Mem l (Refv xv) ∈ s := by
  rintro l x H s ⟨a,b,e,⟨i,h⟩,g⟩
  obtain ⟨eq,hx⟩ := (HCOND_EXTRACT _ _ H a).1.mp h
  cases eq
  exact PTR_MEM_LEM s l _ H ⟨a,b,e,hx,g⟩

/- HOL4: !l xv xv'. HPROP_INJ (l ~~>> xv) (l ~~>> xv') (xv' = xv) -/
theorem PTR_HPROP_INJ : ∀ l xv xv', HPROP_INJ (cell l xv) (cell l xv') (xv' = xv) := by
  intro l x y s hs g t h
  rw [(HCOND_EXTRACT _ _ g s).1]
  constructor
  · intro hy
    have e := UNIQUE_PTRS s hs l x y g t ⟨h,hy⟩
    subst y
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h'⟩
    exact h'

/- HOL4: !s r xv xv' H H'. VALID_HEAP s ==> (r ~~> xv * H) s /\ (r ~~> xv' * H') s ==> xv' = xv -/
theorem UNIQUE_REFS :
    ∀ s r x x' H H', VALID_HEAP s →
      STAR (REF r x) H s ∧ STAR (REF r x') H' s → x' = x := by
  rintro s r x y H K hs ⟨⟨a,b,e,⟨i,h⟩,g⟩,⟨c,d,f,⟨j,k⟩,t⟩⟩
  obtain ⟨rfl,hx⟩ := (HCOND_EXTRACT _ _ H a).1.mp h
  obtain ⟨eq,hy⟩ := (HCOND_EXTRACT _ _ K c).1.mp k
  cases eq
  have ne := UNIQUE_PTRS s hs i (Refv x) (Refv y) H K
    ⟨⟨a,b,e,hx,g⟩,⟨c,d,f,hy,t⟩⟩
  cases ne
  rfl

/- HOL4: !s a av av' H H'. VALID_HEAP s ==> (ARRAY a av * H) s /\ (ARRAY a av' * H') s ==> av' = av -/
theorem UNIQUE_ARRAYS :
    ∀ s r x x' H H', VALID_HEAP s →
      STAR (ARRAY r x) H s ∧ STAR (ARRAY r x') H' s → x' = x := by
  rintro s r x y H K hs ⟨⟨a,b,e,⟨i,h⟩,g⟩,⟨c,d,f,⟨j,k⟩,t⟩⟩
  obtain ⟨rfl,hx⟩ := (HCOND_EXTRACT _ _ H a).1.mp h
  obtain ⟨eq,hy⟩ := (HCOND_EXTRACT _ _ K c).1.mp k
  cases eq
  have ne := UNIQUE_PTRS s hs i (Varray x) (Varray y) H K
    ⟨⟨a,b,e,hx,g⟩,⟨c,d,f,hy,t⟩⟩
  cases ne
  rfl

/- HOL4: !s a av av' H H'. VALID_HEAP s ==> (W8ARRAY a av * H) s /\ (W8ARRAY a av' * H') s ==> av' = av -/
theorem UNIQUE_W8ARRAYS :
    ∀ s r x x' H H', VALID_HEAP s →
      STAR (W8ARRAY r x) H s ∧ STAR (W8ARRAY r x') H' s → x' = x := by
  rintro s r x y H K hs ⟨⟨a,b,e,⟨i,h⟩,g⟩,⟨c,d,f,⟨j,k⟩,t⟩⟩
  obtain ⟨rfl,hx⟩ := (HCOND_EXTRACT _ _ H a).1.mp h
  obtain ⟨eq,hy⟩ := (HCOND_EXTRACT _ _ K c).1.mp k
  cases eq
  have ne := UNIQUE_PTRS s hs i (W8array x) (W8array y) H K
    ⟨⟨a,b,e,hx,g⟩,⟨c,d,f,hy,t⟩⟩
  cases ne
  rfl

/- HOL4: !r xv xv'. HPROP_INJ (REF r xv) (REF r xv') (xv' = xv) -/
theorem REF_HPROP_INJ : ∀ r x x', HPROP_INJ (REF r x) (REF r x') (x' = x) := by
  intro r x y s hs g t h
  rw [(HCOND_EXTRACT _ _ g s).1]
  constructor
  · intro hy
    have e := UNIQUE_REFS s r x y g t hs ⟨h,hy⟩
    subst y
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h'⟩
    exact h'

/- HOL4: !a av av'. HPROP_INJ (ARRAY a av) (ARRAY a av') (av' = av) -/
theorem ARRAY_HPROP_INJ : ∀ r x x', HPROP_INJ (ARRAY r x) (ARRAY r x') (x' = x) := by
  intro r x y s hs g t h
  rw [(HCOND_EXTRACT _ _ g s).1]
  constructor
  · intro hy
    have e := UNIQUE_ARRAYS s r x y g t hs ⟨h,hy⟩
    subst y
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h'⟩
    exact h'

/- HOL4: !a av av'. HPROP_INJ (W8ARRAY a av) (W8ARRAY a av') (av' = av) -/
theorem W8ARRAY_HPROP_INJ : ∀ r x x', HPROP_INJ (W8ARRAY r x) (W8ARRAY r x') (x' = x) := by
  intro r x y s hs g t h
  rw [(HCOND_EXTRACT _ _ g s).1]
  constructor
  · intro hy
    have e := UNIQUE_W8ARRAYS s r x y g t hs ⟨h,hy⟩
    subst y
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h'⟩
    exact h'

/- HOL4: !s. HEAP_FROM_STATE s ==>
!s1 u1 ns1 ts1 s2 u2 ns2 ts2. FFI_part s1 u1 ns1 ts1 IN s /\ FFI_part s2 u2 ns2 ts2 IN s /\ (?p. MEM p ns1 /\ MEM p ns2) ==>
s2 = s1 /\ u2 = u1 /\ ns2 = ns1 /\ ts2 = ts1 -/
theorem NON_OVERLAP_FFI_PART_HFS :
    ∀ s, HEAP_FROM_STATE s → ∀ s1 u1 ns1 ts1 s2 u2 ns2 ts2,
      FFI_part s1 u1 ns1 ts1 ∈ s ∧ FFI_part s2 u2 ns2 ts2 ∈ s ∧
      (∃ p, MEM p ns1 ∧ MEM p ns2) →
      s2 = s1 ∧ u2 = u1 ∧ ns2 = ns1 ∧ ts2 = ts1 := by
  rintro s ⟨⟨proj,parts⟩,st,rfl⟩ a u ns ts b v ms es ⟨ha,hb,p,hp,hq⟩
  have ga := Or.resolve_left ha (cfStore.FFI_part_NOT_IN_store2heap_aux _ _ _ _ 0 _)
  have gb := Or.resolve_left hb (cfStore.FFI_part_NOT_IN_store2heap_aux _ _ _ _ 0 _)
  unfold cfStore.ffi2heap at ga gb
  split at ga
  · next ok =>
      rw [if_pos ok] at gb
      rcases ga with e|⟨_,_,_,_,e,ma,_,ta,fa⟩ <;> cases e
      rcases gb with e|⟨_,_,_,_,e,mb,_,tb,fb⟩ <;> cases e
      have he := Option.some.inj ((fb p hq).symm.trans (fa p hp))
      have nd : ALL_DISTINCT (parts.map Prod.fst).flatten := ok.1
      have unique (ps : List (List mlstring × ffi_next)) :
          ALL_DISTINCT (ps.map Prod.fst).flatten →
          (ns,u) ∈ ps → (ms,v) ∈ ps → (ms,v) = (ns,u) := by
        have dis (l r : List mlstring) : ALL_DISTINCT (l ++ r) →
            ALL_DISTINCT r ∧ (p ∈ l → p ∉ r) := by
          induction l with
          | nil => simp
          | cons x l ih =>
            intro hd
            rw [List.cons_append, ALL_DISTINCT] at hd
            obtain ⟨hr,h⟩ := ih hd.2
            refine ⟨hr,?_⟩
            simp only [List.mem_cons]
            rintro (e|m) g
            · subst x; exact hd.1 (List.mem_append_right _ g)
            · exact h m g
        induction ps with
        | nil => simp
        | cons t ps ih =>
          simp only [List.map_cons, List.flatten_cons, List.mem_cons]
          intro hd h1 h2
          obtain ⟨d,k⟩ := dis _ _ hd
          rcases h1 with rfl|h1 <;> rcases h2 with h2|h2
          · exact h2
          · exact absurd (List.mem_flatten.mpr ⟨ms,List.mem_map.mpr ⟨_,h2,rfl⟩,hq⟩) (k hp)
          · subst t
            exact absurd (List.mem_flatten.mpr ⟨ns,List.mem_map.mpr ⟨_,h1,rfl⟩,hp⟩) (k hq)
          · exact ih d h1 h2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (unique parts nd ma mb)
      exact ⟨he,rfl,rfl,tb.trans ta.symm⟩
  · rcases ga with e|e
    · cases e
    · exact False.elim e

/- HOL4: !s. VALID_HEAP s ==>
!s1 u1 ns1 ts1 s2 u2 ns2 ts2. FFI_part s1 u1 ns1 ts1 IN s /\ FFI_part s2 u2 ns2 ts2 IN s /\ (?p. MEM p ns1 /\ MEM p ns2) ==>
s2 = s1 /\ u2 = u1 /\ ns2 = ns1 /\ ts2 = ts1 -/
theorem NON_OVERLAP_FFI_PART :
    ∀ s, VALID_HEAP s → ∀ s1 u1 ns1 ts1 s2 u2 ns2 ts2,
      FFI_part s1 u1 ns1 ts1 ∈ s ∧ FFI_part s2 u2 ns2 ts2 ∈ s ∧
      (∃ p, MEM p ns1 ∧ MEM p ns2) →
      s2 = s1 ∧ u2 = u1 ∧ ns2 = ns1 ∧ ts2 = ts1 := by
  rintro s ⟨p,st,h⟩ a u n t b v m e ⟨ha,hb,g⟩
  exact NON_OVERLAP_FFI_PART_HFS _ ⟨p,st,rfl⟩ a u n t b v m e ⟨h _ ha,h _ hb,g⟩

/- HOL4: !s u ns events H h. (one (FFI_part s u ns events) * H) h ==> FFI_part s u ns events IN h -/
theorem FFI_PORT_IN_HEAP_LEM :
    ∀ s u ns events H h, STAR (one (FFI_part s u ns events)) H h → FFI_part s u ns events ∈ h := by
  rintro s u ns events H h ⟨a,b,e,rfl,_⟩
  exact (SPLIT_SUBSET _ _ _ e).1 _ (Or.inl rfl)

/- HOL4: !s. VALID_HEAP s ==>
!s1 u1 ns1 s2 u2 ns2 H1 H2.
(IO s1 u1 ns1 * H1) s /\ (IO s2 u2 ns2 * H2) s ==>
(?pn. MEM pn ns1 /\ MEM pn ns2) ==>
s2 = s1 /\ u2 = u1 /\ ns2 = ns1 -/
theorem FRAME_UNIQUE_IO :
    ∀ s, VALID_HEAP s → ∀ s1 u1 ns1 s2 u2 ns2 H1 H2,
      STAR (cfHeapsBase.IO s1 u1 ns1) H1 s ∧ STAR (cfHeapsBase.IO s2 u2 ns2) H2 s →
      (∃ pn, MEM pn ns1 ∧ MEM pn ns2) → s2 = s1 ∧ u2 = u1 ∧ ns2 = ns1 := by
  rintro s hs a u n b v m H K ⟨⟨i,j,e,⟨t,ht⟩,g⟩,⟨k,l,f,⟨w,hw⟩,h⟩⟩ p
  have ha := ((HCOND_EXTRACT _ _ H i).2.1.mp ht).1
  have hb := ((HCOND_EXTRACT _ _ K k).2.1.mp hw).1
  obtain ⟨x,y,z,_⟩ := NON_OVERLAP_FFI_PART s hs a u n t b v m w
    ⟨FFI_PORT_IN_HEAP_LEM a u n t H s ⟨i,j,e,ha,g⟩,
     FFI_PORT_IN_HEAP_LEM b v m w K s ⟨k,l,f,hb,h⟩,p⟩
  exact ⟨x,y,z⟩

/- HOL4: !s1 u1 ns1 s2 u2 ns2 H1 H2. (?pn. MEM pn ns1 /\ MEM pn ns2) ==>
HPROP_INJ (IO s1 u1 ns1) (IO s2 u2 ns2) (s2 = s1 /\ u2 = u1 /\ ns2 = ns1) -/
theorem IO_HPROP_INJ :
    ∀ s1 u1 ns1 s2 u2 ns2 (_H1 : α) (_H2 : β),
      (∃ pn, MEM pn ns1 ∧ MEM pn ns2) →
      HPROP_INJ (cfHeapsBase.IO s1 u1 ns1) (cfHeapsBase.IO s2 u2 ns2)
        (s2 = s1 ∧ u2 = u1 ∧ ns2 = ns1) := by
  intro a u n b v m _ _ p s hs g t h
  rw [(HCOND_EXTRACT _ _ g s).1]
  constructor
  · intro hy
    obtain ⟨rfl,rfl,rfl⟩ := FRAME_UNIQUE_IO s hs a u n b v m g t ⟨h,hy⟩ p
    exact ⟨⟨rfl,rfl,rfl⟩,hy⟩
  · rintro ⟨⟨rfl,rfl,rfl⟩,h'⟩
    exact h'

/- HOL4: !l1 l2. LENGTH(l1) <= LENGTH(l1++l2) /\ LENGTH(l2) <= LENGTH(l1++l2) -/
theorem APPEND_LENGTH_INEQ :
    ∀ l1 l2 : List α, l1.length ≤ (l1 ++ l2).length ∧ l2.length ≤ (l1 ++ l2).length := by
  intro a b
  rw [List.length_append]
  omega

/- HOL4: a++b = REPLICATE n x ==> b = REPLICATE (LENGTH b) x -/
theorem REPLICATE_APPEND_RIGHT (a b : List α) (n : Nat) (x : α) :
    a ++ b = REPLICATE n x → b = REPLICATE b.length x := by
  induction a generalizing n with
  | nil =>
    intro h
    simp only [List.nil_append] at h
    subst b
    have e : (REPLICATE n x).length = n := by induction n <;> simp [REPLICATE, *]
    rw [e]
  | cons y a ih =>
    cases n <;> simp [REPLICATE]
    exact fun _ h => ih _ h

/- HOL4: a++b = REPLICATE n x ==> a = REPLICATE (LENGTH a) x -/
theorem REPLICATE_APPEND_LEFT (a b : List α) (n : Nat) (x : α) :
    a ++ b = REPLICATE n x → a = REPLICATE a.length x := by
  induction a generalizing n with
  | nil => simp [REPLICATE]
  | cons y a ih =>
    cases n <;> simp [REPLICATE]
    exact fun h g => ⟨h,ih _ g⟩

/- HOL4: a ++ b = REPLICATE n x <=>
a = REPLICATE (LENGTH a) x /\ b = REPLICATE (LENGTH b) x /\ LENGTH a + LENGTH b = n -/
theorem REPLICATE_APPEND_DECOMPOSE (a b : List α) (n : Nat) (x : α) :
    a ++ b = REPLICATE n x ↔
    a = REPLICATE a.length x ∧ b = REPLICATE b.length x ∧ a.length + b.length = n := by
  have len : (REPLICATE n x).length = n := by induction n <;> simp [REPLICATE, *]
  constructor
  · intro e
    exact ⟨REPLICATE_APPEND_LEFT _ _ _ _ e, REPLICATE_APPEND_RIGHT _ _ _ _ e,
      by rw [← List.length_append,e,len]⟩
  · rintro ⟨ha,hb,rfl⟩
    have add (i j : Nat) : REPLICATE i x ++ REPLICATE j x = REPLICATE (i+j) x := by
      induction i <;> simp [Nat.succ_add, REPLICATE, *]
    exact Eq.trans (congr (congrArg List.append ha) hb) (add _ _)

/- HOL4: REPLICATE n x = a ++ b ⇔ a = REPLICATE (LENGTH a) x ∧ b = REPLICATE (LENGTH b) x ∧ LENGTH a + LENGTH b = n -/
theorem REPLICATE_APPEND_DECOMPOSE_SYM (a b : List α) (n : Nat) (x : α) :
    REPLICATE n x = a ++ b ↔
    a = REPLICATE a.length x ∧ b = REPLICATE b.length x ∧ a.length + b.length = n := by
  rw [eq_comm, REPLICATE_APPEND_DECOMPOSE]

/- HOL4: REPLICATE (n + 1) x = x::REPLICATE n x -/
theorem REPLICATE_PLUS_ONE (n : Nat) (x : α) : REPLICATE (n + 1) x = x :: REPLICATE n x := by
  rfl

/- HOL4: !R. LIST_REL R (a ++ b) x ==> LIST_REL R a (TAKE (LENGTH a) x) /\ LIST_REL R b (DROP (LENGTH a) x) -/
theorem LIST_REL_DECOMPOSE_RIGHT_recip (a b : List α) (x : List β) :
    ∀ R : α → β → Prop,
      LIST_REL R (a ++ b) x → LIST_REL R a (TAKE a.length x) ∧ LIST_REL R b (DROP a.length x) := by
  intro R
  induction a generalizing x with
  | nil => simp [TAKE, DROP, LIST_REL]
  | cons y a ih =>
    cases x with
    | nil => simp [LIST_REL, TAKE]
    | cons z x =>
      simp only [List.cons_append, LIST_REL, List.length_cons, TAKE, DROP,
        List.take_succ_cons, List.drop_succ_cons]
      rintro ⟨g,h⟩
      exact ⟨⟨g,(ih x h).1⟩,(ih x h).2⟩

/- HOL4: !R. LIST_REL R a (TAKE (LENGTH a) x) /\ LIST_REL R b (DROP (LENGTH a) x) ==> LIST_REL R (a ++ b) x -/
theorem LIST_REL_DECOMPOSE_RIGHT_imp (a b : List α) (x : List β) :
    ∀ R : α → β → Prop,
      LIST_REL R a (TAKE a.length x) ∧ LIST_REL R b (DROP a.length x) → LIST_REL R (a ++ b) x := by
  intro R
  induction a generalizing x with
  | nil => simp [TAKE, DROP, LIST_REL]
  | cons y a ih =>
    cases x with
    | nil => simp [LIST_REL, TAKE]
    | cons z x =>
      simp only [List.cons_append, LIST_REL, List.length_cons, TAKE, DROP,
        List.take_succ_cons, List.drop_succ_cons]
      rintro ⟨⟨g,h⟩,t⟩
      exact ⟨g,ih x ⟨h,t⟩⟩

/- HOL4: !R. LIST_REL R (a ++ b) x <=> LIST_REL R a (TAKE (LENGTH a) x) /\ LIST_REL R b (DROP (LENGTH a) x) -/
theorem LIST_REL_DECOMPOSE_RIGHT (a b : List α) (x : List β) :
    ∀ R : α → β → Prop,
      LIST_REL R (a ++ b) x ↔ LIST_REL R a (TAKE a.length x) ∧ LIST_REL R b (DROP a.length x) := by
  exact fun R => ⟨LIST_REL_DECOMPOSE_RIGHT_recip a b x R, LIST_REL_DECOMPOSE_RIGHT_imp a b x R⟩

/- HOL4: !R. LIST_REL R x (a ++ b) ==> LIST_REL R (TAKE (LENGTH a) x) a /\ LIST_REL R (DROP (LENGTH a) x) b -/
theorem LIST_REL_DECOMPOSE_LEFT_recip (a b : List α) (x : List β) :
    ∀ R : β → α → Prop,
      LIST_REL R x (a ++ b) → LIST_REL R (TAKE a.length x) a ∧ LIST_REL R (DROP a.length x) b := by
  intro R
  induction a generalizing x with
  | nil => simp [TAKE, DROP, LIST_REL]
  | cons y a ih =>
    cases x with
    | nil => simp [LIST_REL, TAKE]
    | cons z x =>
      simp only [List.cons_append, LIST_REL, List.length_cons, TAKE, DROP,
        List.take_succ_cons, List.drop_succ_cons]
      rintro ⟨g,h⟩
      exact ⟨⟨g,(ih x h).1⟩,(ih x h).2⟩

/- HOL4: !R. LIST_REL R (TAKE (LENGTH a) x) a /\ LIST_REL R (DROP (LENGTH a) x) b ==> LIST_REL R x (a ++ b) -/
theorem LIST_REL_DECOMPOSE_LEFT_imp (a b : List α) (x : List β) :
    ∀ R : β → α → Prop,
      LIST_REL R (TAKE a.length x) a ∧ LIST_REL R (DROP a.length x) b → LIST_REL R x (a ++ b) := by
  intro R
  induction a generalizing x with
  | nil => simp [TAKE, DROP, LIST_REL]
  | cons y a ih =>
    cases x with
    | nil => simp [LIST_REL, TAKE]
    | cons z x =>
      simp only [List.cons_append, LIST_REL, List.length_cons, TAKE, DROP,
        List.take_succ_cons, List.drop_succ_cons]
      rintro ⟨⟨g,h⟩,t⟩
      exact ⟨g,ih x ⟨h,t⟩⟩

/- HOL4: !R. LIST_REL R x (a ++ b) <=> LIST_REL R (TAKE (LENGTH a) x) a /\ LIST_REL R (DROP (LENGTH a) x) b -/
theorem LIST_REL_DECOMPOSE_LEFT (a b : List α) (x : List β) :
    ∀ R : β → α → Prop,
      LIST_REL R x (a ++ b) ↔ LIST_REL R (TAKE a.length x) a ∧ LIST_REL R (DROP a.length x) b := by
  exact fun R => ⟨LIST_REL_DECOMPOSE_LEFT_recip a b x R, LIST_REL_DECOMPOSE_LEFT_imp a b x R⟩

/- HOL4: l <> [] ==> HD l :: TL l = l -/
theorem HEAD_TAIL [Nonempty α] (l : List α) : l ≠ [] → HD l :: TL l = l := by
  cases l <;> simp [HD, TL]

/- HOL4: x::a = b <=> b <> [] /\ x = HD b /\ a = TL b -/
theorem HEAD_TAIL_DECOMPOSE_RIGHT [Nonempty α] (x : α) (a b : List α) :
    x :: a = b ↔ b ≠ [] ∧ x = HD b ∧ a = TL b := by
  cases b <;> simp [HD, TL]

/- HOL4: b = x::a <=> b <> [] /\ x = HD b /\ a = TL b -/
theorem HEAD_TAIL_DECOMPOSE_LEFT [Nonempty α] (x : α) (a b : List α) :
    b = x :: a ↔ b ≠ [] ∧ x = HD b ∧ a = TL b := by
  rw [eq_comm, HEAD_TAIL_DECOMPOSE_RIGHT]

/- HOL4: !abs x y1 y2. EqualityType abs ==> abs x y1 ==> (abs x y2 <=> y2 = y1) -/
theorem EQTYPE_UNICITY_R :
    ∀ (abs : α → v → Prop) x y1 y2, EqualityType abs → abs x y1 → (abs x y2 ↔ y2 = y1) := by
  intro A x y z h g
  exact ⟨fun t => (h.2.1 x z x y ⟨t,g⟩).mpr rfl, fun e => e.symm ▸ g⟩

/- HOL4: !abs x1 x2 y. EqualityType abs ==> abs x1 y ==> (abs x2 y <=> x2 = x1) -/
theorem EQTYPE_UNICITY_L :
    ∀ (abs : α → v → Prop) x1 x2 y, EqualityType abs → abs x1 y → (abs x2 y ↔ x2 = x1) := by
  intro A x z y h g
  exact ⟨fun t => (h.2.1 z y x y ⟨t,g⟩).mp rfl, fun e => e.symm ▸ g⟩

/- HOL4: EqualityType A ==> InjectiveRel A -/
theorem EQTYPE_INJECTIVEREL (A : α → v → Prop) : EqualityType A → InjectiveRel A := by
  exact fun h x y z w g => (h.2.1 x y z w g).symm

/- HOL4: !A. InjectiveRel A ==> InjectiveRel (LIST_REL A) -/
theorem LIST_REL_INJECTIVE_REL :
    ∀ A : α → β → Prop, InjectiveRel A → InjectiveRel (LIST_REL A) := by
  intro A h x y z w g
  induction x generalizing y z w with
  | nil => cases y <;> cases z <;> cases w <;> simp_all [LIST_REL]
  | cons a x ih =>
    cases y <;> cases z <;> cases w <;> simp only [LIST_REL, and_false, false_and] at g <;> try contradiction
    · simp
    · simp only [List.cons.injEq, h _ _ _ _ ⟨g.1.1,g.2.1⟩, ih _ _ _ ⟨g.1.2,g.2.2⟩]

/- HOL4: !A. EqualityType A ==> InjectiveRel (LIST_REL A) -/
theorem LIST_REL_INJECTIVE_EQTYPE :
    ∀ A : α → v → Prop, EqualityType A → InjectiveRel (LIST_REL A) := by
  exact fun A h => LIST_REL_INJECTIVE_REL A (EQTYPE_INJECTIVEREL A h)

/- HOL4: EqualityType A ==> LIST_REL A a b ==> (LIST_REL A a b' <=> b' = b) -/
theorem LIST_REL_UNICITY_RIGHT (A : α → v → Prop) (a : List α) (b b' : List v) :
    EqualityType A → LIST_REL A a b → (LIST_REL A a b' ↔ b' = b) := by
  intro h g
  exact ⟨fun t => (LIST_REL_INJECTIVE_EQTYPE A h a b' a b ⟨t,g⟩).mp rfl, fun e => e.symm ▸ g⟩

/- HOL4: EqualityType A ==> LIST_REL A a b ==> (LIST_REL A a' b <=> a' = a) -/
theorem LIST_REL_UNICITY_LEFT (A : α → v → Prop) (a a' : List α) (b : List v) :
    EqualityType A → LIST_REL A a b → (LIST_REL A a' b ↔ a' = a) := by
  intro h g
  exact ⟨fun t => (LIST_REL_INJECTIVE_EQTYPE A h a' b a b ⟨t,g⟩).mpr rfl, fun e => e.symm ▸ g⟩

/- HOL4: EqualityType A ==> EqualityType B ==> EqualityType (PAIR_TYPE A B) -/
theorem EqualityType_PAIR_TYPE (A : α → v → Prop) (B : β → v → Prop) :
    EqualityType A → EqualityType B → EqualityType (PAIR_TYPE A B) := by
  intro ha hb
  refine ⟨?_,?_,?_⟩
  · rintro x _ ⟨a,b,rfl,h,g⟩
    simp [no_closures, ha.1 _ _ h, hb.1 _ _ g]
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ ⟨⟨a,b,rfl,h,g⟩,⟨c,d,rfl,k,l⟩⟩
    simp only [v.Conv.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
    exact and_congr (ha.2.1 _ _ _ _ ⟨h,k⟩) (hb.2.1 _ _ _ _ ⟨g,l⟩)
  · rintro x _ y _ ⟨⟨a,b,rfl,h,g⟩,⟨c,d,rfl,k,l⟩⟩
    rw [types_match]
    exact ⟨trivial,fun _ => by
      simp [types_match_list, ha.2.2 _ _ _ _ ⟨h,k⟩,hb.2.2 _ _ _ _ ⟨g,l⟩]⟩

/- HOL4: !A x xv. EqualityType A ==> LIST_TYPE A x xv ==> no_closures xv -/
theorem LIST_TYPE_no_closure :
    ∀ (A : α → v → Prop) x xv, EqualityType A → LIST_TYPE A x xv → no_closures xv := by
  intro A x u h g
  induction x generalizing u with
  | nil => rw [LIST_TYPE] at g; subst u; simp [no_closures]
  | cons x xs ih =>
    rw [LIST_TYPE] at g
    obtain ⟨a,b,rfl,ha,hb⟩ := g
    simp [no_closures,h.1 _ _ ha, ih b hb]

/- HOL4: !A x1 x2 v1 v2. EqualityType A ==> LIST_TYPE A x1 v1 ==> LIST_TYPE A x2 v2 ==>
(v1 = v2 <=> x1 = x2) -/
theorem LIST_TYPE_inj :
    ∀ (A : α → v → Prop) x1 x2 v1 v2, EqualityType A →
      LIST_TYPE A x1 v1 → LIST_TYPE A x2 v2 → (v1 = v2 ↔ x1 = x2) := by
  intro A x y u w h g k
  induction x generalizing y u w with
  | nil =>
    rw [LIST_TYPE] at g
    subst u
    cases y <;> rw [LIST_TYPE] at k
    · subst w; simp
    · obtain ⟨a,b,rfl,_⟩ := k; simp
  | cons x xs ih =>
    rw [LIST_TYPE] at g
    obtain ⟨a,b,rfl,ha,hb⟩ := g
    cases y <;> rw [LIST_TYPE] at k
    · subst w; simp
    · obtain ⟨c,d,rfl,hc,hd⟩ := k
      simp [h.2.1 _ _ _ _ ⟨ha,hc⟩, ih _ _ _ hb hd]

/- HOL4: !A x1 x2 v1 v2. EqualityType A ==> LIST_TYPE A x1 v1 ==> LIST_TYPE A x2 v2 ==>
types_match v1 v2 -/
theorem LIST_TYPE_types_match :
    ∀ (A : α → v → Prop) x1 x2 v1 v2, EqualityType A →
      LIST_TYPE A x1 v1 → LIST_TYPE A x2 v2 → types_match v1 v2 := by
  intro A x y u w h g k
  induction x generalizing y u w with
  | nil =>
    rw [LIST_TYPE] at g
    subst u
    cases y <;> rw [LIST_TYPE] at k
    · subst w; rw [types_match]; exact ⟨rfl, fun _ => trivial⟩
    · obtain ⟨a,b,rfl,_⟩ := k
      rw [types_match]
      exact ⟨rfl,fun e => by cases e⟩
  | cons x xs ih =>
    rw [LIST_TYPE] at g
    obtain ⟨a,b,rfl,ha,hb⟩ := g
    cases y <;> rw [LIST_TYPE] at k
    · subst w; rw [types_match]; exact ⟨rfl,fun e => by cases e⟩
    · obtain ⟨c,d,rfl,hc,hd⟩ := k
      rw [types_match]
      exact ⟨rfl, fun _ => by simp [types_match_list, h.2.2 _ _ _ _ ⟨ha,hc⟩, ih _ _ _ hb hd]⟩

/- HOL4: EqualityType A ==> EqualityType (LIST_TYPE A) -/
theorem EqualityType_LIST_TYPE (A : α → v → Prop) : EqualityType A → EqualityType (LIST_TYPE A) := by
  intro h
  exact ⟨fun x u => LIST_TYPE_no_closure A x u h,
    fun x u y w g => LIST_TYPE_inj A x y u w h g.1 g.2,
    fun x u y w g => LIST_TYPE_types_match A x y u w h g.1 g.2⟩

/- HOL4: !v. v = Conv NONE [] <=> UNIT_TYPE () v -/
theorem UNIT_TYPE_RETRACT : ∀ v, v = Conv none [] ↔ UNIT_TYPE () v := by
  intro v; rfl

/- HOL4: !u v. UNIT_TYPE u v <=> u = () /\ v = Conv NONE [] -/
theorem UNIT_TYPE_EXPAND : ∀ u v, UNIT_TYPE u v ↔ u = () ∧ v = Conv none [] := by
  simp [UNIT_TYPE, UNIT_v]

/- HOL4: (!x y v. INT x v ==> (NUM y v <=> x = &y)) /\
(!x y v. NUM y v ==> (INT x v <=> x = &y)) /\
(!x v w. INT (&x) v ==> (NUM x w <=> w = v)) /\
(!x v w. NUM x v ==> (INT (&x) w <=> w = v)) -/
theorem NUM_INT_EQ :
    (∀ x y v, INT x v → (NUM y v ↔ x = int_of_num y)) ∧
    (∀ x y v, NUM y v → (INT x v ↔ x = int_of_num y)) ∧
    (∀ x v w, INT (int_of_num x) v → (NUM x w ↔ w = v)) ∧
    (∀ x v w, NUM x v → (INT (int_of_num x) w ↔ w = v)) := by
  simp only [INT, NUM, NUM_v, INT_v, int_of_num]
  refine ⟨?_,?_,?_,?_⟩ <;> intros <;> subst_vars <;> simp [eq_comm]

/- HOL4: !(a1:num) (a2:num) (b:num). b <= a1 ==> b <= a2 ==> (a1 = a2 <=> a1 - b = a2 - b) -/
theorem NUM_EQ_lem :
    ∀ a1 a2 b : Nat, b ≤ a1 → b ≤ a2 → (a1 = a2 ↔ a1 - b = a2 - b) := by
  intros; omega

/- HOL4: a1 + (NUMERAL n1)*b = a2 + (NUMERAL n2)*b <=>
a1 + (NUMERAL n1 - (MIN (NUMERAL n1) (NUMERAL n2)))*b = a2 + (NUMERAL n2 - (MIN (NUMERAL n1) (NUMERAL n2)))*b -/
theorem NUM_EQ_SIMP1 (a1 a2 n1 n2 b : Nat) :
    a1 + (NUMERAL n1) * b = a2 + (NUMERAL n2) * b ↔
    a1 + (NUMERAL n1 - (min (NUMERAL n1) (NUMERAL n2))) * b = a2 + (NUMERAL n2 - (min (NUMERAL n1) (NUMERAL n2))) * b := by
  have h := Nat.mul_le_mul_right b (Nat.min_le_left n1 n2)
  have k := Nat.mul_le_mul_right b (Nat.min_le_right n1 n2)
  simp only [NUMERAL, Nat.sub_mul]
  omega

/- HOL4: (NUMERAL n1)*b + a1 = (NUMERAL n2)*b + a2 <=>
(NUMERAL n1 - (MIN (NUMERAL n1) (NUMERAL n2)))*b + a1 = (NUMERAL n2 - (MIN (NUMERAL n1) (NUMERAL n2)))*b + a2 -/
theorem NUM_EQ_SIMP2 (a1 a2 n1 n2 b : Nat) :
    (NUMERAL n1) * b + a1 = (NUMERAL n2) * b + a2 ↔
    (NUMERAL n1 - (min (NUMERAL n1) (NUMERAL n2))) * b + a1 = (NUMERAL n2 - (min (NUMERAL n1) (NUMERAL n2))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 n2 b

/- HOL4: a1 + (NUMERAL n1)*b = (NUMERAL n2)*b + a2 <=>
a1 + (NUMERAL n1 - (MIN (NUMERAL n1) (NUMERAL n2)))*b = (NUMERAL n2 - (MIN (NUMERAL n1) (NUMERAL n2)))*b + a2 -/
theorem NUM_EQ_SIMP3 (a1 a2 n1 n2 b : Nat) :
    a1 + (NUMERAL n1) * b = (NUMERAL n2) * b + a2 ↔
    a1 + (NUMERAL n1 - (min (NUMERAL n1) (NUMERAL n2))) * b = (NUMERAL n2 - (min (NUMERAL n1) (NUMERAL n2))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 n2 b

/- HOL4: (NUMERAL n1)*b + a1 = a2 + (NUMERAL n2)*b <=>
(NUMERAL n1 - (MIN (NUMERAL n1) (NUMERAL n2)))*b + a1 = (NUMERAL n2 - (MIN (NUMERAL n1) (NUMERAL n2)))*b + a2 -/
theorem NUM_EQ_SIMP4 (a1 a2 n1 n2 b : Nat) :
    (NUMERAL n1) * b + a1 = a2 + (NUMERAL n2) * b ↔
    (NUMERAL n1 - (min (NUMERAL n1) (NUMERAL n2))) * b + a1 = (NUMERAL n2 - (min (NUMERAL n1) (NUMERAL n2))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 n2 b

/- HOL4: a1 + b = a2 + (NUMERAL n2)*b <=>
a1 + (1 - (MIN 1 (NUMERAL n2)))*b = a2 + (NUMERAL n2 - (MIN 1 (NUMERAL n2)))*b -/
theorem NUM_EQ_SIMP5 (a1 a2 n2 b : Nat) :
    a1 + b = a2 + (NUMERAL n2) * b ↔
    a1 + (1 - (min 1 (NUMERAL n2))) * b = a2 + (NUMERAL n2 - (min 1 (NUMERAL n2))) * b := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 1 n2 b

/- HOL4: a1 + (NUMERAL n1)*b = a2 + b <=>
a1 + (NUMERAL n1 - (MIN 1 (NUMERAL n1)))*b = a2 + (1 - (MIN 1 (NUMERAL n1)))*b -/
theorem NUM_EQ_SIMP6 (a1 a2 n1 b : Nat) :
    a1 + (NUMERAL n1) * b = a2 + b ↔
    a1 + (NUMERAL n1 - (min 1 (NUMERAL n1))) * b = a2 + (1 - (min 1 (NUMERAL n1))) * b := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 1 b

/- HOL4: b + a1 = (NUMERAL n2)*b + a2 <=>
(1 - (MIN 1 (NUMERAL n2)))*b + a1 = (NUMERAL n2 - (MIN 1 (NUMERAL n2)))*b + a2 -/
theorem NUM_EQ_SIMP7 (a1 a2 n2 b : Nat) :
    b + a1 = (NUMERAL n2) * b + a2 ↔
    (1 - (min 1 (NUMERAL n2))) * b + a1 = (NUMERAL n2 - (min 1 (NUMERAL n2))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 1 n2 b

/- HOL4: (NUMERAL n1)*b + a1 = b + a2 <=>
(NUMERAL n1 - (MIN 1 (NUMERAL n1)))*b + a1 = (1 - (MIN 1 (NUMERAL n1)))*b + a2 -/
theorem NUM_EQ_SIMP8 (a1 a2 n1 b : Nat) :
    (NUMERAL n1) * b + a1 = b + a2 ↔
    (NUMERAL n1 - (min 1 (NUMERAL n1))) * b + a1 = (1 - (min 1 (NUMERAL n1))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 1 b

/- HOL4: a1 + b = (NUMERAL n2)*b + a2 <=>
a1 + (1 - (MIN 1 (NUMERAL n2)))*b = (NUMERAL n2 - (MIN 1 (NUMERAL n2)))*b + a2 -/
theorem NUM_EQ_SIMP9 (a1 a2 n2 b : Nat) :
    a1 + b = (NUMERAL n2) * b + a2 ↔
    a1 + (1 - (min 1 (NUMERAL n2))) * b = (NUMERAL n2 - (min 1 (NUMERAL n2))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 1 n2 b

/- HOL4: b + a1 = a2 + (NUMERAL n2)*b <=>
(1 - (MIN 1 (NUMERAL n2)))*b + a1 = a2 + (NUMERAL n2 - (MIN 1 (NUMERAL n2)))*b -/
theorem NUM_EQ_SIMP10 (a1 a2 n2 b : Nat) :
    b + a1 = a2 + (NUMERAL n2) * b ↔
    (1 - (min 1 (NUMERAL n2))) * b + a1 = a2 + (NUMERAL n2 - (min 1 (NUMERAL n2))) * b := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 1 n2 b

/- HOL4: a1 + (NUMERAL n1)*b = b + a2 <=>
a1 + (NUMERAL n1 - (MIN 1 (NUMERAL n1)))*b = (1 - (MIN 1 (NUMERAL n1)))*b + a2 -/
theorem NUM_EQ_SIMP11 (a1 a2 n1 b : Nat) :
    a1 + (NUMERAL n1) * b = b + a2 ↔
    a1 + (NUMERAL n1 - (min 1 (NUMERAL n1))) * b = (1 - (min 1 (NUMERAL n1))) * b + a2 := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 1 b

/- HOL4: (NUMERAL n1)*b + a1 = a2 + b <=>
(NUMERAL n1 - (MIN 1 (NUMERAL n1)))*b + a1 = a2 + (1 - (MIN 1 (NUMERAL n1)))*b -/
theorem NUM_EQ_SIMP12 (a1 a2 n1 b : Nat) :
    (NUMERAL n1) * b + a1 = a2 + b ↔
    (NUMERAL n1 - (min 1 (NUMERAL n1))) * b + a1 = a2 + (1 - (min 1 (NUMERAL n1))) * b := by
  simpa only [NUMERAL, Nat.one_mul, Nat.add_comm, Nat.min_comm] using
    NUM_EQ_SIMP1 a1 a2 n1 1 b

end cfLetAuto
