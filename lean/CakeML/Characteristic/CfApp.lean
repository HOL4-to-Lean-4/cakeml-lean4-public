import CakeML.Characteristic.CfNormalise

noncomputable section
open Classical
namespace cfApp
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfStore


variable {φ : Type}
/- HOL4: Definition evaluate_ck_def:
  evaluate_ck ck (st: 'ffi state) = evaluate (st with clock := ck) -/
def evaluate_ck (k : Nat) (s : state φ) := evaluate {s with clock := k}
/- HOL4: Definition io_prefix_def:
  io_prefix (s1:'ffi semanticPrimitives$state) (s2:'ffi semanticPrimitives$state) ⇔
    (* TODO: update io_events to an llist and use LPREFIX instead of ≼ *)
    s1.ffi.io_events ≼ s2.ffi.io_events -/
def io_prefix (s t : state φ) := isPREFIX s.ffi.io_events t.ffi.io_events
/- HOL4: Definition evaluate_to_heap_def:
  evaluate_to_heap st env exp p heap (r:res) <=>
    case r of
    | Val v => (∃ck st'. evaluate_ck ck st env [exp] = (st', Rval [v]) /\
                         st'.next_type_stamp = st.next_type_stamp /\
                         st'.next_exn_stamp = st.next_exn_stamp /\
                         st2heap p st' = heap)
    | Exn e => (∃ck st'. evaluate_ck ck st env [exp] = (st', Rerr (Rraise e)) /\
                         st'.next_type_stamp = st.next_type_stamp /\
                         st'.next_exn_stamp = st.next_exn_stamp /\
                         st2heap p st' = heap)
    | FFIDiv name conf bytes => (∃ck st'.
      evaluate_ck ck st env [exp]
      = (st', Rerr(Rabort(Rffi_error(Final_event (ExtCall name) conf bytes FFI_diverged)))) /\
      st'.next_type_stamp = st.next_type_stamp /\
      st'.next_exn_stamp = st.next_exn_stamp /\
      st2heap p st' = heap)
    | Div io => (* all clocks produce timeout *)
                (∀ck. ∃st'. evaluate_ck ck st env [exp] =
                      (st', Rerr (Rabort Rtimeout_error))) /\
                (* io is the limit of the io_events of all states *)
                lprefix_lub (IMAGE (λck. fromList (FST(evaluate_ck ck st env [exp])).ffi.io_events)
                                   UNIV)
                              io -/
def evaluate_to_heap (s : state φ) (e : sem_env v) (a : exp) (p : ffi_proj φ) (h : heap) (r : res) :=
  let done := fun z => ∃ k t, evaluate_ck k s e [a] = (t,z) ∧
    t.next_type_stamp = s.next_type_stamp ∧ t.next_exn_stamp = s.next_exn_stamp ∧ st2heap p t = h
  match r with
  | .Val x => done (Rval [x])
  | .Exn x => done (Rerr (Rraise x))
  | .FFIDiv n c b => done (Rerr (Rabort (Rffi_error (Final_event (ExtCall n) c b FFI_diverged))))
  | .Div l => (∀ k, ∃ t, evaluate_ck k s e [a] = (t,Rerr (Rabort Rtimeout_error))) ∧
    lprefix_lub (IMAGE (fun k => llist.fromList (evaluate_ck k s e [a]).1.ffi.io_events) UNIV) l
/- HOL4: Definition app_basic_def:
  app_basic (p:'ffi ffi_proj) (f: v) (x: v) (H: hprop) (Q: res -> hprop) =
    !(h_i: heap) (h_k: heap) (st: 'ffi semanticPrimitives$state).
      SPLIT (st2heap p st) (h_i, h_k) ==> H h_i ==>
      ?env exp (r: res) (h_f: heap) (h_g: heap) heap.
        SPLIT3 heap (h_f, h_k, h_g) /\
        do_opapp [f;x] = SOME (env, exp) /\
        Q r h_f /\ evaluate_to_heap st env exp p heap r -/
def app_basic (p : ffi_proj φ) (f x : v) (H : hprop) (Q : res → hprop) :=
  ∀ i k s, SPLIT (st2heap p s) (i,k) → H i →
    ∃ e a r j g h, SPLIT3 h (j,k,g) ∧ do_opapp [f,x] = some (e,a) ∧ Q r j ∧ evaluate_to_heap s e a p h r
/- HOL4: Definition app_def:
  app (p:'ffi ffi_proj) (f: v) ([]: v list) (H: hprop) (Q: res -> hprop) = F /\
  app (p:'ffi ffi_proj) f [x] H Q = app_basic p f x H Q /\
  app (p:'ffi ffi_proj) f (x::xs) H Q =
    app_basic p f x H
      (POSTv g. SEP_EXISTS H'. H' * cond (app p g xs H' Q)) -/
def app (p : ffi_proj φ) (f : v) : List v → hprop → (res → hprop) → Prop
  | [], _, _ => False
  | [x], H, Q => app_basic p f x H Q
  | x::y::xs, H, Q => app_basic p f x H (POSTv fun g =>
      SEP_EXISTS fun J => STAR J (set_sep.cond (app p g (y::xs) J Q)))
/- HOL4: Definition curried_def:
  curried (p:'ffi ffi_proj) (n: num) (f: v) =
    case n of
     | 0 => F
     | SUC 0 => T
     | SUC n =>
       !x. app_basic (p:'ffi ffi_proj) f x emp
             (POSTv g. cond (curried (p:'ffi ffi_proj) n g /\
                  !xs H Q.
                    LENGTH xs = n ==>
                    app (p:'ffi ffi_proj) f (x::xs) H Q ==>
                    app (p:'ffi ffi_proj) g xs H Q)) -/
def curried (p : ffi_proj φ) : Nat → v → Prop
  | 0, _ => False
  | 1, _ => True
  | n+2, f => ∀ x, app_basic p f x emp (POSTv fun g => set_sep.cond
      (curried p (n+1) g ∧ ∀ xs H Q, xs.length = n+1 → app p f (x::xs) H Q → app p g xs H Q))
/- HOL4: Definition spec_def:
  spec (p:'ffi ffi_proj) f n P = (curried (p:'ffi ffi_proj) n f /\ P) -/
def spec (p : ffi_proj φ) (f : v) (n : Nat) (P : Prop) := curried p n f ∧ P

/- HOL4: !f x. is_local (app_basic p f x) -/
theorem app_basic_local (p : ffi_proj φ) :
    ∀ f x, is_local (app_basic p f x) := by
  intro f x
  apply is_local_prove
  intro H Q
  refine ⟨local_elim _ _ _,?_⟩
  intro h i k s hs hi
  obtain ⟨A,B,R,⟨u,v,⟨huv,duv⟩,ha,hb⟩,happ,hpost⟩ := h i hi
  have dis {a b : heap} : DISJOINT a b ↔ ∀ z, a z → b z → False := by
    constructor
    · intro d z ha hb
      have h : INTER a b z := ⟨ha,hb⟩
      rw [show INTER a b = EMPTY from d] at h
      exact h
    · intro d
      funext z
      exact propext ⟨fun h => d z h.1 h.2,fun h => False.elim h⟩
  obtain ⟨he,hd⟩ := hs
  change UNION u v = i at huv
  subst i
  have sp : SPLIT (st2heap p s) (u,UNION v k) := by
    refine ⟨?_,dis.mpr ?_⟩
    · rw [← he]
      funext z; simp [UNION,or_assoc]
    · intro z hz h
      exact h.elim (dis.mp duv z hz) (dis.mp hd z (.inl hz))
  obtain ⟨e,a,r,j,g,t,⟨ht,d1,d2,d3⟩,ho,hq,hev⟩ := happ _ _ _ sp ha
  obtain ⟨l,m,⟨hlm,dlm⟩,hl,_⟩ := hpost r (UNION j v)
    ⟨j,v,⟨rfl,dis.mpr (fun z hj hv => dis.mp d1 z hj (.inl hv))⟩,hq,hb⟩
  change UNION l m = UNION j v at hlm
  have dk : ∀ z, UNION l m z → k z → False := by
    rw [hlm]
    exact fun z h hk => h.elim (fun hj => dis.mp d1 z hj (.inr hk))
      (fun hv => dis.mp hd z (.inr hv) hk)
  have dg : ∀ z, UNION l m z → g z → False := by
    rw [hlm]
    exact fun z h hg => h.elim (fun hj => dis.mp d3 z hj hg)
      (fun hv => dis.mp d2 z (.inl hv) hg)
  refine ⟨e,a,r,l,UNION m g,t,⟨?_,dis.mpr ?_,dis.mpr ?_,dis.mpr ?_⟩,ho,hl,hev⟩
  · change UNION (UNION j (UNION v k)) g = t at ht
    rw [← ht]
    funext z
    have hh : l z ∨ m z ↔ j z ∨ v z := Iff.of_eq (congrFun hlm z)
    simp only [UNION]
    grind
  · exact fun z hl => dk z (.inl hl)
  · exact fun z hk h => h.elim (fun hm => dk z (.inr hm) hk) (dis.mp d2 z (.inr hk))
  · exact fun z hl h => h.elim (dis.mp dlm z hl) (dg z (.inl hl))

/- HOL4: !f xs x H Q.
     xs <> [] ==>
     app (p:'ffi ffi_proj) f (xs ++ [x]) H Q =
     app (p:'ffi ffi_proj) f xs H
       (POSTv g. SEP_EXISTS H'. H' * cond (app_basic p g x H' Q)) -/
theorem app_alt_ind (p : ffi_proj φ) :
    ∀ f xs x H Q, xs ≠ [] → (app p f (xs ++ [x]) H Q ↔
      app p f xs H (POSTv fun g => SEP_EXISTS fun H' => STAR H' (set_sep.cond (app_basic p g x H' Q)))) := by
  intro f xs
  induction xs generalizing f with
  | nil => simp
  | cons a t ih =>
    intro x H Q _
    cases t with
    | nil => simp only [List.cons_append, List.nil_append, app]
    | cons b t =>
      rw [List.cons_append, List.cons_append, app, app]
      have eq (g J) : app p g (b::(t ++ [x])) J Q =
          app p g (b::t) J (POSTv fun g => SEP_EXISTS fun H' =>
            STAR H' (set_sep.cond (app_basic p g x H' Q))) :=
        propext (ih g x J Q (by simp))
      simp only [eq]

/- HOL4: !f xs x H Q.
     app (p:'ffi ffi_proj) f (xs ++ [x]) H Q ==> xs <> [] ==>
     app (p:'ffi ffi_proj) f xs H
       (POSTv g. SEP_EXISTS H'. H' * cond (app_basic (p:'ffi ffi_proj) g x H' Q)) -/
theorem app_alt_ind_w (p : ffi_proj φ) :
    ∀ f xs x H Q, app p f (xs ++ [x]) H Q → xs ≠ [] →
      app p f xs H (POSTv fun g => SEP_EXISTS fun H' => STAR H' (set_sep.cond (app_basic p g x H' Q))) := by
  exact fun f xs x H Q h hn => (app_alt_ind p f xs x H Q hn).mp h

/- HOL4: !f x xs H Q.
      xs <> [] ==>
      app (p:'ffi ffi_proj) f (x::xs) H Q =
      app_basic p f x H (POSTv g. SEP_EXISTS H'. H' * cond (app p g xs H' Q)) -/
theorem app_ge_2_unfold (p : ffi_proj φ) :
    ∀ f x xs H Q, xs ≠ [] → (app p f (x :: xs) H Q ↔
      app_basic p f x H (POSTv fun g => SEP_EXISTS fun H' => STAR H' (set_sep.cond (app p g xs H' Q)))) := by
  intro f x xs H Q h
  cases xs with
  | nil => contradiction
  | cons => rw [app]

/- HOL4: !f x xs.
      xs <> [] ==>
      app (p:'ffi ffi_proj) f (x::xs) =
      \H Q. app_basic p f x H (POSTv g. SEP_EXISTS H'. H' * cond (app p g xs H' Q)) -/
theorem app_ge_2_unfold_extens (p : ffi_proj φ) :
    ∀ f x xs, xs ≠ [] → app p f (x :: xs) =
      (fun H Q => app_basic p f x H (POSTv fun g => SEP_EXISTS fun H' => STAR H' (set_sep.cond (app p g xs H' Q)))) := by
  intro f x xs h
  funext H Q
  exact propext (app_ge_2_unfold p f x xs H Q h)

/- HOL4: !f xs H H1 H2 Q1 Q.
      app (p:'ffi ffi_proj) f xs H1 Q1 ==>
      H ==>> (H1 * H2) ==>
      (Q1 *+ H2) ==+> (Q *+ GC) ==>
      app p f xs H Q -/
theorem app_wgframe (p : ffi_proj φ) :
    ∀ f xs H H1 H2 Q1 Q, app p f xs H1 Q1 → SEP_IMP H (STAR H1 H2) →
      SEP_IMPPOST (STARPOST Q1 H2) (STARPOST Q GC) → app p f xs H Q := by
  intro f xs
  induction xs generalizing f with
  | nil => simp [app]
  | cons a xs ih =>
    intro H A B R Q ha hp hq
    cases xs with
    | nil =>
      rw [app] at ha ⊢
      exact local_frame_gc _ _ _ _ _ _ (app_basic_local p f a) ha hp hq
    | cons b xs =>
      rw [app] at ha ⊢
      refine local_frame _ _ _ _ _ _ (app_basic_local p f a) ha hp ?_
      rintro r j ⟨u,v,sp,hr,hb⟩
      cases r <;> simp only [POSTv,POST,set_sep.cond] at hr ⊢
      · obtain ⟨J,l,m,⟨he,_⟩,hl,rfl,hj⟩ := hr
        have he' : l = u := by rw [← he]; funext z; simp [UNION,EMPTY]
        rw [← he'] at sp
        exact ⟨STAR J B,j,EMPTY,⟨by funext z; simp [UNION,EMPTY],by unfold DISJOINT; funext z; simp [INTER,EMPTY]⟩,
          ⟨l,v,sp,hl,hb⟩,rfl,ih _ _ J B _ _ hj (fun _ => id) hq⟩
      all_goals exact hr.2.elim

/- HOL4: !f xs H Q Q'.
      app (p:'ffi ffi_proj) f xs H Q ==>
      Q ==+> Q' ==>
      app p f xs H Q' -/
theorem app_weaken (p : ffi_proj φ) :
    ∀ f xs H Q Q', app p f xs H Q → SEP_IMPPOST Q Q' → app p f xs H Q' := by
  intro f xs H Q R h hs
  induction xs generalizing f H with
  | nil => simp [app] at h
  | cons a t ih =>
    cases t with
    | nil =>
      rw [app] at *
      intro i k s sp hi
      obtain ⟨e,b,r,j,g,u,h1,h2,h3,h4⟩ := h i k s sp hi
      exact ⟨e,b,r,j,g,u,h1,h2,hs r j h3,h4⟩
    | cons b t =>
      rw [app] at h ⊢
      intro i k s sp hi
      obtain ⟨e,c,r,j,g,u,h1,h2,h3,h4⟩ := h i k s sp hi
      refine ⟨e,c,r,j,g,u,h1,h2,?_,h4⟩
      cases r <;> simp only [POSTv,POST] at h3 ⊢ <;> try exact h3
      obtain ⟨J,l,m,sl,hl,hm,hj⟩ := h3
      exact ⟨J,l,m,sl,hl,hm,ih _ _ hj⟩

/- HOL4: !f xs. xs <> [] ==> is_local (app (p:'ffi ffi_proj) f xs) -/
theorem app_local (p : ffi_proj φ) :
    ∀ f xs, xs ≠ [] → is_local (app p f xs) := by
  intro f xs hn
  apply is_local_prove
  intro H Q
  refine ⟨local_elim _ _ _,?_⟩
  intro h
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have lift (R : res → hprop) (g : ∀ i, H i → app_basic p f a (fun j => j = i) R) :
        app_basic p f a H R :=
      fun i k s hs hi => g i hi i k s hs rfl
    cases xs with
    | nil =>
      rw [app]
      apply lift
      intro i hi
      obtain ⟨A,B,R,hp,hg,hq⟩ := h i hi
      have e := app_wgframe p f [a] (fun j => j = i) _ _ _ _ hg (by rintro _ rfl; exact hp) hq
      rwa [app] at e
    | cons b xs =>
      rw [app]
      apply lift
      intro i hi
      obtain ⟨A,B,R,hp,hg,hq⟩ := h i hi
      have e := app_wgframe p f (a::b::xs) (fun j => j = i) _ _ _ _ hg (by rintro _ rfl; exact hp) hq
      rwa [app] at e

/- HOL4: !n f.
      n > 1 ==>
      curried (p:'ffi ffi_proj) n f =
      !x. app_basic p f x emp
            (POSTv g. cond (curried p (PRE n) g /\
                 !xs H Q.
                   LENGTH xs = PRE n ==>
                   app p f (x::xs) H Q ==> app p g xs H Q)) -/
theorem curried_ge_2_unfold (p : ffi_proj φ) :
    ∀ n f, n > 1 → (curried p n f ↔ ∀ x, app_basic p f x emp
      (POSTv fun g => set_sep.cond (curried p (n - 1) g ∧ ∀ xs H Q,
        LENGTH xs = n - 1 → app p f (x :: xs) H Q → app p g xs H Q))) := by
  rintro (_ | _ | n) f h
  · omega
  · omega
  · rw [curried]; rfl

/- HOL4: app_basic p f h (SEP_EXISTS x. P x) q ⇔ ∀x. app_basic p f h (P x) q -/
theorem app_basic_SEP_EXISTS {α : Type} (p : ffi_proj φ) :
    ∀ f h (P : α → hprop) q, app_basic p f h (SEP_EXISTS P) q ↔ ∀ x, app_basic p f h (P x) q := by
  intro f x P Q
  constructor
  · exact fun h a i k s hs hi => h i k s hs ⟨a,hi⟩
  · rintro h i k s hs ⟨a,hi⟩
    exact h a i k s hs hi

/- HOL4: ∀args p f q P.
    app p f args (SEP_EXISTS x. P x) q ⇔ ∀x. app p f args (P x) q -/
theorem app_SEP_EXISTS {α : Type} [Nonempty α] :
    ∀ args (p : ffi_proj φ) f q (P : α → hprop), app p f args (SEP_EXISTS P) q ↔ ∀ x, app p f args (P x) q := by
  intro xs p f Q P
  cases xs with
  | nil =>
    rw [app]
    exact ⟨False.elim, fun h => by simpa [app] using h (Classical.ofNonempty : α)⟩
  | cons a xs =>
    cases xs <;> simp only [app,app_basic_SEP_EXISTS]

/- HOL4: (!x v. P x v ==> Q x v) ==>
    (app_basic p v v1 x P ==>
     app_basic p v v1 x Q) -/
theorem app_basic_weaken :
    ∀ (P Q : res → hprop) (p : ffi_proj φ) v v1 x,
      (∀ x v, P x v → Q x v) → app_basic p v v1 x P → app_basic p v v1 x Q := by
  intro P Q p f x H hw h i k s hs hi
  obtain ⟨e,a,r,j,g,u,h1,h2,h3,h4⟩ := h i k s hs hi
  exact ⟨e,a,r,j,g,u,h1,h2,hw _ _ h3,h4⟩

/- HOL4: FFI_part x1 x2 x3 x4 ∉ store2heap refs -/
theorem FFI_part_NOT_IN_store2heap :
    ∀ x1 x2 x3 x4 refs, FFI_part x1 x2 x3 x4 ∉ store2heap refs := by
  intro a b c d xs
  suffices ∀ n, ¬ store2heap_aux n xs (FFI_part a b c d) from this 0
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n
    rw [store2heap_aux]
    rintro (h|h)
    · contradiction
    · exact ih _ h

/- HOL4: FFI_full x1 ∉ store2heap refs -/
theorem FFI_full_NOT_IN_store2heap :
    ∀ x1 refs, FFI_full x1 ∉ store2heap refs := by
  intro a xs
  suffices ∀ n, ¬ store2heap_aux n xs (FFI_full a) from this 0
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n
    rw [store2heap_aux]
    rintro (h|h)
    · contradiction
    · exact ih _ h

/- HOL4: FFI_split ∉ store2heap refs -/
theorem FFI_split_NOT_IN_store2heap :
    ∀ refs, FFI_split ∉ store2heap refs := by
  intro  xs
  suffices ∀ n, ¬ store2heap_aux n xs (FFI_split) from this 0
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n
    rw [store2heap_aux]
    rintro (h|h)
    · contradiction
    · exact ih _ h

/- HOL4: ∀n s. store2heap_aux n s = set (MAPi (λi v. Mem (n+i) v) s) -/
theorem store2heap_aux_MAPi :
    ∀ n s, store2heap_aux n s = LIST_TO_SET (MAPi (fun i v => Mem (n + i) v) s) := by
  intro n s
  induction s generalizing n with
  | nil => funext x; simp [store2heap_aux,EMPTY,LIST_TO_SET,MAPi]
  | cons a s ih =>
    funext x
    simp [store2heap_aux,ih,INSERT,LIST_TO_SET,MAPi,Nat.add_assoc,Nat.add_comm 1]

/- HOL4: store2heap s = set (MAPi Mem s) -/
theorem store2heap_MAPi :
    ∀ s, store2heap s = LIST_TO_SET (MAPi Mem s) := by
  intro s
  simpa [store2heap] using store2heap_aux_MAPi 0 s

/- HOL4: ∀s n x.
    store2heap_aux n (s ++ x) =
    store2heap_aux (n + LENGTH s) x ∪ store2heap_aux n s -/
theorem store2heap_aux_append_many :
    ∀ s n x, store2heap_aux n (s ++ x) = UNION (store2heap_aux (n + LENGTH s) x) (store2heap_aux n s) := by
  intro s
  induction s with
  | nil => intro n x; funext z; simp [LENGTH,store2heap_aux,UNION,EMPTY]
  | cons a s ih =>
    intro n x
    funext z
    simp [LENGTH,store2heap_aux,ih,INSERT,UNION,Nat.add_assoc,Nat.add_comm 1,or_assoc,or_left_comm]

/- HOL4: ∀s x.
    store2heap (s ++ x) = store2heap s ∪ store2heap_aux (LENGTH s) x -/
theorem store2heap_append_many :
    ∀ s x, store2heap (s ++ x) = UNION (store2heap s) (store2heap_aux (LENGTH s) x) := by
  intro s x
  funext z
  simp [store2heap,store2heap_aux_append_many,UNION,or_comm]

/- HOL4: st2heap p (st with refs := r1 ++ r2) =
   st2heap p (st with refs := r1) ∪ store2heap_aux (LENGTH r1) r2 -/
theorem st2heap_with_refs_append :
    ∀ (p : ffi_proj φ) (st : state φ) r1 r2,
      st2heap p {st with refs := r1 ++ r2} = UNION (st2heap p {st with refs := r1}) (store2heap_aux (LENGTH r1) r2) := by
  intro p s a b
  funext z
  simp [st2heap,store2heap_append_many,UNION,or_assoc,or_left_comm,or_comm]

/- HOL4: (POSTv v. &f v) r h ⇔ ∃v. r = Val v ∧ f v ∧ h = ∅ -/
theorem POSTv_cond :
    ∀ (f : v → Prop) r h, POSTv (fun v => set_sep.cond (f v)) r h ↔ ∃ v, r = cfHeapsBase.Val v ∧ f v ∧ h = EMPTY := by
  intro f r h
  cases r <;> simp [POSTv,POST,set_sep.cond,and_comm]

/- HOL4: SPLIT (st2heap p s') (st2heap p s, h_g) ∧
   LENGTH s.refs ≤ LENGTH s'.refs ∧ s'.ffi = s.ffi ⇒
   s.refs ≼ s'.refs -/
theorem SPLIT_st2heap_length_leq :
    ∀ (p : ffi_proj φ) s' s h_g, SPLIT (st2heap p s') (st2heap p s,h_g) ∧ LENGTH s.refs ≤ LENGTH s'.refs ∧
      s'.ffi = s.ffi → isPREFIX s.refs s'.refs := by
  rintro p t s g ⟨⟨he,_⟩,_,_⟩
  have hm (n : Nat) (x : store_v v) (h : store2heap s.refs (Mem n x)) :
      store2heap t.refs (Mem n x) := by
    have hi : st2heap p t (Mem n x) := by rw [← he]; exact .inl (.inl h)
    rcases hi with h | h
    · exact h
    · change ffi2heap p t.ffi _ at h
      unfold ffi2heap at h
      split at h
      · rcases h with h | ⟨_,_,_,_,h,_⟩ <;> contradiction
      · rcases h with h | h
        · contradiction
        · exact h.elim
  have aux (i : Nat) (ys : store v) (n : Nat) (x : store_v v)
      (h : store2heap_aux i ys (Mem n x)) : i ≤ n := by
    induction ys generalizing i with
    | nil => exact False.elim h
    | cons y ys ih =>
      rw [store2heap_aux] at h
      rcases h with h | h
      · cases h; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih _ h)
  suffices ∀ (xs ys : store v) i, (∀ n x, store2heap_aux i xs (Mem n x) →
      store2heap_aux i ys (Mem n x)) → isPREFIX xs ys from this _ _ 0 hm
  intro xs
  induction xs with
  | nil => simp [isPREFIX]
  | cons x xs ih =>
    intro ys i h
    have hi := h i x (by rw [store2heap_aux]; exact .inl rfl)
    cases ys with
    | nil => exact False.elim hi
    | cons y ys =>
      rw [store2heap_aux] at hi
      rw [isPREFIX]
      constructor
      · rcases hi with h | h
        · cases h; rfl
        · exact (Nat.not_succ_le_self _ (aux _ _ _ _ h)).elim
      · apply ih ys (i+1)
        intro n z hz
        have hn := h n z (by rw [store2heap_aux]; exact .inr hz)
        rw [store2heap_aux] at hn
        rcases hn with he | he
        · cases he; exact (Nat.not_succ_le_self _ (aux _ _ _ _ hz)).elim
        · exact he

/- HOL4: (!x. P x) <=> (!x1 x2. P (Mem x1 x2)) /\
                  (P FFI_split) /\
                  (!x3 x4 x2 x1. P (FFI_part x1 x2 x3 x4)) /\
                  (!x1. P (FFI_full x1)) -/
theorem forall_cases :
    ∀ (P : heap_part → Prop), (∀ x, P x) ↔ (∀ x1 x2, P (Mem x1 x2)) ∧ P FFI_split ∧
      (∀ x3 x4 x2 x1, P (FFI_part x1 x2 x3 x4)) ∧ (∀ x1, P (FFI_full x1)) := by
  intro P
  constructor
  · exact fun h => ⟨fun _ _ => h _, h _,fun _ _ _ _ => h _, fun _ => h _⟩
  · rintro ⟨h,s,p,f⟩ x
    cases x
    · apply h
    · exact s
    · apply p
    · apply f

/- HOL4: SPLIT x (y UNION y1,y2) ==> y1 SUBSET x -/
theorem SPLIT_UNION_IMP_SUBSET {α : Type} :
    ∀ (x : set α) y y1 y2, SPLIT x (UNION y y1,y2) → SUBSET y1 x := by
  rintro x y a b ⟨h,_⟩ z hz
  rw [← h]
  exact .inl (.inr hz)

/- HOL4: ~(MEM n xs) /\ EVERY (ffi_has_index_in xs) ys ==>
    FILTER (ffi_has_index_in [n]) ys = [] -/
theorem FILTER_ffi_has_index_in_EQ_NIL :
    ∀ n xs ys, ¬ MEM n xs ∧ EVERY (ffi_has_index_in xs) ys → FILTER (ffi_has_index_in [n]) ys = [] := by
  rintro n xs ys ⟨hn,hy⟩
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    have hf : ¬ ffi_has_index_in [n] a := by
      intro he
      have ha := hy.1
      rcases a with ⟨(_ | _),_,_⟩ <;> simp [ffi_has_index_in] at he ha
      exact hn (he ▸ ha)
    rw [FILTER,if_neg hf,ih hy.2]

/- HOL4: !ys zs xs x.
      MEM x xs /\
      FILTER (ffi_has_index_in xs) ys = FILTER (ffi_has_index_in xs) zs ==>
      FILTER (ffi_has_index_in [x]) ys = FILTER (ffi_has_index_in [x]) zs -/
theorem FILTER_ffi_has_index_in_MEM :
    ∀ ys zs xs x, MEM x xs ∧ FILTER (ffi_has_index_in xs) ys = FILTER (ffi_has_index_in xs) zs →
      FILTER (ffi_has_index_in [x]) ys = FILTER (ffi_has_index_in [x]) zs := by
  rintro ys zs xs x ⟨hx,h⟩
  have aux (l : List io_event) :
      FILTER (ffi_has_index_in [x]) (FILTER (ffi_has_index_in xs) l) =
      FILTER (ffi_has_index_in [x]) l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [FILTER]
      split
      · simp only [FILTER,ih]
      · rename_i hn
        have hf : ¬ ffi_has_index_in [x] a := by
          rcases a with ⟨(_ | _),_,_⟩ <;> simp [ffi_has_index_in] at hn ⊢
          exact fun he => hn (he.symm ▸ hx)
        rw [FILTER,if_neg hf,ih]
  rw [← aux ys,h,aux]

/- HOL4: !xs l.
      (!io_ev. MEM io_ev l ==>
        ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs') /\
      (∀n. LENGTH (FILTER (ffi_has_index_in [n]) (xs ++ l)) =
           LENGTH (FILTER (ffi_has_index_in [n]) xs)) ==>
      l = [] -/
theorem LENGTH_FILTER_EQ_IMP_EMPTY :
    ∀ xs l, (∀ io_ev, MEM io_ev l → ∃ s bs bs', io_ev = IO_event (ExtCall s) bs bs') ∧
      (∀ n, LENGTH (FILTER (ffi_has_index_in [n]) (xs ++ l)) = LENGTH (FILTER (ffi_has_index_in [n]) xs)) → l = [] := by
  rintro xs (_ | ⟨a,l⟩) ⟨ha,h⟩
  · rfl
  obtain ⟨s,b,c,rfl⟩ := ha a (by simp [MEM])
  specialize h s
  induction xs with
  | nil => simp [FILTER,ffi_has_index_in,LENGTH] at h
  | cons x xs ih =>
    simp only [List.cons_append,FILTER] at h
    split at h <;> simp_all [LENGTH]

/- HOL4: !s. x IN h_g /\ DISJOINT s h_g ==> ~(x IN s) -/
theorem IN_DISJOINT_LEMMA1 {α : Type} :
    ∀ (x : α) (h_g : set α) s, x ∈ h_g ∧ DISJOINT s h_g → x ∉ s := by
  rintro x g s ⟨hg,h⟩ hs
  have h' : INTER s g x := ⟨hs,hg⟩
  unfold DISJOINT at h
  rw [h] at h'
  exact h'

/- HOL4: parts_ok s1 (p0,p1) /\ parts_ok s2 (p0,p1) /\
    FFI_part x1 x2 x3 x4 ∈ ffi2heap (p0,p1) s1 ==>
    ?y1 y2 y4. FFI_part y1 y2 x3 y4 ∈ ffi2heap (p0,p1) s2 -/
theorem FFI_part_EXISTS :
    ∀ (s1 : ffi_state φ) s2 p0 p1 x1 x2 x3 x4, parts_ok s1 (p0,p1) ∧ parts_ok s2 (p0,p1) ∧
      FFI_part x1 x2 x3 x4 ∈ ffi2heap (p0,p1) s1 → ∃ y1 y2 y4, FFI_part y1 y2 x3 y4 ∈ ffi2heap (p0,p1) s2 := by
  rintro s t f p a b c d ⟨hs,ht,h⟩
  change ffi2heap (f,p) s _ at h
  rw [ffi2heap,if_pos hs] at h
  rcases h with h | ⟨u,v,w,l,he,hp,hn,_⟩
  · contradiction
  cases he
  obtain ⟨x,hx⟩ := ht.2.2.1 _ _ hp
  refine ⟨x,b,FILTER (ffi_has_index_in c) t.io_events,?_⟩
  change ffi2heap (f,p) t _
  rw [ffi2heap,if_pos ht]
  exact .inr ⟨_,_,_,_,rfl,hp,hn,rfl,hx⟩

/- HOL4: !p1 x x2 y2.
      ALL_DISTINCT (FLAT (MAP FST p1)) /\ x <> [] /\
      MEM (x,x2) p1 /\ MEM (x,y2) p1 ==> x2 = y2 -/
theorem ALL_DISTINCT_FLAT_MEM_IMP {α β : Type} :
    ∀ (p1 : List (List α × β)) x x2 y2, ALL_DISTINCT (FLAT (MAP Prod.fst p1)) ∧ x ≠ [] ∧
      MEM (x,x2) p1 ∧ MEM (x,y2) p1 → x2 = y2 := by
  intro ps x a b
  have aux (xs ys : List α) (h : ALL_DISTINCT (xs ++ ys)) :
      ALL_DISTINCT ys ∧ ∀ z ∈ xs, z ∉ ys := by
    induction xs with
    | nil => simp_all
    | cons v xs ih =>
      simp only [List.cons_append,ALL_DISTINCT,List.mem_append] at h
      obtain ⟨ht,hd⟩ := ih h.2
      refine ⟨ht,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact fun he => h.1 (.inr he)
      · exact hd _ hz
  induction ps with
  | nil => simp [MEM]
  | cons u ps ih =>
    rcases u with ⟨ys,c⟩
    rintro ⟨hd,hn,ha,hb⟩
    obtain ⟨ht,hf⟩ := aux ys (FLAT (MAP Prod.fst ps)) hd
    have diff (d : β) (h : (x,d) ∈ ps) : x ≠ ys := by
      rintro rfl
      cases x with
      | nil => contradiction
      | cons z zs =>
        apply hf z (by simp)
        have hf : ∀ l : List (List α), FLAT l = l.flatten := by intro l; induction l <;> simp_all [FLAT]
        rw [hf]
        apply List.mem_flatten.mpr
        exact ⟨_, List.mem_map.mpr ⟨_,h,rfl⟩,List.mem_cons_self⟩
    rcases List.mem_cons.mp ha with he | he <;> rcases List.mem_cons.mp hb with hg | hg
    · exact (Prod.mk.inj he).2.trans (Prod.mk.inj hg).2.symm
    · exact (diff _ hg (Prod.mk.inj he).1).elim
    · exact (diff _ he (Prod.mk.inj hg).1).elim
    · exact ih ⟨ht,hn,he,hg⟩

/- HOL4: parts_ok s1 (p0,p1) /\ parts_ok s2 (p0,p1) /\
    FFI_part x1 x2 x3 x4 ∈ ffi2heap (p0,p1) s1 /\
    FFI_part y1 y2 x3 y4 ∈ ffi2heap (p0,p1) s1 ==>
    x1 = y1 /\ x2 = y2 /\ x4 = y4 -/
theorem FFI_part_11 :
    ∀ (s1 : ffi_state φ) s2 p0 p1 x1 x2 x3 x4 y1 y2 y4, parts_ok s1 (p0,p1) ∧ parts_ok s2 (p0,p1) ∧
      FFI_part x1 x2 x3 x4 ∈ ffi2heap (p0,p1) s1 ∧ FFI_part y1 y2 x3 y4 ∈ ffi2heap (p0,p1) s1 →
      x1 = y1 ∧ x2 = y2 ∧ x4 = y4 := by
  rintro s t f p a b c d x y z ⟨hs,_,h,g⟩
  change ffi2heap (f,p) s _ at h g
  rw [ffi2heap,if_pos hs] at h g
  rcases h with h | ⟨_,_,_,_,he,hp,hn,rfl,ha⟩
  · contradiction
  rcases g with g | ⟨_,_,_,_,ge,gp,_,rfl,ga⟩
  · contradiction
  cases he
  cases ge
  have hf : ∀ l : List (List mlstring), FLAT l = l.flatten := by intro l; induction l <;> simp_all [FLAT]
  cases c with
  | nil => contradiction
  | cons n ns =>
    exact ⟨Option.some.inj ((ha n (by simp)).symm.trans (ga n (by simp))),
      ALL_DISTINCT_FLAT_MEM_IMP p _ _ _ ⟨by rw [hf]; exact hs.1,hn,hp,gp⟩,rfl⟩

/- HOL4: SPLIT (st2heap p st') (st2heap p st, h_g) ⇒
   !n. FILTER (ffi_has_index_in [n]) st'.ffi.io_events =
       FILTER (ffi_has_index_in [n]) st.ffi.io_events -/
theorem SPLIT_st2heap_ffi :
    ∀ (p : ffi_proj φ) st' st h_g, SPLIT (st2heap p st') (st2heap p st,h_g) →
      ∀ n, FILTER (ffi_has_index_in [n]) st'.ffi.io_events = FILTER (ffi_has_index_in [n]) st.ffi.io_events := by
  rintro ⟨f,p⟩ t s g ⟨he,_⟩ n
  have sub (x) (hx : ffi2heap (f,p) s.ffi x) : st2heap (f,p) t x := by
    rw [← he]; exact .inl (.inr hx)
  by_cases h : parts_ok s.ffi (f,p)
  · have splitmem : ffi2heap (f,p) s.ffi FFI_split := by
      rw [ffi2heap,if_pos h]; exact .inl rfl
    have ht : parts_ok t.ffi (f,p) := by
      apply Classical.byContradiction
      intro hn
      rcases sub _ splitmem with hg|hg
      · exact FFI_split_NOT_IN_store2heap _ hg
      rw [ffi2heap,if_neg hn] at hg
      rcases hg with hg|hg
      · contradiction
      · exact hg.elim
    by_cases hn : n ∈ (p.map Prod.fst).flatten
    · obtain ⟨ns,hm,hi⟩ := List.mem_flatten.mp hn
      obtain ⟨⟨ns,u⟩,hu,rfl⟩ := List.mem_map.mp hm
      obtain ⟨q,hq⟩ := h.2.2.1 _ _ hu
      have hp : ffi2heap (f,p) s.ffi
          (FFI_part q u ns (FILTER (ffi_has_index_in ns) s.ffi.io_events)) := by
        rw [ffi2heap,if_pos h]
        exact .inr ⟨_,_,_,_,rfl,hu,by intro e; simp [e] at hi,rfl,hq⟩
      rcases sub _ hp with hg|hg
      · exact (FFI_part_NOT_IN_store2heap _ _ _ _ _ hg).elim
      rw [ffi2heap,if_pos ht] at hg
      rcases hg with hg|⟨_,_,_,_,eq,_,_,hm,_⟩
      · contradiction
      cases eq
      exact FILTER_ffi_has_index_in_MEM _ _ _ _ ⟨hi,hm.symm⟩
    · rw [FILTER_ffi_has_index_in_EQ_NIL n _ _ ⟨hn,ht.2.1⟩,
          FILTER_ffi_has_index_in_EQ_NIL n _ _ ⟨hn,h.2.1⟩]
  · have hf : ffi2heap (f,p) s.ffi (FFI_full s.ffi.io_events) := by
      rw [ffi2heap,if_neg h]; exact .inl rfl
    rcases sub _ hf with hg|hg
    · exact (FFI_full_NOT_IN_store2heap _ _ hg).elim
    rw [ffi2heap] at hg
    split at hg
    · rcases hg with hg|⟨_,_,_,_,hg,_⟩ <;> contradiction
    · rcases hg with hg|hg
      · rw [heap_part.FFI_full.inj hg]
      · exact hg.elim

/- HOL4: (Arrow a b) f v ==>
    !x v1.
      a x v1 ==>
      app_basic (p:'ffi ffi_proj) v v1 emp (POSTv v. &b (f x) v) -/
theorem Arrow_IMP_app_basic {α β : Type} (p : ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) :
    ∀ f v, ml_translator.Arrow a b f v → ∀ x v1, a x v1 → app_basic p v v1 emp (POSTv fun v => set_sep.cond (b (f x) v)) := by
  intro f u hf x y hy i k s hs hi
  obtain ⟨e,a,more,po,z,ho,⟨_,c,d,hr⟩,hz⟩ := hf x y hy s.refs s.ptr_eq_oracle
  obtain ⟨c',d',hg⟩ := evaluate_ffi_etc_intro _ _ _ _ _ s
    ⟨hr,by simp,rfl,rfl,rfl,rfl,by simp,rfl⟩
  have hk : k = st2heap p s := by
    change i = EMPTY at hi
    rw [← hs.1]
    funext z; simp [hi,UNION,EMPTY]
  let t := {s with refs := s.refs ++ more, clock := d', ptr_eq_oracle := po}
  refine ⟨e,a,cfHeapsBase.Val z,EMPTY,store2heap_aux (LENGTH s.refs) more,st2heap p t,?_,ho,
    ⟨rfl,hz⟩,c',t,hg,rfl,rfl,rfl⟩
  rw [hk]
  have eq : st2heap p t = UNION (st2heap p s) (store2heap_aux (LENGTH s.refs) more) :=
    st2heap_with_refs_append p s s.refs more
  rw [eq]
  have dis : DISJOINT (st2heap p s) (store2heap_aux (LENGTH s.refs) more) := by
    funext u
    apply propext
    refine ⟨fun h => ?_,fun h => False.elim h⟩
    rcases h with ⟨ha,hb⟩
    cases u with
    | Mem n x =>
      rcases ha with he | he
      · exact Nat.not_le.mpr (store2heap_IN_LENGTH _ _ _ he) (store2heap_aux_IN_bound _ _ _ _ hb)
      · exact Mem_NOT_IN_ffi2heap _ _ _ _ he
    | FFI_split => exact FFI_split_NOT_IN_store2heap_aux _ _ hb
    | FFI_part => exact FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _ hb
    | FFI_full => exact FFI_full_NOT_IN_store2heap_aux _ _ _ hb
  exact ⟨by funext z; simp [UNION,EMPTY],by unfold DISJOINT; funext z; simp [INTER,EMPTY],dis,by unfold DISJOINT; funext z; simp [INTER,EMPTY]⟩

/- HOL4: do_app (refs,ffi) op vs = SOME ((refs',ffi'),r) ==>
    ?l. ffi'.io_events = ffi.io_events ++ l /\
      !io_ev. MEM io_ev l ==>
        ?s bs bs'. io_ev = IO_event (ExtCall s) bs bs' -/
theorem do_app_io_events_ExtCall :
    ∀ refs (ffi : ffi_state φ) op vs refs' ffi' r, do_app (refs,ffi) op vs = some ((refs',ffi'),r) →
      ∃ l, ffi'.io_events = ffi.io_events ++ l ∧ ∀ io_ev, MEM io_ev l → ∃ s bs bs', io_ev = IO_event (ExtCall s) bs bs' := by
  intro rs f o vs us g r h
  by_cases he : f = g
  · exact ⟨[],by simp [he],by simp [MEM]⟩
  obtain ⟨s,c,l,ws,t,ws',b,_,_,_,_,_,_,_,_,_,hg⟩ :=
    do_app_ffi_changed _ _ _ _ _ _ _ ⟨h,he⟩
  refine ⟨_,hg,?_⟩
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact ⟨_,_,_,rfl⟩

/- HOL4: (!(st:'ffi semanticPrimitives$state) env exp l io_ev.
    !st' res. evaluate st env exp = (st',res) /\
      st'.ffi.io_events = st.ffi.io_events ++ l /\
      MEM io_ev l ==>
        ?s bs bs'.
          io_ev = IO_event (ExtCall s) bs bs') /\
  (!(st:'ffi semanticPrimitives$state) env v pes err_v st' res l io_ev.
    evaluate_match st env v pes err_v = (st',res) /\
       st'.ffi.io_events = st.ffi.io_events ++ l /\
       MEM io_ev l ==>
        ?s bs bs'.
          io_ev = IO_event (ExtCall s) bs bs') /\
  (!(st:'ffi semanticPrimitives$state) env d st' res l io_ev.
    evaluate_decs st env d = (st',res) /\
    st'.ffi.io_events = st.ffi.io_events ++ l /\
        MEM io_ev l ==>
          ?s bs bs'.
            io_ev = IO_event (ExtCall s) bs bs') -/
theorem evaluate_ExtCall :
    (∀ (st : state φ) env exp l io_ev st' res,
         evaluate st env exp = (st',res) ∧ st'.ffi.io_events = st.ffi.io_events ++ l ∧ MEM io_ev l →
         ∃ s bs bs', io_ev = IO_event (ExtCall s) bs bs') ∧
      (∀ (st : state φ) env v pes err_v st' res l io_ev,
         evaluate_match st env v pes err_v = (st',res) ∧ st'.ffi.io_events = st.ffi.io_events ++ l ∧ MEM io_ev l →
         ∃ s bs bs', io_ev = IO_event (ExtCall s) bs bs') ∧
      ∀ (st : state φ) env d st' res l io_ev,
        evaluate_decs st env d = (st',res) ∧ st'.ffi.io_events = st.ffi.io_events ++ l ∧ MEM io_ev l →
        ∃ s bs bs', io_ev = IO_event (ExtCall s) bs bs' := by
  let mark := fun x : io_event => match x with | .IO_event (.ExtCall _) _ _ => false | _ => true
  let seen := fun f : ffi_state φ => f.io_events.filter mark
  have step (rs f o vs us g r) (h : do_app (rs,f) o vs = some ((us,g),r)) : seen g = seen f := by
    obtain ⟨l,hl,hx⟩ := do_app_io_events_ExtCall _ _ _ _ _ _ _ h
    have hn : l.filter mark = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hm
      obtain ⟨_,_,_,rfl⟩ := hx _ hm
      simp [mark]
    simp [seen,hl,hn]
  have finish (s t : state φ) (h : seen t.ffi = seen s.ffi) (l : List io_event)
      (he : t.ffi.io_events = s.ffi.io_events ++ l) (x) (hx : MEM x l) :
      ∃ n b c, x = IO_event (ExtCall n) b c := by
    simp [seen,he] at h
    have hg := h x hx
    rcases x with ⟨(_|_),_,_⟩ <;> simp [mark] at *
  have main :
      (∀ (s : state φ) e xs, seen (evaluate s e xs).1.ffi = seen s.ffi) ∧
      (∀ (s : state φ) e x ps err, seen (evaluate_match s e x ps err).1.ffi = seen s.ffi) ∧
      (∀ (s : state φ) e ds, seen (evaluate_decs s e ds).1.ffi = seen s.ffi) := by
    apply full_evaluate_ind
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intros
      rw [full_evaluate_def.1]
    · intros
      rw [full_evaluate_def.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.1]
      first | rfl | assumption | (split <;> rfl)
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.1]
      rename_i h
      obtain ⟨ha,hb,hc,h⟩ := h
      split
      · rename_i u vs he
        rw [he] at h
        change seen u.ffi = _ at h
        split
        · split
          · exact h
          · split
            · exact h
            · exact (ha _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,rfl,by assumption⟩).trans h
        · split
          · split <;> try exact h
            split <;> try exact h
            split <;> try exact h
            rename_i hp _ env a hop hn
            have hh := hc _ _ _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,hp,rfl,hop,rfl,hn⟩
            split <;> rename_i hv <;> rw [hv] at hh <;> first | exact hh.trans h | (split <;> exact hh.trans h)
          · split
            · split
              · split
                · rename_i he'
                  exact (congrArg seen (do_eval_res_ffi _ _ _ _ he')).trans h
                · rename_i d env ds he'
                  have hh := (congrArg seen (do_eval_res_ffi _ _ _ _ he')).trans h
                  split
                  · exact hh
                  · have hv := hb _ _ _ _ _ _ _ _ _ ⟨he,rfl,by assumption,by assumption,by assumption,
                      by assumption,he',rfl,rfl,rfl,by assumption⟩
                    split <;> rename_i hx <;> rw [hx] at hv <;>
                      first | exact hv.trans hh | (split <;> exact hv.trans hh)
                · rename_i he'
                  exact (congrArg seen (do_eval_res_ffi _ _ _ _ he')).trans h
              · exact h
            · split
              · split <;> first | exact h | (split <;> exact h)
              · split
                · exact h
                · rename_i hg
                  exact (step _ _ _ _ _ _ _ hg).trans h
      · rename_i he
        rw [he] at h
        exact h
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      first | rfl | assumption | (split <;> rfl)
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      first | rfl | assumption | (split <;> rfl)
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      first | rfl | assumption | (split <;> rfl)
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      first | rfl | assumption | (split <;> rfl)
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      first | rfl | assumption | (split <;> rfl)
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      repeat' split
      all_goals grind
    · intros
      rw [full_evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      rename_i h
      obtain ⟨ih,h⟩ := h
      split <;> rename_i he <;> rw [he] at h <;> dsimp only at h
      all_goals first | exact h | (repeat' split) <;> grind
  refine ⟨?_,?_,?_⟩
  · rintro s e xs l x t r ⟨he,hl,hx⟩
    exact finish s t (by simpa [he] using main.1 s e xs) l hl x hx
  · rintro s e v ps err t r l x ⟨he,hl,hx⟩
    exact finish s t (by simpa [he] using main.2.1 s e v ps err) l hl x hx
  · rintro s e ds t r l x ⟨he,hl,hx⟩
    exact finish s t (by simpa [he] using main.2.2 s e ds) l hl x hx

/- HOL4: (∀x v1. a x v1 ⇒ app_basic p v v1 emp (POSTv v. cond (b (f x) v))) ⇒
   Arrow a b f v -/
theorem app_basic_IMP_Arrow {α β : Type} [Nonempty φ] (p : ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) :
    ∀ (f : α → β) v, (∀ x v1, a x v1 → app_basic p v v1 emp (POSTv fun v => set_sep.cond (b (f x) v))) →
      ml_translator.Arrow a b f v := by
  intro f u h x y hy rs po
  let s := {ml_prog.init_state (initial_ffi_state (fun _ _ _ _ => Oracle_final FFI_failed)
    (Classical.ofNonempty : φ)) with refs := rs, ptr_eq_oracle := po}
  have sp : SPLIT (st2heap p s) (EMPTY, st2heap p s) :=
    ⟨by funext z; simp [UNION,EMPTY],by unfold DISJOINT; funext z; simp [INTER,EMPTY]⟩
  obtain ⟨e,a,r,i,g,t,hs,ho,hb,he⟩ := h x y hy _ _ _ sp rfl
  obtain ⟨z,rfl,hz,rfl⟩ := (POSTv_cond _ _ _).mp hb
  obtain ⟨k,v,hr,ht,hx,rfl⟩ := he
  unfold evaluate_ck at hr
  have hf : v.ffi = s.ffi := by
    have hm := evaluate_call_FFI_rel.1 {s with clock := k} e [a]
    rw [hr] at hm
    change RTC call_FFI_rel s.ffi v.ffi at hm
    suffices ∀ a b, RTC call_FFI_rel a b → a = s.ffi → b = s.ffi from this _ _ hm rfl
    intro a b hab
    induction hab with
    | refl => exact id
    | step a b c h _ ih =>
      intro ha
      apply ih
      obtain ⟨n,conf,bs,u,hu⟩ := h
      rw [ha,call_FFI] at hu
      split at hu
      · change FFI_final _ = FFI_return _ _ at hu
        contradiction
      · cases hu; rfl
  have sp' : SPLIT (st2heap p v) (st2heap p s,g) := by
    refine ⟨?_,hs.2.2.1⟩
    rw [← hs.1]
    funext z
    simp [UNION,EMPTY]
  have hp : isPREFIX rs v.refs :=
    SPLIT_st2heap_length_leq p v s g ⟨sp',evaluate_refs_length_mono.1 {s with clock := k} _ _ _ _ hr,hf⟩
  have pref (xs ys : store semanticPrimitives.v) (h : isPREFIX xs ys) : ∃ m, ys = xs ++ m := by
    induction xs generalizing ys with
    | nil => exact ⟨ys,rfl⟩
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨m,hm⟩ := ih ys h.2
        exact ⟨m,by rw [hm,h.1]; rfl⟩
  obtain ⟨more,hm⟩ := pref _ _ hp
  obtain ⟨i,j,he⟩ := evaluate_ffi_etc_intro _ _ _ _ _ (ml_translator.build_state rs po)
    ⟨hr,by simp,hf,ht,hx,rfl,by simp,rfl⟩
  rw [hm] at he
  exact ⟨e,a,more,v.ptr_eq_oracle,z,ho,⟨rfl,i,j,he⟩,hz⟩

/- HOL4: Arrow a b f fv ⇔ (∀x xv. a x xv ⇒ app_basic p fv xv emp (POSTv v'. &b (f x) v')) -/
theorem Arrow_eq_app_basic {α β : Type} [Nonempty φ] (p : ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) :
    ∀ f fv, ml_translator.Arrow a b f fv ↔ ∀ x xv, a x xv → app_basic p fv xv emp (POSTv fun v' => set_sep.cond (b (f x) v')) := by
  exact fun f u => ⟨Arrow_IMP_app_basic p a b f u,app_basic_IMP_Arrow p a b f u⟩

/- HOL4: curried (p:'ffi ffi_proj) 2 f ∧
  (∀x xv y yv.
    a x xv ∧ b y yv ⇒
    app p f [xv; yv] emp (POSTv v. &c (g x y) v)) ⇒
  Arrow a (Arrow b c) g f -/
theorem app2_IMP_Arrow {α β γ : Type} [Nonempty φ] (p : ffi_proj φ) (a : α → v → Prop) (b : β → v → Prop) (c : γ → v → Prop) :
    ∀ (g : α → β → γ) f, curried p 2 f ∧ (∀ x xv y yv, a x xv ∧ b y yv →
      app p f [xv, yv] emp (POSTv fun v => set_sep.cond (c (g x y) v))) → ml_translator.Arrow a (ml_translator.Arrow b c) g f := by
  rintro g f ⟨hc,ha⟩
  apply app_basic_IMP_Arrow p
  intro x xv hx
  rw [curried] at hc
  refine app_basic_weaken _ _ _ _ _ _ ?_ (hc xv)
  intro r i h
  obtain ⟨u,rfl,⟨_,hu⟩,rfl⟩ := (POSTv_cond _ _ _).mp h
  refine (POSTv_cond _ _ _).mpr ⟨u,rfl,?_,rfl⟩
  apply app_basic_IMP_Arrow p
  intro y yv hy
  have h := hu [yv] emp _ rfl (ha x xv y yv ⟨hx,hy⟩)
  rwa [app] at h

end cfApp
