import CakeML.Characteristic.CfHeapsBase

noncomputable section
open Classical
namespace cfHeaps
open HOL mlstring cfHeapsBase set_sep


/- HOL4: Definition local_def:
  local cf (H: hprop) (Q: res -> hprop) =
    !(h: heap). H h ==> ?H1 H2 Q1.
      (H1 * H2) h /\
      cf H1 Q1 /\
      (Q1 *+ H2 ==+> Q *+ GC) -/
def «local» (cf : hprop → (res → hprop) → Prop) (H : hprop) (Q : res → hprop) :=
  ∀ h, H h → ∃ H1 H2 Q1, STAR H1 H2 h ∧ cf H1 Q1 ∧ SEP_IMPPOST (STARPOST Q1 H2) (STARPOST Q GC)
/- HOL4: Definition is_local_def:
  is_local cf = (cf = local cf) -/
def is_local (cf : hprop → (res → hprop) → Prop) := cf = «local» cf

/- HOL4: !H1 H1' H H' H2.
    H1 ==>> H1' ==>
    H ==>> H1 * H2 /\
    H1' * H2 ==>> H' ==>
    H ==>> H' -/
end cfHeaps

namespace Aux.M5PartB
open HOL cfHeapsBase set_sep
variable {α : Type}

theorem disjointIff (a b : set α) : DISJOINT a b ↔ ∀ x, a x → b x → False := by
  constructor
  · intro h x
    have e := congrFun h x
    simpa [INTER, EMPTY] using e
  · intro h
    funext x
    simp [INTER, EMPTY]
    exact h x

theorem starComm (A B : set (set α)) : STAR A B = STAR B A := by
  have swap (P Q : set (set α)) : SEP_IMP (STAR P Q) (STAR Q P) := by
    rintro h ⟨a,b,⟨e,d⟩,ha,hb⟩
    refine ⟨b,a,⟨?_,(disjointIff _ _).mpr fun x l r => (disjointIff _ _).mp d x r l⟩,hb,ha⟩
    rw [← e]
    funext x
    simp [UNION, or_comm]
  exact funext fun h => propext ⟨swap A B h, swap B A h⟩

theorem starAssoc (A B C : set (set α)) : STAR (STAR A B) C = STAR A (STAR B C) := by
  funext h
  apply propext
  simp only [STAR, SPLIT, disjointIff]
  constructor
  · rintro ⟨ab,c,⟨e,d⟩,⟨a,b,⟨rfl,d'⟩,ha,hb⟩,hc⟩
    refine ⟨a,UNION b c,⟨?_,?_⟩,ha,b,c,⟨rfl,?_⟩,hb,hc⟩
    · rw [← e]
      funext x
      simp [UNION, or_assoc]
    · exact fun x u v => Or.elim v (d' x u) (d x (.inl u))
    · exact fun x u => d x (.inr u)
  · rintro ⟨a,bc,⟨e,d⟩,ha,b,c,⟨rfl,d'⟩,hb,hc⟩
    refine ⟨UNION a b,c,⟨?_,?_⟩,⟨a,b,⟨rfl,?_⟩,ha,hb⟩,hc⟩
    · rw [← e]
      funext x
      simp [UNION, or_assoc]
    · exact fun x u v => Or.elim u (fun w => d x w (.inr v)) (fun w => d' x w v)
    · exact fun x u v => d x u (.inl v)

theorem gcAll (h : heap) : GC h := ⟨fun _ => True, trivial⟩

theorem frameEmpty {H : hprop} {h : heap} (hh : H h) : STAR H emp h :=
  ⟨h, EMPTY, (SPLIT_emp2 _ _).mpr rfl, hh, rfl⟩

end Aux.M5PartB

namespace cfHeaps
open HOL mlstring cfHeapsBase set_sep Aux.M5PartB

theorem hchange_lemma' {α : Type} :
    ∀ H1 H1' H H' H2 : set (set α),
      SEP_IMP H1 H1' → SEP_IMP H (STAR H1 H2) ∧ SEP_IMP (STAR H1' H2) H' → SEP_IMP H H' := by
  rintro A B H K C f ⟨g,k⟩ h hh
  obtain ⟨a,b,s,ha,hb⟩ := g h hh
  exact k h ⟨a,b,s,f a ha,hb⟩

/- HOL4: !H1 H1' H H' H2.
    H1 ==>> H1' /\
    H ==>> H1 * H2 /\
    H1' * H2 ==>> H' ==>
    H ==>> H' -/
theorem hchange_lemma {α : Type} :
    ∀ H1 H1' H H' H2 : set (set α),
      SEP_IMP H1 H1' ∧ SEP_IMP H (STAR H1 H2) ∧ SEP_IMP (STAR H1' H2) H' → SEP_IMP H H' := by
  exact fun _ _ _ _ _ h => hchange_lemma' _ _ _ _ _ h.1 h.2

/- HOL4: !cf H Q. cf H Q ==> local cf H Q -/
theorem local_elim :
    ∀ (cf : hprop → (res → hprop) → Prop) H Q, cf H Q → «local» cf H Q := by
  intro F H Q hf h hh
  refine ⟨H,emp,Q,frameEmpty hh,hf,?_⟩
  rintro r s ⟨a,b,sp,ha,_⟩
  exact ⟨a,b,sp,ha,gcAll b⟩

/- HOL4: !cf. local (local cf) = local cf -/
theorem local_local :
    ∀ cf, «local» («local» cf) = «local» cf := by
  intro F
  funext H Q
  apply propext
  refine ⟨?_,local_elim _ _ _⟩
  intro f h hh
  obtain ⟨A,B,R,⟨a,b,sp,ha,hb⟩,g,post⟩ := f h hh
  obtain ⟨C,D,T,cd,k,post'⟩ := g a ha
  refine ⟨C,STAR D B,T,?_,k,?_⟩
  · rw [← starAssoc]
    exact ⟨a,b,sp,cd,hb⟩
  · intro r s hs
    unfold STARPOST at hs
    rw [← starAssoc] at hs
    obtain ⟨t,u,tu,ht,hu⟩ := hs
    have step : STAR (STAR (R r) GC) B s := ⟨t,u,tu,post' r t ht,hu⟩
    rw [starAssoc,starComm GC B,← starAssoc] at step
    obtain ⟨x,y,xy,hx,hy⟩ := step
    have last : STAR (STAR (Q r) GC) GC s := ⟨x,y,xy,post r x hx,hy⟩
    rwa [starAssoc,GC_STAR_GC] at last

/- HOL4: !F. is_local (local F) = T -/
theorem local_is_local :
    ∀ F, is_local («local» F) ↔ True := by
  exact fun F => iff_true_intro (local_local F).symm

/- HOL4: !F. (!H Q. F H Q <=> local F H Q) ==> is_local F -/
theorem is_local_prove :
    ∀ (F : hprop → (res → hprop) → Prop), (∀ H Q, F H Q ↔ «local» F H Q) → is_local F := by
  exact fun F f => funext fun H => funext fun Q => propext (f H Q)

/- HOL4: !F H H1 H2 Q1 Q.
      is_local F ==>
      F H1 Q1 ==>
      H ==>> H1 * H2 ==>
      Q1 *+ H2 ==+> Q *+ GC ==>
      F H Q -/
theorem local_frame_gc :
    ∀ F H H1 H2 Q1 Q, is_local F → F H1 Q1 → SEP_IMP H (STAR H1 H2) →
      SEP_IMPPOST (STARPOST Q1 H2) (STARPOST Q GC) → F H Q := by
  intro F H A B R Q loc hf pre post
  rw [show F = «local» F from loc]
  exact fun h hh => ⟨A,B,R,pre h hh,hf,post⟩

/- HOL4: !H1 H2 Q1 F H Q.
      is_local F ==>
      F H1 Q1 ==>
      H ==>> H1 * H2 ==>
      Q1 *+ H2 ==+> Q ==>
      F H Q -/
theorem local_frame :
    ∀ H1 H2 Q1 F H Q, is_local F → F H1 Q1 → SEP_IMP H (STAR H1 H2) →
      SEP_IMPPOST (STARPOST Q1 H2) Q → F H Q := by
  intro A B R F H Q loc hf pre post
  apply local_frame_gc _ _ _ _ _ _ loc hf pre
  exact fun r h hh => ⟨h,EMPTY,(SPLIT_emp2 _ _).mpr rfl,post r h hh,gcAll _⟩

/- HOL4: !HG H' F H Q.
     is_local F ==>
     H ==>> HG * H' ==>
     F H' Q ==>
     F H Q -/
theorem local_gc_pre_on :
    ∀ HG H' F H Q, is_local F → SEP_IMP H (STAR HG H') → F H' Q → F H Q := by
  intro G A F H Q loc pre hf
  rw [starComm] at pre
  apply local_frame_gc _ _ _ _ _ _ loc hf pre
  rintro r h ⟨a,b,sp,ha,_⟩
  exact ⟨a,b,sp,ha,gcAll _⟩

/- HOL4: !Q' F H Q.
     is_local F ==>
     F H Q' ==>
     Q' ==+> Q *+ GC ==>
     F H Q -/
theorem local_gc_post :
    ∀ Q' F H Q, is_local F → F H Q' → SEP_IMPPOST Q' (STARPOST Q GC) → F H Q := by
  intro R F H Q loc hf post
  apply local_frame_gc _ _ H emp R _ loc hf (fun _ => frameEmpty)
  rwa [STARPOST_emp]

/- HOL4: !F H P Q.
      is_local F ==>
      (P ==> F H Q) ==>
      F (H * cond P) Q -/
theorem local_intro_prop :
    ∀ F H (P : Prop) Q, is_local F → (P → F H Q) → F (STAR H (set_sep.cond P)) Q := by
  intro F H P Q loc f
  rw [show F = «local» F from loc]
  rintro h ⟨a,b,sp,ha,rfl,p⟩
  rw [← (SPLIT_emp2 _ _).mp sp]
  exact local_elim _ _ _ (f p) a ha

/- HOL4: !F A J Q.
      is_local F ==>
      (!x. F (J x) Q) ==>
      F ($SEP_EXISTS J) Q -/
theorem local_extract_exists {α β : Type} :
    ∀ F (_A : α) (J : β → hprop) Q, is_local F → (∀ x, F (J x) Q) → F (SEP_EXISTS J) Q := by
  intro F _ J Q loc f
  rw [show F = «local» F from loc]
  rintro h ⟨x,hx⟩
  exact local_elim _ _ _ (f x) h hx

/- HOL4: !F H P Q.
      is_local F /\
      (P ==> F H Q) ==>
      F (H * cond P) Q -/
theorem hclean_prop :
    ∀ F H (P : Prop) Q, is_local F ∧ (P → F H Q) → F (STAR H (set_sep.cond P)) Q := by
  exact fun _ _ _ _ h => local_intro_prop _ _ _ _ h.1 h.2

/- HOL4: !F P Q.
      is_local F /\
      (P ==> F emp Q) ==>
      F (cond P) Q -/
theorem hclean_prop_single :
    ∀ F (P : Prop) Q, is_local F ∧ (P → F emp Q) → F (set_sep.cond P) Q := by
  rintro F P Q ⟨loc,f⟩
  rw [show F = «local» F from loc]
  exact fun h hh => local_elim _ _ _ (f hh.2) h hh.1

/- HOL4: !F A J Q.
      is_local F /\
      (!x. F (J x) Q) ==>
      F ($SEP_EXISTS J) Q -/
theorem hclean_exists_single {α β : Type} :
    ∀ F (_A : α) (J : β → hprop) Q, is_local F ∧ (∀ x, F (J x) Q) → F (SEP_EXISTS J) Q := by
  exact fun _ a _ _ h => local_extract_exists _ a _ _ h.1 h.2

end cfHeaps
