import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Aux.M10PartD.Thunk
import CakeML.Aux.M10PartD.Relations

/-! Generic simulation lemmas for `closSem.evaluate`: one congruence lemma per expression form. -/

open Classical
noncomputable section
namespace Aux.M10PartF
open HOL closLang closSem closProps
open semanticPrimitives (result error_result Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (exc_rel result_rel)
set_option maxHeartbeats 1000000

variable {κ φ : Type}

abbrev TyErr {α : Type} : result α v := Rerr (Rabort Rtype_error)

/-- Results and final states are related; with `E` a type error of the source is always accepted. -/
def Sim (E : Prop) (VR : v → v → Prop) (SR : state κ φ → state κ φ → Prop)
    (p q : result (List v) v × state κ φ) : Prop :=
  (E ∧ p.1 = TyErr) ∨ (result_rel (LIST_REL VR) VR p.1 q.1 ∧ SR p.2 q.2)

/-- What the congruence lemmas need to know about the two relations. -/
structure Good (VR : v → v → Prop) (SR : state κ φ → state κ φ → Prop) : Prop where
  val : simple_val_rel VR
  st : simple_state_rel VR SR
  clock : ∀ s t, SR s t → s.clock = t.clock
  setClock : ∀ s t n, SR s t → SR { s with clock := n } { t with clock := n }

variable {E : Prop} {VR : v → v → Prop} {SR : state κ φ → state κ φ → Prop}

theorem Good.dec (G : Good VR SR) {s t : state κ φ} (h : SR s t) (n : Nat) :
    SR (dec_clock n s) (dec_clock n t) := by
  have hh := G.setClock s t (s.clock - n) h
  unfold dec_clock
  rw [← G.clock s t h]
  exact hh

theorem Sim.elim {p q : result (List v) v × state κ φ} (h : Sim E VR SR p q) :
    (E ∧ ∃ s, p = (TyErr,s)) ∨
    (∃ vs ws s t, p = (Rval vs,s) ∧ q = (Rval ws,t) ∧ LIST_REL VR vs ws ∧ SR s t) ∨
    (∃ e f s t, p = (Rerr e,s) ∧ q = (Rerr f,t) ∧ exc_rel VR e f ∧ SR s t) := by
  rcases p with ⟨p,s⟩
  rcases q with ⟨q,t⟩
  rcases h with ⟨he,h⟩ | ⟨h,hs⟩
  · exact Or.inl ⟨he,s,by rw [show p = TyErr from h]⟩
  · cases p <;> cases q <;> simp only [result_rel] at h
    · exact Or.inr (Or.inl ⟨_,_,_,_,rfl,rfl,h,hs⟩)
    · exact Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,h,hs⟩)

theorem Sim.tyerr {s : state κ φ} {q : result (List v) v × state κ φ} (he : E) :
    Sim E VR SR (TyErr,s) q := Or.inl ⟨he,rfl⟩

theorem Sim.err {e f : error_result v} {s t : state κ φ} (h : exc_rel VR e f) (hs : SR s t) :
    Sim E VR SR (Rerr e,s) (Rerr f,t) := Or.inr ⟨h,hs⟩

theorem Sim.abort {a : semanticPrimitives.abort} {s t : state κ φ} (hs : SR s t) :
    Sim E VR SR (Rerr (Rabort a),s) (Rerr (Rabort a),t) := Or.inr ⟨rfl,hs⟩

theorem Sim.val {vs ws : List v} {s t : state κ φ} (h : LIST_REL VR vs ws) (hs : SR s t) :
    Sim E VR SR (Rval vs,s) (Rval ws,t) := Or.inr ⟨h,hs⟩

theorem Sim.val1 {x y : v} {s t : state κ φ} (h : VR x y) (hs : SR s t) :
    Sim E VR SR (Rval [x],s) (Rval [y],t) := Or.inr ⟨⟨h,trivial⟩,hs⟩

/-- Case analysis for single expressions. -/
theorem Sim.elim1 {x y : exp} {env env' : List v} {s t : state κ φ}
    (h : Sim E VR SR (evaluate ([x],env,s)) (evaluate ([y],env',t))) :
    (E ∧ ∃ s', evaluate ([x],env,s) = (TyErr,s')) ∨
    (∃ a b s' t', evaluate ([x],env,s) = (Rval [a],s') ∧ evaluate ([y],env',t) = (Rval [b],t') ∧ VR a b ∧ SR s' t') ∨
    (∃ e f s' t', evaluate ([x],env,s) = (Rerr e,s') ∧ evaluate ([y],env',t) = (Rerr f,t') ∧ exc_rel VR e f ∧ SR s' t') := by
  rcases h.elim with h | ⟨vs,ws,s',t',h1,h2,h3,h4⟩ | h
  · exact Or.inl h
  · obtain ⟨a,rfl⟩ := evaluate_SING h1
    obtain ⟨b,rfl⟩ := evaluate_SING h2
    exact Or.inr (Or.inl ⟨a,b,s',t',h1,h2,h3.1,h4⟩)
  · exact Or.inr (Or.inr h)

theorem bool_iff (hv : simple_val_rel VR) {a b : v} (h : VR a b) (p : Prop) :
    closSem.Boolv p = a ↔ closSem.Boolv p = b := by
  constructor
  · intro ha
    cases b with
    | Block t xs =>
      obtain ⟨ys,hy,hl⟩ := (hv.2.1 _ _ _).mp h
      rw [hy] at ha
      simp only [closSem.Boolv,v.Block.injEq] at ha ⊢
      refine ⟨ha.1,?_⟩
      rw [← ha.2] at hl
      cases xs with
      | nil => rfl
      | cons x xs => exact hl.elim
    | Number => rw [(hv.1 _ _).mp h] at ha; simp [closSem.Boolv] at ha
    | Word64 => rw [(hv.2.2.1 _ _).mp h] at ha; simp [closSem.Boolv] at ha
    | ByteVector => rw [(hv.2.2.2.1 _ _).mp h] at ha; simp [closSem.Boolv] at ha
    | RefPtr => rw [(hv.2.2.2.2.1 _ _ _).mp h] at ha; simp [closSem.Boolv] at ha
    | Closure =>
      have := hv.2.2.2.2.2.1 _ _ _ _ _ _ h
      rw [← ha] at this; simp [closSem.Boolv,isClos] at this
    | Recclosure =>
      have := hv.2.2.2.2.2.2 _ _ _ _ _ _ h
      rw [← ha] at this; simp [closSem.Boolv,isClos] at this
  · intro hb
    rw [← hb] at h
    unfold closSem.Boolv at h ⊢
    obtain ⟨ys,hy,hl⟩ := (hv.2.1 _ _ _).mp h
    cases ys with
    | nil => exact hy.symm
    | cons y ys => exact hl.elim

theorem sim_nil {env env' : List v} {s t : state κ φ} (h : SR s t) :
    Sim E VR SR (evaluate ([],env,s)) (evaluate ([],env',t)) := by
  rw [evaluate_def.1,evaluate_def.1]
  exact Sim.val trivial h

theorem sim_cons {x y : exp} {xs ys : List exp} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate ([x],env,s)) (evaluate ([y],env',t)))
    (h2 : ∀ a b s' t', evaluate ([x],env,s) = (Rval [a],s') → evaluate ([y],env',t) = (Rval [b],t') →
      SR s' t' → Sim E VR SR (evaluate (xs,env,s')) (evaluate (ys,env',t'))) :
    Sim E VR SR (evaluate (x::xs,env,s)) (evaluate (y::ys,env',t)) := by
  rw [evaluate_CONS,evaluate_CONS (x := y)]
  rcases h1.elim1 with ⟨he,s',h⟩ | ⟨a,b,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · have hh := h2 a b s' t' e1 e2 hs
    rw [e1,e2]
    dsimp only
    rcases hh.elim with ⟨he,s',h⟩ | ⟨vs,ws,s',t',e1,e2,hvs,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
    · rw [h]; exact Sim.tyerr he
    · rw [e1,e2]; exact Sim.val ⟨hv,hvs⟩ hs
    · rw [e1,e2]; exact Sim.err hv hs
  · rw [e1,e2]; exact Sim.err hv hs

theorem sim_if (G : Good VR SR) {x y z x' y' z' : exp} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate ([x],env,s)) (evaluate ([x'],env',t)))
    (h2 : ∀ a b s' t', evaluate ([x],env,s) = (Rval [a],s') → evaluate ([x'],env',t) = (Rval [b],t') →
      SR s' t' → closSem.Boolv True = a → closSem.Boolv True = b →
      Sim E VR SR (evaluate ([y],env,s')) (evaluate ([y'],env',t')))
    (h3 : ∀ a b s' t', evaluate ([x],env,s) = (Rval [a],s') → evaluate ([x'],env',t) = (Rval [b],t') →
      SR s' t' → closSem.Boolv True ≠ a → closSem.Boolv True ≠ b → closSem.Boolv False = a → closSem.Boolv False = b →
      Sim E VR SR (evaluate ([z],env,s')) (evaluate ([z'],env',t'))) :
    Sim E VR SR (evaluate ([.If k x y z],env,s)) (evaluate ([.If k' x' y' z'],env',t)) := by
  rw [evaluate_def.2.2.2.1,evaluate_def.2.2.2.1]
  rcases h1.elim1 with ⟨he,s',h⟩ | ⟨a,b,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · rw [e1,e2]
    simp only [HD]
    by_cases ht : closSem.Boolv True = a
    · have ht' := (bool_iff G.val hv _).mp ht
      rw [if_pos ht,if_pos ht']
      exact h2 a b s' t' e1 e2 hs ht ht'
    · have ht' : ¬ closSem.Boolv True = b := fun h => ht ((bool_iff G.val hv _).mpr h)
      rw [if_neg ht,if_neg ht']
      by_cases hf : closSem.Boolv False = a
      · have hf' := (bool_iff G.val hv _).mp hf
        rw [if_pos hf,if_pos hf']
        exact h3 a b s' t' e1 e2 hs ht ht' hf hf'
      · have hf' : ¬ closSem.Boolv False = b := fun h => hf ((bool_iff G.val hv _).mpr h)
        rw [if_neg hf,if_neg hf']
        exact Sim.abort hs
  · rw [e1,e2]; exact Sim.err hv hs

theorem sim_let {xs ys : List exp} {x y : exp} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate (xs,env,s)) (evaluate (ys,env',t)))
    (h2 : ∀ vs ws s' t', evaluate (xs,env,s) = (Rval vs,s') → evaluate (ys,env',t) = (Rval ws,t') →
      LIST_REL VR vs ws → SR s' t' → Sim E VR SR (evaluate ([x],vs++env,s')) (evaluate ([y],ws++env',t'))) :
    Sim E VR SR (evaluate ([.Let k xs x],env,s)) (evaluate ([.Let k' ys y],env',t)) := by
  rw [evaluate_def.2.2.2.2.1,evaluate_def.2.2.2.2.1]
  rcases h1.elim with ⟨he,s',h⟩ | ⟨a,b,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · have hh := h2 a b s' t' e1 e2 hv hs
    rw [e1,e2]; exact hh
  · rw [e1,e2]; exact Sim.err hv hs

theorem sim_raise {x y : exp} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate ([x],env,s)) (evaluate ([y],env',t))) :
    Sim E VR SR (evaluate ([.Raise k x],env,s)) (evaluate ([.Raise k' y],env',t)) := by
  rw [evaluate_def.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.1]
  rcases h1.elim1 with ⟨he,s',h⟩ | ⟨a,b,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · rw [e1,e2]; exact Sim.err hv hs
  · rw [e1,e2]; exact Sim.err hv hs

theorem sim_handle {x y x' y' : exp} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate ([x],env,s)) (evaluate ([x'],env',t)))
    (h2 : ∀ a b s' t', evaluate ([x],env,s) = (Rerr (Rraise a),s') → evaluate ([x'],env',t) = (Rerr (Rraise b),t') →
      VR a b → SR s' t' → Sim E VR SR (evaluate ([y],a::env,s')) (evaluate ([y'],b::env',t'))) :
    Sim E VR SR (evaluate ([.Handle k x y],env,s)) (evaluate ([.Handle k' x' y'],env',t)) := by
  rw [evaluate_def.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.1]
  rcases h1.elim1 with ⟨he,s',h⟩ | ⟨a,b,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · rw [e1,e2]; exact Sim.val1 hv hs
  · cases e <;> cases f <;> simp only [exc_rel] at hv
    · have hh := h2 _ _ s' t' e1 e2 hv hs
      rw [e1,e2]; exact hh
    · subst hv
      rw [e1,e2]; exact Sim.abort hs

/-- Relation between the results of `do_install`. -/
def InstR (E : Prop) (VR : v → v → Prop) (SR : state κ φ → state κ φ → Prop)
    (p q : result (List exp) v × state κ φ) : Prop :=
  (E ∧ ∃ s, p = (TyErr,s)) ∨
  (∃ e f s t, p = (Rerr e,s) ∧ q = (Rerr f,t) ∧ exc_rel VR e f ∧ SR s t) ∨
  (∃ es fs s t, p = (Rval es,s) ∧ q = (Rval fs,t) ∧ es ≠ [] ∧ Sim E VR SR (evaluate (es,[],s)) (evaluate (fs,[],t)))

theorem thunk_cases (G : Good VR SR) {vs ws : List v} {s t : state κ φ} (h : LIST_REL VR vs ws) (hs : SR s t) :
    (dest_thunk vs s.refs = BadRef ∧ dest_thunk ws t.refs = BadRef) ∨
    (dest_thunk vs s.refs = NotThunk ∧ dest_thunk ws t.refs = NotThunk) ∨
    ∃ m a b c p, vs = [RefPtr c p] ∧ ws = [RefPtr c p] ∧ dest_thunk vs s.refs = IsThunk m a ∧
      dest_thunk ws t.refs = IsThunk m b ∧ VR a b := by
  rcases vs with _ | ⟨a,_ | ⟨a',vs⟩⟩ <;> rcases ws with _ | ⟨b,_ | ⟨b',ws⟩⟩ <;> simp only [LIST_REL,and_false,and_true] at h
  · right; left; exact ⟨rfl,rfl⟩
  · by_cases hb : ∃ c p, b = RefPtr c p
    · obtain ⟨c,p,rfl⟩ := hb
      have ha := (G.val.2.2.2.2.1 _ _ _).mp h
      subst ha
      cases hf : FLOOKUP t.refs p with
      | none =>
        have hf' := G.st.1 s t p ⟨hf,hs⟩
        left; simp [dest_thunk,hf,hf']
      | some r =>
        cases r with
        | ByteArray w =>
          have hf' := G.st.2.1 w t s p ⟨hf,hs⟩
          right; left; simp [dest_thunk,hf,hf']
        | ValueArray w =>
          obtain ⟨w',hf',_⟩ := G.st.2.2.1 w t s p ⟨hf,hs⟩
          right; left; simp [dest_thunk,hf,hf']
        | Thunk m w =>
          obtain ⟨w',hf',hw⟩ := G.st.2.2.2.1 m w t s p ⟨hf,hs⟩
          by_cases hc : c
          · left; cases m <;> simp [dest_thunk,hf,hf',hc]
          · right; right
            refine ⟨m,w',w,c,p,rfl,rfl,?_,?_,hw⟩ <;> cases m <;> simp [dest_thunk,hf,hf',hc]
    · have hb' : dest_thunk [b] t.refs = NotThunk := by
        unfold dest_thunk
        split
        · rename_i heq; cases heq; exact absurd ⟨_,_,rfl⟩ hb
        · rfl
      right; left
      exact ⟨(_root_.Aux.M9PartB.thunkIff G.val G.st hs h).mpr hb',hb'⟩
  · right; left
    constructor <;> simp [dest_thunk]

theorem sim_op(G : Good VR SR) {xs ys : List exp} {o : op} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate (xs,env,s)) (evaluate (ys,env',t)))
    (hI : ∀ vs ws s' t', evaluate (xs,env,s) = (Rval vs,s') → evaluate (ys,env',t) = (Rval ws,t') →
      LIST_REL VR vs ws → SR s' t' → o = .Install →
      InstR E VR SR (do_install (REVERSE vs) s') (do_install (REVERSE ws) t'))
    (hT : ∀ vs ws s' t' a b, evaluate (xs,env,s) = (Rval vs,s') → evaluate (ys,env',t) = (Rval ws,t') →
      LIST_REL VR vs ws → SR s' t' → o = .ThunkOp .ForceThunk → dest_thunk vs s'.refs = IsThunk .NotEvaluated a →
      dest_thunk ws t'.refs = IsThunk .NotEvaluated b → VR a b →
      Sim E VR SR (evaluate ([AppUnit (.Var .None 0)],[a],s')) (evaluate ([AppUnit (.Var .None 0)],[b],t'))) :
    Sim E VR SR (evaluate ([.Op k o xs],env,s)) (evaluate ([.Op k' o ys],env',t)) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.1]
  rcases h1.elim with ⟨he,s',h⟩ | ⟨vs,ws,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · have hI := hI vs ws s' t' e1 e2 hv hs
    have hT := fun a b => hT vs ws s' t' a b e1 e2 hv hs
    rw [e1,e2]
    dsimp only
    by_cases ho : o = .Install
    · rw [if_pos ho,if_pos ho]
      rcases hI ho with ⟨he,u,h⟩ | ⟨e,f,u,w,i1,i2,he,hu⟩ | ⟨es,fs,u,w,i1,i2,hne,hh⟩
      · rw [h]; exact Sim.tyerr he
      · rw [i1,i2]; exact Sim.err he hu
      · rw [i1,i2]
        dsimp only
        rcases hh.elim with ⟨he,s',h⟩ | ⟨vs,ws,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
        · rw [h]; exact Sim.tyerr he
        · rw [e1,e2]
          refine Sim.val1 (LIST_REL_LAST VR ⟨hv,?_⟩) hs
          intro hz
          subst hz
          have hl := evaluate_IMP_LENGTH e1
          exact hne (List.length_eq_zero_iff.mp hl)
        · rw [e1,e2]; exact Sim.err hv hs
    · rw [if_neg ho,if_neg ho]
      by_cases hf : o = .ThunkOp .ForceThunk
      · rw [if_pos hf,if_pos hf]
        rcases thunk_cases G hv hs with ⟨d1,d2⟩ | ⟨d1,d2⟩ | ⟨m,a,b,c,p,rfl,rfl,d1,d2,hab⟩
        · rw [d1,d2]; exact Sim.abort hs
        · rw [d1,d2]; exact Sim.abort hs
        · cases m with
          | Evaluated => rw [d1,d2]; exact Sim.val1 hab hs
          | NotEvaluated =>
            have hh := hT a b hf d1 d2 hab
            rw [d1,d2]
            dsimp only
            rcases hh.elim with ⟨he,s',h⟩ | ⟨vs,ws,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
            · rw [h]; exact Sim.tyerr he
            · rw [e1,e2]
              dsimp only
              have hu := _root_.Aux.M10PartD.update_thunk_rel G.val G.st hs hv c p
              cases u1 : update_thunk [RefPtr c p] s'.refs vs <;>
                cases u2 : update_thunk [RefPtr c p] t'.refs ws <;> rw [u1,u2] at hu
              · exact Sim.abort hs
              · exact hu.elim
              · exact hu.elim
              · exact Sim.val hv hu
            · rw [e1,e2]; exact Sim.err hv hs
      · rw [if_neg hf,if_neg hf]
        have hd := simple_val_rel_do_app (opp := o) ⟨G.val,G.st⟩ ⟨hs,_root_.Aux.M10PartD.list_rel_reverse hv⟩
        rcases hd1 : do_app o (REVERSE vs) s' with ⟨a,u⟩ | e
        · rw [hd1] at hd
          obtain ⟨b,w,hab,hu,hd2⟩ := hd
          rw [hd2]; exact Sim.val1 hab hu
        · rw [hd1] at hd
          obtain ⟨f,hd2,he⟩ := hd
          rw [hd2]; exact Sim.err he hs
  · rw [e1,e2]; exact Sim.err hv hs

theorem sim_tick (G : Good VR SR) {x y : exp} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ} (hs : SR s t)
    (h1 : s.clock ≠ 0 → t.clock ≠ 0 → Sim E VR SR (evaluate ([x],env,dec_clock 1 s)) (evaluate ([y],env',dec_clock 1 t))) :
    Sim E VR SR (evaluate ([.Tick k x],env,s)) (evaluate ([.Tick k' y],env',t)) := by
  have hc := G.clock s t hs
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1]
  by_cases hz : s.clock = 0
  · rw [if_pos hz,if_pos (hc ▸ hz)]; exact Sim.abort hs
  · have hz' : ¬ t.clock = 0 := hc ▸ hz
    rw [if_neg hz,if_neg hz']
    exact h1 hz hz'

theorem sim_app {xs ys : List exp} {x y : exp} {l : Option Nat} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (hs : SR s t) (hlen : xs.length = ys.length)
    (h1 : xs.length > 0 → Sim E VR SR (evaluate (xs,env,s)) (evaluate (ys,env',t)))
    (h2 : ∀ vs ws s' t', xs.length > 0 → evaluate (xs,env,s) = (Rval vs,s') → evaluate (ys,env',t) = (Rval ws,t') →
      SR s' t' → Sim E VR SR (evaluate ([x],env,s')) (evaluate ([y],env',t')))
    (h3 : ∀ vs ws s' t' a b s'' t'', xs.length > 0 → evaluate (xs,env,s) = (Rval vs,s') → evaluate (ys,env',t) = (Rval ws,t') →
      evaluate ([x],env,s') = (Rval [a],s'') → evaluate ([y],env',t') = (Rval [b],t'') →
      LIST_REL VR vs ws → VR a b → SR s'' t'' → Sim E VR SR (evaluate_app l a vs s'') (evaluate_app l b ws t'')) :
    Sim E VR SR (evaluate ([.App k l x xs],env,s)) (evaluate ([.App k' l y ys],env',t)) := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
  by_cases hp : xs.length > 0
  · have hp' : LENGTH ys > 0 := by simpa only [LENGTH,← hlen] using hp
    rw [if_pos hp,if_pos hp']
    rcases (h1 hp).elim with ⟨he,s',h⟩ | ⟨vs,ws,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
    · rw [h]; exact Sim.tyerr he
    · have h2 := h2 vs ws s' t' hp e1 e2 hs
      rw [e1,e2]
      dsimp only
      rcases h2.elim1 with ⟨he,s',h⟩ | ⟨a,b,s'',t'',e3,e4,hab,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
      · rw [h]; exact Sim.tyerr he
      · have h3 := h3 vs ws s' t' a b s'' t'' hp e1 e2 e3 e4 hv hab hs
        rw [e3,e4]; exact h3
      · rw [e1,e2]; exact Sim.err hv hs
    · rw [e1,e2]; exact Sim.err hv hs
  · have hp' : ¬ LENGTH ys > 0 := by simpa only [LENGTH,← hlen] using hp
    rw [if_neg hp,if_neg hp']
    exact Sim.abort hs

theorem sim_call (G : Good VR SR) {xs ys : List exp} {n d : Nat} {k k' : backend_common.tra} {env env' : List v} {s t : state κ φ}
    (h1 : Sim E VR SR (evaluate (xs,env,s)) (evaluate (ys,env',t)))
    (h2 : ∀ vs ws s' t', evaluate (xs,env,s) = (Rval vs,s') → evaluate (ys,env',t) = (Rval ws,t') →
      LIST_REL VR vs ws → SR s' t' →
      (find_code d vs s'.code = none ∧ (E ∨ find_code d ws t'.code = none)) ∨
      ∃ as bs e f, find_code d vs s'.code = some (as,e) ∧ find_code d ws t'.code = some (bs,f) ∧
        (¬ s'.clock < n+1 → Sim E VR SR (evaluate ([e],as,dec_clock (n+1) s')) (evaluate ([f],bs,dec_clock (n+1) t')))) :
    Sim E VR SR (evaluate ([.Call k n d xs],env,s)) (evaluate ([.Call k' n d ys],env',t)) := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rcases h1.elim with ⟨he,s',h⟩ | ⟨vs,ws,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
  · rw [h]; exact Sim.tyerr he
  · have h2 := h2 vs ws s' t' e1 e2 hv hs
    rw [e1,e2]
    dsimp only
    rcases h2 with ⟨f1,he | f2⟩ | ⟨as,bs,e,f,f1,f2,hh⟩
    · rw [f1]; exact Sim.tyerr he
    · rw [f1,f2]; exact Sim.abort hs
    · rw [f1,f2]
      dsimp only
      have hc := G.clock _ _ hs
      by_cases hz : s'.clock < n+1
      · rw [if_pos hz,if_pos (hc ▸ hz)]; exact Sim.abort (G.setClock _ _ _ hs)
      · rw [if_neg hz,if_neg (hc ▸ hz)]; exact hh hz
  · rw [e1,e2]; exact Sim.err hv hs

/-- One application step. -/
theorem sim_evapp (G : Good VR SR) {l : Option Nat} {f g : v} {as bs : List v} {s t : state κ φ}
    (hs : SR s t) (hl : LIST_REL VR as bs) (hne : as ≠ [])
    (hd : (dest_closure s.max_app l f as = none ∧ (E ∨ dest_closure t.max_app l g bs = none)) ∨
      (∃ a b, dest_closure s.max_app l f as = some (.Partial_app a) ∧
        dest_closure t.max_app l g bs = some (.Partial_app b) ∧ VR a b) ∨
      ∃ e env rest e' env' rest', dest_closure s.max_app l f as = some (.Full_app e env rest) ∧
        dest_closure t.max_app l g bs = some (.Full_app e' env' rest') ∧ LIST_REL VR rest rest' ∧
        (¬ s.clock < as.length - rest.length →
          Sim E VR SR (evaluate ([e],env,dec_clock (as.length - rest.length) s))
            (evaluate ([e'],env',dec_clock (as.length - rest.length) t)) ∧
          ∀ a b s' t', evaluate ([e],env,dec_clock (as.length - rest.length) s) = (Rval [a],s') →
            evaluate ([e'],env',dec_clock (as.length - rest.length) t) = (Rval [b],t') → VR a b → SR s' t' →
            Sim E VR SR (evaluate_app l a rest s') (evaluate_app l b rest' t'))) :
    Sim E VR SR (evaluate_app l f as s) (evaluate_app l g bs t) := by
  have hlen := _root_.Aux.M10PartD.list_rel_length hl
  have hne' : bs ≠ [] := by
    intro h; subst h; exact hne (List.length_eq_zero_iff.mp hlen)
  have hc := G.clock _ _ hs
  rw [evaluate_app_rw _ _ _ _ hne,evaluate_app_rw _ _ _ _ hne']
  rcases hd with ⟨d1,he | d2⟩ | ⟨a,b,d1,d2,hab⟩ | ⟨e,env,rest,e',env',rest',d1,d2,hr,hh⟩
  · rw [d1]; exact Sim.tyerr he
  · rw [d1,d2]; exact Sim.abort hs
  · rw [d1,d2]
    dsimp only [LENGTH]
    rw [← hlen]
    by_cases hz : s.clock < as.length
    · rw [if_pos hz,if_pos (hc ▸ hz)]; exact Sim.abort (G.setClock _ _ _ hs)
    · rw [if_neg hz,if_neg (hc ▸ hz)]; exact Sim.val1 hab (G.dec hs _)
  · rw [d1,d2]
    dsimp only [LENGTH]
    rw [← hlen,← _root_.Aux.M10PartD.list_rel_length hr]
    by_cases hz : s.clock < as.length - rest.length
    · rw [if_pos hz,if_pos (hc ▸ hz)]; exact Sim.abort (G.setClock _ _ _ hs)
    · rw [if_neg hz,if_neg (hc ▸ hz)]
      obtain ⟨h1,h2⟩ := hh hz
      rcases h1.elim1 with ⟨he,s',h⟩ | ⟨a,b,s',t',e1,e2,hv,hs⟩ | ⟨e,f,s',t',e1,e2,hv,hs⟩
      · rw [h]; exact Sim.tyerr he
      · have h2 := h2 a b s' t' e1 e2 hv hs
        rw [e1,e2]; exact h2
      · rw [e1,e2]; exact Sim.err hv hs

theorem sim_evapp_nil {l : Option Nat} {f g : v} {s t : state κ φ} (hv : VR f g) (hs : SR s t) :
    Sim E VR SR (evaluate_app l f [] s) (evaluate_app l g [] t) := by
  rw [evaluate_app_NIL,evaluate_app_NIL]; exact Sim.val1 hv hs

/-- Reading the simulation relation as the usual conclusion. -/
theorem Sim.out {p : result (List v) v × state κ φ} {xs : List exp} {env : List v} {t : state κ φ} {r : result (List v) v}
    {s : state κ φ} (h : Sim E VR SR p (evaluate (xs,env,t))) (hp : p = (r,s)) (hr : E → r ≠ TyErr) :
    ∃ r' t', evaluate (xs,env,t) = (r',t') ∧ result_rel (LIST_REL VR) VR r r' ∧ SR s t' := by
  subst hp
  rcases h with ⟨he,h⟩ | ⟨h1,h2⟩
  · exact absurd h (hr he)
  · exact ⟨_,_,rfl,h1,h2⟩

end Aux.M10PartF
