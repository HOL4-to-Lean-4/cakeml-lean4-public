/-
  Auxiliary (part M15E): a small program logic for the kernel monad. `Sound s R p`: the outcome `p` keeps the
  state `s`, fails only with a timeout, and a successful result satisfies `R`.
-/
import CakeML.Aux.M15PartE.Calc

noncomputable section
open Classical
namespace Aux.M15PartE
open HOL mlstring ml_monadBase
open holKernel (hol_refs hol_exn Failure)

variable {α β γ : Type} {s : hol_refs} {R : α → Prop} {Q : β → Prop}

def Sound (s : hol_refs) (R : α → Prop) (p : exc α hol_exn × hol_refs) : Prop :=
  p.2 = s ∧ (∀ err, p.1 = M_failure err → err = Failure (mlit "timeout")) ∧ ∀ x, p.1 = M_success x → R x

theorem sound_ret {x : α} (h : R x) : Sound s R (M_success x,s) :=
  ⟨rfl,(fun _ h => nomatch h),fun _ e => by cases e; exact h⟩

theorem sound_timeout : Sound s R (compute_eval.timeout s) :=
  ⟨rfl,(fun _ e => by cases e; rfl),fun _ h => nomatch h⟩

theorem sound_bind {m : holKernel.M α} {f : α → holKernel.M β} (h : Sound s R (m s))
    (k : ∀ x, m s = (M_success x,s) → R x → Sound s Q (f x s)) : Sound s Q (st_ex_bind m f s) := by
  unfold st_ex_bind
  rcases hm : m s with ⟨x | e,t⟩
  · rw [hm] at h
    obtain ⟨rfl,_,hr⟩ := h
    exact k x hm (hr x rfl)
  · rw [hm] at h
    exact ⟨h.1,(fun err he => by cases he; exact h.2.1 _ rfl),fun _ h => nomatch h⟩

/-- the first computation is known to succeed -/
theorem sound_step {m : holKernel.M α} {f : α → holKernel.M β} {x : α} (h : m s = (M_success x,s))
    (k : Sound s Q (f x s)) : Sound s Q (st_ex_bind m f s) := by
  unfold st_ex_bind
  rw [h]
  exact k

theorem list_sound {ck : Nat} {eqs : compute_eval.Equations} {E : compute_syntax.compute_exp → compute_syntax.compute_exp → Prop} :
    ∀ xs : List compute_syntax.compute_exp,
      (∀ c ∈ xs, ∀ s, Sound s (E c) (compute_eval.compute_eval ck eqs c s)) → ∀ s,
      Sound s (LIST_REL E xs) (compute_eval.compute_eval_list ck eqs xs s) := by
  intro xs
  induction xs with
  | nil => intro _ s; rw [compute_eval.compute_eval_list]; exact sound_ret trivial
  | cons c xs ih =>
    intro h s
    rw [compute_eval.compute_eval_list]
    refine sound_bind (h c (by simp) s) fun a _ ha => ?_
    refine sound_bind (ih (fun c hc => h c (by simp [hc])) s) fun as _ has => ?_
    exact sound_ret ⟨ha,has⟩

theorem lookup_distinct: ∀ {l : List (α × β)} {k : α} {v : β}, ALL_DISTINCT (MAP Prod.fst l) → (k,v) ∈ l →
    ALOOKUP l k = some v
  | [], _, _, _, h => by cases h
  | (a,b) :: l, k, v, hd, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [ALOOKUP]
    · have hn : a ≠ k := fun e => hd.1 (e ▸ List.mem_map.mpr ⟨(k,v),h,rfl⟩)
      rw [ALOOKUP, if_neg hn]
      exact lookup_distinct hd.2 h

theorem list_rel_map {δ : Type} {P : γ → δ → Prop} {f : α → γ} {g : β → δ} : ∀ (xs : List α) (ys : List β),
    LIST_REL (fun x y => P (f x) (g y)) xs ys → LIST_REL P (xs.map f) (ys.map g)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: xs, _ :: ys, h => ⟨h.1,list_rel_map xs ys h.2⟩

theorem list_rel_length {P : α → β → Prop} : ∀ (xs : List α) (ys : List β), LIST_REL P xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: xs, _ :: ys, h => congrArg Nat.succ (list_rel_length xs ys h.2)

theorem list_rel_right {P : α → β → Prop} : ∀ (xs : List α) (ys : List β), LIST_REL P xs ys →
    ∀ y ∈ ys, ∃ x ∈ xs, P x y
  | [], [], _, _, hy => by cases hy
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | x :: xs, y :: ys, h, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x,by simp,h.1⟩
    · obtain ⟨w,hw,hp⟩ := list_rel_right xs ys h.2 z hz
      exact ⟨w,by simp [hw],hp⟩

theorem zip_fst : ∀ (xs : List α) (ys : List β), xs.length = ys.length → MAP Prod.fst (ZIP (xs,ys)) = xs
  | [], ys, h => by cases ys <;> simp [ZIP]
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by rw [ZIP]; exact congrArg (x :: ·) (zip_fst xs ys (Nat.succ.inj h))

theorem zip_snd : ∀ (xs : List α) (ys : List β), xs.length = ys.length → MAP Prod.snd (ZIP (xs,ys)) = ys
  | [], [], h => by simp [ZIP]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by rw [ZIP]; exact congrArg (y :: ·) (zip_snd xs ys (Nat.succ.inj h))

theorem union_empty {a b : set α} (h : UNION a b = EMPTY) : a = EMPTY ∧ b = EMPTY :=
  ⟨funext fun x => propext ⟨fun hx => (congrFun h x).mp (Or.inl hx),False.elim⟩,
   funext fun x => propext ⟨fun hx => (congrFun h x).mp (Or.inr hx),False.elim⟩⟩

theorem num2bit_subst (l : List (holSyntax.term × holSyntax.term)) (n : Nat) :
    holSyntax.VSUBST l (compute_syntax.num2bit n) = compute_syntax.num2bit n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [compute_syntax.num2bit]
    split
    · rfl
    · have := ih (n/2) (by omega)
      split <;> simp [holSyntax.VSUBST, this]

end Aux.M15PartE
