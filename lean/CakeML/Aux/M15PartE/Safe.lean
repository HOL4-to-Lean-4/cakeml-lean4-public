/-
  Auxiliary (part M15E): `Safe s R p`: the outcome `p` of a kernel computation keeps the state `s`,
  is not a `Clash`, and a successful result satisfies `R`.
-/
import CakeML.Aux.M15PartE.Sound

noncomputable section
open Classical
namespace Aux.M15PartE
open HOL mlstring ml_monadBase holSyntax compute_syntax
open holKernel (hol_refs hol_exn Failure Clash)
open holKernelProof (STATE TERM)

variable {α β : Type} {s : hol_refs} {R : α → Prop} {Q : β → Prop}

def Safe (s : hol_refs) (R : α → Prop) (p : exc α hol_exn × hol_refs) : Prop :=
  p.2 = s ∧ (∀ t, p.1 ≠ M_failure (Clash t)) ∧ ∀ x, p.1 = M_success x → R x

theorem safe_ret {x : α} (h : R x) : Safe s R (M_success x,s) :=
  ⟨rfl,(fun _ h => nomatch h),fun _ e => by cases e; exact h⟩

theorem safe_fail {m : mlstring} : Safe s R (holKernel.failwith m s) :=
  ⟨rfl,(fun _ h => nomatch h),fun _ h => nomatch h⟩

theorem safe_mono {R' : α → Prop} {p} (h : Safe s R p) (k : ∀ x, R x → R' x) : Safe s R' p :=
  ⟨h.1,h.2.1,fun x hx => k x (h.2.2 x hx)⟩

theorem safe_bind {m : holKernel.M α} {f : α → holKernel.M β} (h : Safe s R (m s))
    (k : ∀ x, m s = (M_success x,s) → R x → Safe s Q (f x s)) : Safe s Q (st_ex_bind m f s) := by
  unfold st_ex_bind
  rcases hm : m s with ⟨x | e,t⟩
  · rw [hm] at h
    obtain ⟨rfl,_,hr⟩ := h
    exact k x hm (hr x rfl)
  · rw [hm] at h
    exact ⟨h.1,(fun t he => by cases he; exact h.2.1 t rfl),fun _ h => nomatch h⟩

theorem safe_otherwise {m n : holKernel.M α} (h : Safe s R (m s)) (k : Safe s R (n s)) :
    Safe s R (otherwise m n s) := by
  unfold otherwise
  rcases hm : m s with ⟨x | e,t⟩
  · rw [hm] at h; exact h
  · rw [hm] at h; obtain ⟨rfl,_⟩ := h; exact k

theorem safe_handle {m : holKernel.M α} {f : term → holKernel.M α} (h : Safe s R (m s)) :
    Safe s R (holKernel.handle_Clash m f s) := by
  unfold holKernel.handle_Clash
  rcases hm : m s with ⟨x | e | e,t⟩ <;> rw [hm] at h
  · exact h
  · exact h
  · exact (h.2.1 e rfl).elim

theorem safe_map {f : α → holKernel.M β} {P : α → β → Prop} : ∀ xs : List α,
    (∀ a ∈ xs, Safe s (P a) (f a s)) → Safe s (LIST_REL P xs) (compute_eval.map f xs s) := by
  intro xs
  induction xs with
  | nil => intro _; exact safe_ret (R := LIST_REL P []) (x := []) trivial
  | cons a xs ih =>
    intro h
    refine safe_bind (h a (by simp)) fun b _ hb => ?_
    refine safe_bind (ih fun a ha => h a (by simp [ha])) fun bs _ hbs => ?_
    exact safe_ret (R := LIST_REL P (a::xs)) (x := b::bs) ⟨hb,hbs⟩

theorem safe_mk_eq {ctxt : List update} {x y : term} (hx : TERM ctxt x) (hy : TERM ctxt y) (hs : STATE ctxt s) :
    Safe s (fun t => t = (x === y)) (holKernel.mk_eq (x,y) s) := by
  rcases he : holKernel.mk_eq (x,y) s with ⟨r,t⟩
  obtain ⟨h1,_,h3⟩ := holKernelProof.mk_eq_thm x y s r t ctxt he ⟨hx,hy,hs⟩
  refine ⟨h1,fun u hu => holKernelProof.mk_eq_not_clash u t (x,y) s (by rw [he]; exact congrArg (·,t) hu),
    fun u hu => ?_⟩
  rw [(h3 u hu).1, Aux.M24PartB.ttEq hx]
  rfl

theorem safe_dest_eq {ctxt : List update} {c : term} (hc : TERM ctxt c) (hs : STATE ctxt s) :
    Safe s (fun p => c = (p.1 === p.2)) (holKernel.dest_eq c s) := by
  rcases he : holKernel.dest_eq c s with ⟨r,t⟩
  obtain ⟨h1,h3⟩ := holKernelProof.dest_eq_thm c s r t ctxt ⟨he,hc,hs⟩
  exact ⟨h1,fun u hu => holKernelProof.dest_eq_not_clash u t c s (by rw [he]; exact congrArg (·,t) hu),
    fun p hp => (h3 p.1 p.2 hp).2.2⟩

theorem safe_dest_const {f : term} :
    Safe s (fun p => f = holSyntax.Const p.1 p.2) (holKernel.dest_const f s) := by
  cases f with
  | Const n t => exact safe_ret (x := (n,t)) (R := fun p => holSyntax.Const n t = holSyntax.Const p.1 p.2) rfl
  | _ => exact safe_fail

theorem dest_binary_clash {t tm u : term} {r : hol_refs} :
    compute_eval.dest_binary t tm s ≠ (M_failure (Clash u),r) := by
  unfold compute_eval.dest_binary
  split
  · split <;> (intro h; cases h)
  · intro h; cases h

theorem dest_numeral_clash {tm u : term} {r : hol_refs} :
    compute_eval.dest_numeral tm s ≠ (M_failure (Clash u),r) := by
  unfold compute_eval.dest_numeral
  split
  · split
    · cases compute_eval.dest_num _ <;> (intro h; cases h)
    · intro h; cases h
  · intro h; cases h

theorem list_rel_el[Nonempty α] [Nonempty β] {P : α → β → Prop} : ∀ (xs : List α) (ys : List β),
    LIST_REL P xs ys → ∀ n, n < ys.length → P (EL n xs) (EL n ys)
  | [], [], _, _, h => by simp at h
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | _ :: xs, _ :: ys, h, 0, _ => h.1
  | _ :: xs, _ :: ys, h, n+1, hn => list_rel_el xs ys h.2 n (Nat.lt_of_succ_lt_succ hn)

theorem vars_of_rel : ∀ (tms : List term) (ns : List mlstring),
    LIST_REL (fun tm n => tm = holSyntax.Var n Cexp) tms ns → tms = MAP (fun x => holSyntax.Var x Cexp) ns
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | t :: tms, n :: ns, h => by rw [h.1, vars_of_rel tms ns h.2]; rfl

theorem distinct_of_map {f : α → β} : ∀ {xs : List α}, ALL_DISTINCT (xs.map f) → ALL_DISTINCT xs
  | [], _ => trivial
  | _ :: _, h => ⟨fun hm => h.1 (List.mem_map_of_mem hm),distinct_of_map h.2⟩

/-- the type of the head of an application to variables of type `Cexp` -/
theorem head_type {sg : holSyntax.sig} : ∀ (ns : List mlstring) (f : term),
    term_ok sg (FOLDL Comb f (MAP (fun x => holSyntax.Var x Cexp) ns)) →
    typeof (FOLDL Comb f (MAP (fun x => holSyntax.Var x Cexp) ns)) = Cexp → typeof f = app_type ns.length := by
  intro ns
  induction ns with
  | nil => intro f _ h; exact h
  | cons n ns ih =>
    intro f ok h
    have e := ih (Comb f (holSyntax.Var n Cexp)) ok h
    obtain ⟨_,_,r,hr⟩ := (holSyntaxExtra.WELLTYPED_CLAUSES.2.2.1 ..).mp
      (holSyntaxExtra.term_ok_welltyped _ _ (fold_head (f := Comb f (holSyntax.Var n Cexp)) ok))
    rw [typeof, hr] at e
    rw [hr]
    exact (congrArg (Fun Cexp) e).trans (app_type_thm ns.length).2.symm

end Aux.M15PartE
