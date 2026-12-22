import CakeML.Semantics.Proofs.GramProps

namespace Aux.M3PartD
open HOL grammar NTproperties gram tokens

theorem prepend_derive {G : grammar.grammar α β} (xs) {ys zs} (h : derive G ys zs) :
    derive G (xs ++ ys) (xs ++ zs) := by
  obtain ⟨p,n,r,s,rfl,rfl,hd,hr⟩ := h
  exact ⟨xs++p,n,r,s,by simp [List.append_assoc],by simp [List.append_assoc],hd,hr⟩

theorem derive_cons_cases {G : grammar.grammar α β} {x xs ys} (h : derive G (x::xs) ys) :
    (∃ n r, x = grammar.NT n ∧ ys = r ++ xs ∧ FDOM G.rules n ∧ FAPPLY G.rules n r) ∨
    ∃ zs, ys = x :: zs ∧ derive G xs zs := by
  obtain ⟨p,n,r,s,hx,rfl,hd,hr⟩ := h
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons_append] at hx
    cases hx
    exact Or.inl ⟨n,r,rfl,rfl,hd,hr⟩
  | cons y p =>
    simp only [List.cons_append, List.cons.injEq] at hx
    exact Or.inr ⟨_,by simp [hx.1],p,n,r,s,hx.2,rfl,hd,hr⟩

theorem first_tok {G : grammar.grammar α β} (x t) (xs) :
    firstSet G (TOK x :: xs) t ↔ t = x := by
  constructor
  · rintro ⟨zs,h⟩
    generalize ha : TOK x :: xs = a at h
    generalize hb : TOK t :: zs = b at h
    induction h generalizing xs with
    | refl => cases ha.trans hb.symm; rfl
    | step a b c hab hbc ih =>
      subst a
      rcases derive_cons_cases hab with ⟨_,_,he,_⟩ | ⟨ys,rfl,_⟩
      · cases he
      · exact ih ys rfl hb
  · rintro rfl
    exact ⟨xs, RTC.refl _⟩

theorem first_nil {G : grammar.grammar α β} (t) : ¬ firstSet G [] t := by
  rintro ⟨xs,h⟩
  cases h with
  | step _ y _ h _ =>
    obtain ⟨p,n,r,s,he,_⟩ := h
    cases p <;> simp at he

theorem first_expand {G : grammar.grammar α β} (n) (xs) (t) (hd : FDOM G.rules n) :
    firstSet G (grammar.NT n :: xs) t ↔ ∃ r, FAPPLY G.rules n r ∧ firstSet G (r ++ xs) t := by
  constructor
  · rintro ⟨zs,h⟩
    generalize ha : grammar.NT n :: xs = a at h
    generalize hb : TOK t :: zs = b at h
    induction h generalizing xs with
    | refl => cases ha.trans hb.symm
    | step a b c hab hbc ih =>
      subst a
      rcases derive_cons_cases hab with ⟨m,r,he,rfl,_,hr⟩ | ⟨ys,rfl,h⟩
      · cases he
        exact ⟨r,hr,zs,hb ▸ hbc⟩
      · obtain ⟨r,hr,z,hz⟩ := ih ys rfl hb
        exact ⟨r,hr,z,RTC.step _ _ _ (prepend_derive r h) hz⟩
  · rintro ⟨r,hr,z,hz⟩
    exact ⟨z,RTC.step _ _ _ ⟨[],n,r,xs,rfl,rfl,hd,hr⟩ hz⟩

theorem first_left_recursive {G : grammar.grammar α β} {n : inf β} {P : α → Prop}
    (hd : FDOM G.rules n)
    (upper : ∀ r, FAPPLY G.rules n r → (∃ ys, r = grammar.NT n :: ys) ∨
      ∀ xs t, firstSet G (r ++ xs) t → P t)
    (lower : ∀ xs t, P t → ∃ r, FAPPLY G.rules n r ∧ firstSet G (r ++ xs) t)
    (xs) (t) : firstSet G (grammar.NT n :: xs) t ↔ P t := by
  constructor
  · rintro ⟨zs,h⟩
    generalize ha : grammar.NT n :: xs = a at h
    generalize hb : TOK t :: zs = b at h
    induction h generalizing xs with
    | refl => cases ha.trans hb.symm
    | step a b c hab hbc ih =>
      subst a
      rcases derive_cons_cases hab with ⟨m,r,he,rfl,_,hr⟩ | ⟨ys,rfl,_⟩
      · cases he
        rcases upper r hr with ⟨ys,rfl⟩ | ok
        · exact ih (ys++xs) rfl hb
        · exact ok xs t ⟨zs,hb ▸ hbc⟩
      · exact ih ys rfl hb
  · exact fun hp => (first_expand n xs t hd).2 (lower xs t hp)

theorem exists_guard {α β : Type} (k : β → α) (p : β → Prop) (q : α → Prop) :
    (∃ r, (∃ x, r = k x ∧ p x) ∧ q r) ↔ ∃ x, p x ∧ q (k x) := by
  constructor
  · rintro ⟨_,⟨x,rfl,hp⟩,hq⟩; exact ⟨x,hp,hq⟩
  · rintro ⟨x,hp,hq⟩; exact ⟨_,⟨x,rfl,hp⟩,hq⟩

theorem first_recursive_pair {G : grammar.grammar α β} {n child : inf β} {P : set α}
    {extra tail : List (symbol α β)} (hd : FDOM G.rules n)
    (hr : ∀ r, FAPPLY G.rules n r ↔ r = grammar.NT n :: extra ∨ r = grammar.NT child :: tail)
    (hc : ∀ xs, firstSet G (grammar.NT child :: xs) = P) (xs) :
    firstSet G (grammar.NT n :: xs) = P := by
  funext t
  apply propext
  apply first_left_recursive hd
  · intro r h
    rcases (hr r).1 h with rfl | rfl
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr (fun ys v h => congrFun (hc (tail ++ ys)) v ▸ h)
  · intro ys v h
    exact ⟨_,(hr _).2 (Or.inr rfl),congrFun (hc (tail ++ ys)) v ▸ h⟩

def heads (G : grammar.grammar α β) (p : List (symbol α β) → Prop) (xs : List (symbol α β)) (t : α) :=
  ∃ r, p r ∧ firstSet G (r ++ xs) t

theorem heads_union (G : grammar.grammar α β) (p q : set (List (symbol α β))) (xs t) :
    heads G (fun r => p r ∨ q r) xs t ↔ heads G p xs t ∨ heads G q xs t := by
  simp [heads, or_and_right, exists_or]

theorem heads_ex (G : grammar.grammar α β) (p : γ → List (symbol α β) → Prop) (xs t) :
    heads G (fun r => ∃ a, p a r) xs t ↔ ∃ a, heads G (p a) xs t := by
  constructor
  · rintro ⟨r,⟨a,h⟩,hr⟩; exact ⟨a,r,h,hr⟩
  · rintro ⟨a,r,h,hr⟩; exact ⟨r,⟨a,h⟩,hr⟩

theorem heads_eq (G : grammar.grammar α β) (r xs t) :
    heads G (fun s => s = r) xs t ↔ firstSet G (r ++ xs) t := by simp [heads]

theorem heads_guard (G : grammar.grammar α β) (r xs t) (p : Prop) :
    heads G (fun s => s = r ∧ p) xs t ↔ p ∧ firstSet G (r ++ xs) t := by
  simp [heads, and_assoc]

theorem heads_false (G : grammar.grammar α β) (xs t) :
    ¬ heads G (fun _ => False) xs t := by simp [heads]

theorem heads_set_union (G : grammar.grammar α β) (p q : set (List (symbol α β))) (xs t) :
    heads G (UNION p q) xs t ↔ heads G p xs t ∨ heads G q xs t := heads_union G p q xs t

theorem heads_insert (G : grammar.grammar α β) (r p xs t) :
    heads G (INSERT r p) xs t ↔ firstSet G (r ++ xs) t ∨ heads G p xs t := by
  exact (heads_union G (fun s => s = r) p xs t).trans (or_congr (heads_eq G r xs t) Iff.rfl)

theorem heads_cons (G : grammar.grammar α β) (r rs xs t) :
    heads G (LIST_TO_SET (r :: rs)) xs t ↔ firstSet G (r ++ xs) t ∨ heads G (LIST_TO_SET rs) xs t := by
  simp [heads, LIST_TO_SET, or_and_right, exists_or]

theorem heads_nil (G : grammar.grammar α β) (xs t) : ¬ heads G (LIST_TO_SET []) xs t := by
  simp [heads, LIST_TO_SET]

end Aux.M3PartD
