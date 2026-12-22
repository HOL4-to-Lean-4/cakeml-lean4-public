import CakeML.Prelude.Grammar
import CakeML.Aux.PartA.Basic

namespace Aux.M3PartA
open HOL grammar

theorem derives_trans {G : grammar α β} {a b c : List (symbol α β)} (ha : derives G a b)
    (hb : derives G b c) : derives G a c := by
  induction ha with
  | refl => exact hb
  | step x y z h _ ih => exact .step x y c h (ih hb)

theorem derives_context {G : grammar α β} (p s : List (symbol α β)) {a b : List (symbol α β)}
    (h : derives G a b) : derives G (p ++ a ++ s) (p ++ b ++ s) := by
  induction h with
  | refl => exact .refl _
  | step x y z h _ ih =>
    refine .step _ _ _ ?_ ih
    obtain ⟨q, n, r, u, rfl, rfl, hn, hr⟩ := h
    exact ⟨p ++ q, n, r, u ++ s, by simp [List.append_assoc], by simp [List.append_assoc], hn, hr⟩

theorem tree_derives (G : grammar α β) (pt : parsetree α β γ) :
    valid_ptree G pt → derives G [ptree_head pt] (ptree_fringe pt) := by
  apply @parsetree.rec α β γ
    (fun t => valid_ptree G t → derives G [ptree_head t] (ptree_fringe t))
    (fun ts => (∀ t ∈ ts, valid_ptree G t) → derives G (ts.map ptree_head) ((ts.map ptree_fringe).flatten))
  · rintro ⟨s,l⟩ _
    simpa [ptree_head, ptree_fringe] using (RTC.refl (R := derive G) [s])
  · rintro ⟨n,l⟩ ts ih h
    rw [valid_ptree] at h
    rw [ptree_head, ptree_fringe]
    apply RTC.step _ (ts.map ptree_head) _
    · exact ⟨[], n, ts.map ptree_head, [], rfl, by simp, h.1, h.2.1⟩
    · simpa [Aux.FLAT_eq] using ih h.2.2
  · intro _
    exact .refl _
  · intro t ts ht hs h
    have h₁ := derives_context [] (ts.map ptree_head) (ht (h t (by simp)))
    have h₂ := derives_context (ptree_fringe t) [] (hs (fun u hu => h u (by simp [hu])))
    simpa using derives_trans h₁ (by simpa using h₂)

end Aux.M3PartA
