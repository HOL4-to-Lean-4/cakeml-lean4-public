import CakeML.Compiler.Backend.Semantics.StackProps

namespace Aux.M20PartN
open HOL stackLang stackProps

abbrev Entry (α : Type) := Nat × prog × α
abbrev Label := Nat × Nat
variable {α : Type}

def handlers (p : List (Entry α)) (x : Label) : Prop :=
  ∃ e ∈ p, stack_get_handler_labels e.1 e.2.1 x

def allowed (p : List (Entry α)) (ext : Nat → Prop) (x : Label) : Prop :=
  handlers p x ∨
  (x.2 = 0 ∨ x.2 = 1) ∧ (x.1 ∈ p.map Prod.fst ∨ ext x.1)

def handled (p : List (Entry α)) (x : Label) : Prop :=
  handlers p x ∨ (x.2 = 1 ∧ x.1 ∈ p.map Prod.fst)

theorem ref_iff (p : List (Entry α)) (x : Label) :
    BIGUNION (IMAGE get_code_labels (LIST_TO_SET (p.map (fun e => e.2.1)))) x ↔
    ∃ e ∈ p, get_code_labels e.2.1 x := by
  constructor
  · rintro ⟨_, ⟨q,rfl,hq⟩, hx⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    exact ⟨e,he,hx⟩
  · rintro ⟨e,he,hx⟩
    exact ⟨_, ⟨e.2.1,rfl,List.mem_map_of_mem he⟩, hx⟩

theorem handlers_iff (p : List (Entry α)) (x : Label) :
    BIGUNION (LIST_TO_SET (p.map (fun e => stack_get_handler_labels e.1 e.2.1))) x ↔
    handlers p x := by
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    exact ⟨e,he,hx⟩
  · rintro ⟨e,he,hx⟩
    exact ⟨_,List.mem_map_of_mem he,hx⟩

theorem image_iff (s : HOL.set Nat) (k : Nat) (x : Label) :
    IMAGE (fun n => (n,k)) s x ↔ x.2 = k ∧ s x.1 := by
  rcases x with ⟨a,b⟩
  simp [IMAGE, and_assoc]

theorem code_iff (p : List (Entry α)) (ext : Nat → Prop) :
    stack_good_code_labels p ext ↔
    ∀ e ∈ p, ∀ x, get_code_labels e.2.1 x → allowed p ext x := by
  have eq : ∀ x : Label,
      (handlers p x ∨ x.2 = 0 ∧ x.1 ∈ p.map Prod.fst ∨ x.2 = 0 ∧ ext x.1 ∨
        x.2 = 1 ∧ x.1 ∈ p.map Prod.fst ∨ x.2 = 1 ∧ ext x.1) ↔ allowed p ext x := by
    unfold allowed
    grind
  constructor
  · intro h e he x hx
    have r := h x ((ref_iff p x).mpr ⟨e, he, hx⟩)
    apply (eq x).mp
    exact Or.imp (handlers_iff p x).mp
      (Or.imp (image_iff _ 0 x).mp (Or.imp (image_iff _ 0 x).mp
        (Or.imp (image_iff _ 1 x).mp (image_iff _ 1 x).mp))) r
  · intro h x hx
    obtain ⟨e, he, hr⟩ := (ref_iff p x).mp hx
    exact Or.imp (handlers_iff p x).mpr
      (Or.imp (image_iff _ 0 x).mpr (Or.imp (image_iff _ 0 x).mpr
        (Or.imp (image_iff _ 1 x).mpr (image_iff _ 1 x).mpr))) ((eq x).mpr (h e he x hr))

theorem handler_iff (p : List (Entry α)) :
    stack_good_handler_labels p ↔
    ∀ e ∈ p, ∀ x, get_code_labels e.2.1 x → x.2 ≠ 0 → handled p x := by
  constructor
  · intro h e he x hx hn
    exact Or.imp (handlers_iff p x).mp (image_iff _ 1 x).mp
      (h x ⟨(ref_iff p x).mpr ⟨e, he, hx⟩, hn⟩)
  · intro h x hx
    obtain ⟨e, he, hr⟩ := (ref_iff p x).mp hx.1
    exact Or.imp (handlers_iff p x).mpr (image_iff _ 1 x).mpr (h e he x hr hx.2)

def body (f : Nat → prog → prog) (e : Entry α) : Entry α :=
  (e.1, f e.1 e.2.1, e.2.2)

theorem keys (p : List (Entry α)) (f : Nat → prog → prog) :
    (p.map (body f)).map Prod.fst = p.map Prod.fst := by
  rw [List.map_map]
  rfl

theorem map_handlers (p : List (Entry α)) (f : Nat → prog → prog)
    (hh : ∀ n q, stack_get_handler_labels n (f n q) = stack_get_handler_labels n q)
    (x : Label) (h : handlers p x) : handlers (p.map (body f)) x := by
  obtain ⟨e,he,hx⟩ := h
  exact ⟨body f e, List.mem_map_of_mem he, (hh _ _).symm ▸ hx⟩

theorem map_code (p stubs : List (Entry α)) (ext : Nat → Prop) (f : Nat → prog → prog)
    (hh : ∀ n q, stack_get_handler_labels n (f n q) = stack_get_handler_labels n q)
    (hr : ∀ n q x, get_code_labels (f n q) x →
      get_code_labels q x ∨ allowed (stubs ++ p.map (body f)) ext x)
    (hs : ∀ e ∈ stubs, ∀ x, get_code_labels e.2.1 x → allowed (stubs ++ p.map (body f)) ext x)
    (h : stack_good_code_labels p ext) :
    stack_good_code_labels (stubs ++ p.map (body f)) ext := by
  apply (code_iff _ _).mpr
  intro e he x hx
  rcases List.mem_append.mp he with he | he
  · exact hs e he x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  rcases hr a.1 a.2.1 x hx with r | r
  · rcases (code_iff p ext).mp h a ha x r with r | ⟨k,v⟩
    · obtain ⟨b,hb,hx⟩ := map_handlers p f hh x r
      exact .inl ⟨b, List.mem_append_right _ hb, hx⟩
    · right
      rw [List.map_append, keys]
      exact ⟨k, v.imp_left (List.mem_append_right _)⟩
  · exact r

theorem map_handler (p : List (Entry α)) (f : Nat → prog → prog)
    (hh : ∀ n q, stack_get_handler_labels n (f n q) = stack_get_handler_labels n q)
    (hr : ∀ n q x, get_code_labels (f n q) x → x.2 ≠ 0 →
      get_code_labels q x ∨ handled p x)
    (h : stack_good_handler_labels p) :
    stack_good_handler_labels (p.map (body f)) := by
  apply (handler_iff _).mpr
  intro e he x hx hn
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have r := (hr a.1 a.2.1 x hx hn).elim (fun r => (handler_iff p).mp h a ha x r hn) id
  unfold handled
  rw [keys]
  exact r.imp_left (map_handlers p f hh x)

theorem handled_mono {p q : List (Entry α)} (h : ∀ e ∈ p, e ∈ q) (x : Label)
    (hx : handled p x) : handled q x := by
  rcases hx with ⟨e,he,hr⟩ | ⟨k,hk⟩
  · exact .inl ⟨e, h e he, hr⟩
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp hk
    exact .inr ⟨k, List.mem_map.mpr ⟨e, h e he, eq⟩⟩

end Aux.M20PartN
