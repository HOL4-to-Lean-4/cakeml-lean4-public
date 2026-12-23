import CakeML.Compiler.Inference.InferProps
import CakeML.Semantics.Proofs.NamespaceProps

namespace Aux.M8PartC
open HOL «namespace» typeSystem inferProps ast

theorem lookupEq {α β γ : Type} {a b : «namespace».namespace α β γ}
    (h : nsAll2 (fun _ x y => x = y) a b) (n : «namespace».id α β) :
    nsLookup a n = nsLookup b n := by
  cases ha : nsLookup a n with
  | some x => obtain ⟨y,hy,rfl⟩ := h.1.1 n x ha; exact hy.symm
  | none => cases hb : nsLookup b n with
    | none => rfl
    | some y => obtain ⟨x,hx,_⟩ := h.2.1 n y hb; simp [ha] at hx

theorem fixType (f : type_ident → type_ident) (x : t)
    (h : ∀ i, set_tids x i → f i = i) : ts_tid_rename f x = x := by
  induction x using t.rec (motive_2 := fun xs =>
      (∀ i, BIGUNION (LIST_TO_SET (xs.map set_tids)) i → f i = i) →
      xs.map (ts_tid_rename f) = xs) with
  | Tvar => simp [ts_tid_rename]
  | Tvar_db => simp [ts_tid_rename]
  | Tapp ts n ih =>
    rw [set_tids] at h
    rw [ts_tid_rename, h n (Or.inl rfl), ih (fun i hi => h i (Or.inr hi))]
  | nil => intros; rfl
  | cons a as ia il =>
    rename_i hh
    simp only [List.map_cons]
    rw [ia (fun i hi => hh i ⟨_,List.mem_cons_self,hi⟩),
        il (fun i hi => by
          obtain ⟨z,hz,zi⟩ := hi
          exact hh i ⟨z,List.mem_cons_of_mem _ hz,zi⟩)]

theorem fixedList {α : Type} (f : α → α) (xs : List α) :
    xs.map f = xs ↔ ∀ x ∈ xs, f x = x := by
  induction xs <;> simp_all

theorem allMem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

theorem invAt {f : Nat → Nat} {s t : set Nat} (h : INJ f s t) {x : Nat} (hx : s x) :
    LINV f s (f x) = x := by
  have hi : IMAGE f s (f x) := ⟨x,rfl,hx⟩
  have he : ∃ z, s z ∧ f z = f x := ⟨x,hx,rfl⟩
  have H := Classical.epsilon_spec he
  rw [LINV, LINV_OPT, if_pos hi]
  exact h.2 _ _ H.1 hx H.2

theorem combineTypes (f g : type_ident → type_ident) (x : t) :
    ts_tid_rename f (ts_tid_rename g x) = ts_tid_rename (f ∘ g) x := by
  induction x using t.rec (motive_2 := fun xs =>
      (xs.map (ts_tid_rename g)).map (ts_tid_rename f) = xs.map (ts_tid_rename (f ∘ g))) <;>
    simp_all only [ts_tid_rename, List.map_cons, List.map_nil, Function.comp_apply]

theorem mapFixed {α β γ : Type} {e : «namespace».namespace α β γ} {f : γ → γ}
    (h : nsAll (fun _ x => f x = x) e) :
    nsAll2 (fun _ x y => x = y) (nsMap f e) e := by
  have eq (i) : nsLookup (nsMap f e) i = nsLookup e i := by
    rw [namespaceProps.nsLookup_nsMap]
    cases he : nsLookup e i with
    | none => rfl
    | some x => simp [OPTION_MAP, h i x he]
  have modEq (p) : nsLookupMod (nsMap f e) p = none ↔ nsLookupMod e p = none := by
    rw [namespaceProps.nsLookupMod_nsMap]
    cases nsLookupMod e p <;> simp [OPTION_MAP]
  exact ⟨⟨fun i x hx => ⟨x,(eq i).symm.trans hx,rfl⟩, fun p => (modEq p).mpr⟩,
    ⟨fun i x hx => ⟨x,(eq i).trans hx,rfl⟩,fun p => (modEq p).mp⟩⟩

theorem inRenamed (f : type_ident → type_ident) (s : set type_ident) (x : t)
    (hx : set_tids_subset s x) : set_tids_subset (IMAGE f s) (ts_tid_rename f x) := by
  unfold set_tids_subset at *
  induction x using t.rec (motive_2 := fun xs =>
      SUBSET (BIGUNION (LIST_TO_SET (xs.map set_tids))) s →
      SUBSET (BIGUNION (LIST_TO_SET ((xs.map (ts_tid_rename f)).map set_tids))) (IMAGE f s)) with
  | Tvar | Tvar_db => simp [ts_tid_rename, set_tids, SUBSET, EMPTY]
  | Tapp ts n ih =>
    rw [set_tids] at hx
    rw [ts_tid_rename, set_tids]
    rintro i (rfl | hi)
    · exact ⟨n,rfl,hx _ (.inl rfl)⟩
    · exact ih (fun _ h => hx _ (.inr h)) _ hi
  | nil => simp [SUBSET, BIGUNION, LIST_TO_SET]
  | cons x xs ih it =>
    rename_i h
    rintro i ⟨u,hu,hi⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ih (fun _ a => h _ ⟨_,List.mem_cons_self,a⟩) _ hi
    · apply it _ _ ⟨u,hu,hi⟩
      rintro _ ⟨z,hz,ha⟩
      exact h _ ⟨z,List.mem_cons_of_mem _ hz,ha⟩

theorem renameZip {α : Type} (f : type_ident → type_ident) (xs : List α) (ys : List t) :
    o_f (ts_tid_rename f) (alist_to_fmap (ZIP (xs,ys))) =
      alist_to_fmap (ZIP (xs,ys.map (ts_tid_rename f))) := by
  have eq : ∀ k, ((alist_to_fmap (ZIP (xs,ys))).look k).map (ts_tid_rename f) =
      (alist_to_fmap (ZIP (xs,ys.map (ts_tid_rename f)))).look k := by
    intro k
    induction xs generalizing ys with
    | nil => simp [ZIP,alist_to_fmap,FEMPTY]
    | cons x xs ih =>
      cases ys with
      | nil => simp [ZIP,alist_to_fmap,FEMPTY]
      | cons y ys =>
        by_cases h : k = x <;> simp [ZIP, alist_to_fmap,FUPDATE,h] at * <;> apply ih
  have ext (a b : fmap α t) (e : a.look = b.look) : a = b := by
    cases a; cases b; cases e; rfl
  exact ext _ _ (funext eq)

end Aux.M8PartC
