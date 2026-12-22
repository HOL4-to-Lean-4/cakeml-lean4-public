import CakeML.Characteristic.CfHeaps
import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace cfStore
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps


variable {φ : Type}
/- HOL4: Definition store2heap_aux_def:
  store2heap_aux n [] = ({}: heap) /\
  store2heap_aux n (v :: t) = (Mem n v) INSERT (store2heap_aux (n+1: num) t) -/
def store2heap_aux (n : Nat) : store v → heap
  | [] => EMPTY
  | x :: xs => INSERT (Mem n x) (store2heap_aux (n+1) xs)
/- HOL4: Definition store2heap_def:
  store2heap l = store2heap_aux (0: num) l -/
def store2heap := store2heap_aux 0
/- HOL4: Definition ffi_has_index_in_def:
  ffi_has_index_in ns (IO_event (ExtCall i) conf ws) = (MEM i ns) /\
  ffi_has_index_in _ _ = F -/
def ffi_has_index_in (ns : List mlstring) : io_event → Prop
  | .IO_event (.ExtCall i) _ _ => i ∈ ns
  | _ => False
/- HOL4: Definition parts_ok_def:
  parts_ok st ((proj,parts):'ffi ffi_proj) <=>
    ALL_DISTINCT (FLAT (MAP FST parts)) /\
    EVERY (ffi_has_index_in (FLAT (MAP FST parts))) st.io_events /\
    (!ns u.
       MEM (ns,u) parts ==>
       ?s. !n. MEM n ns ==> FLOOKUP (proj st.ffi_state) n = SOME s) /\
    (!x conf bytes m ns u.
       MEM (ns,u) parts /\ MEM m ns /\
       u m conf bytes (proj x ' m) = SOME FFIdiverge ==>
        st.oracle (ExtCall m) x conf bytes = Oracle_final(FFI_diverged)) /\
    !x conf bytes w new_bytes m ns u.
      MEM (ns,u) parts /\ MEM m ns /\
      u m conf bytes (proj x ' m) = SOME(FFIreturn new_bytes w) ==>
      LENGTH new_bytes = LENGTH bytes /\
      ?y.
        st.oracle (ExtCall m) x conf bytes = Oracle_return y new_bytes /\
        proj x |++ (MAP (\n. (n,w)) ns) = proj y -/
def parts_ok (st : ffi_state φ) (p : ffi_proj φ) : Prop :=
  let (proj,parts) := p
  let names := (parts.map Prod.fst).flatten
  ALL_DISTINCT names ∧ EVERY (ffi_has_index_in names) st.io_events ∧
  (∀ ns u, (ns,u) ∈ parts → ∃ s, ∀ n ∈ ns, FLOOKUP (proj st.ffi_state) n = some s) ∧
  (∀ x conf bytes m ns u, (ns,u) ∈ parts ∧ m ∈ ns ∧
    u m conf bytes (FAPPLY (proj x) m) = some FFIdiverge →
    st.oracle (ExtCall m) x conf bytes = Oracle_final FFI_diverged) ∧
  ∀ x conf bytes w new_bytes m ns u, (ns,u) ∈ parts ∧ m ∈ ns ∧
    u m conf bytes (FAPPLY (proj x) m) = some (FFIreturn new_bytes w) →
    new_bytes.length = bytes.length ∧ ∃ y,
    st.oracle (ExtCall m) x conf bytes = Oracle_return y new_bytes ∧
    FUPDATE_LIST (proj x) (ns.map fun n => (n,w)) = proj y
/- HOL4: Definition ffi2heap_def:
  ffi2heap ((proj,parts):'ffi ffi_proj) st =
    if parts_ok st (proj,parts) then
      FFI_split INSERT
      { FFI_part s u ns ts |
        MEM (ns,u) parts /\ ns <> [] /\
        ts = FILTER (ffi_has_index_in ns) st.io_events /\
        !n. MEM n ns ==> FLOOKUP (proj st.ffi_state) n = SOME s }
    else
      { FFI_full st.io_events } -/
def ffi2heap (p : ffi_proj φ) (st : ffi_state φ) : heap :=
  if parts_ok st p then
    INSERT FFI_split (fun x => ∃ s u ns ts, x = FFI_part s u ns ts ∧
      (ns,u) ∈ p.2 ∧ ns ≠ [] ∧ ts = FILTER (ffi_has_index_in ns) st.io_events ∧
      ∀ n ∈ ns, FLOOKUP (p.1 st.ffi_state) n = some s)
  else INSERT (FFI_full st.io_events) EMPTY
/- HOL4: Definition st2heap_def:
  st2heap (f:'ffi ffi_proj) (st: 'ffi semanticPrimitives$state) =
    store2heap st.refs UNION ffi2heap f st.ffi -/
def st2heap (p : ffi_proj φ) (s : state φ) := UNION (store2heap s.refs) (ffi2heap p s.ffi)

/- HOL4: !s n x.
      store2heap_aux n (s ++ [x]) =
      (Mem (LENGTH s + n) x) INSERT store2heap_aux n s -/
theorem store2heap_aux_append : ∀ s n x,
    store2heap_aux n (s ++ [x]) = INSERT (Mem (LENGTH s + n) x) (store2heap_aux n s) := by
  intro s
  induction s with
  | nil => simp [store2heap_aux, LENGTH]
  | cons y ys ih =>
    intro n x
    simp only [List.cons_append, store2heap_aux, ih, LENGTH, List.length_cons]
    rw [show ys.length + 1 + n = ys.length + (n+1) by omega]
    funext z
    exact propext or_left_comm

/- HOL4: !s x. store2heap (s ++ [x]) = Mem (LENGTH s) x INSERT store2heap s -/
theorem store2heap_append : ∀ s x,
    store2heap (s ++ [x]) = INSERT (Mem (LENGTH s) x) (store2heap s) := by
  intro s x
  exact store2heap_aux_append s 0 x

/- HOL4: !s n u v.
      (Mem u v IN store2heap_aux n s) =
      (Mem (SUC u) v IN store2heap_aux (SUC n) s) -/
theorem store2heap_aux_suc : ∀ s n u v,
    Mem u v ∈ store2heap_aux n s ↔ Mem (u + 1) v ∈ store2heap_aux (n + 1) s := by
  intro s n u x
  induction s generalizing n u with
  | nil => exact Iff.rfl
  | cons y ys ih =>
    change (Mem u x = Mem n y ∨ Mem u x ∈ store2heap_aux (n+1) ys) ↔
      (Mem (u+1) x = Mem (n+1) y ∨ Mem (u+1) x ∈ store2heap_aux (n+1+1) ys)
    rw [ih (n+1) u]
    simp

end cfStore

namespace Aux.M5PartD
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cfStore
theorem store_bounds : ∀ s n u x, Mem u x ∈ store2heap_aux n s → n ≤ u ∧ u < LENGTH s + n := by
  intro s n u x h
  induction s generalizing n with
  | nil => exact False.elim h
  | cons y ys ih =>
    rw [store2heap_aux] at h
    rcases h with h|h
    · cases h
      simp [LENGTH]
    · rcases ih (n+1) h with ⟨hl, hu⟩
      constructor
      · exact Nat.le_trans (Nat.le_succ n) hl
      · simpa [LENGTH, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu
end Aux.M5PartD

namespace cfStore
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps Aux.M5PartD
variable {φ : Type}

/- HOL4: !s n u v. Mem u v IN store2heap_aux n s ==> (u >= n) -/
theorem store2heap_aux_IN_bound : ∀ s n u v, Mem u v ∈ store2heap_aux n s → u ≥ n := by
  intro s n u x h
  exact (store_bounds s n u x h).1

/- HOL4: !s x. ~ (Mem (LENGTH s) x IN (store2heap s)) -/
theorem store2heap_alloc_disjoint : ∀ s x, Mem (LENGTH s) x ∉ store2heap s := by
  intro s x h
  exact (Nat.lt_irrefl _) (store_bounds s 0 _ x h).2

/- HOL4: !s r x. Mem r x IN (store2heap s) ==> r < LENGTH s -/
theorem store2heap_IN_LENGTH : ∀ s r x, Mem r x ∈ store2heap s → r < LENGTH s := by
  intro s r x h
  exact (store_bounds s 0 r x h).2

/- HOL4: !s r x. Mem r x IN (store2heap s) ==> EL r s = x -/
theorem store2heap_IN_EL : ∀ s r x, Mem r x ∈ store2heap s → EL r s = x := by
  intro s r x h
  induction s generalizing r with
  | nil => exact False.elim h
  | cons y ys ih =>
    rcases (show Mem r x = Mem 0 y ∨ Mem r x ∈ store2heap_aux 1 ys from h) with h|h
    · cases h
      rfl
    · have := store2heap_aux_IN_bound _ _ _ _ h
      cases r with
      | zero => contradiction
      | succ r => exact ih r ((store2heap_aux_suc ys 0 r x).mpr h)

/- HOL4: !s r x.
      Mem r x IN (store2heap s) ==>
      !x'. Mem r x' IN (store2heap s) ==> x = x' -/
theorem store2heap_IN_unique_key : ∀ s r x,
    Mem r x ∈ store2heap s → ∀ x', Mem r x' ∈ store2heap s → x = x' := by
  intro s r x h y g
  exact (store2heap_IN_EL _ _ _ h).symm.trans (store2heap_IN_EL _ _ _ g)

/- HOL4: ~(Mem rv x IN ffi2heap (p:'ffi ffi_proj) f) -/
theorem Mem_NOT_IN_ffi2heap : ∀ rv x (p : ffi_proj φ) f, Mem rv x ∉ ffi2heap p f := by
  intro r x p f h
  unfold ffi2heap at h
  split at h
  · rcases h with h|⟨_,_,_,_,h,_⟩ <;> cases h
  · rcases h with h|h
    · cases h
    · exact h

/- HOL4: ∀n s. FFI_split ∉ store2heap_aux n s -/
theorem FFI_split_NOT_IN_store2heap_aux : ∀ n s, FFI_split ∉ store2heap_aux n s := by
  intro n s
  induction s generalizing n with
  | nil => exact id
  | cons y ys ih =>
    intro h
    rw [store2heap_aux] at h
    rcases h with h|h
    · cases h
    · exact ih _ h

/- HOL4: ∀n s. FFI_part x1 x2 x3 x4 ∉ store2heap_aux n s -/
theorem FFI_part_NOT_IN_store2heap_aux : ∀ x1 x2 x3 x4 n s,
    FFI_part x1 x2 x3 x4 ∉ store2heap_aux n s := by
  intro a b c d n s
  induction s generalizing n with
  | nil => exact id
  | cons y ys ih =>
    intro h
    rw [store2heap_aux] at h
    rcases h with h|h
    · cases h
    · exact ih _ h

/- HOL4: ∀n s. FFI_full x1 ∉ store2heap_aux n s -/
theorem FFI_full_NOT_IN_store2heap_aux : ∀ x1 n s, FFI_full x1 ∉ store2heap_aux n s := by
  intro a n s
  induction s generalizing n with
  | nil => exact id
  | cons y ys ih =>
    intro h
    rw [store2heap_aux] at h
    rcases h with h|h
    · cases h
    · exact ih _ h

/- HOL4: !s. ~(FFI_split ∈ store2heap s) /\
        ~(FFI_part x1 x2 x3 x4 ∈ store2heap s) /\
        ~(FFI_full y2 ∈ store2heap s) -/
theorem FFI_part_NOT_IN_store2heap : ∀ x1 x2 x3 x4 y2 s,
    FFI_split ∉ store2heap s ∧ FFI_part x1 x2 x3 x4 ∉ store2heap s ∧
    FFI_full y2 ∉ store2heap s := by
  intro a b c d e s
  exact ⟨FFI_split_NOT_IN_store2heap_aux _ _, FFI_part_NOT_IN_store2heap_aux _ _ _ _ _ _,
    FFI_full_NOT_IN_store2heap_aux _ _ _⟩

/- HOL4: !s r x y.
      Mem r y IN (store2heap s) ==>
      store2heap (LUPDATE x r s) = Mem r x INSERT ((store2heap s) DELETE Mem r y) -/
theorem store2heap_LUPDATE : ∀ s r x y, Mem r y ∈ store2heap s →
    store2heap (LUPDATE x r s) = INSERT (Mem r x) (DELETE (store2heap s) (Mem r y)) := by
  intro s r x y h
  suffices ∀ n, Mem (r+n) y ∈ store2heap_aux n s →
      store2heap_aux n (LUPDATE x r s) =
        INSERT (Mem (r+n) x) (DELETE (store2heap_aux n s) (Mem (r+n) y)) from this 0 h
  clear h
  induction s generalizing r with
  | nil => exact fun _ h => False.elim h
  | cons z zs ih =>
    intro n h
    rw [store2heap_aux] at h
    cases r with
    | zero =>
      rw [Nat.zero_add] at h ⊢
      have hn : Mem n y ∉ store2heap_aux (n+1) zs := fun m =>
        Nat.not_succ_le_self n (store2heap_aux_IN_bound _ _ _ _ m)
      have he := h.resolve_right hn
      cases he
      rw [LUPDATE, store2heap_aux, store2heap_aux]
      funext a
      change (a = _ ∨ a ∈ store2heap_aux _ _) = (_ ∨ (a = _ ∨ a ∈ store2heap_aux _ _) ∧ _)
      by_cases ha : a = Mem n y
      · subst a
        simp [hn]
      · simp [ha]
    | succ r =>
      rw [show r.succ + n = r + (n+1) by omega] at h ⊢
      have hn : Mem (r+(n+1)) y ≠ Mem n z := by
        intro hmem
        cases hmem
      rw [LUPDATE, store2heap_aux, ih r (n+1) (h.resolve_left hn), store2heap_aux]
      funext a
      simp only [INSERT, DELETE]
      grind

/- HOL4: !st ck. st2heap (p:'ffi ffi_proj) (st with clock := ck) = st2heap p st -/
theorem st2heap_clock (p : ffi_proj φ) : ∀ (st : state φ) ck,
    st2heap p { st with clock := ck } = st2heap p st := by
  intros
  rfl

end cfStore
