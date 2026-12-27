import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_gcProof
open HOL
open data_to_word (config gc_kind max_heap_limit)
open misc (word_list_exists)
open set_sep (fun2set)
open stackLang (BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd CurrHeap EndOfHeap GenStart GlobReal Globals HeapLength NextFree OtherHeap TriggerGC store_name)
open wordSem (Word buffer word_loc)

/- HOL4: ∀c store m dm code_buffer data_buffer.
    init_store_ok c store m dm code_buffer data_buffer ⇔
    ∃limit curr.
      limit ≤ max_heap_limit (dimindex (:α)) c ∧ FLOOKUP store Globals = SOME (Word 0w) ∧
      FLOOKUP store GlobReal = SOME (Word curr) ∧ FLOOKUP store GenStart = SOME (Word 0w) ∧
      FLOOKUP store CurrHeap = SOME (Word curr) ∧ FLOOKUP store OtherHeap = FLOOKUP store EndOfHeap ∧
      FLOOKUP store NextFree = SOME (Word curr) ∧
      FLOOKUP store EndOfHeap = SOME (Word (curr + bytes_in_word * n2w limit)) ∧
      FLOOKUP store TriggerGC =
      SOME
        (Word
           (case c.gc_kind of
              None => curr + bytes_in_word * n2w limit
            | Simple => curr + bytes_in_word * n2w limit
            | Generational v1 => curr)) ∧ FLOOKUP store HeapLength = SOME (Word (bytes_in_word * n2w limit)) ∧
      FLOOKUP store CodeBuffer = SOME (Word code_buffer.position) ∧
      FLOOKUP store CodeBufferEnd = SOME (Word (code_buffer.position + n2w code_buffer.space_left)) ∧
      FLOOKUP store BitmapBuffer = SOME (Word data_buffer.position) ∧
      FLOOKUP store BitmapBufferEnd = SOME (Word (data_buffer.position + bytes_in_word * n2w data_buffer.space_left)) ∧
      code_buffer.buffer = [] ∧ data_buffer.buffer = [] ∧ word_list_exists curr (limit + limit) (fun2set (m,dm)) ∧
      byte_aligned curr -/
def init_store_ok {α β γ δ : Type} (c : config) (store : fmap store_name (word_loc α)) (m : word α → β) (dm : word α → Prop) (code_buffer : buffer α γ) (data_buffer : buffer α δ) : Prop :=
  ∃ limit curr,
    limit ≤ max_heap_limit (dimindex α) c ∧
      FLOOKUP store Globals = some (Word (n2w 0)) ∧
        FLOOKUP store GlobReal = some (Word curr) ∧
          FLOOKUP store GenStart = some (Word (n2w 0)) ∧
            FLOOKUP store CurrHeap = some (Word curr) ∧
              FLOOKUP store OtherHeap = FLOOKUP store EndOfHeap ∧
                FLOOKUP store NextFree = some (Word curr) ∧
                  FLOOKUP store EndOfHeap = some (Word (word_add curr (word_mul bytes_in_word (n2w limit)))) ∧
                    FLOOKUP store TriggerGC =
                        some
                          (Word
                            (match data_to_word.recordtype.config.seldef.gc_kind c with
                            | .Generational _ => curr
                            | _ => word_add curr (word_mul bytes_in_word (n2w limit)))) ∧
                      FLOOKUP store HeapLength = some (Word (word_mul bytes_in_word (n2w limit))) ∧
                        FLOOKUP store CodeBuffer = some (Word (buffer.position code_buffer)) ∧
                          FLOOKUP store CodeBufferEnd =
                              some
                                (Word (word_add (buffer.position code_buffer) (n2w (buffer.space_left code_buffer)))) ∧
                            FLOOKUP store BitmapBuffer = some (Word (buffer.position data_buffer)) ∧
                              FLOOKUP store BitmapBufferEnd =
                                  some
                                    (Word
                                      (word_add (buffer.position data_buffer)
                                        (word_mul bytes_in_word (n2w (buffer.space_left data_buffer))))) ∧
                                buffer.buffer code_buffer = [] ∧
                                  buffer.buffer data_buffer = [] ∧
                                    word_list_exists curr (limit + limit) (fun2set (m, dm)) ∧ byte_aligned curr

end data_to_word_gcProof

namespace Aux.M20Gc
open HOL word_gcFunctions stackLang

theorem lookup_updates {α β : Type} (k : α) (l : List (α × β)) (f : HOL.fmap α β)
    (h : ∀ p ∈ l, p.1 ≠ k) : (HOL.FUPDATE_LIST f l).look k = f.look k := by
  induction l generalizing f with
  | nil => rfl
  | cons p t ih =>
    have e : HOL.FUPDATE_LIST f (p :: t) = HOL.FUPDATE_LIST (HOL.FUPDATE f p) t := rfl
    rw [e, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    have : k ≠ p.1 := fun hk => h p List.mem_cons_self hk.symm
    simp [HOL.FUPDATE, this]

theorem fmap_ext {α β : Type} {f g : HOL.fmap α β} (h : ∀ x, f.look x = g.look x) : f = g := by
  cases f; cases g
  have := funext h
  simp at this
  subst this; rfl

theorem look_sub {α β : Type} (f : HOL.fmap α β) (k x : α) (h : x ≠ k) :
    (HOL.fdomsub f k).look x = f.look x := by
  have : HOL.COMPL (HOL.INSERT k HOL.EMPTY) x := fun hx => by
    rcases hx with hx | hx
    · exact h hx
    · exact hx
  simp [HOL.fdomsub, HOL.DRESTRICT, this]

theorem look_sub_self {α β : Type} (f : HOL.fmap α β) (k : α) :
    (HOL.fdomsub f k).look k = none := by
  have : ¬ HOL.COMPL (HOL.INSERT k HOL.EMPTY) k := fun hx => hx (Or.inl rfl)
  simp [HOL.fdomsub, HOL.DRESTRICT, this]

theorem app_sub {α β : Type} [Nonempty β] (f : HOL.fmap α β) (k x : α) (h : x ≠ k) :
    HOL.FAPPLY (HOL.fdomsub f k) x = HOL.FAPPLY f x := by
  simp only [HOL.FAPPLY, look_sub f k x h]

theorem restore {α β : Type} [Nonempty β] (s : HOL.fmap α β) (k : α) (l : List (α × β))
    (hk : HOL.FDOM s k) (h : ∀ p ∈ l, p.1 ≠ k) :
    ¬ HOL.FDOM (HOL.FUPDATE_LIST (HOL.fdomsub s k) l) k ∧
    HOL.FUPDATE_LIST s l =
      HOL.FUPDATE (HOL.FUPDATE_LIST (HOL.fdomsub s k) l) (k, HOL.FAPPLY s k) := by
  constructor
  · simp [HOL.FDOM, lookup_updates k l _ h, look_sub_self]
  · apply fmap_ext
    intro x
    by_cases hx : x = k
    · subst hx
      rw [lookup_updates x l s h]
      unfold HOL.FDOM at hk
      cases e : s.look x with
      | none => rw [e] at hk; simp at hk
      | some v => simp [HOL.FUPDATE, HOL.FAPPLY, e]
    · have key : ∀ (l : List (α × β)) (f g : HOL.fmap α β), f.look x = g.look x →
          (HOL.FUPDATE_LIST f l).look x = (HOL.FUPDATE_LIST g l).look x := by
        intro l
        induction l with
        | nil => intro f g e; exact e
        | cons p t ih =>
          intro f g e
          exact ih (HOL.FUPDATE f p) (HOL.FUPDATE g p) (by simp [HOL.FUPDATE, e])
      have : (HOL.FUPDATE (HOL.FUPDATE_LIST (HOL.fdomsub s k) l) (k, HOL.FAPPLY s k)).look x
          = (HOL.FUPDATE_LIST (HOL.fdomsub s k) l).look x := by simp [HOL.FUPDATE, hx]
      rw [this]
      exact key l _ _ (look_sub s k x hx).symm

theorem assum_sub {α : Type} (conf : data_to_word.config)
    (s : HOL.fmap store_name (wordSem.word_loc α)) :
    word_gc_fun_assum conf (HOL.fdomsub s store_name.Handler) = word_gc_fun_assum conf s := by
  have hd : ∀ x : store_name, x ≠ .Handler →
      HOL.FDOM (HOL.fdomsub s store_name.Handler) x = HOL.FDOM s x := by
    intro x hx; simp only [HOL.FDOM, look_sub s _ x hx]
  unfold word_gc_fun_assum
  rw [app_sub s _ .OtherHeap (by simp), app_sub s _ .CurrHeap (by simp),
    app_sub s _ .TriggerGC (by simp), app_sub s _ .HeapLength (by simp),
    app_sub s _ .GenStart (by simp), app_sub s _ .EndOfHeap (by simp),
    app_sub s _ .Globals (by simp)]
  congr 1
  apply propext
  constructor
  · intro h x hx
    have hne : x ≠ .Handler := by
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    exact hd x hne ▸ h x hx
  · intro h x hx
    have hne : x ≠ .Handler := by
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    exact (hd x hne).symm ▸ h x hx

theorem partial_sub {α β : Type} (g : List β) (s : HOL.fmap store_name (wordSem.word_loc α)) :
    word_gen_gc_can_do_partial g (HOL.fdomsub s store_name.Handler) =
      word_gen_gc_can_do_partial g s := by
  unfold word_gen_gc_can_do_partial
  rw [app_sub s _ .AllocSize (by simp), app_sub s _ .TriggerGC (by simp),
    app_sub s _ .EndOfHeap (by simp)]

theorem len_roots {α : Type} (conf : data_to_word.config) (roots i pa old m dm) :
    (word_gc_move_roots (α := α) conf (roots,i,pa,old,m,dm)).1.length = roots.length := by
  show (word_gc_move_roots.go conf old dm roots i pa m).1.length = roots.length
  induction roots generalizing i pa m with
  | nil => simp [word_gc_move_roots.go]
  | cons w ws ih => simp [word_gc_move_roots.go, ih]

theorem len_gen {α : Type} (conf : data_to_word.config) (roots i pa ib pb old m dm) :
    (word_gen_gc_move_roots (α := α) conf (roots,i,pa,ib,pb,old,m,dm)).1.length = roots.length := by
  show (word_gen_gc_move_roots.go conf old dm roots i pa ib pb m).1.length = roots.length
  induction roots generalizing i pa ib pb m with
  | nil => simp [word_gen_gc_move_roots.go]
  | cons w ws ih => simp [word_gen_gc_move_roots.go, ih]

theorem len_part {α : Type} (conf : data_to_word.config) (roots i pa old m dm gs rs) :
    (word_gen_gc_partial_move_roots (α := α) conf (roots,i,pa,old,m,dm,gs,rs)).1.length = roots.length := by
  show (word_gen_gc_partial_move_roots.go conf old dm gs rs roots i pa m).1.length = roots.length
  induction roots generalizing i pa m with
  | nil => simp [word_gen_gc_partial_move_roots.go]
  | cons w ws ih => simp [word_gen_gc_partial_move_roots.go, ih]

theorem len_full {α : Type} (conf : data_to_word.config) (roots new old m dm) :
    (word_full_gc (α := α) conf (roots,new,old,m,dm)).1.length = roots.length :=
  len_roots conf roots 0 new old m dm

theorem len_gen_gc {α : Type} (conf : data_to_word.config) (roots curr new len m dm) :
    (word_gen_gc (α := α) conf (roots,curr,new,len,m,dm)).1.length = roots.length :=
  len_gen conf roots _ _ _ _ _ _ _

theorem len_pfull {α : Type} (conf : data_to_word.config) (roots curr new len m dm gs rs) :
    (word_gen_gc_partial_full (α := α) conf (roots,curr,new,len,m,dm,gs,rs)).1.length = roots.length :=
  len_part conf roots _ _ _ _ _ _ _

theorem len_TL {γ δ : Type} (r : List γ) (x : δ) (xs : List δ) (h : r.length = (x :: xs).length) :
    xs.length = (HOL.TL r).length := by
  cases r <;> simp_all [HOL.TL]

/-- Every successful run is an update of the store at names other than the preserved ones,
and also commutes with removing `Handler`. -/
theorem shape {α : Type} (c : data_to_word.config) (xs : List (wordSem.word_loc α)) (m dm)
    (s : HOL.fmap store_name (wordSem.word_loc α)) (ys m1 s1)
    (h : word_gc_fun c (xs,m,dm,s) = some (ys,m1,s1)) :
    ∃ l, s1 = HOL.FUPDATE_LIST s l ∧ HOL.FDOM s1 .Globals ∧
      ∀ p ∈ l, p.1 ≠ .AllocSize ∧ p.1 ≠ .Handler ∧ p.1 ≠ .CodeBuffer ∧ p.1 ≠ .CodeBufferEnd ∧
        p.1 ≠ .BitmapBuffer ∧ p.1 ≠ .BitmapBufferEnd ∧ p.1 ≠ .Temp (HOL.n2w 29) ∧
        p.1 ≠ .HeapLength := by
  have glob : word_gc_fun_assum c s → HOL.FDOM s .Globals := fun a => a.1 _ (Or.inl rfl)
  have t : ∀ n, n < 7 → store_name.Temp (HOL.n2w n) ≠ .Temp (HOL.n2w 29) := by
    intro n hn e
    injection e with e
    have d : HOL.dimindex (Fin 5) = 5 := by
      exact _root_.Aux.dimindex_fin 5 (by omega)
    have := congrArg BitVec.toNat e
    simp only [HOL.n2w, BitVec.toNat_ofNat] at this
    rw [d] at this
    omega
  unfold word_gc_fun at h
  cases hk : c.gc_kind with
  | None =>
    simp only [hk] at h
    split at h
    next ha =>
      cases h
      refine ⟨_, rfl, ?_, ?_⟩
      · unfold HOL.FDOM; rw [lookup_updates _ _ _ (by simp)]; exact glob ha
      · simp
    next => cases h
  | Simple =>
    simp only [hk] at h
    split at h
    next ha =>
      cases h
      refine ⟨_, rfl, ?_, ?_⟩
      · simp [HOL.FDOM, HOL.FUPDATE_LIST, HOL.FUPDATE]
      · simp
    next => cases h
  | Generational g =>
    simp only [hk] at h
    split at h
    next => cases h
    next ha =>
      split at h
      all_goals
        split at h
        next =>
          cases h
          refine ⟨_, rfl, ?_, ?_⟩
          · simp [HOL.FDOM, HOL.FUPDATE_LIST, HOL.FUPDATE]
          · simp [t]
        next => cases h

end Aux.M20Gc

namespace data_to_word_gcProof
open HOL
open data_to_word (config)
open stackLang (AllocSize BitmapBuffer BitmapBufferEnd CodeBuffer CodeBufferEnd Globals Handler HeapLength Temp store_name)
open wordProps (gc_fun_ok)
open wordSem (word_loc)
open word_gcFunctions (word_gc_fun)

/- HOL4: word_gc_fun c (xs,m,dm,s) = SOME (ys,m1,s1) ⇒
  FLOOKUP s1 AllocSize = FLOOKUP s AllocSize ∧ FLOOKUP s1 Handler = FLOOKUP s Handler ∧
  FLOOKUP s1 CodeBuffer = FLOOKUP s CodeBuffer ∧ FLOOKUP s1 CodeBufferEnd = FLOOKUP s CodeBufferEnd ∧
  FLOOKUP s1 BitmapBuffer = FLOOKUP s BitmapBuffer ∧ FLOOKUP s1 BitmapBufferEnd = FLOOKUP s BitmapBufferEnd ∧
  FLOOKUP s1 (Temp 29w) = FLOOKUP s (Temp 29w) ∧ FLOOKUP s1 HeapLength = FLOOKUP s HeapLength ∧ Globals ∈ FDOM s1 -/
theorem word_gc_fun_IMP {α : Type} (c : config) (xs : List (word_loc α)) (m : word α → word_loc α) (dm : word α → Prop) (s : fmap store_name (word_loc α)) (ys : List (word_loc α)) (m1 : word α → word_loc α) (s1 : fmap store_name (word_loc α)) :
    word_gc_fun c (xs, m, dm, s) = some (ys, m1, s1) →
      FLOOKUP s1 AllocSize = FLOOKUP s AllocSize ∧
        FLOOKUP s1 Handler = FLOOKUP s Handler ∧
          FLOOKUP s1 CodeBuffer = FLOOKUP s CodeBuffer ∧
            FLOOKUP s1 CodeBufferEnd = FLOOKUP s CodeBufferEnd ∧
              FLOOKUP s1 BitmapBuffer = FLOOKUP s BitmapBuffer ∧
                FLOOKUP s1 BitmapBufferEnd = FLOOKUP s BitmapBufferEnd ∧
                  FLOOKUP s1 (Temp (n2w 29)) = FLOOKUP s (Temp (n2w 29)) ∧
                    FLOOKUP s1 HeapLength = FLOOKUP s HeapLength ∧ IN Globals (FDOM s1) := by
  intro h
  obtain ⟨l, e, hg, hl⟩ := Aux.M20Gc.shape c xs m dm s ys m1 s1 h
  have key : ∀ k, (∀ p ∈ l, p.1 ≠ k) → FLOOKUP s1 k = FLOOKUP s k := by
    intro k hk
    rw [e]; exact Aux.M20Gc.lookup_updates k l s hk
  exact ⟨key _ (fun p hp => (hl p hp).1), key _ (fun p hp => (hl p hp).2.1),
    key _ (fun p hp => (hl p hp).2.2.1), key _ (fun p hp => (hl p hp).2.2.2.1),
    key _ (fun p hp => (hl p hp).2.2.2.2.1), key _ (fun p hp => (hl p hp).2.2.2.2.2.1),
    key _ (fun p hp => (hl p hp).2.2.2.2.2.2.1), key _ (fun p hp => (hl p hp).2.2.2.2.2.2.2), hg⟩

/- HOL4: gc_fun_ok (word_gc_fun c1) -/
theorem gc_fun_ok_word_gc_fun {α : Type} (c1 : config) : gc_fun_ok (word_gc_fun c1 : wordSem.gc_fun_type α) := by
  intro wl m d s wl1 m1 s1 hH h
  have app : ∀ x : stackLang.store_name, x ≠ .Handler →
      HOL.FAPPLY (HOL.fdomsub s stackLang.store_name.Handler) x = HOL.FAPPLY s x :=
    fun x hx => Aux.M20Gc.app_sub s _ x hx
  unfold word_gcFunctions.word_gc_fun at h ⊢
  simp only [Aux.M20Gc.assum_sub, Aux.M20Gc.partial_sub,
    app .OtherHeap (by simp), app .CurrHeap (by simp), app .HeapLength (by simp),
    app .Globals (by simp), app .GenStart (by simp), app .EndOfHeap (by simp),
    app .AllocSize (by simp)] at h
  cases hk : c1.gc_kind with
  | None =>
    simp only [hk] at h ⊢
    split at h
    next ha =>
      cases h
      rw [if_pos ha]
      have r := Aux.M20Gc.restore s .Handler
        [(stackLang.store_name.NextFree, wordSem.word_loc.Word (wordSem.theWord (HOL.FAPPLY s .CurrHeap))),
         (.TriggerGC, .Word (wordSem.theWord (HOL.FAPPLY s .CurrHeap))),
         (.EndOfHeap, .Word (wordSem.theWord (HOL.FAPPLY s .CurrHeap)))] hH (by simp)
      exact ⟨rfl, r.1, by rw [← r.2]⟩
    next => cases h
  | Simple =>
    simp only [hk] at h ⊢
    split at h
    next ha =>
      cases h
      rw [if_pos ha]
      refine ⟨Aux.M20Gc.len_TL _ (HOL.FAPPLY s .Globals) _ (Aux.M20Gc.len_full _ _ _ _ _ _), ?_⟩
      refine ⟨(Aux.M20Gc.restore s .Handler _ hH (by simp)).1, ?_⟩
      rw [← (Aux.M20Gc.restore s .Handler _ hH (by simp)).2]
    next => cases h
  | Generational g =>
    simp only [hk] at h ⊢
    split at h
    next => cases h
    next ha =>
      rw [if_neg ha]
      split at h
      next hp =>
        rw [if_pos hp]
        split at h
        next hc =>
          cases h
          rw [if_pos hc]
          refine ⟨Aux.M20Gc.len_TL _ (HOL.FAPPLY s .Globals) _ (Aux.M20Gc.len_pfull _ _ _ _ _ _ _ _ _), ?_⟩
          refine ⟨(Aux.M20Gc.restore s .Handler _ hH (by simp)).1, ?_⟩
          rw [← (Aux.M20Gc.restore s .Handler _ hH (by simp)).2]
        next => cases h
      next hp =>
        rw [if_neg hp]
        split at h
        next hc =>
          cases h
          rw [if_pos hc]
          refine ⟨Aux.M20Gc.len_TL _ (HOL.FAPPLY s .Globals) _ (Aux.M20Gc.len_gen_gc _ _ _ _ _ _ _), ?_⟩
          refine ⟨(Aux.M20Gc.restore s .Handler _ hH (by simp)).1, ?_⟩
          rw [← (Aux.M20Gc.restore s .Handler _ hH (by simp)).2]
        next => cases h

end data_to_word_gcProof

#print axioms data_to_word_gcProof.word_gc_fun_IMP
#print axioms data_to_word_gcProof.gc_fun_ok_word_gc_fun
