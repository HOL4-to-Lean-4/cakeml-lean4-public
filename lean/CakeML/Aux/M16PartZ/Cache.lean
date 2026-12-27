import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc64

noncomputable section
namespace Aux.M16PartZ
open HOL monadic_enc64 ml_monadBase labLang lab_to_target

abbrev Bucket := List (asm.asm × List word8)
variable {enc : asm.asm → List word8} {n : Nat} {s : enc_state_64}

-- It suffices to know that successful lookups agree with the encoder.
def SoundBucket (enc : asm.asm → List word8) (xs : Bucket) :=
  ∀ a bs, ALOOKUP xs a = some bs → bs = enc a

def SoundCache (enc : asm.asm → List word8) (n : Nat) (s : enc_state_64) :=
  s.hash_tab_64.length = n ∧ EVERY (SoundBucket enc) s.hash_tab_64

theorem bucketAt (xs : List Bucket) (i : Nat) (h : EVERY (SoundBucket enc) xs)
    (hi : i < xs.length) :
    ∃ b, Msub state_exn_64.Subscript i xs = M_success b ∧ SoundBucket enc b ∧
      ∀ b', SoundBucket enc b' →
        ∃ ys, Mupdate state_exn_64.Subscript b' i xs = M_success ys ∧
          ys.length = xs.length ∧ EVERY (SoundBucket enc) ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    rw [EVERY] at h
    cases i with
    | zero => exact ⟨a,rfl,h.1, fun b hb => ⟨b :: xs,rfl,rfl,hb,h.2⟩⟩
    | succ i =>
      obtain ⟨b,hb,ok,upd⟩ := ih i h.2 (by simpa using hi)
      refine ⟨b,by rw [Msub, hb],ok,fun b' ok' => ?_⟩
      obtain ⟨ys,hy,len,hys⟩ := upd b' ok'
      exact ⟨a :: ys, by simp [Mupdate, hy], by simp [len], h.1, hys⟩

def Cached {α : Type} (enc : asm.asm → List word8) (n : Nat)
    (m : M enc_state_64 α state_exn_64) (x : α) :=
  ∀ s, SoundCache enc n s → ∃ t, m s = (M_success x, t) ∧ SoundCache enc n t

theorem cachedLookup (a : asm.asm) (hn : 0 < n) :
    Cached enc n (lookup_ins_table_64 enc n a) (enc a) := by
  intro s hs
  let i := monadic_enc.hash_asm n a % n
  obtain ⟨b,read,ok,upd⟩ := bucketAt s.hash_tab_64 i hs.2 (by rw [hs.1]; exact Nat.mod_lt _ hn)
  have hr : hash_tab_64_sub i s = (M_success b, s) := by
    exact Prod.ext read rfl
  unfold lookup_ins_table_64
  rw [st_ex_bind, hr]
  cases ha : ALOOKUP b a with
  | some bs =>
    have he := ok a bs ha
    exact ⟨s,by simp [ha,he,st_ex_return],hs⟩
  | none =>
    have ok' : SoundBucket enc ((a,enc a) :: b) := by
      intro x bs h
      rw [ALOOKUP] at h
      split at h
      · subst x; exact (Option.some.inj h).symm
      · exact ok x bs h
    obtain ⟨ys,hy,hlen,hys⟩ := upd _ ok'
    refine ⟨⟨ys⟩, ?_, hlen.trans hs.1, hys⟩
    unfold i at hy
    simp only [ha, st_ex_ignore_bind, st_ex_bind, st_ex_return, update_hash_tab_64,
      Marray_update, hy, K]

theorem cachedReturn {α : Type} (x : α) : Cached enc n (st_ex_return x) x :=
  fun s hs => ⟨s,rfl,hs⟩

theorem Cached.bind {α β : Type} {m : M enc_state_64 α state_exn_64} {x : α} {y : β}
    {f : α → M enc_state_64 β state_exn_64} (h : Cached enc n m x)
    (g : Cached enc n (f x) y) : Cached enc n (st_ex_bind m f) y := by
  intro s hs
  obtain ⟨t,ht,ok⟩ := h s hs
  rw [st_ex_bind,ht]
  exact g t ok

theorem cachedLine (skip : Nat) (l : line) (hn : 0 < n) :
    Cached enc n (enc_line_hash_64 enc skip n l) (enc_line enc skip l) := by
  cases l <;> rw [enc_line_hash_64, enc_line]
  · exact cachedReturn _
  · apply (cachedLookup _ hn).bind
    exact cachedReturn _
  · apply (cachedLookup _ hn).bind
    exact cachedReturn _

theorem cachedLines (skip : Nat) (ls : List line) (hn : 0 < n) :
    Cached enc n (enc_line_hash_64_ls enc skip n ls) (MAP (enc_line enc skip) ls) := by
  induction ls with
  | nil => exact cachedReturn _
  | cons x xs ih =>
    rw [enc_line_hash_64_ls]
    apply (cachedLine skip x hn).bind
    apply ih.bind
    exact cachedReturn _

theorem cachedSections (skip : Nat) (xs : List sec) (hn : 0 < n) :
    Cached enc n (enc_sec_hash_64_ls enc skip n xs) (MAP (enc_sec enc skip) xs) := by
  induction xs with
  | nil => exact cachedReturn _
  | cons s xs ih =>
    cases s with
    | Section k ls md =>
      rw [enc_sec_hash_64_ls]
      apply (cachedLines skip ls hn).bind
      apply ih.bind
      exact cachedReturn _

theorem emptyCache (n : Nat) : SoundCache enc n ⟨REPLICATE n []⟩ := by
  unfold SoundCache
  induction n with
  | zero => exact ⟨rfl,True.intro⟩
  | succ n ih =>
    refine ⟨congrArg Nat.succ ih.1, ?_, ih.2⟩
    simp [SoundBucket, ALOOKUP]

end Aux.M16PartZ
