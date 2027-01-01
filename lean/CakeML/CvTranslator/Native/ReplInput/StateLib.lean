import CakeML.CvTranslator.Native.ReplInput.Run
/-!
The state of the type inferencer as a value for the evaluator. Its substitution is a finite map, which the evaluator holds as a tree. `treeL_eq` computes the tree of a map
that is written as a list, and `st_inj` says that the value determines the state.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CvNative.ReplInput
open HOL basis_cv source_cv unify_cv infer_cv infer infer_t CvNative.ReplRun sptree

/-- one step of `sptree.insert`; `f` puts the entry into a part of the tree -/
def stepF {α : Type} (f : Nat → α → spt α → spt α) (k : Nat) (a : α) (t : spt α) : spt α :=
  match Nat.beq k 0 with
  | true => match t with | .LN => .LS a | .LS _ => .LS a | .BN x y => .BS x a y | .BS x _ y => .BS x a y
  | false => match Nat.beq (k % 2) 0 with
    | true => match t with
      | .LN => .BN (f ((k-1)/2) a .LN) .LN | .LS b => .BS (f ((k-1)/2) a .LN) b .LN
      | .BN x y => .BN (f ((k-1)/2) a x) y | .BS x b y => .BS (f ((k-1)/2) a x) b y
    | false => match t with
      | .LN => .BN .LN (f ((k-1)/2) a .LN) | .LS b => .BS .LN b (f ((k-1)/2) a .LN)
      | .BN x y => .BN x (f ((k-1)/2) a y) | .BS x b y => .BS x b (f ((k-1)/2) a y)
/-- `sptree.insert` by recursion on a bound for the depth, so that the kernel can compute it -/
def insF {α : Type} : Nat → Nat → α → spt α → spt α
  | 0 => fun _ _ t => t
  | n+1 => stepF (insF n)

theorem bfalse {a : Nat} (h : a ≠ 0) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem evenIff (k : Nat) : EVEN k ↔ k % 2 = 0 := by
  induction k with
  | zero => simp [EVEN]
  | succ k ih => simp only [EVEN, ih]; omega
theorem insF_eq {α : Type} (n : Nat) : ∀ (k : Nat) (a : α) (t : spt α), k + 1 < 2 ^ n → insF n k a t = sptree.insert k a t := by
  induction n with
  | zero => intro k a t h; simp at h
  | succ n ih =>
    intro k a t h
    have h' : k ≠ 0 → (k-1)/2 + 1 < 2 ^ n := fun _ => by rw [Nat.pow_succ] at h; omega
    show stepF (insF n) k a t = _
    unfold stepF
    by_cases hk : k = 0
    · subst hk; cases t <;> rw [sptree.insert] <;> simp
    · have e : Nat.beq k 0 = false := bfalse hk
      rw [e]; dsimp only
      by_cases h2 : k % 2 = 0
      · have e2 : Nat.beq (k % 2) 0 = true := by simp [h2]
        have ev : EVEN k := (evenIff k).mpr h2
        rw [e2]; cases t <;> rw [sptree.insert] <;> simp [hk, ev, ih _ _ _ (h' hk)]
      · have e2 : Nat.beq (k % 2) 0 = false := bfalse h2
        have ev : ¬ EVEN k := fun e => h2 ((evenIff k).mp e)
        rw [e2]; cases t <;> rw [sptree.insert] <;> simp [hk, ev, ih _ _ _ (h' hk)]

theorem fm2sp_empty {α : Type} : fmsp.fm2sp (FEMPTY : fmap Nat α) = .LN :=
  Aux.M3PartA.tree_eq_of_lookup (Aux.M3PartA.fm2sp_spec _).1 trivial fun k => by rw [(Aux.M3PartA.fm2sp_spec _).2]; simp [FEMPTY, Aux.lookup_LN]
theorem fm2sp_update {α : Type} (m : fmap Nat α) (k : Nat) (a : α) : fmsp.fm2sp (FUPDATE m (k, a)) = sptree.insert k a (fmsp.fm2sp m) :=
  Aux.M3PartA.tree_eq_of_lookup (Aux.M3PartA.fm2sp_spec _).1 (Aux.M3PartA.wf_insert _ _ _ (Aux.M3PartA.fm2sp_spec _).1) fun j => by
    rw [(Aux.M3PartA.fm2sp_spec _).2]
    by_cases h : j = k
    · subst h; rw [Aux.lookup_insert_same]; simp [FUPDATE]
    · rw [Aux.lookup_insert, (Aux.M3PartA.fm2sp_spec _).2]; simp [FUPDATE, h]
theorem fm2sp_inj {α : Type} {m m' : fmap Nat α} (h : fmsp.fm2sp m = fmsp.fm2sp m') : m = m' := by
  have : m.look = m'.look := funext fun k => by rw [← (Aux.M3PartA.fm2sp_spec m).2, ← (Aux.M3PartA.fm2sp_spec m').2, h]
  cases m; cases m'; simp_all
theorem spt_inj {α : Type} {f : α → cv} (hf : Function.Injective f) : ∀ a b : spt α, from_sptree_sptree_spt f a = from_sptree_sptree_spt f b → a = b
  | .LN, b, h => by cases b <;> simp [from_sptree_sptree_spt] at h ⊢
  | .LS _, b, h => by cases b <;> simp [from_sptree_sptree_spt] at h ⊢; exact hf h
  | .BN x y, b, h => by
    cases b <;> simp [from_sptree_sptree_spt] at h ⊢
    exact ⟨spt_inj hf _ _ h.1, spt_inj hf _ _ h.2⟩
  | .BS x a y, b, h => by
    cases b <;> simp [from_sptree_sptree_spt] at h ⊢
    exact ⟨spt_inj hf _ _ h.1, hf h.2.1, spt_inj hf _ _ h.2.2⟩

theorem from_fmap_eq (m : fmap Nat infer_t) : from_fmap from_infer_t_infer_t_infer_t m = from_sptree_sptree_spt from_infer_t_infer_t_infer_t (fmsp.fm2sp m) := by
  unfold from_fmap; rw [Aux.M8PartB.fromMapEq]
theorem st_inj : Function.Injective from_infer_infer_infer_st := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [from_infer_infer_infer_st, from_fmap_eq, cv.Pair.injEq, cv.Num.injEq] at h
  obtain ⟨rfl, h, rfl⟩ := h
  rw [fm2sp_inj (spt_inj infer_t_inj _ _ h)]

/-- the map with the entries `l`, the last one first -/
noncomputable def ofL (l : List (Nat × infer_t)) : fmap Nat infer_t := l.foldr (fun p m => FUPDATE m p) FEMPTY
def treeL (l : List (Nat × infer_t)) : spt infer_t := l.foldr (fun p t => insF 12 p.1 p.2 t) .LN
theorem treeL_eq (l : List (Nat × infer_t)) (h : l.all (fun p => Nat.ble p.1 4000) = true) : fmsp.fm2sp (ofL l) = treeL l := by
  induction l with
  | nil => exact fm2sp_empty
  | cons p l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hp := Nat.le_of_ble_eq_true h.1
    show fmsp.fm2sp (FUPDATE (ofL l) (p.1, p.2)) = insF 12 p.1 p.2 (treeL l)
    rw [fm2sp_update, ih h.2, insF_eq _ _ _ _ (by omega)]


/-- `call_infer` on its three arguments -/
def callE : E := .app 0 1 (.cons (.var 0) (.cons (.var 1) (.cons (.var 2) .nil)))
theorem callE_den (a b c : cv) : callE.den F [a, b, c] = infer_cv.cv_call_infer a b c := rfl
/-- the evaluator, started with the environment `c`, the program `p` and the next type number `n`, answers "success" with the environment `i` and the state `s` -/
def runCall (c p : V) (n : Nat) (i s : V) : Bool := gives (eval CvNative.ReplRun.code (2 ^ 60) [c, p, .num n] callE) (.pair (.pair (.num 0) i) s)

theorem of_call {c p i s : V} {n : Nat} {env env' : inf_env} {prog : List ast.dec} {st : infer_st} (hc : c.den = from_infer_infer_inf_env env)
    (hp : p.den = from_list from_ast_ast_dec prog) (hi : i.den = from_infer_infer_inf_env env') (hs : s.den = from_infer_infer_infer_st st)
    (h : runCall c p n i s = true) : infer_ds env prog { next_uvar := 0, subst := FEMPTY, next_id := n : infer_st } = (ml_monadBase.exc.M_success env', st) := by
  unfold runCall gives at h
  split at h
  case h_2 => simp at h
  rename_i x hr
  rw [beq_iff] at h
  subst h
  have e := (eval_sound CvNative.ReplRun.code F code_ok (2 ^ 60)).1 _ _ _ hr
  simp only [List.map_cons, List.map_nil, callE_den, hc, hp, V.den, hi, hs] at e
  rw [← cv_call_infer_thm _ _ _ (call_infer_pre_thm _ _ _)] at e
  unfold call_infer at e
  generalize infer_ds env prog _ = r at e ⊢
  obtain ⟨r, s⟩ := r
  simp only [from_pair, cv.Pair.injEq] at e
  rw [success_inj env_inj e.1, st_inj e.2]
end CvNative.ReplInput
