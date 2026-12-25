import CakeML.Aux.M12PartC.ShiftMax
import CakeML.Aux.M3PartA.Unification

/-! Facts on `sptree`, `toAList`, `env_to_list` and `LIST_REL`. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open HOL wordSem

/-! ### sptree -/

theorem wf_mk_BN {α : Type} {a b : spt α} (ha : sptree.wf a) (hb : sptree.wf b) :
    sptree.wf (sptree.mk_BN a b) := by
  cases a <;> cases b <;> simp_all [sptree.mk_BN, sptree.wf, sptree.isEmpty]

theorem wf_mk_BS {α : Type} {a b : spt α} {v : α} (ha : sptree.wf a) (hb : sptree.wf b) :
    sptree.wf (sptree.mk_BS a v b) := by
  cases a <;> cases b <;> simp_all [sptree.mk_BS, sptree.wf, sptree.isEmpty]

theorem wf_inter {α β : Type} (a : spt α) (b : spt β) : sptree.wf (sptree.inter a b) := by
  induction a generalizing b with
  | LN => simp [sptree.inter, sptree.wf]
  | LS a => cases b <;> simp [sptree.inter, sptree.wf]
  | BN l r il ir =>
    cases b <;> simp only [sptree.inter] <;>
      first | trivial | exact wf_mk_BN (il _) (ir _) | exact wf_mk_BS (il _) (ir _)
  | BS l a r il ir =>
    cases b <;> simp only [sptree.inter] <;>
      first | trivial | exact wf_mk_BN (il _) (ir _) | exact wf_mk_BS (il _) (ir _)

theorem inter_congr {α β : Type} {a b : spt α} {c : spt β}
    (h : ∀ k, k ∈ sptree.domain c → sptree.lookup k a = sptree.lookup k b) :
    sptree.inter a c = sptree.inter b c := by
  apply Aux.M3PartA.tree_eq_of_lookup (wf_inter _ _) (wf_inter _ _)
  intro k
  rw [Aux.lookup_inter, Aux.lookup_inter]
  cases hc : sptree.lookup k c with
  | none => rfl
  | some v => exact h k ((Aux.mem_domain c k).2 ⟨v, hc⟩)

theorem wf_fromAList {α : Type} (l : List (Nat × α)) : sptree.wf (sptree.fromAList l) := by
  induction l with
  | nil => exact trivial
  | cons p l ih => exact Aux.M3PartA.wf_insert p.2 p.1 _ ih

theorem alookup_mem {α β : Type} {l : List (α × β)} (hd : (l.map Prod.fst).Nodup) (x : α) (v : β) :
    ALOOKUP l x = some v ↔ (x,v) ∈ l :=
  (misc.MEM_ALOOKUP l x v ((Aux.ALL_DISTINCT_iff _).2 hd)).symm

theorem alookup_perm {α β : Type} {l l' : List (α × β)} (hp : l.Perm l') (hd : (l.map Prod.fst).Nodup)
    (x : α) : ALOOKUP l x = ALOOKUP l' x := by
  have hd' : (l'.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.1 hd
  apply Option.ext
  intro v
  rw [alookup_mem hd, alookup_mem hd', hp.mem_iff]

theorem fromAList_perm {α : Type} {l l' : List (Nat × α)} (hp : l.Perm l')
    (hd : (l.map Prod.fst).Nodup) : sptree.fromAList l = sptree.fromAList l' := by
  apply Aux.M3PartA.tree_eq_of_lookup (wf_fromAList _) (wf_fromAList _)
  intro k
  rw [Aux.lookup_fromAList, Aux.lookup_fromAList, alookup_perm hp hd]

theorem subspt_of {α : Type} (s t : spt α)
    (h : ∀ k v, sptree.lookup k s = some v → sptree.lookup k t = some v) : sptree.subspt s t := by
  have cen (u : spt α) : sptree.lookup 0 u = sptree.spt_center u := by
    cases u <;> simp [sptree.lookup, sptree.spt_center]
  have child (u : spt α) (k : Nat) :
      sptree.lookup k (sptree.spt_left u) = sptree.lookup (2*k+2) u ∧
      sptree.lookup k (sptree.spt_right u) = sptree.lookup (2*k+1) u := by
    cases u <;> simp [sptree.spt_left, sptree.spt_right, Aux.lookup_LN, Aux.lookup_LS_even,
      Aux.lookup_LS_odd, Aux.lookup_BN_even, Aux.lookup_BN_odd, Aux.lookup_BS_even, Aux.lookup_BS_odd]
  induction s generalizing t with
  | LN => trivial
  | LS a => exact (cen t).symm.trans (h 0 a (Aux.lookup_LS_zero _))
  | BN l r il ir =>
    exact ⟨il _ (fun k v he => (child t k).1.trans (h _ v ((Aux.lookup_BN_even ..).trans he))),
      ir _ (fun k v he => (child t k).2.trans (h _ v ((Aux.lookup_BN_odd ..).trans he)))⟩
  | BS l a r il ir =>
    exact ⟨(cen t).symm.trans (h 0 a (Aux.lookup_BS_zero ..)),
      il _ (fun k v he => (child t k).1.trans (h _ v ((Aux.lookup_BS_even ..).trans he))),
      ir _ (fun k v he => (child t k).2.trans (h _ v ((Aux.lookup_BS_odd ..).trans he)))⟩

/-- The key/value pairs of a tree. -/
def kv {α : Type} : spt α → List (Nat × α)
  | .LN => []
  | .LS a => [(0,a)]
  | .BN l r => (kv l).map (fun p => (2*p.1+2, p.2)) ++ (kv r).map (fun p => (2*p.1+1, p.2))
  | .BS l a r => (0,a) :: ((kv l).map (fun p => (2*p.1+2, p.2)) ++ (kv r).map (fun p => (2*p.1+1, p.2)))

theorem mem_kv {α : Type} (t : spt α) (k : Nat) (v : α) : (k,v) ∈ kv t ↔ sptree.lookup k t = some v := by
  induction t generalizing k with
  | LN => simp [kv, Aux.lookup_LN]
  | LS a =>
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩ <;>
      simp [kv, Aux.lookup_LS_zero, Aux.lookup_LS_odd, Aux.lookup_LS_even, eq_comm]
  | BN l r il ir =>
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · simp [kv, Aux.lookup_BN_zero]
    · rw [Aux.lookup_BN_odd, ← ir]
      simp only [kv, List.mem_append, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨a,b⟩, h, h1, h2⟩ | ⟨⟨a,b⟩, h, h1, h2⟩)
        · simp only at h1; omega
        · simp only at h1 h2; subst h2; rwa [show m = a by omega]
      · intro h; exact Or.inr ⟨(m,v), h, rfl, rfl⟩
    · rw [Aux.lookup_BN_even, ← il]
      simp only [kv, List.mem_append, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨a,b⟩, h, h1, h2⟩ | ⟨⟨a,b⟩, h, h1, h2⟩)
        · simp only at h1 h2; subst h2; rwa [show m = a by omega]
        · simp only at h1; omega
      · intro h; exact Or.inl ⟨(m,v), h, rfl, rfl⟩
  | BS l x r il ir =>
    rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · simp [kv, Aux.lookup_BS_zero, eq_comm]
    · rw [Aux.lookup_BS_odd, ← ir]
      simp only [kv, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨h1, _⟩ | ⟨⟨a,b⟩, h, h1, h2⟩ | ⟨⟨a,b⟩, h, h1, h2⟩)
        · omega
        · simp only at h1; omega
        · simp only at h1 h2; subst h2; rwa [show m = a by omega]
      · intro h; exact Or.inr (Or.inr ⟨(m,v), h, rfl, rfl⟩)
    · rw [Aux.lookup_BS_even, ← il]
      simp only [kv, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro (⟨h1, _⟩ | ⟨⟨a,b⟩, h, h1, h2⟩ | ⟨⟨a,b⟩, h, h1, h2⟩)
        · omega
        · simp only at h1 h2; subst h2; rwa [show m = a by omega]
        · simp only at h1; omega
      · intro h; exact Or.inr (Or.inl ⟨(m,v), h, rfl, rfl⟩)

theorem kv_nodup {α : Type} (t : spt α) : ((kv t).map Prod.fst).Nodup := by
  have inj1 : ∀ (l : List Nat), l.Nodup → (l.map (fun k => 2*k+1)).Nodup := by
    intro l h
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 h).imp (fun hab he => hab (by omega))
  have inj2 : ∀ (l : List Nat), l.Nodup → (l.map (fun k => 2*k+2)).Nodup := by
    intro l h
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 h).imp (fun hab he => hab (by omega))
  have e1 : ∀ l : List (Nat × α), (l.map (fun p => (2*p.1+1, p.2))).map Prod.fst
      = (l.map Prod.fst).map (fun k => 2*k+1) := by intro l; simp [Function.comp_def]
  have e2 : ∀ l : List (Nat × α), (l.map (fun p => (2*p.1+2, p.2))).map Prod.fst
      = (l.map Prod.fst).map (fun k => 2*k+2) := by intro l; simp [Function.comp_def]
  induction t with
  | LN => simp [kv]
  | LS => simp [kv]
  | BN l r il ir =>
    simp only [kv, List.map_append, e1, e2]
    rw [List.nodup_append]
    refine ⟨inj2 _ il, inj1 _ ir, ?_⟩
    intro a ha b hb he
    obtain ⟨x, _, hx⟩ := List.mem_map.1 ha
    obtain ⟨y, _, hy⟩ := List.mem_map.1 hb
    omega
  | BS l x r il ir =>
    simp only [kv, List.map_cons, List.map_append, e1, e2]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, inj2 _ il, inj1 _ ir, ?_⟩
    · rw [List.mem_append]
      rintro (h | h)
      · obtain ⟨x, _, hx⟩ := List.mem_map.1 h; omega
      · obtain ⟨x, _, hx⟩ := List.mem_map.1 h; omega
    · intro a ha b hb he
      obtain ⟨x, _, hx⟩ := List.mem_map.1 ha
      obtain ⟨y, _, hy⟩ := List.mem_map.1 hb
      omega

theorem foldi_kv {α : Type} (t : spt α) : ∀ (i : Nat) (acc : List (Nat × α)),
    (sptree.foldi (fun k v a => (k, v) :: a) i acc t).Perm
      ((kv t).map (fun p => (i + sptree.lrnext i * p.1, p.2)) ++ acc) := by
  induction t with
  | LN => intro i acc; simp [sptree.foldi, kv]
  | LS => intro i acc; simp [sptree.foldi, kv]
  | BN l r il ir =>
    intro i acc
    simp only [sptree.foldi, kv, List.map_append, List.map_map]
    refine (ir _ _).trans ?_
    refine ((il _ _).append_left _).trans ?_
    rw [(Aux.lrnext_add i).1, (Aux.lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ((fun p : Nat × α => (i + L * p.1, p.2)) ∘ fun p : Nat × α => (2 * p.1 + 2, p.2))
        = fun p : Nat × α => (i + 2 * L + 2 * L * p.1, p.2) := by
      funext p
      simp only [Function.comp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
      congr 1; omega
    have e2 : ((fun p : Nat × α => (i + L * p.1, p.2)) ∘ fun p : Nat × α => (2 * p.1 + 1, p.2))
        = fun p : Nat × α => (i + L + 2 * L * p.1, p.2) := by
      funext p
      simp only [Function.comp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
      congr 1; omega
    rw [e1, e2, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | BS l x r il ir =>
    intro i acc
    simp only [sptree.foldi, kv, List.map_cons, List.map_append, List.map_map]
    refine (ir _ _).trans ?_
    refine (((il _ _).cons _).append_left _).trans ?_
    rw [(Aux.lrnext_add i).1, (Aux.lrnext_add i).2]
    generalize sptree.lrnext i = L
    have e1 : ((fun p : Nat × α => (i + L * p.1, p.2)) ∘ fun p : Nat × α => (2 * p.1 + 2, p.2))
        = fun p : Nat × α => (i + 2 * L + 2 * L * p.1, p.2) := by
      funext p
      simp only [Function.comp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
      congr 1; omega
    have e2 : ((fun p : Nat × α => (i + L * p.1, p.2)) ∘ fun p : Nat × α => (2 * p.1 + 1, p.2))
        = fun p : Nat × α => (i + L + 2 * L * p.1, p.2) := by
      funext p
      simp only [Function.comp, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm L 2]
      congr 1; omega
    rw [e1, e2, Nat.mul_zero, Nat.add_zero, List.cons_append]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem toAList_kv {α : Type} (t : spt α) : (sptree.toAList t).Perm (kv t) := by
  have h := foldi_kv t 0 []
  have e : (fun p : Nat × α => (0 + sptree.lrnext 0 * p.1, p.2)) = id := by
    funext p; simp [Aux.lrnext_zero]
  rw [e] at h
  simpa using h

theorem toAList_nodup {α : Type} (t : spt α) : ((sptree.toAList t).map Prod.fst).Nodup :=
  ((toAList_kv t).map Prod.fst).nodup_iff.2 (kv_nodup t)

theorem mem_toAList {α : Type} (t : spt α) (k : Nat) (v : α) :
    (k,v) ∈ sptree.toAList t ↔ sptree.lookup k t = some v :=
  (toAList_kv t).mem_iff.trans (mem_kv t k v)

theorem alookup_toAList {α : Type} (t : spt α) (k : Nat) :
    ALOOKUP (sptree.toAList t) k = sptree.lookup k t := by
  apply Option.ext
  intro v
  rw [alookup_mem (toAList_nodup t), mem_toAList]

theorem domain_fromAList {α : Type} (l : List (Nat × α)) (k : Nat) :
    sptree.domain (sptree.fromAList l) k ↔ k ∈ l.map Prod.fst := by
  rw [Aux.domain_iff, Aux.lookup_fromAList]
  constructor
  · rintro ⟨v, hv⟩; exact List.mem_map.2 ⟨_, Aux.ALOOKUP_some_mem _ _ _ hv, rfl⟩
  · intro h
    cases hl : ALOOKUP l k with
    | none => exact absurd h ((Aux.ALOOKUP_none_iff _ _).1 hl)
    | some v => exact ⟨v, rfl⟩

theorem domain_union {α : Type} (a b : spt α) (k : Nat) :
    sptree.domain (sptree.union a b) k ↔ sptree.domain a k ∨ sptree.domain b k := by
  rw [Aux.domain_iff, Aux.domain_iff, Aux.domain_iff, Aux.lookup_union]
  cases sptree.lookup k a <;> simp

theorem mem_keys {α : Type} (t : spt α) (k : Nat) :
    k ∈ (sptree.toAList t).map Prod.fst ↔ sptree.domain t k := misc.toAList_domain t k

/-! ### env_to_list -/

theorem e2l_perm {α : Type} (env : num_map (word_loc α)) (p : Nat → Nat → Nat) :
    (env_to_list env p).1.Perm (sptree.toAList env) :=
  (list_rearrange_perm _ _).trans (Aux.sort_perm _ _)

theorem e2l_nodup {α : Type} (env : num_map (word_loc α)) (p : Nat → Nat → Nat) :
    ((env_to_list env p).1.map Prod.fst).Nodup :=
  ((e2l_perm env p).map Prod.fst).nodup_iff.2 (toAList_nodup env)

theorem e2l_lookup {α : Type} (env : num_map (word_loc α)) (p : Nat → Nat → Nat) (k : Nat) :
    ALOOKUP (env_to_list env p).1 k = sptree.lookup k env :=
  (alookup_perm (e2l_perm env p) (e2l_nodup env p) k).trans (alookup_toAList env k)

theorem mem_keys_e2l {α : Type} (env : num_map (word_loc α)) (p : Nat → Nat → Nat) (k : Nat) :
    k ∈ (env_to_list env p).1.map Prod.fst ↔ sptree.domain env k :=
  ((e2l_perm env p).map Prod.fst).mem_iff.trans (mem_keys env k)

/-! ### LIST_REL -/

section LR
variable {α β : Type} {R : α → β → Prop}

theorem lr_append : ∀ {s : List α} {t : List β} {x : List α} {y : List β},
    LIST_REL R s t → LIST_REL R x y → LIST_REL R (s ++ x) (t ++ y)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, lr_append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem lr_reverse : ∀ {s : List α} {t : List β}, LIST_REL R s t → LIST_REL R s.reverse t.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    rw [List.reverse_cons, List.reverse_cons]
    exact lr_append (lr_reverse h.2) ⟨h.1, trivial⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lr_take : ∀ (n : Nat) {s : List α} {t : List β}, LIST_REL R s t → LIST_REL R (s.take n) (t.take n)
  | 0, _, _, _ => by simp [LIST_REL]
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, h => ⟨h.1, lr_take n h.2⟩
  | _ + 1, [], _ :: _, h => h.elim
  | _ + 1, _ :: _, [], h => h.elim

theorem lr_lastn (n : Nat) {s : List α} {t : List β} (h : LIST_REL R s t) :
    LIST_REL R (LASTN n s) (LASTN n t) := lr_reverse (lr_take n (lr_reverse h))

theorem lr_length : ∀ {s : List α} {t : List β}, LIST_REL R s t → s.length = t.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (lr_length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lr_cons_left {a : α} {s : List α} {t : List β} (h : LIST_REL R (a :: s) t) :
    ∃ b t', t = b :: t' ∧ R a b ∧ LIST_REL R s t' := by
  cases t with
  | nil => exact h.elim
  | cons b t' => exact ⟨b, t', rfl, h.1, h.2⟩

theorem lr_refl {R : α → α → Prop} (h : ∀ a, R a a) : ∀ s : List α, LIST_REL R s s
  | [] => trivial
  | a :: s => ⟨h a, lr_refl h s⟩

theorem lr_symm {R : α → α → Prop} (h : ∀ a b, R a b → R b a) :
    ∀ {s t : List α}, LIST_REL R s t → LIST_REL R t s
  | [], [], _ => trivial
  | _ :: _, _ :: _, hr => ⟨h _ _ hr.1, lr_symm h hr.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lr_trans {R : α → α → Prop} (h : ∀ a b c, R a b → R b c → R a c) :
    ∀ {s t u : List α}, LIST_REL R s t → LIST_REL R t u → LIST_REL R s u
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨h _ _ _ h1.1 h2.1, lr_trans h h1.2 h2.2⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

end LR

theorem lastn_suffix {α : Type} (n : Nat) (s : List α) : ∃ pre, s = pre ++ LASTN n s := by
  refine ⟨(s.reverse.drop n).reverse, ?_⟩
  unfold LASTN
  rw [← List.reverse_append, List.take_append_drop, List.reverse_reverse]

end Aux.M12PartC
