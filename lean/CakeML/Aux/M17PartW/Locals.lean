import CakeML.Aux.M17PartW.Branch
open Classical
noncomputable section
namespace Aux.M17PartW
open HOL bvi_to_data
open semanticPrimitives (Rerr Rval Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open bviSem (Ret Exn)
open sptree (lookup)
variable {α β : Type}

variable {m : Model} {s s' : B α β} {t u w : D α β} {n i j : Nat}
  {env vs : List W} {live corr ks js : Names} {r : BR} {tail : Prop}
  {p q : dataLang.prog} {d : DR} {x y z : bvi.exp} {xs : List bvi.exp}
open sptree (fromAList list_to_num_set mk_wf inter)
theorem lookup_wf (l : Loc) (k : Nat) : lookup k (mk_wf l) = lookup k l := by
  induction l generalizing k with
  | LN | LS => rfl
  | BN a b ih jh =>
    rw [mk_wf, Aux.lookup_mk_BN]
    rcases Aux.key_cases k with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
      simp [Aux.lookup_BN_zero, Aux.lookup_BN_even, Aux.lookup_BN_odd, ih,jh]
  | BS a x b ih jh =>
    rw [mk_wf, Aux.lookup_mk_BS]
    rcases Aux.key_cases k with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
      simp [Aux.lookup_BS_zero, Aux.lookup_BS_even, Aux.lookup_BS_odd, ih,jh]

theorem lookup_list (ks : Names) (k : Nat) :
    lookup k (list_to_num_set ks) = if k ∈ ks then some () else none := by
  induction ks with
  | nil => simp [list_to_num_set, Aux.lookup_LN]
  | cons i is ih =>
    rw [list_to_num_set,Aux.lookup_insert,ih]
    split <;> simp [*]

theorem cut {l : Loc} (h : Bound l n) (a : Has l ks) :
    ∃ l', dataSem.cut_env (list_to_num_set ks) l = some l' ∧ Bound l' n ∧ Keep l l' ks := by
  have sub : SUBSET (sptree.domain (list_to_num_set ks)) (sptree.domain l) := by
    intro k hk
    rw [Aux.domain_iff] at hk ⊢
    simp [lookup_list] at hk
    exact Option.ne_none_iff_exists'.mp (a k hk)
  rw [dataSem.cut_env,if_pos sub]
  refine ⟨_,rfl,?_,?_⟩
  · intro k hk
    rw [lookup_wf,Aux.lookup_inter,lookup_list,h k hk]
    split <;> rfl
  · intro k hk
    rw [lookup_wf,Aux.lookup_inter,lookup_list,if_pos hk]

theorem corr_lookup {l : Loc} {zs : List V} (len : ks.length = zs.length)
    (h : ∀ k x, (k,x) ∈ ks.zip zs → lookup k l = some x) :
    Corr m l ks (zs.map m.val) := by
  induction ks generalizing zs with
  | nil => cases zs <;> simp at len; exact .nil
  | cons k ks ih =>
    cases zs with
    | nil => simp at len
    | cons x xs =>
      exact corr_cons.mpr ⟨by rw [h k x (by simp)]; rfl,
        ih (by simpa using len) (fun i y hy => h i y (by simp [hy]))⟩

theorem entry (zs : List V) :
    Bound (sptree.fromList zs) zs.length ∧
    Corr m (sptree.fromList zs) (COUNT_LIST zs.length) (zs.map m.val) := by
  rw [Aux.COUNT_LIST_eq]
  constructor
  · intro k hk
    rw [Aux.lookup_fromList,List.getElem?_eq_none hk]
  · apply corr_lookup (by simp)
    intro k x h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    rw [List.getElem_zip] at e
    have h₃ := (Prod.mk.inj e).1
    have h₄ := (Prod.mk.inj e).2
    simp only [List.length_zip,List.length_range] at hi
    have h₂ : i < zs.length := by omega
    rw [List.getElem_range] at h₃
    subst k
    rw [Aux.lookup_fromList,List.getElem?_eq_getElem h₂,h₄]

theorem zip_read {zs : List V} (dist : ks.Nodup) (len : ks.length = zs.length)
    (i : Nat) (x : V) (h : (i,x) ∈ ks.zip zs) : ALOOKUP (ks.zip zs) i = some x := by
  induction ks generalizing zs with
  | nil => simp at h
  | cons k ks ih =>
    cases zs with
    | nil => simp at h
    | cons y ys =>
      rw [List.nodup_cons] at dist
      rw [List.zip_cons_cons,List.mem_cons] at h
      rw [List.zip_cons_cons,Aux.ALOOKUP_cons]
      rcases h with he|he
      · cases he; simp
      · rw [if_neg (show k ≠ i from fun e => dist.1 (e.symm ▸ List.of_mem_zip he).1)]
        exact ih dist.2 (by simpa using len) he

theorem writeMany {zs : List V} (fr : Frame t u ks n) (ha : Has t.locals ks)
    (dist : ALL_DISTINCT js) (len : zs.length = js.length)
    (le : n ≤ i) (rng : ∀ k ∈ js, n ≤ k ∧ k < i) :
    Frame t (dataSem.set_vars js zs u) ks i ∧ Corr m (dataSem.set_vars js zs u).locals js (zs.map m.val) := by
  have outside (k : Nat) (hk : k ∉ js) :
      lookup k (dataSem.set_vars js zs u).locals = lookup k u.locals := by
    simp only [dataSem.set_vars, Aux.ZIP_eq,Aux.lookup_union,Aux.lookup_fromAList]
    have hn : ALOOKUP (js.zip zs) k = none := by
      rw [Aux.ALOOKUP_none_iff]
      intro e
      obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp e
      exact hk (List.of_mem_zip h).1
    rw [hn]
  constructor
  · refine ⟨fr.same,?_,?_⟩
    · intro k hk
      rw [outside k (fun e => Nat.not_le_of_lt (fr.bound.lt (fr.has ha k hk)) (rng k e).1)]
      exact fr.keep k hk
    · intro k hk
      rw [outside k (fun e => Nat.not_le_of_lt (rng k e).2 hk)]
      exact fr.bound k (by omega)
  · apply corr_lookup len.symm
    intro k x h
    simp only [dataSem.set_vars, Aux.ZIP_eq, Aux.lookup_union, Aux.lookup_fromAList,
      zip_read ((Aux.ALL_DISTINCT_iff _).mp dist) len.symm k x h]

theorem slots (n k : Nat) :
    let js := GENLIST (fun i => n+i) k
    ALL_DISTINCT js ∧ js.length = k ∧ ∀ i ∈ js, n ≤ i ∧ i < n+k := by
  simp only [Aux.GENLIST_eq,Aux.ALL_DISTINCT_iff,List.length_map,List.length_range]
  refine ⟨?_,trivial,?_⟩
  · simp only [List.Nodup,List.pairwise_map, ne_eq,Nat.add_left_cancel_iff]
    exact List.nodup_range
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp hj
  omega

end Aux.M17PartW
