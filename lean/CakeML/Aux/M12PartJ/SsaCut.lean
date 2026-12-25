import CakeML.Aux.M12PartJ.SsaSimple
import CakeML.Aux.M12PartA.Permutation

/-! Moves around cut-sets, and what a stack frame gives back under the renaming. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3

/-- `t` holds the values of `s` under the names given by `f`. -/
def under {β : Type} (f : Nat → Nat) (s t : HOL.num_map β) : Prop :=
  ∀ x v, sptree.lookup x s = some v → sptree.lookup (f x) t = some v

/-- The keys of a cut-set pair, as a list. -/
def cutls (names : wordLang.cutsets) : List Nat := (sptree.toAList (sptree.union names.1 names.2)).map Prod.fst

theorem mem_cutls (names : wordLang.cutsets) (x : Nat) :
    x ∈ cutls names ↔ sptree.domain names.1 x ∨ sptree.domain names.2 x := by
  have h := congrFun (Aux.M12PartA.keys_domain (sptree.union names.1 names.2)) x
  have h' : x ∈ cutls names ↔ sptree.domain (sptree.union names.1 names.2) x := by rw [← h]; rfl
  rw [h',Aux.domain_iff,Aux.domain_iff,Aux.domain_iff,Aux.lookup_union]
  cases sptree.lookup x names.1 <;> simp

theorem cutls_nodup (names : wordLang.cutsets) : (cutls names).Nodup := Aux.M12PartA.keys_nodup _

/-- Copying the variables `ls` to fresh names. -/
theorem rename_run {α C F : Type} (K : Facts α C F) (s : state α C F) {src l : HOL.num_map (word_loc α)}
    {ssa : HOL.num_map Nat} {na : Nat} (hl : slr na ssa src l) (hm : smo na ssa) (ha : na % 4 = 1 ∨ na % 4 = 3)
    (ls : List Nat) (hs : ∀ x ∈ ls, ∃ y, sptree.lookup x ssa = some y) (hd : ls.Nodup) :
    ∃ l1, evaluate ((list_next_var_rename_move ssa na ls).1,{s with locals := l}) = (none,{s with locals := l1}) ∧
      slr (list_next_var_rename_move ssa na ls).2.2 (list_next_var_rename_move ssa na ls).2.1 src l1 ∧
      (∀ w, w % 2 = 0 → sptree.lookup w l1 = sptree.lookup w l) ∧
      under (option_lookup ssa) src l1 := by
  have hd' := (Aux.ALL_DISTINCT_iff ls).mpr hd
  obtain ⟨h1,h2,h3,h4,h5⟩ := K.move src ssa na ls {s with locals := l} hl
    (fun x hx => (Aux.domain_iff _ _).mpr (hs x hx)) hd' hm
  have hp : (evaluate ((list_next_var_rename_move ssa na ls).1,{s with locals := l})).2.permute = s.permute := by
    unfold list_next_var_rename_move
    dsimp only
    rw [evaluate]
    split
    next => split <;> rfl
    next => rfl
  refine ⟨_,Prod.ext h1 ?_,h2,h4 (by unfold is_phy_var; omega),?_⟩
  · have hw := wrel_eq h3
    rw [hp] at hw
    exact hw
  · intro x v hv
    have hh := h5 x v hv
    obtain ⟨y,hy,_⟩ := ((slr_iff _ _ _ _).mp hl).2 x v hv
    simp only [hy,Option.bind_some] at hh
    simpa only [option_lookup,hy,Option.getD_some] using hh

/-- The names after copying. -/
theorem rename_names {α C F : Type} (K : Facts α C F) {ssa : HOL.num_map Nat} {na : Nat} (hm : smo na ssa)
    (ha : na % 4 = 1 ∨ na % 4 = 3) (ls : List Nat) (hd : ls.Nodup) :
    smo (list_next_var_rename_move ssa na ls).2.2 (list_next_var_rename_move ssa na ls).2.1 ∧
      (list_next_var_rename_move ssa na ls).2.2 = na + 4*ls.length ∧
      (∀ x ∈ ls, ∀ y ∈ ls, option_lookup (list_next_var_rename_move ssa na ls).2.1 x =
        option_lookup (list_next_var_rename_move ssa na ls).2.1 y → x = y) := by
  have hd' := (Aux.ALL_DISTINCT_iff ls).mpr hd
  have hi := K.inj ls ssa na hd'
  generalize hr : list_next_var_rename ls ssa na = r at hi
  obtain ⟨ys,ssa',na'⟩ := r
  have e2 : (list_next_var_rename_move ssa na ls).2 = (ssa',na') := by
    unfold list_next_var_rename_move; rw [hr]
  rw [e2]
  exact ⟨(K.list_props _ _ _ _ _ _ hr ⟨by unfold is_alloc_var is_stack_var; omega,hm⟩).2.2.2,
    (K.list1 _ _ _ _ _ _ hr).2.2,hi⟩

theorem lookup_cut_ssa (ssa : HOL.num_map Nat) (names : wordLang.cutsets) (x y : Nat) :
    sptree.lookup x (sptree.inter ssa (sptree.union names.1 names.2)) = some y ↔ sptree.lookup x ssa = some y ∧ x ∈ cutls names := by
  rw [mem_cutls,Aux.lookup_inter,Aux.lookup_union,Aux.domain_iff,Aux.domain_iff]
  cases sptree.lookup x names.1 <;> cases sptree.lookup x names.2 <;> simp

theorem smo_cut {na : Nat} {ssa : HOL.num_map Nat} (hm : smo na ssa) (names : wordLang.cutsets) :
    smo na (sptree.inter ssa (sptree.union names.1 names.2)) :=
  fun x y h => hm x y ((lookup_cut_ssa _ _ _ _).mp h).1

theorem slr_cut {β : Type} {na : Nat} {ssa : HOL.num_map Nat} {s l s2 t2 : HOL.num_map β} (h : slr na ssa s l)
    (names : wordLang.cutsets) (hin : ∀ x ∈ cutls names, ∃ v, sptree.lookup x s = some v)
    (hd : ∀ x, (∃ v, sptree.lookup x s2 = some v) ↔ x ∈ cutls names) (hr : under (option_lookup ssa) s2 t2) :
    slr na (sptree.inter ssa (sptree.union names.1 names.2)) s2 t2 := by
  rw [slr_iff] at h ⊢
  constructor
  · intro x y hy
    obtain ⟨h1,h2⟩ := (lookup_cut_ssa _ _ _ _).mp hy
    obtain ⟨v,hv⟩ := (hd x).mpr h2
    have := hr x v hv
    exact ⟨v,by simpa only [option_lookup,h1,Option.getD_some] using this⟩
  · intro x v hv
    have hc := (hd x).mp ⟨v,hv⟩
    obtain ⟨w,hw⟩ := hin x hc
    obtain ⟨y,hy,_,hb⟩ := h.2 x w hw
    exact ⟨y,(lookup_cut_ssa _ _ _ _).mpr ⟨hy,hc⟩,by simpa only [option_lookup,hy,Option.getD_some] using hr x v hv,hb⟩

theorem cut_envs_dom {β : Type} {names : wordLang.cutsets} {s : HOL.num_map β} {e : HOL.num_map β × HOL.num_map β}
    (h : cut_envs names s = some e) : ∀ x ∈ cutls names, ∃ v, sptree.lookup x s = some v := by
  intro x hx
  rw [mem_cutls] at hx
  unfold cut_envs at h
  split at h
  case h_2 => cases h
  rename_i a b h1 h2
  unfold cut_names at h1 h2
  split at h1
  case isFalse => cases h1
  rename_i s1
  split at h2
  case isFalse => cases h2
  rename_i s2
  exact (Aux.domain_iff _ _).mp (hx.elim (s1 x) (s2 x))

theorem cut_env_dom {β : Type} {names : wordLang.cutsets} {s e : HOL.num_map β}
    (h : cut_env names s = some e) : ∀ x ∈ cutls names, ∃ v, sptree.lookup x s = some v := by
  unfold cut_env at h
  cases hc : cut_envs names s with
  | none => rw [hc] at h; cases h
  | some p => exact cut_envs_dom hc

/-! ### Frames -/

theorem lookup_from_to {β : Type} (t : HOL.num_map β) (x : Nat) :
    sptree.lookup x (sptree.fromAList (sptree.toAList t)) = sptree.lookup x t := by
  rw [Aux.lookup_fromAList]
  cases h : HOL.ALOOKUP (sptree.toAList t) x with
  | some v => exact (Aux.M12PartA.mem_alist_lookup t x v (Aux.ALOOKUP_some_mem _ _ _ h)).symm
  | none =>
    cases h2 : sptree.lookup x t with
    | none => rfl
    | some v =>
      have hm := Aux.M12PartA.lookup_mem_alist t x v h2
      exfalso
      revert h hm
      generalize sptree.toAList t = l
      intro h hm
      induction l with
      | nil => cases hm
      | cons p l ih =>
        obtain ⟨a,b⟩ := p
        simp only [HOL.ALOOKUP] at h
        split at h
        next => cases h
        next hn =>
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm; exact hn rfl
          · exact ih h hm

theorem env_keys {α : Type} (x : HOL.num_map (word_loc α)) (p : Nat → Nat → Nat) (k : Nat) :
    k ∈ (env_to_list x p).1.map Prod.fst ↔ ∃ v, sptree.lookup k x = some v := by
  rw [← Aux.domain_iff,← Aux.M12PartA.keys_domain x]
  exact (((Aux.M12PartA.rearrange_perm (p 0) _).trans
      (Aux.sort_perm key_val_compare (sptree.toAList x))).map Prod.fst).mem_iff

theorem map_keys_eq {β : Type} (f : Nat → Nat) : ∀ (m m' : List (Nat × β)), m'.map Prod.fst = (m.map Prod.fst).map f →
    m.map Prod.snd = m'.map Prod.snd → m' = m.map (fun p => (f p.1,p.2))
  | [],[],_,_ => rfl
  | [],_::_,h,_ => by simp at h
  | _::_,[],h,_ => by simp at h
  | (a,b)::m,(c,d)::m',h,h' => by
    simp only [List.map_cons,List.cons.injEq] at h h' ⊢
    exact ⟨Prod.ext h.1 h'.1.symm,map_keys_eq f m m' h.2 h'.2⟩

theorem alookup_map {β : Type} (f : Nat → Nat) (m : List (Nat × β)) (x : Nat)
    (h : ∀ a ∈ m.map Prod.fst, f a = f x → a = x) :
    HOL.ALOOKUP (m.map (fun p => (f p.1,p.2))) (f x) = HOL.ALOOKUP m x := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.map_cons,HOL.ALOOKUP]
    by_cases ha : a = x
    · rw [if_pos ha,if_pos (congrArg f ha)]
    · rw [if_neg ha,if_neg (fun hh => ha (h a (by simp) hh))]
      exact ih (fun c hc => h c (by simp only [List.map_cons,List.mem_cons]; exact Or.inr hc))

theorem alookup_keys {β : Type} (m : List (Nat × β)) (x : Nat) :
    (∃ v, HOL.ALOOKUP m x = some v) ↔ x ∈ m.map Prod.fst := by
  induction m with
  | nil => simp [HOL.ALOOKUP]
  | cons p m ih =>
    obtain ⟨a,b⟩ := p
    simp only [HOL.ALOOKUP,List.map_cons,List.mem_cons]
    by_cases ha : a = x
    · simp [ha]
    · rw [if_neg ha,ih]
      exact ⟨Or.inr,fun h => h.resolve_left (fun hh => ha hh.symm)⟩

/-- The environment that a frame gives back. -/
abbrev frame_env {β : Type} (m0 m : List (Nat × β)) : HOL.num_map β :=
  sptree.union (sptree.fromAList m) (sptree.fromAList m0)

theorem frame_dom {β : Type} (e : HOL.num_map β) (m : List (Nat × β)) (x : Nat) :
    (∃ v, sptree.lookup x (frame_env (sptree.toAList e) m) = some v) ↔ (∃ v, sptree.lookup x e = some v) ∨ x ∈ m.map Prod.fst := by
  rw [Aux.lookup_union,lookup_from_to,Aux.lookup_fromAList,← alookup_keys]
  cases HOL.ALOOKUP m x <;> simp

theorem frame_rel {β : Type} (f : Nat → Nat) (e1 y1 : HOL.num_map β) (m : List (Nat × β))
    (hi : ∀ a ∈ m.map Prod.fst, ∀ x, (∃ v, sptree.lookup x e1 = some v) ∨ x ∈ m.map Prod.fst → f a = f x → a = x)
    (hr : under f e1 y1) :
    under f (frame_env (sptree.toAList e1) m) (frame_env (sptree.toAList y1) (m.map (fun p => (f p.1,p.2)))) := by
  intro x v hv
  have hd := (frame_dom e1 m x).mp ⟨v,hv⟩
  rw [Aux.lookup_union,lookup_from_to,Aux.lookup_fromAList] at hv ⊢
  rw [alookup_map f m x (fun a ha => hi a ha x hd)]
  cases h : HOL.ALOOKUP m x with
  | some w => rw [h] at hv; exact hv
  | none => rw [h] at hv; exact hr x v hv

/-- Two stacks that agree with given ones on keys, and with each other on values. -/
theorem stack_pair {α : Type} {n : Option Nat} {a a' L L' : List (Nat × word_loc α)} {o : Option (Nat × Nat × Nat)}
    {r u u' : List (stack_frame α)} (h1 : s_key_eq (.StackFrame n a L o :: r) u) (h2 : s_key_eq (.StackFrame n a' L' o :: r) u')
    (h3 : s_val_eq u u') : ∃ m m' r', u = .StackFrame n a m o :: r' ∧ u' = .StackFrame n a' m' o :: r' ∧
      m.map Prod.fst = L.map Prod.fst ∧ m'.map Prod.fst = L'.map Prod.fst ∧ m.map Prod.snd = m'.map Prod.snd := by
  cases u with
  | nil => exact h1.elim
  | cons q u =>
    cases u' with
    | nil => exact h2.elim
    | cons q' u' =>
      obtain ⟨n1,b,m,o1⟩ := q
      obtain ⟨n2,b',m',o2⟩ := q'
      obtain ⟨⟨h4,rfl,rfl,rfl⟩,h5⟩ := h1
      obtain ⟨⟨h6,rfl,rfl,rfl⟩,h7⟩ := h2
      obtain ⟨⟨h8,_,_⟩,h9⟩ := h3
      have hk : s_key_eq u u' := s_key_eq_trans _ _ _ ⟨(s_key_eq_sym _ _).mp h5,h7⟩
      cases s_val_and_key_eq _ _ ⟨h9,hk⟩
      exact ⟨m,m',u,rfl,rfl,h4.symm,h6.symm,h8⟩

/-- Pushing the environments of a cut-set before and after renaming. -/
theorem push_sim {α C F : Type} (K : Facts α C F) (f : Nat → Nat) (names : wordLang.cutsets)
    {src l1 e1 e2 : HOL.num_map (word_loc α)} (hc : cut_envs names src = some (e1,e2))
    (hi : ∀ x ∈ cutls names, ∀ y ∈ cutls names, f x = f y → x = y) (hr : under f src l1) :
    ∃ y1 y2, cut_envs (apply_nummaps_key f names) l1 = some (y1,y2) ∧
      HOL.UNION (sptree.domain e1) (sptree.domain e2) = (fun x => x ∈ cutls names) ∧
      ∀ (b b' : Option (Nat × wordLang.prog × Nat × Nat)),
        (match b with
          | none => b' = none
          | some (_,_,c,d) => match b' with | none => False | some (_,_,c',d') => c' = c ∧ d' = d) →
        ∀ (u : state α C F) (p0 : Nat → Nat → Nat), ∃ perm L L',
          (push_env (e1,e2) b {u with permute := perm}).stack =
            .StackFrame u.locals_size (sptree.toAList e1) L (b.map (fun h => (u.handler,h.2.2.1,h.2.2.2))) :: u.stack ∧
          push_env (y1,y2) b' {u with locals := l1, permute := p0} =
            {push_env (e1,e2) b {u with permute := perm} with
              locals := l1
              stack := .StackFrame u.locals_size (sptree.toAList y1) L' (b.map (fun h => (u.handler,h.2.2.1,h.2.2.2))) :: u.stack} ∧
          L.map Prod.snd = L'.map Prod.snd ∧
          ∀ m m', m.map Prod.fst = L.map Prod.fst → m'.map Prod.fst = L'.map Prod.fst → m.map Prod.snd = m'.map Prod.snd →
            under f (frame_env (sptree.toAList e1) m) (frame_env (sptree.toAList y1) m') ∧
            (∀ x, (∃ v, sptree.lookup x (frame_env (sptree.toAList e1) m) = some v) ↔ x ∈ cutls names) ∧
            sptree.domain (frame_env (sptree.toAList y1) m') = HOL.UNION (sptree.domain y1) (sptree.domain y2) := by
  obtain ⟨n1,n2⟩ := names
  have hin1 : ∀ x, sptree.domain n1 x → x ∈ cutls (n1,n2) := fun x h => (mem_cutls _ _).mpr (Or.inl h)
  have hin2 : ∀ x, sptree.domain n2 x → x ∈ cutls (n1,n2) := fun x h => (mem_cutls _ _).mpr (Or.inr h)
  obtain ⟨y1,y2,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := K.cutenvs n1 n2 src l1 e1 e2 f
    ⟨⟨fun _ _ => trivial,fun x y hx hy => hi x (hin1 x hx) y (hin1 y hy)⟩,
      ⟨fun _ _ => trivial,fun x y hx hy => hi x (hin2 x hx) y (hin2 y hy)⟩,hc,
      fun x v _ hv => hr x v hv,fun x v _ hv => hr x v hv⟩
  have d1 : ∀ x, (∃ v, sptree.lookup x e1 = some v) ↔ sptree.domain n1 x := fun x => by rw [← Aux.domain_iff,h8]
  have d2 : ∀ x, (∃ v, sptree.lookup x e2 = some v) ↔ sptree.domain n2 x := fun x => by rw [← Aux.domain_iff,h9]
  refine ⟨y1,y2,h1,?_,?_⟩
  · funext x
    apply propext
    rw [h8,h9,mem_cutls]
    exact Iff.rfl
  intro b b' hb u p0
  obtain ⟨perm,⟨hp1,hp2,_⟩,_⟩ := K.push u {u with locals := l1, permute := p0} e2 y2 e1 y1 f b b' (fun n => p0 (n+1))
    ⟨rfl,rfl,rfl,by rw [h3,h9],h7,by rw [h2,h8],h6,by rw [h9]; exact h5,hb⟩
  dsimp only at hp1 hp2
  have hbm : b'.map (fun h => (u.handler,h.2.2.1,h.2.2.2)) = b.map (fun h => (u.handler,h.2.2.1,h.2.2.2)) := by
    cases b with
    | none => simp only at hb; rw [hb]
    | some q =>
      obtain ⟨_,_,c,d⟩ := q
      cases b' with
      | none => exact hb.elim
      | some q' => obtain ⟨_,_,c',d'⟩ := q'; simp only at hb; simp only [Option.map_some,hb.1,hb.2]
  refine ⟨perm,(env_to_list e2 perm).1,(env_to_list y2 p0).1,rfl,?_,?_,?_⟩
  · have hh : (match b' with | none => u.handler | some _ => u.stack.length) =
        (match b with | none => u.handler | some _ => u.stack.length) := by
      cases b with
      | none => simp only at hb; rw [hb]
      | some q => cases b' with
        | none => exact hb.elim
        | some q' => rfl
    have hsz : ∀ a a' L L' (o : Option (Nat × Nat × Nat)), stack_size (.StackFrame u.locals_size a L o :: u.stack) =
        stack_size (.StackFrame u.locals_size a' L' o :: u.stack) := by
      intro a a' L L' o; cases o <;> rfl
    unfold push_env
    dsimp only
    rw [hbm,hsz (sptree.toAList y1) (sptree.toAList e1) _ (env_to_list e2 perm).1]
    have hpp : (env_to_list y2 p0).2 = (env_to_list e2 perm).2 := by rw [hp1]; rfl
    rw [hpp]
    cases b with
    | none => simp only at hb; rw [hb]
    | some q => cases b' with
      | none => exact hb.elim
      | some q' => rfl
  · rw [← hp2,List.map_map]
    rfl
  · intro m m' k1 k2 k3
    have hm' : m' = m.map (fun p => (f p.1,p.2)) := by
      apply map_keys_eq f m m' _ k3
      rw [k2,← hp2,k1,List.map_map,List.map_map]
      rfl
    have hk : ∀ x, x ∈ m.map Prod.fst ↔ sptree.domain n2 x := fun x => by rw [k1,env_keys,d2]
    have hk' : ∀ x, x ∈ m'.map Prod.fst ↔ sptree.domain y2 x := fun x => by rw [k2,env_keys,Aux.domain_iff]
    refine ⟨?_,?_,?_⟩
    · rw [hm']
      apply frame_rel f e1 y1 m
      · intro a ha x hx he
        refine hi a (hin2 a ((hk a).mp ha)) x ?_ he
        rcases hx with hx | hx
        · exact hin1 x ((d1 x).mp hx)
        · exact hin2 x ((hk x).mp hx)
      · intro x v hv
        exact h4 x v ((d1 x).mp ⟨v,hv⟩) hv
    · intro x
      rw [frame_dom,d1,hk,mem_cutls]
    · funext x
      apply propext
      rw [Aux.domain_iff,frame_dom,hk',← Aux.domain_iff]
      exact Iff.rfl

end Aux.M12PartJ
