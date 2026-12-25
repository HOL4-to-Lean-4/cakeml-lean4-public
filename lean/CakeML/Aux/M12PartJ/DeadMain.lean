import CakeML.Aux.M12PartJ.RemoveDead

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc wordConvs
set_option pp.structureInstances false

set_option pp.maxSteps 400

theorem evaluate_Skip {α C F : Type} (s : state α C F) : evaluate (.Skip,s) = (none,s) := by rw [evaluate]

theorem lin_LN (n : Nat) : sptree.lookup n (HOL.LN : HOL.num_set) = some () ↔ False := by
  simp [Aux.lookup_LN]

theorem lin_insert (n k : Nat) (u : Unit) (L : HOL.num_set) :
    sptree.lookup n (sptree.insert k u L) = some () ↔ n = k ∨ sptree.lookup n L = some () := by
  rw [Aux.lookup_insert]; split <;> simp [*]

theorem lin_delete (n k : Nat) (L : HOL.num_set) :
    sptree.lookup n (sptree.delete k L) = some () ↔ n ≠ k ∧ sptree.lookup n L = some () := by
  rw [Aux.lookup_delete]; split <;> simp [*]

theorem lin_union (n : Nat) (L M : HOL.num_set) :
    sptree.lookup n (sptree.union L M) = some () ↔ sptree.lookup n L = some () ∨ sptree.lookup n M = some () := by
  rw [Aux.lookup_union]; cases sptree.lookup n L <;> simp

theorem lin_nli (n : Nat) (l : List Nat) (L : HOL.num_set) :
    sptree.lookup n (numset_list_insert l L) = some () ↔ n ∈ l ∨ sptree.lookup n L = some () := by
  induction l with
  | nil => simp [numset_list_insert]
  | cons a l ih => simp only [numset_list_insert,lin_insert,ih,List.mem_cons,or_assoc]

theorem lin_li (n : Nat) (l : List Nat) (L : HOL.num_set) :
    sptree.lookup n (sptree.list_insert l L) = some () ↔ n ∈ l ∨ sptree.lookup n L = some () := by
  induction l generalizing L with
  | nil => simp [sptree.list_insert]
  | cons a l ih => simp only [sptree.list_insert,lin_insert,ih,List.mem_cons]; grind

theorem lin_kill (n : Nat) (l : List Nat) (L : HOL.num_set) :
    sptree.lookup n (FOLDR (fun n acc => sptree.delete n acc) L l) = some () ↔ n ∉ l ∧ sptree.lookup n L = some () := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons,lin_delete,List.mem_cons,not_or] at ih ⊢
    rw [ih,and_assoc]

macro "live_mem" : tactic => `(tactic| (simp only [lin_insert,lin_delete,lin_union,lin_nli,lin_li,lin_kill,lin_LN,List.mem_cons,List.not_mem_nil]; try grind))

macro "kill" h:ident he:ident : tactic => `(tactic| (cases $h:ident; exact absurd rfl $he))

theorem agree_set {β : Type} {L M : HOL.num_set} {s t : HOL.num_map β} (h : agree M s t) (k : Nat) (x : β)
    (hl : ∀ n, sptree.lookup n L = some () → n ≠ k → sptree.lookup n M = some ()) :
    agree L (sptree.insert k x s) (sptree.insert k x t) := by
  intro n v hn hv
  rw [Aux.lookup_insert] at hv ⊢
  split
  next hk => rw [if_pos hk] at hv; exact hv
  next hk => rw [if_neg hk] at hv; exact h n v (hl n hn hk) hv

theorem agree_dead {β : Type} {L : HOL.num_set} {s t : HOL.num_map β} (h : agree L s t) (k : Nat) (x : β)
    (hk : sptree.lookup k L = none) : agree L (sptree.insert k x s) t := by
  intro n v hn hv
  rw [Aux.lookup_insert] at hv
  split at hv
  next hh => subst hh; rw [hk] at hn; cases hn
  next hh => exact h n v hn hv

/-! ### Moves -/

theorem lookup_moves {α C F : Type} (ls : List (Nat × Nat)) (s : state α C F) (xs : List (word_loc α))
    (h : get_vars (ls.map Prod.snd) s = some xs) (base : HOL.num_map (word_loc α)) (n : Nat) :
    sptree.lookup n (sptree.alist_insert (ls.map Prod.fst) xs base) =
      match ls.find? (fun p => p.1 = n) with
      | some p => sptree.lookup p.2 s.locals
      | none => sptree.lookup n base := by
  induction ls generalizing xs with
  | nil => simp [sptree.alist_insert]
  | cons p ls ih =>
    cases hp : get_var p.2 s with
    | none => simp [get_vars,hp] at h
    | some v =>
      cases hs : get_vars (ls.map Prod.snd) s with
      | none => simp [get_vars,hp,hs] at h
      | some vs =>
        simp only [List.map_cons,get_vars,hp,hs,Option.some.injEq] at h
        subst h
        simp only [List.map_cons,sptree.alist_insert,Aux.lookup_insert,List.find?_cons]
        by_cases hn : p.1 = n
        · subst hn; simpa using hp.symm
        · simp only [Ne.symm hn,hn,decide_false,if_false]
          exact ih vs hs

theorem get_vars_mem {α C F : Type} (ls : List Nat) (s : state α C F) (xs : List (word_loc α))
    (h : get_vars ls s = some xs) : ∀ n ∈ ls, ∃ v, sptree.lookup n s.locals = some v := by
  induction ls generalizing xs with
  | nil => simp
  | cons a ls ih =>
    cases hp : get_var a s with
    | none => simp [get_vars,hp] at h
    | some v =>
      cases hs : get_vars ls s with
      | none => simp [get_vars,hp,hs] at h
      | some vs =>
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · exact ⟨v,hp⟩
        · exact ih vs hs n hn

theorem get_vars_some {α C F : Type} (ls : List Nat) (s : state α C F)
    (h : ∀ n ∈ ls, ∃ v, sptree.lookup n s.locals = some v) : ∃ xs, get_vars ls s = some xs := by
  induction ls with
  | nil => exact ⟨[],rfl⟩
  | cons a ls ih =>
    obtain ⟨v,hv⟩ := h a (by simp)
    obtain ⟨vs,hvs⟩ := ih (fun n hn => h n (by simp [hn]))
    exact ⟨v :: vs,by simp only [get_vars,get_var,hv,hvs]⟩

theorem sim_move {α C F : Type} (pri : Nat) (ls : List (Nat × Nat)) (f : Nat × Nat → Bool) (live nlive lt)
    (hf : ∀ p, f p = true ↔ sptree.lookup p.1 live = some ()) :
    (ls.filter f = [] → Sim α C F (.Move pri ls) .Skip live nlive lt live nlive) ∧
    Sim α C F (.Move pri ls) (.Move pri (ls.filter f)) live nlive lt
      (numset_list_insert ((ls.filter f).map Prod.snd)
        (FOLDR (fun n acc => sptree.delete n acc) live ((ls.filter f).map Prod.fst))) nlive := by
  have hfind : ∀ n, sptree.lookup n live = some () →
      (ls.filter f).find? (fun p => p.1 = n) = ls.find? (fun p => p.1 = n) := by
    intro n hn
    rw [List.find?_filter]
    congr 1
    funext p
    by_cases hp : p.1 = n
    · have := (hf p).mpr (hp ▸ hn); simp [this]
    · simp [hp]
  constructor
  · intro hnil st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case isFalse => kill h he
    split at h
    case h_2 => kill h he
    rename_i xs hx
    cases h
    refine ⟨t,ts,evaluate_Skip _,?_,hs⟩
    intro n v hn hv
    simp only [set_vars] at hv
    rw [lookup_moves ls st xs hx,← hfind n hn,hnil] at hv
    exact ha n v hn hv
  · intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case isFalse => kill h he
    rename_i hd
    split at h
    case h_2 => kill h he
    rename_i xs hx
    cases h
    have hd' : HOL.ALL_DISTINCT ((ls.filter f).map Prod.fst) := by
      rw [Aux.ALL_DISTINCT_iff] at hd ⊢
      exact hd.sublist (List.filter_sublist.map _)
    have hsub : ∀ n ∈ (ls.filter f).map Prod.snd, ∀ v, sptree.lookup n st.locals = some v → sptree.lookup n t = some v := by
      intro n hn v hv
      exact ha n v (by rw [lin_nli]; exact Or.inl hn) hv
    obtain ⟨ys,hy⟩ := get_vars_some ((ls.filter f).map Prod.snd) {st with locals := t, store := ts} (by
      intro n hn
      obtain ⟨v,hv⟩ := get_vars_mem _ st xs hx n ((List.filter_sublist.map _).subset hn)
      exact ⟨v,hsub n hn v hv⟩)
    refine ⟨sptree.alist_insert ((ls.filter f).map Prod.fst) ys t,ts,?_,?_,hs⟩
    · rw [evaluate]
      simp only [if_pos hd',hy]
      rfl
    · intro n v hn hv
      simp only [set_vars] at hv
      rw [lookup_moves ls st xs hx,← hfind n hn] at hv
      rw [lookup_moves _ _ ys hy]
      cases hq : (ls.filter f).find? (fun p => p.1 = n) with
      | none =>
        rw [hq] at hv
        refine ha n v ?_ hv
        rw [lin_nli,lin_kill]
        refine Or.inr ⟨?_,hn⟩
        intro hm
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
        have := List.find?_eq_none.mp hq p hp
        simp [he] at this
      | some p =>
        rw [hq] at hv
        exact hsub p.2 (List.mem_map.mpr ⟨p,List.mem_of_find?_eq_some hq,rfl⟩) v hv

/-! ### Straight-line programs -/

theorem sim_inst {α C F : Type} (bits : Nat) (hb : bits = HOL.dimindex α) (i : asm.inst) (live nlive lt) :
    (remove_dead_inst bits i live → Sim α C F (.Inst i) .Skip live nlive lt live nlive) ∧
    Sim α C F (.Inst i) (.Inst i) live nlive lt (get_live_inst bits i live) nlive := by
  constructor
  · intro hd st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => kill h he
    rename_i s1 hi
    cases h
    obtain ⟨t',rfl,ht⟩ := inst_dead bits hb i st _ live hi hd
    exact ⟨t,ts,evaluate_Skip _,fun n v hn hv => ha n v hn ((ht n hn).symm.trans hv),hs⟩
  · intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => kill h he
    rename_i s1 hi
    cases h
    obtain ⟨t',h1,h2,h3⟩ := inst_live bits hb i st _ t ts live hi ha
    exact ⟨t',ts,by rw [evaluate,h1],h3,by rw [h2]; exact hs⟩

theorem sim_get {α C F : Type} (n : Nat) (name : stackLang.store_name) (live nlive nl lt)
    (hnl : ∀ m, m ∈ nl → m ∈ nlive ∧ m ≠ name) :
    (sptree.lookup n live = none → Sim α C F (.Get n name) .Skip live nlive lt live nlive) ∧
    Sim α C F (.Get n name) (.Get n name) live nlive lt (sptree.delete n live) nl := by
  constructor
  · intro hd st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => kill h he
    cases h
    exact ⟨t,ts,evaluate_Skip _,agree_dead ha _ _ hd,hs⟩
  · intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => kill h he
    rename_i w hw
    cases h
    refine ⟨sptree.insert n w t,ts,?_,agree_set ha _ _ (fun m hm hne => by live_mem),fun m hm => hs m (fun h => hm (hnl m h).1)⟩
    have hw' : get_store name {st with locals := t, store := ts} = some w :=
      (hs name (fun h => (hnl _ h).2 rfl)).symm.trans hw
    rw [evaluate,hw']
    rfl

theorem sim_heap {α C F : Type} (b : asm.binop) (n src : Nat) (live nlive nl lt)
    (hnl : ∀ m, m ∈ nl → m ∈ nlive ∧ m ≠ stackLang.store_name.CurrHeap) :
    (sptree.lookup n live = none → Sim α C F (.OpCurrHeap b n src) .Skip live nlive lt live nlive) ∧
    Sim α C F (.OpCurrHeap b n src) (.OpCurrHeap b n src) live nlive lt (sptree.insert src () (sptree.delete n live)) nl := by
  constructor
  · intro hd st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => kill h he
    cases h
    exact ⟨t,ts,evaluate_Skip _,agree_dead ha _ _ hd,hs⟩
  · intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case h_2 => kill h he
    rename_i w hw
    cases h
    refine ⟨sptree.insert n w t,ts,?_,agree_set ha _ _ (fun m hm hne => by live_mem),fun m hm => hs m (fun h => hm (hnl m h).1)⟩
    rw [evaluate,op_mono st {st with locals := t, store := ts} _ _ _ _ hw
      (var_mono _ _ _ (fun v => ha src v (by live_mem)))
      (by
        intro v hv
        simp only [word_exp,get_store] at hv ⊢
        exact (hs _ (fun h => (hnl _ h).2 rfl)).symm.trans hv)]
    rfl

theorem sim_loc {α C F : Type} (r l : Nat) (live nlive lt) :
    (sptree.lookup r live = none → Sim α C F (.LocValue r l) .Skip live nlive lt live nlive) ∧
    Sim α C F (.LocValue r l) (.LocValue r l) live nlive lt (sptree.delete r live) nlive := by
  constructor
  · intro hd st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case isFalse => kill h he
    cases h
    exact ⟨t,ts,evaluate_Skip _,agree_dead ha _ _ hd,hs⟩
  · intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case isFalse => kill h he
    rename_i hc
    cases h
    refine ⟨sptree.insert r (.Loc l 0) t,ts,?_,agree_set ha _ _ (fun m hm hne => by live_mem),hs⟩
    rw [evaluate]
    simp only [if_pos hc]
    rfl

theorem sim_set {α C F : Type} (name : stackLang.store_name) (r : Nat) (live nlive lt) :
    (name ∈ nlive → Sim α C F (.Set name (.Var r)) .Skip live nlive lt live nlive) ∧
    Sim α C F (.Set name (.Var r)) (.Set name (.Var r)) live nlive lt (sptree.insert r () live) (name :: nlive) := by
  constructor
  · intro hd st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case isTrue => kill h he
    split at h
    case h_2 => kill h he
    rename_i w hw
    cases h
    refine ⟨t,ts,evaluate_Skip _,ha,?_⟩
    intro m hm
    have hne : m ≠ name := fun hh => hm (hh ▸ hd)
    have h1 : HOL.FLOOKUP (HOL.FUPDATE st.store (name,w)) m = HOL.FLOOKUP st.store m := by
      change (HOL.FUPDATE st.store (name,w)).look m = _
      rw [Aux.look_FUPDATE,if_neg hne]; rfl
    exact h1.trans (hs m hm)
  · intro st t ts res rst ha hs h he
    rw [evaluate] at h
    split at h
    case isTrue => kill h he
    rename_i hc
    split at h
    case h_2 => kill h he
    rename_i w hw
    cases h
    refine ⟨t,HOL.FUPDATE ts (name,w),?_,agree_mono ha (fun m hm => by live_mem),?_⟩
    · rw [evaluate]
      simp only [if_neg hc,var_mono st {st with locals := t, store := ts} r (fun v => ha r v (by live_mem)) w hw]
      rfl
    · intro m hm
      change (HOL.FUPDATE st.store (name,w)).look m = (HOL.FUPDATE ts (name,w)).look m
      rw [Aux.look_FUPDATE,Aux.look_FUPDATE]
      split
      next => rfl
      next hne => exact hs m (fun hh => (List.mem_cons.mp hh).elim hne hm)

theorem sim_tick (α C F : Type) (live nlive lt) : Sim α C F .Tick .Tick live nlive lt live nlive := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  split at h
  next hc =>
    cases h
    refine ⟨HOL.LN,HOL.FEMPTY,?_,by simp [dead_post,flush_state]⟩
    rw [evaluate]
    simp [hc,flush_state]
  next hc =>
    cases h
    refine ⟨t,ts,?_,ha,hs⟩
    rw [evaluate]
    simp only [if_neg hc]
    rfl

theorem sim_consts {α C F : Type} (a b c d ws live nlive lt) :
    Sim α C F (.StoreConsts a b c d ws) (.StoreConsts a b c d ws) live nlive lt
      (sptree.insert c () (sptree.insert d () (sptree.delete a (sptree.delete b live)))) nlive := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i x y hx hy
  split at h
  case isTrue => kill h he
  rename_i hc
  cases h
  refine ⟨sptree.insert c (.Word (x + HOL.bytes_in_word * HOL.n2w ws.length)) (sptree.insert d (.Word y)
    (sptree.delete a (sptree.delete b t))),ts,?_,?_,hs⟩
  · rw [evaluate,agree_get ha (by live_mem) hx,agree_get ha (by live_mem) hy]
    simp only [if_neg hc]
    rfl
  · intro n v hn hv
    have hh := ha n v
    simp only [lin_insert,lin_delete] at hh
    simp only [set_var,unset_var,Aux.lookup_insert,Aux.lookup_delete] at hv ⊢
    grind

theorem sim_dbw {α C F : Type} (a b live nlive lt) :
    Sim α C F (.DataBufferWrite a b) (.DataBufferWrite a b) live nlive lt (sptree.list_insert [a,b] live) nlive := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i x y hx hy
  split at h
  case h_2 => kill h he
  rename_i db hc
  cases h
  refine ⟨t,ts,?_,agree_mono ha (fun m hm => by live_mem),hs⟩
  rw [evaluate,agree_get ha (by live_mem) hx,agree_get ha (by live_mem) hy]
  simp only [hc]

theorem sim_ffi {α C F : Type} (i p1 n1 p2 n2) (names : wordLang.cutsets) (live nlive lt) :
    Sim α C F (.FFI i p1 n1 p2 n2 names) (.FFI i p1 n1 p2 n2 names) live nlive lt
      (sptree.insert p1 () (sptree.insert n1 () (sptree.insert p2 () (sptree.insert n2 () (sptree.union names.1 names.2))))) nlive := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i w1 w2 w3 w4 h1 h2 h3 h4
  split at h
  case h_1 => kill h he
  rename_i env henv
  have henv' := cut_env_agree (agree_mono ha (fun m hm => by simp only [lin_union] at hm; live_mem)) henv
  split at h
  case h_2 => kill h he
  rename_i b1 b2 hb1 hb2
  split at h
  next o hf =>
    cases h
    refine ⟨HOL.LN,HOL.FEMPTY,?_,by simp [dead_post,flush_state]⟩
    rw [evaluate,agree_get ha (by live_mem) h1,agree_get ha (by live_mem) h2,agree_get ha (by live_mem) h3,
      agree_get ha (by live_mem) h4]
    simp only [henv',hb1,hb2,hf]
    simp [flush_state]
  next nf nb hf =>
    cases h
    refine ⟨env,ts,?_,agree_refl _ _,hs⟩
    rw [evaluate,agree_get ha (by live_mem) h1,agree_get ha (by live_mem) h2,agree_get ha (by live_mem) h3,
      agree_get ha (by live_mem) h4]
    simp only [henv',hb1,hb2,hf]

theorem sim_install {α C F : Type} (r1 r2 r3 r4 r5) (names : wordLang.cutsets) (live nlive lt) :
    Sim α C F (.Install r1 r2 r3 r4 r5 names) (.Install r1 r2 r3 r4 r5 names) live nlive lt
      (sptree.list_insert [r1,r2,r3,r4,r5] (sptree.union names.1 names.2)) nlive := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  split at h
  case h_1 => kill h he
  rename_i env henv
  have henv' := cut_env_agree (agree_mono ha (fun m hm => by simp only [lin_union] at hm; live_mem)) henv
  split at h
  case h_1 => kill h he
  rename_i bytes cb hcb
  have hcb' : code_buffer_install (get_var r1 {st with locals := t, store := ts})
      (get_var r2 {st with locals := t, store := ts}) (get_var r3 {st with locals := t, store := ts})
      (mem_load_byte_aux st.memory st.mdomain st.be) st.code_buffer = some (bytes,cb) := by
    rw [← hcb]
    unfold code_buffer_install at hcb
    split at hcb
    case h_2 => cases hcb
    rename_i a b c h1 h2 h3
    rw [agree_get ha (by live_mem) h1,agree_get ha (by live_mem) h2,agree_get ha (by live_mem) h3,h1,h2,h3]
  split at h
  case h_2 => kill h he
  rename_i a b h4 h5
  generalize hco : st.compile_oracle 0 = co at h
  obtain ⟨cfg,progs⟩ := co
  dsimp only at h
  cases hdb : buffer_flush (γ := α) st.data_buffer a b with
  | none => simp only [hdb] at h; kill h he
  | some q =>
  obtain ⟨data,db⟩ := q
  simp only [hdb] at h
  cases hx : st.compile cfg progs with
  | none => simp only [hx] at h; kill h he
  | some q =>
  obtain ⟨bytes',data',cfg'⟩ := q
  cases progs with
  | nil => simp only [hx] at h; kill h he
  | cons q progs =>
  obtain ⟨k,p⟩ := q
  simp only [hx] at h
  split at h
  case isFalse => kill h he
  rename_i hc
  cases h
  refine ⟨sptree.insert r1 (.Loc k 0) env,ts,?_,agree_refl _ _,hs⟩
  rw [evaluate]
  simp only [henv',hcb',agree_get ha (show sptree.lookup r4 _ = some () by live_mem) h4,
    agree_get ha (show sptree.lookup r5 _ = some () by live_mem) h5,hco,hdb,hx]
  rw [if_pos hc]

theorem sim_share {α C F : Type} (op : asm.memop) (v : Nat) (e : wordLang.exp) (live nlive lt) (L : HOL.num_set)
    (hL : ∀ n, sptree.lookup n live = some () → n ≠ v → sptree.lookup n L = some ())
    (hst : (op = .Store ∨ op = .Store8 ∨ op = .Store16 ∨ op = .Store32) →
      sptree.lookup v L = some ())
    (hexp : ∀ (st : state α C F) t ts w, agree L st.locals t → word_exp st e = some w →
      word_exp {st with locals := t, store := ts} e = some w) :
    Sim α C F (.ShareInst op v e) (.ShareInst op v e) live nlive lt L nlive := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i a hw
  have key : ∀ (o : Option (ffi.ffi_result F)), sh_mem_set_var o v st = (res,rst) → ∃ t' ts',
      sh_mem_set_var o v {st with locals := t, store := ts} = (res,{rst with locals := t', store := ts'}) ∧
        dead_post live nlive lt res rst t' ts' := by
    intro o ho
    cases o with
    | none => kill ho he
    | some o =>
      cases o with
      | FFI_final o =>
        cases ho
        exact ⟨HOL.LN,HOL.FEMPTY,by simp [sh_mem_set_var,flush_state],by simp [dead_post,flush_state]⟩
      | FFI_return nf b =>
        cases ho
        exact ⟨_,ts,rfl,agree_set ha _ _ hL,hs⟩
  have key2 : ∀ (c : Prop) (d : ffi.ffi_result F),
      sptree.lookup v L = some () →
      (if c then
        match d with
        | ffi.ffi_result.FFI_final outcome => (some (result.FinalFFI outcome), flush_state True st)
        | ffi.ffi_result.FFI_return new_ffi _ => (none, {st with ffi := new_ffi})
      else (some .Error, st)) = (res,rst) → ∃ t' ts',
      (if c then
        match d with
        | ffi.ffi_result.FFI_final outcome => (some (result.FinalFFI outcome), flush_state True {st with locals := t, store := ts})
        | ffi.ffi_result.FFI_return new_ffi _ => (none, {{st with locals := t, store := ts} with ffi := new_ffi})
      else (some .Error, {st with locals := t, store := ts})) = (res,{rst with locals := t', store := ts'}) ∧
        dead_post live nlive lt res rst t' ts' := by
    intro c d hv ho
    split at ho
    case isFalse => kill ho he
    rename_i hc
    rw [if_pos hc]
    cases d with
    | FFI_final o =>
      cases ho
      exact ⟨HOL.LN,HOL.FEMPTY,by simp [flush_state],by simp [dead_post,flush_state]⟩
    | FFI_return nf b =>
      cases ho
      exact ⟨t,ts,rfl,agree_mono ha (fun n hn => by by_cases hh : n = v; exact hh ▸ hv; exact hL n hn hh),hs⟩
  rw [evaluate,hexp st t ts _ ha hw]
  dsimp only
  cases op <;> simp only [share_inst] at h ⊢
  case Load => exact key _ h
  case Load8 => exact key _ h
  case Load16 => exact key _ h
  case Load32 => exact key _ h
  all_goals
    split at h
    case h_2 => kill h he
    rename_i w hv
    have hvL := hst (by simp)
    rw [agree_get ha hvL hv]
    exact key2 _ _ hvL h

/-! ### Programs that need the whole store -/

theorem sim_same {α C F : Type} {p : wordLang.prog} {L : HOL.num_set} (live nlive lt)
    (h : ∀ (st : state α C F) t res rst, agree L st.locals t → evaluate (p,st) = (res,rst) → res ≠ some .Error →
      evaluate (p,{st with locals := t}) = (res,rst)) : Sim α C F p p live nlive lt L [] := by
  intro st t ts res rst ha hs h1 he
  have hh := srel_nil hs
  subst hh
  exact ⟨rst.locals,rst.store,h st t res rst ha h1 he,post_refl _ _ _ _ _⟩

theorem sim_raise {α C F : Type} (n : Nat) (live nlive lt) :
    Sim α C F (.Raise n) (.Raise n) live nlive lt (sptree.insert n () live) [] := by
  apply sim_same
  intro st t res rst ha h he
  rw [evaluate] at h
  split at h
  case h_1 => kill h he
  rename_i w hw
  rw [evaluate,show get_var n {st with locals := t} = some w from ha n w (by live_mem) hw]
  have hj : jump_exc {st with locals := t} = jump_exc st := rfl
  rw [hj]
  split at h
  case h_2 => kill h he
  exact h

theorem sim_return {α C F : Type} (n : Nat) (ns : List Nat) (live nlive lt) :
    Sim α C F (.Return n ns) (.Return n ns) live nlive lt (sptree.insert n () (numset_list_insert ns live)) [] := by
  apply sim_same
  intro st t res rst ha h he
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i l1 l2 ys hw hy
  rw [evaluate,show get_var n {st with locals := t} = _ from ha n _ (by live_mem) hw,
    get_vars_mono ns st {st with locals := t} ys hy (fun m hm v => ha m v (by live_mem))]
  exact h

theorem sim_alloc {α C F : Type} (n : Nat) (names : wordLang.cutsets) (live nlive lt) :
    Sim α C F (.Alloc n names) (.Alloc n names) live nlive lt (sptree.insert n () (sptree.union names.1 names.2)) [] := by
  apply sim_same
  intro st t res rst ha h he
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i w hw
  rw [evaluate,show get_var n {st with locals := t} = _ from ha n _ (by live_mem) hw]
  dsimp only
  unfold alloc at h ⊢
  cases hc : cut_envs names st.locals with
  | none => simp only [hc] at h; kill h he
  | some envs =>
    dsimp only
    rw [cut_envs_agree (agree_mono ha (fun m hm => by simp only [lin_union] at hm; live_mem)) hc]
    simp only [hc] at h
    dsimp only
    have hp : push_env envs none (set_store .AllocSize (.Word w) {st with locals := t}) =
      {push_env envs none (set_store .AllocSize (.Word w) st) with locals := t} := rfl
    rw [hp]
    have hg : ∀ s : state α C F, gc {s with locals := t} = (gc s).map (fun s1 => {s1 with locals := t}) := by
      intro s
      unfold gc
      dsimp only
      split
      next => rfl
      next => split <;> rfl
    rw [hg]
    cases hgc : gc (push_env envs none (set_store .AllocSize (.Word w) st)) with
    | none => rw [hgc] at h; kill h he
    | some s1 =>
      rw [hgc] at h
      simp only [Option.map_some] at h ⊢
      have hpp : pop_env {s1 with locals := t} = pop_env s1 := rfl
      rw [hpp]
      cases hpo : pop_env s1 with
      | none => rw [hpo] at h; kill h he
      | some s2 => rw [hpo] at h; exact h

theorem sim_ptreq {α C F : Type} (dst v1 v2 tw fw live nlive lt) :
    Sim α C F (.PtrEq dst v1 v2 tw fw) (.PtrEq dst v1 v2 tw fw) live nlive lt
      (sptree.insert v1 () (sptree.insert v2 () (sptree.delete dst live))) [] := by
  intro st t ts res rst ha hs h he
  have hh := srel_nil hs
  subst hh
  rw [evaluate] at h
  split at h
  case h_2 => kill h he
  rename_i w1 w2 h1 h2
  rw [evaluate,agree_get ha (by live_mem) h1,agree_get ha (by live_mem) h2]
  dsimp only
  split at h
  next ho =>
    cases h
    refine ⟨sptree.insert dst (.Word (HOL.i2w (if w1 = w2 then tw else fw))) t,st.store,?_,
      agree_set ha _ _ (fun m hm hne => by live_mem),srel_refl _ _⟩
    rfl
  next po ho =>
    cases h
    refine ⟨sptree.insert dst (.Word (HOL.i2w
      (if st.ptr_eq_rel st.memory st.mdomain st.store w1 w2 ∧ po 0 0 then tw else fw))) t,st.store,?_,
      agree_set ha _ _ (fun m hm hne => by live_mem),srel_refl _ _⟩
    rfl

theorem sim_break {α C F : Type} (n : Nat) (live nlive) (lt : cuts) :
    Sim α C F (.Break n) (.Break n) live nlive lt
      (match oEL n lt with | none => HOL.LN | some (_,e) => e) [] := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  cases h
  refine ⟨t,ts,by rw [evaluate],srel_nil hs,?_⟩
  revert ha
  cases oEL n lt with
  | none => exact fun _ => trivial
  | some p => exact fun ha => ha

theorem sim_continue {α C F : Type} (n : Nat) (live nlive) (lt : cuts) :
    Sim α C F (.Continue n) (.Continue n) live nlive lt
      (match oEL n lt with | none => HOL.LN | some (e,_) => e) [] := by
  intro st t ts res rst ha hs h he
  rw [evaluate] at h
  cases h
  refine ⟨t,ts,by rw [evaluate],srel_nil hs,?_⟩
  revert ha
  cases oEL n lt with
  | none => exact fun _ => trivial
  | some p => exact fun ha => ha

/-! ### Calls -/

/-- The part of a returning call that runs after the callee has stopped. -/
def after_call {α C F : Type} (ns : List Nat) (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (ret_handler : wordLang.prog) (l1 l2 : Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat)) :
    Option (result α) × state α C F → Option (result α) × state α C F
  | (some (.Result v ys),s2) =>
      if v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length then (some .Error,s2) else
      match pop_env s2 with
      | none => (some .Error,s2)
      | some s1 =>
          if sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
            evaluate (ret_handler,set_vars ns ys s1)
          else (some .Error,s1)
  | (some (.Exception v w),s2) =>
      match handler with
      | none => (some (.Exception v w),s2)
      | some (n,h,l1,l2) =>
          if v ≠ .Loc l1 l2 then (some .Error,s2) else
          if sptree.domain s2.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2) then
            evaluate (h,set_var n w s2)
          else (some .Error,s2)
  | (none,s1) => (some .Error,s1)
  | (some (.Break _),s1) => (some .Error,s1)
  | (some (.Continue _),s1) => (some .Error,s1)
  | r => r

theorem evaluate_call {α C F : Type} (ns : List Nat) (names : wordLang.cutsets) (ret_handler : wordLang.prog)
    (l1 l2 : Nat) (dest : Option Nat) (args : List Nat) (handler : Option (Nat × wordLang.prog × Nat × Nat))
    (s : state α C F) :
    evaluate (.Call (some (ns,names,ret_handler,l1,l2)) dest args handler,s) =
      match get_vars args s with
      | none => (some .Error,s)
      | some xs =>
          if bad_dest_args dest args then (some .Error,s) else
          match find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
          | none => (some .Error,s)
          | some (args1,callee,ss) =>
              if sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns then (some .Error,s) else
              match cut_envs names s.locals with
              | none => (some .Error,s)
              | some envs =>
                  if s.clock = 0 then
                    (some .TimeOut,flush_state True {s with stack := [], stack_max := (call_env args1 ss (push_env envs handler s)).stack_max})
                  else after_call ns envs ret_handler l1 l2 handler
                    (fix_clock (call_env args1 ss (push_env envs handler (dec_clock s)))
                      (evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock s))))) := by
  rw [evaluate]
  simp only [add_ret_loc]
  cases get_vars args s with
  | none => rfl
  | some xs =>
  dsimp only
  split
  next => rfl
  next =>
  cases find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
  | none => rfl
  | some q =>
  obtain ⟨args1,callee,ss⟩ := q
  dsimp only
  split
  next => rfl
  next =>
  cases cut_envs names s.locals with
  | none => rfl
  | some envs =>
  dsimp only
  split
  next => rfl
  next =>
  generalize fix_clock (call_env args1 ss (push_env envs handler (dec_clock s)))
    (evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock s)))) = e
  obtain ⟨r,u⟩ := e
  cases r with
  | none => rfl
  | some r =>
    cases r <;> try rfl
    · simp only [after_call]
      split
      next => rfl
      next =>
        cases pop_env u <;> rfl

theorem sim_call_none {α C F : Type} (dest : Option Nat) (args : List Nat)
    (h : Option (Nat × wordLang.prog × Nat × Nat)) (live nlive lt) :
    Sim α C F (.Call none dest args h) (.Call none dest args h) live nlive lt (numset_list_insert args HOL.LN) [] := by
  apply sim_same
  intro st t res rst ha h1 he
  rw [evaluate] at h1
  split at h1
  case h_1 => kill h1 he
  rename_i xs hx
  rw [evaluate,get_vars_mono args st {st with locals := t} xs hx (fun m hm v => ha m v (by live_mem))]
  dsimp only
  split at h1
  case isTrue => kill h1 he
  rename_i hb
  rw [if_neg hb]
  split at h1
  case h_1 => kill h1 he
  rename_i args1 callee ss hf
  dsimp only at h1 ⊢
  split at h1
  case isFalse => kill h1 he
  rename_i hn
  rw [if_pos hn]
  exact h1

theorem sim_call{α C F : Type} {ns : List Nat} {names : wordLang.cutsets} {rh rh' : wordLang.prog}
    {l1 l2 : Nat} (dest : Option Nat) (args : List Nat) {h h' : Option (Nat × wordLang.prog × Nat × Nat)}
    {live lr nlive nr lt} (hr : Sim α C F rh rh' live nlive lt lr nr)
    (hh : match h, h' with
      | none, none => True
      | some (n,p,a,b), some (n',p',a',b') => n = n' ∧ a = a' ∧ b = b' ∧ ∃ lp np, Sim α C F p p' live nlive lt lp np
      | _, _ => False) :
    Sim α C F (.Call (some (ns,names,rh,l1,l2)) dest args h) (.Call (some (ns,names,rh',l1,l2)) dest args h')
      live nlive lt (sptree.union (sptree.union names.1 names.2) (numset_list_insert args HOL.LN)) [] := by
  intro st t ts res rst ha hs h1 he
  have hst := srel_nil hs
  subst hst
  have hpush : ∀ envs (s : state α C F), push_env envs h' s = push_env envs h s := by
    intro envs s
    cases h with
    | none => cases h' with
      | none => rfl
      | some q => exact hh.elim
    | some q => cases h' with
      | none => exact hh.elim
      | some q' =>
        obtain ⟨n,p,a,b⟩ := q
        obtain ⟨n',p',a',b'⟩ := q'
        obtain ⟨rfl,rfl,rfl,_⟩ := hh
        rfl
  rw [evaluate_call] at h1
  split at h1
  case h_1 => kill h1 he
  rename_i xs hx
  rw [evaluate_call,get_vars_mono args st {st with locals := t, store := st.store} xs hx (fun m hm v => ha m v (by live_mem))]
  dsimp only
  split at h1
  case isTrue => kill h1 he
  rename_i hb
  rw [if_neg hb]
  split at h1
  case h_1 => kill h1 he
  rename_i args1 callee ss hf
  try dsimp only
  split at h1
  case isTrue => kill h1 he
  rename_i hd
  rw [if_neg hd]
  split at h1
  case h_1 => kill h1 he
  rename_i envs hc
  rw [cut_envs_agree (agree_mono ha (fun m hm => by simp only [lin_union] at hm; live_mem)) hc]
  simp only [hpush]
  split at h1
  next hz =>
    cases h1
    rw [if_pos hz]
    exact ⟨HOL.LN,HOL.FEMPTY,by simp [flush_state,call_env,push_env],by simp [dead_post,flush_state]⟩
  next hz =>
    rw [if_neg hz]
    have hcs : call_env args1 ss (push_env envs h (dec_clock {st with locals := t, store := st.store})) =
      call_env args1 ss (push_env envs h (dec_clock st)) := rfl
    rw [hcs]
    generalize fix_clock (call_env args1 ss (push_env envs h (dec_clock st)))
      (evaluate (callee,call_env args1 ss (push_env envs h (dec_clock st)))) = e at h1
    obtain ⟨r,u⟩ := e
    have hsame : after_call ns envs rh' l1 l2 h' (r,u) = (res,rst) → ∃ t' ts',
        after_call ns envs rh' l1 l2 h' (r,u) = (res,{rst with locals := t', store := ts'}) ∧
          dead_post live nlive lt res rst t' ts' :=
      fun hh => ⟨rst.locals,rst.store,hh,post_refl _ _ _ _ _⟩
    cases r with
    | none => simp only [after_call] at h1; kill h1 he
    | some r =>
      cases r with
      | Result v ys =>
        simp only [after_call] at h1 ⊢
        split at h1
        case isTrue => kill h1 he
        rename_i hv
        rw [if_neg hv]
        split at h1
        case h_1 => kill h1 he
        rename_i s1 hp
        split at h1
        case isFalse => kill h1 he
        rename_i hdom
        rw [if_pos hdom]
        exact hr (set_vars ns ys s1) _ _ res rst (agree_refl _ _) (srel_refl _ _) h1 he
      | Exception v w =>
        cases h with
        | none =>
          cases h' with
          | none => exact hsame h1
          | some q => exact hh.elim
        | some q =>
          cases h' with
          | none => exact hh.elim
          | some q' =>
            obtain ⟨n,p,a,b⟩ := q
            obtain ⟨n',p',a',b'⟩ := q'
            obtain ⟨rfl,rfl,rfl,lp,np,hsim⟩ := hh
            simp only [after_call] at h1 ⊢
            split at h1
            case isTrue => kill h1 he
            rename_i hv
            rw [if_neg hv]
            split at h1
            case isFalse => kill h1 he
            rename_i hdom
            rw [if_pos hdom]
            exact hsim (set_var n w u) _ _ res rst (agree_refl _ _) (srel_refl _ _) h1 he
      | Break n => simp only [after_call] at h1; kill h1 he
      | Continue n => simp only [after_call] at h1; kill h1 he
      | _ => exact hsame h1

/-! ### The whole recursion -/

theorem remove_dead_sim {α C F : Type} (bits : Nat) (hb : bits = HOL.dimindex α) :
    ∀ (fuel : Nat) (prog : wordLang.prog), sizeOf prog ≤ fuel → ∀ live nlive lt p' li ni,
      flat_exp_conventions prog → remove_dead_fuel fuel bits prog live nlive lt = (p',li,ni) →
      Sim α C F prog p' live nlive lt li ni := by
  intro fuel
  induction fuel with
  | zero => intro prog hsz; cases prog <;> simp at hsz
  | succ fuel ih =>
    intro prog hsz live nlive lt p' li ni hflat h
    cases prog with
    | Skip => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_skip _ _ _ _ _ _
    | Move pri ls =>
      simp only [remove_dead_fuel] at h
      split at h
      next hnil => cases h; exact (sim_move pri ls _ live nlive lt (by simp)).1 hnil
      next => cases h; exact (sim_move pri ls _ live nlive lt (by simp)).2
    | Inst i =>
      simp only [remove_dead_fuel] at h
      split at h
      next hd => cases h; exact (sim_inst bits hb i live nlive lt).1 hd
      next => cases h; exact (sim_inst bits hb i live nlive lt).2
    | Assign n e => exact hflat.elim
    | Store e n => exact hflat.elim
    | Get n name =>
      simp only [remove_dead_fuel] at h
      split at h
      next hd => cases h; exact (sim_get n name live nlive [] lt (by simp)).1 hd
      next => cases h; exact (sim_get n name live nlive _ lt (by simp)).2
    | OpCurrHeap b n src =>
      simp only [remove_dead_fuel] at h
      split at h
      next hd => cases h; exact (sim_heap b n src live nlive [] lt (by simp)).1 hd
      next => cases h; exact (sim_heap b n src live nlive _ lt (by simp)).2
    | LocValue r l =>
      simp only [remove_dead_fuel] at h
      split at h
      next hd => cases h; exact (sim_loc r l live nlive lt).1 hd
      next => cases h; exact (sim_loc r l live nlive lt).2
    | «Set» name e =>
      cases e with
      | Var r =>
        simp only [remove_dead_fuel] at h
        split at h
        next hd => cases h; exact (sim_set name r live nlive lt).1 hd
        next => cases h; exact (sim_set name r live nlive lt).2
      | _ => exact hflat.elim
    | MustTerminate p =>
      simp only [remove_dead_fuel] at h
      generalize h1 : remove_dead_fuel fuel bits p live nlive lt = e at h
      obtain ⟨p1,l1,n1⟩ := e
      cases h
      exact sim_must (ih p (by simp at hsz; omega) _ _ _ _ _ _ hflat h1)
    | Seq p q =>
      simp only [remove_dead_fuel] at h
      generalize h1 : remove_dead_fuel fuel bits q live nlive lt = e at h
      obtain ⟨q1,l1,n1⟩ := e
      dsimp only at h
      generalize h2 : remove_dead_fuel fuel bits p l1 n1 lt = e at h
      obtain ⟨p1,l2,n2⟩ := e
      have hs : Sim α C F (.Seq p q) (.Seq p1 q1) live nlive lt l2 n2 :=
        sim_seq (ih p (by simp at hsz; omega) _ _ _ _ _ _ hflat.1 h2) (ih q (by simp at hsz; omega) _ _ _ _ _ _ hflat.2 h1)
      cases h
      apply sim_eval hs
      intro s
      split
      next hp =>
        have hp' : p1 = .Skip := hp
        rw [hp',evaluate_skip_seq]
      next =>
        split
        next hq =>
          have hq' : q1 = .Skip := hq
          rw [hq']
          exact (evaluate_seq_skip _ _).symm
        next => rfl
    | If c r ri p q =>
      simp only [remove_dead_fuel] at h
      generalize h1 : remove_dead_fuel fuel bits p live nlive lt = e at h
      obtain ⟨p1,l1,n1⟩ := e
      dsimp only at h
      generalize h2 : remove_dead_fuel fuel bits q live nlive lt = e at h
      obtain ⟨q1,l2,n2⟩ := e
      have hp := ih p (by simp at hsz; omega) _ _ _ _ _ _ hflat.1 h1
      have hq := ih q (by simp at hsz; omega) _ _ _ _ _ _ hflat.2 h2
      cases ri with
      | Reg r2 =>
        cases h
        have hs := sim_if (li := sptree.insert r2 () (sptree.insert r () (sptree.union l1 l2)))
          (ni := n1.filter (fun s => MEM s n2)) c r (.Reg r2) hp hq
          (by live_mem) (by intro n hn; cases hn; live_mem)
          (by intro n hn; live_mem) (by intro n hn; live_mem)
          (by intro n hn; simpa using hn)
        split
        next hc => exact hs.2 hc.1 hc.2
        next => exact hs.1
      | Imm w =>
        cases h
        have hs := sim_if (li := sptree.insert r () (sptree.union l1 l2))
          (ni := n1.filter (fun s => MEM s n2)) c r (.Imm w) hp hq
          (by live_mem) (by intro n hn; cases hn)
          (by intro n hn; live_mem) (by intro n hn; live_mem)
          (by intro n hn; simpa using hn)
        split
        next hc => exact hs.2 hc.1 hc.2
        next => exact hs.1
    | Loop names body exits =>
      simp only [remove_dead_fuel] at h
      generalize h1 : remove_dead_fuel fuel bits body names [] ((names,exits) :: lt) = e at h
      obtain ⟨p1,l1,n1⟩ := e
      cases h
      exact sim_loop live nlive (ih body (by simp at hsz; omega) _ _ _ _ _ _ hflat h1)
    | Call ret dest args handler =>
      cases ret with
      | none =>
        simp only [remove_dead_fuel,get_live] at h
        cases h
        exact sim_call_none _ _ _ _ _ _
      | some q =>
        obtain ⟨ns,names,rh,l1,l2⟩ := q
        simp only [remove_dead_fuel] at h
        generalize h1 : remove_dead_fuel fuel bits rh live nlive lt = e at h
        obtain ⟨p1,lr,nr⟩ := e
        cases h
        unfold flat_exp_conventions at hflat
        refine sim_call dest args (ih rh (by simp at hsz; omega) _ _ _ _ _ _ hflat.1 h1) ?_
        cases handler with
        | none => trivial
        | some q =>
          obtain ⟨n,p,a,b⟩ := q
          generalize h2 : remove_dead_fuel fuel bits p live nlive lt = e
          obtain ⟨p2,lp,np⟩ := e
          simp only [Option.map_some,h2]
          exact ⟨True.intro,True.intro,True.intro,lp,np,ih p (by simp at hsz; omega) _ _ _ _ _ _ hflat.2 h2⟩
    | Alloc n names => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_alloc _ _ _ _ _
    | StoreConsts a b c d ws => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_consts _ _ _ _ _ _ _ _
    | Raise n => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_raise _ _ _ _
    | Return n ns => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_return _ _ _ _ _
    | Break n => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_break _ _ _ _
    | Continue n => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_continue _ _ _ _
    | Tick => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_tick _ _ _ _ _ _
    | Install r1 r2 r3 r4 r5 names => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_install _ _ _ _ _ _ _ _ _
    | DataBufferWrite a b => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_dbw _ _ _ _ _
    | FFI i a b c d names => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_ffi _ _ _ _ _ _ _ _ _
    | PtrEq d a b x y => simp only [remove_dead_fuel,get_live] at h; cases h; exact sim_ptreq _ _ _ _ _ _ _ _
    | ShareInst op v e =>
      simp only [remove_dead_fuel,get_live] at h
      have hform : (∃ r, e = .Var r) ∨ ∃ r c, e = .Op .Add [.Var r,.Const c] := by
        cases e with
        | Var r => exact Or.inl ⟨r,rfl⟩
        | Op b es =>
          refine Or.inr ?_
          clear h hsz
          cases b <;> try exact hflat.elim
          rcases es with _ | ⟨x,_ | ⟨y,es⟩⟩
          · exact hflat.elim
          · cases x <;> exact hflat.elim
          · cases x <;> try exact hflat.elim
            cases y <;> try exact hflat.elim
            cases es with
            | nil => exact ⟨_,_,rfl⟩
            | cons z es => exact hflat.elim
        | _ => exact hflat.elim
      have hexp : ∀ M : HOL.num_set, ∀ (st : state α C F) t ts w,
          agree (sptree.union (get_live_exp e) M) st.locals t → word_exp st e = some w →
          word_exp {st with locals := t, store := ts} e = some w := by
        intro M st t ts w ha hw
        rcases hform with ⟨r,rfl⟩ | ⟨r,c,rfl⟩
        · exact var_mono _ _ _ (fun v => ha r v (by simp only [get_live_exp]; live_mem)) w hw
        · refine op_mono _ _ _ _ _ _ hw (var_mono _ _ _ (fun v => ha r v ?_)) (const_mono _ _ _)
          simp only [get_live_exp,big_union,List.map_cons,List.map_nil,List.foldr_cons]
          live_mem
      split at h
      next hop =>
        cases h
        exact sim_share op v e live nlive lt _ (by intro n hn hne; live_mem) (fun _ => by live_mem) (hexp _)
      next hop =>
        cases h
        refine sim_share op v e live nlive lt _ (by intro n hn hne; live_mem) (fun hh => ?_) (hexp _)
        exact (hop (by simpa [or_assoc] using hh)).elim

end Aux.M12PartJ
