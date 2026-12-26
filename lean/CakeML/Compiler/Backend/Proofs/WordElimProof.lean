import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.WordElim
import CakeML.Prelude.PredSetExtra
import CakeML.Aux.M13PartG.Elim

open Classical
noncomputable section

namespace word_elimProof
open HOL wordLang wordSem stackLang sptree backend_common word_elim wordProps wordConvs

/- HOL4: dest_word_loc (Loc n _) = SOME n /
          dest_word_loc (_:'a word_loc) = NONE -/
def dest_word_loc {α : Type} : word_loc α → Option Nat
  | .Loc n _ => some n
  | _ => none

/- HOL4: dest_result_loc (SOME (Result w ns)) = BIGUNION (set (MAP ... ns));
          dest_result_loc (SOME (Exception w (Loc n n0))) = {n}; default = {} -/
def dest_result_loc {α : Type} : Option (result α) → HOL.set Nat
  | some (.Result _ ns) =>
      HOL.BIGUNION (HOL.LIST_TO_SET (ns.map (fun x =>
        match dest_word_loc x with
        | none => HOL.EMPTY
        | some n => HOL.INSERT n HOL.EMPTY)))
  | some (.Exception _ (.Loc n _)) => HOL.INSERT n HOL.EMPTY
  | _ => HOL.EMPTY

/- HOL4: get_locals equations over LN, LS, BN, and BS -/
def get_locals {α : Type} : HOL.num_map (word_loc α) → HOL.num_set
  | .LN => .LN
  | .LS a => match dest_word_loc a with
      | none => .LN
      | some n => sptree.insert n () .LN
  | .BN t1 t2 => sptree.union (get_locals t1) (get_locals t2)
  | .BS t1 a t2 =>
      let t := sptree.union (get_locals t1) (get_locals t2)
      match dest_word_loc a with
      | none => t
      | some n => sptree.insert n () t

/- HOL4: get_store st = FOLDL (λacc loc. insert loc () acc)
          LN (MAP THE (FILTER IS_SOME (MAP dest_word_loc (SET_TO_LIST (FRANGE st))))) -/
def get_store {α : Type} (st : HOL.fmap store_name (word_loc α)) : HOL.num_set :=
  let locSet := HOL.SET_TO_LIST (HOL.FRANGE st)
  let locList := (locSet.map dest_word_loc).filter Option.isSome |>.map HOL.THE
  locList.foldl (fun acc loc => sptree.insert loc () acc) HOL.LN

/- HOL4: get_num_wordloc_alist l = FOLDL ... over locations in the association list -/
def get_num_wordloc_alist {α : Type} (l : List (Nat × word_loc α)) : HOL.num_set :=
  let locs := (l.map (fun p => dest_word_loc p.2)).filter Option.isSome |>.map HOL.THE
  locs.foldl (fun acc loc => sptree.insert loc () acc) HOL.LN

/- HOL4: get_stack [] = LN; get_stack (StackFrame lsz e0 e _::xs) =
          union (union (get_num_wordloc_alist e0) (get_num_wordloc_alist e)) (get_stack xs) -/
def get_stack {α : Type} : List (stack_frame α) → HOL.num_set
  | [] => HOL.LN
  | .StackFrame _ e0 e _ :: xs =>
      sptree.union (sptree.union (get_num_wordloc_alist e0) (get_num_wordloc_alist e)) (get_stack xs)

/- HOL4: get_memory mem mdom = FOLDL ... over SET_TO_LIST (IMAGE mem mdom) -/
def get_memory {α : Type} (mem : HOL.word α → word_loc α) (mdom : HOL.set (HOL.word α)) : HOL.num_set :=
  let locSet := HOL.SET_TO_LIST (HOL.IMAGE mem mdom)
  let locList := (locSet.map dest_word_loc).filter Option.isSome |>.map HOL.THE
  locList.foldl (fun acc loc => sptree.insert loc () acc) HOL.LN

/- HOL4: find_loc_state s = union (union (get_locals s.locals) (get_store s.store))
          (union (get_stack s.stack) (get_memory s.memory s.mdomain)) -/
def find_loc_state {α C F : Type} (s : wordSem.state α C F) : HOL.num_set :=
  let loc := get_locals s.locals
  let sto := get_store s.store
  let sta := get_stack s.stack
  let mem := get_memory s.memory s.mdomain
  sptree.union (sptree.union loc sto) (sptree.union sta mem)

/- HOL4: code_rel reachable s_code t_code =
          ∀n. n IN domain reachable ==> lookup n s_code = lookup n t_code -/
def code_rel (reachable : HOL.num_set)
    (s_code t_code : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop :=
  ∀ n, n ∈ sptree.domain reachable → sptree.lookup n s_code = sptree.lookup n t_code

/- HOL4: code_closed reachable c1 iff c1 = fromAList code1 and every reachable
          edge in analyse_word_code code1 stays in reachable -/
def code_closed {β : Type} (reachable : HOL.num_map β)
    (c1 : HOL.num_map (Nat × wordLang.prog × metadata)) : Prop :=
  ∃ code1 : List (Nat × Nat × wordLang.prog × metadata),
    c1 = sptree.fromAList code1 ∧
    ∀ n m, n ∈ sptree.domain reachable →
      spt_closure.is_reachable (word_elim.analyse_word_code code1) n m →
      m ∈ sptree.domain reachable

/- HOL4: gc_no_new_locs g iff every successful GC followed by dec_stack does not
          introduce local, memory, or store locations -/
def gc_no_new_locs {α : Type} (g : gc_fun_type α store_name) : Prop :=
  ∀ sta mem mdom sto wl mem1 sto1 sta1,
    g (enc_stack sta, mem, mdom, sto) = some (wl, mem1, sto1) →
    dec_stack wl sta = some sta1 →
    HOL.SUBSET (sptree.domain (get_stack sta1)) (sptree.domain (get_stack sta)) ∧
    HOL.SUBSET (sptree.domain (get_memory mem1 mdom)) (sptree.domain (get_memory mem mdom)) ∧
    HOL.SUBSET (sptree.domain (get_store sto1)) (sptree.domain (get_store sto))

/- HOL4: word_state_rel reachable t s equates all state components, relates code
          on reachable entries, and bounds locations in the target state -/
def word_state_rel {α C F : Type}
    (reachable : HOL.num_set) (t : wordSem.state α C F) (s : wordSem.state α C F) : Prop :=
  s.locals = t.locals ∧
  s.fp_regs = t.fp_regs ∧
  s.store = t.store ∧
  s.stack = t.stack ∧
  s.memory = t.memory ∧
  s.mdomain = t.mdomain ∧
  s.sh_mdomain = t.sh_mdomain ∧
  s.permute = t.permute ∧
  s.compile = t.compile ∧
  s.compile_oracle = t.compile_oracle ∧
  s.code_buffer = t.code_buffer ∧
  s.data_buffer = t.data_buffer ∧
  s.gc_fun = t.gc_fun ∧
  s.handler = t.handler ∧
  s.clock = t.clock ∧
  s.termdep = t.termdep ∧
  s.be = t.be ∧
  s.ffi = t.ffi ∧
  s.locals_size = t.locals_size ∧
  s.stack_max = t.stack_max ∧
  s.stack_limit = t.stack_limit ∧
  s.stack_size = t.stack_size ∧
  code_rel reachable s.code t.code ∧
  HOL.SUBSET (sptree.domain (find_loc_state t)) (sptree.domain reachable) ∧
  s.ptr_eq_oracle = t.ptr_eq_oracle ∧
  s.ptr_eq_rel = t.ptr_eq_rel

/- HOL4: ∀ code n arity prog md. ALOOKUP code n = SOME (arity, prog, md) ⇒ lookup n (analyse_word_code code) = SOME (find_word_ref prog) -/
theorem lookup_analyse_word_code {α β : Type} : ∀ (code : List (Nat × α × wordLang.prog × β)) (n : Nat) (arity : α) (prog : wordLang.prog) (md : β),
    HOL.ALOOKUP code n = some (arity, prog, md) → sptree.lookup n (word_elim.analyse_word_code code) = some (word_elim.find_word_ref prog) := by
  intro code
  induction code with
  | nil => simp [HOL.ALOOKUP]
  | cons x code ih =>
      intro n arity prog md h
      obtain ⟨k,a,p,m⟩ := x
      simp only [HOL.ALOOKUP] at h
      by_cases hk : k = n
      · simp [hk] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [word_elim.analyse_word_code, Aux.lookup_insert]
        simp [hk.symm]
      · have ht : HOL.ALOOKUP code n = some (arity, prog, md) := by simpa [hk] using h
        rw [word_elim.analyse_word_code, Aux.lookup_insert]
        rw [if_neg (Ne.symm hk)]
        exact ih n arity prog md ht

/- HOL4: ∀ n reachable l. ALL_DISTINCT (MAP FST l) ⇒ ∀v. n ∈ domain reachable ∧ MEM (n,v) l ⇔ MEM (n,v) (remove_word_code reachable l) -/
theorem remove_word_code_thm {α : Type} : ∀ (n : Nat) (reachable : HOL.num_set) (l : List (Nat × α)),
    HOL.ALL_DISTINCT (l.map Prod.fst) → ∀ v, n ∈ sptree.domain reachable ∧ (n,v) ∈ l ↔ (n,v) ∈ word_elim.remove_word_code reachable l := by
  intro n reachable l _ v
  simp only [word_elim.remove_word_code, List.mem_filter]
  constructor
  · rintro ⟨hn, hv⟩
    exact ⟨hv, by
      change (sptree.lookup n reachable).isSome = true
      rw [show n ∈ sptree.domain reachable ↔ _ from (Aux.domain_iff reachable n)] at hn
      obtain ⟨w, hw⟩ := hn
      rw [hw]
      exact Option.isSome_some⟩
  · rintro ⟨hv, hp⟩
    have hsome : ∃ w, sptree.lookup n reachable = some w := by
      cases hq : sptree.lookup n reachable with
      | none => simp [hq] at hp
      | some w => exact ⟨w, rfl⟩
    exact ⟨(Aux.domain_iff reachable n).2 hsome, hv⟩

/- HOL4: ∀ n t. n ∈ domain (get_locals t) ⇔ ∃k n1. lookup k t = SOME (Loc n n1) -/
theorem domain_get_locals_lookup {α : Type} : ∀ (n : Nat) (t : HOL.num_map (word_loc α)),
    n ∈ sptree.domain (get_locals t) ↔ ∃ k n1, sptree.lookup k t = some (.Loc n n1) := by
  intro n t
  show sptree.domain (get_locals t) n ↔ _
  induction t with
  | LN =>
    constructor
    · intro h; exact h.elim
    · rintro ⟨k, i, h⟩; rw [Aux.lookup_LN] at h; cases h
  | LS a =>
    have hk : (∃ k n1, sptree.lookup k (.LS a) = some (word_loc.Loc n n1)) ↔ ∃ i, a = .Loc n i := by
      constructor
      · rintro ⟨k, i, h⟩
        rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
        · rw [Aux.lookup_LS_zero] at h; cases h; exact ⟨i, rfl⟩
        · rw [Aux.lookup_LS_odd] at h; cases h
        · rw [Aux.lookup_LS_even] at h; cases h
      · rintro ⟨i, rfl⟩; exact ⟨0, i, Aux.lookup_LS_zero _⟩
    rw [hk]
    cases a with
    | Loc m i =>
      show sptree.domain (sptree.insert m () .LN) n ↔ _
      rw [Aux.M13PartG.dom_insert]
      constructor
      · rintro (rfl | h)
        · exact ⟨i, rfl⟩
        · exact h.elim
      · rintro ⟨j, h⟩; cases h; exact Or.inl rfl
    | Word w =>
      constructor
      · intro h; exact h.elim
      · rintro ⟨j, h⟩; cases h
  | BN l r il ir =>
    show sptree.domain (sptree.union (get_locals l) (get_locals r)) n ↔ _
    rw [Aux.M13PartG.dom_union, il, ir]
    constructor
    · rintro (⟨k, i, h⟩ | ⟨k, i, h⟩)
      · exact ⟨2*k+2, i, by rw [Aux.lookup_BN_even]; exact h⟩
      · exact ⟨2*k+1, i, by rw [Aux.lookup_BN_odd]; exact h⟩
    · rintro ⟨k, i, h⟩
      rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
      · rw [Aux.lookup_BN_zero] at h; cases h
      · rw [Aux.lookup_BN_odd] at h; exact Or.inr ⟨m, i, h⟩
      · rw [Aux.lookup_BN_even] at h; exact Or.inl ⟨m, i, h⟩
  | BS l a r il ir =>
    have hu : sptree.domain (sptree.union (get_locals l) (get_locals r)) n ↔
        ∃ k n1, k ≠ 0 ∧ sptree.lookup k (.BS l a r) = some (word_loc.Loc n n1) := by
      rw [Aux.M13PartG.dom_union, il, ir]
      constructor
      · rintro (⟨k, i, h⟩ | ⟨k, i, h⟩)
        · exact ⟨2*k+2, i, by omega, by rw [Aux.lookup_BS_even]; exact h⟩
        · exact ⟨2*k+1, i, by omega, by rw [Aux.lookup_BS_odd]; exact h⟩
      · rintro ⟨k, i, h0, h⟩
        rcases Aux.key_cases k with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
        · exact absurd rfl h0
        · rw [Aux.lookup_BS_odd] at h; exact Or.inr ⟨m, i, h⟩
        · rw [Aux.lookup_BS_even] at h; exact Or.inl ⟨m, i, h⟩
    cases a with
    | Loc m i =>
      show sptree.domain (sptree.insert m () (sptree.union (get_locals l) (get_locals r))) n ↔ _
      rw [Aux.M13PartG.dom_insert, hu]
      constructor
      · rintro (rfl | ⟨k, j, _, h⟩)
        · exact ⟨0, i, Aux.lookup_BS_zero ..⟩
        · exact ⟨k, j, h⟩
      · rintro ⟨k, j, h⟩
        by_cases h0 : k = 0
        · subst h0; rw [Aux.lookup_BS_zero] at h; cases h; exact Or.inl rfl
        · exact Or.inr ⟨k, j, h0, h⟩
    | Word w =>
      show sptree.domain (sptree.union (get_locals l) (get_locals r)) n ↔ _
      rw [hu]
      constructor
      · rintro ⟨k, j, _, h⟩; exact ⟨k, j, h⟩
      · rintro ⟨k, j, h⟩
        refine ⟨k, j, ?_, h⟩
        rintro rfl
        rw [Aux.lookup_BS_zero] at h; cases h

/- HOL4: ∀k n1 n0 locals. domain (get_locals (insert k (Loc n1 n0) locals)) ⊆ domain (get_locals locals) ∪ {n1} -/
theorem get_locals_insert_Loc {α : Type} : ∀ (k n1 n0 : Nat) (locals : HOL.num_map (word_loc α)),
    HOL.SUBSET (sptree.domain (get_locals (sptree.insert k (.Loc n1 n0) locals)))
      (HOL.UNION (sptree.domain (get_locals locals)) (HOL.INSERT n1 HOL.EMPTY)) := by
  intro k n1 n0 locals n hn
  obtain ⟨j, j0, hj⟩ := (domain_get_locals_lookup n (sptree.insert k (.Loc n1 n0) locals)).1 hn
  rw [Aux.lookup_insert] at hj
  by_cases hkj : j = k
  · simp [hkj] at hj
    simp [HOL.UNION, HOL.INSERT, hj.1]
  · rw [if_neg hkj] at hj
    left
    exact (domain_get_locals_lookup n locals).2 ⟨j, j0, hj⟩

/- HOL4: ∀k v locals. domain (get_locals (insert k v locals)) ⊆ domain (get_locals locals) ∪ case dest_word_loc v of NONE => ∅ | SOME n => {n} -/
theorem get_locals_insert {α : Type} : ∀ (k : Nat) (v : word_loc α) (locals : HOL.num_map (word_loc α)),
    HOL.SUBSET (sptree.domain (get_locals (sptree.insert k v locals)))
      (HOL.UNION (sptree.domain (get_locals locals)) (match dest_word_loc v with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY)) := by
  intro k v locals n hn
  obtain ⟨j, j0, hj⟩ := (domain_get_locals_lookup n (sptree.insert k v locals)).1 hn
  rw [Aux.lookup_insert] at hj
  by_cases hkj : j = k
  · simp [hkj] at hj
    cases v with
    | Loc n' n0 =>
        simp_all [dest_word_loc, HOL.UNION, HOL.INSERT]
    | Word w => simp_all [dest_word_loc, HOL.UNION, HOL.EMPTY]
  · rw [if_neg hkj] at hj
    left
    exact (domain_get_locals_lookup n locals).2 ⟨j, j0, hj⟩

theorem _root_.Aux.M13PartG.dest_some {α : Type} (v : word_loc α) (n : Nat) :
    dest_word_loc v = some n ↔ ∃ i, v = .Loc n i := by
  cases v with
  | Loc m i =>
    constructor
    · intro h; cases h; exact ⟨i, rfl⟩
    · rintro ⟨j, h⟩; cases h; rfl
  | Word w =>
    constructor
    · intro h; cases h
    · rintro ⟨j, h⟩; cases h

theorem _root_.Aux.M13PartG.dest_set {α : Type} (v : word_loc α) (n i : Nat) (h : v = .Loc n i) :
    (match dest_word_loc v with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY) n := by
  subst h; exact Or.inl rfl

/- HOL4: ∀n store. n ∈ domain (get_store store) ⇔ ∃k n1. FLOOKUP store k = SOME (Loc n n1) -/
theorem domain_get_store {α : Type} : ∀ (n : Nat) (store : HOL.fmap store_name (word_loc α)),
    n ∈ sptree.domain (get_store store) ↔ ∃ k n1, HOL.FLOOKUP store k = some (.Loc n n1) := by
  intro n store
  refine (Aux.M13PartG.fold_dom _ _ _).trans ?_
  rw [Aux.M13PartG.mem_locs]
  constructor
  · rintro (h | ⟨v, h1, h2⟩)
    · exact h.elim
    · obtain ⟨i, rfl⟩ := (Aux.M13PartG.dest_some v n).1 h2
      obtain ⟨k, hk⟩ := (Aux.M13PartG.frange_iff store _).1
        ((Aux.M13PartG.mem_setlist (Aux.M13PartG.finite_frange store) _).1 h1)
      exact ⟨k, i, hk⟩
  · rintro ⟨k, i, h⟩
    exact Or.inr ⟨.Loc n i, (Aux.M13PartG.mem_setlist (Aux.M13PartG.finite_frange store) _).2
      ((Aux.M13PartG.frange_iff store _).2 ⟨k, h⟩), rfl⟩

/- HOL4: ∀store k v. domain (get_store store⟨k ↦ v⟩) ⊆ domain (get_store store) ∪ case dest_word_loc v of NONE => ∅ | SOME n => {n} -/
theorem get_store_update {α : Type} : ∀ (store : HOL.fmap store_name (word_loc α)) (k : store_name) (v : word_loc α),
    HOL.SUBSET (sptree.domain (get_store (HOL.FUPDATE store (k,v))))
      (HOL.UNION (sptree.domain (get_store store)) (match dest_word_loc v with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY)) := by
  intro store k v n hn
  obtain ⟨j, i, hj⟩ := (domain_get_store n _).1 hn
  change (if j = k then some v else store.look j) = some (word_loc.Loc n i) at hj
  split at hj
  · exact Or.inr (Aux.M13PartG.dest_set v n i (Option.some.inj hj))
  · exact Or.inl ((domain_get_store n store).2 ⟨j, i, hj⟩)

/- HOL4: ∀n e l. (∃n0. MEM (Loc n n0) (MAP SND l)) ⇔ n ∈ domain (get_num_wordloc_alist l) -/
theorem get_num_wordloc_alist_thm {α : Type} : ∀ (n : Nat) (e : Nat) (l : List (Nat × word_loc α)),
    (∃ n0, (.Loc n n0) ∈ (l.map Prod.snd)) ↔ n ∈ sptree.domain (get_num_wordloc_alist l) := by
  intro n e l
  have fold_domain : ∀ (xs : List Nat) (t : HOL.num_set) (k : Nat),
      k ∈ sptree.domain (xs.foldl (fun acc x => sptree.insert x () acc) t) ↔
        k ∈ sptree.domain t ∨ k ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        intro t k
        simp only [List.foldl_cons]
        rw [ih]
        constructor
        · intro h
          rcases h with h | h
          · change sptree.domain (sptree.insert x () t) k at h
            rw [Aux.domain_iff] at h
            obtain ⟨v,hv⟩ := h
            rw [Aux.lookup_insert] at hv
            by_cases hk : k = x
            · exact Or.inr (by simp [hk])
            · exact Or.inl ((Aux.domain_iff t k).2 ⟨v, by simpa [hk] using hv⟩)
          · exact Or.inr (List.mem_cons_of_mem x h)
        · intro h
          rcases h with h | h
          · change sptree.domain t k at h
            rw [Aux.domain_iff] at h
            obtain ⟨v,hv⟩ := h
            by_cases hk : k = x
            · subst k
              exact Or.inl ((Aux.domain_iff _ x).2 ⟨(), Aux.lookup_insert_same () x t⟩)
            · exact Or.inl ((Aux.domain_iff _ k).2 ⟨v, by rw [Aux.lookup_insert]; simp [hk, hv]⟩)
          · simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact Or.inl ((Aux.domain_iff _ k).2 ⟨(), Aux.lookup_insert_same _ _ _⟩)
            · exact Or.inr h
  unfold get_num_wordloc_alist
  let locs := (l.map (fun p => dest_word_loc p.2)).filter Option.isSome |>.map HOL.THE
  change (∃ n0, (.Loc n n0) ∈ l.map Prod.snd) ↔
    n ∈ sptree.domain (locs.foldl (fun acc loc => sptree.insert loc () acc) HOL.LN)
  rw [fold_domain]
  constructor
  · rintro ⟨n0, hn⟩
    have hloc : n ∈ locs := by
      rcases List.mem_map.1 hn with ⟨p, hp, hpsnd⟩
      apply List.mem_map.2
      refine ⟨some n, ?_, ?_⟩
      · apply List.mem_filter.2
        apply And.intro
        · apply List.mem_map.2
          refine ⟨p, hp, ?_⟩
          cases p with
          | mk k v =>
              cases v with
              | Loc n1 a =>
                  have hh : n1 = n ∧ a = n0 := by simpa [dest_word_loc] using hpsnd
                  simpa [dest_word_loc] using congrArg some hh.1
              | Word w => simp [dest_word_loc] at hpsnd
        · simp
      · rfl
    exact Or.inr hloc
  · rintro (h | h)
    · change False at h
      exact h.elim
    · dsimp [locs] at h
      rcases List.mem_map.1 h with ⟨o, ho, hthe⟩
      rcases List.mem_filter.1 ho with ⟨hoMap, hos⟩
      cases o with
      | none => simp at hos
      | some n0 =>
          have hn0 : n0 = n := by simpa using hthe
          subst n0
          rcases List.mem_map.1 hoMap with ⟨v, hv, hd⟩
          cases v with
          | mk key val =>
              cases val with
              | Loc n1 payload =>
                  have hn1 : n1 = n := by simpa [dest_word_loc] using hd
                  subst n1
                  exact ⟨payload, List.mem_map.2 ⟨(key, word_loc.Loc n payload), hv, rfl⟩⟩
              | Word w => simp [dest_word_loc] at hd

/- HOL4: ∀e. domain (get_locals (fromAList e)) ⊆ domain (get_num_wordloc_alist e) -/
theorem get_num_wordloc_alist_get_locals {α : Type} (e : List (Nat × word_loc α)) :
    HOL.SUBSET (sptree.domain (get_locals (sptree.fromAList e))) (sptree.domain (get_num_wordloc_alist e)) := by
  intro n hn
  obtain ⟨k,n1,hk⟩ := (domain_get_locals_lookup n (sptree.fromAList e)).1 hn
  rw [Aux.lookup_fromAList] at hk
  apply (get_num_wordloc_alist_thm n 0 e).1
  refine ⟨n1, ?_⟩
  apply List.mem_map.2
  exact ⟨(k, word_loc.Loc n n1), Aux.ALOOKUP_some_mem _ _ _ hk, rfl⟩

/- HOL4: ∀A B. domain (get_locals (union A B)) ⊆ domain (union (get_locals A) (get_locals B)) -/
theorem get_locals_union_subset {α : Type} (A B : HOL.num_map (word_loc α)) :
    HOL.SUBSET (sptree.domain (get_locals (sptree.union A B))) (sptree.domain (sptree.union (get_locals A) (get_locals B))) := by
  intro n hn
  obtain ⟨k, n1, hk⟩ := (domain_get_locals_lookup n (sptree.union A B)).1 hn
  rw [Aux.lookup_union] at hk
  cases ha : sptree.lookup k A with
  | some v =>
      have hA : n ∈ sptree.domain (get_locals A) :=
        (domain_get_locals_lookup n A).2 ⟨k, n1, by simpa [ha] using hk⟩
      obtain ⟨u, hj⟩ := (Aux.domain_iff (get_locals A) n).1 hA
      apply (Aux.domain_iff _ n).2
      rw [Aux.lookup_union]
      exact ⟨u, by simp [hj]⟩
  | none =>
      have hB : n ∈ sptree.domain (get_locals B) := by
        apply (domain_get_locals_lookup n B).2
        exact ⟨k, n1, by simpa [ha] using hk⟩
      obtain ⟨u, hj⟩ := (Aux.domain_iff (get_locals B) n).1 hB
      apply (Aux.domain_iff _ n).2
      rw [Aux.lookup_union]
      cases hleft : sptree.lookup n (get_locals A) <;> simp [hleft, hj]

/- HOL4: ∀stack dr l0 l opt t. domain (get_stack stack) ⊆ dr ∧ stack = StackFrame lsz l l0 opt::t ⇒ ... -/
theorem get_stack_hd_thm {α : Type} : ∀ (stack : List (stack_frame α)) (dr : HOL.set Nat) (l0 l : List (Nat × word_loc α)) (opt : Option (Nat × Nat × Nat)) (t : List (stack_frame α)) (lsz : Option Nat),
    HOL.SUBSET (sptree.domain (get_stack stack)) dr ∧ stack = .StackFrame lsz l l0 opt :: t →
    HOL.SUBSET (sptree.domain (get_locals (sptree.union (sptree.fromAList l0) (sptree.fromAList l)))) dr ∧ HOL.SUBSET (sptree.domain (get_stack t)) dr := by
  intro stack dr l0 l opt t lsz h
  rcases h with ⟨hsub, rfl⟩
  have hstack' : HOL.SUBSET (sptree.domain
    (sptree.union (sptree.union (get_num_wordloc_alist l) (get_num_wordloc_alist l0))
      (get_stack t))) dr := by simpa [get_stack] using hsub
  have left_union : ∀ (a b : HOL.num_set),
      HOL.SUBSET (sptree.domain a) (sptree.domain (sptree.union a b)) := by
    intro a b k hk
    rw [Aux.domain_iff] at hk ⊢
    obtain ⟨v,hv⟩ := hk
    exact ⟨v, by rw [Aux.lookup_union, hv]⟩
  have right_union : ∀ (a b : HOL.num_set),
      HOL.SUBSET (sptree.domain b) (sptree.domain (sptree.union a b)) := by
    intro a b k hk
    rw [Aux.domain_iff] at hk ⊢
    obtain ⟨v,hv⟩ := hk
    rw [Aux.lookup_union]
    cases hq : sptree.lookup k a <;> simp [hq, hv]
  have hframe : HOL.SUBSET (sptree.domain
      (sptree.union (get_num_wordloc_alist l) (get_num_wordloc_alist l0))) dr := by
    intro k hk
    exact hstack' k ((left_union _ _ ) k hk)
  have hlocals0 := get_num_wordloc_alist_get_locals (α := α) l0
  have hlocals1 := get_num_wordloc_alist_get_locals (α := α) l
  have hunion := get_locals_union_subset (sptree.fromAList l0) (sptree.fromAList l)
  have hlocs : HOL.SUBSET (sptree.domain
      (get_locals (sptree.union (sptree.fromAList l0) (sptree.fromAList l)))) dr := by
    intro k hk
    have hk' := hunion k hk
    rw [Aux.domain_iff] at hk'
    obtain ⟨v,hv⟩ := hk'
    rw [Aux.lookup_union] at hv
    cases ha : sptree.lookup k (get_locals (sptree.fromAList l0)) with
    | some u =>
        exact hframe k ((right_union _ _) k (hlocals0 k ((Aux.domain_iff _ _).2 ⟨u, ha⟩)))
    | none =>
        have hb : k ∈ sptree.domain (get_locals (sptree.fromAList l)) := by
          cases hv' : sptree.lookup k (get_locals (sptree.fromAList l)) with
          | none => simp [ha, hv, hv'] at hv
          | some u => exact (Aux.domain_iff _ _).2 ⟨u, hv'⟩
        exact hframe k ((left_union _ _) k (hlocals1 k hb))
  have ht : HOL.SUBSET (sptree.domain (get_stack t)) dr := by
    intro k hk
    exact hstack' k ((right_union _ _) k hk)
  exact ⟨hlocs, ht⟩

/- HOL4: ∀stack n. domain (get_stack (LASTN n stack)) ⊆ domain (get_stack stack) -/
theorem get_stack_LASTN {α : Type} (stack : List (stack_frame α)) (n : Nat) :
    HOL.SUBSET (sptree.domain (get_stack (HOL.LASTN n stack))) (sptree.domain (get_stack stack)) := by
  have right_union : ∀ (a b : HOL.num_set),
      HOL.SUBSET (sptree.domain b) (sptree.domain (sptree.union a b)) := by
    intro a b k hk
    rw [Aux.domain_iff] at hk ⊢
    obtain ⟨v,hv⟩ := hk
    rw [Aux.lookup_union]
    cases hq : sptree.lookup k a <;> simp [hq, hv]
  have cons_tail_sub : ∀ (h : stack_frame α) (t : List (stack_frame α)),
      HOL.SUBSET (sptree.domain (get_stack t)) (sptree.domain (get_stack (h :: t))) := by
    intro h t k hk
    cases h with
    | StackFrame lsz l0 l opt =>
        change k ∈ sptree.domain (sptree.union
            (sptree.union (get_num_wordloc_alist l0) (get_num_wordloc_alist l))
            (get_stack t))
        exact right_union _ _ k hk
  have append_sub : ∀ (pre suf : List (stack_frame α)),
      HOL.SUBSET (sptree.domain (get_stack suf)) (sptree.domain (get_stack (pre ++ suf))) := by
    intro pre
    induction pre with
    | nil => intro suf k hk; exact hk
    | cons h pre ih =>
        intro suf k hk
        exact cons_tail_sub h (pre ++ suf) k (ih suf k hk)
  obtain ⟨pre, hpre⟩ := Aux.M12PartC.lastn_suffix n stack
  intro k hk
  have h := append_sub pre (HOL.LASTN n stack) k hk
  have heq : get_stack (pre ++ HOL.LASTN n stack) = get_stack stack := congrArg get_stack hpre.symm
  rw [heq] at h
  exact h

/- HOL4: ∀h t. domain (get_stack [h]) ⊆ domain (get_stack (h::t)) ∧ domain (get_stack t) ⊆ domain (get_stack (h::t)) -/
theorem get_stack_CONS {α : Type} (h : stack_frame α) (t : List (stack_frame α)) :
    HOL.SUBSET (sptree.domain (get_stack [h])) (sptree.domain (get_stack (h::t))) ∧ HOL.SUBSET (sptree.domain (get_stack t)) (sptree.domain (get_stack (h::t))) := by
  have sub_left : ∀ (a b : HOL.num_set), HOL.SUBSET (sptree.domain a) (sptree.domain (sptree.union a b)) := by
    intro a b k hk
    rw [Aux.domain_iff] at hk ⊢
    obtain ⟨v,hv⟩ := hk
    refine ⟨v, ?_⟩
    rw [Aux.lookup_union]
    simp [hv]
  have sub_right : ∀ (a b : HOL.num_set), HOL.SUBSET (sptree.domain b) (sptree.domain (sptree.union a b)) := by
    intro a b k hk
    rw [Aux.domain_iff] at hk ⊢
    obtain ⟨v,hv⟩ := hk
    refine ⟨v, ?_⟩
    rw [Aux.lookup_union]
    cases hq : sptree.lookup k a <;> simp [hq, hv]
  have sub_union_mono : ∀ (a b c : HOL.num_set),
      HOL.SUBSET (sptree.domain b) (sptree.domain c) →
      HOL.SUBSET (sptree.domain (sptree.union a b)) (sptree.domain (sptree.union a c)) := by
    intro a b c hsub k hk
    rw [Aux.domain_iff] at hk ⊢
    obtain ⟨v,hv⟩ := hk
    rw [Aux.lookup_union] at hv
    cases ha : sptree.lookup k a with
    | some w => exact ⟨w, by rw [Aux.lookup_union, ha]⟩
    | none =>
        have hb : k ∈ sptree.domain b := by
          exact (Aux.domain_iff b k).2 ⟨v, by simpa [ha] using hv⟩
        have hc := hsub k hb
        obtain ⟨w, hw⟩ := (Aux.domain_iff c k).1 hc
        exact ⟨w, by rw [Aux.lookup_union, ha]; exact hw⟩
  constructor
  · cases h with
    | StackFrame lsz l0 l opt =>
      change HOL.SUBSET (sptree.domain (sptree.union
        (sptree.union (get_num_wordloc_alist l0) (get_num_wordloc_alist l)) HOL.LN))
        (sptree.domain (sptree.union
          (sptree.union (get_num_wordloc_alist l0) (get_num_wordloc_alist l)) (get_stack t)))
      apply sub_union_mono
      intro k hk
      rw [Aux.domain_iff] at hk
      obtain ⟨v,hv⟩ := hk
      simp [sptree.lookup] at hv
  · cases h with
    | StackFrame lsz l0 l opt =>
      change HOL.SUBSET (sptree.domain (get_stack t))
        (sptree.domain (sptree.union
          (sptree.union (get_num_wordloc_alist l0) (get_num_wordloc_alist l)) (get_stack t)))
      apply sub_right

/- HOL4: ∀stack reachable. domain (get_stack stack) ⊆ domain reachable ⇒ ∀e. MEM e (enc_stack stack) ⇒ ... -/
theorem get_stack_enc_stack {α β : Type} : ∀ (stack : List (stack_frame α)) (reachable : HOL.num_map β),
    HOL.SUBSET (sptree.domain (get_stack stack)) (sptree.domain reachable) → ∀ e, e ∈ enc_stack stack →
      HOL.SUBSET (match dest_word_loc e with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY) (sptree.domain reachable) := by
  intro stack reachable hsub e he
  cases hd : dest_word_loc e with
  | none =>
      intro k hk
      change False at hk
      exact hk.elim
  | some n =>
      intro k hk
      have hkn : k = n := by simpa [HOL.INSERT, HOL.EMPTY] using hk
      subst k
      have left_union : ∀ (a b : HOL.num_set),
          HOL.SUBSET (sptree.domain a) (sptree.domain (sptree.union a b)) := by
        intro a b q hq
        rw [Aux.domain_iff] at hq ⊢
        obtain ⟨v,hv⟩ := hq
        exact ⟨v, by rw [Aux.lookup_union, hv]⟩
      have right_union : ∀ (a b : HOL.num_set),
          HOL.SUBSET (sptree.domain b) (sptree.domain (sptree.union a b)) := by
        intro a b q hq
        rw [Aux.domain_iff] at hq ⊢
        obtain ⟨v,hv⟩ := hq
        rw [Aux.lookup_union]
        cases hq0 : sptree.lookup q a <;> simp [hq0, hv]
      have tail_sub : ∀ (h : stack_frame α) (t : List (stack_frame α)),
          HOL.SUBSET (sptree.domain (get_stack t)) (sptree.domain (get_stack (h :: t))) := by
        intro h t q hq
        cases h with
        | StackFrame lsz l0 l opt =>
            exact right_union _ _ q hq
      have hloc : n ∈ sptree.domain (get_stack stack) := by
        induction stack with
        | nil => simp [enc_stack] at he
        | cons h t ih =>
            cases h with
            | StackFrame lsz l0 l opt =>
                simp only [enc_stack, List.mem_append] at he
                rcases he with he | he
                · have hpair : ∃ n0, word_loc.Loc n n0 ∈ l.map Prod.snd := by
                    cases e with
                    | Loc n1 a =>
                        have hn1 : n1 = n := by simpa [dest_word_loc] using hd
                        subst n1
                        exact ⟨a, he⟩
                    | Word w => simp [dest_word_loc] at hd
                  have hn : n ∈ sptree.domain (get_num_wordloc_alist l) :=
                    (get_num_wordloc_alist_thm n 0 l).1 hpair
                  exact left_union _ _ n (right_union _ _ n hn)
                · have htail := ih (fun q hq => hsub q (tail_sub (.StackFrame lsz l0 l opt) t q hq)) he
                  exact right_union _ _ n htail
      exact hsub n hloc

/-! The location sets as predicates on the state components. -/

theorem _root_.Aux.M13PartG.locals_iff {α : Type} (R : HOL.set Nat) (t : HOL.num_map (word_loc α)) :
    HOL.SUBSET (sptree.domain (get_locals t)) R ↔ Aux.M13PartG.okT R t := by
  constructor
  · intro h k v hv
    cases v with
    | Word w => trivial
    | Loc n i => exact h n ((domain_get_locals_lookup n t).2 ⟨k, i, hv⟩)
  · intro h n hn
    obtain ⟨k, i, hk⟩ := (domain_get_locals_lookup n t).1 hn
    exact h k _ hk

theorem _root_.Aux.M13PartG.store_iff {α : Type} (R : HOL.set Nat) (t : HOL.fmap store_name (word_loc α)) :
    HOL.SUBSET (sptree.domain (get_store t)) R ↔ Aux.M13PartG.okSt R t := by
  constructor
  · intro h k v hv
    cases v with
    | Word w => trivial
    | Loc n i => exact h n ((domain_get_store n t).2 ⟨k, i, hv⟩)
  · intro h n hn
    obtain ⟨k, i, hk⟩ := (domain_get_store n t).1 hn
    exact h k _ hk

theorem _root_.Aux.M13PartG.alist_iff {α : Type} (R : HOL.set Nat) (l : List (Nat × word_loc α)) :
    HOL.SUBSET (sptree.domain (get_num_wordloc_alist l)) R ↔ Aux.M13PartG.okL R l := by
  constructor
  · rintro h ⟨k, v⟩ hv
    cases v with
    | Word w => trivial
    | Loc n i =>
      exact h n ((get_num_wordloc_alist_thm n 0 l).1 ⟨i, List.mem_map.2 ⟨_, hv, rfl⟩⟩)
  · intro h n hn
    obtain ⟨i, hi⟩ := (get_num_wordloc_alist_thm n 0 l).2 hn
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hi
    have := h p hp
    rw [he] at this
    exact this

theorem _root_.Aux.M13PartG.stack_iff {α : Type} (R : HOL.set Nat) (l : List (stack_frame α)) :
    HOL.SUBSET (sptree.domain (get_stack l)) R ↔ Aux.M13PartG.okS R l := by
  induction l with
  | nil => exact ⟨fun _ f hf => (by cases hf), fun _ n hn => hn.elim⟩
  | cons f l ih =>
    obtain ⟨m, e0, e, o⟩ := f
    constructor
    · intro h g hg
      have h1 : ∀ n, sptree.domain (sptree.union (sptree.union (get_num_wordloc_alist e0)
        (get_num_wordloc_alist e)) (get_stack l)) n → R n := h
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨(Aux.M13PartG.alist_iff R e0).1 (fun n hn => h1 n (Aux.M13PartG.dom_union.2
          (Or.inl (Aux.M13PartG.dom_union.2 (Or.inl hn))))),
          (Aux.M13PartG.alist_iff R e).1 (fun n hn => h1 n (Aux.M13PartG.dom_union.2
          (Or.inl (Aux.M13PartG.dom_union.2 (Or.inr hn)))))⟩
      · exact ih.1 (fun n hn => h1 n (Aux.M13PartG.dom_union.2 (Or.inr hn))) g hg
    · intro h n hn
      obtain ⟨h1, h2⟩ := h _ (List.mem_cons_self ..)
      change sptree.domain (sptree.union (sptree.union (get_num_wordloc_alist e0)
        (get_num_wordloc_alist e)) (get_stack l)) n at hn
      rw [Aux.M13PartG.dom_union, Aux.M13PartG.dom_union] at hn
      rcases hn with (hn | hn) | hn
      · exact (Aux.M13PartG.alist_iff R e0).2 h1 n hn
      · exact (Aux.M13PartG.alist_iff R e).2 h2 n hn
      · exact ih.2 (fun g hg => h g (List.mem_cons_of_mem _ hg)) n hn

/- HOL4: ∀locs stack reachable new_stack. (...) ∧ dec_stack locs stack = SOME new_stack ⇒ domain (get_stack new_stack) ⊆ domain reachable -/
theorem get_stack_dec_stack {α β : Type} : ∀ (locs : List (word_loc α)) (stack new_stack : List (stack_frame α)) (reachable : HOL.num_map β),
    (∀ n n0, (.Loc n n0) ∈ locs → n ∈ sptree.domain reachable) ∧ HOL.SUBSET (sptree.domain (get_stack stack)) (sptree.domain reachable) ∧ dec_stack locs stack = some new_stack →
    HOL.SUBSET (sptree.domain (get_stack new_stack)) (sptree.domain reachable) := by
  rintro locs stack new_stack reachable ⟨h1, h2, h3⟩
  rw [Aux.M13PartG.stack_iff] at h2 ⊢
  refine Aux.M13PartG.okS_dec stack locs ?_ h2 h3
  intro y hy
  cases y with
  | Word w => trivial
  | Loc n i => exact h1 n i hy

/- HOL4: ∀mdom. FINITE mdom ⇒ FINITE {mem x | x ∈ mdom} -/
theorem FINITE_mdom_mem {α β : Type} (mdom : HOL.set α) (mem : α → β) :
    HOL.FINITE mdom → HOL.FINITE (HOL.IMAGE mem mdom) := by
  intro h
  obtain ⟨l, hl⟩ := (Aux.FINITE_iff mdom).1 h
  apply (Aux.FINITE_iff _).2
  refine ⟨l.map mem, ?_⟩
  intro y
  simp only [HOL.IMAGE, List.mem_map]
  constructor
  · rintro ⟨x, hy, hx⟩
    exact ⟨x, (hl x).1 hx, hy.symm⟩
  · rintro ⟨x, hy, hx⟩
    exact ⟨x, hx.symm, (hl x).2 hy⟩

/- HOL4: ∀mem mdom n. n ∈ domain (get_memory mem mdom) ⇔ ∃k n1. k ∈ mdom ∧ mem k = Loc n n1 -/
theorem domain_get_memory {α : Type} : ∀ (mem : HOL.word α → word_loc α) (mdom : HOL.set (HOL.word α)) (n : Nat),
    n ∈ sptree.domain (get_memory mem mdom) ↔ ∃ k n1, k ∈ mdom ∧ mem k = .Loc n n1 := by
  intro mem mdom n
  have fin := FINITE_mdom_mem mdom mem (Aux.M13PartG.finite_word mdom)
  refine (Aux.M13PartG.fold_dom _ _ _).trans ?_
  rw [Aux.M13PartG.mem_locs]
  constructor
  · rintro (h | ⟨v, h1, h2⟩)
    · exact h.elim
    · obtain ⟨i, rfl⟩ := (Aux.M13PartG.dest_some v n).1 h2
      obtain ⟨k, hk, hd⟩ := (Aux.M13PartG.mem_setlist fin _).1 h1
      exact ⟨k, i, hd, hk.symm⟩
  · rintro ⟨k, i, hd, h⟩
    exact Or.inr ⟨.Loc n i, (Aux.M13PartG.mem_setlist fin _).2 ⟨k, h.symm, hd⟩, rfl⟩

theorem _root_.Aux.M13PartG.memory_iff {α : Type} (R : HOL.set Nat) (mem : HOL.word α → word_loc α)
    (mdom : HOL.set (HOL.word α)) :
    HOL.SUBSET (sptree.domain (get_memory mem mdom)) R ↔ Aux.M13PartG.okM R mem mdom := by
  constructor
  · intro h a ha
    cases hv : mem a with
    | Word w => trivial
    | Loc n i => exact h n ((domain_get_memory mem mdom n).2 ⟨a, i, ha, hv⟩)
  · intro h n hn
    obtain ⟨k, i, hk, he⟩ := (domain_get_memory mem mdom n).1 hn
    have := h k hk
    rw [he] at this
    exact this

/- HOL4: ∀k v memory mdomain. domain (get_memory memory⦇k ↦ v⦈ mdomain) ⊆ ... -/
theorem get_memory_update {α : Type} : ∀ (k : HOL.word α) (v : word_loc α) (memory : HOL.word α → word_loc α) (mdomain : HOL.set (HOL.word α)),
    HOL.SUBSET (sptree.domain (get_memory (HOL.UPDATE k v memory) mdomain))
      (HOL.UNION (sptree.domain (get_memory memory mdomain)) (match dest_word_loc v with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY)) := by
  intro k v memory mdomain n hn
  obtain ⟨j, i, hd, hj⟩ := (domain_get_memory _ mdomain n).1 hn
  unfold HOL.UPDATE at hj
  split at hj
  · exact Or.inr (Aux.M13PartG.dest_set v n i hj)
  · exact Or.inl ((domain_get_memory memory mdomain n).2 ⟨j, i, hd, hj⟩)

/- HOL4: ∀s. domain (find_loc_state s) = domain (get_locals s.locals) ∪ domain (get_store s.store) ∪ domain (get_stack s.stack) ∪ domain (get_memory s.memory s.mdomain) -/
theorem domain_find_loc_state {α C F : Type} (s : state α C F) :
    sptree.domain (find_loc_state s) = HOL.UNION (HOL.UNION (HOL.UNION (sptree.domain (get_locals s.locals)) (sptree.domain (get_store s.store))) (sptree.domain (get_stack s.stack))) (sptree.domain (get_memory s.memory s.mdomain)) := by
  unfold find_loc_state
  funext k
  cases h1 : sptree.lookup k (get_locals s.locals) <;>
    cases h2 : sptree.lookup k (get_store s.store) <;>
    cases h3 : sptree.lookup k (get_stack s.stack) <;>
    cases h4 : sptree.lookup k (get_memory s.memory s.mdomain) <;>
    simp [Aux.domain_iff, Aux.lookup_union, HOL.UNION, h1, h2, h3, h4]

/- HOL4: ∀x y k v. LENGTH x = LENGTH y ⇒ ALOOKUP (ZIP (x,y)) k = SOME v ⇒ MEM v y -/
theorem ALOOKUP_ZIP_SUCCESS {α β : Type} : ∀ (x : List α) (y : List β) k v,
    x.length = y.length → HOL.ALOOKUP (x.zip y) k = some v → v ∈ y := by
  intro x
  induction x with
  | nil =>
      intro y k v hlen hlook
      cases y with
      | nil => exact False.elim (by simpa [HOL.ALOOKUP] using hlook)
      | cons b y => simp at hlen
  | cons a x ih =>
      intro y k v hlen hlook
      cases y with
      | nil => simp at hlen
      | cons b y =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, HOL.ALOOKUP] at hlook
          by_cases hk : a = k
          · simp [hk] at hlook
            subst v
            simp
          · have htail : HOL.ALOOKUP (x.zip y) k = some v := by simpa [hk] using hlook
            exact List.mem_cons_of_mem b (ih y k v hlen htail)

/- HOL4: ∀args s x y. get_vars args s = SOME x ∧ MEM y x ⇒ ∃n. lookup n s.locals = SOME y -/
theorem get_vars_locals {α C F : Type} : ∀ (args : List Nat) (s : state α C F) (x : List (word_loc α)) (y : word_loc α),
    get_vars args s = some x ∧ y ∈ x → ∃ n, sptree.lookup n s.locals = some y := by
  intro args
  induction args with
  | nil =>
      intro s x y h
      rcases h with ⟨hx, hy⟩
      simp [get_vars] at hx
      rw [hx] at hy
      simp at hy
  | cons a args ih =>
      intro s x y h
      simp only [get_vars] at h
      cases ha : get_var a s with
      | none => simp [ha] at h
      | some v =>
          cases ht : get_vars args s with
          | none => simp [ha, ht] at h
          | some xs =>
              simp [ha, ht] at h
              rcases h with ⟨hxy, hy⟩
              cases hxy
              have hy' : y = v ∨ y ∈ xs := by simpa using hy
              rcases hy' with hyeq | htail
              · subst y
                exact ⟨a, by simpa [get_var] using ha⟩
              · exact ih s xs y ⟨ht, htail⟩

/- HOL4: ∀args s x n n1. get_vars args s = SOME x ∧ MEM (Loc n n1) x ⇒ n ∈ domain (get_locals s.locals) -/
theorem get_vars_get_locals {α C F : Type} : ∀ (args : List Nat) (s : state α C F) (x : List (word_loc α)) (n n1 : Nat),
    get_vars args s = some x ∧ (.Loc n n1) ∈ x → n ∈ sptree.domain (get_locals s.locals) := by
  intro args s x n n1 h
  obtain ⟨k, hk⟩ := get_vars_locals args s x (.Loc n n1) h
  exact (domain_get_locals_lookup n s.locals).2 ⟨k, n1, hk⟩

/- HOL4: ∀args s x t. get_vars args s = SOME x ∧ x ≠ [] ∧ t = fromList2 x ⇒ domain (get_locals t) ⊆ domain (get_locals s.locals) -/
theorem get_locals_fromList2 {α C F : Type} : ∀ (args : List Nat) (s : state α C F) (x : List (word_loc α)) (t : HOL.num_map (word_loc α)),
    get_vars args s = some x ∧ x ≠ [] ∧ t = misc.fromList2 x → HOL.SUBSET (sptree.domain (get_locals t)) (sptree.domain (get_locals s.locals)) := by
  intro args s x t h
  rcases h with ⟨hvars, hx, rfl⟩
  intro n hn
  obtain ⟨k, n1, hk⟩ := (domain_get_locals_lookup n (misc.fromList2 x)).1 hn
  have hmem : (.Loc n n1) ∈ x := (misc.fromList2_value (e := .Loc n n1) x () ()).2 ⟨k, hk⟩
  obtain ⟨j, hj⟩ := get_vars_locals args s x (.Loc n n1) ⟨hvars, hmem⟩
  exact (domain_get_locals_lookup n s.locals).2 ⟨j, n1, hj⟩

/- HOL4: ∀x y ys. x ∈ domain (get_locals (fromList2 ys)) ⇒ x ∈ domain (get_locals (fromList2 (ys ++ [y]))) -/
theorem get_locals_fromList2_extension {α : Type} : ∀ (x : Nat) (y : word_loc α) (ys : List (word_loc α)),
    x ∈ sptree.domain (get_locals (misc.fromList2 ys)) → x ∈ sptree.domain (get_locals (misc.fromList2 (ys ++ [y]))) := by
  intro x y ys hx
  obtain ⟨k, n1, hk⟩ := (domain_get_locals_lookup x (misc.fromList2 ys)).1 hx
  have hm : (.Loc x n1) ∈ ys :=
    (misc.fromList2_value (e := .Loc x n1) ys () ()).2 ⟨k, hk⟩
  have hm' : (.Loc x n1) ∈ ys ++ [y] := by simp [hm]
  obtain ⟨k', hk'⟩ := (misc.fromList2_value (e := .Loc x n1) (ys ++ [y]) () ()).1 hm'
  exact (domain_get_locals_lookup x (misc.fromList2 (ys ++ [y]))).2 ⟨k', n1, hk'⟩

/- HOL4: ∀args s x xf t. get_vars args s = SOME x ∧ x ≠ [] ∧ xf = FRONT x ∧ t = fromList2 xf ⇒ domain (get_locals t) ⊆ domain (get_locals s.locals) -/
theorem get_locals_fromList2_FRONT {α C F : Type} : ∀ (args : List Nat) (s : state α C F) (x xf : List (word_loc α)) (t : HOL.num_map (word_loc α)),
    get_vars args s = some x ∧ x ≠ [] ∧ xf = HOL.FRONT x ∧ t = misc.fromList2 xf → HOL.SUBSET (sptree.domain (get_locals t)) (sptree.domain (get_locals s.locals)) := by
  intro args s x xf t h
  rcases h with ⟨hvars, hx, hxf, ht⟩
  subst xf
  subst t
  have hfront : ∀ (xs : List (word_loc α)) (z : word_loc α), z ∈ HOL.FRONT xs → z ∈ xs := by
    intro xs
    induction xs with
    | nil => simp [HOL.FRONT]
    | cons a xs ih =>
        cases xs with
        | nil => simp [HOL.FRONT]
        | cons b xs =>
            intro z hz
            simp only [HOL.FRONT, List.mem_cons] at hz ⊢
            exact hz.elim (fun h => Or.inl h) (fun h =>
              (List.mem_cons.mp (ih z h)).elim
                (fun hb => Or.inr (Or.inl hb))
                (fun htail => Or.inr (Or.inr htail)))
  intro n hn
  obtain ⟨k, n1, hk⟩ := (domain_get_locals_lookup n (misc.fromList2 (HOL.FRONT x))).1 hn
  have hmfront : (.Loc n n1) ∈ HOL.FRONT x :=
    (misc.fromList2_value (e := .Loc n n1) (HOL.FRONT x) () ()).2 ⟨k, hk⟩
  have hm : (.Loc n n1) ∈ x := hfront x _ hmfront
  obtain ⟨j, hj⟩ := get_vars_locals args s x (.Loc n n1) ⟨hvars, hm⟩
  exact (domain_get_locals_lookup n s.locals).2 ⟨j, n1, hj⟩

/- HOL4: ∀mem mdom reachable c r be. domain (get_memory mem mdom) ⊆ domain reachable ⇒ domain (get_memory (write_bytearray c r mem mdom be) mdom) ⊆ domain reachable -/
theorem get_memory_write_bytearray_lemma {α β : Type} : ∀ (mem : HOL.word α → word_loc α) (mdom : HOL.set (HOL.word α)) (reachable : HOL.num_map β) (c : HOL.word α) (r : List word8) (be : Prop),
    HOL.SUBSET (sptree.domain (get_memory mem mdom)) (sptree.domain reachable) → HOL.SUBSET (sptree.domain (get_memory (write_bytearray c r mem mdom be) mdom)) (sptree.domain reachable) := by
  intro mem mdom reachable c r be h
  rw [Aux.M13PartG.memory_iff] at h ⊢
  exact Aux.M13PartG.okM_bytes h r c

/- HOL4: ∀s dr locs opt lsz. domain (get_locals s.locals) ⊆ dr ∧ domain (get_stack s.stack) ⊆ dr ⇒ ... -/
theorem stack_list_rearrange_lemma {α C F β γ : Type} {n : HOL.num_map β} : ∀ (s : state α C F) (dr : HOL.set Nat) (locs : HOL.num_map γ) (opt : Option (Nat × Nat × Nat)) (lsz : Option Nat),
    HOL.SUBSET (sptree.domain (get_locals s.locals)) dr ∧ HOL.SUBSET (sptree.domain (get_stack s.stack)) dr →
    HOL.SUBSET (sptree.domain (get_stack (.StackFrame lsz (sptree.toAList (sptree.inter s.locals n))
      (list_rearrange (s.permute 0) (mllist.sort key_val_compare (sptree.toAList (sptree.inter s.locals locs)))) opt :: s.stack))) dr := by
  rintro s dr locs opt lsz ⟨h1, h2⟩
  rw [Aux.M13PartG.locals_iff] at h1
  rw [Aux.M13PartG.stack_iff] at h2 ⊢
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · refine ⟨Aux.M13PartG.okL_toAList (Aux.M13PartG.okT_inter _ h1), ?_⟩
    exact Aux.M13PartG.okL_perm ((Aux.M12PartC.list_rearrange_perm _ _).trans (Aux.sort_perm _ _))
      (Aux.M13PartG.okL_toAList (Aux.M13PartG.okT_inter _ h1))
  · exact h2 f hf

/- HOL4: ∀n reachable l. ALL_DISTINCT (MAP FST l) ⇒ (n ∈ domain reachable ∧ MEM n (MAP FST l) ⇔ MEM n (MAP FST (remove_word_code reachable l))) -/
theorem remove_word_code_thm_FST {α : Type} : ∀ (n : Nat) (reachable : HOL.num_set) (l : List (Nat × α)),
    HOL.ALL_DISTINCT (l.map Prod.fst) → (n ∈ sptree.domain reachable ∧ n ∈ l.map Prod.fst ↔ n ∈ (word_elim.remove_word_code reachable l).map Prod.fst) := by
  intro n reachable l hdist
  constructor
  · rintro ⟨hn, hmem⟩
    obtain ⟨p, hp, hpn⟩ := List.mem_map.1 hmem
    obtain ⟨k,v⟩ := p
    have hp' : (n,v) ∈ l := by
      rw [← hpn]
      exact hp
    have hpair := (remove_word_code_thm n reachable l hdist v).1 ⟨hn, hp'⟩
    exact List.mem_map.2 ⟨(n,v), hpair, rfl⟩
  · intro hmem
    obtain ⟨p, hp, hpn⟩ := List.mem_map.1 hmem
    obtain ⟨k,v⟩ := p
    have hp' : (n,v) ∈ word_elim.remove_word_code reachable l := by
      rw [← hpn]
      exact hp
    have hpair := (remove_word_code_thm n reachable l hdist v).2 hp'
    exact ⟨hpair.1, List.mem_map.2 ⟨(n,v), hpair.2, rfl⟩⟩

/- HOL4: ∀reachable l. MAP FST (FILTER (λx. IS_SOME (lookup (FST x) reachable)) l) = FILTER (λx. IS_SOME (lookup x reachable)) (MAP FST l) -/
theorem remove_word_code_MAP_FST_lemma {α : Type} (reachable : HOL.num_set) (l : List (Nat × α)) :
    (l.filter (fun x => (sptree.lookup x.1 reachable).isSome)).map Prod.fst =
      (l.map Prod.fst).filter (fun x => (sptree.lookup x reachable).isSome) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      by_cases h : (sptree.lookup x.1 reachable).isSome
      · simp [h, ih]
      · simp [h, ih]

/- HOL4: word_state_rel reachable s t ⇒ get_var v t = get_var v s -/
theorem word_state_rel_get_var {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (v : Nat) : word_state_rel reachable s t → get_var v t = get_var v s := by
  intro h
  simp [get_var, h.1]

/- HOL4: word_state_rel reachable s t ⇒ wordSem$get_store v t = wordSem$get_store v s -/
theorem word_state_rel_get_store {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (v : store_name) : word_state_rel reachable s t → wordSem.get_store v t = wordSem.get_store v s := by
  intro h
  simp [wordSem.get_store, h.2.2]

/- HOL4: word_state_rel reachable s t ⇒ get_vars vs t = get_vars vs s -/
theorem word_state_rel_get_vars {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (vs : List Nat) : word_state_rel reachable s t → get_vars vs t = get_vars vs s := by
  intro h
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [get_vars]
      rw [word_state_rel_get_var reachable s t v h, ih]

/- HOL4: word_state_rel reachable s t ∧ (...) ⊆ domain reachable ⇒ word_state_rel reachable (set_var n v s) (set_var n v t) -/
theorem word_state_rel_set_var {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (n : Nat) (v : word_loc α) :
    word_state_rel reachable s t ∧ HOL.SUBSET (match dest_word_loc v with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY) (sptree.domain reachable) → word_state_rel reachable (set_var n v s) (set_var n v t) := by
  rintro ⟨hrel, hv⟩
  rcases hrel with ⟨hloc,hfp,hstore,hstack,hmem,hdom,hsh,hperm,hcompile,horacle,hcb,hdb,hgc,hh,hclock,htd,hbe,hffi,hlsz,hmax,hlim,hsize,hcode,hfind,hptr,hrel⟩
  have oldfind : ∀ k, ((sptree.domain (get_locals s.locals) k ∨ sptree.domain (get_store s.store) k) ∨
      sptree.domain (get_stack s.stack) k) ∨ sptree.domain (get_memory s.memory s.mdomain) k →
      k ∈ sptree.domain reachable := by
    intro k hk
    apply hfind k
    rw [domain_find_loc_state]
    exact hk
  have hfind' : HOL.SUBSET (sptree.domain (find_loc_state (set_var n v s))) (sptree.domain reachable) := by
    rw [domain_find_loc_state]
    intro k hk
    simp only [HOL.UNION] at hk ⊢
    rcases hk with (((hkL | hkS) | hkT) | hkM)
    · rcases get_locals_insert (α := α) n v s.locals k hkL with hL | hL
      · exact oldfind k (Or.inl (Or.inl (Or.inl hL)))
      · exact hv k hL
    · have hS : sptree.domain (get_store s.store) k := by simpa [set_var] using hkS
      exact oldfind k (Or.inl (Or.inl (Or.inr hS)))
    · have hT : sptree.domain (get_stack s.stack) k := by simpa [set_var] using hkT
      exact oldfind k (Or.inl (Or.inr hT))
    · have hM : sptree.domain (get_memory s.memory s.mdomain) k := by simpa [set_var] using hkM
      exact oldfind k (Or.inr hM)
  have hfind_s : HOL.SUBSET (sptree.domain (find_loc_state ({s with locals := sptree.insert n v s.locals})))
      (sptree.domain reachable) := by simpa only [set_var] using hfind'
  simp [word_state_rel, set_var, hloc, hfp, hstore, hstack, hmem, hdom, hsh, hperm,
    hcompile, horacle, hcb, hdb, hgc, hh, hclock, htd, hbe, hffi, hlsz, hmax, hlim,
    hsize, hcode, hfind_s, hptr, hrel]

/- HOL4: word_state_rel reachable s t ⇒ word_state_rel reachable (set_var n (Word w) s) (set_var n (Word w) t) -/
theorem word_state_rel_set_var_word {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (n : Nat) (w : HOL.word α) :
    word_state_rel reachable s t → word_state_rel reachable (set_var n (.Word w) s) (set_var n (.Word w) t) := by
  intro h
  apply word_state_rel_set_var reachable s t n (.Word w)
  exact ⟨h, by intro x hx; simp [dest_word_loc, HOL.EMPTY] at hx⟩

/- HOL4: word_state_rel reachable s t ∧ BIGUNION (...) ⊆ domain reachable ∧ LENGTH l0 = LENGTH l ⇒ word_state_rel reachable (set_vars l0 l s) (set_vars l0 l t) -/
theorem word_state_rel_set_vars {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (l0 : List Nat) (l : List (word_loc α)) :
    word_state_rel reachable s t ∧ HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (l.map (fun x => match dest_word_loc x with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY)))) (sptree.domain reachable) ∧ l0.length = l.length →
    word_state_rel reachable (set_vars l0 l s) (set_vars l0 l t) := by
  revert l s t
  induction l0 with
  | nil =>
      intro t s l h
      rcases h with ⟨hrel, hbig, hlen⟩
      cases l with
      | nil => simpa [set_vars, sptree.alist_insert] using hrel
      | cons v vs => simp at hlen
  | cons n ns ih =>
      intro t s l h
      rcases h with ⟨hrel, hbig, hlen⟩
      cases l with
      | nil => simp at hlen
      | cons v vs =>
          have htail : ns.length = vs.length := by simpa using hlen
          have hv : HOL.SUBSET (match dest_word_loc v with | none => HOL.EMPTY | some k => HOL.INSERT k HOL.EMPTY)
              (sptree.domain reachable) := by
            intro k hk
            apply hbig
            simp only [HOL.BIGUNION, HOL.LIST_TO_SET, List.mem_map]
            exact ⟨match dest_word_loc v with | none => HOL.EMPTY | some k => HOL.INSERT k HOL.EMPTY,
              ⟨by simp, hk⟩⟩
          have hbig_tail : HOL.SUBSET
              (HOL.BIGUNION (HOL.LIST_TO_SET (vs.map (fun x => match dest_word_loc x with | none => HOL.EMPTY | some k => HOL.INSERT k HOL.EMPTY))))
              (sptree.domain reachable) := by
            intro k hk
            apply hbig
            simp only [HOL.BIGUNION, HOL.LIST_TO_SET] at hk ⊢
            rcases hk with ⟨u, hu, hku⟩
            exact ⟨u, by simp [hu], hku⟩
          have hrel_tail := ih t s vs ⟨hrel, hbig_tail, htail⟩
          apply word_state_rel_set_var reachable (set_vars ns vs t) (set_vars ns vs s) n v
          exact ⟨hrel_tail, hv⟩

/- HOL4: word_state_rel reachable s t ⇒ word_state_rel reachable (set_fp_var n v s) (set_fp_var n v t) -/
theorem word_state_rel_set_fp_var {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (n : Nat) (v : HOL.word64) :
    word_state_rel reachable s t → word_state_rel reachable (set_fp_var n v s) (set_fp_var n v t) := by
  intro h
  rcases h with ⟨hlocals,hfp,hstore,hstack,hmem,hdom,hsh,hperm,hcompile,horacle,hcb,hdb,hgc,hh,hclock,htd,hbe,hffi,hlsz,hmax,hlim,hsize,hcode,hfind,hptr,hrel⟩
  have hf : find_loc_state (set_fp_var n v s) = find_loc_state s := rfl
  simp [word_state_rel, set_fp_var, find_loc_state, hlocals, hfp, hstore, hstack, hmem, hdom, hsh, hperm, hcompile,
    horacle, hcb, hdb, hgc, hh, hclock, htd, hbe, hffi, hlsz, hmax, hlim, hsize, hcode, hf, hfind, hptr, hrel]
  simpa [find_loc_state] using hfind

/- HOL4: ∀s1 exp s2 reachable. word_state_rel reachable s1 s2 ⇒ word_exp s2 exp = word_exp s1 exp -/
theorem word_state_rel_word_exp {α C F : Type} (s1 s2 : state α C F) (exp : wordLang.exp) (reachable : HOL.num_set) :
    word_state_rel reachable s1 s2 → word_exp s2 exp = word_exp s1 exp := by
  intro h
  have hload : ∀ addr, mem_load addr s2 = mem_load addr s1 := by
    intro addr
    rcases h with ⟨_,_,_,_,hmem,hdom,_⟩
    simp [mem_load, hmem, hdom]
  let motive1 : wordLang.exp → Prop := fun e => word_exp s2 e = word_exp s1 e
  let motive2 : List wordLang.exp → Prop := fun es => es.map (word_exp s2) = es.map (word_exp s1)
  have heval : motive1 exp := by
    apply wordLang.exp.rec (motive_1 := motive1) (motive_2 := motive2)
    · intro i; simp [motive1, word_exp]
    · intro v; simpa [motive1, word_exp] using word_state_rel_get_var reachable s1 s2 v h
    · intro n; simpa [motive1, word_exp] using word_state_rel_get_store reachable s1 s2 n h
    · intro a ha
      simp only [motive1] at ha ⊢
      simp only [word_exp]
      rw [ha]
      cases hw : word_exp s1 a with
      | none => rfl
      | some w =>
          cases w with
          | Word w => simpa [hw] using hload w
          | Loc n m => rfl
    · intro op es hes
      simp only [motive1, motive2] at hes ⊢
      simp [word_exp, hes]
    · intro sh a b ha hb
      simp only [motive1] at ha hb ⊢
      simp [word_exp, ha, hb]
    · rfl
    · intro e es he hes
      simp only [motive1, motive2] at he hes ⊢
      simp [he, hes]
  exact heval

/- HOL4: word_state_rel reachable s t ⇒ mem_load addr t = mem_load addr s -/
theorem word_state_rel_mem_load {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (addr : HOL.word α) : word_state_rel reachable s t → mem_load addr t = mem_load addr s := by
  rintro ⟨hl,hfp,hstore,hstack,hmem,hdom,_⟩
  simp [mem_load, hmem, hdom]

/- HOL4: word_state_rel reachable s t ⇒ mem_load_32 s.memory s.mdomain s.be c = mem_load_32 t.memory t.mdomain t.be c -/
theorem word_state_rel_mem_load_32 {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (c : HOL.word α) :
    word_state_rel reachable s t → mem_load_32 s.memory s.mdomain s.be c = mem_load_32 t.memory t.mdomain t.be c := by
  rintro ⟨hl,hfp,hstore,hstack,hmem,hdom,hsh,hperm,hcompile,horacle,hcb,hdb,hgc,hh,hclock,htd,hbe,_⟩
  simp [hmem, hdom, hbe]

/- HOL4: word_state_rel reachable s t ⇒ get_fp_var v s = get_fp_var v t -/
theorem word_state_rel_get_fp_var {α C F : Type} (reachable : HOL.num_set) (s t : state α C F) (v : Nat) : word_state_rel reachable s t → get_fp_var v s = get_fp_var v t := by
  intro h
  simp [get_fp_var, h.2.1]

/- HOL4: ∀reg exp s reachable t. word_state_rel reachable s t ⇒ (assign reg exp s = NONE ⇔ assign reg exp t = NONE) -/
theorem word_state_rel_assign_NONE {α C F : Type} : ∀ (reg : Nat) (exp : wordLang.exp) (s : state α C F) (reachable : HOL.num_set) (t : state α C F),
    word_state_rel reachable s t → (assign reg exp s = none ↔ assign reg exp t = none) := by
  intro reg exp s reachable t h
  rw [assign, assign, word_state_rel_word_exp s t exp reachable h]
  cases hq : word_exp s exp <;> simp [hq]


/-! `word_state_rel` in terms of the location invariant, and code independence of the operations. -/

theorem _root_.Aux.M13PartG.find_iff {α C F : Type} (R : HOL.set Nat) (s : state α C F) :
    HOL.SUBSET (sptree.domain (find_loc_state s)) R ↔ Aux.M13PartG.Inv R s := by
  rw [domain_find_loc_state]
  constructor
  · intro h
    exact ⟨(Aux.M13PartG.locals_iff R _).1 (fun n hn => h n (Or.inl (Or.inl (Or.inl hn)))),
      (Aux.M13PartG.store_iff R _).1 (fun n hn => h n (Or.inl (Or.inl (Or.inr hn)))),
      (Aux.M13PartG.stack_iff R _).1 (fun n hn => h n (Or.inl (Or.inr hn))),
      (Aux.M13PartG.memory_iff R _ _).1 (fun n hn => h n (Or.inr hn))⟩
  · rintro h n (((hn | hn) | hn) | hn)
    · exact (Aux.M13PartG.locals_iff R _).2 h.loc n hn
    · exact (Aux.M13PartG.store_iff R _).2 h.sto n hn
    · exact (Aux.M13PartG.stack_iff R _).2 h.stk n hn
    · exact (Aux.M13PartG.memory_iff R _ _).2 h.mem n hn

theorem _root_.Aux.M13PartG.rel_elim {α C F : Type} {reachable : HOL.num_set} {s t : state α C F}
    (h : word_state_rel reachable s t) : ∃ c, t = Aux.M13PartG.wc c s ∧ code_rel reachable c s.code ∧
      Aux.M13PartG.Inv (sptree.domain reachable) s := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,hc,hf,h25,h26⟩
  refine ⟨t.code, ?_, hc, (Aux.M13PartG.find_iff _ s).1 hf⟩
  cases s; cases t
  dsimp only at *
  subst_vars
  rfl

theorem _root_.Aux.M13PartG.rel_intro {α C F : Type} {reachable : HOL.num_set} {s : state α C F}
    {c : HOL.num_map (Nat × wordLang.prog × metadata)} (hc : code_rel reachable c s.code)
    (hi : Aux.M13PartG.Inv (sptree.domain reachable) s) :
    word_state_rel reachable s (Aux.M13PartG.wc c s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hc, (Aux.M13PartG.find_iff _ s).2 hi, rfl, rfl⟩

theorem _root_.Aux.M13PartG.gcok_of {α : Type} (R : HOL.set Nat) (g : gc_fun_type α store_name)
    (h : gc_no_new_locs g) : Aux.M13PartG.gcok R g := by
  intro sta mem mdom sto wl mem1 sto1 sta1 h1 h2 k1 k2 k3
  obtain ⟨a1, a2, a3⟩ := h _ _ _ _ _ _ _ _ h1 h2
  exact ⟨(Aux.M13PartG.stack_iff R _).1 (fun n hn => (Aux.M13PartG.stack_iff R _).2 k1 n (a1 n hn)),
    (Aux.M13PartG.memory_iff R _ _).1 (fun n hn => (Aux.M13PartG.memory_iff R _ _).2 k2 n (a2 n hn)),
    (Aux.M13PartG.store_iff R _).1 (fun n hn => (Aux.M13PartG.store_iff R _).2 k3 n (a3 n hn))⟩

theorem _root_.Aux.M13PartG.okR_dest {α : Type} {R : HOL.set Nat} {r : Option (result α)}
    (h : Aux.M13PartG.okR R r) : HOL.SUBSET (dest_result_loc r) R := by
  intro n hn
  rcases r with _ | r
  · exact hn.elim
  · cases r with
    | Result v ys =>
      obtain ⟨u, hu, hn⟩ := hn
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      cases y with
      | Word w => exact hn.elim
      | Loc m i =>
        rcases hn with rfl | hn
        · exact h _ hy
        · exact hn.elim
    | Exception v w =>
      cases w with
      | Word w => exact hn.elim
      | Loc m i =>
        rcases hn with rfl | hn
        · exact h
        · exact hn.elim
    | _ => exact hn.elim

section
variable {α C F : Type} (c : HOL.num_map (Nat × wordLang.prog × metadata)) (s : state α C F)

theorem _root_.Aux.M13PartG.inst_wc (i : asm.inst) :
    inst i (Aux.M13PartG.wc c s) = (inst i s).map (Aux.M13PartG.wc c) := by
  rw [Aux.M12PartC.inst_form i s, Aux.M12PartC.inst_form i (Aux.M13PartG.wc c s), Option.map_map]
  rfl

theorem _root_.Aux.M13PartG.assign_wc (r : Nat) (e : wordLang.exp) :
    assign r e (Aux.M13PartG.wc c s) = (assign r e s).map (Aux.M13PartG.wc c) := by
  rw [Aux.M12PartC.assign_form r e s, Aux.M12PartC.assign_form r e (Aux.M13PartG.wc c s), Option.map_map]
  rfl

theorem _root_.Aux.M13PartG.gc_wc :
    gc (Aux.M13PartG.wc c s) = (gc s).map (Aux.M13PartG.wc c) := by
  rw [Aux.M12PartC.gc_form s, Aux.M12PartC.gc_form (Aux.M13PartG.wc c s), Option.map_map]
  rfl

theorem _root_.Aux.M13PartG.alloc_wc (w : HOL.word α) (n : wordLang.cutsets) :
    alloc w n (Aux.M13PartG.wc c s) = ((alloc w n s).1, Aux.M13PartG.wc c (alloc w n s).2) := by
  rw [Aux.M12PartC.alloc_form w n s, Aux.M12PartC.alloc_form w n (Aux.M13PartG.wc c s)]
  rfl

theorem _root_.Aux.M13PartG.jump_wc :
    jump_exc (Aux.M13PartG.wc c s) = (jump_exc s).map (fun q => (Aux.M13PartG.wc c q.1, q.2)) := by
  rw [Aux.M12PartC.jump_exc_form s, Aux.M12PartC.jump_exc_form (Aux.M13PartG.wc c s), Option.map_map]
  rfl

end

/-- Closure of the reachable labels under the references of the code. -/
theorem _root_.Aux.M13PartG.closed_of {reachable : HOL.num_set}
    {code1 : List (Nat × Nat × wordLang.prog × metadata)}
    (h : ∀ x y, spt_closure.is_adjacent (word_elim.analyse_word_code code1) x y →
      sptree.domain reachable x → sptree.domain reachable y) :
    ∀ k a q md, sptree.domain reachable k → sptree.lookup k (sptree.fromAList code1) = some (a,q,md) →
      ∀ n, sptree.domain (word_elim.find_word_ref q) n → sptree.domain reachable n := by
  intro k a q md hk hl n hn
  rw [Aux.lookup_fromAList] at hl
  obtain ⟨u, hu⟩ := (Aux.domain_iff _ _).1 hn
  exact h k n ⟨_, lookup_analyse_word_code code1 k a q md hl, hu⟩ hk

/- HOL4: ∀reachable s t i. word_state_rel reachable s t ⇒ (inst i s = NONE ⇔ inst i t = NONE) -/
theorem word_state_rel_inst_NONE {α C F : Type} : ∀ (reachable : HOL.num_set) (s t : state α C F) (i : asm.inst),
    word_state_rel reachable s t → (inst i s = none ↔ inst i t = none) := by
  intro reachable s t i h
  obtain ⟨c, rfl, _, _⟩ := Aux.M13PartG.rel_elim h
  rw [Aux.M13PartG.inst_wc c s i, Option.map_eq_none_iff]

/- HOL4: word_state_rel reachable s t ⇒ assign reg exp s = SOME s1 ∧ assign reg exp t = SOME t1 ⇒ word_state_rel reachable s1 t1 -/
theorem word_state_rel_assign_SOME {α C F : Type} (reachable : HOL.num_set) (s t s1 t1 : state α C F) (reg : Nat) (exp : wordLang.exp) :
    word_state_rel reachable s t → assign reg exp s = some s1 ∧ assign reg exp t = some t1 → word_state_rel reachable s1 t1 := by
  rintro h ⟨h1, h2⟩
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  rw [Aux.M13PartG.assign_wc, h1] at h2
  cases h2
  refine Aux.M13PartG.rel_intro ?_ (hi.assign h1)
  unfold assign at h1
  rw [Option.map_eq_some_iff] at h1
  obtain ⟨w, _, rfl⟩ := h1
  exact hc

/- HOL4: ∀reachable s t i s1 t1. word_state_rel reachable s t ⇒ inst i s = SOME s1 ∧ inst i t = SOME t1 ⇒ word_state_rel reachable s1 t1 -/
theorem word_state_rel_inst_SOME {α C F : Type} : ∀ (reachable : HOL.num_set) (s t s1 t1 : state α C F) (i : asm.inst),
    word_state_rel reachable s t → inst i s = some s1 ∧ inst i t = some t1 → word_state_rel reachable s1 t1 := by
  rintro reachable s t s1 t1 i h ⟨h1, h2⟩
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  rw [Aux.M13PartG.inst_wc, h1] at h2
  cases h2
  refine Aux.M13PartG.rel_intro ?_ (hi.inst h1)
  rw [Aux.M12PartC.inst_form, Option.map_eq_some_iff] at h1
  obtain ⟨w, _, rfl⟩ := h1
  exact hc

/- HOL4: ∀reachable s t. word_state_rel reachable s t ⇒ (pop_env s = NONE ⇔ pop_env t = NONE) -/
theorem word_state_rel_pop_env_NONE {α C F : Type} : ∀ (reachable : HOL.num_set) (s t : state α C F),
    word_state_rel reachable s t → (pop_env s = none ↔ pop_env t = none) := by
  intro reachable s t h
  rcases h with ⟨hloc,hfp,hstore,hstack,hmem,hdom,hsh,hperm,hcompile,horacle,hcb,hdb,hgc,hh,hclock,htd,hbe,hffi,hlsz,hmax,hlim,hsize,hcode,hfind,hptr,hrel⟩
  unfold pop_env
  rw [hstack]
  cases hs : s.stack with
  | nil => simp [hs]
  | cons head tail =>
      cases head with
      | StackFrame m e0 e hopt =>
          cases hopt <;> simp [hs]

/- HOL4: ∀reachable s t s1 l1 l2. word_state_rel reachable s t ⇒ pop_env s = SOME s1 ⇒ ∃t1. pop_env t = SOME t1 ∧ word_state_rel reachable s1 t1 -/
theorem word_state_rel_pop_env {α C F : Type} : ∀ (reachable : HOL.num_set) (s t s1 : state α C F) (l1 l2 : Nat),
    word_state_rel reachable s t → pop_env s = some s1 → ∃ t1, pop_env t = some t1 ∧ word_state_rel reachable s1 t1 := by
  intro reachable s t s1 l1 l2 h h1
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  refine ⟨Aux.M13PartG.wc c s1, by rw [Aux.M13PartG.wc_pop, h1]; rfl, ?_⟩
  refine Aux.M13PartG.rel_intro ?_ (hi.pop h1)
  obtain ⟨⟨m, e0, e, o⟩, xs, _, rfl⟩ := Aux.M12PartC.pop_inv h1
  exact hc

/- HOL4: ∀reachable s t s1 l1 l2. word_state_rel reachable s t ⇒ jump_exc s = SOME (s1,l1,l2) ⇒ ∃t1. jump_exc t = SOME (t1,l1,l2) ∧ word_state_rel reachable s1 t1 -/
theorem word_state_rel_jump_exc {α C F : Type} : ∀ (reachable : HOL.num_set) (s t s1 : state α C F) (l1 l2 : Nat),
    word_state_rel reachable s t → jump_exc s = some (s1,l1,l2) → ∃ t1, jump_exc t = some (t1,l1,l2) ∧ word_state_rel reachable s1 t1 := by
  intro reachable s t s1 l1 l2 h h1
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  refine ⟨Aux.M13PartG.wc c s1, by rw [Aux.M13PartG.jump_wc, h1]; rfl, ?_⟩
  refine Aux.M13PartG.rel_intro ?_ (hi.jump h1)
  rw [Aux.M12PartC.jump_exc_form, Option.map_eq_some_iff] at h1
  obtain ⟨w, _, h1⟩ := h1
  have h2 := congrArg (fun q => q.1.code) h1
  dsimp only at h2
  rw [← h2]
  exact hc

/- HOL4: ∀reachable s t s1. word_state_rel reachable s t ∧ gc_no_new_locs s.gc_fun ⇒ gc s = SOME s1 ⇒ ∃t1. gc t = SOME t1 ∧ word_state_rel reachable s1 t1 -/
theorem word_state_rel_gc {α C F : Type} : ∀ (reachable : HOL.num_set) (s t s1 : state α C F),
    word_state_rel reachable s t ∧ gc_no_new_locs s.gc_fun → gc s = some s1 → ∃ t1, gc t = some t1 ∧ word_state_rel reachable s1 t1 := by
  rintro reachable s t s1 ⟨h, hg⟩ h1
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  refine ⟨Aux.M13PartG.wc c s1, by rw [Aux.M13PartG.gc_wc, h1]; rfl, ?_⟩
  refine Aux.M13PartG.rel_intro ?_ (hi.gc (Aux.M13PartG.gcok_of _ _ hg) h1)
  rw [Aux.M12PartC.gc_form, Option.map_eq_some_iff] at h1
  obtain ⟨w, _, rfl⟩ := h1
  exact hc

/- HOL4: ∀reachable s t res c n s1. word_state_rel reachable s t ∧ res ≠ SOME Error ∧ gc_no_new_locs s.gc_fun ⇒ alloc c n s = (res,s1) ⇒ ∃t1. alloc c n t = (res,t1) ∧ word_state_rel reachable s1 t1 ∧ dest_result_loc res ⊆ domain reachable -/
theorem word_state_rel_alloc {α C F : Type} : ∀ (reachable : HOL.num_set) (s t s1 : state α C F) (res : Option (result α)) (c : HOL.word α) (n : wordLang.cutsets),
    word_state_rel reachable s t ∧ res ≠ some .Error ∧ gc_no_new_locs s.gc_fun → alloc c n s = (res,s1) →
    ∃ t1, alloc c n t = (res,t1) ∧ word_state_rel reachable s1 t1 ∧ HOL.SUBSET (dest_result_loc res) (sptree.domain reachable) := by
  rintro reachable s t s1 res w n ⟨h, _, hg⟩ h1
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  obtain ⟨i1, i2⟩ := hi.alloc (Aux.M13PartG.gcok_of _ _ hg) w n
  have hcode : (alloc w n s).2.code = s.code := by
    rw [Aux.M12PartC.alloc_form]; rfl
  rw [h1] at i1 i2 hcode
  refine ⟨Aux.M13PartG.wc c s1, by rw [Aux.M13PartG.alloc_wc, h1], ?_, Aux.M13PartG.okR_dest i2⟩
  refine Aux.M13PartG.rel_intro ?_ i1
  rw [hcode]
  exact hc

/- HOL4: ∀words a c m k l1 l2. const_writes a c words m k = Loc l1 l2 ⇒ m k = Loc l1 l2 -/
theorem const_writes_eq_Loc {α : Type} : ∀ (words : List (Prop × HOL.word α)) (a c : HOL.word α) (m : HOL.word α → word_loc α) (k l1 l2 : Nat),
    const_writes a c words m k = .Loc l1 l2 → m k = .Loc l1 l2 := by
  intro words
  induction words with
  | nil => intro a c m k l1 l2 h; exact h
  | cons w words ih =>
      intro a c m k l1 l2 h
      unfold const_writes at h
      by_cases hk : a = k
      · have hh := ih (a + HOL.bytes_in_word) c (HOL.UPDATE a (.Word (if w.1 then w.2 + c else w.2)) m) k l1 l2 h
        exfalso
        rw [HOL.UPDATE] at hh
        split at hh <;> simp_all
      · simp [HOL.UPDATE, hk] at h
        have hh := ih (a + HOL.bytes_in_word) c (HOL.UPDATE a (.Word (if w.1 then w.2 + c else w.2)) m) k l1 l2 h
        rw [HOL.UPDATE] at hh
        split at hh <;> simp_all

/- HOL4: push_env env handler s = (let ... in s with ...) -/
theorem push_env_def2 {α C F : Type} (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (handler : Option (Nat × wordLang.prog × Nat × Nat)) (s : state α C F) :
    push_env env handler s =
      let l0 := sptree.toAList env.1
      let lp := env_to_list env.2 s.permute
      let h := handler.map (fun x => (s.handler, x.2.2.1, x.2.2.2))
      let stack := .StackFrame s.locals_size l0 lp.1 h :: s.stack
      { { { {s with stack := stack} with stack_max := HOL.OPTION_MAP2 max s.stack_max (stack_size stack)} with permute := lp.2} with
        handler := match h with | none => s.handler | some _ => s.stack.length} := by
  cases handler <;> simp [push_env]

/- HOL4: domain (get_locals (inter a b)) ⊆ domain (get_locals a) -/
theorem get_locals_inter_subset {α β : Type} (a : HOL.num_map (word_loc α)) (b : HOL.num_map β) :
    HOL.SUBSET (sptree.domain (get_locals (sptree.inter a b))) (sptree.domain (get_locals a)) := by
  intro n hn
  obtain ⟨k, n1, hk⟩ := (domain_get_locals_lookup n (sptree.inter a b)).1 hn
  rw [Aux.lookup_inter] at hk
  cases hb : sptree.lookup k b with
  | none => simp [hb] at hk
  | some v =>
      have ha : sptree.lookup k a = some (.Loc n n1) := by simpa [hb] using hk
      exact (domain_get_locals_lookup n a).2 ⟨k, n1, ha⟩

/- HOL4: ∀program state result new_state reachable removed_state. ... ⇒ ∃s. evaluate (program,removed_state) = (result,s) ∧ word_state_rel reachable new_state s ∧ dest_result_loc result ⊆ domain reachable -/
theorem word_removal_lemma {α C F : Type} : ∀ (program : wordLang.prog) (st new_state removed_state : state α C F) (result : Option (result α)) (reachable : HOL.num_set),
    evaluate (program,st) = (result,new_state) ∧ result ≠ some .Error ∧ word_state_rel reachable st removed_state ∧ gc_no_new_locs st.gc_fun ∧
    no_install program ∧ no_install_code st.code ∧ no_install_code removed_state.code ∧ HOL.SUBSET (sptree.domain (word_elim.find_word_ref program)) (sptree.domain reachable) ∧ code_closed reachable st.code →
    ∃ s, evaluate (program,removed_state) = (result,s) ∧ word_state_rel reachable new_state s ∧ HOL.SUBSET (dest_result_loc result) (sptree.domain reachable) := by
  rintro p s s1 t res reachable ⟨h1, _, h, hg, hp, hn, _, hr, code1, hcode, hcl⟩
  obtain ⟨c, rfl, hc, hi⟩ := Aux.M13PartG.rel_elim h
  have hk : Aux.M13PartG.CodeOk (sptree.domain reachable) c s.code s.gc_fun := by
    refine ⟨Aux.M13PartG.gcok_of _ _ hg, ?_, hn, fun k hk => (hc k hk).symm⟩
    rw [hcode]
    exact Aux.M13PartG.closed_of
      (fun x y hxy hx => hcl x y hx (HOL.RTC.step _ _ _ hxy (HOL.RTC.refl _)))
  have hs : s1.code = s.code := by
    have := Aux.M12PartC.no_install_all p s hp hn
    rw [h1] at this
    exact this
  obtain ⟨e, i1, i2⟩ := Aux.M13PartG.sim_all c p s hp hr hk hi
  rw [h1] at e i1 i2
  refine ⟨Aux.M13PartG.wc c s1, e, Aux.M13PartG.rel_intro ?_ i1, Aux.M13PartG.okR_dest i2⟩
  rw [hs]
  exact hc

/- HOL4: ∀start state result new_state r reachable code1. evaluate (Call NONE (SOME start) [0] NONE,state) = ... -/
theorem word_removal_thm {α C F : Type} : ∀ (start : Nat) (st new_state : state α C F) (result : Option (result α)) (r : Nat) (reachable : HOL.num_set) (code1 : List (Nat × Nat × wordLang.prog × metadata)),
    evaluate (.Call none (some start) [0] none, st) = (result,new_state) ∧ result ≠ some .Error ∧ st.code = sptree.fromAList code1 ∧
    HOL.SUBSET (sptree.domain (find_loc_state st)) (sptree.domain reachable) ∧ gc_no_new_locs st.gc_fun ∧ reachable = spt_closure.closure_spt (sptree.insert start () HOL.LN) (word_elim.analyse_word_code code1) ∧
    HOL.ALL_DISTINCT (code1.map Prod.fst) ∧ no_install_code st.code → ∃ s, evaluate (.Call none (some start) [0] none, {st with code := sptree.fromAList (word_elim.remove_word_code reachable code1)}) = (result,s) := by
  rintro start s s1 res r reachable code1 ⟨h1, _, hcode, hf, hg, hreach, _, hn⟩
  obtain ⟨g1, g2⟩ := Aux.M13PartG.closure_ok (sptree.insert start () HOL.LN)
    (word_elim.analyse_word_code code1)
  rw [← hreach] at g1 g2
  have hp : no_install (.Call none (some start) [0] none) := by
    unfold no_install
    rw [not_created_subprogs.eq_def]
    dsimp only
    exact ⟨(fun h => by cases h), trivial, trivial⟩
  have hr : ∀ n, sptree.domain (word_elim.find_word_ref (.Call none (some start) [0] none)) n →
      sptree.domain reachable n := by
    intro n hn
    rw [word_elim.find_word_ref.eq_def] at hn
    dsimp only at hn
    rcases Aux.M13PartG.dom_union.1 hn with hn | hn
    · exact g1 n hn
    · exact hn.elim
  have hk : Aux.M13PartG.CodeOk (sptree.domain reachable)
      (sptree.fromAList (word_elim.remove_word_code reachable code1)) s.code s.gc_fun := by
    refine ⟨Aux.M13PartG.gcok_of _ _ hg, ?_, hn, ?_⟩
    · rw [hcode]
      refine Aux.M13PartG.closed_of ?_
      rintro x y ⟨a, h2, h3⟩ hx
      exact g2 x a y hx h2 ((Aux.domain_iff _ _).2 ⟨_, h3⟩)
    · intro k hk
      obtain ⟨u, hu⟩ := (Aux.domain_iff _ _).1 hk
      rw [hcode, Aux.lookup_fromAList, Aux.lookup_fromAList]
      exact (Aux.M13PartG.alookup_filter (fun k => (sptree.lookup k reachable).isSome) k
        (by show (sptree.lookup k reachable).isSome = true
            rw [hu]; rfl) code1).symm
  obtain ⟨e, _, _⟩ := Aux.M13PartG.sim_all _ _ s hp hr hk ((Aux.M13PartG.find_iff _ s).1 hf)
  rw [h1] at e
  exact ⟨_, e⟩

end word_elimProof
