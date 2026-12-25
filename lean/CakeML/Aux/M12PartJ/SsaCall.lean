import CakeML.Aux.M12PartJ.SsaAlloc

/-! The SSA translation of calls. -/

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc reg_alloc wordProps
set_option pp.structureInstances false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 3

/-- `SSim` at one pair of states. -/
def At {α C F : Type} (lt : loops) (p : wordLang.prog) (s : state α C F) (tp : wordLang.prog × state α C F)
    (ssa' : HOL.num_map Nat) (na' : Nat) : Prop :=
  ∃ q, (evaluate (p,{s with permute := q})).1 = some .Error ∨
    ∃ l' q', evaluate tp = ((evaluate (p,{s with permute := q})).1,
        {(evaluate (p,{s with permute := q})).2 with locals := l', permute := q'}) ∧
      post lt (evaluate (p,{s with permute := q})).1 ssa' na' (evaluate (p,{s with permute := q})).2.locals l'

theorem at_step {α C F : Type} {lt : loops} {p P : wordLang.prog} {s st : state α C F} {tp TP : wordLang.prog × state α C F}
    {ssa' : HOL.num_map Nat} {na' : Nat} (h : At lt p s tp ssa' na')
    (h1 : ∀ q, ∃ Q, evaluate (P,{st with permute := Q}) = evaluate (p,{s with permute := q}))
    (h2 : evaluate TP = evaluate tp) : At lt P st TP ssa' na' := by
  obtain ⟨q,h⟩ := h
  obtain ⟨Q,hQ⟩ := h1 q
  refine ⟨Q,?_⟩
  rw [hQ,h2]
  exact h

theorem at_same {α C F : Type} {lt : loops} {p : wordLang.prog} {s : state α C F} {tp : wordLang.prog × state α C F}
    {ssa' : HOL.num_map Nat} {na' : Nat} (q : Nat → Nat → Nat) {r : result α} {v : state α C F}
    (h1 : evaluate (p,{s with permute := q}) = (some r,v)) (l' : HOL.num_map (word_loc α)) (q' : Nat → Nat → Nat)
    (h2 : evaluate tp = (some r,{v with locals := l', permute := q'})) (h3 : v.locals = l')
    (h4 : (∃ a b, r = .Result a b) ∨ (∃ a b, r = .Exception a b) ∨ r = .TimeOut ∨
            r = .NotEnoughSpace ∨ ∃ a, r = .FinalFFI a) : At lt p s tp ssa' na' := by
  refine ⟨q,Or.inr ⟨l',q',?_,?_⟩⟩
  · rw [h1,h2]
  · rw [h1]
    rcases h4 with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩ | rfl | rfl | ⟨a,rfl⟩ <;> exact h3

/-- How a handler goes on after the callee: the cut-set variables are back, and values are passed in registers. -/
def Back (α C F : Type) (lt : loops) (ssa : HOL.num_map Nat) (na : Nat) (names : wordLang.cutsets) (ns regs : List Nat)
    (p p' : wordLang.prog) (ssa' : HOL.num_map Nat) (na' : Nat) : Prop :=
  ∀ (src l : HOL.num_map (word_loc α)), slr (smov ssa na names).2.2 (smov ssa na names).2.1 src l →
    (∀ x ∈ cutls names, ∃ v, sptree.lookup x src = some v) →
    ∀ (s : state α C F) (t : HOL.num_map (word_loc α)) (p0 : Nat → Nat → Nat) (xs : List (word_loc α)),
      (∀ x, (∃ v, sptree.lookup x s.locals = some v) ↔ x ∈ cutls names) →
      under (option_lookup (smov ssa na names).2.1) s.locals t → ns.length = xs.length →
      At lt p (set_vars ns xs s) (p',{s with locals := sptree.alist_insert regs xs t, permute := p0}) ssa' na'

theorem back_sim {α C F : Type} (K : Facts α C F) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (ha : na % 4 = 1) (names : wordLang.cutsets) (ns : List Nat) (hns : ∀ x ∈ ns, x < na)
    (hd : ns.Nodup) (nb : Nat) (hnb : (rmov ssa na names).2.2 ≤ nb) (hnb4 : nb % 4 = 1)
    {p p' : wordLang.prog} {ssaF : HOL.num_map Nat} {nF : Nat}
    (hp : SSim α C F lt p p' (list_next_var_rename ns (rmov ssa na names).2.1 nb).2.1
      (list_next_var_rename ns (rmov ssa na names).2.1 nb).2.2 ssaF nF) :
    Back α C F lt ssa na names ns (ns.mapIdx fun i _ => 2*(i+1)) p
      (.Seq (rmov ssa na names).1 (.Seq (.Move 1 ((list_next_var_rename ns (rmov ssa na names).2.1 nb).1.zip
        (ns.mapIdx fun i _ => 2*(i+1)))) p')) ssaF nF := by
  intro src l hl hin s t p0 xs hdom hu hlen
  obtain ⟨m1,m2,m3,m4⟩ := save_names K hm ha names
  obtain ⟨m5,m6,m7⟩ := restore_names K hm ha names
  let regs := ns.mapIdx fun i _ => 2*(i+1)
  let t0 := sptree.alist_insert regs xs t
  have hu0 : under (option_lookup (smov ssa na names).2.1) s.locals t0 := by
    intro x v hv
    obtain ⟨w,hw⟩ := hin x ((hdom x).mp ⟨v,hv⟩)
    refine (alist_notin regs xs t _ (fun hh => ?_)).trans (hu x v hv)
    exact (slr_opt hl m1 hw).1 (conv_even 1 _ _ hh).1
  obtain ⟨l3,e1,r1,h3⟩ := restore_run K {s with permute := p0} hm ha names hin hl hdom hu0
  have hrl : regs.length = xs.length := by simp only [regs,List.length_mapIdx,hlen]
  have g1 : get_vars regs {s with permute := p0, locals := l3} = some xs := by
    rw [get_vars_congr regs _ {s with permute := p0, locals := t0} (fun x hx => h3 x (conv_even 1 _ _ hx).1)]
    exact get_alist regs xs t {s with permute := p0} (conv_nodup 1 _) hrl
  generalize hr : list_next_var_rename ns (rmov ssa na names).2.1 nb = r at hp ⊢
  obtain ⟨ys,ssa1,n1⟩ := r
  obtain ⟨k1,k2,_⟩ := K.list1 _ _ _ _ _ _ hr
  have hyl : ys.length = ns.length := by rw [k2]; simp
  have r2 := K.list ns _ nb s.locals l3 ys ssa1 n1 xs
    ⟨hr,slr_more r1 hnb,smo_more m5 hnb,hlen,(Aux.EVERY_iff _ _).mpr (fun x hx => by have := hns x hx; omega),
      (Aux.ALL_DISTINCT_iff _).mpr hd,by unfold is_phy_var; omega⟩
  have e2 : evaluate (.Move 1 (ys.zip regs),{s with permute := p0, locals := l3}) =
      (none,{s with permute := p0, locals := sptree.alist_insert ys xs l3}) :=
    move_eq 1 ys regs {s with permute := p0, locals := l3} xs ((Aux.ALL_DISTINCT_iff _).mp k1) (by rw [hrl,hyl,hlen]) g1
  refine at_step (hp (set_vars ns xs s) (sptree.alist_insert ys xs l3) p0 r2) (fun q => ⟨q,rfl⟩) ?_
  exact (seq_none_loc (s := {s with permute := p0, locals := t0}) _ e1).trans (seq_none_loc (s := {s with permute := p0, locals := l3}) _ e2)

theorem back_cons {α C F : Type} {lt : loops} {ssa : HOL.num_map Nat} {na : Nat} {names : wordLang.cutsets} {ns regs : List Nat}
    {p p' c : wordLang.prog} {ssa1 ssa2 : HOL.num_map Nat} {n1 n2 : Nat}
    (hp : Back α C F lt ssa na names ns regs p p' ssa1 n1)
    (hc : ∀ st cst : state α C F, slr n1 ssa1 st.locals cst.locals →
      (evaluate (c,cst)).1 = none ∧ slr n2 ssa2 st.locals (evaluate (c,cst)).2.locals ∧ wrel cst (evaluate (c,cst)).2) :
    Back α C F lt ssa na names ns regs p (.Seq p' c) ssa2 n2 := by
  intro src l hl hin s t p0 xs hdom hu hlen
  obtain ⟨q1,h⟩ := hp src l hl hin s t p0 xs hdom hu hlen
  refine ⟨q1,?_⟩
  rcases h with h | ⟨l1,q1',h2,h3⟩
  · exact Or.inl h
  generalize evaluate (p,{set_vars ns xs s with permute := q1}) = e at h2 h3 ⊢
  obtain ⟨r,u⟩ := e
  refine Or.inr ?_
  rw [seq_ev,h2]
  dsimp only at h2 h3 ⊢
  cases r with
  | some r => exact ⟨l1,q1',rfl,post_res h3⟩
  | none =>
    rw [if_pos rfl]
    obtain ⟨h4,h5,h6⟩ := hc u {u with locals := l1, permute := q1'} h3
    exact ⟨_,(evaluate (c,{u with locals := l1, permute := q1'})).2.permute,Prod.ext h4 (wrel_eq h6),h5⟩

/-! ### Tail calls -/

theorem ssim_call_none {α C F : Type} (bits : Nat) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (dest : Option Nat) (args : List Nat) (h : Option (Nat × wordLang.prog × Nat × Nat)) :
    SSim α C F lt (.Call none dest args h) (ssa_cc_trans bits (.Call none dest args h) ssa na lt).1 ssa na ssa na := by
  apply ssim_stop
  intro st l hl r rst h1 he
  rw [evaluate] at h1
  split at h1
  case h_1 => cases h1; exact absurd rfl he
  rename_i xs hx
  split at h1
  case isTrue => cases h1; exact absurd rfl he
  rename_i hb
  split at h1
  case h_1 => cases h1; exact absurd rfl he
  rename_i args1 callee ss hf
  dsimp only at h1
  split at h1
  case isFalse => cases h1; exact absurd rfl he
  rename_i hn
  have hlen := get_vars_len _ _ _ hx
  let regs := (args.map (option_lookup ssa)).mapIdx fun i _ => 2*(i+0)
  have hg := slr_vars st {st with locals := l} (fun x v hx => slr_get hl hx) _ _ hx
  have e1 : evaluate (.Move 1 (regs.zip (args.map (option_lookup ssa))),{st with locals := l}) =
      (none,{st with locals := sptree.alist_insert regs xs l}) :=
    move_eq 1 _ _ {st with locals := l} xs (conv_nodup 0 _) (by simp [regs]) hg
  have g1 := get_alist regs xs l st (conv_nodup 0 _) (by simp [regs,hlen])
  have hb' : ¬ bad_dest_args dest regs := by
    rintro ⟨h1,h2⟩
    refine hb ⟨h1,?_⟩
    have := congrArg List.length h2
    simp only [regs,List.length_mapIdx,List.length_map,List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this
  have ht : evaluate ((ssa_cc_trans bits (.Call none dest args h) ssa na lt).1,{st with locals := l}) =
      evaluate (.Call none dest regs h,{st with locals := sptree.alist_insert regs xs l}) :=
    seq_none_loc (s := {st with locals := l}) _ e1
  rw [ht,evaluate,g1]
  dsimp only
  rw [if_neg hb',hf]
  dsimp only
  rw [if_pos hn]
  split at h1
  next hz =>
    rw [if_pos hz]
    cases h1
    exact ⟨rfl,Or.inr (Or.inr (Or.inl rfl))⟩
  next hz =>
    rw [if_neg hz]
    have hc : call_env args1 ss (dec_clock {st with locals := sptree.alist_insert regs xs l}) = call_env args1 ss (dec_clock st) := rfl
    rw [hc]
    refine ⟨h1,?_⟩
    generalize evaluate (callee,call_env args1 ss (dec_clock st)) = e at h1
    obtain ⟨r1,u⟩ := e
    dsimp only at h1
    split at h1
    next => cases h1; exact absurd rfl he
    next hbr =>
      cases h1
      cases r with
      | none => exact absurd trivial hbr
      | some r => cases r with
        | Result a b => exact Or.inl ⟨_,_,rfl⟩
        | Exception a b => exact Or.inr (Or.inl ⟨_,_,rfl⟩)
        | Break n => exact absurd trivial hbr
        | Continue n => exact absurd trivial hbr
        | TimeOut => exact Or.inr (Or.inr (Or.inl rfl))
        | NotEnoughSpace => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | FinalFFI a => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,rfl⟩)))
        | Error => exact absurd rfl he

/-! ### Calls that return -/

theorem pop_frame {α C F : Type} (v : state α C F) {n : Option Nat} {a m : List (Nat × word_loc α)}
    {o : Option (Nat × Nat × Nat)} {r : List (stack_frame α)} (h : v.stack = .StackFrame n a m o :: r) :
    pop_env v = some {v with locals := frame_env a m, stack := r, locals_size := n,
                              handler := match (generalizing := false) o with | none => v.handler | some q => q.1} := by
  unfold pop_env
  rw [h]
  cases o <;> rfl

theorem apply_ne {β : Type} (f : Nat → Nat) (n : HOL.num_map β) (h : sptree.domain n ≠ HOL.EMPTY) :
    sptree.domain (apply_nummap_key f n) ≠ HOL.EMPTY := by
  intro he
  apply h
  funext x
  apply propext
  refine ⟨fun hx => ?_,False.elim⟩
  obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hx
  have hm := Aux.M12PartA.lookup_mem_alist n x v hv
  have : sptree.domain (apply_nummap_key f n) (f x) := by
    rw [Aux.domain_iff,apply_nummap_key,Aux.lookup_fromAList,alookup_keys,List.map_map,List.mem_map]
    exact ⟨(x,v),hm,rfl⟩
  rw [he] at this
  exact this

/-- A permutation for a pushed frame, followed by one for the rest of the run. -/
def scons (p : Nat → Nat) (q : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => p
  | n+1 => q n

theorem push_scons {α C F : Type} (e : HOL.num_map (word_loc α) × HOL.num_map (word_loc α))
    (b : Option (Nat × wordLang.prog × Nat × Nat)) (u : state α C F) (perm q : Nat → Nat → Nat) :
    push_env e b {u with permute := scons (perm 0) q} = {push_env e b {u with permute := perm} with permute := q} := rfl

theorem lastn_all {β : Type} (x : β) (xs : List β) : HOL.LASTN (xs.length+1) (x :: xs) = x :: xs :=
  LASTN_LENGTH_cond _ _ (by simp)

theorem lastn_tail {β : Type} (x : β) (xs : List β) (n : Nat) (h : n ≤ xs.length) :
    HOL.LASTN n (x :: xs) = HOL.LASTN n xs := by
  unfold HOL.LASTN
  rw [List.reverse_cons,List.take_append_of_le_length (by simpa using h)]

theorem stack_same {α : Type} {u v w : List (stack_frame α)} (h1 : s_key_eq v u) (h2 : s_key_eq u w) (h3 : s_val_eq v w) :
    w = v := (s_val_and_key_eq _ _ ⟨h3,s_key_eq_trans _ _ _ ⟨h1,h2⟩⟩).symm

theorem ssim_call {α C F : Type} (K : Facts α C F) {lt : loops} {ssa : HOL.num_map Nat} {na : Nat}
    (hm : smo na ssa) (ha : na % 4 = 1) (rets : List Nat) (names : wordLang.cutsets) (rh rh' : wordLang.prog) (l1 l2 : Nat)
    (dest : Option Nat) (args : List Nat) (h h' : Option (Nat × wordLang.prog × Nat × Nat)) (ssaF : HOL.num_map Nat) (nF : Nat)
    (hret : rets.Nodup → Back α C F lt ssa na names rets (rets.mapIdx fun i _ => 2*(i+1)) rh rh' ssaF nF)
    (hexc : match h, h' with
      | none, none => True
      | some (n,hp,a,b), some (n',hp',a',b') => n' = 2 ∧ a' = a ∧ b' = b ∧ Back α C F lt ssa na names [n] [2] hp hp' ssaF nF
      | _, _ => False) :
    SSim α C F lt (.Call (some (rets,names,rh,l1,l2)) dest args h)
      (.Seq (smov ssa na names).1 (.Seq (.Move 1 (((args.map (option_lookup ssa)).mapIdx fun i _ => 2*(i+1)).zip (args.map (option_lookup ssa))))
        (.Call (some (rets.mapIdx fun i _ => 2*(i+1),apply_nummaps_key (option_lookup (smov ssa na names).2.1) names,rh',l1,l2)) dest
          ((args.map (option_lookup ssa)).mapIdx fun i _ => 2*(i+1)) h'))) ssa na ssaF nF := by
  intro st l p0 hl
  letI : Nonempty C := ⟨(st.compile_oracle 0).1⟩
  letI : Nonempty F := ⟨st.ffi.ffi_state⟩
  have hbad : (∀ q, (evaluate (.Call (some (rets,names,rh,l1,l2)) dest args h,{st with permute := q})).1 = some .Error) →
      ∀ tp, At lt (.Call (some (rets,names,rh,l1,l2)) dest args h) st tp ssaF nF := fun h tp => ⟨p0,Or.inl (h p0)⟩
  have hsrc0 := fun q => evaluate_call rets names rh l1 l2 dest args h {st with permute := q}
  have hgv : ∀ q, get_vars args {st with permute := q} = get_vars args st := fun q => get_vars_congr _ _ _ (fun _ _ => rfl)
  simp only [hgv] at hsrc0
  cases hx : get_vars args st with
  | none => exact hbad (fun q => by rw [hsrc0,hx]) _
  | some xs =>
  simp only [hx] at hsrc0
  by_cases hb : bad_dest_args dest args
  · exact hbad (fun q => by rw [hsrc0,if_pos hb]) _
  simp only [if_neg hb] at hsrc0
  cases hf : find_code dest (.Loc l1 l2 :: xs) st.code st.stack_size with
  | none => exact hbad (fun q => by rw [hsrc0,hf]) _
  | some q =>
  obtain ⟨args1,callee,ss⟩ := q
  simp only [hf] at hsrc0
  by_cases hd : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT rets
  · exact hbad (fun q => by rw [hsrc0,if_pos hd]) _
  simp only [if_neg hd] at hsrc0
  cases hc : cut_envs names st.locals with
  | none => exact hbad (fun q => by rw [hsrc0,hc]) _
  | some envs =>
  obtain ⟨x1,x2⟩ := envs
  simp only [hc] at hsrc0
  have hd1 : sptree.domain names.1 ≠ HOL.EMPTY := fun hh => hd (Or.inl hh)
  have hd2 : rets.Nodup := (Aux.ALL_DISTINCT_iff _).mp (Classical.not_not.mp (fun hh => hd (Or.inr hh)))
  have hin := cut_envs_dom hc
  obtain ⟨m1,m2,m3,m4⟩ := save_names K hm ha names
  obtain ⟨t1,e1,rel1,un1⟩ := save_run K {st with permute := p0} hl hm ha names hin
  let f := option_lookup (smov ssa na names).2.1
  let cargs := (args.map (option_lookup ssa)).mapIdx fun i _ => 2*(i+1)
  let regs := rets.mapIdx fun i _ => 2*(i+1)
  have hlen := get_vars_len _ _ _ hx
  let t2 := sptree.alist_insert cargs xs t1
  have e2 : evaluate (.Move 1 (cargs.zip (args.map (option_lookup ssa))),{st with permute := p0, locals := t1}) =
      (none,{st with permute := p0, locals := t2}) :=
    move_eq 1 _ _ {st with permute := p0, locals := t1} xs (conv_nodup 1 _) (by simp [cargs])
      (slr_vars st {st with permute := p0, locals := t1} un1 _ _ hx)
  have g1 : get_vars cargs {st with permute := p0, locals := t2} = some xs :=
    get_alist cargs xs t1 {st with permute := p0} (conv_nodup 1 _) (by simp [cargs,hlen])
  have hb' : ¬ bad_dest_args dest cargs := by
    rintro ⟨h1,h2⟩
    refine hb ⟨h1,?_⟩
    have := congrArg List.length h2
    simp only [cargs,List.length_mapIdx,List.length_map,List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this
  have rel2 : slr _ _ st.locals t2 := slr_phys rel1 m1 cargs xs (fun x hx => (conv_even 1 _ _ hx).1)
  obtain ⟨y1,y2,c1,hdx,hpush⟩ := push_sim K f names hc m4 (fun x v hx => slr_get rel2 hx)
  have hd' : ¬ (sptree.domain (apply_nummaps_key f names).1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT regs) := by
    rintro (hh | hh)
    · exact apply_ne f names.1 hd1 hh
    · exact hh ((Aux.ALL_DISTINCT_iff _).mpr (conv_nodup 1 _))
  have hbc : (match (generalizing := false) h with
          | none => h' = none
          | some (_,_,c,d) => match (generalizing := false) h' with | none => False | some (_,_,c',d') => c' = c ∧ d' = d) := by
    cases h with
    | none => cases h' with
      | none => rfl
      | some q => exact hexc.elim
    | some q => cases h' with
      | none => exact hexc.elim
      | some q' => exact ⟨hexc.2.1,hexc.2.2.1⟩
  refine at_step (tp := (.Call (some (regs,apply_nummaps_key f names,rh',l1,l2)) dest cargs h',{st with permute := p0, locals := t2})) ?_
    (fun q => ⟨q,rfl⟩)
    ((seq_none_loc (s := {st with permute := p0, locals := l}) _ e1).trans (seq_none_loc (s := {st with permute := p0, locals := t1}) _ e2))
  have htgt := evaluate_call regs (apply_nummaps_key f names) rh' l1 l2 dest cargs h' {st with permute := p0, locals := t2}
  rw [g1] at htgt
  dsimp only at htgt
  rw [if_neg hb',hf] at htgt
  dsimp only at htgt
  rw [if_neg hd',c1] at htgt
  dsimp only at htgt
  have hsz : ∀ (n : Option Nat) (a a' L L' : List (Nat × word_loc α)) (o : Option (Nat × Nat × Nat)) (r : List (stack_frame α)),
      stack_size (.StackFrame n a L o :: r) = stack_size (.StackFrame n a' L' o :: r) := by
    intro n a a' L L' o r; cases o <;> rfl
  by_cases hz : st.clock = 0
  · obtain ⟨perm,L,L',s1,s2,_,_⟩ := hpush h h' hbc st p0
    simp only [if_pos hz] at hsrc0 htgt
    refine at_same perm (hsrc0 perm) HOL.LN p0 ?_ (by simp [flush_state]) (Or.inr (Or.inr (Or.inl rfl)))
    rw [htgt]
    have hsm : (call_env args1 ss (push_env (y1,y2) h' {st with permute := p0, locals := t2})).stack_max =
        (call_env args1 ss (push_env (x1,x2) h {st with permute := perm})).stack_max := by
      rw [show push_env (y1,y2) h' {st with permute := p0, locals := t2} = _ from s2]
      unfold call_env
      dsimp only
      rw [s1,hsz _ (sptree.toAList y1) (sptree.toAList x1) L' L]
    simp only [hsm]
    simp [flush_state]
  simp only [if_neg hz] at hsrc0 htgt
  obtain ⟨perm,L,L',s1,s2,s3,s4⟩ := hpush h h' hbc (dec_clock st) p0
  let o : Option (Nat × Nat × Nat) := h.map (fun h => (st.handler,h.2.2.1,h.2.2.2))
  let Ts : List (stack_frame α) := .StackFrame st.locals_size (sptree.toAList y1) L' o :: st.stack
  generalize hcs : call_env args1 ss (push_env (x1,x2) h {dec_clock st with permute := perm}) = cs
  have hst : cs.stack = .StackFrame st.locals_size (sptree.toAList x1) L o :: st.stack := by rw [← hcs]; exact s1
  have hhd : cs.handler = match (generalizing := false) h with | none => st.handler | some _ => st.stack.length := by rw [← hcs]; cases h <;> rfl
  have hct : call_env args1 ss (push_env (y1,y2) h' (dec_clock {st with permute := p0, locals := t2})) = {cs with stack := Ts} := by
    rw [show push_env (y1,y2) h' (dec_clock {st with permute := p0, locals := t2}) = _ from s2,← hcs]
    unfold call_env
    dsimp only
    rw [s1,hsz _ (sptree.toAList y1) (sptree.toAList x1) L' L]
    rfl
  have hvs : s_val_eq cs.stack Ts := by
    rw [hst]
    exact ⟨⟨s3,rfl,rfl⟩,(s_val_eq_refl _).mpr trivial⟩
  rw [hct,fix_clock_evaluate] at htgt
  have hsrc : ∀ q, evaluate (.Call (some (rets,names,rh,l1,l2)) dest args h,{st with permute := scons (perm 0) q}) =
      after_call rets (x1,x2) rh l1 l2 h (evaluate (callee,{cs with permute := q})) := by
    intro q
    rw [hsrc0,fix_clock_evaluate,← hcs]
    rfl
  generalize hev : evaluate (callee,cs) = e at *
  obtain ⟨r,v⟩ := e
  have hself : evaluate (callee,{cs with permute := cs.permute}) = (r,v) := hev
  have hsw := evaluate_stack_swap callee cs
  rw [hev] at hsw
  have hsrcp := hsrc cs.permute
  rw [hself] at hsrcp
  have hps := fun (he : r ≠ some .Error) q => perm_swap callee cs q r v hev he
  cases r with
  | none => exact ⟨_,Or.inl (by rw [hsrcp]; rfl)⟩
  | some r =>
  cases r with
  | Break n => exact ⟨_,Or.inl (by rw [hsrcp]; rfl)⟩
  | Continue n => exact ⟨_,Or.inl (by rw [hsrcp]; rfl)⟩
  | Error => exact ⟨_,Or.inl (by rw [hsrcp]; rfl)⟩
  | TimeOut =>
    dsimp only at hsw
    rw [hsw.2.2 Ts hvs] at htgt
    exact at_same _ hsrcp v.locals v.permute htgt rfl (Or.inr (Or.inr (Or.inl rfl)))
  | NotEnoughSpace =>
    dsimp only at hsw
    rw [hsw.2.2 Ts hvs] at htgt
    exact at_same _ hsrcp v.locals v.permute htgt rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | FinalFFI o =>
    dsimp only at hsw
    rw [hsw.2.2 Ts hvs] at htgt
    exact at_same _ hsrcp v.locals v.permute htgt rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,rfl⟩))))
  | Result w ys =>
    dsimp only at hsw
    obtain ⟨hk1,_,hsw⟩ := hsw
    obtain ⟨zs,z1,z2,z3⟩ := hsw Ts hvs
    rw [z1] at htgt
    simp only [after_call] at hsrcp hsrc htgt
    by_cases hw : w ≠ .Loc l1 l2 ∨ ys.length ≠ rets.length
    · exact ⟨_,Or.inl (by rw [hsrcp,if_pos hw])⟩
    have hw' : ¬ (w ≠ .Loc l1 l2 ∨ ys.length ≠ regs.length) := by
      rw [show regs.length = rets.length by simp [regs]]; exact hw
    rw [if_neg hw'] at htgt
    rw [hst] at hk1
    obtain ⟨m,m',r',q1,q2,k1,k2,k3⟩ := stack_pair hk1 z3 z2
    obtain ⟨f1,f2,f3⟩ := s4 m m' k1 k2 k3
    let hd0 := match (generalizing := false) o with | none => v.handler | some q => q.1
    let v2 : state α C F := {v with locals := frame_env (sptree.toAList x1) m, stack := r', locals_size := st.locals_size, handler := hd0}
    have p2 : pop_env {v with stack := zs} = some {v2 with locals := frame_env (sptree.toAList y1) m'} :=
      pop_frame {v with stack := zs} q2
    rw [p2] at htgt
    dsimp only at htgt
    rw [if_pos f3] at htgt
    refine at_step (hret hd2 st.locals t1 rel1 hin v2 (frame_env (sptree.toAList y1) m') v.permute ys f2 f1
      (Classical.not_not.mp (fun hh => hw (Or.inr (fun hh2 => hh hh2.symm))))) ?_ htgt
    intro q
    obtain ⟨q',hq'⟩ := hps (by simp) q
    refine ⟨scons (perm 0) q',?_⟩
    rw [hsrc,hq']
    dsimp only
    rw [if_neg hw]
    have p1 : pop_env {v with permute := q} = some {v2 with permute := q} := pop_frame {v with permute := q} q1
    rw [p1]
    dsimp only
    rw [if_pos (hdx ▸ funext (fun x => propext ((Aux.domain_iff _ _).trans (f2 x))))]
    rfl
  | Exception w1 w2 =>
    dsimp only at hsw
    obtain ⟨hlt,e0,e,n,ls,mm,lss,j1,j2,⟨j3,j4⟩,j5,j6,j7⟩ := hsw
    rw [hst] at j1 hlt
    rw [hhd] at j1 hlt
    cases h with
    | none =>
      cases h' with
      | some q => exact hexc.elim
      | none =>
      dsimp only at j1 hlt hhd
      have hlt2 : st.handler + 1 ≤ st.stack.length := by
        rcases Nat.lt_or_ge st.handler st.stack.length with hh | hh
        · exact hh
        · exfalso
          have : st.handler = st.stack.length := by simp only [List.length_cons] at hlt; omega
          rw [this,lastn_all] at j1
          simp [o] at j1
      rw [lastn_tail _ _ _ hlt2] at j1
      obtain ⟨sf,locs,z1,⟨lss',z2,z3,z4⟩,z5,z6⟩ := j7 Ts e0 e ls ⟨by rw [hhd]; exact (lastn_tail _ _ _ hlt2).trans j1,hvs⟩
      have hll : lss' = lss := by
        have := map_keys_eq id lss lss' (by rw [← z2,j3]; simp) z4
        rw [this]; simp
      have hs2 : sf = v.stack := stack_same j5 z6 z5
      have hvv : ({v with stack := sf, handler := n.1, locals := locs} : state α C F) = v := by
        rw [hs2,z3,hll,← j4,← j6]
      rw [z1,hvv] at htgt
      exact at_same _ hsrcp v.locals v.permute htgt rfl (Or.inr (Or.inl ⟨_,_,rfl⟩))
    | some q =>
      cases h' with
      | none => exact hexc.elim
      | some q' =>
      obtain ⟨n0,hp,a,b⟩ := q
      obtain ⟨n0',hp',a',b'⟩ := q'
      obtain ⟨rfl,rfl,rfl,hback⟩ := hexc
      dsimp only at j1 hlt hhd
      rw [lastn_all] at j1
      simp only [List.cons.injEq,stack_frame.StackFrame.injEq] at j1
      obtain ⟨⟨rfl,rfl,rfl,hn⟩,rfl⟩ := j1
      obtain ⟨sf,locs,z1,⟨lss',z2,z3,z4⟩,z5,z6⟩ := j7 Ts (sptree.toAList y1) L' st.stack
        ⟨by rw [hhd,lastn_all,← hn],hvs⟩
      obtain ⟨f1,f2,f3⟩ := s4 lss lss' j3.symm z2.symm z4
      have hs2 : sf = v.stack := stack_same j5 z6 z5
      have hvv : ({v with stack := sf, handler := n.1, locals := locs} : state α C F) =
          {v with locals := frame_env (sptree.toAList y1) lss'} := by
        rw [hs2,z3,← j6]
      rw [z1,hvv] at htgt
      simp only [after_call] at hsrcp hsrc htgt
      by_cases hw : w1 ≠ .Loc a' b'
      · exact ⟨_,Or.inl (by rw [hsrcp,if_pos hw])⟩
      rw [if_neg hw,if_pos f3] at htgt
      have f2' : ∀ x, (∃ u, sptree.lookup x v.locals = some u) ↔ x ∈ cutls names := by rw [j4]; exact f2
      refine at_step (hback st.locals t1 rel1 hin v (frame_env (sptree.toAList y1) lss') v.permute [w2] f2' (by rw [j4]; exact f1) rfl) ?_ htgt
      intro q
      obtain ⟨q',hq'⟩ := hps (by simp) q
      refine ⟨scons (perm 0) q',?_⟩
      rw [hsrc,hq']
      dsimp only
      rw [if_neg hw,if_pos (hdx ▸ funext (fun x => propext ((Aux.domain_iff _ _).trans (f2' x))))]
      rfl

end Aux.M12PartJ
