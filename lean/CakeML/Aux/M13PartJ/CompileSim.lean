import CakeML.Aux.M13PartJ.CompileSingle
import CakeML.Compiler.Backend.Semantics.WordProps

/-! Simulation between a program run with the original code table and the same program run with
the compiled code table.  One induction serves both the version with `Install` and the version
without it (`nb`). -/

open Classical
noncomputable section
namespace Aux.M13PartJ
open wordSem wordLang word_to_word wordConvs Aux.M12PartC

abbrev Ent := Nat × prog × backend_common.metadata

/-- The same as `word_to_wordProof.code_rel`. -/
def crel {β : Type} (bits : Nat) (stc ttc : HOL.num_map (Nat × prog × β)) : Prop :=
  ∀ n v, sptree.lookup n stc = some v →
    ∃ col t k a c, asm.isa_bits c = bits ∧
      sptree.lookup n ttc = some (compile_single bits t k a c ((n, v), col)).2

theorem fc_crel {ε β δ : Type} {bits : Nat} {cd l : HOL.num_map (Nat × prog × β)}
    {o1 : Option Nat} {xs : List (word_loc ε)} {sz : HOL.num_map δ}
    {args : List (word_loc ε)} {p : prog} {ls : Option δ}
    (h : crel bits cd l) (hf : find_code o1 xs cd sz = some (args,p,ls)) :
    ∃ (t : Prop) (k a n : Nat) (c : asm.asm_config) (col : Option (HOL.num_map Nat)),
      asm.isa_bits c = bits ∧
      find_code o1 xs l sz =
        some (args, (compile_single bits t k a c ((n,args.length,p,()),col)).2.2.1, ls) := by
  cases o1 with
  | some key =>
    simp only [find_code] at hf ⊢
    cases hl : sptree.lookup key cd with
    | none => rw [hl] at hf; cases hf
    | some z =>
      obtain ⟨ar, q, md⟩ := z
      rw [hl] at hf
      dsimp only at hf
      split at hf
      · rename_i hlen
        cases hf
        obtain ⟨col, t, k, a, c, hb, h2⟩ := h key _ hl
        refine ⟨t, k, a, key, c, col, hb, ?_⟩
        subst hlen
        rw [h2]
        exact if_pos rfl
      · cases hf
  | none =>
    simp only [find_code] at hf ⊢
    split at hf
    · cases hf
    · rename_i hne
      rw [if_neg hne]
      split at hf
      · rename_i loc hlast
        cases hl : sptree.lookup loc cd with
        | none => rw [hl] at hf; cases hf
        | some z =>
          obtain ⟨ar, q, md⟩ := z
          rw [hl] at hf
          dsimp only at hf
          split at hf
          · rename_i hlen
            cases hf
            obtain ⟨col, t, k, a, c, hb, h2⟩ := h loc _ hl
            have hfr : (HOL.FRONT xs).length = ar := by
              rw [Aux.FRONT_eq, List.length_dropLast]; omega
            refine ⟨t, k, a, loc, c, col, hb, ?_⟩
            subst hfr
            rw [h2]
            exact if_pos hlen
          · cases hf
      · cases hf

variable {α C F : Type}

/-- The target state. -/
def tr (G : List (Nat × Ent) → List (Nat × Ent))
    (cc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C))
    (l : HOL.num_map Ent) (s : state α C F) : state α C F :=
  { s with code := l
           compile_oracle := fun n => ((s.compile_oracle n).1, G (s.compile_oracle n).2)
           compile := cc }

/-- The facts used for `Install`. -/
structure Cfg (bits : Nat) (nb : Prop) (G : List (Nat × Ent) → List (Nat × Ent))
    (cc sc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C)) : Prop where
  dim : bits = HOL.dimindex α
  comp : ¬ nb → sc = fun conf ps => cc conf (G ps)
  cons : ¬ nb → ∀ k x ps, ∃ x' ps', G ((k,x) :: ps) = (k,x') :: ps'
  un : ¬ nb → ∀ s l ls, crel bits s l → sptree.domain s = sptree.domain l →
    crel bits (sptree.union s (sptree.fromAList ls)) (sptree.union l (sptree.fromAList (G ls))) ∧
    sptree.domain (sptree.union s (sptree.fromAList ls)) =
      sptree.domain (sptree.union l (sptree.fromAList (G ls)))

/-- The invariant on source states. -/
structure SInv (bits : Nat) (nb : Prop)
    (sc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C))
    (s : state α C F) (l : HOL.num_map Ent) : Prop where
  rel : crel bits s.code l
  dom : sptree.domain s.code = sptree.domain l
  gc : word_simpProof.gc_fun_const_ok s.gc_fun
  comp : s.compile = sc
  nic : nb → wordProps.no_install_code s.code

/-- The simulation relation between outcomes. -/
def Sim (bits : Nat) (G : List (Nat × Ent) → List (Nat × Ent))
    (cc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C))
    (x y : Option (result α) × state α C F) : Prop :=
  x.1 = some .Error ∨ ∃ l', y = (x.1, tr G cc l' x.2) ∧ crel bits x.2.code l' ∧
    sptree.domain x.2.code = sptree.domain l'

variable {bits : Nat} {nb : Prop} {G : List (Nat × Ent) → List (Nat × Ent)}
  {cc sc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C)}

/-- The property proved by induction. -/
def simP (bits : Nat) (nb : Prop) (G : List (Nat × Ent) → List (Nat × Ent))
    (cc sc : C → List (Nat × Ent) → Option (List HOL.word8 × List (HOL.word α) × C))
    (p : prog) (s : state α C F) : Prop :=
  ∀ (q : Nat → Nat → Nat) (l : HOL.num_map Ent), SInv bits nb sc s l → (nb → no_install p) →
    ∃ perm', Sim bits G cc (evaluate (p, {s with permute := perm'}))
      (evaluate (p, tr G cc l {s with permute := q}))

theorem SInv.congr {s t : state α C F} {l : HOL.num_map Ent} (h : SInv bits nb sc s l)
    (h1 : t.code = s.code) (h2 : t.gc_fun = s.gc_fun) (h3 : t.compile = s.compile) :
    SInv bits nb sc t l :=
  ⟨by rw [h1]; exact h.rel, by rw [h1]; exact h.dom, by rw [h2]; exact h.gc, h3.trans h.comp,
    by rw [h1]; exact h.nic⟩

theorem SInv.step {s : state α C F} {l l' : HOL.num_map Ent} {p : prog}
    (h : SInv bits nb sc s l) (hp : nb → no_install p)
    (h1 : crel bits (evaluate (p,s)).2.code l')
    (h2 : sptree.domain (evaluate (p,s)).2.code = sptree.domain l') :
    SInv bits nb sc (evaluate (p,s)).2 l' := by
  have H := ev_cR p s
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [← H.1]; exact h.gc
  · exact H.2.2.2.2.2.2.1.symm.trans h.comp
  · intro hn
    rw [no_install_all p s (hp hn) (h.nic hn)]
    exact h.nic hn

theorem Sim_err {t : state α C F} {y : Option (result α) × state α C F} :
    Sim bits G cc (some .Error, t) y := Or.inl rfl

theorem Sim_mk {r : Option (result α)} {t : state α C F} {l : HOL.num_map Ent}
    {y : Option (result α) × state α C F}
    (hy : y = (r, tr G cc l t)) (h : SInv bits nb sc t l) : Sim bits G cc (r, t) y :=
  Or.inr ⟨l, hy, h.rel, h.dom⟩

/-- Change the initial permutation to get any wanted final permutation. -/
theorem swap (p : prog) (s : state α C F) (h : (evaluate (p,s)).1 ≠ some .Error)
    (perm : Nat → Nat → Nat) :
    ∃ perm', evaluate (p, {s with permute := perm'}) =
      ((evaluate (p,s)).1, {(evaluate (p,s)).2 with permute := perm}) :=
  (PM_all p s).elim (fun e => (h e).elim) (fun H => H perm)

/-- Running the compiled body of a function. -/
theorem callee_sim (hC : Cfg bits nb G cc sc) (callee : prog) (S : state α C F)
    (l : HOL.num_map Ent) (hS : SInv bits nb sc S l) (hn : nb → no_install callee)
    (ih : simP bits nb G cc sc callee S)
    (n : Nat) (hd : sptree.domain S.locals = HOL.LIST_TO_SET (word_alloc.even_list n))
    (t : Prop) (k a name : Nat) (c : asm.asm_config) (col : Option (HOL.num_map Nat))
    (hc : asm.isa_bits c = bits) (q : Nat → Nat → Nat) :
    ∃ perm1, (evaluate (callee, {S with permute := perm1})).1 = some .Error ∨
      ∃ l' loc p, evaluate ((compile_single bits t k a c ((name,n,callee,()),col)).2.2.1,
          tr G cc l {S with permute := q}) =
        ((evaluate (callee, {S with permute := perm1})).1,
          tr G cc l' {(evaluate (callee, {S with permute := perm1})).2 with locals := loc, permute := p}) ∧
        rl (evaluate (callee, {S with permute := perm1})).1
          (evaluate (callee, {S with permute := perm1})).2.locals loc ∧
        crel bits (evaluate (callee, {S with permute := perm1})).2.code l' ∧
        sptree.domain (evaluate (callee, {S with permute := perm1})).2.code = sptree.domain l' := by
  obtain ⟨perm2, H2⟩ := cs_lem bits n callee (tr G cc l {S with permute := q}) c t k a name () col
    hC.dim hc hd hS.gc
  obtain ⟨perm1, H1⟩ := ih perm2 l hS hn
  refine ⟨perm1, ?_⟩
  rcases H1 with H1 | ⟨l', H1, h3, h4⟩
  · exact Or.inl H1
  · have H1' : evaluate (callee, {tr G cc l {S with permute := q} with permute := perm2}) = _ := H1
    rw [H1'] at H2
    rcases H2 with H2 | ⟨loc, p, H2, h5⟩
    · exact Or.inl H2
    · exact Or.inr ⟨l', loc, p, H2, h5, h3, h4⟩

theorem tr_pop (l : HOL.num_map Ent) (s : state α C F) :
    pop_env (tr G cc l s) = (pop_env s).map (tr G cc l) := by
  unfold pop_env
  simp only [show (tr G cc l s).stack = s.stack from rfl]
  split <;> rfl

theorem pop_const {s t : state α C F} (h : pop_env s = some t) :
    t.code = s.code ∧ t.gc_fun = s.gc_fun ∧ t.compile = s.compile := by
  unfold pop_env at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem callRet_sim (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (r : Option (result α)) (t : state α C F)
    (l : HOL.num_map Ent)
    (h : ∀ q (u : state α C F), u.termdep = t.termdep → u.clock ≤ t.clock → simP bits nb G cc sc q u)
    (hS : SInv bits nb sc t l) (h1 : nb → no_install rh)
    (h2 : nb → ∀ v p a b, handler = some (v,p,a,b) → no_install p) (q : Nat → Nat → Nat) :
    ∃ perm2, Sim bits G cc (callRet ns envs rh l1 l2 handler (r, {t with permute := perm2}))
      (callRet ns envs rh l1 l2 handler (r, tr G cc l {t with permute := q})) := by
  have hS' : ∀ q, SInv bits nb sc {t with permute := q} l := fun q => hS.congr rfl rfl rfl
  rcases r with _ | r
  · exact ⟨q, Sim_err⟩
  · cases r with
    | Result v ys =>
      simp only [callRet, tr_pop, pop_perm]
      by_cases h3 : v ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
      · simp only [if_pos h3]; exact ⟨q, Sim_err⟩
      · simp only [if_neg h3]
        cases hp : pop_env t with
        | none => exact ⟨q, Sim_err⟩
        | some s1 =>
          simp only [Option.map_some]
          obtain ⟨c1, c2⟩ := pop_env_clock hp
          obtain ⟨c3, c4, c5⟩ := pop_const hp
          simp only [show ∀ q, (tr G cc l {s1 with permute := q}).locals = s1.locals from fun _ => rfl]
          by_cases h4 : sptree.domain s1.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos h4]
            exact h rh (set_vars ns ys s1) c2 (Nat.le_of_eq c1) q l (hS.congr c3 c4 c5) h1
          · simp only [if_neg h4]; exact ⟨q, Sim_err⟩
    | Exception v w =>
      rcases handler with _ | ⟨n, hh, l1', l2'⟩
      · exact ⟨q, Sim_mk rfl (hS' q)⟩
      · simp only [callRet, show ∀ q, (tr G cc l {t with permute := q}).locals = t.locals from fun _ => rfl]
        by_cases h3 : v ≠ .Loc l1' l2'
        · simp only [if_pos h3]; exact ⟨q, Sim_err⟩
        · simp only [if_neg h3]
          by_cases h4 : sptree.domain t.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
          · simp only [if_pos h4]
            exact h hh (set_var n w t) rfl (Nat.le_refl _) q l (hS.congr rfl rfl rfl)
              (fun hn => h2 hn _ _ _ _ rfl)
          · simp only [if_neg h4]; exact ⟨q, Sim_err⟩
    | Error => exact ⟨q, Sim_err⟩
    | Break _ => exact ⟨q, Sim_err⟩
    | Continue _ => exact ⟨q, Sim_err⟩
    | _ => exact ⟨q, Sim_mk rfl (hS' q)⟩

theorem callRet_bad (ns : List Nat)
    (envs : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (rh : prog) (l1 l2 : Nat)
    (handler : Option (Nat × prog × Nat × Nat)) (x : Option (result α) × state α C F)
    (h : x.1 = some .Error ∨ bad_fun_return x.1) :
    (callRet ns envs rh l1 l2 handler x).1 = some .Error := by
  obtain ⟨r, t⟩ := x
  rcases r with _ | r
  · rfl
  · cases r <;> first | rfl | (simp [bad_fun_return] at h)

theorem ni_call {ns : List Nat} {names : cutsets} {rh : prog} {l1 l2 : Nat} {dest : Option Nat}
    {args : List Nat} {handler : Option (Nat × prog × Nat × Nat)}
    (h : no_install (.Call (some (ns,names,rh,l1,l2)) dest args handler)) :
    no_install rh ∧ ∀ v p a b, handler = some (v,p,a,b) → no_install p := by
  rcases handler with _ | ⟨v, p, a, b⟩
  · simp only [no_install, not_created_subprogs] at h ⊢
    exact ⟨h.2.1, fun _ _ _ _ h => by cases h⟩
  · simp only [no_install, not_created_subprogs] at h ⊢
    refine ⟨h.2.1, fun _ _ _ _ e => ?_⟩
    cases e
    exact h.2.2.2

theorem sim_all (hC : Cfg bits nb G cc sc) (p : prog) (s : state α C F) :
    simP bits nb G cc sc p s := by
  induction p, s using ev_ind with
  | leaf p s h =>
    intro q l hS _
    refine ⟨q, ?_⟩
    have e := leaf_form p {s with permute := q} h
    have e2 : evaluate (p, tr G cc l {s with permute := q}) =
        ((evaluate (p, {s with permute := q})).1, tr G cc l (evaluate (p, {s with permute := q})).2) := by
      rw [e]
      refine (leaf_form p _ h).trans ?_
      rfl
    have hc : (evaluate (p, {s with permute := q})).2.code = s.code := by rw [e]; rfl
    exact Or.inr ⟨l, e2, by rw [hc]; exact hS.rel, by rw [hc]; exact hS.dom⟩
  | tick s =>
    intro q l hS _
    refine ⟨q, ?_⟩
    simp only [evaluate, flush_true, show (tr G cc l {s with permute := q}).clock = s.clock from rfl]
    split
    · exact Sim_mk rfl (hS.congr rfl rfl rfl)
    · exact Sim_mk rfl (hS.congr rfl rfl rfl)
  | locv r l1 s =>
    intro q l hS _
    refine ⟨q, ?_⟩
    simp only [evaluate, show (tr G cc l {s with permute := q}).code = l from rfl, hS.dom]
    split
    · exact Sim_mk rfl (hS.congr rfl rfl rfl)
    · exact Sim_err
  | install p1 p2 p3 p4 p5 names s =>
    intro q l hS hn
    refine ⟨q, ?_⟩
    by_cases hnb : nb
    · exact absurd rfl (hn hnb)
    have hS' : SInv bits nb sc {s with permute := q} l := hS.congr rfl rfl rfl
    revert hS'
    clear hS
    generalize ({s with permute := q} : state α C F) = s
    intro hS
    have hcomp := hS.comp.trans (hC.comp hnb)
    simp only [evaluate, hcomp]
    simp only [show ∀ x, get_var x (tr G cc l s) = get_var x s from fun _ => rfl,
      show (tr G cc l s).locals = s.locals from rfl,
      show (tr G cc l s).memory = s.memory from rfl,
      show (tr G cc l s).mdomain = s.mdomain from rfl,
      show (tr G cc l s).be = s.be from rfl,
      show (tr G cc l s).code_buffer = s.code_buffer from rfl,
      show (tr G cc l s).data_buffer = s.data_buffer from rfl,
      show (tr G cc l s).compile_oracle 0 =
        ((s.compile_oracle 0).1, G (s.compile_oracle 0).2) from rfl,
      show (tr G cc l s).compile = cc from rfl]
    cases cut_env names s.locals with
    | none => exact Sim_err
    | some env =>
    dsimp only
    generalize (code_buffer_install (get_var p1 s) (get_var p2 s) (get_var p3 s)
      (mem_load_byte_aux s.memory s.mdomain s.be) s.code_buffer : Option (_ × buffer α (Fin 8))) = cbi
    rcases cbi with _ | ⟨bytes, cb⟩
    · exact Sim_err
    dsimp only
    rcases get_var p4 s with _ | (x | x)
    · exact Sim_err
    · rcases get_var p5 s with _ | (y | y)
      · exact Sim_err
      · dsimp only
        generalize (buffer_flush s.data_buffer x y : Option (_ × buffer α α)) = bf
        rcases bf with _ | ⟨data, db⟩
        · exact Sim_err
        dsimp only
        rcases cc (s.compile_oracle 0).1 (G (s.compile_oracle 0).2) with _ | ⟨b', d', c'⟩
        · exact Sim_err
        · rcases h : (s.compile_oracle 0).2 with _ | ⟨⟨k, k'⟩, ps⟩
          · exact Sim_err
          · obtain ⟨x', ps', hG⟩ := hC.cons hnb k k' ps
            obtain ⟨u1, u2⟩ := hC.un hnb s.code l ((k,k') :: ps) hS.rel hS.dom
            rw [hG] at u1 u2 ⊢
            dsimp only
            have eo : misc.shift_seq 1 (tr G cc l s).compile_oracle =
              fun n => ((misc.shift_seq 1 s.compile_oracle n).1,
                G (misc.shift_seq 1 s.compile_oracle n).2) := rfl
            rw [eo]
            dsimp only
            by_cases hh : bytes = b' ∧ data = d' ∧ (misc.shift_seq 1 s.compile_oracle 0).1 = c'
            · rw [if_pos hh, if_pos hh]
              exact Or.inr ⟨_, rfl, u1, u2⟩
            · rw [if_neg hh]; exact Sim_err
      · exact Sim_err
    · exact Sim_err
  | ptreq d v1 v2 t f s =>
    intro q l hS _
    refine ⟨q, ?_⟩
    have hS' : SInv bits nb sc {s with permute := q} l := hS.congr rfl rfl rfl
    revert hS'
    generalize ({s with permute := q} : state α C F) = s
    intro hS'
    simp only [evaluate, show ∀ x, get_var x (tr G cc l s) = get_var x s from fun _ => rfl,
      show (tr G cc l s).ptr_eq_oracle = s.ptr_eq_oracle from rfl,
      show (tr G cc l s).ptr_eq_rel = s.ptr_eq_rel from rfl,
      show (tr G cc l s).memory = s.memory from rfl,
      show (tr G cc l s).mdomain = s.mdomain from rfl, show (tr G cc l s).store = s.store from rfl]
    repeat' split
    all_goals first | exact Sim_err | exact Sim_mk rfl (hS'.congr rfl rfl rfl)
  | mt p s ih =>
    intro q l hS hn
    simp only [ev_MT, show ∀ q, (tr G cc l {s with permute := q}).termdep = s.termdep from fun _ => rfl]
    by_cases h0 : s.termdep = 0
    · simp only [if_pos h0]; exact ⟨q, Sim_err⟩
    simp only [if_neg h0]
    obtain ⟨perm1, H⟩ := ih h0 q l (hS.congr rfl rfl rfl) (fun h => (hn h).2)
    refine ⟨perm1, ?_⟩
    have H' : Sim bits G cc
      (evaluate (p, {({s with permute := perm1} : state α C F) with
        clock := MustTerminate_limit α, termdep := s.termdep - 1}))
      (evaluate (p, {tr G cc l {s with permute := q} with
        clock := MustTerminate_limit α, termdep := s.termdep - 1})) := H
    revert H'
    generalize evaluate (p, {({s with permute := perm1} : state α C F) with
        clock := MustTerminate_limit α, termdep := s.termdep - 1}) = x
    generalize evaluate (p, {tr G cc l {s with permute := q} with
        clock := MustTerminate_limit α, termdep := s.termdep - 1}) = y
    intro H'
    by_cases h1 : x.1 = some .TimeOut
    · rw [if_pos h1]; exact Sim_err
    rw [if_neg h1]
    rcases H' with H' | ⟨l', rfl, h2, h3⟩
    · exact Or.inl H'
    · dsimp only
      rw [if_neg h1]
      exact Or.inr ⟨l', rfl, h2, h3⟩
  | seq p r s ih1 ih2 =>
    intro q l hS hn
    simp only [ev_Seq]
    obtain ⟨perm1, H⟩ := ih1 q l hS (fun h => (hn h).1)
    have ck := evaluate_ck p {s with permute := perm1}
    have hS1 : SInv bits nb sc {s with permute := perm1} l := hS.congr rfl rfl rfl
    rcases H with H | ⟨l', H, h2, h3⟩
    · refine ⟨perm1, Or.inl ?_⟩
      rw [if_neg (by rw [H]; simp)]; exact H
    have hS2 := hS1.step (fun h => (hn h).1) h2 h3
    rw [H]
    by_cases h1 : (evaluate (p, {s with permute := perm1})).1 = none
    · dsimp only
      rw [if_pos h1]
      obtain ⟨perm2, K⟩ := ih2 _ ck.2 ck.1 (evaluate (p, {s with permute := perm1})).2.permute l' hS2
        (fun h => (hn h).2)
      obtain ⟨perm3, W⟩ := swap p {s with permute := perm1} (by rw [h1]; simp) perm2
      refine ⟨perm3, ?_⟩
      rw [show evaluate (p, {s with permute := perm3}) = _ from W]
      dsimp only
      rw [if_pos h1]
      exact K
    · refine ⟨perm1, ?_⟩
      dsimp only
      rw [if_neg h1, if_neg h1]
      exact Or.inr ⟨l', rfl, h2, h3⟩
  | ite cm r ri p q' s ih1 ih2 =>
    intro q l hS hn
    have e1 : ∀ perm, get_var_imm ri {s with permute := perm} = get_var_imm ri s := by
      intro perm; cases ri <;> rfl
    have e2 : ∀ perm, get_var_imm ri (tr G cc l {s with permute := perm}) = get_var_imm ri s := by
      intro perm; cases ri <;> rfl
    simp only [ev_If, e1, e2, show ∀ perm, get_var r {s with permute := perm} = get_var r s from fun _ => rfl,
      show ∀ perm, get_var r (tr G cc l {s with permute := perm}) = get_var r s from fun _ => rfl]
    split
    · split
      · split
        · exact ih1 q l hS (fun h => (hn h).1)
        · exact ih2 q l hS (fun h => (hn h).2)
      · exact ⟨q, Sim_err⟩
    · exact ⟨q, Sim_err⟩
  | loop names body exits s ih1 ih2 =>
    intro q l hS hn
    have E : ∀ perm, evaluate (.Loop names body exits,{ s with permute := perm }) = _ :=
      fun perm => ev_Loop names exits body { s with permute := perm }
    have E' : evaluate (.Loop names body exits, tr G cc l { s with permute := q }) = _ :=
      ev_Loop names exits body (tr G cc l { s with permute := q })
    dsimp only at E
    rw [show (tr G cc l {s with permute := q}).locals = s.locals from rfl] at E'
    cases hc : cut_env (names,HOL.LN) s.locals with
    | none => refine ⟨q, ?_⟩; rw [E, hc]; exact Sim_err
    | some env =>
    rw [hc] at E E'
    dsimp only at E E'
    obtain ⟨perm1, H⟩ := ih1 env q l (hS.congr rfl rfl rfl) (fun h => hn h)
    have ck := evaluate_ck body {({s with locals := env} : state α C F) with permute := perm1}
    have hS1 : SInv bits nb sc {({s with locals := env} : state α C F) with permute := perm1} l :=
      hS.congr rfl rfl rfl
    have ck1 : (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).2.clock ≤
      s.clock := ck.1
    rcases H with H | ⟨l', H, h2, h3⟩
    · refine ⟨perm1, ?_⟩
      have H' : (evaluate (body, {({s with permute := perm1} : state α C F) with locals := env})).1 =
        some .Error := H
      rw [E perm1]
      left
      dsimp only at H' ⊢
      rw [if_neg (by rw [H']; exact fun h => h), if_neg (by rw [H']; simp)]
      dsimp only
      rw [H']; rfl
    have hS2 := hS1.step (p := body) (fun h => hn h) h2 h3
    have H': evaluate (body, {tr G cc l {s with permute := q} with locals := env}) = _ := H
    rw [E', H']
    by_cases h1 : cont_loop (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).1
    · have hne : (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).1 ≠
          some .Error := by
        intro h; rw [h] at h1; exact h1
      dsimp only
      rw [if_pos h1]
      by_cases h4 : (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).2.clock = 0
      · refine ⟨perm1, ?_⟩
        rw [if_pos (show (tr G cc l' (evaluate (body, {({s with locals := env} : state α C F) with
          permute := perm1})).2).clock = 0 from h4), E perm1]
        have h1' : cont_loop (evaluate (body, {s with permute := perm1, locals := env})).1 := h1
        have h4' : (evaluate (body, {s with permute := perm1, locals := env})).2.clock = 0 := h4
        rw [if_pos h1', if_pos h4', flush_true, flush_true]
        exact Sim_mk rfl (hS2.congr rfl rfl rfl)
      · rw [if_neg (show (tr G cc l' (evaluate (body, {({s with locals := env} : state α C F) with
          permute := perm1})).2).clock ≠ 0 from h4)]
        obtain ⟨perm2, K⟩ := ih2 (.Loop names body exits)
          (dec_clock (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).2) ck.2
          (by show (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).2.clock - 1
                < s.clock
              omega)
          (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).2.permute l'
          (hS2.congr rfl rfl rfl) hn
        obtain ⟨perm3, W⟩ := swap body {({s with locals := env} : state α C F) with permute := perm1} hne perm2
        refine ⟨perm3, ?_⟩
        have W' : evaluate (body, {s with permute := perm3, locals := env}) = _ := W
        rw [E perm3, W']
        dsimp only
        rw [if_pos h1, if_neg h4]
        exact K
    · refine ⟨perm1, ?_⟩
      have e0 : evaluate (body, {s with permute := perm1, locals := env}) =
        evaluate (body, {({s with locals := env} : state α C F) with permute := perm1}) := rfl
      rw [E perm1, e0]
      dsimp only
      rw [if_neg h1, if_neg h1]
      by_cases h4 : (evaluate (body, {({s with locals := env} : state α C F) with permute := perm1})).1 =
          some (.Break 0)
      · rw [if_pos h4, if_pos h4]
        unfold cut_state
        rw [show (tr G cc l' (evaluate (body, {({s with locals := env} : state α C F) with
          permute := perm1})).2).locals = (evaluate (body, {({s with locals := env} : state α C F) with
          permute := perm1})).2.locals from rfl]
        cases cut_env (exits,HOL.LN) (evaluate (body, {({s with locals := env} : state α C F) with
          permute := perm1})).2.locals with
        | none => exact Sim_err
        | some e => exact Sim_mk rfl (hS2.congr rfl rfl rfl)
      · rw [if_neg h4, if_neg h4]
        exact Sim_mk rfl hS2
  | call ret dest args handler s ih =>
    intro q l hS hn
    have hg : ∀ perm, get_vars args {s with permute := perm} = get_vars args s :=
      fun perm => get_vars_congr2 _ _ _ rfl
    have hg' : get_vars args (tr G cc l {s with permute := q}) = get_vars args s :=
      get_vars_congr2 _ _ _ rfl
    have hdom : ∀ (ys : List (word_loc α)), sptree.domain (misc.fromList2 ys) =
        HOL.LIST_TO_SET (word_alloc.even_list ys.length) := fun ys => misc.domain_fromList2 ys
    rcases ret with _ | ⟨ns, names, rh, l1, l2⟩
    · simp only [ev_Call_none, hg, hg', show (tr G cc l {s with permute := q}).code = l from rfl,
        show (tr G cc l {s with permute := q}).stack_size = s.stack_size from rfl,
        show (tr G cc l {s with permute := q}).clock = s.clock from rfl]
      cases h1 : get_vars args s with
      | none => exact ⟨q, Sim_err⟩
      | some xs =>
      dsimp only
      by_cases h2 : bad_dest_args dest args
      · simp only [if_pos h2]; exact ⟨q, Sim_err⟩
      simp only [if_neg h2]
      cases h3 : find_code dest xs s.code s.stack_size with
      | none => exact ⟨q, Sim_err⟩
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      obtain ⟨t, k, a, n, c, col, hb, h3'⟩ := fc_crel hS.rel h3
      rw [h3']
      dsimp only
      by_cases h4 : handler = none
      · simp only [if_pos h4]
        by_cases h5 : s.clock = 0
        · simp only [if_pos h5, flush_true]
          exact ⟨q, Sim_mk rfl (hS.congr rfl rfl rfl)⟩
        simp only [if_neg h5]
        have hni : nb → no_install callee := fun h =>
          wordProps.no_install_find_code _ _ _ _ _ _ _ ⟨hS.nic h, h3⟩
        have hS0 : SInv bits nb sc (call_env args1 ss (dec_clock s)) l := hS.congr rfl rfl rfl
        obtain ⟨perm1, H⟩ := callee_sim hC callee (call_env args1 ss (dec_clock s)) l
          hS0 hni (ih callee _ rfl (by show s.clock - 1 < s.clock; omega)) args1.length (hdom args1)
          t k a n c col hb q
        have e0 : ∀ perm, call_env args1 ss (dec_clock {s with permute := perm}) =
          {call_env args1 ss (dec_clock s) with permute := perm} := fun _ => rfl
        have e1 : call_env args1 ss (dec_clock (tr G cc l {s with permute := q})) =
          tr G cc l {call_env args1 ss (dec_clock s) with permute := q} := rfl
        rw [e1]
        by_cases hbad : bad_fun_return (evaluate (callee,
            {call_env args1 ss (dec_clock s) with permute := perm1})).1
        · refine ⟨perm1, ?_⟩
          rw [e0, if_pos hbad]; exact Sim_err
        rcases H with H | ⟨l', loc, p, H, h6, h7, h8⟩
        · refine ⟨perm1, ?_⟩
          rw [e0, if_neg hbad]; exact Or.inl H
        have h6 := h6.resolve_left hbad
        subst h6
        rw [H]
        dsimp only
        rw [if_neg hbad]
        by_cases hne : (evaluate (callee,
            {call_env args1 ss (dec_clock s) with permute := perm1})).1 = some .Error
        · refine ⟨perm1, ?_⟩
          rw [e0, if_neg hbad]; exact Or.inl hne
        obtain ⟨perm3, W⟩ := swap callee _ hne p
        refine ⟨perm3, ?_⟩
        have W' : evaluate (callee, {call_env args1 ss (dec_clock s) with permute := perm3}) = _ := W
        rw [e0, W']
        dsimp only
        rw [if_neg hbad]
        exact Or.inr ⟨l', rfl, h7, h8⟩
      · simp only [if_neg h4]; exact ⟨q, Sim_err⟩
    · simp only [ev_Call_some, hg, hg', show (tr G cc l {s with permute := q}).code = l from rfl,
        show (tr G cc l {s with permute := q}).stack_size = s.stack_size from rfl,
        show (tr G cc l {s with permute := q}).locals = s.locals from rfl,
        show (tr G cc l {s with permute := q}).clock = s.clock from rfl]
      cases h1 : get_vars args s with
      | none => exact ⟨q, Sim_err⟩
      | some xs =>
      dsimp only
      by_cases h2 : bad_dest_args dest args
      · simp only [if_pos h2]; exact ⟨q, Sim_err⟩
      simp only [if_neg h2]
      cases h3 : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
      | none => exact ⟨q, Sim_err⟩
      | some fc =>
      obtain ⟨args1, callee, ss⟩ := fc
      obtain ⟨t, k, a, n, c, col, hb, h3'⟩ := fc_crel hS.rel h3
      rw [h3']
      dsimp only
      by_cases h4 : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
      · simp only [if_pos h4]; exact ⟨q, Sim_err⟩
      simp only [if_neg h4]
      cases cut_envs names s.locals with
      | none => exact ⟨q, Sim_err⟩
      | some envs =>
      dsimp only
      by_cases h5 : s.clock = 0
      · simp only [if_pos h5, flush_true]
        exact ⟨q, Sim_mk rfl (hS.congr rfl rfl rfl)⟩
      simp only [if_neg h5]
      have hni : nb → no_install callee := fun h =>
        wordProps.no_install_find_code _ _ _ _ _ _ _ ⟨hS.nic h, h3⟩
      generalize hSS : callSt args1 ss envs handler {s with permute := q} = S
      have hSc : S.clock = s.clock - 1 := by rw [← hSS]; rfl
      have hSt : S.termdep = s.termdep := by rw [← hSS]; rfl
      have hS0 : SInv bits nb sc S l := by rw [← hSS]; exact hS.congr rfl rfl rfl
      have hSl : sptree.domain S.locals = HOL.LIST_TO_SET (word_alloc.even_list args1.length) := by
        rw [← hSS]; exact hdom args1
      have e0 : ∀ perm, callSt args1 ss envs handler {s with permute := cn (q 0) perm} =
          {S with permute := perm} := by
        intro perm; rw [← hSS]; rfl
      have e1 : callSt args1 ss envs handler (tr G cc l {s with permute := q}) =
          tr G cc l {S with permute := S.permute} := by
        rw [← hSS]; rfl
      rw [e1]
      obtain ⟨perm1, H⟩ := callee_sim hC callee S l hS0 hni
        (ih callee _ hSt (by omega)) args1.length hSl t k a n c col hb S.permute
      have ck := evaluate_ck callee {S with permute := perm1}
      have ck1 : (evaluate (callee, {S with permute := perm1})).2.clock ≤ S.clock := ck.1
      have ck2 : (evaluate (callee, {S with permute := perm1})).2.termdep = S.termdep := ck.2
      by_cases hbad : (evaluate (callee, {S with permute := perm1})).1 = some .Error ∨
          bad_fun_return (evaluate (callee, {S with permute := perm1})).1
      · refine ⟨cn (q 0) perm1, Or.inl ?_⟩
        rw [e0]
        exact callRet_bad ns envs rh l1 l2 handler _ hbad
      obtain ⟨hne, hbad⟩ := not_or.mp hbad
      obtain ⟨l', loc, p, H, h6, h7, h8⟩ := H.resolve_left hne
      have h6 := h6.resolve_left hbad
      subst h6
      rw [H]
      have hS1 : SInv bits nb sc {S with permute := perm1} l := hS0.congr rfl rfl rfl
      have hS2 := hS1.step hni h7 h8
      obtain ⟨perm2, K⟩ := callRet_sim ns envs rh l1 l2 handler
        (evaluate (callee, {S with permute := perm1})).1 (evaluate (callee, {S with permute := perm1})).2 l'
        (fun q u a1 a2 => ih q u (a1.trans (ck2.trans hSt)) (by omega)) hS2
        (fun h => (ni_call (hn h)).1) (fun h => (ni_call (hn h)).2) p
      obtain ⟨perm3, W⟩ := swap callee _ hne perm2
      refine ⟨cn (q 0) perm3, ?_⟩
      rw [e0]
      rw [show evaluate (callee, {S with permute := perm3}) = _ from W]
      exact K

end Aux.M13PartJ
