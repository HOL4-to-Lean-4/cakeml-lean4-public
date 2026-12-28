import CakeML.Aux.M19PartN.Space
import CakeML.Aux.M19PartN.Call

noncomputable section
open Classical HOL
namespace Aux.M19PartN
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
open wordSem (Result Loc FinalFFI TimeOut NotEnoughSpace Exception Word word_loc)
open dataSem (v)
open data_to_word (config comp adjust_var adjust_sets)
open data_to_word_gcProof
open backendProps (option_le)
open sptree (lookup)
open Aux.M12PartC (ev_Seq ev_If evaluate_ck ev_Call_none ev_Call_some)
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {A C F : Type} [Nonempty A] [Nonempty C] [Nonempty F]
variable {c : config} {s u : dataSem.state C F} {t z : wordSem.state A C F}
  {n l i j : Nat} {ls : List (Nat × Nat)} {r : DR}
  {p : wordLang.prog} {q : Option (wordSem.result A)}

open ast (thunk_mode Evaluated NotEvaluated)
open data_to_word (real_addr list_Seq)
open data_to_word_memoryProof (get_real_addr)
open dataSem (cut_env pop_env set_var)
abbrev Ret := Option (Nat × spt Unit)

def forced (s : dataSem.state C F) (ret : Ret) (loc : Nat) (a x : v) :
    thunk_mode → DR × dataSem.state C F
  | .Evaluated =>
    match ret with
    | none => (some (Rval [x]),dataSem.flush_state False s)
    | some (d,ns) =>
      match cut_env ns s.locals with
      | none => (err,s)
      | some env => (none,set_var d x {s with locals := env})
  | .NotEvaluated =>
    match dataSem.find_code (some loc) [a,x] s.code s.stack_frame_sizes with
    | none => (err,s)
    | some (ys,d,ss) =>
      match ret with
      | none =>
        if s.clock = 0 then (some (Rerr (Rabort Rtimeout_error)),{s with locals := LN,stack := []})
        else
          match dataSem.evaluate (d,dataSem.call_env ys ss (dataSem.dec_clock s)) with
          | (none,z) => (err,z)
          | (some res,z) => (some res,z)
      | some (dest,ns) =>
        match cut_env ns s.locals with
        | none => (err,s)
        | some env =>
          let s1 := dataSem.call_env ys ss (dataSem.push_env env False (dataSem.dec_clock s))
          if s.clock = 0 then (some (Rerr (Rabort Rtimeout_error)),{s1 with locals := LN,stack := []})
          else
            match dataSem.fix_clock s1 (dataSem.evaluate (d,s1)) with
            | (none,z) => (err,z)
            | (some (.Rval xs),z) =>
              if LENGTH xs = 1 then
                match pop_env z with
                | none => (err,z)
                | some z' => (none,set_var dest (HD xs) z')
              else (err,z)
            | (some (.Rerr e),z) => (some (Rerr e),z)

abbrev argExp (c : config) : wordLang.exp :=
  .Load (.Op .Add [.Var 1,.Const (Int.ofNat (asm.arch_bytes c.arch_width))])

def immediate (ret : Ret) (src : Nat) : wordLang.prog :=
  match ret with
  | none => .Return 0 [adjust_var src]
  | some (dest,_) => .Assign (adjust_var dest) (.Var (adjust_var src))

def fetch (c : config) (ret : Ret) : wordLang.prog :=
  match ret with
  | none => .Seq (.Assign 1 (argExp c)) (.Return 0 [1])
  | some (dest,_) => .Assign (adjust_var dest) (argExp c)

def invoke (n l : Nat) (ret : Ret) (loc src : Nat) : wordLang.prog :=
  match ret with
  | none => .Call none (some loc) [0,adjust_var src,5] none
  | some (d,ns) => .Call (some ([adjust_var d],adjust_sets ns,.Skip,n,l)) (some loc) [adjust_var src,5] none

abbrev maskExp : wordLang.exp := .Op .And [.Load (.Var 1),.Const (Int.ofNat 60)]
abbrev testThunk (c : config) (n l : Nat) (ret : Ret) (loc src : Nat) : wordLang.prog :=
  .Seq (.Assign 1 (real_addr c (adjust_var src)))
    (.Seq (.Assign 3 maskExp)
      (.If .Equal 3 (.Imm 56) (fetch c ret)
        (.If .NotEqual 3 (.Imm 24) (immediate ret src)
          (.Seq (.Assign 5 (argExp c)) (invoke n l ret loc src)))))

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem goodDim {a} (hr : state_rel c i j s t a ls) : misc.good_dimindex A :=
  hr.2.2.2.2.2.2.2.1

theorem encodes (hr : state_rel c i j s t none ls) :
    ∃ h, data_to_word.encode_header c (8+6) 1 = some h := by
  obtain ⟨_,_,_,_,_,_,hm,_⟩ := roots hr
  obtain ⟨_,_,_,hlen,hw,hb,_⟩ := hm
  change c.len_size ≠ 0 at hlen
  change c.len_size + 9 < dimindex A at hb
  change asm.arch_width_bits c.arch_width = dimindex A at hw
  unfold data_to_word.encode_header
  refine ⟨_,if_pos ?_⟩
  rw [hw]
  refine ⟨Nat.lt_of_lt_of_le (show 8+6 < 2^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_,
    Nat.lt_of_lt_of_le (show 1 < 2^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  all_goals rcases goodDim hr with e | e <;> rw [e] <;> decide

theorem forceProg (hr : state_rel c i j s t none ls) (n l : Nat) (ret : Ret) (loc src : Nat) :
    (comp c n l (.Force ret loc src)).1 =
      .If .Test (adjust_var src) (.Imm 1) (immediate ret src) (testThunk c n l ret loc src) := by
  obtain ⟨x,h⟩ := encodes hr
  rw [comp]
  unfold data_to_word.force_thunk
  rw [h]
  rcases ret with _ | ⟨d,ns⟩ <;> rfl

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem withRoots {xs} (h : state_rel c i j s t none ls) (m : Roots c s t xs) :
    state_rel c i j s t (some xs) ls := by
  obtain ⟨a,b,d,e,f,g,k,o,l,p1,p2,_,p4,p5,p6,p7,p8,p9,p10,p11,_⟩ := h
  exact ⟨a,b,d,e,f,g,k,o,l,p1,p2,by simp,p4,p5,p6,p7,p8,p9,p10,p11,m⟩

omit [Nonempty A] [Nonempty C] [Nonempty F] in
theorem rootsOdd {xs} (m : Roots c s t xs) (k : Nat) (w : word_loc A) (odd : ODD k) :
    Roots c s (wordSem.set_var k w t) xs := by
  have eq : joined s.locals (sptree.insert k w t.locals) = joined s.locals t.locals :=
    join_env_locals_insert_odd _ _ _ _ odd
  simp only [Roots,wordSem.set_var,eq]
  exact m

theorem stateOdd (h : state_rel c i j s t none ls) (k : Nat) (w : word_loc A) (odd : ODD k) :
    state_rel c i j s (wordSem.set_var k w t) none ls := by
  have m := rootsOdd (xs := []) (roots h) k w odd
  obtain ⟨a,b,d,e,f,g,or',o,l,p1,p2,hz,hv,p5,p6,p7,p8,p9,p10,p11,_⟩ := h
  refine ⟨a,b,d,e,f,g,or',o,l,p1,p2,?_,?_,p5,p6,p7,p8,p9,p10,p11,m⟩
  · intro _
    exact (Aux.lookup_insert_ne _ _ _ _ (by rintro rfl; exact odd)).trans (hz rfl)
  · intro x hx
    have ne : adjust_var x ≠ k := by
      rw [Aux.ODD_iff] at odd
      unfold adjust_var; omega
    simp only [wordSem.set_var,Aux.lookup_insert,if_neg ne]
    exact hv x hx

theorem forceValue {x a : v} {w : word_loc A} {ret : Ret} {loc : Nat}
    (hr : state_rel c i j s t none ls) (hp : ptr_eq_link c s t) (m : Roots c s t [(x,w)])
    (he : forced s ret loc a x Evaluated = (r,u)) (hn : r ≠ err)
    (retE : ret = none → ∃ z, wordSem.evaluate (p,t) = (some (Result (Loc i j) [w]),z) ∧
      state_rel c i j (dataSem.flush_state False s) z (some [(x,w)]) ls ∧ ptr_eq_link c s z)
    (putE : ∀ d ns, ret = some (d,ns) → wordSem.evaluate (p,t) = (none,wordSem.set_var (adjust_var d) w t)) :
    Sim c i j ls t p r u := by
  rcases ret with _ | ⟨d,ns⟩
  · rw [forced] at he
    cases he
    obtain ⟨z,ez,rel,pr⟩ := retE rfl
    refine exactSim ez (bound rel) (by simp) ⟨[w],rfl,?_,rfl,?_⟩
    · simpa only [ZIP] using rel
    · simpa [ptr_eq_link,dataSem.flush_state] using pr
  · rw [forced] at he
    split at he
    · cases he; contradiction
    next env ec =>
      cases he
      have hv := storeOne hr m d
      have rel := data_to_word_assign_commonProof.state_rel_cut_state_opt_set_var
        c i j d x s _ ls ns {s with locals := env} ⟨hv,by simp [dataSem.cut_state_opt,dataSem.cut_state,ec]⟩
      exact doneSim (putE _ _ rfl) rel hp

theorem immediateSim {x a : v} {w : word_loc A} {ret : Ret} {loc src : Nat}
    (hr : state_rel c i j s t none ls) (hp : ptr_eq_link c s t) (m : Roots c s t [(x,w)])
    (he : forced s ret loc a x Evaluated = (r,u)) (hn : r ≠ err)
    (hw : wordSem.get_var (adjust_var src) t = some w) :
    Sim c i j ls t (immediate ret src) r u := by
  apply forceValue hr hp m he hn
  · rintro rfl
    refine ⟨_,?_,flushRel hr m,by simpa [ptr_eq_link,wordSem.flush_state] using hp⟩
    rw [immediate,wordSem.evaluate,show wordSem.get_var 0 t = _ from zero hr]
    simp [wordSem.get_vars,hw]
  · rintro d ns rfl
    simp only [immediate]
    rw [wordSem.evaluate,wordSem.word_exp,hw]

theorem fetchSim {x a : v} {w : word_loc A} {ret : Ret} {loc : Nat}
    (hr : state_rel c i j s t none ls) (hp : ptr_eq_link c s t) (m : Roots c s t [(x,w)])
    (he : forced s ret loc a x Evaluated = (r,u)) (hn : r ≠ err)
    (hw : wordSem.word_exp t (argExp c) = some w) : Sim c i j ls t (fetch c ret) r u := by
  apply forceValue hr hp m he hn
  · rintro rfl
    have rel := stateOdd hr 1 w (by simp [ODD])
    have m' := rootsOdd m 1 w (by simp [ODD])
    refine ⟨_,?_,flushRel rel m',by simpa [ptr_eq_link,wordSem.flush_state,wordSem.set_var] using hp⟩
    rw [fetch,ev_Seq,wordSem.evaluate,hw]
    dsimp only
    rw [if_pos rfl,wordSem.evaluate,show wordSem.get_var 0 _ = _ from zero rel]
    simp [wordSem.get_vars,wordSem.get_var,wordSem.set_var,Aux.lookup_insert_same]
  · rintro d ns rfl
    simp only [fetch]
    rw [wordSem.evaluate,hw]

end Aux.M19PartN
