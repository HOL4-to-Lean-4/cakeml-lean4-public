import CakeML.Aux.M11PartD.InlineBase

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL bviSem bvi_inline
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 1000000

/-- The state after a successful Install. -/
def installed {κ φ : Type} (s : state κ φ) : state κ φ :=
  {s with
    code := sptree.union s.code (sptree.fromAList (s.compile_oracle 0).2)
    compile_oracle := fun n => s.compile_oracle (n+1)
    ptr_eq_oracle := fun n => s.ptr_eq_oracle (n+1)}

/-- What a successful Install needs. -/
def InstallOk {κ φ : Type} (args : List bvlSem.v) (s : state κ φ) (x : bvlSem.v) : Prop :=
  ∃ v1 v2 bytes data k q ps, args = [v1,v2,.Number (Int.ofNat (List.length data))] ∧
    bvlSem.v_to_mlstring s.refs v1 = some bytes ∧ bvlSem.v_to_words v2 = some data ∧
    (s.compile_oracle 0).2 = (k,q)::ps ∧
    (∀ p ∈ (s.compile_oracle 0).2, ¬ sptree.domain s.code p.1) ∧
    ((s.compile_oracle 0).2.map Prod.fst).Nodup ∧
    s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 =
      some (bytes,data,(s.compile_oracle 1).1) ∧
    x = .CodePtr k

theorem installIff {α κ φ : Type} (args : List bvlSem.v) (s s' : state κ φ) (x) :
    do_install (α := α) args s = Rval (x,s') ↔ InstallOk args s x ∧ s' = installed s := by
  constructor
  · intro h
    refine ⟨?_,installFrame _ _ _ _ h⟩
    obtain ⟨srefs,sclock,saw,sglob,scomp,sorc,scode,sffi,spe⟩ := s
    rcases args with _ | ⟨v1,_ | ⟨v2,_ | ⟨vl2,_ | ⟨w,l⟩⟩⟩⟩ <;>
      unfold do_install at h <;> dsimp only at h <;> try (cases h; done)
    revert h
    rcases hb : bvlSem.v_to_mlstring srefs v1 with _ | bytes
    · intro h; cases h
    rcases hd : bvlSem.v_to_words v2 with _ | data
    · intro h; cases h
    intro h
    dsimp only at h
    by_cases h1 : vl2 ≠ .Number (Int.ofNat data.length)
    · rw [if_pos h1] at h
      cases h
    rw [if_neg h1] at h
    rcases ho : sorc 0 with ⟨cfg,progs⟩
    rw [ho] at h
    dsimp only at h
    by_cases h2 : (∀ p ∈ progs, ¬sptree.domain scode p.1) ∧ (progs.map Prod.fst).Nodup
    · rw [if_pos h2] at h
      rcases hc : scomp cfg progs with _ | ⟨bytes',data',cfg'⟩
      · rw [hc] at h
        cases h
      rw [hc] at h
      rcases progs with _ | ⟨⟨n,q⟩,ps⟩
      · cases h
      dsimp only at h
      by_cases h3 : bytes = bytes' ∧ data = data' ∧ (sorc (0+1)).1 = cfg'
      · rw [if_pos h3] at h
        cases h
        obtain ⟨rfl,rfl,rfl⟩ := h3
        refine ⟨v1,v2,bytes,data,n,q,ps,by rw [not_not.1 h1],hb,hd,?_,?_,?_,?_,rfl⟩
        · exact congrArg Prod.snd ho
        · dsimp only
          rw [ho]
          exact h2.1
        · dsimp only
          rw [ho]
          exact h2.2
        · dsimp only
          rw [ho]
          exact hc
      · rw [if_neg h3] at h
        cases h
    · rw [if_neg h2] at h
      cases h
  · rintro ⟨⟨v1,v2,bytes,data,k,q,ps,rfl,hb,hd,hp,hn,hu,hc,rfl⟩,rfl⟩
    obtain ⟨srefs,sclock,saw,sglob,scomp,sorc,scode,sffi,spe⟩ := s
    unfold do_install installed
    dsimp only at *
    rw [hb,hd]
    dsimp only
    rw [if_neg (not_not_intro rfl)]
    rcases ho : sorc 0 with ⟨cfg,progs⟩
    rw [ho] at hp hn hu hc
    dsimp only at hp hn hu hc ⊢
    subst hp
    rw [if_pos ⟨hn,hu⟩,hc]
    dsimp only
    rw [if_pos ⟨rfl,rfl,rfl⟩]

theorem bumpBump {κ φ : Type} (a b : Nat) (s : state κ φ) : bump b (bump a s) = bump (a+b) s := by
  simp only [bump,Nat.add_assoc]

/-- More extra clock for a run that ended without a timeout. -/
theorem moreBump {κ φ : Type} (a b : Nat) (xs env) (s : state κ φ) (r s')
    (h : evaluate (xs,env,bump a s) = (r,s')) (hr : r ≠ Rerr (Rabort Rtimeout_error)) :
    evaluate (xs,env,bump (a+b) s) = (r,bump b s') := by
  rw [← bumpBump]
  exact evalBump b _ _ _ _ _ h hr

theorem decBump {κ φ : Type} (t e : Nat) (s : state κ φ) (h : s.clock ≠ 0) :
    dec_clock (t+1) (bump (t+e) s) = bump e (dec_clock 1 s) := by
  simp only [dec_clock,bump]
  congr 1
  omega

theorem decOne {κ φ : Type} (e : Nat) (s : state κ φ) (h : s.clock ≠ 0) :
    dec_clock 1 (bump e s) = bump e (dec_clock 1 s) := by
  simp only [dec_clock,bump]
  congr 1
  omega

theorem decTick {κ φ : Type} (e : Nat) (s : state κ φ) : dec_clock 1 (bump (e+1) s) = bump e s := by
  simp only [dec_clock,bump]
  congr 1

theorem alKeys {α : Type} (l : List (Nat × α)) (x : Nat) :
    (∃ v, ALOOKUP l x = some v) ↔ x ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p l ih =>
    obtain ⟨n,q⟩ := p
    by_cases hxn : n = x
    · simp [ALOOKUP,hxn]
    · simp only [ALOOKUP,if_neg hxn,ih,List.map_cons,List.mem_cons]
      exact ⟨Or.inr,fun h => h.resolve_left (fun h => hxn h.symm)⟩

theorem domainAList {α β : Type} (l : List (Nat × α)) (l' : List (Nat × β))
    (h : l.map Prod.fst = l'.map Prod.fst) :
    sptree.domain (sptree.fromAList l) = sptree.domain (sptree.fromAList l') := by
  funext x
  apply propext
  rw [_root_.Aux.domain_iff,_root_.Aux.domain_iff,_root_.Aux.lookup_fromAList,
    _root_.Aux.lookup_fromAList,alKeys,alKeys,h]

theorem bumpClock {κ φ : Type} (k : Nat) (s : state κ φ) : (bump k s).clock = s.clock + k := rfl
theorem bumpCode {κ φ : Type} (k : Nat) (s : state κ φ) : (bump k s).code = s.code := rfl
theorem bumpRefs {κ φ : Type} (k : Nat) (s : state κ φ) : (bump k s).refs = s.refs := rfl

end Aux.M11PartD
