import CakeML.Aux.M11PartC.BviEval
import CakeML.Aux.PartA.Spt

/-! `do_app` only touches the data part of the state; code is only extended -/

open Classical
noncomputable section
namespace Aux.M11PartC.BviTr
open HOL bvi bviSem
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
local notation "evaluate" => bviSem.evaluate
set_option maxHeartbeats 4000000

variable {κ κ' φ : Type}

/-- the data part of `s` in the BVL state `t` -/
def castL (t : bvlSem.state κ' φ) (s : bvlSem.state κ φ) : bvlSem.state κ' φ :=
  {t with refs := s.refs, clock := s.clock, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle}

def mapL (t : bvlSem.state κ' φ) (r : result (bvlSem.v × bvlSem.state κ φ) bvlSem.v) :
    result (bvlSem.v × bvlSem.state κ' φ) bvlSem.v :=
  match r with | .Rval (v,s) => Rval (v,castL t s) | .Rerr e => Rerr e

theorem bvl_app (op : closLang.op) (h1 : op ≠ .Install) (h2 : ∀ n, op ≠ .Label n) (h3 : ∀ g, op ≠ .GlobOp g)
    (vs : List bvlSem.v) (t : bvlSem.state κ' φ) (s : bvlSem.state κ φ) :
    bvlSem.do_app op vs (castL t s) = mapL t (bvlSem.do_app op vs s) := by
  cases op with
  | Install => exact absurd rfl h1
  | Label n => exact absurd rfl (h2 n)
  | GlobOp g => exact absurd rfl (h3 g)
  | BlockOp b =>
    simp only [bvlSem.do_app, castL]
    repeat' first | rfl | split
  | MemOp b =>
    simp only [bvlSem.do_app, castL]
    repeat' first | rfl | split
  | IntOp b =>
    cases b <;> simp only [bvlSem.do_app, castL]
    all_goals repeat' first | rfl | split
  | WordOp b =>
    simp only [bvlSem.do_app, castL]
    repeat' first | rfl | split
  | FFI b =>
    simp only [bvlSem.do_app, castL]
    repeat' first | rfl | split
  | ThunkOp b =>
    simp only [bvlSem.do_app, castL]
    repeat' first | rfl | split

/-- the data part of `s` in the BVI state `t` -/
def tr (t : bviSem.state κ' φ) (s : bviSem.state κ φ) : bviSem.state κ' φ :=
  {t with refs := s.refs, clock := s.clock, arch_width := s.arch_width, global := s.global, ffi := s.ffi,
          ptr_eq_oracle := s.ptr_eq_oracle}

def mapA (t : bviSem.state κ' φ) (r : Option (Option (bvlSem.v × bviSem.state κ φ))) :
    Option (Option (bvlSem.v × bviSem.state κ' φ)) :=
  r.map (fun q => q.map (fun p => (p.1,tr t p.2)))

def mapR {α : Type} (t : bviSem.state κ' φ) (r : result (bvlSem.v × bviSem.state κ φ) α) :
    result (bvlSem.v × bviSem.state κ' φ) α :=
  match r with | .Rval (v,s) => Rval (v,tr t s) | .Rerr e => Rerr e

theorem aux_app (op : closLang.op) (h2 : ∀ n, op ≠ .Label n)
    (vs : List bvlSem.v) (t : bviSem.state κ' φ) (s : bviSem.state κ φ) :
    do_app_aux op vs (tr t s) = mapA t (do_app_aux op vs s) := by
  unfold do_app_aux
  simp only [tr]
  split
  all_goals first
    | exact absurd rfl (h2 _)
    | rfl
    | skip
  all_goals repeat' first
    | rfl
    | (unfold mapA; rw [Option.map_map]; rfl)
    | (rcases finalise_cons _ s.refs with _|_ <;> rfl)
    | split

theorem aux_none (op : closLang.op) (vs : List bvlSem.v) (s : bviSem.state κ φ) (h : do_app_aux op vs s = some none) :
    (∀ n, op ≠ .Label n) ∧ ∀ g, op ≠ .GlobOp g := by
  constructor
  · rintro n rfl
    simp only [do_app_aux] at h
    split at h <;> cases h
  · rintro g rfl
    cases g <;> simp only [do_app_aux] at h
    all_goals repeat' first
      | (cases h; done)
      | (rcases hg : s.global with _|_ <;> rw [hg] at h <;> cases h; done)
      | split at h

theorem app_tr (op : closLang.op) (h1 : op ≠ .Install) (h2 : ∀ n, op ≠ .Label n)
    (vs : List bvlSem.v) (t : bviSem.state κ' φ) (s : bviSem.state κ φ) :
    do_app op vs (tr t s) = mapR t (do_app op vs s) := by
  rw [do_app, do_app, if_neg h1, if_neg h1, aux_app op h2]
  rcases h : do_app_aux op vs s with _|_|⟨v,s2⟩
  · rfl
  · have h3 := (aux_none op vs s h).2
    have h4 : bvi_to_bvl (tr t s) = castL (bvi_to_bvl (tr t s)) (bvi_to_bvl s) := rfl
    simp only [mapA, Option.map]
    rw [h4, bvl_app op h1 h2 h3]
    rcases bvlSem.do_app op vs (bvi_to_bvl s) with ⟨v,s2⟩|⟨_|_⟩ <;> rfl
  · rfl

theorem tr_self (s : bviSem.state κ φ) : tr s s = s := rfl

theorem label_app (n : Nat) (vs : List bvlSem.v) (s : bviSem.state κ φ) :
    do_app (.Label n) vs s = if vs = [] ∧ sptree.domain s.code n then Rval (.CodePtr n,s) else Rerr (Rabort Rtype_error) := by
  rw [do_app, if_neg (by simp)]
  simp only [do_app_aux]
  by_cases h : vs = [] ∧ sptree.domain s.code n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- the state after an operation -/
theorem app_state (op : closLang.op) (h1 : op ≠ .Install) (vs : List bvlSem.v) (s s2 : bviSem.state κ φ)
    (v : bvlSem.v) (h : do_app op vs s = Rval (v,s2)) : s2 = tr s s2 := by
  by_cases h2 : ∃ n, op = .Label n
  · obtain ⟨n, rfl⟩ := h2
    rw [label_app] at h
    split at h <;> cases h
    rfl
  · have h3 := app_tr op h1 (fun n hn => h2 ⟨n, hn⟩) vs s s
    rw [tr_self, h] at h3
    simp only [mapR, semanticPrimitives.result.Rval.injEq, Prod.mk.injEq, true_and] at h3
    exact h3

/-! code is only extended -/

theorem inst_code (vs : List bvlSem.v) (s s2 : bviSem.state κ φ) (v : bvlSem.v)
    (h : do_install (α := exn_or_ret) vs s = Rval (v,s2)) :
    ∃ p, s2.code = sptree.union s.code p := by
  unfold bviSem.do_install at h
  dsimp +zetaHave only at h
  repeat' first
    | (solve |
        simp +zetaHave only [semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        exact ⟨_, rfl⟩)
    | split at h
  all_goals cases h

theorem app_code (op : closLang.op) (vs : List bvlSem.v) (s s2 : bviSem.state κ φ) (v : bvlSem.v)
    (h : do_app op vs s = Rval (v,s2)) (k : Nat) (c) (hc : sptree.lookup k s.code = some c) :
    sptree.lookup k s2.code = some c := by
  by_cases h1 : op = .Install
  · subst h1
    rw [do_app, if_pos rfl] at h
    obtain ⟨p, hp⟩ := inst_code _ _ _ _ h
    rw [hp, _root_.Aux.lookup_union, hc]
  · rw [app_state op h1 vs s s2 v h]; exact hc

theorem ev_code (k : Nat) (c) (xs : List bvi.exp) (env : List bvlSem.v) (s t : bviSem.state κ φ) (r)
    (h : evaluate (xs,env,s) = (r,t)) (hc : sptree.lookup k s.code = some c) : sptree.lookup k t.code = some c := by
  have bound :
      ∀ p : List bvi.exp × List bvlSem.v × bviSem.state κ φ,
        ∀ res t, evaluate p = (res,t) → sptree.lookup k p.2.2.code = some c → sptree.lookup k t.code = some c := by
    intro p
    fun_induction bviSem.evaluate p
    all_goals simp only [bvi_fix] at *
    all_goals intro res t he
    all_goals try grind (splits := 12) only [app_code,bviSem.dec_clock]
  exact bound _ _ _ h hc

end Aux.M11PartC.BviTr
