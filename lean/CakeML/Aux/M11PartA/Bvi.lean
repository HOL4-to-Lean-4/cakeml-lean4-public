/-
  Simulation of the primitive operations of BVI for an arbitrary value relation, on top of `App`.
-/
import CakeML.Aux.M11PartA.App

open Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Aux.M11PartA
open HOL bvlSem
open semanticPrimitives (Rval)

variable {R : v → v → Prop} {F : Nat → Nat → Prop} {κ κ' φ : Type}

/-- The related outcomes of a primitive operation of BVI. -/
inductive OutI (R : v → v → Prop) (F : Nat → Nat → Prop) (s : bviSem.state κ φ) (s' : bviSem.state κ' φ) :
    v → bviSem.state κ φ → v → bviSem.state κ' φ → Prop
  | same {x x'} : R x x' → OutI R F s s' x s x' s'
  | orc {x x'} (o) : R x x' → OutI R F s s' x { s with ptr_eq_oracle := o } x' { s' with ptr_eq_oracle := o }
  | upd (p p' a a' g) : F p p' → refR R a a' →
      OutI R F s s' bvlSem.Unit { s with refs := FUPDATE s.refs (p, a), ffi := g }
        bvlSem.Unit { s' with refs := FUPDATE s'.refs (p', a'), ffi := g }
  | alloc (b a a') : refR R a a' →
      OutI R F s s' (.RefPtr b (fresh s.refs)) { s with refs := FUPDATE s.refs (fresh s.refs, a) }
        (.RefPtr b (fresh s'.refs)) { s' with refs := FUPDATE s'.refs (fresh s'.refs, a') }
  | glob (p p') : F p p' →
      OutI R F s s' bvlSem.Unit { s with global := some p } bvlSem.Unit { s' with global := some p' }

section
variable {s : bviSem.state κ φ} {s' : bviSem.state κ' φ} {vs vs' : List v} {x : v} {t : bviSem.state κ φ}
  {op : closLang.op}

theorem split_app (h0 : op ≠ .Install) (h : bviSem.do_app op vs s = Rval (x, t)) :
    bviSem.do_app_aux op vs s = some (some (x, t)) ∨
    (bviSem.do_app_aux op vs s = some none ∧
      ∃ u, bvlSem.do_app op vs (bviSem.bvi_to_bvl s) = Rval (x, u) ∧ t = bviSem.bvl_to_bvi u s) := by
  unfold bviSem.do_app at h
  rw [if_neg h0] at h
  split at h
  · cases h
  · rename_i ha; cases h; exact Or.inl ha
  · rename_i ha
    split at h
    · rename_i hb; cases h; exact Or.inr ⟨ha, _, hb, rfl⟩
    · cases h
    · cases h

theorem of_aux (h0 : op ≠ .Install) (h : bviSem.do_app_aux op vs s = some (some (x, t))) :
    bviSem.do_app op vs s = Rval (x, t) := by
  unfold bviSem.do_app
  rw [if_neg h0, h]

theorem via (h0 : op ≠ .Install) (h : bviSem.do_app op vs s = Rval (x, t))
    (ha : bviSem.do_app_aux op vs s = some none) (ha' : bviSem.do_app_aux op vs' s' = some none)
    (hsim : ∀ x t, bvlSem.do_app op vs (bviSem.bvi_to_bvl s) = Rval (x, t) →
      ∃ x' t', bvlSem.do_app op vs' (bviSem.bvi_to_bvl s') = Rval (x', t') ∧
        Out R F (bviSem.bvi_to_bvl s) (bviSem.bvi_to_bvl s') x t x' t') :
    ∃ x' t', bviSem.do_app op vs' s' = Rval (x', t') ∧ OutI R F s s' x t x' t' := by
  rcases split_app h0 h with hb | ⟨_, u, hb, rfl⟩
  · rw [ha] at hb; cases hb
  · obtain ⟨x', t', h1, h2⟩ := hsim _ _ hb
    refine ⟨x', bviSem.bvl_to_bvi t' s', ?_, ?_⟩
    · unfold bviSem.do_app
      rw [if_neg h0, ha']
      dsimp only
      rw [h1]
    · clear h hb h1
      cases h2 with
      | same hr => exact .same hr
      | orc o hr => exact .orc o hr
      | upd p p' a a' g hp hr => exact .upd p p' a a' g hp hr
      | alloc b a a' hr => exact .alloc b a a' hr

theorem fin_id {r : fmap Nat (ref v)} {y : v}
    (hy : ∀ b p, y = .RefPtr b p → ∃ a, FLOOKUP r p = some a ∧ ∀ tag fin l c q, a ≠ .MutBlock tag fin l c q) :
    bviSem.finalise_cons y r = some (y, r) := by
  unfold bviSem.finalise_cons
  cases y with
  | RefPtr b p =>
    obtain ⟨a, h1, h2⟩ := hy b p rfl
    simp only [bviSem.Aux.finaliseFuel, h1]
  | _ => rfl

theorem small_none {o : backend_common.smallnum_op} (h : ∀ i j, vs ≠ [.Number i, .Number j]) :
    bviSem.do_app_aux (.IntOp (.Smallnum o)) vs s = some none := by
  unfold bviSem.do_app_aux
  split <;> first
    | rfl
    | (rename_i he hv; exact absurd hv (h _ _))
    | (rename_i he; cases he; done)
    | (rename_i he _; cases he; done)
    | (rename_i he; cases he; exact absurd rfl (h _ _))

local macro "aux_at" h:ident : tactic =>
  `(tactic| (unfold bviSem.do_app_aux at $h:ident; dsimp only at $h:ident))
local macro "aux" : tactic => `(tactic| (unfold bviSem.do_app_aux; dsimp only))

theorem sim_bvi (V : VR R F) (Q : RR R F s.refs s'.refs) (hw : s'.arch_width = s.arch_width)
    (hg : OPTREL F s.global s'.global) (hf : s'.ffi = s.ffi) (ho : s'.ptr_eq_oracle = s.ptr_eq_oracle)
    (hdom : ∀ l, sptree.domain s.code l → sptree.domain s'.code l)
    (hnm : ∀ p tag fin l c r, FLOOKUP s.refs p ≠ some (.MutBlock tag fin l c r))
    (h1 : op ≠ .Install) (h2 : ∀ ps, op ≠ .BlockOp (.Build ps)) (h3 : ∀ tag i, op ≠ .MemOp (.MutCons tag i))
    (hv : LIST_REL R vs vs') (h : bviSem.do_app op vs s = Rval (x, t)) :
    ∃ x' t', bviSem.do_app op vs' s' = Rval (x', t') ∧ OutI R F s s' x t x' t' := by
  have hgs : ∀ p, s.global = some p → ∃ p', s'.global = some p' ∧ F p p' := by
    intro p hp
    rw [hp] at hg
    cases hp' : s'.global with
    | none => rw [hp'] at hg; exact hg.elim
    | some p' => rw [hp'] at hg; exact ⟨p', rfl, hg⟩
  cases op with
  | Install => exact absurd rfl h1
  | WordOp o => exact via h1 h rfl rfl (fun _ _ h => sim_word V hv h)
  | FFI n => exact via h1 h rfl rfl (fun _ _ h => sim_ffi V Q hf hv h)
  | ThunkOp o => exact via h1 h rfl rfl (fun _ _ h => sim_thunk V Q hf hv h)
  | Label l =>
    rcases split_app h1 h with ha | ⟨ha, _⟩
    · aux_at ha
      split at ha
      · rename_i hc
        cases ha
        obtain ⟨rfl, hl⟩ := hc
        cases LR_nil.1 hv
        exact ⟨_, s', of_aux h1 (by aux; rw [if_pos ⟨rfl, hdom _ hl⟩]), .same ((V.code _ _).2 rfl)⟩
      · cases ha
    · aux_at ha
      split at ha <;> cases ha
  | IntOp o =>
    cases o with
    | Smallnum o =>
      by_cases hp : ∃ i j, vs = [.Number i, .Number j]
      · obtain ⟨i, j, rfl⟩ := hp
        simp only [LR_cons, LR_nil, V.num] at hv
        obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
        rcases split_app h1 h with ha | ⟨ha, _⟩
        · aux_at ha
          split at ha
          · cases ha
          · rename_i n hn
            cases ha
            exact ⟨.Number n, s', of_aux h1 (by aux; rw [hw, hn]), .same (V.atom_refl (atomic_Number n))⟩
          · rename_i b hn
            cases ha
            exact ⟨Boolv b, s', of_aux h1 (by aux; rw [hw, hn]), .same (V.atom_refl (atomic_Boolv b))⟩
        · aux_at ha
          split at ha <;> cases ha
      · refine via h1 h (small_none fun i j he => hp ⟨i, j, he⟩) (small_none fun i j he => hp ?_)
          (fun _ _ h => sim_int V Q hv h)
        subst he
        match vs, hv, hp with
        | [], hv, _ => exact hv.elim
        | [a], hv, _ => exact hv.2.elim
        | [a, b], hv, _ =>
          have e1 : ∀ (a : v) (i : Int), R a (.Number i) → a = .Number i := by
            intro a i ha
            cases a with
            | Number k => exact ((V.num _ _).1 ha).symm
            | Word64 k => cases (V.word _ _).1 ha
            | CodePtr k => cases (V.code _ _).1 ha
            | RefPtr c p => obtain ⟨_, h, _⟩ := (V.ptr _ _ _).1 ha; cases h
            | Block c p => obtain ⟨_, h, _⟩ := (V.block _ _ _).1 ha; cases h
          exact ⟨i, j, by rw [e1 a i hv.1, e1 b j hv.2.1]⟩
        | _ :: _ :: _ :: _, hv, _ => exact hv.2.2.elim
    | IsSmallnum a =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · cases ha
          simp only [LR_cons, LR_nil, V.num] at hv
          obtain ⟨_, _, rfl, rfl, rfl⟩ := hv
          exact ⟨_, s', of_aux h1 (by aux; rw [hw]), .same (V.atom_refl (atomic_Boolv _))⟩
        · cases ha
      · aux_at ha
        split at ha <;> cases ha
    | Const i =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · rename_i hc
          cases ha
          obtain ⟨hs, rfl⟩ := hc
          cases LR_nil.1 hv
          exact ⟨_, s', of_aux h1 (by aux; rw [if_pos ⟨hs, rfl⟩]), .same (V.atom_refl (atomic_Number _))⟩
        · cases ha
      · aux_at ha
        split at ha <;> cases ha
    | _ => exact via h1 h rfl rfl (fun _ _ h => sim_int V Q hv h)
  | GlobOp g =>
    cases g with
    | AllocGlobal => rcases split_app h1 h with ha | ⟨ha, _⟩ <;> cases ha
    | GlobalsPtr =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · rename_i hc
          subst hc
          cases LR_nil.1 hv
          cases hp : s.global with
          | none => rw [hp] at ha; cases ha
          | some p =>
            rw [hp] at ha; cases ha
            obtain ⟨p', hp', hF⟩ := hgs p hp
            exact ⟨.RefPtr True p', s', of_aux h1 (by aux; rw [if_pos rfl, hp']; rfl),
              .same ((V.ptr _ _ _).2 ⟨p', rfl, hF⟩)⟩
        · cases ha
      · aux_at ha
        split at ha
        · cases hp : s.global with
          | none => rw [hp] at ha; cases ha
          | some p => rw [hp] at ha; cases ha
        · cases ha
    | SetGlobalsPtr =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · split at ha
          · rename_i hb
            cases ha
            simp only [LR_cons, LR_nil, V.ptr] at hv
            obtain ⟨_, _, rfl, ⟨p', rfl, hF⟩, rfl⟩ := hv
            exact ⟨bvlSem.Unit, _, of_aux h1 (by aux; rw [if_pos hb]), .glob _ _ hF⟩
          · cases ha
        · cases ha
      · aux_at ha
        split at ha
        · split at ha <;> cases ha
        · cases ha
    | Global n =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · rename_i p hp
          split at ha
          · rename_i xs hl
            split at ha
            · rename_i hc
              cases ha
              cases LR_nil.1 hv
              obtain ⟨p', hp', hF⟩ := hgs p hp
              obtain ⟨ys, hy, hr⟩ := Q.val hF hl
              exact ⟨_, s', of_aux h1 (by
                aux; rw [hp']; dsimp only; rw [hy]; dsimp only
                rw [if_pos (show n < LENGTH ys by rw [← LEN hr]; exact hc)]), .same (LIST_REL_EL hr n hc)⟩
            · cases ha
          · cases ha
        · cases ha
      · aux_at ha
        split at ha
        · split at ha
          · split at ha <;> cases ha
          · cases ha
        · cases ha
    | SetGlobal n =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · rename_i y p hp
          split at ha
          · rename_i xs hl
            split at ha
            · rename_i hc
              cases ha
              simp only [LR_cons, LR_nil] at hv
              obtain ⟨z, _, rfl, hz, rfl⟩ := hv
              obtain ⟨p', hp', hF⟩ := hgs p hp
              obtain ⟨ys, hy, hr⟩ := Q.val hF hl
              exact ⟨bvlSem.Unit, _, of_aux h1 (by
                aux; rw [hp']; dsimp only; rw [hy]; dsimp only
                rw [if_pos (show n < LENGTH ys by rw [← LEN hr]; exact hc), hf]),
                .upd _ _ _ _ s.ffi hF (.val _ _ (LIST_REL_set hz n hr))⟩
            · cases ha
          · cases ha
        · cases ha
      · aux_at ha
        split at ha
        · split at ha
          · split at ha <;> cases ha
          · cases ha
        · cases ha
  | BlockOp o =>
    cases o with
    | FromList n =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · split at ha
          · rename_i ws hl
            split at ha
            · rename_i hc
              cases ha
              subst hc
              simp only [LR_cons, LR_nil, V.num] at hv
              obtain ⟨_, _, rfl, rfl, y, _, rfl, hy, rfl⟩ := hv
              obtain ⟨ys, hy', hr⟩ := V.lst _ _ _ hl hy
              have he : ws.length = ys.length := LEN hr
              exact ⟨_, s', of_aux h1 (by aux; rw [hy']; dsimp only; rw [if_pos (by rw [he])]),
                .same ((V.block _ _ _).2 ⟨_, rfl, hr⟩)⟩
            · cases ha
          · cases ha
        · cases ha
      · aux_at ha
        split at ha
        · split at ha
          · split at ha <;> cases ha
          · cases ha
        · cases ha
    | Build ps => exact absurd rfl (h2 ps)
    | _ => exact via h1 h rfl rfl (fun _ _ h => sim_block V Q ho (by intro ps hh; cases hh) hv h)
  | MemOp o =>
    cases o with
    | MutCons tag i => exact absurd rfl (h3 tag i)
    | FromListByte => rcases split_app h1 h with ha | ⟨ha, _⟩ <;> cases ha
    | ToListByte => rcases split_app h1 h with ha | ⟨ha, _⟩ <;> cases ha
    | ConcatByteVec => rcases split_app h1 h with ha | ⟨ha, _⟩ <;> cases ha
    | RefByte f =>
      rcases split_app h1 h with ha | ⟨ha, _⟩
      · aux_at ha
        split at ha
        · split at ha
          · rename_i hc
            cases ha
            simp only [LR_cons, LR_nil, V.num] at hv
            obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
            exact ⟨_, _, of_aux h1 (by aux; exact if_pos hc), .alloc _ _ _ (.byte _ _)⟩
          · cases ha
        · cases ha
      · aux_at ha
        split at ha
        · split at ha <;> cases ha
        · cases ha
    | UpdateCons =>
      rcases split_app h1 h with ha | ⟨_, u, hb, _⟩
      · unfold bviSem.do_app_aux at ha
        split at ha <;> first
          | (cases ha; done)
          | (rename_i he _; cases he; done)
          | (rename_i he; cases he; done)
          | (split at ha
             · rename_i hl; exact absurd hl (hnm _ _ _ _ _ _)
             · cases ha)
      · unfold bvlSem.do_app at hb; cases hb
    | FinaliseCons =>
      rcases split_app h1 h with ha | ⟨_, u, hb, _⟩
      · match vs, hv, ha with
        | [], _, ha => cases ha
        | _ :: _ :: _, _, ha => cases ha
        | [y], hv, ha =>
          simp only [LR_cons, LR_nil] at hv
          obtain ⟨z, _, rfl, hz, rfl⟩ := hv
          have e1 : bviSem.finalise_cons y s.refs = some (y, s.refs) ∨ bviSem.finalise_cons y s.refs = none := by
            by_cases hy : ∃ b p, y = .RefPtr b p ∧ FLOOKUP s.refs p = none
            · obtain ⟨b, p, rfl, hl⟩ := hy
              right
              simp only [bviSem.finalise_cons, bviSem.Aux.finaliseFuel, hl]
            · left
              apply fin_id
              intro b p hp
              cases hl : FLOOKUP s.refs p with
              | none => exact absurd ⟨b, p, hp, hl⟩ hy
              | some a => exact ⟨a, rfl, fun tag fin l c r he => hnm p tag fin l c r (he ▸ hl)⟩
          have e2 : bviSem.finalise_cons z s'.refs = some (z, s'.refs) := by
            apply fin_id
            rintro b p' rfl
            cases y with
            | Number k => cases (V.num _ _).1 hz
            | Word64 k => cases (V.word _ _).1 hz
            | CodePtr k => cases (V.code _ _).1 hz
            | Block c p => obtain ⟨_, h, _⟩ := (V.block _ _ _).1 hz; cases h
            | RefPtr c p =>
              obtain ⟨q, h, hF⟩ := (V.ptr _ _ _).1 hz
              cases h
              obtain ⟨a, a', _, h2, h3⟩ := Q.lk _ _ hF
              refine ⟨a', h2, ?_⟩
              intro tag fin l c r he
              subst he
              cases h3
          have ha : (bviSem.finalise_cons y s.refs).map (fun (v, refs') => some (v, {s with refs := refs'})) =
            some (some (x, t)) := ha
          rcases e1 with e1 | e1
          · rw [e1] at ha
            cases ha
            exact ⟨z, s', of_aux h1 (by
              show (bviSem.finalise_cons z s'.refs).map (fun (v, refs') => some (v, {s' with refs := refs'})) = _
              rw [e2]; rfl), .same hz⟩
          · rw [e1] at ha; cases ha
      · unfold bvlSem.do_app at hb; cases hb
    | _ => exact via h1 h rfl rfl (fun _ _ h => sim_mem V Q hf (by intro hh; cases hh) (by intro hh; cases hh)
        (by intro hh; cases hh) hv h)

end

end Aux.M11PartA
