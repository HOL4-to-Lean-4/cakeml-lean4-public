import CakeML.Semantics.SemanticPrimitives

open HOL mlstring ast semanticPrimitives ffi
namespace Aux

def UniformResult (run : (α : Type) → ffi_state α → Option ((List (store_v v) × ffi_state α) × result v v)) : Prop :=
  (∀ α f, run α f = none) ∨
  (∃ st x, ∀ α f, run α f = some ((st, f), Rval x)) ∨
  (∃ st x, ∀ α f, run α f = some ((st, f), Rerr (Rraise x)))

theorem uniformNone : UniformResult (fun _ _ => none) := Or.inl (fun _ _ => rfl)

theorem uniformValue (st : List (store_v v)) (x : v) :
    UniformResult (fun _ f => some ((st, f), Rval x)) := Or.inr (Or.inl ⟨st, x, fun _ _ => rfl⟩)

theorem uniformRaise (st : List (store_v v)) (x : v) :
    UniformResult (fun _ f => some ((st, f), Rerr (Rraise x))) := Or.inr (Or.inr ⟨st, x, fun _ _ => rfl⟩)

local macro (name := finishUniform) "finishUniform" : tactic =>
  `(tactic| (dsimp only [do_app]; repeat' first
    | exact uniformNone | exact uniformValue _ _ | exact uniformRaise _ _ | split))

set_option maxHeartbeats 8000000 in
theorem nonForeign {st : List (store_v v)} {o : op} (args : List v) (hn : ∀ n, o ≠ FFI n) :
    UniformResult (fun _ f => do_app (st, f) o args) := by
  cases o with
  | PtrEq | Opapp | Eval => exact uniformNone
  | FFI n => exact (hn n rfl).elim
  | Env_id =>
    rcases args with _ | ⟨x,args⟩ <;> try exact uniformNone
    cases x <;> try exact uniformNone
    · rename_i stamp fields
      cases stamp <;> try exact uniformNone
      rcases fields with _ | ⟨a,fields⟩ <;> try exact uniformNone
      rcases fields with _ | ⟨b,fields⟩ <;> try exact uniformNone
      cases fields <;> try exact uniformNone
      cases args <;> first | exact uniformNone | exact uniformValue _ _
    · rename_i env id
      cases id
      cases args <;> first | exact uniformNone | exact uniformValue _ _
  | ThunkOp th =>
    dsimp only [do_app, semanticPrimitives.thunk_op]
    repeat' first | exact uniformNone | exact uniformValue _ _ | split
  | ListAppend | Equality | PolyCompare | Test _ _ =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Opassign =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Opref | Implode | Explode | Strcat | VfromList | FromTo _ _ =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Opderef | Aw8length | Vlength | Alength =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Aw8alloc | Strsub | Strsub_unsafe | ConfigGC =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | XorAw8Str_unsafe | Vsub_unsafe | Vsub | Asub | Asub_unsafe =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Aw8ScanEq | Aw8ScanNeq =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases x3 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x4,args⟩ <;> try exact uniformNone
    cases x4 <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Aw8update | Aw8update_unsafe | CopyAw8Str | CopyVecVec | CopyArrVec =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases x3 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Aw8updateBit | Aw8updateBit_unsafe | Aupdate | Aupdate_unsafe =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | CopyStrStr =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases x3 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | CopyStrAw8 =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases x3 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x4,args⟩ <;> try exact uniformNone
    cases x4 <;> try exact uniformNone
    rcases args with _ | ⟨x5,args⟩ <;> try exact uniformNone
    cases x5 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | CopyAw8Aw8 | CopyVecArr | CopyArrArr =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases x3 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x4,args⟩ <;> try exact uniformNone
    cases x4 <;> try exact uniformNone
    rcases args with _ | ⟨x5,args⟩ <;> try exact uniformNone
    cases x5 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | StrScanEq | StrScanNeq =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases x2 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x3,args⟩ <;> try exact uniformNone
    cases x3 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x4,args⟩ <;> try exact uniformNone
    cases x4 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Strlen =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | Aalloc =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i literal
    cases literal <;> try exact uniformNone
    rcases args with _ | ⟨x2,args⟩ <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | AallocEmpty =>
    rcases args with _ | ⟨x1,args⟩ <;> try exact uniformNone
    cases x1 <;> try exact uniformNone
    rename_i stamp fields
    cases stamp <;> try exact uniformNone
    cases fields <;> try exact uniformNone
    cases args <;> try exact uniformNone
    finishUniform
  | AallocFixed | Arith _ _ | UnsafeIndexArith _ | UnsafeIndexTest _ =>
    finishUniform

noncomputable def foreignReturn {α : Type} (st : List (store_v v)) (f : ffi_state α) (n conf : mlstring)
    (l : Nat) (ws : List word8) : (List (store_v v) × ffi_state α) × result v v :=
  match call_FFI f (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws with
  | FFI_final oc => ((st, f), Rerr (Rabort (Rffi_error oc)))
  | FFI_return f' bs => ((LUPDATE (W8array bs) l st, f'), Rval (Conv none []))

theorem foreignCases (st : List (store_v v)) (n : mlstring) (args : List v) :
    (∀ α (f : ffi_state α), do_app (st, f) (FFI n) args = none) ∨
    ∃ conf l ws b, args = [Litv (StrLit conf), Loc b l] ∧ store_lookup l st = some (W8array ws) ∧
      ∀ α (f : ffi_state α), do_app (st, f) (FFI n) args = some (foreignReturn st f n conf l ws) := by
  rcases args with _ | ⟨x, args⟩ <;> try exact Or.inl (fun _ _ => rfl)
  cases x <;> try exact Or.inl (fun _ _ => rfl)
  rename_i lit
  cases lit <;> try exact Or.inl (fun _ _ => rfl)
  rcases args with _ | ⟨y, args⟩ <;> try exact Or.inl (fun _ _ => rfl)
  cases y <;> try exact Or.inl (fun _ _ => rfl)
  rename_i conf b l
  cases args <;> try exact Or.inl (fun _ _ => rfl)
  cases hl : store_lookup l st with
  | none => exact Or.inl (fun _ _ => by dsimp only [do_app]; rw [hl])
  | some sv =>
    cases sv with
    | W8array ws =>
      refine Or.inr ⟨conf, l, ws, b, rfl, hl, ?_⟩
      intro α f
      have ha (bs : List word8) : store_assign l (W8array bs) st = some (LUPDATE (W8array bs) l st) := by
        unfold store_lookup at hl
        split at hl
        · simp only [Option.some.injEq] at hl
          simp [store_assign, ‹l < LENGTH st›, hl, store_v_same_type]
        · contradiction
      dsimp only [do_app]
      simp only [hl, foreignReturn]
      cases call_FFI f (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws <;> simp [ha]
    | _ => exact Or.inl (fun _ _ => by dsimp only [do_app]; rw [hl])

theorem foreignOutcomes {α : Type} (st : List (store_v v)) (f : ffi_state α) (n conf : mlstring)
    (l : Nat) (ws : List word8) :
    (∀ β (g : ffi_state β), foreignReturn st g n conf l ws = ((LUPDATE (W8array ws) l st, g), Rval (Conv none []))) ∨
    (∃ oc, foreignReturn st f n conf l ws = ((st, f), Rerr (Rabort (Rffi_error oc)))) ∨
    ∃ s' ws', n ≠ mlit "" ∧ f.oracle (ExtCall n) f.ffi_state (MAP (n2w ∘ ORD) (explode conf)) ws = Oracle_return s' ws' ∧
      LENGTH ws = LENGTH ws' ∧ foreignReturn st f n conf l ws =
        ((LUPDATE (W8array ws') l st, {f with ffi_state := s', io_events := f.io_events ++
            [IO_event (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) (ZIP (ws,ws'))]}), Rval (Conv none [])) := by
  classical
  by_cases hn : n = implode []
  · subst n; left; intro β g; simp [foreignReturn, call_FFI]
  · have hne : ExtCall n ≠ ExtCall (implode []) := fun h => hn (ffiname.ExtCall.inj h)
    cases h : f.oracle (ExtCall n) f.ffi_state (MAP (n2w ∘ ORD) (explode conf)) ws with
    | Oracle_final oc => exact Or.inr (Or.inl ⟨Final_event (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws oc, by simp [foreignReturn, call_FFI, hne, h]⟩)
    | Oracle_return s' bs =>
      by_cases hl : LENGTH bs = LENGTH ws
      · exact Or.inr (Or.inr ⟨s', bs, hn, rfl, hl.symm, by simp [foreignReturn, call_FFI, hne, h, hl]⟩)
      · exact Or.inr (Or.inl ⟨Final_event (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws FFI_failed, by simp [foreignReturn, call_FFI, hne, h, hl]⟩)

theorem appAbort {α : Type} (st : List (store_v v)) (f : ffi_state α) (o : op) (args : List v)
    (s' : List (store_v v) × ffi_state α) (a : abort)
    (h : do_app (st, f) o args = some (s', Rerr (Rabort a))) :
    s' = (st, f) ∧ ∃ oc, a = Rffi_error oc := by
  classical
  by_cases hn : ∃ n, o = FFI n
  · obtain ⟨n,rfl⟩ := hn
    rcases foreignCases st n args with he | ⟨conf, l, ws, b, _, _, he⟩
    · rw [he α f] at h; contradiction
    · rw [he α f] at h
      unfold foreignReturn at h
      split at h <;> cases h <;> exact ⟨rfl, _, rfl⟩
  · rcases nonForeign (st := st) args (fun n h => hn ⟨n,h⟩) with he | ⟨s,x,he⟩ | ⟨s,x,he⟩ <;>
      dsimp only at he <;> rw [he α f] at h <;> cases h

end Aux
