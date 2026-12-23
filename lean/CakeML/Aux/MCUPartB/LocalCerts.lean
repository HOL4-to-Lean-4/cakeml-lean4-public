/-
  Auxiliary (part B of the saved certificates): records, the exceptions and the allocation of the state for the example
  with a local state.
-/
import CakeML.Aux.MCUPartB.MonadRules
import CakeML.Aux.MCUPartB.Curry
import CakeML.Aux.M7PartE.SexpCerts
import CakeML.Translator.Monadic.Examples.ArrayLocalStateProg

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» ml_monadBase ml_prog
open ml_monad_translatorBase array_local_stateProg
open ml_monad_translator
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-! records with ten fields -/

section
variable {env : sem_env v} {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 Q : v → Prop}
  {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 : ast.exp}

theorem con10 {n : «namespace».id mlstring mlstring} {s : stamp} (h : getName env.c n = some (10, s))
    (h0 : ml_translator.Eval env e0 P0) (h1 : ml_translator.Eval env e1 P1) (h2 : ml_translator.Eval env e2 P2)
    (h3 : ml_translator.Eval env e3 P3) (h4 : ml_translator.Eval env e4 P4) (h5 : ml_translator.Eval env e5 P5)
    (h6 : ml_translator.Eval env e6 P6) (h7 : ml_translator.Eval env e7 P7) (h8 : ml_translator.Eval env e8 P8)
    (h9 : ml_translator.Eval env e9 P9)
    (g : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9, P0 x0 → P1 x1 → P2 x2 → P3 x3 → P4 x4 → P5 x5 → P6 x6 → P7 x7 →
      P8 x8 → P9 x9 → Q (Conv (some s) [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9])) :
    ml_translator.Eval env (ast.Con (some n) [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]) Q := by
  rw [getName_eq] at h
  refine Eval_Con env Q n [(P0, e0), (P1, e1), (P2, e2), (P3, e3), (P4, e4), (P5, e5), (P6, e6), (P7, e7),
    (P8, e8), (P9, e9)] s ⟨h, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, trivial⟩, ?_⟩
  intro vs hv
  match vs, hv with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9], hv =>
    simp only [LIST_REL, and_true] at hv
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hv
    exact g _ _ _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
end

/-- certificate of a field of a record -/
macro "rec_sel_cert" : tactic => `(tactic| (
  refine _root_.Aux.M7PartE.clA fun x u hu => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, e, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hu
  subst e
  exact _root_.Aux.M7PartE.matV rfl rfl (_root_.Aux.M7PartE.varE rfl (by assumption))))

/-- one component of an updated record -/
macro "rec_fld_cert" f:ident h:ident : term => `(term| by
  first
  | exact _root_.Aux.M7PartE.varE rfl $h
  | exact _root_.Aux.M7PartE.apE (_root_.Aux.M7PartE.varE rfl (_root_.Aux.M7PartE.arr1 $f))
      (_root_.Aux.M7PartE.varE rfl $h)
  | exact _root_.Aux.M7PartE.apE (_root_.Aux.M7PartE.varE rfl ($f _)) (_root_.Aux.M7PartE.varE rfl $h))

/-- certificate of the update of a field of a record -/
macro "rec_upd_cert" : tactic => `(tactic| (
  refine _root_.Aux.M7PartE.clA fun f w hf => _root_.Aux.M7PartE.funA fun x u hu => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, e, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hu
  subst e
  exact _root_.Aux.M7PartE.matV rfl rfl (_root_.Aux.MCUPartB.con10 rfl
    (rec_fld_cert hf h0) (rec_fld_cert hf h1) (rec_fld_cert hf h2) (rec_fld_cert hf h3) (rec_fld_cert hf h4)
    (rec_fld_cert hf h5) (rec_fld_cert hf h6) (rec_fld_cert hf h7) (rec_fld_cert hf h8) (rec_fld_cert hf h9)
    fun _ _ _ _ _ _ _ _ _ _ p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 =>
      ⟨_, _, _, _, _, _, _, _, _, _, rfl, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩)))

theorem iRef1 : Arrow INIT_STATE_TYPE NUM init_state.ref1 recordtypeinit_stateseldefref1_v := by rec_sel_cert
theorem iRef2 : Arrow INIT_STATE_TYPE INT init_state.ref2 recordtypeinit_stateseldefref2_v := by rec_sel_cert
theorem iFarray1 : Arrow INIT_STATE_TYPE (PAIR_TYPE NUM NUM) init_state.farray1 recordtypeinit_stateseldeffarray1_v := by
  rec_sel_cert
theorem iFarray2 : Arrow INIT_STATE_TYPE (PAIR_TYPE NUM INT) init_state.farray2 recordtypeinit_stateseldeffarray2_v := by
  rec_sel_cert
theorem iFbarray : Arrow INIT_STATE_TYPE (PAIR_TYPE NUM (WORD (α := Fin 8))) init_state.fbarray
    recordtypeinit_stateseldeffbarray_v := by rec_sel_cert
theorem iFbits : Arrow INIT_STATE_TYPE NUM init_state.fbits recordtypeinit_stateseldeffbits_v := by rec_sel_cert

theorem iUpdRef1 : Arrow (Arrow NUM NUM) (Arrow INIT_STATE_TYPE INIT_STATE_TYPE) init_state.ref1_fupd
    recordtypeinit_stateseldefref1_fupd_v := by rec_upd_cert

section
variable {α β : Type} {a : α → v → Prop} {b : β → v → Prop}

theorem lFst : Arrow (PAIR_TYPE a b) a Prod.fst fst_v :=
  clA fun x _ hu => pairMatE (x := x) (varE rfl hu) rfl fun _ _ _ _ he hy _ => by subst he; exact varE rfl hy

theorem lSnd : Arrow (PAIR_TYPE a b) b Prod.snd snd_v :=
  clA fun x _ hu => pairMatE (x := x) (varE rfl hu) rfl fun _ _ _ _ he _ hz => by subst he; exact varE rfl hz
end

/-! allocation of the state -/

theorem repEq {α : Type} (x : α) : ∀ n, List.replicate n x = REPLICATE n x
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, repEq x n]; rfl

section
variable {env : sem_env v} {P : v → Prop} {body : ast.exp}

theorem allocAll {st : state_refs} {n1 n2 x2 n3 x3 n4 x4 r2 r1 : ast.exp}
    {k1 k2 k3 k4 : Nat} {w2 : word8} {w3 : Int} {w4 : Nat} (p : ffi_proj Unit)
    (q1 : st.fbits = REPLICATE (8 * k1) False) (q2 : st.fbarray = REPLICATE k2 w2)
    (q3 : st.farray2 = REPLICATE k3 w3) (q4 : st.farray1 = REPLICATE k4 w4)
    (q5 : st.rbits = []) (q6 : st.rbarray = []) (q7 : st.rarray2 = []) (q8 : st.rarray1 = [])
    (e1 : ml_translator.Eval env n1 (NUM k1))
    (e2 : ∀ a9, ml_translator.Eval (write (mlit "fbits") a9 env) n2 (NUM k2))
    (f2 : ∀ a9, ml_translator.Eval (write (mlit "fbits") a9 env) x2 (WORD (α := Fin 8) w2))
    (e3 : ∀ a8 a9, ml_translator.Eval (write (mlit "fbarray") a8 (write (mlit "fbits") a9 env)) n3 (NUM k3))
    (f3 : ∀ a8 a9, ml_translator.Eval (write (mlit "fbarray") a8 (write (mlit "fbits") a9 env)) x3 (INT w3))
    (e4 : ∀ a7 a8 a9, ml_translator.Eval (write (mlit "farray2") a7 (write (mlit "fbarray") a8
      (write (mlit "fbits") a9 env))) n4 (NUM k4))
    (f4 : ∀ a7 a8 a9, ml_translator.Eval (write (mlit "farray2") a7 (write (mlit "fbarray") a8
      (write (mlit "fbits") a9 env))) x4 (NUM w4))
    (e5 : ∀ a2 a3 a4 a5 a6 a7 a8 a9, ml_translator.Eval (write (mlit "rarray1") a2 (write (mlit "rarray2") a3
      (write (mlit "rbarray") a4 (write (mlit "rbits") a5 (write (mlit "farray1") a6 (write (mlit "farray2") a7
      (write (mlit "fbarray") a8 (write (mlit "fbits") a9 env)))))))) r2 (INT st.ref2))
    (e6 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9, ml_translator.Eval (write (mlit "ref2") a1 (write (mlit "rarray1") a2
      (write (mlit "rarray2") a3 (write (mlit "rbarray") a4 (write (mlit "rbits") a5 (write (mlit "farray1") a6
      (write (mlit "farray2") a7 (write (mlit "fbarray") a8 (write (mlit "fbits") a9 env))))))))) r1 (NUM st.ref1))
    (hb : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, EvalSt (write (mlit "ref1") a0 (write (mlit "ref2") a1
      (write (mlit "rarray1") a2 (write (mlit "rarray2") a3 (write (mlit "rbarray") a4 (write (mlit "rbits") a5
      (write (mlit "farray1") a6 (write (mlit "farray2") a7 (write (mlit "fbarray") a8
      (write (mlit "fbits") a9 env)))))))))) st body P (STATE_REFS a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, p)) :
    ml_translator.Eval env
      (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [n1, ast.Lit (ast.Word8 0)])
      (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [n2, x2])
      (ast.Let (some (mlit "farray2")) (ast.App Aalloc [n3, x3])
      (ast.Let (some (mlit "farray1")) (ast.App Aalloc [n4, x4])
      (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 0)]])
      (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 0)]])
      (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]])
      (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]])
      (ast.Let (some (mlit "ref2")) (ast.App Opref [r2])
      (ast.Let (some (mlit "ref1")) (ast.App Opref [r1]) body)))))))))) P := by
  refine EvalSt_to_Eval env st _ P p ?_
  refine EvalSt_BitAlloc p _ _ k1 state_refs.fbits _ _ _ _ _ q1 e1 fun a9 => ?_
  refine EvalSt_W8Alloc p _ _ k2 _ w2 state_refs.fbarray _ _ _ _ _ q2 (e2 a9) (f2 a9) fun a8 => ?_
  refine EvalSt_Alloc p _ _ k3 _ w3 state_refs.farray2 _ INT _ _ _ _ q3 (e3 a8 a9) (f3 a8 a9) fun a7 => ?_
  refine EvalSt_Alloc p _ _ k4 _ w4 state_refs.farray1 _ NUM _ _ _ _ q4 (e4 a7 a8 a9) (f4 a7 a8 a9) fun a6 => ?_
  refine EvalSt_BitAllocEmpty p _ state_refs.rbits _ _ _ _ _ q5 fun a5 => ?_
  refine EvalSt_W8AllocEmpty p _ state_refs.rbarray _ _ _ _ _ q6 fun a4 => ?_
  refine EvalSt_AllocEmpty p _ state_refs.rarray2 _ INT () _ _ _ _ q7 fun a3 => ?_
  refine EvalSt_AllocEmpty p _ state_refs.rarray1 _ NUM () _ _ _ _ q8 fun a2 => ?_
  refine EvalSt_Opref p _ _ state_refs.ref2 _ INT () _ _ _ _ (e5 a2 a3 a4 a5 a6 a7 a8 a9) fun a1 => ?_
  refine EvalSt_Opref p _ _ state_refs.ref1 _ NUM () _ _ _ _ (e6 a1 a2 a3 a4 a5 a6 a7 a8 a9) fun a0 => ?_
  have := hb a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
  have e : STATE_REFS a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = fun s =>
      STAR (REF_REL NUM a0 s.ref1) (STAR (REF_REL INT a1 s.ref2) (STAR (RARRAY_REL NUM a2 s.rarray1)
      (STAR (RARRAY_REL INT a3 s.rarray2) (STAR (RW8ARRAY a4 s.rbarray) (STAR (RBITARRAY a5 s.rbits)
      (STAR (ARRAY_REL NUM a6 s.farray1) (STAR (ARRAY_REL INT a7 s.farray2) (STAR (W8ARRAY a8 s.fbarray)
      (STAR (BITARRAY a9 s.fbits) emp))))))))) := by
    funext s
    rw [H_STAR_emp]
    rfl
  rw [e] at this
  exact this

/-- the literals of `crun_testN` -/
theorem crunAlloc (p : ffi_proj Unit)
    (hb : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, EvalSt (write (mlit "ref1") a0 (write (mlit "ref2") a1
      (write (mlit "rarray1") a2 (write (mlit "rarray2") a3 (write (mlit "rbarray") a4 (write (mlit "rbits") a5
      (write (mlit "farray1") a6 (write (mlit "farray2") a7 (write (mlit "fbarray") a8
      (write (mlit "fbits") a9 env))))))))))
      ⟨0, 0, [], [], List.replicate 10 0, List.replicate 11 0, List.replicate 12 (n2w 0), [],
        List.replicate (8 * 2) False, []⟩ body P (STATE_REFS a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, p)) :
    ml_translator.Eval env
      (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))])
      (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))])
      (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)])
      (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)])
      (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]])
      (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]])
      (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]])
      (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]])
      (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)])
      (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) body)))))))))) P :=
  allocAll (k1 := 2) (k2 := 12) (k3 := 11) (k4 := 10) (w2 := n2w 0) (w3 := 0) (w4 := 0) p
    rfl rfl rfl rfl rfl rfl rfl rfl (litNum 2 (by decide)) (fun _ => litNum 12 (by decide)) (fun _ => lit8 _)
    (fun _ _ => litNum 11 (by decide)) (fun _ _ => intE 0) (fun _ _ _ => litNum 10 (by decide))
    (fun _ _ _ => litNum 0 (by decide)) (fun _ _ _ _ _ _ _ _ => intE 0)
    (fun _ _ _ _ _ _ _ _ _ => litNum 0 (by decide)) hb

/-- the expressions of `run_testN` -/
theorem runAlloc (p : ffi_proj Unit) {s : init_state} {u : v}
    (hs : s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = [])
    (g1 : getName env.v (Short (mlit "fst")) = some fst_v) (g2 : getName env.v (Short (mlit "snd")) = some snd_v)
    (g3 : getName env.v (Short (mlit "recordtypeinit_stateseldefref1")) = some recordtypeinit_stateseldefref1_v)
    (g4 : getName env.v (Short (mlit "recordtypeinit_stateseldefref2")) = some recordtypeinit_stateseldefref2_v)
    (g5 : getName env.v (Short (mlit "recordtypeinit_stateseldeffarray1")) = some recordtypeinit_stateseldeffarray1_v)
    (g6 : getName env.v (Short (mlit "recordtypeinit_stateseldeffarray2")) = some recordtypeinit_stateseldeffarray2_v)
    (g7 : getName env.v (Short (mlit "recordtypeinit_stateseldeffbarray")) = some recordtypeinit_stateseldeffbarray_v)
    (g8 : getName env.v (Short (mlit "recordtypeinit_stateseldeffbits")) = some recordtypeinit_stateseldeffbits_v)
    (hu : INIT_STATE_TYPE s u)
    (hb : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, EvalSt (write (mlit "ref1") a0 (write (mlit "ref2") a1
      (write (mlit "rarray1") a2 (write (mlit "rarray2") a3 (write (mlit "rbarray") a4 (write (mlit "rbits") a5
      (write (mlit "farray1") a6 (write (mlit "farray2") a7 (write (mlit "fbarray") a8
      (write (mlit "fbits") a9 (write (mlit "v1_state_") u env)))))))))))
      ⟨s.ref1, s.ref2, s.rarray1, s.rarray2, List.replicate s.farray1.1 s.farray1.2,
        List.replicate s.farray2.1 s.farray2.2, List.replicate s.fbarray.1 s.fbarray.2, s.rbarray,
        List.replicate (8 * s.fbits) False, s.rbits⟩ body P (STATE_REFS a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, p)) :
    ml_translator.Eval (write (mlit "v1_state_") u env)
      (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))])
      (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]])
      (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]])
      (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]])
      (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]])
      (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]])
      (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]])
      (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]])
      (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]])
      (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) body)))))))))) P := by
  obtain ⟨⟨bv, bm⟩, c⟩ := env
  obtain ⟨s1, s2, s3, s4⟩ := hs
  exact allocAll (k1 := s.fbits) (k2 := s.fbarray.1) (k3 := s.farray2.1) (k4 := s.farray1.1) (w2 := s.fbarray.2)
    (w3 := s.farray2.2) (w4 := s.farray1.2) p (repEq _ _) (repEq _ _) (repEq _ _) (repEq _ _)
    s4 s3 s2 s1
    (apE (varE g8 (arr1 (x := s) iFbits)) (varE rfl hu))
    (fun _ => apE (varE g1 (arr1 (x := s.fbarray) lFst)) (apE (varE g7 (arr1 (x := s) iFbarray)) (varE rfl hu)))
    (fun _ => apE (varE g2 (arr1 (x := s.fbarray) lSnd)) (apE (varE g7 (arr1 (x := s) iFbarray)) (varE rfl hu)))
    (fun _ _ => apE (varE g1 (arr1 (x := s.farray2) lFst)) (apE (varE g6 (arr1 (x := s) iFarray2)) (varE rfl hu)))
    (fun _ _ => apE (varE g2 (arr1 (x := s.farray2) lSnd)) (apE (varE g6 (arr1 (x := s) iFarray2)) (varE rfl hu)))
    (fun _ _ _ => apE (varE g1 (arr1 (x := s.farray1) lFst)) (apE (varE g5 (arr1 (x := s) iFarray1)) (varE rfl hu)))
    (fun _ _ _ => apE (varE g2 (arr1 (x := s.farray1) lSnd)) (apE (varE g5 (arr1 (x := s) iFarray1)) (varE rfl hu)))
    (fun _ _ _ _ _ _ _ _ => apE (varE g4 (arr1 (x := s) iRef2)) (varE rfl hu))
    (fun _ _ _ _ _ _ _ _ _ => apE (varE g3 (arr1 (x := s) iRef1)) (varE rfl hu)) hb
end

/-! the call of a test function -/

section
variable {α β γ δ σ φ : Type} {env : sem_env v}

theorem runBody {st : σ} {t n : mlstring} {b e : ast.exp} {x : M σ α state_exn} {T : α → v → Prop}
    {H : (σ → hprop) × ffi_proj Unit}
    (h1 : getName env.c (Short (mlit "M_success")) = some (1, TypeStamp (mlit "M_success") 5 0))
    (h2 : getName env.c (Short (mlit "M_failure")) = some (1, TypeStamp (mlit "M_failure") 5 1))
    (h : EvalM True (write t (Closure env n b) env) st e (MONAD T STATE_EXN_TYPE x) H) :
    EvalSt env st (ast.Let (some t) (ast.Fun n b)
      (handle_all (ast.Con (some (Short (mlit "M_success"))) [e]) (mlit "M_failure")))
      (EXC_TYPE T STATE_EXN_TYPE (run x st)) H :=
  EvalSt_Let_Fun env t n b _ st _ H
    (EvalM_to_EvalSt 5 T STATE_EXN_TYPE x e H st (write t (Closure env n b) env) h (look h1) (look h2))

theorem apM2 {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {st : σ} {n : «namespace».id mlstring mlstring}
    {fv : v} {e1 e2 : ast.exp} {a : α → v → Prop} {b : β → v → Prop} {c : ml_monad_translator.H γ σ}
    {f : α → β → γ} {x : α} {y : β}
    (hn : getName env.v n = some fv) (hf : ArrowP ro H (PURE a) (ArrowM ro H (PURE b) c) f fv)
    (h1 : ml_translator.Eval env e1 (a x)) (h2 : ml_translator.Eval env e2 (b y)) :
    EvalM ro env st (ast.App Opapp [ast.App Opapp [ast.Var n, e1], e2]) (c (f x y)) H := by
  apply EvalM_ArrowM ro env st H b c (f x) (ast.App Opapp [ast.Var n, e1]) e2 y
  · exact apM (b := ArrowM ro H (PURE b) c) hn hf h1
  · exact Eval_IMP_PURE ro st H env e2 b y h2
end

/-- no part of the ffi state is described -/
def noFfi : ffi_proj Unit := (fun _ => FEMPTY, [])

end Aux.MCUPartB
end
