-- Translation of CakeML `basis/MarshallingProgScript.sml` (milestone 7).
import CakeML.Basis.DoubleProg
import CakeML.Basis.Marshalling
import CakeML.Basis.Word8ArrayProof
import CakeML.Aux.M7PartB.Bytes

noncomputable section
open Classical
namespace MarshallingProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open DoubleProg (DoubleProg_env_53)
set_option maxRecDepth 8192

/- HOL4: Marshalling_n2w2_v =
  Recclosure (merge_env empty_env (merge_env DoubleProg_env_53 init_env))
    [(«n2w2»,«n»,
      Fun «bytes»
        (Fun «off»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «div»); Var (Short «n»)]; Lit (IntLit 256)])
              (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short « v0»)])
                 (Let (SOME «a»)
                    (App Opapp
                       [App Opapp
                          [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)]; Var (Short «off»)];
                        Var (Short « v1»)])
                    (Let (SOME « v3») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short «n»)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «off»)]; Lit (IntLit 1)])
                          (Let (SOME «a»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «bytes»)];
                                    Var (Short « v2»)]; Var (Short « v3»)]) (Con NONE [])))))))))] «n2w2» -/
def Marshalling_n2w2_v : v :=
  Recclosure (merge_env empty_env (merge_env DoubleProg_env_53 init_env)) [((mlit "n2w2"), (mlit "n"), ast.Fun (mlit "bytes") (ast.Fun (mlit "off") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "div")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 256)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit "off"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit "n"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v3"))]) (ast.Con none [])))))))))] (mlit "n2w2")
/- HOL4: MarshallingProg_env = write «n2w2» Marshalling_n2w2_v empty_env -/
def MarshallingProg_env : sem_env v :=
  write (mlit "n2w2") Marshalling_n2w2_v empty_env
/- HOL4: Marshalling_w22n_v =
  Recclosure (merge_env MarshallingProg_env (merge_env DoubleProg_env_53 init_env))
    [(«w22n»,«bytes»,
      Fun «off»
        (Let (SOME «b1»)
           (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Var (Short «off»)])
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «+»); Var (Short «off»)]; Lit (IntLit 1)])
              (Let (SOME «b0»)
                 (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «bytes»)]; Var (Short « v0»)])
                 (Let (SOME « v3») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short «b0»)])
                    (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short «b1»)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «*»); Var (Short « v1»)]; Lit (IntLit 256)])
                          (App Opapp [App Opapp [Var (Short «+»); Var (Short « v2»)]; Var (Short « v3»)]))))))))] «w22n» -/
def Marshalling_w22n_v : v :=
  Recclosure (merge_env MarshallingProg_env (merge_env DoubleProg_env_53 init_env)) [((mlit "w22n"), (mlit "bytes"), ast.Fun (mlit "off") (ast.Let (some (mlit "b1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit "off"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "b0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "bytes"))], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit "b0"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit "b1"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "*")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 256)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v3"))]))))))))] (mlit "w22n")
/- HOL4: MarshallingProg_env_0 = write «w22n» Marshalling_w22n_v MarshallingProg_env -/
def MarshallingProg_env_0 : sem_env v :=
  write (mlit "w22n") Marshalling_w22n_v MarshallingProg_env
/- HOL4: MarshallingProg_env_1 = write_mod «Marshalling» MarshallingProg_env_0 DoubleProg_env_53 -/
def MarshallingProg_env_1 : sem_env v :=
  write_mod (mlit "Marshalling") MarshallingProg_env_0 DoubleProg_env_53

end MarshallingProg

namespace Aux.M7PartB
open HOL semanticPrimitives ml_translator Word8Prog

theorem byteListUnique {l r : List word8} {u : v}
    (h : LIST_TYPE WORD8 l u) (g : LIST_TYPE WORD8 r u) : l = r := by
  induction l generalizing u r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b bs =>
      obtain ⟨_, _, e, _⟩ := g
      rw [LIST_TYPE] at h
      rw [h] at e
      simp at e
  | cons a as ih =>
    obtain ⟨x, y, rfl, hx, hy⟩ := h
    cases r with
    | nil => rw [LIST_TYPE] at g; simp at g
    | cons b bs =>
      obtain ⟨z, t, e, hz, ht⟩ := g
      cases e
      have he := (Aux.M5PartA.word8Eq _ _).mp hx
      have he' := (Aux.M5PartA.word8Eq _ _).mp hz
      rw [he] at he'
      cases he'
      rw [ih hy ht]
end Aux.M7PartB

namespace MarshallingProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Marshalling cfHeapsBase cfApp set_sep Word8Prog
open Aux.M6PartD Aux.M6PartC Word8ArrayProof
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- HOL4: !n1 n2.n1 < 256**2 ==> ((n2w2 n1 = n2w2 n2 /\ n2 < 256**2) <=> n1 = n2) -/
theorem n2w2_UNICITY_R : ∀ n1 n2 : Nat,
    n1 < 256 ^ 2 → (n2w2 n1 = n2w2 n2 ∧ n2 < 256 ^ 2 ↔ n1 = n2) := by
  intro n m hn
  constructor
  · rintro ⟨e, hm⟩
    have h := congrArg w22n e
    rw [w22n_n2w2 _ (by omega), w22n_n2w2 _ (by omega)] at h
    exact h
  · rintro rfl
    exact ⟨rfl, hn⟩

/- HOL4: !n1 n2 f. n1 < 256**2 /\ LIST_TYPE WORD (n2w2 n1) f ==>
   (LIST_TYPE WORD (n2w2 n2) f /\ n2 < 256**2 <=> n1 = n2) -/
theorem WORD_n2w2_UNICITY_L : ∀ (n1 n2 : Nat) (f : v),
    n1 < 256 ^ 2 ∧ LIST_TYPE WORD8 (n2w2 n1) f →
    (LIST_TYPE WORD8 (n2w2 n2) f ∧ n2 < 256 ^ 2 ↔ n1 = n2) := by
  rintro n m f ⟨hn, h⟩
  constructor
  · rintro ⟨g, hm⟩
    exact (n2w2_UNICITY_R n m hn).mp ⟨Aux.M7PartB.byteListUnique h g, hm⟩
  · rintro rfl
    exact ⟨h, hn⟩

/- HOL4: !n1 n2.n1 < 256**8 ==> ((n2w8 n1 = n2w8 n2 /\ n2 < 256**8) <=> n1 = n2) -/
theorem n2w8_UNICITY_R : ∀ n1 n2 : Nat,
    n1 < 256 ^ 8 → (n2w8 n1 = n2w8 n2 ∧ n2 < 256 ^ 8 ↔ n1 = n2) := by
  intro n m hn
  constructor
  · rintro ⟨e, hm⟩
    have h := congrArg w82n e
    rw [w82n_n2w8 _ (by omega), w82n_n2w8 _ (by omega)] at h
    exact h
  · rintro rfl
    exact ⟨rfl, hn⟩

/- HOL4: !n1 n2 f. n1 < 256**8 /\ LIST_TYPE WORD (n2w8 n1) f ==>
   (LIST_TYPE WORD (n2w8 n2) f /\ n2 < 256**8 <=> n1 = n2) -/
theorem WORD_n2w8_UNICITY_L : ∀ (n1 n2 : Nat) (f : v),
    n1 < 256 ^ 8 ∧ LIST_TYPE WORD8 (n2w8 n1) f →
    (LIST_TYPE WORD8 (n2w8 n2) f ∧ n2 < 256 ^ 8 ↔ n1 = n2) := by
  rintro n m f ⟨hn, h⟩
  constructor
  · rintro ⟨g, hm⟩
    exact (n2w8_UNICITY_R n m hn).mp ⟨Aux.M7PartB.byteListUnique h g, hm⟩
  · rintro rfl
    exact ⟨h, hn⟩

/- HOL4: !n off b nv offv bl. NUM n nv /\ NUM off offv /\ off + 2 <= LENGTH b ==>
    app (p:'ffi ffi_proj) ^(fetch_v "Marshalling.n2w2" (get_ml_prog_state())) [nv; bl; offv]
       (W8ARRAY bl b)
       (POSTv u. &UNIT_TYPE () u * W8ARRAY bl (insert_atI (n2w2 n) off b)) -/
theorem n2w2_spec {φ : Type} (p : ffi_proj φ) :
    ∀ (n off : Nat) (b : List word8) (nv offv bl : v),
      NUM n nv ∧ NUM off offv ∧ off + 2 ≤ LENGTH b →
      app p Marshalling_n2w2_v [nv, bl, offv] (W8ARRAY bl b)
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
          (W8ARRAY bl (misc.insert_atI (n2w2 n) off b))) := by
  rintro n off b nv offv bl ⟨hn,ho,hlen⟩
  change nv = NUM_v n at hn
  change offv = NUM_v off at ho
  subst nv offv
  change off + 2 ≤ b.length at hlen
  rw [Aux.M7PartB.insertBytes n off b hlen]
  apply recArg
  apply moreArg
  apply lastArg
  refine stepLet (call2 (divNum p _ n) rfl) ?_
  rintro _ (rfl : _ = NUM_v (n / 256))
  refine stepLet (call1 (fromNum p _ (n / 256)) rfl) ?_
  intro hi hhi
  refine stepLet (call3 (w8array_update_spec p b bl off _ _ hi ⟨rfl,by omega,hhi⟩) rfl) ?_
  intro _ _
  refine stepLet (call1 (fromNum p _ n) rfl) ?_
  intro lo hlo
  refine stepLet (call2 (numInc p _ off) rfl) ?_
  rintro _ rfl
  refine stepLet (call3 (w8array_update_spec p _ bl (off+1) _ _ lo ⟨rfl,?_,hlo⟩) rfl) ?_
  · rw [Aux.LUPDATE_eq, List.length_set]
    omega
  intro _ _
  exact tupleVal (vs := []) rfl fun _ h => pureStar rfl h

/- HOL4: !off b offv bl. NUM off offv /\ off + 2 <= LENGTH b ==>
    app (p:'ffi ffi_proj) ^(fetch_v "Marshalling.w22n" (get_ml_prog_state())) [bl; offv]
       (W8ARRAY bl b)
       (POSTv nv. &NUM (w22n [EL off b; EL (off+1) b]) nv * W8ARRAY bl b) -/
theorem w22n_spec {φ : Type} (p : ffi_proj φ) :
    ∀ (off : Nat) (b : List word8) (offv bl : v),
      NUM off offv ∧ off + 2 ≤ LENGTH b →
      app p Marshalling_w22n_v [bl, offv] (W8ARRAY bl b)
        (POSTv fun nv => STAR (set_sep.cond (NUM (w22n [EL off b, EL (off + 1) b]) nv))
          (W8ARRAY bl b)) := by
  rintro off b offv bl ⟨ho,hlen⟩
  change offv = NUM_v off at ho
  subst offv
  change off + 2 ≤ b.length at hlen
  apply recArg
  apply lastArg
  refine stepLet (call2 (w8array_sub_spec p b bl off _ ⟨rfl,by omega⟩) rfl) ?_
  intro hi hhi
  refine stepLet (call2 (numInc p _ off) rfl) ?_
  rintro _ rfl
  refine stepLet (call2 (w8array_sub_spec p b bl (off+1) _ ⟨rfl,by omega⟩) rfl) ?_
  intro lo hlo
  refine stepLet (call1 (toNum p _ hlo) rfl) ?_
  rintro _ (rfl : _ = NUM_v _)
  refine stepLet (call1 (toNum p _ hhi) rfl) ?_
  rintro _ (rfl : _ = NUM_v _)
  refine stepLet (call2 (mulNum p _ (w2n (EL off b))) rfl) ?_
  rintro _ (rfl : _ = NUM_v _)
  rw [w22n, Nat.mul_comm]
  exact call2 (sumNum p _ _ _) rfl

end MarshallingProg

