import CakeML.Aux.M6PartD.Loops
import CakeML.Basis.ArrayProg

noncomputable section
namespace Aux.M6PartD
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfStore cfApp
open evaluate evaluateProps cf cfNormalise Classical Aux.M5PartD ArrayProg ListProg
open ml_translator hiding Eq And
variable {α β γ φ : Type} {p : ffi_proj φ} {e : sem_env v} {a b c : exp}
  {f x y : v} {H J : hprop} {Q : res → hprop} {R : v → Prop}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def innerLoop (fn x y : v) : v :=
  match fn with
  | .Recclosure env [(n,m,.Fun k (.Letrec ((u,t,a)::[]) _))] _ =>
    Recclosure {env with v := nsBind k y (nsBind m x (nsBind n fn env.v))} [(u,t,a)] u
  | .Recclosure env [(n,m,.Letrec ((u,t,a)::[]) _)] _ =>
    Recclosure {env with v := nsBind m x (nsBind n fn env.v)} [(u,t,a)] u
  | _ => fn

theorem evalSucc {xs : List exp} (n : Nat) (hx : vals e xs = some [NUM_v n,NUM_v 1])
    (s : state φ) :
    evaluate s e [App (Arith Add IntT) xs] = (s,Rval [NUM_v (n+1)]) := by
  rw [valsEq] at hx
  rw [evaluate,(fix_clock_evaluate _ _ _ []).1,exp2v_list_REVERSE _ _ _ _ hx]
  have hd : do_app (s.refs,s.ffi) (Arith Add IntT) [NUM_v n,NUM_v 1] =
      some ((s.refs,s.ffi),Rval (NUM_v (n+1))) := by
    delta do_app
    simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit]
  simp [REVERSE,hd,list_result]

theorem listLen (p : ffi_proj φ) (A : α → v → Prop) (xs : List α) (x : v) (hx : LIST_TYPE A xs x) :
    app p ListProg.length_v [x] emp (POSTv fun z => STAR (set_sep.cond (NUM xs.length z)) emp) := by
  have loop (n : Nat) : app p ListProg.length_aux_v [x,NUM_v n] emp
      (POSTv fun z => STAR (set_sep.cond (NUM (xs.length+n) z)) emp) := by
    induction xs generalizing x n with
    | nil =>
      obtain rfl : x = nilVal := hx
      rw [List.length_nil,Nat.zero_add]
      unfold ListProg.length_aux_v
      apply recArg
      apply lastArg
      refine matchNil rfl rfl rfl ?_
      exact resultVal (x := NUM_v n) rfl fun _ hi => pureStar rfl hi
    | cons a xs ih =>
      obtain ⟨u,w,rfl,hu,hw⟩ := hx
      rw [List.length_cons,show xs.length + 1 + n = xs.length + (n+1) by omega]
      unfold ListProg.length_aux_v
      apply recArg
      apply lastArg
      refine matchCons (x := u) (y := w) rfl rfl rfl (by intro h; cases h) ?_
      refine callPair (ih w hw (n+1)) rfl ?_
      exact evalSucc n rfl
  unfold ListProg.length_v
  apply lastArg
  exact call2 (loop 0) rfl

theorem decodeList {A : α → v → Prop} {xs : List α} {u : v} (h : LIST_TYPE A xs u) :
    ∃ vs, v_to_list u = some vs ∧ xs.length = vs.length := by
  induction xs generalizing u with
  | nil =>
    obtain rfl : u = nilVal := h
    exact ⟨[],by simp [nilTag,v_to_list,list_type_num],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,rfl,_,hb⟩ := h
    obtain ⟨vs,he,hl⟩ := ih hb
    exact ⟨a::vs,by simp [v_to_list,list_type_num,he],congrArg Nat.succ hl⟩

theorem repLen (n : Nat) (x : α) : (REPLICATE n x).length = n := by
  induction n <;> simp_all [REPLICATE]

theorem genStep (f : Nat → α) (i : Nat) :
    GENLIST f (i+1) = GENLIST f i ++ [f i] := by
  rw [GENLIST]
  generalize GENLIST f i = l
  induction l <;> simp_all [SNOC]

end Aux.M6PartD
