import CakeML.Aux.M7PartC.Heap
import CakeML.Basis.Word8ArrayProof
import CakeML.Basis.SexpProg

noncomputable section
open Classical
namespace Aux.M7PartC
open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase cfApp cfNormalise cf set_sep Word8Prog Word8ArrayProg Word8ArrayProof
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {φ : Type} {p : ffi_proj φ} {env : sem_env v}

def fillBody : exp :=
  ast.Mat (ast.Var (Short (mlit "ls"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "a"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "h"), ast.Pvar (mlit "t")], ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "h"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "t"))], ast.Var (Short (mlit " v2"))])))]

def fillFns := [(mlit "f",mlit "ls",Fun (mlit "i") fillBody)]

theorem fillApp {u i : v} {H : hprop} {Q : res → hprop}
    (h : htriple_valid p fillBody (write (mlit "i") i (write (mlit "ls") u
      (write (mlit "f") (Recclosure env fillFns (mlit "f")) env))) H Q) :
    app p (Recclosure env fillFns (mlit "f")) [u,i] H Q := by
  refine app_rec_of_htriple_valid p (mlit "f") [mlit "ls",mlit "i"] fillBody fillFns [u,i]
    env H Q (by simp) rfl (by simp [fillFns,MAP,ALL_DISTINCT])
    (by simp [fillFns,letrec_pull_params,find_recfun,Fun_params,Fun_body,fillBody]) ?_
  rcases env with ⟨⟨vs,ms⟩,cs⟩
  simpa [extend_env_rec,extend_env_v_rec,extend_env_v,nsAppend,alist_to_ns,ZIP,
    nsBind,write,MAP,fillFns,naryRecclosure,letrec_pull_params,Fun_body,Fun_params,naryFun,TL,HD,fillBody] using h

theorem plusNum : Arrow NUM (Arrow NUM NUM) (fun a b => a+b) mlbasicsProg.plus_v := by
  apply closure
  intro x t ht
  apply Eval_Fun
  intro u y hu
  exact Eval_NUM_ADD _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)

theorem fillStep (xs : List word8) (x z : word8) (ys : List word8) :
    LUPDATE x xs.length (xs ++ z::ys) = (xs ++ [x]) ++ ys := by
  induction xs <;> simp_all [LUPDATE]

theorem fillLoop (av : v) (z : word8)
    (ha : getName env.v (mlit "a") = some av)
    (hp : getName env.v (mlit "+") = some mlbasicsProg.plus_v)
    (hu : longName env.v (mlit "Word8Array") (mlit "update") = some Word8Array_update_v)
    (hn : getName env.c (mlit "[]") = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : getName env.c (mlit "::") = some (2,TypeStamp (mlit "::") 1 1))
    (ys xs : List word8) (u i : v) (hy : LIST_TYPE WORD8 ys u) (hi : NUM xs.length i) :
    app p (Recclosure env fillFns (mlit "f")) [u,i]
      (W8ARRAY av (xs ++ REPLICATE ys.length z))
      (POSTv fun a => W8ARRAY a (xs ++ ys)) := by
  rcases env with ⟨⟨vs,ms⟩,cs⟩
  induction ys generalizing xs u i with
  | nil =>
    rw [LIST_TYPE] at hy
    subst u
    apply fillApp
    unfold fillBody
    refine hMatch (xs := []) (d := Var (Short (mlit "a"))) rfl ?_ ?_ ?_
    · intro rs
      simp [ready,checkPat,write,hn,hc,pmatch_list]
    · intro rs
      simp [selectCase,checkPat,write,hn,valid,pat_bindings,pats_bindings,pmatch_list]
    · intro s j k hs hj
      refine ⟨res.Val av,j,_,_,Aux.M5PartD.splitEmpty hs,hj,s.clock,s,?_,rfl,rfl,rfl⟩
      simp only [evaluate_ck,evaluate.evaluate_def.2.2.2.2.2.2.1,Var,lookup]
      unfold getName at ha
      simp [push,write,nsBind,nsAppend,alist_to_ns,getName,findName,show findName (mlit "a") vs = some av from ha]
      <;> first | rfl | (repeat rw [if_neg (by intro h; cases h)])
  | cons y ys ih =>
    obtain ⟨w,t,rfl,hw,ht⟩ := hy
    apply fillApp
    unfold fillBody
    refine hMatch (xs := [(mlit "t",t),(mlit "h",w)]) (d := ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "h"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "t"))], ast.Var (Short (mlit " v2"))]))) rfl ?_ ?_ ?_
    · intro rs
      simp [ready,checkPat,write,hn,hc,pmatch_list,pmatch]
    · intro rs
      simp [selectCase,checkPat,write,hn,hc,valid,pat_bindings,pats_bindings,pmatch_list,pmatch]
      intro h; cases h
    · rw [List.length_cons,REPLICATE]
      refine hThen (hCall (a := Var (Long (mlit "Word8Array") (Short (mlit "update"))))
        (args := [Var (Short (mlit "a")),Var (Short (mlit "i")),Var (Short (mlit "h"))])
        ((longLookup _ _ _).trans hu) ?_ (w8array_update_spec p _ av _ i _ w ⟨hi,by simp,hw⟩)) ?_
      · simp only [exp2v_list,Var,exp2v,lookup]
        simp [push,write,nsBind,nsAppend,alist_to_ns,getName,findName,show findName (mlit "a") vs = some av from ha]
        <;> first | rfl | (repeat rw [if_neg (by intro h; cases h)])
        rfl
      intro _ _
      refine hBind (hPure (applyArg (call (plusNum xs.length) hp (variableEval hi rfl)) (Eval_Val_NUM _ 1))) ?_
      intro j hj
      rw [fillStep,show xs ++ y::ys = (xs ++ [y]) ++ ys by simp]
      refine hCall (a := Var (Short (mlit "f")))
        (args := [Var (Short (mlit "t")),Var (Short (mlit " v2"))])
        ((lookup _ _).trans rfl) ?_ (ih (xs ++ [y]) t j ht (by simpa using hj))
      simp only [exp2v_list,Var,exp2v,lookup]; rfl

theorem makeBytes (l : List word8) (lv : v) (hl : LIST_TYPE WORD8 l lv)
    (z : word8) (av : v) (ha : getName env.v (mlit "a") = some av)
    (hs : getName env.v (mlit "ls") = some lv)
    (hp : getName env.v (mlit "+") = some mlbasicsProg.plus_v)
    (hu : longName env.v (mlit "Word8Array") (mlit "update") = some Word8Array_update_v)
    (hn : getName env.c (mlit "[]") = some (0,TypeStamp (mlit "[]") 1 0))
    (hc : getName env.c (mlit "::") = some (2,TypeStamp (mlit "::") 1 1)) :
    htriple_valid p (Letrec fillFns (App Opapp [App Opapp [Var (Short (mlit "f")),
      Var (Short (mlit "ls"))],Lit (IntLit 0)])) env (W8ARRAY av (REPLICATE l.length z))
      (POSTv fun a => W8ARRAY a l) := by
  rcases env with ⟨⟨vs,ms⟩,cs⟩
  let base : sem_env v := ⟨.Bind vs ms,cs⟩
  refine Aux.M5PartD.validOfEval (env := write (mlit "f") (Recclosure base fillFns (mlit "f")) base)
    (b := App Opapp [App Opapp [Var (Short (mlit "f")),Var (Short (mlit "ls"))],Lit (IntLit 0)]) ?_ ?_
  · intro s
    rw [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [MAP,fillFns,ALL_DISTINCT,build_rec_env,FOLDR,write,base]
  · refine hCall (a := Var (Short (mlit "f"))) (args := [Var (Short (mlit "ls")),Lit (IntLit 0)])
      ((lookup _ _).trans rfl) ?_ (fillLoop av z ha hp hu hn hc l [] lv (NUM_v 0) hl rfl)
    simp only [exp2v_list,exp2v,lookup]
    simp [getName,write,base,nsBind,findName,show findName (mlit "ls") vs = some lv from hs]
    rw [if_neg (by intro h; cases h)]; rfl

theorem byteFromInt : Arrow INT WORD8 (fun i => i2w i) word8_fromint_v := by
  apply closure
  intro x u hu
  exact Aux.M5PartA.makeWord8 (variableEval hu rfl)

end Aux.M7PartC
