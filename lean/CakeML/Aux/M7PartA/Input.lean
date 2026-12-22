import CakeML.Aux.M7PartA.Raw
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open fsFFI fsFFIProps Marshalling
open misc Aux.M5PartB
theorem throwBounds {e : sem_env v} {n : mlstring}
    (hc : nsLookup e.c (Short (mlit "IllegalArgument")) = some (0,ExnStamp 8))
    (k : SEP_IMP H (Q (.Exn (Conv (some (ExnStamp 8)) [])))) :
    cf.cf p (Let (some n) (Con (some (Short (mlit "IllegalArgument"))) []) (Raise (Var (Short n)))) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = Conv (some (ExnStamp 8)) [] ∧ H s),⟨?_,noExit ..⟩,?_⟩
  · rw [cf.cf]
    apply local_elim
    exact ⟨[],_,by simp [do_con_check,hc],by simp [build_conv,hc],rfl,fun _ a => ⟨rfl,a⟩⟩
  intro z
  rw [cf.cf]
  apply local_elim
  refine ⟨z,?_,?_⟩
  · simp only [exp2v,nsOptBind]
    cases e.v <;> simp [nsLookup,nsBind,ALOOKUP]
  rintro s ⟨rfl,h⟩
  exact k _ h


def memInput (K : hprop) (b rr wr a : v) (out : List word8) (r w : Nat) (xs : List word8) :=
  STAR K (STAR (W8ARRAY b out) (cells rr wr a r w xs))

def fetch (p : ffi_proj φ) (f : v) (K : hprop) (G : Nat → hprop) (cs : List char) (pos : Nat) :=
  ∀ b xs off n, n+off ≤ List.length xs →
  app p TextIO_raw_input_v [f,b,NUM_v off,NUM_v n] (STAR K (W8ARRAY b xs))
    (POSTv fun u => STAR (set_sep.cond (u = NUM_v (min n (cs.length-pos))))
      (STAR (G n) (W8ARRAY b (insert_atI (payload cs pos n) off xs))))

theorem lengthOut (p : ffi_proj φ) (K : hprop) (b rr wr a : v) (out : List word8)
    (r w : Nat) (xs : List word8) :
    app p Word8ArrayProg.Word8Array_length_v [b] (memInput K b rr wr a out r w xs)
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v out.length)) (memInput K b rr wr a out r w xs)) :=
  frameLeft _ (frameCall _ (Word8ArrayProof.w8array_length_spec p out b))

theorem lengthIn (p : ffi_proj φ) (K : hprop) (b rr wr a : v) (out : List word8)
    (r w : Nat) (xs : List word8) :
    app p Word8ArrayProg.Word8Array_length_v [a] (memInput K b rr wr a out r w xs)
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v xs.length)) (memInput K b rr wr a out r w xs)) :=
  frameLeft _ (frameLeft _ (frameLeft _ (Word8ArrayProof.w8array_length_spec p xs a)))

theorem useActive (p : ffi_proj φ) (K : hprop) (f b rr wr a : v) (out : List word8)
    (r w : Nat) (xs : List word8) (off n : Nat) (hd : off+n ≤ out.length) (lt : r+n ≤ xs.length)
    (ys : List word8) (eq : TAKE n (DROP r xs) = ys) :
    app p TextIO_input_aux_v [Conv instreambuffered_con_stamp [f,rr,wr,a],b,NUM_v off,NUM_v n]
      (memInput K b rr wr a out r w xs)
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v n))
        (memInput K b rr wr a (insert_atI ys off out) (r+n) w xs)) := by
  have cp := frameLeft K (copyStep p f rr wr a b r w off n xs out lt hd)
  have len : LENGTH ys = n := by rw [← eq]; simp [LENGTH,TAKE,DROP]; omega
  rw [eq] at cp
  unfold insert_atI
  rw [len]
  exact cp

theorem getDirect {f : v} {K : hprop} {G : Nat → hprop} {cs : List char} {pos : Nat}
    (read : fetch p f K G cs pos) (b rr wr a : v) (out : List word8) (r w : Nat) (xs : List word8)
    (off n : Nat) (h : n+off ≤ out.length) :
    app p TextIO_raw_input_v [f,b,NUM_v off,NUM_v n] (memInput K b rr wr a out r w xs)
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (min n (cs.length-pos))))
        (memInput (G n) b rr wr a (insert_atI (payload cs pos n) off out) r w xs)) := by
  have t := frameCall (cells rr wr a r w xs) (read b out off n h)
  rw [starAssoc,starAssoc (G n)] at t
  exact t

theorem getInto {f : v} {K : hprop} {G : Nat → hprop} {cs : List char} {pos : Nat}
    (read : fetch p f K G cs pos) (b rr wr a : v) (out : List word8) (r w : Nat) (xs : List word8)
    (n : Nat) (h : n+4 ≤ xs.length) :
    app p TextIO_raw_input_v [f,a,NUM_v 4,NUM_v n] (memInput K b rr wr a out r w xs)
      (POSTv fun u => STAR (set_sep.cond (u = NUM_v (min n (cs.length-pos))))
        (memInput (G n) b rr wr a out r w (insert_atI (payload cs pos n) 4 xs))) := by
  have t := frameCall (STAR (W8ARRAY b out) (STAR (REF rr (NUM_v r)) (REF wr (NUM_v w))))
    (read a xs 4 n h)
  have re (X Y Z : hprop) : STAR (STAR X Y) Z = STAR X (STAR Z Y) := by
    rw [starAssoc,starComm Y]
  rw [re K,re (G n),starAssoc (W8ARRAY b out),starAssoc (W8ARRAY b out)] at t
  exact t

theorem numGt (p : ffi_proj φ) (H : hprop) (n m : Nat) :
    app p gt_v [NUM_v n,NUM_v m] H
      (POSTv fun u => STAR (set_sep.cond (u = Boolv (n > m))) H) := by
  unfold gt_v
  apply Aux.M6PartD.moreArg
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v n,NUM_v m]) rfl (by simp) ?_
  intro s
  delta do_app
  simp [NUM_v,do_test,dest_Litv,int_cmp]

theorem finishAdd (p : ffi_proj φ) (H : hprop) (n m : Nat)
    (g : SEP_IMP H (Q (.Val (NUM_v (n+m))))) :
    app p plus_v [NUM_v n,NUM_v m] H Q := by
  apply app_weaken _ _ _ _ _ _ (addNums p H n m)
  intro r s h
  cases r with
  | Val z =>
    obtain ⟨_,j,d,⟨rfl,rfl⟩,u⟩ := h
    rw [(SPLIT_emp1 ..).mp d] at u
    exact g s u
  | _ => exact False.elim h.2

def pushed (e : sem_env v) (n : Option mlstring) (x : v) : sem_env v :=
  {e with v := nsOptBind n x e.v}

theorem bindLocal {e : sem_env v} {n : Option mlstring} {b : exp} {xs : List exp}
    {f : v} {ys : List v} {op : exp} {args : List exp} (x : v)
    (h : app p f ys H (POSTv fun u => STAR (set_sep.cond (u = x)) J))
    (hd : dest_opapp (App Opapp xs) = some (op,args))
    (hf : exp2v e op = some f) (ha : exp2v_list e args = some ys)
    (next : cf.cf p b (pushed e n x) J Q) :
    cf.cf p (Let n (App Opapp xs) b) e H Q  := bindKnown x h hd hf ha next

theorem finalCall {e : sem_env v} {xs : List exp} {f : v} {ys : List v} {op : exp} {args : List exp}
    (h : app p f ys H Q) (hd : dest_opapp (App Opapp xs) = some (op,args))
    (hf : exp2v e op = some f) (ha : exp2v_list e args = some ys) :
    cf.cf p (App Opapp xs) e H Q := by
  rw [cf.cf,hd]
  apply local_elim
  exact ⟨_,_,hf,ha,h⟩

theorem cfBranch {e : sem_env v} {c u v : exp} {P : Prop}
    (h : exp2v e c = some (Boolv P))
    (yes : P → cf.cf p u e H Q) (no : ¬P → cf.cf p v e H Q) :
    cf.cf p (ast.If c u v) e H Q := by
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,h,rfl,yes,no⟩

theorem inputRun (p : ffi_proj φ) (K : hprop) (G : Nat → hprop) (cs : List char) (pos : Nat)
    (f b rr wr a : v) (out : List word8) (r w : Nat) (xs : List word8) (off n : Nat)
    (le : r ≤ w) (wb : w ≤ xs.length) (hr : 4 ≤ r)
    (read : fetch p f K G cs pos)
    (bad : out.length < n+off → SEP_IMP (memInput K b rr wr a out r w xs)
      (Q (.Exn (Conv (some (ExnStamp 8)) []))))
    (short : n+off ≤ out.length → n ≤ w-r →
      SEP_IMP (memInput K b rr wr a (insert_atI (TAKE n (DROP r xs)) off out) (r+n) w xs)
        (Q (.Val (NUM_v n))))
    (long : n+off ≤ out.length → xs.length-4 < n →
      let m := w-r
      let v := insert_atI (TAKE m (DROP r xs)) off out
      SEP_IMP (memInput (G (n-m)) b rr wr a (insert_atI (payload cs pos (n-m)) (off+m) v) (r+m) w xs)
        (Q (.Val (NUM_v (min (n-m) (cs.length-pos) + m)))))
    (mid : n+off ≤ out.length → w-r < n → n ≤ xs.length-4 →
      let m := w-r
      let v := insert_atI (TAKE m (DROP r xs)) off out
      let l := xs.length-4
      let ys := insert_atI (payload cs pos l) 4 xs
      let k := min l (cs.length-pos)
      let j := min k (n-m)
      SEP_IMP (memInput (G l) b rr wr a (insert_atI (TAKE j (DROP 4 ys)) (off+m) v) (4+j) (4+k) ys)
        (Q (.Val (NUM_v (j+m))))) :
    app p TextIO_input_v [Conv instreambuffered_con_stamp [f,rr,wr,a],b,NUM_v off,NUM_v n]
      (memInput K b rr wr a out r w xs) Q := by
  unfold TextIO_input_v
  apply runMany
  · rfl
  · rfl
  · rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP,Fun_params,Fun_body,Option.getD]
  apply bufMatch f rr wr a (ctorFast rfl) (lookupFast rfl)
  refine bindLocal _ (frameLeft K (readR p (W8ARRAY b out) rr wr a r w xs)) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  refine bindLocal _ (frameLeft K (readW p (W8ARRAY b out) rr wr a r w xs)) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) rfl
  refine bindLocal _ (numSub p _ w r le) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  refine bindLocal _ (addNums p _ n off) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  refine bindLocal _ (lengthOut p K b rr wr a out r w xs) rfl ?_ ?_ ?_
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  refine bindLocal _ (Aux.M6PartD.numLess p _ out.length (n+off)) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  refine cfBranch (P := out.length < n+off) (lookupFast rfl) (fun e => throwBounds (ctorFast rfl) (bad e)) ?_
  intro ok
  have bd := Nat.le_of_not_gt ok
  let m := w-r
  let v := insert_atI (TAKE m (DROP r xs)) off out
  let l := xs.length-4
  have pre (h : m ≤ n) : v.length = out.length := by
    simp only [v,m,insert_atI,TAKE,DROP,List.length_append,List.length_take,List.length_drop,LENGTH]
    omega
  refine bindLocal _ (lengthIn p K b rr wr a out r w xs) rfl ?_ ?_ ?_
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  refine bindLocal _ (numSub p _ xs.length 4 (by omega)) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  refine bindLocal _ (Aux.M6PartD.numLess p _ l n) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  refine cfBranch (P := l<n) (lookupFast rfl) ?_ ?_
  · intro big
    have mn : m ≤ n := by unfold m; unfold l at big; omega
    refine bindLocal _ (useActive p K f b rr wr a out r w xs off m (by omega) (by unfold m; omega) _ rfl) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
    refine bindLocal _ (numSub p _ n m mn) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    refine bindLocal _ (addNums p _ off m) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    refine bindLocal _ (getDirect read b rr wr a v (r+m) w xs (off+m) (n-m) (by rw [pre mn]; omega)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
    exact finalCall (finishAdd p _ _ _ (long bd big)) rfl (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))
  intro little
  refine bindLocal _ (numGt p _ n m) rfl ?_ ?_ ?_
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  refine cfBranch (P := n>m) (lookupFast rfl) ?_ ?_
  · intro mn
    refine bindLocal _ (useActive p K f b rr wr a out r w xs off m (by omega) (by unfold m; omega) _ rfl) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
    refine bindLocal _ (lengthIn p K b rr wr a v (r+m) w xs) rfl ?_ ?_ ?_
    · exact lookupLong rfl
    · exact moreArgs (lookupFast rfl) rfl
    refine bindLocal _ (numSub p _ xs.length 4 (by omega)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
    refine bindLocal _ (getInto read b rr wr a v (r+m) w xs l (by unfold l; omega)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs (lookupFast rfl) rfl)))
    let k := min l (cs.length-pos)
    let ys := insert_atI (payload cs pos l) 4 xs
    have ly : ys.length = xs.length := by
      simp only [ys,payload,insert_atI,TAKE,DROP,MAP,List.length_append,List.length_map,List.length_take,
        List.length_drop,LENGTH,l]
      omega
    refine bindLocal _ (addNums p _ 4 k) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
    have write : app p assign_v [wr,NUM_v (4+k)] (memInput (G l) b rr wr a v (r+m) w ys)
        (POSTv fun u => STAR (set_sep.cond (u = UNIT_v ())) (memInput (G l) b rr wr a v (r+m) (4+k) ys)) :=
      frameLeft _ (frameLeft _ (frameCall _ (frameLeft _ (assign_spec p wr (NUM_v w) _))))
    refine bindLocal _ (write) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    refine bindLocal _ (frameLeft (G l) (setR p (W8ARRAY b v) rr wr a (r+m) (4+k) 4 ys)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
    refine bindLocal _ (numSub p _ n m (by omega)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    refine bindLocal _ (frameLeft (G l) (readW p (W8ARRAY b v) rr wr a 4 (4+k) ys)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) rfl
    have sub := numSub p (memInput (G l) b rr wr a v 4 (4+k) ys) (4+k) 4 (by omega)
    rw [show 4+k-4=k by omega] at sub
    refine bindLocal _ (sub) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
    refine bindLocal _ (calcmin p _ k (n-m)) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    refine bindLocal _ (addNums p _ off m) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
    refine bindLocal _ (useActive p (G l) f b rr wr a v 4 (4+k) ys (off+m) (min k (n-m))
      (by rw [pre (by omega)]; omega) (by unfold k l; omega) _ rfl) rfl ?_ ?_ ?_
    · exact lookupFast rfl
    · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)))
    exact finalCall (finishAdd p _ _ _ (mid bd mn (by omega))) rfl (lookupFast rfl) (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))
  · intro mn
    rw [cf.cf]
    apply local_elim
    have cp := useActive p K f b rr wr a out r w xs off n (by omega) (by unfold m at mn; omega) _ rfl
    refine ⟨TextIO_input_aux_v,[Conv instreambuffered_con_stamp [f,rr,wr,a],b,NUM_v off,NUM_v n],lookupFast rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl)
      (moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl))),?_⟩
    apply app_weaken _ _ _ _ _ _ cp
    intro y t h
    cases y with
    | Val x =>
      obtain ⟨_,j,d,⟨rfl,rfl⟩,u⟩ := h
      rw [(SPLIT_emp1 ..).mp d] at u
      exact short bd (by omega) _ u
    | _ => exact False.elim h.2
end Aux.M7PartA
