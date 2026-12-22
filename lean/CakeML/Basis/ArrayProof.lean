import CakeML.Translator.MlTranslator
import CakeML.Basis.MlbasicsProg
import CakeML.Basis.ArrayProg
import CakeML.Basis.Word8ArrayProof
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Characteristic.CfStore
import CakeML.Aux.M6PartD.Loops
import CakeML.Aux.M6PartD.BuildArray
import CakeML.Aux.M6PartD.Bounds

noncomputable section
open Classical
namespace ArrayProof
open HOL 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}




open mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfStore cfApp
open ml_translator hiding Eq And
open std_prelude ArrayProg Aux.M6PartD

/- HOL4: !n nv v.
     NUM n nv ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Array.array" array_st) [nv; v]
       emp (POSTv av. ARRAY av (REPLICATE n v)) -/
theorem array_alloc_spec (p : ffi_proj φ) : ∀ n nv x, NUM n nv →
    app p Array_array_v [nv, x] emp (POSTv fun av => ARRAY av (REPLICATE n x)) := by
  intro n nv x h
  obtain rfl : nv = NUM_v n := h
  unfold Array_array_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [NUM_v n,x]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨j,hj,hnew⟩ := Aux.M5PartD.allocCell hs hi (Varray (REPLICATE n x))
  refine ⟨_,j,Loc True (LENGTH s.refs),hj,Aux.M6PartD.fromEmp hnew,?_⟩
  unfold NUM_v
  delta do_app
  simp only [if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),Aux.M5PartD.absNum (Int.natCast_nonneg n),Aux.M3PartC.num_nat,store_alloc]

/- HOL4: !v.
     UNIT_TYPE () v ⇒
     app (p:'ffi ffi_proj) ^(fetch_v "Array.arrayEmpty" array_st) [v]
       emp (POSTv av. ARRAY av []) -/
theorem array_alloc_empty_spec (p : ffi_proj φ) : ∀ x, UNIT_TYPE () x →
    app p Array_arrayEmpty_v [x] emp (POSTv fun av => ARRAY av []) := by
  intro x h
  obtain rfl : x = Conv none [] := h
  unfold Array_arrayEmpty_v
  generalize ml_prog.merge_env _ _ = env
  refine Aux.M6PartD.appOp (vs := [Conv none []]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
  ]
  intro i k s hs hi
  obtain ⟨j,hj,hnew⟩ := Aux.M5PartD.allocCell hs hi (Varray [])
  exact ⟨_,j,Loc True (LENGTH s.refs),hj,Aux.M6PartD.fromEmp hnew,rfl⟩

/- HOL4: !a av n nv.
     NUM n nv /\ n < LENGTH a ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Array.sub" array_st) [av; nv]
       (ARRAY av a) (POSTv v. cond (v = EL n a) * ARRAY av a) -/
theorem array_sub_spec (p : ffi_proj φ) : ∀ (a : List v) av n nv,
    NUM n nv ∧ n < a.length → app p Array_sub_v [av, nv] (ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (u = EL n a)) (ARRAY av a)) := by
  rintro a av n nv ⟨h,hn⟩
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Array_sub_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := Varray a) hs (Aux.M6PartD.withEmp hi)
  refine ⟨s.refs,i,EL n a,hs,⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl,if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),Aux.M5PartD.absNum (Int.natCast_nonneg n),Aux.M3PartC.num_nat,LENGTH,if_neg (Nat.not_le.mpr hn)]

/- HOL4: !a av.
     app (p:'ffi ffi_proj) ^(fetch_v "Array.length" array_st) [av]
       (ARRAY av a)
       (POSTv v. cond (NUM (LENGTH a) v) * ARRAY av a) -/
theorem array_length_spec (p : ffi_proj φ) : ∀ a av,
    app p Array_length_v [av] (ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (NUM a.length u)) (ARRAY av a)) := by
  intro a av
  unfold Array_length_v
  generalize ml_prog.merge_env _ _ = env
  refine Aux.M6PartD.appOp (vs := [av]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,(namespaceProps.nsLookup_nsBind (δ := Unit) (ε := Unit) (ζ := Unit)).1]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := Varray a) hs (Aux.M6PartD.withEmp hi)
  refine ⟨s.refs,i,NUM_v a.length,hs,⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl]
  rfl

/- HOL4: !a av n nv v.
     NUM n nv /\ n < LENGTH a ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Array.update" array_st)
       [av; nv; v]
       (ARRAY av a)
       (POSTv uv. cond (UNIT_TYPE () uv) * ARRAY av (LUPDATE v n a)) -/
theorem array_update_spec (p : ffi_proj φ) : ∀ (a : List v) av n nv x,
    NUM n nv ∧ n < a.length → app p Array_update_v [av, nv, x] (ARRAY av a)
      (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (ARRAY av (LUPDATE x n a))) := by
  rintro a av n nv x ⟨h,hn⟩
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Array_update_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n),x]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h),show mlit "x" ≠ mlit "z" from (by intro h; cases h),show mlit "y" ≠ mlit "z" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,j,ha,hl,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := av) (d := Varray a) (F := emp)
    hs (Aux.M6PartD.withEmp hi) (Varray (LUPDATE x n a)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,Aux.M6PartD.fromEmp hnew⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl,if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),Aux.M5PartD.absNum (Int.natCast_nonneg n),Aux.M3PartC.num_nat,LENGTH,if_neg (Nat.not_le.mpr hn),hw]
  rfl

/- HOL4: !l lv a A.
    LIST_TYPE A l lv /\ v_to_list lv = SOME a ==>
    app (p:'ffi ffi_proj) ^(fetch_v "Array.fromList" array_st) [lv]
      emp (POSTv av. ARRAY av a) -/
theorem array_fromList_spec (p : ffi_proj φ) : ∀ l lv a (A : α → v → Prop),
    LIST_TYPE A l lv ∧ v_to_list lv = some a → app p Array_fromList_v [lv] emp (POSTv fun av => ARRAY av a) := by
  rintro l lv a A ⟨hl,ha⟩
  have loop (xs : List α) (x av : v) (pre ys : List v) (fill : v)
      (hx : LIST_TYPE A xs x) (he : v_to_list x = some ys) :
      app p (innerLoop Array_fromList_v lv lv) [av,x,NUM_v pre.length]
        (ARRAY av (pre ++ REPLICATE xs.length fill))
        (POSTv fun z => ARRAY z (pre ++ ys)) := by
    induction xs generalizing x pre ys with
    | nil =>
      obtain rfl : x = nilVal := hx
      simp [nilTag,v_to_list,list_type_num] at he
      subst ys
      unfold Array_fromList_v innerLoop
      apply recArg
      apply moreArg
      apply lastArg
      refine matchNil rfl rfl rfl ?_
      exact resultVal (x := av) rfl fun _ hi => hi
    | cons w xs ih =>
      obtain ⟨z,t,rfl,_,ht⟩ := hx
      obtain ⟨tail,ht',_⟩ := decodeList ht
      simp [v_to_list,list_type_num,ht'] at he
      subst ys
      rw [List.length_cons,REPLICATE]
      unfold Array_fromList_v innerLoop
      apply recArg
      apply moreArg
      apply lastArg
      refine matchCons (x := z) (y := t) rfl rfl rfl (by intro h; cases h) ?_
      have hu := array_update_spec p (pre ++ fill :: REPLICATE xs.length fill) av pre.length
        (NUM_v pre.length) z ⟨rfl,by simp⟩
      rw [setAppend] at hu
      refine stepLet (call3 hu rfl) ?_
      intro u _
      refine stepLet (call2 (numInc p _ pre.length) rfl) ?_
      rintro _ rfl
      have recCall := ih t (pre ++ [z]) tail ht ht'
      rw [List.length_append,List.length_singleton,List.append_assoc pre [z] tail,List.singleton_append] at recCall
      exact call3 recCall rfl
  unfold Array_fromList_v
  apply recOne
  apply localRec
  cases l with
  | nil =>
    obtain rfl : lv = nilVal := hl
    simp [nilTag,v_to_list,list_type_num] at ha
    subst a
    refine matchNil rfl rfl rfl ?_
    refine tupleLet (vs := []) rfl ?_
    exact call1 (array_alloc_empty_spec p (Conv none []) rfl) rfl
  | cons w xs =>
    have hlen := listLen p A _ _ hl
    obtain ⟨z,t,rfl,_,ht⟩ := hl
    obtain ⟨tail,ht',_⟩ := decodeList ht
    simp [v_to_list,list_type_num,ht'] at ha
    subst a
    refine matchCons (x := z) (y := t) rfl rfl rfl (by intro h; cases h) ?_
    refine stepLet (call1 hlen rfl) ?_
    intro len hn
    refine bindVal (call2 (array_alloc_spec p _ len z hn) rfl) ?_
    intro av
    exact call3 (loop xs t av [z] tail z ht ht') rfl

/- HOL4: !n nv x xv. NUM n nv /\ NUM x xv ==> (n = x <=> nv = xv) -/
theorem num_eq_thm : ∀ n nv x xv, NUM n nv ∧ NUM x xv → (n = x ↔ nv = xv) := by
  simp [NUM, NUM_v]
  grind

/- HOL4: !n nv f fv (A: 'a -> v -> bool).
    NUM n nv /\ (NUM --> A) f fv ==>
    app (p:'ffi ffi_proj) ^(fetch_v "Array.tabulate" array_st) [nv; fv]
    emp (POSTv av. SEP_EXISTS vs. ARRAY av vs * cond (EVERY2 A (GENLIST f n) vs)) -/
theorem array_tabulate_spec (p : ffi_proj φ) : ∀ n nv f fv (A : α → v → Prop),
    NUM n nv ∧ Arrow NUM A f fv → app p Array_tabulate_v [nv, fv] emp
      (POSTv fun av => SEP_EXISTS fun vs => STAR (ARRAY av vs) (set_sep.cond (LIST_REL A (GENLIST f n) vs))) := by
  rintro n nv f fv A ⟨hn,hf⟩
  obtain rfl : nv = NUM_v n := hn
  have loop (i : Nat) (hi : i ≤ n) (pre : List v) (av fill : v)
      (hl : pre.length = i) (hr : LIST_REL A (GENLIST f i) pre) :
      app p (innerLoop Array_tabulate_v (NUM_v n) fv) [av,NUM_v i]
        (ARRAY av (pre ++ REPLICATE (n-i) fill))
        (POSTv fun z => SEP_EXISTS fun vs => STAR (ARRAY z vs)
          (set_sep.cond (LIST_REL A (GENLIST f n) vs))) := by
    generalize hd : n-i = d
    induction d generalizing i pre with
    | zero =>
      have : i = n := by omega
      rw [this] at hr ⊢
      simp only [REPLICATE,List.append_nil]
      unfold Array_tabulate_v innerLoop
      apply recArg
      apply lastArg
      refine stepLet (call2 (numTest p _ n n) rfl) ?_
      rintro _ rfl
      refine branch (P := n = n) rfl ?_ (fun h => (h rfl).elim)
      exact fun _ => resultVal (x := av) rfl fun _ h => ⟨pre,starPure h hr⟩
    | succ d ih =>
      rw [REPLICATE]
      unfold Array_tabulate_v innerLoop
      apply recArg
      apply lastArg
      refine stepLet (call2 (numTest p _ i n) rfl) ?_
      rintro _ rfl
      refine branch (P := i = n) rfl (by omega) ?_
      intro _
      refine stepLet (call1 (arrowOne p _ hf (show NUM i (NUM_v i) from rfl)) rfl) ?_
      intro z hz
      have hu := array_update_spec p (pre ++ fill :: REPLICATE d fill) av pre.length
        (NUM_v i) z ⟨by rw [hl]; rfl,by simp⟩
      rw [setAppend] at hu
      refine stepLet (call3 hu rfl) ?_
      intro u _
      refine stepLet (call2 (numInc p _ i) rfl) ?_
      rintro _ rfl
      refine call2 (ih (i+1) (by omega) (pre ++ [z]) (by simp [hl]) ?_ (by omega)) rfl
      rw [genStep]
      exact appendRel hr ⟨hz,trivial⟩
  unfold Array_tabulate_v
  apply recArg
  apply lastArg
  apply localRec
  refine stepLet (call2 (numTest p _ n 0) rfl) ?_
  rintro _ rfl
  refine branch (P := n = 0) rfl ?_ ?_
  · intro h
    subst n
    refine tupleLet (vs := []) rfl ?_
    refine call1 (weakenV (array_alloc_empty_spec p (Conv none []) rfl) ?_) rfl
    exact fun _ _ hi => ⟨[],starPure hi trivial⟩
  intro h
  refine stepLet (call1 (arrowOne p _ hf (show NUM 0 (NUM_v 0) from rfl)) rfl) ?_
  intro z hz
  refine bindVal (call2 (array_alloc_spec p n (NUM_v n) z rfl) rfl) ?_
  intro av
  have eq : REPLICATE n z = [z] ++ REPLICATE (n-1) z := by
    cases n with
    | zero => contradiction
    | succ => rfl
  rw [eq]
  exact call2 (loop 1 (by omega) [z] av z rfl ⟨hz,trivial⟩) rfl

/- HOL4: !xs n. (n < LENGTH xs) ==> (?ys z zs. (xs = ys ++ z::zs) /\ (LENGTH ys = n)) -/
theorem less_than_length_thm : ∀ (xs : List α) n,
    n < xs.length → ∃ (ys : List α) (z : α) (zs : List α), xs = ys ++ (z :: zs) ∧ ys.length = n := by
  intro xs n h
  exact ⟨xs.take n, xs[n], xs.drop (n+1), by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop], by simp [Nat.min_eq_left (Nat.le_of_lt h)]⟩

/- HOL4: !l val n. n < LENGTH l
    ==> LUPDATE val n l = TAKE n l ++ [val] ++ DROP (n + 1) l -/
theorem lupdate_breakdown_thm : ∀ (l : List α) val n,
    n < l.length → LUPDATE val n l = TAKE n l ++ [val] ++ DROP (n + 1) l := by
  intro l val n
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => intro; rfl
    | succ n =>
      intro h
      rw [LUPDATE, ih n (Nat.lt_of_succ_lt_succ h)]
      rfl

/- HOL4: SPLIT (st2heap p st) (h_i,h_k) /\ (H * ARRAY av xs) h_i ==>
  ?loc. av = Loc T loc /\
        store_lookup loc st.refs = SOME (Varray xs) -/
theorem array_store_lookup (p : ffi_proj φ) (st : state φ) (h_i h_k : heap)
    (H : hprop) (av : v) (xs : List v) :
    SPLIT (st2heap p st) (h_i, h_k) ∧ STAR H (ARRAY av xs) h_i →
    ∃ loc, av = Loc True loc ∧ store_lookup loc st.refs = some (Varray xs) := by
  rintro ⟨hs,h⟩
  exact Aux.M5PartD.readCell (x := av) (d := Varray xs) hs h

/- HOL4: (!st h_i h_k loc.
    SPLIT (st2heap p st) (h_i,h_k) ==> (H * ARRAY av xs) h_i ==>
    av = Loc T loc ==>
    store_lookup loc st.refs = SOME (Varray xs) ==>
    evaluate (st with clock := 0)
      (env with v := nsBind parameter arg env.v) [body] =
      (st with <| clock := 0; refs := LUPDATE (Varray ys) loc st.refs |>,
       Rval [result])) ==>
  app (p:'ffi ffi_proj) (Closure env parameter body) [arg]
    (H * ARRAY av xs) (POSTv v. &(v = result) * H * ARRAY av ys) -/
theorem app_Closure_update_array (p : ffi_proj φ) (H : hprop) (av : v) (xs ys : List v)
    (env : sem_env v) (parameter : varN) (arg result : v) (body : exp) :
    (∀ st h_i h_k loc, SPLIT (st2heap p st) (h_i, h_k) → STAR H (ARRAY av xs) h_i →
      av = Loc True loc → store_lookup loc st.refs = some (Varray xs) →
      evaluate {st with clock := 0} {env with v := nsBind parameter arg env.v} [body] =
        ({st with clock := 0, refs := LUPDATE (Varray ys) loc st.refs}, Rval [result])) →
    app p (Closure env parameter body) [arg] (STAR H (ARRAY av xs))
      (POSTv fun u => STAR (set_sep.cond (u = result)) (STAR H (ARRAY av ys))) := by
  intro h
  rw [app]
  intro i k s hs hi
  obtain ⟨l,j,ha,hl,_,hj,hj'⟩ := Aux.M5PartD.writeCell (x := av) (d := Varray xs)
    (F := H) hs hi (Varray ys) (by trivial)
  refine ⟨{env with v := nsBind parameter arg env.v},body,.Val result,j,EMPTY,_,
    SPLIT3_of_SPLIT_emp3 _ _ _ hj,rfl,?_,?_⟩
  · exact ⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hj'⟩
  · exact ⟨0,{s with clock := 0, refs := LUPDATE (Varray ys) l s.refs},
      h _ _ _ _ hs hi ha hl,rfl,rfl,rfl⟩

/- HOL4: !src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     NUM srcoff srcoffv /\ NUM dstoff dstoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src /\
     dstoff + len <= LENGTH dst ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Array.copySlice" array_st)
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (ARRAY srcv src * ARRAY dstv dst)
       (POSTv v. &(UNIT_TYPE () v) * ARRAY srcv src *
                 ARRAY dstv (TAKE dstoff dst ++
                             TAKE len (DROP srcoff src) ++
                             DROP (dstoff + len) dst)) -/
theorem array_copySlice_spec (p : ffi_proj φ) :
    ∀ (src : List v) srcv srcoff srcoffv len lenv (dst : List v) dstv dstoff dstoffv,
      NUM srcoff srcoffv ∧ NUM dstoff dstoffv ∧ NUM len lenv ∧
      srcoff + len ≤ src.length ∧ dstoff + len ≤ dst.length →
      app p Array_copySlice_v [srcv, srcoffv, lenv, dstv, dstoffv] (STAR (ARRAY srcv src) (ARRAY dstv dst))
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (ARRAY srcv src)
          (ARRAY dstv (TAKE dstoff dst ++ TAKE len (DROP srcoff src) ++ DROP (dstoff + len) dst)))) := by
  rintro src av i iv n nv dst bv d dv ⟨hi,hd,hn,h,g⟩
  obtain rfl : iv = Litv (IntLit i) := hi
  obtain rfl : nv = Litv (IntLit n) := hn
  obtain rfl : dv = Litv (IntLit d) := hd
  unfold Array_copySlice_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit i),Litv (IntLit n),bv,Litv (IntLit d)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "src" ≠ mlit "srcoff" from (by intro h; cases h),
      show mlit "src" ≠ mlit "len" from (by intro h; cases h),
      show mlit "src" ≠ mlit "dst" from (by intro h; cases h),
      show mlit "src" ≠ mlit "dstoff" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "len" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "dst" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "dstoff" from (by intro h; cases h),
      show mlit "len" ≠ mlit "dst" from (by intro h; cases h),
      show mlit "len" ≠ mlit "dstoff" from (by intro h; cases h),
      show mlit "dst" ≠ mlit "dstoff" from (by intro h; cases h)]
  intro u k s hs hu
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := Varray src) (F := ARRAY bv dst)
    hs (by rw [Aux.M5PartB.starComm]; exact hu)
  obtain ⟨m,j,hb,hm,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := bv) (d := Varray dst) (F := ARRAY av src)
    hs hu (Varray (TAKE d dst ++ TAKE n (DROP i src) ++ DROP (d+n) dst)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hnew⟩,?_⟩
  rw [ha,hb]
  delta do_app
  simp only [hl,hm,copy_array,← Int.natCast_add,Aux.M5PartD.absNum (Int.natCast_nonneg _),
    Aux.M3PartC.num_nat,LENGTH,Int.not_lt.mpr (Int.natCast_nonneg _),Nat.not_lt.mpr h,
    Nat.not_lt.mpr g,or_self,if_false,hw]
  rfl

/- HOL4: !src srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     NUM srcoff srcoffv /\ NUM dstoff dstoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src /\
     dstoff + len <= LENGTH dst ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Array.copyVecSlice" array_st)
       [Vectorv src; srcoffv; lenv; dstv; dstoffv]
       (ARRAY dstv dst)
       (POSTv v. &(UNIT_TYPE () v) *
                 ARRAY dstv (TAKE dstoff dst ++
                             TAKE len (DROP srcoff src) ++
                             DROP (dstoff + len) dst)) -/
theorem array_copyVecSlice_spec (p : ffi_proj φ) :
    ∀ (src : List v) srcoff srcoffv len lenv (dst : List v) dstv dstoff dstoffv,
      NUM srcoff srcoffv ∧ NUM dstoff dstoffv ∧ NUM len lenv ∧
      srcoff + len ≤ src.length ∧ dstoff + len ≤ dst.length →
      app p Array_copyVecSlice_v [Vectorv src, srcoffv, lenv, dstv, dstoffv] (ARRAY dstv dst)
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
          (ARRAY dstv (TAKE dstoff dst ++ TAKE len (DROP srcoff src) ++ DROP (dstoff + len) dst))) := by
  rintro src i iv n nv dst bv d dv ⟨hi,hd,hn,h,g⟩
  obtain rfl : iv = Litv (IntLit i) := hi
  obtain rfl : nv = Litv (IntLit n) := hn
  obtain rfl : dv = Litv (IntLit d) := hd
  unfold Array_copyVecSlice_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [Vectorv src,Litv (IntLit i),Litv (IntLit n),bv,Litv (IntLit d)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "src" ≠ mlit "srcoff" from (by intro h; cases h),
      show mlit "src" ≠ mlit "len" from (by intro h; cases h),
      show mlit "src" ≠ mlit "dst" from (by intro h; cases h),
      show mlit "src" ≠ mlit "dstoff" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "len" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "dst" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "dstoff" from (by intro h; cases h),
      show mlit "len" ≠ mlit "dst" from (by intro h; cases h),
      show mlit "len" ≠ mlit "dstoff" from (by intro h; cases h),
      show mlit "dst" ≠ mlit "dstoff" from (by intro h; cases h)]
  intro u k s hs hu
  obtain ⟨m,j,hb,hm,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := bv) (d := Varray dst) (F := emp)
    hs (Aux.M6PartD.withEmp hu) (Varray (TAKE d dst ++ TAKE n (DROP i src) ++ DROP (d+n) dst)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,Aux.M6PartD.fromEmp hnew⟩,?_⟩
  rw [hb]
  delta do_app
  simp only [hm,copy_array,← Int.natCast_add,Aux.M5PartD.absNum (Int.natCast_nonneg _),
    Aux.M3PartC.num_nat,LENGTH,Int.not_lt.mpr (Int.natCast_nonneg _),Nat.not_lt.mpr h,
    Nat.not_lt.mpr g,or_self,if_false,hw]
  rfl

/- HOL4: !src srcv srcoff srcoffv len lenv.
     NUM srcoff srcoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Array.subvector" array_st)
       [srcv; srcoffv; lenv]
       (ARRAY srcv src)
       (POSTv v. &(v = Vectorv (TAKE len (DROP srcoff src))) *
                 ARRAY srcv src) -/
theorem array_subvector_spec (p : ffi_proj φ) : ∀ (src : List v) srcv srcoff srcoffv len lenv,
    NUM srcoff srcoffv ∧ NUM len lenv ∧ srcoff + len ≤ src.length →
    app p Array_subvector_v [srcv, srcoffv, lenv] (ARRAY srcv src)
      (POSTv fun u => STAR (set_sep.cond (u = Vectorv (TAKE len (DROP srcoff src)))) (ARRAY srcv src)) := by
  rintro src av i iv n nv ⟨hi,hn,h⟩
  obtain rfl : iv = Litv (IntLit i) := hi
  obtain rfl : nv = Litv (IntLit n) := hn
  unfold Array_subvector_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit i),Litv (IntLit n)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "src" ≠ mlit "srcoff" from (by intro h; cases h),
      show mlit "src" ≠ mlit "len" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "len" from (by intro h; cases h)]
  intro u k s hs hu
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := Varray src) hs (Aux.M6PartD.withEmp hu)
  refine ⟨s.refs,u,Vectorv (TAKE n (DROP i src)),hs,
    ⟨EMPTY,u,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hu⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl,copy_array,← Int.natCast_add,Aux.M5PartD.absNum (Int.natCast_nonneg _),
    Aux.M3PartC.num_nat,LENGTH,Int.not_lt.mpr (Int.natCast_nonneg _),Nat.not_lt.mpr h,
    or_self,if_false]
  

/- HOL4: !src srcv bfr mid afr dstv di div.
      NUM di div /\ LENGTH src = LENGTH mid /\  di = LENGTH bfr
      ==> app (p:'ffi ffi_proj) ^(fetch_v "Array.copy" array_st) [srcv; dstv; div]
      (ARRAY srcv src * ARRAY dstv (bfr ++ mid ++ afr))
    (POSTv uv. ARRAY srcv src * ARRAY dstv (bfr ++ src ++ afr)) -/
theorem array_copy_spec (p : ffi_proj φ) : ∀ (src : List v) srcv (bfr mid afr : List v) dstv di div,
    NUM di div ∧ src.length = mid.length ∧ di = bfr.length →
    app p Array_copy_v [srcv, dstv, div] (STAR (ARRAY srcv src) (ARRAY dstv (bfr ++ mid ++ afr)))
      (POSTv fun _ => STAR (ARRAY srcv src) (ARRAY dstv (bfr ++ src ++ afr))) := by
  rintro src sv bfr mid afr dv _ di ⟨hd,hlen,rfl⟩
  unfold Array_copy_v
  apply recArg
  apply moreArg
  apply lastArg
  refine stepLet (call1 (frameCall (ARRAY dv (bfr ++ mid ++ afr)) (array_length_spec p src sv)) rfl) ?_
  intro z hz
  have h := array_copySlice_spec p src sv 0 (NUM_v 0) src.length z (bfr ++ mid ++ afr) dv
    bfr.length di ⟨rfl,hd,hz,by omega,by simp; omega⟩
  have eq : TAKE bfr.length (bfr ++ mid ++ afr) ++ TAKE src.length (DROP 0 src) ++
      DROP (bfr.length + src.length) (bfr ++ mid ++ afr) = bfr ++ src ++ afr := by
    rw [show bfr.length + src.length = (bfr ++ mid).length by simp [hlen]]
    simp only [DROP,TAKE,List.drop_left,List.drop_zero,List.take_length]
    rw [List.append_assoc bfr mid afr,List.take_left]
  rw [eq] at h
  refine call5 (app_weaken _ _ _ _ _ _ h ?_) rfl
  intro r i hi
  cases r <;> try exact False.elim hi.2
  obtain ⟨_,m,hs,⟨rfl,_⟩,hm⟩ := hi
  exact fromEmp ⟨_,_,hs,rfl,hm⟩

/- HOL4: !src bfr mid afr dstv di div.
      NUM di div /\ LENGTH src = LENGTH mid /\ di = LENGTH bfr
      ==> app (p:'ffi ffi_proj) ^(fetch_v "Array.copyVec" array_st)
            [Vectorv src; dstv; div]
      (ARRAY dstv (bfr ++ mid ++ afr))
    (POSTv uv. ARRAY dstv (bfr ++ src ++ afr)) -/
theorem array_copyVec_spec (p : ffi_proj φ) : ∀ (src bfr mid afr : List v) dstv di div,
    NUM di div ∧ src.length = mid.length ∧ di = bfr.length →
    app p Array_copyVec_v [Vectorv src, dstv, div] (ARRAY dstv (bfr ++ mid ++ afr))
      (POSTv fun _ => ARRAY dstv (bfr ++ src ++ afr)) := by
  rintro src bfr mid afr dv _ di ⟨hd,hlen,rfl⟩
  unfold Array_copyVec_v
  apply recArg
  apply moreArg
  apply lastArg
  have lengthCall : app p VectorProg.vector_length_v [Vectorv src] (ARRAY dv (bfr ++ mid ++ afr))
      (POSTv fun z => STAR (set_sep.cond (NUM src.length z)) (ARRAY dv (bfr ++ mid ++ afr))) := by
    unfold VectorProg.vector_length_v
    apply lastArg
    exact primVal (vs := [Vectorv src]) (z := NUM_v src.length) rfl (by simp) (fun _ => rfl)
  refine stepLet (call1 lengthCall rfl) ?_
  intro z hz
  have h := array_copyVecSlice_spec p src 0 (NUM_v 0) src.length z (bfr ++ mid ++ afr) dv
    bfr.length di ⟨rfl,hd,hz,by omega,by simp; omega⟩
  have eq : TAKE bfr.length (bfr ++ mid ++ afr) ++ TAKE src.length (DROP 0 src) ++
      DROP (bfr.length + src.length) (bfr ++ mid ++ afr) = bfr ++ src ++ afr := by
    rw [show bfr.length + src.length = (bfr ++ mid).length by simp [hlen]]
    simp only [DROP,TAKE,List.drop_left,List.drop_zero,List.take_length]
    rw [List.append_assoc bfr mid afr,List.take_left]
  rw [eq] at h
  refine call5 (app_weaken _ _ _ _ _ _ h ?_) rfl
  intro r i hi
  cases r <;> try exact False.elim hi.2
  obtain ⟨_,m,hs,⟨rfl,_⟩,hm⟩ := hi
  exact fromEmp ⟨_,_,hs,rfl,hm⟩

/- HOL4: ∀l idx len_v idx_v a_v f_v eff.
   NUM (LENGTH l) len_v ∧
   NUM idx idx_v ∧
   idx ≤ LENGTH l ∧
   (!n.
     n < LENGTH l ⇒
     app p f_v [EL n l] (eff l n) (POSTv v. &UNIT_TYPE () v * (eff l (n+1))))
   ⇒
   app (p:'ffi ffi_proj) Array_app_aux_v [f_v; a_v; len_v; idx_v]
     (eff l idx * ARRAY a_v l)
     (POSTv v. &UNIT_TYPE () v * (eff l (LENGTH l)) * ARRAY a_v l) -/
theorem array_app_aux_spec (p : ffi_proj φ) :
    ∀ (l : List v) idx len_v idx_v a_v f_v (eff : List v → Nat → hprop),
      NUM l.length len_v ∧ NUM idx idx_v ∧ idx ≤ l.length ∧
      (∀ n, n < l.length →
        app p f_v [EL n l] (eff l n) (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (eff l (n + 1)))) →
      app p Array_app_aux_v [f_v, a_v, len_v, idx_v] (STAR (eff l idx) (ARRAY a_v l))
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (eff l l.length) (ARRAY a_v l))) := by
  rintro l n len nv av fv eff ⟨hm,hn,bound,hf⟩
  obtain rfl : len = NUM_v l.length := hm
  obtain rfl : nv = NUM_v n := hn
  refine downInd (motive := fun j =>
    app p Array_app_aux_v [fv,av,NUM_v l.length,NUM_v j] (STAR (eff l j) (ARRAY av l))
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (eff l l.length) (ARRAY av l))))
      n bound ?_ ?_
  · unfold Array_app_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ l.length l.length) rfl) ?_
    rintro _ rfl
    refine branch (P := l.length = l.length) rfl ?_ (fun h => (h rfl).elim)
    exact fun _ => tupleVal (vs := []) rfl fun _ hi => pureStar rfl hi
  · intro j hj ih
    unfold Array_app_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ j l.length) rfl) ?_
    rintro _ rfl
    refine branch (P := j = l.length) rfl (fun h => (Nat.ne_of_lt hj h).elim) ?_
    intro _
    refine stepLet (call2 (frameLeft _ (array_sub_spec p l av j (NUM_v j) ⟨rfl,hj⟩)) rfl) ?_
    rintro _ rfl
    refine stepLet (call1 (frameCall (ARRAY av l) (hf j hj)) rfl) ?_
    intro z _
    refine stepLet (call2 (numInc p _ j) rfl) ?_
    rintro _ rfl
    exact call4 ih rfl

/- HOL4: ∀l a_v f_v eff.
   (!n.
     n < LENGTH l ⇒
     app p f_v [EL n l] (eff l n) (POSTv v. &UNIT_TYPE () v * (eff l (n+1))))
   ⇒
   app (p:'ffi ffi_proj) ^(fetch_v "Array.app" array_st) [f_v; a_v] (eff l 0 * ARRAY a_v l)
     (POSTv v. &UNIT_TYPE () v * (eff l (LENGTH l)) * ARRAY a_v l) -/
theorem array_app_spec (p : ffi_proj φ) :
    ∀ (l : List v) a_v f_v (eff : List v → Nat → hprop),
      (∀ n, n < l.length →
        app p f_v [EL n l] (eff l n) (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (eff l (n + 1)))) →
      app p Array_app_v [f_v, a_v] (STAR (eff l 0) (ARRAY a_v l))
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (eff l l.length) (ARRAY a_v l))) := by
  intro l av fv eff hf
  unfold Array_app_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (frameLeft _ (array_length_spec p l av)) rfl) ?_
  intro z hz
  exact call4 (array_app_aux_spec p l 0 z (NUM_v 0) av fv eff ⟨hz,rfl,Nat.zero_le _,hf⟩) rfl

/- HOL4: ∀l idx len_v idx_v a_v f_v eff.
   NUM (LENGTH l) len_v ∧
   NUM idx idx_v ∧
   idx ≤ LENGTH l ∧
   (!n n_v.
      n < LENGTH l ∧
      NUM n n_v ⇒
      app p f_v [n_v; EL n l] (eff l n)
                (POSTv v. &UNIT_TYPE () v * (eff l (n+1))))
   ⇒
   app (p:'ffi ffi_proj) Array_appi_aux_v [f_v; a_v; len_v; idx_v]
     (eff l idx * ARRAY a_v l)
     (POSTv v. &UNIT_TYPE () v * (eff l (LENGTH l)) * ARRAY a_v l) -/
theorem array_appi_aux_spec (p : ffi_proj φ) :
    ∀ (l : List v) idx len_v idx_v a_v f_v (eff : List v → Nat → hprop),
      NUM l.length len_v ∧ NUM idx idx_v ∧ idx ≤ l.length ∧
      (∀ n n_v, n < l.length ∧ NUM n n_v →
        app p f_v [n_v, EL n l] (eff l n) (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (eff l (n + 1)))) →
      app p Array_appi_aux_v [f_v, a_v, len_v, idx_v] (STAR (eff l idx) (ARRAY a_v l))
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (eff l l.length) (ARRAY a_v l))) := by
  rintro l n len nv av fv eff ⟨hm,hn,bound,hf⟩
  obtain rfl : len = NUM_v l.length := hm
  obtain rfl : nv = NUM_v n := hn
  refine downInd (motive := fun j =>
    app p Array_appi_aux_v [fv,av,NUM_v l.length,NUM_v j] (STAR (eff l j) (ARRAY av l))
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (eff l l.length) (ARRAY av l))))
      n bound ?_ ?_
  · unfold Array_appi_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ l.length l.length) rfl) ?_
    rintro _ rfl
    refine branch (P := l.length = l.length) rfl ?_ (fun h => (h rfl).elim)
    exact fun _ => tupleVal (vs := []) rfl fun _ hi => pureStar rfl hi
  · intro j hj ih
    unfold Array_appi_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ j l.length) rfl) ?_
    rintro _ rfl
    refine branch (P := j = l.length) rfl (fun h => (Nat.ne_of_lt hj h).elim) ?_
    intro _
    refine stepLet (call2 (frameLeft _ (array_sub_spec p l av j (NUM_v j) ⟨rfl,hj⟩)) rfl) ?_
    rintro _ rfl
    refine stepLet (call2 (frameCall (ARRAY av l) (hf j (NUM_v j) ⟨hj,rfl⟩)) rfl) ?_
    intro z _
    refine stepLet (call2 (numInc p _ j) rfl) ?_
    rintro _ rfl
    exact call4 ih rfl

/- HOL4: ∀l a_v f_v eff.
   (!n n_v.
     n < LENGTH l ∧
     NUM n n_v ⇒
     app p f_v [n_v; EL n l] (eff l n)
               (POSTv v. &UNIT_TYPE () v * (eff l (n+1))))
   ⇒
   app (p:'ffi ffi_proj) ^(fetch_v "Array.appi" array_st) [f_v; a_v]
     (eff l 0 * ARRAY a_v l)
     (POSTv v. &UNIT_TYPE () v * (eff l (LENGTH l)) * ARRAY a_v l) -/
theorem array_appi_spec (p : ffi_proj φ) :
    ∀ (l : List v) a_v f_v (eff : List v → Nat → hprop),
      (∀ n n_v, n < l.length ∧ NUM n n_v →
        app p f_v [n_v, EL n l] (eff l n) (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (eff l (n + 1)))) →
      app p Array_appi_v [f_v, a_v] (STAR (eff l 0) (ARRAY a_v l))
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (eff l l.length) (ARRAY a_v l))) := by
  intro l av fv eff hf
  unfold Array_appi_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (frameLeft _ (array_length_spec p l av)) rfl) ?_
  intro z hz
  exact call4 (array_appi_aux_spec p l 0 z (NUM_v 0) av fv eff ⟨hz,rfl,Nat.zero_le _,hf⟩) rfl

/- HOL4: !A xs ys n.
      LIST_REL A xs ys ==> LIST_REL A (TAKE n xs) (TAKE n ys) -/
theorem list_rel_take_thm : ∀ (A : α → β → Prop) xs ys n,
    LIST_REL A xs ys → LIST_REL A (TAKE n xs) (TAKE n ys) := by
  intro A xs ys n
  induction xs generalizing ys n with
  | nil => cases ys <;> simp [LIST_REL, TAKE]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      intro h
      cases n with
      | zero => trivial
      | succ n => exact ⟨h.1, ih ys n h.2⟩

/- HOL4: !l. l <> [] ==> (DROP (LENGTH l - 1) l) = [(EL (LENGTH l - 1) l)] -/
theorem drop_pre_length_thm [Nonempty α] : ∀ l : List α,
    l ≠ [] → DROP (l.length - 1) l = [EL (l.length - 1) l] := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (by simp)

/- HOL4: !a n f fv vs av max maxv nv A.
    NUM max maxv /\ LENGTH a = max /\ NUM n nv /\ (A --> A) f fv /\ n <= max /\ LIST_REL A a vs
    ==> app (p:'ffi ffi_proj) Array_modify_aux_v [fv; av; maxv; nv]
    (ARRAY av vs) (POSTv uv. SEP_EXISTS vs1 vs2. ARRAY av (vs1 ++ vs2) * cond(EVERY2 A (TAKE n a) vs1) * cond(EVERY2 A (MAP f (DROP n a)) vs2)) -/
theorem array_modify_aux_spec (p : ffi_proj φ) :
    ∀ (a : List α) n f fv vs av max maxv nv (A : α → v → Prop),
      NUM max maxv ∧ a.length = max ∧ NUM n nv ∧
      Arrow A A f fv ∧ n ≤ max ∧ LIST_REL A a vs →
      app p Array_modify_aux_v [fv, av, maxv, nv] (ARRAY av vs)
        (POSTv fun _ => SEP_EXISTS fun vs1 => SEP_EXISTS fun vs2 =>
          STAR (ARRAY av (vs1 ++ vs2)) (STAR (set_sep.cond (LIST_REL A (TAKE n a) vs1))
            (set_sep.cond (LIST_REL A (MAP f (DROP n a)) vs2)))) := by
  rintro a n f fv vs av m mv nv A ⟨hm,hlen,hn,hf,bound,hr⟩
  subst m
  obtain rfl : mv = NUM_v a.length := hm
  obtain rfl : nv = NUM_v n := hn
  have loop : ∀ (xs : List α) (pre ys : List v), LIST_REL A xs ys →
      app p Array_modify_aux_v [fv,av,NUM_v (xs.length + pre.length),NUM_v pre.length]
        (ARRAY av (pre ++ ys))
        (POSTv fun _ => SEP_EXISTS fun zs => STAR (ARRAY av (pre ++ zs))
          (set_sep.cond (LIST_REL A (MAP f xs) zs))) := by
    intro xs
    induction xs with
    | nil =>
      intro pre ys h
      cases ys with
      | cons => contradiction
      | nil =>
        simp only [List.length_nil,Nat.zero_add]
        unfold Array_modify_aux_v
        apply recArg
        apply moreArg
        apply moreArg
        apply lastArg
        refine stepLet (call2 (numTest p _ pre.length pre.length) rfl) ?_
        rintro _ rfl
        refine branch (P := pre.length = pre.length) rfl ?_ (fun h => (h rfl).elim)
        exact fun _ => tupleVal (vs := []) rfl fun _ hi => ⟨[],starPure hi trivial⟩
    | cons x xs ih =>
      intro pre ys h
      cases ys with
      | nil => contradiction
      | cons y ys =>
        have ok : pre.length < (pre ++ y::ys).length := by simp
        unfold Array_modify_aux_v
        apply recArg
        apply moreArg
        apply moreArg
        apply lastArg
        refine stepLet (call2 (numTest p _ pre.length ((x::xs).length + pre.length)) rfl) ?_
        rintro _ rfl
        refine branch (P := pre.length = (x::xs).length + pre.length) rfl (by simp) ?_
        intro _
        have sub := array_sub_spec p _ av _ (NUM_v _) ⟨rfl,ok⟩
        rw [atAppend] at sub
        refine stepLet (call2 sub rfl) ?_
        rintro _ rfl
        refine stepLet (call1 (arrowOne p _ hf h.1) rfl) ?_
        intro z hz
        have upd := array_update_spec p _ av _ (NUM_v _) z ⟨rfl,ok⟩
        rw [setAppend] at upd
        refine stepLet (call3 upd rfl) ?_
        intro u _
        refine stepLet (call2 (numInc p _ pre.length) rfl) ?_
        rintro _ rfl
        have recCall := ih (pre ++ [z]) ys h.2
        rw [List.length_append,List.length_singleton,
          show xs.length + (pre.length + 1) = (x::xs).length + pre.length by simp; omega] at recCall
        refine call4 (weakenV recCall ?_) rfl
        rintro _ k ⟨zs,hs⟩
        rw [List.append_assoc,List.singleton_append] at hs
        obtain ⟨ha,hr'⟩ := stripPure hs
        exact ⟨z::zs,starPure ha ⟨hz,hr'⟩⟩
  have h := loop _ (TAKE n vs) _ (dropRel hr n)
  have eq : (TAKE n vs).length = n := by
    rw [TAKE,List.length_take,← relLength hr,Nat.min_eq_left bound]
  rw [eq,show (DROP n a).length + n = a.length by simp [DROP]; omega,
    show TAKE n vs ++ DROP n vs = vs from List.take_append_drop _ _] at h
  exact modifyResult (list_rel_take_thm A a vs n hr) h

/- HOL4: !f fv a vs av A A'.
    (A --> A) f fv  /\ LIST_REL A a vs
    ==> app (p:'ffi ffi_proj) ^(fetch_v "Array.modify" array_st) [fv; av]
    (ARRAY av vs) (POSTv uv. SEP_EXISTS vs1. ARRAY av vs1 * cond(EVERY2 A (MAP f a) vs1)) -/
theorem array_modify_spec (p : ffi_proj φ) :
    ∀ f fv a vs av (A : α → v → Prop) (_A' : β),
      Arrow A A f fv ∧ LIST_REL A a vs →
      app p Array_modify_v [fv, av] (ARRAY av vs)
        (POSTv fun _ => SEP_EXISTS fun vs1 => STAR (ARRAY av vs1) (set_sep.cond (LIST_REL A (MAP f a) vs1))) := by
  rintro f fv a vs av A _ ⟨hf,hr⟩
  unfold Array_modify_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (array_length_spec p vs av) rfl) ?_
  intro z hz
  rw [← relLength hr] at hz
  have h := array_modify_aux_spec p a 0 f fv vs av a.length z (NUM_v 0) A
    ⟨hz,rfl,rfl,hf,Nat.zero_le _,hr⟩
  simp only [TAKE,DROP,List.take_zero,List.drop_zero] at h
  exact call4 (modifyFirst h) rfl

/- HOL4: !a n f fv vs av max maxv nv A.
    NUM max maxv /\ max = LENGTH a /\ NUM n nv /\ (NUM --> A --> A) f fv /\ n <= max /\
    LIST_REL A a vs
    ==> app (p:'ffi ffi_proj) Array_modifyi_aux_v [fv; av; maxv; nv]
    (ARRAY av vs) (POSTv uv. SEP_EXISTS vs1 vs2. ARRAY av (vs1 ++ vs2) * cond(EVERY2 A (TAKE n a) vs1) *
      cond(EVERY2 A (MAPi (\i. f (n + i)) (DROP n a)) vs2)) -/
theorem array_modifyi_aux_spec (p : ffi_proj φ) :
    ∀ (a : List α) n f fv vs av max maxv nv (A : α → v → Prop),
      NUM max maxv ∧ max = a.length ∧ NUM n nv ∧
      Arrow NUM (Arrow A A) f fv ∧ n ≤ max ∧ LIST_REL A a vs →
      app p Array_modifyi_aux_v [fv, av, maxv, nv] (ARRAY av vs)
        (POSTv fun _ => SEP_EXISTS fun vs1 => SEP_EXISTS fun vs2 =>
          STAR (ARRAY av (vs1 ++ vs2)) (STAR (set_sep.cond (LIST_REL A (TAKE n a) vs1))
            (set_sep.cond (LIST_REL A (MAPi (fun j => f (n + j)) (DROP n a)) vs2)))) := by
  rintro a n f fv vs av m mv nv A ⟨hm,hlen,hn,hf,bound,hr⟩
  subst m
  obtain rfl : mv = NUM_v a.length := hm
  obtain rfl : nv = NUM_v n := hn
  have loop : ∀ (xs : List α) (pre ys : List v), LIST_REL A xs ys →
      app p Array_modifyi_aux_v [fv,av,NUM_v (xs.length + pre.length),NUM_v pre.length]
        (ARRAY av (pre ++ ys))
        (POSTv fun _ => SEP_EXISTS fun zs => STAR (ARRAY av (pre ++ zs))
          (set_sep.cond (LIST_REL A (MAPi (fun j => f (pre.length + j)) xs) zs))) := by
    intro xs
    induction xs with
    | nil =>
      intro pre ys h
      cases ys with
      | cons => contradiction
      | nil =>
        simp only [List.length_nil,Nat.zero_add]
        unfold Array_modifyi_aux_v
        apply recArg
        apply moreArg
        apply moreArg
        apply lastArg
        refine stepLet (call2 (numTest p _ pre.length pre.length) rfl) ?_
        rintro _ rfl
        refine branch (P := pre.length = pre.length) rfl ?_ (fun h => (h rfl).elim)
        exact fun _ => tupleVal (vs := []) rfl fun _ hi => ⟨[],starPure hi trivial⟩
    | cons x xs ih =>
      intro pre ys h
      cases ys with
      | nil => contradiction
      | cons y ys =>
        have ok : pre.length < (pre ++ y::ys).length := by simp
        unfold Array_modifyi_aux_v
        apply recArg
        apply moreArg
        apply moreArg
        apply lastArg
        refine stepLet (call2 (numTest p _ pre.length ((x::xs).length + pre.length)) rfl) ?_
        rintro _ rfl
        refine branch (P := pre.length = (x::xs).length + pre.length) rfl (by simp) ?_
        intro _
        have sub := array_sub_spec p _ av _ (NUM_v _) ⟨rfl,ok⟩
        rw [atAppend] at sub
        refine stepLet (call2 sub rfl) ?_
        rintro _ rfl
        refine stepLet (call2 (arrowTwo p _ hf (show NUM pre.length (NUM_v pre.length) from rfl) h.1) rfl) ?_
        intro z hz
        have upd := array_update_spec p _ av _ (NUM_v _) z ⟨rfl,ok⟩
        rw [setAppend] at upd
        refine stepLet (call3 upd rfl) ?_
        intro u _
        refine stepLet (call2 (numInc p _ pre.length) rfl) ?_
        rintro _ rfl
        have recCall := ih (pre ++ [z]) ys h.2
        rw [List.length_append,List.length_singleton,
          show xs.length + (pre.length + 1) = (x::xs).length + pre.length by simp; omega] at recCall
        refine call4 (weakenV recCall ?_) rfl
        rintro _ k ⟨zs,hs⟩
        rw [List.append_assoc,List.singleton_append] at hs
        obtain ⟨ha,hr'⟩ := stripPure hs
        have shift : (fun j => f (pre.length + 1 + j)) = (fun j => f (pre.length + (j+1))) := by
          funext j
          rw [show pre.length + 1 + j = pre.length + (j+1) by omega]
        rw [shift] at hr'
        exact ⟨z::zs,starPure ha ⟨hz,hr'⟩⟩
  have h := loop _ (TAKE n vs) _ (dropRel hr n)
  have eq : (TAKE n vs).length = n := by
    rw [TAKE,List.length_take,← relLength hr,Nat.min_eq_left bound]
  rw [eq,show (DROP n a).length + n = a.length by simp [DROP]; omega,
    show TAKE n vs ++ DROP n vs = vs from List.take_append_drop _ _] at h
  exact modifyResult (list_rel_take_thm A a vs n hr) h

/- HOL4: !f fv a vs av A A'.
    (NUM --> A --> A) f fv  /\ LIST_REL A a vs
    ==> app (p:'ffi ffi_proj) ^(fetch_v "Array.modifyi" array_st) [fv; av]
    (ARRAY av vs) (POSTv uv. SEP_EXISTS vs1. ARRAY av vs1 * cond(EVERY2 A (MAPi f a) vs1)) -/
theorem array_modifyi_spec (p : ffi_proj φ) :
    ∀ f fv a vs av (A : α → v → Prop) (_A' : β),
      Arrow NUM (Arrow A A) f fv ∧ LIST_REL A a vs →
      app p Array_modifyi_v [fv, av] (ARRAY av vs)
        (POSTv fun _ => SEP_EXISTS fun vs1 => STAR (ARRAY av vs1) (set_sep.cond (LIST_REL A (MAPi f a) vs1))) := by
  rintro f fv a vs av A _ ⟨hf,hr⟩
  unfold Array_modifyi_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (array_length_spec p vs av) rfl) ?_
  intro z hz
  rw [← relLength hr] at hz
  have h := array_modifyi_aux_spec p a 0 f fv vs av a.length z (NUM_v 0) A
    ⟨hz,rfl,rfl,hf,Nat.zero_le _,hr⟩
  simp only [TAKE,DROP,List.take_zero,List.drop_zero,Nat.zero_add] at h
  exact call4 (modifyFirst h) rfl

/- HOL4: !n f fv init initv a vs av nv (A:'a->v->bool) (B:'b->v->bool).
      (B-->A-->A) f fv /\ LIST_REL B a vs /\ A init initv /\
      NUM n nv /\ n <= LENGTH a
      ==> app (p:'ffi ffi_proj) Array_foldr_aux_v [fv; initv; av; nv]
      (ARRAY av vs) (POSTv val. & A (FOLDR f init (TAKE n a)) val * ARRAY av vs) -/
theorem array_foldr_aux_spec (p : ffi_proj φ) :
    ∀ n f fv init initv a vs av nv (A : α → v → Prop) (B : β → v → Prop),
      Arrow B (Arrow A A) f fv ∧ LIST_REL B a vs ∧ A init initv ∧ NUM n nv ∧ n ≤ a.length →
      app p Array_foldr_aux_v [fv, initv, av, nv] (ARRAY av vs)
        (POSTv fun u => STAR (set_sep.cond (A (FOLDR f init (TAKE n a)) u)) (ARRAY av vs)) := by
  rintro n f fv init initv a vs av nv A B ⟨hf,hr,hinit,hn,bound⟩
  obtain rfl : nv = NUM_v n := hn
  induction n generalizing init initv with
  | zero =>
    unfold Array_foldr_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ 0 0) rfl) ?_
    rintro _ rfl
    refine branch (P := 0 = (0 : Nat)) rfl ?_ (fun h => (h rfl).elim)
    exact fun _ => resultVal (x := initv) rfl fun _ hi => pureStar hinit hi
  | succ n ih =>
    haveI : Nonempty β := by cases a with
      | nil => simp at bound
      | cons x _ => exact ⟨x⟩
    unfold Array_foldr_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ (n+1) 0) rfl) ?_
    rintro _ rfl
    refine branch (P := n+1 = 0) rfl (fun h => (Nat.succ_ne_zero n h).elim) ?_
    intro _
    refine stepLet (call2 (numDec p _ n) rfl) ?_
    rintro _ rfl
    refine stepLet (call2 (numDec p _ n) rfl) ?_
    rintro _ rfl
    refine stepLet (call2 (array_sub_spec p vs av n (NUM_v n) ⟨rfl,by rwa [← relLength hr]⟩) rfl) ?_
    rintro _ rfl
    refine stepLet (call2 (arrowTwo p _ hf (relAt hr (n := n) bound) hinit) rfl) ?_
    intro z hz
    have eq : TAKE (n+1) a = TAKE n a ++ [EL n a] := by
      have h := cf.DROP_EL_CONS a n bound
      have he := List.take_append_drop n a
      change TAKE n a ++ DROP n a = a at he
      rw [h] at he
      refine List.append_cancel_right (show _ ++ DROP (n+1) a = _ ++ DROP (n+1) a from ?_)
      rw [List.append_assoc,List.singleton_append,he]
      exact List.take_append_drop _ _
    rw [eq,FOLDR,List.foldr_append,List.foldr_cons,List.foldr_nil]
    exact call4 (ih _ z hz (by omega)) rfl

/- HOL4: !f fv init initv a av vs (A:'a->v->bool) (B:'b->v->bool).
    (B-->A-->A) f fv /\ LIST_REL B a vs /\ A init initv
    ==> app (p:'ffi ffi_proj) ^(fetch_v "Array.foldr" array_st) [fv; initv; av]
      (ARRAY av vs) (POSTv val. & A (FOLDR f init a) val * ARRAY av vs) -/
theorem array_foldr_spec (p : ffi_proj φ) :
    ∀ f fv init initv a av vs (A : α → v → Prop) (B : β → v → Prop),
      Arrow B (Arrow A A) f fv ∧ LIST_REL B a vs ∧ A init initv →
      app p Array_foldr_v [fv, initv, av] (ARRAY av vs)
        (POSTv fun u => STAR (set_sep.cond (A (FOLDR f init a) u)) (ARRAY av vs)) := by
  rintro f fv init iv a av vs A B ⟨hf,hr,hi⟩
  unfold Array_foldr_v
  apply recArg
  apply moreArg
  apply lastArg
  refine stepLet (call1 (array_length_spec p vs av) rfl) ?_
  intro z hz
  rw [← relLength hr] at hz
  have h := array_foldr_aux_spec p a.length f fv init iv a vs av z A B
    ⟨hf,hr,hi,hz,Nat.le_refl _⟩
  simp only [TAKE,List.take_length] at h
  exact call4 h rfl

/- HOL4: f = Closure v1 env (Fun v2 x) ∧
  app p (Closure (v1 with v := nsBind env x1 v1.v) v2 x) (x2::xs) H Q ⇒
  app p f (x1::x2::xs) H Q -/
theorem IMP_app (p : ffi_proj φ) (f : v) (v1 : sem_env v) (env v2 : varN)
    (x : exp) (x1 x2 : v) (xs : List v) (H : hprop) (Q : res → hprop) :
    f = Closure v1 env (Fun v2 x) ∧
    app p (Closure {v1 with v := nsBind env x1 v1.v} v2 x) (x2 :: xs) H Q →
    app p f (x1 :: x2 :: xs) H Q := by
  rintro ⟨rfl,h⟩
  exact Word8ArrayProof.app_Closure_Fun _ _ _ _ _ _ _ _ _ _ h

/- HOL4: NUM n nv ⇒
  app (p : 'ffi ffi_proj)
    Array_lookup_v
    [arrv; defaultv; nv]
    (ARRAY arrv arrlsv)
    (POSTv v.
      ARRAY arrv arrlsv *
      &(v = any_el n arrlsv defaultv)) -/
theorem array_lookup_spec (p : ffi_proj φ) (n : Nat) (nv arrv defaultv : v) (arrlsv : List v) :
    NUM n nv → app p Array_lookup_v [arrv, defaultv, nv] (ARRAY arrv arrlsv)
      (POSTv fun u => STAR (ARRAY arrv arrlsv) (set_sep.cond (u = misc.any_el n arrlsv defaultv))) := by
  intro h
  obtain rfl : nv = NUM_v n := h
  unfold Array_lookup_v
  apply moreArg
  apply moreArg
  apply lastArg
  rw [anyIndex]
  split
  · rename_i hn
    apply handleVal
    refine call2 (weakenV (array_sub_spec p arrlsv arrv n (NUM_v n) ⟨rfl,hn⟩) ?_) rfl
    intro z
    rw [swapStar]
    exact fun _ hi => hi
  · rename_i hn
    refine handleErr (call2 (subErr p arrlsv arrv n (by omega)) rfl) ?_
    exact resultVal (x := defaultv) rfl fun _ hi => starPure hi rfl

/- HOL4: !a av i iv v.
     INT i iv ==>
     app (p:'ffi ffi_proj) Array_update_v
       [av; iv; v]
       (ARRAY av a)
       (POSTve (λuv. cond (UNIT_TYPE () uv ∧ 0i ≤ i ∧ Num i < LENGTH a) *
                     ARRAY av (LUPDATE v (Num i) a))
               (λev. cond (ev = sub_exn_v ∧ (0i ≤ i ⇒ LENGTH a ≤ Num i)) * ARRAY av a)) -/
theorem array_update_any_spec (p : ffi_proj φ) : ∀ a av i iv x,
    INT i iv → app p Array_update_v [av, iv, x] (ARRAY av a)
      (POSTve (fun uv => STAR (set_sep.cond (UNIT_TYPE () uv ∧ 0 ≤ i ∧ Num i < a.length))
                (ARRAY av (LUPDATE x (Num i) a)))
              (fun ev => STAR (set_sep.cond (ev = sub_exn_v ∧ (0 ≤ i → a.length ≤ Num i))) (ARRAY av a))) := by
  intro a av n nv x h
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Array_update_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  by_cases ok : 0 ≤ n ∧ Num n < a.length
  · obtain ⟨h0,hn⟩ := ok
    refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n),x]) ?_ (by simp) ?_
    · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
        show mlit "x" ≠ mlit "y" from (by intro h; cases h),show mlit "x" ≠ mlit "z" from (by intro h; cases h),show mlit "y" ≠ mlit "z" from (by intro h; cases h)]
    intro i k s hs hi
    obtain ⟨l,j,ha,hl,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := av) (d := Varray a) (F := emp)
      hs (Aux.M6PartD.withEmp hi) (Varray (LUPDATE x (Num n) a)) trivial
    refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl,h0,hn⟩,Aux.M6PartD.fromEmp hnew⟩,?_⟩
    rw [ha]
    delta do_app
    simp only [hl,if_neg (Int.not_lt.mpr h0),Aux.M5PartD.absNum h0,LENGTH,if_neg (Nat.not_le.mpr hn),hw]
    rfl
  · refine Aux.M6PartD.appUpdateErr (vs := [av,Litv (IntLit n),x]) ?_ ?_
    · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
        show mlit "x" ≠ mlit "y" from (by intro h; cases h),show mlit "x" ≠ mlit "z" from (by intro h; cases h),show mlit "y" ≠ mlit "z" from (by intro h; cases h)]
    intro i k s hs hi
    obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := Varray a) hs (Aux.M6PartD.withEmp hi)
    refine ⟨⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl,by omega⟩,hi⟩,?_⟩
    rw [ha]
    delta do_app
    by_cases h0 : n < 0
    · simp only [hl,if_pos h0]
    · have hp : 0 ≤ n := by omega
      simp only [hl,if_neg h0,Aux.M5PartD.absNum hp,LENGTH,if_pos (show a.length ≤ Num n by omega)]

/- HOL4: NUM n nv ⇒
  app (p : 'ffi ffi_proj)
    Array_updateResize_v
    [arrv; defaultv; nv; xv]
    (ARRAY arrv arrlsv)
    (POSTv v. ARRAY v (update_resize arrlsv defaultv xv n)) -/
theorem array_updateResize_spec (p : ffi_proj φ) (n : Nat) (nv arrv defaultv xv : v) (arrlsv : List v) :
    NUM n nv → app p Array_updateResize_v [arrv, defaultv, nv, xv] (ARRAY arrv arrlsv)
      (POSTv fun u => ARRAY u (misc.update_resize arrlsv defaultv xv n)) := by
  intro h
  obtain rfl : nv = NUM_v n := h
  unfold Array_updateResize_v
  apply moreArg
  apply moreArg
  apply moreArg
  apply lastArg
  unfold misc.update_resize
  split
  · rename_i hn
    apply handleVal
    refine stepLet (call3 (array_update_spec p arrlsv arrv n (NUM_v n) xv ⟨rfl,hn⟩) rfl) ?_
    intro u _
    exact resultVal (x := arrv) rfl fun _ hi => hi
  rename_i hn
  have fail : app p Array_update_v [arrv,NUM_v n,xv] (ARRAY arrv arrlsv)
      (POSTe fun _ => ARRAY arrv arrlsv) := by
    refine app_weaken _ _ _ _ _ _ (array_update_any_spec p arrlsv arrv n (NUM_v n) xv rfl) ?_
    intro r i hi
    cases r with
    | Val z =>
      obtain ⟨_,_,_,⟨_,_,_,hlt⟩,_⟩ := hi
      rw [Aux.M3PartC.num_nat] at hlt
      exact (hn hlt).elim
    | Exn z =>
      obtain ⟨_,_,hs,⟨rfl,_⟩,ha⟩ := hi
      exact fromEmp ⟨_,_,hs,rfl,ha⟩
    | _ => exact False.elim hi.2
  refine handleErr (letErr (call3 fail rfl)) ?_
  refine stepLet (call2 (twice p _ n) rfl) ?_
  rintro _ rfl
  refine stepLet (call2 (numInc p _ (n*2)) rfl) ?_
  rintro _ rfl
  refine bindVal (call2 (allocateWith _ (array_alloc_spec p (n*2+1) (NUM_v _) defaultv rfl)) rfl) ?_
  intro dst
  have bound : arrlsv.length ≤ n*2+1 := by change ¬n < arrlsv.length at hn; omega
  have cp := array_copy_spec p arrlsv arrv [] (REPLICATE arrlsv.length defaultv)
    (REPLICATE (n*2+1-arrlsv.length) defaultv) dst 0 (NUM_v 0)
    ⟨rfl,(repLen _ _).symm,rfl⟩
  simp only [List.nil_append,← splitRep _ _ _ bound] at cp
  refine bindVal (call3 cp rfl) ?_
  intro u
  have ok : n < (arrlsv ++ REPLICATE (n*2+1-arrlsv.length) defaultv).length := by
    rw [List.length_append,repLen]
    omega
  refine stepLet (call3 (frameLeft _ (array_update_spec p _ dst n (NUM_v n) xv ⟨rfl,ok⟩)) rfl) ?_
  intro v _
  exact returnRight (x := dst) rfl rfl

/- HOL4: ∀n nv.
  NUM max maxv ∧
  NUM n nv ∧
  LIST_REL R ls arr ∧
  (R --> BOOL) f fv ∧
  n ≤ max ∧
  max = LENGTH ls
  ⇒
  app (p:'ffi ffi_proj) Array_exists_aux_v [fv; arrv; maxv; nv]
    (ARRAY arrv arr)
    (POSTv v. ARRAY arrv arr * &BOOL (EXISTS f (DROP n ls)) v) -/
theorem array_exists_aux_spec (p : ffi_proj φ) (max : Nat) (maxv : v) (R : α → v → Prop)
    (ls : List α) (arr : List v) (f : α → Prop) (fv arrv : v) : ∀ n nv,
    NUM max maxv ∧ NUM n nv ∧ LIST_REL R ls arr ∧ Arrow R BOOL f fv ∧ n ≤ max ∧ max = ls.length →
    app p Array_exists_aux_v [fv, arrv, maxv, nv] (ARRAY arrv arr)
      (POSTv fun u => STAR (ARRAY arrv arr) (set_sep.cond (BOOL (EXISTS f (DROP n ls)) u))) := by
  rintro n nv ⟨hm,hn,hr,hf,bound,rfl⟩
  obtain rfl : maxv = NUM_v ls.length := hm
  obtain rfl : nv = NUM_v n := hn
  refine downInd (motive := fun i => app p Array_exists_aux_v [fv,arrv,NUM_v ls.length,NUM_v i]
    (ARRAY arrv arr) (POSTv fun z => STAR (ARRAY arrv arr)
      (set_sep.cond (BOOL (EXISTS f (DROP i ls)) z)))) n bound ?_ ?_
  · unfold Array_exists_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ ls.length ls.length) rfl) ?_
    rintro _ rfl
    refine branch (P := ls.length = ls.length) rfl ?_ (fun h => (h rfl).elim)
    intro _
    refine conVal (vs := []) (st := TypeStamp (mlit "False") 0 0) rfl rfl ?_
    exact fun _ hi => starPure hi (by simp [DROP,EXISTS,BOOL,BOOL_v,Boolv,bool_type_num])
  · intro i hi ih
    haveI : Nonempty α := by cases ls with
      | nil => simp at hi
      | cons a _ => exact ⟨a⟩
    unfold Array_exists_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ i ls.length) rfl) ?_
    rintro _ rfl
    refine branch (P := i = ls.length) rfl (fun h => (Nat.ne_of_lt hi h).elim) ?_
    intro _
    refine stepLet (call2 (array_sub_spec p arr arrv i (NUM_v i) ⟨rfl,by rwa [← relLength hr]⟩) rfl) ?_
    rintro _ rfl
    refine stepLet (call1 (arrowOne p _ hf (relAt hr hi)) rfl) ?_
    intro z hz
    obtain rfl : z = Boolv (f (EL i ls)) := hz
    rw [cf.DROP_EL_CONS ls i hi]
    refine branch (P := f (EL i ls)) rfl ?_ ?_
    · intro stop
      simp only [EXISTS,stop,true_or]
      refine conVal (vs := []) (st := TypeStamp (mlit "True") 0 1) rfl rfl ?_
      exact fun _ hi => starPure hi (by simp [BOOL,BOOL_v,Boolv,bool_type_num])
    · intro cont
      simp only [EXISTS,cont,false_or]
      refine stepLet (call2 (numInc p _ i) rfl) ?_
      rintro _ rfl
      exact call4 ih rfl

/- HOL4: LIST_REL R ls arr ∧
  (R --> BOOL) f fv
  ⇒
  app (p:'ffi ffi_proj) Array_exists_v [fv; arrv]
    (ARRAY arrv arr)
    (POSTv v. ARRAY arrv arr * &BOOL (EXISTS f ls) v) -/
theorem array_exists_spec (p : ffi_proj φ) (R : α → v → Prop)
    (ls : List α) (arr : List v) (f : α → Prop) (fv arrv : v) :
    LIST_REL R ls arr ∧ Arrow R BOOL f fv →
    app p Array_exists_v [fv, arrv] (ARRAY arrv arr)
      (POSTv fun u => STAR (ARRAY arrv arr) (set_sep.cond (BOOL (EXISTS f ls) u))) := by
  rintro ⟨hr,hf⟩
  unfold Array_exists_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (array_length_spec p arr arrv) rfl) ?_
  intro z hz
  rw [← relLength hr] at hz
  exact call4 (array_exists_aux_spec p ls.length z R ls arr f fv arrv 0 (NUM_v 0)
    ⟨hz,rfl,hr,hf,Nat.zero_le _,rfl⟩) rfl

/- HOL4: ∀n nv.
  NUM max maxv ∧
  NUM n nv ∧
  LIST_REL R ls arr ∧
  (R --> BOOL) f fv ∧
  n ≤ max ∧
  max = LENGTH ls
  ⇒
  app (p:'ffi ffi_proj) Array_all_aux_v [fv; arrv; maxv; nv]
    (ARRAY arrv arr)
    (POSTv v. ARRAY arrv arr * &BOOL (EVERY f (DROP n ls)) v) -/
theorem array_all_aux_spec (p : ffi_proj φ) (max : Nat) (maxv : v) (R : α → v → Prop)
    (ls : List α) (arr : List v) (f : α → Prop) (fv arrv : v) : ∀ n nv,
    NUM max maxv ∧ NUM n nv ∧ LIST_REL R ls arr ∧ Arrow R BOOL f fv ∧ n ≤ max ∧ max = ls.length →
    app p Array_all_aux_v [fv, arrv, maxv, nv] (ARRAY arrv arr)
      (POSTv fun u => STAR (ARRAY arrv arr) (set_sep.cond (BOOL (EVERY f (DROP n ls)) u))) := by
  rintro n nv ⟨hm,hn,hr,hf,bound,rfl⟩
  obtain rfl : maxv = NUM_v ls.length := hm
  obtain rfl : nv = NUM_v n := hn
  refine downInd (motive := fun i => app p Array_all_aux_v [fv,arrv,NUM_v ls.length,NUM_v i]
    (ARRAY arrv arr) (POSTv fun z => STAR (ARRAY arrv arr)
      (set_sep.cond (BOOL (EVERY f (DROP i ls)) z)))) n bound ?_ ?_
  · unfold Array_all_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ ls.length ls.length) rfl) ?_
    rintro _ rfl
    refine branch (P := ls.length = ls.length) rfl ?_ (fun h => (h rfl).elim)
    intro _
    refine conVal (vs := []) (st := TypeStamp (mlit "True") 0 1) rfl rfl ?_
    exact fun _ hi => starPure hi (by simp [DROP,EVERY,BOOL,BOOL_v,Boolv,bool_type_num])
  · intro i hi ih
    haveI : Nonempty α := by cases ls with
      | nil => simp at hi
      | cons a _ => exact ⟨a⟩
    unfold Array_all_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ i ls.length) rfl) ?_
    rintro _ rfl
    refine branch (P := i = ls.length) rfl (fun h => (Nat.ne_of_lt hi h).elim) ?_
    intro _
    refine stepLet (call2 (array_sub_spec p arr arrv i (NUM_v i) ⟨rfl,by rwa [← relLength hr]⟩) rfl) ?_
    rintro _ rfl
    refine stepLet (call1 (arrowOne p _ hf (relAt hr hi)) rfl) ?_
    intro z hz
    obtain rfl : z = Boolv (f (EL i ls)) := hz
    rw [cf.DROP_EL_CONS ls i hi]
    refine branch (P := f (EL i ls)) rfl ?_ ?_
    · intro cont
      simp only [EVERY,cont,true_and]
      refine stepLet (call2 (numInc p _ i) rfl) ?_
      rintro _ rfl
      exact call4 ih rfl
    · intro stop
      simp only [EVERY,stop,false_and]
      refine conVal (vs := []) (st := TypeStamp (mlit "False") 0 0) rfl rfl ?_
      exact fun _ hi => starPure hi (by simp [BOOL,BOOL_v,Boolv,bool_type_num])

/- HOL4: LIST_REL R ls arr ∧
  (R --> BOOL) f fv
  ⇒
  app (p:'ffi ffi_proj) Array_all_v [fv; arrv]
    (ARRAY arrv arr)
    (POSTv v. ARRAY arrv arr * &BOOL (EVERY f ls) v) -/
theorem array_all_spec (p : ffi_proj φ) (R : α → v → Prop)
    (ls : List α) (arr : List v) (f : α → Prop) (fv arrv : v) :
    LIST_REL R ls arr ∧ Arrow R BOOL f fv →
    app p Array_all_v [fv, arrv] (ARRAY arrv arr)
      (POSTv fun u => STAR (ARRAY arrv arr) (set_sep.cond (BOOL (EVERY f ls) u))) := by
  rintro ⟨hr,hf⟩
  unfold Array_all_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (array_length_spec p arr arrv) rfl) ?_
  intro z hz
  rw [← relLength hr] at hz
  exact call4 (array_all_aux_spec p ls.length z R ls arr f fv arrv 0 (NUM_v 0)
    ⟨hz,rfl,hr,hf,Nat.zero_le _,rfl⟩) rfl

end ArrayProof
