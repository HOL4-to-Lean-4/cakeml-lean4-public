import CakeML.Translator.MlTranslator
import CakeML.Basis.Word8ArrayProg
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Characteristic.CfStore
import CakeML.Aux.M6PartD.Cells
import CakeML.Aux.M6PartD.Numbers

noncomputable section
open Classical
namespace Word8ArrayProof
open HOL 
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (∀f. findi f [] = NONE) ∧
  ∀f x xs. findi f (x::xs) = if f x then SOME (0,x) else case findi f xs of NONE => NONE | SOME (n,x) => SOME (n + 1,x) -/
def findi (p : α → Prop) : List α → Option (Nat × α)
  | [] => none
  | x::xs => if p x then some (0,x) else (findi p xs).map fun t => (t.1+1,t.2)


open mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfStore cfApp
open ml_translator hiding Eq And
open std_prelude Word8Prog Word8ArrayProg

/- HOL4: app (p:'ffi ffi_proj)
    (Closure (env with v := nsBind x xv env.v) y body) (yv::ys) H Q ==>
  app p (Closure env x (Fun y body)) (xv::yv::ys) H Q -/
theorem app_Closure_Fun (p : ffi_proj φ) (env : sem_env v) (x y : varN) (xv yv : v)
    (body : exp) (ys : List v) (H : hprop) (Q : res → hprop) :
    app p (Closure {env with v := nsBind x xv env.v} y body) (yv :: ys) H Q →
    app p (Closure env x (Fun y body)) (xv :: yv :: ys) H Q := by
  intro h
  exact Aux.M5PartD.addArg rfl h

/- HOL4: (!st h_i h_k.
    SPLIT (st2heap p st) (h_i,h_k) ==> H h_i ==>
    evaluate (st with clock := 0)
      (env with v := nsBind parameter arg env.v) [body] =
      (st with clock := 0,Rval [result])) ==>
  app (p:'ffi ffi_proj) (Closure env parameter body) [arg]
    H (POSTv v. &(v = result) * H) -/
theorem app_Closure_evaluate (p : ffi_proj φ) (env : sem_env v) (parameter : varN)
    (arg result : v) (body : exp) (H : hprop) :
    (∀ st h_i h_k, SPLIT (st2heap p st) (h_i, h_k) → H h_i →
      evaluate {st with clock := 0} {env with v := nsBind parameter arg env.v} [body] =
        ({st with clock := 0}, Rval [result])) →
    app p (Closure env parameter body) [arg] H (POSTv fun u => STAR (set_sep.cond (u = result)) H) := by
  intro h
  rw [app]
  intro i k s hs hi
  refine ⟨{env with v := nsBind parameter arg env.v}, body, .Val result, i, EMPTY, _,
    SPLIT3_of_SPLIT_emp3 _ _ _ hs, rfl, ?_, ?_⟩
  · exact ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩
  · exact ⟨0,{s with clock := 0},h s i k hs hi,rfl,rfl,st2heap_clock _ _ _⟩

/- HOL4: SPLIT (st2heap p st) (h_i,h_k) /\ W8ARRAY av ws h_i ==>
  ?location. av = Loc T location /\
             store_lookup location st.refs = SOME (W8array ws) -/
theorem scan_store_lookup (p : ffi_proj φ) (st : state φ) (h_i h_k : heap) (av : v) (ws : List word8) :
    SPLIT (st2heap p st) (h_i, h_k) ∧ W8ARRAY av ws h_i →
    ∃ loc, av = Loc True loc ∧ store_lookup loc st.refs = some (W8array ws) := by
  rintro ⟨hs,h⟩
  exact Aux.M5PartD.readCell (x := av) (d := W8array ws) hs (Aux.M6PartD.withEmp h)

/- HOL4: !n nv w wv.
     NUM n nv /\ WORD w wv ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.array" (basis_st())) [nv; wv]
       emp (POSTv v. W8ARRAY v (REPLICATE n w)) -/
theorem w8array_alloc_spec (p : ffi_proj φ) : ∀ n nv w wv, NUM n nv ∧ WORD8 w wv →
    app p Word8Array_array_v [nv, wv] emp (POSTv fun u => W8ARRAY u (REPLICATE n w)) := by
  rintro n nv w wv ⟨h,hw⟩
  have eq : wv = Litv (Word8 w) := by
    rw [hw.2]
    simp [WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  subst wv
  obtain rfl : nv = NUM_v n := h
  unfold Word8Array_array_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [NUM_v n,Litv (Word8 w)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨j,hj,hnew⟩ := Aux.M5PartD.allocCell hs hi (W8array (REPLICATE n w))
  refine ⟨_,j,Loc True (LENGTH s.refs),hj,Aux.M6PartD.fromEmp hnew,?_⟩
  unfold NUM_v
  delta do_app
  simp only [if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),Aux.M5PartD.absNum (Int.natCast_nonneg n),Aux.M3PartC.num_nat,store_alloc]

/- HOL4: !a av n nv.
     NUM n nv /\ n < LENGTH a ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.sub" (basis_st())) [av; nv]
       (W8ARRAY av a) (POSTv v. cond (WORD (EL n a) v) * W8ARRAY av a) -/
theorem w8array_sub_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv,
    NUM n nv ∧ n < a.length →
    app p Word8Array_sub_v [av, nv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (WORD8 (EL n a) u)) (W8ARRAY av a)) := by
  rintro a av n nv ⟨h,hn⟩
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Word8Array_sub_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := W8array a) hs (Aux.M6PartD.withEmp hi)
  refine ⟨s.refs,i,Litv (Word8 (EL n a)),hs,⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,⟨by rw [Aux.dimindex_8]; omega,by simp [WORD_v,Aux.dimindex_8,w2w,n2w,w2n]⟩⟩,hi⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl,if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),Aux.M5PartD.absNum (Int.natCast_nonneg n),Aux.M3PartC.num_nat,LENGTH,if_neg (Nat.not_le.mpr hn)]

/- HOL4: !a av.
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.length" (basis_st())) [av]
       (W8ARRAY av a) (POSTv v. cond (NUM (LENGTH a) v) * W8ARRAY av a) -/
theorem w8array_length_spec (p : ffi_proj φ) : ∀ a av,
    app p Word8Array_length_v [av] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (NUM a.length u)) (W8ARRAY av a)) := by
  intro a av
  unfold Word8Array_length_v
  generalize ml_prog.merge_env _ _ = env
  refine Aux.M6PartD.appOp (vs := [av]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,(namespaceProps.nsLookup_nsBind (δ := Unit) (ε := Unit) (ζ := Unit)).1]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := W8array a) hs (Aux.M6PartD.withEmp hi)
  refine ⟨s.refs,i,NUM_v a.length,hs,⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl]
  rfl

/- HOL4: !ws av start startv end endv w wv.
     NUM start startv ∧ NUM end endv ∧ WORD w wv ∧
     start ≤ LENGTH ws ∧ end ≤ LENGTH ws ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.scanEq" (basis_st()))
       [startv; endv; wv; av]
       (W8ARRAY av ws)
       (POSTv v. cond (NUM (if end ≤ start then end else start +
         LENGTH (FST (SPLITP (\x. x = w) (DROP start (TAKE end ws))))) v) *
         W8ARRAY av ws) -/
theorem w8array_scanEq_spec (p : ffi_proj φ) :
    ∀ (ws : List word8) av start startv stop endv w wv,
      NUM start startv ∧ NUM stop endv ∧ WORD8 w wv ∧ start ≤ ws.length ∧ stop ≤ ws.length →
      app p Word8Array_scanEq_v [startv, endv, wv, av] (W8ARRAY av ws)
        (POSTv fun u => STAR (set_sep.cond (NUM (if stop ≤ start then stop else
          start + (SPLITP (fun x => x = w) (DROP start (TAKE stop ws))).1.length) u)) (W8ARRAY av ws)) := by
  rintro ws av start sv stop ev w wv ⟨h1,h2,hword,h3,h4⟩
  have eq : wv = Litv (Word8 w) := by
    rw [hword.2]
    simp [WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  subst wv
  obtain rfl : sv = Litv (IntLit start) := h1
  obtain rfl : ev = Litv (IntLit stop) := h2
  unfold Word8Array_scanEq_v
  generalize ml_prog.merge_env _ _ = env
  apply app_Closure_Fun
  apply app_Closure_Fun
  apply app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [Litv (IntLit start),Litv (IntLit stop),Litv (Word8 w),av]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "start" ≠ mlit "stop" from (by intro h; cases h),
      show mlit "start" ≠ mlit "w" from (by intro h; cases h),
      show mlit "start" ≠ mlit "a" from (by intro h; cases h),
      show mlit "stop" ≠ mlit "w" from (by intro h; cases h),
      show mlit "stop" ≠ mlit "a" from (by intro h; cases h),
      show mlit "w" ≠ mlit "a" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := scan_store_lookup p s i k av ws ⟨hs,hi⟩
  refine ⟨s.refs,i,NUM_v (if stop ≤ start then stop else
    start + (SPLITP (fun x => x = w) (DROP start (TAKE stop ws))).1.length),
    hs,⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,?_⟩
  rw [ha]
  delta do_app
  simp [hl,Aux.M3PartC.num_nat,LENGTH,h3,h4,NUM_v]

/- HOL4: !ws av start startv end endv w wv.
     NUM start startv ∧ NUM end endv ∧ WORD w wv ∧
     start ≤ LENGTH ws ∧ end ≤ LENGTH ws ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.scanNeq" (basis_st()))
       [startv; endv; wv; av]
       (W8ARRAY av ws)
       (POSTv v. cond (NUM (if end ≤ start then end else start +
         LENGTH (FST (SPLITP (\x. x ≠ w) (DROP start (TAKE end ws))))) v) *
         W8ARRAY av ws) -/
theorem w8array_scanNeq_spec (p : ffi_proj φ) :
    ∀ (ws : List word8) av start startv stop endv w wv,
      NUM start startv ∧ NUM stop endv ∧ WORD8 w wv ∧ start ≤ ws.length ∧ stop ≤ ws.length →
      app p Word8Array_scanNeq_v [startv, endv, wv, av] (W8ARRAY av ws)
        (POSTv fun u => STAR (set_sep.cond (NUM (if stop ≤ start then stop else
          start + (SPLITP (fun x => x ≠ w) (DROP start (TAKE stop ws))).1.length) u)) (W8ARRAY av ws)) := by
  rintro ws av start sv stop ev w wv ⟨h1,h2,hword,h3,h4⟩
  have eq : wv = Litv (Word8 w) := by
    rw [hword.2]
    simp [WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  subst wv
  obtain rfl : sv = Litv (IntLit start) := h1
  obtain rfl : ev = Litv (IntLit stop) := h2
  unfold Word8Array_scanNeq_v
  generalize ml_prog.merge_env _ _ = env
  apply app_Closure_Fun
  apply app_Closure_Fun
  apply app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [Litv (IntLit start),Litv (IntLit stop),Litv (Word8 w),av]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "start" ≠ mlit "stop" from (by intro h; cases h),
      show mlit "start" ≠ mlit "w" from (by intro h; cases h),
      show mlit "start" ≠ mlit "a" from (by intro h; cases h),
      show mlit "stop" ≠ mlit "w" from (by intro h; cases h),
      show mlit "stop" ≠ mlit "a" from (by intro h; cases h),
      show mlit "w" ≠ mlit "a" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := scan_store_lookup p s i k av ws ⟨hs,hi⟩
  refine ⟨s.refs,i,NUM_v (if stop ≤ start then stop else
    start + (SPLITP (fun x => x ≠ w) (DROP start (TAKE stop ws))).1.length),
    hs,⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,?_⟩
  rw [ha]
  delta do_app
  simp [hl,Aux.M3PartC.num_nat,LENGTH,h3,h4,NUM_v]

/- HOL4: !a av n nv w wv.
     NUM n nv /\ n < LENGTH a /\ WORD w wv ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.update" (basis_st()))
       [av; nv; wv]
       (W8ARRAY av a)
       (POSTv v. cond (UNIT_TYPE () v) * W8ARRAY av (LUPDATE w n a)) -/
theorem w8array_update_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv w wv,
    NUM n nv ∧ n < a.length ∧ WORD8 w wv →
    app p Word8Array_update_v [av, nv, wv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (W8ARRAY av (LUPDATE w n a))) := by
  rintro a av n nv w wv ⟨h,hn,hword⟩
  have eq : wv = Litv (Word8 w) := by
    rw [hword.2]
    simp [WORD_v,Aux.dimindex_8,w2w,n2w,w2n]
  subst wv
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Word8Array_update_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n),Litv (Word8 w)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h),show mlit "x" ≠ mlit "z" from (by intro h; cases h),show mlit "y" ≠ mlit "z" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,j,ha,hl,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := av) (d := W8array a) (F := emp)
    hs (Aux.M6PartD.withEmp hi) (W8array (LUPDATE w n a)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,Aux.M6PartD.fromEmp hnew⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl,if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)),Aux.M5PartD.absNum (Int.natCast_nonneg n),Aux.M3PartC.num_nat,LENGTH,if_neg (Nat.not_le.mpr hn),hw]
  rfl

/- HOL4: !a av n nv.
     NUM n nv /\ n < 8 * LENGTH a ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.subBit" (basis_st())) [av; nv]
       (W8ARRAY av a)
       (POSTv v. cond (BOOL ((EL (n DIV 8) a) ' (n MOD 8)) v) * W8ARRAY av a) -/
theorem w8array_subBit_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv,
    NUM n nv ∧ n < 8 * a.length →
    app p Word8Array_subBit_v [av, nv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (BOOL (fcp_index (EL (n / 8) a) (n % 8)) u)) (W8ARRAY av a)) := by
  rintro a av n nv ⟨h,hn⟩
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Word8Array_subBit_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := W8array a) hs (Aux.M6PartD.withEmp hi)
  refine ⟨s.refs,i,Boolv (fcp_index (EL (n / 8) a) (n % 8)),hs,
    ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,?_⟩
  rw [ha]
  have bound : 0 ≤ (n : Int) ∧ (n : Int) < 8 * (a.length : Int) := by omega
  delta do_app
  simp only [hl,LENGTH,if_pos bound,Aux.M3PartC.num_nat]

/- HOL4: !a av n nv b bv.
     NUM n nv /\ n < 8 * LENGTH a /\ BOOL b bv ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.updateBit" (basis_st()))
       [av; nv; bv]
       (W8ARRAY av a)
       (POSTv v. cond (UNIT_TYPE () v) *
                 W8ARRAY av (LUPDATE (((n MOD 8) :+ b) (EL (n DIV 8) a))
                                     (n DIV 8) a)) -/
theorem w8array_updateBit_spec (p : ffi_proj φ) : ∀ (a : List word8) av n nv b bv,
    NUM n nv ∧ n < 8 * a.length ∧ BOOL b bv →
    app p Word8Array_updateBit_v [av, nv, bv] (W8ARRAY av a)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
        (W8ARRAY av (LUPDATE (FCP_UPDATE (n % 8) b (EL (n / 8) a)) (n / 8) a))) := by
  rintro a av n nv b bv ⟨h,hn,hb⟩
  obtain rfl : bv = Boolv b := hb
  obtain rfl : nv = Litv (IntLit n) := h
  unfold Word8Array_updateBit_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit n),Boolv b]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "x" ≠ mlit "y" from (by intro h; cases h),show mlit "x" ≠ mlit "z" from (by intro h; cases h),show mlit "y" ≠ mlit "z" from (by intro h; cases h)]
  intro i k s hs hi
  obtain ⟨l,j,ha,hl,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := av) (d := W8array a) (F := emp)
    hs (Aux.M6PartD.withEmp hi) (W8array (LUPDATE (FCP_UPDATE (n % 8) b (EL (n / 8) a)) (n / 8) a)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,Aux.M6PartD.fromEmp hnew⟩,?_⟩
  rw [ha]
  have bound : 0 ≤ (n : Int) ∧ (n : Int) < 8 * (a.length : Int) := by omega
  have e : Boolv b = Boolv True ↔ b := by by_cases h : b <;> simp [Boolv,h]
  have valid : Boolv b = Boolv True ∨ Boolv b = Boolv False := by by_cases h : b <;> simp [h]
  delta do_app
  simp only [hl,LENGTH,valid,not_true,if_false,if_pos bound,Aux.M3PartC.num_nat,hw]
  simp only [e,hw]
  rfl

/- HOL4: !bs av n nv.
     NUM n nv /\ n < LENGTH bs ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.subBit" (basis_st())) [av; nv]
       (BITARRAY av bs) (POSTv v. cond (BOOL (EL n bs) v) * BITARRAY av bs) -/
theorem bitarray_subBit_spec (p : ffi_proj φ) : ∀ (bs : List Prop) av n nv,
    NUM n nv ∧ n < bs.length →
    app p Word8Array_subBit_v [av, nv] (BITARRAY av bs)
      (POSTv fun u => STAR (set_sep.cond (BOOL (EL n bs) u)) (BITARRAY av bs)) := by
  rintro bs av n nv ⟨hn,hi⟩
  rw [app]
  intro i k s sp hp
  obtain ⟨ws,j,e,hj,hw,he⟩ := hp
  obtain ⟨rfl,rfl⟩ := he
  have h : n < 8 * LENGTH ws := by rw [← LENGTH_bytes_to_bits]; exact hi
  have eq := (SPLIT_emp2 _ _).mp hj
  subst j
  have base := w8array_subBit_spec p ws av n nv ⟨hn,h⟩
  rw [EL_bytes_to_bits ws n h]
  have lift (a : List word8) (p : Prop) (t : heap) (ht : STAR (set_sep.cond p) (W8ARRAY av a) t) :
      STAR (set_sep.cond p) (BITARRAY av (bytes_to_bits a)) t := by
    obtain ⟨l,r,sl,hl,hr⟩ := ht
    exact ⟨l,r,sl,hl,a,r,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hr,rfl,rfl⟩
  refine (show app p _ _ (W8ARRAY av ws) _ from app_weaken p _ _ _ _ _ base ?_) i k s sp hw
  intro r t ht
  cases r with
  | Val x => exact lift _ _ _ ht
  | _ => exact ht

/- HOL4: !bs av n nv b bv.
     NUM n nv /\ n < LENGTH bs /\ BOOL b bv ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.updateBit" (basis_st()))
       [av; nv; bv]
       (BITARRAY av bs)
       (POSTv v. cond (UNIT_TYPE () v) * BITARRAY av (LUPDATE b n bs)) -/
theorem bitarray_updateBit_spec (p : ffi_proj φ) : ∀ (bs : List Prop) av n nv b bv,
    NUM n nv ∧ n < bs.length ∧ BOOL b bv →
    app p Word8Array_updateBit_v [av, nv, bv] (BITARRAY av bs)
      (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (BITARRAY av (LUPDATE b n bs))) := by
  rintro bs av n nv b bv ⟨hn,hi,hb⟩
  rw [app]
  intro i k s sp hp
  obtain ⟨ws,j,e,hj,hw,he⟩ := hp
  obtain ⟨rfl,rfl⟩ := he
  have h : n < 8 * LENGTH ws := by rw [← LENGTH_bytes_to_bits]; exact hi
  have eq := (SPLIT_emp2 _ _).mp hj
  subst j
  have base := w8array_updateBit_spec p ws av n nv b bv ⟨hn,h,hb⟩
  rw [LUPDATE_bytes_to_bits ws n b h]
  have lift (a : List word8) (p : Prop) (t : heap) (ht : STAR (set_sep.cond p) (W8ARRAY av a) t) :
      STAR (set_sep.cond p) (BITARRAY av (bytes_to_bits a)) t := by
    obtain ⟨l,r,sl,hl,hr⟩ := ht
    exact ⟨l,r,sl,hl,a,r,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hr,rfl,rfl⟩
  refine (show app p _ _ (W8ARRAY av ws) _ from app_weaken p _ _ _ _ _ base ?_) i k s sp hw
  intro r t ht
  cases r with
  | Val x => exact lift _ _ _ ht
  | _ => exact ht

/- HOL4: !src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     NUM srcoff srcoffv /\ NUM dstoff dstoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src /\
     dstoff + len <= LENGTH dst ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.copy" (basis_st()))
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (W8ARRAY srcv src * W8ARRAY dstv dst)
       (POSTv v. &(UNIT_TYPE () v) * W8ARRAY srcv src *
                 W8ARRAY dstv (TAKE dstoff dst ⧺
                               TAKE len (DROP srcoff src) ⧺
                               DROP (dstoff + len) dst) ) -/
theorem w8array_copy_spec (p : ffi_proj φ) :
    ∀ (src : List word8) srcv srcoff srcoffv len lenv (dst : List word8) dstv dstoff dstoffv,
      NUM srcoff srcoffv ∧ NUM dstoff dstoffv ∧ NUM len lenv ∧
      srcoff + len ≤ src.length ∧ dstoff + len ≤ dst.length →
      app p Word8Array_copy_v [srcv, srcoffv, lenv, dstv, dstoffv] (STAR (W8ARRAY srcv src) (W8ARRAY dstv dst))
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (STAR (W8ARRAY srcv src)
          (W8ARRAY dstv (TAKE dstoff dst ++ TAKE len (DROP srcoff src) ++ DROP (dstoff + len) dst)))) := by
  rintro src av i iv n nv dst bv d dv ⟨hi,hd,hn,h,g⟩
  obtain rfl : iv = Litv (IntLit i) := hi
  obtain rfl : nv = Litv (IntLit n) := hn
  obtain rfl : dv = Litv (IntLit d) := hd
  unfold Word8Array_copy_v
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
  obtain ⟨l,ha,hl⟩ := Aux.M5PartD.readCell (x := av) (d := W8array src) (F := W8ARRAY bv dst)
    hs (by rw [Aux.M5PartB.starComm]; exact hu)
  obtain ⟨m,j,hb,hm,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := bv) (d := W8array dst) (F := W8ARRAY av src)
    hs hu (W8array (TAKE d dst ++ TAKE n (DROP i src) ++ DROP (d+n) dst)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hnew⟩,?_⟩
  rw [ha,hb]
  delta do_app
  simp only [hl,hm,copy_array,← Int.natCast_add,Aux.M5PartD.absNum (Int.natCast_nonneg _),
    Aux.M3PartC.num_nat,LENGTH,Int.not_lt.mpr (Int.natCast_nonneg _),Nat.not_lt.mpr h,
    Nat.not_lt.mpr g,or_self,if_false,hw]
  rfl

/- HOL4: !src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     NUM srcoff srcoffv /\ NUM dstoff dstoffv /\ NUM len lenv /\ STRING_TYPE src srcv /\
     srcoff + len <= strlen src /\
     dstoff + len <= LENGTH dst ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.copyVec" (basis_st()))
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (W8ARRAY dstv dst)
       (POSTv v. &(UNIT_TYPE () v) *
                 W8ARRAY dstv (TAKE dstoff dst ⧺
                               MAP (n2w o ORD) (explode (mlstring$substring src srcoff len)) ⧺
                               DROP (dstoff + len) dst) ) -/
theorem w8array_copyVec_spec (p : ffi_proj φ) :
    ∀ src srcv srcoff srcoffv len lenv (dst : List word8) dstv dstoff dstoffv,
      NUM srcoff srcoffv ∧ NUM dstoff dstoffv ∧ NUM len lenv ∧ STRING_TYPE src srcv ∧
      srcoff + len ≤ strlen src ∧ dstoff + len ≤ dst.length →
      app p Word8Array_copyVec_v [srcv, srcoffv, lenv, dstv, dstoffv] (W8ARRAY dstv dst)
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u))
          (W8ARRAY dstv (TAKE dstoff dst ++ MAP (n2w ∘ ORD) (explode (substring src srcoff len)) ++
            DROP (dstoff + len) dst))) := by
  rintro src sv i iv n nv dst bv d dv ⟨hi,hd,hn,hsv,h,g⟩
  obtain rfl : iv = Litv (IntLit i) := hi
  obtain rfl : nv = Litv (IntLit n) := hn
  obtain rfl : dv = Litv (IntLit d) := hd
  obtain rfl : sv = Litv (StrLit src) := hsv
  unfold Word8Array_copyVec_v
  generalize ml_prog.merge_env _ _ = env
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  apply Word8ArrayProof.app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [Litv (StrLit src),Litv (IntLit i),Litv (IntLit n),bv,Litv (IntLit d)]) ?_ (by simp) ?_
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
  obtain ⟨m,j,hb,hm,hw,hj,hnew⟩ := Aux.M5PartD.writeCell (x := bv) (d := W8array dst) (F := emp)
    hs (Aux.M6PartD.withEmp hu) (W8array (TAKE d dst ++ MAP (n2w ∘ ORD) (explode (substring src i n)) ++ DROP (d+n) dst)) trivial
  refine ⟨_,j,UNIT_v (),hj,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,Aux.M6PartD.fromEmp hnew⟩,?_⟩
  rw [hb]
  have hx : i+n ≤ (explode src).length := by rw [← LENGTH_explode] at h; exact h
  have hy : d+n ≤ (ws_to_chars dst).length := by simpa [ws_to_chars,MAP] using g
  have eq : chars_to_ws (TAKE d (ws_to_chars dst) ++ TAKE n (DROP i (explode src)) ++
      DROP (d+n) (ws_to_chars dst)) =
      TAKE d dst ++ MAP (n2w ∘ ORD) (explode (substring src i n)) ++ DROP (d+n) dst := by
    have round : (ws_to_chars dst).map (fun c => (n2w (ORD c) : word8)) = dst := by
      have hr := Aux.M5PartD.byteRound dst
      rw [explode_implode] at hr
      exact hr
    have sub : explode (substring src i n) = TAKE n (DROP i (explode src)) := by
      cases src
      rw [Aux.PD_substring_eq,explode_implode,explode_implode]
    rw [Aux.M5PartD.charsRound,sub]
    simp only [List.map_append,TAKE,DROP,List.map_take,List.map_drop,round,MAP]
    rfl
  delta do_app
  simp only [hm,copy_array,← Int.natCast_add,Aux.M5PartD.absNum (Int.natCast_nonneg _),
    Aux.M3PartC.num_nat,LENGTH,Int.not_lt.mpr (Int.natCast_nonneg _),Nat.not_lt.mpr hx,
    Nat.not_lt.mpr hy,or_self,if_false,eq,hw]
  rfl

/- HOL4: !src srcv srcoff srcoffv len lenv.
     NUM srcoff srcoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src ==>
     app (p:'ffi ffi_proj) ^(fetch_v "Word8Array.substring" (basis_st()))
       [srcv; srcoffv; lenv]
       (W8ARRAY srcv src)
       (POSTv v. &(STRING_TYPE (implode (MAP (CHR o w2n) (TAKE len (DROP srcoff src)))) v) *
                 W8ARRAY srcv src) -/
theorem w8array_substring_spec (p : ffi_proj φ) : ∀ (src : List word8) srcv srcoff srcoffv len lenv,
    NUM srcoff srcoffv ∧ NUM len lenv ∧ srcoff + len ≤ src.length →
    app p Word8Array_substring_v [srcv, srcoffv, lenv] (W8ARRAY srcv src)
      (POSTv fun u => STAR (set_sep.cond
        (STRING_TYPE (implode (MAP (CHR ∘ w2n) (TAKE len (DROP srcoff src)))) u)) (W8ARRAY srcv src)) := by
  rintro src av i iv n nv ⟨hi,hn,h⟩
  obtain rfl : iv = Litv (IntLit i) := hi
  obtain rfl : nv = Litv (IntLit n) := hn
  unfold Word8Array_substring_v
  generalize ml_prog.merge_env _ _ = env
  apply app_Closure_Fun
  apply app_Closure_Fun
  refine Aux.M6PartD.appOp (vs := [av,Litv (IntLit i),Litv (IntLit n)]) ?_ (by simp) ?_
  · simp [cfNormalise.exp2v_list,cfNormalise.exp2v,Aux.M6PartD.bindLookup,
      show mlit "src" ≠ mlit "srcoff" from (by intro h; cases h),
      show mlit "src" ≠ mlit "len" from (by intro h; cases h),
      show mlit "srcoff" ≠ mlit "len" from (by intro h; cases h)]
  intro u k s hs hu
  obtain ⟨l,ha,hl⟩ := scan_store_lookup p s u k av src ⟨hs,hu⟩
  refine ⟨s.refs,u,STRING_v (implode (MAP (CHR ∘ w2n) (TAKE n (DROP i src)))),hs,
    ⟨EMPTY,u,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hu⟩,?_⟩
  rw [ha]
  delta do_app
  simp only [hl,copy_array,← Int.natCast_add,Aux.M5PartD.absNum (Int.natCast_nonneg _),
    Aux.M3PartC.num_nat,LENGTH,Int.not_lt.mpr (Int.natCast_nonneg _),Nat.not_lt.mpr h,
    or_self,if_false]
  rfl

/- HOL4: ! f arr i.
  findi f arr = SOME (i, x) ==>
    EL i arr = x /\
    f (EL i arr) /\ (! m. m < i ==> ~ f (EL m arr)) /\ i < LENGTH(arr) -/
theorem findi_spec_SOME [Nonempty α] (x : α) : ∀ f arr i,
    findi f arr = some (i, x) →
    EL i arr = x ∧ f (EL i arr) ∧ (∀ m, m < i → ¬ f (EL m arr)) ∧ i < arr.length := by
  intro f arr
  induction arr with
  | nil => simp [findi]
  | cons a as ih =>
    intro i h
    rw [findi] at h
    split at h
    · cases h
      exact ⟨rfl, by assumption, by simp, Nat.zero_lt_succ _⟩
    · rename_i ha
      cases ht : findi f as with
      | none => simp [ht] at h
      | some p =>
        rcases p with ⟨j,y⟩
        simp [ht] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨e,hf,hmin,hj⟩ := ih j ht
        refine ⟨e,hf,?_,Nat.succ_lt_succ hj⟩
        intro m hm
        cases m with
        | zero => exact ha
        | succ n => exact hmin n (Nat.lt_of_succ_lt_succ hm)

/- HOL4: ! i arr f.
    EL i arr = x /\
    i < LENGTH (arr) /\ f (EL i arr) /\ (! m. m < i ==> ~ f (EL m arr)) ==>
    findi f arr = SOME (i, x) -/
theorem findi_spec_SOME_rev [Nonempty α] (x : α) : ∀ i (arr : List α) (f : α → Prop),
    EL i arr = x ∧ i < arr.length ∧ f (EL i arr) ∧ (∀ m, m < i → ¬ f (EL m arr)) →
    findi f arr = some (i, x) := by
  intro i arr
  induction arr generalizing i with
  | nil => simp
  | cons a as ih =>
    rintro f ⟨e,hi,hf,hmin⟩
    rw [findi]
    cases i with
    | zero =>
      change f a at hf
      change a = x at e
      rw [if_pos hf, e]
    | succ j =>
      rw [if_neg (show ¬f a from hmin 0 (by omega)),
        ih j f ⟨e,Nat.lt_of_succ_lt_succ hi,hf,fun m hm => hmin (m+1) (by omega)⟩]
      rfl

/- HOL4: ! f arr i.
  findi f arr = NONE ==>
    (! i. i < LENGTH arr ==> ~ f (EL i arr)) -/
theorem findi_spec_NONE [Nonempty α] : ∀ f (arr : List α) (_i : β),
    findi f arr = none → ∀ i, i < arr.length → ¬ f (EL i arr) := by
  intro f arr u
  induction arr with
  | nil => simp
  | cons a as ih =>
    simp only [findi]
    split
    · simp
    · rename_i ha
      intro h i hi
      have ht : findi f as = none := by simpa using h
      cases i with
      | zero => exact ha
      | succ j => exact ih ht j (Nat.lt_of_succ_lt_succ hi)

/- HOL4: ! f arr i.
    (! i. i < LENGTH arr ==> ~ f (EL i arr)) ==>
    findi f arr = NONE -/
theorem findi_spec_NONE_rev [Nonempty α] : ∀ (f : α → Prop) (arr : List α) (_i : β),
    (∀ i, i < arr.length → ¬ f (EL i arr)) → findi f arr = none := by
  intro f arr u
  induction arr with
  | nil => intro; rfl
  | cons a as ih =>
    intro h
    rw [findi, if_neg (show ¬f a from h 0 (Nat.zero_lt_succ _)),
      ih (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]
    rfl

/- HOL4: ! arr arrv f fv av n nv old p.
    findi f old = NONE /\
    (WORD8 --> BOOL) f fv /\ NUM (LENGTH arr + LENGTH old) av /\ NUM (LENGTH old) nv ==>
    app (p:'ffi ffi_proj) Word8Array_findi_aux_v
      [fv; arrv; av; nv]
      (W8ARRAY arrv (old ++ arr))
      (POSTv v. W8ARRAY arrv (old ++ arr) *
          cond (OPTION_TYPE (PAIR_TYPE NUM WORD8) (findi f (old ++ arr)) v)) -/
open Aux.M6PartD

theorem w8array_find_aux_spec : ∀ (arr : List word8) arrv f fv av (_n : α) nv old (p : ffi_proj φ),
    findi f old = none ∧ Arrow WORD8 BOOL f fv ∧ NUM (arr.length + old.length) av ∧ NUM old.length nv →
    app p Word8Array_findi_aux_v [fv, arrv, av, nv] (W8ARRAY arrv (old ++ arr))
      (POSTv fun u => STAR (W8ARRAY arrv (old ++ arr))
        (set_sep.cond (OPTION_TYPE (PAIR_TYPE NUM WORD8) (findi f (old ++ arr)) u))) := by
  rintro arr arrv f fv av u nv old p ⟨ho,hf,ha,hn⟩
  obtain rfl : av = NUM_v (arr.length + old.length) := ha
  obtain rfl : nv = NUM_v old.length := hn
  have hmin : ∀ i, i < old.length → ¬ f (EL i (old ++ arr)) := by
    intro i hi
    rw [beforeAppend _ _ _ hi]
    exact findi_spec_NONE f old () ho i hi
  rw [Nat.add_comm,List.length_append.symm]
  have bound : old.length ≤ (old ++ arr).length := by simp
  clear ho
  generalize old ++ arr = xs at *
  generalize old.length = n at *
  revert hmin
  refine downInd (motive := fun i => (∀ j, j < i → ¬ f (EL j xs)) →
    app p Word8Array_findi_aux_v [fv,arrv,NUM_v xs.length,NUM_v i] (W8ARRAY arrv xs)
      (POSTv fun z => STAR (W8ARRAY arrv xs)
        (set_sep.cond (OPTION_TYPE (PAIR_TYPE NUM WORD8) (findi f xs) z)))) n bound ?_ ?_
  · intro hmin
    unfold Word8Array_findi_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ xs.length xs.length) rfl) ?_
    rintro _ rfl
    refine branch (P := xs.length = xs.length) rfl ?_ (fun h => (h rfl).elim)
    intro _
    rw [findi_spec_NONE_rev f xs () hmin]
    exact conVal (vs := []) (st := TypeStamp (mlit "None") 2 0) rfl rfl
      fun _ hi => starPure hi rfl
  · intro n hn ih hmin
    unfold Word8Array_findi_aux_v
    apply recArg
    apply moreArg
    apply moreArg
    apply lastArg
    refine stepLet (call2 (numTest p _ n xs.length) rfl) ?_
    rintro _ rfl
    refine branch (P := n = xs.length) rfl (fun h => (Nat.ne_of_lt hn h).elim) ?_
    intro _
    have sub := w8array_sub_spec p xs arrv n (NUM_v n) ⟨rfl,hn⟩
    refine stepLet (call2 sub rfl) ?_
    intro z hz
    refine stepLet (call1 (arrowOne p _ hf hz) rfl) ?_
    intro b hb
    obtain rfl : b = Boolv (f (EL n xs)) := hb
    refine branch (P := f (EL n xs)) rfl ?_ ?_
    · intro hit
      rw [findi_spec_SOME_rev _ n xs f ⟨rfl,hn,hit,hmin⟩]
      refine stepLet (call2 sub rfl) ?_
      intro w hw
      refine tupleLet (vs := [NUM_v n,w]) rfl ?_
      refine conVal (vs := [Conv none [NUM_v n,w]]) (st := TypeStamp (mlit "Some") 2 1)
        rfl rfl ?_
      exact fun _ hi => starPure hi ⟨_,rfl,_,_,rfl,rfl,hw⟩
    intro miss
    refine stepLet (call2 (numInc p _ n) rfl) ?_
    rintro _ rfl
    refine call4 (ih ?_) rfl
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ miss
    exact hmin i (by omega)

/- HOL4: !f fv arr arrv.
    (WORD8 --> BOOL) f fv ==>
    app (p:'ffi ffi_proj) Word8Array_findi_v [fv; arrv]
      (W8ARRAY arrv arr)
      (POSTv v. W8ARRAY arrv arr *
          cond (OPTION_TYPE (PAIR_TYPE NUM WORD8) (findi f arr) v)) -/
theorem w8array_find_spec (p : ffi_proj φ) : ∀ f fv arr arrv,
    Arrow WORD8 BOOL f fv → app p Word8Array_findi_v [fv, arrv] (W8ARRAY arrv arr)
      (POSTv fun u => STAR (W8ARRAY arrv arr)
        (set_sep.cond (OPTION_TYPE (PAIR_TYPE NUM WORD8) (findi f arr) u))) := by
  intro f fv arr arrv hf
  unfold Word8Array_findi_v
  apply recArg
  apply lastArg
  refine stepLet (call1 (w8array_length_spec p arr arrv) rfl) ?_
  intro z hz
  exact call4 (w8array_find_aux_spec arr arrv f fv z () (NUM_v 0) [] p ⟨rfl,hf,hz,rfl⟩) rfl

end Word8ArrayProof
