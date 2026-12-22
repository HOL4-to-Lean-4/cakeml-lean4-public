import CakeML.Aux.M6PartC.Calls
import CakeML.Basis.ClFFI
import CakeML.Basis.Word8ArrayProof

noncomputable section
open Classical HOL mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
open ml_translator hiding Eq And
open Aux.M5PartB clFFI Word8ArrayProof
namespace Aux.M6PartC
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type} {p : ffi_proj φ} {e : sem_env v} {H K : hprop} {Q : res → hprop}

theorem empL (H : hprop) : STAR emp H = H := by
  funext i; apply propext
  constructor
  · rintro ⟨_,j,h,rfl,hj⟩
    rwa [(SPLIT_emp1 _ _).mp h] at hj
  · exact fun h => ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,rfl,h⟩

theorem keepApp {f : v} {xs : List v} {J : v → hprop} (K : hprop)
    (h : app p f xs H (POSTv J)) :
    app p f xs (STAR K H) (POSTv fun y => STAR K (J y)) := by
  apply app_wgframe p _ _ _ _ K _ _ h
  · rw [starComm]; exact fun _ h => h
  rintro r i ⟨a,b,sp,ha,hb⟩
  cases r <;> try exact ha.2.elim
  refine ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,?_,gcAll _⟩
  rw [POSTv,POST,starComm]
  exact ⟨a,b,sp,ha,hb⟩

theorem keepPure {f : v} {xs : List v} {P : v → Prop} {L : hprop} (K : hprop)
    (h : app p f xs H (POSTv fun y => STAR (set_sep.cond (P y)) L)) :
    app p f xs (STAR K H) (POSTv fun y => STAR (set_sep.cond (P y)) (STAR K L)) := by
  have t := keepApp K h
  simp only [← starAssoc,starComm K (set_sep.cond _)] at t ⊢
  exact t

theorem bindAny {n : Option varN} {a b : exp} {J : v → hprop}
    (hn : ¬ is_bound_Fun n a)
    (ha : cf p a e H (POSTv J))
    (hb : ∀ x, cf p b {e with v := nsOptBind n x e.v} (J x) Q) :
    cf p (Let n a b) e H Q := by
  rw [cf,if_neg hn]
  apply local_elim
  exact ⟨_,⟨ha,⟨fun _ _ h => h.2.elim,fun _ _ _ _ h => h.2.elim,fun _ _ h => h.2.elim⟩⟩,hb⟩

theorem bindCall {n : Option varN} {op : ast.op} {xs : List exp} {b : exp} {J : v → hprop}
    (ha : cf p (App op xs) e H (POSTv J))
    (hb : ∀ x, cf p b {e with v := nsOptBind n x e.v} (J x) Q) :
    cf p (Let n (App op xs) b) e H Q :=
  bindAny (by cases n <;> simp [is_bound_Fun]) ha hb

theorem alloc (p : ffi_proj φ) (H : hprop) (n : Nat) {x : v} (h : Word8Prog.WORD8 (n2w 0) x) :
    app p Word8ArrayProg.Word8Array_array_v [NUM_v n,x] H
     (POSTv fun y => STAR H (W8ARRAY y (REPLICATE n (n2w 0)))) := by
  have t := keepApp H (w8array_alloc_spec p n (NUM_v n) _ x ⟨rfl,h⟩)
  rwa [starComm H emp,empL] at t

theorem callFFI {cl : List mlstring} {av : v} {a b : List word8} {n : mlstring}
    {u : «namespace».id modN varN} {W : Prop}
    (hw : W) (hn : n ∈ cl_ffi_part.2.2.map Prod.fst)
    (hf : mk_ffi_next cl_ffi_part n [] a (encode cl) = some (FFIreturn b (encode cl)))
    (hu : lookup e.v u = some av) :
    cf p (App (FFI n) [Lit (StrLit (mlit "")),Var u]) e
      (STAR (STAR (IOx cl_ffi_part cl) (set_sep.cond W)) (W8ARRAY av a))
      (POSTv fun _ => STAR (STAR (IOx cl_ffi_part cl) (set_sep.cond W)) (W8ARRAY av b)) := by
  rw [cf]
  intro i hi
  let C := STAR (IOx cl_ffi_part cl) (set_sep.cond W)
  let ns := cl_ffi_part.2.2.map Prod.fst
  let F := fun ev => STAR (one (FFI_part (encode cl) (mk_ffi_next cl_ffi_part) ns ev))
    (set_sep.cond (implode [] ∉ ns))
  obtain ⟨j,k,sp,hj,hk⟩ := hi
  obtain ⟨l,_,sp',⟨ev,he⟩,rfl,_⟩ := hj
  have hlj := (SPLIT_emp2 _ _).mp sp'
  subst l
  refine ⟨STAR (F ev) (W8ARRAY av a),emp,POSTv (fun _ => STAR C (W8ARRAY av b)),
    frameEmpty ⟨j,k,sp,he,hk⟩,⟨_,_,rfl,(lookup_eq _ _).trans hu,[],a,emp,encode cl,mk_ffi_next cl_ffi_part,ns,ev,hn,rfl,?_,?_⟩,?_⟩
  · rw [empL,starComm (F ev),starAssoc (W8ARRAY av a)]
    exact fun _ h => h
  · rw [hf]
    simp only [empL,starAssoc]
    intro s hs
    obtain ⟨r,t,hsp,hr,ht⟩ := hs
    rw [POSTv,POST,starComm]
    exact ⟨r,t,hsp,hr,⟨t,EMPTY,(SPLIT_emp2 _ _).mpr rfl,⟨_,ht⟩,rfl,hw⟩⟩
  · rintro r s ⟨a,b,hsp,ha,_⟩
    exact ⟨a,b,hsp,ha,gcAll b⟩


theorem callUnit {f x : v} {u : mlstring} {t : exp}
    (op : do_opapp [f,x] = some (e, Mat (Var (Short u)) [(Pcon none [],t)]))
    (hv : lookup e.v (Short u) = some (Conv none []))
    (ht : cf p t e H Q) :
    app p f [x] H Q := by
  rw [app,app_basic_iff_htriple_valid _ _ _ _ _ _ _ op]
  intro st i k sp hi
  obtain ⟨r,j,g,h,hs,hq,he⟩ := cf_sound p t _ _ _ ht st i k sp hi
  refine ⟨r,j,g,h,hs,hq,?_⟩
  have ev (s : state φ) :
      evaluate s e [Mat (Var (Short u)) [(Pcon none [],t)]] = evaluate s e [t] := by
    have hvar := exp2v_evaluate (Var (Short u)) e s _ ((lookup_eq _ _).trans hv)
    rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,hvar]
    have eq : nsAppend (alist_to_ns []) e.v = e.v := by cases e.v; rfl
    simp [can_pmatch_all,MAP,HD,pmatch,pmatch_list,eq,
      LENGTH,evaluate_match_def.2,pat_bindings,pats_bindings,ALL_DISTINCT]
  cases r <;> simp only [evaluate_to_heap,evaluate_ck,ev] at * <;> exact he

theorem countFFI (cl : List mlstring) (h : cl.length < 256*256) :
    mk_ffi_next cl_ffi_part (mlit "get_arg_count") [] (REPLICATE 2 (n2w 0)) (encode cl) =
      some (FFIreturn [n2w cl.length,n2w (cl.length / 256)] (encode cl)) := by
  have hd : decode (encode cl) = some cl := Classical.epsilon_spec encode_decode_exists cl
  simp [mk_ffi_next,cl_ffi_part,ALOOKUP,hd,ffi_get_arg_count,h,REPLICATE,ffi_resultMAP]
  rfl

theorem letNil {n : Option varN} {b : exp}
    (hn : lookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (hb : cf p b {e with v := nsOptBind n (Conv (some (TypeStamp (mlit "[]") 1 0)) []) e.v} H Q) :
    cf p (Let n (Con (some (Short (mlit "[]"))) []) b) e H Q := by
  let z := Conv (some (TypeStamp (mlit "[]") 1 0)) []
  refine bindAny (J := fun y => STAR H (set_sep.cond (y = z)))
    (by cases n <;> simp [is_bound_Fun]) ?_ ?_
  · rw [cf]
    apply local_elim
    have ht := (lookup_eq _ _).trans hn
    refine ⟨[],z,by simp [do_con_check,ht],by simp [build_conv,ht,z],rfl,?_⟩
    exact fun i hi => ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,rfl⟩
  · intro y
    apply local_intro_prop _ _ _ _ (cf_local _ _ _)
    rintro rfl
    exact hb


theorem minusOne (p : ffi_proj φ) (H : hprop) (m : Nat) :
    app p mlbasicsProg.minus_v [NUM_v (m+1), NUM_v 1] H
      (POSTv fun y => STAR (set_sep.cond (NUM m y)) H) := by
  apply closeMore
  apply closeCF
  rw [cf]
  apply local_elim
  refine ⟨↑(m+1 : Nat),(1 : Int),(lookup_eq _ _).trans rfl,(lookup_eq _ _).trans rfl,
    by simp,by simp,?_,fun _ _ h => h.2.elim,fun _ _ _ _ h => h.2.elim,fun _ _ h => h.2.elim⟩
  intro i hi
  refine ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,?_⟩,hi⟩
  simp [NUM,NUM_v]

theorem eqZero (p : ffi_proj φ) (H : hprop) (m : Nat) :
    app p mlbasicsProg.eq_v [NUM_v m, NUM_v 0] H
      (POSTv fun y => STAR (set_sep.cond (BOOL (m = 0) y)) H) := by
  apply closeMore
  apply closeCF
  rw [cf]
  apply local_elim
  refine ⟨NUM_v m,NUM_v 0,(lookup_eq _ _).trans rfl,(lookup_eq _ _).trans rfl,
    ?_,?_,?_,?_⟩
  · simp [NUM_v,no_closures]
  · simp [NUM_v,no_closures]
  · simp [NUM_v,types_match,lit_same_type]
  intro i hi
  refine ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,?_⟩,hi⟩
  simp [BOOL,BOOL_v,NUM_v]

theorem maxTwo (p : ffi_proj φ) (H : hprop) (m : Nat) :
    app p std_prelude.max_v [NUM_v 2, NUM_v m] H
      (POSTv fun y => STAR (set_sep.cond (NUM (max 2 m) y)) H) := by
  apply closeMore
  rw [app]
  intro i k s sp hi
  refine ⟨_,_,.Val (NUM_v (max 2 m)),i,EMPTY,_,Aux.M5PartD.splitEmpty sp,rfl,
    ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hi⟩,0,{s with clock := 0},?_,rfl,rfl,rfl⟩
  unfold evaluate_ck
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
  simp only [evaluate_def.2.2.2.2.2.2.2.2.1,REVERSE,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,evaluate_def.2.1,evaluate_def.2.2.2.2.2.2.1,lookup_eq]
  let env := (ml_prog.merge_env std_prelude.std_prelude_env_14 ml_prog.init_env).v
  let vs := nsBind (mlit "v2") (NUM_v m) (nsBind (mlit "v1") (NUM_v 2) env)
  have hx : lookup vs (Short (mlit "v1")) = some (NUM_v 2) := rfl
  have hy : lookup vs (Short (mlit "v2")) = some (NUM_v m) := rfl
  have ht : do_app (s.refs,s.ffi) (Test (Compare Lt) IntT) [NUM_v 2,NUM_v m] =
      some ((s.refs,s.ffi),Rval (Boolv ((2 : Int) < (m : Int)))) := by rfl
  simp [env,vs] at hx hy
  by_cases hm : 2 < m
  · have hi : (2 : Int) < m := by omega
    simp [hx,hy,REVERSE,ht,HD,do_if,list_result,hi,evaluate_def.2.2.2.2.2.2.1,lookup_eq,
      Nat.max_eq_right (by omega : 2 ≤ m)]
  · have hi : ¬ (2 : Int) < m := by omega
    simp [hx,hy,REVERSE,ht,HD,do_if,list_result,hi,evaluate_def.2.2.2.2.2.2.1,lookup_eq,
      Nat.max_eq_left (by omega : m ≤ 2),Boolv]

theorem indexBytes (m : Nat) (h : m < 65536) (xs : List word8) :
    w2n (EL 1 (n2w m :: n2w (m / 256) :: xs)) * 256 +
      w2n (EL 0 (n2w m :: n2w (m / 256) :: xs)) = m := by
  simp only [EL,HD,TL,w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 8 (by decide)]
  omega

theorem lengthFFI (cl : List mlstring) (m : Nat) (h : cl.length < 256*256) (hm : m < cl.length) :
    mk_ffi_next cl_ffi_part (mlit "get_arg_length") [] [n2w m,n2w (m/256)] (encode cl) =
      some (FFIreturn [n2w (strlen (EL m cl)),n2w (strlen (EL m cl) / 256)] (encode cl)) := by
  have hd : decode (encode cl) = some cl := Classical.epsilon_spec encode_decode_exists cl
  have he : mlit "get_arg_count" ≠ mlit "get_arg_length" := by intro e; cases e
  simp [mk_ffi_next,cl_ffi_part,ALOOKUP,hd,he]
  unfold ffi_get_arg_length
  simp only
  let i := w2n (n2w (m/256) : word8)*256 + w2n (n2w m : word8)
  have hx : i = m := indexBytes m (by omega) []
  change ((if 2 = 2 ∧ cl.length < 256*256 ∧ i < cl.length then
    some (FFIreturn [n2w (strlen (EL i cl)),n2w (strlen (EL i cl) / 256)] cl)
    else none).bind fun r => some (ffi_resultMAP encode r)) = _
  rw [if_pos ⟨rfl,h,show i < cl.length by omega⟩,hx]
  rfl


def argBytes (s : mlstring) (xs : List word8) :=
  (explode s).map char_to_word8 ++ xs.drop (strlen s)

theorem argFFI (cl : List mlstring) (m : Nat) (h : cl.length < 256*256) (hm : m < cl.length)
    (xs : List word8) (hl : strlen (EL m cl) ≤ xs.length+2) :
    mk_ffi_next cl_ffi_part (mlit "get_arg") [] (n2w m::n2w (m/256)::xs) (encode cl) =
      some (FFIreturn (argBytes (EL m cl) (n2w m::n2w (m/256)::xs)) (encode cl)) := by
  have hd : decode (encode cl) = some cl := Classical.epsilon_spec encode_decode_exists cl
  have he : mlit "get_arg_count" ≠ mlit "get_arg" := by intro e; cases e
  have he' : mlit "get_arg_length" ≠ mlit "get_arg" := by intro e; cases e
  simp [mk_ffi_next,cl_ffi_part,ALOOKUP,hd,he,he']
  let i := w2n (n2w (m/256) : word8)*256 + w2n (n2w m : word8)
  have hx : i = m := indexBytes m (by omega) xs
  change ((if 2 ≤ xs.length+2 ∧ i < cl.length ∧ strlen (EL i cl) ≤ xs.length+2 then
    some (FFIreturn (argBytes (EL i cl) (n2w m::n2w (m/256)::xs)) cl)
    else none).bind fun r => some (ffi_resultMAP encode r)) = _
  rw [if_pos ⟨by omega,by omega,by rwa [hx]⟩,hx]
  rfl

theorem strArg (p : ffi_proj φ) (s : mlstring) (xs : List word8) (av : v) :
    app p Word8ArrayProg.Word8Array_substring_v [av,NUM_v 0,NUM_v (strlen s)]
      (W8ARRAY av (argBytes s xs))
      (POSTv fun u => STAR (set_sep.cond (STRING_TYPE s u)) (W8ARRAY av (argBytes s xs))) := by
  have he : strlen s = (explode s).length := by cases s; rw [explode_implode]; rfl
  have h := w8array_substring_spec p (argBytes s xs) av 0 (NUM_v 0) (strlen s) (NUM_v (strlen s))
    ⟨rfl,rfl,by simp [argBytes,he]⟩
  have hc (c : char) : CHR (w2n (char_to_word8 c)) = c := by
    have h := c.val.isLt
    simp only [char_to_word8,w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 8 (by decide),
      ORD,Nat.mod_eq_of_lt h,CHR,dif_pos h]
  have ht : TAKE (strlen s) (DROP 0 (argBytes s xs)) = (explode s).map char_to_word8 := by
    unfold argBytes
    rw [DROP,List.drop_zero,TAKE]
    exact List.take_left' (by simp [he])
  rw [ht] at h
  simpa [MAP,List.map_map,Function.comp_def,hc,implode_explode] using h

theorem letCons {n : Option varN} {b : exp} {x y : v} {a c : «namespace».id modN varN}
    (hx : lookup e.v a = some x) (hy : lookup e.v c = some y)
    (hn : lookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hb : cf p b {e with v := nsOptBind n (Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]) e.v} H Q) :
    cf p (Let n (Con (some (Short (mlit "::"))) [Var a,Var c]) b) e H Q := by
  let z := Conv (some (TypeStamp (mlit "::") 1 1)) [x,y]
  refine bindAny (J := fun y => STAR H (set_sep.cond (y = z)))
    (by cases n <;> simp [is_bound_Fun]) ?_ ?_
  · rw [cf]
    apply local_elim
    have ht := (lookup_eq _ _).trans hn
    refine ⟨[x,y],z,by simp [do_con_check,ht],by simp [build_conv,ht,z],?_,?_⟩
    · simp [exp2v_list,exp2v,lookup_eq,hx,hy]
    exact fun i hi => ⟨i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hi,rfl,rfl⟩
  · intro y
    apply local_intro_prop _ _ _ _ (cf_local _ _ _)
    rintro rfl
    exact hb


theorem ifZero {n : Nat} {u : «namespace».id modN varN} {t b : exp}
    (hv : lookup e.v u = some (BOOL_v (n = 0)))
    (ht : n = 0 → cf p t e H Q) (hb : n ≠ 0 → cf p b e H Q) :
    cf p (If (Var u) t b) e H Q := by
  rw [cf]
  apply local_elim
  exact ⟨_,n = 0,(lookup_eq _ _).trans hv,rfl,ht,hb⟩

theorem dropEL (cl : List mlstring) (n : Nat) (h : n < cl.length) :
    DROP n cl = EL n cl :: DROP (n+1) cl ∧ EL n cl ∈ cl := by
  induction n generalizing cl with
  | zero => cases cl <;> simp_all [DROP,EL,HD]
  | succ n ih =>
    cases cl with
    | nil => simp at h
    | cons a cl =>
      obtain ⟨e,t⟩ := ih cl (by simpa using h)
      exact ⟨e,List.mem_cons_of_mem _ t⟩


theorem carryCF {b : exp} {J : v → hprop} (K : hprop)
    (h : cf p b e H (POSTv J)) :
    cf p b e (STAR H K) (POSTv fun y => STAR (J y) K) := by
  apply local_frame _ K _ _ _ _ (cf_local _ _ _) h (fun _ t => t)
  rintro r i ⟨a,b,sp,ha,hb⟩
  cases r <;> try exact ha.2.elim
  exact ⟨a,b,sp,ha,hb⟩

theorem dropRight {b : exp} {K : hprop} (h : cf p b e H Q) :
    cf p b e (STAR H K) Q := by
  rw [starComm]
  exact local_gc_pre_on K H _ _ _ (cf_local _ _ _) (fun _ t => t) h

theorem swapApp {eH : hprop} {f : v} {xs : List v} {J : v → hprop} (K : hprop)
    (h : app p f xs H (POSTv J)) :
    app p f xs (STAR (STAR eH K) H) (POSTv fun y => STAR (STAR eH (J y)) K) := by
  have t := keepApp (STAR eH K) h
  simpa only [starAssoc,starComm K (J _)] using t

end Aux.M6PartC
