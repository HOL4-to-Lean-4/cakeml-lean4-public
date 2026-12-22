import CakeML.Aux.M7PartA.Close
noncomputable section
namespace Aux.M7PartA
open Classical HOL mlstring ast «namespace» semanticPrimitives cfHeapsBase cfHeaps cfApp cf TextIOProg
open cfNormalise ml_prog ml_translator set_sep mlbasicsProg
open Aux.M6PartD (frameCall frameLeft numTest numInc)
variable {φ : Type} {p : ffi_proj φ} {H J : hprop} {Q : res → hprop}
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open fsFFI fsFFIProps Marshalling
theorem evalNil {α : Type} (a : α → v → Prop) (e : sem_env v)
    (hc : nsLookup e.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0)) :
    ml_translator.Eval e (Con (some (Short (mlit "[]"))) []) (LIST_TYPE a []) := by
  refine Eval_Con e _ _ [] (TypeStamp (mlit "[]") 1 0) ⟨hc,trivial,?_⟩
  rintro (_|_) h
  · rfl
  · exact False.elim h

theorem evalCons {α : Type} {a : α → v → Prop} {e : sem_env v} {x y : exp} {z : α} {zs : List α}
    (hc : nsLookup e.c (Short (mlit "::")) = some (2,TypeStamp (mlit "::") 1 1))
    (hx : ml_translator.Eval e x (a z)) (hy : ml_translator.Eval e y (LIST_TYPE a zs)) :
    ml_translator.Eval e (Con (some (Short (mlit "::"))) [x,y]) (LIST_TYPE a (z::zs)) := by
  refine Eval_Con e _ _ [(a z,x),(LIST_TYPE a zs,y)] (TypeStamp (mlit "::") 1 1) ⟨hc,⟨hx,hy,trivial⟩,?_⟩
  rintro (_|⟨u,_|⟨v,_|_⟩⟩) h
  · exact False.elim h
  · exact False.elim h.2
  · exact ⟨u,v,rfl,h.1,h.2.1⟩
  · exact False.elim h.2.2

theorem strArrow : Arrow CHAR STRING_TYPE (fun c => implode [c]) StringProg.chr_to_str_v := by
  unfold StringProg.chr_to_str_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro v c hv
  apply Eval_implode
  apply evalCons (ctorFast rfl) (Eval_Var_general _ _ _ hv _ (by apply lookupVar; rfl))
  exact evalNil _ _ (ctorFast rfl)

theorem pairArrow : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat StringProg.strcat_v := by
  unfold StringProg.strcat_v
  apply Aux.M5PartA.funIff.mp
  apply Eval_Fun
  intro u a hu
  apply Eval_Fun
  intro v b hv
  apply Eval_concat _ _ [a,b]
  apply evalCons (ctorFast rfl) (Eval_Var_general _ _ _ hu _ (by apply lookupVar; rfl))
  apply evalCons (ctorFast rfl) (Eval_Var_general _ _ _ hv _ (by apply lookupVar; rfl))
  exact evalNil _ _ (ctorFast rfl)

theorem strPair (p : ffi_proj φ) (H : hprop) (a b : mlstring) :
    app p StringProg.strcat_v [STRING_v a,STRING_v b] H
      (POSTv fun u => STAR (set_sep.cond (u = STRING_v (mlstring.strcat a b))) H) := by
  have first := arrowFrame (H := H) (p := p) (x := a) (xv := STRING_v a) pairArrow rfl
  simp only [app] at first ⊢
  refine app_basic_weaken _ _ _ _ _ _ ?_ first
  intro r s h
  cases r with
  | Val f =>
    obtain ⟨hf,hs⟩ := h
    refine ⟨H,s,EMPTY,(SPLIT_emp2 ..).mpr rfl,hs,rfl,?_⟩
    apply app_weaken _ _ _ _ _ _ (arrowFrame (H := H) (x := b) (xv := STRING_v b) hf rfl)
    intro r t h
    cases r with
    | Val y => exact Aux.M6PartD.pureStar h.1 h.2
    | _ => exact h
  | _ => exact h



theorem hatPair (p : ffi_proj φ) (H : hprop) (a b : mlstring) :
    app p strcat_1_v [STRING_v a,STRING_v b] H
      (POSTv fun u => STAR (set_sep.cond (u = STRING_v (mlstring.strcat a b))) H) := by
  unfold strcat_1_v
  apply app_of_cf p [mlit "v1",mlit "v2"] _ (App Opapp [App Opapp
    [Var (Long (mlit "String") (Short (mlit "strcat"))),Var (Short (mlit "v1"))],
    Var (Short (mlit "v2"))]) _ _ _ (by simp) rfl
  rw [cf.cf]
  apply local_elim
  exact ⟨_,_,lookupLong rfl,moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl),strPair p H a b⟩

theorem nulChar (p : ffi_proj φ) (H : hprop) :
    app p CharProg.char_chr_v [NUM_v 0] H
      (POSTv fun u => STAR (set_sep.cond (u = Litv (ast.Char (CHR 0)))) H) := by
  unfold CharProg.char_chr_v
  apply Aux.M6PartD.lastArg
  refine Aux.M6PartD.primVal (vs := [NUM_v 0]) rfl (by simp) ?_
  intro s
  delta do_app
  have hn : Num 0 = 0 := by
    have h := Classical.epsilon_spec (p := fun n : Nat => (0 : Int) = ↑n) ⟨0,rfl⟩
    exact (Int.ofNat_inj.mp h.symm)
  simp [NUM_v,check_type,do_conversion,the_Litv_IntLit,ABS,hn]

def fileConf (s : mlstring) := MAP (fun c => (n2w (ORD c) : word8)) (explode s) ++ [n2w 0]
def openingBytes := REPLICATE 9 (n2w 0 : word8)

theorem nameProps (s : mlstring) (nonul : ¬ MEM (CHR 0) (explode s))
    (bc : ∀ c, CHR (w2n (n2w (ORD c) : word8)) = c) :
    getNullTermStr (fileConf s) = some (explode s) ∧
    mlstring.strcat s (implode [CHR 0]) = implode (MAP (CHR ∘ w2n) (fileConf s)) := by
  have he : MAP (CHR ∘ w2n) (MAP (fun c => (n2w (ORD c) : word8)) (explode s)) = explode s := by
    have h : (fun c : char => CHR (w2n (n2w (ORD c) : word8))) = _root_.id := funext bc
    simp only [MAP,List.map_map,Function.comp_def,h,List.map_id]
  have hw : w2n (n2w 0 : word8) = 0 := by simp [w2n,n2w]
  constructor
  · unfold fileConf
    rw [getNullTermStr_add_null [],he]
    intro h
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp h
    have e := bc c
    rw [eq,hw] at e
    exact nonul (e.symm ▸ mem)
  · unfold fileConf
    rw [show ∀ l r : List word8, MAP (CHR ∘ w2n) (l ++ r) =
        MAP (CHR ∘ w2n) l ++ MAP (CHR ∘ w2n) r from fun _ _ => List.map_append,he]
    cases s
    simp only [explode_implode,MAP,List.map_cons,List.map_nil,Function.comp_apply,hw]
    simp [mlstring.strcat,mlstring.concat,FLAT,MAP,strlit]

theorem throwBad {e : sem_env v} {n : mlstring}
    (hc : nsLookup e.c (Short (mlit "BadFileName")) = some (0,ExnStamp 5))
    (k : SEP_IMP H (Q (.Exn (Conv (some (ExnStamp 5)) [])))) :
    cf.cf p (Let (some n) (Con (some (Short (mlit "BadFileName"))) []) (Raise (Var (Short n)))) e H Q := by
  rw [cf.cf,if_neg (by simp [is_bound_Fun])]
  apply local_elim
  refine ⟨POSTv (fun z s => z = Conv (some (ExnStamp 5)) [] ∧ H s),⟨?_,noExit ..⟩,?_⟩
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


def descStr (n : Nat) := implode (MAP (CHR ∘ w2n) (n2w8 n))

def openPost (gs : IO_fs) (x : word8) (xs : List word8) : hprop :=
  SEP_EXISTS fun b => STAR (IOx fs_ffi_part gs) (W8ARRAY b (x::xs))

theorem returnDesc {e : sem_env v} {u : exp} {name : mlstring} {st : stamp}
    (hc : nsLookup e.c (Short name) = some (1,st))
    (y : v) (hy : exp2v e u = some y)
    (k : SEP_IMP H (Q (.Val (Conv (some st) [y])))) :
    cf.cf p (Con (some (Short name)) [u]) e H Q := by
  rw [cf.cf]
  apply local_elim
  exact ⟨[y],_,by simp [do_con_check,hc],by simp [build_conv,hc],moreArgs hy rfl,k⟩

theorem launch_raw_openIn (s : mlstring) (fs gs : IO_fs) (x : word8) (xs : List word8)
    (eq : mlstring.strcat s (implode [CHR 0]) = implode (MAP (CHR ∘ w2n) (fileConf s)))
    (dec : decode (encode fs) = some fs)
    (act : ffi_open_in (fileConf s) openingBytes fs = some (.FFIreturn (x::xs) gs))
    (ok : x = n2w 0 → xs = n2w8 (nextFD fs) ∧
      SEP_IMP (openPost gs x xs) (Q (.Val (inVal (STRING_v (descStr (nextFD fs)))))))
    (bad : x ≠ n2w 0 → SEP_IMP (openPost gs x xs)
      (Q (.Exn (Conv (some (ExnStamp 5)) [])))) :
    app p TextIO_raw_openIn_v [STRING_v s] (IOx fs_ffi_part fs) Q := by
  have lk : ALOOKUP fs_ffi_part.2.2 (mlit "open_in") = some ffi_open_in :=
    (byName_eq _ _).trans rfl
  have mem : mlit "open_in" ∈ fs_ffi_part.2.2.map Prod.fst :=
    List.Mem.head _
  have nx : mk_ffi_next fs_ffi_part (mlit "open_in") (fileConf s) openingBytes (encode fs) =
      some (.FFIreturn (x::xs) (encode gs)) := by
    unfold mk_ffi_next
    change fs_ffi_part.2.1 (encode fs) = _ at dec
    simp only [lk,dec,Option.bind_eq_bind,Option.bind,act,Option.pure_def]
    rfl
  unfold TextIO_raw_openIn_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply letCall (newBytes p _ 9)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
  intro b
  apply bindKnown _ (nulChar p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply letCall (arrowFrame (p := p) (x := CHR 0) (xv := Litv (ast.Char (CHR 0))) strArrow rfl)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro z
  apply onHeap
  rintro t ⟨hz,h⟩
  rw [show z = STRING_v (implode [CHR 0]) from hz]
  refine ⟨_,h,?_⟩
  have cat := hatPair p (STAR (IOx fs_ffi_part fs) (W8ARRAY b openingBytes)) s (implode [CHR 0])
  rw [eq] at cat
  apply bindKnown _ cat
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindFS _ _ _ b _ _ _ mem nx (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply bindKnown (Litv (Word8 x)) (frameLeft _ (show app p Word8ArrayProg.Word8Array_sub_v [b,NUM_v 0]
      (W8ARRAY b (x::xs)) (POSTv fun u => STAR (set_sep.cond (u = Litv (Word8 x))) (W8ARRAY b (x::xs))) from by
    have sub := Word8ArrayProof.w8array_sub_spec p (x::xs) b 0 (NUM_v 0) ⟨rfl,by simp⟩
    simpa only [Word8Prog.WORD8,Aux.M5PartA.word8Eq] using sub))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (byteTest p _ x (n2w 0))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (x = n2w 0),x = n2w 0,lookupFast rfl,rfl,?_,?_⟩
  · intro he
    obtain ⟨rfl,g⟩ := ok he
    have len : (n2w8 (nextFD fs)).length = 8 := LENGTH_n2w8 _
    apply letCall (frameLeft _ (Word8ArrayProof.w8array_substring_spec p (x::n2w8 (nextFD fs)) b 1
      (NUM_v 1) 8 (NUM_v 8) ⟨rfl,rfl,by simp [len]⟩))
    · rfl
    · exact lookupLong rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs rfl rfl))
    intro y
    apply returnDesc (name := mlit "Instream") (st := TypeStamp (mlit "Instream") 13 0)
      (ctorFast rfl) y (lookupFast rfl)
    rintro t ⟨_,u,d,⟨rfl,hy⟩,hu⟩
    rw [(SPLIT_emp1 ..).mp d] at hu
    have ey : y = STRING_v (descStr (nextFD fs)) := by
      simpa only [STRING_TYPE,descStr,TAKE,DROP,List.drop_succ_cons,List.drop_zero,
        List.take_of_length_le (Nat.le_of_eq len)] using hy
    rw [ey]
    exact g t ⟨b,hu⟩
  · intro he
    exact throwBad (ctorFast rfl) (fun t h => bad he t ⟨b,h⟩)

theorem launch_openOut (s : mlstring) (fs gs : IO_fs) (x : word8) (xs : List word8)
    (eq : mlstring.strcat s (implode [CHR 0]) = implode (MAP (CHR ∘ w2n) (fileConf s)))
    (dec : decode (encode fs) = some fs)
    (act : ffi_open_out (fileConf s) openingBytes fs = some (.FFIreturn (x::xs) gs))
    (ok : x = n2w 0 → xs = n2w8 (nextFD fs) ∧
      SEP_IMP (openPost gs x xs) (Q (.Val (outVal (STRING_v (descStr (nextFD fs)))))))
    (bad : x ≠ n2w 0 → SEP_IMP (openPost gs x xs)
      (Q (.Exn (Conv (some (ExnStamp 5)) [])))) :
    app p TextIO_openOut_v [STRING_v s] (IOx fs_ffi_part fs) Q := by
  have lk : ALOOKUP fs_ffi_part.2.2 (mlit "open_out") = some ffi_open_out :=
    (byName_eq _ _).trans rfl
  have mem : mlit "open_out" ∈ fs_ffi_part.2.2.map Prod.fst :=
    List.mem_cons_of_mem _ (List.Mem.head _)
  have nx : mk_ffi_next fs_ffi_part (mlit "open_out") (fileConf s) openingBytes (encode fs) =
      some (.FFIreturn (x::xs) (encode gs)) := by
    unfold mk_ffi_next
    change fs_ffi_part.2.1 (encode fs) = _ at dec
    simp only [lk,dec,Option.bind_eq_bind,Option.bind,act,Option.pure_def]
    rfl
  unfold TextIO_openOut_v
  apply runOne rfl
  simp only [extend_env_rec,extend_env_v_rec,ZIP]
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply letCall (newBytes p _ 9)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl (moreArgs (lookupFast rfl) rfl)
  intro b
  apply bindKnown _ (nulChar p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply letCall (arrowFrame (p := p) (x := CHR 0) (xv := Litv (ast.Char (CHR 0))) strArrow rfl)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) rfl
  intro z
  apply onHeap
  rintro t ⟨hz,h⟩
  rw [show z = STRING_v (implode [CHR 0]) from hz]
  refine ⟨_,h,?_⟩
  have cat := hatPair p (STAR (IOx fs_ffi_part fs) (W8ARRAY b openingBytes)) s (implode [CHR 0])
  rw [eq] at cat
  apply bindKnown _ cat
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  apply bindFS _ _ _ b _ _ _ mem nx (lookupFast rfl) (lookupFast rfl)
  apply bindKnown _ (zeroByte p _)
  · rfl
  · exact lookupLong rfl
  · exact moreArgs rfl rfl
  apply bindKnown (Litv (Word8 x)) (frameLeft _ (show app p Word8ArrayProg.Word8Array_sub_v [b,NUM_v 0]
      (W8ARRAY b (x::xs)) (POSTv fun u => STAR (set_sep.cond (u = Litv (Word8 x))) (W8ARRAY b (x::xs))) from by
    have sub := Word8ArrayProof.w8array_sub_spec p (x::xs) b 0 (NUM_v 0) ⟨rfl,by simp⟩
    simpa only [Word8Prog.WORD8,Aux.M5PartA.word8Eq] using sub))
  · rfl
  · exact lookupLong rfl
  · exact moreArgs (lookupFast rfl) (moreArgs rfl rfl)
  apply bindKnown _ (byteTest p _ x (n2w 0))
  · rfl
  · exact lookupFast rfl
  · exact moreArgs (lookupFast rfl) (moreArgs (lookupFast rfl) rfl)
  rw [cf.cf]
  apply local_elim
  refine ⟨Boolv (x = n2w 0),x = n2w 0,lookupFast rfl,rfl,?_,?_⟩
  · intro he
    obtain ⟨rfl,g⟩ := ok he
    have len : (n2w8 (nextFD fs)).length = 8 := LENGTH_n2w8 _
    apply letCall (frameLeft _ (Word8ArrayProof.w8array_substring_spec p (x::n2w8 (nextFD fs)) b 1
      (NUM_v 1) 8 (NUM_v 8) ⟨rfl,rfl,by simp [len]⟩))
    · rfl
    · exact lookupLong rfl
    · exact moreArgs (lookupFast rfl) (moreArgs rfl (moreArgs rfl rfl))
    intro y
    apply returnDesc (name := mlit "Outstream") (st := TypeStamp (mlit "Outstream") 14 0)
      (ctorFast rfl) y (lookupFast rfl)
    rintro t ⟨_,u,d,⟨rfl,hy⟩,hu⟩
    rw [(SPLIT_emp1 ..).mp d] at hu
    have ey : y = STRING_v (descStr (nextFD fs)) := by
      simpa only [STRING_TYPE,descStr,TAKE,DROP,List.drop_succ_cons,List.drop_zero,
        List.take_of_length_le (Nat.le_of_eq len)] using hy
    rw [ey]
    exact g t ⟨b,hu⟩
  · intro he
    exact throwBad (ctorFast rfl) (fun t h => bad he t ⟨b,h⟩)
end Aux.M7PartA
