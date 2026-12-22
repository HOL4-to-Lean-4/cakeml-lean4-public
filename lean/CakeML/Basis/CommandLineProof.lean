import CakeML.Characteristic.CfMain
import CakeML.Aux.M6PartC.Frames
import CakeML.Characteristic.CfLetAuto
import CakeML.Translator.MlTranslator
import CakeML.Basis.CommandLineProg
import CakeML.Basis.ClFFI
import CakeML.Basis.Word8ArrayProof
import CakeML.Translator.Monadic.CfMonad

noncomputable section
open Classical
namespace CommandLineProof
open HOL cfHeapsBase set_sep semanticPrimitives mlstring clFFI ml_monadBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀cl. wfcl cl ⇔ EVERY validArg cl ∧ LENGTH cl < 256 * 256 ∧ cl ≠ [] -/
def wfcl (l : List mlstring) := (∀ x ∈ l, validArg x) ∧ l.length < 256*256 ∧ l ≠ []
/- HOL4: ∀cl. COMMANDLINE cl = IOx cl_ffi_part cl * &wfcl cl -/
def COMMANDLINE (l : List mlstring) := STAR (IOx cl_ffi_part l) (cond (wfcl l))
/- HOL4: name () = (λcl. (M_success (HD cl),cl)) -/
def name [Nonempty β] (_ : Unit) : M (List β) β α := fun l => (M_success (HD l),l)
/- HOL4: arguments () = (λcl. (M_success (TL cl),cl)) -/
def arguments (_ : Unit) : M (List β) (List β) α := fun l => (M_success (TL l),l)


open Aux.M6PartC
open cfMain cfLetAuto cfApp CommandLineProg ast «namespace» ml_monad_translator
open ml_translator hiding Eq And

/- HOL4: COMMANDLINE cl = COMMANDLINE cl * &wfcl cl -/
theorem COMMANDLINE_wfcl (cl : List mlstring) :
    COMMANDLINE cl = STAR (COMMANDLINE cl) (set_sep.cond (wfcl cl)) := by
  funext s
  apply propext
  rw [(HCOND_EXTRACT _ _ (COMMANDLINE cl) s).2.1]
  exact ⟨fun h => ⟨h,((HCOND_EXTRACT _ _ (COMMANDLINE cl) s).2.1.mp h).2⟩,And.left⟩

/- HOL4: wfcl cl ⇒ (COMMANDLINE cl) ^set_tm -/
theorem COMMANDLINE_precond (cl : List mlstring) (events : List ffi.io_event) :
    wfcl cl → COMMANDLINE cl
      (INSERT (FFI_part (encode cl) (mk_ffi_next cl_ffi_part)
        [mlit "get_arg_count", mlit "get_arg_length", mlit "get_arg"] events) EMPTY) := by
  intro h
  apply (HCOND_EXTRACT _ (IOx cl_ffi_part cl) (COMMANDLINE cl) _).2.1.mpr
  refine ⟨?_,h⟩
  unfold IOx cfHeapsBase.IO
  refine ⟨events,?_⟩
  apply (HCOND_EXTRACT _ _ (COMMANDLINE cl) _).2.1.mpr
  exact ⟨rfl,by simp [cl_ffi_part]; refine ⟨?_,?_,?_⟩ <;> intro e <;> cases e⟩

/- HOL4: FFI_part_hprop (COMMANDLINE x) -/
theorem COMMANDLINE_FFI_part_hprop (x : List mlstring) : FFI_part_hprop (COMMANDLINE x) := by
  apply FFI_part_hprop_STAR
  left
  apply FFI_part_hprop_SEP_EXISTS
  intro t
  apply FFI_part_hprop_STAR
  left
  rintro h rfl
  exact ⟨_,_,_,_,Or.inl rfl⟩

/- HOL4: 2 <= LENGTH a ==>
   app (p:'ffi ffi_proj) CommandLine_read16bit_v [av]
     (W8ARRAY av a)
     (POSTv v. W8ARRAY av a * & NUM (w2n (EL 0 a) + 256 * w2n (EL 1 a)) v) -/
theorem CommandLine_read16bit (p : ffi_proj φ) (a : List word8) (av : v) :
    2 ≤ a.length →
    app p CommandLine_read16bit_v [av] (W8ARRAY av a)
      (POSTv fun v => STAR (W8ARRAY av a)
        (set_sep.cond (NUM (w2n (EL 0 a) + 256 * w2n (EL 1 a)) v))) := by
  intro h
  apply recOne
  refine bindApp (useApp (Word8ArrayProof.w8array_sub_spec p a av 0 (NUM_v 0)
    ⟨rfl,by omega⟩) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  intro x hx
  refine bindApp (useApp (Word8ArrayProof.w8array_sub_spec p a av 1 (NUM_v 1)
    ⟨rfl,by omega⟩) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  intro y hy
  refine bindApp (useApp (toNum p _ hy) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  rintro _ rfl
  refine bindApp (useApp (mulNum p _ (w2n (EL 1 a))) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  rintro _ rfl
  refine bindApp (useApp (toNum p _ hx) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  rintro _ rfl
  simp only [Aux.M5PartB.starComm (W8ARRAY av a)]
  exact useApp (sumNum p _ (w2n (EL 0 a)) (256 * w2n (EL 1 a))) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)

/- HOL4: NUM n nv /\ 2 <= LENGTH a ==>
   app (p:'ffi ffi_proj) CommandLine_write16bit_v [av;nv]
     (W8ARRAY av a)
     (POSTv v. W8ARRAY av (n2w n::n2w (n DIV 256)::TL (TL a))) -/
theorem CommandLine_write16bit (p : ffi_proj φ) (n : Nat) (nv av : v) (a : List word8) :
    NUM n nv ∧ 2 ≤ a.length →
    app p CommandLine_write16bit_v [av, nv] (W8ARRAY av a)
      (POSTv fun _ => W8ARRAY av (n2w n :: n2w (n / 256) :: TL (TL a))) := by
  rintro ⟨rfl,h⟩
  apply recMore
  apply closeCF
  refine bindApp (useApp (fromNum p _ n) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  intro x hx
  refine bindApp (useApp (Word8ArrayProof.w8array_update_spec p a av 0 (NUM_v 0) _ x
    ⟨rfl,by omega,hx⟩) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  intro u _
  refine bindApp (useApp (divNum p _ n) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  rintro _ rfl
  refine bindApp (useApp (fromNum p _ (n / 256)) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  intro y hy
  refine useApp (app_weaken p _ _ _ _ _ (Word8ArrayProof.w8array_update_spec p
    (LUPDATE (n2w n) 0 a) av 1 (NUM_v 1) _ y ⟨rfl,?_,hy⟩) ?_) rfl rfl
    (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)
  · match a with
    | [] => simp at h
    | _::as => simpa [LUPDATE] using h
  · intro r i hi
    cases r <;> try exact hi
    have hh := ((HCOND_EXTRACT _ _ emp i).1.mp hi).2
    match a with
    | [] | [_] => simp at h
    | _::_::_ => exact hh

/- HOL4: SUC (SUC (MAX 2 n - 2)) = (MAX 2 n) -/
theorem SUC_SUC_MAX2 (n : Nat) : (max 2 n - 2) + 1 + 1 = max 2 n := by
  omega

/- HOL4: k < 65536 ==> k MOD 256 + 256 * ((k DIV 256) MOD 256) = k -/
theorem two_byte_sum (k : Nat) : k < 65536 → k % 256 + 256 * ((k / 256) % 256) = k := by
  omega

/- HOL4: !xs n. n < LENGTH xs ==> ?ys y ts. xs = ys ++ y::ts /\ LENGTH ys = n -/
theorem LESS_LENGTH_EXISTS :
    ∀ (xs : List α) n, n < xs.length → ∃ ys y ts, xs = ys ++ y :: ts ∧ ys.length = n := by
  intro xs n h
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨[],x,xs,rfl,rfl⟩
    | succ n =>
      obtain ⟨ys,y,ts,e,k⟩ := ih n (by simpa using h)
      exact ⟨x::ys,y,ts,by simp [e,k]⟩

/- HOL4: (DROP (SUC (LENGTH ys)) (MAP f ys ⧺ y::ts)) = ts -/
theorem DROP_SUC_LENGTH_MAP (ys : List α) (f : α → β) (y : β) (ts : List β) :
    DROP (ys.length + 1) (ys.map f ++ y :: ts) = ts := by
  induction ys <;> simp [DROP, *]

/- HOL4: !n nv av cv a.
     LIST_TYPE STRING_TYPE (DROP n cl) cv /\
     NUM n nv /\ n <= LENGTH cl /\ LENGTH a = 2 ==>
     app (p:'ffi ffi_proj) CommandLine_cloop_v [av; nv; cv]
      (COMMANDLINE cl * W8ARRAY av a)
      (POSTv v. & LIST_TYPE STRING_TYPE cl v * COMMANDLINE cl) -/
theorem CommandLine_cloop_spec (p : ffi_proj φ) (cl : List mlstring) :
    ∀ n nv av cv (a : List word8),
      LIST_TYPE STRING_TYPE (DROP n cl) cv ∧ NUM n nv ∧ n ≤ cl.length ∧ a.length = 2 →
      app p CommandLine_cloop_v [av, nv, cv] (STAR (COMMANDLINE cl) (W8ARRAY av a))
        (POSTv fun v => STAR (set_sep.cond (LIST_TYPE STRING_TYPE cl v)) (COMMANDLINE cl)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro _ av cv a ⟨hc,rfl,hn,ha⟩
    apply recMore
    apply closeMore
    apply closeCF
    refine bindApp (useApp (eqZero p _ n) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
    rintro _ rfl
    refine ifZero (n := n) rfl ?_ ?_
    · rintro rfl
      apply dropRight
      exact retVar (x := cv) (by simpa [DROP] using hc) rfl
    intro nz
    cases n with
    | zero => contradiction
    | succ m =>
      have hm : m < cl.length := hn
      conv => arg 4; lhs; rw [COMMANDLINE_wfcl]
      rw [Aux.M5PartB.starAssoc,Aux.M5PartB.starComm (set_sep.cond _),← Aux.M5PartB.starAssoc]
      apply cfHeaps.local_intro_prop _ _ _ _ (cf.cf_local _ _ _)
      intro hw
      have hb := hw.2.1
      let s := EL m cl
      let l := strlen s
      have hl : l < 65536 := (hw.1 s (dropEL cl m hm).2).1
      have hw1 := CommandLine_write16bit p m (NUM_v m) av a ⟨rfl,by omega⟩
      have htl : TL (TL a) = [] := by
        match a with
        | [] | [_] => simp at ha
        | _::_::t => simp [TL] at ha ⊢; exact ha
      rw [htl] at hw1
      refine bindApp (useApp (minusOne p _ m) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      rintro _ rfl
      refine bindCall (useApp (keepApp (COMMANDLINE cl) hw1) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      intro _
      refine bindCall (callFFI hw (by simp [cl_ffi_part]) (lengthFFI cl m hb hm) rfl) ?_
      intro _
      let ws : List word8 := [n2w l,n2w (l/256)]
      have hr := CommandLine_read16bit p ws av (by simp [ws])
      have e : w2n (EL 0 ws) + 256 * w2n (EL 1 ws) = l := by
        simp only [ws,EL,HD,TL,w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 8 (by decide)]
        exact two_byte_sum _ hl
      simp only [e,Aux.M5PartB.starComm (W8ARRAY av _)] at hr
      refine bindApp (useApp (keepPure (COMMANDLINE cl) hr) rfl rfl (by simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      rintro _ rfl
      refine bindApp (useApp (fromNum p _ 0) rfl rfl (by rfl)) ?_
      intro z hz
      refine bindApp (useApp (maxTwo p _ l) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      rintro _ rfl
      refine bindCall (useApp (alloc p _ (max 2 l) hz) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      intro tmp
      let buf : List word8 := REPLICATE (max 2 l) (n2w 0)
      have llen (n : Nat) : (REPLICATE n (n2w 0 : word8)).length = n := by
        induction n <;> simp [REPLICATE, *]
      have len : buf.length = max 2 l := llen _
      have hw2 := CommandLine_write16bit p m (NUM_v m) tmp buf ⟨rfl,by omega⟩
      refine bindCall (useApp (swapApp (W8ARRAY av ws) hw2) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      intro _
      let ts := TL (TL buf)
      have ht : l ≤ ts.length + 2 := by
        have tailLen (a : List word8) : (TL a).length = a.length - 1 := by cases a <;> rfl
        simp only [ts,tailLen]
        omega
      refine bindCall (carryCF (W8ARRAY av ws) (callFFI hw (by simp [cl_ffi_part])
        (argFFI cl m hb hm ts ht) rfl)) ?_
      intro _
      rw [Aux.M5PartB.starAssoc, Aux.M5PartB.starComm (W8ARRAY tmp _),← Aux.M5PartB.starAssoc]
      refine bindApp (useApp (keepPure _ (strArg p s (n2w m::n2w (m/256)::ts) tmp)) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
      intro arg harg
      refine letCons (x := arg) (y := cv) rfl rfl rfl ?_
      apply dropRight
      have hlst : LIST_TYPE STRING_TYPE (DROP m cl) (Conv (some (TypeStamp (mlit "::") 1 1)) [arg,cv]) := by
        rw [(dropEL cl m hm).1]
        exact ⟨arg,cv,rfl,harg,hc⟩
      exact useApp (ih m (by omega) (NUM_v m) av _ ws ⟨hlst,rfl,by omega,rfl⟩) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)

/- HOL4: UNIT_TYPE u uv ==>
   app (p:'ffi ffi_proj) CommandLine_cline_v [uv]
    (COMMANDLINE cl)
    (POSTv v. & LIST_TYPE STRING_TYPE cl v * COMMANDLINE cl) -/
theorem CommandLine_cline_spec (p : ffi_proj φ) (cl : List mlstring) (u : Unit) (uv : v) :
    UNIT_TYPE u uv →
    app p CommandLine_cline_v [uv] (COMMANDLINE cl)
      (POSTv fun v => STAR (set_sep.cond (LIST_TYPE STRING_TYPE cl v)) (COMMANDLINE cl)) := by
  rintro rfl
  apply callUnit
  · simp [CommandLine_cline_v,do_opapp,find_recfun,ALL_DISTINCT,MAP]
    exact ⟨rfl,rfl,rfl⟩
  · rfl
  conv => arg 4; rw [COMMANDLINE_wfcl]
  apply cfHeaps.local_intro_prop _ _ _ _ (cf.cf_local _ _ _)
  intro hw
  refine bindApp (useApp (fromNum p _ 0) rfl rfl (by rfl)) ?_
  intro x hx
  refine bindCall (useApp (alloc p _ 2 hx) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  intro av
  refine bindCall (callFFI hw (by simp [cl_ffi_part]) (countFFI cl hw.2.1) rfl) ?_
  intro u
  have hr := CommandLine_read16bit p [n2w cl.length,n2w (cl.length / 256)] av (by simp)
  have e : w2n (n2w cl.length : word8) + 256 * w2n (n2w (cl.length / 256) : word8) = cl.length := by
    simp only [w2n,n2w,BitVec.toNat_ofNat,Aux.dimindex_fin 8 (by decide)]
    exact two_byte_sum _ hw.2.1
  simp only [EL,HD,TL,e,Aux.M5PartB.starComm (W8ARRAY av _)] at hr
  refine bindApp (useApp (keepPure (COMMANDLINE cl) hr) rfl rfl (by simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)) ?_
  rintro _ rfl
  refine letNil rfl ?_
  exact useApp (CommandLine_cloop_spec p cl cl.length (NUM_v cl.length) av
    (Conv (some (TypeStamp (mlit "[]") 1 0)) []) [n2w cl.length,n2w (cl.length / 256)]
    ⟨by simp [DROP,LIST_TYPE],rfl,Nat.le_refl _,rfl⟩) rfl rfl (by simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl)

/- HOL4: UNIT_TYPE u uv ==>
    app (p:'ffi ffi_proj) CommandLine_name_v [uv]
    (COMMANDLINE cl)
    (POSTv namev. & STRING_TYPE (HD cl) namev * COMMANDLINE cl) -/
theorem CommandLine_name_spec (p : ffi_proj φ) (cl : List mlstring) (u : Unit) (uv : v) :
    UNIT_TYPE u uv →
    app p CommandLine_name_v [uv] (COMMANDLINE cl)
      (POSTv fun v => STAR (set_sep.cond (STRING_TYPE (HD cl) v)) (COMMANDLINE cl)) := by
  intro h
  apply recOne
  refine bindApp (useApp (CommandLine_cline_spec p cl u uv h) rfl rfl ?_) ?_
  · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl
  intro l hl
  conv => arg 4; rw [COMMANDLINE_wfcl]
  apply cfHeaps.local_intro_prop _ _ _ _ (cf.cf_local _ _ _)
  intro hw
  cases cl with
  | nil => exact (hw.2.2 rfl).elim
  | cons a b =>
    obtain ⟨y,z,rfl,ha,hb⟩ := hl
    refine useApp (fv := ListProg.hd_v) (xs := [Conv (some (TypeStamp (mlit "::") 1 1)) [y,z]])
      ?_ rfl rfl ?_
    · refine appCons (y := y) (z := z) rfl rfl rfl rfl (by intro eq; cases eq) ?_
      exact retVar ha rfl
    · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl

/- HOL4: Eval env exp (UNIT_TYPE u) /\
    (nsLookup env.v (Long «CommandLine» (Short «name»)) =
      SOME CommandLine_name_v) ==>
    EvalM F env st (App Opapp [Var (Long «CommandLine» (Short «name»)); exp])
      (MONAD STRING_TYPE exc_ty (name u))
      (COMMANDLINE,p:'ffi ffi_proj) -/
theorem EvalM_name (env : sem_env v) (exp : ast.exp) (u : Unit) (st : List mlstring)
    (exc_ty : α → v → Prop) (p : ffi_proj φ) :
    Eval env exp (UNIT_TYPE u) ∧
    nsLookup env.v (Long (mlit "CommandLine") (Short (mlit "name"))) = some CommandLine_name_v →
    EvalM False env st (App Opapp [Var (Long (mlit "CommandLine") (Short (mlit "name"))), exp])
      (MONAD STRING_TYPE exc_ty (name u)) (COMMANDLINE, p) := by
  cases u
  apply cfMonad.EvalM_from_app_unit (name ()) p CommandLine_name_v COMMANDLINE _ st env exp _ (Conv none []) exc_ty
  refine ⟨fun s => ⟨_,_,rfl⟩,?_⟩
  intro xv s ret t h e
  cases e
  exact CommandLine_name_spec p s () xv h

/- HOL4: UNIT_TYPE u uv ==>
    app (p:'ffi ffi_proj) CommandLine_arguments_v [uv]
    (COMMANDLINE cl)
    (POSTv argv. & LIST_TYPE STRING_TYPE
       (TL cl) argv * COMMANDLINE cl) -/
theorem CommandLine_arguments_spec (p : ffi_proj φ) (cl : List mlstring) (u : Unit) (uv : v) :
    UNIT_TYPE u uv →
    app p CommandLine_arguments_v [uv] (COMMANDLINE cl)
      (POSTv fun v => STAR (set_sep.cond (LIST_TYPE STRING_TYPE (TL cl) v)) (COMMANDLINE cl)) := by
  intro h
  apply recOne
  refine bindApp (useApp (CommandLine_cline_spec p cl u uv h) rfl rfl ?_) ?_
  · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl
  intro l hl
  conv => arg 4; rw [COMMANDLINE_wfcl]
  apply cfHeaps.local_intro_prop _ _ _ _ (cf.cf_local _ _ _)
  intro hw
  cases cl with
  | nil => exact (hw.2.2 rfl).elim
  | cons a b =>
    obtain ⟨y,z,rfl,ha,hb⟩ := hl
    refine useApp (fv := ListProg.tl_v) (xs := [Conv (some (TypeStamp (mlit "::") 1 1)) [y,z]])
      ?_ rfl rfl ?_
    · refine appCons (y := y) (z := z) rfl rfl rfl rfl (by intro eq; cases eq) ?_
      exact retVar hb rfl
    · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup_eq]; rfl

/- HOL4: Eval env exp (UNIT_TYPE u) /\
    (nsLookup env.v (Long «CommandLine» (Short «arguments»)) =
       SOME CommandLine_arguments_v) ==>
    EvalM F env st (App Opapp [Var (Long «CommandLine» (Short «arguments»)); exp])
      (MONAD (LIST_TYPE STRING_TYPE) exc_ty (arguments u))
      (COMMANDLINE,p:'ffi ffi_proj) -/
theorem EvalM_arguments (env : sem_env v) (exp : ast.exp) (u : Unit) (st : List mlstring)
    (exc_ty : α → v → Prop) (p : ffi_proj φ) :
    Eval env exp (UNIT_TYPE u) ∧
    nsLookup env.v (Long (mlit "CommandLine") (Short (mlit "arguments"))) = some CommandLine_arguments_v →
    EvalM False env st (App Opapp [Var (Long (mlit "CommandLine") (Short (mlit "arguments"))), exp])
      (MONAD (LIST_TYPE STRING_TYPE) exc_ty (arguments u)) (COMMANDLINE, p) := by
  cases u
  apply cfMonad.EvalM_from_app_unit (arguments ()) p CommandLine_arguments_v COMMANDLINE _ st env exp _ (Conv none []) exc_ty
  refine ⟨fun s => ⟨_,_,rfl⟩,?_⟩
  intro xv s ret t h e
  cases e
  exact CommandLine_arguments_spec p s () xv h

/- HOL4: !s cl1 cl2 H1 H2. VALID_HEAP s ==>
     (COMMANDLINE cl1 * H1) s /\ (COMMANDLINE cl2 * H2) s ==> cl2 = cl1 -/
theorem UNIQUE_COMMANDLINE :
    ∀ s cl1 cl2 H1 H2, VALID_HEAP s →
      STAR (COMMANDLINE cl1) H1 s ∧ STAR (COMMANDLINE cl2) H2 s → cl2 = cl1 := by
  rintro s a b H K hs ⟨⟨i,j,e,g,t⟩,⟨k,l,f,h,u⟩⟩
  have ha := ((HCOND_EXTRACT _ _ H i).2.1.mp g).1
  have hb := ((HCOND_EXTRACT _ _ K k).2.1.mp h).1
  let ns := cl_ffi_part.2.2.map Prod.fst
  apply (clFFI.encode_11 _ _).mp
  exact (FRAME_UNIQUE_IO s hs (encode a) (mk_ffi_next cl_ffi_part) ns (encode b)
    (mk_ffi_next cl_ffi_part) ns H K ⟨⟨i,j,e,ha,t⟩,⟨k,l,f,hb,u⟩⟩
    ⟨mlit "get_arg",by simp [ns,cl_ffi_part,MEM]⟩).1

/- HOL4: !cl1 cl2. HPROP_INJ (COMMANDLINE cl1) (COMMANDLINE cl2) (cl2 = cl1) -/
theorem COMMANDLINE_HPROP_INJ :
    ∀ cl1 cl2, HPROP_INJ (COMMANDLINE cl1) (COMMANDLINE cl2) (cl2 = cl1) := by
  intro a b s hs g t h
  rw [(HCOND_EXTRACT _ _ g s).1]
  constructor
  · intro k
    have e := UNIQUE_COMMANDLINE s a b g t hs ⟨h,k⟩
    subst b
    exact ⟨rfl,k⟩
  · rintro ⟨rfl,k⟩
    exact k

end CommandLineProof
