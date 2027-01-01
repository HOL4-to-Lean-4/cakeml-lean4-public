import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.EvaluateInitDefs
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.MlProg
import CakeML.Compiler.Repl.EvaluateSkip
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace evaluate_init
set_option autoImplicit false
open HOL
open ast (Aalloc AallocEmpty AallocFixed Alength Arith Asub Asub_unsafe Aupdate Aupdate_unsafe Aw8ScanEq Aw8ScanNeq Aw8alloc Aw8length Aw8sub Aw8subBit Aw8subBit_unsafe Aw8sub_unsafe Aw8update Aw8updateBit Aw8updateBit_unsafe Aw8update_unsafe ConfigGC CopyArrArr CopyArrVec CopyAw8Aw8 CopyAw8Str CopyStrAw8 CopyStrStr CopyVecArr CopyVecVec Env_id Equality Eval Explode FFI FromTo Implode IntLit ListAppend Opapp Opassign Opderef Opref PolyCompare StrLit StrScanEq StrScanNeq Strcat Strlen Strsub Strsub_unsafe Test ThunkOp UnsafeIndexArith UnsafeIndexTest VfromList Vlength Vsub Vsub_unsafe Word8 XorAw8Str_unsafe arith dec exp lop op pat prim_type test thunk_mode)
open evaluate (dec_clock do_eval_res evaluate evaluate_decs evaluate_match)
open evaluate_skip (env_rel state_rel)
open ffi (ExtCall call_FFI ffi_result ffi_state ffiname final_event)
open ml_prog (init_env init_state)
open mlstring (explode implode mlstring scan_eq scan_neq strlen)
open semanticPrimitives (Boolv Closure Cmp_val Conv Env Eq_val IsThunk Litv Loc Match Rabort Recclosure Refv Rerr Rffi_error Rraise Rtype_error Rval Val Varray Vectorv W8array abort bind_exn_v build_rec_env chars_to_ws check_type chr_exn_v cmp_result copy_array declare_env dest_thunk dest_thunk_ret div_exn_v do_app do_arith do_compare do_conversion do_eq do_log do_opapp do_test do_unsafe_index_arith do_unsafe_index_test eq_result error_result exp_or_val extend_dec_env find_recfun list_to_v match_result nat_to_v pmatch result sem_env source_eval_state stamp state store_alloc store_assign store_lookup store_v sub_exn_v v v_to_char_list v_to_list vs_to_string ws_to_chars xor_bytes)

/- HOL4: FINITE d1 ∧ FINITE d2 ⇒ (FUN_FMAP f d1 ⊑ FUN_FMAP f d2 ⇔ d1 ⊆ d2) -/
theorem FUN_FMAP_SUBMAP_SUBSET {α β : Type} [Nonempty α] [Nonempty β] (d1 : α → Prop) (d2 : α → Prop) (f : α → β) :
    FINITE d1 ∧ FINITE d2 → SUBMAP (FUN_FMAP f d1) (FUN_FMAP f d2) = SUBSET d1 d2 := by
  replayed

/- HOL4: xs ≠ [] ⇔ ∃y ys. xs = y::ys -/
theorem NOT_NIL_CONS {α : Type} [Nonempty α] (xs : List α) : (¬xs = []) = ∃ y ys, xs = y :: ys := by
  replayed

/- HOL4: (ref_ok s (Refv v) ⇔ v_ok s v) ∧ (ref_ok s (Varray vs) ⇔ EVERY (v_ok s) vs) ∧ (ref_ok s (W8array a) ⇔ T) ∧
  (ref_ok s (Thunk _0 v) ⇔ v_ok s v) -/
theorem ref_ok_thm {α : Type} [Nonempty α] (s : state α) (v : semanticPrimitives.v) (vs : List semanticPrimitives.v) (a : List (word (Fin 8))) (_0 : thunk_mode) :
    ref_ok s (Refv v) = v_ok s v ∧
      ref_ok s (Varray vs) = EVERY (v_ok s) vs ∧
        ref_ok s (W8array a) = True ∧ ref_ok s (semanticPrimitives.Thunk _0 v) = v_ok s v := by
  replayed

/- HOL4: evaluate s env xs = (t,res) ∧ v_ok s v ⇒ v_ok t v -/
theorem evaluate_v_ok_mono {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (xs : List exp) (t : state α) (res : result (List v) v) (v : semanticPrimitives.v) :
    evaluate s env xs = (t, res) ∧ v_ok s v → v_ok t v := by
  replayed

/- HOL4: evaluate s env xs = (t,res) ∧ env_ok s env ⇒ env_ok t env -/
theorem evaluate_env_ok_mono {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (xs : List exp) (t : state α) (res : result (List v) v) :
    evaluate s env xs = (t, res) ∧ env_ok s env → env_ok t env := by
  replayed

/- HOL4: (∀opt vs. v_ok s (Conv opt vs) ⇔ EVERY (v_ok s) vs ∧ ∀st. opt = SOME st ⇒ stamp_ok s st) ∧
  (∀env n x. v_ok s (Closure env n x) ⇔ env_ok s env) ∧ (∀env f n. v_ok s (Recclosure env f n) ⇔ env_ok s env) ∧
  (∀vs. v_ok s (Vectorv vs) ⇔ EVERY (v_ok s) vs) ∧ (∀lit. v_ok s (Litv lit)) ∧
  (∀loc b. v_ok s (Loc b loc) ⇔ loc < LENGTH s.refs) ∧ ∀env ns. v_ok s (Env env ns) ⇔ env_ok s env -/
theorem v_ok_thm {α : Type} [Nonempty α] (s : state α) :
    (∀ (opt : Option stamp) (vs : List v),
        v_ok s (Conv opt vs) = (EVERY (v_ok s) vs ∧ ∀ (st : stamp), opt = some st → stamp_ok s st)) ∧
      (∀ (env : sem_env v) (n : mlstring) (x : exp), v_ok s (Closure env n x) = env_ok s env) ∧
        (∀ (env : sem_env v) (f : List (mlstring × mlstring × exp)) (n : mlstring),
            v_ok s (Recclosure env f n) = env_ok s env) ∧
          (∀ (vs : List v), v_ok s (Vectorv vs) = EVERY (v_ok s) vs) ∧
            (∀ (lit : ast.lit), v_ok s (Litv lit)) ∧
              (∀ (loc : Nat) (b : Prop), v_ok s (Loc b loc) = (loc < LENGTH (state.refs s))) ∧
                ∀ (env : sem_env v) (ns : Nat × Nat), v_ok s (Env env ns) = env_ok s env := by
  replayed

/- HOL4: env_ok s env ∧ state_ok s ∧ env_ok s env1 ⇒ env_ok s (env1 +++ env) -/
theorem env_ok_extend_dec_env {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (env1 : sem_env v) :
    env_ok s env ∧ state_ok s ∧ env_ok s env1 → env_ok s (extend_dec_env env1 env) := by
  replayed

/- HOL4: (∀v0 v1 v2 t res.
     evaluate v0 v1 v2 = (t,res) ∧ state_ok v0 ∧ env_ok v0 v1 ∧ res ≠ Rerr (Rabort Rtype_error) ⇒
     state_ok t ∧ env_ok t v1 ∧ (∀vs. res = Rval vs ⇒ EVERY (v_ok t) vs) ∧ ∀v. res = Rerr (Rraise v) ⇒ v_ok t v) ∧
  (∀v0 v1 v2 v3 v4 t res.
     evaluate_match v0 v1 v2 v3 v4 = (t,res) ∧ state_ok v0 ∧ env_ok v0 v1 ∧ v_ok v0 v2 ∧ v_ok v0 v4 ∧
     res ≠ Rerr (Rabort Rtype_error) ⇒
     state_ok t ∧ env_ok t v1 ∧ (∀vs. res = Rval vs ⇒ EVERY (v_ok t) vs) ∧ ∀v. res = Rerr (Rraise v) ⇒ v_ok t v) ∧
  ∀v0 v1 v2 t res.
    evaluate_decs v0 v1 v2 = (t,res) ∧ state_ok v0 ∧ env_ok v0 v1 ∧ res ≠ Rerr (Rabort Rtype_error) ⇒
    state_ok t ∧ env_ok t v1 ∧ (∀env. res = Rval env ⇒ env_ok t env) ∧ ∀v. res = Rerr (Rraise v) ⇒ v_ok t v -/
theorem evaluate_ok {ffi : Type} [Nonempty ffi] :
    (∀ (v0 : state ffi) (v1 : sem_env v) (v2 : List exp) (t : state ffi) (res : result (List v) v),
        evaluate v0 v1 v2 = (t, res) ∧ state_ok v0 ∧ env_ok v0 v1 ∧ ¬res = Rerr (Rabort Rtype_error) →
          state_ok t ∧
            env_ok t v1 ∧
              (∀ (vs : List v), res = Rval vs → EVERY (v_ok t) vs) ∧ ∀ (v : v), res = Rerr (Rraise v) → v_ok t v) ∧
      (∀ (v0 : state ffi) (v1 : sem_env v) (v2 : v) (v3 : List (pat × exp)) (v4 : v) (t : state ffi)
          (res : result (List v) v),
          evaluate_match v0 v1 v2 v3 v4 = (t, res) ∧
              state_ok v0 ∧ env_ok v0 v1 ∧ v_ok v0 v2 ∧ v_ok v0 v4 ∧ ¬res = Rerr (Rabort Rtype_error) →
            state_ok t ∧
              env_ok t v1 ∧
                (∀ (vs : List v), res = Rval vs → EVERY (v_ok t) vs) ∧ ∀ (v : v), res = Rerr (Rraise v) → v_ok t v) ∧
        ∀ (v0 : state ffi) (v1 : sem_env v) (v2 : List dec) (t : state ffi) (res : result (sem_env v) v),
          evaluate_decs v0 v1 v2 = (t, res) ∧ state_ok v0 ∧ env_ok v0 v1 ∧ ¬res = Rerr (Rabort Rtype_error) →
            state_ok t ∧
              env_ok t v1 ∧
                (∀ (env : sem_env v), res = Rval env → env_ok t env) ∧ ∀ (v : v), res = Rerr (Rraise v) → v_ok t v := by
  replayed

/- HOL4: state_ok s ⇒ s.eval_state = NONE -/
theorem state_ok_eval_state {α : Type} [Nonempty α] (s : state α) : state_ok s → state.eval_state s = none := by
  replayed

/- HOL4: s.eval_state = NONE ⇒ do_eval_res vs s = (s,Rerr (Rabort Rtype_error)) -/
theorem do_eval_state_none {α : Type} [Nonempty α] (s : state α) (vs : List v) :
    state.eval_state s = none → do_eval_res vs s = (s, Rerr (Rabort Rtype_error)) := by
  replayed

/- HOL4: ∀v vs. v_ok s v ∧ state_ok s ∧ v_to_list v = SOME vs ⇒ EVERY (v_ok s) vs -/
theorem v_ok_v_to_list {α : Type} [Nonempty α] (s : state α) (v : semanticPrimitives.v) (vs : List semanticPrimitives.v) :
    v_ok s v ∧ state_ok s ∧ v_to_list v = some vs → EVERY (v_ok s) vs := by
  replayed

/- HOL4: ∀v vs. EVERY (v_ok s) vs ∧ state_ok s ⇒ v_ok s (list_to_v vs) -/
theorem v_ok_list_to_v {α β : Type} [Nonempty α] [Nonempty β] (s : state β) (v : α) (vs : List semanticPrimitives.v) :
    EVERY (v_ok s) vs ∧ state_ok s → v_ok s (list_to_v vs) := by
  replayed

/- HOL4: do_app (s,t) op vs = SOME (st',v) ⇔
  (∃a ty v'.
     op = Arith a ty ∧ EVERY (check_type ty) vs ∧ do_arith a ty vs = SOME v' ∧
     (case v' of INL exn => SOME ((s,t),Rerr (Rraise exn)) | INR res => SOME ((s,t),Rval res)) = SOME (st',v)) ∨
  (∃a'' v'.
     op = UnsafeIndexArith a'' ∧ do_unsafe_index_arith s a'' vs = SOME v' ∧
     (case v' of INL exn => SOME ((s,t),Rerr (Rraise exn)) | INR res => SOME ((s,t),Rval res)) = SOME (st',v)) ∨
  (∃test result. op = UnsafeIndexTest test ∧ do_unsafe_index_test s test vs = SOME result ∧ (s,t) = st' ∧ Rval (Boolv result) = v) ∨
  (∃ty1 ty2 v'¹⁰' l.
     op = FromTo ty1 ty2 ∧ vs = v'¹⁰'::l ∧
     (¬check_type ty1 v'¹⁰' ∨
      ∃v'.
        l = [] ∧ do_conversion v'¹⁰' ty1 ty2 = SOME v' ∧
        (case v' of INL exn => SOME ((s,t),Rerr (Rraise exn)) | INR res => SOME ((s,t),Rval res)) = SOME (st',v)) ∧ check_type ty1 v'¹⁰') ∨
  (∃v1 v2 b. op = Equality ∧ vs = [v1; v2] ∧ do_eq v1 v2 = Eq_val b ∧ (s,t) = st' ∧ Rval (Boolv b) = v) ∨
  (∃v1' v2' n. op = PolyCompare ∧ vs = [v1'; v2'] ∧ do_compare v1' v2' = Cmp_val n ∧ (s,t) = st' ∧ Rval (Litv (IntLit n)) = v) ∨
  (∃test' test_ty v1'' v2'' b. op = Test test' test_ty ∧ vs = [v1''; v2''] ∧ do_test test' test_ty v1'' v2'' = Eq_val b ∧ (s,t) = st' ∧ Rval (Boolv b) = v) ∨
  (∃b lnum v' s'. op = Opassign ∧ vs = [Loc b lnum; v'] ∧ store_assign lnum (Refv v') s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v' s' n. op = Opref ∧ vs = [v'] ∧ store_alloc (Refv v') s = (s',n) ∧ (s',t) = st' ∧ Rval (Loc T n) = v) ∨
  (∃b' n v'. op = Opderef ∧ vs = [Loc b' n] ∧ store_lookup n s = SOME (Refv v') ∧ (s,t) = st' ∧ Rval v' = v) ∨
  (∃v190 w n'.
     op = Aw8alloc ∧ vs = Litv (IntLit n')::Litv (Word8 w)::v190 ∧ (¬(n' < 0) ∨ v190 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (n' < 0 ∨ ∃s' lnum. v190 = [] ∧ store_alloc (W8array (REPLICATE (Num (ABS n')) w)) s = (s',lnum) ∧ (s',t) = st' ∧ Rval (Loc T lnum) = v)) ∨
  (∃v302 lnum' v310 i.
     op = Aw8sub ∧ vs = Loc v302 lnum'::Litv (IntLit i)::v310 ∧
     (¬(i < 0) ∨ ∃ws. v310 = [] ∧ store_lookup lnum' s = SOME (W8array ws) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i < 0 ∨
      ∃ws.
        v310 = [] ∧ store_lookup lnum' s = SOME (W8array ws) ∧ (¬(Num (ABS i) ≥ LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i) ≥ LENGTH ws ∨ (s,t) = st' ∧ Rval (Litv (Word8 ws❲Num (ABS i)❳)) = v))) ∨
  (∃v382 n'' ws. op = Aw8length ∧ vs = [Loc v382 n''] ∧ store_lookup n'' s = SOME (W8array ws) ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&LENGTH ws))) = v) ∨
  (∃v430 lnum'³' w' end start ws.
     op = Aw8ScanEq ∧ vs = [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w'); Loc v430 lnum'³'] ∧ store_lookup lnum'³' s = SOME (W8array ws) ∧
     ((¬(0 ≤ start) ∨ ¬(start ≤ &LENGTH ws) ∨ ¬(0 ≤ end) ∨ ¬(end ≤ &LENGTH ws)) ∨
      (¬(Num end ≤ Num start) ∨ (s,t) = st' ∧ Rval (Litv (IntLit (&Num end))) = v) ∧
      (Num end ≤ Num start ∨ (s,t) = st' ∧ Rval (Litv (IntLit (&(Num start + LENGTH (FST (SPLITP (λx. x = w') (DROP (Num start) (TAKE (Num end) ws)))))))) = v)) ∧
     (0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v598 lnum'⁴' w'' end' start' ws.
     op = Aw8ScanNeq ∧ vs = [Litv (IntLit start'); Litv (IntLit end'); Litv (Word8 w''); Loc v598 lnum'⁴'] ∧ store_lookup lnum'⁴' s = SOME (W8array ws) ∧
     ((¬(0 ≤ start') ∨ ¬(start' ≤ &LENGTH ws) ∨ ¬(0 ≤ end') ∨ ¬(end' ≤ &LENGTH ws)) ∨
      (¬(Num end' ≤ Num start') ∨ (s,t) = st' ∧ Rval (Litv (IntLit (&Num end'))) = v) ∧
      (Num end' ≤ Num start' ∨
       (s,t) = st' ∧ Rval (Litv (IntLit (&(Num start' + LENGTH (FST (SPLITP (λx. x ≠ w'') (DROP (Num start') (TAKE (Num end') ws)))))))) = v)) ∧
     (0 ≤ start' ∧ start' ≤ &LENGTH ws ∧ 0 ≤ end' ∧ end' ≤ &LENGTH ws ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v754 lnum'⁵' v766 w'³' i''.
     op = Aw8update ∧ vs = Loc v754 lnum'⁵'::Litv (IntLit i'')::Litv (Word8 w'³')::v766 ∧
     (¬(i'' < 0) ∨ ∃ws. v766 = [] ∧ store_lookup lnum'⁵' s = SOME (W8array ws) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'' < 0 ∨
      ∃ws.
        v766 = [] ∧ store_lookup lnum'⁵' s = SOME (W8array ws) ∧ (¬(Num (ABS i'') ≥ LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'') ≥ LENGTH ws ∨ ∃s'. store_assign lnum'⁵' (W8array ws❲Num (ABS i'') ↦ w'³'❳) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])))) ∨
  (∃v878 lnum'⁷' i'⁴' ws.
     op = Aw8subBit ∧ vs = [Loc v878 lnum'⁷'; Litv (IntLit i'⁴')] ∧ store_lookup lnum'⁷' s = SOME (W8array ws) ∧
     ((¬(0 ≤ i'⁴') ∨ ¬(i'⁴' < &(8 * LENGTH ws))) ∨ (s,t) = st' ∧ Rval (Boolv (ws❲Num i'⁴' DIV 8❳ ' (Num i'⁴' MOD 8))) = v) ∧
     (0 ≤ i'⁴' ∧ i'⁴' < &(8 * LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v958 lnum'⁸' v965 v'' l.
     op = Aw8updateBit ∧ vs = Loc v958 lnum'⁸'::v965::v''::l ∧ (v'' = Boolv T ∨ v'' = Boolv F) ∧
     (v'' ≠ Boolv T ∧ v'' ≠ Boolv F ∨
      ∃i'⁵' ws.
        v965 = Litv (IntLit i'⁵') ∧ l = [] ∧ store_lookup lnum'⁸' s = SOME (W8array ws) ∧
        ((¬(0 ≤ i'⁵') ∨ ¬(i'⁵' < &(8 * LENGTH ws))) ∨
         ∃s'.
           store_assign lnum'⁸' (W8array ws❲Num i'⁵' DIV 8 ↦ (Num i'⁵' MOD 8 :+ v'' = Boolv T) ws❲Num i'⁵' DIV 8❳❳) s = SOME s' ∧ (s',t) = st' ∧
           v = Rval (Conv NONE [])) ∧ (0 ≤ i'⁵' ∧ i'⁵' < &(8 * LENGTH ws) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)))) ∨
  (∃len off str.
     op = CopyStrStr ∧ vs = [Litv (StrLit str); Litv (IntLit off); Litv (IntLit len)] ∧ (s,t) = st' ∧
     (copy_array (explode str,off) len NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃cs. copy_array (explode str,off) len NONE = SOME cs ∧ Rval (Litv (StrLit (implode cs))) = v)) ∨
  (∃v1190 dst dstoff len' off' str' ws.
     op = CopyStrAw8 ∧ vs = [Litv (StrLit str'); Litv (IntLit off'); Litv (IntLit len'); Loc v1190 dst; Litv (IntLit dstoff)] ∧
     store_lookup dst s = SOME (W8array ws) ∧
     (copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃cs s'.
        copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) = SOME cs ∧ store_assign dst (W8array (chars_to_ws cs)) s = SOME s' ∧ (s',t) = st' ∧
        v = Rval (Conv NONE []))) ∨
  (∃v1390 src len'' off'' ws.
     op = CopyAw8Str ∧ vs = [Loc v1390 src; Litv (IntLit off''); Litv (IntLit len'')] ∧ store_lookup src s = SOME (W8array ws) ∧ (s,t) = st' ∧
     (copy_array (ws,off'') len'' NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws'. copy_array (ws,off'') len'' NONE = SOME ws' ∧ Rval (Litv (StrLit (implode (ws_to_chars ws')))) = v)) ∨
  (∃v1514 src' v1554 dst' dstoff' len'³' off'³' ws ds.
     op = CopyAw8Aw8 ∧ vs = [Loc v1514 src'; Litv (IntLit off'³'); Litv (IntLit len'³'); Loc v1554 dst'; Litv (IntLit dstoff')] ∧
     store_lookup src' s = SOME (W8array ws) ∧ store_lookup dst' s = SOME (W8array ds) ∧
     (copy_array (ws,off'³') len'³' (SOME (ds,dstoff')) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws' s'.
        copy_array (ws,off'³') len'³' (SOME (ds,dstoff')) = SOME ws' ∧ store_assign dst' (W8array ws') s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃len'⁴' off'⁴' vs'.
     op = CopyVecVec ∧ vs = [Vectorv vs'; Litv (IntLit off'⁴'); Litv (IntLit len'⁴')] ∧ (s,t) = st' ∧
     (copy_array (vs',off'⁴') len'⁴' NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨ ∃cs. copy_array (vs',off'⁴') len'⁴' NONE = SOME cs ∧ Rval (Vectorv cs) = v)) ∨
  (∃v1850 dst'' dstoff'' len'⁵' off'⁵' vs' ws.
     op = CopyVecArr ∧ vs = [Vectorv vs'; Litv (IntLit off'⁵'); Litv (IntLit len'⁵'); Loc v1850 dst''; Litv (IntLit dstoff'')] ∧
     store_lookup dst'' s = SOME (Varray ws) ∧
     (copy_array (vs',off'⁵') len'⁵' (SOME (ws,dstoff'')) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃cs s'.
        copy_array (vs',off'⁵') len'⁵' (SOME (ws,dstoff'')) = SOME cs ∧ store_assign dst'' (Varray cs) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃v2038 src'' len'⁶' off'⁶' ws.
     op = CopyArrVec ∧ vs = [Loc v2038 src''; Litv (IntLit off'⁶'); Litv (IntLit len'⁶')] ∧ store_lookup src'' s = SOME (Varray ws) ∧ (s,t) = st' ∧
     (copy_array (ws,off'⁶') len'⁶' NONE = NONE ∧ v = Rerr (Rraise sub_exn_v) ∨ ∃ws'. copy_array (ws,off'⁶') len'⁶' NONE = SOME ws' ∧ Rval (Vectorv ws') = v)) ∨
  (∃v2162 src'³' v2202 dst'³' dstoff'³' len'⁷' off'⁷' ws ds.
     op = CopyArrArr ∧ vs = [Loc v2162 src'³'; Litv (IntLit off'⁷'); Litv (IntLit len'⁷'); Loc v2202 dst'³'; Litv (IntLit dstoff'³')] ∧
     store_lookup src'³' s = SOME (Varray ws) ∧ store_lookup dst'³' s = SOME (Varray ds) ∧
     (copy_array (ws,off'⁷') len'⁷' (SOME (ds,dstoff'³')) = NONE ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
      ∃ws' s'.
        copy_array (ws,off'⁷') len'⁷' (SOME (ds,dstoff'³')) = SOME ws' ∧ store_assign dst'³' (Varray ws') s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE []))) ∨
  (∃v2362 dst'⁴' str_arg bs new_bs s'.
     op = XorAw8Str_unsafe ∧ vs = [Loc v2362 dst'⁴'; Litv (StrLit str_arg)] ∧ store_lookup dst'⁴' s = SOME (W8array bs) ∧
     xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs = SOME new_bs ∧ store_assign dst'⁴' (W8array new_bs) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃v'⁴' ls. op = Implode ∧ vs = [v'⁴'] ∧ v_to_char_list v'⁴' = SOME ls ∧ (s,t) = st' ∧ Rval (Litv (StrLit (implode ls))) = v) ∨
  (∃str. op = Explode ∧ vs = [Litv (StrLit str)] ∧ (s,t) = st' ∧ Rval (list_to_v (MAP (λc. Litv (Char c)) (explode str))) = v) ∨
  (∃v2433 v2438 i'⁸'.
     op = Strsub ∧ vs = v2433::Litv (IntLit i'⁸')::v2438 ∧
     (¬(i'⁸' < 0) ∨ ∃str''. v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'⁸' < 0 ∨
      ∃str''.
        v2433 = Litv (StrLit str'') ∧ v2438 = [] ∧ (¬(Num (ABS i'⁸') ≥ strlen str'') ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'⁸') ≥ strlen str'' ∨ (s,t) = st' ∧ Rval (Litv (Char (explode str'')❲Num (ABS i'⁸')❳)) = v))) ∨
  (∃str'⁶'. op = Strlen ∧ vs = [Litv (StrLit str'⁶')] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&strlen str'⁶'))) = v) ∨
  (∃v2586 str'⁴' c end'' start''.
     op = StrScanEq ∧ vs = Litv (IntLit start'')::Litv (IntLit end'')::Litv (Char c)::Litv (StrLit str'⁴')::v2586 ∧
     ((¬(0 ≤ start'') ∨ ¬(start'' ≤ &strlen str'⁴') ∨ ¬(0 ≤ end'') ∨ ¬(end'' ≤ &strlen str'⁴')) ∨
      v2586 = [] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&scan_eq (Num start'') (Num end'') c str'⁴'))) = v) ∧
     (0 ≤ start'' ∧ start'' ≤ &strlen str'⁴' ∧ 0 ≤ end'' ∧ end'' ≤ &strlen str'⁴' ∨ v2586 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v2766 str'⁵' c' end'³' start'³'.
     op = StrScanNeq ∧ vs = Litv (IntLit start'³')::Litv (IntLit end'³')::Litv (Char c')::Litv (StrLit str'⁵')::v2766 ∧
     ((¬(0 ≤ start'³') ∨ ¬(start'³' ≤ &strlen str'⁵') ∨ ¬(0 ≤ end'³') ∨ ¬(end'³' ≤ &strlen str'⁵')) ∨
      v2766 = [] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&scan_neq (Num start'³') (Num end'³') c' str'⁵'))) = v) ∧
     (0 ≤ start'³' ∧ start'³' ≤ &strlen str'⁵' ∧ 0 ≤ end'³' ∧ end'³' ≤ &strlen str'⁵' ∨ v2766 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
  (∃v'⁵' vs' str. op = Strcat ∧ vs = [v'⁵'] ∧ v_to_list v'⁵' = SOME vs' ∧ vs_to_string vs' = SOME str ∧ (s,t) = st' ∧ Rval (Litv (StrLit str)) = v) ∨
  (∃v'⁶' vs'. op = VfromList ∧ vs = [v'⁶'] ∧ v_to_list v'⁶' = SOME vs' ∧ (s,t) = st' ∧ Rval (Vectorv vs') = v) ∨
  (∃v2949 v2954 i'¹¹'.
     op = Vsub ∧ vs = v2949::Litv (IntLit i'¹¹')::v2954 ∧
     (¬(i'¹¹' < 0) ∨ ∃vs'³'. v2949 = Vectorv vs'³' ∧ v2954 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'¹¹' < 0 ∨
      ∃vs'³'.
        v2949 = Vectorv vs'³' ∧ v2954 = [] ∧ (¬(Num (ABS i'¹¹') ≥ LENGTH vs'³') ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'¹¹') ≥ LENGTH vs'³' ∨ (s,t) = st' ∧ Rval vs'³'❲Num (ABS i'¹¹')❳ = v))) ∨
  (∃vs'⁴'. op = Vlength ∧ vs = [Vectorv vs'⁴'] ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&LENGTH vs'⁴'))) = v) ∨
  (∃v'⁷' v3070 n'³'.
     op = Aalloc ∧ vs = Litv (IntLit n'³')::v'⁷'::v3070 ∧ (¬(n'³' < 0) ∨ v3070 = [] ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (n'³' < 0 ∨ ∃s' lnum. v3070 = [] ∧ store_alloc (Varray (REPLICATE (Num (ABS n'³')) v'⁷')) s = (s',lnum) ∧ (s',t) = st' ∧ Rval (Loc T lnum) = v)) ∨
  (∃s' lnum. op = AallocEmpty ∧ vs = [Conv NONE []] ∧ store_alloc (Varray []) s = (s',lnum) ∧ (s',t) = st' ∧ Rval (Loc T lnum) = v) ∨
  (∃s' lnum. op = AallocFixed ∧ store_alloc (Varray vs) s = (s',lnum) ∧ (s',t) = st' ∧ Rval (Loc T lnum) = v) ∨
  (∃v3184 lnum'¹¹' v3192 i'¹²'.
     op = Asub ∧ vs = Loc v3184 lnum'¹¹'::Litv (IntLit i'¹²')::v3192 ∧
     (¬(i'¹²' < 0) ∨ ∃vs. v3192 = [] ∧ store_lookup lnum'¹¹' s = SOME (Varray vs) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'¹²' < 0 ∨
      ∃vs.
        v3192 = [] ∧ store_lookup lnum'¹¹' s = SOME (Varray vs) ∧ (¬(Num (ABS i'¹²') ≥ LENGTH vs) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'¹²') ≥ LENGTH vs ∨ (s,t) = st' ∧ Rval vs❲Num (ABS i'¹²')❳ = v))) ∨
  (∃v3264 n'⁴' ws. op = Alength ∧ vs = [Loc v3264 n'⁴'] ∧ store_lookup n'⁴' s = SOME (Varray ws) ∧ (s,t) = st' ∧ Rval (Litv (IntLit (&LENGTH ws))) = v) ∨
  (∃v3300 lnum'¹³' v'⁸' v3312 i'¹⁴'.
     op = Aupdate ∧ vs = Loc v3300 lnum'¹³'::Litv (IntLit i'¹⁴')::v'⁸'::v3312 ∧
     (¬(i'¹⁴' < 0) ∨ ∃vs. v3312 = [] ∧ store_lookup lnum'¹³' s = SOME (Varray vs) ∧ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
     (i'¹⁴' < 0 ∨
      ∃vs.
        v3312 = [] ∧ store_lookup lnum'¹³' s = SOME (Varray vs) ∧ (¬(Num (ABS i'¹⁴') ≥ LENGTH vs) ∨ (s,t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
        (Num (ABS i'¹⁴') ≥ LENGTH vs ∨ ∃s'. store_assign lnum'¹³' (Varray vs❲Num (ABS i'¹⁴') ↦ v'⁸'❳) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])))) ∨
  (∃v3364 i'⁹' str'³'.
     op = Strsub_unsafe ∧ vs = Litv (StrLit str'³')::Litv (IntLit i'⁹')::v3364 ∧
     ((¬(0 ≤ i'⁹') ∨ ¬(Num i'⁹' < strlen str'³')) ∨ v3364 = [] ∧ (s,t) = st' ∧ Rval (Litv (Char (explode str'³')❲Num i'⁹'❳)) = v) ∧ 0 ≤ i'⁹' ∧
     Num i'⁹' < strlen str'³') ∨
  (∃v3456 i'¹⁰' vs''.
     op = Vsub_unsafe ∧ vs = Vectorv vs''::Litv (IntLit i'¹⁰')::v3456 ∧
     ((¬(0 ≤ i'¹⁰') ∨ ¬(Num i'¹⁰' < LENGTH vs'')) ∨ v3456 = [] ∧ (s,t) = st' ∧ Rval vs''❲Num i'¹⁰'❳ = v) ∧ 0 ≤ i'¹⁰' ∧ Num i'¹⁰' < LENGTH vs'') ∨
  (∃v3556 lnum'¹²' v3564 i'¹³'.
     op = Asub_unsafe ∧ vs = Loc v3556 lnum'¹²'::Litv (IntLit i'¹³')::v3564 ∧ ¬(i'¹³' < 0) ∧
     (i'¹³' < 0 ∨
      ∃vs.
        v3564 = [] ∧ store_lookup lnum'¹²' s = SOME (Varray vs) ∧ ¬(Num (ABS i'¹³') ≥ LENGTH vs) ∧
        (Num (ABS i'¹³') ≥ LENGTH vs ∨ (s,t) = st' ∧ Rval vs❲Num (ABS i'¹³')❳ = v))) ∨
  (∃v3636 lnum'¹⁴' v'⁹' v3648 i'¹⁵'.
     op = Aupdate_unsafe ∧ vs = Loc v3636 lnum'¹⁴'::Litv (IntLit i'¹⁵')::v'⁹'::v3648 ∧ ¬(i'¹⁵' < 0) ∧
     (i'¹⁵' < 0 ∨
      ∃vs.
        v3648 = [] ∧ store_lookup lnum'¹⁴' s = SOME (Varray vs) ∧ ¬(Num (ABS i'¹⁵') ≥ LENGTH vs) ∧
        (Num (ABS i'¹⁵') ≥ LENGTH vs ∨ ∃s'. store_assign lnum'¹⁴' (Varray vs❲Num (ABS i'¹⁵') ↦ v'⁹'❳) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])))) ∨
  (∃v3720 lnum'' v3728 i'.
     op = Aw8sub_unsafe ∧ vs = Loc v3720 lnum''::Litv (IntLit i')::v3728 ∧ ¬(i' < 0) ∧
     (i' < 0 ∨
      ∃ws.
        v3728 = [] ∧ store_lookup lnum'' s = SOME (W8array ws) ∧ ¬(Num (ABS i') ≥ LENGTH ws) ∧
        (Num (ABS i') ≥ LENGTH ws ∨ (s,t) = st' ∧ Rval (Litv (Word8 ws❲Num (ABS i')❳)) = v))) ∨
  (∃v3800 lnum'⁶' v3812 w'⁴' i'³'.
     op = Aw8update_unsafe ∧ vs = Loc v3800 lnum'⁶'::Litv (IntLit i'³')::Litv (Word8 w'⁴')::v3812 ∧ ¬(i'³' < 0) ∧
     (i'³' < 0 ∨
      ∃ws.
        v3812 = [] ∧ store_lookup lnum'⁶' s = SOME (W8array ws) ∧ ¬(Num (ABS i'³') ≥ LENGTH ws) ∧
        (Num (ABS i'³') ≥ LENGTH ws ∨ ∃s'. store_assign lnum'⁶' (W8array ws❲Num (ABS i'³') ↦ w'⁴'❳) s = SOME s' ∧ (s',t) = st' ∧ v = Rval (Conv NONE [])))) ∨
  (∃v3924 lnum'⁹' i'⁶' ws.
     op = Aw8subBit_unsafe ∧ vs = [Loc v3924 lnum'⁹'; Litv (IntLit i'⁶')] ∧ store_lookup lnum'⁹' s = SOME (W8array ws) ∧ 0 ≤ i'⁶' ∧ i'⁶' < &(8 * LENGTH ws) ∧
     (s,t) = st' ∧ Rval (Boolv (ws❲Num i'⁶' DIV 8❳ ' (Num i'⁶' MOD 8))) = v) ∨
  (∃v4004 lnum'¹⁰' v'³' i'⁷' ws s'.
     op = Aw8updateBit_unsafe ∧ vs = [Loc v4004 lnum'¹⁰'; Litv (IntLit i'⁷'); v'³'] ∧ store_lookup lnum'¹⁰' s = SOME (W8array ws) ∧ 0 ≤ i'⁷' ∧
     i'⁷' < &(8 * LENGTH ws) ∧ (v'³' = Boolv T ∨ v'³' = Boolv F) ∧
     store_assign lnum'¹⁰' (W8array ws❲Num i'⁷' DIV 8 ↦ (Num i'⁷' MOD 8 :+ v'³' = Boolv T) ws❲Num i'⁷' DIV 8❳❳) s = SOME s' ∧ (s',t) = st' ∧
     v = Rval (Conv NONE [])) ∨ (∃th_op. op = ThunkOp th_op ∧ thunk_op (s,t) th_op vs = SOME (st',v)) ∨
  (∃x1 x2 xs ys. op = ListAppend ∧ vs = [x1; x2] ∧ v_to_list x1 = SOME xs ∧ v_to_list x2 = SOME ys ∧ (s,t) = st' ∧ Rval (list_to_v (xs ++ ys)) = v) ∨
  (∃j i'¹⁶'. op = ConfigGC ∧ vs = [Litv (IntLit i'¹⁶'); Litv (IntLit j)] ∧ (s,t) = st' ∧ v = Rval (Conv NONE [])) ∨
  (∃n'⁵' v4196 lnum'¹⁵' conf ws.
     op = FFI n'⁵' ∧ vs = [Litv (StrLit conf); Loc v4196 lnum'¹⁵'] ∧ store_lookup lnum'¹⁵' s = SOME (W8array ws) ∧
     (case call_FFI t (ExtCall n'⁵') (MAP (n2w ∘ ORD) (explode conf)) ws of
        FFI_return t' ws' => (case store_assign lnum'¹⁵' (W8array ws') s of NONE => NONE | SOME s' => SOME ((s',t'),Rval (Conv NONE [])))
      | FFI_final outcome => SOME ((s,t),Rerr (Rabort (Rffi_error outcome)))) = SOME (st',v)) ∨
  ∃v4247.
    op = Env_id ∧ vs = [v4247] ∧
    ((∃gen' id'. v4247 = Conv NONE [gen'; id'] ∧ (s,t) = st' ∧ Rval (Conv NONE [gen'; id']) = v) ∨
     ∃env gen id. v4247 = Env env (gen,id) ∧ (s,t) = st' ∧ Rval (Conv NONE [nat_to_v gen; nat_to_v id]) = v) -/
theorem do_app_cases {α : Type} [Nonempty α] (s : List (store_v v)) (t : ffi_state α) (op : ast.op) (vs : List v) (st' : List (store_v v) × ffi_state α) (v : result semanticPrimitives.v semanticPrimitives.v) :
    (do_app (s, t) op vs = some (st', v)) =
      ((∃ a ty v',
          op = Arith a ty ∧
            EVERY (check_type ty) vs ∧
              do_arith a ty vs = some v' ∧
                (match v' with
                  | .inl exn => some ((s, t), Rerr (Rraise exn))
                  | .inr res => some ((s, t), Rval res)) =
                  some (st', v)) ∨
        (∃ a'' v',
            op = UnsafeIndexArith a'' ∧
              do_unsafe_index_arith s a'' vs = some v' ∧
                (match v' with
                  | .inl exn => some ((s, t), Rerr (Rraise exn))
                  | .inr res => some ((s, t), Rval res)) =
                  some (st', v)) ∨
          (∃ test result,
              op = UnsafeIndexTest test ∧
                do_unsafe_index_test s test vs = some result ∧ (s, t) = st' ∧ Rval (Boolv result) = v) ∨
            (∃ ty1 ty2 v'''''''''' l,
                op = FromTo ty1 ty2 ∧
                  vs = v'''''''''' :: l ∧
                    (¬check_type ty1 v'''''''''' ∨
                        ∃ v',
                          l = [] ∧
                            do_conversion v'''''''''' ty1 ty2 = some v' ∧
                              (match v' with
                                | .inl exn => some ((s, t), Rerr (Rraise exn))
                                | .inr res => some ((s, t), Rval res)) =
                                some (st', v)) ∧
                      check_type ty1 v'''''''''') ∨
              (∃ v1 v2 b, op = Equality ∧ vs = [v1, v2] ∧ do_eq v1 v2 = Eq_val b ∧ (s, t) = st' ∧ Rval (Boolv b) = v) ∨
                (∃ v1' v2' n,
                    op = PolyCompare ∧
                      vs = [v1', v2'] ∧ do_compare v1' v2' = Cmp_val n ∧ (s, t) = st' ∧ Rval (Litv (IntLit n)) = v) ∨
                  (∃ test' test_ty v1'' v2'' b,
                      op = Test test' test_ty ∧
                        vs = [v1'', v2''] ∧
                          do_test test' test_ty v1'' v2'' = Eq_val b ∧ (s, t) = st' ∧ Rval (Boolv b) = v) ∨
                    (∃ b lnum v' s',
                        op = Opassign ∧
                          vs = [Loc b lnum, v'] ∧
                            store_assign lnum (Refv v') s = some s' ∧ (s', t) = st' ∧ v = Rval (Conv none [])) ∨
                      (∃ v' s' n,
                          op = Opref ∧
                            vs = [v'] ∧ store_alloc (Refv v') s = (s', n) ∧ (s', t) = st' ∧ Rval (Loc True n) = v) ∨
                        (∃ b' n v',
                            op = Opderef ∧
                              vs = [Loc b' n] ∧ store_lookup n s = some (Refv v') ∧ (s, t) = st' ∧ Rval v' = v) ∨
                          (∃ v190 w n',
                              op = Aw8alloc ∧
                                vs = Litv (IntLit n') :: Litv (Word8 w) :: v190 ∧
                                  (¬n' < int_of_num 0 ∨ v190 = [] ∧ (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
                                    (n' < int_of_num 0 ∨
                                      ∃ s' lnum,
                                        v190 = [] ∧
                                          store_alloc (W8array (REPLICATE (Num (ABS n')) w)) s = (s', lnum) ∧
                                            (s', t) = st' ∧ Rval (Loc True lnum) = v)) ∨
                            (∃ v302 lnum' v310 i,
                                op = Aw8sub ∧
                                  vs = Loc v302 lnum' :: Litv (IntLit i) :: v310 ∧
                                    (¬i < int_of_num 0 ∨
                                        ∃ ws,
                                          v310 = [] ∧
                                            store_lookup lnum' s = some (W8array ws) ∧
                                              (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
                                      (i < int_of_num 0 ∨
                                        ∃ ws,
                                          v310 = [] ∧
                                            store_lookup lnum' s = some (W8array ws) ∧
                                              (¬Num (ABS i) ≥ LENGTH ws ∨ (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
                                                (Num (ABS i) ≥ LENGTH ws ∨
                                                  (s, t) = st' ∧ Rval (Litv (Word8 (EL (Num (ABS i)) ws))) = v))) ∨
                              (∃ v382 n'' ws,
                                  op = Aw8length ∧
                                    vs = [Loc v382 n''] ∧
                                      store_lookup n'' s = some (W8array ws) ∧
                                        (s, t) = st' ∧ Rval (Litv (IntLit (int_of_num (LENGTH ws)))) = v) ∨
                                (∃ v430 lnum''' w' «end» start ws,
                                    op = Aw8ScanEq ∧
                                      vs = [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w'), Loc v430 lnum'''] ∧
                                        store_lookup lnum''' s = some (W8array ws) ∧
                                          ((¬int_of_num 0 ≤ start ∨
                                                ¬start ≤ int_of_num (LENGTH ws) ∨
                                                  ¬int_of_num 0 ≤ «end» ∨ ¬«end» ≤ int_of_num (LENGTH ws)) ∨
                                              (¬Num «end» ≤ Num start ∨
                                                  (s, t) = st' ∧ Rval (Litv (IntLit (int_of_num (Num «end»)))) = v) ∧
                                                (Num «end» ≤ Num start ∨
                                                  (s, t) = st' ∧
                                                    Rval
                                                        (Litv
                                                          (IntLit
                                                            (int_of_num
                                                              (Num start +
                                                                LENGTH
                                                                  (Prod.fst
                                                                    (SPLITP (fun x => x = w')
                                                                      (DROP (Num start) (TAKE (Num «end») ws)))))))) =
                                                      v)) ∧
                                            (int_of_num 0 ≤ start ∧
                                                start ≤ int_of_num (LENGTH ws) ∧
                                                  int_of_num 0 ≤ «end» ∧ «end» ≤ int_of_num (LENGTH ws) ∨
                                              (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
                                  (∃ v598 lnum'''' w'' end' start' ws,
                                      op = Aw8ScanNeq ∧
                                        vs =
                                            [Litv (IntLit start'), Litv (IntLit end'), Litv (Word8 w''),
                                              Loc v598 lnum''''] ∧
                                          store_lookup lnum'''' s = some (W8array ws) ∧
                                            ((¬int_of_num 0 ≤ start' ∨
                                                  ¬start' ≤ int_of_num (LENGTH ws) ∨
                                                    ¬int_of_num 0 ≤ end' ∨ ¬end' ≤ int_of_num (LENGTH ws)) ∨
                                                (¬Num end' ≤ Num start' ∨
                                                    (s, t) = st' ∧ Rval (Litv (IntLit (int_of_num (Num end')))) = v) ∧
                                                  (Num end' ≤ Num start' ∨
                                                    (s, t) = st' ∧
                                                      Rval
                                                          (Litv
                                                            (IntLit
                                                              (int_of_num
                                                                (Num start' +
                                                                  LENGTH
                                                                    (Prod.fst
                                                                      (SPLITP (fun x => ¬x = w'')
                                                                        (DROP (Num start') (TAKE (Num end') ws)))))))) =
                                                        v)) ∧
                                              (int_of_num 0 ≤ start' ∧
                                                  start' ≤ int_of_num (LENGTH ws) ∧
                                                    int_of_num 0 ≤ end' ∧ end' ≤ int_of_num (LENGTH ws) ∨
                                                (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
                                    (∃ v754 lnum''''' v766 w''' i'',
                                        op = Aw8update ∧
                                          vs = Loc v754 lnum''''' :: Litv (IntLit i'') :: Litv (Word8 w''') :: v766 ∧
                                            (¬i'' < int_of_num 0 ∨
                                                ∃ ws,
                                                  v766 = [] ∧
                                                    store_lookup lnum''''' s = some (W8array ws) ∧
                                                      (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
                                              (i'' < int_of_num 0 ∨
                                                ∃ ws,
                                                  v766 = [] ∧
                                                    store_lookup lnum''''' s = some (W8array ws) ∧
                                                      (¬Num (ABS i'') ≥ LENGTH ws ∨
                                                          (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v)) ∧
                                                        (Num (ABS i'') ≥ LENGTH ws ∨
                                                          ∃ s',
                                                            store_assign lnum'''''
                                                                  (W8array (LUPDATE w''' (Num (ABS i'')) ws)) s =
                                                                some s' ∧
                                                              (s', t) = st' ∧ v = Rval (Conv none [])))) ∨
                                      (∃ v878 lnum''''''' i'''' ws,
                                          op = Aw8subBit ∧
                                            vs = [Loc v878 lnum''''''', Litv (IntLit i'''')] ∧
                                              store_lookup lnum''''''' s = some (W8array ws) ∧
                                                ((¬int_of_num 0 ≤ i'''' ∨ ¬i'''' < int_of_num (8 * LENGTH ws)) ∨
                                                    (s, t) = st' ∧
                                                      Rval (Boolv (fcp_index (EL (Num i'''' / 8) ws) (Num i'''' % 8))) =
                                                        v) ∧
                                                  (int_of_num 0 ≤ i'''' ∧ i'''' < int_of_num (8 * LENGTH ws) ∨
                                                    (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v))) ∨
                                        (∃ v958 lnum'''''''' v965 v'' l,
                                            op = Aw8updateBit ∧
                                              vs = Loc v958 lnum'''''''' :: v965 :: v'' :: l ∧
                                                (v'' = Boolv True ∨ v'' = Boolv False) ∧
                                                  (¬v'' = Boolv True ∧ ¬v'' = Boolv False ∨
                                                    ∃ i''''' ws,
                                                      v965 = Litv (IntLit i''''') ∧
                                                        l = [] ∧
                                                          store_lookup lnum'''''''' s = some (W8array ws) ∧
                                                            ((¬int_of_num 0 ≤ i''''' ∨
                                                                  ¬i''''' < int_of_num (8 * LENGTH ws)) ∨
                                                                ∃ s',
                                                                  store_assign lnum''''''''
                                                                        (W8array
                                                                          (LUPDATE
                                                                            (FCP_UPDATE (Num i''''' % 8)
                                                                              (v'' = Boolv True) (EL (Num i''''' / 8) ws))
                                                                            (Num i''''' / 8) ws))
                                                                        s =
                                                                      some s' ∧
                                                                    (s', t) = st' ∧ v = Rval (Conv none [])) ∧
                                                              (int_of_num 0 ≤ i''''' ∧
                                                                  i''''' < int_of_num (8 * LENGTH ws) ∨
                                                                (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v)))) ∨
                                          (∃ len off str,
                                              op = CopyStrStr ∧
                                                vs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] ∧
                                                  (s, t) = st' ∧
                                                    (copy_array (explode str, off) len none = none ∧
                                                        v = Rerr (Rraise sub_exn_v) ∨
                                                      ∃ cs,
                                                        copy_array (explode str, off) len none = some cs ∧
                                                          Rval (Litv (StrLit (implode cs))) = v)) ∨
                                            (∃ v1190 dst dstoff len' off' str' ws,
                                                op = CopyStrAw8 ∧
                                                  vs =
                                                      [Litv (StrLit str'), Litv (IntLit off'), Litv (IntLit len'),
                                                        Loc v1190 dst, Litv (IntLit dstoff)] ∧
                                                    store_lookup dst s = some (W8array ws) ∧
                                                      (copy_array (explode str', off') len'
                                                              (some (ws_to_chars ws, dstoff)) =
                                                            none ∧
                                                          (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
                                                        ∃ cs s',
                                                          copy_array (explode str', off') len'
                                                                (some (ws_to_chars ws, dstoff)) =
                                                              some cs ∧
                                                            store_assign dst (W8array (chars_to_ws cs)) s = some s' ∧
                                                              (s', t) = st' ∧ v = Rval (Conv none []))) ∨
                                              (∃ v1390 src len'' off'' ws,
                                                  op = CopyAw8Str ∧
                                                    vs = [Loc v1390 src, Litv (IntLit off''), Litv (IntLit len'')] ∧
                                                      store_lookup src s = some (W8array ws) ∧
                                                        (s, t) = st' ∧
                                                          (copy_array (ws, off'') len'' none = none ∧
                                                              v = Rerr (Rraise sub_exn_v) ∨
                                                            ∃ ws',
                                                              copy_array (ws, off'') len'' none = some ws' ∧
                                                                Rval (Litv (StrLit (implode (ws_to_chars ws')))) = v)) ∨
                                                (∃ v1514 src' v1554 dst' dstoff' len''' off''' ws ds,
                                                    op = CopyAw8Aw8 ∧
                                                      vs =
                                                          [Loc v1514 src', Litv (IntLit off'''), Litv (IntLit len'''),
                                                            Loc v1554 dst', Litv (IntLit dstoff')] ∧
                                                        store_lookup src' s = some (W8array ws) ∧
                                                          store_lookup dst' s = some (W8array ds) ∧
                                                            (copy_array (ws, off''') len''' (some (ds, dstoff')) = none ∧
                                                                (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
                                                              ∃ ws' s',
                                                                copy_array (ws, off''') len''' (some (ds, dstoff')) =
                                                                    some ws' ∧
                                                                  store_assign dst' (W8array ws') s = some s' ∧
                                                                    (s', t) = st' ∧ v = Rval (Conv none []))) ∨
                                                  (∃ len'''' off'''' vs',
                                                      op = CopyVecVec ∧
                                                        vs = [Vectorv vs', Litv (IntLit off''''), Litv (IntLit len'''')] ∧
                                                          (s, t) = st' ∧
                                                            (copy_array (vs', off'''') len'''' none = none ∧
                                                                v = Rerr (Rraise sub_exn_v) ∨
                                                              ∃ cs,
                                                                copy_array (vs', off'''') len'''' none = some cs ∧
                                                                  Rval (Vectorv cs) = v)) ∨
                                                    (∃ v1850 dst'' dstoff'' len''''' off''''' vs' ws,
                                                        op = CopyVecArr ∧
                                                          vs =
                                                              [Vectorv vs', Litv (IntLit off'''''),
                                                                Litv (IntLit len'''''), Loc v1850 dst'',
                                                                Litv (IntLit dstoff'')] ∧
                                                            store_lookup dst'' s = some (Varray ws) ∧
                                                              (copy_array (vs', off''''') len''''' (some (ws, dstoff'')) =
                                                                    none ∧
                                                                  (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
                                                                ∃ cs s',
                                                                  copy_array (vs', off''''') len'''''
                                                                        (some (ws, dstoff'')) =
                                                                      some cs ∧
                                                                    store_assign dst'' (Varray cs) s = some s' ∧
                                                                      (s', t) = st' ∧ v = Rval (Conv none []))) ∨
                                                      (∃ v2038 src'' len'''''' off'''''' ws,
                                                          op = CopyArrVec ∧
                                                            vs =
                                                                [Loc v2038 src'', Litv (IntLit off''''''),
                                                                  Litv (IntLit len'''''')] ∧
                                                              store_lookup src'' s = some (Varray ws) ∧
                                                                (s, t) = st' ∧
                                                                  (copy_array (ws, off'''''') len'''''' none = none ∧
                                                                      v = Rerr (Rraise sub_exn_v) ∨
                                                                    ∃ ws',
                                                                      copy_array (ws, off'''''') len'''''' none =
                                                                          some ws' ∧
                                                                        Rval (Vectorv ws') = v)) ∨
                                                        (∃ v2162 src''' v2202 dst''' dstoff''' len''''''' off''''''' ws
                                                            ds,
                                                            op = CopyArrArr ∧
                                                              vs =
                                                                  [Loc v2162 src''', Litv (IntLit off'''''''),
                                                                    Litv (IntLit len'''''''), Loc v2202 dst''',
                                                                    Litv (IntLit dstoff''')] ∧
                                                                store_lookup src''' s = some (Varray ws) ∧
                                                                  store_lookup dst''' s = some (Varray ds) ∧
                                                                    (copy_array (ws, off''''''') len'''''''
                                                                            (some (ds, dstoff''')) =
                                                                          none ∧
                                                                        (s, t) = st' ∧ v = Rerr (Rraise sub_exn_v) ∨
                                                                      ∃ ws' s',
                                                                        copy_array (ws, off''''''') len'''''''
                                                                              (some (ds, dstoff''')) =
                                                                            some ws' ∧
                                                                          store_assign dst''' (Varray ws') s = some s' ∧
                                                                            (s', t) = st' ∧ v = Rval (Conv none []))) ∨
                                                          (∃ v2362 dst'''' str_arg bs new_bs s',
                                                              op = XorAw8Str_unsafe ∧
                                                                vs = [Loc v2362 dst'''', Litv (StrLit str_arg)] ∧
                                                                  store_lookup dst'''' s = some (W8array bs) ∧
                                                                    xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs =
                                                                        some new_bs ∧
                                                                      store_assign dst'''' (W8array new_bs) s = some s' ∧
                                                                        (s', t) = st' ∧ v = Rval (Conv none [])) ∨
                                                            (∃ v'''' ls,
                                                                op = Implode ∧
                                                                  vs = [v''''] ∧
                                                                    v_to_char_list v'''' = some ls ∧
                                                                      (s, t) = st' ∧
                                                                        Rval (Litv (StrLit (implode ls))) = v) ∨
                                                              (∃ str,
                                                                  op = Explode ∧
                                                                    vs = [Litv (StrLit str)] ∧
                                                                      (s, t) = st' ∧
                                                                        Rval
                                                                            (list_to_v
                                                                              (MAP (fun c => Litv (ast.Char c))
                                                                                (explode str))) =
                                                                          v) ∨
                                                                (∃ v2433 v2438 i'''''''',
                                                                    op = Strsub ∧
                                                                      vs = v2433 :: Litv (IntLit i'''''''') :: v2438 ∧
                                                                        (¬i'''''''' < int_of_num 0 ∨
                                                                            ∃ str'',
                                                                              v2433 = Litv (StrLit str'') ∧
                                                                                v2438 = [] ∧
                                                                                  (s, t) = st' ∧
                                                                                    v = Rerr (Rraise sub_exn_v)) ∧
                                                                          (i'''''''' < int_of_num 0 ∨
                                                                            ∃ str'',
                                                                              v2433 = Litv (StrLit str'') ∧
                                                                                v2438 = [] ∧
                                                                                  (¬Num (ABS i'''''''') ≥ strlen str'' ∨
                                                                                      (s, t) = st' ∧
                                                                                        v = Rerr (Rraise sub_exn_v)) ∧
                                                                                    (Num (ABS i'''''''') ≥ strlen str'' ∨
                                                                                      (s, t) = st' ∧
                                                                                        Rval
                                                                                            (Litv
                                                                                              (ast.Char
                                                                                                (EL (Num (ABS i''''''''))
                                                                                                  (explode str'')))) =
                                                                                          v))) ∨
                                                                  (∃ str'''''',
                                                                      op = Strlen ∧
                                                                        vs = [Litv (StrLit str'''''')] ∧
                                                                          (s, t) = st' ∧
                                                                            Rval
                                                                                (Litv
                                                                                  (IntLit
                                                                                    (int_of_num (strlen str'''''')))) =
                                                                              v) ∨
                                                                    (∃ v2586 str'''' c end'' start'',
                                                                        op = StrScanEq ∧
                                                                          vs =
                                                                              Litv (IntLit start'') ::
                                                                                Litv (IntLit end'') ::
                                                                                  Litv (ast.Char c) ::
                                                                                    Litv (StrLit str'''') :: v2586 ∧
                                                                            ((¬int_of_num 0 ≤ start'' ∨
                                                                                  ¬start'' ≤ int_of_num (strlen str'''') ∨
                                                                                    ¬int_of_num 0 ≤ end'' ∨
                                                                                      ¬end'' ≤
                                                                                          int_of_num (strlen str'''')) ∨
                                                                                v2586 = [] ∧
                                                                                  (s, t) = st' ∧
                                                                                    Rval
                                                                                        (Litv
                                                                                          (IntLit
                                                                                            (int_of_num
                                                                                              (scan_eq (Num start'')
                                                                                                (Num end'') c
                                                                                                str'''')))) =
                                                                                      v) ∧
                                                                              (int_of_num 0 ≤ start'' ∧
                                                                                  start'' ≤ int_of_num (strlen str'''') ∧
                                                                                    int_of_num 0 ≤ end'' ∧
                                                                                      end'' ≤
                                                                                        int_of_num (strlen str'''') ∨
                                                                                v2586 = [] ∧
                                                                                  (s, t) = st' ∧
                                                                                    v = Rerr (Rraise sub_exn_v))) ∨
                                                                      (∃ v2766 str''''' c' end''' start''',
                                                                          op = StrScanNeq ∧
                                                                            vs =
                                                                                Litv (IntLit start''') ::
                                                                                  Litv (IntLit end''') ::
                                                                                    Litv (ast.Char c') ::
                                                                                      Litv (StrLit str''''') :: v2766 ∧
                                                                              ((¬int_of_num 0 ≤ start''' ∨
                                                                                    ¬start''' ≤
                                                                                          int_of_num (strlen str''''') ∨
                                                                                      ¬int_of_num 0 ≤ end''' ∨
                                                                                        ¬end''' ≤
                                                                                            int_of_num
                                                                                              (strlen str''''')) ∨
                                                                                  v2766 = [] ∧
                                                                                    (s, t) = st' ∧
                                                                                      Rval
                                                                                          (Litv
                                                                                            (IntLit
                                                                                              (int_of_num
                                                                                                (scan_neq (Num start''')
                                                                                                  (Num end''') c'
                                                                                                  str''''')))) =
                                                                                        v) ∧
                                                                                (int_of_num 0 ≤ start''' ∧
                                                                                    start''' ≤
                                                                                        int_of_num (strlen str''''') ∧
                                                                                      int_of_num 0 ≤ end''' ∧
                                                                                        end''' ≤
                                                                                          int_of_num (strlen str''''') ∨
                                                                                  v2766 = [] ∧
                                                                                    (s, t) = st' ∧
                                                                                      v = Rerr (Rraise sub_exn_v))) ∨
                                                                        (∃ v''''' vs' str,
                                                                            op = Strcat ∧
                                                                              vs = [v'''''] ∧
                                                                                v_to_list v''''' = some vs' ∧
                                                                                  vs_to_string vs' = some str ∧
                                                                                    (s, t) = st' ∧
                                                                                      Rval (Litv (StrLit str)) = v) ∨
                                                                          (∃ v'''''' vs',
                                                                              op = VfromList ∧
                                                                                vs = [v''''''] ∧
                                                                                  v_to_list v'''''' = some vs' ∧
                                                                                    (s, t) = st' ∧
                                                                                      Rval (Vectorv vs') = v) ∨
                                                                            (∃ v2949 v2954 i''''''''''',
                                                                                op = Vsub ∧
                                                                                  vs =
                                                                                      v2949 ::
                                                                                        Litv (IntLit i''''''''''') ::
                                                                                          v2954 ∧
                                                                                    (¬i''''''''''' < int_of_num 0 ∨
                                                                                        ∃ vs''',
                                                                                          v2949 = Vectorv vs''' ∧
                                                                                            v2954 = [] ∧
                                                                                              (s, t) = st' ∧
                                                                                                v =
                                                                                                  Rerr
                                                                                                    (Rraise sub_exn_v)) ∧
                                                                                      (i''''''''''' < int_of_num 0 ∨
                                                                                        ∃ vs''',
                                                                                          v2949 = Vectorv vs''' ∧
                                                                                            v2954 = [] ∧
                                                                                              (¬Num (ABS i''''''''''') ≥
                                                                                                      LENGTH vs''' ∨
                                                                                                  (s, t) = st' ∧
                                                                                                    v =
                                                                                                      Rerr
                                                                                                        (Rraise
                                                                                                          sub_exn_v)) ∧
                                                                                                (Num (ABS i''''''''''') ≥
                                                                                                    LENGTH vs''' ∨
                                                                                                  (s, t) = st' ∧
                                                                                                    Rval
                                                                                                        (EL
                                                                                                          (Num
                                                                                                            (ABS
                                                                                                              i'''''''''''))
                                                                                                          vs''') =
                                                                                                      v))) ∨
                                                                              (∃ vs'''',
                                                                                  op = Vlength ∧
                                                                                    vs = [Vectorv vs''''] ∧
                                                                                      (s, t) = st' ∧
                                                                                        Rval
                                                                                            (Litv
                                                                                              (IntLit
                                                                                                (int_of_num
                                                                                                  (LENGTH vs'''')))) =
                                                                                          v) ∨
                                                                                (∃ v''''''' v3070 n''',
                                                                                    op = Aalloc ∧
                                                                                      vs =
                                                                                          Litv (IntLit n''') ::
                                                                                            v''''''' :: v3070 ∧
                                                                                        (¬n''' < int_of_num 0 ∨
                                                                                            v3070 = [] ∧
                                                                                              (s, t) = st' ∧
                                                                                                v =
                                                                                                  Rerr
                                                                                                    (Rraise sub_exn_v)) ∧
                                                                                          (n''' < int_of_num 0 ∨
                                                                                            ∃ s' lnum,
                                                                                              v3070 = [] ∧
                                                                                                store_alloc
                                                                                                      (Varray
                                                                                                        (REPLICATE
                                                                                                          (Num (ABS n'''))
                                                                                                          v'''''''))
                                                                                                      s =
                                                                                                    (s', lnum) ∧
                                                                                                  (s', t) = st' ∧
                                                                                                    Rval (Loc True lnum) =
                                                                                                      v)) ∨
                                                                                  (∃ s' lnum,
                                                                                      op = AallocEmpty ∧
                                                                                        vs = [Conv none []] ∧
                                                                                          store_alloc (Varray []) s =
                                                                                              (s', lnum) ∧
                                                                                            (s', t) = st' ∧
                                                                                              Rval (Loc True lnum) = v) ∨
                                                                                    (∃ s' lnum,
                                                                                        op = AallocFixed ∧
                                                                                          store_alloc (Varray vs) s =
                                                                                              (s', lnum) ∧
                                                                                            (s', t) = st' ∧
                                                                                              Rval (Loc True lnum) = v) ∨
                                                                                      (∃ v3184 lnum''''''''''' v3192
                                                                                          i'''''''''''',
                                                                                          op = Asub ∧
                                                                                            vs =
                                                                                                Loc v3184
                                                                                                    lnum''''''''''' ::
                                                                                                  Litv
                                                                                                      (IntLit
                                                                                                        i'''''''''''') ::
                                                                                                    v3192 ∧
                                                                                              (¬i'''''''''''' <
                                                                                                      int_of_num 0 ∨
                                                                                                  ∃ vs,
                                                                                                    v3192 = [] ∧
                                                                                                      store_lookup
                                                                                                            lnum'''''''''''
                                                                                                            s =
                                                                                                          some
                                                                                                            (Varray vs) ∧
                                                                                                        (s, t) = st' ∧
                                                                                                          v =
                                                                                                            Rerr
                                                                                                              (Rraise
                                                                                                                sub_exn_v)) ∧
                                                                                                (i'''''''''''' <
                                                                                                    int_of_num 0 ∨
                                                                                                  ∃ vs,
                                                                                                    v3192 = [] ∧
                                                                                                      store_lookup
                                                                                                            lnum'''''''''''
                                                                                                            s =
                                                                                                          some
                                                                                                            (Varray vs) ∧
                                                                                                        (¬Num
                                                                                                                  (ABS
                                                                                                                    i'''''''''''') ≥
                                                                                                                LENGTH
                                                                                                                  vs ∨
                                                                                                            (s, t) = st' ∧
                                                                                                              v =
                                                                                                                Rerr
                                                                                                                  (Rraise
                                                                                                                    sub_exn_v)) ∧
                                                                                                          (Num
                                                                                                                (ABS
                                                                                                                  i'''''''''''') ≥
                                                                                                              LENGTH vs ∨
                                                                                                            (s, t) = st' ∧
                                                                                                              Rval
                                                                                                                  (EL
                                                                                                                    (Num
                                                                                                                      (ABS
                                                                                                                        i''''''''''''))
                                                                                                                    vs) =
                                                                                                                v))) ∨
                                                                                        (∃ v3264 n'''' ws,
                                                                                            op = Alength ∧
                                                                                              vs = [Loc v3264 n''''] ∧
                                                                                                store_lookup n'''' s =
                                                                                                    some (Varray ws) ∧
                                                                                                  (s, t) = st' ∧
                                                                                                    Rval
                                                                                                        (Litv
                                                                                                          (IntLit
                                                                                                            (int_of_num
                                                                                                              (LENGTH
                                                                                                                ws)))) =
                                                                                                      v) ∨
                                                                                          (∃ v3300 lnum'''''''''''''
                                                                                              v'''''''' v3312
                                                                                              i'''''''''''''',
                                                                                              op = Aupdate ∧
                                                                                                vs =
                                                                                                    Loc v3300
                                                                                                        lnum''''''''''''' ::
                                                                                                      Litv
                                                                                                          (IntLit
                                                                                                            i'''''''''''''') ::
                                                                                                        v'''''''' ::
                                                                                                          v3312 ∧
                                                                                                  (¬i'''''''''''''' <
                                                                                                          int_of_num 0 ∨
                                                                                                      ∃ vs,
                                                                                                        v3312 = [] ∧
                                                                                                          store_lookup
                                                                                                                lnum'''''''''''''
                                                                                                                s =
                                                                                                              some
                                                                                                                (Varray
                                                                                                                  vs) ∧
                                                                                                            (s, t) = st' ∧
                                                                                                              v =
                                                                                                                Rerr
                                                                                                                  (Rraise
                                                                                                                    sub_exn_v)) ∧
                                                                                                    (i'''''''''''''' <
                                                                                                        int_of_num 0 ∨
                                                                                                      ∃ vs,
                                                                                                        v3312 = [] ∧
                                                                                                          store_lookup
                                                                                                                lnum'''''''''''''
                                                                                                                s =
                                                                                                              some
                                                                                                                (Varray
                                                                                                                  vs) ∧
                                                                                                            (¬Num
                                                                                                                      (ABS
                                                                                                                        i'''''''''''''') ≥
                                                                                                                    LENGTH
                                                                                                                      vs ∨
                                                                                                                (s, t) =
                                                                                                                    st' ∧
                                                                                                                  v =
                                                                                                                    Rerr
                                                                                                                      (Rraise
                                                                                                                        sub_exn_v)) ∧
                                                                                                              (Num
                                                                                                                    (ABS
                                                                                                                      i'''''''''''''') ≥
                                                                                                                  LENGTH
                                                                                                                    vs ∨
                                                                                                                ∃ s',
                                                                                                                  store_assign
                                                                                                                        lnum'''''''''''''
                                                                                                                        (Varray
                                                                                                                          (LUPDATE
                                                                                                                            v''''''''
                                                                                                                            (Num
                                                                                                                              (ABS
                                                                                                                                i''''''''''''''))
                                                                                                                            vs))
                                                                                                                        s =
                                                                                                                      some
                                                                                                                        s' ∧
                                                                                                                    (s',
                                                                                                                          t) =
                                                                                                                        st' ∧
                                                                                                                      v =
                                                                                                                        Rval
                                                                                                                          (Conv
                                                                                                                            none
                                                                                                                            [])))) ∨
                                                                                            (∃ v3364 i''''''''' str''',
                                                                                                op = Strsub_unsafe ∧
                                                                                                  vs =
                                                                                                      Litv
                                                                                                          (StrLit
                                                                                                            str''') ::
                                                                                                        Litv
                                                                                                            (IntLit
                                                                                                              i''''''''') ::
                                                                                                          v3364 ∧
                                                                                                    ((¬int_of_num 0 ≤
                                                                                                              i''''''''' ∨
                                                                                                          ¬Num
                                                                                                                i''''''''' <
                                                                                                              strlen
                                                                                                                str''') ∨
                                                                                                        v3364 = [] ∧
                                                                                                          (s, t) = st' ∧
                                                                                                            Rval
                                                                                                                (Litv
                                                                                                                  (ast.Char
                                                                                                                    (EL
                                                                                                                      (Num
                                                                                                                        i''''''''')
                                                                                                                      (explode
                                                                                                                        str''')))) =
                                                                                                              v) ∧
                                                                                                      int_of_num 0 ≤
                                                                                                          i''''''''' ∧
                                                                                                        Num i''''''''' <
                                                                                                          strlen str''') ∨
                                                                                              (∃ v3456 i'''''''''' vs'',
                                                                                                  op = Vsub_unsafe ∧
                                                                                                    vs =
                                                                                                        Vectorv vs'' ::
                                                                                                          Litv
                                                                                                              (IntLit
                                                                                                                i'''''''''') ::
                                                                                                            v3456 ∧
                                                                                                      ((¬int_of_num 0 ≤
                                                                                                                i'''''''''' ∨
                                                                                                            ¬Num
                                                                                                                  i'''''''''' <
                                                                                                                LENGTH
                                                                                                                  vs'') ∨
                                                                                                          v3456 = [] ∧
                                                                                                            (s, t) = st' ∧
                                                                                                              Rval
                                                                                                                  (EL
                                                                                                                    (Num
                                                                                                                      i'''''''''')
                                                                                                                    vs'') =
                                                                                                                v) ∧
                                                                                                        int_of_num 0 ≤
                                                                                                            i'''''''''' ∧
                                                                                                          Num
                                                                                                              i'''''''''' <
                                                                                                            LENGTH vs'') ∨
                                                                                                (∃ v3556 lnum''''''''''''
                                                                                                    v3564 i''''''''''''',
                                                                                                    op = Asub_unsafe ∧
                                                                                                      vs =
                                                                                                          Loc v3556
                                                                                                              lnum'''''''''''' ::
                                                                                                            Litv
                                                                                                                (IntLit
                                                                                                                  i''''''''''''') ::
                                                                                                              v3564 ∧
                                                                                                        ¬i''''''''''''' <
                                                                                                              int_of_num
                                                                                                                0 ∧
                                                                                                          (i''''''''''''' <
                                                                                                              int_of_num
                                                                                                                0 ∨
                                                                                                            ∃ vs,
                                                                                                              v3564 = [] ∧
                                                                                                                store_lookup
                                                                                                                      lnum''''''''''''
                                                                                                                      s =
                                                                                                                    some
                                                                                                                      (Varray
                                                                                                                        vs) ∧
                                                                                                                  ¬Num
                                                                                                                          (ABS
                                                                                                                            i''''''''''''') ≥
                                                                                                                        LENGTH
                                                                                                                          vs ∧
                                                                                                                    (Num
                                                                                                                          (ABS
                                                                                                                            i''''''''''''') ≥
                                                                                                                        LENGTH
                                                                                                                          vs ∨
                                                                                                                      (s,
                                                                                                                            t) =
                                                                                                                          st' ∧
                                                                                                                        Rval
                                                                                                                            (EL
                                                                                                                              (Num
                                                                                                                                (ABS
                                                                                                                                  i'''''''''''''))
                                                                                                                              vs) =
                                                                                                                          v))) ∨
                                                                                                  (∃ v3636
                                                                                                      lnum''''''''''''''
                                                                                                      v''''''''' v3648
                                                                                                      i''''''''''''''',
                                                                                                      op =
                                                                                                          Aupdate_unsafe ∧
                                                                                                        vs =
                                                                                                            Loc v3636
                                                                                                                lnum'''''''''''''' ::
                                                                                                              Litv
                                                                                                                  (IntLit
                                                                                                                    i''''''''''''''') ::
                                                                                                                v''''''''' ::
                                                                                                                  v3648 ∧
                                                                                                          ¬i''''''''''''''' <
                                                                                                                int_of_num
                                                                                                                  0 ∧
                                                                                                            (i''''''''''''''' <
                                                                                                                int_of_num
                                                                                                                  0 ∨
                                                                                                              ∃ vs,
                                                                                                                v3648 =
                                                                                                                    [] ∧
                                                                                                                  store_lookup
                                                                                                                        lnum''''''''''''''
                                                                                                                        s =
                                                                                                                      some
                                                                                                                        (Varray
                                                                                                                          vs) ∧
                                                                                                                    ¬Num
                                                                                                                            (ABS
                                                                                                                              i''''''''''''''') ≥
                                                                                                                          LENGTH
                                                                                                                            vs ∧
                                                                                                                      (Num
                                                                                                                            (ABS
                                                                                                                              i''''''''''''''') ≥
                                                                                                                          LENGTH
                                                                                                                            vs ∨
                                                                                                                        ∃
                                                                                                                          s',
                                                                                                                          store_assign
                                                                                                                                lnum''''''''''''''
                                                                                                                                (Varray
                                                                                                                                  (LUPDATE
                                                                                                                                    v'''''''''
                                                                                                                                    (Num
                                                                                                                                      (ABS
                                                                                                                                        i'''''''''''''''))
                                                                                                                                    vs))
                                                                                                                                s =
                                                                                                                              some
                                                                                                                                s' ∧
                                                                                                                            (s',
                                                                                                                                  t) =
                                                                                                                                st' ∧
                                                                                                                              v =
                                                                                                                                Rval
                                                                                                                                  (Conv
                                                                                                                                    none
                                                                                                                                    [])))) ∨
                                                                                                    (∃ v3720 lnum'' v3728
                                                                                                        i',
                                                                                                        op =
                                                                                                            Aw8sub_unsafe ∧
                                                                                                          vs =
                                                                                                              Loc v3720
                                                                                                                  lnum'' ::
                                                                                                                Litv
                                                                                                                    (IntLit
                                                                                                                      i') ::
                                                                                                                  v3728 ∧
                                                                                                            ¬i' <
                                                                                                                  int_of_num
                                                                                                                    0 ∧
                                                                                                              (i' <
                                                                                                                  int_of_num
                                                                                                                    0 ∨
                                                                                                                ∃ ws,
                                                                                                                  v3728 =
                                                                                                                      [] ∧
                                                                                                                    store_lookup
                                                                                                                          lnum''
                                                                                                                          s =
                                                                                                                        some
                                                                                                                          (W8array
                                                                                                                            ws) ∧
                                                                                                                      ¬Num
                                                                                                                              (ABS
                                                                                                                                i') ≥
                                                                                                                            LENGTH
                                                                                                                              ws ∧
                                                                                                                        (Num
                                                                                                                              (ABS
                                                                                                                                i') ≥
                                                                                                                            LENGTH
                                                                                                                              ws ∨
                                                                                                                          (s,
                                                                                                                                t) =
                                                                                                                              st' ∧
                                                                                                                            Rval
                                                                                                                                (Litv
                                                                                                                                  (Word8
                                                                                                                                    (EL
                                                                                                                                      (Num
                                                                                                                                        (ABS
                                                                                                                                          i'))
                                                                                                                                      ws))) =
                                                                                                                              v))) ∨
                                                                                                      (∃ v3800 lnum''''''
                                                                                                          v3812 w''''
                                                                                                          i''',
                                                                                                          op =
                                                                                                              Aw8update_unsafe ∧
                                                                                                            vs =
                                                                                                                Loc v3800
                                                                                                                    lnum'''''' ::
                                                                                                                  Litv
                                                                                                                      (IntLit
                                                                                                                        i''') ::
                                                                                                                    Litv
                                                                                                                        (Word8
                                                                                                                          w'''') ::
                                                                                                                      v3812 ∧
                                                                                                              ¬i''' <
                                                                                                                    int_of_num
                                                                                                                      0 ∧
                                                                                                                (i''' <
                                                                                                                    int_of_num
                                                                                                                      0 ∨
                                                                                                                  ∃ ws,
                                                                                                                    v3812 =
                                                                                                                        [] ∧
                                                                                                                      store_lookup
                                                                                                                            lnum''''''
                                                                                                                            s =
                                                                                                                          some
                                                                                                                            (W8array
                                                                                                                              ws) ∧
                                                                                                                        ¬Num
                                                                                                                                (ABS
                                                                                                                                  i''') ≥
                                                                                                                              LENGTH
                                                                                                                                ws ∧
                                                                                                                          (Num
                                                                                                                                (ABS
                                                                                                                                  i''') ≥
                                                                                                                              LENGTH
                                                                                                                                ws ∨
                                                                                                                            ∃
                                                                                                                              s',
                                                                                                                              store_assign
                                                                                                                                    lnum''''''
                                                                                                                                    (W8array
                                                                                                                                      (LUPDATE
                                                                                                                                        w''''
                                                                                                                                        (Num
                                                                                                                                          (ABS
                                                                                                                                            i'''))
                                                                                                                                        ws))
                                                                                                                                    s =
                                                                                                                                  some
                                                                                                                                    s' ∧
                                                                                                                                (s',
                                                                                                                                      t) =
                                                                                                                                    st' ∧
                                                                                                                                  v =
                                                                                                                                    Rval
                                                                                                                                      (Conv
                                                                                                                                        none
                                                                                                                                        [])))) ∨
                                                                                                        (∃ v3924
                                                                                                            lnum'''''''''
                                                                                                            i'''''' ws,
                                                                                                            op =
                                                                                                                Aw8subBit_unsafe ∧
                                                                                                              vs =
                                                                                                                  [Loc
                                                                                                                      v3924
                                                                                                                      lnum''''''''',
                                                                                                                    Litv
                                                                                                                      (IntLit
                                                                                                                        i'''''')] ∧
                                                                                                                store_lookup
                                                                                                                      lnum'''''''''
                                                                                                                      s =
                                                                                                                    some
                                                                                                                      (W8array
                                                                                                                        ws) ∧
                                                                                                                  int_of_num
                                                                                                                        0 ≤
                                                                                                                      i'''''' ∧
                                                                                                                    i'''''' <
                                                                                                                        int_of_num
                                                                                                                          (8 *
                                                                                                                            LENGTH
                                                                                                                              ws) ∧
                                                                                                                      (s,
                                                                                                                            t) =
                                                                                                                          st' ∧
                                                                                                                        Rval
                                                                                                                            (Boolv
                                                                                                                              (fcp_index
                                                                                                                                (EL
                                                                                                                                  (Num
                                                                                                                                      i'''''' /
                                                                                                                                    8)
                                                                                                                                  ws)
                                                                                                                                (Num
                                                                                                                                    i'''''' %
                                                                                                                                  8))) =
                                                                                                                          v) ∨
                                                                                                          (∃ v4004
                                                                                                              lnum''''''''''
                                                                                                              v'''
                                                                                                              i''''''' ws
                                                                                                              s',
                                                                                                              op =
                                                                                                                  Aw8updateBit_unsafe ∧
                                                                                                                vs =
                                                                                                                    [Loc
                                                                                                                        v4004
                                                                                                                        lnum'''''''''',
                                                                                                                      Litv
                                                                                                                        (IntLit
                                                                                                                          i'''''''),
                                                                                                                      v'''] ∧
                                                                                                                  store_lookup
                                                                                                                        lnum''''''''''
                                                                                                                        s =
                                                                                                                      some
                                                                                                                        (W8array
                                                                                                                          ws) ∧
                                                                                                                    int_of_num
                                                                                                                          0 ≤
                                                                                                                        i''''''' ∧
                                                                                                                      i''''''' <
                                                                                                                          int_of_num
                                                                                                                            (8 *
                                                                                                                              LENGTH
                                                                                                                                ws) ∧
                                                                                                                        (v''' =
                                                                                                                              Boolv
                                                                                                                                True ∨
                                                                                                                            v''' =
                                                                                                                              Boolv
                                                                                                                                False) ∧
                                                                                                                          store_assign
                                                                                                                                lnum''''''''''
                                                                                                                                (W8array
                                                                                                                                  (LUPDATE
                                                                                                                                    (FCP_UPDATE
                                                                                                                                      (Num
                                                                                                                                          i''''''' %
                                                                                                                                        8)
                                                                                                                                      (v''' =
                                                                                                                                        Boolv
                                                                                                                                          True)
                                                                                                                                      (EL
                                                                                                                                        (Num
                                                                                                                                            i''''''' /
                                                                                                                                          8)
                                                                                                                                        ws))
                                                                                                                                    (Num
                                                                                                                                        i''''''' /
                                                                                                                                      8)
                                                                                                                                    ws))
                                                                                                                                s =
                                                                                                                              some
                                                                                                                                s' ∧
                                                                                                                            (s',
                                                                                                                                  t) =
                                                                                                                                st' ∧
                                                                                                                              v =
                                                                                                                                Rval
                                                                                                                                  (Conv
                                                                                                                                    none
                                                                                                                                    [])) ∨
                                                                                                            (∃ th_op,
                                                                                                                op =
                                                                                                                    ThunkOp
                                                                                                                      th_op ∧
                                                                                                                  semanticPrimitives.thunk_op
                                                                                                                      (s,
                                                                                                                        t)
                                                                                                                      th_op
                                                                                                                      vs =
                                                                                                                    some
                                                                                                                      (st',
                                                                                                                        v)) ∨
                                                                                                              (∃ x1 x2 xs
                                                                                                                  ys,
                                                                                                                  op =
                                                                                                                      ListAppend ∧
                                                                                                                    vs =
                                                                                                                        [x1,
                                                                                                                          x2] ∧
                                                                                                                      v_to_list
                                                                                                                            x1 =
                                                                                                                          some
                                                                                                                            xs ∧
                                                                                                                        v_to_list
                                                                                                                              x2 =
                                                                                                                            some
                                                                                                                              ys ∧
                                                                                                                          (s,
                                                                                                                                t) =
                                                                                                                              st' ∧
                                                                                                                            Rval
                                                                                                                                (list_to_v
                                                                                                                                  (APPEND
                                                                                                                                    xs
                                                                                                                                    ys)) =
                                                                                                                              v) ∨
                                                                                                                (∃ j
                                                                                                                    i'''''''''''''''',
                                                                                                                    op =
                                                                                                                        ConfigGC ∧
                                                                                                                      vs =
                                                                                                                          [Litv
                                                                                                                              (IntLit
                                                                                                                                i''''''''''''''''),
                                                                                                                            Litv
                                                                                                                              (IntLit
                                                                                                                                j)] ∧
                                                                                                                        (s,
                                                                                                                              t) =
                                                                                                                            st' ∧
                                                                                                                          v =
                                                                                                                            Rval
                                                                                                                              (Conv
                                                                                                                                none
                                                                                                                                [])) ∨
                                                                                                                  (∃
                                                                                                                      n'''''
                                                                                                                      v4196
                                                                                                                      lnum'''''''''''''''
                                                                                                                      conf
                                                                                                                      ws,
                                                                                                                      op =
                                                                                                                          FFI
                                                                                                                            n''''' ∧
                                                                                                                        vs =
                                                                                                                            [Litv
                                                                                                                                (StrLit
                                                                                                                                  conf),
                                                                                                                              Loc
                                                                                                                                v4196
                                                                                                                                lnum'''''''''''''''] ∧
                                                                                                                          store_lookup
                                                                                                                                lnum'''''''''''''''
                                                                                                                                s =
                                                                                                                              some
                                                                                                                                (W8array
                                                                                                                                  ws) ∧
                                                                                                                            (match
                                                                                                                                call_FFI
                                                                                                                                  t
                                                                                                                                  (ExtCall
                                                                                                                                    n''''')
                                                                                                                                  (MAP
                                                                                                                                    (n2w ∘
                                                                                                                                      ORD)
                                                                                                                                    (explode
                                                                                                                                      conf))
                                                                                                                                  ws with
                                                                                                                              |
                                                                                                                              .FFI_return
                                                                                                                                  t'
                                                                                                                                  ws' =>
                                                                                                                                (match
                                                                                                                                  store_assign
                                                                                                                                    lnum'''''''''''''''
                                                                                                                                    (W8array
                                                                                                                                      ws')
                                                                                                                                    s with
                                                                                                                                |
                                                                                                                                none =>
                                                                                                                                  none
                                                                                                                                |
                                                                                                                                some
                                                                                                                                    s' =>
                                                                                                                                  some
                                                                                                                                    ((s',
                                                                                                                                        t'),
                                                                                                                                      Rval
                                                                                                                                        (Conv
                                                                                                                                          none
                                                                                                                                          [])))
                                                                                                                              |
                                                                                                                              .FFI_final
                                                                                                                                  outcome =>
                                                                                                                                some
                                                                                                                                  ((s,
                                                                                                                                      t),
                                                                                                                                    Rerr
                                                                                                                                      (Rabort
                                                                                                                                        (Rffi_error
                                                                                                                                          outcome)))) =
                                                                                                                              some
                                                                                                                                (st',
                                                                                                                                  v)) ∨
                                                                                                                    ∃
                                                                                                                      v4247,
                                                                                                                      op =
                                                                                                                          Env_id ∧
                                                                                                                        vs =
                                                                                                                            [v4247] ∧
                                                                                                                          ((∃
                                                                                                                              gen'
                                                                                                                              id',
                                                                                                                              v4247 =
                                                                                                                                  Conv
                                                                                                                                    none
                                                                                                                                    [gen',
                                                                                                                                      id'] ∧
                                                                                                                                (s,
                                                                                                                                      t) =
                                                                                                                                    st' ∧
                                                                                                                                  Rval
                                                                                                                                      (Conv
                                                                                                                                        none
                                                                                                                                        [gen',
                                                                                                                                          id']) =
                                                                                                                                    v) ∨
                                                                                                                            ∃
                                                                                                                              env
                                                                                                                              gen
                                                                                                                              id,
                                                                                                                              v4247 =
                                                                                                                                  Env
                                                                                                                                    env
                                                                                                                                    (gen,
                                                                                                                                      id) ∧
                                                                                                                                (s,
                                                                                                                                      t) =
                                                                                                                                    st' ∧
                                                                                                                                  Rval
                                                                                                                                      (Conv
                                                                                                                                        none
                                                                                                                                        [nat_to_v
                                                                                                                                            gen,
                                                                                                                                          nat_to_v
                                                                                                                                            id]) =
                                                                                                                                    v)) := by
  replayed_by_kernel

/- HOL4: state_ok s ⇒ EVERY (ref_ok s) s.refs -/
theorem state_ok_refs_ok {α : Type} [Nonempty α] (s : state α) :
    state_ok s → EVERY (ref_ok s) (state.refs s) := by
  replayed

/- HOL4: s with <|refs := s.refs; ffi := s.ffi|> = s -/
theorem with_same_refs_and_ffi {α : Type} [Nonempty α] (s : state α) :
    { s with refs := state.refs s, ffi := state.ffi s } = s := by
  replayed

/- HOL4: state_ok s ⇒ v_ok s sub_exn_v -/
theorem v_ok_sub_exn {α : Type} [Nonempty α] (s : state α) : state_ok s → v_ok s sub_exn_v := by
  replayed

/- HOL4: state_ok s ⇒ v_ok s chr_exn_v -/
theorem v_ok_chr_exn {α : Type} [Nonempty α] (s : state α) : state_ok s → v_ok s chr_exn_v := by
  replayed

/- HOL4: state_ok s ⇒ v_ok s div_exn_v -/
theorem v_ok_div_exn {α : Type} [Nonempty α] (s : state α) : state_ok s → v_ok s div_exn_v := by
  replayed

/- HOL4: (state_ok (s with ptr_eq_oracle := p) ⇔ state_ok s) ∧ (env_ok (s with ptr_eq_oracle := p) env ⇔ env_ok s env) ∧
  (v_ok (s with ptr_eq_oracle := p) v ⇔ v_ok s v) -/
theorem ok_with_ptr_eq_oracle {α : Type} [Nonempty α] (p : Nat → Nat → Prop) (s : state α) (env : sem_env v) (v : semanticPrimitives.v) :
    state_ok { s with ptr_eq_oracle := p } = state_ok s ∧
      env_ok { s with ptr_eq_oracle := p } env = env_ok s env ∧ v_ok { s with ptr_eq_oracle := p } v = v_ok s v := by
  replayed

/- HOL4: state_ok s ⇒ v_ok s (Boolv b) -/
theorem v_ok_Boolv {α : Type} [Nonempty α] (s : state α) (b : Prop) : state_ok s → v_ok s (Boolv b) := by
  replayed

/- HOL4: do_app (s.refs,s.ffi) op vs = SOME ((refs,ffi),res) ∧ state_ok s ∧ EVERY (v_ok s) vs ∧ op ≠ Opapp ∧ op ≠ Eval ⇒
  (let t = s with <|refs := refs; ffi := ffi|> in state_ok t ∧ EVERY (ref_ok t) refs ∧ (∀v. res = Rval v ⇒ v_ok t v) ∧ ∀v. res = Rerr (Rraise v) ⇒ v_ok t v) -/
theorem do_app_ok {α : Type} [Nonempty α] (s : state α) (op : ast.op) (vs : List v) (refs : List (store_v v)) (ffi : ffi_state α) (res : result v v) :
    do_app (state.refs s, state.ffi s) op vs = some ((refs, ffi), res) ∧
        state_ok s ∧ EVERY (v_ok s) vs ∧ ¬op = Opapp ∧ ¬op = Eval →
      let t := { s with refs := refs, ffi := ffi };
      state_ok t ∧
        EVERY (ref_ok t) refs ∧ (∀ (v : v), res = Rval v → v_ok t v) ∧ ∀ (v : v), res = Rerr (Rraise v) → v_ok t v := by
  replayed_by_kernel

/- HOL4: do_app (s.refs,s.ffi) op vs = SOME ((refs,ffi),res) ∧ state_ok s ∧ EVERY (v_ok s) vs ∧ op ≠ Opapp ∧ op ≠ Eval ⇒
  state_ok (s with <|refs := refs; ffi := ffi|>) ∧ EVERY (ref_ok (s with <|refs := refs; ffi := ffi|>)) refs ∧
  (∀v. res = Rval v ⇒ v_ok (s with <|refs := refs; ffi := ffi|>) v) ∧
  ∀v. res = Rerr (Rraise v) ⇒ v_ok (s with <|refs := refs; ffi := ffi|>) v -/
theorem do_app_ok_2 {α : Type} [Nonempty α] (s : state α) (op : ast.op) (vs : List v) (refs : List (store_v v)) (ffi : ffi_state α) (res : result v v) :
    do_app (state.refs s, state.ffi s) op vs = some ((refs, ffi), res) ∧
        state_ok s ∧ EVERY (v_ok s) vs ∧ ¬op = Opapp ∧ ¬op = Eval →
      state_ok { s with refs := refs, ffi := ffi } ∧
        EVERY (ref_ok { s with refs := refs, ffi := ffi }) refs ∧
          (∀ (v : v), res = Rval v → v_ok { s with refs := refs, ffi := ffi } v) ∧
            ∀ (v : v), res = Rerr (Rraise v) → v_ok { s with refs := refs, ffi := ffi } v := by
  replayed

/- HOL4: state_ok s ∧ dest_thunk vs s.refs = IsThunk m v ∧ do_opapp [v; Conv NONE []] = SOME (env,e) ⇒
  state_ok (dec_clock s) ∧ env_ok (dec_clock s) env -/
theorem dest_thunk_ok {α : Type} [Nonempty α] (s : state α) (vs : List v) (m : thunk_mode) (v : semanticPrimitives.v) (env : sem_env semanticPrimitives.v) (e : exp) :
    state_ok s ∧ dest_thunk vs (state.refs s) = IsThunk m v ∧ do_opapp [v, Conv none []] = some (env, e) →
      state_ok (dec_clock s) ∧ env_ok (dec_clock s) env := by
  replayed

/- HOL4: ∀env' vs v.
    do_opapp vs = SOME (env',v) ⇔
    (∃v2 env'' n e. vs = [Closure env'' n e; v2] ∧ env' = env'' with v := nsBind n v2 env''.v ∧ v = e) ∨
    ∃v2 env'' funs n' n'' e.
      vs = [Recclosure env'' funs n'; v2] ∧ find_recfun n' funs = SOME (n'',e) ∧ ALL_DISTINCT (MAP (λ(f,x,e). f) funs) ∧
      env' = env'' with v := nsBind n'' v2 (build_rec_env funs env'' env''.v) ∧ v = e -/
theorem do_opapp_cases (env' : sem_env v) (vs : List v) (v : exp) :
    (do_opapp vs = some (env', v)) =
      ((∃ v2 env'' n e,
          vs = [Closure env'' n e, v2] ∧ env' = { env'' with v := «namespace».nsBind n v2 (sem_env.v env'') } ∧ v = e) ∨
        ∃ v2 env'' funs n' n'' e,
          vs = [Recclosure env'' funs n', v2] ∧
            find_recfun n' funs = some (n'', e) ∧
              ALL_DISTINCT (MAP (fun (f, (_, _)) => f) funs) ∧
                env' = { env'' with v := «namespace».nsBind n'' v2 (build_rec_env funs env'' (sem_env.v env'')) } ∧ v = e) := by
  replayed_by_kernel

/- HOL4: do_opapp vs = SOME (env,x) ∧ EVERY (v_ok s) vs ∧ state_ok s ⇒ env_ok s env -/
theorem do_opapp_update {α : Type} [Nonempty α] (vs : List v) (env : sem_env v) (x : exp) (s : state α) :
    do_opapp vs = some (env, x) ∧ EVERY (v_ok s) vs ∧ state_ok s → env_ok s env := by
  replayed

/- HOL4: state_ok s ∧ v_ok s v ∧ do_log lop v x = SOME (Val w) ⇒ v_ok s w -/
theorem v_ok_do_log {α : Type} [Nonempty α] (s : state α) (v : semanticPrimitives.v) (lop : ast.lop) (x : exp) (w : semanticPrimitives.v) :
    state_ok s ∧ v_ok s v ∧ do_log lop v x = some (Val w) → v_ok s w := by
  replayed

/- HOL4: state_ok s ⇒ v_ok s bind_exn_v -/
theorem v_ok_bind_exn {α : Type} [Nonempty α] (s : state α) : state_ok s → v_ok s bind_exn_v := by
  replayed

/- HOL4: pmatch env.c s.refs p v ws = Match env1 ∧ state_ok s ∧ env_ok s env ∧ v_ok s v ∧ EVERY (v_ok s) (MAP SND ws) ⇒
  EVERY (v_ok s) (MAP SND env1) -/
theorem pmatch_ok {α : Type} [Nonempty α] (env : sem_env v) (s : state α) (p : pat) (v : semanticPrimitives.v) (ws : List (mlstring × semanticPrimitives.v)) (env1 : List (mlstring × semanticPrimitives.v)) :
    pmatch (sem_env.c env) (state.refs s) p v ws = Match env1 ∧
        state_ok s ∧ env_ok s env ∧ v_ok s v ∧ EVERY (v_ok s) (MAP Prod.snd ws) →
      EVERY (v_ok s) (MAP Prod.snd env1) := by
  replayed

/- HOL4: env_ok s env ∧ state_ok s ∧ env_ok s env1 ⇒ env_ok s <|v := nsAppend env1.v env.v; c := nsAppend env1.c env.c|> -/
theorem env_ok_nsAppend {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (env1 : sem_env v) :
    env_ok s env ∧ state_ok s ∧ env_ok s env1 →
      env_ok s
        {
          v := «namespace».nsAppend (sem_env.v env1) (sem_env.v env),
          c := «namespace».nsAppend (sem_env.c env1) (sem_env.c env) : sem_env v } := by
  replayed

/- HOL4: state_ok s ∧ env_ok s env ⇒
  (let s' = s with next_type_stamp := extra + s.next_type_stamp in state_ok s' ∧ env_ok s' env) -/
theorem state_ok_with_next_type_stamp {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (extra : Nat) :
    state_ok s ∧ env_ok s env →
      let s' := { s with next_type_stamp := extra + state.next_type_stamp s };
      state_ok s' ∧ env_ok s' env := by
  replayed_by_kernel

/- HOL4: state_ok s ∧ env_ok s env ⇒
  (let s' = s with next_exn_stamp := extra + s.next_exn_stamp in state_ok s' ∧ env_ok s' env) -/
theorem state_ok_with_next_exn_stamp {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (extra : Nat) :
    state_ok s ∧ env_ok s env →
      let s' := { s with next_exn_stamp := extra + state.next_exn_stamp s };
      state_ok s' ∧ env_ok s' env := by
  replayed_by_kernel

/- HOL4: state_ok s ⇒ ∀env. declare_env s.eval_state env = NONE -/
theorem state_ok_declare_env {α : Type} [Nonempty α] (s : state α) :
    state_ok s → ∀ (env : sem_env v), declare_env (state.eval_state s) env = none := by
  replayed

/- HOL4: state_ok (init_state ffi with clock := ck) -/
theorem state_ok_init {α : Type} [Nonempty α] (ck : Nat) (ffi : ffi_state α) :
    state_ok { init_state ffi with clock := ck } := by
  replayed_by_kernel

/- HOL4: env_ok (init_state ffi with clock := ck) init_env -/
theorem env_ok_init {α : Type} [Nonempty α] (ck : Nat) (ffi : ffi_state α) :
    env_ok { init_state ffi with clock := ck } init_env := by
  replayed_by_kernel

/- HOL4: evaluate_decs (init_state ffi with clock := ck) init_env decs = (s,Rval env) ⇒
  ∃fr ft fe.
    fr = FUN_FMAP I (count (LENGTH s.refs)) ∧ ft = FUN_FMAP I (count s.next_type_stamp) ∧
    fe = FUN_FMAP I (count s.next_exn_stamp) ∧ state_rel (LENGTH s.refs) fr ft fe s s ∧
    env_rel fr ft fe (env +++ init_env) (env +++ init_env) -/
theorem evaluate_decs_init {α : Type} [Nonempty α] (ck : Nat) (ffi : ffi_state α) (decs : List dec) (s : state α) (env : sem_env v) :
    evaluate_decs { init_state ffi with clock := ck } init_env decs = (s, Rval env) →
      ∃ fr ft fe,
        fr = FUN_FMAP I (count (LENGTH (state.refs s))) ∧
          ft = FUN_FMAP I (count (state.next_type_stamp s)) ∧
            fe = FUN_FMAP I (count (state.next_exn_stamp s)) ∧
              state_rel (LENGTH (state.refs s)) fr ft fe s s ∧
                env_rel fr ft fe (extend_dec_env env init_env) (extend_dec_env env init_env) := by
  replayed_by_kernel

end evaluate_init
