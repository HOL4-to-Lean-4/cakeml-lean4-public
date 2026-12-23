import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.SemanticsSizes
import CakeML.Semantics.Namespace
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.AltSemantics.SmallStep
import CakeML.Semantics.FpSem
import CakeML.Prelude.Itree

noncomputable section
open Classical
namespace itree_semantics
open HOL ast ffi misc «namespace» semanticPrimitives mlstring
open smallStep (decl_ctxt exp_val_exn empty_dec_env lift_dec_env collapse_env)

/- HOL4: Datatype:
  app_result = Rval v | Rraise v
End -/
inductive app_result where
  | Rval : v → app_result
  | Rraise : v → app_result
  deriving Nonempty
export app_result (Rval Rraise)

/- HOL4: Overload flit[local] = “λw. Litv (Float64 w)” -/
abbrev flit (w : word64) := Litv (Float64 w)

/- HOL4: Definition thunk_op_def:
  thunk_op (s: v store_v list) th_op vs =
    case (th_op,vs) of
    | (AllocThunk m, [v]) =>
        (if bad_thunk_update m v s then NONE else
         let (s',n) = store_alloc (Thunk m v) s in
           SOME (s', Rval (Loc F n)))
    | (UpdateThunk m, [Loc F lnum; v]) =>
        (if bad_thunk_update m v s then NONE else
         case store_assign lnum (Thunk m v) s of
         | SOME s' => SOME (s', Rval (Conv NONE []))
         | NONE => NONE)
    | _ => NONE
End -/
def thunk_op (s : store v) (o : ast.thunk_op) (vs : List v) : Option (store v × app_result) :=
  match o, vs with
  | .AllocThunk m, [x] =>
    if bad_thunk_update m x s then none else
    let (s', n) := store_alloc (.Thunk m x) s
    some (s', .Rval (.Loc False n))
  | .UpdateThunk m, [.Loc b n, x] =>
    if b ∨ bad_thunk_update m x s then none else
    (store_assign n (.Thunk m x) s).map fun s' => (s', .Rval (.Conv none []))
  | _, _ => none

/- HOL4: Definition do_app_def:
  do_app s op vs = case (op, vs) of
      (ListAppend, [x1; x2]) => (
        case (v_to_list x1, v_to_list x2) of
          (SOME xs, SOME ys) => SOME (s, Rval (list_to_v (xs ++ ys)))
        | _ => NONE
      )
    | (Equality, [v1; v2]) =>
        (case do_eq v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME (s, Rval (Boolv b))
        )
    | (PolyCompare, [v1; v2]) =>
        (case do_compare v1 v2 of
            Cmp_type_error => NONE
          | Cmp_val result => SOME (s, Rval (Litv (IntLit result))))
    | (Arith a ty, vs) =>
        (if EVERY (check_type ty) vs then
           (case do_arith a ty vs of
            | SOME (INR res) => SOME (s, Rval res)
            | SOME (INL exn) => SOME (s, Rraise exn)
            | NONE           => NONE)
         else NONE)
    | (UnsafeIndexArith a, vs) =>
        (case do_unsafe_index_arith s a vs of
           SOME (INR res) => SOME (s, Rval res)
         | SOME (INL exn) => SOME (s, Rraise exn)
         | NONE => NONE)
    | (UnsafeIndexTest test, vs) =>
        (case do_unsafe_index_test s test vs of
           SOME result => SOME (s, Rval (Boolv result))
         | NONE => NONE)
    | (FromTo ty1 ty2, [v]) =>
        (if check_type ty1 v then
           (case do_conversion v ty1 ty2 of
            | SOME (INR res) => SOME (s, Rval res)
            | SOME (INL exn) => SOME (s, Rraise exn)
            | NONE           => NONE)
         else NONE)
    | (Test test test_ty, [v1; v2]) =>
        (case do_test test test_ty v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME (s, Rval (Boolv b))
        )
    | (Opassign, [Loc _ lnum; v]) =>
        (case store_assign lnum (Refv v) s of
            SOME s' => SOME (s', Rval (Conv NONE []))
          | NONE => NONE
        )
    | (Opref, [v]) =>
        let (s',n) = (store_alloc (Refv v) s) in
          SOME (s', Rval (Loc T n))
    | (Opderef, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (Refv v) => SOME (s,Rval v)
          | _ => NONE
        )
    | (Aw8alloc, [Litv (IntLit n); Litv (Word8 w)]) =>
        if n <( 0 : int) then
          SOME (s, Rraise sub_exn_v)
        else
          let (s',lnum) =
            (store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s)
          in
            SOME (s', Rval (Loc T lnum))
    | (Aw8sub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                SOME (s, Rraise sub_exn_v)
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    SOME (s, Rraise sub_exn_v)
                  else
                    SOME (s, Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8sub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    NONE
                  else
                    SOME (s, Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8ScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME (s, Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x = w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME (s, Rraise sub_exn_v)
          | _ => NONE
        )
    | (Aw8ScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME (s, Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x ≠ w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME (s, Rraise sub_exn_v)
          | _ => NONE
        )
    | (Aw8length, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (W8array ws) =>
              SOME (s,Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aw8update, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              SOME (s, Rraise sub_exn_v)
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  SOME (s, Rraise sub_exn_v)
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME (s', Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8update_unsafe, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  NONE
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME (s', Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8subBit, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME (s, Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else SOME (s, Rraise sub_exn_v)
        | _ => NONE
      )
    | (Aw8updateBit, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if ¬(v = Boolv T ∨ v = Boolv F) then NONE else
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME (s', Rval (Conv NONE []))
              )
            else SOME (s, Rraise sub_exn_v)
        | _ => NONE
      )
    | (Aw8subBit_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME (s, Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else NONE
        | _ => NONE
      )
    | (Aw8updateBit_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws ∧ (v = Boolv T ∨ v = Boolv F) then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME (s', Rval (Conv NONE []))
              )
            else NONE
        | _ => NONE
      )
    | (CopyStrStr, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len)]) =>
        SOME (s,
        (case copy_array (explode str,off) len NONE of
          NONE => Rraise sub_exn_v
        | SOME cs => Rval (Litv(StrLit(implode (cs))))
        ))
    | (CopyStrAw8, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (W8array ws) =>
            (case copy_array (explode str,off) len (SOME(ws_to_chars ws,dstoff)) of
              NONE => SOME (s, Rraise sub_exn_v)
            | SOME cs =>
              (case store_assign dst (W8array (chars_to_ws cs)) s of
                SOME s' =>  SOME (s', Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyAw8Str, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (W8array ws) =>
        SOME (s,
          (case copy_array (ws,off) len NONE of
            NONE => Rraise sub_exn_v
          | SOME ws => Rval (Litv(StrLit(implode(ws_to_chars ws))))
          ))
      | _ => NONE
      )
    | (CopyAw8Aw8, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (W8array ws), SOME (W8array ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME (s, Rraise sub_exn_v)
          | SOME ws =>
              (case store_assign dst (W8array ws) s of
                SOME s' => SOME (s', Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (CopyVecVec, [Vectorv vs;Litv(IntLit off);Litv(IntLit len)]) =>
        SOME (s,
        (case copy_array (vs,off) len NONE of
          NONE => Rraise sub_exn_v
        | SOME cs => Rval (Vectorv cs)
        ))
    | (CopyVecArr, [Vectorv vs;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (Varray ws) =>
            (case copy_array (vs,off) len (SOME(ws,dstoff)) of
              NONE => SOME (s, Rraise sub_exn_v)
            | SOME cs =>
              (case store_assign dst (Varray cs) s of
                SOME s' =>  SOME (s', Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyArrVec, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (Varray ws) =>
        SOME (s,
          (case copy_array (ws,off) len NONE of
            NONE => Rraise sub_exn_v
          | SOME ws => Rval (Vectorv ws)
          ))
      | _ => NONE
      )
    | (CopyArrArr, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (Varray ws), SOME (Varray ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME (s, Rraise sub_exn_v)
          | SOME ws =>
              (case store_assign dst (Varray ws) s of
                SOME s' => SOME (s', Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (XorAw8Str_unsafe, [Loc _ dst; Litv (StrLit str_arg)]) =>
        (case store_lookup dst s of
          SOME (W8array bs) =>
            (case xor_bytes (MAP (n2w o ORD) (explode str_arg)) bs of
             | NONE => NONE
             | SOME new_bs =>
                case store_assign dst (W8array new_bs) s of
                | NONE => NONE
                | SOME s' => SOME (s', Rval (Conv NONE [])))
        | _ => NONE
        )
    | (Implode, [v]) =>
          (case v_to_char_list v of
            SOME ls =>
              SOME (s, Rval (Litv (StrLit (implode ls))))
          | NONE => NONE
          )
    | (Explode, [v]) =>
          (case v of
            Litv (StrLit str) =>
              SOME (s, Rval (list_to_v (MAP (\ c .  Litv (Char c)) (explode str))))
          | _ => NONE
          )
    | (Strsub, [Litv (StrLit str); Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME (s, Rraise sub_exn_v)
        else
          let n = (Num (ABS (I i))) in
            if n >= strlen str then
              SOME (s, Rraise sub_exn_v)
            else
              SOME (s, Rval (Litv (Char (EL n (explode str)))))
    | (Strsub_unsafe, [Litv (StrLit str); Litv (IntLit i)]) =>
        if 0 ≤ i ∧ Num i < strlen str then
          SOME (s, Rval (Litv (Char (EL (Num i) (explode str)))))
        else
          NONE
    | (StrScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME (s, Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME (s, Rraise sub_exn_v)
    | (StrScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME (s, Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME (s, Rraise sub_exn_v)
    | (Strlen, [Litv (StrLit str)]) =>
        SOME (s, Rval (Litv(IntLit(int_of_num(strlen str)))))
    | (Strcat, [v]) =>
        (case v_to_list v of
          SOME vs =>
            (case vs_to_string vs of
              SOME str =>
                SOME (s, Rval (Litv(StrLit str)))
            | _ => NONE
            )
        | _ => NONE
        )
    | (VfromList, [v]) =>
          (case v_to_list v of
              SOME vs =>
                SOME (s, Rval (Vectorv vs))
            | NONE => NONE
          )
    | (Vsub, [Vectorv vs; Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME (s, Rraise sub_exn_v)
        else
          let n = (Num (ABS (I i))) in
            if n >= LENGTH vs then
              SOME (s, Rraise sub_exn_v)
            else
              SOME (s, Rval (EL n vs))
    | (Vsub_unsafe, [Vectorv vs; Litv (IntLit i)]) =>
        if 0 ≤ i ∧ Num i < LENGTH vs then
          SOME (s, Rval (EL (Num i) vs))
        else
          NONE
    | (Vlength, [Vectorv vs]) =>
        SOME (s, Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
    | (Aalloc, [Litv (IntLit n); v]) =>
        if n <( 0 : int) then
          SOME (s, Rraise sub_exn_v)
        else
          let (s',lnum) =
            (store_alloc (Varray (REPLICATE (Num (ABS (I n))) v)) s)
          in
            SOME (s', Rval (Loc T lnum))
    | (AallocEmpty, [Conv NONE []]) =>
        let (s',lnum) = (store_alloc (Varray []) s) in
          SOME (s', Rval (Loc T lnum))
    | (AallocFixed, vs) =>
        let (s',lnum) =
          (store_alloc (Varray vs) s)
        in
          SOME (s', Rval (Loc T lnum))
    | (Asub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                SOME (s, Rraise sub_exn_v)
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    SOME (s, Rraise sub_exn_v)
                  else
                    SOME (s, Rval (EL n vs))
          | _ => NONE
        )
    | (Asub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    NONE
                  else
                    SOME (s, Rval (EL n vs))
          | _ => NONE
        )
    | (Alength, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (Varray ws) =>
              SOME (s,Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aupdate, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              SOME (s, Rraise sub_exn_v)
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  SOME (s, Rraise sub_exn_v)
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME (s', Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aupdate_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  NONE
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME (s', Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (ConfigGC, [Litv (IntLit i); Litv (IntLit j)]) =>
        SOME (s, Rval (Conv NONE []))
    | (Env_id, [Env env (gen, id)]) => SOME (s,
            Rval (Conv NONE [nat_to_v gen; nat_to_v id]))
    | (Env_id, [Conv NONE [gen; id]]) => SOME (s,
            Rval (Conv NONE [gen; id]))
    | (ThunkOp th_op, vs) => thunk_op s th_op vs
    | _ => NONE
End -/
def do_app (s : store v) (o : ast.op) (vs : List v) : Option (store v × app_result) :=
  match o, vs with
  | ListAppend, [x1, x2] =>
    match v_to_list x1, v_to_list x2 with
    | some xs, some ys => some (s, .Rval (list_to_v (xs ++ ys)))
    | _, _ => none
  | Equality, [v1, v2] =>
    match do_eq v1 v2 with
    | Eq_type_error => none
    | Eq_val b => some (s, .Rval (Boolv b))
  | PolyCompare, [v1, v2] =>
    match do_compare v1 v2 with
    | Cmp_type_error => none
    | Cmp_val n => some (s, .Rval (Litv (IntLit n)))
  | Arith a ty, vs =>
    if EVERY (check_type ty) vs then
      match do_arith a ty vs with
      | some (Sum.inr res) => some (s, .Rval res)
      | some (Sum.inl exn) => some (s, .Rraise exn)
      | none => none
    else none
  | UnsafeIndexArith a, vs =>
    match do_unsafe_index_arith s a vs with
    | some (Sum.inr res) => some (s, .Rval res)
    | some (Sum.inl exn) => some (s, .Rraise exn)
    | none => none
  | UnsafeIndexTest tst, vs =>
    match do_unsafe_index_test s tst vs with
    | some res => some (s, .Rval (Boolv res))
    | none => none
  | FromTo ty1 ty2, [x] =>
    if check_type ty1 x then
      match do_conversion x ty1 ty2 with
      | some (Sum.inr res) => some (s, .Rval res)
      | some (Sum.inl exn) => some (s, .Rraise exn)
      | none => none
    else none
  | Test tst test_ty, [v1, v2] =>
    match do_test tst test_ty v1 v2 with
    | Eq_type_error => none
    | Eq_val b => some (s, .Rval (Boolv b))
  | Opassign, [Loc _ lnum, x] =>
    match store_assign lnum (Refv x) s with
    | some s' => some (s', .Rval (Conv none []))
    | none => none
  | Opref, [x] =>
    let (s', n) := store_alloc (Refv x) s
    some (s', .Rval (Loc True n))
  | Opderef, [Loc _ n] =>
    match store_lookup n s with
    | some (Refv x) => some (s, .Rval x)
    | _ => none
  | Aw8alloc, [Litv (IntLit n), Litv (Word8 w)] =>
    if n < (0 : Int) then some (s, .Rraise sub_exn_v)
    else
      let (s', lnum) := store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s
      some (s', .Rval (Loc True lnum))
  | Aw8sub, [Loc _ lnum, Litv (IntLit i)] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if i < (0 : Int) then some (s, .Rraise sub_exn_v)
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH ws then some (s, .Rraise sub_exn_v)
        else some (s, .Rval (Litv (Word8 (EL n ws))))
    | _ => none
  | Aw8sub_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if i < (0 : Int) then none
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH ws then none
        else some (s, .Rval (Litv (Word8 (EL n ws))))
    | _ => none
  | Aw8ScanEq, [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc _ lnum] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) then
        some (s, .Rval (Litv (IntLit
          ((if Num «end» ≤ Num start then Num «end» else Num start +
            LENGTH (SPLITP (fun x => x = w) (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))))
      else some (s, .Rraise sub_exn_v)
    | _ => none
  | Aw8ScanNeq, [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc _ lnum] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) then
        some (s, .Rval (Litv (IntLit
          ((if Num «end» ≤ Num start then Num «end» else Num start +
            LENGTH (SPLITP (fun x => x ≠ w) (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))))
      else some (s, .Rraise sub_exn_v)
    | _ => none
  | Aw8length, [Loc _ n] =>
    match store_lookup n s with
    | some (W8array ws) => some (s, .Rval (Litv (IntLit (int_of_num (LENGTH ws)))))
    | _ => none
  | Aw8update, [Loc _ lnum, Litv (IntLit i), Litv (Word8 w)] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if i < (0 : Int) then some (s, .Rraise sub_exn_v)
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH ws then some (s, .Rraise sub_exn_v)
        else
          match store_assign lnum (W8array (LUPDATE w n ws)) s with
          | none => none
          | some s' => some (s', .Rval (Conv none []))
    | _ => none
  | Aw8update_unsafe, [Loc _ lnum, Litv (IntLit i), Litv (Word8 w)] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if i < (0 : Int) then none
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH ws then none
        else
          match store_assign lnum (W8array (LUPDATE w n ws)) s with
          | none => none
          | some s' => some (s', .Rval (Conv none []))
    | _ => none
  | Aw8subBit, [Loc _ lnum, Litv (IntLit i)] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
        some (s, .Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8))))
      else some (s, .Rraise sub_exn_v)
    | _ => none
  | Aw8updateBit, [Loc _ lnum, Litv (IntLit i), x] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if ¬ (x = Boolv True ∨ x = Boolv False) then none
      else if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
        match store_assign lnum
            (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws))
              (Num i / 8) ws)) s with
        | none => none
        | some s' => some (s', .Rval (Conv none []))
      else some (s, .Rraise sub_exn_v)
    | _ => none
  | Aw8subBit_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
        some (s, .Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8))))
      else none
    | _ => none
  | Aw8updateBit_unsafe, [Loc _ lnum, Litv (IntLit i), x] =>
    match store_lookup lnum s with
    | some (W8array ws) =>
      if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) ∧ (x = Boolv True ∨ x = Boolv False) then
        match store_assign lnum
            (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws))
              (Num i / 8) ws)) s with
        | none => none
        | some s' => some (s', .Rval (Conv none []))
      else none
    | _ => none
  | CopyStrStr, [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] =>
    some (s,
      match copy_array (explode str, off) len none with
      | none => .Rraise sub_exn_v
      | some cs => .Rval (Litv (StrLit (implode cs))))
  | CopyStrAw8, [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
    match store_lookup dst s with
    | some (W8array ws) =>
      match copy_array (explode str, off) len (some (ws_to_chars ws, dstoff)) with
      | none => some (s, .Rraise sub_exn_v)
      | some cs =>
        match store_assign dst (W8array (chars_to_ws cs)) s with
        | some s' => some (s', .Rval (Conv none []))
        | _ => none
    | _ => none
  | CopyAw8Str, [Loc _ src, Litv (IntLit off), Litv (IntLit len)] =>
    match store_lookup src s with
    | some (W8array ws) =>
      some (s,
        match copy_array (ws, off) len none with
        | none => .Rraise sub_exn_v
        | some ws => .Rval (Litv (StrLit (implode (ws_to_chars ws)))))
    | _ => none
  | CopyAw8Aw8, [Loc _ src, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
    match store_lookup src s, store_lookup dst s with
    | some (W8array ws), some (W8array ds) =>
      match copy_array (ws, off) len (some (ds, dstoff)) with
      | none => some (s, .Rraise sub_exn_v)
      | some ws =>
        match store_assign dst (W8array ws) s with
        | some s' => some (s', .Rval (Conv none []))
        | _ => none
    | _, _ => none
  | CopyVecVec, [Vectorv vs, Litv (IntLit off), Litv (IntLit len)] =>
    some (s,
      match copy_array (vs, off) len none with
      | none => .Rraise sub_exn_v
      | some cs => .Rval (Vectorv cs))
  | CopyVecArr, [Vectorv vs, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
    match store_lookup dst s with
    | some (Varray ws) =>
      match copy_array (vs, off) len (some (ws, dstoff)) with
      | none => some (s, .Rraise sub_exn_v)
      | some cs =>
        match store_assign dst (Varray cs) s with
        | some s' => some (s', .Rval (Conv none []))
        | _ => none
    | _ => none
  | CopyArrVec, [Loc _ src, Litv (IntLit off), Litv (IntLit len)] =>
    match store_lookup src s with
    | some (Varray ws) =>
      some (s,
        match copy_array (ws, off) len none with
        | none => .Rraise sub_exn_v
        | some ws => .Rval (Vectorv ws))
    | _ => none
  | CopyArrArr, [Loc _ src, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
    match store_lookup src s, store_lookup dst s with
    | some (Varray ws), some (Varray ds) =>
      match copy_array (ws, off) len (some (ds, dstoff)) with
      | none => some (s, .Rraise sub_exn_v)
      | some ws =>
        match store_assign dst (Varray ws) s with
        | some s' => some (s', .Rval (Conv none []))
        | _ => none
    | _, _ => none
  | XorAw8Str_unsafe, [Loc _ dst, Litv (StrLit str_arg)] =>
    match store_lookup dst s with
    | some (W8array bs) =>
      match xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs with
      | none => none
      | some new_bs =>
        match store_assign dst (W8array new_bs) s with
        | none => none
        | some s' => some (s', .Rval (Conv none []))
    | _ => none
  | Implode, [x] =>
    match v_to_char_list x with
    | some ls => some (s, .Rval (Litv (StrLit (implode ls))))
    | none => none
  | Explode, [x] =>
    match x with
    | Litv (StrLit str) => some (s, .Rval (list_to_v (MAP (fun c => Litv (.Char c)) (explode str))))
    | _ => none
  | Strsub, [Litv (StrLit str), Litv (IntLit i)] =>
    if i < (0 : Int) then some (s, .Rraise sub_exn_v)
    else
      let n := Num (ABS (I i))
      if n ≥ strlen str then some (s, .Rraise sub_exn_v)
      else some (s, .Rval (Litv (.Char (EL n (explode str)))))
  | Strsub_unsafe, [Litv (StrLit str), Litv (IntLit i)] =>
    if (0 : Int) ≤ i ∧ Num i < strlen str then
      some (s, .Rval (Litv (.Char (EL (Num i) (explode str)))))
    else none
  | StrScanEq, [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] =>
    if 0 ≤ start ∧ start ≤ (strlen str : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (strlen str : Int) then
      some (s, .Rval (Litv (IntLit (scan_eq (Num start) (Num «end») c str : Int))))
    else some (s, .Rraise sub_exn_v)
  | StrScanNeq, [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] =>
    if 0 ≤ start ∧ start ≤ (strlen str : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (strlen str : Int) then
      some (s, .Rval (Litv (IntLit (scan_neq (Num start) (Num «end») c str : Int))))
    else some (s, .Rraise sub_exn_v)
  | Strlen, [Litv (StrLit str)] => some (s, .Rval (Litv (IntLit (int_of_num (strlen str)))))
  | Strcat, [x] =>
    match v_to_list x with
    | some vs =>
      match vs_to_string vs with
      | some str => some (s, .Rval (Litv (StrLit str)))
      | _ => none
    | _ => none
  | VfromList, [x] =>
    match v_to_list x with
    | some vs => some (s, .Rval (Vectorv vs))
    | none => none
  | Vsub, [Vectorv vs, Litv (IntLit i)] =>
    if i < (0 : Int) then some (s, .Rraise sub_exn_v)
    else
      let n := Num (ABS (I i))
      if n ≥ LENGTH vs then some (s, .Rraise sub_exn_v)
      else some (s, .Rval (EL n vs))
  | Vsub_unsafe, [Vectorv vs, Litv (IntLit i)] =>
    if (0 : Int) ≤ i ∧ Num i < LENGTH vs then some (s, .Rval (EL (Num i) vs))
    else none
  | Vlength, [Vectorv vs] => some (s, .Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
  | Aalloc, [Litv (IntLit n), x] =>
    if n < (0 : Int) then some (s, .Rraise sub_exn_v)
    else
      let (s', lnum) := store_alloc (Varray (REPLICATE (Num (ABS (I n))) x)) s
      some (s', .Rval (Loc True lnum))
  | AallocEmpty, [Conv none []] =>
    let (s', lnum) := store_alloc (Varray []) s
    some (s', .Rval (Loc True lnum))
  | AallocFixed, vs =>
    let (s', lnum) := store_alloc (Varray vs) s
    some (s', .Rval (Loc True lnum))
  | Asub, [Loc _ lnum, Litv (IntLit i)] =>
    match store_lookup lnum s with
    | some (Varray vs) =>
      if i < (0 : Int) then some (s, .Rraise sub_exn_v)
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH vs then some (s, .Rraise sub_exn_v)
        else some (s, .Rval (EL n vs))
    | _ => none
  | Asub_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
    match store_lookup lnum s with
    | some (Varray vs) =>
      if i < (0 : Int) then none
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH vs then none
        else some (s, .Rval (EL n vs))
    | _ => none
  | Alength, [Loc _ n] =>
    match store_lookup n s with
    | some (Varray ws) => some (s, .Rval (Litv (IntLit (int_of_num (LENGTH ws)))))
    | _ => none
  | Aupdate, [Loc _ lnum, Litv (IntLit i), x] =>
    match store_lookup lnum s with
    | some (Varray vs) =>
      if i < (0 : Int) then some (s, .Rraise sub_exn_v)
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH vs then some (s, .Rraise sub_exn_v)
        else
          match store_assign lnum (Varray (LUPDATE x n vs)) s with
          | none => none
          | some s' => some (s', .Rval (Conv none []))
    | _ => none
  | Aupdate_unsafe, [Loc _ lnum, Litv (IntLit i), x] =>
    match store_lookup lnum s with
    | some (Varray vs) =>
      if i < (0 : Int) then none
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH vs then none
        else
          match store_assign lnum (Varray (LUPDATE x n vs)) s with
          | none => none
          | some s' => some (s', .Rval (Conv none []))
    | _ => none
  | ConfigGC, [Litv (IntLit _), Litv (IntLit _)] => some (s, .Rval (Conv none []))
  | Env_id, [Env _ (gen, i)] => some (s, .Rval (Conv none [nat_to_v gen, nat_to_v i]))
  | Env_id, [Conv none [gen, i]] => some (s, .Rval (Conv none [gen, i]))
  | ThunkOp th_op, vs => itree_semantics.thunk_op s th_op vs
  | _, _ => none

/- HOL4: Datatype:
  ctxt_frame = Craise
             | Chandle ((pat # exp) list)
             | Capp op (v list) (exp list)
             | Cforce num
             | Clog lop exp
             | Cif exp exp
             | Cmat_check ((pat # exp) list) v
             | Cmat ((pat # exp) list) v
             | Clet (varN option) exp
             | Ccon (((modN, conN) id) option) (v list) (exp list)
             | Ctannot ast_t
             | Clannot locs
             | Cassert shape_assert
End -/
inductive ctxt_frame where
  | Craise : ctxt_frame
  | Chandle : List (pat × exp) → ctxt_frame
  | Capp : ast.op → List v → List exp → ctxt_frame
  | Cforce : Nat → ctxt_frame
  | Clog : lop → exp → ctxt_frame
  | Cif : exp → exp → ctxt_frame
  | Cmat_check : List (pat × exp) → v → ctxt_frame
  | Cmat : List (pat × exp) → v → ctxt_frame
  | Clet : Option varN → exp → ctxt_frame
  | Ccon : Option («namespace».id modN conN) → List v → List exp → ctxt_frame
  | Ctannot : ast_t → ctxt_frame
  | Clannot : ast.locs → ctxt_frame
  | Cassert : shape_assert → ctxt_frame
  deriving Nonempty
export ctxt_frame (Craise Chandle Capp Cforce Clog Cif Cmat_check Cmat Clet Ccon Ctannot Clannot Cassert)

/- HOL4: Type "ctxt"[pp] = ``:ctxt_frame # v sem_env``; -/
abbrev ctxt := ctxt_frame × sem_env v

/- HOL4: Type "expr_store"[pp] = ``:v store # (num -> num -> bool)``; -/
abbrev expr_store := store v × (Nat → Nat → Prop)

/- HOL4: Type "small_state"[pp] = ``:v sem_env # expr_store # exp_val_exn # ctxt list``; -/
abbrev small_state := sem_env v × expr_store × exp_val_exn × List ctxt

/- HOL4: Datatype:
  estep_result = Estep small_state
               | Effi ffiname (word8 list) (word8 list) num
                        (v sem_env) expr_store (ctxt list)
               | Edone
               | Etype_error
End -/
inductive estep_result where
  | Estep : small_state → estep_result
  | Effi : ffiname → List word8 → List word8 → Nat → sem_env v → expr_store → List ctxt → estep_result
  | Edone | Etype_error
  deriving Nonempty
export estep_result (Estep Effi Edone Etype_error)

/- HOL4: Definition push_def:
  push env s e c cs : estep_result = Estep (env, s, Exp e, (c,env)::cs)
End -/
def push (env : sem_env v) (s : expr_store) (e : exp) (frame : ctxt_frame) (cs : List ctxt) : estep_result :=
  .Estep (env, s, .Exp e, (frame, env) :: cs)

/- HOL4: Definition return_def:
  return env s v c : estep_result = Estep (env, s, Val v, c)
End -/
def «return» (env : sem_env v) (s : expr_store) (val : v) (c : List ctxt) : estep_result :=
  .Estep (env, s, .Val val, c)

/- HOL4: Definition application_def:
  application op env s vs c : estep_result =
   if op = Opapp then
       (case do_opapp vs of
          SOME (env,e) => (Estep (env, s, Exp e, c):estep_result)
        | NONE => Etype_error)
   else if op = ThunkOp ForceThunk then
      (case vs of
         [Loc b n] => (
            case dest_thunk [Loc b n] (FST s) of
            | BadRef => Etype_error
            | NotThunk => Etype_error
            | IsThunk Evaluated v => return env s v c
            | IsThunk NotEvaluated f =>
                return env s f
                  ((Capp Opapp [Conv NONE []] [], env)::(Cforce n, env)::c))
        | _ => Etype_error)
   else if op = PtrEq then
       (case vs of
          [v1; v2] =>
            (case do_eq v1 v2 of
               Eq_type_error => Etype_error
             | Eq_val b =>
                 let po = SND s in
                 return env (FST s, (0 =+ shift_seq 1 (po 0)) po)
                   (Boolv (b ∧ po 0 0)) c)
        | _ => Etype_error)
   else
       case op of
       | FFI n => (
         case vs of
           [Litv (StrLit conf); Loc _ lnum] => (
           case store_lookup lnum (FST s) of
             SOME (W8array ws) =>
               if n = «» then Estep (env, s, Val $ Conv NONE [], c)
               else Effi (ExtCall n)
                         (MAP (λc. n2w $ ORD c) (explode conf))
                         ws lnum env s c
           | _ => Etype_error)
         | _ => Etype_error)
       | _ =>
           (case do_app (FST s) op vs of
              SOME (s', Rraise v) => Estep (env, s, Exn v,c)
              | SOME (s', Rval v) => return env (s', SND s) v c
              | NONE => Etype_error )
End -/
def application (op : ast.op) (env : sem_env v) (s : expr_store) (vs : List v) (c : List ctxt) : estep_result :=
  match op with
  | .Opapp => match do_opapp vs with
    | some (env', e) => .Estep (env', s, .Exp e, c)
    | none => .Etype_error
  | .ThunkOp .ForceThunk => match vs with
    | [.Loc b n] => match dest_thunk [.Loc b n] s.1 with
      | .IsThunk .Evaluated val => «return» env s val c
      | .IsThunk .NotEvaluated f =>
        «return» env s f ((.Capp Opapp [Conv none []] [], env) :: (.Cforce n, env) :: c)
      | _ => .Etype_error
    | _ => .Etype_error
  | .PtrEq => match vs with
    | [x, y] => match do_eq x y with
      | .Eq_type_error => .Etype_error
      | .Eq_val b =>
        let po := s.2
        «return» env (s.1, UPDATE 0 (shift_seq 1 (po 0)) po) (Boolv (b ∧ po 0 0)) c
    | _ => .Etype_error
  | .FFI n => match vs with
    | [.Litv (.StrLit conf), .Loc _ k] => match store_lookup k s.1 with
      | some (.W8array ws) =>
        if n = mlit "" then .Estep (env, s, .Val (.Conv none []), c)
        else .Effi (.ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws k env s c
      | _ => .Etype_error
    | _ => .Etype_error
  | _ => match itree_semantics.do_app s.1 op vs with
    | some (_, .Rraise x) => .Estep (env, s, .Exn x, c)
    | some (refs, .Rval x) => «return» env (refs, s.2) x c
    | none => .Etype_error

/- HOL4: Definition continue_def:
  continue s v [] : estep_result = Edone ∧
  continue s v ((Craise, env)::cs) = Estep (env, s, Exn v, cs) ∧
  continue s v ((Chandle pes, env)::c) = return env s v c ∧
  continue s v ((Capp op vs [], env) :: c) = application op env s (v::vs) c ∧
  continue s v ((Capp op vs (e::es), env) :: c) = push env s e (Capp op (v::vs) es) c ∧
  continue s v ((Cforce n, env) :: c) = (
    case dest_thunk [v] (FST s) of
    | BadRef => Etype_error
    | NotThunk => (
        case store_assign n (Thunk Evaluated v) (FST s) of
        | SOME s' => return env (s', SND s) v c
        | NONE => Etype_error)
    | IsThunk v3 v4 => Etype_error) ∧
  continue s v ((Clog l e, env) :: c) = (
    case do_log l v e of
      SOME (Exp e) => Estep (env, s, Exp e, c)
    | SOME (Val v) => return env s v c
    | NONE => Etype_error) ∧
  continue s v ((Cif e1 e2, env) :: c) = (
    case do_if v e1 e2 of
      SOME e => Estep (env, s, Exp e, c)
    | NONE => Etype_error) ∧
  continue s v ((Cmat_check pes err_v, env) :: c) = (
    if can_pmatch_all env.c (FST s) (MAP FST pes) v then
      Estep (env, s, Val v, (Cmat pes err_v, env)::c)
    else Etype_error) ∧
  continue s v ((Cmat [] err_v, env) :: c) =
    Estep (env, s, Exn err_v, c) ∧
  continue s v ((Cmat ((p,e)::pes) err_v, env) :: c) = (
    if ALL_DISTINCT (pat_bindings p) then (
      case pmatch env.c (FST s) p v [] of
        Match_type_error => Etype_error
      | No_match => Estep (env, s, Val v, (Cmat pes err_v, env)::c)
      | Match env' =>
          Estep (
            env with <| v := nsAppend (alist_to_ns env') env.v |>, s, Exp e, c))
    else Etype_error ) ∧
  continue s v ((Clet n e, env) :: c) =
    Estep (env with <| v := nsOptBind n v env.v |>, s, Exp e, c) ∧
  continue s v ((Ccon n vs [], env) :: c) = (
    if do_con_check env.c n (LENGTH vs + 1n) then (
      case build_conv env.c n (v::vs) of
        NONE => Etype_error
      | SOME v => return env s v c)
    else Etype_error ) ∧
  continue s v ((Ccon n vs (e::es), env) :: c) = (
    if do_con_check env.c n (LENGTH vs + 1n + 1n + LENGTH es) then
      push env s e (Ccon n (v::vs) es) c
    else Etype_error ) ∧
  continue s v ((Ctannot t, env) :: c) = return env s v c ∧
  continue s v ((Clannot l, env) :: c) = return env s v c ∧
  continue s v ((Cassert sa, env) :: c) = (
    if check_shape env.c sa v then return env s v c
    else Etype_error)
End -/
def «continue» (s : expr_store) (val : v) : List ctxt → estep_result
  | [] => .Edone
  | (frame, env) :: c => match frame with
    | .Craise => .Estep (env, s, .Exn val, c)
    | .Chandle _ => «return» env s val c
    | .Capp op vs [] => application op env s (val :: vs) c
    | .Capp op vs (e :: es) => push env s e (.Capp op (val :: vs) es) c
    | .Cforce n => match dest_thunk [val] s.1 with
      | .NotThunk => match store_assign n (.Thunk .Evaluated val) s.1 with
        | some refs => «return» env (refs, s.2) val c
        | none => .Etype_error
      | _ => .Etype_error
    | .Clog l e => match do_log l val e with
      | some (.Exp e') => .Estep (env, s, .Exp e', c)
      | some (.Val v') => «return» env s v' c
      | none => .Etype_error
    | .Cif e1 e2 => match do_if val e1 e2 with
      | some e => .Estep (env, s, .Exp e, c)
      | none => .Etype_error
    | .Cmat_check pes err =>
      if can_pmatch_all env.c s.1 (pes.map Prod.fst) val then
        .Estep (env, s, .Val val, (.Cmat pes err, env) :: c)
      else .Etype_error
    | .Cmat [] err => .Estep (env, s, .Exn err, c)
    | .Cmat ((p, e) :: pes) err =>
      if ALL_DISTINCT (pat_bindings p) then
        match pmatch env.c s.1 p val [] with
        | .Match_type_error => .Etype_error
        | .No_match => .Estep (env, s, .Val val, (.Cmat pes err, env) :: c)
        | .Match bs => .Estep ({env with v := nsAppend (alist_to_ns bs) env.v}, s, .Exp e, c)
      else .Etype_error
    | .Clet n e => .Estep ({env with v := nsOptBind n val env.v}, s, .Exp e, c)
    | .Ccon n vs [] =>
      if do_con_check env.c n (vs.length + 1) then
        match build_conv env.c n (val :: vs) with
        | none => .Etype_error
        | some v' => «return» env s v' c
      else .Etype_error
    | .Ccon n vs (e :: es) =>
      if do_con_check env.c n (vs.length + 1 + 1 + es.length) then push env s e (.Ccon n (val :: vs) es) c
      else .Etype_error
    | .Ctannot _ | .Clannot _ => «return» env s val c
    | .Cassert sa => if check_shape env.c sa val then «return» env s val c else .Etype_error

/- HOL4: Definition exn_continue_def:
  exn_continue env s v [] = Edone ∧
  exn_continue env s v ((Chandle pes, env') :: c) =
    return env s v ((Cmat_check pes v, env') :: c) ∧
  exn_continue env s v (_ :: c) = Estep (env, s, Exn v, c)
End -/
def exn_continue (env : sem_env v) (s : expr_store) (x : v) : List ctxt → estep_result
  | [] => .Edone
  | (.Chandle pes, env') :: rest => «return» env s x ((.Cmat_check pes x, env') :: rest)
  | _ :: rest => .Estep (env, s, .Exn x, rest)

/- HOL4: Definition estep_def:
  estep (env, s, Val v, c) : estep_result = continue s v c ∧
  estep (env, s, Exp $ Lit l, c) = return env s (Litv l) c ∧
  estep (env, s, Exp $ Raise e, c) = push env s e Craise c ∧
  estep (env, s, Exp $ Handle e pes, c) = push env s e (Chandle pes) c ∧
  estep (env, s, Exp $ Con n es, c) = (
    if do_con_check env.c n (LENGTH es) then (
      case REVERSE es of
        [] => (
          case build_conv env.c n [] of
            NONE => Etype_error
          | SOME v => return env s v c)
      | e::es => push env s e (Ccon n [] es) c)
    else Etype_error) ∧
  estep (env, s, Exp $ Var n, c) = (
    case nsLookup env.v n of
      NONE => Etype_error
    | SOME v => return env s v c) ∧
  estep (env, s, Exp $ Fun n e, c) = return env s (Closure env n e) c ∧
  estep (env, s, Exp $ App op es, c) = (
    case REVERSE es of
      [] => application op env s [] c
    | (e::es) => push env s e (Capp op [] es) c) ∧
  estep (env, s, Exp $ Log l e1 e2, c) = push env s e1 (Clog l e2) c ∧
  estep (env, s, Exp $ If e1 e2 e3, c) = push env s e1 (Cif e2 e3) c ∧
  estep (env, s, Exp $ Mat e pes, c) = push env s e (Cmat_check pes bind_exn_v) c ∧
  estep (env, s, Exp $ Let n e1 e2, c) = push env s e1 (Clet n e2) c ∧
  estep (env, s, Exp $ Letrec funs e, c) = (
    if ¬ALL_DISTINCT (MAP FST funs) then Etype_error
    else Estep (env with <| v := build_rec_env funs env env.v |>, s, Exp e, c)) ∧
  estep (env, s, Exp $ Tannot e t, c) = push env s e (Ctannot t) c ∧
  estep (env, s, Exp $ Lannot e l, c) = push env s e (Clannot l) c ∧
  estep (env, s, Exp $ Assert e sa, c) = push env s e (Cassert sa) c ∧
  estep (env, s, Exp $ Open path e, c) = (
    case open_dec_env path env of
      NONE => Etype_error
    | SOME opened => Estep (extend_dec_env opened env, s, Exp e, c)) ∧
  estep (env, s, Exn v, c) = exn_continue env s v c
End -/
def estep : small_state → estep_result
  | (env, s, .Val val, c) => «continue» s val c
  | (env, s, .Exn val, c) => exn_continue env s val c
  | (env, s, .Exp expr, c) => match expr with
    | .Lit l => «return» env s (Litv l) c
    | .Raise e => push env s e (.Craise) c
    | .Handle e pes => push env s e (.Chandle pes) c
    | .Con n es =>
      if do_con_check env.c n es.length then
        match es.reverse with
        | [] => match build_conv env.c n [] with
          | none => .Etype_error
          | some val => «return» env s val c
        | e :: rest => push env s e (.Ccon n [] rest) c
      else .Etype_error
    | .Ident n => match nsLookup env.v n with
      | none => .Etype_error
      | some val => «return» env s val c
    | .Fun n e => «return» env s (.Closure env n e) c
    | .App op es => match es.reverse with
      | [] => application op env s [] c
      | e :: rest => push env s e (.Capp op [] rest) c
    | .Log l e1 e2 => push env s e1 (.Clog l e2) c
    | .If e1 e2 e3 => push env s e1 (.Cif e2 e3) c
    | .Mat e pes => push env s e (.Cmat_check pes bind_exn_v) c
    | .Let n e1 e2 => push env s e1 (.Clet n e2) c
    | .Letrec funs e =>
      if ALL_DISTINCT (funs.map Prod.fst) then
        .Estep ({env with v := build_rec_env funs env env.v}, s, .Exp e, c)
      else .Etype_error
    | .Tannot e t => push env s e (.Ctannot t) c
    | .Lannot e l => push env s e (.Clannot l) c
    | .Assert e sa => push env s e (.Cassert sa) c
    | .Open path e => match open_dec_env path env with
      | none => .Etype_error
      | some opened => .Estep (extend_dec_env opened env, s, .Exp e, c)

/- HOL4: Datatype:
  dstate =
  <| refs  : v store
   ; next_type_stamp : num
   ; next_exn_stamp : num
   ; eval_state : source_eval_state option
   ; ptr_eq_oracle : num -> num -> bool
   |>
End -/
structure dstate where
  refs : store v
  next_type_stamp : Nat
  next_exn_stamp : Nat
  eval_state : Option source_eval_state
  ptr_eq_oracle : Nat → Nat → Prop
  deriving Nonempty

/- HOL4: Datatype:
  deval =
  | Decl dec
  | ExpVal (v sem_env) exp_val_exn (ctxt list) locs pat
  | Env (v sem_env)
End -/
inductive deval where
  | Decl : dec → deval
  | ExpVal : sem_env v → exp_val_exn → List ctxt → ast.locs → pat → deval
  | Env : sem_env v → deval
  deriving Nonempty
export deval (Decl ExpVal Env)

/- HOL4: Datatype:
  dstep_result =
  | Dstep dstate deval decl_ctxt
  | Dtype_error
  | Ddone
  | Draise v
  | Dffi dstate
      (ffiname # word8 list # word8 list # num # v sem_env # ctxt list)
      locs pat decl_ctxt
End -/
abbrev call_info := ffiname × List word8 × List word8 × Nat × sem_env v × List ctxt
inductive dstep_result where
  | Dstep : dstate → deval → decl_ctxt → dstep_result
  | Dtype_error | Ddone
  | Draise : v → dstep_result
  | Dffi : dstate → call_info → ast.locs → pat → decl_ctxt → dstep_result
  deriving Nonempty
export dstep_result (Dstep Dtype_error Ddone Draise Dffi)

/- HOL4: Definition dreturn_def[simp]:
  dreturn st cs dev = Dstep st dev cs
End -/
def dreturn (st : dstate) (cs : decl_ctxt) (dev : deval) := Dstep st dev cs

/- HOL4: Definition dpush_def[simp]:
  dpush st cs dev c = Dstep st dev (c::cs)
End -/
def dpush (st : dstate) (cs : decl_ctxt) (dev : deval) (c : smallStep.decl_ctxt_frame) := Dstep st dev (c :: cs)

/- HOL4: Definition dcontinue_def:
  dcontinue env' st [] = Ddone ∧
  dcontinue env' st (Cdmod mn env [] :: cs) =
    dreturn st cs (Env $ lift_dec_env mn (extend_dec_env env' env)) ∧
  dcontinue env' st (Cdmod mn env (d::ds) :: cs) =
    dpush st cs (Decl d) (Cdmod mn (extend_dec_env env' env) ds) ∧
  dcontinue env' st (CdlocalL lenv [] gds :: cs) =
    dpush st cs (Env empty_dec_env)
      (CdlocalG (extend_dec_env env' lenv) empty_dec_env gds) ∧
  dcontinue env' st (CdlocalL lenv (ld::lds) gds :: cs) =
    dpush st cs (Decl ld) (CdlocalL (extend_dec_env env' lenv) lds gds) ∧
  dcontinue env' st (CdlocalG lenv genv [] :: cs) =
    dreturn st cs (Env $ extend_dec_env env' genv) ∧
  dcontinue env' st (CdlocalG lenv genv (gd::gds) :: cs) =
    dpush st cs (Decl gd) (CdlocalG lenv (extend_dec_env env' genv) gds)
End -/
def dcontinue (env' : sem_env v) (st : dstate) : decl_ctxt → dstep_result
  | [] => .Ddone
  | .Cdmod mn env [] :: cs => dreturn st cs (.Env (lift_dec_env mn (extend_dec_env env' env)))
  | .Cdmod mn env (d :: ds) :: cs => dpush st cs (.Decl d) (.Cdmod mn (extend_dec_env env' env) ds)
  | .CdlocalL lenv [] gds :: cs =>
    dpush st cs (.Env empty_dec_env) (.CdlocalG (extend_dec_env env' lenv) empty_dec_env gds)
  | .CdlocalL lenv (ld :: lds) gds :: cs =>
    dpush st cs (.Decl ld) (.CdlocalL (extend_dec_env env' lenv) lds gds)
  | .CdlocalG _ genv [] :: cs => dreturn st cs (.Env (extend_dec_env env' genv))
  | .CdlocalG lenv genv (gd :: gds) :: cs =>
    dpush st cs (.Decl gd) (.CdlocalG lenv (extend_dec_env env' genv) gds)

/- HOL4: Definition dstep_def:
  dstep benv st (Decl $ Dlet locs p e) c = (
    if ALL_DISTINCT (pat_bindings p) ∧
       check_exp_constructors (collapse_env benv c).c e then
      dreturn st c (ExpVal (collapse_env benv c) (Exp e) [] locs p)
    else Dtype_error ) ∧
  dstep benv st (Decl $ Dletrec locs funs) c = (
    if ALL_DISTINCT (MAP FST funs) ∧
       EVERY (\ (x,y,z) .
         check_exp_constructors (collapse_env benv c).c z) funs then
      dreturn st c (Env $
        <| v := build_rec_env funs (collapse_env benv c) nsEmpty; c := nsEmpty |>)
    else Dtype_error) ∧
  dstep benv st (Decl $ Dtype locs tds) c = (
    if EVERY check_dup_ctors tds then
      dreturn (st with next_type_stamp := st.next_type_stamp + LENGTH tds) c
        (Env <| v := nsEmpty; c := build_tdefs st.next_type_stamp tds |>)
    else Dtype_error) ∧
  dstep benv st (Decl $ Dtabbrev locs tvs n t) c = dreturn st c (Env empty_dec_env) ∧
  dstep benv st (Decl $ Dexn locs cn ts) c =
    dreturn (st with next_exn_stamp := st.next_exn_stamp + 1) c
      (Env <| v := nsEmpty; c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) |>) ∧
  dstep benv st (Decl $ Dopen locs path) c = (
    case open_dec_env path (collapse_env benv c) of
    | NONE => Dtype_error
    | SOME opened => dreturn st c (Env opened)) ∧
  dstep benv st (Decl $ Dmod mn ds) c =
    dpush st c (Env empty_dec_env) (Cdmod mn empty_dec_env ds) ∧
  dstep benv st (Decl $ Dlocal lds gds) c =
    dpush st c (Env empty_dec_env) (CdlocalL empty_dec_env lds gds) ∧
  dstep benv st (Decl $ Denv n) c = (
    case declare_env st.eval_state (collapse_env benv c) of
    | SOME (x, es') =>
      dreturn (st with eval_state := es') c (Env <| v := nsSing n x; c := nsEmpty|>)
    | NONE => Dtype_error) ∧

  dstep benv st (Env env) c = dcontinue env st c ∧

  dstep benv st (ExpVal env (Val v) [] locs p) c = (
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch (collapse_env benv c).c st.refs p v [] of
      | Match new_vals =>
          dreturn st c (Env <| v := alist_to_ns new_vals; c := nsEmpty |>)
      | No_match => Draise bind_exn_v
      | Match_type_error => Dtype_error
    else Dtype_error ) ∧
  dstep benv st (ExpVal env (Exn v) [] locs p) c = Draise v ∧
  dstep benv st (ExpVal env ev ec locs p) c =
    case estep (env, (st.refs, st.ptr_eq_oracle), ev, ec) of
    | Estep (env', (refs',po'), ev', ec') =>
        dreturn (st with <| refs := refs'; ptr_eq_oracle := po' |>) c (ExpVal env' ev' ec' locs p)
    | Etype_error => Dtype_error
    | Edone => Ddone (* cannot happen *)
    | Effi s ws1 ws2 n env' (refs',po') ec' =>
        Dffi (st with <| refs := refs'; ptr_eq_oracle := po' |>) (s, ws1, ws2, n, env', ec') locs p c
End -/
def dstep (benv : sem_env v) (st : dstate) : deval → decl_ctxt → dstep_result
  | .Env env, c => dcontinue env st c
  | .Decl d, c =>
    let env := collapse_env benv c
    match d with
    | .Dlet loc p e =>
      if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
        dreturn st c (.ExpVal env (.Exp e) [] loc p)
      else .Dtype_error
    | .Dletrec _ funs =>
      if ALL_DISTINCT (funs.map Prod.fst) ∧ EVERY (fun f => check_exp_constructors env.c f.2.2) funs then
        dreturn st c (.Env ⟨build_rec_env funs env nsEmpty, nsEmpty⟩)
      else .Dtype_error
    | .Dtype _ tds =>
      if EVERY check_dup_ctors tds then
        dreturn {st with next_type_stamp := st.next_type_stamp + tds.length} c
          (.Env ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩)
      else .Dtype_error
    | .Dtabbrev .. => dreturn st c (.Env empty_dec_env)
    | .Dexn _ cn ts =>
      dreturn {st with next_exn_stamp := st.next_exn_stamp + 1} c
        (.Env ⟨nsEmpty, nsSing cn (ts.length, ExnStamp st.next_exn_stamp)⟩)
    | .Dopen _ path => match open_dec_env path env with
      | none => .Dtype_error
      | some opened => dreturn st c (.Env opened)
    | .Dmod mn ds => dpush st c (.Env empty_dec_env) (.Cdmod mn empty_dec_env ds)
    | .Dlocal lds gds => dpush st c (.Env empty_dec_env) (.CdlocalL empty_dec_env lds gds)
    | .Denv n => match declare_env st.eval_state env with
      | some (x, es') => dreturn {st with eval_state := es'} c (.Env ⟨nsSing n x, nsEmpty⟩)
      | none => .Dtype_error
  | .ExpVal env ev ec loc p, c =>
    match ev, ec with
    | .Val val, [] =>
      if ALL_DISTINCT (pat_bindings p) then
        match pmatch (collapse_env benv c).c st.refs p val [] with
        | .Match bs => dreturn st c (.Env ⟨alist_to_ns bs, nsEmpty⟩)
        | .No_match => .Draise bind_exn_v
        | .Match_type_error => .Dtype_error
      else .Dtype_error
    | .Exn val, [] => .Draise val
    | _, _ => match estep (env, (st.refs, st.ptr_eq_oracle), ev, ec) with
      | .Estep (env', (refs, po), ev', ec') =>
        dreturn {st with refs, ptr_eq_oracle := po} c (.ExpVal env' ev' ec' loc p)
      | .Etype_error => .Dtype_error
      | .Edone => .Ddone
      | .Effi s w z n env' (refs, po) ec' =>
        .Dffi {st with refs, ptr_eq_oracle := po} (s,w,z,n,env',ec') loc p c

/- HOL4: Definition is_halt_def:
  is_halt (Dffi _ _ _ _ _) = T ∧
  is_halt Ddone = T ∧
  is_halt (Draise _) = T ∧
  is_halt Dtype_error = T ∧
  is_halt _ = F
End -/
def is_halt : dstep_result → Prop
  | .Dstep .. => False
  | _ => True

/- HOL4: Definition step_n_def:
  step_n benv 0 e = e ∧
  step_n benv (SUC n) (Dstep st dev c) = step_n benv n (dstep benv st dev c) ∧
  step_n benv _ e = e
End -/
def step_n (env : sem_env v) : Nat → dstep_result → dstep_result
  | 0, d => d
  | n+1, .Dstep st dev c => step_n env n (dstep env st dev c)
  | _+1, d => d

/- HOL4: Datatype:
  next_res =
  | Ret
  | Div
  | Err
  | Act dstate
      (ffiname # word8 list # word8 list # num # v sem_env # ctxt list)
      locs pat decl_ctxt
End -/
inductive next_res where
  | Ret | Div | Err
  | Act : dstate → call_info → ast.locs → pat → decl_ctxt → next_res
  deriving Nonempty
export next_res (Ret Div Err Act)

/- HOL4: Definition step_until_halt_def:
  step_until_halt benv d =
    case some n. is_halt (step_n benv n d) of
      NONE => Div
    | SOME n =>
        case step_n benv n d of
        | Dtype_error => Err
        | Dffi st ev locs pat c => Act st ev locs pat c
        | _ => Ret
End -/
def step_until_halt (env : sem_env v) (d : dstep_result) : next_res :=
  match option_some (fun n => is_halt (step_n env n d)) with
  | none => .Div
  | some n => match step_n env n d with
    | .Dtype_error => .Err
    | .Dffi st ev l p c => .Act st ev l p c
    | _ => .Ret

/- HOL4: Datatype:
  result = Termination
         | Error
         | FinalFFI (ffiname # word8 list # word8 list) ffi_outcome
End -/
abbrev event := ffiname × List word8 × List word8
inductive result where
  | Termination | Error
  | FinalFFI : event → ffi_outcome → result
export result (Termination Error FinalFFI)
instance : Nonempty result := ⟨Termination⟩

/- HOL4: Definition cml_itree_unfold_err_def:
  cml_itree_unfold_err f =
    itree_unfold_err f
      ((λ(_,_,ws) r. LENGTH ws = LENGTH r),
      FinalFFI, (λe. FinalFFI e FFI_failed))
End -/
def cml_itree_unfold_err {S α : Type} (f : S → itree.itree_next (List α) event result S) :=
  itree.itree_unfold_err f ((fun e r => e.2.2.length = r.length), FinalFFI, fun e => FinalFFI e FFI_failed)

/- HOL4: Definition interp_def:
  interp benv e =
    cml_itree_unfold_err
      (λe.
        case step_until_halt benv e of
        | Ret => Ret' Termination
        | Err => Ret' Error
        | Div => Div'
        | Act st (s, ws1, ws2, n, env, cs) locs p c =>
            Vis' (s, ws1, ws2)
              (λr:word8 list.
                dreturn (st with refs := LUPDATE (W8array r) n st.refs) c
                  (ExpVal env (Val $ Conv NONE []) cs locs p)))
      e
End -/
def interp (env : sem_env v) (e : dstep_result) :=
  cml_itree_unfold_err (fun d => match step_until_halt env d with
    | .Ret => .Ret' Termination
    | .Err => .Ret' Error
    | .Div => .Div'
    | .Act st (s,w,z,n,env',cs) l p c => .Vis' (s,w,z) fun (r : List word8) =>
      dreturn {st with refs := LUPDATE (.W8array r) n st.refs} c
        (.ExpVal env' (.Val (.Conv none [])) cs l p)) e

/- HOL4: Definition start_dstate_def:
  start_dstate po : dstate =
  <| refs := []; next_type_stamp := 2; next_exn_stamp := 4; eval_state := NONE; ptr_eq_oracle := po;
  |>
End -/
def start_dstate (po : Nat → Nat → Prop) : dstate := ⟨[], 2, 4, none, po⟩

/- HOL4: Definition start_env_def:
  start_env : v sem_env =
  <|v := Bind [] [];
    c := Bind [(«::»,2,TypeStamp «::» 1 1); («[]»,0,TypeStamp «[]» 1 0);
               («True»,0,TypeStamp «True» 0 1); («False»,0,TypeStamp «False» 0 0);
               («Subscript»,0,ExnStamp 3); («Div»,0,ExnStamp 2);
               («Chr»,0,ExnStamp 1); («Bind»,0,ExnStamp 0)] []
  |>
End -/
def start_env : sem_env v :=
  ⟨Bind [] [], Bind [(mlit "::",2,TypeStamp (mlit "::") 1 1), (mlit "[]",0,TypeStamp (mlit "[]") 1 0),
    (mlit "True",0,TypeStamp (mlit "True") 0 1), (mlit "False",0,TypeStamp (mlit "False") 0 0),
    (mlit "Subscript",0,ExnStamp 3),(mlit "Div",0,ExnStamp 2),(mlit "Chr",0,ExnStamp 1),(mlit "Bind",0,ExnStamp 0)] []⟩

/- HOL4: Definition itree_semantics_def:
  itree_semantics po prog =
  interp start_env (Dstep (start_dstate po) (Decl (Dlocal [] prog)) [])
End -/
def itree_semantics (po : Nat → Nat → Prop) (prog : List dec) :=
  interp start_env (.Dstep (start_dstate po) (.Decl (.Dlocal [] prog)) [])

/- HOL4: CoInductive safe_itree:
  (safe_itree P (Ret Termination)) ∧
  (safe_itree P (Ret $ FinalFFI e f)) ∧
  (safe_itree P Div) ∧
  ((∀s. P s ⇒ safe_itree P (rest s)) ⇒ safe_itree P (Vis e rest))
End -/
def safe_itree {A : Type} (P : A → Prop) (t : itree.itree A event result) : Prop :=
  ∃ R : itree.itree A event result → Prop, R t ∧ ∀ u, R u →
    u = itree.Ret Termination ∨ (∃ e f, u = itree.Ret (FinalFFI e f)) ∨ u = itree.Div ∨
      ∃ e rest, u = itree.Vis e rest ∧ ∀ s, P s → R (rest s)

open smallStep (decl_ctxt_frame_size exp_val_exn_size)

/- HOL4: (∀a0 f f0. app_result_CASE (Rval a0) f f0 = f a0) ∧ ∀a0 f f0. app_result_CASE (Rraise a0) f f0 = f0 a0 -/
abbrev app_result_CASE {α : Type} (x : app_result) :=
  @app_result.casesOn (fun _ => α) x

/- HOL4: (∀a0. app_result_size (Rval a0) = 1 + v_size a0) ∧ ∀a0. app_result_size (Rraise a0) = 1 + v_size a0 -/
def app_result_size : app_result → Nat
  | .Rval a0 => 1 + v_size a0
  | .Rraise a0 => 1 + v_size a0

/- HOL4: (∀v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10. ctxt_frame_CASE Craise v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = v) ∧
  (∀a0 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10. ctxt_frame_CASE (Chandle a0) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f a0) ∧
  (∀a0 a1 a2 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Capp a0 a1 a2) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f0 a0 a1 a2) ∧
  (∀a0 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10. ctxt_frame_CASE (Cforce a0) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f1 a0) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Clog a0 a1) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f2 a0 a1) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Cif a0 a1) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f3 a0 a1) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Cmat_check a0 a1) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f4 a0 a1) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Cmat a0 a1) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f5 a0 a1) ∧
  (∀a0 a1 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Clet a0 a1) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f6 a0 a1) ∧
  (∀a0 a1 a2 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10.
     ctxt_frame_CASE (Ccon a0 a1 a2) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f7 a0 a1 a2) ∧
  (∀a0 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10. ctxt_frame_CASE (Ctannot a0) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f8 a0) ∧
  (∀a0 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10. ctxt_frame_CASE (Clannot a0) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f9 a0) ∧
  ∀a0 v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10. ctxt_frame_CASE (Cassert a0) v f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 = f10 a0 -/
abbrev ctxt_frame_CASE {α : Type} (x : ctxt_frame) :=
  @ctxt_frame.casesOn (fun _ => α) x

/- HOL4: ctxt_frame_size Craise = 0 ∧ (∀a0. ctxt_frame_size (Chandle a0) = 1 + list_size (pair_size pat_size exp_size) a0) ∧
  (∀a0 a1 a2. ctxt_frame_size (Capp a0 a1 a2) = 1 + (op_size a0 + (list_size v_size a1 + list_size exp_size a2))) ∧
  (∀a0. ctxt_frame_size (Cforce a0) = 1 + a0) ∧
  (∀a0 a1. ctxt_frame_size (Clog a0 a1) = 1 + (lop_size a0 + exp_size a1)) ∧
  (∀a0 a1. ctxt_frame_size (Cif a0 a1) = 1 + (exp_size a0 + exp_size a1)) ∧
  (∀a0 a1. ctxt_frame_size (Cmat_check a0 a1) = 1 + (list_size (pair_size pat_size exp_size) a0 + v_size a1)) ∧
  (∀a0 a1. ctxt_frame_size (Cmat a0 a1) = 1 + (list_size (pair_size pat_size exp_size) a0 + v_size a1)) ∧
  (∀a0 a1. ctxt_frame_size (Clet a0 a1) = 1 + (option_size mlstring_size a0 + exp_size a1)) ∧
  (∀a0 a1 a2.
     ctxt_frame_size (Ccon a0 a1 a2) =
     1 + (option_size (id_size mlstring_size mlstring_size) a0 + (list_size v_size a1 + list_size exp_size a2))) ∧
  (∀a0. ctxt_frame_size (Ctannot a0) = 1 + ast_t_size a0) ∧ (∀a0. ctxt_frame_size (Clannot a0) = 1 + locs_size a0) ∧
  ∀a0. ctxt_frame_size (Cassert a0) = 1 + shape_assert_size a0 -/
def ctxt_frame_size : ctxt_frame → Nat
  | .Craise => 0
  | .Chandle a0 => 1 + list_size (pair_size pat_size exp_size) a0
  | .Capp a0 a1 a2 => 1 + (op_size a0 + (list_size v_size a1 + list_size exp_size a2))
  | .Cforce a0 => 1 + a0
  | .Clog a0 a1 => 1 + (lop_size a0 + exp_size a1)
  | .Cif a0 a1 => 1 + (exp_size a0 + exp_size a1)
  | .Cmat_check a0 a1 => 1 + (list_size (pair_size pat_size exp_size) a0 + v_size a1)
  | .Cmat a0 a1 => 1 + (list_size (pair_size pat_size exp_size) a0 + v_size a1)
  | .Clet a0 a1 => 1 + (option_size mlstring_size a0 + exp_size a1)
  | .Ccon a0 a1 a2 => 1 + (option_size (id_size mlstring_size mlstring_size) a0 + (list_size v_size a1 + list_size exp_size a2))
  | .Ctannot a0 => 1 + ast_t_size a0
  | .Clannot a0 => 1 + locs_size a0
  | .Cassert a0 => 1 + shape_assert_size a0

/- HOL4: (∀a0 f f0 v v0. estep_result_CASE (Estep a0) f f0 v v0 = f a0) ∧
  (∀a0 a1 a2 a3 a4 a5 a6 f f0 v v0. estep_result_CASE (Effi a0 a1 a2 a3 a4 a5 a6) f f0 v v0 = f0 a0 a1 a2 a3 a4 a5 a6) ∧
  (∀f f0 v v0. estep_result_CASE Edone f f0 v v0 = v) ∧ ∀f f0 v v0. estep_result_CASE Etype_error f f0 v v0 = v0 -/
abbrev estep_result_CASE {α : Type} (x : estep_result) :=
  @estep_result.casesOn (fun _ => α) x

/- HOL4: (∀a0.
     estep_result_size (Estep a0) =
     1 +
     pair_size (sem_env_size v_size)
       (pair_size (pair_size (list_size (store_v_size v_size)) (λv. 0))
          (pair_size exp_val_exn_size (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))) a0) ∧
  (∀a0 a1 a2 a3 a4 a5 a6.
     estep_result_size (Effi a0 a1 a2 a3 a4 a5 a6) =
     1 +
     (ffiname_size a0 +
      (list_size w2n a1 +
       (list_size w2n a2 +
        (a3 +
         (sem_env_size v_size a4 +
          (pair_size (list_size (store_v_size v_size)) (λv. 0) a5 +
           list_size (pair_size ctxt_frame_size (sem_env_size v_size)) a6))))))) ∧ estep_result_size Edone = 0 ∧
  estep_result_size Etype_error = 0 -/
def estep_result_size : estep_result → Nat
  | .Estep a0 => 1 + pair_size (sem_env_size v_size) (pair_size (pair_size (list_size (store_v_size v_size)) (fun v => 0)) (pair_size exp_val_exn_size (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))) a0
  | .Effi a0 a1 a2 a3 a4 a5 a6 => 1 + (ffiname_size a0 + (list_size w2n a1 + (list_size w2n a2 + (a3 + (sem_env_size v_size a4 + (pair_size (list_size (store_v_size v_size)) (fun v => 0) a5 + list_size (pair_size ctxt_frame_size (sem_env_size v_size)) a6))))))
  | .Edone => 0
  | .Etype_error => 0

/- HOL4: ∀a0 a1 a2 a3 a4 f. dstate_CASE (dstate a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
abbrev dstate_CASE {α : Type} (x : dstate) :=
  @dstate.casesOn (fun _ => α) x

/- HOL4: ∀f0 l n n0 $o f. dstate l n n0 $o f with refs updated_by f0 = dstate (f0 l) n n0 $o f -/
def dstate.refs_fupd (g : (store v) → (store v)) (x : dstate) :=
  {x with refs := g x.refs}

/- HOL4: ∀f0 l n n0 $o f. dstate l n n0 $o f with next_type_stamp updated_by f0 = dstate l (f0 n) n0 $o f -/
def dstate.next_type_stamp_fupd (g : (Nat) → (Nat)) (x : dstate) :=
  {x with next_type_stamp := g x.next_type_stamp}

/- HOL4: ∀f0 l n n0 $o f. dstate l n n0 $o f with next_exn_stamp updated_by f0 = dstate l n (f0 n0) $o f -/
def dstate.next_exn_stamp_fupd (g : (Nat) → (Nat)) (x : dstate) :=
  {x with next_exn_stamp := g x.next_exn_stamp}

/- HOL4: ∀f0 l n n0 $o f. dstate l n n0 $o f with eval_state updated_by f0 = dstate l n n0 (f0 $o) f -/
def dstate.eval_state_fupd (g : (Option source_eval_state) → (Option source_eval_state)) (x : dstate) :=
  {x with eval_state := g x.eval_state}

/- HOL4: ∀f0 l n n0 $o f. dstate l n n0 $o f with ptr_eq_oracle updated_by f0 = dstate l n n0 $o (f0 f) -/
def dstate.ptr_eq_oracle_fupd (g : (Nat → Nat → Prop) → (Nat → Nat → Prop)) (x : dstate) :=
  {x with ptr_eq_oracle := g x.ptr_eq_oracle}

/- HOL4: ∀a0 a1 a2 a3 a4.
    dstate_size (dstate a0 a1 a2 a3 a4) =
    1 + (list_size (store_v_size v_size) a0 + (a1 + (a2 + option_size source_eval_state_size a3))) -/
def dstate_size : dstate → Nat
  | ⟨a0,a1,a2,a3,a4⟩ => 1 + (list_size (store_v_size v_size) a0 + (a1 + (a2 + option_size source_eval_state_size a3)))

/- HOL4: (∀a0 f f0 f1. deval_CASE (Decl a0) f f0 f1 = f a0) ∧
  (∀a0 a1 a2 a3 a4 f f0 f1. deval_CASE (ExpVal a0 a1 a2 a3 a4) f f0 f1 = f0 a0 a1 a2 a3 a4) ∧
  ∀a0 f f0 f1. deval_CASE (Env a0) f f0 f1 = f1 a0 -/
abbrev deval_CASE {α : Type} (x : deval) :=
  @deval.casesOn (fun _ => α) x

/- HOL4: (∀a0. deval_size (Decl a0) = 1 + dec_size a0) ∧
  (∀a0 a1 a2 a3 a4.
     deval_size (ExpVal a0 a1 a2 a3 a4) =
     1 +
     (sem_env_size v_size a0 +
      (exp_val_exn_size a1 +
       (list_size (pair_size ctxt_frame_size (sem_env_size v_size)) a2 + (locs_size a3 + pat_size a4))))) ∧
  ∀a0. deval_size (Env a0) = 1 + sem_env_size v_size a0 -/
def deval_size : deval → Nat
  | .Decl a0 => 1 + dec_size a0
  | .ExpVal a0 a1 a2 a3 a4 => 1 + (sem_env_size v_size a0 + (exp_val_exn_size a1 + (list_size (pair_size ctxt_frame_size (sem_env_size v_size)) a2 + (locs_size a3 + pat_size a4))))
  | .Env a0 => 1 + sem_env_size v_size a0

/- HOL4: (∀a0 a1 a2 f v v0 f0 f1. dstep_result_CASE (Dstep a0 a1 a2) f v v0 f0 f1 = f a0 a1 a2) ∧
  (∀f v v0 f0 f1. dstep_result_CASE Dtype_error f v v0 f0 f1 = v) ∧
  (∀f v v0 f0 f1. dstep_result_CASE Ddone f v v0 f0 f1 = v0) ∧
  (∀a0 f v v0 f0 f1. dstep_result_CASE (Draise a0) f v v0 f0 f1 = f0 a0) ∧
  ∀a0 a1 a2 a3 a4 f v v0 f0 f1. dstep_result_CASE (Dffi a0 a1 a2 a3 a4) f v v0 f0 f1 = f1 a0 a1 a2 a3 a4 -/
abbrev dstep_result_CASE {α : Type} (x : dstep_result) :=
  @dstep_result.casesOn (fun _ => α) x

/- HOL4: (∀a0 a1 a2.
     dstep_result_size (Dstep a0 a1 a2) = 1 + (dstate_size a0 + (deval_size a1 + list_size decl_ctxt_frame_size a2))) ∧
  dstep_result_size Dtype_error = 0 ∧ dstep_result_size Ddone = 0 ∧
  (∀a0. dstep_result_size (Draise a0) = 1 + v_size a0) ∧
  ∀a0 a1 a2 a3 a4.
    dstep_result_size (Dffi a0 a1 a2 a3 a4) =
    1 +
    (dstate_size a0 +
     (pair_size ffiname_size
        (pair_size (list_size w2n)
           (pair_size (list_size w2n)
              (pair_size (λx. x)
                 (pair_size (sem_env_size v_size) (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))))) a1 +
      (locs_size a2 + (pat_size a3 + list_size decl_ctxt_frame_size a4)))) -/
def dstep_result_size : dstep_result → Nat
  | .Dstep a0 a1 a2 => 1 + (dstate_size a0 + (deval_size a1 + list_size decl_ctxt_frame_size a2))
  | .Dtype_error => 0
  | .Ddone => 0
  | .Draise a0 => 1 + v_size a0
  | .Dffi a0 a1 a2 a3 a4 => 1 + (dstate_size a0 + (pair_size ffiname_size (pair_size (list_size w2n) (pair_size (list_size w2n) (pair_size (fun x => x) (pair_size (sem_env_size v_size) (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))))) a1 + (locs_size a2 + (pat_size a3 + list_size decl_ctxt_frame_size a4))))

/- HOL4: (∀v v0 v1 f. next_res_CASE Ret v v0 v1 f = v) ∧ (∀v v0 v1 f. next_res_CASE Div v v0 v1 f = v0) ∧
  (∀v v0 v1 f. next_res_CASE Err v v0 v1 f = v1) ∧
  ∀a0 a1 a2 a3 a4 v v0 v1 f. next_res_CASE (Act a0 a1 a2 a3 a4) v v0 v1 f = f a0 a1 a2 a3 a4 -/
abbrev next_res_CASE {α : Type} (x : next_res) :=
  @next_res.casesOn (fun _ => α) x

/- HOL4: next_res_size Ret = 0 ∧ next_res_size Div = 0 ∧ next_res_size Err = 0 ∧
  ∀a0 a1 a2 a3 a4.
    next_res_size (Act a0 a1 a2 a3 a4) =
    1 +
    (dstate_size a0 +
     (pair_size ffiname_size
        (pair_size (list_size w2n)
           (pair_size (list_size w2n)
              (pair_size (λx. x)
                 (pair_size (sem_env_size v_size) (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))))) a1 +
      (locs_size a2 + (pat_size a3 + list_size decl_ctxt_frame_size a4)))) -/
def next_res_size : next_res → Nat
  | .Ret => 0
  | .Div => 0
  | .Err => 0
  | .Act a0 a1 a2 a3 a4 => 1 + (dstate_size a0 + (pair_size ffiname_size (pair_size (list_size w2n) (pair_size (list_size w2n) (pair_size (fun x => x) (pair_size (sem_env_size v_size) (list_size (pair_size ctxt_frame_size (sem_env_size v_size))))))) a1 + (locs_size a2 + (pat_size a3 + list_size decl_ctxt_frame_size a4))))

/- HOL4: (∀v v0 f. result_CASE Termination v v0 f = v) ∧ (∀v v0 f. result_CASE Error v v0 f = v0) ∧
  ∀a0 a1 v v0 f. result_CASE (FinalFFI a0 a1) v v0 f = f a0 a1 -/
abbrev result_CASE {α : Type} (x : result) :=
  @result.casesOn (fun _ => α) x

/- HOL4: result_size Termination = 0 ∧ result_size Error = 0 ∧
  ∀a0 a1.
    result_size (FinalFFI a0 a1) =
    1 + (pair_size ffiname_size (pair_size (list_size w2n) (list_size w2n)) a0 + ffi_outcome_size a1) -/
def result_size : result → Nat
  | .Termination => 0
  | .Error => 0
  | .FinalFFI a0 a1 => 1 + (pair_size ffiname_size (pair_size (list_size w2n) (list_size w2n)) a0 + ffi_outcome_size a1)

/- HOL4: itree_semantics$app_result_CONS representation type -/
private abbrev app_result_repr :=
  (v) ⊕
  (v)

/- HOL4: (∀a. app_result_ABS (app_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ app_result_REP (app_result_ABS r) = r -/
opaque app_result_bij : HOL.Aux.DatatypeBijection app_result_repr app_result := {
  abs := fun
    | .inl x0 => .Rval x0
    | .inr x0 => .Rraise x0
  rep := fun
    | .Rval x0 => .inl x0
    | .Rraise x0 => .inr x0
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | x0 <;> rfl
}

/- HOL4: itree_semantics$app_result_ABS -/
def app_result_ABS := (app_result_bij).abs

/- HOL4: itree_semantics$app_result_REP -/
def app_result_REP := (app_result_bij).rep

/- HOL4: app_result_CONS = app_result_ABS -/
abbrev app_result_CONS := app_result_ABS

/- HOL4: itree_semantics$ctxt_frame_CONS representation type -/
private abbrev ctxt_frame_repr :=
  Unit ⊕
  ((List (pat × exp))) ⊕
  (ast.op × List v × List exp) ⊕
  (Nat) ⊕
  (lop × exp) ⊕
  (exp × exp) ⊕
  ((List (pat × exp)) × v) ⊕
  ((List (pat × exp)) × v) ⊕
  (Option varN × exp) ⊕
  (Option («namespace».id modN conN) × List v × List exp) ⊕
  (ast_t) ⊕
  (ast.locs) ⊕
  (shape_assert)

/- HOL4: (∀a. ctxt_frame_ABS (ctxt_frame_REP a) = a) ∧ ∀r. (λx. T) r ⇔ ctxt_frame_REP (ctxt_frame_ABS r) = r -/
opaque ctxt_frame_bij : HOL.Aux.DatatypeBijection ctxt_frame_repr ctxt_frame := {
  abs := fun
    | .inl () => .Craise
    | .inr (.inl x0) => .Chandle x0
    | .inr (.inr (.inl (x0, x1, x2))) => .Capp x0 x1 x2
    | .inr (.inr (.inr (.inl x0))) => .Cforce x0
    | .inr (.inr (.inr (.inr (.inl (x0, x1))))) => .Clog x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))) => .Cif x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))) => .Cmat_check x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))) => .Cmat x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))) => .Clet x0 x1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2)))))))))) => .Ccon x0 x1 x2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))))))) => .Ctannot x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))))))) => .Clannot x0
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x0))))))))))) => .Cassert x0
  rep := fun
    | .Craise => .inl ()
    | .Chandle x0 => .inr (.inl x0)
    | .Capp x0 x1 x2 => .inr (.inr (.inl (x0, x1, x2)))
    | .Cforce x0 => .inr (.inr (.inr (.inl x0)))
    | .Clog x0 x1 => .inr (.inr (.inr (.inr (.inl (x0, x1)))))
    | .Cif x0 x1 => .inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))
    | .Cmat_check x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))
    | .Cmat x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1))))))))
    | .Clet x0 x1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1)))))))))
    | .Ccon x0 x1 x2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (x0, x1, x2))))))))))
    | .Ctannot x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0))))))))))
    | .Clannot x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x0)))))))))))
    | .Cassert x0 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x0)))))))))))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | x0 | ⟨x0, x1, x2⟩ | x0 | ⟨x0, x1⟩ | ⟨x0, x1⟩ | ⟨x0, x1⟩ | ⟨x0, x1⟩ | ⟨x0, x1⟩ | ⟨x0, x1, x2⟩ | x0 | x0 | x0 <;> rfl
}

/- HOL4: itree_semantics$ctxt_frame_ABS -/
def ctxt_frame_ABS := (ctxt_frame_bij).abs

/- HOL4: itree_semantics$ctxt_frame_REP -/
def ctxt_frame_REP := (ctxt_frame_bij).rep

/- HOL4: ctxt_frame_CONS = ctxt_frame_ABS -/
abbrev ctxt_frame_CONS := ctxt_frame_ABS

/- HOL4: itree_semantics$estep_result_CONS representation type -/
private abbrev estep_result_repr :=
  (small_state) ⊕
  (ffiname × List word8 × List word8 × Nat × sem_env v × expr_store × List ctxt) ⊕
  Unit ⊕
  Unit

/- HOL4: (∀a. estep_result_ABS (estep_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ estep_result_REP (estep_result_ABS r) = r -/
opaque estep_result_bij : HOL.Aux.DatatypeBijection estep_result_repr estep_result := {
  abs := fun
    | .inl x0 => .Estep x0
    | .inr (.inl (x0, x1, x2, x3, x4, x5, x6)) => .Effi x0 x1 x2 x3 x4 x5 x6
    | .inr (.inr (.inl ())) => .Edone
    | .inr (.inr (.inr ())) => .Etype_error
  rep := fun
    | .Estep x0 => .inl x0
    | .Effi x0 x1 x2 x3 x4 x5 x6 => .inr (.inl (x0, x1, x2, x3, x4, x5, x6))
    | .Edone => .inr (.inr (.inl ()))
    | .Etype_error => .inr (.inr (.inr ()))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | ⟨x0, x1, x2, x3, x4, x5, x6⟩ | ⟨⟩ | ⟨⟩ <;> rfl
}

/- HOL4: itree_semantics$estep_result_ABS -/
def estep_result_ABS := (estep_result_bij).abs

/- HOL4: itree_semantics$estep_result_REP -/
def estep_result_REP := (estep_result_bij).rep

/- HOL4: estep_result_CONS = estep_result_ABS -/
abbrev estep_result_CONS := estep_result_ABS

/- HOL4: itree_semantics$dstate_CONS representation type -/
private abbrev dstate_repr :=
  (store v × Nat × Nat × Option source_eval_state × (Nat → Nat → Prop))

/- HOL4: (∀a. dstate_ABS (dstate_REP a) = a) ∧ ∀r. (λx. T) r ⇔ dstate_REP (dstate_ABS r) = r -/
opaque dstate_bij : HOL.Aux.DatatypeBijection dstate_repr dstate := {
  abs := fun
    | (x0, x1, x2, x3, x4) => .mk x0 x1 x2 x3 x4
  rep := fun
    | .mk x0 x1 x2 x3 x4 => (x0, x1, x2, x3, x4)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2, x3, x4⟩ <;> rfl
}

/- HOL4: itree_semantics$dstate_ABS -/
def dstate_ABS := (dstate_bij).abs

/- HOL4: itree_semantics$dstate_REP -/
def dstate_REP := (dstate_bij).rep

/- HOL4: dstate_CONS = dstate_ABS -/
abbrev dstate_CONS := dstate_ABS

/- HOL4: itree_semantics$deval_CONS representation type -/
private abbrev deval_repr :=
  (dec) ⊕
  (sem_env v × exp_val_exn × List ctxt × ast.locs × pat) ⊕
  (sem_env v)

/- HOL4: (∀a. deval_ABS (deval_REP a) = a) ∧ ∀r. (λx. T) r ⇔ deval_REP (deval_ABS r) = r -/
opaque deval_bij : HOL.Aux.DatatypeBijection deval_repr deval := {
  abs := fun
    | .inl x0 => .Decl x0
    | .inr (.inl (x0, x1, x2, x3, x4)) => .ExpVal x0 x1 x2 x3 x4
    | .inr (.inr x0) => .Env x0
  rep := fun
    | .Decl x0 => .inl x0
    | .ExpVal x0 x1 x2 x3 x4 => .inr (.inl (x0, x1, x2, x3, x4))
    | .Env x0 => .inr (.inr x0)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | ⟨x0, x1, x2, x3, x4⟩ | x0 <;> rfl
}

/- HOL4: itree_semantics$deval_ABS -/
def deval_ABS := (deval_bij).abs

/- HOL4: itree_semantics$deval_REP -/
def deval_REP := (deval_bij).rep

/- HOL4: deval_CONS = deval_ABS -/
abbrev deval_CONS := deval_ABS

/- HOL4: itree_semantics$dstep_result_CONS representation type -/
private abbrev dstep_result_repr :=
  (dstate × deval × decl_ctxt) ⊕
  Unit ⊕
  Unit ⊕
  (v) ⊕
  (dstate × call_info × ast.locs × pat × decl_ctxt)

/- HOL4: (∀a. dstep_result_ABS (dstep_result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ dstep_result_REP (dstep_result_ABS r) = r -/
opaque dstep_result_bij : HOL.Aux.DatatypeBijection dstep_result_repr dstep_result := {
  abs := fun
    | .inl (x0, x1, x2) => .Dstep x0 x1 x2
    | .inr (.inl ()) => .Dtype_error
    | .inr (.inr (.inl ())) => .Ddone
    | .inr (.inr (.inr (.inl x0))) => .Draise x0
    | .inr (.inr (.inr (.inr (x0, x1, x2, x3, x4)))) => .Dffi x0 x1 x2 x3 x4
  rep := fun
    | .Dstep x0 x1 x2 => .inl (x0, x1, x2)
    | .Dtype_error => .inr (.inl ())
    | .Ddone => .inr (.inr (.inl ()))
    | .Draise x0 => .inr (.inr (.inr (.inl x0)))
    | .Dffi x0 x1 x2 x3 x4 => .inr (.inr (.inr (.inr (x0, x1, x2, x3, x4))))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2⟩ | ⟨⟩ | ⟨⟩ | x0 | ⟨x0, x1, x2, x3, x4⟩ <;> rfl
}

/- HOL4: itree_semantics$dstep_result_ABS -/
def dstep_result_ABS := (dstep_result_bij).abs

/- HOL4: itree_semantics$dstep_result_REP -/
def dstep_result_REP := (dstep_result_bij).rep

/- HOL4: dstep_result_CONS = dstep_result_ABS -/
abbrev dstep_result_CONS := dstep_result_ABS

/- HOL4: itree_semantics$next_res_CONS representation type -/
private abbrev next_res_repr :=
  Unit ⊕
  Unit ⊕
  Unit ⊕
  (dstate × call_info × ast.locs × pat × decl_ctxt)

/- HOL4: (∀a. next_res_ABS (next_res_REP a) = a) ∧ ∀r. (λx. T) r ⇔ next_res_REP (next_res_ABS r) = r -/
opaque next_res_bij : HOL.Aux.DatatypeBijection next_res_repr next_res := {
  abs := fun
    | .inl () => .Ret
    | .inr (.inl ()) => .Div
    | .inr (.inr (.inl ())) => .Err
    | .inr (.inr (.inr (x0, x1, x2, x3, x4))) => .Act x0 x1 x2 x3 x4
  rep := fun
    | .Ret => .inl ()
    | .Div => .inr (.inl ())
    | .Err => .inr (.inr (.inl ()))
    | .Act x0 x1 x2 x3 x4 => .inr (.inr (.inr (x0, x1, x2, x3, x4)))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨x0, x1, x2, x3, x4⟩ <;> rfl
}

/- HOL4: itree_semantics$next_res_ABS -/
def next_res_ABS := (next_res_bij).abs

/- HOL4: itree_semantics$next_res_REP -/
def next_res_REP := (next_res_bij).rep

/- HOL4: next_res_CONS = next_res_ABS -/
abbrev next_res_CONS := next_res_ABS

/- HOL4: itree_semantics$result_CONS representation type -/
private abbrev result_repr :=
  Unit ⊕
  Unit ⊕
  (event × ffi_outcome)

/- HOL4: (∀a. result_ABS (result_REP a) = a) ∧ ∀r. (λx. T) r ⇔ result_REP (result_ABS r) = r -/
opaque result_bij : HOL.Aux.DatatypeBijection result_repr result := {
  abs := fun
    | .inl () => .Termination
    | .inr (.inl ()) => .Error
    | .inr (.inr (x0, x1)) => .FinalFFI x0 x1
  rep := fun
    | .Termination => .inl ()
    | .Error => .inr (.inl ())
    | .FinalFFI x0 x1 => .inr (.inr (x0, x1))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨⟩ | ⟨⟩ | ⟨x0, x1⟩ <;> rfl
}

/- HOL4: itree_semantics$result_ABS -/
def result_ABS := (result_bij).abs

/- HOL4: itree_semantics$result_REP -/
def result_REP := (result_bij).rep

/- HOL4: result_CONS = result_ABS -/
abbrev result_CONS := result_ABS
end itree_semantics
