import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.BackendCommon
open Classical
noncomputable section
namespace Aux.M10PartC
open HOL bvl bvlSem
open closLang hiding exp Var If Let Raise Handle Tick Call Op
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error
  Rffi_error cmp_result Cmp_val Cmp_type_error copy_array xor_bytes)
open ffi (FFI_return FFI_final call_FFI ExtCall)
open ast (NotEvaluated Evaluated)
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {κ φ : Type}

set_option linter.unusedVariables false in
def valCases (op : closLang.op) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (v' : bvlSem.v) (vs1 : List bvlSem.v)
        (onBool : closLang.block_op → Prop → Prop) : Prop :=
      (∃ n'7' v86 cptr v104 ptr'11' l l' ffi' ws',
          op = FFI n'7' ∧ v' = RefPtr v86 cptr ∧ vs1 = [RefPtr v104 ptr'11'] ∧
          FLOOKUP s.refs cptr = some (ByteArray True l) ∧ FLOOKUP s.refs ptr'11' = some (ByteArray False l') ∧
          call_FFI s.ffi (ExtCall n'7') l l' = FFI_return ffi' ws' ∧ bvlSem.Unit = v ∧
          { s with refs := FUPDATE s.refs (ptr'11', ByteArray False ws'), ffi := ffi' } = s') ∨
       (∃ v60,
          op = IntOp v60 ∧
          (vs1 = [] ∧ do_int_app v60 [v'] = some v ∧ s = s' ∨
           ∃ v120 v121,
             vs1 = v120::v121 ∧
             (v121 = [] ∧ do_int_app v60 [v', v120] = some v ∧ s = s' ∨
              ∃ witness v127,
                v121 = witness::v127 ∧
                ((∃ j, v120 = Number j ∧
                      ((∃ i'10',
                          v' = Number i'10' ∧
                          ((∃ v176,
                              v60 = Const v176 ∧
                              do_int_app (Const v176) (Number i'10'::Number j::witness::v127) = some v ∧ s = s') ∨
                           v60 = closLang.int_op.Add ∧ do_int_app closLang.int_op.Add (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.int_op.Sub ∧ do_int_app closLang.int_op.Sub (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = Mult ∧ do_int_app Mult (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.int_op.Div ∧ do_int_app closLang.int_op.Div (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.int_op.Mod ∧ do_int_app closLang.int_op.Mod (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.Less ∧ do_int_app closLang.Less (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = LessEq ∧ do_int_app LessEq (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = closLang.Greater ∧ do_int_app closLang.Greater (Number i'10'::Number j::witness::v127) = some v ∧ s = s' ∨
                           v60 = GreaterEq ∧ do_int_app GreaterEq (Number i'10'::Number j::witness::v127) = some v ∧
                           s = s' ∨
                           (∃ v177,
                              v60 = IsSmallnum v177 ∧
                              do_int_app (IsSmallnum v177) (Number i'10'::Number j::witness::v127) = some v ∧ s = s') ∨
                           ∃ smallop,
                             v60 = Smallnum smallop ∧
                             ((∃ len v',
                                 v127 = [] ∧ smallnum_witness_length s.refs witness = some len ∧
                                 backendProps.bounded_smallnum_app (some len) smallop i'10' j = some v' ∧
                                 ((∃ n, v' = Sum.inl n ∧ Number n = v ∧ s = s') ∨ ∃ b, v' = Sum.inr b ∧ Boolv b = v ∧ s = s')) ∨
                              ∃ v183 v184,
                                v127 = v183::v184 ∧
                                do_int_app (Smallnum smallop) (Number i'10'::Number j::witness::v183::v184) = some v ∧
                                s = s'))) ∨
                       (∃ v164, v' = Word64 v164 ∧ do_int_app v60 (Word64 v164::Number j::witness::v127) = some v ∧ s = s') ∨
                       (∃ v165 v166,
                          v' = Block v165 v166 ∧ do_int_app v60 (Block v165 v166::Number j::witness::v127) = some v ∧
                          s = s') ∨
                       (∃ v167,
                          v' = CodePtr v167 ∧ do_int_app v60 (CodePtr v167::Number j::witness::v127) = some v ∧ s = s') ∨
                       ∃ v168 v169,
                         v' = RefPtr v168 v169 ∧ do_int_app v60 (RefPtr v168 v169::Number j::witness::v127) = some v ∧
                         s = s')) ∨
                 (∃ v143, v120 = Word64 v143 ∧ do_int_app v60 (v'::Word64 v143::witness::v127) = some v ∧ s = s') ∨
                 (∃ v144 v145,
                    v120 = Block v144 v145 ∧ do_int_app v60 (v'::Block v144 v145::witness::v127) = some v ∧ s = s') ∨
                 (∃ v146, v120 = CodePtr v146 ∧ do_int_app v60 (v'::CodePtr v146::witness::v127) = some v ∧ s = s') ∨
                 ∃ v147 v148,
                   v120 = RefPtr v147 v148 ∧ do_int_app v60 (v'::RefPtr v147 v148::witness::v127) = some v ∧ s = s')))) ∨
       (∃ wordop, op = WordOp wordop ∧ do_word_app wordop (v'::vs1) = some v ∧ s = s') ∨
       (∃ v62,
          op = BlockOp v62 ∧
          ((∃ tag, v62 = Cons tag ∧ Block tag (v'::vs1) = v ∧ s = s') ∨
           (∃ n'',
              v62 = ElemAt n'' ∧ vs1 = [] ∧
              ((∃ tag'3' xs'3', v' = Block tag'3' xs'3' ∧ n'' < List.length xs'3' ∧ (EL (n'') xs'3') = v ∧ s = s') ∨
               ∃ v229 ptr' xs,
                 v' = RefPtr v229 ptr' ∧ FLOOKUP s.refs ptr' = some (ValueArray xs) ∧ n'' < List.length xs ∧ (EL (n'') xs) = v ∧
                 s = s')) ∨
           (∃ n'5' l' tag'9' xs'7',
              v62 = TagLenEq n'5' l' ∧ v' = Block tag'9' xs'7' ∧ vs1 = [] ∧
              Boolv (tag'9' = n'5' ∧ List.length xs'7' = l') = v ∧ s = s') ∨
           (∃ l tag'8' xs'6', v62 = LenEq l ∧ v' = Block tag'8' xs'6' ∧ vs1 = [] ∧ Boolv (List.length xs'6' = l) = v ∧ s = s') ∨
           (∃ n'4' tag'7' xs'5', v62 = TagEq n'4' ∧ v' = Block tag'7' xs'5' ∧ vs1 = [] ∧ Boolv (tag'7' = n'4') = v ∧ s = s') ∨
           (∃ tag'4' xs'4', v62 = LengthBlock ∧ v' = Block tag'4' xs'4' ∧ vs1 = [] ∧ Number (int_of_num (List.length xs'4')) = v ∧ s = s') ∨
           onBool v62 ((∃ tag ys i,
              v62 = BoundsCheckBlock ∧ v' = Block tag ys ∧ vs1 = [Number i] ∧ Boolv (0 ≤ i ∧ i < int_of_num (List.length ys)) = v ∧ s = s') ∨
           (∃ tag' v361 xs' xs len lower,
              v62 = ConsExtend tag' ∧ v' = Block v361 xs' ∧
              vs1 = Number lower::Number len::Number (int_of_num (List.length xs) + len)::xs ∧ ¬(lower < 0) ∧ ¬(len < 0) ∧
              ¬(lower + len > int_of_num (List.length xs')) ∧ int_of_num (List.length xs) + len ≠ 0 ∧
              Block tag' (xs ++ TAKE (Num len) (DROP (Num lower) xs')) = v ∧ s = s') ∨
           (∃ n'3' vs, v62 = FromList n'3' ∧ vs1 = [] ∧ v_to_list v' = some vs ∧ Block n'3' vs = v ∧ s = s') ∨
           (∃ x2 xs ys,
              v62 = ListAppend ∧ vs1 = [x2] ∧ v_to_list v' = some xs ∧ v_to_list x2 = some ys ∧ list_to_v (xs ++ ys) = v ∧
              s = s') ∨
           (∃ x2'' n, v62 = closLang.Equal ∧ vs1 = [x2''] ∧ do_cmp s.refs v' x2'' = Cmp_val n ∧ Boolv (n = 0) = v ∧ s = s') ∨
           (∃ x2' n, v62 = PolyCompare ∧ vs1 = [x2'] ∧ do_cmp s.refs v' x2' = Cmp_val n ∧ Number n = v ∧ s = s') ∨
           (∃ x2'3' n,
              v62 = PtrEqual ∧ vs1 = [x2'3'] ∧ do_cmp s.refs v' x2'3' = Cmp_val n ∧
              Boolv (n = 0 ∧ s.ptr_eq_oracle 0 0) = v ∧
              { s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle } = s') ∨
           ∃ v207,
             v62 = EqualConst v207 ∧ vs1 = [] ∧
             ((∃ i j, v207 = closLang.const_part.Int i ∧ v' = Number j ∧ Boolv (i = j) = v ∧ s = s') ∨
              (∃ i'' v22 p l,
                 v207 = Str i'' ∧ v' = RefPtr v22 p ∧ FLOOKUP s.refs p = some (ByteArray True l) ∧
                 Boolv (l = List.map (n2w ∘ ORD) (mlstring.explode i'')) = v ∧ s = s') ∨
              ∃ i' j, v207 = W64 i' ∧ v' = Word64 j ∧ Boolv (i' = j) = v ∧ s = s')))) ∨
       (∃ v63,
          op = GlobOp v63 ∧ vs1 = [] ∧
          ((∃ v529 i,
              v63 = Global v529 ∧ v' = Number i ∧ ¬(i < 0) ∧
              closSem.get_global (Num i + clos_to_bvl.num_added_globals) s.globals = some (some v) ∧ s = s') ∨
           (∃ n' v2,
              v63 = SetGlobal n' ∧ closSem.get_global n' s.globals = some v2 ∧ bvlSem.Unit = v ∧
              { s with globals := LUPDATE (some v') n' s.globals } = s') ∨
           ∃ i',
             v63 = AllocGlobal ∧ v' = Number i' ∧ ¬(i' < 0) ∧ bvlSem.Unit = v ∧
             { s with globals := s.globals ++ REPLICATE (Num i') none } = s')) ∨
       (∃ v64,
          op = MemOp v64 ∧
          (v64 = Ref ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
           { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ValueArray (v'::vs1)) } = s' ∨
           (∃ v593 ptr'10' x i'9' xs,
              v64 = Update ∧ v' = RefPtr v593 ptr'10' ∧ vs1 = [Number i'9', x] ∧
              FLOOKUP s.refs ptr'10' = some (ValueArray xs) ∧ 0 ≤ i'9' ∧ i'9' < int_of_num (List.length xs) ∧ bvlSem.Unit = v ∧
              { s with refs := FUPDATE s.refs (ptr'10', ValueArray (LUPDATE x (Num i'9') xs)) } = s') ∨
           (∃ i'',
              v64 = El ∧ vs1 = [Number i''] ∧
              ((∃ tag'' xs'', v' = Block tag'' xs'' ∧ (0 ≤ i'' ∧ Num i'' < List.length xs'') ∧ (EL (Num i'') xs'') = v ∧ s = s') ∨
               ∃ v659 ptr xs,
                 v' = RefPtr v659 ptr ∧ FLOOKUP s.refs ptr = some (ValueArray xs) ∧ 0 ≤ i'' ∧ i'' < int_of_num (List.length xs) ∧
                 (EL (Num i'') xs) = v ∧ s = s')) ∨
           (∃ v677 ptr'' xs,
              v64 = Length ∧ v' = RefPtr v677 ptr'' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'' = some (ValueArray xs) ∧
              Number (int_of_num (List.length xs)) = v ∧ s = s') ∨
           (∃ v699 ptr'3' v13 xs,
              v64 = LengthByte ∧ v' = RefPtr v699 ptr'3' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'3' = some (ByteArray v13 xs) ∧
              Number (int_of_num (List.length xs)) = v ∧ s = s') ∨
           (∃ i'3' w,
              v64 = RefByte False ∧ vs1 = [Number (int_of_num (w2n w))] ∧ v' = Number i'3' ∧ 0 ≤ i'3' ∧
              RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray False (REPLICATE (Num i'3') w)) } = s') ∨
           (∃ v'' i'4',
              v64 = RefArray ∧ vs1 = [v''] ∧ v' = Number i'4' ∧ 0 ≤ i'4' ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ValueArray (REPLICATE (Num i'4') v'')) } = s') ∨
           (∃ neq v799 ptr'4' b' stop start v13 ws,
              v64 = ScanByte neq ∧ vs1 = [Number stop, Number b', RefPtr v799 ptr'4'] ∧ v' = Number start ∧
              FLOOKUP s.refs ptr'4' = some (ByteArray v13 ws) ∧ 0 ≤ start ∧ start ≤ int_of_num (List.length ws) ∧ 0 ≤ stop ∧
              stop ≤ int_of_num (List.length ws) ∧ 0 ≤ b' ∧ b' < 256 ∧
              (Num stop ≤ Num start ∧ Number (int_of_num (Num stop)) = v ∧ s = s' ∨
               ¬(Num stop ≤ Num start) ∧
               Number
                 (int_of_num (Num start + List.length (Prod.fst (SPLITP (fun w => w = i2w b' ↔ ¬neq) (DROP (Num start) (TAKE (Num stop) ws)))))) = v ∧
               s = s')) ∨
           (∃ v863 ptr'5' i'5' v13 ws,
              v64 = DerefByte ∧ v' = RefPtr v863 ptr'5' ∧ vs1 = [Number i'5'] ∧
              FLOOKUP s.refs ptr'5' = some (ByteArray v13 ws) ∧ 0 ≤ i'5' ∧ i'5' < int_of_num (List.length ws) ∧
              Number (int_of_num (w2n (EL (Num i'5') ws))) = v ∧ s = s') ∨
           (∃ v903 ptr'6' i'6' f bs w,
              v64 = UpdateByte ∧ v' = RefPtr v903 ptr'6' ∧ vs1 = [Number i'6', Number (int_of_num (w2n w))] ∧
              FLOOKUP s.refs ptr'6' = some (ByteArray f bs) ∧ 0 ≤ i'6' ∧ i'6' < int_of_num (List.length bs) ∧ bvlSem.Unit = v ∧
              { s with refs := FUPDATE s.refs (ptr'6', ByteArray f (LUPDATE w (Num i'6') bs)) } = s') ∨
           (∃ v961 ptr'7' i'7' v13 ws,
              v64 = DerefBit ∧ v' = RefPtr v961 ptr'7' ∧ vs1 = [Number i'7'] ∧
              FLOOKUP s.refs ptr'7' = some (ByteArray v13 ws) ∧ 0 ≤ i'7' ∧ i'7' < int_of_num (8 * List.length ws) ∧
              Boolv (fcp_index (EL (Num i'7' / 8) ws) (Num i'7' % 8)) = v ∧ s = s') ∨
           (∃ v1001 ptr'8' v'' i'8' f bs,
              v64 = UpdateBit ∧ v' = RefPtr v1001 ptr'8' ∧ vs1 = [Number i'8', v''] ∧
              FLOOKUP s.refs ptr'8' = some (ByteArray f bs) ∧ 0 ≤ i'8' ∧ i'8' < int_of_num (8 * List.length bs) ∧
              (v'' = Boolv True ∨ v'' = Boolv False) ∧ bvlSem.Unit = v ∧
              { s with refs := FUPDATE s.refs (ptr'8', ByteArray f (LUPDATE (FCP_UPDATE (Num i'8' % 8) (v'' = Boolv True) (EL (Num i'8' / 8) bs)) (Num i'8' / 8) bs)) } =
              s') ∨
           (∃ wss,
              v64 = ConcatByteVec ∧ vs1 = [] ∧
              (option_some fun wss => ∃ ps,
                 v_to_list v' = some (List.map (RefPtr True) ps) ∧ List.map (FLOOKUP s.refs) ps = List.map (some ∘ ByteArray True) wss) =
              some wss ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray True (FLAT wss)) } = s') ∨
           (∃ v570,
              v64 = CopyWord v570 ∧
              ((∃ len'' srcoff',
                  v570 ∧ vs1 = [Number srcoff', Number len''] ∧
                  ((∃ tag'6' ws' ds,
                      v' = Block tag'6' ws' ∧ copy_array (ws',srcoff') len'' none = some ds ∧ Block 0 ds = v ∧ s = s') ∨
                   ∃ v1093 src' ws ds,
                     v' = RefPtr v1093 src' ∧ FLOOKUP s.refs src' = some (ValueArray ws) ∧
                     copy_array (ws,srcoff') len'' none = some ds ∧ Block 0 ds = v ∧ s = s')) ∨
               ∃ v1107 dst dstoff len' srcoff,
                 ¬v570 ∧ vs1 = [Number srcoff, Number len', RefPtr v1107 dst, Number dstoff] ∧
                 ((∃ tag'5' ws ds ds',
                     v' = Block tag'5' ws ∧ FLOOKUP s.refs dst = some (ValueArray ds) ∧
                     copy_array (ws,srcoff) len' (some (ds,dstoff)) = some ds' ∧ bvlSem.Unit = v ∧
                     { s with refs := FUPDATE s.refs (dst, ValueArray ds') } = s') ∨
                  ∃ v1171 src ws ds ds',
                    v' = RefPtr v1171 src ∧ FLOOKUP s.refs src = some (ValueArray ws) ∧
                    FLOOKUP s.refs dst = some (ValueArray ds) ∧
                    copy_array (ws,srcoff) len' (some (ds,dstoff)) = some ds' ∧ bvlSem.Unit = v ∧
                    { s with refs := FUPDATE s.refs (dst, ValueArray ds') } = s'))) ∨
           (∃ v571,
              v64 = CopyByte v571 ∧
              ((∃ v1189 src'' len'4' srcoff'3' v13 ws ds,
                  v571 ∧ v' = RefPtr v1189 src'' ∧ vs1 = [Number srcoff'3', Number len'4'] ∧
                  FLOOKUP s.refs src'' = some (ByteArray v13 ws) ∧ copy_array (ws,srcoff'3') len'4' none = some ds ∧
                  RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
                  { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray True ds) } = s') ∨
               ∃ v1189 src'' v1243 dst' dstoff' len'3' srcoff'' v17 ws fl ds ds',
                 ¬v571 ∧ v' = RefPtr v1189 src'' ∧
                 vs1 = [Number srcoff'', Number len'3', RefPtr v1243 dst', Number dstoff'] ∧
                 FLOOKUP s.refs src'' = some (ByteArray v17 ws) ∧ FLOOKUP s.refs dst' = some (ByteArray fl ds) ∧
                 copy_array (ws,srcoff'') len'3' (some (ds,dstoff')) = some ds' ∧ bvlSem.Unit = v ∧
                 { s with refs := FUPDATE s.refs (dst', ByteArray fl ds') } = s')) ∨
           (∃ ns,
              v64 = FromListByte ∧ vs1 = [] ∧
              (option_some fun ns => v_to_list v' = some (List.map (Number ∘ int_of_num) ns) ∧ EVERY (fun n => n < 256) ns) = some ns ∧
              RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
              { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ByteArray True (List.map n2w ns)) } = s') ∨
           (∃ v1319 ptr'9' f bs,
              v64 = ToListByte ∧ v' = RefPtr v1319 ptr'9' ∧ vs1 = [] ∧ FLOOKUP s.refs ptr'9' = some (ByteArray f bs) ∧
              list_to_v (List.map (fun b => Number (int_of_num (w2n b))) bs) = v ∧ s = s') ∨
           (∃ b'3' cmp v1341 s1 v1359 s2 v17 ws1 v39 ws2,
              v64 = StringCmp b'3' cmp ∧ v' = RefPtr v1341 s1 ∧ vs1 = [RefPtr v1359 s2] ∧
              FLOOKUP s.refs s1 = some (ByteArray v17 ws1) ∧ FLOOKUP s.refs s2 = some (ByteArray v39 ws2) ∧
              Boolv (semanticPrimitives.str_cmp b'3' cmp (mlstring.implode (List.map (CHR ∘ w2n) ws1)) (mlstring.implode (List.map (CHR ∘ w2n) ws2))) = v ∧ s = s') ∨
           (∃ v1381 dst'' v1399 src'3' v17 ws fl ds ds1,
              v64 = XorByte ∧ v' = RefPtr v1381 dst'' ∧ vs1 = [RefPtr v1399 src'3'] ∧
              FLOOKUP s.refs src'3' = some (ByteArray v17 ws) ∧ FLOOKUP s.refs dst'' = some (ByteArray fl ds) ∧
              xor_bytes ws ds = some ds1 ∧ bvlSem.Unit = v ∧ { s with refs := FUPDATE s.refs (dst'', ByteArray fl ds1) } = s') ∨
           (∃ v26 ptr i ws,
              v64 = BoundsCheckArray ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = some (ValueArray ws) ∧ Boolv (0 ≤ i ∧ i < int_of_num (List.length ws)) = v ∧ s = s') ∨
           (∃ v26 ptr i v13 ws,
              v64 = BoundsCheckBit ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = some (ByteArray v13 ws) ∧ Boolv (0 ≤ i ∧ i < int_of_num (8 * List.length ws)) = v ∧ s = s') ∨
           (∃ v574 v26 ptr i v13 ws,
              v64 = BoundsCheckByte v574 ∧ v' = RefPtr v26 ptr ∧ vs1 = [Number i] ∧
              FLOOKUP s.refs ptr = some (ByteArray v13 ws) ∧
              Boolv (0 ≤ i ∧ (¬v574 ∨ i ≤ int_of_num (List.length ws)) ∧ (v574 ∨ i < int_of_num (List.length ws))) = v ∧ s = s') ∨
           ∃ v1420 v1434, v64 = ConfigGC ∧ vs1 = [Number v1420] ∧ v' = Number v1434 ∧ bvlSem.Unit = v ∧ s = s')) ∨
       op = Install ∧ do_install (α := bvlSem.v) (v'::vs1) s = Rval (v,s') ∨
       ∃ v65,
         op = ThunkOp v65 ∧
         (match v65 with
          | ast.AllocThunk m =>
              if bad_thunk_update m v' s.refs then
                match vs1 with | [] => Rerr (Rabort Rtype_error) | v26::v27 => Rerr (Rabort Rtype_error)
              else
                (match vs1 with
                 | [] =>
                     Rval
                       (RefPtr False (LEAST (fun ptr => ptr ∉ FDOM s.refs)),
                        { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), bvlSem.Thunk m v') })
                 | v26::v27 => Rerr (Rabort Rtype_error))
          | ast.UpdateThunk m' =>
            list_CASE vs1 (Rerr (Rabort Rtype_error))
              (fun v'' v31 =>
                 v_CASE v' (fun v39 => Rerr (Rabort Rtype_error)) (fun v40 => Rerr (Rabort Rtype_error))
                   (fun v41 v42 => Rerr (Rabort Rtype_error)) (fun v43 => Rerr (Rabort Rtype_error))
                   (fun v44 =>
                      if v44 then
                        (fun ptr => match v31 with | [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else if bad_thunk_update m' v'' s.refs then
                        (fun ptr => match v31 with | [] => Rerr (Rabort Rtype_error) | v48::v49 => Rerr (Rabort Rtype_error))
                      else
                        (fun ptr =>
                           match v31 with
                           | [] =>
                               (match FLOOKUP s.refs ptr with
                                | none => Rerr (Rabort Rtype_error)
                                | some (ValueArray v13) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.ByteArray v14 v15) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.Thunk Evaluated v17) => Rerr (Rabort Rtype_error)
                                | some (bvlSem.Thunk NotEvaluated v17) => Rval (bvlSem.Unit,{ s with refs := FUPDATE s.refs (ptr, bvlSem.Thunk m' v'') })
                                | some (MutBlock v18 v19 v20 v21 v22) => Rerr (Rabort Rtype_error))
                           | v48::v49 => Rerr (Rabort Rtype_error))))
          | ast.ForceThunk => Rerr (Rabort Rtype_error)) = (Rval (v,s') : result (bvlSem.v × state κ φ) bvlSem.v)

def valBool (P Q : Prop) (bo : block_op) (rest : Prop) :=
  ((∃ test, bo = BoolTest test) ∧ P) ∨ bo = BoolNot ∧ Q ∨ rest

def valSpec (op : closLang.op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) :=
  valCases op s v s' x xs (valBool P Q) ↔
  if ∃ test, op = BlockOp (BoolTest test) then P else
  if op = BlockOp BoolNot then Q else do_app op (x::xs) s = Rval (v,s')

theorem bvalFlat {α} (l : List (List α)) : FLAT l = l.flatten := by
  induction l <;> simp_all [FLAT]

theorem bvalWord (w : word8) : i2w (w2n w : Int) = w := by
  have hn (n : Nat) : Num (n : Int) = n := by
    unfold Num
    simp only [Int.natCast_nonneg,if_true]
    exact (Int.ofNat_inj.mp (epsilon_spec (show ∃ m : Nat, (n : Int) = m from ⟨n,rfl⟩))).symm
  rw [i2w,if_neg (by omega),hn]
  simp [n2w,w2n]

theorem valMem (m : mem_op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valSpec (MemOp m) x xs s v s' P Q := by
  simp [valSpec,valCases]
  unfold do_app
  dsimp only
  split
  case h_29 =>
    simp only [bvlSem.Error,reduceCtorEq,iff_false]
    rename_i miss0 miss1 miss2 miss3 miss4 miss5 miss6 miss7 miss8 miss9 miss10 miss11 miss12 miss13 miss14 miss15 miss16 miss17 miss18 miss19 miss20 miss21 miss22 miss23 miss24 miss25 miss26 miss27
    intro h
    repeat' first
      | (apply Or.elim h <;> clear h <;> intro h)
      | (apply Exists.elim h; clear h; intro a h)
      | (obtain ⟨h1,h⟩ := h; subst_vars)
    all_goals try first
      | exact miss0 rfl
      | exact miss1 _ _ _ rfl rfl
      | exact miss2 _ _ _ rfl rfl
      | exact miss3 _ _ rfl rfl
      | exact miss4 _ _ rfl rfl
      | exact miss5 _ _ _ rfl rfl
      | exact miss6 _ _ rfl rfl
      | exact miss7 _ _ _ _ _ _ rfl rfl
      | exact miss8 _ _ _ rfl rfl
      | exact miss9 _ _ _ _ rfl rfl
      | exact miss10 _ _ _ rfl rfl
      | exact miss11 _ _ _ _ rfl rfl
      | exact miss12 _ rfl rfl
      | exact miss13 _ rfl rfl
      | exact miss14 _ _ rfl rfl
      | exact miss15 _ _ _ _ _ _ _ _ rfl rfl
      | exact miss16 _ _ _ _ _ _ _ _ rfl rfl
      | exact miss17 _ _ _ _ _ rfl rfl
      | exact miss18 _ _ _ _ _ rfl rfl
      | exact miss19 _ _ _ _ _ _ _ _ rfl rfl
      | exact miss20 _ _ _ _ _ rfl rfl
      | exact miss21 _ _ _ _ rfl rfl
      | exact miss22 _ _ _ _ _ _ rfl rfl
      | exact miss23 _ _ _ _ rfl rfl
      | exact miss24 _ _ _ _ rfl rfl
      | exact miss25 _ _ _ rfl rfl
      | exact miss26 _ _ _ rfl rfl
      | exact miss27 _ _ rfl rfl
    obtain ⟨_,rfl⟩ := ‹∃ n, xs = [Number n]›
    obtain ⟨_,rfl⟩ := ‹∃ n, x = Number n›
    exact miss27 _ _ rfl rfl
  case h_23 => simp
  all_goals
    rename_i he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    simp [bvlSem.Error, LENGTH, int_of_num, and_assoc, -eq_iff_iff, exists_and_left,exists_and_right]
  all_goals
    repeat' first
      | (rfl)
      | (split <;> try simp_all [and_assoc,-eq_iff_iff,exists_and_left,exists_and_right])

  all_goals try grind (splits := 4) only
  · rename_i h
    constructor
    · rintro ⟨_,_,rfl,rfl,_,hr⟩
      rw [bvalWord]
      exact hr
    · obtain ⟨h1,w,rfl⟩ := h
      rw [bvalWord]
      exact fun hr => ⟨_,_,rfl,rfl,h1,hr⟩
  · rename_i h
    constructor
    · rintro ⟨_,_,_,rfl,rfl,rfl,_,hr⟩
      rw [bvalWord]
      exact hr
    · obtain ⟨_,h1,w,rfl⟩ := h
      rw [bvalWord]
      exact fun hr => ⟨_,_,_,rfl,rfl,rfl,h1,hr⟩
  · simp [bvalFlat]
  · intro; rfl

theorem valBlock (m : block_op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valSpec (BlockOp m) x xs s v s' P Q := by
  simp [valSpec,valCases,valBool]
  by_cases ht : ∃ a, m = BoolTest a
  · obtain ⟨a,rfl⟩ := ht
    simp
  by_cases hn : m = BoolNot
  · subst m; simp
  simp only [if_false, hn,ht,false_and,false_or]
  unfold do_app
  dsimp only
  split
  case h_19 =>
    simp only [bvlSem.Error,reduceCtorEq,iff_false]
    rename_i miss0 miss1 miss2 miss3 miss4 miss5 miss6 miss7 miss8 miss9 miss10 miss11 miss12 miss13 miss14 miss15 miss16 miss17
    intro h
    repeat' first
      | (apply Or.elim h <;> clear h <;> intro h)
      | (apply Exists.elim h; clear h; intro a h)
      | (obtain ⟨h1,h⟩ := h; subst_vars)
    all_goals try first
      | exact miss0 _ rfl
      | exact miss1 _ rfl rfl
      | exact miss2 _ _ _ rfl rfl
      | exact miss3 _ _ _ _ _ _ _ rfl rfl
      | exact miss4 _ _ _ rfl rfl
      | exact miss5 _ rfl rfl
      | exact miss6 _ _ _ rfl rfl
      | exact miss7 _ _ rfl rfl
      | exact miss8 _ _ rfl rfl
      | exact miss9 _ _ rfl rfl
      | exact miss10 _ _ _ rfl rfl
      | exact miss11 _ _ _ rfl rfl
      | exact miss12 _ _ _ _ rfl rfl
      | exact miss13 _ _ rfl rfl
      | exact miss14 _ _ rfl rfl
      | exact miss15 _ _ rfl rfl
      | exact miss16 _ _ rfl rfl
      | exact miss17 _ _ _ rfl rfl
    obtain ⟨_,rfl⟩ := h1
    exact miss10 _ _ _ rfl rfl
  case h_1 => contradiction
  case h_3 => simp
  case h_5 => exact False.elim (ht ⟨_,rfl⟩)
  case h_6 => contradiction
  all_goals
    rename_i he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    simp [bvlSem.Error, LENGTH, int_of_num, and_assoc, -eq_iff_iff, exists_and_left,exists_and_right]
  all_goals
    repeat' first
      | (rfl)
      | (split <;> try simp_all [and_assoc,-eq_iff_iff,exists_and_left,exists_and_right])

  all_goals try grind (splits := 4) only

theorem valInt (m : int_op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valSpec (IntOp m) x xs s v s' P Q := by
  simp [valSpec,valCases,-eq_iff_iff]
  have plain (m : int_op) (l : List bvlSem.v)
      (h : ∀ op i j y, m = Smallnum op → l = [Number i,Number j,y] → False) :
      do_app (IntOp m) l s = Rval (v,s') ↔ do_int_app m l = some v ∧ s = s' := by
    cases m <;> simp only [do_app]
    all_goals first
      | (split <;> simp_all [bvlSem.Error]; done)
      | skip
    rename_i so
    split
    · exact False.elim (h so _ _ _ rfl rfl)
    · split <;> simp_all [bvlSem.Error]
  rcases xs with _|⟨y,_|⟨z,zs⟩⟩
  · rw [plain m _ (by simp)]
    simp [and_assoc,exists_and_left]
  · rw [plain m _ (by simp)]
    simp [and_assoc,exists_and_left]
  · simp [-eq_iff_iff,and_assoc,exists_and_left]
    cases y
    all_goals try (rw [plain m _ (by simp)]; simp [-eq_iff_iff,and_assoc,exists_and_left,exists_and_right]; done)
    cases x
    all_goals try (rw [plain m _ (by simp)]; simp [-eq_iff_iff,and_assoc,exists_and_left,exists_and_right]; done)
    cases m
    all_goals try (rw [plain _ _ (by simp)]; simp [-eq_iff_iff,and_assoc,exists_and_left]; done)
    cases zs
    · simp [do_app,bvlSem.Error]
      repeat' first | rfl | (split <;> try simp_all [-eq_iff_iff])
      all_goals grind only
    · rw [plain _ _ (by simp)]
      simp [and_assoc,exists_and_left]

theorem valGlob (m : glob_op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valSpec (GlobOp m) x xs s v s' P Q := by
  simp [valSpec,valCases]
  cases xs <;> cases m <;> cases x <;> simp [do_app,bvlSem.Error]
  all_goals
    repeat' first
      | rfl
      | (split <;> try simp_all)
  all_goals grind only

theorem valFFI (m : mlstring.mlstring) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valSpec (FFI m) x xs s v s' P Q := by
  simp [valSpec,valCases,do_app,bvlSem.Error,-eq_iff_iff]
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    simp [and_assoc,-eq_iff_iff,exists_and_left,exists_and_right]
    repeat' first | rfl | (split <;> try simp_all [and_assoc,-eq_iff_iff,exists_and_left,exists_and_right])
    all_goals grind only
  · rename_i h
    simp only [reduceCtorEq,iff_false]
    rintro ⟨_,_,rfl,_,_,rfl,_⟩
    exact h _ _ _ _ rfl

theorem valThunk (m : ast.thunk_op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valSpec (ThunkOp m) x xs s v s' P Q := by
  simp [valSpec,valCases]
  cases m <;> rcases xs with _|⟨y,_|⟨z,ys⟩⟩ <;> cases x <;>
    simp [do_app,bvlSem.Error,list_CASE,v_CASE]
  all_goals repeat' first | rfl | (split <;> try simp_all)
  all_goals grind only

theorem valNil (op : closLang.op) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ) :
    do_app op [] s = Rval (v,s') ↔
      ((∃ n'6', op = Label n'6' ∧ n'6' ∈ sptree.domain s.code ∧ CodePtr n'6' = v ∧ s = s') ∨
       (∃ v60, op = IntOp v60 ∧ do_int_app v60 [] = some v ∧ s = s') ∨
       (∃ wordop, op = WordOp wordop ∧ do_word_app wordop [] = some v ∧ s = s') ∨
       (∃ v62,
          op = BlockOp v62 ∧
          ((∃ tag, v62 = Cons tag ∧ Block tag [] = v ∧ s = s') ∨
           ∃ parts rs, v62 = Build parts ∧ do_build_const parts s.refs = (v,rs) ∧ { s with refs := rs } = s')) ∨
       (∃ n, op = GlobOp (Global n) ∧ closSem.get_global n s.globals = some (some v) ∧ s = s') ∨
       op = MemOp Ref ∧ RefPtr True (LEAST (fun ptr => ptr ∉ FDOM s.refs)) = v ∧
       { s with refs := FUPDATE s.refs ((LEAST (fun ptr => ptr ∉ FDOM s.refs)), ValueArray []) } = s' ∨
       op = Install ∧ do_install (α := bvlSem.v) [] s = Rval (v,s')) := by
  cases op
  case IntOp i => cases i <;> simp [do_app,bvlSem.Error] <;> split <;> simp_all
  case BlockOp b =>
    cases b <;> simp [do_app,bvlSem.Error]
    rename_i parts
    cases do_build_const parts s.refs <;> simp [and_assoc]
  case MemOp m => cases m <;> simp [do_app,bvlSem.Error]
  case GlobOp g => cases g <;> simp [do_app,bvlSem.Error] <;> split <;> simp_all
  case ThunkOp m => cases m <;> simp [do_app,bvlSem.Error]
  all_goals simp [do_app,bvlSem.Error]
  all_goals split <;> simp_all

theorem valBools : Boolv True ≠ Boolv False := by
  simp [Boolv, backend_common.bool_to_tag,backend_common.true_tag,backend_common.false_tag]

theorem valTest (x : bvlSem.v) (xs : List bvlSem.v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (test : ast.test) (h : x = Boolv True ∨ x = Boolv False) :
    do_app (BlockOp (BoolTest test)) (x::xs) s = Rval (v,s') ↔
      ∃ v2 l, xs = v2::l ∧ (v2 = Boolv True ∨ v2 = Boolv False) ∧
        (v2 ≠ Boolv True ∧ v2 ≠ Boolv False ∨ l = [] ∧ Boolv (x = v2) = v ∧ s = s') := by
  rcases xs with _|⟨y,_|⟨z,zs⟩⟩ <;> simp [do_app,bvlSem.Error] <;>
    (repeat' split) <;> grind only

theorem valAll (op : closLang.op) (x : v) (xs : List v) (s : state κ φ) (v : bvlSem.v) (s' : state κ φ)
    (P Q : Prop) : valCases op s v s' x xs (valBool P Q) ↔
      if ∃ test, op = BlockOp (BoolTest test) then P else
      if op = BlockOp BoolNot then Q else do_app op (x::xs) s = Rval (v,s') := by
  cases op
  case FFI => exact valFFI _ _ _ _ _ _ _ _
  case IntOp => exact valInt _ _ _ _ _ _ _ _
  case GlobOp => exact valGlob _ _ _ _ _ _ _ _
  case BlockOp => exact valBlock _ _ _ _ _ _ _ _
  case MemOp => exact valMem _ _ _ _ _ _ _ _
  case ThunkOp => exact valThunk _ _ _ _ _ _ _ _
  all_goals simp [valCases,do_app,bvlSem.Error]
  split <;> simp_all

end Aux.M10PartC

