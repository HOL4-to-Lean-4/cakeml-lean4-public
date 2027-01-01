import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.AstCanonicalDefs
import CakeML.Basis.AstProg
import CakeML.Translator.TypeRepCanonical
import CakeML.Translator.TypeRepPreludeCanonical
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Compiler.Repl.EvaluateSkip
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace astCanonical
set_option autoImplicit false
open HOL
open AstProg (ARITH_TYPE ARITH_v AST_T_TYPE AST_T_v AST_T_v_aux_1 DEC_TYPE DEC_v DEC_v_aux_1 DIV_ROUND_TYPE DIV_ROUND_v EXP_TYPE EXP_v EXP_v_aux_1 EXP_v_aux_2 EXP_v_aux_3 EXP_v_aux_4 EXP_v_aux_5 EXP_v_aux_6 ID_TYPE ID_v LIT_TYPE LIT_v LOCS_TYPE LOCS_v LOP_TYPE LOP_v OPB_TYPE OPB_v OP_TYPE OP_v PAT_TYPE PAT_v PAT_v_aux_1 PRIM_TYPE_TYPE PRIM_v_v SHAPE_ASSERT_TYPE SHAPE_ASSERT_v SHAPE_ASSERT_v_aux_1 SHIFT_TYPE SHIFT_v TEST_TYPE TEST_v THUNK_MODE_TYPE THUNK_MODE_v THUNK_OP_TYPE THUNK_OP_v WORD_SIZE_TYPE WORD_SIZE_v)
open ast (Aalloc AallocEmpty AallocFixed Alength App Arith Assert Asub Asub_unsafe Atapp Attup Atvar Aupdate Aupdate_unsafe Aw8ScanEq Aw8ScanNeq Aw8alloc Aw8length Aw8sub Aw8subBit Aw8subBit_unsafe Aw8sub_unsafe Aw8update Aw8updateBit Aw8updateBit_unsafe Aw8update_unsafe Con ConfigGC CopyArrArr CopyArrVec CopyAw8Aw8 CopyAw8Str CopyStrAw8 CopyStrStr CopyVecArr CopyVecVec Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Env_id Equality Eval Explode FFI FromTo Fun Handle Ident If Implode Lannot Let Letrec ListAppend Lit Log Mat Opapp Opassign Opderef Open Opref PolyCompare PtrEq Raise StrScanEq StrScanNeq Strcat Strlen Strsub Strsub_unsafe Tannot Test ThunkOp UnsafeIndexArith UnsafeIndexTest VfromList Vlength Vsub Vsub_unsafe XorAw8Str_unsafe arith ast_t dec div_round exp locs lop op opb pat prim_type shape_assert shift test thunk_mode thunk_op word_size)
open evaluate_skip (stamp_rel v_rel)
open ml_translator (BOOL_v EqualityType IsTypeRep LIST_TYPE LIST_v PAIR_v STRING_TYPE)
open mlstring (implode mlstring)
open semanticPrimitives (TypeStamp list_type_num stamp v)
open std_prelude (OPTION_v)
open typeRepCanonical (instantiated_datatype_signature type_rep_complete)
open typeRepPreludeCanonical (option_rep_signature)
open typeSoundInvariants (ctMap_has_lists ctMap_ok datatype_signature store_t)
open typeSystem (Tapp Tchar Tint Tlist Tstring Tvar Tword64 Tword8 prim_type_nums t type_name_subst)

/- HOL4: nsLookup (ast_canonical_tenvT base identities) (Short «lit») = SOME ([],Tapp (MAP Tvar []) (identities «lit»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «id») =
  SOME ([«'m»; «'n»],Tapp (MAP Tvar [«'m»; «'n»]) (identities «id»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «ast_t») = SOME ([],Tapp (MAP Tvar []) (identities «ast_t»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «pat») = SOME ([],Tapp (MAP Tvar []) (identities «pat»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «lop») = SOME ([],Tapp (MAP Tvar []) (identities «lop»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «shift») = SOME ([],Tapp (MAP Tvar []) (identities «shift»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «word_size») =
  SOME ([],Tapp (MAP Tvar []) (identities «word_size»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «prim_type») =
  SOME ([],Tapp (MAP Tvar []) (identities «prim_type»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «div_round») =
  SOME ([],Tapp (MAP Tvar []) (identities «div_round»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «arith») = SOME ([],Tapp (MAP Tvar []) (identities «arith»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «opb») = SOME ([],Tapp (MAP Tvar []) (identities «opb»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «test») = SOME ([],Tapp (MAP Tvar []) (identities «test»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «thunk_mode») =
  SOME ([],Tapp (MAP Tvar []) (identities «thunk_mode»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «thunk_op») =
  SOME ([],Tapp (MAP Tvar []) (identities «thunk_op»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «op») = SOME ([],Tapp (MAP Tvar []) (identities «op»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «locs») = SOME ([],Tapp (MAP Tvar []) (identities «locs»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «shape_assert») =
  SOME ([],Tapp (MAP Tvar []) (identities «shape_assert»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «exp») = SOME ([],Tapp (MAP Tvar []) (identities «exp»)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «dec») = SOME ([],Tapp (MAP Tvar []) (identities «dec»)) -/
theorem ast_canonical_type_lookups {α : Type} [Nonempty α] (base : «namespace».namespace α mlstring (List mlstring × t)) (identities : mlstring → Nat) :
    «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "lit"))) =
        some ([], Tapp (MAP Tvar []) (identities (implode (lit "lit")))) ∧
      «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "id"))) =
          some
            ([implode (lit "'m"), implode (lit "'n")],
              Tapp (MAP Tvar [implode (lit "'m"), implode (lit "'n")]) (identities (implode (lit "id")))) ∧
        «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "ast_t"))) =
            some ([], Tapp (MAP Tvar []) (identities (implode (lit "ast_t")))) ∧
          «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "pat"))) =
              some ([], Tapp (MAP Tvar []) (identities (implode (lit "pat")))) ∧
            «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "lop"))) =
                some ([], Tapp (MAP Tvar []) (identities (implode (lit "lop")))) ∧
              «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "shift"))) =
                  some ([], Tapp (MAP Tvar []) (identities (implode (lit "shift")))) ∧
                «namespace».nsLookup (ast_canonical_tenvT base identities)
                      («namespace».Short (implode (lit "word_size"))) =
                    some ([], Tapp (MAP Tvar []) (identities (implode (lit "word_size")))) ∧
                  «namespace».nsLookup (ast_canonical_tenvT base identities)
                        («namespace».Short (implode (lit "prim_type"))) =
                      some ([], Tapp (MAP Tvar []) (identities (implode (lit "prim_type")))) ∧
                    «namespace».nsLookup (ast_canonical_tenvT base identities)
                          («namespace».Short (implode (lit "div_round"))) =
                        some ([], Tapp (MAP Tvar []) (identities (implode (lit "div_round")))) ∧
                      «namespace».nsLookup (ast_canonical_tenvT base identities)
                            («namespace».Short (implode (lit "arith"))) =
                          some ([], Tapp (MAP Tvar []) (identities (implode (lit "arith")))) ∧
                        «namespace».nsLookup (ast_canonical_tenvT base identities)
                              («namespace».Short (implode (lit "opb"))) =
                            some ([], Tapp (MAP Tvar []) (identities (implode (lit "opb")))) ∧
                          «namespace».nsLookup (ast_canonical_tenvT base identities)
                                («namespace».Short (implode (lit "test"))) =
                              some ([], Tapp (MAP Tvar []) (identities (implode (lit "test")))) ∧
                            «namespace».nsLookup (ast_canonical_tenvT base identities)
                                  («namespace».Short (implode (lit "thunk_mode"))) =
                                some ([], Tapp (MAP Tvar []) (identities (implode (lit "thunk_mode")))) ∧
                              «namespace».nsLookup (ast_canonical_tenvT base identities)
                                    («namespace».Short (implode (lit "thunk_op"))) =
                                  some ([], Tapp (MAP Tvar []) (identities (implode (lit "thunk_op")))) ∧
                                «namespace».nsLookup (ast_canonical_tenvT base identities)
                                      («namespace».Short (implode (lit "op"))) =
                                    some ([], Tapp (MAP Tvar []) (identities (implode (lit "op")))) ∧
                                  «namespace».nsLookup (ast_canonical_tenvT base identities)
                                        («namespace».Short (implode (lit "locs"))) =
                                      some ([], Tapp (MAP Tvar []) (identities (implode (lit "locs")))) ∧
                                    «namespace».nsLookup (ast_canonical_tenvT base identities)
                                          («namespace».Short (implode (lit "shape_assert"))) =
                                        some ([], Tapp (MAP Tvar []) (identities (implode (lit "shape_assert")))) ∧
                                      «namespace».nsLookup (ast_canonical_tenvT base identities)
                                            («namespace».Short (implode (lit "exp"))) =
                                          some ([], Tapp (MAP Tvar []) (identities (implode (lit "exp")))) ∧
                                        «namespace».nsLookup (ast_canonical_tenvT base identities)
                                            («namespace».Short (implode (lit "dec"))) =
                                          some ([], Tapp (MAP Tvar []) (identities (implode (lit "dec")))) := by
  replayed

/- HOL4: ast_canonical_signature tenvT «lit» =
  {(«Intlit»,21,0,[],[type_name_subst tenvT (Atapp [] (Short «int»))]);
   («Char»,21,1,[],[type_name_subst tenvT (Atapp [] (Short «char»))]);
   («Strlit»,21,2,[],[type_name_subst tenvT (Atapp [] (Short «string»))]);
   («Word8»,21,3,[],[type_name_subst tenvT (Atapp [] (Short «word8»))]);
   («Word64»,21,4,[],[type_name_subst tenvT (Atapp [] (Short «word64»))]);
   («Float64»,21,5,[],[type_name_subst tenvT (Atapp [] (Short «word64»))])} ∧
  ast_canonical_signature tenvT «id» =
  {(«Short»,22,0,[«'m»; «'n»],[type_name_subst tenvT (Atvar «'n»)]);
   («Long»,22,1,[«'m»; «'n»],
    [type_name_subst tenvT (Atvar «'m»); type_name_subst tenvT (Atapp [Atvar «'m»; Atvar «'n»] (Short «id»))])} ∧
  ast_canonical_signature tenvT «ast_t» =
  {(«Atvar»,23,0,[],[type_name_subst tenvT (Atapp [] (Short «string»))]);
   («Atfun»,23,1,[],[type_name_subst tenvT (Atapp [] (Short «ast_t»)); type_name_subst tenvT (Atapp [] (Short «ast_t»))]);
   («Attup»,23,2,[],[type_name_subst tenvT (Atapp [Atapp [] (Short «ast_t»)] (Short «list»))]);
   («Atapp»,23,3,[],
    [type_name_subst tenvT (Atapp [Atapp [] (Short «ast_t»)] (Short «list»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»))])} ∧
  ast_canonical_signature tenvT «pat» =
  {(«Pany»,24,0,[],[]); («Pvar»,24,1,[],[type_name_subst tenvT (Atapp [] (Short «string»))]);
   («Plit»,24,2,[],[type_name_subst tenvT (Atapp [] (Short «lit»))]);
   («Pcon»,24,3,[],
    [type_name_subst tenvT
       (Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «pat»)] (Short «list»))]);
   («Pref»,24,4,[],[type_name_subst tenvT (Atapp [] (Short «pat»))]);
   («Pas»,24,5,[],[type_name_subst tenvT (Atapp [] (Short «pat»)); type_name_subst tenvT (Atapp [] (Short «string»))]);
   («Ptannot»,24,6,[],[type_name_subst tenvT (Atapp [] (Short «pat»)); type_name_subst tenvT (Atapp [] (Short «ast_t»))])} ∧
  ast_canonical_signature tenvT «lop» = {(«Andalso»,25,0,[],[]); («Orelse»,25,1,[],[])} ∧
  ast_canonical_signature tenvT «shift» =
  {(«Lsl»,26,0,[],[]); («Lsr»,26,1,[],[]); («Asr»,26,2,[],[]); («Ror»,26,3,[],[])} ∧
  ast_canonical_signature tenvT «word_size» = {(«W8»,27,0,[],[]); («W64»,27,1,[],[])} ∧
  ast_canonical_signature tenvT «prim_type» =
  {(«Boolt»,28,0,[],[]); («Intt»,28,1,[],[]); («Chart»,28,2,[],[]); («Strt»,28,3,[],[]);
   («Wordt»,28,4,[],[type_name_subst tenvT (Atapp [] (Short «word_size»))]); («Float64t»,28,5,[],[])} ∧
  ast_canonical_signature tenvT «div_round» = {(«Towardszero»,29,0,[],[]); («Rounddown»,29,1,[],[])} ∧
  ast_canonical_signature tenvT «arith» =
  {(«Add»,30,0,[],[]); («Sub»,30,1,[],[]); («Mul»,30,2,[],[]);
   («Div_1»,30,3,[],[type_name_subst tenvT (Atapp [] (Short «div_round»))]);
   («Mod»,30,4,[],[type_name_subst tenvT (Atapp [] (Short «div_round»))]); («Neg»,30,5,[],[]); («And»,30,6,[],[]);
   («Xor»,30,7,[],[]); («Or»,30,8,[],[]); («Not»,30,9,[],[]); («Absolute»,30,10,[],[]); («Sqrt»,30,11,[],[]);
   («Fma»,30,12,[],[]); («Shift»,30,13,[],[type_name_subst tenvT (Atapp [] (Short «shift»))])} ∧
  ast_canonical_signature tenvT «opb» = {(«Lt»,31,0,[],[]); («Gt»,31,1,[],[]); («Leq»,31,2,[],[]); («Geq»,31,3,[],[])} ∧
  ast_canonical_signature tenvT «test» =
  {(«Equal_1»,32,0,[],[]); («Compare»,32,1,[],[type_name_subst tenvT (Atapp [] (Short «opb»))]);
   («Altcompare»,32,2,[],[type_name_subst tenvT (Atapp [] (Short «opb»))])} ∧
  ast_canonical_signature tenvT «thunk_mode» = {(«Evaluated»,33,0,[],[]); («Notevaluated»,33,1,[],[])} ∧
  ast_canonical_signature tenvT «thunk_op» =
  {(«Allocthunk»,34,0,[],[type_name_subst tenvT (Atapp [] (Short «thunk_mode»))]);
   («Updatethunk»,34,1,[],[type_name_subst tenvT (Atapp [] (Short «thunk_mode»))]); («Forcethunk»,34,2,[],[])} ∧
  ast_canonical_signature tenvT «op» =
  {(«Arith»,35,0,[],
    [type_name_subst tenvT (Atapp [] (Short «arith»)); type_name_subst tenvT (Atapp [] (Short «prim_type»))]);
   («Unsafeindexarith»,35,1,[],[type_name_subst tenvT (Atapp [] (Short «arith»))]);
   («Unsafeindextest»,35,2,[],[type_name_subst tenvT (Atapp [] (Short «test»))]);
   («Fromto»,35,3,[],
    [type_name_subst tenvT (Atapp [] (Short «prim_type»)); type_name_subst tenvT (Atapp [] (Short «prim_type»))]);
   («Equality»,35,4,[],[]); («Polycompare»,35,5,[],[]); («Ptreq»,35,6,[],[]);
   («Test»,35,7,[],
    [type_name_subst tenvT (Atapp [] (Short «test»)); type_name_subst tenvT (Atapp [] (Short «prim_type»))]);
   («Opapp»,35,8,[],[]); («Opassign»,35,9,[],[]); («Opref»,35,10,[],[]); («Opderef»,35,11,[],[]);
   («Aw8alloc»,35,12,[],[]); («Aw8sub»,35,13,[],[]); («Aw8length»,35,14,[],[]); («Aw8scaneq»,35,15,[],[]);
   («Aw8scanneq»,35,16,[],[]); («Aw8update»,35,17,[],[]); («Aw8subbit»,35,18,[],[]); («Aw8updatebit»,35,19,[],[]);
   («Copystrstr»,35,20,[],[]); («Copystraw8»,35,21,[],[]); («Copyaw8str»,35,22,[],[]); («Copyaw8aw8»,35,23,[],[]);
   («Copyvecvec»,35,24,[],[]); («Copyvecarr»,35,25,[],[]); («Copyarrvec»,35,26,[],[]); («Copyarrarr»,35,27,[],[]);
   («Xoraw8str_unsafe»,35,28,[],[]); («Implode»,35,29,[],[]); («Explode»,35,30,[],[]); («Strsub»,35,31,[],[]);
   («Strlen»,35,32,[],[]); («Strscaneq»,35,33,[],[]); («Strscanneq»,35,34,[],[]); («Strcat»,35,35,[],[]);
   («Vfromlist»,35,36,[],[]); («Vsub»,35,37,[],[]); («Vlength»,35,38,[],[]); («Aalloc»,35,39,[],[]);
   («Aallocempty»,35,40,[],[]); («Aallocfixed»,35,41,[],[]); («Asub»,35,42,[],[]); («Alength»,35,43,[],[]);
   («Aupdate»,35,44,[],[]); («Strsub_unsafe»,35,45,[],[]); («Vsub_unsafe»,35,46,[],[]); («Asub_unsafe»,35,47,[],[]);
   («Aupdate_unsafe»,35,48,[],[]); («Aw8sub_unsafe»,35,49,[],[]); («Aw8update_unsafe»,35,50,[],[]);
   («Aw8subbit_unsafe»,35,51,[],[]); («Aw8updatebit_unsafe»,35,52,[],[]);
   («Thunkop»,35,53,[],[type_name_subst tenvT (Atapp [] (Short «thunk_op»))]); («Listappend»,35,54,[],[]);
   («Configgc»,35,55,[],[]); («Ffi»,35,56,[],[type_name_subst tenvT (Atapp [] (Short «string»))]); («Eval»,35,57,[],[]);
   («Env_id»,35,58,[],[])} ∧
  ast_canonical_signature tenvT «locs» =
  {(«Nolocs»,36,0,[],[]);
   («Locs»,36,1,[],
    [type_name_subst tenvT (Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)]);
     type_name_subst tenvT (Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)])])} ∧
  ast_canonical_signature tenvT «shape_assert» =
  {(«Anya»,37,0,[],[]); («Prima»,37,1,[],[type_name_subst tenvT (Atapp [] (Short «prim_type»))]);
   («Consa»,37,2,[],[type_name_subst tenvT (Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»))]);
   («Tuplea»,37,3,[],[type_name_subst tenvT (Atapp [Atapp [] (Short «shape_assert»)] (Short «list»))]);
   («Lista»,37,4,[],[type_name_subst tenvT (Atapp [] (Short «shape_assert»))])} ∧
  ast_canonical_signature tenvT «exp» =
  {(«Raise»,38,0,[],[type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («Handle»,38,1,[],
    [type_name_subst tenvT (Atapp [] (Short «exp»));
     type_name_subst tenvT (Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»))]);
   («Lit»,38,2,[],[type_name_subst tenvT (Atapp [] (Short «lit»))]);
   («Con»,38,3,[],
    [type_name_subst tenvT
       (Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «exp»)] (Short «list»))]);
   («Ident»,38,4,[],[type_name_subst tenvT (Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»))]);
   («Fun»,38,5,[],[type_name_subst tenvT (Atapp [] (Short «string»)); type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («App»,38,6,[],
    [type_name_subst tenvT (Atapp [] (Short «op»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «exp»)] (Short «list»))]);
   («Log»,38,7,[],
    [type_name_subst tenvT (Atapp [] (Short «lop»)); type_name_subst tenvT (Atapp [] (Short «exp»));
     type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («If»,38,8,[],
    [type_name_subst tenvT (Atapp [] (Short «exp»)); type_name_subst tenvT (Atapp [] (Short «exp»));
     type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («Mat»,38,9,[],
    [type_name_subst tenvT (Atapp [] (Short «exp»));
     type_name_subst tenvT (Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»))]);
   («Let»,38,10,[],
    [type_name_subst tenvT (Atapp [Atapp [] (Short «string»)] (Short «option»));
     type_name_subst tenvT (Atapp [] (Short «exp»)); type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («Letrec»,38,11,[],
    [type_name_subst tenvT
       (Atapp [Attup [Atapp [] (Short «string»); Attup [Atapp [] (Short «string»); Atapp [] (Short «exp»)]]]
          (Short «list»)); type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («Tannot»,38,12,[],[type_name_subst tenvT (Atapp [] (Short «exp»)); type_name_subst tenvT (Atapp [] (Short «ast_t»))]);
   («Lannot»,38,13,[],[type_name_subst tenvT (Atapp [] (Short «exp»)); type_name_subst tenvT (Atapp [] (Short «locs»))]);
   («Open»,38,14,[],
    [type_name_subst tenvT (Atapp [Atapp [] (Short «string»)] (Short «list»));
     type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («Assert»,38,15,[],
    [type_name_subst tenvT (Atapp [] (Short «exp»)); type_name_subst tenvT (Atapp [] (Short «shape_assert»))])} ∧
  ast_canonical_signature tenvT «dec» =
  {(«Dlet»,39,0,[],
    [type_name_subst tenvT (Atapp [] (Short «locs»)); type_name_subst tenvT (Atapp [] (Short «pat»));
     type_name_subst tenvT (Atapp [] (Short «exp»))]);
   («Dletrec»,39,1,[],
    [type_name_subst tenvT (Atapp [] (Short «locs»));
     type_name_subst tenvT
       (Atapp [Attup [Atapp [] (Short «string»); Attup [Atapp [] (Short «string»); Atapp [] (Short «exp»)]]]
          (Short «list»))]);
   («Dtype»,39,2,[],
    [type_name_subst tenvT (Atapp [] (Short «locs»));
     type_name_subst tenvT
       (Atapp
          [Attup
             [Atapp [Atapp [] (Short «string»)] (Short «list»);
              Attup
                [Atapp [] (Short «string»);
                 Atapp [Attup [Atapp [] (Short «string»); Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]]
                   (Short «list»)]]] (Short «list»))]);
   («Dtabbrev»,39,3,[],
    [type_name_subst tenvT (Atapp [] (Short «locs»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «string»)] (Short «list»));
     type_name_subst tenvT (Atapp [] (Short «string»)); type_name_subst tenvT (Atapp [] (Short «ast_t»))]);
   («Dexn»,39,4,[],
    [type_name_subst tenvT (Atapp [] (Short «locs»)); type_name_subst tenvT (Atapp [] (Short «string»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «ast_t»)] (Short «list»))]);
   («Dmod»,39,5,[],
    [type_name_subst tenvT (Atapp [] (Short «string»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «dec»)] (Short «list»))]);
   («Dlocal»,39,6,[],
    [type_name_subst tenvT (Atapp [Atapp [] (Short «dec»)] (Short «list»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «dec»)] (Short «list»))]);
   («Denv»,39,7,[],[type_name_subst tenvT (Atapp [] (Short «string»))]);
   («Dopen»,39,8,[],
    [type_name_subst tenvT (Atapp [] (Short «locs»));
     type_name_subst tenvT (Atapp [Atapp [] (Short «string»)] (Short «list»))])} -/
theorem ast_canonical_signatures (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) :
    ast_canonical_signature tenvT (implode (lit "lit")) =
        INSERT
          (implode (lit "Intlit"), 21, 0, [],
            [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "int"))))])
          (INSERT
            (implode (lit "Char"), 21, 1, [],
              [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "char"))))])
            (INSERT
              (implode (lit "Strlit"), 21, 2, [],
                [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "string"))))])
              (INSERT
                (implode (lit "Word8"), 21, 3, [],
                  [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "word8"))))])
                (INSERT
                  (implode (lit "Word64"), 21, 4, [],
                    [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "word64"))))])
                  (INSERT
                    (implode (lit "Float64"), 21, 5, [],
                      [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "word64"))))])
                    EMPTY))))) ∧
      ast_canonical_signature tenvT (implode (lit "id")) =
          INSERT
            (implode (lit "Short"), 22, 0, [implode (lit "'m"), implode (lit "'n")],
              [type_name_subst tenvT (Atvar (implode (lit "'n")))])
            (INSERT
              (implode (lit "Long"), 22, 1, [implode (lit "'m"), implode (lit "'n")],
                [type_name_subst tenvT (Atvar (implode (lit "'m"))),
                  type_name_subst tenvT
                    (Atapp [Atvar (implode (lit "'m")), Atvar (implode (lit "'n"))]
                      («namespace».Short (implode (lit "id"))))])
              EMPTY) ∧
        ast_canonical_signature tenvT (implode (lit "ast_t")) =
            INSERT
              (implode (lit "Atvar"), 23, 0, [],
                [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "string"))))])
              (INSERT
                (implode (lit "Atfun"), 23, 1, [],
                  [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "ast_t")))),
                    type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "ast_t"))))])
                (INSERT
                  (implode (lit "Attup"), 23, 2, [],
                    [type_name_subst tenvT
                        (Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))]
                          («namespace».Short (implode (lit "list"))))])
                  (INSERT
                    (implode (lit "Atapp"), 23, 3, [],
                      [type_name_subst tenvT
                          (Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))]
                            («namespace».Short (implode (lit "list")))),
                        type_name_subst tenvT
                          (Atapp
                            [Atapp [] («namespace».Short (implode (lit "string"))),
                              Atapp [] («namespace».Short (implode (lit "string")))]
                            («namespace».Short (implode (lit "id"))))])
                    EMPTY))) ∧
          ast_canonical_signature tenvT (implode (lit "pat")) =
              INSERT (implode (lit "Pany"), 24, 0, [], [])
                (INSERT
                  (implode (lit "Pvar"), 24, 1, [],
                    [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "string"))))])
                  (INSERT
                    (implode (lit "Plit"), 24, 2, [],
                      [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "lit"))))])
                    (INSERT
                      (implode (lit "Pcon"), 24, 3, [],
                        [type_name_subst tenvT
                            (Atapp
                              [Atapp
                                  [Atapp [] («namespace».Short (implode (lit "string"))),
                                    Atapp [] («namespace».Short (implode (lit "string")))]
                                  («namespace».Short (implode (lit "id")))]
                              («namespace».Short (implode (lit "option")))),
                          type_name_subst tenvT
                            (Atapp [Atapp [] («namespace».Short (implode (lit "pat")))]
                              («namespace».Short (implode (lit "list"))))])
                      (INSERT
                        (implode (lit "Pref"), 24, 4, [],
                          [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "pat"))))])
                        (INSERT
                          (implode (lit "Pas"), 24, 5, [],
                            [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "pat")))),
                              type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "string"))))])
                          (INSERT
                            (implode (lit "Ptannot"), 24, 6, [],
                              [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "pat")))),
                                type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "ast_t"))))])
                            EMPTY)))))) ∧
            ast_canonical_signature tenvT (implode (lit "lop")) =
                INSERT (implode (lit "Andalso"), 25, 0, [], []) (INSERT (implode (lit "Orelse"), 25, 1, [], []) EMPTY) ∧
              ast_canonical_signature tenvT (implode (lit "shift")) =
                  INSERT (implode (lit "Lsl"), 26, 0, [], [])
                    (INSERT (implode (lit "Lsr"), 26, 1, [], [])
                      (INSERT (implode (lit "Asr"), 26, 2, [], []) (INSERT (implode (lit "Ror"), 26, 3, [], []) EMPTY))) ∧
                ast_canonical_signature tenvT (implode (lit "word_size")) =
                    INSERT (implode (lit "W8"), 27, 0, [], []) (INSERT (implode (lit "W64"), 27, 1, [], []) EMPTY) ∧
                  ast_canonical_signature tenvT (implode (lit "prim_type")) =
                      INSERT (implode (lit "Boolt"), 28, 0, [], [])
                        (INSERT (implode (lit "Intt"), 28, 1, [], [])
                          (INSERT (implode (lit "Chart"), 28, 2, [], [])
                            (INSERT (implode (lit "Strt"), 28, 3, [], [])
                              (INSERT
                                (implode (lit "Wordt"), 28, 4, [],
                                  [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "word_size"))))])
                                (INSERT (implode (lit "Float64t"), 28, 5, [], []) EMPTY))))) ∧
                    ast_canonical_signature tenvT (implode (lit "div_round")) =
                        INSERT (implode (lit "Towardszero"), 29, 0, [], [])
                          (INSERT (implode (lit "Rounddown"), 29, 1, [], []) EMPTY) ∧
                      ast_canonical_signature tenvT (implode (lit "arith")) =
                          INSERT (implode (lit "Add"), 30, 0, [], [])
                            (INSERT (implode (lit "Sub"), 30, 1, [], [])
                              (INSERT (implode (lit "Mul"), 30, 2, [], [])
                                (INSERT
                                  (implode (lit "Div_1"), 30, 3, [],
                                    [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "div_round"))))])
                                  (INSERT
                                    (implode (lit "Mod"), 30, 4, [],
                                      [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "div_round"))))])
                                    (INSERT (implode (lit "Neg"), 30, 5, [], [])
                                      (INSERT (implode (lit "And"), 30, 6, [], [])
                                        (INSERT (implode (lit "Xor"), 30, 7, [], [])
                                          (INSERT (implode (lit "Or"), 30, 8, [], [])
                                            (INSERT (implode (lit "Not"), 30, 9, [], [])
                                              (INSERT (implode (lit "Absolute"), 30, 10, [], [])
                                                (INSERT (implode (lit "Sqrt"), 30, 11, [], [])
                                                  (INSERT (implode (lit "Fma"), 30, 12, [], [])
                                                    (INSERT
                                                      (implode (lit "Shift"), 30, 13, [],
                                                        [type_name_subst tenvT
                                                            (Atapp [] («namespace».Short (implode (lit "shift"))))])
                                                      EMPTY))))))))))))) ∧
                        ast_canonical_signature tenvT (implode (lit "opb")) =
                            INSERT (implode (lit "Lt"), 31, 0, [], [])
                              (INSERT (implode (lit "Gt"), 31, 1, [], [])
                                (INSERT (implode (lit "Leq"), 31, 2, [], [])
                                  (INSERT (implode (lit "Geq"), 31, 3, [], []) EMPTY))) ∧
                          ast_canonical_signature tenvT (implode (lit "test")) =
                              INSERT (implode (lit "Equal_1"), 32, 0, [], [])
                                (INSERT
                                  (implode (lit "Compare"), 32, 1, [],
                                    [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "opb"))))])
                                  (INSERT
                                    (implode (lit "Altcompare"), 32, 2, [],
                                      [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "opb"))))])
                                    EMPTY)) ∧
                            ast_canonical_signature tenvT (implode (lit "thunk_mode")) =
                                INSERT (implode (lit "Evaluated"), 33, 0, [], [])
                                  (INSERT (implode (lit "Notevaluated"), 33, 1, [], []) EMPTY) ∧
                              ast_canonical_signature tenvT (implode (lit "thunk_op")) =
                                  INSERT
                                    (implode (lit "Allocthunk"), 34, 0, [],
                                      [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "thunk_mode"))))])
                                    (INSERT
                                      (implode (lit "Updatethunk"), 34, 1, [],
                                        [type_name_subst tenvT
                                            (Atapp [] («namespace».Short (implode (lit "thunk_mode"))))])
                                      (INSERT (implode (lit "Forcethunk"), 34, 2, [], []) EMPTY)) ∧
                                ast_canonical_signature tenvT (implode (lit "op")) =
                                    INSERT
                                      (implode (lit "Arith"), 35, 0, [],
                                        [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "arith")))),
                                          type_name_subst tenvT
                                            (Atapp [] («namespace».Short (implode (lit "prim_type"))))])
                                      (INSERT
                                        (implode (lit "Unsafeindexarith"), 35, 1, [],
                                          [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "arith"))))])
                                        (INSERT
                                          (implode (lit "Unsafeindextest"), 35, 2, [],
                                            [type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "test"))))])
                                          (INSERT
                                            (implode (lit "Fromto"), 35, 3, [],
                                              [type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "prim_type")))),
                                                type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "prim_type"))))])
                                            (INSERT (implode (lit "Equality"), 35, 4, [], [])
                                              (INSERT (implode (lit "Polycompare"), 35, 5, [], [])
                                                (INSERT (implode (lit "Ptreq"), 35, 6, [], [])
                                                  (INSERT
                                                    (implode (lit "Test"), 35, 7, [],
                                                      [type_name_subst tenvT
                                                          (Atapp [] («namespace».Short (implode (lit "test")))),
                                                        type_name_subst tenvT
                                                          (Atapp [] («namespace».Short (implode (lit "prim_type"))))])
                                                    (INSERT (implode (lit "Opapp"), 35, 8, [], [])
                                                      (INSERT (implode (lit "Opassign"), 35, 9, [], [])
                                                        (INSERT (implode (lit "Opref"), 35, 10, [], [])
                                                          (INSERT (implode (lit "Opderef"), 35, 11, [], [])
                                                            (INSERT (implode (lit "Aw8alloc"), 35, 12, [], [])
                                                              (INSERT (implode (lit "Aw8sub"), 35, 13, [], [])
                                                                (INSERT (implode (lit "Aw8length"), 35, 14, [], [])
                                                                  (INSERT (implode (lit "Aw8scaneq"), 35, 15, [], [])
                                                                    (INSERT (implode (lit "Aw8scanneq"), 35, 16, [], [])
                                                                      (INSERT (implode (lit "Aw8update"), 35, 17, [], [])
                                                                        (INSERT
                                                                          (implode (lit "Aw8subbit"), 35, 18, [], [])
                                                                          (INSERT
                                                                            (implode (lit "Aw8updatebit"), 35, 19, [], [])
                                                                            (INSERT
                                                                              (implode (lit "Copystrstr"), 35, 20, [], [])
                                                                              (INSERT
                                                                                (implode (lit "Copystraw8"), 35, 21, [],
                                                                                  [])
                                                                                (INSERT
                                                                                  (implode (lit "Copyaw8str"), 35, 22, [],
                                                                                    [])
                                                                                  (INSERT
                                                                                    (implode (lit "Copyaw8aw8"), 35, 23,
                                                                                      [], [])
                                                                                    (INSERT
                                                                                      (implode (lit "Copyvecvec"), 35, 24,
                                                                                        [], [])
                                                                                      (INSERT
                                                                                        (implode (lit "Copyvecarr"), 35,
                                                                                          25, [], [])
                                                                                        (INSERT
                                                                                          (implode (lit "Copyarrvec"), 35,
                                                                                            26, [], [])
                                                                                          (INSERT
                                                                                            (implode (lit "Copyarrarr"),
                                                                                              35, 27, [], [])
                                                                                            (INSERT
                                                                                              (implode
                                                                                                  (lit
                                                                                                    "Xoraw8str_unsafe"),
                                                                                                35, 28, [], [])
                                                                                              (INSERT
                                                                                                (implode (lit "Implode"),
                                                                                                  35, 29, [], [])
                                                                                                (INSERT
                                                                                                  (implode
                                                                                                      (lit "Explode"),
                                                                                                    35, 30, [], [])
                                                                                                  (INSERT
                                                                                                    (implode
                                                                                                        (lit "Strsub"),
                                                                                                      35, 31, [], [])
                                                                                                    (INSERT
                                                                                                      (implode
                                                                                                          (lit "Strlen"),
                                                                                                        35, 32, [], [])
                                                                                                      (INSERT
                                                                                                        (implode
                                                                                                            (lit
                                                                                                              "Strscaneq"),
                                                                                                          35, 33, [], [])
                                                                                                        (INSERT
                                                                                                          (implode
                                                                                                              (lit
                                                                                                                "Strscanneq"),
                                                                                                            35, 34, [],
                                                                                                            [])
                                                                                                          (INSERT
                                                                                                            (implode
                                                                                                                (lit
                                                                                                                  "Strcat"),
                                                                                                              35, 35, [],
                                                                                                              [])
                                                                                                            (INSERT
                                                                                                              (implode
                                                                                                                  (lit
                                                                                                                    "Vfromlist"),
                                                                                                                35, 36,
                                                                                                                [], [])
                                                                                                              (INSERT
                                                                                                                (implode
                                                                                                                    (lit
                                                                                                                      "Vsub"),
                                                                                                                  35, 37,
                                                                                                                  [], [])
                                                                                                                (INSERT
                                                                                                                  (implode
                                                                                                                      (lit
                                                                                                                        "Vlength"),
                                                                                                                    35,
                                                                                                                    38,
                                                                                                                    [],
                                                                                                                    [])
                                                                                                                  (INSERT
                                                                                                                    (implode
                                                                                                                        (lit
                                                                                                                          "Aalloc"),
                                                                                                                      35,
                                                                                                                      39,
                                                                                                                      [],
                                                                                                                      [])
                                                                                                                    (INSERT
                                                                                                                      (implode
                                                                                                                          (lit
                                                                                                                            "Aallocempty"),
                                                                                                                        35,
                                                                                                                        40,
                                                                                                                        [],
                                                                                                                        [])
                                                                                                                      (INSERT
                                                                                                                        (implode
                                                                                                                            (lit
                                                                                                                              "Aallocfixed"),
                                                                                                                          35,
                                                                                                                          41,
                                                                                                                          [],
                                                                                                                          [])
                                                                                                                        (INSERT
                                                                                                                          (implode
                                                                                                                              (lit
                                                                                                                                "Asub"),
                                                                                                                            35,
                                                                                                                            42,
                                                                                                                            [],
                                                                                                                            [])
                                                                                                                          (INSERT
                                                                                                                            (implode
                                                                                                                                (lit
                                                                                                                                  "Alength"),
                                                                                                                              35,
                                                                                                                              43,
                                                                                                                              [],
                                                                                                                              [])
                                                                                                                            (INSERT
                                                                                                                              (implode
                                                                                                                                  (lit
                                                                                                                                    "Aupdate"),
                                                                                                                                35,
                                                                                                                                44,
                                                                                                                                [],
                                                                                                                                [])
                                                                                                                              (INSERT
                                                                                                                                (implode
                                                                                                                                    (lit
                                                                                                                                      "Strsub_unsafe"),
                                                                                                                                  35,
                                                                                                                                  45,
                                                                                                                                  [],
                                                                                                                                  [])
                                                                                                                                (INSERT
                                                                                                                                  (implode
                                                                                                                                      (lit
                                                                                                                                        "Vsub_unsafe"),
                                                                                                                                    35,
                                                                                                                                    46,
                                                                                                                                    [],
                                                                                                                                    [])
                                                                                                                                  (INSERT
                                                                                                                                    (implode
                                                                                                                                        (lit
                                                                                                                                          "Asub_unsafe"),
                                                                                                                                      35,
                                                                                                                                      47,
                                                                                                                                      [],
                                                                                                                                      [])
                                                                                                                                    (INSERT
                                                                                                                                      (implode
                                                                                                                                          (lit
                                                                                                                                            "Aupdate_unsafe"),
                                                                                                                                        35,
                                                                                                                                        48,
                                                                                                                                        [],
                                                                                                                                        [])
                                                                                                                                      (INSERT
                                                                                                                                        (implode
                                                                                                                                            (lit
                                                                                                                                              "Aw8sub_unsafe"),
                                                                                                                                          35,
                                                                                                                                          49,
                                                                                                                                          [],
                                                                                                                                          [])
                                                                                                                                        (INSERT
                                                                                                                                          (implode
                                                                                                                                              (lit
                                                                                                                                                "Aw8update_unsafe"),
                                                                                                                                            35,
                                                                                                                                            50,
                                                                                                                                            [],
                                                                                                                                            [])
                                                                                                                                          (INSERT
                                                                                                                                            (implode
                                                                                                                                                (lit
                                                                                                                                                  "Aw8subbit_unsafe"),
                                                                                                                                              35,
                                                                                                                                              51,
                                                                                                                                              [],
                                                                                                                                              [])
                                                                                                                                            (INSERT
                                                                                                                                              (implode
                                                                                                                                                  (lit
                                                                                                                                                    "Aw8updatebit_unsafe"),
                                                                                                                                                35,
                                                                                                                                                52,
                                                                                                                                                [],
                                                                                                                                                [])
                                                                                                                                              (INSERT
                                                                                                                                                (implode
                                                                                                                                                    (lit
                                                                                                                                                      "Thunkop"),
                                                                                                                                                  35,
                                                                                                                                                  53,
                                                                                                                                                  [],
                                                                                                                                                  [type_name_subst
                                                                                                                                                      tenvT
                                                                                                                                                      (Atapp
                                                                                                                                                        []
                                                                                                                                                        («namespace».Short
                                                                                                                                                          (implode
                                                                                                                                                            (lit
                                                                                                                                                              "thunk_op"))))])
                                                                                                                                                (INSERT
                                                                                                                                                  (implode
                                                                                                                                                      (lit
                                                                                                                                                        "Listappend"),
                                                                                                                                                    35,
                                                                                                                                                    54,
                                                                                                                                                    [],
                                                                                                                                                    [])
                                                                                                                                                  (INSERT
                                                                                                                                                    (implode
                                                                                                                                                        (lit
                                                                                                                                                          "Configgc"),
                                                                                                                                                      35,
                                                                                                                                                      55,
                                                                                                                                                      [],
                                                                                                                                                      [])
                                                                                                                                                    (INSERT
                                                                                                                                                      (implode
                                                                                                                                                          (lit
                                                                                                                                                            "Ffi"),
                                                                                                                                                        35,
                                                                                                                                                        56,
                                                                                                                                                        [],
                                                                                                                                                        [type_name_subst
                                                                                                                                                            tenvT
                                                                                                                                                            (Atapp
                                                                                                                                                              []
                                                                                                                                                              («namespace».Short
                                                                                                                                                                (implode
                                                                                                                                                                  (lit
                                                                                                                                                                    "string"))))])
                                                                                                                                                      (INSERT
                                                                                                                                                        (implode
                                                                                                                                                            (lit
                                                                                                                                                              "Eval"),
                                                                                                                                                          35,
                                                                                                                                                          57,
                                                                                                                                                          [],
                                                                                                                                                          [])
                                                                                                                                                        (INSERT
                                                                                                                                                          (implode
                                                                                                                                                              (lit
                                                                                                                                                                "Env_id"),
                                                                                                                                                            35,
                                                                                                                                                            58,
                                                                                                                                                            [],
                                                                                                                                                            [])
                                                                                                                                                          EMPTY)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) ∧
                                  ast_canonical_signature tenvT (implode (lit "locs")) =
                                      INSERT (implode (lit "Nolocs"), 36, 0, [], [])
                                        (INSERT
                                          (implode (lit "Locs"), 36, 1, [],
                                            [type_name_subst tenvT
                                                (Attup
                                                  [Atapp [] («namespace».Short (implode (lit "int"))),
                                                    Atapp [] («namespace».Short (implode (lit "int")))]),
                                              type_name_subst tenvT
                                                (Attup
                                                  [Atapp [] («namespace».Short (implode (lit "int"))),
                                                    Atapp [] («namespace».Short (implode (lit "int")))])])
                                          EMPTY) ∧
                                    ast_canonical_signature tenvT (implode (lit "shape_assert")) =
                                        INSERT (implode (lit "Anya"), 37, 0, [], [])
                                          (INSERT
                                            (implode (lit "Prima"), 37, 1, [],
                                              [type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "prim_type"))))])
                                            (INSERT
                                              (implode (lit "Consa"), 37, 2, [],
                                                [type_name_subst tenvT
                                                    (Atapp
                                                      [Atapp [] («namespace».Short (implode (lit "string"))),
                                                        Atapp [] («namespace».Short (implode (lit "string")))]
                                                      («namespace».Short (implode (lit "id"))))])
                                              (INSERT
                                                (implode (lit "Tuplea"), 37, 3, [],
                                                  [type_name_subst tenvT
                                                      (Atapp [Atapp [] («namespace».Short (implode (lit "shape_assert")))]
                                                        («namespace».Short (implode (lit "list"))))])
                                                (INSERT
                                                  (implode (lit "Lista"), 37, 4, [],
                                                    [type_name_subst tenvT
                                                        (Atapp [] («namespace».Short (implode (lit "shape_assert"))))])
                                                  EMPTY)))) ∧
                                      ast_canonical_signature tenvT (implode (lit "exp")) =
                                          INSERT
                                            (implode (lit "Raise"), 38, 0, [],
                                              [type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "exp"))))])
                                            (INSERT
                                              (implode (lit "Handle"), 38, 1, [],
                                                [type_name_subst tenvT
                                                    (Atapp [] («namespace».Short (implode (lit "exp")))),
                                                  type_name_subst tenvT
                                                    (Atapp
                                                      [Attup
                                                          [Atapp [] («namespace».Short (implode (lit "pat"))),
                                                            Atapp [] («namespace».Short (implode (lit "exp")))]]
                                                      («namespace».Short (implode (lit "list"))))])
                                              (INSERT
                                                (implode (lit "Lit"), 38, 2, [],
                                                  [type_name_subst tenvT
                                                      (Atapp [] («namespace».Short (implode (lit "lit"))))])
                                                (INSERT
                                                  (implode (lit "Con"), 38, 3, [],
                                                    [type_name_subst tenvT
                                                        (Atapp
                                                          [Atapp
                                                              [Atapp [] («namespace».Short (implode (lit "string"))),
                                                                Atapp [] («namespace».Short (implode (lit "string")))]
                                                              («namespace».Short (implode (lit "id")))]
                                                          («namespace».Short (implode (lit "option")))),
                                                      type_name_subst tenvT
                                                        (Atapp [Atapp [] («namespace».Short (implode (lit "exp")))]
                                                          («namespace».Short (implode (lit "list"))))])
                                                  (INSERT
                                                    (implode (lit "Ident"), 38, 4, [],
                                                      [type_name_subst tenvT
                                                          (Atapp
                                                            [Atapp [] («namespace».Short (implode (lit "string"))),
                                                              Atapp [] («namespace».Short (implode (lit "string")))]
                                                            («namespace».Short (implode (lit "id"))))])
                                                    (INSERT
                                                      (implode (lit "Fun"), 38, 5, [],
                                                        [type_name_subst tenvT
                                                            (Atapp [] («namespace».Short (implode (lit "string")))),
                                                          type_name_subst tenvT
                                                            (Atapp [] («namespace».Short (implode (lit "exp"))))])
                                                      (INSERT
                                                        (implode (lit "App"), 38, 6, [],
                                                          [type_name_subst tenvT
                                                              (Atapp [] («namespace».Short (implode (lit "op")))),
                                                            type_name_subst tenvT
                                                              (Atapp [Atapp [] («namespace».Short (implode (lit "exp")))]
                                                                («namespace».Short (implode (lit "list"))))])
                                                        (INSERT
                                                          (implode (lit "Log"), 38, 7, [],
                                                            [type_name_subst tenvT
                                                                (Atapp [] («namespace».Short (implode (lit "lop")))),
                                                              type_name_subst tenvT
                                                                (Atapp [] («namespace».Short (implode (lit "exp")))),
                                                              type_name_subst tenvT
                                                                (Atapp [] («namespace».Short (implode (lit "exp"))))])
                                                          (INSERT
                                                            (implode (lit "If"), 38, 8, [],
                                                              [type_name_subst tenvT
                                                                  (Atapp [] («namespace».Short (implode (lit "exp")))),
                                                                type_name_subst tenvT
                                                                  (Atapp [] («namespace».Short (implode (lit "exp")))),
                                                                type_name_subst tenvT
                                                                  (Atapp [] («namespace».Short (implode (lit "exp"))))])
                                                            (INSERT
                                                              (implode (lit "Mat"), 38, 9, [],
                                                                [type_name_subst tenvT
                                                                    (Atapp [] («namespace».Short (implode (lit "exp")))),
                                                                  type_name_subst tenvT
                                                                    (Atapp
                                                                      [Attup
                                                                          [Atapp []
                                                                              («namespace».Short (implode (lit "pat"))),
                                                                            Atapp []
                                                                              («namespace».Short (implode (lit "exp")))]]
                                                                      («namespace».Short (implode (lit "list"))))])
                                                              (INSERT
                                                                (implode (lit "Let"), 38, 10, [],
                                                                  [type_name_subst tenvT
                                                                      (Atapp
                                                                        [Atapp []
                                                                            («namespace».Short (implode (lit "string")))]
                                                                        («namespace».Short (implode (lit "option")))),
                                                                    type_name_subst tenvT
                                                                      (Atapp []
                                                                        («namespace».Short (implode (lit "exp")))),
                                                                    type_name_subst tenvT
                                                                      (Atapp []
                                                                        («namespace».Short (implode (lit "exp"))))])
                                                                (INSERT
                                                                  (implode (lit "Letrec"), 38, 11, [],
                                                                    [type_name_subst tenvT
                                                                        (Atapp
                                                                          [Attup
                                                                              [Atapp []
                                                                                  («namespace».Short
                                                                                    (implode (lit "string"))),
                                                                                Attup
                                                                                  [Atapp []
                                                                                      («namespace».Short
                                                                                        (implode (lit "string"))),
                                                                                    Atapp []
                                                                                      («namespace».Short
                                                                                        (implode (lit "exp")))]]]
                                                                          («namespace».Short (implode (lit "list")))),
                                                                      type_name_subst tenvT
                                                                        (Atapp []
                                                                          («namespace».Short (implode (lit "exp"))))])
                                                                  (INSERT
                                                                    (implode (lit "Tannot"), 38, 12, [],
                                                                      [type_name_subst tenvT
                                                                          (Atapp []
                                                                            («namespace».Short (implode (lit "exp")))),
                                                                        type_name_subst tenvT
                                                                          (Atapp []
                                                                            («namespace».Short (implode (lit "ast_t"))))])
                                                                    (INSERT
                                                                      (implode (lit "Lannot"), 38, 13, [],
                                                                        [type_name_subst tenvT
                                                                            (Atapp []
                                                                              («namespace».Short (implode (lit "exp")))),
                                                                          type_name_subst tenvT
                                                                            (Atapp []
                                                                              («namespace».Short
                                                                                (implode (lit "locs"))))])
                                                                      (INSERT
                                                                        (implode (lit "Open"), 38, 14, [],
                                                                          [type_name_subst tenvT
                                                                              (Atapp
                                                                                [Atapp []
                                                                                    («namespace».Short
                                                                                      (implode (lit "string")))]
                                                                                («namespace».Short
                                                                                  (implode (lit "list")))),
                                                                            type_name_subst tenvT
                                                                              (Atapp []
                                                                                («namespace».Short
                                                                                  (implode (lit "exp"))))])
                                                                        (INSERT
                                                                          (implode (lit "Assert"), 38, 15, [],
                                                                            [type_name_subst tenvT
                                                                                (Atapp []
                                                                                  («namespace».Short
                                                                                    (implode (lit "exp")))),
                                                                              type_name_subst tenvT
                                                                                (Atapp []
                                                                                  («namespace».Short
                                                                                    (implode (lit "shape_assert"))))])
                                                                          EMPTY))))))))))))))) ∧
                                        ast_canonical_signature tenvT (implode (lit "dec")) =
                                          INSERT
                                            (implode (lit "Dlet"), 39, 0, [],
                                              [type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "locs")))),
                                                type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "pat")))),
                                                type_name_subst tenvT
                                                  (Atapp [] («namespace».Short (implode (lit "exp"))))])
                                            (INSERT
                                              (implode (lit "Dletrec"), 39, 1, [],
                                                [type_name_subst tenvT
                                                    (Atapp [] («namespace».Short (implode (lit "locs")))),
                                                  type_name_subst tenvT
                                                    (Atapp
                                                      [Attup
                                                          [Atapp [] («namespace».Short (implode (lit "string"))),
                                                            Attup
                                                              [Atapp [] («namespace».Short (implode (lit "string"))),
                                                                Atapp [] («namespace».Short (implode (lit "exp")))]]]
                                                      («namespace».Short (implode (lit "list"))))])
                                              (INSERT
                                                (implode (lit "Dtype"), 39, 2, [],
                                                  [type_name_subst tenvT
                                                      (Atapp [] («namespace».Short (implode (lit "locs")))),
                                                    type_name_subst tenvT
                                                      (Atapp
                                                        [Attup
                                                            [Atapp [Atapp [] («namespace».Short (implode (lit "string")))]
                                                                («namespace».Short (implode (lit "list"))),
                                                              Attup
                                                                [Atapp [] («namespace».Short (implode (lit "string"))),
                                                                  Atapp
                                                                    [Attup
                                                                        [Atapp []
                                                                            («namespace».Short (implode (lit "string"))),
                                                                          Atapp
                                                                            [Atapp []
                                                                                («namespace».Short
                                                                                  (implode (lit "ast_t")))]
                                                                            («namespace».Short (implode (lit "list")))]]
                                                                    («namespace».Short (implode (lit "list")))]]]
                                                        («namespace».Short (implode (lit "list"))))])
                                                (INSERT
                                                  (implode (lit "Dtabbrev"), 39, 3, [],
                                                    [type_name_subst tenvT
                                                        (Atapp [] («namespace».Short (implode (lit "locs")))),
                                                      type_name_subst tenvT
                                                        (Atapp [Atapp [] («namespace».Short (implode (lit "string")))]
                                                          («namespace».Short (implode (lit "list")))),
                                                      type_name_subst tenvT
                                                        (Atapp [] («namespace».Short (implode (lit "string")))),
                                                      type_name_subst tenvT
                                                        (Atapp [] («namespace».Short (implode (lit "ast_t"))))])
                                                  (INSERT
                                                    (implode (lit "Dexn"), 39, 4, [],
                                                      [type_name_subst tenvT
                                                          (Atapp [] («namespace».Short (implode (lit "locs")))),
                                                        type_name_subst tenvT
                                                          (Atapp [] («namespace».Short (implode (lit "string")))),
                                                        type_name_subst tenvT
                                                          (Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))]
                                                            («namespace».Short (implode (lit "list"))))])
                                                    (INSERT
                                                      (implode (lit "Dmod"), 39, 5, [],
                                                        [type_name_subst tenvT
                                                            (Atapp [] («namespace».Short (implode (lit "string")))),
                                                          type_name_subst tenvT
                                                            (Atapp [Atapp [] («namespace».Short (implode (lit "dec")))]
                                                              («namespace».Short (implode (lit "list"))))])
                                                      (INSERT
                                                        (implode (lit "Dlocal"), 39, 6, [],
                                                          [type_name_subst tenvT
                                                              (Atapp [Atapp [] («namespace».Short (implode (lit "dec")))]
                                                                («namespace».Short (implode (lit "list")))),
                                                            type_name_subst tenvT
                                                              (Atapp [Atapp [] («namespace».Short (implode (lit "dec")))]
                                                                («namespace».Short (implode (lit "list"))))])
                                                        (INSERT
                                                          (implode (lit "Denv"), 39, 7, [],
                                                            [type_name_subst tenvT
                                                                (Atapp [] («namespace».Short (implode (lit "string"))))])
                                                          (INSERT
                                                            (implode (lit "Dopen"), 39, 8, [],
                                                              [type_name_subst tenvT
                                                                  (Atapp [] («namespace».Short (implode (lit "locs")))),
                                                                type_name_subst tenvT
                                                                  (Atapp
                                                                    [Atapp []
                                                                        («namespace».Short (implode (lit "string")))]
                                                                    («namespace».Short (implode (lit "list"))))])
                                                            EMPTY)))))))) := by
  replayed

/- HOL4: ALL_DISTINCT ast_canonical_type_names -/
theorem ast_canonical_names_distinct : ALL_DISTINCT ast_canonical_type_names := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧ datatype_signature ctMap type_id = ast_canonical_signature tenvT «lop» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) LOP_TYPE -/
theorem type_rep_complete_lop (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "lop")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) LOP_TYPE := by
  replayed

/- HOL4: ast_canonical_primitive_types tenvT ⇒
  type_name_subst tenvT (Atapp [] (Short «int»)) = Tint ∧ type_name_subst tenvT (Atapp [] (Short «char»)) = Tchar ∧
  type_name_subst tenvT (Atapp [] (Short «string»)) = Tstring ∧
  type_name_subst tenvT (Atapp [] (Short «word8»)) = Tword8 ∧
  type_name_subst tenvT (Atapp [] (Short «word64»)) = Tword64 -/
theorem ast_canonical_primitive_fields (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) :
    ast_canonical_primitive_types tenvT →
      type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "int")))) = Tint ∧
        type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "char")))) = Tchar ∧
          type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "string")))) = Tstring ∧
            type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "word8")))) = Tword8 ∧
              type_name_subst tenvT (Atapp [] («namespace».Short (implode (lit "word64")))) = Tword64 := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature tenvT «shift» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) SHIFT_TYPE -/
theorem type_rep_complete_shift (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "shift")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) SHIFT_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature tenvT «div_round» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) DIV_ROUND_TYPE -/
theorem type_rep_complete_div_round (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "div_round")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) DIV_ROUND_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature tenvT «word_size» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) WORD_SIZE_TYPE -/
theorem type_rep_complete_word_size (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "word_size")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) WORD_SIZE_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature tenvT «thunk_mode» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) THUNK_MODE_TYPE -/
theorem type_rep_complete_thunk_mode (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "thunk_mode")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) THUNK_MODE_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧ datatype_signature ctMap type_id = ast_canonical_signature tenvT «opb» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) OPB_TYPE -/
theorem type_rep_complete_opb (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "opb")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) OPB_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧ ast_canonical_primitive_types tenvT ∧
  datatype_signature ctMap type_id = ast_canonical_signature tenvT «lit» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) LIT_TYPE -/
theorem type_rep_complete_lit (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          ast_canonical_primitive_types tenvT ∧
            datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "lit")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) LIT_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature (ast_canonical_tenvT base identities) «prim_type» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «word_size»)) WORD_SIZE_TYPE ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) PRIM_TYPE_TYPE -/
theorem type_rep_complete_prim_type (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id =
              ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "prim_type")) ∧
            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "word_size")))) WORD_SIZE_TYPE →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) PRIM_TYPE_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature (ast_canonical_tenvT base identities) «arith» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «shift»)) SHIFT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «div_round»)) DIV_ROUND_TYPE ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) ARITH_TYPE -/
theorem type_rep_complete_arith (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id =
              ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "arith")) ∧
            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "shift")))) SHIFT_TYPE ∧
              type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "div_round")))) DIV_ROUND_TYPE →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) ARITH_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature (ast_canonical_tenvT base identities) «thunk_op» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «thunk_mode»)) THUNK_MODE_TYPE ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) THUNK_OP_TYPE -/
theorem type_rep_complete_thunk_op (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id =
              ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "thunk_op")) ∧
            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "thunk_mode")))) THUNK_MODE_TYPE →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) THUNK_OP_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧
  datatype_signature ctMap type_id = ast_canonical_signature (ast_canonical_tenvT base identities) «test» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «opb»)) OPB_TYPE ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) TEST_TYPE -/
theorem type_rep_complete_test (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          datatype_signature ctMap type_id =
              ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "test")) ∧
            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "opb")))) OPB_TYPE →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) TEST_TYPE := by
  replayed

/- HOL4: ∀predicate.
    (∃ast_value. predicate ast_value) ⇔
    (∃payload0 payload1. predicate (Arith payload0 payload1)) ∨ (∃payload0. predicate (UnsafeIndexArith payload0)) ∨
    (∃payload0. predicate (UnsafeIndexTest payload0)) ∨ (∃payload0 payload1. predicate (FromTo payload0 payload1)) ∨
    predicate Equality ∨ predicate PolyCompare ∨ predicate PtrEq ∨
    (∃payload0 payload1. predicate (Test payload0 payload1)) ∨ predicate Opapp ∨ predicate Opassign ∨ predicate Opref ∨
    predicate Opderef ∨ predicate Aw8alloc ∨ predicate Aw8sub ∨ predicate Aw8length ∨ predicate Aw8ScanEq ∨
    predicate Aw8ScanNeq ∨ predicate Aw8update ∨ predicate Aw8subBit ∨ predicate Aw8updateBit ∨ predicate CopyStrStr ∨
    predicate CopyStrAw8 ∨ predicate CopyAw8Str ∨ predicate CopyAw8Aw8 ∨ predicate CopyVecVec ∨ predicate CopyVecArr ∨
    predicate CopyArrVec ∨ predicate CopyArrArr ∨ predicate XorAw8Str_unsafe ∨ predicate Implode ∨ predicate Explode ∨
    predicate Strsub ∨ predicate Strlen ∨ predicate StrScanEq ∨ predicate StrScanNeq ∨ predicate Strcat ∨
    predicate VfromList ∨ predicate Vsub ∨ predicate Vlength ∨ predicate Aalloc ∨ predicate AallocEmpty ∨
    predicate AallocFixed ∨ predicate Asub ∨ predicate Alength ∨ predicate Aupdate ∨ predicate Strsub_unsafe ∨
    predicate Vsub_unsafe ∨ predicate Asub_unsafe ∨ predicate Aupdate_unsafe ∨ predicate Aw8sub_unsafe ∨
    predicate Aw8update_unsafe ∨ predicate Aw8subBit_unsafe ∨ predicate Aw8updateBit_unsafe ∨
    (∃payload0. predicate (ThunkOp payload0)) ∨ predicate ListAppend ∨ predicate ConfigGC ∨
    (∃payload0. predicate (FFI payload0)) ∨ predicate Eval ∨ predicate Env_id -/
theorem ast_operator_exists (predicate : op → Prop) :
    (∃ ast_value, predicate ast_value) =
      ((∃ payload0 payload1, predicate (Arith payload0 payload1)) ∨
        (∃ payload0, predicate (UnsafeIndexArith payload0)) ∨
          (∃ payload0, predicate (UnsafeIndexTest payload0)) ∨
            (∃ payload0 payload1, predicate (FromTo payload0 payload1)) ∨
              predicate Equality ∨
                predicate PolyCompare ∨
                  predicate PtrEq ∨
                    (∃ payload0 payload1, predicate (Test payload0 payload1)) ∨
                      predicate Opapp ∨
                        predicate Opassign ∨
                          predicate Opref ∨
                            predicate Opderef ∨
                              predicate Aw8alloc ∨
                                predicate Aw8sub ∨
                                  predicate Aw8length ∨
                                    predicate Aw8ScanEq ∨
                                      predicate Aw8ScanNeq ∨
                                        predicate Aw8update ∨
                                          predicate Aw8subBit ∨
                                            predicate Aw8updateBit ∨
                                              predicate CopyStrStr ∨
                                                predicate CopyStrAw8 ∨
                                                  predicate CopyAw8Str ∨
                                                    predicate CopyAw8Aw8 ∨
                                                      predicate CopyVecVec ∨
                                                        predicate CopyVecArr ∨
                                                          predicate CopyArrVec ∨
                                                            predicate CopyArrArr ∨
                                                              predicate XorAw8Str_unsafe ∨
                                                                predicate Implode ∨
                                                                  predicate Explode ∨
                                                                    predicate Strsub ∨
                                                                      predicate Strlen ∨
                                                                        predicate StrScanEq ∨
                                                                          predicate StrScanNeq ∨
                                                                            predicate Strcat ∨
                                                                              predicate VfromList ∨
                                                                                predicate Vsub ∨
                                                                                  predicate Vlength ∨
                                                                                    predicate Aalloc ∨
                                                                                      predicate AallocEmpty ∨
                                                                                        predicate AallocFixed ∨
                                                                                          predicate Asub ∨
                                                                                            predicate Alength ∨
                                                                                              predicate Aupdate ∨
                                                                                                predicate Strsub_unsafe ∨
                                                                                                  predicate Vsub_unsafe ∨
                                                                                                    predicate
                                                                                                        Asub_unsafe ∨
                                                                                                      predicate
                                                                                                          Aupdate_unsafe ∨
                                                                                                        predicate
                                                                                                            Aw8sub_unsafe ∨
                                                                                                          predicate
                                                                                                              Aw8update_unsafe ∨
                                                                                                            predicate
                                                                                                                Aw8subBit_unsafe ∨
                                                                                                              predicate
                                                                                                                  Aw8updateBit_unsafe ∨
                                                                                                                (∃
                                                                                                                    payload0,
                                                                                                                    predicate
                                                                                                                      (ThunkOp
                                                                                                                        payload0)) ∨
                                                                                                                  predicate
                                                                                                                      ListAppend ∨
                                                                                                                    predicate
                                                                                                                        ConfigGC ∨
                                                                                                                      (∃
                                                                                                                          payload0,
                                                                                                                          predicate
                                                                                                                            (FFI
                                                                                                                              payload0)) ∨
                                                                                                                        predicate
                                                                                                                            Eval ∨
                                                                                                                          predicate
                                                                                                                            Env_id) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧ ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
  datatype_signature ctMap type_id = ast_canonical_signature (ast_canonical_tenvT base identities) «op» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «arith»)) ARITH_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «prim_type»)) PRIM_TYPE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «thunk_op»)) THUNK_OP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «test»)) TEST_TYPE ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) OP_TYPE -/
theorem type_rep_complete_op (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
            datatype_signature ctMap type_id =
                ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "op")) ∧
              type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "arith")))) ARITH_TYPE ∧
                type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "prim_type")))) PRIM_TYPE_TYPE ∧
                  type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "thunk_op")))) THUNK_OP_TYPE ∧
                    type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "test")))) TEST_TYPE →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) OP_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM type_id prim_type_nums ∧ ast_canonical_primitive_types tenvT ∧
  datatype_signature ctMap type_id = ast_canonical_signature tenvT «locs» ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] type_id) LOCS_TYPE -/
theorem type_rep_complete_locs (ctMap : fmap stamp (List mlstring × List t × Nat)) (type_id : Nat) (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ¬MEM type_id prim_type_nums ∧
          ast_canonical_primitive_types tenvT ∧
            datatype_signature ctMap type_id = ast_canonical_signature tenvT (implode (lit "locs")) →
      type_rep_complete tvs ctMap tenvS (Tapp [] type_id) LOCS_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ¬MEM (identities «id») prim_type_nums ∧
  datatype_signature ctMap (identities «id») = ast_canonical_signature (ast_canonical_tenvT base identities) «id» ∧
  type_rep_complete tvs ctMap tenvS module_ty module_rep ∧ type_rep_complete tvs ctMap tenvS name_ty name_rep ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [module_ty; name_ty] (identities «id»)) (ID_TYPE module_rep name_rep) -/
theorem type_rep_complete_id {α β : Type} [Nonempty α] [Nonempty β] (ctMap : fmap stamp (List mlstring × List t × Nat)) (identities : mlstring → Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (tvs : Nat) (tenvS : fmap Nat store_t) (module_ty : t) (module_rep : α → v → Prop) (name_ty : t) (name_rep : β → v → Prop) :
    ctMap_ok ctMap ∧
        ¬IN (identities (implode (lit "id"))) (LIST_TO_SET prim_type_nums) ∧
          datatype_signature ctMap (identities (implode (lit "id"))) =
              ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "id")) ∧
            type_rep_complete tvs ctMap tenvS module_ty module_rep ∧ type_rep_complete tvs ctMap tenvS name_ty name_rep →
      type_rep_complete tvs ctMap tenvS (Tapp [module_ty, name_ty] (identities (implode (lit "id"))))
        (ID_TYPE module_rep name_rep) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ ¬MEM (identities «ast_t») prim_type_nums ∧
  ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «list») = SOME ([list_parameter],Tlist (Tvar list_parameter)) ∧
  datatype_signature ctMap (identities «ast_t») = ast_canonical_signature (ast_canonical_tenvT base identities) «ast_t» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [Tstring; Tstring] (identities «id»)) (ID_TYPE STRING_TYPE STRING_TYPE) ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «ast_t»)) AST_T_TYPE -/
theorem type_rep_complete_ast_t (ctMap : fmap stamp (List mlstring × List t × Nat)) (identities : mlstring → Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (list_parameter : mlstring) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ctMap_has_lists ctMap ∧
          ¬IN (identities (implode (lit "ast_t"))) (LIST_TO_SET prim_type_nums) ∧
            ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
              «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "list"))) =
                  some ([list_parameter], Tlist (Tvar list_parameter)) ∧
                datatype_signature ctMap (identities (implode (lit "ast_t"))) =
                    ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "ast_t")) ∧
                  type_rep_complete tvs ctMap tenvS (Tapp [Tstring, Tstring] (identities (implode (lit "id"))))
                    (ID_TYPE STRING_TYPE STRING_TYPE) →
      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "ast_t")))) AST_T_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ ¬MEM (identities «shape_assert») prim_type_nums ∧
  ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «list») = SOME ([list_parameter],Tlist (Tvar list_parameter)) ∧
  datatype_signature ctMap (identities «shape_assert») =
  ast_canonical_signature (ast_canonical_tenvT base identities) «shape_assert» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «prim_type»)) PRIM_TYPE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [Tstring; Tstring] (identities «id»)) (ID_TYPE STRING_TYPE STRING_TYPE) ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «shape_assert»)) SHAPE_ASSERT_TYPE -/
theorem type_rep_complete_shape_assert (ctMap : fmap stamp (List mlstring × List t × Nat)) (identities : mlstring → Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (list_parameter : mlstring) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ctMap_has_lists ctMap ∧
          ¬IN (identities (implode (lit "shape_assert"))) (LIST_TO_SET prim_type_nums) ∧
            ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
              «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "list"))) =
                  some ([list_parameter], Tlist (Tvar list_parameter)) ∧
                datatype_signature ctMap (identities (implode (lit "shape_assert"))) =
                    ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "shape_assert")) ∧
                  type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "prim_type")))) PRIM_TYPE_TYPE ∧
                    type_rep_complete tvs ctMap tenvS (Tapp [Tstring, Tstring] (identities (implode (lit "id"))))
                      (ID_TYPE STRING_TYPE STRING_TYPE) →
      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "shape_assert")))) SHAPE_ASSERT_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ ¬MEM (identities «pat») prim_type_nums ∧ ¬MEM option_id prim_type_nums ∧
  ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «list») = SOME ([list_parameter],Tlist (Tvar list_parameter)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «option») =
  SOME ([option_parameter],Tapp [Tvar option_parameter] option_id) ∧
  datatype_signature ctMap (identities «pat») = ast_canonical_signature (ast_canonical_tenvT base identities) «pat» ∧
  instantiated_datatype_signature [Tapp [Tstring; Tstring] (identities «id»)] ctMap option_id =
  option_rep_signature (Tapp [Tstring; Tstring] (identities «id»)) ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «ast_t»)) AST_T_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «lit»)) LIT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [Tstring; Tstring] (identities «id»)) (ID_TYPE STRING_TYPE STRING_TYPE) ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «pat»)) PAT_TYPE -/
theorem type_rep_complete_pat (ctMap : fmap stamp (List mlstring × List t × Nat)) (identities : mlstring → Nat) (option_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (list_parameter : mlstring) (option_parameter : mlstring) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ctMap_has_lists ctMap ∧
          ¬IN (identities (implode (lit "pat"))) (LIST_TO_SET prim_type_nums) ∧
            ¬MEM option_id prim_type_nums ∧
              ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
                «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "list"))) =
                    some ([list_parameter], Tlist (Tvar list_parameter)) ∧
                  «namespace».nsLookup (ast_canonical_tenvT base identities)
                        («namespace».Short (implode (lit "option"))) =
                      some ([option_parameter], Tapp [Tvar option_parameter] option_id) ∧
                    datatype_signature ctMap (identities (implode (lit "pat"))) =
                        ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "pat")) ∧
                      instantiated_datatype_signature [Tapp [Tstring, Tstring] (identities (implode (lit "id")))] ctMap
                            option_id =
                          option_rep_signature (Tapp [Tstring, Tstring] (identities (implode (lit "id")))) ∧
                        type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "ast_t")))) AST_T_TYPE ∧
                          type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "lit")))) LIT_TYPE ∧
                            type_rep_complete tvs ctMap tenvS (Tapp [Tstring, Tstring] (identities (implode (lit "id"))))
                              (ID_TYPE STRING_TYPE STRING_TYPE) →
      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "pat")))) PAT_TYPE := by
  replayed

/- HOL4: ∀predicate.
    (∃ast_value. predicate ast_value) ⇔
    (∃payload0. predicate (Raise payload0)) ∨ (∃payload0 payload1. predicate (Handle payload0 payload1)) ∨
    (∃payload0. predicate (Lit payload0)) ∨ (∃payload0 payload1. predicate (Con payload0 payload1)) ∨
    (∃payload0. predicate (Var payload0)) ∨ (∃payload0 payload1. predicate (Fun payload0 payload1)) ∨
    (∃payload0 payload1. predicate (App payload0 payload1)) ∨
    (∃payload0 payload1 payload2. predicate (Log payload0 payload1 payload2)) ∨
    (∃payload0 payload1 payload2. predicate (If payload0 payload1 payload2)) ∨
    (∃payload0 payload1. predicate (Mat payload0 payload1)) ∨
    (∃payload0 payload1 payload2. predicate (Let payload0 payload1 payload2)) ∨
    (∃payload0 payload1. predicate (Letrec payload0 payload1)) ∨
    (∃payload0 payload1. predicate (Tannot payload0 payload1)) ∨
    (∃payload0 payload1. predicate (Lannot payload0 payload1)) ∨
    (∃payload0 payload1. predicate (Open payload0 payload1)) ∨ ∃payload0 payload1. predicate (Assert payload0 payload1) -/
theorem ast_expression_exists (predicate : exp → Prop) :
    (∃ ast_value, predicate ast_value) =
      ((∃ payload0, predicate (Raise payload0)) ∨
        (∃ payload0 payload1, predicate (Handle payload0 payload1)) ∨
          (∃ payload0, predicate (Lit payload0)) ∨
            (∃ payload0 payload1, predicate (Con payload0 payload1)) ∨
              (∃ payload0, predicate (Ident payload0)) ∨
                (∃ payload0 payload1, predicate (Fun payload0 payload1)) ∨
                  (∃ payload0 payload1, predicate (App payload0 payload1)) ∨
                    (∃ payload0 payload1 payload2, predicate (Log payload0 payload1 payload2)) ∨
                      (∃ payload0 payload1 payload2, predicate (If payload0 payload1 payload2)) ∨
                        (∃ payload0 payload1, predicate (Mat payload0 payload1)) ∨
                          (∃ payload0 payload1 payload2, predicate (Let payload0 payload1 payload2)) ∨
                            (∃ payload0 payload1, predicate (Letrec payload0 payload1)) ∨
                              (∃ payload0 payload1, predicate (Tannot payload0 payload1)) ∨
                                (∃ payload0 payload1, predicate (Lannot payload0 payload1)) ∨
                                  (∃ payload0 payload1, predicate (Open payload0 payload1)) ∨
                                    ∃ payload0 payload1, predicate (Assert payload0 payload1)) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ ¬MEM (identities «exp») prim_type_nums ∧ ¬MEM option_id prim_type_nums ∧
  ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «list») = SOME ([list_parameter],Tlist (Tvar list_parameter)) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «option») =
  SOME ([option_parameter],Tapp [Tvar option_parameter] option_id) ∧
  datatype_signature ctMap (identities «exp») = ast_canonical_signature (ast_canonical_tenvT base identities) «exp» ∧
  (∀element_ty. instantiated_datatype_signature [element_ty] ctMap option_id = option_rep_signature element_ty) ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «ast_t»)) AST_T_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «lit»)) LIT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «pat»)) PAT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «op»)) OP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «lop»)) LOP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «locs»)) LOCS_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «shape_assert»)) SHAPE_ASSERT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [Tstring; Tstring] (identities «id»)) (ID_TYPE STRING_TYPE STRING_TYPE) ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «exp»)) EXP_TYPE -/
theorem type_rep_complete_exp (ctMap : fmap stamp (List mlstring × List t × Nat)) (identities : mlstring → Nat) (option_id : Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (list_parameter : mlstring) (option_parameter : mlstring) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ctMap_has_lists ctMap ∧
          ¬IN (identities (implode (lit "exp"))) (LIST_TO_SET prim_type_nums) ∧
            ¬MEM option_id prim_type_nums ∧
              ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
                «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "list"))) =
                    some ([list_parameter], Tlist (Tvar list_parameter)) ∧
                  «namespace».nsLookup (ast_canonical_tenvT base identities)
                        («namespace».Short (implode (lit "option"))) =
                      some ([option_parameter], Tapp [Tvar option_parameter] option_id) ∧
                    datatype_signature ctMap (identities (implode (lit "exp"))) =
                        ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "exp")) ∧
                      (∀ (element_ty : t),
                          instantiated_datatype_signature [element_ty] ctMap option_id =
                            option_rep_signature element_ty) ∧
                        type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "ast_t")))) AST_T_TYPE ∧
                          type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "lit")))) LIT_TYPE ∧
                            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "pat")))) PAT_TYPE ∧
                              type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "op")))) OP_TYPE ∧
                                type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "lop")))) LOP_TYPE ∧
                                  type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "locs"))))
                                      LOCS_TYPE ∧
                                    type_rep_complete tvs ctMap tenvS
                                        (Tapp [] (identities (implode (lit "shape_assert")))) SHAPE_ASSERT_TYPE ∧
                                      type_rep_complete tvs ctMap tenvS
                                        (Tapp [Tstring, Tstring] (identities (implode (lit "id"))))
                                        (ID_TYPE STRING_TYPE STRING_TYPE) →
      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "exp")))) EXP_TYPE := by
  replayed

/- HOL4: ∀predicate.
    (∃ast_value. predicate ast_value) ⇔
    (∃payload0 payload1 payload2. predicate (Dlet payload0 payload1 payload2)) ∨
    (∃payload0 payload1. predicate (Dletrec payload0 payload1)) ∨
    (∃payload0 payload1. predicate (Dtype payload0 payload1)) ∨
    (∃payload0 payload1 payload2 payload3. predicate (Dtabbrev payload0 payload1 payload2 payload3)) ∨
    (∃payload0 payload1 payload2. predicate (Dexn payload0 payload1 payload2)) ∨
    (∃payload0 payload1. predicate (Dmod payload0 payload1)) ∨
    (∃payload0 payload1. predicate (Dlocal payload0 payload1)) ∨ (∃payload0. predicate (Denv payload0)) ∨
    ∃payload0 payload1. predicate (Dopen payload0 payload1) -/
theorem ast_declaration_exists (predicate : dec → Prop) :
    (∃ ast_value, predicate ast_value) =
      ((∃ payload0 payload1 payload2, predicate (Dlet payload0 payload1 payload2)) ∨
        (∃ payload0 payload1, predicate (Dletrec payload0 payload1)) ∨
          (∃ payload0 payload1, predicate (Dtype payload0 payload1)) ∨
            (∃ payload0 payload1 payload2 payload3, predicate (Dtabbrev payload0 payload1 payload2 payload3)) ∨
              (∃ payload0 payload1 payload2, predicate (Dexn payload0 payload1 payload2)) ∨
                (∃ payload0 payload1, predicate (Dmod payload0 payload1)) ∨
                  (∃ payload0 payload1, predicate (Dlocal payload0 payload1)) ∨
                    (∃ payload0, predicate (Denv payload0)) ∨ ∃ payload0 payload1, predicate (Dopen payload0 payload1)) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ ¬MEM (identities «dec») prim_type_nums ∧
  ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
  nsLookup (ast_canonical_tenvT base identities) (Short «list») = SOME ([list_parameter],Tlist (Tvar list_parameter)) ∧
  datatype_signature ctMap (identities «dec») = ast_canonical_signature (ast_canonical_tenvT base identities) «dec» ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «ast_t»)) AST_T_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «pat»)) PAT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «exp»)) EXP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «locs»)) LOCS_TYPE ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «dec»)) DEC_TYPE -/
theorem type_rep_complete_dec (ctMap : fmap stamp (List mlstring × List t × Nat)) (identities : mlstring → Nat) (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (list_parameter : mlstring) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧
        ctMap_has_lists ctMap ∧
          ¬IN (identities (implode (lit "dec"))) (LIST_TO_SET prim_type_nums) ∧
            ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
              «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "list"))) =
                  some ([list_parameter], Tlist (Tvar list_parameter)) ∧
                datatype_signature ctMap (identities (implode (lit "dec"))) =
                    ast_canonical_signature (ast_canonical_tenvT base identities) (implode (lit "dec")) ∧
                  type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "ast_t")))) AST_T_TYPE ∧
                    type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "pat")))) PAT_TYPE ∧
                      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "exp")))) EXP_TYPE ∧
                        type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "locs")))) LOCS_TYPE →
      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "dec")))) DEC_TYPE := by
  replayed

/- HOL4: ast_canonical_family_context base identities option_id ctMap ∧ MEM registered_name ast_canonical_type_names ⇒
  ¬MEM (identities registered_name) prim_type_nums ∧
  datatype_signature ctMap (identities registered_name) =
  ast_canonical_signature (ast_canonical_tenvT base identities) registered_name -/
theorem ast_canonical_family_entry (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (option_id : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (registered_name : mlstring) :
    ast_canonical_family_context base identities option_id ctMap ∧
        MEM registered_name ast_canonical_type_names →
      ¬MEM (identities registered_name) prim_type_nums ∧
        datatype_signature ctMap (identities registered_name) =
          ast_canonical_signature (ast_canonical_tenvT base identities) registered_name := by
  replayed

/- HOL4: ast_canonical_family_context base identities option_id ctMap ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «lit»)) LIT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [Tstring; Tstring] (identities «id»)) (ID_TYPE STRING_TYPE STRING_TYPE) ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «ast_t»)) AST_T_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «pat»)) PAT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «lop»)) LOP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «shift»)) SHIFT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «word_size»)) WORD_SIZE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «prim_type»)) PRIM_TYPE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «div_round»)) DIV_ROUND_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «arith»)) ARITH_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «opb»)) OPB_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «test»)) TEST_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «thunk_mode»)) THUNK_MODE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «thunk_op»)) THUNK_OP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «op»)) OP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «locs»)) LOCS_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «shape_assert»)) SHAPE_ASSERT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «exp»)) EXP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (identities «dec»)) DEC_TYPE -/
theorem ast_canonical_family_complete (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (option_id : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ast_canonical_family_context base identities option_id ctMap →
      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "lit")))) LIT_TYPE ∧
        type_rep_complete tvs ctMap tenvS (Tapp [Tstring, Tstring] (identities (implode (lit "id"))))
            (ID_TYPE STRING_TYPE STRING_TYPE) ∧
          type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "ast_t")))) AST_T_TYPE ∧
            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "pat")))) PAT_TYPE ∧
              type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "lop")))) LOP_TYPE ∧
                type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "shift")))) SHIFT_TYPE ∧
                  type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "word_size")))) WORD_SIZE_TYPE ∧
                    type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "prim_type")))) PRIM_TYPE_TYPE ∧
                      type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "div_round"))))
                          DIV_ROUND_TYPE ∧
                        type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "arith")))) ARITH_TYPE ∧
                          type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "opb")))) OPB_TYPE ∧
                            type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "test")))) TEST_TYPE ∧
                              type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "thunk_mode"))))
                                  THUNK_MODE_TYPE ∧
                                type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "thunk_op"))))
                                    THUNK_OP_TYPE ∧
                                  type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "op")))) OP_TYPE ∧
                                    type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "locs"))))
                                        LOCS_TYPE ∧
                                      type_rep_complete tvs ctMap tenvS
                                          (Tapp [] (identities (implode (lit "shape_assert")))) SHAPE_ASSERT_TYPE ∧
                                        type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "exp"))))
                                            EXP_TYPE ∧
                                          type_rep_complete tvs ctMap tenvS (Tapp [] (identities (implode (lit "dec"))))
                                            DEC_TYPE := by
  replayed

/- HOL4: IsTypeRep DEC_v DEC_TYPE -/
theorem ast_dec_type_rep : IsTypeRep DEC_v DEC_TYPE := by
  replayed

/- HOL4: IsTypeRep (LIST_v DEC_v) (LIST_TYPE DEC_TYPE) -/
theorem ast_dec_list_type_rep : IsTypeRep (LIST_v DEC_v) (LIST_TYPE DEC_TYPE) := by
  replayed

/- HOL4: EqualityType (LIST_TYPE DEC_TYPE) -/
theorem ast_dec_list_equality : EqualityType (LIST_TYPE DEC_TYPE) := by
  replayed

/- HOL4: LIST_TYPE DEC_TYPE decs value ⇔ LIST_v DEC_v decs = value -/
theorem ast_dec_list_representation (decs : List dec) (value : v) :
    LIST_TYPE DEC_TYPE decs value = (LIST_v DEC_v decs = value) := by
  replayed

/- HOL4: stamp_rel ft fe (TypeStamp «[]» list_type_num 0) (TypeStamp «[]» list_type_num 0) ∧
  stamp_rel ft fe (TypeStamp «::» list_type_num 1) (TypeStamp «::» list_type_num 1) ∧ (∀item. v_rel fr ft fe (element_v item) (element_v item)) ⇒
  ∀items. v_rel fr ft fe (LIST_v element_v items) (LIST_v element_v items) -/
theorem ast_encoder_list_self {α : Type} [Nonempty α] (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) (element_v : α → v) :
    (stamp_rel ft fe (TypeStamp (implode (lit "[]")) list_type_num 0) (TypeStamp (implode (lit "[]")) list_type_num 0) ∧
        stamp_rel ft fe (TypeStamp (implode (lit "::")) list_type_num 1)
            (TypeStamp (implode (lit "::")) list_type_num 1) ∧
          ∀ (item : α), v_rel fr ft fe (element_v item) (element_v item)) →
      ∀ (items : List α), v_rel fr ft fe (LIST_v element_v items) (LIST_v element_v items) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒ ∀literal. v_rel fr ft fe (LIT_v literal) (LIT_v literal) -/
theorem ast_literal_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      ∀ (literal : ast.lit), v_rel fr ft fe (LIT_v literal) (LIT_v literal) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ∧ (∀name. v_rel fr ft fe (module_v name) (module_v name)) ∧
  (∀name. v_rel fr ft fe (name_v name) (name_v name)) ⇒
  ∀identifier. v_rel fr ft fe (ID_v module_v name_v identifier) (ID_v module_v name_v identifier) -/
theorem ast_identifier_encoder_self {β α : Type} [Nonempty β] [Nonempty α] (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) (module_v : α → v) (name_v : β → v) :
    ((∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) ∧
        (∀ (name : α), v_rel fr ft fe (module_v name) (module_v name)) ∧
          ∀ (name : β), v_rel fr ft fe (name_v name) (name_v name)) →
      ∀ (identifier : «namespace».id α β),
        v_rel fr ft fe (ID_v module_v name_v identifier) (ID_v module_v name_v identifier) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀ty. v_rel fr ft fe (AST_T_v ty) (AST_T_v ty)) ∧ ∀tys. v_rel fr ft fe (AST_T_v_aux_1 tys) (AST_T_v_aux_1 tys) -/
theorem ast_type_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (ty : ast_t), v_rel fr ft fe (AST_T_v ty) (AST_T_v ty)) ∧
        ∀ (tys : List ast_t), v_rel fr ft fe (AST_T_v_aux_1 tys) (AST_T_v_aux_1 tys) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ∧ (∀item. v_rel fr ft fe (element_v item) (element_v item)) ⇒
  ∀item. v_rel fr ft fe (OPTION_v element_v item) (OPTION_v element_v item) -/
theorem ast_option_encoder_self {α : Type} [Nonempty α] (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) (element_v : α → v) :
    ((∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) ∧
        ∀ (item : α), v_rel fr ft fe (element_v item) (element_v item)) →
      ∀ (item : Option α), v_rel fr ft fe (OPTION_v element_v item) (OPTION_v element_v item) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀pattern. v_rel fr ft fe (PAT_v pattern) (PAT_v pattern)) ∧ ∀patterns. v_rel fr ft fe (PAT_v_aux_1 patterns) (PAT_v_aux_1 patterns) -/
theorem ast_pattern_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (pattern : pat), v_rel fr ft fe (PAT_v pattern) (PAT_v pattern)) ∧
        ∀ (patterns : List pat), v_rel fr ft fe (PAT_v_aux_1 patterns) (PAT_v_aux_1 patterns) := by
  replayed

/- HOL4: (∀item. v_rel fr ft fe (left_v item) (left_v item)) ∧ (∀item. v_rel fr ft fe (right_v item) (right_v item)) ⇒
  ∀pair. v_rel fr ft fe (PAIR_v left_v right_v pair) (PAIR_v left_v right_v pair) -/
theorem ast_encoder_pair_self {β α : Type} [Nonempty β] [Nonempty α] (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (left_v : α → v) (right_v : β → v) :
    ((∀ (item : α), v_rel fr ft fe (left_v item) (left_v item)) ∧
        ∀ (item : β), v_rel fr ft fe (right_v item) (right_v item)) →
      ∀ (pair : α × β), v_rel fr ft fe (PAIR_v left_v right_v pair) (PAIR_v left_v right_v pair) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀arg. v_rel fr ft fe (BOOL_v arg) (BOOL_v arg)) ∧ (∀arg. v_rel fr ft fe (LOP_v arg) (LOP_v arg)) ∧ (∀arg. v_rel fr ft fe (SHIFT_v arg) (SHIFT_v arg)) ∧
  (∀arg. v_rel fr ft fe (DIV_ROUND_v arg) (DIV_ROUND_v arg)) ∧ (∀arg. v_rel fr ft fe (WORD_SIZE_v arg) (WORD_SIZE_v arg)) ∧
  (∀arg. v_rel fr ft fe (OPB_v arg) (OPB_v arg)) ∧ (∀arg. v_rel fr ft fe (THUNK_MODE_v arg) (THUNK_MODE_v arg)) ∧
  (∀arg. v_rel fr ft fe (PRIM_v_v arg) (PRIM_v_v arg)) ∧ ∀arg. v_rel fr ft fe (LOCS_v arg) (LOCS_v arg) -/
theorem ast_leaf_encoders_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (arg : Prop), v_rel fr ft fe (BOOL_v arg) (BOOL_v arg)) ∧
        (∀ (arg : lop), v_rel fr ft fe (LOP_v arg) (LOP_v arg)) ∧
          (∀ (arg : shift), v_rel fr ft fe (SHIFT_v arg) (SHIFT_v arg)) ∧
            (∀ (arg : div_round), v_rel fr ft fe (DIV_ROUND_v arg) (DIV_ROUND_v arg)) ∧
              (∀ (arg : word_size), v_rel fr ft fe (WORD_SIZE_v arg) (WORD_SIZE_v arg)) ∧
                (∀ (arg : opb), v_rel fr ft fe (OPB_v arg) (OPB_v arg)) ∧
                  (∀ (arg : thunk_mode), v_rel fr ft fe (THUNK_MODE_v arg) (THUNK_MODE_v arg)) ∧
                    (∀ (arg : prim_type), v_rel fr ft fe (PRIM_v_v arg) (PRIM_v_v arg)) ∧
                      ∀ (arg : locs), v_rel fr ft fe (LOCS_v arg) (LOCS_v arg) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀arg. v_rel fr ft fe (ARITH_v arg) (ARITH_v arg)) ∧ (∀arg. v_rel fr ft fe (TEST_v arg) (TEST_v arg)) ∧
  (∀arg. v_rel fr ft fe (THUNK_OP_v arg) (THUNK_OP_v arg)) ∧ ∀arg. v_rel fr ft fe (OP_v arg) (OP_v arg) -/
theorem ast_operator_encoders_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (arg : arith), v_rel fr ft fe (ARITH_v arg) (ARITH_v arg)) ∧
        (∀ (arg : test), v_rel fr ft fe (TEST_v arg) (TEST_v arg)) ∧
          (∀ (arg : thunk_op), v_rel fr ft fe (THUNK_OP_v arg) (THUNK_OP_v arg)) ∧
            ∀ (arg : op), v_rel fr ft fe (OP_v arg) (OP_v arg) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀sa. v_rel fr ft fe (SHAPE_ASSERT_v sa) (SHAPE_ASSERT_v sa)) ∧ ∀sas. v_rel fr ft fe (SHAPE_ASSERT_v_aux_1 sas) (SHAPE_ASSERT_v_aux_1 sas) -/
theorem ast_shape_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (sa : shape_assert), v_rel fr ft fe (SHAPE_ASSERT_v sa) (SHAPE_ASSERT_v sa)) ∧
        ∀ (sas : List shape_assert), v_rel fr ft fe (SHAPE_ASSERT_v_aux_1 sas) (SHAPE_ASSERT_v_aux_1 sas) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀arg. v_rel fr ft fe (EXP_v arg) (EXP_v arg)) ∧ (∀arg. v_rel fr ft fe (EXP_v_aux_1 arg) (EXP_v_aux_1 arg)) ∧
  (∀arg. v_rel fr ft fe (EXP_v_aux_2 arg) (EXP_v_aux_2 arg)) ∧ (∀arg. v_rel fr ft fe (EXP_v_aux_3 arg) (EXP_v_aux_3 arg)) ∧
  (∀arg. v_rel fr ft fe (EXP_v_aux_4 arg) (EXP_v_aux_4 arg)) ∧ (∀arg. v_rel fr ft fe (EXP_v_aux_5 arg) (EXP_v_aux_5 arg)) ∧
  ∀arg. v_rel fr ft fe (EXP_v_aux_6 arg) (EXP_v_aux_6 arg) -/
theorem ast_expression_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (arg : exp), v_rel fr ft fe (EXP_v arg) (EXP_v arg)) ∧
        (∀ (arg : List (pat × exp)), v_rel fr ft fe (EXP_v_aux_1 arg) (EXP_v_aux_1 arg)) ∧
          (∀ (arg : pat × exp), v_rel fr ft fe (EXP_v_aux_2 arg) (EXP_v_aux_2 arg)) ∧
            (∀ (arg : List exp), v_rel fr ft fe (EXP_v_aux_3 arg) (EXP_v_aux_3 arg)) ∧
              (∀ (arg : List (mlstring × mlstring × exp)), v_rel fr ft fe (EXP_v_aux_4 arg) (EXP_v_aux_4 arg)) ∧
                (∀ (arg : mlstring × mlstring × exp), v_rel fr ft fe (EXP_v_aux_5 arg) (EXP_v_aux_5 arg)) ∧
                  ∀ (arg : mlstring × exp), v_rel fr ft fe (EXP_v_aux_6 arg) (EXP_v_aux_6 arg) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  (∀arg. v_rel fr ft fe (DEC_v arg) (DEC_v arg)) ∧ ∀arg. v_rel fr ft fe (DEC_v_aux_1 arg) (DEC_v_aux_1 arg) -/
theorem ast_declaration_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      (∀ (arg : dec), v_rel fr ft fe (DEC_v arg) (DEC_v arg)) ∧
        ∀ (arg : List dec), v_rel fr ft fe (DEC_v_aux_1 arg) (DEC_v_aux_1 arg) := by
  replayed

/- HOL4: (∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp) ⇒
  ∀decs. v_rel fr ft fe (LIST_v DEC_v decs) (LIST_v DEC_v decs) -/
theorem ast_dec_list_encoder_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp) →
      ∀ (decs : List dec), v_rel fr ft fe (LIST_v DEC_v decs) (LIST_v DEC_v decs) := by
  replayed

end astCanonical
