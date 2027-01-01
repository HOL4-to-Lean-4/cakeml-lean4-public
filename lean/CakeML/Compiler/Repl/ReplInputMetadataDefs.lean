import CakeML.Prelude.M25Library
import CakeML.Compiler.Bootstrap.Translation.CompilerPrograms
import CakeML.Basis.AstProg
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Translator.MlProg
import CakeML.Semantics.PrimTypes
import CakeML.Compiler.Inference.InferCv
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.CvTranslator.BackendCv
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Ast
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputMetadata
open HOL
open ast (Aalloc AallocEmpty Absolute Alength AltCompare Andalso App Arith Asr Asub Atapp Atfun Attup Atvar Aupdate Aw8ScanEq Aw8ScanNeq Aw8alloc Aw8length Aw8sub Aw8subBit Aw8update Aw8updateBit BoolT CharT Compare Con ConfigGC CopyArrArr CopyArrVec CopyAw8Aw8 CopyAw8Str CopyStrAw8 CopyStrStr CopyVecArr CopyVecVec Dexn Dlet Dletrec Dlocal Dmod Dtabbrev Dtype Equality Explode FFI FMA Float64 Float64T FromTo Fun Geq Gt Handle Ident If Implode IntLit IntT Leq Let Letrec ListAppend Lit Locs Log Lsl Lsr Lt Mat NoLocs Opapp Opassign Opderef Opref Orelse Pany Pcon PolyCompare PtrEq Pvar Raise Ror RoundDown Shift Sqrt StrLit StrScanEq StrScanNeq StrT Strcat Strlen Strsub Test TowardsZero VfromList Vlength Vsub W64 W8 Word64 Word8 WordT Xor arith ast_t dec div_round exp locs lop op opb pat prim_type shift test word_size)
open envRel (ienv_to_tenv)
open infer (inf_env infer_st)
open infer_t (Infer_Tapp Infer_Tuvar Infer_Tvar_db infer_t)
open mlstring (implode mlstring)
open repl_init_types (repl_input_type repl_sum_type_id)
open typeSystem (Tapp Tbool Tbool_num Texn Tlist_num Tstring Tvar t type_env)

/- HOL4: repl_ast_type_ids =
  [(«lit»,34); («id»,35); («ast_t»,36); («pat»,37); («lop»,38); («shift»,39); («word_size»,40); («prim_type»,41);
   («div_round»,42); («arith»,43); («opb»,44); («test»,45); («thunk_mode»,46); («thunk_op»,47); («op»,48); («locs»,49);
   («shape_assert»,50); («exp»,51); («dec»,52)] -/
def repl_ast_type_ids : List (mlstring × Nat) :=
  [(implode (lit "lit"), 34), (implode (lit "id"), 35), (implode (lit "ast_t"), 36), (implode (lit "pat"), 37),
    (implode (lit "lop"), 38), (implode (lit "shift"), 39), (implode (lit "word_size"), 40),
    (implode (lit "prim_type"), 41), (implode (lit "div_round"), 42), (implode (lit "arith"), 43),
    (implode (lit "opb"), 44), (implode (lit "test"), 45), (implode (lit "thunk_mode"), 46),
    (implode (lit "thunk_op"), 47), (implode (lit "op"), 48), (implode (lit "locs"), 49),
    (implode (lit "shape_assert"), 50), (implode (lit "exp"), 51), (implode (lit "dec"), 52)]

/- HOL4: repl_option_type_id = 15 -/
def repl_option_type_id : Nat := 15

/- HOL4: repl_input_datatype_ids =
  set (MAP SND repl_ast_type_ids) ∪ {Tbool_num; Tlist_num; repl_sum_type_id; repl_option_type_id} -/
def repl_input_datatype_ids : Nat → Prop :=
  UNION (LIST_TO_SET (MAP Prod.snd repl_ast_type_ids))
    (INSERT Tbool_num (INSERT Tlist_num (INSERT repl_sum_type_id (INSERT repl_option_type_id EMPTY))))

/- HOL4: repl_input_catalogue_entries =
  [(34,
    {(«Intlit»,21,0,[],[Tapp [] 5]); («Char»,21,1,[],[Tapp [] 2]); («Strlit»,21,2,[],[Tapp [] 8]);
     («Word8»,21,3,[],[Tapp [] 12]); («Word64»,21,4,[],[Tapp [] 11]); («Float64»,21,5,[],[Tapp [] 11])});
   (35,{(«Short»,22,0,[«'m»; «'n»],[Tvar «'n»]); («Long»,22,1,[«'m»; «'n»],[Tvar «'m»; Tapp [Tvar «'m»; Tvar «'n»] 35])});
   (36,
    {(«Atvar»,23,0,[],[Tapp [] 8]); («Atfun»,23,1,[],[Tapp [] 36; Tapp [] 36]); («Attup»,23,2,[],[Tapp [Tapp [] 36] 6]);
     («Atapp»,23,3,[],[Tapp [Tapp [] 36] 6; Tapp [Tapp [] 8; Tapp [] 8] 35])});
   (37,
    {(«Pany»,24,0,[],[]); («Pvar»,24,1,[],[Tapp [] 8]); («Plit»,24,2,[],[Tapp [] 34]);
     («Pcon»,24,3,[],[Tapp [Tapp [Tapp [] 8; Tapp [] 8] 35] 15; Tapp [Tapp [] 37] 6]); («Pref»,24,4,[],[Tapp [] 37]);
     («Pas»,24,5,[],[Tapp [] 37; Tapp [] 8]); («Ptannot»,24,6,[],[Tapp [] 37; Tapp [] 36])});
   (38,{(«Andalso»,25,0,[],[]); («Orelse»,25,1,[],[])});
   (39,{(«Lsl»,26,0,[],[]); («Lsr»,26,1,[],[]); («Asr»,26,2,[],[]); («Ror»,26,3,[],[])});
   (40,{(«W8»,27,0,[],[]); («W64»,27,1,[],[])});
   (41,
    {(«Boolt»,28,0,[],[]); («Intt»,28,1,[],[]); («Chart»,28,2,[],[]); («Strt»,28,3,[],[]);
     («Wordt»,28,4,[],[Tapp [] 40]); («Float64t»,28,5,[],[])});
   (42,{(«Towardszero»,29,0,[],[]); («Rounddown»,29,1,[],[])});
   (43,
    {(«Add»,30,0,[],[]); («Sub»,30,1,[],[]); («Mul»,30,2,[],[]); («Div_1»,30,3,[],[Tapp [] 42]);
     («Mod»,30,4,[],[Tapp [] 42]); («Neg»,30,5,[],[]); («And»,30,6,[],[]); («Xor»,30,7,[],[]); («Or»,30,8,[],[]);
     («Not»,30,9,[],[]); («Absolute»,30,10,[],[]); («Sqrt»,30,11,[],[]); («Fma»,30,12,[],[]);
     («Shift»,30,13,[],[Tapp [] 39])});
   (44,{(«Lt»,31,0,[],[]); («Gt»,31,1,[],[]); («Leq»,31,2,[],[]); («Geq»,31,3,[],[])});
   (45,{(«Equal_1»,32,0,[],[]); («Compare»,32,1,[],[Tapp [] 44]); («Altcompare»,32,2,[],[Tapp [] 44])});
   (46,{(«Evaluated»,33,0,[],[]); («Notevaluated»,33,1,[],[])});
   (47,{(«Allocthunk»,34,0,[],[Tapp [] 46]); («Updatethunk»,34,1,[],[Tapp [] 46]); («Forcethunk»,34,2,[],[])});
   (48,
    {(«Arith»,35,0,[],[Tapp [] 43; Tapp [] 41]); («Unsafeindexarith»,35,1,[],[Tapp [] 43]);
     («Unsafeindextest»,35,2,[],[Tapp [] 45]); («Fromto»,35,3,[],[Tapp [] 41; Tapp [] 41]); («Equality»,35,4,[],[]);
     («Polycompare»,35,5,[],[]); («Ptreq»,35,6,[],[]); («Test»,35,7,[],[Tapp [] 45; Tapp [] 41]); («Opapp»,35,8,[],[]);
     («Opassign»,35,9,[],[]); («Opref»,35,10,[],[]); («Opderef»,35,11,[],[]); («Aw8alloc»,35,12,[],[]);
     («Aw8sub»,35,13,[],[]); («Aw8length»,35,14,[],[]); («Aw8scaneq»,35,15,[],[]); («Aw8scanneq»,35,16,[],[]);
     («Aw8update»,35,17,[],[]); («Aw8subbit»,35,18,[],[]); («Aw8updatebit»,35,19,[],[]); («Copystrstr»,35,20,[],[]);
     («Copystraw8»,35,21,[],[]); («Copyaw8str»,35,22,[],[]); («Copyaw8aw8»,35,23,[],[]); («Copyvecvec»,35,24,[],[]);
     («Copyvecarr»,35,25,[],[]); («Copyarrvec»,35,26,[],[]); («Copyarrarr»,35,27,[],[]);
     («Xoraw8str_unsafe»,35,28,[],[]); («Implode»,35,29,[],[]); («Explode»,35,30,[],[]); («Strsub»,35,31,[],[]);
     («Strlen»,35,32,[],[]); («Strscaneq»,35,33,[],[]); («Strscanneq»,35,34,[],[]); («Strcat»,35,35,[],[]);
     («Vfromlist»,35,36,[],[]); («Vsub»,35,37,[],[]); («Vlength»,35,38,[],[]); («Aalloc»,35,39,[],[]);
     («Aallocempty»,35,40,[],[]); («Aallocfixed»,35,41,[],[]); («Asub»,35,42,[],[]); («Alength»,35,43,[],[]);
     («Aupdate»,35,44,[],[]); («Strsub_unsafe»,35,45,[],[]); («Vsub_unsafe»,35,46,[],[]); («Asub_unsafe»,35,47,[],[]);
     («Aupdate_unsafe»,35,48,[],[]); («Aw8sub_unsafe»,35,49,[],[]); («Aw8update_unsafe»,35,50,[],[]);
     («Aw8subbit_unsafe»,35,51,[],[]); («Aw8updatebit_unsafe»,35,52,[],[]); («Thunkop»,35,53,[],[Tapp [] 47]);
     («Listappend»,35,54,[],[]); («Configgc»,35,55,[],[]); («Ffi»,35,56,[],[Tapp [] 8]); («Eval»,35,57,[],[]);
     («Env_id»,35,58,[],[])});
   (49,{(«Nolocs»,36,0,[],[]); («Locs»,36,1,[],[Tapp [Tapp [] 5; Tapp [] 5] 9; Tapp [Tapp [] 5; Tapp [] 5] 9])});
   (50,
    {(«Anya»,37,0,[],[]); («Prima»,37,1,[],[Tapp [] 41]); («Consa»,37,2,[],[Tapp [Tapp [] 8; Tapp [] 8] 35]);
     («Tuplea»,37,3,[],[Tapp [Tapp [] 50] 6]); («Lista»,37,4,[],[Tapp [] 50])});
   (51,
    {(«Raise»,38,0,[],[Tapp [] 51]); («Handle»,38,1,[],[Tapp [] 51; Tapp [Tapp [Tapp [] 37; Tapp [] 51] 9] 6]);
     («Lit»,38,2,[],[Tapp [] 34]); («Con»,38,3,[],[Tapp [Tapp [Tapp [] 8; Tapp [] 8] 35] 15; Tapp [Tapp [] 51] 6]);
     («Ident»,38,4,[],[Tapp [Tapp [] 8; Tapp [] 8] 35]); («Fun»,38,5,[],[Tapp [] 8; Tapp [] 51]);
     («App»,38,6,[],[Tapp [] 48; Tapp [Tapp [] 51] 6]); («Log»,38,7,[],[Tapp [] 38; Tapp [] 51; Tapp [] 51]);
     («If»,38,8,[],[Tapp [] 51; Tapp [] 51; Tapp [] 51]);
     («Mat»,38,9,[],[Tapp [] 51; Tapp [Tapp [Tapp [] 37; Tapp [] 51] 9] 6]);
     («Let»,38,10,[],[Tapp [Tapp [] 8] 15; Tapp [] 51; Tapp [] 51]);
     («Letrec»,38,11,[],[Tapp [Tapp [Tapp [] 8; Tapp [Tapp [] 8; Tapp [] 51] 9] 9] 6; Tapp [] 51]);
     («Tannot»,38,12,[],[Tapp [] 51; Tapp [] 36]); («Lannot»,38,13,[],[Tapp [] 51; Tapp [] 49]);
     («Open»,38,14,[],[Tapp [Tapp [] 8] 6; Tapp [] 51]); («Assert»,38,15,[],[Tapp [] 51; Tapp [] 50])});
   (52,
    {(«Dlet»,39,0,[],[Tapp [] 49; Tapp [] 37; Tapp [] 51]);
     («Dletrec»,39,1,[],[Tapp [] 49; Tapp [Tapp [Tapp [] 8; Tapp [Tapp [] 8; Tapp [] 51] 9] 9] 6]);
     («Dtype»,39,2,[],
      [Tapp [] 49;
       Tapp [Tapp [Tapp [Tapp [] 8] 6; Tapp [Tapp [] 8; Tapp [Tapp [Tapp [] 8; Tapp [Tapp [] 36] 6] 9] 6] 9] 9] 6]);
     («Dtabbrev»,39,3,[],[Tapp [] 49; Tapp [Tapp [] 8] 6; Tapp [] 8; Tapp [] 36]);
     («Dexn»,39,4,[],[Tapp [] 49; Tapp [] 8; Tapp [Tapp [] 36] 6]); («Dmod»,39,5,[],[Tapp [] 8; Tapp [Tapp [] 52] 6]);
     («Dlocal»,39,6,[],[Tapp [Tapp [] 52] 6; Tapp [Tapp [] 52] 6]); («Denv»,39,7,[],[Tapp [] 8]);
     («Dopen»,39,8,[],[Tapp [] 49; Tapp [Tapp [] 8] 6])});
   (15,{(«None»,2,0,[«'a»],[]); («Some»,2,1,[«'a»],[Tvar «'a»])});
   (17,{(«Inl»,4,0,[«'a»; «'b»],[Tvar «'a»]); («Inr»,4,1,[«'a»; «'b»],[Tvar «'b»])});
   (1,{(«False»,0,0,[],[]); («True»,0,1,[],[])});
   (6,{(«[]»,1,0,[«'a»],[]); («::»,1,1,[«'a»],[Tvar «'a»; Tapp [Tvar «'a»] 6])})] -/
def repl_input_catalogue_entries : List (Nat × (mlstring × Nat × Nat × List mlstring × List t → Prop)) :=
  [(34,
      INSERT (implode (lit "Intlit"), 21, 0, [], [Tapp [] 5])
        (INSERT (implode (lit "Char"), 21, 1, [], [Tapp [] 2])
          (INSERT (implode (lit "Strlit"), 21, 2, [], [Tapp [] 8])
            (INSERT (implode (lit "Word8"), 21, 3, [], [Tapp [] 12])
              (INSERT (implode (lit "Word64"), 21, 4, [], [Tapp [] 11])
                (INSERT (implode (lit "Float64"), 21, 5, [], [Tapp [] 11]) EMPTY)))))),
    (35,
      INSERT (implode (lit "Short"), 22, 0, [implode (lit "'m"), implode (lit "'n")], [Tvar (implode (lit "'n"))])
        (INSERT
          (implode (lit "Long"), 22, 1, [implode (lit "'m"), implode (lit "'n")],
            [Tvar (implode (lit "'m")), Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35])
          EMPTY)),
    (36,
      INSERT (implode (lit "Atvar"), 23, 0, [], [Tapp [] 8])
        (INSERT (implode (lit "Atfun"), 23, 1, [], [Tapp [] 36, Tapp [] 36])
          (INSERT (implode (lit "Attup"), 23, 2, [], [Tapp [Tapp [] 36] 6])
            (INSERT (implode (lit "Atapp"), 23, 3, [], [Tapp [Tapp [] 36] 6, Tapp [Tapp [] 8, Tapp [] 8] 35]) EMPTY)))),
    (37,
      INSERT (implode (lit "Pany"), 24, 0, [], [])
        (INSERT (implode (lit "Pvar"), 24, 1, [], [Tapp [] 8])
          (INSERT (implode (lit "Plit"), 24, 2, [], [Tapp [] 34])
            (INSERT (implode (lit "Pcon"), 24, 3, [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 37] 6])
              (INSERT (implode (lit "Pref"), 24, 4, [], [Tapp [] 37])
                (INSERT (implode (lit "Pas"), 24, 5, [], [Tapp [] 37, Tapp [] 8])
                  (INSERT (implode (lit "Ptannot"), 24, 6, [], [Tapp [] 37, Tapp [] 36]) EMPTY))))))),
    (38, INSERT (implode (lit "Andalso"), 25, 0, [], []) (INSERT (implode (lit "Orelse"), 25, 1, [], []) EMPTY)),
    (39,
      INSERT (implode (lit "Lsl"), 26, 0, [], [])
        (INSERT (implode (lit "Lsr"), 26, 1, [], [])
          (INSERT (implode (lit "Asr"), 26, 2, [], []) (INSERT (implode (lit "Ror"), 26, 3, [], []) EMPTY)))),
    (40, INSERT (implode (lit "W8"), 27, 0, [], []) (INSERT (implode (lit "W64"), 27, 1, [], []) EMPTY)),
    (41,
      INSERT (implode (lit "Boolt"), 28, 0, [], [])
        (INSERT (implode (lit "Intt"), 28, 1, [], [])
          (INSERT (implode (lit "Chart"), 28, 2, [], [])
            (INSERT (implode (lit "Strt"), 28, 3, [], [])
              (INSERT (implode (lit "Wordt"), 28, 4, [], [Tapp [] 40])
                (INSERT (implode (lit "Float64t"), 28, 5, [], []) EMPTY)))))),
    (42, INSERT (implode (lit "Towardszero"), 29, 0, [], []) (INSERT (implode (lit "Rounddown"), 29, 1, [], []) EMPTY)),
    (43,
      INSERT (implode (lit "Add"), 30, 0, [], [])
        (INSERT (implode (lit "Sub"), 30, 1, [], [])
          (INSERT (implode (lit "Mul"), 30, 2, [], [])
            (INSERT (implode (lit "Div_1"), 30, 3, [], [Tapp [] 42])
              (INSERT (implode (lit "Mod"), 30, 4, [], [Tapp [] 42])
                (INSERT (implode (lit "Neg"), 30, 5, [], [])
                  (INSERT (implode (lit "And"), 30, 6, [], [])
                    (INSERT (implode (lit "Xor"), 30, 7, [], [])
                      (INSERT (implode (lit "Or"), 30, 8, [], [])
                        (INSERT (implode (lit "Not"), 30, 9, [], [])
                          (INSERT (implode (lit "Absolute"), 30, 10, [], [])
                            (INSERT (implode (lit "Sqrt"), 30, 11, [], [])
                              (INSERT (implode (lit "Fma"), 30, 12, [], [])
                                (INSERT (implode (lit "Shift"), 30, 13, [], [Tapp [] 39]) EMPTY)))))))))))))),
    (44,
      INSERT (implode (lit "Lt"), 31, 0, [], [])
        (INSERT (implode (lit "Gt"), 31, 1, [], [])
          (INSERT (implode (lit "Leq"), 31, 2, [], []) (INSERT (implode (lit "Geq"), 31, 3, [], []) EMPTY)))),
    (45,
      INSERT (implode (lit "Equal_1"), 32, 0, [], [])
        (INSERT (implode (lit "Compare"), 32, 1, [], [Tapp [] 44])
          (INSERT (implode (lit "Altcompare"), 32, 2, [], [Tapp [] 44]) EMPTY))),
    (46,
      INSERT (implode (lit "Evaluated"), 33, 0, [], []) (INSERT (implode (lit "Notevaluated"), 33, 1, [], []) EMPTY)),
    (47,
      INSERT (implode (lit "Allocthunk"), 34, 0, [], [Tapp [] 46])
        (INSERT (implode (lit "Updatethunk"), 34, 1, [], [Tapp [] 46])
          (INSERT (implode (lit "Forcethunk"), 34, 2, [], []) EMPTY))),
    (48,
      INSERT (implode (lit "Arith"), 35, 0, [], [Tapp [] 43, Tapp [] 41])
        (INSERT (implode (lit "Unsafeindexarith"), 35, 1, [], [Tapp [] 43])
          (INSERT (implode (lit "Unsafeindextest"), 35, 2, [], [Tapp [] 45])
            (INSERT (implode (lit "Fromto"), 35, 3, [], [Tapp [] 41, Tapp [] 41])
              (INSERT (implode (lit "Equality"), 35, 4, [], [])
                (INSERT (implode (lit "Polycompare"), 35, 5, [], [])
                  (INSERT (implode (lit "Ptreq"), 35, 6, [], [])
                    (INSERT (implode (lit "Test"), 35, 7, [], [Tapp [] 45, Tapp [] 41])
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
                                          (INSERT (implode (lit "Aw8subbit"), 35, 18, [], [])
                                            (INSERT (implode (lit "Aw8updatebit"), 35, 19, [], [])
                                              (INSERT (implode (lit "Copystrstr"), 35, 20, [], [])
                                                (INSERT (implode (lit "Copystraw8"), 35, 21, [], [])
                                                  (INSERT (implode (lit "Copyaw8str"), 35, 22, [], [])
                                                    (INSERT (implode (lit "Copyaw8aw8"), 35, 23, [], [])
                                                      (INSERT (implode (lit "Copyvecvec"), 35, 24, [], [])
                                                        (INSERT (implode (lit "Copyvecarr"), 35, 25, [], [])
                                                          (INSERT (implode (lit "Copyarrvec"), 35, 26, [], [])
                                                            (INSERT (implode (lit "Copyarrarr"), 35, 27, [], [])
                                                              (INSERT (implode (lit "Xoraw8str_unsafe"), 35, 28, [], [])
                                                                (INSERT (implode (lit "Implode"), 35, 29, [], [])
                                                                  (INSERT (implode (lit "Explode"), 35, 30, [], [])
                                                                    (INSERT (implode (lit "Strsub"), 35, 31, [], [])
                                                                      (INSERT (implode (lit "Strlen"), 35, 32, [], [])
                                                                        (INSERT
                                                                          (implode (lit "Strscaneq"), 35, 33, [], [])
                                                                          (INSERT
                                                                            (implode (lit "Strscanneq"), 35, 34, [], [])
                                                                            (INSERT
                                                                              (implode (lit "Strcat"), 35, 35, [], [])
                                                                              (INSERT
                                                                                (implode (lit "Vfromlist"), 35, 36, [],
                                                                                  [])
                                                                                (INSERT
                                                                                  (implode (lit "Vsub"), 35, 37, [], [])
                                                                                  (INSERT
                                                                                    (implode (lit "Vlength"), 35, 38,
                                                                                      [], [])
                                                                                    (INSERT
                                                                                      (implode (lit "Aalloc"), 35, 39,
                                                                                        [], [])
                                                                                      (INSERT
                                                                                        (implode (lit "Aallocempty"),
                                                                                          35, 40, [], [])
                                                                                        (INSERT
                                                                                          (implode (lit "Aallocfixed"),
                                                                                            35, 41, [], [])
                                                                                          (INSERT
                                                                                            (implode (lit "Asub"), 35,
                                                                                              42, [], [])
                                                                                            (INSERT
                                                                                              (implode (lit "Alength"),
                                                                                                35, 43, [], [])
                                                                                              (INSERT
                                                                                                (implode
                                                                                                    (lit "Aupdate"),
                                                                                                  35, 44, [], [])
                                                                                                (INSERT
                                                                                                  (implode
                                                                                                      (lit
                                                                                                        "Strsub_unsafe"),
                                                                                                    35, 45, [], [])
                                                                                                  (INSERT
                                                                                                    (implode
                                                                                                        (lit
                                                                                                          "Vsub_unsafe"),
                                                                                                      35, 46, [], [])
                                                                                                    (INSERT
                                                                                                      (implode
                                                                                                          (lit
                                                                                                            "Asub_unsafe"),
                                                                                                        35, 47, [], [])
                                                                                                      (INSERT
                                                                                                        (implode
                                                                                                            (lit
                                                                                                              "Aupdate_unsafe"),
                                                                                                          35, 48, [],
                                                                                                          [])
                                                                                                        (INSERT
                                                                                                          (implode
                                                                                                              (lit
                                                                                                                "Aw8sub_unsafe"),
                                                                                                            35, 49, [],
                                                                                                            [])
                                                                                                          (INSERT
                                                                                                            (implode
                                                                                                                (lit
                                                                                                                  "Aw8update_unsafe"),
                                                                                                              35, 50,
                                                                                                              [], [])
                                                                                                            (INSERT
                                                                                                              (implode
                                                                                                                  (lit
                                                                                                                    "Aw8subbit_unsafe"),
                                                                                                                35, 51,
                                                                                                                [], [])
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
                                                                                                                    [Tapp
                                                                                                                        []
                                                                                                                        47])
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
                                                                                                                          [Tapp
                                                                                                                              []
                                                                                                                              8])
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
                                                                                                                            EMPTY))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),
    (49,
      INSERT (implode (lit "Nolocs"), 36, 0, [], [])
        (INSERT (implode (lit "Locs"), 36, 1, [], [Tapp [Tapp [] 5, Tapp [] 5] 9, Tapp [Tapp [] 5, Tapp [] 5] 9])
          EMPTY)),
    (50,
      INSERT (implode (lit "Anya"), 37, 0, [], [])
        (INSERT (implode (lit "Prima"), 37, 1, [], [Tapp [] 41])
          (INSERT (implode (lit "Consa"), 37, 2, [], [Tapp [Tapp [] 8, Tapp [] 8] 35])
            (INSERT (implode (lit "Tuplea"), 37, 3, [], [Tapp [Tapp [] 50] 6])
              (INSERT (implode (lit "Lista"), 37, 4, [], [Tapp [] 50]) EMPTY))))),
    (51,
      INSERT (implode (lit "Raise"), 38, 0, [], [Tapp [] 51])
        (INSERT (implode (lit "Handle"), 38, 1, [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6])
          (INSERT (implode (lit "Lit"), 38, 2, [], [Tapp [] 34])
            (INSERT (implode (lit "Con"), 38, 3, [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 51] 6])
              (INSERT (implode (lit "Ident"), 38, 4, [], [Tapp [Tapp [] 8, Tapp [] 8] 35])
                (INSERT (implode (lit "Fun"), 38, 5, [], [Tapp [] 8, Tapp [] 51])
                  (INSERT (implode (lit "App"), 38, 6, [], [Tapp [] 48, Tapp [Tapp [] 51] 6])
                    (INSERT (implode (lit "Log"), 38, 7, [], [Tapp [] 38, Tapp [] 51, Tapp [] 51])
                      (INSERT (implode (lit "If"), 38, 8, [], [Tapp [] 51, Tapp [] 51, Tapp [] 51])
                        (INSERT (implode (lit "Mat"), 38, 9, [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6])
                          (INSERT (implode (lit "Let"), 38, 10, [], [Tapp [Tapp [] 8] 15, Tapp [] 51, Tapp [] 51])
                            (INSERT
                              (implode (lit "Letrec"), 38, 11, [],
                                [Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6, Tapp [] 51])
                              (INSERT (implode (lit "Tannot"), 38, 12, [], [Tapp [] 51, Tapp [] 36])
                                (INSERT (implode (lit "Lannot"), 38, 13, [], [Tapp [] 51, Tapp [] 49])
                                  (INSERT (implode (lit "Open"), 38, 14, [], [Tapp [Tapp [] 8] 6, Tapp [] 51])
                                    (INSERT (implode (lit "Assert"), 38, 15, [], [Tapp [] 51, Tapp [] 50])
                                      EMPTY)))))))))))))))),
    (52,
      INSERT (implode (lit "Dlet"), 39, 0, [], [Tapp [] 49, Tapp [] 37, Tapp [] 51])
        (INSERT
          (implode (lit "Dletrec"), 39, 1, [],
            [Tapp [] 49, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6])
          (INSERT
            (implode (lit "Dtype"), 39, 2, [],
              [Tapp [] 49,
                Tapp [Tapp [Tapp [Tapp [] 8] 6, Tapp [Tapp [] 8, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 36] 6] 9] 6] 9] 9]
                  6])
            (INSERT (implode (lit "Dtabbrev"), 39, 3, [], [Tapp [] 49, Tapp [Tapp [] 8] 6, Tapp [] 8, Tapp [] 36])
              (INSERT (implode (lit "Dexn"), 39, 4, [], [Tapp [] 49, Tapp [] 8, Tapp [Tapp [] 36] 6])
                (INSERT (implode (lit "Dmod"), 39, 5, [], [Tapp [] 8, Tapp [Tapp [] 52] 6])
                  (INSERT (implode (lit "Dlocal"), 39, 6, [], [Tapp [Tapp [] 52] 6, Tapp [Tapp [] 52] 6])
                    (INSERT (implode (lit "Denv"), 39, 7, [], [Tapp [] 8])
                      (INSERT (implode (lit "Dopen"), 39, 8, [], [Tapp [] 49, Tapp [Tapp [] 8] 6]) EMPTY))))))))),
    (15,
      INSERT (implode (lit "None"), 2, 0, [implode (lit "'a")], [])
        (INSERT (implode (lit "Some"), 2, 1, [implode (lit "'a")], [Tvar (implode (lit "'a"))]) EMPTY)),
    (17,
      INSERT (implode (lit "Inl"), 4, 0, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))])
        (INSERT (implode (lit "Inr"), 4, 1, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))])
          EMPTY)),
    (1, INSERT (implode (lit "False"), 0, 0, [], []) (INSERT (implode (lit "True"), 0, 1, [], []) EMPTY)),
    (6,
      INSERT (implode (lit "[]"), 1, 0, [implode (lit "'a")], [])
        (INSERT
          (implode (lit "::"), 1, 1, [implode (lit "'a")],
            [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6])
          EMPTY))]

/- HOL4: repl_input_catalogue = FEMPTY |++ repl_input_catalogue_entries -/
def repl_input_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) :=
  FUPDATE_LIST FEMPTY repl_input_catalogue_entries

/- HOL4: repl_input_slot_entries = [(10,Tbool); (11,repl_input_type); (12,Tstring); (9,Texn)] -/
def repl_input_slot_entries : List (Nat × t) := [(10, Tbool), (11, repl_input_type), (12, Tstring), (9, Texn)]

/- HOL4: repl_input_slots = FEMPTY |++ repl_input_slot_entries -/
def repl_input_slots : fmap Nat t := FUPDATE_LIST FEMPTY repl_input_slot_entries

/- HOL4: repl_input_prelude_prog =
  [Dtype NoLocs [([«'a»],«option»,[(«None»,[]); («Some»,[Atvar «'a»])])];
   Dtype NoLocs [([],«ordering»,[(«Less»,[]); («Equal»,[]); («Greater»,[])])];
   Dtype NoLocs [([«'a»; «'b»],«sum»,[(«Inl»,[Atvar «'a»]); («Inr»,[Atvar «'b»])])]] -/
def repl_input_prelude_prog : List dec :=
  [Dtype NoLocs
      [([implode (lit "'a")], implode (lit "option"),
          [(implode (lit "None"), []), (implode (lit "Some"), [Atvar (implode (lit "'a"))])])],
    Dtype NoLocs
      [([], implode (lit "ordering"),
          [(implode (lit "Less"), []), (implode (lit "Equal"), []), (implode (lit "Greater"), [])])],
    Dtype NoLocs
      [([implode (lit "'a"), implode (lit "'b")], implode (lit "sum"),
          [(implode (lit "Inl"), [Atvar (implode (lit "'a"))]), (implode (lit "Inr"), [Atvar (implode (lit "'b"))])])]]

/- HOL4: <pretty text omitted: 1228271 term nodes> -/
/-- The list of the declarations that the prover and the compiler already have (`Aux.M22Programs`), so equal parts exist once. -/
def repl_input_basis_candle_prog : List dec := [Aux.M22Programs.dec_3, Aux.M22Programs.dec_5, Aux.M22Programs.dec_7, Aux.M22Programs.dec_8, Aux.M22Programs.dec_9, Aux.M22Programs.dec_10, Aux.M22Programs.dec_11, Aux.M22Programs.dec_12, Aux.M22Programs.dec_13, Aux.M22Programs.dec_14, Aux.M22Programs.dec_15, Aux.M22Programs.dec_16, Aux.M22Programs.dec_17, Aux.M22Programs.dec_18, Aux.M22Programs.dec_20, Aux.M22Programs.dec_21, Aux.M22Programs.dec_22, Aux.M22Programs.dec_23, Aux.M22Programs.dec_26, Aux.M22Programs.dec_27, Aux.M22Programs.dec_28, Aux.M22Programs.dec_29, Aux.M22Programs.dec_32, Aux.M22Programs.dec_33, Aux.M22Programs.dec_44, Aux.M22Programs.dec_61, Aux.M22Programs.dec_161, Aux.M22Programs.dec_169, Aux.M22Programs.dec_215, Aux.M22Programs.dec_282, Aux.M22Programs.dec_283, Aux.M22Programs.dec_284, Aux.M22Programs.dec_285, Aux.M22Programs.dec_286, Aux.M22Programs.dec_287, Aux.M22Programs.dec_288, Aux.M22Programs.dec_289, Aux.M22Programs.dec_290, Aux.M22Programs.dec_291, Aux.M22Programs.dec_292, Aux.M22Programs.dec_75, Aux.M22Programs.dec_293, Aux.M22Programs.dec_294, Aux.M22Programs.dec_295, Aux.M22Programs.dec_296, Aux.M22Programs.dec_297, Aux.M22Programs.dec_298, Aux.M22Programs.dec_299, Aux.M22Programs.dec_306, Aux.M22Programs.dec_312, Aux.M22Programs.dec_313, Aux.M22Programs.dec_343, Aux.M22Programs.dec_372, Aux.M22Programs.dec_373, Aux.M22Programs.dec_374, Aux.M22Programs.dec_375, Aux.M22Programs.dec_376, Aux.M22Programs.dec_377, Aux.M22Programs.dec_378, Aux.M22Programs.dec_379, Aux.M22Programs.dec_380, Aux.M22Programs.dec_381, Aux.M22Programs.dec_382, Aux.M22Programs.dec_383, Aux.M22Programs.dec_384, Aux.M22Programs.dec_385, Aux.M22Programs.dec_387, Aux.M22Programs.dec_389, Aux.M22Programs.dec_391, Aux.M22Programs.dec_392, Aux.M22Programs.dec_393, Aux.M22Programs.dec_394, Aux.M22Programs.dec_421, Aux.M22Programs.dec_449, Aux.M22Programs.dec_471, Aux.M22Programs.dec_472, Aux.M22Programs.dec_493, Aux.M22Programs.dec_494, Aux.M22Programs.dec_513, Aux.M22Programs.dec_582, Aux.M22Programs.dec_583, Aux.M22Programs.dec_584, Aux.M22Programs.dec_715, Aux.M22Programs.dec_739, Aux.M22Programs.dec_761, Aux.M22Programs.dec_773, Aux.M22Programs.dec_848, Aux.M22Programs.dec_853, Aux.M22Programs.dec_978, Aux.M22Programs.dec_1025, Aux.M22Programs.dec_1091]

/- HOL4: <pretty text omitted: 214817 term nodes> -/
def repl_input_final_types : inf_env × Nat :=
  ({
      inf_v :=
        «namespace».Bind
          [(implode (lit "pp_update"), 0, Infer_Tapp [Infer_Tapp [] 57, Infer_Tapp [] 19] 4),
            (implode (lit "pp_thm"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 19] 4),
            (implode (lit "pp_term"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 19] 4),
            (implode (lit "pp_hol_type"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 19] 4),
            (implode (lit "pp_type"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 19] 4),
            (implode (lit "print_pp"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 9] 4),
            (implode (lit "print_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
            (implode (lit "print_app_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 18, Infer_Tapp [] 9] 4),
            (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
            (implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_sum"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 17, Infer_Tapp [] 19] 4]
                    4]
                4),
            (implode (lit "pp_ordering"), 0, Infer_Tapp [Infer_Tapp [] 16, Infer_Tapp [] 19] 4),
            (implode (lit "pp_option"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_word64"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 19] 4),
            (implode (lit "pp_word8"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 19] 4),
            (implode (lit "pp_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 19] 4),
            (implode (lit "pp_fun"), 0, Infer_Tapp [] 19),
            (implode (lit "pp_word8array"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_array"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_ref"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
            (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
            (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
            (implode (lit "pp_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_vector"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_unit"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_exn"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "!"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tvar_db 0] 4),
            (implode (lit ":="), 1,
              Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4),
            (implode (lit "compare"), 1,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4] 4),
            (implode (lit "^"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
            (implode (lit "<>"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4),
            (implode (lit "="), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "@"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0] 6,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                4),
            (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit ">="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit ">"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "mod"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "div"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "*"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "-"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "+"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "repeat"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4),
            (implode (lit "append"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
            (implode (lit "least"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4, Infer_Tapp [] 5] 4),
            (implode (lit "owhile"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                      Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                    4]
                4),
            (implode (lit "while"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4]
                    4]
                4),
            (implode (lit "pre"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit "abs_diff"), 0,
              Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "funpow"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                  Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4]
                4),
            (implode (lit "odd"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "even"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "max"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "min"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0,
              Infer_Tapp
                [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4] 4),
            (implode (lit "update"), 2,
              Infer_Tapp
                [Infer_Tvar_db 0,
                  Infer_Tapp
                    [Infer_Tvar_db 1,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                          Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4]
                        4]
                    4]
                4),
            (implode (lit "const"), 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4),
            (implode (lit "flip"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "id"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4),
            (implode (lit "o"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 4]
                    4]
                4),
            (implode (lit "uncurry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4]
                4),
            (implode (lit "curry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "snd"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 1] 4),
            (implode (lit "fst"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 0] 4)]
          [(implode (lit "Repl"),
              «namespace».Bind
                [(implode (lit "readNextString"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4] 7),
                  (implode (lit "charsFrom"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                  (implode (lit "errorMessage"), 0, Infer_Tapp [Infer_Tapp [] 8] 7),
                  (implode (lit "nextInput"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 52] 6] 17] 7),
                  (implode (lit "isEOF"), 0, Infer_Tapp [Infer_Tapp [] 1] 7),
                  (implode (lit "exn"), 0, Infer_Tapp [Infer_Tapp [] 3] 7)]
                []),
            (implode (lit "Interrupt"),
              «namespace».Bind
                [(implode (lit "poll"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "check"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "freq"), 0, Infer_Tapp [Infer_Tapp [] 5] 7)]
                []),
            (implode (lit "Kernel"),
              «namespace».Bind
                [(implode (lit "compute"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 56] 6, Infer_Tapp [Infer_Tapp [] 56] 6] 9,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4]
                      4),
                  (implode (lit "compute_add"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 56] 6, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4] 4),
                  (implode (lit "print_thm"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 9] 4),
                  (implode (lit "constants"), 0,
                    Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9] 6] 4),
                  (implode (lit "types"), 0,
                    Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 9] 6] 4),
                  (implode (lit "axioms"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 56] 6] 4),
                  (implode (lit "new_basic_type_definition"), 0,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 56] 9] 9]
                          9,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 9]
                      4),
                  (implode (lit "INST"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4]
                      4),
                  (implode (lit "INST_TYPE"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4]
                      4),
                  (implode (lit "new_basic_definition"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                  (implode (lit "new_specification"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4),
                  (implode (lit "DEDUCT_ANTISYM_RULE"), 0,
                    Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                  (implode (lit "BETA"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                  (implode (lit "ABS"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                  (implode (lit "MK_COMB"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 9, Infer_Tapp [] 56] 4),
                  (implode (lit "TRANS"), 0,
                    Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                  (implode (lit "REFL"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                  (implode (lit "inst"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4]
                      4),
                  (implode (lit "vsubst"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4]
                      4),
                  (implode (lit "new_axiom"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                  (implode (lit "ASSUME"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 56] 4),
                  (implode (lit "EQ_MP"), 0,
                    Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 56] 4] 4),
                  (implode (lit "new_type"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "new_constant"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "mk_const"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6] 9,
                        Infer_Tapp [] 55]
                      4),
                  (implode (lit "mk_comb"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9, Infer_Tapp [] 55] 4),
                  (implode (lit "get_const_type"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 4),
                  (implode (lit "call_type_of"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 54] 4),
                  (implode (lit "mk_type"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 54] 6] 9, Infer_Tapp [] 54] 4),
                  (implode (lit "get_type_arity"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                  (implode (lit "mk_abs"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9, Infer_Tapp [] 55] 4),
                  (implode (lit "dest_eq"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 4),
                  (implode (lit "rand"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4),
                  (implode (lit "rator"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4),
                  (implode (lit "dest_abs"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 4),
                  (implode (lit "dest_comb"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 9] 4),
                  (implode (lit "dest_const"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9] 4),
                  (implode (lit "dest_var"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9] 4),
                  (implode (lit "dest_vartype"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 8] 4),
                  (implode (lit "dest_type"), 0,
                    Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 54] 6] 9] 4),
                  (implode (lit "concl"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [] 55] 4),
                  (implode (lit "hyp"), 0, Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [] 55] 6] 4),
                  (implode (lit "dest_thm"), 0,
                    Infer_Tapp [Infer_Tapp [] 56, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [] 55] 9] 4),
                  (implode (lit "call_variant"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 55] 4] 4),
                  (implode (lit "call_type_vars_in_term"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "call_tyvars"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "freesl"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [Infer_Tapp [] 55] 6] 4),
                  (implode (lit "call_frees"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55] 6] 4),
                  (implode (lit "call_freesin"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 55] 6, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "call_vfree_in"), 0,
                    Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "mk_var"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 9, Infer_Tapp [] 55] 4),
                  (implode (lit "is_comb"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                  (implode (lit "is_abs"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                  (implode (lit "is_const"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                  (implode (lit "is_var"), 0, Infer_Tapp [Infer_Tapp [] 55, Infer_Tapp [] 1] 4),
                  (implode (lit "type_subst"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 54] 4]
                      4),
                  (implode (lit "is_vartype"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 1] 4),
                  (implode (lit "is_type"), 0, Infer_Tapp [Infer_Tapp [] 54, Infer_Tapp [] 1] 4),
                  (implode (lit "mk_vartype"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 54] 4)]
                []),
            (implode (lit "AstSexp"),
              «namespace».Bind
                [(implode (lit "to_dec_list"), 0,
                    Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6] 15] 4),
                  (implode (lit "to_dec"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 52] 15] 4),
                  (implode (lit "to_decs"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6] 15] 4),
                  (implode (lit "to_type_def"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 29,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8] 6,
                                    Infer_Tapp
                                      [Infer_Tapp [] 8,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                      9]
                                  9]
                              6]
                          15]
                      4),
                  (implode (lit "to_tdef"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 29,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8] 6,
                                Infer_Tapp
                                  [Infer_Tapp [] 8,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                  9]
                              9]
                          15]
                      4),
                  (implode (lit "to_ctor"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 29,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 15]
                      4),
                  (implode (lit "to_exp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 51] 15] 4),
                  (implode (lit "to_exps"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 51] 6] 15] 4),
                  (implode (lit "to_pes"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 29] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 51] 9] 6] 15]
                      4),
                  (implode (lit "to_funs"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 29] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 51] 9] 9]
                              6]
                          15]
                      4),
                  (implode (lit "opt_mmap"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6] 15] 4]
                      4),
                  (implode (lit "to_shape"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 50] 15] 4),
                  (implode (lit "to_shapes"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 50] 6] 15] 4),
                  (implode (lit "to_locs"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 49] 15] 4),
                  (implode (lit "to_lop"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 38] 15] 4),
                  (implode (lit "to_pat"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 37] 15] 4),
                  (implode (lit "to_pats"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37] 6] 15] 4),
                  (implode (lit "to_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 36] 15] 4),
                  (implode (lit "to_ast_ts"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 36] 6] 15] 4),
                  (implode (lit "to_op"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 48] 15] 4),
                  (implode (lit "to_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 41] 15] 4),
                  (implode (lit "to_test"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 45] 15] 4),
                  (implode (lit "to_opb"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 44] 15] 4),
                  (implode (lit "to_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 47] 15] 4),
                  (implode (lit "to_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 46] 15] 4),
                  (implode (lit "to_word_size"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 40] 15] 4),
                  (implode (lit "to_arith"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 43] 15] 4),
                  (implode (lit "to_div_round"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 42] 15] 4),
                  (implode (lit "to_shift"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 39] 15] 4),
                  (implode (lit "to_lit"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 34] 15] 4),
                  (implode (lit "to_id"), 0,
                    Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 35] 15] 4),
                  (implode (lit "to_option"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                        Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15] 4]
                      4),
                  (implode (lit "dest_tagged"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 29,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 6] 9] 15]
                      4),
                  (implode (lit "to_int_pair"), 0,
                    Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 9] 15] 4),
                  (implode (lit "dest_expr"), 0,
                    Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 29] 6] 15] 4),
                  (implode (lit "dest_atom"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "from_dec_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6, Infer_Tapp [] 29] 4),
                  (implode (lit "from_dec"), 0, Infer_Tapp [Infer_Tapp [] 52, Infer_Tapp [] 29] 4),
                  (implode (lit "from_decs"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 52] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                  (implode (lit "from_type_def"), 0,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8] 6,
                                Infer_Tapp
                                  [Infer_Tapp [] 8,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                  9]
                              9]
                          6,
                        Infer_Tapp [] 29]
                      4),
                  (implode (lit "from_tdef"), 0,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8] 6,
                            Infer_Tapp
                              [Infer_Tapp [] 8,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                              9]
                          9,
                        Infer_Tapp [] 29]
                      4),
                  (implode (lit "from_ctor"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9, Infer_Tapp [] 29] 4),
                  (implode (lit "from_exp"), 0, Infer_Tapp [Infer_Tapp [] 51, Infer_Tapp [] 29] 4),
                  (implode (lit "from_exps"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 51] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                  (implode (lit "from_pes"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 51] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 29] 6]
                      4),
                  (implode (lit "from_funs"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 51] 9] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 29] 6]
                      4),
                  (implode (lit "from_shape"), 0, Infer_Tapp [Infer_Tapp [] 50, Infer_Tapp [] 29] 4),
                  (implode (lit "from_shapes"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 50] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                  (implode (lit "from_locs"), 0, Infer_Tapp [Infer_Tapp [] 49, Infer_Tapp [] 29] 4),
                  (implode (lit "from_lop"), 0, Infer_Tapp [Infer_Tapp [] 38, Infer_Tapp [] 29] 4),
                  (implode (lit "from_pat"), 0, Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 29] 4),
                  (implode (lit "from_pats"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 37] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                  (implode (lit "from_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 36, Infer_Tapp [] 29] 4),
                  (implode (lit "from_ast_ts"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 36] 6, Infer_Tapp [Infer_Tapp [] 29] 6] 4),
                  (implode (lit "from_op"), 0, Infer_Tapp [Infer_Tapp [] 48, Infer_Tapp [] 29] 4),
                  (implode (lit "from_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 41, Infer_Tapp [] 29] 4),
                  (implode (lit "from_test"), 0, Infer_Tapp [Infer_Tapp [] 45, Infer_Tapp [] 29] 4),
                  (implode (lit "from_opb"), 0, Infer_Tapp [Infer_Tapp [] 44, Infer_Tapp [] 29] 4),
                  (implode (lit "from_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 47, Infer_Tapp [] 29] 4),
                  (implode (lit "from_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 46, Infer_Tapp [] 29] 4),
                  (implode (lit "from_word_size"), 0, Infer_Tapp [Infer_Tapp [] 40, Infer_Tapp [] 29] 4),
                  (implode (lit "from_arith"), 0, Infer_Tapp [Infer_Tapp [] 43, Infer_Tapp [] 29] 4),
                  (implode (lit "from_div_round"), 0, Infer_Tapp [Infer_Tapp [] 42, Infer_Tapp [] 29] 4),
                  (implode (lit "from_shift"), 0, Infer_Tapp [Infer_Tapp [] 39, Infer_Tapp [] 29] 4),
                  (implode (lit "from_lit"), 0, Infer_Tapp [Infer_Tapp [] 34, Infer_Tapp [] 29] 4),
                  (implode (lit "from_id"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 35, Infer_Tapp [] 29] 4),
                  (implode (lit "from_int_pair"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 9, Infer_Tapp [] 29] 4),
                  (implode (lit "from_option"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 29] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 29] 4]
                      4)]
                []),
            (implode (lit "Ast"),
              «namespace».Bind
                [(implode (lit "pp_dec"), 0, Infer_Tapp [Infer_Tapp [] 52, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_exp"), 0, Infer_Tapp [Infer_Tapp [] 51, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_shape_assert"), 0, Infer_Tapp [Infer_Tapp [] 50, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_locs"), 0, Infer_Tapp [Infer_Tapp [] 49, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_op"), 0, Infer_Tapp [Infer_Tapp [] 48, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 47, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 46, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_test"), 0, Infer_Tapp [Infer_Tapp [] 45, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_opb"), 0, Infer_Tapp [Infer_Tapp [] 44, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_arith"), 0, Infer_Tapp [Infer_Tapp [] 43, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_div_round"), 0, Infer_Tapp [Infer_Tapp [] 42, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 41, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_word_size"), 0, Infer_Tapp [Infer_Tapp [] 40, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_shift"), 0, Infer_Tapp [Infer_Tapp [] 39, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_lop"), 0, Infer_Tapp [Infer_Tapp [] 38, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_pat"), 0, Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 36, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_id"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 35, Infer_Tapp [] 19] 4]
                          4]
                      4),
                  (implode (lit "pp_lit"), 0, Infer_Tapp [Infer_Tapp [] 34, Infer_Tapp [] 19] 4)]
                []),
            (implode (lit "SocketIO"),
              «namespace».Bind
                [(implode (lit "poll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 5] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6] 15] 4]
                      4),
                  (implode (lit "pollNval"), 0, Infer_Tapp [] 5), (implode (lit "pollHup"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollErr"), 0, Infer_Tapp [] 5), (implode (lit "pollOut"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollIn"), 0, Infer_Tapp [] 5),
                  (implode (lit "setSendBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "setRecvBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSendTo"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 33,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "rawSend"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "rawRecv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "rawBind"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "ifMtu"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "ifIndex"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSocket"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 33] 4),
                  (implode (lit "rawSocketSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4),
                  (implode (lit "close"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 9] 4),
                  (implode (lit "send"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "recv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "accept"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 33] 4),
                  (implode (lit "listen"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 33] 4),
                  (implode (lit "listenSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4] 4)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "toPrettyString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "str_tree_to_strings"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputSexp"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 29] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 15] 4),
                  (implode (lit "parse"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 9,
                            Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 2] 6] 9]
                          17]
                      4),
                  (implode (lit "pp_str_tree"), 0, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_sexp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 19] 4)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "foldTokens"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                Infer_Tapp
                                  [Infer_Tapp
                                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4]
                                      4,
                                    Infer_Tapp
                                      [Infer_Tvar_db 1,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "foldLines"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                              4]
                          4]
                      4),
                  (implode (lit "foldChars"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFrom"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8] 15,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFile"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllFrom"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputAll"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 8] 4),
                  (implode (lit "inputLinesStdIn"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "inputLinesFile"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6] 15] 4]
                      4),
                  (implode (lit "inputLines"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputLineTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputLine"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputLineWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "input1"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "peekChar"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "input"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 28,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "closeIn"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 9] 4),
                  (implode (lit "openIn"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 28] 4),
                  (implode (lit "openInSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4] 4),
                  (implode (lit "openStdIn"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 28] 4),
                  (implode (lit "openStdInSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4),
                  (implode (lit "outputFile"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "closeOut"), 0, Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [] 9] 4),
                  (implode (lit "openOut"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 27] 4),
                  (implode (lit "print_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 9] 4),
                  (implode (lit "print_err"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "output"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "output1"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "stdErr"), 0, Infer_Tapp [] 27), (implode (lit "stdOut"), 0, Infer_Tapp [] 27)]
                []),
            (implode (lit "Marshalling"),
              «namespace».Bind
                [(implode (lit "w22n"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "n2w2"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4)]
                []),
            (implode (lit "Double"),
              «namespace».Bind
                [(implode (lit "pp_double"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 19] 4),
                  (implode (lit "poszero64"), 0, Infer_Tapp [] 14), (implode (lit "posmin64"), 0, Infer_Tapp [] 14),
                  (implode (lit "neginf64"), 0, Infer_Tapp [] 14), (implode (lit "posinf64"), 0, Infer_Tapp [] 14),
                  (implode (lit "ffloat_ulp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "twicemaxulp"), 0, Infer_Tapp [] 14), (implode (lit "maxulp"), 0, Infer_Tapp [] 14),
                  (implode (lit "flt_max"), 0, Infer_Tapp [] 14),
                  (implode (lit "float_is_zero"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "float_is_finite"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "fnext_lo"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "fnext_hi"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "construct"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 11,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "sign"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "exponent"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "significand"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "sqrt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "fma"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 14,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "ln"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "pow"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 14] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 8] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 14] 15] 4),
                  (implode (lit "toWord"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "fromWord"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4)]
                []),
            (implode (lit "CommandLine"),
              «namespace».Bind
                [(implode (lit "arguments"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "name"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 8] 4),
                  (implode (lit "cline"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4)]
                []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "clear"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 9] 4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25]
                              4]
                          4]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 5] 4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4]
                      4)]
                []),
            (implode (lit "Set"),
              «namespace».Bind
                [(implode (lit "insert"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "empty"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0] 24]
                      4),
                  (implode (lit "fold"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "size"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "map"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "translate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 1] 24] 4]
                          4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "compare"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 16] 4]
                      4),
                  (implode (lit "isSubset"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "union"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "delete"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "singleton"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4)]
                []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "compare"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "filter"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                          4]
                      4),
                  (implode (lit "filterWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "exists"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmap"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmapBy"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4]
                      4),
                  (implode (lit "fromList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "mapWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23]
                          4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "foldrWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 2] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tvar_db 2,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tvar_db 2] 4]
                          4]
                      4),
                  (implode (lit "unionWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4]
                      4),
                  (implode (lit "unionWith"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                              4]
                          4]
                      4),
                  (implode (lit "union"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "singleton"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                      4),
                  (implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "member"), 2,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "diff"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4)]
                []),
            (implode (lit "Array"),
              «namespace».Bind
                [(implode (lit "updateResize"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                              4]
                          4]
                      4),
                  (implode (lit "lookup"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 0, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "modifyi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "modify"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "appi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "copyVec"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "copy"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                      4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "copyVecSlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copySlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 5] 4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "arrayEmpty"), 1, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "array"), 1,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4] 4)]
                []),
            (implode (lit "Word8Array"),
              «namespace».Bind
                [(implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 9] 15]
                          4]
                      4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "copyVec"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copy"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "updateBit"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "update"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 0, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4),
                  (implode (lit "subBit"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "array"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 13] 4] 4)]
                []),
            (implode (lit "Word8"),
              «namespace».Bind
                [(implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "fromChar"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 12] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4)]
                []),
            (implode (lit "Word64"),
              «namespace».Bind
                [(implode (lit "concatAll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 12,
                        Infer_Tapp
                          [Infer_Tapp [] 12,
                            Infer_Tapp
                              [Infer_Tapp [] 12,
                                Infer_Tapp
                                  [Infer_Tapp [] 12,
                                    Infer_Tapp
                                      [Infer_Tapp [] 12,
                                        Infer_Tapp
                                          [Infer_Tapp [] 12,
                                            Infer_Tapp
                                              [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 11] 4] 4]
                                          4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 11] 4)]
                []),
            (implode (lit "Char"),
              «namespace».Bind
                [(implode (lit "contains"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "some"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "fromByte"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 2] 4),
                  (implode (lit "isAlphaNum"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isAlpha"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isDigit"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isUpper"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isLower"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isSpace"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "chr"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4),
                  (implode (lit "ord"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 5] 4)]
                []),
            (implode (lit "Rat"),
              «namespace».Bind
                [(implode (lit "is_int"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4),
                  (implode (lit "ceiling"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "denominator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "numerator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "pp_rat"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 19] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 8] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "inv"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "max"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "min"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 16] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 21] 4)]
                []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "pp_default_type"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_pp_data"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_app_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "unprintable"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "failure_message"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "val_hidden_type"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "app_block"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "spaced_block"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "tuple"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "token"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "no_parens"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "toAppList"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [Infer_Tapp [] 8] 18] 4)]
                []),
            (implode (lit "Int"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "gcd"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "fromNatString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4),
                  (implode (lit "int_to_string"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "rem"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "quot"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "mod"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "div"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4)]
                []),
            (implode (lit "Pair"),
              «namespace».Bind
                [(implode (lit "compare"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 3, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9, Infer_Tapp [] 16] 4]
                              4]
                          4]
                      4),
                  (implode (lit "toString"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 8] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 8] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 8] 4]
                          4]
                      4),
                  (implode (lit "map"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 3] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9]
                              4]
                          4]
                      4)]
                []),
            (implode (lit "Bool"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 1] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 8] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "String"),
              «namespace».Bind
                [(implode (lit "escape_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "escape_str"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4),
                  (implode (lit "char_escape_seq"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "collate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4]
                      4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "isPrefix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSuffix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4] 4]
                      4),
                  (implode (lit "fields"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "tokens"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "split"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 9] 4]
                      4),
                  (implode (lit "translate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 2] 4, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4]
                      4),
                  (implode (lit "str"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "concatWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "extract"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 15, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "^"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "strcat"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "concat"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "size"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                  (implode (lit "explode"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                  (implode (lit "implode"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 2] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                [(implode (lit "Fast"),
                    «namespace».Bind
                      [(implode (lit "compare"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                        (implode (lit ">="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit ">"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                      [])]),
            (implode (lit "Vector"),
              «namespace».Bind
                [(implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1] 10]
                          4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4, Infer_Tapp [Infer_Tvar_db 1] 10] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                      4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 5] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4)]
                []),
            (implode (lit "Alist"),
              «namespace».Bind
                [(implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6] 4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 9] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4)]
                []),
            (implode (lit "List"),
              «namespace».Bind
                [(implode (lit "sort"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "split"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "splitAtPki"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                          4]
                      4),
                  (implode (lit "front"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "isPrefix"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all_distinct"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4),
                  (implode (lit "pad_left"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "pad_right"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "unzip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9]
                      4),
                  (implode (lit "sum"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "zip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4]
                      4),
                  (implode (lit "genlist"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "snoc"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "partition"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "intersperse"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "cmp"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "dropUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "takeUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "drop"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "take"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "nth"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "getItem"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 6] 9] 15]
                      4),
                  (implode (lit "last"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "tl"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "hd"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "@"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "flatRev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "filterRev"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "mapRev"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "rev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "Option"),
              «namespace».Bind
                [(implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "map2"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [Infer_Tvar_db 2] 15] 4]
                          4]
                      4),
                  (implode (lit "isNone"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "composePartial"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "compose"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "join"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4),
                  (implode (lit "valOf"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tvar_db 0] 4),
                  (implode (lit "isSome"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "getOpt"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4)]
                []),
            (implode (lit "Runtime"),
              «namespace».Bind
                [(implode (lit "ptrEq"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "customFFI"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "assert"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "abort"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "exit"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
                  (implode (lit "debugMsg"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "fail"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "fullGC"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4)]
                [])],
      inf_c :=
        «namespace».Bind
          [(implode (lit "Interrupt"), [], [], 3), (implode (lit "Newaxiom"), [], [Tapp [] 55], 57),
            (implode (lit "Newconst"), [], [Tapp [] 8, Tapp [] 54], 57),
            (implode (lit "Newtype"), [], [Tapp [] 8, Tapp [] 5], 57),
            (implode (lit "Typedefn"), [], [Tapp [] 8, Tapp [] 55, Tapp [] 8, Tapp [] 8], 57),
            (implode (lit "Constspec"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 55] 9] 6, Tapp [] 55], 57),
            (implode (lit "Clash"), [], [Tapp [] 55], 3), (implode (lit "Failure"), [], [Tapp [] 8], 3),
            (implode (lit "Sequent"), [], [Tapp [Tapp [] 55] 6, Tapp [] 55], 56),
            (implode (lit "Abs"), [], [Tapp [] 55, Tapp [] 55], 55),
            (implode (lit "Comb"), [], [Tapp [] 55, Tapp [] 55], 55),
            (implode (lit "Const"), [], [Tapp [] 8, Tapp [] 54], 55),
            (implode (lit "Var"), [], [Tapp [] 8, Tapp [] 54], 55),
            (implode (lit "Tyapp"), [], [Tapp [] 8, Tapp [Tapp [] 54] 6], 54),
            (implode (lit "Tyvar"), [], [Tapp [] 8], 54),
            (implode (lit "Map"), [implode (lit "'a"), implode (lit "'b")],
              [Tapp [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a")), Tapp [] 16] 4] 4,
                Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 22],
              23),
            (implode (lit "Bin"), [implode (lit "'k"), implode (lit "'w")],
              [Tapp [] 5, Tvar (implode (lit "'k")), Tvar (implode (lit "'w")),
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22,
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22],
              22),
            (implode (lit "Tip"), [implode (lit "'k"), implode (lit "'w")], [], 22),
            (implode (lit "Fail"), [], [Tapp [] 8], 3), (implode (lit "Nil"), [implode (lit "'a")], [], 18),
            (implode (lit "Append"), [implode (lit "'a")],
              [Tapp [Tvar (implode (lit "'a"))] 18, Tapp [Tvar (implode (lit "'a"))] 18], 18),
            (implode (lit "List"), [implode (lit "'a")], [Tapp [Tvar (implode (lit "'a"))] 6], 18),
            (implode (lit "Inr"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))], 17),
            (implode (lit "Inl"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], 17),
            (implode (lit "Greater"), [], [], 16), (implode (lit "Equal"), [], [], 16),
            (implode (lit "Less"), [], [], 16),
            (implode (lit "Some"), [implode (lit "'a")], [Tvar (implode (lit "'a"))], 15),
            (implode (lit "None"), [implode (lit "'a")], [], 15),
            (implode (lit "::"), [implode (lit "'a")], [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6],
              6),
            (implode (lit "[]"), [implode (lit "'a")], [], 6), (implode (lit "True"), [], [], 1),
            (implode (lit "False"), [], [], 1), (implode (lit "Subscript"), [], [], 3),
            (implode (lit "Div"), [], [], 3), (implode (lit "Chr"), [], [], 3), (implode (lit "Bind"), [], [], 3)]
          [(implode (lit "Repl"), «namespace».Bind [] []), (implode (lit "Interrupt"), «namespace».Bind [] []),
            (implode (lit "Kernel"), «namespace».Bind [] []), (implode (lit "AstSexp"), «namespace».Bind [] []),
            (implode (lit "Ast"),
              «namespace».Bind
                [(implode (lit "Dopen"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6], 52),
                  (implode (lit "Denv"), [], [Tapp [] 8], 52),
                  (implode (lit "Dlocal"), [], [Tapp [Tapp [] 52] 6, Tapp [Tapp [] 52] 6], 52),
                  (implode (lit "Dmod"), [], [Tapp [] 8, Tapp [Tapp [] 52] 6], 52),
                  (implode (lit "Dexn"), [], [Tapp [] 49, Tapp [] 8, Tapp [Tapp [] 36] 6], 52),
                  (implode (lit "Dtabbrev"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6, Tapp [] 8, Tapp [] 36], 52),
                  (implode (lit "Dtype"), [],
                    [Tapp [] 49,
                      Tapp
                        [Tapp [Tapp [Tapp [] 8] 6, Tapp [Tapp [] 8, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 36] 6] 9] 6] 9]
                            9]
                        6],
                    52),
                  (implode (lit "Dletrec"), [],
                    [Tapp [] 49, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6], 52),
                  (implode (lit "Dlet"), [], [Tapp [] 49, Tapp [] 37, Tapp [] 51], 52),
                  (implode (lit "Assert"), [], [Tapp [] 51, Tapp [] 50], 51),
                  (implode (lit "Open"), [], [Tapp [Tapp [] 8] 6, Tapp [] 51], 51),
                  (implode (lit "Lannot"), [], [Tapp [] 51, Tapp [] 49], 51),
                  (implode (lit "Tannot"), [], [Tapp [] 51, Tapp [] 36], 51),
                  (implode (lit "Letrec"), [],
                    [Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6, Tapp [] 51], 51),
                  (implode (lit "Let"), [], [Tapp [Tapp [] 8] 15, Tapp [] 51, Tapp [] 51], 51),
                  (implode (lit "Mat"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
                  (implode (lit "If"), [], [Tapp [] 51, Tapp [] 51, Tapp [] 51], 51),
                  (implode (lit "Log"), [], [Tapp [] 38, Tapp [] 51, Tapp [] 51], 51),
                  (implode (lit "App"), [], [Tapp [] 48, Tapp [Tapp [] 51] 6], 51),
                  (implode (lit "Fun"), [], [Tapp [] 8, Tapp [] 51], 51),
                  (implode (lit "Ident"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 51),
                  (implode (lit "Con"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 51] 6], 51),
                  (implode (lit "Lit"), [], [Tapp [] 34], 51),
                  (implode (lit "Handle"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
                  (implode (lit "Raise"), [], [Tapp [] 51], 51), (implode (lit "Lista"), [], [Tapp [] 50], 50),
                  (implode (lit "Tuplea"), [], [Tapp [Tapp [] 50] 6], 50),
                  (implode (lit "Consa"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 50),
                  (implode (lit "Prima"), [], [Tapp [] 41], 50), (implode (lit "Anya"), [], [], 50),
                  (implode (lit "Locs"), [], [Tapp [Tapp [] 5, Tapp [] 5] 9, Tapp [Tapp [] 5, Tapp [] 5] 9], 49),
                  (implode (lit "Nolocs"), [], [], 49), (implode (lit "Env_id"), [], [], 48),
                  (implode (lit "Eval"), [], [], 48), (implode (lit "Ffi"), [], [Tapp [] 8], 48),
                  (implode (lit "Configgc"), [], [], 48), (implode (lit "Listappend"), [], [], 48),
                  (implode (lit "Thunkop"), [], [Tapp [] 47], 48), (implode (lit "Aw8updatebit_unsafe"), [], [], 48),
                  (implode (lit "Aw8subbit_unsafe"), [], [], 48), (implode (lit "Aw8update_unsafe"), [], [], 48),
                  (implode (lit "Aw8sub_unsafe"), [], [], 48), (implode (lit "Aupdate_unsafe"), [], [], 48),
                  (implode (lit "Asub_unsafe"), [], [], 48), (implode (lit "Vsub_unsafe"), [], [], 48),
                  (implode (lit "Strsub_unsafe"), [], [], 48), (implode (lit "Aupdate"), [], [], 48),
                  (implode (lit "Alength"), [], [], 48), (implode (lit "Asub"), [], [], 48),
                  (implode (lit "Aallocfixed"), [], [], 48), (implode (lit "Aallocempty"), [], [], 48),
                  (implode (lit "Aalloc"), [], [], 48), (implode (lit "Vlength"), [], [], 48),
                  (implode (lit "Vsub"), [], [], 48), (implode (lit "Vfromlist"), [], [], 48),
                  (implode (lit "Strcat"), [], [], 48), (implode (lit "Strscanneq"), [], [], 48),
                  (implode (lit "Strscaneq"), [], [], 48), (implode (lit "Strlen"), [], [], 48),
                  (implode (lit "Strsub"), [], [], 48), (implode (lit "Explode"), [], [], 48),
                  (implode (lit "Implode"), [], [], 48), (implode (lit "Xoraw8str_unsafe"), [], [], 48),
                  (implode (lit "Copyarrarr"), [], [], 48), (implode (lit "Copyarrvec"), [], [], 48),
                  (implode (lit "Copyvecarr"), [], [], 48), (implode (lit "Copyvecvec"), [], [], 48),
                  (implode (lit "Copyaw8aw8"), [], [], 48), (implode (lit "Copyaw8str"), [], [], 48),
                  (implode (lit "Copystraw8"), [], [], 48), (implode (lit "Copystrstr"), [], [], 48),
                  (implode (lit "Aw8updatebit"), [], [], 48), (implode (lit "Aw8subbit"), [], [], 48),
                  (implode (lit "Aw8update"), [], [], 48), (implode (lit "Aw8scanneq"), [], [], 48),
                  (implode (lit "Aw8scaneq"), [], [], 48), (implode (lit "Aw8length"), [], [], 48),
                  (implode (lit "Aw8sub"), [], [], 48), (implode (lit "Aw8alloc"), [], [], 48),
                  (implode (lit "Opderef"), [], [], 48), (implode (lit "Opref"), [], [], 48),
                  (implode (lit "Opassign"), [], [], 48), (implode (lit "Opapp"), [], [], 48),
                  (implode (lit "Test"), [], [Tapp [] 45, Tapp [] 41], 48), (implode (lit "Ptreq"), [], [], 48),
                  (implode (lit "Polycompare"), [], [], 48), (implode (lit "Equality"), [], [], 48),
                  (implode (lit "Fromto"), [], [Tapp [] 41, Tapp [] 41], 48),
                  (implode (lit "Unsafeindextest"), [], [Tapp [] 45], 48),
                  (implode (lit "Unsafeindexarith"), [], [Tapp [] 43], 48),
                  (implode (lit "Arith"), [], [Tapp [] 43, Tapp [] 41], 48), (implode (lit "Forcethunk"), [], [], 47),
                  (implode (lit "Updatethunk"), [], [Tapp [] 46], 47),
                  (implode (lit "Allocthunk"), [], [Tapp [] 46], 47), (implode (lit "Notevaluated"), [], [], 46),
                  (implode (lit "Evaluated"), [], [], 46), (implode (lit "Altcompare"), [], [Tapp [] 44], 45),
                  (implode (lit "Compare"), [], [Tapp [] 44], 45), (implode (lit "Equal_1"), [], [], 45),
                  (implode (lit "Geq"), [], [], 44), (implode (lit "Leq"), [], [], 44),
                  (implode (lit "Gt"), [], [], 44), (implode (lit "Lt"), [], [], 44),
                  (implode (lit "Shift"), [], [Tapp [] 39], 43), (implode (lit "Fma"), [], [], 43),
                  (implode (lit "Sqrt"), [], [], 43), (implode (lit "Absolute"), [], [], 43),
                  (implode (lit "Not"), [], [], 43), (implode (lit "Or"), [], [], 43),
                  (implode (lit "Xor"), [], [], 43), (implode (lit "And"), [], [], 43),
                  (implode (lit "Neg"), [], [], 43), (implode (lit "Mod"), [], [Tapp [] 42], 43),
                  (implode (lit "Div_1"), [], [Tapp [] 42], 43), (implode (lit "Mul"), [], [], 43),
                  (implode (lit "Sub"), [], [], 43), (implode (lit "Add"), [], [], 43),
                  (implode (lit "Rounddown"), [], [], 42), (implode (lit "Towardszero"), [], [], 42),
                  (implode (lit "Float64t"), [], [], 41), (implode (lit "Wordt"), [], [Tapp [] 40], 41),
                  (implode (lit "Strt"), [], [], 41), (implode (lit "Chart"), [], [], 41),
                  (implode (lit "Intt"), [], [], 41), (implode (lit "Boolt"), [], [], 41),
                  (implode (lit "W64"), [], [], 40), (implode (lit "W8"), [], [], 40),
                  (implode (lit "Ror"), [], [], 39), (implode (lit "Asr"), [], [], 39),
                  (implode (lit "Lsr"), [], [], 39), (implode (lit "Lsl"), [], [], 39),
                  (implode (lit "Orelse"), [], [], 38), (implode (lit "Andalso"), [], [], 38),
                  (implode (lit "Ptannot"), [], [Tapp [] 37, Tapp [] 36], 37),
                  (implode (lit "Pas"), [], [Tapp [] 37, Tapp [] 8], 37), (implode (lit "Pref"), [], [Tapp [] 37], 37),
                  (implode (lit "Pcon"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 37] 6], 37),
                  (implode (lit "Plit"), [], [Tapp [] 34], 37), (implode (lit "Pvar"), [], [Tapp [] 8], 37),
                  (implode (lit "Pany"), [], [], 37),
                  (implode (lit "Atapp"), [], [Tapp [Tapp [] 36] 6, Tapp [Tapp [] 8, Tapp [] 8] 35], 36),
                  (implode (lit "Attup"), [], [Tapp [Tapp [] 36] 6], 36),
                  (implode (lit "Atfun"), [], [Tapp [] 36, Tapp [] 36], 36),
                  (implode (lit "Atvar"), [], [Tapp [] 8], 36),
                  (implode (lit "Long"), [implode (lit "'m"), implode (lit "'n")],
                    [Tvar (implode (lit "'m")), Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35], 35),
                  (implode (lit "Short"), [implode (lit "'m"), implode (lit "'n")], [Tvar (implode (lit "'n"))], 35),
                  (implode (lit "Float64"), [], [Tapp [] 11], 34), (implode (lit "Word64"), [], [Tapp [] 11], 34),
                  (implode (lit "Word8"), [], [Tapp [] 12], 34), (implode (lit "Strlit"), [], [Tapp [] 8], 34),
                  (implode (lit "Char"), [], [Tapp [] 2], 34), (implode (lit "Intlit"), [], [Tapp [] 5], 34)]
                []),
            (implode (lit "SocketIO"),
              «namespace».Bind [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "SocketError"), [], [], 3)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "Grabline"), [], [Tapp [] 30], 30),
                  (implode (lit "Trees"), [], [Tapp [Tapp [] 30] 6], 30), (implode (lit "Str"), [], [Tapp [] 8], 30),
                  (implode (lit "Expr"), [], [Tapp [Tapp [] 29] 6], 29), (implode (lit "Atom"), [], [Tapp [] 8], 29)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "EndOfFile"), [], [], 3),
                  (implode (lit "InvalidFD"), [], [], 3), (implode (lit "BadFileName"), [], [], 3)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []), (implode (lit "Double"), «namespace».Bind [] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []), (implode (lit "Hashtable"), «namespace».Bind [] []),
            (implode (lit "Set"), «namespace».Bind [] []), (implode (lit "Map"), «namespace».Bind [] []),
            (implode (lit "Array"), «namespace».Bind [] []), (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [] []), (implode (lit "Word64"), «namespace».Bind [] []),
            (implode (lit "Char"), «namespace».Bind [] []), (implode (lit "Rat"), «namespace».Bind [] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "Default_type"), [], [], 20),
                  (implode (lit "Pp_data"), [], [Tapp [] 1, Tapp [Tapp [] 8] 18], 19)]
                []),
            (implode (lit "Int"), «namespace».Bind [] []), (implode (lit "Pair"), «namespace».Bind [] []),
            (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"), «namespace».Bind [] [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"), «namespace».Bind [] []), (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"), «namespace».Bind [] []), (implode (lit "Option"), «namespace».Bind [] []),
            (implode (lit "Runtime"), «namespace».Bind [] [])],
      inf_t :=
        «namespace».Bind
          [(implode (lit "hol_type"), [], Tapp [] 54), (implode (lit "update"), [], Tapp [] 57),
            (implode (lit "thm"), [], Tapp [] 56), (implode (lit "term"), [], Tapp [] 55),
            (implode (lit "type"), [], Tapp [] 54),
            (implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "balanced_map"), [implode (lit "'k"), implode (lit "'w")],
              Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22),
            (implode (lit "byte_array"), [], Tapp [] 13), (implode (lit "byte"), [], Tapp [] 12),
            (implode (lit "rat"), [], Tapp [] 21),
            (implode (lit "app_list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 18),
            (implode (lit "sum"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 17),
            (implode (lit "ordering"), [], Tapp [] 16),
            (implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15),
            (implode (lit "word8array"), [], Tapp [] 13), (implode (lit "word8"), [], Tapp [] 12),
            (implode (lit "word64"), [], Tapp [] 11),
            (implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10),
            (implode (lit "unit"), [], Tapp [] 9), (implode (lit "string"), [], Tapp [] 8),
            (implode (lit "ref"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 7),
            (implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6),
            (implode (lit "int"), [], Tapp [] 5), (implode (lit "exn"), [], Tapp [] 3),
            (implode (lit "double"), [], Tapp [] 14), (implode (lit "char"), [], Tapp [] 2),
            (implode (lit "bool"), [], Tapp [] 1),
            (implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
          [(implode (lit "Repl"), «namespace».Bind [] []), (implode (lit "Interrupt"), «namespace».Bind [] []),
            (implode (lit "Kernel"), «namespace».Bind [] []), (implode (lit "AstSexp"), «namespace».Bind [] []),
            (implode (lit "Ast"),
              «namespace».Bind
                [(implode (lit "dec"), [], Tapp [] 52), (implode (lit "exp"), [], Tapp [] 51),
                  (implode (lit "shape_assert"), [], Tapp [] 50), (implode (lit "locs"), [], Tapp [] 49),
                  (implode (lit "op"), [], Tapp [] 48), (implode (lit "thunk_op"), [], Tapp [] 47),
                  (implode (lit "thunk_mode"), [], Tapp [] 46), (implode (lit "test"), [], Tapp [] 45),
                  (implode (lit "opb"), [], Tapp [] 44), (implode (lit "arith"), [], Tapp [] 43),
                  (implode (lit "div_round"), [], Tapp [] 42), (implode (lit "prim_type"), [], Tapp [] 41),
                  (implode (lit "word_size"), [], Tapp [] 40), (implode (lit "shift"), [], Tapp [] 39),
                  (implode (lit "lop"), [], Tapp [] 38), (implode (lit "pat"), [], Tapp [] 37),
                  (implode (lit "ast_t"), [], Tapp [] 36),
                  (implode (lit "id"), [implode (lit "'m"), implode (lit "'n")],
                    Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35),
                  (implode (lit "lit"), [], Tapp [] 34)]
                []),
            (implode (lit "SocketIO"), «namespace».Bind [(implode (lit "socket"), [], Tapp [] 33)] []),
            (implode (lit "Sexp"),
              «namespace».Bind [(implode (lit "str_tree"), [], Tapp [] 30), (implode (lit "sexp"), [], Tapp [] 29)] []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "instream"), [], Tapp [] 28), (implode (lit "outstream"), [], Tapp [] 27),
                  (implode (lit "raw_instream"), [], Tapp [] 26)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []),
            (implode (lit "Double"), «namespace».Bind [(implode (lit "double"), [], Tapp [] 14)] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "hashtable"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 25)]
                []),
            (implode (lit "Set"),
              «namespace».Bind [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24)] []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23)]
                []),
            (implode (lit "Array"),
              «namespace».Bind [(implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)] []),
            (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 12)] []),
            (implode (lit "Word64"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 11)] []),
            (implode (lit "Char"), «namespace».Bind [(implode (lit "char"), [], Tapp [] 2)] []),
            (implode (lit "Rat"), «namespace».Bind [(implode (lit "rat"), [], Tapp [] 21)] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "default_type"), [], Tapp [] 20), (implode (lit "pp_data"), [], Tapp [] 19)] []),
            (implode (lit "Int"), «namespace».Bind [(implode (lit "int"), [], Tapp [] 5)] []),
            (implode (lit "Pair"), «namespace».Bind [] []), (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"),
              «namespace».Bind [(implode (lit "string"), [], Tapp [] 8)]
                [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"),
              «namespace».Bind [(implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10)]
                []),
            (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"),
              «namespace».Bind [(implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6)] []),
            (implode (lit "Option"),
              «namespace».Bind [(implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15)]
                []),
            (implode (lit "Runtime"), «namespace».Bind [(implode (lit "unit"), [], Tapp [] 9)] [])] },
    63)

/- HOL4: input_ast_pp_ienv =
  inf_env
    (Bind
       [(«pp_dec»,0,Infer_Tapp [Infer_Tapp [] 52; Infer_Tapp [] 19] 4);
        («pp_exp»,0,Infer_Tapp [Infer_Tapp [] 51; Infer_Tapp [] 19] 4);
        («pp_shape_assert»,0,Infer_Tapp [Infer_Tapp [] 50; Infer_Tapp [] 19] 4);
        («pp_locs»,0,Infer_Tapp [Infer_Tapp [] 49; Infer_Tapp [] 19] 4);
        («pp_op»,0,Infer_Tapp [Infer_Tapp [] 48; Infer_Tapp [] 19] 4);
        («pp_thunk_op»,0,Infer_Tapp [Infer_Tapp [] 47; Infer_Tapp [] 19] 4);
        («pp_thunk_mode»,0,Infer_Tapp [Infer_Tapp [] 46; Infer_Tapp [] 19] 4);
        («pp_test»,0,Infer_Tapp [Infer_Tapp [] 45; Infer_Tapp [] 19] 4);
        («pp_opb»,0,Infer_Tapp [Infer_Tapp [] 44; Infer_Tapp [] 19] 4);
        («pp_arith»,0,Infer_Tapp [Infer_Tapp [] 43; Infer_Tapp [] 19] 4);
        («pp_div_round»,0,Infer_Tapp [Infer_Tapp [] 42; Infer_Tapp [] 19] 4);
        («pp_prim_type»,0,Infer_Tapp [Infer_Tapp [] 41; Infer_Tapp [] 19] 4);
        («pp_word_size»,0,Infer_Tapp [Infer_Tapp [] 40; Infer_Tapp [] 19] 4);
        («pp_shift»,0,Infer_Tapp [Infer_Tapp [] 39; Infer_Tapp [] 19] 4);
        («pp_lop»,0,Infer_Tapp [Infer_Tapp [] 38; Infer_Tapp [] 19] 4);
        («pp_pat»,0,Infer_Tapp [Infer_Tapp [] 37; Infer_Tapp [] 19] 4);
        («pp_ast_t»,0,Infer_Tapp [Infer_Tapp [] 36; Infer_Tapp [] 19] 4);
        («pp_id»,2,
         Infer_Tapp
           [Infer_Tapp [Infer_Tvar_db 0; Infer_Tapp [] 19] 4;
            Infer_Tapp
              [Infer_Tapp [Infer_Tvar_db 1; Infer_Tapp [] 19] 4;
               Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0; Infer_Tvar_db 1] 35; Infer_Tapp [] 19] 4] 4] 4);
        («pp_lit»,0,Infer_Tapp [Infer_Tapp [] 34; Infer_Tapp [] 19] 4)] []) (Bind [] []) (Bind [] []) -/
def input_ast_pp_ienv : inf_env :=
  {
    inf_v :=
      «namespace».Bind
        [(implode (lit "pp_dec"), 0, Infer_Tapp [Infer_Tapp [] 52, Infer_Tapp [] 19] 4),
          (implode (lit "pp_exp"), 0, Infer_Tapp [Infer_Tapp [] 51, Infer_Tapp [] 19] 4),
          (implode (lit "pp_shape_assert"), 0, Infer_Tapp [Infer_Tapp [] 50, Infer_Tapp [] 19] 4),
          (implode (lit "pp_locs"), 0, Infer_Tapp [Infer_Tapp [] 49, Infer_Tapp [] 19] 4),
          (implode (lit "pp_op"), 0, Infer_Tapp [Infer_Tapp [] 48, Infer_Tapp [] 19] 4),
          (implode (lit "pp_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 47, Infer_Tapp [] 19] 4),
          (implode (lit "pp_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 46, Infer_Tapp [] 19] 4),
          (implode (lit "pp_test"), 0, Infer_Tapp [Infer_Tapp [] 45, Infer_Tapp [] 19] 4),
          (implode (lit "pp_opb"), 0, Infer_Tapp [Infer_Tapp [] 44, Infer_Tapp [] 19] 4),
          (implode (lit "pp_arith"), 0, Infer_Tapp [Infer_Tapp [] 43, Infer_Tapp [] 19] 4),
          (implode (lit "pp_div_round"), 0, Infer_Tapp [Infer_Tapp [] 42, Infer_Tapp [] 19] 4),
          (implode (lit "pp_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 41, Infer_Tapp [] 19] 4),
          (implode (lit "pp_word_size"), 0, Infer_Tapp [Infer_Tapp [] 40, Infer_Tapp [] 19] 4),
          (implode (lit "pp_shift"), 0, Infer_Tapp [Infer_Tapp [] 39, Infer_Tapp [] 19] 4),
          (implode (lit "pp_lop"), 0, Infer_Tapp [Infer_Tapp [] 38, Infer_Tapp [] 19] 4),
          (implode (lit "pp_pat"), 0, Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 19] 4),
          (implode (lit "pp_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 36, Infer_Tapp [] 19] 4),
          (implode (lit "pp_id"), 2,
            Infer_Tapp
              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                Infer_Tapp
                  [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 35, Infer_Tapp [] 19] 4]
                  4]
              4),
          (implode (lit "pp_lit"), 0, Infer_Tapp [Infer_Tapp [] 34, Infer_Tapp [] 19] 4)]
        [],
    inf_c := «namespace».Bind [] [], inf_t := «namespace».Bind [] [] }

/- HOL4: input_ast_pp_infer_state =
  infer_st 165
    FEMPTY⟨
      127 ↦ Infer_Tapp [] 19; 63 ↦ Infer_Tapp [Infer_Tuvar 66; Infer_Tuvar 67] 9; 31 ↦ Infer_Tapp [] 19;
      159 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 158] 6; Infer_Tapp [] 19] 4; 95 ↦ Infer_Tapp [] 8;
      15 ↦ Infer_Tapp [] 49; 143 ↦ Infer_Tapp [] 19; 79 ↦ Infer_Tapp [] 19;
      47 ↦
        Infer_Tapp
          [Infer_Tapp
             [Infer_Tapp [Infer_Tapp [] 8] 6;
              Infer_Tapp
                [Infer_Tapp [] 8; Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8; Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6] 9] 9]
          6; 111 ↦ Infer_Tapp [] 8; 7 ↦ Infer_Tapp [] 19; 135 ↦ Infer_Tapp [Infer_Tapp [] 52] 6; 71 ↦ Infer_Tapp [] 19;
      39 ↦ Infer_Tapp [] 19; 103 ↦ Infer_Tapp [] 19; 23 ↦ Infer_Tapp [Infer_Tuvar 27; Infer_Tuvar 28] 9;
      151 ↦ Infer_Tapp [] 19; 87 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 50] 6; Infer_Tapp [] 19] 4; 55 ↦ Infer_Tapp [] 8;
      119 ↦ Infer_Tapp [] 19; 3 ↦ Infer_Tapp [] 49; 131 ↦ Infer_Tapp [] 19; 67 ↦ Infer_Tapp [Infer_Tuvar 69] 6;
      35 ↦ Infer_Tapp [] 19; 163 ↦ Infer_Tapp [] 19; 99 ↦ Infer_Tapp [] 8;
      19 ↦ Infer_Tapp [Infer_Tuvar 22; Infer_Tuvar 23] 9; 147 ↦ Infer_Tapp [] 19; 83 ↦ Infer_Tapp [] 19;
      51 ↦ Infer_Tapp [Infer_Tuvar 53; Infer_Tuvar 54] 9; 115 ↦ Infer_Tapp [] 19; 11 ↦ Infer_Tapp [] 19;
      139 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 138] 6; Infer_Tapp [] 19] 4; 75 ↦ Infer_Tapp [] 19;
      43 ↦ Infer_Tapp [] 19; 107 ↦ Infer_Tapp [] 19; 27 ↦ Infer_Tapp [] 8; 155 ↦ Infer_Tapp [Infer_Tapp [] 8] 6;
      91 ↦ Infer_Tapp [] 19; 59 ↦ Infer_Tapp [Infer_Tuvar 80] 6; 123 ↦ Infer_Tapp [] 19; 1 ↦ Infer_Tapp [] 52;
      129 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 128] 6; Infer_Tapp [] 19] 4; 65 ↦ Infer_Tapp [Infer_Tuvar 74] 6;
      33 ↦ Infer_Tapp [] 19; 161 ↦ Infer_Tapp [] 19;
      97 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4;
      17 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 145 ↦ Infer_Tapp [] 19;
      81 ↦ Infer_Tapp [] 19; 49 ↦ Infer_Tapp [] 19;
      113 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 9 ↦ Infer_Tapp [] 19;
      137 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 73 ↦ Infer_Tapp [] 19;
      41 ↦ Infer_Tapp [] 19; 105 ↦ Infer_Tapp [] 19; 25 ↦ Infer_Tapp [Infer_Tuvar 27; Infer_Tuvar 28] 9;
      153 ↦ Infer_Tapp [] 19; 89 ↦ Infer_Tapp [] 19; 57 ↦ Infer_Tapp [] 19; 121 ↦ Infer_Tapp [] 19;
      5 ↦ Infer_Tapp [] 51; 133 ↦ Infer_Tapp [] 19; 69 ↦ Infer_Tapp [] 36; 37 ↦ Infer_Tapp [] 19;
      101 ↦ Infer_Tapp [] 19; 21 ↦ Infer_Tapp [Infer_Tuvar 38] 6;
      149 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 85 ↦ Infer_Tapp [] 19;
      53 ↦ Infer_Tapp [Infer_Tuvar 55] 6; 117 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 116] 6; Infer_Tapp [] 19] 4;
      13 ↦ Infer_Tapp [] 19; 141 ↦ Infer_Tapp [] 52; 77 ↦ Infer_Tapp [] 19; 45 ↦ Infer_Tapp [] 19;
      109 ↦ Infer_Tapp [] 19; 29 ↦ Infer_Tapp [] 19; 157 ↦ Infer_Tapp [] 19; 93 ↦ Infer_Tapp [] 49;
      61 ↦ Infer_Tapp [Infer_Tuvar 63] 6; 125 ↦ Infer_Tapp [Infer_Tapp [] 52] 6;
      0 ↦ Infer_Tapp [Infer_Tuvar 128; Infer_Tapp [] 19] 4; 128 ↦ Infer_Tapp [] 52;
      64 ↦ Infer_Tapp [Infer_Tuvar 66; Infer_Tuvar 67] 9; 32 ↦ Infer_Tapp [] 19; 160 ↦ Infer_Tapp [] 19;
      96 ↦ Infer_Tapp [] 36;
      16 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8; Infer_Tapp [Infer_Tapp [] 8; Infer_Tapp [] 51] 9] 9] 6;
      144 ↦ Infer_Tapp [] 19; 80 ↦ Infer_Tapp [] 19;
      48 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 112 ↦ Infer_Tapp [Infer_Tapp [] 36] 6;
      8 ↦ Infer_Tapp [] 19; 136 ↦ Infer_Tapp [Infer_Tapp [] 52] 6; 72 ↦ Infer_Tapp [] 19;
      40 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 19] 6; Infer_Tapp [] 19] 4; 104 ↦ Infer_Tapp [] 19;
      24 ↦ Infer_Tapp [] 19; 152 ↦ Infer_Tapp [] 19; 88 ↦ Infer_Tapp [] 19;
      56 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 55] 6; Infer_Tapp [] 19] 4; 120 ↦ Infer_Tapp [] 19; 4 ↦ Infer_Tapp [] 37;
      132 ↦ Infer_Tapp [] 19; 68 ↦ Infer_Tapp [] 19; 36 ↦ Infer_Tapp [] 19; 164 ↦ Infer_Tapp [] 19;
      100 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 99] 6; Infer_Tapp [] 19] 4;
      20 ↦ Infer_Tapp [Infer_Tuvar 22; Infer_Tuvar 23] 9; 148 ↦ Infer_Tapp [] 8; 84 ↦ Infer_Tapp [] 19;
      52 ↦ Infer_Tapp [Infer_Tuvar 85] 6; 116 ↦ Infer_Tapp [] 36; 12 ↦ Infer_Tapp [] 19; 140 ↦ Infer_Tapp [] 19;
      76 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 63] 6; Infer_Tapp [] 19] 4; 44 ↦ Infer_Tapp [] 19;
      108 ↦ Infer_Tapp [] 19; 28 ↦ Infer_Tapp [] 51;
      156 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 92 ↦ Infer_Tapp [] 19;
      60 ↦ Infer_Tapp [] 8; 124 ↦ Infer_Tapp [] 8; 2 ↦ Infer_Tapp [] 19; 130 ↦ Infer_Tapp [] 19; 66 ↦ Infer_Tapp [] 8;
      34 ↦ Infer_Tapp [] 19; 162 ↦ Infer_Tapp [] 19; 98 ↦ Infer_Tapp [] 19; 18 ↦ Infer_Tapp [] 19;
      146 ↦ Infer_Tapp [] 19; 82 ↦ Infer_Tapp [] 19; 50 ↦ Infer_Tapp [Infer_Tuvar 53; Infer_Tuvar 54] 9;
      114 ↦ Infer_Tapp [] 19; 10 ↦ Infer_Tapp [] 19; 138 ↦ Infer_Tapp [] 52; 74 ↦ Infer_Tapp [] 19;
      42 ↦ Infer_Tapp [] 19; 106 ↦ Infer_Tapp [] 19; 26 ↦ Infer_Tapp [Infer_Tuvar 33] 6; 154 ↦ Infer_Tapp [] 49;
      90 ↦ Infer_Tapp [] 19; 58 ↦ Infer_Tapp [Infer_Tuvar 60; Infer_Tuvar 61] 9; 122 ↦ Infer_Tapp [] 19;
      6 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4; 134 ↦ Infer_Tapp [] 19;
      70 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 69] 6; Infer_Tapp [] 19] 4; 38 ↦ Infer_Tapp [] 19;
      102 ↦ Infer_Tapp [] 19; 22 ↦ Infer_Tapp [] 8; 150 ↦ Infer_Tapp [] 19; 86 ↦ Infer_Tapp [] 19;
      54 ↦ Infer_Tapp [Infer_Tuvar 60; Infer_Tuvar 61] 9; 118 ↦ Infer_Tapp [] 19; 14 ↦ Infer_Tapp [] 19;
      142 ↦ Infer_Tapp [Infer_Tapp [Infer_Tuvar 141] 6; Infer_Tapp [] 19] 4; 78 ↦ Infer_Tapp [] 19;
      46 ↦ Infer_Tapp [] 49; 110 ↦ Infer_Tapp [] 49; 30 ↦ Infer_Tapp [] 19; 158 ↦ Infer_Tapp [] 8;
      94 ↦ Infer_Tapp [Infer_Tapp [] 8] 6; 62 ↦ Infer_Tapp [] 19;
      126 ↦ Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6; Infer_Tapp [] 19] 4
    ⟩ 53 -/
def input_ast_pp_infer_state : infer_st :=
  {
    next_uvar := 165,
    subst :=
      FUPDATE
        (FUPDATE
          (FUPDATE
            (FUPDATE
              (FUPDATE
                (FUPDATE
                  (FUPDATE
                    (FUPDATE
                      (FUPDATE
                        (FUPDATE
                          (FUPDATE
                            (FUPDATE
                              (FUPDATE
                                (FUPDATE
                                  (FUPDATE
                                    (FUPDATE
                                      (FUPDATE
                                        (FUPDATE
                                          (FUPDATE
                                            (FUPDATE
                                              (FUPDATE
                                                (FUPDATE
                                                  (FUPDATE
                                                    (FUPDATE
                                                      (FUPDATE
                                                        (FUPDATE
                                                          (FUPDATE
                                                            (FUPDATE
                                                              (FUPDATE
                                                                (FUPDATE
                                                                  (FUPDATE
                                                                    (FUPDATE
                                                                      (FUPDATE
                                                                        (FUPDATE
                                                                          (FUPDATE
                                                                            (FUPDATE
                                                                              (FUPDATE
                                                                                (FUPDATE
                                                                                  (FUPDATE
                                                                                    (FUPDATE
                                                                                      (FUPDATE
                                                                                        (FUPDATE
                                                                                          (FUPDATE
                                                                                            (FUPDATE
                                                                                              (FUPDATE
                                                                                                (FUPDATE
                                                                                                  (FUPDATE
                                                                                                    (FUPDATE
                                                                                                      (FUPDATE
                                                                                                        (FUPDATE
                                                                                                          (FUPDATE
                                                                                                            (FUPDATE
                                                                                                              (FUPDATE
                                                                                                                (FUPDATE
                                                                                                                  (FUPDATE
                                                                                                                    (FUPDATE
                                                                                                                      (FUPDATE
                                                                                                                        (FUPDATE
                                                                                                                          (FUPDATE
                                                                                                                            (FUPDATE
                                                                                                                              (FUPDATE
                                                                                                                                (FUPDATE
                                                                                                                                  (FUPDATE
                                                                                                                                    (FUPDATE
                                                                                                                                      (FUPDATE
                                                                                                                                        (FUPDATE
                                                                                                                                          (FUPDATE
                                                                                                                                            (FUPDATE
                                                                                                                                              (FUPDATE
                                                                                                                                                (FUPDATE
                                                                                                                                                  (FUPDATE
                                                                                                                                                    (FUPDATE
                                                                                                                                                      (FUPDATE
                                                                                                                                                        (FUPDATE
                                                                                                                                                          (FUPDATE
                                                                                                                                                            (FUPDATE
                                                                                                                                                              (FUPDATE
                                                                                                                                                                (FUPDATE
                                                                                                                                                                  (FUPDATE
                                                                                                                                                                    (FUPDATE
                                                                                                                                                                      (FUPDATE
                                                                                                                                                                        (FUPDATE
                                                                                                                                                                          (FUPDATE
                                                                                                                                                                            (FUPDATE
                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                                                                                                (FUPDATE
                                                                                                                                                                                                                                                                                                                                  (FUPDATE
                                                                                                                                                                                                                                                                                                                                    (FUPDATE
                                                                                                                                                                                                                                                                                                                                      (FUPDATE
                                                                                                                                                                                                                                                                                                                                        (FUPDATE
                                                                                                                                                                                                                                                                                                                                          (FUPDATE
                                                                                                                                                                                                                                                                                                                                            (FUPDATE
                                                                                                                                                                                                                                                                                                                                              (FUPDATE
                                                                                                                                                                                                                                                                                                                                                FEMPTY
                                                                                                                                                                                                                                                                                                                                                (126,
                                                                                                                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                    [Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                        [Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                            []
                                                                                                                                                                                                                                                                                                                                                            19]
                                                                                                                                                                                                                                                                                                                                                        6,
                                                                                                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                                                                                                        19]
                                                                                                                                                                                                                                                                                                                                                    4))
                                                                                                                                                                                                                                                                                                                                              (62,
                                                                                                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                                                                                                                  19))
                                                                                                                                                                                                                                                                                                                                            (94,
                                                                                                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                [Infer_Tapp
                                                                                                                                                                                                                                                                                                                                                    []
                                                                                                                                                                                                                                                                                                                                                    8]
                                                                                                                                                                                                                                                                                                                                                6))
                                                                                                                                                                                                                                                                                                                                          (158,
                                                                                                                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                                                                                                                              []
                                                                                                                                                                                                                                                                                                                                              8))
                                                                                                                                                                                                                                                                                                                                        (30,
                                                                                                                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                                                                                                                            []
                                                                                                                                                                                                                                                                                                                                            19))
                                                                                                                                                                                                                                                                                                                                      (110,
                                                                                                                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                                                                                                                          []
                                                                                                                                                                                                                                                                                                                                          49))
                                                                                                                                                                                                                                                                                                                                    (46,
                                                                                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                                                                                        49))
                                                                                                                                                                                                                                                                                                                                  (78,
                                                                                                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                                                                                                      19))
                                                                                                                                                                                                                                                                                                                                (142,
                                                                                                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                                                                                                    [Infer_Tapp
                                                                                                                                                                                                                                                                                                                                        [Infer_Tuvar
                                                                                                                                                                                                                                                                                                                                            141]
                                                                                                                                                                                                                                                                                                                                        6,
                                                                                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                                                                                        19]
                                                                                                                                                                                                                                                                                                                                    4))
                                                                                                                                                                                                                                                                                                                              (14,
                                                                                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                                                                                                  19))
                                                                                                                                                                                                                                                                                                                            (118,
                                                                                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                                                                                                19))
                                                                                                                                                                                                                                                                                                                          (54,
                                                                                                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                                                                                                              [Infer_Tuvar
                                                                                                                                                                                                                                                                                                                                  60,
                                                                                                                                                                                                                                                                                                                                Infer_Tuvar
                                                                                                                                                                                                                                                                                                                                  61]
                                                                                                                                                                                                                                                                                                                              9))
                                                                                                                                                                                                                                                                                                                        (86,
                                                                                                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                                                                                                            []
                                                                                                                                                                                                                                                                                                                            19))
                                                                                                                                                                                                                                                                                                                      (150,
                                                                                                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                                                                                                          []
                                                                                                                                                                                                                                                                                                                          19))
                                                                                                                                                                                                                                                                                                                    (22,
                                                                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                                                                        8))
                                                                                                                                                                                                                                                                                                                  (102,
                                                                                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                                                                                      19))
                                                                                                                                                                                                                                                                                                                (38,
                                                                                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                                                                                    []
                                                                                                                                                                                                                                                                                                                    19))
                                                                                                                                                                                                                                                                                                              (70,
                                                                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                                                                  [Infer_Tapp
                                                                                                                                                                                                                                                                                                                      [Infer_Tuvar
                                                                                                                                                                                                                                                                                                                          69]
                                                                                                                                                                                                                                                                                                                      6,
                                                                                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                                                                                      19]
                                                                                                                                                                                                                                                                                                                  4))
                                                                                                                                                                                                                                                                                                            (134,
                                                                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                                                                                19))
                                                                                                                                                                                                                                                                                                          (6,
                                                                                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                                                                                              [Infer_Tapp
                                                                                                                                                                                                                                                                                                                  [Infer_Tapp
                                                                                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                                                                                      19]
                                                                                                                                                                                                                                                                                                                  6,
                                                                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                                                                                  19]
                                                                                                                                                                                                                                                                                                              4))
                                                                                                                                                                                                                                                                                                        (122,
                                                                                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                                                                                            []
                                                                                                                                                                                                                                                                                                            19))
                                                                                                                                                                                                                                                                                                      (58,
                                                                                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                                                                                          [Infer_Tuvar
                                                                                                                                                                                                                                                                                                              60,
                                                                                                                                                                                                                                                                                                            Infer_Tuvar
                                                                                                                                                                                                                                                                                                              61]
                                                                                                                                                                                                                                                                                                          9))
                                                                                                                                                                                                                                                                                                    (90,
                                                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                                                        19))
                                                                                                                                                                                                                                                                                                  (154,
                                                                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                                                                      49))
                                                                                                                                                                                                                                                                                                (26,
                                                                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                                                                    [Infer_Tuvar
                                                                                                                                                                                                                                                                                                        33]
                                                                                                                                                                                                                                                                                                    6))
                                                                                                                                                                                                                                                                                              (106,
                                                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                                                                  19))
                                                                                                                                                                                                                                                                                            (42,
                                                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                                                                19))
                                                                                                                                                                                                                                                                                          (74,
                                                                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                                                                              []
                                                                                                                                                                                                                                                                                              19))
                                                                                                                                                                                                                                                                                        (138,
                                                                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                                                                            []
                                                                                                                                                                                                                                                                                            52))
                                                                                                                                                                                                                                                                                      (10,
                                                                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                                                                          []
                                                                                                                                                                                                                                                                                          19))
                                                                                                                                                                                                                                                                                    (114,
                                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                                        19))
                                                                                                                                                                                                                                                                                  (50,
                                                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                                                      [Infer_Tuvar
                                                                                                                                                                                                                                                                                          53,
                                                                                                                                                                                                                                                                                        Infer_Tuvar
                                                                                                                                                                                                                                                                                          54]
                                                                                                                                                                                                                                                                                      9))
                                                                                                                                                                                                                                                                                (82,
                                                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                                                    []
                                                                                                                                                                                                                                                                                    19))
                                                                                                                                                                                                                                                                              (146,
                                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                                                  19))
                                                                                                                                                                                                                                                                            (18,
                                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                                                19))
                                                                                                                                                                                                                                                                          (98,
                                                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                                                              []
                                                                                                                                                                                                                                                                              19))
                                                                                                                                                                                                                                                                        (162,
                                                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                                                            []
                                                                                                                                                                                                                                                                            19))
                                                                                                                                                                                                                                                                      (34,
                                                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                                                          []
                                                                                                                                                                                                                                                                          19))
                                                                                                                                                                                                                                                                    (66,
                                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                                        8))
                                                                                                                                                                                                                                                                  (130,
                                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                                      19))
                                                                                                                                                                                                                                                                (2,
                                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                                    []
                                                                                                                                                                                                                                                                    19))
                                                                                                                                                                                                                                                              (124,
                                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                                  8))
                                                                                                                                                                                                                                                            (60,
                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                                8))
                                                                                                                                                                                                                                                          (92,
                                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                                              []
                                                                                                                                                                                                                                                              19))
                                                                                                                                                                                                                                                        (156,
                                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                                            [Infer_Tapp
                                                                                                                                                                                                                                                                [Infer_Tapp
                                                                                                                                                                                                                                                                    []
                                                                                                                                                                                                                                                                    19]
                                                                                                                                                                                                                                                                6,
                                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                                19]
                                                                                                                                                                                                                                                            4))
                                                                                                                                                                                                                                                      (28,
                                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                                          []
                                                                                                                                                                                                                                                          51))
                                                                                                                                                                                                                                                    (108,
                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                        19))
                                                                                                                                                                                                                                                  (44,
                                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                                      []
                                                                                                                                                                                                                                                      19))
                                                                                                                                                                                                                                                (76,
                                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                                    [Infer_Tapp
                                                                                                                                                                                                                                                        [Infer_Tuvar
                                                                                                                                                                                                                                                            63]
                                                                                                                                                                                                                                                        6,
                                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                                        19]
                                                                                                                                                                                                                                                    4))
                                                                                                                                                                                                                                              (140,
                                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                                  19))
                                                                                                                                                                                                                                            (12,
                                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                                19))
                                                                                                                                                                                                                                          (116,
                                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                                              []
                                                                                                                                                                                                                                              36))
                                                                                                                                                                                                                                        (52,
                                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                                            [Infer_Tuvar
                                                                                                                                                                                                                                                85]
                                                                                                                                                                                                                                            6))
                                                                                                                                                                                                                                      (84,
                                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                                          []
                                                                                                                                                                                                                                          19))
                                                                                                                                                                                                                                    (148,
                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                        8))
                                                                                                                                                                                                                                  (20,
                                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                                      [Infer_Tuvar
                                                                                                                                                                                                                                          22,
                                                                                                                                                                                                                                        Infer_Tuvar
                                                                                                                                                                                                                                          23]
                                                                                                                                                                                                                                      9))
                                                                                                                                                                                                                                (100,
                                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                                    [Infer_Tapp
                                                                                                                                                                                                                                        [Infer_Tuvar
                                                                                                                                                                                                                                            99]
                                                                                                                                                                                                                                        6,
                                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                                        []
                                                                                                                                                                                                                                        19]
                                                                                                                                                                                                                                    4))
                                                                                                                                                                                                                              (164,
                                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                                  []
                                                                                                                                                                                                                                  19))
                                                                                                                                                                                                                            (36,
                                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                                []
                                                                                                                                                                                                                                19))
                                                                                                                                                                                                                          (68,
                                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                                              []
                                                                                                                                                                                                                              19))
                                                                                                                                                                                                                        (132,
                                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                                            []
                                                                                                                                                                                                                            19))
                                                                                                                                                                                                                      (4,
                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                          []
                                                                                                                                                                                                                          37))
                                                                                                                                                                                                                    (120,
                                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                                        []
                                                                                                                                                                                                                        19))
                                                                                                                                                                                                                  (56,
                                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                                      [Infer_Tapp
                                                                                                                                                                                                                          [Infer_Tuvar
                                                                                                                                                                                                                              55]
                                                                                                                                                                                                                          6,
                                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                                          []
                                                                                                                                                                                                                          19]
                                                                                                                                                                                                                      4))
                                                                                                                                                                                                                (88,
                                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                                    []
                                                                                                                                                                                                                    19))
                                                                                                                                                                                                              (152,
                                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                                  []
                                                                                                                                                                                                                  19))
                                                                                                                                                                                                            (24,
                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                []
                                                                                                                                                                                                                19))
                                                                                                                                                                                                          (104,
                                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                                              []
                                                                                                                                                                                                              19))
                                                                                                                                                                                                        (40,
                                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                                            [Infer_Tapp
                                                                                                                                                                                                                [Infer_Tuvar
                                                                                                                                                                                                                    19]
                                                                                                                                                                                                                6,
                                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                                []
                                                                                                                                                                                                                19]
                                                                                                                                                                                                            4))
                                                                                                                                                                                                      (72,
                                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                                          []
                                                                                                                                                                                                          19))
                                                                                                                                                                                                    (136,
                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                        [Infer_Tapp
                                                                                                                                                                                                            []
                                                                                                                                                                                                            52]
                                                                                                                                                                                                        6))
                                                                                                                                                                                                  (8,
                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                      []
                                                                                                                                                                                                      19))
                                                                                                                                                                                                (112,
                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                    [Infer_Tapp
                                                                                                                                                                                                        []
                                                                                                                                                                                                        36]
                                                                                                                                                                                                    6))
                                                                                                                                                                                              (48,
                                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                                  [Infer_Tapp
                                                                                                                                                                                                      [Infer_Tapp
                                                                                                                                                                                                          []
                                                                                                                                                                                                          19]
                                                                                                                                                                                                      6,
                                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                                      []
                                                                                                                                                                                                      19]
                                                                                                                                                                                                  4))
                                                                                                                                                                                            (80,
                                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                                []
                                                                                                                                                                                                19))
                                                                                                                                                                                          (144,
                                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                                              []
                                                                                                                                                                                              19))
                                                                                                                                                                                        (16,
                                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                                            [Infer_Tapp
                                                                                                                                                                                                [Infer_Tapp
                                                                                                                                                                                                    []
                                                                                                                                                                                                    8,
                                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                                    [Infer_Tapp
                                                                                                                                                                                                        []
                                                                                                                                                                                                        8,
                                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                                        []
                                                                                                                                                                                                        51]
                                                                                                                                                                                                    9]
                                                                                                                                                                                                9]
                                                                                                                                                                                            6))
                                                                                                                                                                                      (96,
                                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                                          []
                                                                                                                                                                                          36))
                                                                                                                                                                                    (160,
                                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                                        []
                                                                                                                                                                                        19))
                                                                                                                                                                                  (32,
                                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                                      []
                                                                                                                                                                                      19))
                                                                                                                                                                                (64,
                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                    [Infer_Tuvar
                                                                                                                                                                                        66,
                                                                                                                                                                                      Infer_Tuvar
                                                                                                                                                                                        67]
                                                                                                                                                                                    9))
                                                                                                                                                                              (128,
                                                                                                                                                                                Infer_Tapp
                                                                                                                                                                                  []
                                                                                                                                                                                  52))
                                                                                                                                                                            (0,
                                                                                                                                                                              Infer_Tapp
                                                                                                                                                                                [Infer_Tuvar
                                                                                                                                                                                    128,
                                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                                    []
                                                                                                                                                                                    19]
                                                                                                                                                                                4))
                                                                                                                                                                          (125,
                                                                                                                                                                            Infer_Tapp
                                                                                                                                                                              [Infer_Tapp
                                                                                                                                                                                  []
                                                                                                                                                                                  52]
                                                                                                                                                                              6))
                                                                                                                                                                        (61,
                                                                                                                                                                          Infer_Tapp
                                                                                                                                                                            [Infer_Tuvar
                                                                                                                                                                                63]
                                                                                                                                                                            6))
                                                                                                                                                                      (93,
                                                                                                                                                                        Infer_Tapp
                                                                                                                                                                          []
                                                                                                                                                                          49))
                                                                                                                                                                    (157,
                                                                                                                                                                      Infer_Tapp
                                                                                                                                                                        []
                                                                                                                                                                        19))
                                                                                                                                                                  (29,
                                                                                                                                                                    Infer_Tapp
                                                                                                                                                                      []
                                                                                                                                                                      19))
                                                                                                                                                                (109,
                                                                                                                                                                  Infer_Tapp
                                                                                                                                                                    []
                                                                                                                                                                    19))
                                                                                                                                                              (45,
                                                                                                                                                                Infer_Tapp
                                                                                                                                                                  []
                                                                                                                                                                  19))
                                                                                                                                                            (77,
                                                                                                                                                              Infer_Tapp
                                                                                                                                                                []
                                                                                                                                                                19))
                                                                                                                                                          (141,
                                                                                                                                                            Infer_Tapp
                                                                                                                                                              []
                                                                                                                                                              52))
                                                                                                                                                        (13,
                                                                                                                                                          Infer_Tapp
                                                                                                                                                            []
                                                                                                                                                            19))
                                                                                                                                                      (117,
                                                                                                                                                        Infer_Tapp
                                                                                                                                                          [Infer_Tapp
                                                                                                                                                              [Infer_Tuvar
                                                                                                                                                                  116]
                                                                                                                                                              6,
                                                                                                                                                            Infer_Tapp
                                                                                                                                                              []
                                                                                                                                                              19]
                                                                                                                                                          4))
                                                                                                                                                    (53,
                                                                                                                                                      Infer_Tapp
                                                                                                                                                        [Infer_Tuvar
                                                                                                                                                            55]
                                                                                                                                                        6))
                                                                                                                                                  (85,
                                                                                                                                                    Infer_Tapp
                                                                                                                                                      []
                                                                                                                                                      19))
                                                                                                                                                (149,
                                                                                                                                                  Infer_Tapp
                                                                                                                                                    [Infer_Tapp
                                                                                                                                                        [Infer_Tapp
                                                                                                                                                            []
                                                                                                                                                            19]
                                                                                                                                                        6,
                                                                                                                                                      Infer_Tapp
                                                                                                                                                        []
                                                                                                                                                        19]
                                                                                                                                                    4))
                                                                                                                                              (21,
                                                                                                                                                Infer_Tapp
                                                                                                                                                  [Infer_Tuvar
                                                                                                                                                      38]
                                                                                                                                                  6))
                                                                                                                                            (101,
                                                                                                                                              Infer_Tapp
                                                                                                                                                []
                                                                                                                                                19))
                                                                                                                                          (37,
                                                                                                                                            Infer_Tapp
                                                                                                                                              []
                                                                                                                                              19))
                                                                                                                                        (69,
                                                                                                                                          Infer_Tapp
                                                                                                                                            []
                                                                                                                                            36))
                                                                                                                                      (133,
                                                                                                                                        Infer_Tapp
                                                                                                                                          []
                                                                                                                                          19))
                                                                                                                                    (5,
                                                                                                                                      Infer_Tapp
                                                                                                                                        []
                                                                                                                                        51))
                                                                                                                                  (121,
                                                                                                                                    Infer_Tapp
                                                                                                                                      []
                                                                                                                                      19))
                                                                                                                                (57,
                                                                                                                                  Infer_Tapp
                                                                                                                                    []
                                                                                                                                    19))
                                                                                                                              (89,
                                                                                                                                Infer_Tapp
                                                                                                                                  []
                                                                                                                                  19))
                                                                                                                            (153,
                                                                                                                              Infer_Tapp
                                                                                                                                []
                                                                                                                                19))
                                                                                                                          (25,
                                                                                                                            Infer_Tapp
                                                                                                                              [Infer_Tuvar
                                                                                                                                  27,
                                                                                                                                Infer_Tuvar
                                                                                                                                  28]
                                                                                                                              9))
                                                                                                                        (105,
                                                                                                                          Infer_Tapp
                                                                                                                            []
                                                                                                                            19))
                                                                                                                      (41,
                                                                                                                        Infer_Tapp
                                                                                                                          []
                                                                                                                          19))
                                                                                                                    (73,
                                                                                                                      Infer_Tapp
                                                                                                                        []
                                                                                                                        19))
                                                                                                                  (137,
                                                                                                                    Infer_Tapp
                                                                                                                      [Infer_Tapp
                                                                                                                          [Infer_Tapp
                                                                                                                              []
                                                                                                                              19]
                                                                                                                          6,
                                                                                                                        Infer_Tapp
                                                                                                                          []
                                                                                                                          19]
                                                                                                                      4))
                                                                                                                (9,
                                                                                                                  Infer_Tapp
                                                                                                                    []
                                                                                                                    19))
                                                                                                              (113,
                                                                                                                Infer_Tapp
                                                                                                                  [Infer_Tapp
                                                                                                                      [Infer_Tapp
                                                                                                                          []
                                                                                                                          19]
                                                                                                                      6,
                                                                                                                    Infer_Tapp
                                                                                                                      []
                                                                                                                      19]
                                                                                                                  4))
                                                                                                            (49,
                                                                                                              Infer_Tapp
                                                                                                                [] 19))
                                                                                                          (81,
                                                                                                            Infer_Tapp
                                                                                                              [] 19))
                                                                                                        (145,
                                                                                                          Infer_Tapp []
                                                                                                            19))
                                                                                                      (17,
                                                                                                        Infer_Tapp
                                                                                                          [Infer_Tapp
                                                                                                              [Infer_Tapp
                                                                                                                  [] 19]
                                                                                                              6,
                                                                                                            Infer_Tapp
                                                                                                              [] 19]
                                                                                                          4))
                                                                                                    (97,
                                                                                                      Infer_Tapp
                                                                                                        [Infer_Tapp
                                                                                                            [Infer_Tapp
                                                                                                                [] 19]
                                                                                                            6,
                                                                                                          Infer_Tapp []
                                                                                                            19]
                                                                                                        4))
                                                                                                  (161,
                                                                                                    Infer_Tapp [] 19))
                                                                                                (33, Infer_Tapp [] 19))
                                                                                              (65,
                                                                                                Infer_Tapp
                                                                                                  [Infer_Tuvar 74] 6))
                                                                                            (129,
                                                                                              Infer_Tapp
                                                                                                [Infer_Tapp
                                                                                                    [Infer_Tuvar 128] 6,
                                                                                                  Infer_Tapp [] 19]
                                                                                                4))
                                                                                          (1, Infer_Tapp [] 52))
                                                                                        (123, Infer_Tapp [] 19))
                                                                                      (59,
                                                                                        Infer_Tapp [Infer_Tuvar 80] 6))
                                                                                    (91, Infer_Tapp [] 19))
                                                                                  (155, Infer_Tapp [Infer_Tapp [] 8] 6))
                                                                                (27, Infer_Tapp [] 8))
                                                                              (107, Infer_Tapp [] 19))
                                                                            (43, Infer_Tapp [] 19))
                                                                          (75, Infer_Tapp [] 19))
                                                                        (139,
                                                                          Infer_Tapp
                                                                            [Infer_Tapp [Infer_Tuvar 138] 6,
                                                                              Infer_Tapp [] 19]
                                                                            4))
                                                                      (11, Infer_Tapp [] 19))
                                                                    (115, Infer_Tapp [] 19))
                                                                  (51, Infer_Tapp [Infer_Tuvar 53, Infer_Tuvar 54] 9))
                                                                (83, Infer_Tapp [] 19))
                                                              (147, Infer_Tapp [] 19))
                                                            (19, Infer_Tapp [Infer_Tuvar 22, Infer_Tuvar 23] 9))
                                                          (99, Infer_Tapp [] 8))
                                                        (163, Infer_Tapp [] 19))
                                                      (35, Infer_Tapp [] 19))
                                                    (67, Infer_Tapp [Infer_Tuvar 69] 6))
                                                  (131, Infer_Tapp [] 19))
                                                (3, Infer_Tapp [] 49))
                                              (119, Infer_Tapp [] 19))
                                            (55, Infer_Tapp [] 8))
                                          (87, Infer_Tapp [Infer_Tapp [Infer_Tuvar 50] 6, Infer_Tapp [] 19] 4))
                                        (151, Infer_Tapp [] 19))
                                      (23, Infer_Tapp [Infer_Tuvar 27, Infer_Tuvar 28] 9))
                                    (103, Infer_Tapp [] 19))
                                  (39, Infer_Tapp [] 19))
                                (71, Infer_Tapp [] 19))
                              (135, Infer_Tapp [Infer_Tapp [] 52] 6))
                            (7, Infer_Tapp [] 19))
                          (111, Infer_Tapp [] 8))
                        (47,
                          Infer_Tapp
                            [Infer_Tapp
                                [Infer_Tapp [Infer_Tapp [] 8] 6,
                                  Infer_Tapp
                                    [Infer_Tapp [] 8,
                                      Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 36] 6] 9] 6]
                                    9]
                                9]
                            6))
                      (79, Infer_Tapp [] 19))
                    (143, Infer_Tapp [] 19))
                  (15, Infer_Tapp [] 49))
                (95, Infer_Tapp [] 8))
              (159, Infer_Tapp [Infer_Tapp [Infer_Tuvar 158] 6, Infer_Tapp [] 19] 4))
            (31, Infer_Tapp [] 19))
          (63, Infer_Tapp [Infer_Tuvar 66, Infer_Tuvar 67] 9))
        (127, Infer_Tapp [] 19),
    next_id := 53 }

/- HOL4: <pretty text omitted: 166143 term nodes> -/
def repl_input_ast_types : inf_env × Nat :=
  ({
      inf_v :=
        «namespace».Bind
          [(implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_sum"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 17, Infer_Tapp [] 19] 4]
                    4]
                4),
            (implode (lit "pp_ordering"), 0, Infer_Tapp [Infer_Tapp [] 16, Infer_Tapp [] 19] 4),
            (implode (lit "pp_option"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_word64"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 19] 4),
            (implode (lit "pp_word8"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 19] 4),
            (implode (lit "pp_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 19] 4),
            (implode (lit "pp_fun"), 0, Infer_Tapp [] 19),
            (implode (lit "pp_word8array"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_array"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_ref"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
            (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
            (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
            (implode (lit "pp_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_vector"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_unit"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_exn"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "!"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tvar_db 0] 4),
            (implode (lit ":="), 1,
              Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4),
            (implode (lit "compare"), 1,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4] 4),
            (implode (lit "^"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
            (implode (lit "<>"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4),
            (implode (lit "="), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "@"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0] 6,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                4),
            (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit ">="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit ">"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "mod"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "div"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "*"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "-"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "+"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "repeat"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4),
            (implode (lit "append"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
            (implode (lit "least"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4, Infer_Tapp [] 5] 4),
            (implode (lit "owhile"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                      Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                    4]
                4),
            (implode (lit "while"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4]
                    4]
                4),
            (implode (lit "pre"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit "abs_diff"), 0,
              Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "funpow"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                  Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4]
                4),
            (implode (lit "odd"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "even"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "max"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "min"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0,
              Infer_Tapp
                [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4] 4),
            (implode (lit "update"), 2,
              Infer_Tapp
                [Infer_Tvar_db 0,
                  Infer_Tapp
                    [Infer_Tvar_db 1,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                          Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4]
                        4]
                    4]
                4),
            (implode (lit "const"), 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4),
            (implode (lit "flip"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "id"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4),
            (implode (lit "o"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 4]
                    4]
                4),
            (implode (lit "uncurry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4]
                4),
            (implode (lit "curry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "snd"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 1] 4),
            (implode (lit "fst"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 0] 4)]
          [(implode (lit "SocketIO"),
              «namespace».Bind
                [(implode (lit "poll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 5] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6] 15] 4]
                      4),
                  (implode (lit "pollNval"), 0, Infer_Tapp [] 5), (implode (lit "pollHup"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollErr"), 0, Infer_Tapp [] 5), (implode (lit "pollOut"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollIn"), 0, Infer_Tapp [] 5),
                  (implode (lit "setSendBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "setRecvBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSendTo"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 33,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "rawSend"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "rawRecv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "rawBind"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "ifMtu"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "ifIndex"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSocket"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 33] 4),
                  (implode (lit "rawSocketSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4),
                  (implode (lit "close"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 9] 4),
                  (implode (lit "send"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "recv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "accept"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 33] 4),
                  (implode (lit "listen"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 33] 4),
                  (implode (lit "listenSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4] 4)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "toPrettyString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "str_tree_to_strings"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputSexp"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 29] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 15] 4),
                  (implode (lit "parse"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 9,
                            Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 2] 6] 9]
                          17]
                      4),
                  (implode (lit "pp_str_tree"), 0, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_sexp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 19] 4)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "foldTokens"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                Infer_Tapp
                                  [Infer_Tapp
                                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4]
                                      4,
                                    Infer_Tapp
                                      [Infer_Tvar_db 1,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "foldLines"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                              4]
                          4]
                      4),
                  (implode (lit "foldChars"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFrom"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8] 15,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFile"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllFrom"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputAll"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 8] 4),
                  (implode (lit "inputLinesStdIn"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "inputLinesFile"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6] 15] 4]
                      4),
                  (implode (lit "inputLines"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputLineTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputLine"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputLineWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "input1"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "peekChar"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "input"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 28,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "closeIn"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 9] 4),
                  (implode (lit "openIn"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 28] 4),
                  (implode (lit "openInSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4] 4),
                  (implode (lit "openStdIn"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 28] 4),
                  (implode (lit "openStdInSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4),
                  (implode (lit "outputFile"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "closeOut"), 0, Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [] 9] 4),
                  (implode (lit "openOut"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 27] 4),
                  (implode (lit "print_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 9] 4),
                  (implode (lit "print_err"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "output"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "output1"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "stdErr"), 0, Infer_Tapp [] 27), (implode (lit "stdOut"), 0, Infer_Tapp [] 27)]
                []),
            (implode (lit "Marshalling"),
              «namespace».Bind
                [(implode (lit "w22n"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "n2w2"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4)]
                []),
            (implode (lit "Double"),
              «namespace».Bind
                [(implode (lit "pp_double"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 19] 4),
                  (implode (lit "poszero64"), 0, Infer_Tapp [] 14), (implode (lit "posmin64"), 0, Infer_Tapp [] 14),
                  (implode (lit "neginf64"), 0, Infer_Tapp [] 14), (implode (lit "posinf64"), 0, Infer_Tapp [] 14),
                  (implode (lit "ffloat_ulp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "twicemaxulp"), 0, Infer_Tapp [] 14), (implode (lit "maxulp"), 0, Infer_Tapp [] 14),
                  (implode (lit "flt_max"), 0, Infer_Tapp [] 14),
                  (implode (lit "float_is_zero"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "float_is_finite"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "fnext_lo"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "fnext_hi"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "construct"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 11,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "sign"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "exponent"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "significand"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "sqrt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "fma"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 14,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "ln"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "pow"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 14] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 8] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 14] 15] 4),
                  (implode (lit "toWord"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "fromWord"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4)]
                []),
            (implode (lit "CommandLine"),
              «namespace».Bind
                [(implode (lit "arguments"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "name"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 8] 4),
                  (implode (lit "cline"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4)]
                []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "clear"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 9] 4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25]
                              4]
                          4]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 5] 4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4]
                      4)]
                []),
            (implode (lit "Set"),
              «namespace».Bind
                [(implode (lit "insert"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "empty"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0] 24]
                      4),
                  (implode (lit "fold"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "size"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "map"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "translate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 1] 24] 4]
                          4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "compare"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 16] 4]
                      4),
                  (implode (lit "isSubset"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "union"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "delete"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "singleton"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4)]
                []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "compare"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "filter"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                          4]
                      4),
                  (implode (lit "filterWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "exists"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmap"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmapBy"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4]
                      4),
                  (implode (lit "fromList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "mapWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23]
                          4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "foldrWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 2] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tvar_db 2,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tvar_db 2] 4]
                          4]
                      4),
                  (implode (lit "unionWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4]
                      4),
                  (implode (lit "unionWith"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                              4]
                          4]
                      4),
                  (implode (lit "union"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "singleton"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                      4),
                  (implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "member"), 2,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "diff"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4)]
                []),
            (implode (lit "Array"),
              «namespace».Bind
                [(implode (lit "updateResize"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                              4]
                          4]
                      4),
                  (implode (lit "lookup"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 0, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "modifyi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "modify"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "appi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "copyVec"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "copy"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                      4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "copyVecSlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copySlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 5] 4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "arrayEmpty"), 1, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "array"), 1,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4] 4)]
                []),
            (implode (lit "Word8Array"),
              «namespace».Bind
                [(implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 9] 15]
                          4]
                      4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "copyVec"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copy"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "updateBit"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "update"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 0, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4),
                  (implode (lit "subBit"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "array"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 13] 4] 4)]
                []),
            (implode (lit "Word8"),
              «namespace».Bind
                [(implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "fromChar"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 12] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4)]
                []),
            (implode (lit "Word64"),
              «namespace».Bind
                [(implode (lit "concatAll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 12,
                        Infer_Tapp
                          [Infer_Tapp [] 12,
                            Infer_Tapp
                              [Infer_Tapp [] 12,
                                Infer_Tapp
                                  [Infer_Tapp [] 12,
                                    Infer_Tapp
                                      [Infer_Tapp [] 12,
                                        Infer_Tapp
                                          [Infer_Tapp [] 12,
                                            Infer_Tapp
                                              [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 11] 4] 4]
                                          4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 11] 4)]
                []),
            (implode (lit "Char"),
              «namespace».Bind
                [(implode (lit "contains"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "some"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "fromByte"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 2] 4),
                  (implode (lit "isAlphaNum"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isAlpha"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isDigit"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isUpper"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isLower"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isSpace"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "chr"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4),
                  (implode (lit "ord"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 5] 4)]
                []),
            (implode (lit "Rat"),
              «namespace».Bind
                [(implode (lit "is_int"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4),
                  (implode (lit "ceiling"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "denominator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "numerator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "pp_rat"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 19] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 8] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "inv"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "max"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "min"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 16] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 21] 4)]
                []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "pp_default_type"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_pp_data"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_app_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "unprintable"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "failure_message"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "val_hidden_type"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "app_block"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "spaced_block"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "tuple"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "token"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "no_parens"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "toAppList"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [Infer_Tapp [] 8] 18] 4)]
                []),
            (implode (lit "Int"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "gcd"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "fromNatString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4),
                  (implode (lit "int_to_string"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "rem"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "quot"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "mod"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "div"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4)]
                []),
            (implode (lit "Pair"),
              «namespace».Bind
                [(implode (lit "compare"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 3, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9, Infer_Tapp [] 16] 4]
                              4]
                          4]
                      4),
                  (implode (lit "toString"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 8] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 8] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 8] 4]
                          4]
                      4),
                  (implode (lit "map"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 3] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9]
                              4]
                          4]
                      4)]
                []),
            (implode (lit "Bool"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 1] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 8] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "String"),
              «namespace».Bind
                [(implode (lit "escape_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "escape_str"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4),
                  (implode (lit "char_escape_seq"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "collate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4]
                      4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "isPrefix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSuffix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4] 4]
                      4),
                  (implode (lit "fields"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "tokens"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "split"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 9] 4]
                      4),
                  (implode (lit "translate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 2] 4, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4]
                      4),
                  (implode (lit "str"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "concatWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "extract"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 15, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "^"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "strcat"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "concat"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "size"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                  (implode (lit "explode"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                  (implode (lit "implode"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 2] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                [(implode (lit "Fast"),
                    «namespace».Bind
                      [(implode (lit "compare"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                        (implode (lit ">="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit ">"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                      [])]),
            (implode (lit "Vector"),
              «namespace».Bind
                [(implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1] 10]
                          4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4, Infer_Tapp [Infer_Tvar_db 1] 10] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                      4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 5] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4)]
                []),
            (implode (lit "Alist"),
              «namespace».Bind
                [(implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6] 4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 9] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4)]
                []),
            (implode (lit "List"),
              «namespace».Bind
                [(implode (lit "sort"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "split"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "splitAtPki"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                          4]
                      4),
                  (implode (lit "front"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "isPrefix"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all_distinct"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4),
                  (implode (lit "pad_left"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "pad_right"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "unzip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9]
                      4),
                  (implode (lit "sum"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "zip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4]
                      4),
                  (implode (lit "genlist"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "snoc"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "partition"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "intersperse"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "cmp"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "dropUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "takeUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "drop"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "take"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "nth"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "getItem"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 6] 9] 15]
                      4),
                  (implode (lit "last"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "tl"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "hd"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "@"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "flatRev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "filterRev"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "mapRev"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "rev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "Option"),
              «namespace».Bind
                [(implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "map2"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [Infer_Tvar_db 2] 15] 4]
                          4]
                      4),
                  (implode (lit "isNone"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "composePartial"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "compose"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "join"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4),
                  (implode (lit "valOf"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tvar_db 0] 4),
                  (implode (lit "isSome"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "getOpt"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4)]
                []),
            (implode (lit "Runtime"),
              «namespace».Bind
                [(implode (lit "ptrEq"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "customFFI"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "assert"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "abort"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "exit"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
                  (implode (lit "debugMsg"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "fail"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "fullGC"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4)]
                [])],
      inf_c :=
        «namespace».Bind
          [(implode (lit "Dopen"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6], 52),
            (implode (lit "Denv"), [], [Tapp [] 8], 52),
            (implode (lit "Dlocal"), [], [Tapp [Tapp [] 52] 6, Tapp [Tapp [] 52] 6], 52),
            (implode (lit "Dmod"), [], [Tapp [] 8, Tapp [Tapp [] 52] 6], 52),
            (implode (lit "Dexn"), [], [Tapp [] 49, Tapp [] 8, Tapp [Tapp [] 36] 6], 52),
            (implode (lit "Dtabbrev"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6, Tapp [] 8, Tapp [] 36], 52),
            (implode (lit "Dtype"), [],
              [Tapp [] 49,
                Tapp [Tapp [Tapp [Tapp [] 8] 6, Tapp [Tapp [] 8, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 36] 6] 9] 6] 9] 9]
                  6],
              52),
            (implode (lit "Dletrec"), [], [Tapp [] 49, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6],
              52),
            (implode (lit "Dlet"), [], [Tapp [] 49, Tapp [] 37, Tapp [] 51], 52),
            (implode (lit "Assert"), [], [Tapp [] 51, Tapp [] 50], 51),
            (implode (lit "Open"), [], [Tapp [Tapp [] 8] 6, Tapp [] 51], 51),
            (implode (lit "Lannot"), [], [Tapp [] 51, Tapp [] 49], 51),
            (implode (lit "Tannot"), [], [Tapp [] 51, Tapp [] 36], 51),
            (implode (lit "Letrec"), [], [Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6, Tapp [] 51], 51),
            (implode (lit "Let"), [], [Tapp [Tapp [] 8] 15, Tapp [] 51, Tapp [] 51], 51),
            (implode (lit "Mat"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
            (implode (lit "If"), [], [Tapp [] 51, Tapp [] 51, Tapp [] 51], 51),
            (implode (lit "Log"), [], [Tapp [] 38, Tapp [] 51, Tapp [] 51], 51),
            (implode (lit "App"), [], [Tapp [] 48, Tapp [Tapp [] 51] 6], 51),
            (implode (lit "Fun"), [], [Tapp [] 8, Tapp [] 51], 51),
            (implode (lit "Ident"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 51),
            (implode (lit "Con"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 51] 6], 51),
            (implode (lit "Lit"), [], [Tapp [] 34], 51),
            (implode (lit "Handle"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
            (implode (lit "Raise"), [], [Tapp [] 51], 51), (implode (lit "Lista"), [], [Tapp [] 50], 50),
            (implode (lit "Tuplea"), [], [Tapp [Tapp [] 50] 6], 50),
            (implode (lit "Consa"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 50),
            (implode (lit "Prima"), [], [Tapp [] 41], 50), (implode (lit "Anya"), [], [], 50),
            (implode (lit "Locs"), [], [Tapp [Tapp [] 5, Tapp [] 5] 9, Tapp [Tapp [] 5, Tapp [] 5] 9], 49),
            (implode (lit "Nolocs"), [], [], 49), (implode (lit "Env_id"), [], [], 48),
            (implode (lit "Eval"), [], [], 48), (implode (lit "Ffi"), [], [Tapp [] 8], 48),
            (implode (lit "Configgc"), [], [], 48), (implode (lit "Listappend"), [], [], 48),
            (implode (lit "Thunkop"), [], [Tapp [] 47], 48), (implode (lit "Aw8updatebit_unsafe"), [], [], 48),
            (implode (lit "Aw8subbit_unsafe"), [], [], 48), (implode (lit "Aw8update_unsafe"), [], [], 48),
            (implode (lit "Aw8sub_unsafe"), [], [], 48), (implode (lit "Aupdate_unsafe"), [], [], 48),
            (implode (lit "Asub_unsafe"), [], [], 48), (implode (lit "Vsub_unsafe"), [], [], 48),
            (implode (lit "Strsub_unsafe"), [], [], 48), (implode (lit "Aupdate"), [], [], 48),
            (implode (lit "Alength"), [], [], 48), (implode (lit "Asub"), [], [], 48),
            (implode (lit "Aallocfixed"), [], [], 48), (implode (lit "Aallocempty"), [], [], 48),
            (implode (lit "Aalloc"), [], [], 48), (implode (lit "Vlength"), [], [], 48),
            (implode (lit "Vsub"), [], [], 48), (implode (lit "Vfromlist"), [], [], 48),
            (implode (lit "Strcat"), [], [], 48), (implode (lit "Strscanneq"), [], [], 48),
            (implode (lit "Strscaneq"), [], [], 48), (implode (lit "Strlen"), [], [], 48),
            (implode (lit "Strsub"), [], [], 48), (implode (lit "Explode"), [], [], 48),
            (implode (lit "Implode"), [], [], 48), (implode (lit "Xoraw8str_unsafe"), [], [], 48),
            (implode (lit "Copyarrarr"), [], [], 48), (implode (lit "Copyarrvec"), [], [], 48),
            (implode (lit "Copyvecarr"), [], [], 48), (implode (lit "Copyvecvec"), [], [], 48),
            (implode (lit "Copyaw8aw8"), [], [], 48), (implode (lit "Copyaw8str"), [], [], 48),
            (implode (lit "Copystraw8"), [], [], 48), (implode (lit "Copystrstr"), [], [], 48),
            (implode (lit "Aw8updatebit"), [], [], 48), (implode (lit "Aw8subbit"), [], [], 48),
            (implode (lit "Aw8update"), [], [], 48), (implode (lit "Aw8scanneq"), [], [], 48),
            (implode (lit "Aw8scaneq"), [], [], 48), (implode (lit "Aw8length"), [], [], 48),
            (implode (lit "Aw8sub"), [], [], 48), (implode (lit "Aw8alloc"), [], [], 48),
            (implode (lit "Opderef"), [], [], 48), (implode (lit "Opref"), [], [], 48),
            (implode (lit "Opassign"), [], [], 48), (implode (lit "Opapp"), [], [], 48),
            (implode (lit "Test"), [], [Tapp [] 45, Tapp [] 41], 48), (implode (lit "Ptreq"), [], [], 48),
            (implode (lit "Polycompare"), [], [], 48), (implode (lit "Equality"), [], [], 48),
            (implode (lit "Fromto"), [], [Tapp [] 41, Tapp [] 41], 48),
            (implode (lit "Unsafeindextest"), [], [Tapp [] 45], 48),
            (implode (lit "Unsafeindexarith"), [], [Tapp [] 43], 48),
            (implode (lit "Arith"), [], [Tapp [] 43, Tapp [] 41], 48), (implode (lit "Forcethunk"), [], [], 47),
            (implode (lit "Updatethunk"), [], [Tapp [] 46], 47), (implode (lit "Allocthunk"), [], [Tapp [] 46], 47),
            (implode (lit "Notevaluated"), [], [], 46), (implode (lit "Evaluated"), [], [], 46),
            (implode (lit "Altcompare"), [], [Tapp [] 44], 45), (implode (lit "Compare"), [], [Tapp [] 44], 45),
            (implode (lit "Equal_1"), [], [], 45), (implode (lit "Geq"), [], [], 44), (implode (lit "Leq"), [], [], 44),
            (implode (lit "Gt"), [], [], 44), (implode (lit "Lt"), [], [], 44),
            (implode (lit "Shift"), [], [Tapp [] 39], 43), (implode (lit "Fma"), [], [], 43),
            (implode (lit "Sqrt"), [], [], 43), (implode (lit "Absolute"), [], [], 43),
            (implode (lit "Not"), [], [], 43), (implode (lit "Or"), [], [], 43), (implode (lit "Xor"), [], [], 43),
            (implode (lit "And"), [], [], 43), (implode (lit "Neg"), [], [], 43),
            (implode (lit "Mod"), [], [Tapp [] 42], 43), (implode (lit "Div_1"), [], [Tapp [] 42], 43),
            (implode (lit "Mul"), [], [], 43), (implode (lit "Sub"), [], [], 43), (implode (lit "Add"), [], [], 43),
            (implode (lit "Rounddown"), [], [], 42), (implode (lit "Towardszero"), [], [], 42),
            (implode (lit "Float64t"), [], [], 41), (implode (lit "Wordt"), [], [Tapp [] 40], 41),
            (implode (lit "Strt"), [], [], 41), (implode (lit "Chart"), [], [], 41), (implode (lit "Intt"), [], [], 41),
            (implode (lit "Boolt"), [], [], 41), (implode (lit "W64"), [], [], 40), (implode (lit "W8"), [], [], 40),
            (implode (lit "Ror"), [], [], 39), (implode (lit "Asr"), [], [], 39), (implode (lit "Lsr"), [], [], 39),
            (implode (lit "Lsl"), [], [], 39), (implode (lit "Orelse"), [], [], 38),
            (implode (lit "Andalso"), [], [], 38), (implode (lit "Ptannot"), [], [Tapp [] 37, Tapp [] 36], 37),
            (implode (lit "Pas"), [], [Tapp [] 37, Tapp [] 8], 37), (implode (lit "Pref"), [], [Tapp [] 37], 37),
            (implode (lit "Pcon"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 37] 6], 37),
            (implode (lit "Plit"), [], [Tapp [] 34], 37), (implode (lit "Pvar"), [], [Tapp [] 8], 37),
            (implode (lit "Pany"), [], [], 37),
            (implode (lit "Atapp"), [], [Tapp [Tapp [] 36] 6, Tapp [Tapp [] 8, Tapp [] 8] 35], 36),
            (implode (lit "Attup"), [], [Tapp [Tapp [] 36] 6], 36),
            (implode (lit "Atfun"), [], [Tapp [] 36, Tapp [] 36], 36), (implode (lit "Atvar"), [], [Tapp [] 8], 36),
            (implode (lit "Long"), [implode (lit "'m"), implode (lit "'n")],
              [Tvar (implode (lit "'m")), Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35], 35),
            (implode (lit "Short"), [implode (lit "'m"), implode (lit "'n")], [Tvar (implode (lit "'n"))], 35),
            (implode (lit "Float64"), [], [Tapp [] 11], 34), (implode (lit "Word64"), [], [Tapp [] 11], 34),
            (implode (lit "Word8"), [], [Tapp [] 12], 34), (implode (lit "Strlit"), [], [Tapp [] 8], 34),
            (implode (lit "Char"), [], [Tapp [] 2], 34), (implode (lit "Intlit"), [], [Tapp [] 5], 34),
            (implode (lit "Map"), [implode (lit "'a"), implode (lit "'b")],
              [Tapp [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a")), Tapp [] 16] 4] 4,
                Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 22],
              23),
            (implode (lit "Bin"), [implode (lit "'k"), implode (lit "'w")],
              [Tapp [] 5, Tvar (implode (lit "'k")), Tvar (implode (lit "'w")),
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22,
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22],
              22),
            (implode (lit "Tip"), [implode (lit "'k"), implode (lit "'w")], [], 22),
            (implode (lit "Fail"), [], [Tapp [] 8], 3), (implode (lit "Nil"), [implode (lit "'a")], [], 18),
            (implode (lit "Append"), [implode (lit "'a")],
              [Tapp [Tvar (implode (lit "'a"))] 18, Tapp [Tvar (implode (lit "'a"))] 18], 18),
            (implode (lit "List"), [implode (lit "'a")], [Tapp [Tvar (implode (lit "'a"))] 6], 18),
            (implode (lit "Inr"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))], 17),
            (implode (lit "Inl"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], 17),
            (implode (lit "Greater"), [], [], 16), (implode (lit "Equal"), [], [], 16),
            (implode (lit "Less"), [], [], 16),
            (implode (lit "Some"), [implode (lit "'a")], [Tvar (implode (lit "'a"))], 15),
            (implode (lit "None"), [implode (lit "'a")], [], 15),
            (implode (lit "::"), [implode (lit "'a")], [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6],
              6),
            (implode (lit "[]"), [implode (lit "'a")], [], 6), (implode (lit "True"), [], [], 1),
            (implode (lit "False"), [], [], 1), (implode (lit "Subscript"), [], [], 3),
            (implode (lit "Div"), [], [], 3), (implode (lit "Chr"), [], [], 3), (implode (lit "Bind"), [], [], 3)]
          [(implode (lit "SocketIO"),
              «namespace».Bind [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "SocketError"), [], [], 3)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "Grabline"), [], [Tapp [] 30], 30),
                  (implode (lit "Trees"), [], [Tapp [Tapp [] 30] 6], 30), (implode (lit "Str"), [], [Tapp [] 8], 30),
                  (implode (lit "Expr"), [], [Tapp [Tapp [] 29] 6], 29), (implode (lit "Atom"), [], [Tapp [] 8], 29)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "EndOfFile"), [], [], 3),
                  (implode (lit "InvalidFD"), [], [], 3), (implode (lit "BadFileName"), [], [], 3)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []), (implode (lit "Double"), «namespace».Bind [] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []), (implode (lit "Hashtable"), «namespace».Bind [] []),
            (implode (lit "Set"), «namespace».Bind [] []), (implode (lit "Map"), «namespace».Bind [] []),
            (implode (lit "Array"), «namespace».Bind [] []), (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [] []), (implode (lit "Word64"), «namespace».Bind [] []),
            (implode (lit "Char"), «namespace».Bind [] []), (implode (lit "Rat"), «namespace».Bind [] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "Default_type"), [], [], 20),
                  (implode (lit "Pp_data"), [], [Tapp [] 1, Tapp [Tapp [] 8] 18], 19)]
                []),
            (implode (lit "Int"), «namespace».Bind [] []), (implode (lit "Pair"), «namespace».Bind [] []),
            (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"), «namespace».Bind [] [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"), «namespace».Bind [] []), (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"), «namespace».Bind [] []), (implode (lit "Option"), «namespace».Bind [] []),
            (implode (lit "Runtime"), «namespace».Bind [] [])],
      inf_t :=
        «namespace».Bind
          [(implode (lit "dec"), [], Tapp [] 52), (implode (lit "exp"), [], Tapp [] 51),
            (implode (lit "shape_assert"), [], Tapp [] 50), (implode (lit "locs"), [], Tapp [] 49),
            (implode (lit "op"), [], Tapp [] 48), (implode (lit "thunk_op"), [], Tapp [] 47),
            (implode (lit "thunk_mode"), [], Tapp [] 46), (implode (lit "test"), [], Tapp [] 45),
            (implode (lit "opb"), [], Tapp [] 44), (implode (lit "arith"), [], Tapp [] 43),
            (implode (lit "div_round"), [], Tapp [] 42), (implode (lit "prim_type"), [], Tapp [] 41),
            (implode (lit "word_size"), [], Tapp [] 40), (implode (lit "shift"), [], Tapp [] 39),
            (implode (lit "lop"), [], Tapp [] 38), (implode (lit "pat"), [], Tapp [] 37),
            (implode (lit "ast_t"), [], Tapp [] 36),
            (implode (lit "id"), [implode (lit "'m"), implode (lit "'n")],
              Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35),
            (implode (lit "lit"), [], Tapp [] 34),
            (implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "balanced_map"), [implode (lit "'k"), implode (lit "'w")],
              Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22),
            (implode (lit "byte_array"), [], Tapp [] 13), (implode (lit "byte"), [], Tapp [] 12),
            (implode (lit "rat"), [], Tapp [] 21),
            (implode (lit "app_list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 18),
            (implode (lit "sum"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 17),
            (implode (lit "ordering"), [], Tapp [] 16),
            (implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15),
            (implode (lit "word8array"), [], Tapp [] 13), (implode (lit "word8"), [], Tapp [] 12),
            (implode (lit "word64"), [], Tapp [] 11),
            (implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10),
            (implode (lit "unit"), [], Tapp [] 9), (implode (lit "string"), [], Tapp [] 8),
            (implode (lit "ref"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 7),
            (implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6),
            (implode (lit "int"), [], Tapp [] 5), (implode (lit "exn"), [], Tapp [] 3),
            (implode (lit "double"), [], Tapp [] 14), (implode (lit "char"), [], Tapp [] 2),
            (implode (lit "bool"), [], Tapp [] 1),
            (implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
          [(implode (lit "SocketIO"), «namespace».Bind [(implode (lit "socket"), [], Tapp [] 33)] []),
            (implode (lit "Sexp"),
              «namespace».Bind [(implode (lit "str_tree"), [], Tapp [] 30), (implode (lit "sexp"), [], Tapp [] 29)] []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "instream"), [], Tapp [] 28), (implode (lit "outstream"), [], Tapp [] 27),
                  (implode (lit "raw_instream"), [], Tapp [] 26)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []),
            (implode (lit "Double"), «namespace».Bind [(implode (lit "double"), [], Tapp [] 14)] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "hashtable"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 25)]
                []),
            (implode (lit "Set"),
              «namespace».Bind [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24)] []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23)]
                []),
            (implode (lit "Array"),
              «namespace».Bind [(implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)] []),
            (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 12)] []),
            (implode (lit "Word64"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 11)] []),
            (implode (lit "Char"), «namespace».Bind [(implode (lit "char"), [], Tapp [] 2)] []),
            (implode (lit "Rat"), «namespace».Bind [(implode (lit "rat"), [], Tapp [] 21)] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "default_type"), [], Tapp [] 20), (implode (lit "pp_data"), [], Tapp [] 19)] []),
            (implode (lit "Int"), «namespace».Bind [(implode (lit "int"), [], Tapp [] 5)] []),
            (implode (lit "Pair"), «namespace».Bind [] []), (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"),
              «namespace».Bind [(implode (lit "string"), [], Tapp [] 8)]
                [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"),
              «namespace».Bind [(implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10)]
                []),
            (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"),
              «namespace».Bind [(implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6)] []),
            (implode (lit "Option"),
              «namespace».Bind [(implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15)]
                []),
            (implode (lit "Runtime"), «namespace».Bind [(implode (lit "unit"), [], Tapp [] 9)] [])] },
    53)

/- HOL4: input_ast_pp_tenv = ienv_to_tenv input_ast_pp_ienv -/
def input_ast_pp_tenv : type_env := ienv_to_tenv input_ast_pp_ienv

/- HOL4: <pretty text omitted: 170851 term nodes> -/
def repl_input_ast_module_types : inf_env × Nat :=
  ({
      inf_v :=
        «namespace».Bind
          [(implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_sum"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 17, Infer_Tapp [] 19] 4]
                    4]
                4),
            (implode (lit "pp_ordering"), 0, Infer_Tapp [Infer_Tapp [] 16, Infer_Tapp [] 19] 4),
            (implode (lit "pp_option"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_word64"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 19] 4),
            (implode (lit "pp_word8"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 19] 4),
            (implode (lit "pp_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 19] 4),
            (implode (lit "pp_fun"), 0, Infer_Tapp [] 19),
            (implode (lit "pp_word8array"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_array"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_ref"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
            (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
            (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
            (implode (lit "pp_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_vector"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_unit"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_exn"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "!"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tvar_db 0] 4),
            (implode (lit ":="), 1,
              Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4),
            (implode (lit "compare"), 1,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4] 4),
            (implode (lit "^"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
            (implode (lit "<>"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4),
            (implode (lit "="), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "@"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0] 6,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                4),
            (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit ">="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit ">"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "mod"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "div"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "*"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "-"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "+"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "repeat"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4),
            (implode (lit "append"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
            (implode (lit "least"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4, Infer_Tapp [] 5] 4),
            (implode (lit "owhile"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                      Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                    4]
                4),
            (implode (lit "while"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4]
                    4]
                4),
            (implode (lit "pre"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit "abs_diff"), 0,
              Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "funpow"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                  Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4]
                4),
            (implode (lit "odd"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "even"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "max"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "min"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0,
              Infer_Tapp
                [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4] 4),
            (implode (lit "update"), 2,
              Infer_Tapp
                [Infer_Tvar_db 0,
                  Infer_Tapp
                    [Infer_Tvar_db 1,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                          Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4]
                        4]
                    4]
                4),
            (implode (lit "const"), 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4),
            (implode (lit "flip"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "id"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4),
            (implode (lit "o"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 4]
                    4]
                4),
            (implode (lit "uncurry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4]
                4),
            (implode (lit "curry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "snd"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 1] 4),
            (implode (lit "fst"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 0] 4)]
          [(implode (lit "Ast"),
              «namespace».Bind
                [(implode (lit "pp_dec"), 0, Infer_Tapp [Infer_Tapp [] 52, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_exp"), 0, Infer_Tapp [Infer_Tapp [] 51, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_shape_assert"), 0, Infer_Tapp [Infer_Tapp [] 50, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_locs"), 0, Infer_Tapp [Infer_Tapp [] 49, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_op"), 0, Infer_Tapp [Infer_Tapp [] 48, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_thunk_op"), 0, Infer_Tapp [Infer_Tapp [] 47, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_thunk_mode"), 0, Infer_Tapp [Infer_Tapp [] 46, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_test"), 0, Infer_Tapp [Infer_Tapp [] 45, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_opb"), 0, Infer_Tapp [Infer_Tapp [] 44, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_arith"), 0, Infer_Tapp [Infer_Tapp [] 43, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_div_round"), 0, Infer_Tapp [Infer_Tapp [] 42, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_prim_type"), 0, Infer_Tapp [Infer_Tapp [] 41, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_word_size"), 0, Infer_Tapp [Infer_Tapp [] 40, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_shift"), 0, Infer_Tapp [Infer_Tapp [] 39, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_lop"), 0, Infer_Tapp [Infer_Tapp [] 38, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_pat"), 0, Infer_Tapp [Infer_Tapp [] 37, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_ast_t"), 0, Infer_Tapp [Infer_Tapp [] 36, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_id"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 35, Infer_Tapp [] 19] 4]
                          4]
                      4),
                  (implode (lit "pp_lit"), 0, Infer_Tapp [Infer_Tapp [] 34, Infer_Tapp [] 19] 4)]
                []),
            (implode (lit "SocketIO"),
              «namespace».Bind
                [(implode (lit "poll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 5] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6] 15] 4]
                      4),
                  (implode (lit "pollNval"), 0, Infer_Tapp [] 5), (implode (lit "pollHup"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollErr"), 0, Infer_Tapp [] 5), (implode (lit "pollOut"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollIn"), 0, Infer_Tapp [] 5),
                  (implode (lit "setSendBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "setRecvBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSendTo"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 33,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "rawSend"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "rawRecv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "rawBind"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "ifMtu"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "ifIndex"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSocket"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 33] 4),
                  (implode (lit "rawSocketSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4),
                  (implode (lit "close"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 9] 4),
                  (implode (lit "send"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "recv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "accept"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 33] 4),
                  (implode (lit "listen"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 33] 4),
                  (implode (lit "listenSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4] 4)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "toPrettyString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "str_tree_to_strings"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputSexp"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 29] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 15] 4),
                  (implode (lit "parse"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 9,
                            Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 2] 6] 9]
                          17]
                      4),
                  (implode (lit "pp_str_tree"), 0, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_sexp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 19] 4)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "foldTokens"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                Infer_Tapp
                                  [Infer_Tapp
                                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4]
                                      4,
                                    Infer_Tapp
                                      [Infer_Tvar_db 1,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "foldLines"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                              4]
                          4]
                      4),
                  (implode (lit "foldChars"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFrom"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8] 15,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFile"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllFrom"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputAll"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 8] 4),
                  (implode (lit "inputLinesStdIn"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "inputLinesFile"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6] 15] 4]
                      4),
                  (implode (lit "inputLines"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputLineTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputLine"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputLineWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "input1"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "peekChar"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "input"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 28,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "closeIn"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 9] 4),
                  (implode (lit "openIn"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 28] 4),
                  (implode (lit "openInSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4] 4),
                  (implode (lit "openStdIn"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 28] 4),
                  (implode (lit "openStdInSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4),
                  (implode (lit "outputFile"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "closeOut"), 0, Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [] 9] 4),
                  (implode (lit "openOut"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 27] 4),
                  (implode (lit "print_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 9] 4),
                  (implode (lit "print_err"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "output"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "output1"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "stdErr"), 0, Infer_Tapp [] 27), (implode (lit "stdOut"), 0, Infer_Tapp [] 27)]
                []),
            (implode (lit "Marshalling"),
              «namespace».Bind
                [(implode (lit "w22n"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "n2w2"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4)]
                []),
            (implode (lit "Double"),
              «namespace».Bind
                [(implode (lit "pp_double"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 19] 4),
                  (implode (lit "poszero64"), 0, Infer_Tapp [] 14), (implode (lit "posmin64"), 0, Infer_Tapp [] 14),
                  (implode (lit "neginf64"), 0, Infer_Tapp [] 14), (implode (lit "posinf64"), 0, Infer_Tapp [] 14),
                  (implode (lit "ffloat_ulp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "twicemaxulp"), 0, Infer_Tapp [] 14), (implode (lit "maxulp"), 0, Infer_Tapp [] 14),
                  (implode (lit "flt_max"), 0, Infer_Tapp [] 14),
                  (implode (lit "float_is_zero"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "float_is_finite"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "fnext_lo"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "fnext_hi"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "construct"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 11,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "sign"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "exponent"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "significand"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "sqrt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "fma"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 14,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "ln"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "pow"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 14] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 8] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 14] 15] 4),
                  (implode (lit "toWord"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "fromWord"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4)]
                []),
            (implode (lit "CommandLine"),
              «namespace».Bind
                [(implode (lit "arguments"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "name"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 8] 4),
                  (implode (lit "cline"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4)]
                []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "clear"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 9] 4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25]
                              4]
                          4]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 5] 4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4]
                      4)]
                []),
            (implode (lit "Set"),
              «namespace».Bind
                [(implode (lit "insert"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "empty"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0] 24]
                      4),
                  (implode (lit "fold"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "size"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "map"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "translate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 1] 24] 4]
                          4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "compare"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 16] 4]
                      4),
                  (implode (lit "isSubset"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "union"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "delete"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "singleton"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4)]
                []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "compare"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "filter"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                          4]
                      4),
                  (implode (lit "filterWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "exists"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmap"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmapBy"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4]
                      4),
                  (implode (lit "fromList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "mapWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23]
                          4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "foldrWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 2] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tvar_db 2,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tvar_db 2] 4]
                          4]
                      4),
                  (implode (lit "unionWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4]
                      4),
                  (implode (lit "unionWith"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                              4]
                          4]
                      4),
                  (implode (lit "union"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "singleton"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                      4),
                  (implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "member"), 2,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "diff"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4)]
                []),
            (implode (lit "Array"),
              «namespace».Bind
                [(implode (lit "updateResize"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                              4]
                          4]
                      4),
                  (implode (lit "lookup"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 0, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "modifyi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "modify"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "appi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "copyVec"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "copy"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                      4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "copyVecSlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copySlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 5] 4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "arrayEmpty"), 1, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "array"), 1,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4] 4)]
                []),
            (implode (lit "Word8Array"),
              «namespace».Bind
                [(implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 9] 15]
                          4]
                      4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "copyVec"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copy"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "updateBit"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "update"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 0, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4),
                  (implode (lit "subBit"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "array"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 13] 4] 4)]
                []),
            (implode (lit "Word8"),
              «namespace».Bind
                [(implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "fromChar"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 12] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4)]
                []),
            (implode (lit "Word64"),
              «namespace».Bind
                [(implode (lit "concatAll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 12,
                        Infer_Tapp
                          [Infer_Tapp [] 12,
                            Infer_Tapp
                              [Infer_Tapp [] 12,
                                Infer_Tapp
                                  [Infer_Tapp [] 12,
                                    Infer_Tapp
                                      [Infer_Tapp [] 12,
                                        Infer_Tapp
                                          [Infer_Tapp [] 12,
                                            Infer_Tapp
                                              [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 11] 4] 4]
                                          4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 11] 4)]
                []),
            (implode (lit "Char"),
              «namespace».Bind
                [(implode (lit "contains"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "some"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "fromByte"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 2] 4),
                  (implode (lit "isAlphaNum"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isAlpha"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isDigit"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isUpper"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isLower"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isSpace"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "chr"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4),
                  (implode (lit "ord"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 5] 4)]
                []),
            (implode (lit "Rat"),
              «namespace».Bind
                [(implode (lit "is_int"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4),
                  (implode (lit "ceiling"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "denominator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "numerator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "pp_rat"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 19] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 8] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "inv"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "max"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "min"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 16] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 21] 4)]
                []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "pp_default_type"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_pp_data"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_app_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "unprintable"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "failure_message"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "val_hidden_type"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "app_block"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "spaced_block"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "tuple"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "token"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "no_parens"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "toAppList"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [Infer_Tapp [] 8] 18] 4)]
                []),
            (implode (lit "Int"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "gcd"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "fromNatString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4),
                  (implode (lit "int_to_string"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "rem"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "quot"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "mod"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "div"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4)]
                []),
            (implode (lit "Pair"),
              «namespace».Bind
                [(implode (lit "compare"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 3, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9, Infer_Tapp [] 16] 4]
                              4]
                          4]
                      4),
                  (implode (lit "toString"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 8] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 8] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 8] 4]
                          4]
                      4),
                  (implode (lit "map"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 3] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9]
                              4]
                          4]
                      4)]
                []),
            (implode (lit "Bool"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 1] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 8] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "String"),
              «namespace».Bind
                [(implode (lit "escape_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "escape_str"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4),
                  (implode (lit "char_escape_seq"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "collate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4]
                      4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "isPrefix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSuffix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4] 4]
                      4),
                  (implode (lit "fields"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "tokens"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "split"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 9] 4]
                      4),
                  (implode (lit "translate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 2] 4, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4]
                      4),
                  (implode (lit "str"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "concatWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "extract"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 15, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "^"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "strcat"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "concat"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "size"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                  (implode (lit "explode"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                  (implode (lit "implode"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 2] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                [(implode (lit "Fast"),
                    «namespace».Bind
                      [(implode (lit "compare"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                        (implode (lit ">="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit ">"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                      [])]),
            (implode (lit "Vector"),
              «namespace».Bind
                [(implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1] 10]
                          4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4, Infer_Tapp [Infer_Tvar_db 1] 10] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                      4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 5] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4)]
                []),
            (implode (lit "Alist"),
              «namespace».Bind
                [(implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6] 4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 9] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4)]
                []),
            (implode (lit "List"),
              «namespace».Bind
                [(implode (lit "sort"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "split"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "splitAtPki"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                          4]
                      4),
                  (implode (lit "front"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "isPrefix"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all_distinct"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4),
                  (implode (lit "pad_left"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "pad_right"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "unzip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9]
                      4),
                  (implode (lit "sum"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "zip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4]
                      4),
                  (implode (lit "genlist"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "snoc"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "partition"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "intersperse"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "cmp"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "dropUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "takeUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "drop"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "take"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "nth"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "getItem"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 6] 9] 15]
                      4),
                  (implode (lit "last"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "tl"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "hd"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "@"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "flatRev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "filterRev"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "mapRev"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "rev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "Option"),
              «namespace».Bind
                [(implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "map2"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [Infer_Tvar_db 2] 15] 4]
                          4]
                      4),
                  (implode (lit "isNone"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "composePartial"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "compose"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "join"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4),
                  (implode (lit "valOf"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tvar_db 0] 4),
                  (implode (lit "isSome"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "getOpt"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4)]
                []),
            (implode (lit "Runtime"),
              «namespace».Bind
                [(implode (lit "ptrEq"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "customFFI"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "assert"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "abort"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "exit"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
                  (implode (lit "debugMsg"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "fail"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "fullGC"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4)]
                [])],
      inf_c :=
        «namespace».Bind
          [(implode (lit "Map"), [implode (lit "'a"), implode (lit "'b")],
              [Tapp [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a")), Tapp [] 16] 4] 4,
                Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 22],
              23),
            (implode (lit "Bin"), [implode (lit "'k"), implode (lit "'w")],
              [Tapp [] 5, Tvar (implode (lit "'k")), Tvar (implode (lit "'w")),
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22,
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22],
              22),
            (implode (lit "Tip"), [implode (lit "'k"), implode (lit "'w")], [], 22),
            (implode (lit "Fail"), [], [Tapp [] 8], 3), (implode (lit "Nil"), [implode (lit "'a")], [], 18),
            (implode (lit "Append"), [implode (lit "'a")],
              [Tapp [Tvar (implode (lit "'a"))] 18, Tapp [Tvar (implode (lit "'a"))] 18], 18),
            (implode (lit "List"), [implode (lit "'a")], [Tapp [Tvar (implode (lit "'a"))] 6], 18),
            (implode (lit "Inr"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))], 17),
            (implode (lit "Inl"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], 17),
            (implode (lit "Greater"), [], [], 16), (implode (lit "Equal"), [], [], 16),
            (implode (lit "Less"), [], [], 16),
            (implode (lit "Some"), [implode (lit "'a")], [Tvar (implode (lit "'a"))], 15),
            (implode (lit "None"), [implode (lit "'a")], [], 15),
            (implode (lit "::"), [implode (lit "'a")], [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6],
              6),
            (implode (lit "[]"), [implode (lit "'a")], [], 6), (implode (lit "True"), [], [], 1),
            (implode (lit "False"), [], [], 1), (implode (lit "Subscript"), [], [], 3),
            (implode (lit "Div"), [], [], 3), (implode (lit "Chr"), [], [], 3), (implode (lit "Bind"), [], [], 3)]
          [(implode (lit "Ast"),
              «namespace».Bind
                [(implode (lit "Dopen"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6], 52),
                  (implode (lit "Denv"), [], [Tapp [] 8], 52),
                  (implode (lit "Dlocal"), [], [Tapp [Tapp [] 52] 6, Tapp [Tapp [] 52] 6], 52),
                  (implode (lit "Dmod"), [], [Tapp [] 8, Tapp [Tapp [] 52] 6], 52),
                  (implode (lit "Dexn"), [], [Tapp [] 49, Tapp [] 8, Tapp [Tapp [] 36] 6], 52),
                  (implode (lit "Dtabbrev"), [], [Tapp [] 49, Tapp [Tapp [] 8] 6, Tapp [] 8, Tapp [] 36], 52),
                  (implode (lit "Dtype"), [],
                    [Tapp [] 49,
                      Tapp
                        [Tapp [Tapp [Tapp [] 8] 6, Tapp [Tapp [] 8, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 36] 6] 9] 6] 9]
                            9]
                        6],
                    52),
                  (implode (lit "Dletrec"), [],
                    [Tapp [] 49, Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6], 52),
                  (implode (lit "Dlet"), [], [Tapp [] 49, Tapp [] 37, Tapp [] 51], 52),
                  (implode (lit "Assert"), [], [Tapp [] 51, Tapp [] 50], 51),
                  (implode (lit "Open"), [], [Tapp [Tapp [] 8] 6, Tapp [] 51], 51),
                  (implode (lit "Lannot"), [], [Tapp [] 51, Tapp [] 49], 51),
                  (implode (lit "Tannot"), [], [Tapp [] 51, Tapp [] 36], 51),
                  (implode (lit "Letrec"), [],
                    [Tapp [Tapp [Tapp [] 8, Tapp [Tapp [] 8, Tapp [] 51] 9] 9] 6, Tapp [] 51], 51),
                  (implode (lit "Let"), [], [Tapp [Tapp [] 8] 15, Tapp [] 51, Tapp [] 51], 51),
                  (implode (lit "Mat"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
                  (implode (lit "If"), [], [Tapp [] 51, Tapp [] 51, Tapp [] 51], 51),
                  (implode (lit "Log"), [], [Tapp [] 38, Tapp [] 51, Tapp [] 51], 51),
                  (implode (lit "App"), [], [Tapp [] 48, Tapp [Tapp [] 51] 6], 51),
                  (implode (lit "Fun"), [], [Tapp [] 8, Tapp [] 51], 51),
                  (implode (lit "Ident"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 51),
                  (implode (lit "Con"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 51] 6], 51),
                  (implode (lit "Lit"), [], [Tapp [] 34], 51),
                  (implode (lit "Handle"), [], [Tapp [] 51, Tapp [Tapp [Tapp [] 37, Tapp [] 51] 9] 6], 51),
                  (implode (lit "Raise"), [], [Tapp [] 51], 51), (implode (lit "Lista"), [], [Tapp [] 50], 50),
                  (implode (lit "Tuplea"), [], [Tapp [Tapp [] 50] 6], 50),
                  (implode (lit "Consa"), [], [Tapp [Tapp [] 8, Tapp [] 8] 35], 50),
                  (implode (lit "Prima"), [], [Tapp [] 41], 50), (implode (lit "Anya"), [], [], 50),
                  (implode (lit "Locs"), [], [Tapp [Tapp [] 5, Tapp [] 5] 9, Tapp [Tapp [] 5, Tapp [] 5] 9], 49),
                  (implode (lit "Nolocs"), [], [], 49), (implode (lit "Env_id"), [], [], 48),
                  (implode (lit "Eval"), [], [], 48), (implode (lit "Ffi"), [], [Tapp [] 8], 48),
                  (implode (lit "Configgc"), [], [], 48), (implode (lit "Listappend"), [], [], 48),
                  (implode (lit "Thunkop"), [], [Tapp [] 47], 48), (implode (lit "Aw8updatebit_unsafe"), [], [], 48),
                  (implode (lit "Aw8subbit_unsafe"), [], [], 48), (implode (lit "Aw8update_unsafe"), [], [], 48),
                  (implode (lit "Aw8sub_unsafe"), [], [], 48), (implode (lit "Aupdate_unsafe"), [], [], 48),
                  (implode (lit "Asub_unsafe"), [], [], 48), (implode (lit "Vsub_unsafe"), [], [], 48),
                  (implode (lit "Strsub_unsafe"), [], [], 48), (implode (lit "Aupdate"), [], [], 48),
                  (implode (lit "Alength"), [], [], 48), (implode (lit "Asub"), [], [], 48),
                  (implode (lit "Aallocfixed"), [], [], 48), (implode (lit "Aallocempty"), [], [], 48),
                  (implode (lit "Aalloc"), [], [], 48), (implode (lit "Vlength"), [], [], 48),
                  (implode (lit "Vsub"), [], [], 48), (implode (lit "Vfromlist"), [], [], 48),
                  (implode (lit "Strcat"), [], [], 48), (implode (lit "Strscanneq"), [], [], 48),
                  (implode (lit "Strscaneq"), [], [], 48), (implode (lit "Strlen"), [], [], 48),
                  (implode (lit "Strsub"), [], [], 48), (implode (lit "Explode"), [], [], 48),
                  (implode (lit "Implode"), [], [], 48), (implode (lit "Xoraw8str_unsafe"), [], [], 48),
                  (implode (lit "Copyarrarr"), [], [], 48), (implode (lit "Copyarrvec"), [], [], 48),
                  (implode (lit "Copyvecarr"), [], [], 48), (implode (lit "Copyvecvec"), [], [], 48),
                  (implode (lit "Copyaw8aw8"), [], [], 48), (implode (lit "Copyaw8str"), [], [], 48),
                  (implode (lit "Copystraw8"), [], [], 48), (implode (lit "Copystrstr"), [], [], 48),
                  (implode (lit "Aw8updatebit"), [], [], 48), (implode (lit "Aw8subbit"), [], [], 48),
                  (implode (lit "Aw8update"), [], [], 48), (implode (lit "Aw8scanneq"), [], [], 48),
                  (implode (lit "Aw8scaneq"), [], [], 48), (implode (lit "Aw8length"), [], [], 48),
                  (implode (lit "Aw8sub"), [], [], 48), (implode (lit "Aw8alloc"), [], [], 48),
                  (implode (lit "Opderef"), [], [], 48), (implode (lit "Opref"), [], [], 48),
                  (implode (lit "Opassign"), [], [], 48), (implode (lit "Opapp"), [], [], 48),
                  (implode (lit "Test"), [], [Tapp [] 45, Tapp [] 41], 48), (implode (lit "Ptreq"), [], [], 48),
                  (implode (lit "Polycompare"), [], [], 48), (implode (lit "Equality"), [], [], 48),
                  (implode (lit "Fromto"), [], [Tapp [] 41, Tapp [] 41], 48),
                  (implode (lit "Unsafeindextest"), [], [Tapp [] 45], 48),
                  (implode (lit "Unsafeindexarith"), [], [Tapp [] 43], 48),
                  (implode (lit "Arith"), [], [Tapp [] 43, Tapp [] 41], 48), (implode (lit "Forcethunk"), [], [], 47),
                  (implode (lit "Updatethunk"), [], [Tapp [] 46], 47),
                  (implode (lit "Allocthunk"), [], [Tapp [] 46], 47), (implode (lit "Notevaluated"), [], [], 46),
                  (implode (lit "Evaluated"), [], [], 46), (implode (lit "Altcompare"), [], [Tapp [] 44], 45),
                  (implode (lit "Compare"), [], [Tapp [] 44], 45), (implode (lit "Equal_1"), [], [], 45),
                  (implode (lit "Geq"), [], [], 44), (implode (lit "Leq"), [], [], 44),
                  (implode (lit "Gt"), [], [], 44), (implode (lit "Lt"), [], [], 44),
                  (implode (lit "Shift"), [], [Tapp [] 39], 43), (implode (lit "Fma"), [], [], 43),
                  (implode (lit "Sqrt"), [], [], 43), (implode (lit "Absolute"), [], [], 43),
                  (implode (lit "Not"), [], [], 43), (implode (lit "Or"), [], [], 43),
                  (implode (lit "Xor"), [], [], 43), (implode (lit "And"), [], [], 43),
                  (implode (lit "Neg"), [], [], 43), (implode (lit "Mod"), [], [Tapp [] 42], 43),
                  (implode (lit "Div_1"), [], [Tapp [] 42], 43), (implode (lit "Mul"), [], [], 43),
                  (implode (lit "Sub"), [], [], 43), (implode (lit "Add"), [], [], 43),
                  (implode (lit "Rounddown"), [], [], 42), (implode (lit "Towardszero"), [], [], 42),
                  (implode (lit "Float64t"), [], [], 41), (implode (lit "Wordt"), [], [Tapp [] 40], 41),
                  (implode (lit "Strt"), [], [], 41), (implode (lit "Chart"), [], [], 41),
                  (implode (lit "Intt"), [], [], 41), (implode (lit "Boolt"), [], [], 41),
                  (implode (lit "W64"), [], [], 40), (implode (lit "W8"), [], [], 40),
                  (implode (lit "Ror"), [], [], 39), (implode (lit "Asr"), [], [], 39),
                  (implode (lit "Lsr"), [], [], 39), (implode (lit "Lsl"), [], [], 39),
                  (implode (lit "Orelse"), [], [], 38), (implode (lit "Andalso"), [], [], 38),
                  (implode (lit "Ptannot"), [], [Tapp [] 37, Tapp [] 36], 37),
                  (implode (lit "Pas"), [], [Tapp [] 37, Tapp [] 8], 37), (implode (lit "Pref"), [], [Tapp [] 37], 37),
                  (implode (lit "Pcon"), [], [Tapp [Tapp [Tapp [] 8, Tapp [] 8] 35] 15, Tapp [Tapp [] 37] 6], 37),
                  (implode (lit "Plit"), [], [Tapp [] 34], 37), (implode (lit "Pvar"), [], [Tapp [] 8], 37),
                  (implode (lit "Pany"), [], [], 37),
                  (implode (lit "Atapp"), [], [Tapp [Tapp [] 36] 6, Tapp [Tapp [] 8, Tapp [] 8] 35], 36),
                  (implode (lit "Attup"), [], [Tapp [Tapp [] 36] 6], 36),
                  (implode (lit "Atfun"), [], [Tapp [] 36, Tapp [] 36], 36),
                  (implode (lit "Atvar"), [], [Tapp [] 8], 36),
                  (implode (lit "Long"), [implode (lit "'m"), implode (lit "'n")],
                    [Tvar (implode (lit "'m")), Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35], 35),
                  (implode (lit "Short"), [implode (lit "'m"), implode (lit "'n")], [Tvar (implode (lit "'n"))], 35),
                  (implode (lit "Float64"), [], [Tapp [] 11], 34), (implode (lit "Word64"), [], [Tapp [] 11], 34),
                  (implode (lit "Word8"), [], [Tapp [] 12], 34), (implode (lit "Strlit"), [], [Tapp [] 8], 34),
                  (implode (lit "Char"), [], [Tapp [] 2], 34), (implode (lit "Intlit"), [], [Tapp [] 5], 34)]
                []),
            (implode (lit "SocketIO"),
              «namespace».Bind [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "SocketError"), [], [], 3)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "Grabline"), [], [Tapp [] 30], 30),
                  (implode (lit "Trees"), [], [Tapp [Tapp [] 30] 6], 30), (implode (lit "Str"), [], [Tapp [] 8], 30),
                  (implode (lit "Expr"), [], [Tapp [Tapp [] 29] 6], 29), (implode (lit "Atom"), [], [Tapp [] 8], 29)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "EndOfFile"), [], [], 3),
                  (implode (lit "InvalidFD"), [], [], 3), (implode (lit "BadFileName"), [], [], 3)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []), (implode (lit "Double"), «namespace».Bind [] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []), (implode (lit "Hashtable"), «namespace».Bind [] []),
            (implode (lit "Set"), «namespace».Bind [] []), (implode (lit "Map"), «namespace».Bind [] []),
            (implode (lit "Array"), «namespace».Bind [] []), (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [] []), (implode (lit "Word64"), «namespace».Bind [] []),
            (implode (lit "Char"), «namespace».Bind [] []), (implode (lit "Rat"), «namespace».Bind [] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "Default_type"), [], [], 20),
                  (implode (lit "Pp_data"), [], [Tapp [] 1, Tapp [Tapp [] 8] 18], 19)]
                []),
            (implode (lit "Int"), «namespace».Bind [] []), (implode (lit "Pair"), «namespace».Bind [] []),
            (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"), «namespace».Bind [] [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"), «namespace».Bind [] []), (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"), «namespace».Bind [] []), (implode (lit "Option"), «namespace».Bind [] []),
            (implode (lit "Runtime"), «namespace».Bind [] [])],
      inf_t :=
        «namespace».Bind
          [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "balanced_map"), [implode (lit "'k"), implode (lit "'w")],
              Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22),
            (implode (lit "byte_array"), [], Tapp [] 13), (implode (lit "byte"), [], Tapp [] 12),
            (implode (lit "rat"), [], Tapp [] 21),
            (implode (lit "app_list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 18),
            (implode (lit "sum"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 17),
            (implode (lit "ordering"), [], Tapp [] 16),
            (implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15),
            (implode (lit "word8array"), [], Tapp [] 13), (implode (lit "word8"), [], Tapp [] 12),
            (implode (lit "word64"), [], Tapp [] 11),
            (implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10),
            (implode (lit "unit"), [], Tapp [] 9), (implode (lit "string"), [], Tapp [] 8),
            (implode (lit "ref"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 7),
            (implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6),
            (implode (lit "int"), [], Tapp [] 5), (implode (lit "exn"), [], Tapp [] 3),
            (implode (lit "double"), [], Tapp [] 14), (implode (lit "char"), [], Tapp [] 2),
            (implode (lit "bool"), [], Tapp [] 1),
            (implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
          [(implode (lit "Ast"),
              «namespace».Bind
                [(implode (lit "dec"), [], Tapp [] 52), (implode (lit "exp"), [], Tapp [] 51),
                  (implode (lit "shape_assert"), [], Tapp [] 50), (implode (lit "locs"), [], Tapp [] 49),
                  (implode (lit "op"), [], Tapp [] 48), (implode (lit "thunk_op"), [], Tapp [] 47),
                  (implode (lit "thunk_mode"), [], Tapp [] 46), (implode (lit "test"), [], Tapp [] 45),
                  (implode (lit "opb"), [], Tapp [] 44), (implode (lit "arith"), [], Tapp [] 43),
                  (implode (lit "div_round"), [], Tapp [] 42), (implode (lit "prim_type"), [], Tapp [] 41),
                  (implode (lit "word_size"), [], Tapp [] 40), (implode (lit "shift"), [], Tapp [] 39),
                  (implode (lit "lop"), [], Tapp [] 38), (implode (lit "pat"), [], Tapp [] 37),
                  (implode (lit "ast_t"), [], Tapp [] 36),
                  (implode (lit "id"), [implode (lit "'m"), implode (lit "'n")],
                    Tapp [Tvar (implode (lit "'m")), Tvar (implode (lit "'n"))] 35),
                  (implode (lit "lit"), [], Tapp [] 34)]
                []),
            (implode (lit "SocketIO"), «namespace».Bind [(implode (lit "socket"), [], Tapp [] 33)] []),
            (implode (lit "Sexp"),
              «namespace».Bind [(implode (lit "str_tree"), [], Tapp [] 30), (implode (lit "sexp"), [], Tapp [] 29)] []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "instream"), [], Tapp [] 28), (implode (lit "outstream"), [], Tapp [] 27),
                  (implode (lit "raw_instream"), [], Tapp [] 26)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []),
            (implode (lit "Double"), «namespace».Bind [(implode (lit "double"), [], Tapp [] 14)] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "hashtable"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 25)]
                []),
            (implode (lit "Set"),
              «namespace».Bind [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24)] []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23)]
                []),
            (implode (lit "Array"),
              «namespace».Bind [(implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)] []),
            (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 12)] []),
            (implode (lit "Word64"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 11)] []),
            (implode (lit "Char"), «namespace».Bind [(implode (lit "char"), [], Tapp [] 2)] []),
            (implode (lit "Rat"), «namespace».Bind [(implode (lit "rat"), [], Tapp [] 21)] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "default_type"), [], Tapp [] 20), (implode (lit "pp_data"), [], Tapp [] 19)] []),
            (implode (lit "Int"), «namespace».Bind [(implode (lit "int"), [], Tapp [] 5)] []),
            (implode (lit "Pair"), «namespace».Bind [] []), (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"),
              «namespace».Bind [(implode (lit "string"), [], Tapp [] 8)]
                [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"),
              «namespace».Bind [(implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10)]
                []),
            (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"),
              «namespace».Bind [(implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6)] []),
            (implode (lit "Option"),
              «namespace».Bind [(implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15)]
                []),
            (implode (lit "Runtime"), «namespace».Bind [(implode (lit "unit"), [], Tapp [] 9)] [])] },
    53)

/- HOL4: repl_input_prelude_types =
  (inf_env (Bind [] [])
     (Bind
        [(«Inr»,[«'a»; «'b»],[Tvar «'b»],17); («Inl»,[«'a»; «'b»],[Tvar «'a»],17); («Greater»,[],[],16);
         («Equal»,[],[],16); («Less»,[],[],16); («Some»,[«'a»],[Tvar «'a»],15); («None»,[«'a»],[],15);
         («::»,[«'a»],[Tvar «'a»; Tapp [Tvar «'a»] 6],6); («[]»,[«'a»],[],6); («True»,[],[],1); («False»,[],[],1);
         («Subscript»,[],[],3); («Div»,[],[],3); («Chr»,[],[],3); («Bind»,[],[],3)] [])
     (Bind
        [(«sum»,[«'a»; «'b»],Tapp [Tvar «'a»; Tvar «'b»] 17); («ordering»,[],Tapp [] 16);
         («option»,[«'a»],Tapp [Tvar «'a»] 15); («word8array»,[],Tapp [] 13); («word8»,[],Tapp [] 12);
         («word64»,[],Tapp [] 11); («vector»,[«'a»],Tapp [Tvar «'a»] 10); («unit»,[],Tapp [] 9);
         («string»,[],Tapp [] 8); («ref»,[«'a»],Tapp [Tvar «'a»] 7); («list»,[«'a»],Tapp [Tvar «'a»] 6);
         («int»,[],Tapp [] 5); («exn»,[],Tapp [] 3); («double»,[],Tapp [] 14); («char»,[],Tapp [] 2);
         («bool»,[],Tapp [] 1); («array»,[«'a»],Tapp [Tvar «'a»] 0)] []),18) -/
def repl_input_prelude_types : inf_env × Nat :=
  ({
      inf_v := «namespace».Bind [] [],
      inf_c :=
        «namespace».Bind
          [(implode (lit "Inr"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))], 17),
            (implode (lit "Inl"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], 17),
            (implode (lit "Greater"), [], [], 16), (implode (lit "Equal"), [], [], 16),
            (implode (lit "Less"), [], [], 16),
            (implode (lit "Some"), [implode (lit "'a")], [Tvar (implode (lit "'a"))], 15),
            (implode (lit "None"), [implode (lit "'a")], [], 15),
            (implode (lit "::"), [implode (lit "'a")], [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6],
              6),
            (implode (lit "[]"), [implode (lit "'a")], [], 6), (implode (lit "True"), [], [], 1),
            (implode (lit "False"), [], [], 1), (implode (lit "Subscript"), [], [], 3),
            (implode (lit "Div"), [], [], 3), (implode (lit "Chr"), [], [], 3), (implode (lit "Bind"), [], [], 3)]
          [],
      inf_t :=
        «namespace».Bind
          [(implode (lit "sum"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 17),
            (implode (lit "ordering"), [], Tapp [] 16),
            (implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15),
            (implode (lit "word8array"), [], Tapp [] 13), (implode (lit "word8"), [], Tapp [] 12),
            (implode (lit "word64"), [], Tapp [] 11),
            (implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10),
            (implode (lit "unit"), [], Tapp [] 9), (implode (lit "string"), [], Tapp [] 8),
            (implode (lit "ref"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 7),
            (implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6),
            (implode (lit "int"), [], Tapp [] 5), (implode (lit "exn"), [], Tapp [] 3),
            (implode (lit "double"), [], Tapp [] 14), (implode (lit "char"), [], Tapp [] 2),
            (implode (lit "bool"), [], Tapp [] 1),
            (implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
          [] },
    18)

/- HOL4: <pretty text omitted: 135921 term nodes> -/
def repl_input_before_ast_types : inf_env × Nat :=
  ({
      inf_v :=
        «namespace».Bind
          [(implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_sum"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4,
                      Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 17, Infer_Tapp [] 19] 4]
                    4]
                4),
            (implode (lit "pp_ordering"), 0, Infer_Tapp [Infer_Tapp [] 16, Infer_Tapp [] 19] 4),
            (implode (lit "pp_option"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_word64"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 19] 4),
            (implode (lit "pp_word8"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 19] 4),
            (implode (lit "pp_int"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 19] 4),
            (implode (lit "pp_fun"), 0, Infer_Tapp [] 19),
            (implode (lit "pp_word8array"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_array"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_ref"), 2,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 19] 4] 4),
            (implode (lit "pp_app_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
            (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
            (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
            (implode (lit "pp_list"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_vector"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 19] 4]
                4),
            (implode (lit "pp_unit"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "pp_exn"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
            (implode (lit "!"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tvar_db 0] 4),
            (implode (lit ":="), 1,
              Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 7, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4),
            (implode (lit "compare"), 1,
              Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4] 4),
            (implode (lit "^"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
            (implode (lit "<>"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4),
            (implode (lit "="), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
            (implode (lit "@"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0] 6,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                4),
            (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit ">="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<="), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit ">"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "<"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
            (implode (lit "mod"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "div"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "*"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "-"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "+"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "repeat"), 2,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4),
            (implode (lit "append"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
            (implode (lit "least"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4, Infer_Tapp [] 5] 4),
            (implode (lit "owhile"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                      Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                    4]
                4),
            (implode (lit "while"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4]
                    4]
                4),
            (implode (lit "pre"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
            (implode (lit "abs_diff"), 0,
              Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "funpow"), 1,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                  Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4]
                4),
            (implode (lit "odd"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "even"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4),
            (implode (lit "max"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "min"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
            (implode (lit "exp"), 0,
              Infer_Tapp
                [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4] 4),
            (implode (lit "update"), 2,
              Infer_Tapp
                [Infer_Tvar_db 0,
                  Infer_Tapp
                    [Infer_Tvar_db 1,
                      Infer_Tapp
                        [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                          Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4]
                        4]
                    4]
                4),
            (implode (lit "const"), 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4),
            (implode (lit "flip"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "id"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4),
            (implode (lit "o"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                  Infer_Tapp
                    [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 4]
                    4]
                4),
            (implode (lit "uncurry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                  Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4]
                4),
            (implode (lit "curry"), 3,
              Infer_Tapp
                [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 2] 4,
                  Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4]
                4),
            (implode (lit "snd"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 1] 4),
            (implode (lit "fst"), 2, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tvar_db 0] 4)]
          [(implode (lit "SocketIO"),
              «namespace».Bind
                [(implode (lit "poll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 5] 9] 6,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6] 15] 4]
                      4),
                  (implode (lit "pollNval"), 0, Infer_Tapp [] 5), (implode (lit "pollHup"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollErr"), 0, Infer_Tapp [] 5), (implode (lit "pollOut"), 0, Infer_Tapp [] 5),
                  (implode (lit "pollIn"), 0, Infer_Tapp [] 5),
                  (implode (lit "setSendBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "setRecvBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSendTo"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 33,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "rawSend"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "rawRecv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "rawBind"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "ifMtu"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "ifIndex"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "rawSocket"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 33] 4),
                  (implode (lit "rawSocketSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4),
                  (implode (lit "close"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 9] 4),
                  (implode (lit "send"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "recv"), 0,
                    Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "accept"), 0, Infer_Tapp [Infer_Tapp [] 33, Infer_Tapp [] 33] 4),
                  (implode (lit "listen"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 33] 4),
                  (implode (lit "listenSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 33] 4] 4)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "toPrettyString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 8] 4),
                  (implode (lit "str_tree_to_strings"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputSexp"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 29] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 29] 15] 4),
                  (implode (lit "parse"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 9,
                            Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [Infer_Tapp [] 2] 6] 9]
                          17]
                      4),
                  (implode (lit "pp_str_tree"), 0, Infer_Tapp [Infer_Tapp [] 30, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_sexp"), 0, Infer_Tapp [Infer_Tapp [] 29, Infer_Tapp [] 19] 4)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "foldTokens"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                Infer_Tapp
                                  [Infer_Tapp
                                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4]
                                      4,
                                    Infer_Tapp
                                      [Infer_Tvar_db 1,
                                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "foldLines"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                            Infer_Tapp
                              [Infer_Tvar_db 0,
                                Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                              4]
                          4]
                      4),
                  (implode (lit "foldChars"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFrom"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 8] 15,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokensFile"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputAllFrom"), 0,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 15, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputAll"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 8] 4),
                  (implode (lit "inputLinesStdIn"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "inputLinesFile"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6] 15] 4]
                      4),
                  (implode (lit "inputLines"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 6] 4] 4),
                  (implode (lit "inputLineTokens"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 2,
                        Infer_Tapp
                          [Infer_Tapp [] 28,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tapp [] 8, Infer_Tvar_db 0] 4,
                                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 15]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "inputLine"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "inputLineWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 8] 15] 4] 4),
                  (implode (lit "input1"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "peekChar"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "input"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 28,
                        Infer_Tapp
                          [Infer_Tapp [] 13,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "closeIn"), 0, Infer_Tapp [Infer_Tapp [] 28, Infer_Tapp [] 9] 4),
                  (implode (lit "openIn"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 28] 4),
                  (implode (lit "openInSetBufferSize"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4] 4),
                  (implode (lit "openStdIn"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 28] 4),
                  (implode (lit "openStdInSetBufferSize"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 28] 4),
                  (implode (lit "outputFile"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "closeOut"), 0, Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [] 9] 4),
                  (implode (lit "openOut"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 27] 4),
                  (implode (lit "print_list"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 9] 4),
                  (implode (lit "print_err"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "print"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "output"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "output1"), 0,
                    Infer_Tapp [Infer_Tapp [] 27, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "stdErr"), 0, Infer_Tapp [] 27), (implode (lit "stdOut"), 0, Infer_Tapp [] 27)]
                []),
            (implode (lit "Marshalling"),
              «namespace».Bind
                [(implode (lit "w22n"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "n2w2"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4)]
                []),
            (implode (lit "Double"),
              «namespace».Bind
                [(implode (lit "pp_double"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 19] 4),
                  (implode (lit "poszero64"), 0, Infer_Tapp [] 14), (implode (lit "posmin64"), 0, Infer_Tapp [] 14),
                  (implode (lit "neginf64"), 0, Infer_Tapp [] 14), (implode (lit "posinf64"), 0, Infer_Tapp [] 14),
                  (implode (lit "ffloat_ulp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "twicemaxulp"), 0, Infer_Tapp [] 14), (implode (lit "maxulp"), 0, Infer_Tapp [] 14),
                  (implode (lit "flt_max"), 0, Infer_Tapp [] 14),
                  (implode (lit "float_is_zero"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "float_is_finite"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4),
                  (implode (lit "fnext_lo"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "fnext_hi"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "construct"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 11,
                        Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "sign"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "exponent"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "significand"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "sqrt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "fma"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 14,
                        Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4]
                      4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "exp"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "ln"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4),
                  (implode (lit "pow"), 0,
                    Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 14] 4] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 14] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 8] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 14] 15] 4),
                  (implode (lit "toWord"), 0, Infer_Tapp [Infer_Tapp [] 14, Infer_Tapp [] 11] 4),
                  (implode (lit "fromWord"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 14] 4)]
                []),
            (implode (lit "CommandLine"),
              «namespace».Bind
                [(implode (lit "arguments"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4),
                  (implode (lit "name"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 8] 4),
                  (implode (lit "cline"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tapp [] 8] 6] 4)]
                []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "clear"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 9] 4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 5] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25]
                              4]
                          4]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25, Infer_Tapp [] 5] 4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 25,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4]
                      4)]
                []),
            (implode (lit "Set"),
              «namespace».Bind
                [(implode (lit "insert"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "empty"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0] 24]
                      4),
                  (implode (lit "fold"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "size"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "map"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "translate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 1] 24] 4]
                          4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "compare"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 16] 4]
                      4),
                  (implode (lit "isSubset"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "union"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 24,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "delete"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 24, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "singleton"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 24] 4]
                      4)]
                []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "compare"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "filter"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                          4]
                      4),
                  (implode (lit "filterWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "exists"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmap"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "isSubmapBy"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                          4]
                      4),
                  (implode (lit "fromList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "toAscList"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "mapWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23]
                          4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 23,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "foldrWithKey"), 3,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 2] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tvar_db 2,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tvar_db 2] 4]
                          4]
                      4),
                  (implode (lit "unionWithKey"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                                Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                              4]
                          4]
                      4),
                  (implode (lit "unionWith"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 23]
                              4]
                          4]
                      4),
                  (implode (lit "union"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4),
                  (implode (lit "singleton"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "empty"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                      4),
                  (implode (lit "size"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 2,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4),
                  (implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                      4),
                  (implode (lit "insert"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23] 4]
                          4]
                      4),
                  (implode (lit "member"), 2,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "diff"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 23,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 23]
                          4]
                      4)]
                []),
            (implode (lit "Array"),
              «namespace».Bind
                [(implode (lit "updateResize"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tvar_db 0,
                            Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                              4]
                          4]
                      4),
                  (implode (lit "lookup"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 0, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 0,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "modifyi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "modify"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "appi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "copyVec"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "copy"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 0] 4]
                      4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "copyVecSlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copySlice"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp
                                  [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 0,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [] 5] 4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "arrayEmpty"), 1, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [Infer_Tvar_db 0] 0] 4),
                  (implode (lit "array"), 1,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 0] 4] 4)]
                []),
            (implode (lit "Word8Array"),
              «namespace».Bind
                [(implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 9] 15]
                          4]
                      4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "copyVec"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "copy"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "updateBit"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "update"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 13,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 9] 4] 4]
                      4),
                  (implode (lit "length"), 0, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4),
                  (implode (lit "subBit"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "array"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 13] 4] 4)]
                []),
            (implode (lit "Word8"),
              «namespace».Bind
                [(implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 12] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 5] 4),
                  (implode (lit "fromChar"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 12] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 12] 4)]
                []),
            (implode (lit "Word64"),
              «namespace».Bind
                [(implode (lit "concatAll"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 12,
                        Infer_Tapp
                          [Infer_Tapp [] 12,
                            Infer_Tapp
                              [Infer_Tapp [] 12,
                                Infer_Tapp
                                  [Infer_Tapp [] 12,
                                    Infer_Tapp
                                      [Infer_Tapp [] 12,
                                        Infer_Tapp
                                          [Infer_Tapp [] 12,
                                            Infer_Tapp
                                              [Infer_Tapp [] 12, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 11] 4] 4]
                                          4]
                                      4]
                                  4]
                              4]
                          4]
                      4),
                  (implode (lit "ror"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "~>>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">>"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "<<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "notb"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4),
                  (implode (lit "xorb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "orb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "andb"), 0,
                    Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 11] 4] 4),
                  (implode (lit "toIntSigned"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "toInt"), 0, Infer_Tapp [Infer_Tapp [] 11, Infer_Tapp [] 5] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 11] 4)]
                []),
            (implode (lit "Char"),
              «namespace».Bind
                [(implode (lit "contains"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "some"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2] 15] 4),
                  (implode (lit "fromByte"), 0, Infer_Tapp [Infer_Tapp [] 12, Infer_Tapp [] 2] 4),
                  (implode (lit "isAlphaNum"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isAlpha"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isDigit"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isUpper"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isLower"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit "isSpace"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "chr"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4),
                  (implode (lit "ord"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 5] 4)]
                []),
            (implode (lit "Rat"),
              «namespace».Bind
                [(implode (lit "is_int"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4),
                  (implode (lit "ceiling"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "floor"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "denominator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "numerator"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 5] 4),
                  (implode (lit "pp_rat"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 19] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 8] 4),
                  (implode (lit "/"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "inv"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "max"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "min"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 21] 4] 4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 16] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [Infer_Tapp [] 21, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "fromInt"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 21] 4)]
                []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "pp_default_type"), 1, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_pp_data"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_app_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 18, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "pp_string"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_bool"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 19] 4),
                  (implode (lit "pp_list"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 19] 4]
                      4),
                  (implode (lit "unprintable"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "failure_message"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "val_hidden_type"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "val_eq"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 19] 4,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4] 4]
                          4]
                      4),
                  (implode (lit "app_block"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4] 4),
                  (implode (lit "spaced_block"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "tuple"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 19] 6, Infer_Tapp [] 19] 4),
                  (implode (lit "token"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 19] 4),
                  (implode (lit "no_parens"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [] 19] 4),
                  (implode (lit "toAppList"), 0, Infer_Tapp [Infer_Tapp [] 19, Infer_Tapp [Infer_Tapp [] 8] 18] 4)]
                []),
            (implode (lit "Int"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "gcd"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "fromNatString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4),
                  (implode (lit "int_to_string"), 0,
                    Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "abs"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit "~"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "rem"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "quot"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "mod"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "div"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "*"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "-"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4),
                  (implode (lit "+"), 0,
                    Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 5] 4] 4)]
                []),
            (implode (lit "Pair"),
              «namespace».Bind
                [(implode (lit "compare"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 3, Infer_Tapp [] 16] 4] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9, Infer_Tapp [] 16] 4]
                              4]
                          4]
                      4),
                  (implode (lit "toString"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 8] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 8] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 8] 4]
                          4]
                      4),
                  (implode (lit "map"), 4,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 3] 4,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 2] 9,
                                Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 3] 9]
                              4]
                          4]
                      4)]
                []),
            (implode (lit "Bool"),
              «namespace».Bind
                [(implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "fromString"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 1] 15] 4),
                  (implode (lit "toString"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 8] 4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "not"), 0, Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "String"),
              «namespace».Bind
                [(implode (lit "escape_char"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "escape_str"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4),
                  (implode (lit "char_escape_seq"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8] 15] 4),
                  (implode (lit "collate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4]
                      4),
                  (implode (lit "compare"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                  (implode (lit "isPrefix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSuffix"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "isSubstring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp
                          [Infer_Tapp [] 8,
                            Infer_Tapp
                              [Infer_Tapp [] 5,
                                Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 1] 4] 4]
                              4]
                          4]
                      4),
                  (implode (lit "findi"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5] 15] 4] 4]
                      4),
                  (implode (lit "fields"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "tokens"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8] 6] 4]
                      4),
                  (implode (lit "split"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 9] 4]
                      4),
                  (implode (lit "translate"), 0,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 2] 4, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4]
                      4),
                  (implode (lit "str"), 0, Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [] 8] 4),
                  (implode (lit "concatWith"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "extract"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 15, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "^"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "strcat"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 8] 4] 4),
                  (implode (lit "substring"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 8] 4] 4]
                      4),
                  (implode (lit "concat"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 8] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "size"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4),
                  (implode (lit "explode"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 2] 6] 4),
                  (implode (lit "implode"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 2] 6, Infer_Tapp [] 8] 4),
                  (implode (lit "scanNeq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "scanEq"), 0,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [] 2, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 5] 4] 4]
                          4]
                      4),
                  (implode (lit "sub"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 2] 4] 4),
                  (implode (lit ">="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit ">"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<="), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "<"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                [(implode (lit "Fast"),
                    «namespace».Bind
                      [(implode (lit "compare"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 16] 4] 4),
                        (implode (lit ">="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit ">"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<="), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4),
                        (implode (lit "<"), 0,
                          Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 1] 4] 4)]
                      [])]),
            (implode (lit "Vector"),
              «namespace».Bind
                [(implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "findi"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 10,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 9] 15]
                          4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 0] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 10, Infer_Tvar_db 0] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                            Infer_Tapp [Infer_Tvar_db 1] 10]
                          4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4, Infer_Tapp [Infer_Tvar_db 1] 10] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "toList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 10] 4]
                      4),
                  (implode (lit "subvector"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 10,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 10] 4] 4]
                      4),
                  (implode (lit "sub"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 10, Infer_Tapp [] 5] 4),
                  (implode (lit "fromList"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 10] 4)]
                []),
            (implode (lit "Alist"),
              «namespace».Bind
                [(implode (lit "delete"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6] 4]
                      4),
                  (implode (lit "map"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 0] 9] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 2, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "every"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9, Infer_Tapp [] 1] 4,
                            Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6, Infer_Tapp [] 1]
                              4]
                          4]
                      4),
                  (implode (lit "update"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                          4]
                      4),
                  (implode (lit "lookup"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4)]
                []),
            (implode (lit "List"),
              «namespace».Bind
                [(implode (lit "sort"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "update"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "split"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "splitAtPki"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp
                              [Infer_Tapp [Infer_Tvar_db 0] 6,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                              4,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4]
                          4]
                      4),
                  (implode (lit "front"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "isPrefix"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "all_distinct"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4),
                  (implode (lit "pad_left"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "pad_right"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                          4]
                      4),
                  (implode (lit "unzip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9]
                      4),
                  (implode (lit "sum"), 0, Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "member"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "zip"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 9,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 9] 6]
                      4),
                  (implode (lit "collate"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "tabulate"), 1,
                    Infer_Tapp
                      [Infer_Tapp [] 5,
                        Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp
                              [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                                Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                              4]
                          4]
                      4),
                  (implode (lit "genlist"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4,
                        Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "snoc"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "all"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "exists"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4]
                      4),
                  (implode (lit "foldri"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldr"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldli"), 2,
                    Infer_Tapp
                      [Infer_Tapp
                          [Infer_Tapp [] 5,
                            Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4]
                          4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "foldl"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 1] 4] 4]
                      4),
                  (implode (lit "partition"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 9]
                          4]
                      4),
                  (implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "find"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "app"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 9] 4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "mapi"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "intersperse"), 1,
                    Infer_Tapp
                      [Infer_Tvar_db 0, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "concat"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "cmp"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 6,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 6, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "dropUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "takeUntil"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "drop"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "take"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "nth"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tapp [] 5, Infer_Tvar_db 0] 4] 4),
                  (implode (lit "getItem"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 6] 9] 15]
                      4),
                  (implode (lit "last"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "tl"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "hd"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tvar_db 0] 4),
                  (implode (lit "@"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0] 6,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "flatRev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "filterRev"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4]
                      4),
                  (implode (lit "mapRev"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 1] 6] 4]
                      4),
                  (implode (lit "rev"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [Infer_Tvar_db 0] 6] 4),
                  (implode (lit "length"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 5] 4),
                  (implode (lit "null"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 6, Infer_Tapp [] 1] 4)]
                []),
            (implode (lit "Option"),
              «namespace».Bind
                [(implode (lit "filter"), 1,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4,
                        Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0] 15] 4]
                      4),
                  (implode (lit "compare"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tapp [] 16] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [] 16] 4]
                          4]
                      4),
                  (implode (lit "map2"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1, Infer_Tvar_db 2] 4] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 0] 15,
                            Infer_Tapp [Infer_Tapp [Infer_Tvar_db 1] 15, Infer_Tapp [Infer_Tvar_db 2] 15] 4]
                          4]
                      4),
                  (implode (lit "isNone"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "composePartial"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "compose"), 3,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp
                          [Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 0] 15] 4,
                            Infer_Tapp [Infer_Tvar_db 2, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                          4]
                      4),
                  (implode (lit "mapPartial"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 1] 15] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "map"), 2,
                    Infer_Tapp
                      [Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 1] 4,
                        Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 1] 15] 4]
                      4),
                  (implode (lit "join"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15] 15, Infer_Tapp [Infer_Tvar_db 0] 15] 4),
                  (implode (lit "valOf"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tvar_db 0] 4),
                  (implode (lit "isSome"), 1, Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [] 1] 4),
                  (implode (lit "getOpt"), 1,
                    Infer_Tapp [Infer_Tapp [Infer_Tvar_db 0] 15, Infer_Tapp [Infer_Tvar_db 0, Infer_Tvar_db 0] 4] 4)]
                []),
            (implode (lit "Runtime"),
              «namespace».Bind
                [(implode (lit "ptrEq"), 1,
                    Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [Infer_Tvar_db 0, Infer_Tapp [] 1] 4] 4),
                  (implode (lit "customFFI"), 0,
                    Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [Infer_Tapp [] 13, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "assert"), 0,
                    Infer_Tapp [Infer_Tapp [] 1, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4] 4),
                  (implode (lit "abort"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "exit"), 0, Infer_Tapp [Infer_Tapp [] 5, Infer_Tapp [] 9] 4),
                  (implode (lit "debugMsg"), 0, Infer_Tapp [Infer_Tapp [] 8, Infer_Tapp [] 9] 4),
                  (implode (lit "fail"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4),
                  (implode (lit "fullGC"), 0, Infer_Tapp [Infer_Tapp [] 9, Infer_Tapp [] 9] 4)]
                [])],
      inf_c :=
        «namespace».Bind
          [(implode (lit "Map"), [implode (lit "'a"), implode (lit "'b")],
              [Tapp [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a")), Tapp [] 16] 4] 4,
                Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 22],
              23),
            (implode (lit "Bin"), [implode (lit "'k"), implode (lit "'w")],
              [Tapp [] 5, Tvar (implode (lit "'k")), Tvar (implode (lit "'w")),
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22,
                Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22],
              22),
            (implode (lit "Tip"), [implode (lit "'k"), implode (lit "'w")], [], 22),
            (implode (lit "Fail"), [], [Tapp [] 8], 3), (implode (lit "Nil"), [implode (lit "'a")], [], 18),
            (implode (lit "Append"), [implode (lit "'a")],
              [Tapp [Tvar (implode (lit "'a"))] 18, Tapp [Tvar (implode (lit "'a"))] 18], 18),
            (implode (lit "List"), [implode (lit "'a")], [Tapp [Tvar (implode (lit "'a"))] 6], 18),
            (implode (lit "Inr"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))], 17),
            (implode (lit "Inl"), [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], 17),
            (implode (lit "Greater"), [], [], 16), (implode (lit "Equal"), [], [], 16),
            (implode (lit "Less"), [], [], 16),
            (implode (lit "Some"), [implode (lit "'a")], [Tvar (implode (lit "'a"))], 15),
            (implode (lit "None"), [implode (lit "'a")], [], 15),
            (implode (lit "::"), [implode (lit "'a")], [Tvar (implode (lit "'a")), Tapp [Tvar (implode (lit "'a"))] 6],
              6),
            (implode (lit "[]"), [implode (lit "'a")], [], 6), (implode (lit "True"), [], [], 1),
            (implode (lit "False"), [], [], 1), (implode (lit "Subscript"), [], [], 3),
            (implode (lit "Div"), [], [], 3), (implode (lit "Chr"), [], [], 3), (implode (lit "Bind"), [], [], 3)]
          [(implode (lit "SocketIO"),
              «namespace».Bind [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "SocketError"), [], [], 3)]
                []),
            (implode (lit "Sexp"),
              «namespace».Bind
                [(implode (lit "Grabline"), [], [Tapp [] 30], 30),
                  (implode (lit "Trees"), [], [Tapp [Tapp [] 30] 6], 30), (implode (lit "Str"), [], [Tapp [] 8], 30),
                  (implode (lit "Expr"), [], [Tapp [Tapp [] 29] 6], 29), (implode (lit "Atom"), [], [Tapp [] 8], 29)]
                []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "IllegalArgument"), [], [], 3), (implode (lit "EndOfFile"), [], [], 3),
                  (implode (lit "InvalidFD"), [], [], 3), (implode (lit "BadFileName"), [], [], 3)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []), (implode (lit "Double"), «namespace».Bind [] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []), (implode (lit "Hashtable"), «namespace».Bind [] []),
            (implode (lit "Set"), «namespace».Bind [] []), (implode (lit "Map"), «namespace».Bind [] []),
            (implode (lit "Array"), «namespace».Bind [] []), (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [] []), (implode (lit "Word64"), «namespace».Bind [] []),
            (implode (lit "Char"), «namespace».Bind [] []), (implode (lit "Rat"), «namespace».Bind [] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "Default_type"), [], [], 20),
                  (implode (lit "Pp_data"), [], [Tapp [] 1, Tapp [Tapp [] 8] 18], 19)]
                []),
            (implode (lit "Int"), «namespace».Bind [] []), (implode (lit "Pair"), «namespace».Bind [] []),
            (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"), «namespace».Bind [] [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"), «namespace».Bind [] []), (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"), «namespace».Bind [] []), (implode (lit "Option"), «namespace».Bind [] []),
            (implode (lit "Runtime"), «namespace».Bind [] [])],
      inf_t :=
        «namespace».Bind
          [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23),
            (implode (lit "balanced_map"), [implode (lit "'k"), implode (lit "'w")],
              Tapp [Tvar (implode (lit "'k")), Tvar (implode (lit "'w"))] 22),
            (implode (lit "byte_array"), [], Tapp [] 13), (implode (lit "byte"), [], Tapp [] 12),
            (implode (lit "rat"), [], Tapp [] 21),
            (implode (lit "app_list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 18),
            (implode (lit "sum"), [implode (lit "'a"), implode (lit "'b")],
              Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 17),
            (implode (lit "ordering"), [], Tapp [] 16),
            (implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15),
            (implode (lit "word8array"), [], Tapp [] 13), (implode (lit "word8"), [], Tapp [] 12),
            (implode (lit "word64"), [], Tapp [] 11),
            (implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10),
            (implode (lit "unit"), [], Tapp [] 9), (implode (lit "string"), [], Tapp [] 8),
            (implode (lit "ref"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 7),
            (implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6),
            (implode (lit "int"), [], Tapp [] 5), (implode (lit "exn"), [], Tapp [] 3),
            (implode (lit "double"), [], Tapp [] 14), (implode (lit "char"), [], Tapp [] 2),
            (implode (lit "bool"), [], Tapp [] 1),
            (implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)]
          [(implode (lit "SocketIO"), «namespace».Bind [(implode (lit "socket"), [], Tapp [] 33)] []),
            (implode (lit "Sexp"),
              «namespace».Bind [(implode (lit "str_tree"), [], Tapp [] 30), (implode (lit "sexp"), [], Tapp [] 29)] []),
            (implode (lit "TextIO"),
              «namespace».Bind
                [(implode (lit "instream"), [], Tapp [] 28), (implode (lit "outstream"), [], Tapp [] 27),
                  (implode (lit "raw_instream"), [], Tapp [] 26)]
                []),
            (implode (lit "Marshalling"), «namespace».Bind [] []),
            (implode (lit "Double"), «namespace».Bind [(implode (lit "double"), [], Tapp [] 14)] []),
            (implode (lit "CommandLine"), «namespace».Bind [] []),
            (implode (lit "Hashtable"),
              «namespace».Bind
                [(implode (lit "hashtable"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 25)]
                []),
            (implode (lit "Set"),
              «namespace».Bind [(implode (lit "set"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 24)] []),
            (implode (lit "Map"),
              «namespace».Bind
                [(implode (lit "map"), [implode (lit "'a"), implode (lit "'b")],
                    Tapp [Tvar (implode (lit "'a")), Tvar (implode (lit "'b"))] 23)]
                []),
            (implode (lit "Array"),
              «namespace».Bind [(implode (lit "array"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 0)] []),
            (implode (lit "Word8Array"), «namespace».Bind [] []),
            (implode (lit "Word8"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 12)] []),
            (implode (lit "Word64"), «namespace».Bind [(implode (lit "word"), [], Tapp [] 11)] []),
            (implode (lit "Char"), «namespace».Bind [(implode (lit "char"), [], Tapp [] 2)] []),
            (implode (lit "Rat"), «namespace».Bind [(implode (lit "rat"), [], Tapp [] 21)] []),
            (implode (lit "PrettyPrinter"),
              «namespace».Bind
                [(implode (lit "default_type"), [], Tapp [] 20), (implode (lit "pp_data"), [], Tapp [] 19)] []),
            (implode (lit "Int"), «namespace».Bind [(implode (lit "int"), [], Tapp [] 5)] []),
            (implode (lit "Pair"), «namespace».Bind [] []), (implode (lit "Bool"), «namespace».Bind [] []),
            (implode (lit "String"),
              «namespace».Bind [(implode (lit "string"), [], Tapp [] 8)]
                [(implode (lit "Fast"), «namespace».Bind [] [])]),
            (implode (lit "Vector"),
              «namespace».Bind [(implode (lit "vector"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 10)]
                []),
            (implode (lit "Alist"), «namespace».Bind [] []),
            (implode (lit "List"),
              «namespace».Bind [(implode (lit "list"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 6)] []),
            (implode (lit "Option"),
              «namespace».Bind [(implode (lit "option"), [implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] 15)]
                []),
            (implode (lit "Runtime"), «namespace».Bind [(implode (lit "unit"), [], Tapp [] 9)] [])] },
    34)

end repl_inputMetadata
