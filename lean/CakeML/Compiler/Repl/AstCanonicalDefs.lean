import CakeML.Prelude.M25Library
import CakeML.Basis.AstProg
import CakeML.Translator.TypeRepCanonicalDefs
import CakeML.Translator.TypeRepPreludeCanonicalDefs
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Compiler.Repl.EvaluateSkipDefs
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.Proofs.TypeSoundInvariants

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace astCanonical
open HOL
open ast (Atapp Attup Atvar ast_t)
open mlstring (implode mlstring)
open semanticPrimitives (TypeStamp bool_type_num stamp)
open typeRepCanonical (instantiated_datatype_signature)
open typeRepPreludeCanonical (option_rep_signature)
open typeSoundInvariants (ctMap_has_lists ctMap_ok datatype_signature)
open typeSystem (Tapp Tchar Tint Tlist Tstring Tvar Tword64 Tword8 prim_type_nums t type_name_subst)

/- HOL4: ast_canonical_stamped_declarations =
  [(«lit»,[],
    [(«Intlit»,21,0,[Atapp [] (Short «int»)]); («Char»,21,1,[Atapp [] (Short «char»)]);
     («Strlit»,21,2,[Atapp [] (Short «string»)]); («Word8»,21,3,[Atapp [] (Short «word8»)]);
     («Word64»,21,4,[Atapp [] (Short «word64»)]); («Float64»,21,5,[Atapp [] (Short «word64»)])]);
   («id»,[«'m»; «'n»],
    [(«Short»,22,0,[Atvar «'n»]); («Long»,22,1,[Atvar «'m»; Atapp [Atvar «'m»; Atvar «'n»] (Short «id»)])]);
   («ast_t»,[],
    [(«Atvar»,23,0,[Atapp [] (Short «string»)]); («Atfun»,23,1,[Atapp [] (Short «ast_t»); Atapp [] (Short «ast_t»)]);
     («Attup»,23,2,[Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]);
     («Atapp»,23,3,
      [Atapp [Atapp [] (Short «ast_t»)] (Short «list»);
       Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)])]);
   («pat»,[],
    [(«Pany»,24,0,[]); («Pvar»,24,1,[Atapp [] (Short «string»)]); («Plit»,24,2,[Atapp [] (Short «lit»)]);
     («Pcon»,24,3,
      [Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»);
       Atapp [Atapp [] (Short «pat»)] (Short «list»)]); («Pref»,24,4,[Atapp [] (Short «pat»)]);
     («Pas»,24,5,[Atapp [] (Short «pat»); Atapp [] (Short «string»)]);
     («Ptannot»,24,6,[Atapp [] (Short «pat»); Atapp [] (Short «ast_t»)])]);
   («lop»,[],[(«Andalso»,25,0,[]); («Orelse»,25,1,[])]);
   («shift»,[],[(«Lsl»,26,0,[]); («Lsr»,26,1,[]); («Asr»,26,2,[]); («Ror»,26,3,[])]);
   («word_size»,[],[(«W8»,27,0,[]); («W64»,27,1,[])]);
   («prim_type»,[],
    [(«Boolt»,28,0,[]); («Intt»,28,1,[]); («Chart»,28,2,[]); («Strt»,28,3,[]);
     («Wordt»,28,4,[Atapp [] (Short «word_size»)]); («Float64t»,28,5,[])]);
   («div_round»,[],[(«Towardszero»,29,0,[]); («Rounddown»,29,1,[])]);
   («arith»,[],
    [(«Add»,30,0,[]); («Sub»,30,1,[]); («Mul»,30,2,[]); («Div_1»,30,3,[Atapp [] (Short «div_round»)]);
     («Mod»,30,4,[Atapp [] (Short «div_round»)]); («Neg»,30,5,[]); («And»,30,6,[]); («Xor»,30,7,[]); («Or»,30,8,[]);
     («Not»,30,9,[]); («Absolute»,30,10,[]); («Sqrt»,30,11,[]); («Fma»,30,12,[]);
     («Shift»,30,13,[Atapp [] (Short «shift»)])]);
   («opb»,[],[(«Lt»,31,0,[]); («Gt»,31,1,[]); («Leq»,31,2,[]); («Geq»,31,3,[])]);
   («test»,[],
    [(«Equal_1»,32,0,[]); («Compare»,32,1,[Atapp [] (Short «opb»)]); («Altcompare»,32,2,[Atapp [] (Short «opb»)])]);
   («thunk_mode»,[],[(«Evaluated»,33,0,[]); («Notevaluated»,33,1,[])]);
   («thunk_op»,[],
    [(«Allocthunk»,34,0,[Atapp [] (Short «thunk_mode»)]); («Updatethunk»,34,1,[Atapp [] (Short «thunk_mode»)]);
     («Forcethunk»,34,2,[])]);
   («op»,[],
    [(«Arith»,35,0,[Atapp [] (Short «arith»); Atapp [] (Short «prim_type»)]);
     («Unsafeindexarith»,35,1,[Atapp [] (Short «arith»)]); («Unsafeindextest»,35,2,[Atapp [] (Short «test»)]);
     («Fromto»,35,3,[Atapp [] (Short «prim_type»); Atapp [] (Short «prim_type»)]); («Equality»,35,4,[]);
     («Polycompare»,35,5,[]); («Ptreq»,35,6,[]); («Test»,35,7,[Atapp [] (Short «test»); Atapp [] (Short «prim_type»)]);
     («Opapp»,35,8,[]); («Opassign»,35,9,[]); («Opref»,35,10,[]); («Opderef»,35,11,[]); («Aw8alloc»,35,12,[]);
     («Aw8sub»,35,13,[]); («Aw8length»,35,14,[]); («Aw8scaneq»,35,15,[]); («Aw8scanneq»,35,16,[]);
     («Aw8update»,35,17,[]); («Aw8subbit»,35,18,[]); («Aw8updatebit»,35,19,[]); («Copystrstr»,35,20,[]);
     («Copystraw8»,35,21,[]); («Copyaw8str»,35,22,[]); («Copyaw8aw8»,35,23,[]); («Copyvecvec»,35,24,[]);
     («Copyvecarr»,35,25,[]); («Copyarrvec»,35,26,[]); («Copyarrarr»,35,27,[]); («Xoraw8str_unsafe»,35,28,[]);
     («Implode»,35,29,[]); («Explode»,35,30,[]); («Strsub»,35,31,[]); («Strlen»,35,32,[]); («Strscaneq»,35,33,[]);
     («Strscanneq»,35,34,[]); («Strcat»,35,35,[]); («Vfromlist»,35,36,[]); («Vsub»,35,37,[]); («Vlength»,35,38,[]);
     («Aalloc»,35,39,[]); («Aallocempty»,35,40,[]); («Aallocfixed»,35,41,[]); («Asub»,35,42,[]); («Alength»,35,43,[]);
     («Aupdate»,35,44,[]); («Strsub_unsafe»,35,45,[]); («Vsub_unsafe»,35,46,[]); («Asub_unsafe»,35,47,[]);
     («Aupdate_unsafe»,35,48,[]); («Aw8sub_unsafe»,35,49,[]); («Aw8update_unsafe»,35,50,[]);
     («Aw8subbit_unsafe»,35,51,[]); («Aw8updatebit_unsafe»,35,52,[]); («Thunkop»,35,53,[Atapp [] (Short «thunk_op»)]);
     («Listappend»,35,54,[]); («Configgc»,35,55,[]); («Ffi»,35,56,[Atapp [] (Short «string»)]); («Eval»,35,57,[]);
     («Env_id»,35,58,[])]);
   («locs»,[],
    [(«Nolocs»,36,0,[]);
     («Locs»,36,1,
      [Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)]; Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)]])]);
   («shape_assert»,[],
    [(«Anya»,37,0,[]); («Prima»,37,1,[Atapp [] (Short «prim_type»)]);
     («Consa»,37,2,[Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)]);
     («Tuplea»,37,3,[Atapp [Atapp [] (Short «shape_assert»)] (Short «list»)]);
     («Lista»,37,4,[Atapp [] (Short «shape_assert»)])]);
   («exp»,[],
    [(«Raise»,38,0,[Atapp [] (Short «exp»)]);
     («Handle»,38,1,
      [Atapp [] (Short «exp»); Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»)]);
     («Lit»,38,2,[Atapp [] (Short «lit»)]);
     («Con»,38,3,
      [Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»);
       Atapp [Atapp [] (Short «exp»)] (Short «list»)]);
     («Ident»,38,4,[Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)]);
     («Fun»,38,5,[Atapp [] (Short «string»); Atapp [] (Short «exp»)]);
     («App»,38,6,[Atapp [] (Short «op»); Atapp [Atapp [] (Short «exp»)] (Short «list»)]);
     («Log»,38,7,[Atapp [] (Short «lop»); Atapp [] (Short «exp»); Atapp [] (Short «exp»)]);
     («If»,38,8,[Atapp [] (Short «exp»); Atapp [] (Short «exp»); Atapp [] (Short «exp»)]);
     («Mat»,38,9,[Atapp [] (Short «exp»); Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»)]);
     («Let»,38,10,[Atapp [Atapp [] (Short «string»)] (Short «option»); Atapp [] (Short «exp»); Atapp [] (Short «exp»)]);
     («Letrec»,38,11,
      [Atapp [Attup [Atapp [] (Short «string»); Attup [Atapp [] (Short «string»); Atapp [] (Short «exp»)]]]
         (Short «list»); Atapp [] (Short «exp»)]); («Tannot»,38,12,[Atapp [] (Short «exp»); Atapp [] (Short «ast_t»)]);
     («Lannot»,38,13,[Atapp [] (Short «exp»); Atapp [] (Short «locs»)]);
     («Open»,38,14,[Atapp [Atapp [] (Short «string»)] (Short «list»); Atapp [] (Short «exp»)]);
     («Assert»,38,15,[Atapp [] (Short «exp»); Atapp [] (Short «shape_assert»)])]);
   («dec»,[],
    [(«Dlet»,39,0,[Atapp [] (Short «locs»); Atapp [] (Short «pat»); Atapp [] (Short «exp»)]);
     («Dletrec»,39,1,
      [Atapp [] (Short «locs»);
       Atapp [Attup [Atapp [] (Short «string»); Attup [Atapp [] (Short «string»); Atapp [] (Short «exp»)]]]
         (Short «list»)]);
     («Dtype»,39,2,
      [Atapp [] (Short «locs»);
       Atapp
         [Attup
            [Atapp [Atapp [] (Short «string»)] (Short «list»);
             Attup
               [Atapp [] (Short «string»);
                Atapp [Attup [Atapp [] (Short «string»); Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]]
                  (Short «list»)]]] (Short «list»)]);
     («Dtabbrev»,39,3,
      [Atapp [] (Short «locs»); Atapp [Atapp [] (Short «string»)] (Short «list»); Atapp [] (Short «string»);
       Atapp [] (Short «ast_t»)]);
     («Dexn»,39,4,[Atapp [] (Short «locs»); Atapp [] (Short «string»); Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]);
     («Dmod»,39,5,[Atapp [] (Short «string»); Atapp [Atapp [] (Short «dec»)] (Short «list»)]);
     («Dlocal»,39,6,[Atapp [Atapp [] (Short «dec»)] (Short «list»); Atapp [Atapp [] (Short «dec»)] (Short «list»)]);
     («Denv»,39,7,[Atapp [] (Short «string»)]);
     («Dopen»,39,8,[Atapp [] (Short «locs»); Atapp [Atapp [] (Short «string»)] (Short «list»)])])] -/
def ast_canonical_stamped_declarations : List (mlstring × List mlstring × List (mlstring × Nat × Nat × List ast_t)) :=
  [(implode (lit "lit"), [],
      [(implode (lit "Intlit"), 21, 0, [Atapp [] («namespace».Short (implode (lit "int")))]),
        (implode (lit "Char"), 21, 1, [Atapp [] («namespace».Short (implode (lit "char")))]),
        (implode (lit "Strlit"), 21, 2, [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Word8"), 21, 3, [Atapp [] («namespace».Short (implode (lit "word8")))]),
        (implode (lit "Word64"), 21, 4, [Atapp [] («namespace».Short (implode (lit "word64")))]),
        (implode (lit "Float64"), 21, 5, [Atapp [] («namespace».Short (implode (lit "word64")))])]),
    (implode (lit "id"), [implode (lit "'m"), implode (lit "'n")],
      [(implode (lit "Short"), 22, 0, [Atvar (implode (lit "'n"))]),
        (implode (lit "Long"), 22, 1,
          [Atvar (implode (lit "'m")),
            Atapp [Atvar (implode (lit "'m")), Atvar (implode (lit "'n"))] («namespace».Short (implode (lit "id")))])]),
    (implode (lit "ast_t"), [],
      [(implode (lit "Atvar"), 23, 0, [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Atfun"), 23, 1,
          [Atapp [] («namespace».Short (implode (lit "ast_t"))), Atapp [] («namespace».Short (implode (lit "ast_t")))]),
        (implode (lit "Attup"), 23, 2,
          [Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Atapp"), 23, 3,
          [Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))] («namespace».Short (implode (lit "list"))),
            Atapp
              [Atapp [] («namespace».Short (implode (lit "string"))),
                Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "id")))])]),
    (implode (lit "pat"), [],
      [(implode (lit "Pany"), 24, 0, []),
        (implode (lit "Pvar"), 24, 1, [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Plit"), 24, 2, [Atapp [] («namespace».Short (implode (lit "lit")))]),
        (implode (lit "Pcon"), 24, 3,
          [Atapp
              [Atapp
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Atapp [] («namespace».Short (implode (lit "string")))]
                  («namespace».Short (implode (lit "id")))]
              («namespace».Short (implode (lit "option"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "pat")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Pref"), 24, 4, [Atapp [] («namespace».Short (implode (lit "pat")))]),
        (implode (lit "Pas"), 24, 5,
          [Atapp [] («namespace».Short (implode (lit "pat"))), Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Ptannot"), 24, 6,
          [Atapp [] («namespace».Short (implode (lit "pat"))), Atapp [] («namespace».Short (implode (lit "ast_t")))])]),
    (implode (lit "lop"), [], [(implode (lit "Andalso"), 25, 0, []), (implode (lit "Orelse"), 25, 1, [])]),
    (implode (lit "shift"), [],
      [(implode (lit "Lsl"), 26, 0, []), (implode (lit "Lsr"), 26, 1, []), (implode (lit "Asr"), 26, 2, []),
        (implode (lit "Ror"), 26, 3, [])]),
    (implode (lit "word_size"), [], [(implode (lit "W8"), 27, 0, []), (implode (lit "W64"), 27, 1, [])]),
    (implode (lit "prim_type"), [],
      [(implode (lit "Boolt"), 28, 0, []), (implode (lit "Intt"), 28, 1, []), (implode (lit "Chart"), 28, 2, []),
        (implode (lit "Strt"), 28, 3, []),
        (implode (lit "Wordt"), 28, 4, [Atapp [] («namespace».Short (implode (lit "word_size")))]),
        (implode (lit "Float64t"), 28, 5, [])]),
    (implode (lit "div_round"), [], [(implode (lit "Towardszero"), 29, 0, []), (implode (lit "Rounddown"), 29, 1, [])]),
    (implode (lit "arith"), [],
      [(implode (lit "Add"), 30, 0, []), (implode (lit "Sub"), 30, 1, []), (implode (lit "Mul"), 30, 2, []),
        (implode (lit "Div_1"), 30, 3, [Atapp [] («namespace».Short (implode (lit "div_round")))]),
        (implode (lit "Mod"), 30, 4, [Atapp [] («namespace».Short (implode (lit "div_round")))]),
        (implode (lit "Neg"), 30, 5, []), (implode (lit "And"), 30, 6, []), (implode (lit "Xor"), 30, 7, []),
        (implode (lit "Or"), 30, 8, []), (implode (lit "Not"), 30, 9, []), (implode (lit "Absolute"), 30, 10, []),
        (implode (lit "Sqrt"), 30, 11, []), (implode (lit "Fma"), 30, 12, []),
        (implode (lit "Shift"), 30, 13, [Atapp [] («namespace».Short (implode (lit "shift")))])]),
    (implode (lit "opb"), [],
      [(implode (lit "Lt"), 31, 0, []), (implode (lit "Gt"), 31, 1, []), (implode (lit "Leq"), 31, 2, []),
        (implode (lit "Geq"), 31, 3, [])]),
    (implode (lit "test"), [],
      [(implode (lit "Equal_1"), 32, 0, []),
        (implode (lit "Compare"), 32, 1, [Atapp [] («namespace».Short (implode (lit "opb")))]),
        (implode (lit "Altcompare"), 32, 2, [Atapp [] («namespace».Short (implode (lit "opb")))])]),
    (implode (lit "thunk_mode"), [],
      [(implode (lit "Evaluated"), 33, 0, []), (implode (lit "Notevaluated"), 33, 1, [])]),
    (implode (lit "thunk_op"), [],
      [(implode (lit "Allocthunk"), 34, 0, [Atapp [] («namespace».Short (implode (lit "thunk_mode")))]),
        (implode (lit "Updatethunk"), 34, 1, [Atapp [] («namespace».Short (implode (lit "thunk_mode")))]),
        (implode (lit "Forcethunk"), 34, 2, [])]),
    (implode (lit "op"), [],
      [(implode (lit "Arith"), 35, 0,
          [Atapp [] («namespace».Short (implode (lit "arith"))),
            Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Unsafeindexarith"), 35, 1, [Atapp [] («namespace».Short (implode (lit "arith")))]),
        (implode (lit "Unsafeindextest"), 35, 2, [Atapp [] («namespace».Short (implode (lit "test")))]),
        (implode (lit "Fromto"), 35, 3,
          [Atapp [] («namespace».Short (implode (lit "prim_type"))),
            Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Equality"), 35, 4, []), (implode (lit "Polycompare"), 35, 5, []),
        (implode (lit "Ptreq"), 35, 6, []),
        (implode (lit "Test"), 35, 7,
          [Atapp [] («namespace».Short (implode (lit "test"))),
            Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Opapp"), 35, 8, []), (implode (lit "Opassign"), 35, 9, []), (implode (lit "Opref"), 35, 10, []),
        (implode (lit "Opderef"), 35, 11, []), (implode (lit "Aw8alloc"), 35, 12, []),
        (implode (lit "Aw8sub"), 35, 13, []), (implode (lit "Aw8length"), 35, 14, []),
        (implode (lit "Aw8scaneq"), 35, 15, []), (implode (lit "Aw8scanneq"), 35, 16, []),
        (implode (lit "Aw8update"), 35, 17, []), (implode (lit "Aw8subbit"), 35, 18, []),
        (implode (lit "Aw8updatebit"), 35, 19, []), (implode (lit "Copystrstr"), 35, 20, []),
        (implode (lit "Copystraw8"), 35, 21, []), (implode (lit "Copyaw8str"), 35, 22, []),
        (implode (lit "Copyaw8aw8"), 35, 23, []), (implode (lit "Copyvecvec"), 35, 24, []),
        (implode (lit "Copyvecarr"), 35, 25, []), (implode (lit "Copyarrvec"), 35, 26, []),
        (implode (lit "Copyarrarr"), 35, 27, []), (implode (lit "Xoraw8str_unsafe"), 35, 28, []),
        (implode (lit "Implode"), 35, 29, []), (implode (lit "Explode"), 35, 30, []),
        (implode (lit "Strsub"), 35, 31, []), (implode (lit "Strlen"), 35, 32, []),
        (implode (lit "Strscaneq"), 35, 33, []), (implode (lit "Strscanneq"), 35, 34, []),
        (implode (lit "Strcat"), 35, 35, []), (implode (lit "Vfromlist"), 35, 36, []),
        (implode (lit "Vsub"), 35, 37, []), (implode (lit "Vlength"), 35, 38, []), (implode (lit "Aalloc"), 35, 39, []),
        (implode (lit "Aallocempty"), 35, 40, []), (implode (lit "Aallocfixed"), 35, 41, []),
        (implode (lit "Asub"), 35, 42, []), (implode (lit "Alength"), 35, 43, []),
        (implode (lit "Aupdate"), 35, 44, []), (implode (lit "Strsub_unsafe"), 35, 45, []),
        (implode (lit "Vsub_unsafe"), 35, 46, []), (implode (lit "Asub_unsafe"), 35, 47, []),
        (implode (lit "Aupdate_unsafe"), 35, 48, []), (implode (lit "Aw8sub_unsafe"), 35, 49, []),
        (implode (lit "Aw8update_unsafe"), 35, 50, []), (implode (lit "Aw8subbit_unsafe"), 35, 51, []),
        (implode (lit "Aw8updatebit_unsafe"), 35, 52, []),
        (implode (lit "Thunkop"), 35, 53, [Atapp [] («namespace».Short (implode (lit "thunk_op")))]),
        (implode (lit "Listappend"), 35, 54, []), (implode (lit "Configgc"), 35, 55, []),
        (implode (lit "Ffi"), 35, 56, [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Eval"), 35, 57, []), (implode (lit "Env_id"), 35, 58, [])]),
    (implode (lit "locs"), [],
      [(implode (lit "Nolocs"), 36, 0, []),
        (implode (lit "Locs"), 36, 1,
          [Attup
              [Atapp [] («namespace».Short (implode (lit "int"))), Atapp [] («namespace».Short (implode (lit "int")))],
            Attup
              [Atapp [] («namespace».Short (implode (lit "int"))),
                Atapp [] («namespace».Short (implode (lit "int")))]])]),
    (implode (lit "shape_assert"), [],
      [(implode (lit "Anya"), 37, 0, []),
        (implode (lit "Prima"), 37, 1, [Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Consa"), 37, 2,
          [Atapp
              [Atapp [] («namespace».Short (implode (lit "string"))),
                Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "id")))]),
        (implode (lit "Tuplea"), 37, 3,
          [Atapp [Atapp [] («namespace».Short (implode (lit "shape_assert")))]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Lista"), 37, 4, [Atapp [] («namespace».Short (implode (lit "shape_assert")))])]),
    (implode (lit "exp"), [],
      [(implode (lit "Raise"), 38, 0, [Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Handle"), 38, 1,
          [Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "pat"))),
                    Atapp [] («namespace».Short (implode (lit "exp")))]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Lit"), 38, 2, [Atapp [] («namespace».Short (implode (lit "lit")))]),
        (implode (lit "Con"), 38, 3,
          [Atapp
              [Atapp
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Atapp [] («namespace».Short (implode (lit "string")))]
                  («namespace».Short (implode (lit "id")))]
              («namespace».Short (implode (lit "option"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "exp")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Ident"), 38, 4,
          [Atapp
              [Atapp [] («namespace».Short (implode (lit "string"))),
                Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "id")))]),
        (implode (lit "Fun"), 38, 5,
          [Atapp [] («namespace».Short (implode (lit "string"))), Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "App"), 38, 6,
          [Atapp [] («namespace».Short (implode (lit "op"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "exp")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Log"), 38, 7,
          [Atapp [] («namespace».Short (implode (lit "lop"))), Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "If"), 38, 8,
          [Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Mat"), 38, 9,
          [Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "pat"))),
                    Atapp [] («namespace».Short (implode (lit "exp")))]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Let"), 38, 10,
          [Atapp [Atapp [] («namespace».Short (implode (lit "string")))] («namespace».Short (implode (lit "option"))),
            Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Letrec"), 38, 11,
          [Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Attup
                      [Atapp [] («namespace».Short (implode (lit "string"))),
                        Atapp [] («namespace».Short (implode (lit "exp")))]]]
              («namespace».Short (implode (lit "list"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Tannot"), 38, 12,
          [Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "ast_t")))]),
        (implode (lit "Lannot"), 38, 13,
          [Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "locs")))]),
        (implode (lit "Open"), 38, 14,
          [Atapp [Atapp [] («namespace».Short (implode (lit "string")))] («namespace».Short (implode (lit "list"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Assert"), 38, 15,
          [Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp [] («namespace».Short (implode (lit "shape_assert")))])]),
    (implode (lit "dec"), [],
      [(implode (lit "Dlet"), 39, 0,
          [Atapp [] («namespace».Short (implode (lit "locs"))), Atapp [] («namespace».Short (implode (lit "pat"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Dletrec"), 39, 1,
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Attup
                      [Atapp [] («namespace».Short (implode (lit "string"))),
                        Atapp [] («namespace».Short (implode (lit "exp")))]]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dtype"), 39, 2,
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp
              [Attup
                  [Atapp [Atapp [] («namespace».Short (implode (lit "string")))]
                      («namespace».Short (implode (lit "list"))),
                    Attup
                      [Atapp [] («namespace».Short (implode (lit "string"))),
                        Atapp
                          [Attup
                              [Atapp [] («namespace».Short (implode (lit "string"))),
                                Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))]
                                  («namespace».Short (implode (lit "list")))]]
                          («namespace».Short (implode (lit "list")))]]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dtabbrev"), 39, 3,
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "string")))] («namespace».Short (implode (lit "list"))),
            Atapp [] («namespace».Short (implode (lit "string"))),
            Atapp [] («namespace».Short (implode (lit "ast_t")))]),
        (implode (lit "Dexn"), 39, 4,
          [Atapp [] («namespace».Short (implode (lit "locs"))), Atapp [] («namespace».Short (implode (lit "string"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dmod"), 39, 5,
          [Atapp [] («namespace».Short (implode (lit "string"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "dec")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dlocal"), 39, 6,
          [Atapp [Atapp [] («namespace».Short (implode (lit "dec")))] («namespace».Short (implode (lit "list"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "dec")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Denv"), 39, 7, [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Dopen"), 39, 8,
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "list")))])])]

/- HOL4: ast_canonical_type_groups =
  [([],«lit»,
    [(«Intlit»,[Atapp [] (Short «int»)]); («Char»,[Atapp [] (Short «char»)]); («Strlit»,[Atapp [] (Short «string»)]);
     («Word8»,[Atapp [] (Short «word8»)]); («Word64»,[Atapp [] (Short «word64»)]);
     («Float64»,[Atapp [] (Short «word64»)])]);
   ([«'m»; «'n»],«id»,[(«Short»,[Atvar «'n»]); («Long»,[Atvar «'m»; Atapp [Atvar «'m»; Atvar «'n»] (Short «id»)])]);
   ([],«ast_t»,
    [(«Atvar»,[Atapp [] (Short «string»)]); («Atfun»,[Atapp [] (Short «ast_t»); Atapp [] (Short «ast_t»)]);
     («Attup»,[Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]);
     («Atapp»,
      [Atapp [Atapp [] (Short «ast_t»)] (Short «list»);
       Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)])]);
   ([],«pat»,
    [(«Pany»,[]); («Pvar»,[Atapp [] (Short «string»)]); («Plit»,[Atapp [] (Short «lit»)]);
     («Pcon»,
      [Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»);
       Atapp [Atapp [] (Short «pat»)] (Short «list»)]); («Pref»,[Atapp [] (Short «pat»)]);
     («Pas»,[Atapp [] (Short «pat»); Atapp [] (Short «string»)]);
     («Ptannot»,[Atapp [] (Short «pat»); Atapp [] (Short «ast_t»)])]); ([],«lop»,[(«Andalso»,[]); («Orelse»,[])]);
   ([],«shift»,[(«Lsl»,[]); («Lsr»,[]); («Asr»,[]); («Ror»,[])]); ([],«word_size»,[(«W8»,[]); («W64»,[])]);
   ([],«prim_type»,
    [(«Boolt»,[]); («Intt»,[]); («Chart»,[]); («Strt»,[]); («Wordt»,[Atapp [] (Short «word_size»)]); («Float64t»,[])]);
   ([],«div_round»,[(«Towardszero»,[]); («Rounddown»,[])]);
   ([],«arith»,
    [(«Add»,[]); («Sub»,[]); («Mul»,[]); («Div_1»,[Atapp [] (Short «div_round»)]);
     («Mod»,[Atapp [] (Short «div_round»)]); («Neg»,[]); («And»,[]); («Xor»,[]); («Or»,[]); («Not»,[]); («Absolute»,[]);
     («Sqrt»,[]); («Fma»,[]); («Shift»,[Atapp [] (Short «shift»)])]);
   ([],«opb»,[(«Lt»,[]); («Gt»,[]); («Leq»,[]); («Geq»,[])]);
   ([],«test»,[(«Equal_1»,[]); («Compare»,[Atapp [] (Short «opb»)]); («Altcompare»,[Atapp [] (Short «opb»)])]);
   ([],«thunk_mode»,[(«Evaluated»,[]); («Notevaluated»,[])]);
   ([],«thunk_op»,
    [(«Allocthunk»,[Atapp [] (Short «thunk_mode»)]); («Updatethunk»,[Atapp [] (Short «thunk_mode»)]); («Forcethunk»,[])]);
   ([],«op»,
    [(«Arith»,[Atapp [] (Short «arith»); Atapp [] (Short «prim_type»)]);
     («Unsafeindexarith»,[Atapp [] (Short «arith»)]); («Unsafeindextest»,[Atapp [] (Short «test»)]);
     («Fromto»,[Atapp [] (Short «prim_type»); Atapp [] (Short «prim_type»)]); («Equality»,[]); («Polycompare»,[]);
     («Ptreq»,[]); («Test»,[Atapp [] (Short «test»); Atapp [] (Short «prim_type»)]); («Opapp»,[]); («Opassign»,[]);
     («Opref»,[]); («Opderef»,[]); («Aw8alloc»,[]); («Aw8sub»,[]); («Aw8length»,[]); («Aw8scaneq»,[]);
     («Aw8scanneq»,[]); («Aw8update»,[]); («Aw8subbit»,[]); («Aw8updatebit»,[]); («Copystrstr»,[]); («Copystraw8»,[]);
     («Copyaw8str»,[]); («Copyaw8aw8»,[]); («Copyvecvec»,[]); («Copyvecarr»,[]); («Copyarrvec»,[]); («Copyarrarr»,[]);
     («Xoraw8str_unsafe»,[]); («Implode»,[]); («Explode»,[]); («Strsub»,[]); («Strlen»,[]); («Strscaneq»,[]);
     («Strscanneq»,[]); («Strcat»,[]); («Vfromlist»,[]); («Vsub»,[]); («Vlength»,[]); («Aalloc»,[]); («Aallocempty»,[]);
     («Aallocfixed»,[]); («Asub»,[]); («Alength»,[]); («Aupdate»,[]); («Strsub_unsafe»,[]); («Vsub_unsafe»,[]);
     («Asub_unsafe»,[]); («Aupdate_unsafe»,[]); («Aw8sub_unsafe»,[]); («Aw8update_unsafe»,[]); («Aw8subbit_unsafe»,[]);
     («Aw8updatebit_unsafe»,[]); («Thunkop»,[Atapp [] (Short «thunk_op»)]); («Listappend»,[]); («Configgc»,[]);
     («Ffi»,[Atapp [] (Short «string»)]); («Eval»,[]); («Env_id»,[])]);
   ([],«locs»,
    [(«Nolocs»,[]);
     («Locs»,
      [Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)]; Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)]])]);
   ([],«shape_assert»,
    [(«Anya»,[]); («Prima»,[Atapp [] (Short «prim_type»)]);
     («Consa»,[Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)]);
     («Tuplea»,[Atapp [Atapp [] (Short «shape_assert»)] (Short «list»)]); («Lista»,[Atapp [] (Short «shape_assert»)])]);
   ([],«exp»,
    [(«Raise»,[Atapp [] (Short «exp»)]);
     («Handle»,[Atapp [] (Short «exp»); Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»)]);
     («Lit»,[Atapp [] (Short «lit»)]);
     («Con»,
      [Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»);
       Atapp [Atapp [] (Short «exp»)] (Short «list»)]);
     («Ident»,[Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)]);
     («Fun»,[Atapp [] (Short «string»); Atapp [] (Short «exp»)]);
     («App»,[Atapp [] (Short «op»); Atapp [Atapp [] (Short «exp»)] (Short «list»)]);
     («Log»,[Atapp [] (Short «lop»); Atapp [] (Short «exp»); Atapp [] (Short «exp»)]);
     («If»,[Atapp [] (Short «exp»); Atapp [] (Short «exp»); Atapp [] (Short «exp»)]);
     («Mat»,[Atapp [] (Short «exp»); Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»)]);
     («Let»,[Atapp [Atapp [] (Short «string»)] (Short «option»); Atapp [] (Short «exp»); Atapp [] (Short «exp»)]);
     («Letrec»,
      [Atapp [Attup [Atapp [] (Short «string»); Attup [Atapp [] (Short «string»); Atapp [] (Short «exp»)]]]
         (Short «list»); Atapp [] (Short «exp»)]); («Tannot»,[Atapp [] (Short «exp»); Atapp [] (Short «ast_t»)]);
     («Lannot»,[Atapp [] (Short «exp»); Atapp [] (Short «locs»)]);
     («Open»,[Atapp [Atapp [] (Short «string»)] (Short «list»); Atapp [] (Short «exp»)]);
     («Assert»,[Atapp [] (Short «exp»); Atapp [] (Short «shape_assert»)])]);
   ([],«dec»,
    [(«Dlet»,[Atapp [] (Short «locs»); Atapp [] (Short «pat»); Atapp [] (Short «exp»)]);
     («Dletrec»,
      [Atapp [] (Short «locs»);
       Atapp [Attup [Atapp [] (Short «string»); Attup [Atapp [] (Short «string»); Atapp [] (Short «exp»)]]]
         (Short «list»)]);
     («Dtype»,
      [Atapp [] (Short «locs»);
       Atapp
         [Attup
            [Atapp [Atapp [] (Short «string»)] (Short «list»);
             Attup
               [Atapp [] (Short «string»);
                Atapp [Attup [Atapp [] (Short «string»); Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]]
                  (Short «list»)]]] (Short «list»)]);
     («Dtabbrev»,
      [Atapp [] (Short «locs»); Atapp [Atapp [] (Short «string»)] (Short «list»); Atapp [] (Short «string»);
       Atapp [] (Short «ast_t»)]);
     («Dexn»,[Atapp [] (Short «locs»); Atapp [] (Short «string»); Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]);
     («Dmod»,[Atapp [] (Short «string»); Atapp [Atapp [] (Short «dec»)] (Short «list»)]);
     («Dlocal»,[Atapp [Atapp [] (Short «dec»)] (Short «list»); Atapp [Atapp [] (Short «dec»)] (Short «list»)]);
     («Denv»,[Atapp [] (Short «string»)]);
     («Dopen»,[Atapp [] (Short «locs»); Atapp [Atapp [] (Short «string»)] (Short «list»)])])] -/
def ast_canonical_type_groups : List (List mlstring × mlstring × List (mlstring × List ast_t)) :=
  [([], implode (lit "lit"),
      [(implode (lit "Intlit"), [Atapp [] («namespace».Short (implode (lit "int")))]),
        (implode (lit "Char"), [Atapp [] («namespace».Short (implode (lit "char")))]),
        (implode (lit "Strlit"), [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Word8"), [Atapp [] («namespace».Short (implode (lit "word8")))]),
        (implode (lit "Word64"), [Atapp [] («namespace».Short (implode (lit "word64")))]),
        (implode (lit "Float64"), [Atapp [] («namespace».Short (implode (lit "word64")))])]),
    ([implode (lit "'m"), implode (lit "'n")], implode (lit "id"),
      [(implode (lit "Short"), [Atvar (implode (lit "'n"))]),
        (implode (lit "Long"),
          [Atvar (implode (lit "'m")),
            Atapp [Atvar (implode (lit "'m")), Atvar (implode (lit "'n"))] («namespace».Short (implode (lit "id")))])]),
    ([], implode (lit "ast_t"),
      [(implode (lit "Atvar"), [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Atfun"),
          [Atapp [] («namespace».Short (implode (lit "ast_t"))), Atapp [] («namespace».Short (implode (lit "ast_t")))]),
        (implode (lit "Attup"),
          [Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Atapp"),
          [Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))] («namespace».Short (implode (lit "list"))),
            Atapp
              [Atapp [] («namespace».Short (implode (lit "string"))),
                Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "id")))])]),
    ([], implode (lit "pat"),
      [(implode (lit "Pany"), []), (implode (lit "Pvar"), [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Plit"), [Atapp [] («namespace».Short (implode (lit "lit")))]),
        (implode (lit "Pcon"),
          [Atapp
              [Atapp
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Atapp [] («namespace».Short (implode (lit "string")))]
                  («namespace».Short (implode (lit "id")))]
              («namespace».Short (implode (lit "option"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "pat")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Pref"), [Atapp [] («namespace».Short (implode (lit "pat")))]),
        (implode (lit "Pas"),
          [Atapp [] («namespace».Short (implode (lit "pat"))), Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Ptannot"),
          [Atapp [] («namespace».Short (implode (lit "pat"))), Atapp [] («namespace».Short (implode (lit "ast_t")))])]),
    ([], implode (lit "lop"), [(implode (lit "Andalso"), []), (implode (lit "Orelse"), [])]),
    ([], implode (lit "shift"),
      [(implode (lit "Lsl"), []), (implode (lit "Lsr"), []), (implode (lit "Asr"), []), (implode (lit "Ror"), [])]),
    ([], implode (lit "word_size"), [(implode (lit "W8"), []), (implode (lit "W64"), [])]),
    ([], implode (lit "prim_type"),
      [(implode (lit "Boolt"), []), (implode (lit "Intt"), []), (implode (lit "Chart"), []), (implode (lit "Strt"), []),
        (implode (lit "Wordt"), [Atapp [] («namespace».Short (implode (lit "word_size")))]),
        (implode (lit "Float64t"), [])]),
    ([], implode (lit "div_round"), [(implode (lit "Towardszero"), []), (implode (lit "Rounddown"), [])]),
    ([], implode (lit "arith"),
      [(implode (lit "Add"), []), (implode (lit "Sub"), []), (implode (lit "Mul"), []),
        (implode (lit "Div_1"), [Atapp [] («namespace».Short (implode (lit "div_round")))]),
        (implode (lit "Mod"), [Atapp [] («namespace».Short (implode (lit "div_round")))]), (implode (lit "Neg"), []),
        (implode (lit "And"), []), (implode (lit "Xor"), []), (implode (lit "Or"), []), (implode (lit "Not"), []),
        (implode (lit "Absolute"), []), (implode (lit "Sqrt"), []), (implode (lit "Fma"), []),
        (implode (lit "Shift"), [Atapp [] («namespace».Short (implode (lit "shift")))])]),
    ([], implode (lit "opb"),
      [(implode (lit "Lt"), []), (implode (lit "Gt"), []), (implode (lit "Leq"), []), (implode (lit "Geq"), [])]),
    ([], implode (lit "test"),
      [(implode (lit "Equal_1"), []), (implode (lit "Compare"), [Atapp [] («namespace».Short (implode (lit "opb")))]),
        (implode (lit "Altcompare"), [Atapp [] («namespace».Short (implode (lit "opb")))])]),
    ([], implode (lit "thunk_mode"), [(implode (lit "Evaluated"), []), (implode (lit "Notevaluated"), [])]),
    ([], implode (lit "thunk_op"),
      [(implode (lit "Allocthunk"), [Atapp [] («namespace».Short (implode (lit "thunk_mode")))]),
        (implode (lit "Updatethunk"), [Atapp [] («namespace».Short (implode (lit "thunk_mode")))]),
        (implode (lit "Forcethunk"), [])]),
    ([], implode (lit "op"),
      [(implode (lit "Arith"),
          [Atapp [] («namespace».Short (implode (lit "arith"))),
            Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Unsafeindexarith"), [Atapp [] («namespace».Short (implode (lit "arith")))]),
        (implode (lit "Unsafeindextest"), [Atapp [] («namespace».Short (implode (lit "test")))]),
        (implode (lit "Fromto"),
          [Atapp [] («namespace».Short (implode (lit "prim_type"))),
            Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Equality"), []), (implode (lit "Polycompare"), []), (implode (lit "Ptreq"), []),
        (implode (lit "Test"),
          [Atapp [] («namespace».Short (implode (lit "test"))),
            Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Opapp"), []), (implode (lit "Opassign"), []), (implode (lit "Opref"), []),
        (implode (lit "Opderef"), []), (implode (lit "Aw8alloc"), []), (implode (lit "Aw8sub"), []),
        (implode (lit "Aw8length"), []), (implode (lit "Aw8scaneq"), []), (implode (lit "Aw8scanneq"), []),
        (implode (lit "Aw8update"), []), (implode (lit "Aw8subbit"), []), (implode (lit "Aw8updatebit"), []),
        (implode (lit "Copystrstr"), []), (implode (lit "Copystraw8"), []), (implode (lit "Copyaw8str"), []),
        (implode (lit "Copyaw8aw8"), []), (implode (lit "Copyvecvec"), []), (implode (lit "Copyvecarr"), []),
        (implode (lit "Copyarrvec"), []), (implode (lit "Copyarrarr"), []), (implode (lit "Xoraw8str_unsafe"), []),
        (implode (lit "Implode"), []), (implode (lit "Explode"), []), (implode (lit "Strsub"), []),
        (implode (lit "Strlen"), []), (implode (lit "Strscaneq"), []), (implode (lit "Strscanneq"), []),
        (implode (lit "Strcat"), []), (implode (lit "Vfromlist"), []), (implode (lit "Vsub"), []),
        (implode (lit "Vlength"), []), (implode (lit "Aalloc"), []), (implode (lit "Aallocempty"), []),
        (implode (lit "Aallocfixed"), []), (implode (lit "Asub"), []), (implode (lit "Alength"), []),
        (implode (lit "Aupdate"), []), (implode (lit "Strsub_unsafe"), []), (implode (lit "Vsub_unsafe"), []),
        (implode (lit "Asub_unsafe"), []), (implode (lit "Aupdate_unsafe"), []), (implode (lit "Aw8sub_unsafe"), []),
        (implode (lit "Aw8update_unsafe"), []), (implode (lit "Aw8subbit_unsafe"), []),
        (implode (lit "Aw8updatebit_unsafe"), []),
        (implode (lit "Thunkop"), [Atapp [] («namespace».Short (implode (lit "thunk_op")))]),
        (implode (lit "Listappend"), []), (implode (lit "Configgc"), []),
        (implode (lit "Ffi"), [Atapp [] («namespace».Short (implode (lit "string")))]), (implode (lit "Eval"), []),
        (implode (lit "Env_id"), [])]),
    ([], implode (lit "locs"),
      [(implode (lit "Nolocs"), []),
        (implode (lit "Locs"),
          [Attup
              [Atapp [] («namespace».Short (implode (lit "int"))), Atapp [] («namespace».Short (implode (lit "int")))],
            Attup
              [Atapp [] («namespace».Short (implode (lit "int"))),
                Atapp [] («namespace».Short (implode (lit "int")))]])]),
    ([], implode (lit "shape_assert"),
      [(implode (lit "Anya"), []), (implode (lit "Prima"), [Atapp [] («namespace».Short (implode (lit "prim_type")))]),
        (implode (lit "Consa"),
          [Atapp
              [Atapp [] («namespace».Short (implode (lit "string"))),
                Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "id")))]),
        (implode (lit "Tuplea"),
          [Atapp [Atapp [] («namespace».Short (implode (lit "shape_assert")))]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Lista"), [Atapp [] («namespace».Short (implode (lit "shape_assert")))])]),
    ([], implode (lit "exp"),
      [(implode (lit "Raise"), [Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Handle"),
          [Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "pat"))),
                    Atapp [] («namespace».Short (implode (lit "exp")))]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Lit"), [Atapp [] («namespace».Short (implode (lit "lit")))]),
        (implode (lit "Con"),
          [Atapp
              [Atapp
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Atapp [] («namespace».Short (implode (lit "string")))]
                  («namespace».Short (implode (lit "id")))]
              («namespace».Short (implode (lit "option"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "exp")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Ident"),
          [Atapp
              [Atapp [] («namespace».Short (implode (lit "string"))),
                Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "id")))]),
        (implode (lit "Fun"),
          [Atapp [] («namespace».Short (implode (lit "string"))), Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "App"),
          [Atapp [] («namespace».Short (implode (lit "op"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "exp")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Log"),
          [Atapp [] («namespace».Short (implode (lit "lop"))), Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "If"),
          [Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Mat"),
          [Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "pat"))),
                    Atapp [] («namespace».Short (implode (lit "exp")))]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Let"),
          [Atapp [Atapp [] («namespace».Short (implode (lit "string")))] («namespace».Short (implode (lit "option"))),
            Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Letrec"),
          [Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Attup
                      [Atapp [] («namespace».Short (implode (lit "string"))),
                        Atapp [] («namespace».Short (implode (lit "exp")))]]]
              («namespace».Short (implode (lit "list"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Tannot"),
          [Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "ast_t")))]),
        (implode (lit "Lannot"),
          [Atapp [] («namespace».Short (implode (lit "exp"))), Atapp [] («namespace».Short (implode (lit "locs")))]),
        (implode (lit "Open"),
          [Atapp [Atapp [] («namespace».Short (implode (lit "string")))] («namespace».Short (implode (lit "list"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Assert"),
          [Atapp [] («namespace».Short (implode (lit "exp"))),
            Atapp [] («namespace».Short (implode (lit "shape_assert")))])]),
    ([], implode (lit "dec"),
      [(implode (lit "Dlet"),
          [Atapp [] («namespace».Short (implode (lit "locs"))), Atapp [] («namespace».Short (implode (lit "pat"))),
            Atapp [] («namespace».Short (implode (lit "exp")))]),
        (implode (lit "Dletrec"),
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp
              [Attup
                  [Atapp [] («namespace».Short (implode (lit "string"))),
                    Attup
                      [Atapp [] («namespace».Short (implode (lit "string"))),
                        Atapp [] («namespace».Short (implode (lit "exp")))]]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dtype"),
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp
              [Attup
                  [Atapp [Atapp [] («namespace».Short (implode (lit "string")))]
                      («namespace».Short (implode (lit "list"))),
                    Attup
                      [Atapp [] («namespace».Short (implode (lit "string"))),
                        Atapp
                          [Attup
                              [Atapp [] («namespace».Short (implode (lit "string"))),
                                Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))]
                                  («namespace».Short (implode (lit "list")))]]
                          («namespace».Short (implode (lit "list")))]]]
              («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dtabbrev"),
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "string")))] («namespace».Short (implode (lit "list"))),
            Atapp [] («namespace».Short (implode (lit "string"))),
            Atapp [] («namespace».Short (implode (lit "ast_t")))]),
        (implode (lit "Dexn"),
          [Atapp [] («namespace».Short (implode (lit "locs"))), Atapp [] («namespace».Short (implode (lit "string"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "ast_t")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dmod"),
          [Atapp [] («namespace».Short (implode (lit "string"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "dec")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Dlocal"),
          [Atapp [Atapp [] («namespace».Short (implode (lit "dec")))] («namespace».Short (implode (lit "list"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "dec")))] («namespace».Short (implode (lit "list")))]),
        (implode (lit "Denv"), [Atapp [] («namespace».Short (implode (lit "string")))]),
        (implode (lit "Dopen"),
          [Atapp [] («namespace».Short (implode (lit "locs"))),
            Atapp [Atapp [] («namespace».Short (implode (lit "string")))]
              («namespace».Short (implode (lit "list")))])])]

/- HOL4: ast_canonical_type_names = MAP FST ast_canonical_stamped_declarations -/
def ast_canonical_type_names : List mlstring := MAP Prod.fst ast_canonical_stamped_declarations

/- HOL4: ∀base identities.
    ast_canonical_tenvT base identities =
    nsAppend
      (alist_to_ns
         (MAP (λ(params,name,ctors). (name,params,Tapp (MAP Tvar params) (identities name))) ast_canonical_type_groups))
      base -/
def ast_canonical_tenvT {α : Type} (base : «namespace».namespace α mlstring (List mlstring × t)) (identities : mlstring → Nat) : «namespace».namespace α mlstring (List mlstring × t) :=
  «namespace».nsAppend
    («namespace».alist_to_ns
      (MAP (fun (params, (name, _)) => (name, params, Tapp (MAP Tvar params) (identities name)))
        ast_canonical_type_groups))
    base

/- HOL4: ∀tenvT name.
    ast_canonical_signature tenvT name =
    case ALOOKUP ast_canonical_stamped_declarations name of
      NONE => ∅
    | SOME (params,ctors) =>
      set (MAP (λ(cn,index,pos,fields). (cn,index,pos,params,MAP (type_name_subst tenvT) fields)) ctors) -/
def ast_canonical_signature (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (name : mlstring) : mlstring × Nat × Nat × List mlstring × List t → Prop :=
  match ALOOKUP ast_canonical_stamped_declarations name with
  | none => EMPTY
  | some v =>
    match v with
    | (params, ctors) =>
      LIST_TO_SET
        (MAP (fun (cn, (index, (pos, fields))) => (cn, index, pos, params, MAP (type_name_subst tenvT) fields)) ctors)

/- HOL4: ∀tenvT.
    ast_canonical_primitive_types tenvT ⇔
    nsLookup tenvT (Short «int») = SOME ([],Tint) ∧ nsLookup tenvT (Short «char») = SOME ([],Tchar) ∧
    nsLookup tenvT (Short «string») = SOME ([],Tstring) ∧ nsLookup tenvT (Short «word8») = SOME ([],Tword8) ∧
    nsLookup tenvT (Short «word64») = SOME ([],Tword64) -/
def ast_canonical_primitive_types {α β : Type} (tenvT : «namespace».namespace α mlstring (List β × t)) : Prop :=
  «namespace».nsLookup tenvT («namespace».Short (implode (lit "int"))) = some ([], Tint) ∧
    «namespace».nsLookup tenvT («namespace».Short (implode (lit "char"))) = some ([], Tchar) ∧
      «namespace».nsLookup tenvT («namespace».Short (implode (lit "string"))) = some ([], Tstring) ∧
        «namespace».nsLookup tenvT («namespace».Short (implode (lit "word8"))) = some ([], Tword8) ∧
          «namespace».nsLookup tenvT («namespace».Short (implode (lit "word64"))) = some ([], Tword64)

/- HOL4: ∀base identities option_id ctMap.
    ast_canonical_family_context base identities option_id ctMap ⇔
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧
    (∀name.
       MEM name ast_canonical_type_names ⇒
       ¬MEM (identities name) prim_type_nums ∧
       datatype_signature ctMap (identities name) = ast_canonical_signature (ast_canonical_tenvT base identities) name) ∧
    ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
    (∃parameter.
       nsLookup (ast_canonical_tenvT base identities) (Short «list») = SOME ([parameter],Tlist (Tvar parameter))) ∧
    (∃parameter.
       nsLookup (ast_canonical_tenvT base identities) (Short «option») =
       SOME ([parameter],Tapp [Tvar parameter] option_id)) ∧ ¬MEM option_id prim_type_nums ∧
    ∀element_ty. instantiated_datatype_signature [element_ty] ctMap option_id = option_rep_signature element_ty -/
def ast_canonical_family_context (base : «namespace».namespace mlstring mlstring (List mlstring × t)) (identities : mlstring → Nat) (option_id : Nat) (ctMap : fmap stamp (List mlstring × List t × Nat)) : Prop :=
  ctMap_ok ctMap ∧
    ctMap_has_lists ctMap ∧
      (∀ (name : mlstring),
          MEM name ast_canonical_type_names →
            ¬MEM (identities name) prim_type_nums ∧
              datatype_signature ctMap (identities name) =
                ast_canonical_signature (ast_canonical_tenvT base identities) name) ∧
        ast_canonical_primitive_types (ast_canonical_tenvT base identities) ∧
          (∃ parameter,
              «namespace».nsLookup (ast_canonical_tenvT base identities) («namespace».Short (implode (lit "list"))) =
                some ([parameter], Tlist (Tvar parameter))) ∧
            (∃ parameter,
                «namespace».nsLookup (ast_canonical_tenvT base identities)
                    («namespace».Short (implode (lit "option"))) =
                  some ([parameter], Tapp [Tvar parameter] option_id)) ∧
              ¬MEM option_id prim_type_nums ∧
                ∀ (element_ty : t),
                  instantiated_datatype_signature [element_ty] ctMap option_id = option_rep_signature element_ty

/- HOL4: ast_canonical_representation_stamps =
  [TypeStamp «Opassign» 35 9; TypeStamp «Opapp» 35 8; TypeStamp «Open» 38 14; TypeStamp «Opderef» 35 11;
   TypeStamp «Opref» 35 10; TypeStamp «Or» 30 8; TypeStamp «Orelse» 25 1; TypeStamp «Geq» 31 3; TypeStamp «Gt» 31 1;
   TypeStamp «Word8» 21 3; TypeStamp «Wordt» 28 4; TypeStamp «Word64» 21 4; TypeStamp «W8» 27 0; TypeStamp «W64» 27 1;
   TypeStamp «Compare» 32 1; TypeStamp «Copystrstr» 35 20; TypeStamp «Copystraw8» 35 21; TypeStamp «Copyaw8str» 35 22;
   TypeStamp «Copyaw8aw8» 35 23; TypeStamp «Copyarrarr» 35 27; TypeStamp «Copyarrvec» 35 26;
   TypeStamp «Copyvecarr» 35 25; TypeStamp «Copyvecvec» 35 24; TypeStamp «Con» 38 3; TypeStamp «Consa» 37 2;
   TypeStamp «Configgc» 35 55; TypeStamp «Char» 21 1; TypeStamp «Chart» 28 2; TypeStamp «Some» 2 1;
   TypeStamp «Sqrt» 30 11; TypeStamp «Sub» 30 1; TypeStamp «Short» 22 0; TypeStamp «Shift» 30 13;
   TypeStamp «Strcat» 35 35; TypeStamp «Strscaneq» 35 33; TypeStamp «Strscanneq» 35 34; TypeStamp «Strsub» 35 31;
   TypeStamp «Strsub_unsafe» 35 45; TypeStamp «Strt» 28 3; TypeStamp «Strlit» 21 2; TypeStamp «Strlen» 35 32;
   TypeStamp «[]» 1 0; TypeStamp «Aw8scaneq» 35 15; TypeStamp «Aw8scanneq» 35 16; TypeStamp «Aw8sub» 35 13;
   TypeStamp «Aw8sub_unsafe» 35 49; TypeStamp «Aw8subbit» 35 18; TypeStamp «Aw8subbit_unsafe» 35 51;
   TypeStamp «Aw8alloc» 35 12; TypeStamp «Aw8update» 35 17; TypeStamp «Aw8update_unsafe» 35 50;
   TypeStamp «Aw8updatebit» 35 19; TypeStamp «Aw8updatebit_unsafe» 35 52; TypeStamp «Aw8length» 35 14;
   TypeStamp «Assert» 38 15; TypeStamp «Asub» 35 42; TypeStamp «Asub_unsafe» 35 47; TypeStamp «Asr» 26 2;
   TypeStamp «Aalloc» 35 39; TypeStamp «Aallocempty» 35 40; TypeStamp «Aallocfixed» 35 41; TypeStamp «Aupdate» 35 44;
   TypeStamp «Aupdate_unsafe» 35 48; TypeStamp «App» 38 6; TypeStamp «Add» 30 0; TypeStamp «Atapp» 23 3;
   TypeStamp «Attup» 23 2; TypeStamp «Atfun» 23 1; TypeStamp «Atvar» 23 0; TypeStamp «Alength» 35 43;
   TypeStamp «Altcompare» 32 2; TypeStamp «Allocthunk» 34 0; TypeStamp «Absolute» 30 10; TypeStamp «Arith» 35 0;
   TypeStamp «Anya» 37 0; TypeStamp «And» 30 6; TypeStamp «Andalso» 25 0; TypeStamp «Implode» 35 29;
   TypeStamp «Ident» 38 4; TypeStamp «If» 38 8; TypeStamp «Intt» 28 1; TypeStamp «Intlit» 21 0; TypeStamp «Inl» 4 0;
   TypeStamp «Inr» 4 1; TypeStamp «Equal_1» 32 0; TypeStamp «Equality» 35 4; TypeStamp «Explode» 35 30;
   TypeStamp «Eval» 35 57; TypeStamp «Evaluated» 33 0; TypeStamp «Env_id» 35 58; TypeStamp «Updatethunk» 34 1;
   TypeStamp «Unsafeindexarith» 35 1; TypeStamp «Unsafeindextest» 35 2; TypeStamp «Mod» 30 4; TypeStamp «Mat» 38 9;
   TypeStamp «Mul» 30 2; TypeStamp «Polycompare» 35 5; TypeStamp «Pcon» 24 3; TypeStamp «Pas» 24 5;
   TypeStamp «Pany» 24 0; TypeStamp «Ptannot» 24 6; TypeStamp «Ptreq» 35 6; TypeStamp «Plit» 24 2;
   TypeStamp «Prima» 37 1; TypeStamp «Pref» 24 4; TypeStamp «Pvar» 24 1; TypeStamp «Handle» 38 1; TypeStamp «Xor» 30 7;
   TypeStamp «Xoraw8str_unsafe» 35 28; TypeStamp «Dopen» 39 8; TypeStamp «Div_1» 30 3; TypeStamp «Dexn» 39 4;
   TypeStamp «Denv» 39 7; TypeStamp «Dmod» 39 5; TypeStamp «Dtabbrev» 39 3; TypeStamp «Dtype» 39 2;
   TypeStamp «Dlocal» 39 6; TypeStamp «Dlet» 39 0; TypeStamp «Dletrec» 39 1; TypeStamp «Towardszero» 29 0;
   TypeStamp «Tannot» 38 12; TypeStamp «Test» 35 7; TypeStamp «Tuplea» 37 3; TypeStamp «Thunkop» 35 53;
   TypeStamp «True» bool_type_num 1; TypeStamp «Log» 38 7; TypeStamp «Locs» 36 1; TypeStamp «Long» 22 1;
   TypeStamp «Lsl» 26 0; TypeStamp «Lsr» 26 1; TypeStamp «Lannot» 38 13; TypeStamp «Lista» 37 4;
   TypeStamp «Listappend» 35 54; TypeStamp «Lit» 38 2; TypeStamp «Leq» 31 2; TypeStamp «Let» 38 10;
   TypeStamp «Letrec» 38 11; TypeStamp «Lt» 31 0; TypeStamp «Boolt» 28 0; TypeStamp «Rounddown» 29 1;
   TypeStamp «Ror» 26 3; TypeStamp «Raise» 38 0; TypeStamp «::» 1 1; TypeStamp «Forcethunk» 34 2;
   TypeStamp «False» bool_type_num 0; TypeStamp «Fun» 38 5; TypeStamp «Fma» 30 12; TypeStamp «Float64» 21 5;
   TypeStamp «Float64t» 28 5; TypeStamp «Fromto» 35 3; TypeStamp «Ffi» 35 56; TypeStamp «Vsub» 35 37;
   TypeStamp «Vsub_unsafe» 35 46; TypeStamp «Vlength» 35 38; TypeStamp «Vfromlist» 35 36; TypeStamp «Not» 30 9;
   TypeStamp «Notevaluated» 33 1; TypeStamp «Nolocs» 36 0; TypeStamp «None» 2 0; TypeStamp «Neg» 30 5] -/
def ast_canonical_representation_stamps : List stamp :=
  [TypeStamp (implode (lit "Opassign")) 35 9, TypeStamp (implode (lit "Opapp")) 35 8,
    TypeStamp (implode (lit "Open")) 38 14, TypeStamp (implode (lit "Opderef")) 35 11,
    TypeStamp (implode (lit "Opref")) 35 10, TypeStamp (implode (lit "Or")) 30 8,
    TypeStamp (implode (lit "Orelse")) 25 1, TypeStamp (implode (lit "Geq")) 31 3, TypeStamp (implode (lit "Gt")) 31 1,
    TypeStamp (implode (lit "Word8")) 21 3, TypeStamp (implode (lit "Wordt")) 28 4,
    TypeStamp (implode (lit "Word64")) 21 4, TypeStamp (implode (lit "W8")) 27 0, TypeStamp (implode (lit "W64")) 27 1,
    TypeStamp (implode (lit "Compare")) 32 1, TypeStamp (implode (lit "Copystrstr")) 35 20,
    TypeStamp (implode (lit "Copystraw8")) 35 21, TypeStamp (implode (lit "Copyaw8str")) 35 22,
    TypeStamp (implode (lit "Copyaw8aw8")) 35 23, TypeStamp (implode (lit "Copyarrarr")) 35 27,
    TypeStamp (implode (lit "Copyarrvec")) 35 26, TypeStamp (implode (lit "Copyvecarr")) 35 25,
    TypeStamp (implode (lit "Copyvecvec")) 35 24, TypeStamp (implode (lit "Con")) 38 3,
    TypeStamp (implode (lit "Consa")) 37 2, TypeStamp (implode (lit "Configgc")) 35 55,
    TypeStamp (implode (lit "Char")) 21 1, TypeStamp (implode (lit "Chart")) 28 2, TypeStamp (implode (lit "Some")) 2 1,
    TypeStamp (implode (lit "Sqrt")) 30 11, TypeStamp (implode (lit "Sub")) 30 1,
    TypeStamp (implode (lit "Short")) 22 0, TypeStamp (implode (lit "Shift")) 30 13,
    TypeStamp (implode (lit "Strcat")) 35 35, TypeStamp (implode (lit "Strscaneq")) 35 33,
    TypeStamp (implode (lit "Strscanneq")) 35 34, TypeStamp (implode (lit "Strsub")) 35 31,
    TypeStamp (implode (lit "Strsub_unsafe")) 35 45, TypeStamp (implode (lit "Strt")) 28 3,
    TypeStamp (implode (lit "Strlit")) 21 2, TypeStamp (implode (lit "Strlen")) 35 32,
    TypeStamp (implode (lit "[]")) 1 0, TypeStamp (implode (lit "Aw8scaneq")) 35 15,
    TypeStamp (implode (lit "Aw8scanneq")) 35 16, TypeStamp (implode (lit "Aw8sub")) 35 13,
    TypeStamp (implode (lit "Aw8sub_unsafe")) 35 49, TypeStamp (implode (lit "Aw8subbit")) 35 18,
    TypeStamp (implode (lit "Aw8subbit_unsafe")) 35 51, TypeStamp (implode (lit "Aw8alloc")) 35 12,
    TypeStamp (implode (lit "Aw8update")) 35 17, TypeStamp (implode (lit "Aw8update_unsafe")) 35 50,
    TypeStamp (implode (lit "Aw8updatebit")) 35 19, TypeStamp (implode (lit "Aw8updatebit_unsafe")) 35 52,
    TypeStamp (implode (lit "Aw8length")) 35 14, TypeStamp (implode (lit "Assert")) 38 15,
    TypeStamp (implode (lit "Asub")) 35 42, TypeStamp (implode (lit "Asub_unsafe")) 35 47,
    TypeStamp (implode (lit "Asr")) 26 2, TypeStamp (implode (lit "Aalloc")) 35 39,
    TypeStamp (implode (lit "Aallocempty")) 35 40, TypeStamp (implode (lit "Aallocfixed")) 35 41,
    TypeStamp (implode (lit "Aupdate")) 35 44, TypeStamp (implode (lit "Aupdate_unsafe")) 35 48,
    TypeStamp (implode (lit "App")) 38 6, TypeStamp (implode (lit "Add")) 30 0, TypeStamp (implode (lit "Atapp")) 23 3,
    TypeStamp (implode (lit "Attup")) 23 2, TypeStamp (implode (lit "Atfun")) 23 1,
    TypeStamp (implode (lit "Atvar")) 23 0, TypeStamp (implode (lit "Alength")) 35 43,
    TypeStamp (implode (lit "Altcompare")) 32 2, TypeStamp (implode (lit "Allocthunk")) 34 0,
    TypeStamp (implode (lit "Absolute")) 30 10, TypeStamp (implode (lit "Arith")) 35 0,
    TypeStamp (implode (lit "Anya")) 37 0, TypeStamp (implode (lit "And")) 30 6,
    TypeStamp (implode (lit "Andalso")) 25 0, TypeStamp (implode (lit "Implode")) 35 29,
    TypeStamp (implode (lit "Ident")) 38 4, TypeStamp (implode (lit "If")) 38 8, TypeStamp (implode (lit "Intt")) 28 1,
    TypeStamp (implode (lit "Intlit")) 21 0, TypeStamp (implode (lit "Inl")) 4 0, TypeStamp (implode (lit "Inr")) 4 1,
    TypeStamp (implode (lit "Equal_1")) 32 0, TypeStamp (implode (lit "Equality")) 35 4,
    TypeStamp (implode (lit "Explode")) 35 30, TypeStamp (implode (lit "Eval")) 35 57,
    TypeStamp (implode (lit "Evaluated")) 33 0, TypeStamp (implode (lit "Env_id")) 35 58,
    TypeStamp (implode (lit "Updatethunk")) 34 1, TypeStamp (implode (lit "Unsafeindexarith")) 35 1,
    TypeStamp (implode (lit "Unsafeindextest")) 35 2, TypeStamp (implode (lit "Mod")) 30 4,
    TypeStamp (implode (lit "Mat")) 38 9, TypeStamp (implode (lit "Mul")) 30 2,
    TypeStamp (implode (lit "Polycompare")) 35 5, TypeStamp (implode (lit "Pcon")) 24 3,
    TypeStamp (implode (lit "Pas")) 24 5, TypeStamp (implode (lit "Pany")) 24 0,
    TypeStamp (implode (lit "Ptannot")) 24 6, TypeStamp (implode (lit "Ptreq")) 35 6,
    TypeStamp (implode (lit "Plit")) 24 2, TypeStamp (implode (lit "Prima")) 37 1,
    TypeStamp (implode (lit "Pref")) 24 4, TypeStamp (implode (lit "Pvar")) 24 1,
    TypeStamp (implode (lit "Handle")) 38 1, TypeStamp (implode (lit "Xor")) 30 7,
    TypeStamp (implode (lit "Xoraw8str_unsafe")) 35 28, TypeStamp (implode (lit "Dopen")) 39 8,
    TypeStamp (implode (lit "Div_1")) 30 3, TypeStamp (implode (lit "Dexn")) 39 4,
    TypeStamp (implode (lit "Denv")) 39 7, TypeStamp (implode (lit "Dmod")) 39 5,
    TypeStamp (implode (lit "Dtabbrev")) 39 3, TypeStamp (implode (lit "Dtype")) 39 2,
    TypeStamp (implode (lit "Dlocal")) 39 6, TypeStamp (implode (lit "Dlet")) 39 0,
    TypeStamp (implode (lit "Dletrec")) 39 1, TypeStamp (implode (lit "Towardszero")) 29 0,
    TypeStamp (implode (lit "Tannot")) 38 12, TypeStamp (implode (lit "Test")) 35 7,
    TypeStamp (implode (lit "Tuplea")) 37 3, TypeStamp (implode (lit "Thunkop")) 35 53,
    TypeStamp (implode (lit "True")) bool_type_num 1, TypeStamp (implode (lit "Log")) 38 7,
    TypeStamp (implode (lit "Locs")) 36 1, TypeStamp (implode (lit "Long")) 22 1, TypeStamp (implode (lit "Lsl")) 26 0,
    TypeStamp (implode (lit "Lsr")) 26 1, TypeStamp (implode (lit "Lannot")) 38 13,
    TypeStamp (implode (lit "Lista")) 37 4, TypeStamp (implode (lit "Listappend")) 35 54,
    TypeStamp (implode (lit "Lit")) 38 2, TypeStamp (implode (lit "Leq")) 31 2, TypeStamp (implode (lit "Let")) 38 10,
    TypeStamp (implode (lit "Letrec")) 38 11, TypeStamp (implode (lit "Lt")) 31 0,
    TypeStamp (implode (lit "Boolt")) 28 0, TypeStamp (implode (lit "Rounddown")) 29 1,
    TypeStamp (implode (lit "Ror")) 26 3, TypeStamp (implode (lit "Raise")) 38 0, TypeStamp (implode (lit "::")) 1 1,
    TypeStamp (implode (lit "Forcethunk")) 34 2, TypeStamp (implode (lit "False")) bool_type_num 0,
    TypeStamp (implode (lit "Fun")) 38 5, TypeStamp (implode (lit "Fma")) 30 12,
    TypeStamp (implode (lit "Float64")) 21 5, TypeStamp (implode (lit "Float64t")) 28 5,
    TypeStamp (implode (lit "Fromto")) 35 3, TypeStamp (implode (lit "Ffi")) 35 56,
    TypeStamp (implode (lit "Vsub")) 35 37, TypeStamp (implode (lit "Vsub_unsafe")) 35 46,
    TypeStamp (implode (lit "Vlength")) 35 38, TypeStamp (implode (lit "Vfromlist")) 35 36,
    TypeStamp (implode (lit "Not")) 30 9, TypeStamp (implode (lit "Notevaluated")) 33 1,
    TypeStamp (implode (lit "Nolocs")) 36 0, TypeStamp (implode (lit "None")) 2 0, TypeStamp (implode (lit "Neg")) 30 5]

end astCanonical
