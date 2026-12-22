-- Translation of CakeML `basis/AstProgScript.sml` (milestone 7).
import CakeML.Basis.Programs
import CakeML.Aux.M7PartB.IODecls
import CakeML.Aux.M7PartB.AstNames
import CakeML.Semantics.Ast
import CakeML.Basis.SocketIOProg
import CakeML.Prelude.Specification

noncomputable section
open Classical
namespace AstProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open std_prelude SocketIOProg
open Word8Prog (WORD8)
open TextIOProg (raw_stdin_po)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type}

/- HOL4: (∀i. LIT_v (IntLit i) = Conv (SOME (TypeStamp «Intlit» 21 0)) [INT_v i]) ∧
  (∀c. LIT_v (Char c) = Conv (SOME (TypeStamp «Char» 21 1)) [CHAR_v c]) ∧
  (∀m. LIT_v (StrLit m) = Conv (SOME (TypeStamp «Strlit» 21 2)) [STRING_v m]) ∧
  (∀c. LIT_v (Word8 c) = Conv (SOME (TypeStamp «Word8» 21 3)) [WORD_v c]) ∧
  (∀c. LIT_v (Word64 c) = Conv (SOME (TypeStamp «Word64» 21 4)) [WORD_v c]) ∧
  ∀c. LIT_v (Float64 c) = Conv (SOME (TypeStamp «Float64» 21 5)) [WORD_v c] -/
def LIT_v : ast.lit → v
  | .IntLit i => Conv (some (TypeStamp (mlit "Intlit") 21 0)) [INT_v i]
  | .Char c => Conv (some (TypeStamp (mlit "Char") 21 1)) [CHAR_v c]
  | .StrLit m => Conv (some (TypeStamp (mlit "Strlit") 21 2)) [STRING_v m]
  | .Word8 c => Conv (some (TypeStamp (mlit "Word8") 21 3)) [WORD_v c]
  | .Word64 c => Conv (some (TypeStamp (mlit "Word64") 21 4)) [WORD_v c]
  | .Float64 c => Conv (some (TypeStamp (mlit "Float64") 21 5)) [WORD_v c]
/- HOL4: (∀x_1_x1_1_ v.
     LIT_TYPE (IntLit x_1_x1_1_) v ⇔ ∃v6_1. v = Conv (SOME (TypeStamp «Intlit» 21 0)) [v6_1] ∧ INT x_1_x1_1_ v6_1) ∧
  (∀x_2_x2_1_ v.
     LIT_TYPE (Char x_2_x2_1_) v ⇔ ∃v5_1. v = Conv (SOME (TypeStamp «Char» 21 1)) [v5_1] ∧ CHAR x_2_x2_1_ v5_1) ∧
  (∀x_3_x3_1_ v.
     LIT_TYPE (StrLit x_3_x3_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Strlit» 21 2)) [v4_1] ∧ STRING_TYPE x_3_x3_1_ v4_1) ∧
  (∀x_4_x4_1_ v.
     LIT_TYPE (Word8 x_4_x4_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Word8» 21 3)) [v3_1] ∧ WORD8 x_4_x4_1_ v3_1) ∧
  (∀x_5_x5_1_ v.
     LIT_TYPE (Word64 x_5_x5_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Word64» 21 4)) [v2_1] ∧ WORD x_5_x5_1_ v2_1) ∧
  ∀x_6_x6_1_ v.
    LIT_TYPE (Float64 x_6_x6_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Float64» 21 5)) [v1_1] ∧ WORD x_6_x6_1_ v1_1 -/
def LIT_TYPE : ast.lit → v → Prop
  | .IntLit x_1_x1_1_, v => ∃ v6_1, (v = (Conv (some (TypeStamp (mlit "Intlit") 21 0)) [v6_1])) ∧ (INT x_1_x1_1_ v6_1)
  | .Char x_2_x2_1_, v => ∃ v5_1, (v = (Conv (some (TypeStamp (mlit "Char") 21 1)) [v5_1])) ∧ (CHAR x_2_x2_1_ v5_1)
  | .StrLit x_3_x3_1_, v => ∃ v4_1, (v = (Conv (some (TypeStamp (mlit "Strlit") 21 2)) [v4_1])) ∧ (STRING_TYPE x_3_x3_1_ v4_1)
  | .Word8 x_4_x4_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Word8") 21 3)) [v3_1])) ∧ (WORD8 x_4_x4_1_ v3_1)
  | .Word64 x_5_x5_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Word64") 21 4)) [v2_1])) ∧ (WORD x_5_x5_1_ v2_1)
  | .Float64 x_6_x6_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Float64") 21 5)) [v1_1])) ∧ (WORD x_6_x6_1_ v1_1)
/- HOL4: (∀t_'m_v t_'n_v n. ID_v t_'m_v t_'n_v (Short n) = Conv (SOME (TypeStamp «Short» 22 0)) [t_'n_v n]) ∧
  ∀t_'m_v t_'n_v m i.
    ID_v t_'m_v t_'n_v (Long m i) = Conv (SOME (TypeStamp «Long» 22 1)) [t_'m_v m; ID_v t_'m_v t_'n_v i] -/
def ID_v {μ ν : Type} (t_'m_v : μ → v) (t_'n_v : ν → v) : «namespace».id μ ν → v
  | .Short n => Conv (some (TypeStamp (mlit "Short") 22 0)) [t_'n_v n]
  | .Long m i => Conv (some (TypeStamp (mlit "Long") 22 1)) [t_'m_v m, ID_v t_'m_v t_'n_v i]
/- HOL4: (∀m n x_1_x1_1_ v.
     ID_TYPE m n (Short x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Short» 22 0)) [v2_1] ∧ n x_1_x1_1_ v2_1) ∧
  ∀m n x_3_x2_1_ x_2_x2_2_ v.
    ID_TYPE m n (Long x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Long» 22 1)) [v1_1; v1_2] ∧ m x_3_x2_1_ v1_1 ∧ ID_TYPE m n x_2_x2_2_ v1_2 -/
def ID_TYPE {μ ν : Type} (m : μ → v → Prop) (n : ν → v → Prop) : «namespace».id μ ν → v → Prop
  | .Short x_1_x1_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Short") 22 0)) [v2_1])) ∧ (n x_1_x1_1_ v2_1)
  | .Long x_3_x2_1_ x_2_x2_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Long") 22 1)) [v1_1, v1_2])) ∧ ((m x_3_x2_1_ v1_1) ∧ (ID_TYPE m n x_2_x2_2_ v1_2))

mutual
/- HOL4: (∀m. AST_T_v (Atvar m) = Conv (SOME (TypeStamp «Atvar» 23 0)) [STRING_v m]) ∧
  (∀a0 a. AST_T_v (Atfun a a0) = Conv (SOME (TypeStamp «Atfun» 23 1)) [AST_T_v a; AST_T_v a0]) ∧
  (∀l. AST_T_v (Attup l) = Conv (SOME (TypeStamp «Attup» 23 2)) [AST_T_v_aux_1 l]) ∧
  (∀l i. AST_T_v (Atapp l i) = Conv (SOME (TypeStamp «Atapp» 23 3)) [AST_T_v_aux_1 l; ID_v STRING_v STRING_v i]) ∧
  AST_T_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. AST_T_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [AST_T_v h; AST_T_v_aux_1 t] -/
def AST_T_v : ast.ast_t → v
  | .Atvar m => Conv (some (TypeStamp (mlit "Atvar") 23 0)) [STRING_v m]
  | .Atfun a a0 => Conv (some (TypeStamp (mlit "Atfun") 23 1)) [AST_T_v a, AST_T_v a0]
  | .Attup l => Conv (some (TypeStamp (mlit "Attup") 23 2)) [AST_T_v_aux_1 l]
  | .Atapp l i => Conv (some (TypeStamp (mlit "Atapp") 23 3)) [AST_T_v_aux_1 l, ID_v STRING_v STRING_v i]
/- HOL4: (∀m. AST_T_v (Atvar m) = Conv (SOME (TypeStamp «Atvar» 23 0)) [STRING_v m]) ∧
  (∀a0 a. AST_T_v (Atfun a a0) = Conv (SOME (TypeStamp «Atfun» 23 1)) [AST_T_v a; AST_T_v a0]) ∧
  (∀l. AST_T_v (Attup l) = Conv (SOME (TypeStamp «Attup» 23 2)) [AST_T_v_aux_1 l]) ∧
  (∀l i. AST_T_v (Atapp l i) = Conv (SOME (TypeStamp «Atapp» 23 3)) [AST_T_v_aux_1 l; ID_v STRING_v STRING_v i]) ∧
  AST_T_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. AST_T_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [AST_T_v h; AST_T_v_aux_1 t] -/
def AST_T_v_aux_1 : List ast.ast_t → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [AST_T_v h, AST_T_v_aux_1 t]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     AST_T_TYPE (Atvar x_1_x1_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Atvar» 23 0)) [v4_1] ∧ STRING_TYPE x_1_x1_1_ v4_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     AST_T_TYPE (Atfun x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Atfun» 23 1)) [v3_1; v3_2] ∧ AST_T_TYPE x_3_x2_1_ v3_1 ∧ AST_T_TYPE x_2_x2_2_ v3_2) ∧
  (∀x_4_x3_1_ v.
     AST_T_TYPE (Attup x_4_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Attup» 23 2)) [v2_1] ∧ LIST_TYPE AST_T_TYPE x_4_x3_1_ v2_1) ∧
  ∀x_6_x4_1_ x_5_x4_2_ v.
    AST_T_TYPE (Atapp x_6_x4_1_ x_5_x4_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Atapp» 23 3)) [v1_1; v1_2] ∧ LIST_TYPE AST_T_TYPE x_6_x4_1_ v1_1 ∧
      ID_TYPE STRING_TYPE STRING_TYPE x_5_x4_2_ v1_2 -/
def AST_T_TYPE : ast.ast_t → v → Prop
  | .Atvar x_1_x1_1_, v => ∃ v4_1, (v = (Conv (some (TypeStamp (mlit "Atvar") 23 0)) [v4_1])) ∧ (STRING_TYPE x_1_x1_1_ v4_1)
  | .Atfun x_3_x2_1_ x_2_x2_2_, v => ∃ v3_1 v3_2, (v = (Conv (some (TypeStamp (mlit "Atfun") 23 1)) [v3_1, v3_2])) ∧ ((AST_T_TYPE x_3_x2_1_ v3_1) ∧ (AST_T_TYPE x_2_x2_2_ v3_2))
  | .Attup x_4_x3_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Attup") 23 2)) [v2_1])) ∧ (Aux.AST_T_TYPE_list x_4_x3_1_ v2_1)
  | .Atapp x_6_x4_1_ x_5_x4_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Atapp") 23 3)) [v1_1, v1_2])) ∧ ((Aux.AST_T_TYPE_list x_6_x4_1_ v1_1) ∧ (ID_TYPE STRING_TYPE STRING_TYPE x_5_x4_2_ v1_2))
/- HOL4: LIST_TYPE AST_T_TYPE (the instance used above) -/
def Aux.AST_T_TYPE_list : List ast.ast_t → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ AST_T_TYPE x y ∧ Aux.AST_T_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end

mutual
/- HOL4: PAT_v Pany = Conv (SOME (TypeStamp «Pany» 24 0)) [] ∧
  (∀m. PAT_v (Pvar m) = Conv (SOME (TypeStamp «Pvar» 24 1)) [STRING_v m]) ∧
  (∀l. PAT_v (Plit l) = Conv (SOME (TypeStamp «Plit» 24 2)) [LIT_v l]) ∧
  (∀ $o l. PAT_v (Pcon $o l) = Conv (SOME (TypeStamp «Pcon» 24 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; PAT_v_aux_1 l]) ∧
  (∀p. PAT_v (Pref p) = Conv (SOME (TypeStamp «Pref» 24 4)) [PAT_v p]) ∧
  (∀p m. PAT_v (Pas p m) = Conv (SOME (TypeStamp «Pas» 24 5)) [PAT_v p; STRING_v m]) ∧
  (∀p a. PAT_v (Ptannot p a) = Conv (SOME (TypeStamp «Ptannot» 24 6)) [PAT_v p; AST_T_v a]) ∧
  PAT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. PAT_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [PAT_v h; PAT_v_aux_1 t] -/
def PAT_v : ast.pat → v
  | .Pany => Conv (some (TypeStamp (mlit "Pany") 24 0)) []
  | .Pvar m => Conv (some (TypeStamp (mlit "Pvar") 24 1)) [STRING_v m]
  | .Plit l => Conv (some (TypeStamp (mlit "Plit") 24 2)) [LIT_v l]
  | .Pcon o l => Conv (some (TypeStamp (mlit "Pcon") 24 3)) [OPTION_v (ID_v STRING_v STRING_v) o, PAT_v_aux_1 l]
  | .Pref p => Conv (some (TypeStamp (mlit "Pref") 24 4)) [PAT_v p]
  | .Pas p m => Conv (some (TypeStamp (mlit "Pas") 24 5)) [PAT_v p, STRING_v m]
  | .Ptannot p a => Conv (some (TypeStamp (mlit "Ptannot") 24 6)) [PAT_v p, AST_T_v a]
/- HOL4: PAT_v Pany = Conv (SOME (TypeStamp «Pany» 24 0)) [] ∧
  (∀m. PAT_v (Pvar m) = Conv (SOME (TypeStamp «Pvar» 24 1)) [STRING_v m]) ∧
  (∀l. PAT_v (Plit l) = Conv (SOME (TypeStamp «Plit» 24 2)) [LIT_v l]) ∧
  (∀ $o l. PAT_v (Pcon $o l) = Conv (SOME (TypeStamp «Pcon» 24 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; PAT_v_aux_1 l]) ∧
  (∀p. PAT_v (Pref p) = Conv (SOME (TypeStamp «Pref» 24 4)) [PAT_v p]) ∧
  (∀p m. PAT_v (Pas p m) = Conv (SOME (TypeStamp «Pas» 24 5)) [PAT_v p; STRING_v m]) ∧
  (∀p a. PAT_v (Ptannot p a) = Conv (SOME (TypeStamp «Ptannot» 24 6)) [PAT_v p; AST_T_v a]) ∧
  PAT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. PAT_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [PAT_v h; PAT_v_aux_1 t] -/
def PAT_v_aux_1 : List ast.pat → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [PAT_v h, PAT_v_aux_1 t]
end

mutual
/- HOL4: (∀v. PAT_TYPE Pany v ⇔ v = Conv (SOME (TypeStamp «Pany» 24 0)) []) ∧
  (∀x_1_x2_1_ v.
     PAT_TYPE (Pvar x_1_x2_1_) v ⇔ ∃v6_1. v = Conv (SOME (TypeStamp «Pvar» 24 1)) [v6_1] ∧ STRING_TYPE x_1_x2_1_ v6_1) ∧
  (∀x_2_x3_1_ v.
     PAT_TYPE (Plit x_2_x3_1_) v ⇔ ∃v5_1. v = Conv (SOME (TypeStamp «Plit» 24 2)) [v5_1] ∧ LIT_TYPE x_2_x3_1_ v5_1) ∧
  (∀x_4_x4_1_ x_3_x4_2_ v.
     PAT_TYPE (Pcon x_4_x4_1_ x_3_x4_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Pcon» 24 3)) [v4_1; v4_2] ∧
       OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) x_4_x4_1_ v4_1 ∧ LIST_TYPE PAT_TYPE x_3_x4_2_ v4_2) ∧
  (∀x_5_x5_1_ v.
     PAT_TYPE (Pref x_5_x5_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Pref» 24 4)) [v3_1] ∧ PAT_TYPE x_5_x5_1_ v3_1) ∧
  (∀x_7_x6_1_ x_6_x6_2_ v.
     PAT_TYPE (Pas x_7_x6_1_ x_6_x6_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Pas» 24 5)) [v2_1; v2_2] ∧ PAT_TYPE x_7_x6_1_ v2_1 ∧ STRING_TYPE x_6_x6_2_ v2_2) ∧
  ∀x_9_x7_1_ x_8_x7_2_ v.
    PAT_TYPE (Ptannot x_9_x7_1_ x_8_x7_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Ptannot» 24 6)) [v1_1; v1_2] ∧ PAT_TYPE x_9_x7_1_ v1_1 ∧ AST_T_TYPE x_8_x7_2_ v1_2 -/
def PAT_TYPE : ast.pat → v → Prop
  | .Pany, v => v = (Conv (some (TypeStamp (mlit "Pany") 24 0)) [])
  | .Pvar x_1_x2_1_, v => ∃ v6_1, (v = (Conv (some (TypeStamp (mlit "Pvar") 24 1)) [v6_1])) ∧ (STRING_TYPE x_1_x2_1_ v6_1)
  | .Plit x_2_x3_1_, v => ∃ v5_1, (v = (Conv (some (TypeStamp (mlit "Plit") 24 2)) [v5_1])) ∧ (LIT_TYPE x_2_x3_1_ v5_1)
  | .Pcon x_4_x4_1_ x_3_x4_2_, v => ∃ v4_1 v4_2, (v = (Conv (some (TypeStamp (mlit "Pcon") 24 3)) [v4_1, v4_2])) ∧ ((OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) x_4_x4_1_ v4_1) ∧ (Aux.PAT_TYPE_list x_3_x4_2_ v4_2))
  | .Pref x_5_x5_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Pref") 24 4)) [v3_1])) ∧ (PAT_TYPE x_5_x5_1_ v3_1)
  | .Pas x_7_x6_1_ x_6_x6_2_, v => ∃ v2_1 v2_2, (v = (Conv (some (TypeStamp (mlit "Pas") 24 5)) [v2_1, v2_2])) ∧ ((PAT_TYPE x_7_x6_1_ v2_1) ∧ (STRING_TYPE x_6_x6_2_ v2_2))
  | .Ptannot x_9_x7_1_ x_8_x7_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Ptannot") 24 6)) [v1_1, v1_2])) ∧ ((PAT_TYPE x_9_x7_1_ v1_1) ∧ (AST_T_TYPE x_8_x7_2_ v1_2))
/- HOL4: LIST_TYPE PAT_TYPE (the instance used above) -/
def Aux.PAT_TYPE_list : List ast.pat → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ PAT_TYPE x y ∧ Aux.PAT_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end

/- HOL4: LOP_v Andalso = Conv (SOME (TypeStamp «Andalso» 25 0)) [] ∧ LOP_v Orelse = Conv (SOME (TypeStamp «Orelse» 25 1)) [] -/
def LOP_v : ast.lop → v
  | .Andalso => Conv (some (TypeStamp (mlit "Andalso") 25 0)) []
  | .Orelse => Conv (some (TypeStamp (mlit "Orelse") 25 1)) []
/- HOL4: (∀v. LOP_TYPE Andalso v ⇔ v = Conv (SOME (TypeStamp «Andalso» 25 0)) []) ∧
  ∀v. LOP_TYPE Orelse v ⇔ v = Conv (SOME (TypeStamp «Orelse» 25 1)) [] -/
def LOP_TYPE : ast.lop → v → Prop
  | .Andalso, v => v = (Conv (some (TypeStamp (mlit "Andalso") 25 0)) [])
  | .Orelse, v => v = (Conv (some (TypeStamp (mlit "Orelse") 25 1)) [])
/- HOL4: SHIFT_v Asr = Conv (SOME (TypeStamp «Asr» 26 2)) [] ∧ SHIFT_v Lsl = Conv (SOME (TypeStamp «Lsl» 26 0)) [] ∧
  SHIFT_v Lsr = Conv (SOME (TypeStamp «Lsr» 26 1)) [] ∧ SHIFT_v Ror = Conv (SOME (TypeStamp «Ror» 26 3)) [] -/
def SHIFT_v : ast.shift → v
  | .Asr => Conv (some (TypeStamp (mlit "Asr") 26 2)) []
  | .Lsl => Conv (some (TypeStamp (mlit "Lsl") 26 0)) []
  | .Lsr => Conv (some (TypeStamp (mlit "Lsr") 26 1)) []
  | .Ror => Conv (some (TypeStamp (mlit "Ror") 26 3)) []
/- HOL4: (∀v. SHIFT_TYPE Lsl v ⇔ v = Conv (SOME (TypeStamp «Lsl» 26 0)) []) ∧
  (∀v. SHIFT_TYPE Lsr v ⇔ v = Conv (SOME (TypeStamp «Lsr» 26 1)) []) ∧
  (∀v. SHIFT_TYPE Asr v ⇔ v = Conv (SOME (TypeStamp «Asr» 26 2)) []) ∧
  ∀v. SHIFT_TYPE Ror v ⇔ v = Conv (SOME (TypeStamp «Ror» 26 3)) [] -/
def SHIFT_TYPE : ast.shift → v → Prop
  | .Lsl, v => v = (Conv (some (TypeStamp (mlit "Lsl") 26 0)) [])
  | .Lsr, v => v = (Conv (some (TypeStamp (mlit "Lsr") 26 1)) [])
  | .Asr, v => v = (Conv (some (TypeStamp (mlit "Asr") 26 2)) [])
  | .Ror, v => v = (Conv (some (TypeStamp (mlit "Ror") 26 3)) [])
/- HOL4: WORD_SIZE_v W64 = Conv (SOME (TypeStamp «W64» 27 1)) [] ∧ WORD_SIZE_v W8 = Conv (SOME (TypeStamp «W8» 27 0)) [] -/
def WORD_SIZE_v : ast.word_size → v
  | .W64 => Conv (some (TypeStamp (mlit "W64") 27 1)) []
  | .W8 => Conv (some (TypeStamp (mlit "W8") 27 0)) []
/- HOL4: (∀v. WORD_SIZE_TYPE W8 v ⇔ v = Conv (SOME (TypeStamp «W8» 27 0)) []) ∧
  ∀v. WORD_SIZE_TYPE W64 v ⇔ v = Conv (SOME (TypeStamp «W64» 27 1)) [] -/
def WORD_SIZE_TYPE : ast.word_size → v → Prop
  | .W8, v => v = (Conv (some (TypeStamp (mlit "W8") 27 0)) [])
  | .W64, v => v = (Conv (some (TypeStamp (mlit "W64") 27 1)) [])
/- HOL4: PRIM_v_v BoolT = Conv (SOME (TypeStamp «Boolt» 28 0)) [] ∧ PRIM_v_v IntT = Conv (SOME (TypeStamp «Intt» 28 1)) [] ∧
  PRIM_v_v CharT = Conv (SOME (TypeStamp «Chart» 28 2)) [] ∧ PRIM_v_v StrT = Conv (SOME (TypeStamp «Strt» 28 3)) [] ∧
  (∀w. PRIM_v_v (WordT w) = Conv (SOME (TypeStamp «Wordt» 28 4)) [WORD_SIZE_v w]) ∧
  PRIM_v_v Float64T = Conv (SOME (TypeStamp «Float64t» 28 5)) [] -/
def PRIM_v_v : ast.prim_type → v
  | .BoolT => Conv (some (TypeStamp (mlit "Boolt") 28 0)) []
  | .IntT => Conv (some (TypeStamp (mlit "Intt") 28 1)) []
  | .CharT => Conv (some (TypeStamp (mlit "Chart") 28 2)) []
  | .StrT => Conv (some (TypeStamp (mlit "Strt") 28 3)) []
  | .WordT w => Conv (some (TypeStamp (mlit "Wordt") 28 4)) [WORD_SIZE_v w]
  | .Float64T => Conv (some (TypeStamp (mlit "Float64t") 28 5)) []
/- HOL4: (∀v. PRIM_TYPE_TYPE BoolT v ⇔ v = Conv (SOME (TypeStamp «Boolt» 28 0)) []) ∧
  (∀v. PRIM_TYPE_TYPE IntT v ⇔ v = Conv (SOME (TypeStamp «Intt» 28 1)) []) ∧
  (∀v. PRIM_TYPE_TYPE CharT v ⇔ v = Conv (SOME (TypeStamp «Chart» 28 2)) []) ∧
  (∀v. PRIM_TYPE_TYPE StrT v ⇔ v = Conv (SOME (TypeStamp «Strt» 28 3)) []) ∧
  (∀x_1_x5_1_ v.
     PRIM_TYPE_TYPE (WordT x_1_x5_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Wordt» 28 4)) [v2_1] ∧ WORD_SIZE_TYPE x_1_x5_1_ v2_1) ∧
  ∀v. PRIM_TYPE_TYPE Float64T v ⇔ v = Conv (SOME (TypeStamp «Float64t» 28 5)) [] -/
def PRIM_TYPE_TYPE : ast.prim_type → v → Prop
  | .BoolT, v => v = (Conv (some (TypeStamp (mlit "Boolt") 28 0)) [])
  | .IntT, v => v = (Conv (some (TypeStamp (mlit "Intt") 28 1)) [])
  | .CharT, v => v = (Conv (some (TypeStamp (mlit "Chart") 28 2)) [])
  | .StrT, v => v = (Conv (some (TypeStamp (mlit "Strt") 28 3)) [])
  | .WordT x_1_x5_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Wordt") 28 4)) [v2_1])) ∧ (WORD_SIZE_TYPE x_1_x5_1_ v2_1)
  | .Float64T, v => v = (Conv (some (TypeStamp (mlit "Float64t") 28 5)) [])
/- HOL4: DIV_ROUND_v RoundDown = Conv (SOME (TypeStamp «Rounddown» 29 1)) [] ∧
  DIV_ROUND_v TowardsZero = Conv (SOME (TypeStamp «Towardszero» 29 0)) [] -/
def DIV_ROUND_v : ast.div_round → v
  | .RoundDown => Conv (some (TypeStamp (mlit "Rounddown") 29 1)) []
  | .TowardsZero => Conv (some (TypeStamp (mlit "Towardszero") 29 0)) []
/- HOL4: (∀v. DIV_ROUND_TYPE TowardsZero v ⇔ v = Conv (SOME (TypeStamp «Towardszero» 29 0)) []) ∧
  ∀v. DIV_ROUND_TYPE RoundDown v ⇔ v = Conv (SOME (TypeStamp «Rounddown» 29 1)) [] -/
def DIV_ROUND_TYPE : ast.div_round → v → Prop
  | .TowardsZero, v => v = (Conv (some (TypeStamp (mlit "Towardszero") 29 0)) [])
  | .RoundDown, v => v = (Conv (some (TypeStamp (mlit "Rounddown") 29 1)) [])
/- HOL4: ARITH_v Add = Conv (SOME (TypeStamp «Add» 30 0)) [] ∧ ARITH_v Sub = Conv (SOME (TypeStamp «Sub» 30 1)) [] ∧
  ARITH_v Mul = Conv (SOME (TypeStamp «Mul» 30 2)) [] ∧
  (∀d. ARITH_v (Div d) = Conv (SOME (TypeStamp «Div_1» 30 3)) [DIV_ROUND_v d]) ∧
  (∀d. ARITH_v (Mod d) = Conv (SOME (TypeStamp «Mod» 30 4)) [DIV_ROUND_v d]) ∧
  ARITH_v Neg = Conv (SOME (TypeStamp «Neg» 30 5)) [] ∧ ARITH_v And = Conv (SOME (TypeStamp «And» 30 6)) [] ∧
  ARITH_v Xor = Conv (SOME (TypeStamp «Xor» 30 7)) [] ∧ ARITH_v Or = Conv (SOME (TypeStamp «Or» 30 8)) [] ∧
  ARITH_v Not = Conv (SOME (TypeStamp «Not» 30 9)) [] ∧ ARITH_v Absolute = Conv (SOME (TypeStamp «Absolute» 30 10)) [] ∧
  ARITH_v Sqrt = Conv (SOME (TypeStamp «Sqrt» 30 11)) [] ∧ ARITH_v FMA = Conv (SOME (TypeStamp «Fma» 30 12)) [] ∧
  ∀s. ARITH_v (Shift s) = Conv (SOME (TypeStamp «Shift» 30 13)) [SHIFT_v s] -/
def ARITH_v : ast.arith → v
  | .Add => Conv (some (TypeStamp (mlit "Add") 30 0)) []
  | .Sub => Conv (some (TypeStamp (mlit "Sub") 30 1)) []
  | .Mul => Conv (some (TypeStamp (mlit "Mul") 30 2)) []
  | .Div d => Conv (some (TypeStamp (mlit "Div_1") 30 3)) [DIV_ROUND_v d]
  | .Mod d => Conv (some (TypeStamp (mlit "Mod") 30 4)) [DIV_ROUND_v d]
  | .Neg => Conv (some (TypeStamp (mlit "Neg") 30 5)) []
  | .And => Conv (some (TypeStamp (mlit "And") 30 6)) []
  | .Xor => Conv (some (TypeStamp (mlit "Xor") 30 7)) []
  | .Or => Conv (some (TypeStamp (mlit "Or") 30 8)) []
  | .Not => Conv (some (TypeStamp (mlit "Not") 30 9)) []
  | .Absolute => Conv (some (TypeStamp (mlit "Absolute") 30 10)) []
  | .Sqrt => Conv (some (TypeStamp (mlit "Sqrt") 30 11)) []
  | .FMA => Conv (some (TypeStamp (mlit "Fma") 30 12)) []
  | .Shift s => Conv (some (TypeStamp (mlit "Shift") 30 13)) [SHIFT_v s]
/- HOL4: (∀v. ARITH_TYPE Add v ⇔ v = Conv (SOME (TypeStamp «Add» 30 0)) []) ∧
  (∀v. ARITH_TYPE Sub v ⇔ v = Conv (SOME (TypeStamp «Sub» 30 1)) []) ∧
  (∀v. ARITH_TYPE Mul v ⇔ v = Conv (SOME (TypeStamp «Mul» 30 2)) []) ∧
  (∀x_1_x4_1_ v.
     ARITH_TYPE (Div x_1_x4_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Div_1» 30 3)) [v11_1] ∧ DIV_ROUND_TYPE x_1_x4_1_ v11_1) ∧
  (∀x_2_x5_1_ v.
     ARITH_TYPE (Mod x_2_x5_1_) v ⇔
     ∃v10_1. v = Conv (SOME (TypeStamp «Mod» 30 4)) [v10_1] ∧ DIV_ROUND_TYPE x_2_x5_1_ v10_1) ∧
  (∀v. ARITH_TYPE Neg v ⇔ v = Conv (SOME (TypeStamp «Neg» 30 5)) []) ∧
  (∀v. ARITH_TYPE And v ⇔ v = Conv (SOME (TypeStamp «And» 30 6)) []) ∧
  (∀v. ARITH_TYPE Xor v ⇔ v = Conv (SOME (TypeStamp «Xor» 30 7)) []) ∧
  (∀v. ARITH_TYPE Or v ⇔ v = Conv (SOME (TypeStamp «Or» 30 8)) []) ∧
  (∀v. ARITH_TYPE Not v ⇔ v = Conv (SOME (TypeStamp «Not» 30 9)) []) ∧
  (∀v. ARITH_TYPE Absolute v ⇔ v = Conv (SOME (TypeStamp «Absolute» 30 10)) []) ∧
  (∀v. ARITH_TYPE Sqrt v ⇔ v = Conv (SOME (TypeStamp «Sqrt» 30 11)) []) ∧
  (∀v. ARITH_TYPE FMA v ⇔ v = Conv (SOME (TypeStamp «Fma» 30 12)) []) ∧
  ∀x_3_x14_1_ v.
    ARITH_TYPE (Shift x_3_x14_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Shift» 30 13)) [v1_1] ∧ SHIFT_TYPE x_3_x14_1_ v1_1 -/
def ARITH_TYPE : ast.arith → v → Prop
  | .Add, v => v = (Conv (some (TypeStamp (mlit "Add") 30 0)) [])
  | .Sub, v => v = (Conv (some (TypeStamp (mlit "Sub") 30 1)) [])
  | .Mul, v => v = (Conv (some (TypeStamp (mlit "Mul") 30 2)) [])
  | .Div x_1_x4_1_, v => ∃ v11_1, (v = (Conv (some (TypeStamp (mlit "Div_1") 30 3)) [v11_1])) ∧ (DIV_ROUND_TYPE x_1_x4_1_ v11_1)
  | .Mod x_2_x5_1_, v => ∃ v10_1, (v = (Conv (some (TypeStamp (mlit "Mod") 30 4)) [v10_1])) ∧ (DIV_ROUND_TYPE x_2_x5_1_ v10_1)
  | .Neg, v => v = (Conv (some (TypeStamp (mlit "Neg") 30 5)) [])
  | .And, v => v = (Conv (some (TypeStamp (mlit "And") 30 6)) [])
  | .Xor, v => v = (Conv (some (TypeStamp (mlit "Xor") 30 7)) [])
  | .Or, v => v = (Conv (some (TypeStamp (mlit "Or") 30 8)) [])
  | .Not, v => v = (Conv (some (TypeStamp (mlit "Not") 30 9)) [])
  | .Absolute, v => v = (Conv (some (TypeStamp (mlit "Absolute") 30 10)) [])
  | .Sqrt, v => v = (Conv (some (TypeStamp (mlit "Sqrt") 30 11)) [])
  | .FMA, v => v = (Conv (some (TypeStamp (mlit "Fma") 30 12)) [])
  | .Shift x_3_x14_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Shift") 30 13)) [v1_1])) ∧ (SHIFT_TYPE x_3_x14_1_ v1_1)
/- HOL4: OPB_v Geq = Conv (SOME (TypeStamp «Geq» 31 3)) [] ∧ OPB_v Gt = Conv (SOME (TypeStamp «Gt» 31 1)) [] ∧
  OPB_v Leq = Conv (SOME (TypeStamp «Leq» 31 2)) [] ∧ OPB_v Lt = Conv (SOME (TypeStamp «Lt» 31 0)) [] -/
def OPB_v : ast.opb → v
  | .Geq => Conv (some (TypeStamp (mlit "Geq") 31 3)) []
  | .Gt => Conv (some (TypeStamp (mlit "Gt") 31 1)) []
  | .Leq => Conv (some (TypeStamp (mlit "Leq") 31 2)) []
  | .Lt => Conv (some (TypeStamp (mlit "Lt") 31 0)) []
/- HOL4: (∀v. OPB_TYPE Lt v ⇔ v = Conv (SOME (TypeStamp «Lt» 31 0)) []) ∧
  (∀v. OPB_TYPE Gt v ⇔ v = Conv (SOME (TypeStamp «Gt» 31 1)) []) ∧
  (∀v. OPB_TYPE Leq v ⇔ v = Conv (SOME (TypeStamp «Leq» 31 2)) []) ∧
  ∀v. OPB_TYPE Geq v ⇔ v = Conv (SOME (TypeStamp «Geq» 31 3)) [] -/
def OPB_TYPE : ast.opb → v → Prop
  | .Lt, v => v = (Conv (some (TypeStamp (mlit "Lt") 31 0)) [])
  | .Gt, v => v = (Conv (some (TypeStamp (mlit "Gt") 31 1)) [])
  | .Leq, v => v = (Conv (some (TypeStamp (mlit "Leq") 31 2)) [])
  | .Geq, v => v = (Conv (some (TypeStamp (mlit "Geq") 31 3)) [])
/- HOL4: TEST_v Equal = Conv (SOME (TypeStamp «Equal_1» 32 0)) [] ∧
  (∀ $o. TEST_v (Compare $o) = Conv (SOME (TypeStamp «Compare» 32 1)) [OPB_v $o]) ∧
  ∀ $o. TEST_v (AltCompare $o) = Conv (SOME (TypeStamp «Altcompare» 32 2)) [OPB_v $o] -/
def TEST_v : ast.test → v
  | .Equal => Conv (some (TypeStamp (mlit "Equal_1") 32 0)) []
  | .Compare o => Conv (some (TypeStamp (mlit "Compare") 32 1)) [OPB_v o]
  | .AltCompare o => Conv (some (TypeStamp (mlit "Altcompare") 32 2)) [OPB_v o]
/- HOL4: (∀v. TEST_TYPE Equal v ⇔ v = Conv (SOME (TypeStamp «Equal_1» 32 0)) []) ∧
  (∀x_1_x2_1_ v.
     TEST_TYPE (Compare x_1_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Compare» 32 1)) [v2_1] ∧ OPB_TYPE x_1_x2_1_ v2_1) ∧
  ∀x_2_x3_1_ v.
    TEST_TYPE (AltCompare x_2_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Altcompare» 32 2)) [v1_1] ∧ OPB_TYPE x_2_x3_1_ v1_1 -/
def TEST_TYPE : ast.test → v → Prop
  | .Equal, v => v = (Conv (some (TypeStamp (mlit "Equal_1") 32 0)) [])
  | .Compare x_1_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Compare") 32 1)) [v2_1])) ∧ (OPB_TYPE x_1_x2_1_ v2_1)
  | .AltCompare x_2_x3_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Altcompare") 32 2)) [v1_1])) ∧ (OPB_TYPE x_2_x3_1_ v1_1)
/- HOL4: THUNK_MODE_v Evaluated = Conv (SOME (TypeStamp «Evaluated» 33 0)) [] ∧
  THUNK_MODE_v NotEvaluated = Conv (SOME (TypeStamp «Notevaluated» 33 1)) [] -/
def THUNK_MODE_v : ast.thunk_mode → v
  | .Evaluated => Conv (some (TypeStamp (mlit "Evaluated") 33 0)) []
  | .NotEvaluated => Conv (some (TypeStamp (mlit "Notevaluated") 33 1)) []
/- HOL4: (∀v. THUNK_MODE_TYPE Evaluated v ⇔ v = Conv (SOME (TypeStamp «Evaluated» 33 0)) []) ∧
  ∀v. THUNK_MODE_TYPE NotEvaluated v ⇔ v = Conv (SOME (TypeStamp «Notevaluated» 33 1)) [] -/
def THUNK_MODE_TYPE : ast.thunk_mode → v → Prop
  | .Evaluated, v => v = (Conv (some (TypeStamp (mlit "Evaluated") 33 0)) [])
  | .NotEvaluated, v => v = (Conv (some (TypeStamp (mlit "Notevaluated") 33 1)) [])
/- HOL4: (∀t. THUNK_OP_v (AllocThunk t) = Conv (SOME (TypeStamp «Allocthunk» 34 0)) [THUNK_MODE_v t]) ∧
  (∀t. THUNK_OP_v (UpdateThunk t) = Conv (SOME (TypeStamp «Updatethunk» 34 1)) [THUNK_MODE_v t]) ∧
  THUNK_OP_v ForceThunk = Conv (SOME (TypeStamp «Forcethunk» 34 2)) [] -/
def THUNK_OP_v : ast.thunk_op → v
  | .AllocThunk t => Conv (some (TypeStamp (mlit "Allocthunk") 34 0)) [THUNK_MODE_v t]
  | .UpdateThunk t => Conv (some (TypeStamp (mlit "Updatethunk") 34 1)) [THUNK_MODE_v t]
  | .ForceThunk => Conv (some (TypeStamp (mlit "Forcethunk") 34 2)) []
/- HOL4: (∀x_1_x1_1_ v.
     THUNK_OP_TYPE (AllocThunk x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Allocthunk» 34 0)) [v3_1] ∧ THUNK_MODE_TYPE x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     THUNK_OP_TYPE (UpdateThunk x_2_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Updatethunk» 34 1)) [v2_1] ∧ THUNK_MODE_TYPE x_2_x2_1_ v2_1) ∧
  ∀v. THUNK_OP_TYPE ForceThunk v ⇔ v = Conv (SOME (TypeStamp «Forcethunk» 34 2)) [] -/
def THUNK_OP_TYPE : ast.thunk_op → v → Prop
  | .AllocThunk x_1_x1_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Allocthunk") 34 0)) [v3_1])) ∧ (THUNK_MODE_TYPE x_1_x1_1_ v3_1)
  | .UpdateThunk x_2_x2_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Updatethunk") 34 1)) [v2_1])) ∧ (THUNK_MODE_TYPE x_2_x2_1_ v2_1)
  | .ForceThunk, v => v = (Conv (some (TypeStamp (mlit "Forcethunk") 34 2)) [])
/- HOL4: (∀a p. OP_v (Arith a p) = Conv (SOME (TypeStamp «Arith» 35 0)) [ARITH_v a; PRIM_v_v p]) ∧
  (∀a. OP_v (UnsafeIndexArith a) = Conv (SOME (TypeStamp «Unsafeindexarith» 35 1)) [ARITH_v a]) ∧
  (∀t. OP_v (UnsafeIndexTest t) = Conv (SOME (TypeStamp «Unsafeindextest» 35 2)) [TEST_v t]) ∧
  (∀p p0. OP_v (FromTo p p0) = Conv (SOME (TypeStamp «Fromto» 35 3)) [PRIM_v_v p; PRIM_v_v p0]) ∧
  OP_v Equality = Conv (SOME (TypeStamp «Equality» 35 4)) [] ∧
  OP_v PolyCompare = Conv (SOME (TypeStamp «Polycompare» 35 5)) [] ∧
  OP_v PtrEq = Conv (SOME (TypeStamp «Ptreq» 35 6)) [] ∧
  (∀t p. OP_v (Test t p) = Conv (SOME (TypeStamp «Test» 35 7)) [TEST_v t; PRIM_v_v p]) ∧
  OP_v Opapp = Conv (SOME (TypeStamp «Opapp» 35 8)) [] ∧ OP_v Opassign = Conv (SOME (TypeStamp «Opassign» 35 9)) [] ∧
  OP_v Opref = Conv (SOME (TypeStamp «Opref» 35 10)) [] ∧ OP_v Opderef = Conv (SOME (TypeStamp «Opderef» 35 11)) [] ∧
  OP_v Aw8alloc = Conv (SOME (TypeStamp «Aw8alloc» 35 12)) [] ∧
  OP_v Aw8sub = Conv (SOME (TypeStamp «Aw8sub» 35 13)) [] ∧
  OP_v Aw8length = Conv (SOME (TypeStamp «Aw8length» 35 14)) [] ∧
  OP_v Aw8ScanEq = Conv (SOME (TypeStamp «Aw8scaneq» 35 15)) [] ∧
  OP_v Aw8ScanNeq = Conv (SOME (TypeStamp «Aw8scanneq» 35 16)) [] ∧
  OP_v Aw8update = Conv (SOME (TypeStamp «Aw8update» 35 17)) [] ∧
  OP_v Aw8subBit = Conv (SOME (TypeStamp «Aw8subbit» 35 18)) [] ∧
  OP_v Aw8updateBit = Conv (SOME (TypeStamp «Aw8updatebit» 35 19)) [] ∧
  OP_v CopyStrStr = Conv (SOME (TypeStamp «Copystrstr» 35 20)) [] ∧
  OP_v CopyStrAw8 = Conv (SOME (TypeStamp «Copystraw8» 35 21)) [] ∧
  OP_v CopyAw8Str = Conv (SOME (TypeStamp «Copyaw8str» 35 22)) [] ∧
  OP_v CopyAw8Aw8 = Conv (SOME (TypeStamp «Copyaw8aw8» 35 23)) [] ∧
  OP_v CopyVecVec = Conv (SOME (TypeStamp «Copyvecvec» 35 24)) [] ∧
  OP_v CopyVecArr = Conv (SOME (TypeStamp «Copyvecarr» 35 25)) [] ∧
  OP_v CopyArrVec = Conv (SOME (TypeStamp «Copyarrvec» 35 26)) [] ∧
  OP_v CopyArrArr = Conv (SOME (TypeStamp «Copyarrarr» 35 27)) [] ∧
  OP_v XorAw8Str_unsafe = Conv (SOME (TypeStamp «Xoraw8str_unsafe» 35 28)) [] ∧
  OP_v Implode = Conv (SOME (TypeStamp «Implode» 35 29)) [] ∧
  OP_v Explode = Conv (SOME (TypeStamp «Explode» 35 30)) [] ∧ OP_v Strsub = Conv (SOME (TypeStamp «Strsub» 35 31)) [] ∧
  OP_v Strlen = Conv (SOME (TypeStamp «Strlen» 35 32)) [] ∧
  OP_v StrScanEq = Conv (SOME (TypeStamp «Strscaneq» 35 33)) [] ∧
  OP_v StrScanNeq = Conv (SOME (TypeStamp «Strscanneq» 35 34)) [] ∧
  OP_v Strcat = Conv (SOME (TypeStamp «Strcat» 35 35)) [] ∧
  OP_v VfromList = Conv (SOME (TypeStamp «Vfromlist» 35 36)) [] ∧ OP_v Vsub = Conv (SOME (TypeStamp «Vsub» 35 37)) [] ∧
  OP_v Vlength = Conv (SOME (TypeStamp «Vlength» 35 38)) [] ∧ OP_v Aalloc = Conv (SOME (TypeStamp «Aalloc» 35 39)) [] ∧
  OP_v AallocEmpty = Conv (SOME (TypeStamp «Aallocempty» 35 40)) [] ∧
  OP_v AallocFixed = Conv (SOME (TypeStamp «Aallocfixed» 35 41)) [] ∧
  OP_v Asub = Conv (SOME (TypeStamp «Asub» 35 42)) [] ∧ OP_v Alength = Conv (SOME (TypeStamp «Alength» 35 43)) [] ∧
  OP_v Aupdate = Conv (SOME (TypeStamp «Aupdate» 35 44)) [] ∧
  OP_v Strsub_unsafe = Conv (SOME (TypeStamp «Strsub_unsafe» 35 45)) [] ∧
  OP_v Vsub_unsafe = Conv (SOME (TypeStamp «Vsub_unsafe» 35 46)) [] ∧
  OP_v Asub_unsafe = Conv (SOME (TypeStamp «Asub_unsafe» 35 47)) [] ∧
  OP_v Aupdate_unsafe = Conv (SOME (TypeStamp «Aupdate_unsafe» 35 48)) [] ∧
  OP_v Aw8sub_unsafe = Conv (SOME (TypeStamp «Aw8sub_unsafe» 35 49)) [] ∧
  OP_v Aw8update_unsafe = Conv (SOME (TypeStamp «Aw8update_unsafe» 35 50)) [] ∧
  OP_v Aw8subBit_unsafe = Conv (SOME (TypeStamp «Aw8subbit_unsafe» 35 51)) [] ∧
  OP_v Aw8updateBit_unsafe = Conv (SOME (TypeStamp «Aw8updatebit_unsafe» 35 52)) [] ∧
  (∀t. OP_v (ThunkOp t) = Conv (SOME (TypeStamp «Thunkop» 35 53)) [THUNK_OP_v t]) ∧
  OP_v ListAppend = Conv (SOME (TypeStamp «Listappend» 35 54)) [] ∧
  OP_v ConfigGC = Conv (SOME (TypeStamp «Configgc» 35 55)) [] ∧
  (∀m. OP_v (FFI m) = Conv (SOME (TypeStamp «Ffi» 35 56)) [STRING_v m]) ∧
  OP_v Eval = Conv (SOME (TypeStamp «Eval» 35 57)) [] ∧ OP_v Env_id = Conv (SOME (TypeStamp «Env_id» 35 58)) [] -/
def OP_v : ast.op → v
  | .Arith a p => Conv (some (TypeStamp (mlit "Arith") 35 0)) [ARITH_v a, PRIM_v_v p]
  | .UnsafeIndexArith a => Conv (some (TypeStamp (mlit "Unsafeindexarith") 35 1)) [ARITH_v a]
  | .UnsafeIndexTest t => Conv (some (TypeStamp (mlit "Unsafeindextest") 35 2)) [TEST_v t]
  | .FromTo p p0 => Conv (some (TypeStamp (mlit "Fromto") 35 3)) [PRIM_v_v p, PRIM_v_v p0]
  | .Equality => Conv (some (TypeStamp (mlit "Equality") 35 4)) []
  | .PolyCompare => Conv (some (TypeStamp (mlit "Polycompare") 35 5)) []
  | .PtrEq => Conv (some (TypeStamp (mlit "Ptreq") 35 6)) []
  | .Test t p => Conv (some (TypeStamp (mlit "Test") 35 7)) [TEST_v t, PRIM_v_v p]
  | .Opapp => Conv (some (TypeStamp (mlit "Opapp") 35 8)) []
  | .Opassign => Conv (some (TypeStamp (mlit "Opassign") 35 9)) []
  | .Opref => Conv (some (TypeStamp (mlit "Opref") 35 10)) []
  | .Opderef => Conv (some (TypeStamp (mlit "Opderef") 35 11)) []
  | .Aw8alloc => Conv (some (TypeStamp (mlit "Aw8alloc") 35 12)) []
  | .Aw8sub => Conv (some (TypeStamp (mlit "Aw8sub") 35 13)) []
  | .Aw8length => Conv (some (TypeStamp (mlit "Aw8length") 35 14)) []
  | .Aw8ScanEq => Conv (some (TypeStamp (mlit "Aw8scaneq") 35 15)) []
  | .Aw8ScanNeq => Conv (some (TypeStamp (mlit "Aw8scanneq") 35 16)) []
  | .Aw8update => Conv (some (TypeStamp (mlit "Aw8update") 35 17)) []
  | .Aw8subBit => Conv (some (TypeStamp (mlit "Aw8subbit") 35 18)) []
  | .Aw8updateBit => Conv (some (TypeStamp (mlit "Aw8updatebit") 35 19)) []
  | .CopyStrStr => Conv (some (TypeStamp (mlit "Copystrstr") 35 20)) []
  | .CopyStrAw8 => Conv (some (TypeStamp (mlit "Copystraw8") 35 21)) []
  | .CopyAw8Str => Conv (some (TypeStamp (mlit "Copyaw8str") 35 22)) []
  | .CopyAw8Aw8 => Conv (some (TypeStamp (mlit "Copyaw8aw8") 35 23)) []
  | .CopyVecVec => Conv (some (TypeStamp (mlit "Copyvecvec") 35 24)) []
  | .CopyVecArr => Conv (some (TypeStamp (mlit "Copyvecarr") 35 25)) []
  | .CopyArrVec => Conv (some (TypeStamp (mlit "Copyarrvec") 35 26)) []
  | .CopyArrArr => Conv (some (TypeStamp (mlit "Copyarrarr") 35 27)) []
  | .XorAw8Str_unsafe => Conv (some (TypeStamp (mlit "Xoraw8str_unsafe") 35 28)) []
  | .Implode => Conv (some (TypeStamp (mlit "Implode") 35 29)) []
  | .Explode => Conv (some (TypeStamp (mlit "Explode") 35 30)) []
  | .Strsub => Conv (some (TypeStamp (mlit "Strsub") 35 31)) []
  | .Strlen => Conv (some (TypeStamp (mlit "Strlen") 35 32)) []
  | .StrScanEq => Conv (some (TypeStamp (mlit "Strscaneq") 35 33)) []
  | .StrScanNeq => Conv (some (TypeStamp (mlit "Strscanneq") 35 34)) []
  | .Strcat => Conv (some (TypeStamp (mlit "Strcat") 35 35)) []
  | .VfromList => Conv (some (TypeStamp (mlit "Vfromlist") 35 36)) []
  | .Vsub => Conv (some (TypeStamp (mlit "Vsub") 35 37)) []
  | .Vlength => Conv (some (TypeStamp (mlit "Vlength") 35 38)) []
  | .Aalloc => Conv (some (TypeStamp (mlit "Aalloc") 35 39)) []
  | .AallocEmpty => Conv (some (TypeStamp (mlit "Aallocempty") 35 40)) []
  | .AallocFixed => Conv (some (TypeStamp (mlit "Aallocfixed") 35 41)) []
  | .Asub => Conv (some (TypeStamp (mlit "Asub") 35 42)) []
  | .Alength => Conv (some (TypeStamp (mlit "Alength") 35 43)) []
  | .Aupdate => Conv (some (TypeStamp (mlit "Aupdate") 35 44)) []
  | .Strsub_unsafe => Conv (some (TypeStamp (mlit "Strsub_unsafe") 35 45)) []
  | .Vsub_unsafe => Conv (some (TypeStamp (mlit "Vsub_unsafe") 35 46)) []
  | .Asub_unsafe => Conv (some (TypeStamp (mlit "Asub_unsafe") 35 47)) []
  | .Aupdate_unsafe => Conv (some (TypeStamp (mlit "Aupdate_unsafe") 35 48)) []
  | .Aw8sub_unsafe => Conv (some (TypeStamp (mlit "Aw8sub_unsafe") 35 49)) []
  | .Aw8update_unsafe => Conv (some (TypeStamp (mlit "Aw8update_unsafe") 35 50)) []
  | .Aw8subBit_unsafe => Conv (some (TypeStamp (mlit "Aw8subbit_unsafe") 35 51)) []
  | .Aw8updateBit_unsafe => Conv (some (TypeStamp (mlit "Aw8updatebit_unsafe") 35 52)) []
  | .ThunkOp t => Conv (some (TypeStamp (mlit "Thunkop") 35 53)) [THUNK_OP_v t]
  | .ListAppend => Conv (some (TypeStamp (mlit "Listappend") 35 54)) []
  | .ConfigGC => Conv (some (TypeStamp (mlit "Configgc") 35 55)) []
  | .FFI m => Conv (some (TypeStamp (mlit "Ffi") 35 56)) [STRING_v m]
  | .Eval => Conv (some (TypeStamp (mlit "Eval") 35 57)) []
  | .Env_id => Conv (some (TypeStamp (mlit "Env_id") 35 58)) []
/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     OP_TYPE (Arith x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v59_1 v59_2.
       v = Conv (SOME (TypeStamp «Arith» 35 0)) [v59_1; v59_2] ∧ ARITH_TYPE x_2_x1_1_ v59_1 ∧
       PRIM_TYPE_TYPE x_1_x1_2_ v59_2) ∧
  (∀x_3_x2_1_ v.
     OP_TYPE (UnsafeIndexArith x_3_x2_1_) v ⇔
     ∃v58_1. v = Conv (SOME (TypeStamp «Unsafeindexarith» 35 1)) [v58_1] ∧ ARITH_TYPE x_3_x2_1_ v58_1) ∧
  (∀x_4_x3_1_ v.
     OP_TYPE (UnsafeIndexTest x_4_x3_1_) v ⇔
     ∃v57_1. v = Conv (SOME (TypeStamp «Unsafeindextest» 35 2)) [v57_1] ∧ TEST_TYPE x_4_x3_1_ v57_1) ∧
  (∀x_6_x4_1_ x_5_x4_2_ v.
     OP_TYPE (FromTo x_6_x4_1_ x_5_x4_2_) v ⇔
     ∃v56_1 v56_2.
       v = Conv (SOME (TypeStamp «Fromto» 35 3)) [v56_1; v56_2] ∧ PRIM_TYPE_TYPE x_6_x4_1_ v56_1 ∧
       PRIM_TYPE_TYPE x_5_x4_2_ v56_2) ∧ (∀v. OP_TYPE Equality v ⇔ v = Conv (SOME (TypeStamp «Equality» 35 4)) []) ∧
  (∀v. OP_TYPE PolyCompare v ⇔ v = Conv (SOME (TypeStamp «Polycompare» 35 5)) []) ∧
  (∀v. OP_TYPE PtrEq v ⇔ v = Conv (SOME (TypeStamp «Ptreq» 35 6)) []) ∧
  (∀x_8_x8_1_ x_7_x8_2_ v.
     OP_TYPE (Test x_8_x8_1_ x_7_x8_2_) v ⇔
     ∃v52_1 v52_2.
       v = Conv (SOME (TypeStamp «Test» 35 7)) [v52_1; v52_2] ∧ TEST_TYPE x_8_x8_1_ v52_1 ∧
       PRIM_TYPE_TYPE x_7_x8_2_ v52_2) ∧ (∀v. OP_TYPE Opapp v ⇔ v = Conv (SOME (TypeStamp «Opapp» 35 8)) []) ∧
  (∀v. OP_TYPE Opassign v ⇔ v = Conv (SOME (TypeStamp «Opassign» 35 9)) []) ∧
  (∀v. OP_TYPE Opref v ⇔ v = Conv (SOME (TypeStamp «Opref» 35 10)) []) ∧
  (∀v. OP_TYPE Opderef v ⇔ v = Conv (SOME (TypeStamp «Opderef» 35 11)) []) ∧
  (∀v. OP_TYPE Aw8alloc v ⇔ v = Conv (SOME (TypeStamp «Aw8alloc» 35 12)) []) ∧
  (∀v. OP_TYPE Aw8sub v ⇔ v = Conv (SOME (TypeStamp «Aw8sub» 35 13)) []) ∧
  (∀v. OP_TYPE Aw8length v ⇔ v = Conv (SOME (TypeStamp «Aw8length» 35 14)) []) ∧
  (∀v. OP_TYPE Aw8ScanEq v ⇔ v = Conv (SOME (TypeStamp «Aw8scaneq» 35 15)) []) ∧
  (∀v. OP_TYPE Aw8ScanNeq v ⇔ v = Conv (SOME (TypeStamp «Aw8scanneq» 35 16)) []) ∧
  (∀v. OP_TYPE Aw8update v ⇔ v = Conv (SOME (TypeStamp «Aw8update» 35 17)) []) ∧
  (∀v. OP_TYPE Aw8subBit v ⇔ v = Conv (SOME (TypeStamp «Aw8subbit» 35 18)) []) ∧
  (∀v. OP_TYPE Aw8updateBit v ⇔ v = Conv (SOME (TypeStamp «Aw8updatebit» 35 19)) []) ∧
  (∀v. OP_TYPE CopyStrStr v ⇔ v = Conv (SOME (TypeStamp «Copystrstr» 35 20)) []) ∧
  (∀v. OP_TYPE CopyStrAw8 v ⇔ v = Conv (SOME (TypeStamp «Copystraw8» 35 21)) []) ∧
  (∀v. OP_TYPE CopyAw8Str v ⇔ v = Conv (SOME (TypeStamp «Copyaw8str» 35 22)) []) ∧
  (∀v. OP_TYPE CopyAw8Aw8 v ⇔ v = Conv (SOME (TypeStamp «Copyaw8aw8» 35 23)) []) ∧
  (∀v. OP_TYPE CopyVecVec v ⇔ v = Conv (SOME (TypeStamp «Copyvecvec» 35 24)) []) ∧
  (∀v. OP_TYPE CopyVecArr v ⇔ v = Conv (SOME (TypeStamp «Copyvecarr» 35 25)) []) ∧
  (∀v. OP_TYPE CopyArrVec v ⇔ v = Conv (SOME (TypeStamp «Copyarrvec» 35 26)) []) ∧
  (∀v. OP_TYPE CopyArrArr v ⇔ v = Conv (SOME (TypeStamp «Copyarrarr» 35 27)) []) ∧
  (∀v. OP_TYPE XorAw8Str_unsafe v ⇔ v = Conv (SOME (TypeStamp «Xoraw8str_unsafe» 35 28)) []) ∧
  (∀v. OP_TYPE Implode v ⇔ v = Conv (SOME (TypeStamp «Implode» 35 29)) []) ∧
  (∀v. OP_TYPE Explode v ⇔ v = Conv (SOME (TypeStamp «Explode» 35 30)) []) ∧
  (∀v. OP_TYPE Strsub v ⇔ v = Conv (SOME (TypeStamp «Strsub» 35 31)) []) ∧
  (∀v. OP_TYPE Strlen v ⇔ v = Conv (SOME (TypeStamp «Strlen» 35 32)) []) ∧
  (∀v. OP_TYPE StrScanEq v ⇔ v = Conv (SOME (TypeStamp «Strscaneq» 35 33)) []) ∧
  (∀v. OP_TYPE StrScanNeq v ⇔ v = Conv (SOME (TypeStamp «Strscanneq» 35 34)) []) ∧
  (∀v. OP_TYPE Strcat v ⇔ v = Conv (SOME (TypeStamp «Strcat» 35 35)) []) ∧
  (∀v. OP_TYPE VfromList v ⇔ v = Conv (SOME (TypeStamp «Vfromlist» 35 36)) []) ∧
  (∀v. OP_TYPE Vsub v ⇔ v = Conv (SOME (TypeStamp «Vsub» 35 37)) []) ∧
  (∀v. OP_TYPE Vlength v ⇔ v = Conv (SOME (TypeStamp «Vlength» 35 38)) []) ∧
  (∀v. OP_TYPE Aalloc v ⇔ v = Conv (SOME (TypeStamp «Aalloc» 35 39)) []) ∧
  (∀v. OP_TYPE AallocEmpty v ⇔ v = Conv (SOME (TypeStamp «Aallocempty» 35 40)) []) ∧
  (∀v. OP_TYPE AallocFixed v ⇔ v = Conv (SOME (TypeStamp «Aallocfixed» 35 41)) []) ∧
  (∀v. OP_TYPE Asub v ⇔ v = Conv (SOME (TypeStamp «Asub» 35 42)) []) ∧
  (∀v. OP_TYPE Alength v ⇔ v = Conv (SOME (TypeStamp «Alength» 35 43)) []) ∧
  (∀v. OP_TYPE Aupdate v ⇔ v = Conv (SOME (TypeStamp «Aupdate» 35 44)) []) ∧
  (∀v. OP_TYPE Strsub_unsafe v ⇔ v = Conv (SOME (TypeStamp «Strsub_unsafe» 35 45)) []) ∧
  (∀v. OP_TYPE Vsub_unsafe v ⇔ v = Conv (SOME (TypeStamp «Vsub_unsafe» 35 46)) []) ∧
  (∀v. OP_TYPE Asub_unsafe v ⇔ v = Conv (SOME (TypeStamp «Asub_unsafe» 35 47)) []) ∧
  (∀v. OP_TYPE Aupdate_unsafe v ⇔ v = Conv (SOME (TypeStamp «Aupdate_unsafe» 35 48)) []) ∧
  (∀v. OP_TYPE Aw8sub_unsafe v ⇔ v = Conv (SOME (TypeStamp «Aw8sub_unsafe» 35 49)) []) ∧
  (∀v. OP_TYPE Aw8update_unsafe v ⇔ v = Conv (SOME (TypeStamp «Aw8update_unsafe» 35 50)) []) ∧
  (∀v. OP_TYPE Aw8subBit_unsafe v ⇔ v = Conv (SOME (TypeStamp «Aw8subbit_unsafe» 35 51)) []) ∧
  (∀v. OP_TYPE Aw8updateBit_unsafe v ⇔ v = Conv (SOME (TypeStamp «Aw8updatebit_unsafe» 35 52)) []) ∧
  (∀x_9_x54_1_ v.
     OP_TYPE (ThunkOp x_9_x54_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Thunkop» 35 53)) [v6_1] ∧ THUNK_OP_TYPE x_9_x54_1_ v6_1) ∧
  (∀v. OP_TYPE ListAppend v ⇔ v = Conv (SOME (TypeStamp «Listappend» 35 54)) []) ∧
  (∀v. OP_TYPE ConfigGC v ⇔ v = Conv (SOME (TypeStamp «Configgc» 35 55)) []) ∧
  (∀x_10_x57_1_ v.
     OP_TYPE (FFI x_10_x57_1_) v ⇔ ∃v3_1. v = Conv (SOME (TypeStamp «Ffi» 35 56)) [v3_1] ∧ STRING_TYPE x_10_x57_1_ v3_1) ∧
  (∀v. OP_TYPE Eval v ⇔ v = Conv (SOME (TypeStamp «Eval» 35 57)) []) ∧
  ∀v. OP_TYPE Env_id v ⇔ v = Conv (SOME (TypeStamp «Env_id» 35 58)) [] -/
def OP_TYPE : ast.op → v → Prop
  | .Arith x_2_x1_1_ x_1_x1_2_, v => ∃ v59_1 v59_2, (v = (Conv (some (TypeStamp (mlit "Arith") 35 0)) [v59_1, v59_2])) ∧ ((ARITH_TYPE x_2_x1_1_ v59_1) ∧ (PRIM_TYPE_TYPE x_1_x1_2_ v59_2))
  | .UnsafeIndexArith x_3_x2_1_, v => ∃ v58_1, (v = (Conv (some (TypeStamp (mlit "Unsafeindexarith") 35 1)) [v58_1])) ∧ (ARITH_TYPE x_3_x2_1_ v58_1)
  | .UnsafeIndexTest x_4_x3_1_, v => ∃ v57_1, (v = (Conv (some (TypeStamp (mlit "Unsafeindextest") 35 2)) [v57_1])) ∧ (TEST_TYPE x_4_x3_1_ v57_1)
  | .FromTo x_6_x4_1_ x_5_x4_2_, v => ∃ v56_1 v56_2, (v = (Conv (some (TypeStamp (mlit "Fromto") 35 3)) [v56_1, v56_2])) ∧ ((PRIM_TYPE_TYPE x_6_x4_1_ v56_1) ∧ (PRIM_TYPE_TYPE x_5_x4_2_ v56_2))
  | .Equality, v => v = (Conv (some (TypeStamp (mlit "Equality") 35 4)) [])
  | .PolyCompare, v => v = (Conv (some (TypeStamp (mlit "Polycompare") 35 5)) [])
  | .PtrEq, v => v = (Conv (some (TypeStamp (mlit "Ptreq") 35 6)) [])
  | .Test x_8_x8_1_ x_7_x8_2_, v => ∃ v52_1 v52_2, (v = (Conv (some (TypeStamp (mlit "Test") 35 7)) [v52_1, v52_2])) ∧ ((TEST_TYPE x_8_x8_1_ v52_1) ∧ (PRIM_TYPE_TYPE x_7_x8_2_ v52_2))
  | .Opapp, v => v = (Conv (some (TypeStamp (mlit "Opapp") 35 8)) [])
  | .Opassign, v => v = (Conv (some (TypeStamp (mlit "Opassign") 35 9)) [])
  | .Opref, v => v = (Conv (some (TypeStamp (mlit "Opref") 35 10)) [])
  | .Opderef, v => v = (Conv (some (TypeStamp (mlit "Opderef") 35 11)) [])
  | .Aw8alloc, v => v = (Conv (some (TypeStamp (mlit "Aw8alloc") 35 12)) [])
  | .Aw8sub, v => v = (Conv (some (TypeStamp (mlit "Aw8sub") 35 13)) [])
  | .Aw8length, v => v = (Conv (some (TypeStamp (mlit "Aw8length") 35 14)) [])
  | .Aw8ScanEq, v => v = (Conv (some (TypeStamp (mlit "Aw8scaneq") 35 15)) [])
  | .Aw8ScanNeq, v => v = (Conv (some (TypeStamp (mlit "Aw8scanneq") 35 16)) [])
  | .Aw8update, v => v = (Conv (some (TypeStamp (mlit "Aw8update") 35 17)) [])
  | .Aw8subBit, v => v = (Conv (some (TypeStamp (mlit "Aw8subbit") 35 18)) [])
  | .Aw8updateBit, v => v = (Conv (some (TypeStamp (mlit "Aw8updatebit") 35 19)) [])
  | .CopyStrStr, v => v = (Conv (some (TypeStamp (mlit "Copystrstr") 35 20)) [])
  | .CopyStrAw8, v => v = (Conv (some (TypeStamp (mlit "Copystraw8") 35 21)) [])
  | .CopyAw8Str, v => v = (Conv (some (TypeStamp (mlit "Copyaw8str") 35 22)) [])
  | .CopyAw8Aw8, v => v = (Conv (some (TypeStamp (mlit "Copyaw8aw8") 35 23)) [])
  | .CopyVecVec, v => v = (Conv (some (TypeStamp (mlit "Copyvecvec") 35 24)) [])
  | .CopyVecArr, v => v = (Conv (some (TypeStamp (mlit "Copyvecarr") 35 25)) [])
  | .CopyArrVec, v => v = (Conv (some (TypeStamp (mlit "Copyarrvec") 35 26)) [])
  | .CopyArrArr, v => v = (Conv (some (TypeStamp (mlit "Copyarrarr") 35 27)) [])
  | .XorAw8Str_unsafe, v => v = (Conv (some (TypeStamp (mlit "Xoraw8str_unsafe") 35 28)) [])
  | .Implode, v => v = (Conv (some (TypeStamp (mlit "Implode") 35 29)) [])
  | .Explode, v => v = (Conv (some (TypeStamp (mlit "Explode") 35 30)) [])
  | .Strsub, v => v = (Conv (some (TypeStamp (mlit "Strsub") 35 31)) [])
  | .Strlen, v => v = (Conv (some (TypeStamp (mlit "Strlen") 35 32)) [])
  | .StrScanEq, v => v = (Conv (some (TypeStamp (mlit "Strscaneq") 35 33)) [])
  | .StrScanNeq, v => v = (Conv (some (TypeStamp (mlit "Strscanneq") 35 34)) [])
  | .Strcat, v => v = (Conv (some (TypeStamp (mlit "Strcat") 35 35)) [])
  | .VfromList, v => v = (Conv (some (TypeStamp (mlit "Vfromlist") 35 36)) [])
  | .Vsub, v => v = (Conv (some (TypeStamp (mlit "Vsub") 35 37)) [])
  | .Vlength, v => v = (Conv (some (TypeStamp (mlit "Vlength") 35 38)) [])
  | .Aalloc, v => v = (Conv (some (TypeStamp (mlit "Aalloc") 35 39)) [])
  | .AallocEmpty, v => v = (Conv (some (TypeStamp (mlit "Aallocempty") 35 40)) [])
  | .AallocFixed, v => v = (Conv (some (TypeStamp (mlit "Aallocfixed") 35 41)) [])
  | .Asub, v => v = (Conv (some (TypeStamp (mlit "Asub") 35 42)) [])
  | .Alength, v => v = (Conv (some (TypeStamp (mlit "Alength") 35 43)) [])
  | .Aupdate, v => v = (Conv (some (TypeStamp (mlit "Aupdate") 35 44)) [])
  | .Strsub_unsafe, v => v = (Conv (some (TypeStamp (mlit "Strsub_unsafe") 35 45)) [])
  | .Vsub_unsafe, v => v = (Conv (some (TypeStamp (mlit "Vsub_unsafe") 35 46)) [])
  | .Asub_unsafe, v => v = (Conv (some (TypeStamp (mlit "Asub_unsafe") 35 47)) [])
  | .Aupdate_unsafe, v => v = (Conv (some (TypeStamp (mlit "Aupdate_unsafe") 35 48)) [])
  | .Aw8sub_unsafe, v => v = (Conv (some (TypeStamp (mlit "Aw8sub_unsafe") 35 49)) [])
  | .Aw8update_unsafe, v => v = (Conv (some (TypeStamp (mlit "Aw8update_unsafe") 35 50)) [])
  | .Aw8subBit_unsafe, v => v = (Conv (some (TypeStamp (mlit "Aw8subbit_unsafe") 35 51)) [])
  | .Aw8updateBit_unsafe, v => v = (Conv (some (TypeStamp (mlit "Aw8updatebit_unsafe") 35 52)) [])
  | .ThunkOp x_9_x54_1_, v => ∃ v6_1, (v = (Conv (some (TypeStamp (mlit "Thunkop") 35 53)) [v6_1])) ∧ (THUNK_OP_TYPE x_9_x54_1_ v6_1)
  | .ListAppend, v => v = (Conv (some (TypeStamp (mlit "Listappend") 35 54)) [])
  | .ConfigGC, v => v = (Conv (some (TypeStamp (mlit "Configgc") 35 55)) [])
  | .FFI x_10_x57_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Ffi") 35 56)) [v3_1])) ∧ (STRING_TYPE x_10_x57_1_ v3_1)
  | .Eval, v => v = (Conv (some (TypeStamp (mlit "Eval") 35 57)) [])
  | .Env_id, v => v = (Conv (some (TypeStamp (mlit "Env_id") 35 58)) [])
/- HOL4: LOCS_v NoLocs = Conv (SOME (TypeStamp «Nolocs» 36 0)) [] ∧
  ∀p p0. LOCS_v (Locs p p0) = Conv (SOME (TypeStamp «Locs» 36 1)) [PAIR_v INT_v INT_v p; PAIR_v INT_v INT_v p0] -/
def LOCS_v : ast.locs → v
  | .NoLocs => Conv (some (TypeStamp (mlit "Nolocs") 36 0)) []
  | .Locs p p0 => Conv (some (TypeStamp (mlit "Locs") 36 1)) [PAIR_v INT_v INT_v p, PAIR_v INT_v INT_v p0]
/- HOL4: (∀v. LOCS_TYPE NoLocs v ⇔ v = Conv (SOME (TypeStamp «Nolocs» 36 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    LOCS_TYPE (Locs x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Locs» 36 1)) [v1_1; v1_2] ∧ PAIR_TYPE INT INT x_2_x2_1_ v1_1 ∧
      PAIR_TYPE INT INT x_1_x2_2_ v1_2 -/
def LOCS_TYPE : ast.locs → v → Prop
  | .NoLocs, v => v = (Conv (some (TypeStamp (mlit "Nolocs") 36 0)) [])
  | .Locs x_2_x2_1_ x_1_x2_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Locs") 36 1)) [v1_1, v1_2])) ∧ ((PAIR_TYPE INT INT x_2_x2_1_ v1_1) ∧ (PAIR_TYPE INT INT x_1_x2_2_ v1_2))

mutual
/- HOL4: SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 37 0)) [] ∧
  (∀p. SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 37 1)) [PRIM_v_v p]) ∧
  (∀i. SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 37 2)) [ID_v STRING_v STRING_v i]) ∧
  (∀l. SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 37 3)) [SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 37 4)) [SHAPE_ASSERT_v s]) ∧
  SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. SHAPE_ASSERT_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [SHAPE_ASSERT_v h; SHAPE_ASSERT_v_aux_1 t] -/
def SHAPE_ASSERT_v : ast.shape_assert → v
  | .AnyA => Conv (some (TypeStamp (mlit "Anya") 37 0)) []
  | .PrimA p => Conv (some (TypeStamp (mlit "Prima") 37 1)) [PRIM_v_v p]
  | .ConsA i => Conv (some (TypeStamp (mlit "Consa") 37 2)) [ID_v STRING_v STRING_v i]
  | .TupleA l => Conv (some (TypeStamp (mlit "Tuplea") 37 3)) [SHAPE_ASSERT_v_aux_1 l]
  | .ListA s => Conv (some (TypeStamp (mlit "Lista") 37 4)) [SHAPE_ASSERT_v s]
/- HOL4: SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 37 0)) [] ∧
  (∀p. SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 37 1)) [PRIM_v_v p]) ∧
  (∀i. SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 37 2)) [ID_v STRING_v STRING_v i]) ∧
  (∀l. SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 37 3)) [SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 37 4)) [SHAPE_ASSERT_v s]) ∧
  SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. SHAPE_ASSERT_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [SHAPE_ASSERT_v h; SHAPE_ASSERT_v_aux_1 t] -/
def SHAPE_ASSERT_v_aux_1 : List ast.shape_assert → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [SHAPE_ASSERT_v h, SHAPE_ASSERT_v_aux_1 t]
end

mutual
/- HOL4: (∀v. SHAPE_ASSERT_TYPE AnyA v ⇔ v = Conv (SOME (TypeStamp «Anya» 37 0)) []) ∧
  (∀x_1_x2_1_ v.
     SHAPE_ASSERT_TYPE (PrimA x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Prima» 37 1)) [v4_1] ∧ PRIM_TYPE_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     SHAPE_ASSERT_TYPE (ConsA x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Consa» 37 2)) [v3_1] ∧ ID_TYPE STRING_TYPE STRING_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     SHAPE_ASSERT_TYPE (TupleA x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tuplea» 37 3)) [v2_1] ∧ LIST_TYPE SHAPE_ASSERT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    SHAPE_ASSERT_TYPE (ListA x_4_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Lista» 37 4)) [v1_1] ∧ SHAPE_ASSERT_TYPE x_4_x5_1_ v1_1 -/
def SHAPE_ASSERT_TYPE : ast.shape_assert → v → Prop
  | .AnyA, v => v = (Conv (some (TypeStamp (mlit "Anya") 37 0)) [])
  | .PrimA x_1_x2_1_, v => ∃ v4_1, (v = (Conv (some (TypeStamp (mlit "Prima") 37 1)) [v4_1])) ∧ (PRIM_TYPE_TYPE x_1_x2_1_ v4_1)
  | .ConsA x_2_x3_1_, v => ∃ v3_1, (v = (Conv (some (TypeStamp (mlit "Consa") 37 2)) [v3_1])) ∧ (ID_TYPE STRING_TYPE STRING_TYPE x_2_x3_1_ v3_1)
  | .TupleA x_3_x4_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Tuplea") 37 3)) [v2_1])) ∧ (Aux.SHAPE_ASSERT_TYPE_list x_3_x4_1_ v2_1)
  | .ListA x_4_x5_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Lista") 37 4)) [v1_1])) ∧ (SHAPE_ASSERT_TYPE x_4_x5_1_ v1_1)
/- HOL4: LIST_TYPE SHAPE_ASSERT_TYPE (the instance used above) -/
def Aux.SHAPE_ASSERT_TYPE_list : List ast.shape_assert → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ SHAPE_ASSERT_TYPE x y ∧ Aux.SHAPE_ASSERT_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end

mutual
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v : ast.exp → v
  | .Raise e => Conv (some (TypeStamp (mlit "Raise") 38 0)) [EXP_v e]
  | .Handle e l => Conv (some (TypeStamp (mlit "Handle") 38 1)) [EXP_v e, EXP_v_aux_1 l]
  | .Lit l => Conv (some (TypeStamp (mlit "Lit") 38 2)) [LIT_v l]
  | .Con o l => Conv (some (TypeStamp (mlit "Con") 38 3)) [OPTION_v (ID_v STRING_v STRING_v) o, EXP_v_aux_3 l]
  | .Ident i => Conv (some (TypeStamp (mlit "Ident") 38 4)) [ID_v STRING_v STRING_v i]
  | .Fun m e => Conv (some (TypeStamp (mlit "Fun") 38 5)) [STRING_v m, EXP_v e]
  | .App o l => Conv (some (TypeStamp (mlit "App") 38 6)) [OP_v o, EXP_v_aux_3 l]
  | .Log l e e0 => Conv (some (TypeStamp (mlit "Log") 38 7)) [LOP_v l, EXP_v e, EXP_v e0]
  | .If e e0 e1 => Conv (some (TypeStamp (mlit "If") 38 8)) [EXP_v e, EXP_v e0, EXP_v e1]
  | .Mat e l => Conv (some (TypeStamp (mlit "Mat") 38 9)) [EXP_v e, EXP_v_aux_1 l]
  | .Let o e e0 => Conv (some (TypeStamp (mlit "Let") 38 10)) [OPTION_v STRING_v o, EXP_v e, EXP_v e0]
  | .Letrec l e => Conv (some (TypeStamp (mlit "Letrec") 38 11)) [EXP_v_aux_4 l, EXP_v e]
  | .Tannot e a => Conv (some (TypeStamp (mlit "Tannot") 38 12)) [EXP_v e, AST_T_v a]
  | .Lannot e l => Conv (some (TypeStamp (mlit "Lannot") 38 13)) [EXP_v e, LOCS_v l]
  | .Open l e => Conv (some (TypeStamp (mlit "Open") 38 14)) [LIST_v STRING_v l, EXP_v e]
  | .Assert e s => Conv (some (TypeStamp (mlit "Assert") 38 15)) [EXP_v e, SHAPE_ASSERT_v s]
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v_aux_1 : List (ast.pat × ast.exp) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [EXP_v_aux_2 h, EXP_v_aux_1 t]
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v_aux_2 : ast.pat × ast.exp → v
  | (p_1, p_2) => Conv none [PAT_v p_1, EXP_v p_2]
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v_aux_3 : List ast.exp → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [EXP_v h, EXP_v_aux_3 t]
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v_aux_4 : List (mlstring × mlstring × ast.exp) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [EXP_v_aux_5 h, EXP_v_aux_4 t]
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v_aux_5 : mlstring × mlstring × ast.exp → v
  | (p_1, p_2) => Conv none [STRING_v p_1, EXP_v_aux_6 p_2]
/- HOL4: (∀e. EXP_v (Raise e) = Conv (SOME (TypeStamp «Raise» 38 0)) [EXP_v e]) ∧
  (∀l e. EXP_v (Handle e l) = Conv (SOME (TypeStamp «Handle» 38 1)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀l. EXP_v (Lit l) = Conv (SOME (TypeStamp «Lit» 38 2)) [LIT_v l]) ∧
  (∀ $o l. EXP_v (Con $o l) = Conv (SOME (TypeStamp «Con» 38 3)) [OPTION_v (ID_v STRING_v STRING_v) $o; EXP_v_aux_3 l]) ∧
  (∀i. EXP_v (Var i) = Conv (SOME (TypeStamp «Ident» 38 4)) [ID_v STRING_v STRING_v i]) ∧
  (∀m e. EXP_v (Fun m e) = Conv (SOME (TypeStamp «Fun» 38 5)) [STRING_v m; EXP_v e]) ∧
  (∀ $o l. EXP_v (App $o l) = Conv (SOME (TypeStamp «App» 38 6)) [OP_v $o; EXP_v_aux_3 l]) ∧
  (∀l e0 e. EXP_v (Log l e e0) = Conv (SOME (TypeStamp «Log» 38 7)) [LOP_v l; EXP_v e; EXP_v e0]) ∧
  (∀e1 e0 e. EXP_v (If e e0 e1) = Conv (SOME (TypeStamp «If» 38 8)) [EXP_v e; EXP_v e0; EXP_v e1]) ∧
  (∀l e. EXP_v (Mat e l) = Conv (SOME (TypeStamp «Mat» 38 9)) [EXP_v e; EXP_v_aux_1 l]) ∧
  (∀ $o e0 e. EXP_v (Let $o e e0) = Conv (SOME (TypeStamp «Let» 38 10)) [OPTION_v STRING_v $o; EXP_v e; EXP_v e0]) ∧
  (∀l e. EXP_v (Letrec l e) = Conv (SOME (TypeStamp «Letrec» 38 11)) [EXP_v_aux_4 l; EXP_v e]) ∧
  (∀e a. EXP_v (Tannot e a) = Conv (SOME (TypeStamp «Tannot» 38 12)) [EXP_v e; AST_T_v a]) ∧
  (∀l e. EXP_v (Lannot e l) = Conv (SOME (TypeStamp «Lannot» 38 13)) [EXP_v e; LOCS_v l]) ∧
  (∀l e. EXP_v (Open l e) = Conv (SOME (TypeStamp «Open» 38 14)) [LIST_v STRING_v l; EXP_v e]) ∧
  (∀s e. EXP_v (Assert e s) = Conv (SOME (TypeStamp «Assert» 38 15)) [EXP_v e; SHAPE_ASSERT_v s]) ∧
  EXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_2 h; EXP_v_aux_1 t]) ∧
  (∀p_2 p_1. EXP_v_aux_2 (p_1,p_2) = Conv NONE [PAT_v p_1; EXP_v p_2]) ∧
  EXP_v_aux_3 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_3 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v h; EXP_v_aux_3 t]) ∧
  EXP_v_aux_4 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h. EXP_v_aux_4 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [EXP_v_aux_5 h; EXP_v_aux_4 t]) ∧
  (∀p_2 p_1. EXP_v_aux_5 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v_aux_6 p_2]) ∧
  ∀p_2 p_1. EXP_v_aux_6 (p_1,p_2) = Conv NONE [STRING_v p_1; EXP_v p_2] -/
def EXP_v_aux_6 : mlstring × ast.exp → v
  | (p_1, p_2) => Conv none [STRING_v p_1, EXP_v p_2]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     EXP_TYPE (Raise x_1_x1_1_) v ⇔ ∃v16_1. v = Conv (SOME (TypeStamp «Raise» 38 0)) [v16_1] ∧ EXP_TYPE x_1_x1_1_ v16_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     EXP_TYPE (Handle x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v15_1 v15_2.
       v = Conv (SOME (TypeStamp «Handle» 38 1)) [v15_1; v15_2] ∧ EXP_TYPE x_3_x2_1_ v15_1 ∧
       LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) x_2_x2_2_ v15_2) ∧
  (∀x_4_x3_1_ v.
     EXP_TYPE (Lit x_4_x3_1_) v ⇔ ∃v14_1. v = Conv (SOME (TypeStamp «Lit» 38 2)) [v14_1] ∧ LIT_TYPE x_4_x3_1_ v14_1) ∧
  (∀x_6_x4_1_ x_5_x4_2_ v.
     EXP_TYPE (Con x_6_x4_1_ x_5_x4_2_) v ⇔
     ∃v13_1 v13_2.
       v = Conv (SOME (TypeStamp «Con» 38 3)) [v13_1; v13_2] ∧
       OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) x_6_x4_1_ v13_1 ∧ LIST_TYPE EXP_TYPE x_5_x4_2_ v13_2) ∧
  (∀x_7_x5_1_ v.
     EXP_TYPE (Var x_7_x5_1_) v ⇔
     ∃v12_1. v = Conv (SOME (TypeStamp «Ident» 38 4)) [v12_1] ∧ ID_TYPE STRING_TYPE STRING_TYPE x_7_x5_1_ v12_1) ∧
  (∀x_9_x6_1_ x_8_x6_2_ v.
     EXP_TYPE (Fun x_9_x6_1_ x_8_x6_2_) v ⇔
     ∃v11_1 v11_2.
       v = Conv (SOME (TypeStamp «Fun» 38 5)) [v11_1; v11_2] ∧ STRING_TYPE x_9_x6_1_ v11_1 ∧ EXP_TYPE x_8_x6_2_ v11_2) ∧
  (∀x_11_x7_1_ x_10_x7_2_ v.
     EXP_TYPE (App x_11_x7_1_ x_10_x7_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «App» 38 6)) [v10_1; v10_2] ∧ OP_TYPE x_11_x7_1_ v10_1 ∧
       LIST_TYPE EXP_TYPE x_10_x7_2_ v10_2) ∧
  (∀x_14_x8_1_ x_13_x8_2_ x_12_x8_3_ v.
     EXP_TYPE (Log x_14_x8_1_ x_13_x8_2_ x_12_x8_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «Log» 38 7)) [v9_1; v9_2; v9_3] ∧ LOP_TYPE x_14_x8_1_ v9_1 ∧ EXP_TYPE x_13_x8_2_ v9_2 ∧
       EXP_TYPE x_12_x8_3_ v9_3) ∧
  (∀x_17_x9_1_ x_16_x9_2_ x_15_x9_3_ v.
     EXP_TYPE (If x_17_x9_1_ x_16_x9_2_ x_15_x9_3_) v ⇔
     ∃v8_1 v8_2 v8_3.
       v = Conv (SOME (TypeStamp «If» 38 8)) [v8_1; v8_2; v8_3] ∧ EXP_TYPE x_17_x9_1_ v8_1 ∧ EXP_TYPE x_16_x9_2_ v8_2 ∧
       EXP_TYPE x_15_x9_3_ v8_3) ∧
  (∀x_19_x10_1_ x_18_x10_2_ v.
     EXP_TYPE (Mat x_19_x10_1_ x_18_x10_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Mat» 38 9)) [v7_1; v7_2] ∧ EXP_TYPE x_19_x10_1_ v7_1 ∧
       LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) x_18_x10_2_ v7_2) ∧
  (∀x_22_x11_1_ x_21_x11_2_ x_20_x11_3_ v.
     EXP_TYPE (Let x_22_x11_1_ x_21_x11_2_ x_20_x11_3_) v ⇔
     ∃v6_1 v6_2 v6_3.
       v = Conv (SOME (TypeStamp «Let» 38 10)) [v6_1; v6_2; v6_3] ∧ OPTION_TYPE STRING_TYPE x_22_x11_1_ v6_1 ∧
       EXP_TYPE x_21_x11_2_ v6_2 ∧ EXP_TYPE x_20_x11_3_ v6_3) ∧
  (∀x_24_x12_1_ x_23_x12_2_ v.
     EXP_TYPE (Letrec x_24_x12_1_ x_23_x12_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Letrec» 38 11)) [v5_1; v5_2] ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) x_24_x12_1_ v5_1 ∧ EXP_TYPE x_23_x12_2_ v5_2) ∧
  (∀x_26_x13_1_ x_25_x13_2_ v.
     EXP_TYPE (Tannot x_26_x13_1_ x_25_x13_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Tannot» 38 12)) [v4_1; v4_2] ∧ EXP_TYPE x_26_x13_1_ v4_1 ∧ AST_T_TYPE x_25_x13_2_ v4_2) ∧
  (∀x_28_x14_1_ x_27_x14_2_ v.
     EXP_TYPE (Lannot x_28_x14_1_ x_27_x14_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Lannot» 38 13)) [v3_1; v3_2] ∧ EXP_TYPE x_28_x14_1_ v3_1 ∧ LOCS_TYPE x_27_x14_2_ v3_2) ∧
  (∀x_30_x15_1_ x_29_x15_2_ v.
     EXP_TYPE (Open x_30_x15_1_ x_29_x15_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Open» 38 14)) [v2_1; v2_2] ∧ LIST_TYPE STRING_TYPE x_30_x15_1_ v2_1 ∧
       EXP_TYPE x_29_x15_2_ v2_2) ∧
  ∀x_32_x16_1_ x_31_x16_2_ v.
    EXP_TYPE (Assert x_32_x16_1_ x_31_x16_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Assert» 38 15)) [v1_1; v1_2] ∧ EXP_TYPE x_32_x16_1_ v1_1 ∧
      SHAPE_ASSERT_TYPE x_31_x16_2_ v1_2 -/
def EXP_TYPE : ast.exp → v → Prop
  | .Raise x_1_x1_1_, v => ∃ v16_1, (v = (Conv (some (TypeStamp (mlit "Raise") 38 0)) [v16_1])) ∧ (EXP_TYPE x_1_x1_1_ v16_1)
  | .Handle x_3_x2_1_ x_2_x2_2_, v => ∃ v15_1 v15_2, (v = (Conv (some (TypeStamp (mlit "Handle") 38 1)) [v15_1, v15_2])) ∧ ((EXP_TYPE x_3_x2_1_ v15_1) ∧ (Aux.EXP_TYPE_pes x_2_x2_2_ v15_2))
  | .Lit x_4_x3_1_, v => ∃ v14_1, (v = (Conv (some (TypeStamp (mlit "Lit") 38 2)) [v14_1])) ∧ (LIT_TYPE x_4_x3_1_ v14_1)
  | .Con x_6_x4_1_ x_5_x4_2_, v => ∃ v13_1 v13_2, (v = (Conv (some (TypeStamp (mlit "Con") 38 3)) [v13_1, v13_2])) ∧ ((OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE) x_6_x4_1_ v13_1) ∧ (Aux.EXP_TYPE_list x_5_x4_2_ v13_2))
  | .Ident x_7_x5_1_, v => ∃ v12_1, (v = (Conv (some (TypeStamp (mlit "Ident") 38 4)) [v12_1])) ∧ (ID_TYPE STRING_TYPE STRING_TYPE x_7_x5_1_ v12_1)
  | .Fun x_9_x6_1_ x_8_x6_2_, v => ∃ v11_1 v11_2, (v = (Conv (some (TypeStamp (mlit "Fun") 38 5)) [v11_1, v11_2])) ∧ ((STRING_TYPE x_9_x6_1_ v11_1) ∧ (EXP_TYPE x_8_x6_2_ v11_2))
  | .App x_11_x7_1_ x_10_x7_2_, v => ∃ v10_1 v10_2, (v = (Conv (some (TypeStamp (mlit "App") 38 6)) [v10_1, v10_2])) ∧ ((OP_TYPE x_11_x7_1_ v10_1) ∧ (Aux.EXP_TYPE_list x_10_x7_2_ v10_2))
  | .Log x_14_x8_1_ x_13_x8_2_ x_12_x8_3_, v => ∃ v9_1 v9_2 v9_3, (v = (Conv (some (TypeStamp (mlit "Log") 38 7)) [v9_1, v9_2, v9_3])) ∧ ((LOP_TYPE x_14_x8_1_ v9_1) ∧ ((EXP_TYPE x_13_x8_2_ v9_2) ∧ (EXP_TYPE x_12_x8_3_ v9_3)))
  | .If x_17_x9_1_ x_16_x9_2_ x_15_x9_3_, v => ∃ v8_1 v8_2 v8_3, (v = (Conv (some (TypeStamp (mlit "If") 38 8)) [v8_1, v8_2, v8_3])) ∧ ((EXP_TYPE x_17_x9_1_ v8_1) ∧ ((EXP_TYPE x_16_x9_2_ v8_2) ∧ (EXP_TYPE x_15_x9_3_ v8_3)))
  | .Mat x_19_x10_1_ x_18_x10_2_, v => ∃ v7_1 v7_2, (v = (Conv (some (TypeStamp (mlit "Mat") 38 9)) [v7_1, v7_2])) ∧ ((EXP_TYPE x_19_x10_1_ v7_1) ∧ (Aux.EXP_TYPE_pes x_18_x10_2_ v7_2))
  | .Let x_22_x11_1_ x_21_x11_2_ x_20_x11_3_, v => ∃ v6_1 v6_2 v6_3, (v = (Conv (some (TypeStamp (mlit "Let") 38 10)) [v6_1, v6_2, v6_3])) ∧ ((OPTION_TYPE STRING_TYPE x_22_x11_1_ v6_1) ∧ ((EXP_TYPE x_21_x11_2_ v6_2) ∧ (EXP_TYPE x_20_x11_3_ v6_3)))
  | .Letrec x_24_x12_1_ x_23_x12_2_, v => ∃ v5_1 v5_2, (v = (Conv (some (TypeStamp (mlit "Letrec") 38 11)) [v5_1, v5_2])) ∧ ((Aux.EXP_TYPE_funs x_24_x12_1_ v5_1) ∧ (EXP_TYPE x_23_x12_2_ v5_2))
  | .Tannot x_26_x13_1_ x_25_x13_2_, v => ∃ v4_1 v4_2, (v = (Conv (some (TypeStamp (mlit "Tannot") 38 12)) [v4_1, v4_2])) ∧ ((EXP_TYPE x_26_x13_1_ v4_1) ∧ (AST_T_TYPE x_25_x13_2_ v4_2))
  | .Lannot x_28_x14_1_ x_27_x14_2_, v => ∃ v3_1 v3_2, (v = (Conv (some (TypeStamp (mlit "Lannot") 38 13)) [v3_1, v3_2])) ∧ ((EXP_TYPE x_28_x14_1_ v3_1) ∧ (LOCS_TYPE x_27_x14_2_ v3_2))
  | .Open x_30_x15_1_ x_29_x15_2_, v => ∃ v2_1 v2_2, (v = (Conv (some (TypeStamp (mlit "Open") 38 14)) [v2_1, v2_2])) ∧ ((LIST_TYPE STRING_TYPE x_30_x15_1_ v2_1) ∧ (EXP_TYPE x_29_x15_2_ v2_2))
  | .Assert x_32_x16_1_ x_31_x16_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Assert") 38 15)) [v1_1, v1_2])) ∧ ((EXP_TYPE x_32_x16_1_ v1_1) ∧ (SHAPE_ASSERT_TYPE x_31_x16_2_ v1_2))
/- HOL4: LIST_TYPE EXP_TYPE (the instance used above) -/
def Aux.EXP_TYPE_list : List ast.exp → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ EXP_TYPE x y ∧ Aux.EXP_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
/- HOL4: LIST_TYPE (PAIR_TYPE PAT_TYPE EXP_TYPE) (the instance used above) -/
def Aux.EXP_TYPE_pes : List (ast.pat × ast.exp) → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ Aux.EXP_TYPE_pe x y ∧ Aux.EXP_TYPE_pes xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
/- HOL4: PAIR_TYPE PAT_TYPE EXP_TYPE (the instance used above) -/
def Aux.EXP_TYPE_pe : ast.pat × ast.exp → v → Prop
  | (p, e), u => ∃ v1_1 v1_2, u = Conv none [v1_1, v1_2] ∧ PAT_TYPE p v1_1 ∧ EXP_TYPE e v1_2
/- HOL4: LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) (the instance used above) -/
def Aux.EXP_TYPE_funs : List (mlstring × mlstring × ast.exp) → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ Aux.EXP_TYPE_fun x y ∧ Aux.EXP_TYPE_funs xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
/- HOL4: PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE) (the instance used above) -/
def Aux.EXP_TYPE_fun : mlstring × mlstring × ast.exp → v → Prop
  | (f, p), u => ∃ v1_1 v1_2, u = Conv none [v1_1, v1_2] ∧ STRING_TYPE f v1_1 ∧ Aux.EXP_TYPE_arg p v1_2
/- HOL4: PAIR_TYPE STRING_TYPE EXP_TYPE (the instance used above) -/
def Aux.EXP_TYPE_arg : mlstring × ast.exp → v → Prop
  | (n, e), u => ∃ v1_1 v1_2, u = Conv none [v1_1, v1_2] ∧ STRING_TYPE n v1_1 ∧ EXP_TYPE e v1_2
end

mutual
/- HOL4: (∀p l e. DEC_v (Dlet l p e) = Conv (SOME (TypeStamp «Dlet» 39 0)) [LOCS_v l; PAT_v p; EXP_v e]) ∧
  (∀l0 l.
     DEC_v (Dletrec l l0) =
     Conv (SOME (TypeStamp «Dletrec» 39 1)) [LOCS_v l; LIST_v (PAIR_v STRING_v (PAIR_v STRING_v EXP_v)) l0]) ∧
  (∀l0 l.
     DEC_v (Dtype l l0) =
     Conv (SOME (TypeStamp «Dtype» 39 2))
       [LOCS_v l; LIST_v (PAIR_v (LIST_v STRING_v) (PAIR_v STRING_v (LIST_v (PAIR_v STRING_v (LIST_v AST_T_v))))) l0]) ∧
  (∀m l0 l a.
     DEC_v (Dtabbrev l l0 m a) =
     Conv (SOME (TypeStamp «Dtabbrev» 39 3)) [LOCS_v l; LIST_v STRING_v l0; STRING_v m; AST_T_v a]) ∧
  (∀m l0 l. DEC_v (Dexn l m l0) = Conv (SOME (TypeStamp «Dexn» 39 4)) [LOCS_v l; STRING_v m; LIST_v AST_T_v l0]) ∧
  (∀m l. DEC_v (Dmod m l) = Conv (SOME (TypeStamp «Dmod» 39 5)) [STRING_v m; DEC_v_aux_1 l]) ∧
  (∀l0 l. DEC_v (Dlocal l l0) = Conv (SOME (TypeStamp «Dlocal» 39 6)) [DEC_v_aux_1 l; DEC_v_aux_1 l0]) ∧
  (∀m. DEC_v (Denv m) = Conv (SOME (TypeStamp «Denv» 39 7)) [STRING_v m]) ∧
  (∀l0 l. DEC_v (Dopen l l0) = Conv (SOME (TypeStamp «Dopen» 39 8)) [LOCS_v l; LIST_v STRING_v l0]) ∧
  DEC_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. DEC_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [DEC_v h; DEC_v_aux_1 t] -/
def DEC_v : ast.dec → v
  | .Dlet l p e => Conv (some (TypeStamp (mlit "Dlet") 39 0)) [LOCS_v l, PAT_v p, EXP_v e]
  | .Dletrec l l0 => Conv (some (TypeStamp (mlit "Dletrec") 39 1)) [LOCS_v l, LIST_v (PAIR_v STRING_v (PAIR_v STRING_v EXP_v)) l0]
  | .Dtype l l0 => Conv (some (TypeStamp (mlit "Dtype") 39 2)) [LOCS_v l, LIST_v (PAIR_v (LIST_v STRING_v) (PAIR_v STRING_v (LIST_v (PAIR_v STRING_v (LIST_v AST_T_v))))) l0]
  | .Dtabbrev l l0 m a => Conv (some (TypeStamp (mlit "Dtabbrev") 39 3)) [LOCS_v l, LIST_v STRING_v l0, STRING_v m, AST_T_v a]
  | .Dexn l m l0 => Conv (some (TypeStamp (mlit "Dexn") 39 4)) [LOCS_v l, STRING_v m, LIST_v AST_T_v l0]
  | .Dmod m l => Conv (some (TypeStamp (mlit "Dmod") 39 5)) [STRING_v m, DEC_v_aux_1 l]
  | .Dlocal l l0 => Conv (some (TypeStamp (mlit "Dlocal") 39 6)) [DEC_v_aux_1 l, DEC_v_aux_1 l0]
  | .Denv m => Conv (some (TypeStamp (mlit "Denv") 39 7)) [STRING_v m]
  | .Dopen l l0 => Conv (some (TypeStamp (mlit "Dopen") 39 8)) [LOCS_v l, LIST_v STRING_v l0]
/- HOL4: (∀p l e. DEC_v (Dlet l p e) = Conv (SOME (TypeStamp «Dlet» 39 0)) [LOCS_v l; PAT_v p; EXP_v e]) ∧
  (∀l0 l.
     DEC_v (Dletrec l l0) =
     Conv (SOME (TypeStamp «Dletrec» 39 1)) [LOCS_v l; LIST_v (PAIR_v STRING_v (PAIR_v STRING_v EXP_v)) l0]) ∧
  (∀l0 l.
     DEC_v (Dtype l l0) =
     Conv (SOME (TypeStamp «Dtype» 39 2))
       [LOCS_v l; LIST_v (PAIR_v (LIST_v STRING_v) (PAIR_v STRING_v (LIST_v (PAIR_v STRING_v (LIST_v AST_T_v))))) l0]) ∧
  (∀m l0 l a.
     DEC_v (Dtabbrev l l0 m a) =
     Conv (SOME (TypeStamp «Dtabbrev» 39 3)) [LOCS_v l; LIST_v STRING_v l0; STRING_v m; AST_T_v a]) ∧
  (∀m l0 l. DEC_v (Dexn l m l0) = Conv (SOME (TypeStamp «Dexn» 39 4)) [LOCS_v l; STRING_v m; LIST_v AST_T_v l0]) ∧
  (∀m l. DEC_v (Dmod m l) = Conv (SOME (TypeStamp «Dmod» 39 5)) [STRING_v m; DEC_v_aux_1 l]) ∧
  (∀l0 l. DEC_v (Dlocal l l0) = Conv (SOME (TypeStamp «Dlocal» 39 6)) [DEC_v_aux_1 l; DEC_v_aux_1 l0]) ∧
  (∀m. DEC_v (Denv m) = Conv (SOME (TypeStamp «Denv» 39 7)) [STRING_v m]) ∧
  (∀l0 l. DEC_v (Dopen l l0) = Conv (SOME (TypeStamp «Dopen» 39 8)) [LOCS_v l; LIST_v STRING_v l0]) ∧
  DEC_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. DEC_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [DEC_v h; DEC_v_aux_1 t] -/
def DEC_v_aux_1 : List ast.dec → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | h :: t => Conv (some (TypeStamp (mlit "::") 1 1)) [DEC_v h, DEC_v_aux_1 t]
end

mutual
/- HOL4: (∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     DEC_TYPE (Dlet x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v9_1 v9_2 v9_3.
       v = Conv (SOME (TypeStamp «Dlet» 39 0)) [v9_1; v9_2; v9_3] ∧ LOCS_TYPE x_3_x1_1_ v9_1 ∧ PAT_TYPE x_2_x1_2_ v9_2 ∧
       EXP_TYPE x_1_x1_3_ v9_3) ∧
  (∀x_5_x2_1_ x_4_x2_2_ v.
     DEC_TYPE (Dletrec x_5_x2_1_ x_4_x2_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Dletrec» 39 1)) [v8_1; v8_2] ∧ LOCS_TYPE x_5_x2_1_ v8_1 ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) x_4_x2_2_ v8_2) ∧
  (∀x_7_x3_1_ x_6_x3_2_ v.
     DEC_TYPE (Dtype x_7_x3_1_ x_6_x3_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Dtype» 39 2)) [v7_1; v7_2] ∧ LOCS_TYPE x_7_x3_1_ v7_1 ∧
       LIST_TYPE
         (PAIR_TYPE (LIST_TYPE STRING_TYPE)
            (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))) x_6_x3_2_ v7_2) ∧
  (∀x_9_x4_3_ x_8_x4_4_ x_11_x4_1_ x_10_x4_2_ v.
     DEC_TYPE (Dtabbrev x_11_x4_1_ x_10_x4_2_ x_9_x4_3_ x_8_x4_4_) v ⇔
     ∃v6_1 v6_2 v6_3 v6_4.
       v = Conv (SOME (TypeStamp «Dtabbrev» 39 3)) [v6_1; v6_2; v6_3; v6_4] ∧ LOCS_TYPE x_11_x4_1_ v6_1 ∧
       LIST_TYPE STRING_TYPE x_10_x4_2_ v6_2 ∧ STRING_TYPE x_9_x4_3_ v6_3 ∧ AST_T_TYPE x_8_x4_4_ v6_4) ∧
  (∀x_14_x5_1_ x_13_x5_2_ x_12_x5_3_ v.
     DEC_TYPE (Dexn x_14_x5_1_ x_13_x5_2_ x_12_x5_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Dexn» 39 4)) [v5_1; v5_2; v5_3] ∧ LOCS_TYPE x_14_x5_1_ v5_1 ∧
       STRING_TYPE x_13_x5_2_ v5_2 ∧ LIST_TYPE AST_T_TYPE x_12_x5_3_ v5_3) ∧
  (∀x_16_x6_1_ x_15_x6_2_ v.
     DEC_TYPE (Dmod x_16_x6_1_ x_15_x6_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Dmod» 39 5)) [v4_1; v4_2] ∧ STRING_TYPE x_16_x6_1_ v4_1 ∧
       LIST_TYPE DEC_TYPE x_15_x6_2_ v4_2) ∧
  (∀x_18_x7_1_ x_17_x7_2_ v.
     DEC_TYPE (Dlocal x_18_x7_1_ x_17_x7_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Dlocal» 39 6)) [v3_1; v3_2] ∧ LIST_TYPE DEC_TYPE x_18_x7_1_ v3_1 ∧
       LIST_TYPE DEC_TYPE x_17_x7_2_ v3_2) ∧
  (∀x_19_x8_1_ v.
     DEC_TYPE (Denv x_19_x8_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Denv» 39 7)) [v2_1] ∧ STRING_TYPE x_19_x8_1_ v2_1) ∧
  ∀x_21_x9_1_ x_20_x9_2_ v.
    DEC_TYPE (Dopen x_21_x9_1_ x_20_x9_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Dopen» 39 8)) [v1_1; v1_2] ∧ LOCS_TYPE x_21_x9_1_ v1_1 ∧
      LIST_TYPE STRING_TYPE x_20_x9_2_ v1_2 -/
def DEC_TYPE : ast.dec → v → Prop
  | .Dlet x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v => ∃ v9_1 v9_2 v9_3, (v = (Conv (some (TypeStamp (mlit "Dlet") 39 0)) [v9_1, v9_2, v9_3])) ∧ ((LOCS_TYPE x_3_x1_1_ v9_1) ∧ ((PAT_TYPE x_2_x1_2_ v9_2) ∧ (EXP_TYPE x_1_x1_3_ v9_3)))
  | .Dletrec x_5_x2_1_ x_4_x2_2_, v => ∃ v8_1 v8_2, (v = (Conv (some (TypeStamp (mlit "Dletrec") 39 1)) [v8_1, v8_2])) ∧ ((LOCS_TYPE x_5_x2_1_ v8_1) ∧ (LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) x_4_x2_2_ v8_2))
  | .Dtype x_7_x3_1_ x_6_x3_2_, v => ∃ v7_1 v7_2, (v = (Conv (some (TypeStamp (mlit "Dtype") 39 2)) [v7_1, v7_2])) ∧ ((LOCS_TYPE x_7_x3_1_ v7_1) ∧ (LIST_TYPE (PAIR_TYPE (LIST_TYPE STRING_TYPE) (PAIR_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE AST_T_TYPE))))) x_6_x3_2_ v7_2))
  | .Dtabbrev x_11_x4_1_ x_10_x4_2_ x_9_x4_3_ x_8_x4_4_, v => ∃ v6_1 v6_2 v6_3 v6_4, (v = (Conv (some (TypeStamp (mlit "Dtabbrev") 39 3)) [v6_1, v6_2, v6_3, v6_4])) ∧ ((LOCS_TYPE x_11_x4_1_ v6_1) ∧ ((LIST_TYPE STRING_TYPE x_10_x4_2_ v6_2) ∧ ((STRING_TYPE x_9_x4_3_ v6_3) ∧ (AST_T_TYPE x_8_x4_4_ v6_4))))
  | .Dexn x_14_x5_1_ x_13_x5_2_ x_12_x5_3_, v => ∃ v5_1 v5_2 v5_3, (v = (Conv (some (TypeStamp (mlit "Dexn") 39 4)) [v5_1, v5_2, v5_3])) ∧ ((LOCS_TYPE x_14_x5_1_ v5_1) ∧ ((STRING_TYPE x_13_x5_2_ v5_2) ∧ (LIST_TYPE AST_T_TYPE x_12_x5_3_ v5_3)))
  | .Dmod x_16_x6_1_ x_15_x6_2_, v => ∃ v4_1 v4_2, (v = (Conv (some (TypeStamp (mlit "Dmod") 39 5)) [v4_1, v4_2])) ∧ ((STRING_TYPE x_16_x6_1_ v4_1) ∧ (Aux.DEC_TYPE_list x_15_x6_2_ v4_2))
  | .Dlocal x_18_x7_1_ x_17_x7_2_, v => ∃ v3_1 v3_2, (v = (Conv (some (TypeStamp (mlit "Dlocal") 39 6)) [v3_1, v3_2])) ∧ ((Aux.DEC_TYPE_list x_18_x7_1_ v3_1) ∧ (Aux.DEC_TYPE_list x_17_x7_2_ v3_2))
  | .Denv x_19_x8_1_, v => ∃ v2_1, (v = (Conv (some (TypeStamp (mlit "Denv") 39 7)) [v2_1])) ∧ (STRING_TYPE x_19_x8_1_ v2_1)
  | .Dopen x_21_x9_1_ x_20_x9_2_, v => ∃ v1_1 v1_2, (v = (Conv (some (TypeStamp (mlit "Dopen") 39 8)) [v1_1, v1_2])) ∧ ((LOCS_TYPE x_21_x9_1_ v1_1) ∧ (LIST_TYPE STRING_TYPE x_20_x9_2_ v1_2))
/- HOL4: LIST_TYPE DEC_TYPE (the instance used above) -/
def Aux.DEC_TYPE_list : List ast.dec → v → Prop
  | x :: xs, u => ∃ y z, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y, z] ∧ DEC_TYPE x y ∧ Aux.DEC_TYPE_list xs z
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
end

/- HOL4: AstProg_env =
  write_cons «Float64» (1,TypeStamp «Float64» 21 5)
    (write_cons «Word64» (1,TypeStamp «Word64» 21 4)
       (write_cons «Word8» (1,TypeStamp «Word8» 21 3)
          (write_cons «Strlit» (1,TypeStamp «Strlit» 21 2)
             (write_cons «Char» (1,TypeStamp «Char» 21 1) (write_cons «Intlit» (1,TypeStamp «Intlit» 21 0) empty_env))))) -/
def AstProg_env : sem_env v :=
  write_cons (mlit "Float64") (1, TypeStamp (mlit "Float64") 21 5) (write_cons (mlit "Word64") (1, TypeStamp (mlit "Word64") 21 4) (write_cons (mlit "Word8") (1, TypeStamp (mlit "Word8") 21 3) (write_cons (mlit "Strlit") (1, TypeStamp (mlit "Strlit") 21 2) (write_cons (mlit "Char") (1, TypeStamp (mlit "Char") 21 1) (write_cons (mlit "Intlit") (1, TypeStamp (mlit "Intlit") 21 0) empty_env)))))
/- HOL4: AstProg_env_0 =
  write_cons «Long» (2,TypeStamp «Long» 22 1) (write_cons «Short» (1,TypeStamp «Short» 22 0) AstProg_env) -/
def AstProg_env_0 : sem_env v :=
  write_cons (mlit "Long") (2, TypeStamp (mlit "Long") 22 1) (write_cons (mlit "Short") (1, TypeStamp (mlit "Short") 22 0) AstProg_env)
/- HOL4: AstProg_env_1 =
  write_cons «Atapp» (2,TypeStamp «Atapp» 23 3)
    (write_cons «Attup» (1,TypeStamp «Attup» 23 2)
       (write_cons «Atfun» (2,TypeStamp «Atfun» 23 1) (write_cons «Atvar» (1,TypeStamp «Atvar» 23 0) AstProg_env_0))) -/
def AstProg_env_1 : sem_env v :=
  write_cons (mlit "Atapp") (2, TypeStamp (mlit "Atapp") 23 3) (write_cons (mlit "Attup") (1, TypeStamp (mlit "Attup") 23 2) (write_cons (mlit "Atfun") (2, TypeStamp (mlit "Atfun") 23 1) (write_cons (mlit "Atvar") (1, TypeStamp (mlit "Atvar") 23 0) AstProg_env_0)))
/- HOL4: AstProg_env_2 =
  write_cons «Ptannot» (2,TypeStamp «Ptannot» 24 6)
    (write_cons «Pas» (2,TypeStamp «Pas» 24 5)
       (write_cons «Pref» (1,TypeStamp «Pref» 24 4)
          (write_cons «Pcon» (2,TypeStamp «Pcon» 24 3)
             (write_cons «Plit» (1,TypeStamp «Plit» 24 2)
                (write_cons «Pvar» (1,TypeStamp «Pvar» 24 1) (write_cons «Pany» (0,TypeStamp «Pany» 24 0) AstProg_env_1)))))) -/
def AstProg_env_2 : sem_env v :=
  write_cons (mlit "Ptannot") (2, TypeStamp (mlit "Ptannot") 24 6) (write_cons (mlit "Pas") (2, TypeStamp (mlit "Pas") 24 5) (write_cons (mlit "Pref") (1, TypeStamp (mlit "Pref") 24 4) (write_cons (mlit "Pcon") (2, TypeStamp (mlit "Pcon") 24 3) (write_cons (mlit "Plit") (1, TypeStamp (mlit "Plit") 24 2) (write_cons (mlit "Pvar") (1, TypeStamp (mlit "Pvar") 24 1) (write_cons (mlit "Pany") (0, TypeStamp (mlit "Pany") 24 0) AstProg_env_1))))))
/- HOL4: AstProg_env_3 =
  write_cons «Orelse» (0,TypeStamp «Orelse» 25 1) (write_cons «Andalso» (0,TypeStamp «Andalso» 25 0) AstProg_env_2) -/
def AstProg_env_3 : sem_env v :=
  write_cons (mlit "Orelse") (0, TypeStamp (mlit "Orelse") 25 1) (write_cons (mlit "Andalso") (0, TypeStamp (mlit "Andalso") 25 0) AstProg_env_2)
/- HOL4: AstProg_env_4 =
  write_cons «Ror» (0,TypeStamp «Ror» 26 3)
    (write_cons «Asr» (0,TypeStamp «Asr» 26 2)
       (write_cons «Lsr» (0,TypeStamp «Lsr» 26 1) (write_cons «Lsl» (0,TypeStamp «Lsl» 26 0) AstProg_env_3))) -/
def AstProg_env_4 : sem_env v :=
  write_cons (mlit "Ror") (0, TypeStamp (mlit "Ror") 26 3) (write_cons (mlit "Asr") (0, TypeStamp (mlit "Asr") 26 2) (write_cons (mlit "Lsr") (0, TypeStamp (mlit "Lsr") 26 1) (write_cons (mlit "Lsl") (0, TypeStamp (mlit "Lsl") 26 0) AstProg_env_3)))
/- HOL4: AstProg_env_5 = write_cons «W64» (0,TypeStamp «W64» 27 1) (write_cons «W8» (0,TypeStamp «W8» 27 0) AstProg_env_4) -/
def AstProg_env_5 : sem_env v :=
  write_cons (mlit "W64") (0, TypeStamp (mlit "W64") 27 1) (write_cons (mlit "W8") (0, TypeStamp (mlit "W8") 27 0) AstProg_env_4)
/- HOL4: AstProg_env_6 =
  write_cons «Float64t» (0,TypeStamp «Float64t» 28 5)
    (write_cons «Wordt» (1,TypeStamp «Wordt» 28 4)
       (write_cons «Strt» (0,TypeStamp «Strt» 28 3)
          (write_cons «Chart» (0,TypeStamp «Chart» 28 2)
             (write_cons «Intt» (0,TypeStamp «Intt» 28 1) (write_cons «Boolt» (0,TypeStamp «Boolt» 28 0) AstProg_env_5))))) -/
def AstProg_env_6 : sem_env v :=
  write_cons (mlit "Float64t") (0, TypeStamp (mlit "Float64t") 28 5) (write_cons (mlit "Wordt") (1, TypeStamp (mlit "Wordt") 28 4) (write_cons (mlit "Strt") (0, TypeStamp (mlit "Strt") 28 3) (write_cons (mlit "Chart") (0, TypeStamp (mlit "Chart") 28 2) (write_cons (mlit "Intt") (0, TypeStamp (mlit "Intt") 28 1) (write_cons (mlit "Boolt") (0, TypeStamp (mlit "Boolt") 28 0) AstProg_env_5)))))
/- HOL4: AstProg_env_7 =
  write_cons «Rounddown» (0,TypeStamp «Rounddown» 29 1)
    (write_cons «Towardszero» (0,TypeStamp «Towardszero» 29 0) AstProg_env_6) -/
def AstProg_env_7 : sem_env v :=
  write_cons (mlit "Rounddown") (0, TypeStamp (mlit "Rounddown") 29 1) (write_cons (mlit "Towardszero") (0, TypeStamp (mlit "Towardszero") 29 0) AstProg_env_6)
/- HOL4: AstProg_env_8 =
  write_cons «Shift» (1,TypeStamp «Shift» 30 13)
    (write_cons «Fma» (0,TypeStamp «Fma» 30 12)
       (write_cons «Sqrt» (0,TypeStamp «Sqrt» 30 11)
          (write_cons «Absolute» (0,TypeStamp «Absolute» 30 10)
             (write_cons «Not» (0,TypeStamp «Not» 30 9)
                (write_cons «Or» (0,TypeStamp «Or» 30 8)
                   (write_cons «Xor» (0,TypeStamp «Xor» 30 7)
                      (write_cons «And» (0,TypeStamp «And» 30 6)
                         (write_cons «Neg» (0,TypeStamp «Neg» 30 5)
                            (write_cons «Mod» (1,TypeStamp «Mod» 30 4)
                               (write_cons «Div_1» (1,TypeStamp «Div_1» 30 3)
                                  (write_cons «Mul» (0,TypeStamp «Mul» 30 2)
                                     (write_cons «Sub» (0,TypeStamp «Sub» 30 1)
                                        (write_cons «Add» (0,TypeStamp «Add» 30 0) AstProg_env_7))))))))))))) -/
def AstProg_env_8 : sem_env v :=
  write_cons (mlit "Shift") (1, TypeStamp (mlit "Shift") 30 13) (write_cons (mlit "Fma") (0, TypeStamp (mlit "Fma") 30 12) (write_cons (mlit "Sqrt") (0, TypeStamp (mlit "Sqrt") 30 11) (write_cons (mlit "Absolute") (0, TypeStamp (mlit "Absolute") 30 10) (write_cons (mlit "Not") (0, TypeStamp (mlit "Not") 30 9) (write_cons (mlit "Or") (0, TypeStamp (mlit "Or") 30 8) (write_cons (mlit "Xor") (0, TypeStamp (mlit "Xor") 30 7) (write_cons (mlit "And") (0, TypeStamp (mlit "And") 30 6) (write_cons (mlit "Neg") (0, TypeStamp (mlit "Neg") 30 5) (write_cons (mlit "Mod") (1, TypeStamp (mlit "Mod") 30 4) (write_cons (mlit "Div_1") (1, TypeStamp (mlit "Div_1") 30 3) (write_cons (mlit "Mul") (0, TypeStamp (mlit "Mul") 30 2) (write_cons (mlit "Sub") (0, TypeStamp (mlit "Sub") 30 1) (write_cons (mlit "Add") (0, TypeStamp (mlit "Add") 30 0) AstProg_env_7)))))))))))))
/- HOL4: AstProg_env_9 =
  write_cons «Geq» (0,TypeStamp «Geq» 31 3)
    (write_cons «Leq» (0,TypeStamp «Leq» 31 2)
       (write_cons «Gt» (0,TypeStamp «Gt» 31 1) (write_cons «Lt» (0,TypeStamp «Lt» 31 0) AstProg_env_8))) -/
def AstProg_env_9 : sem_env v :=
  write_cons (mlit "Geq") (0, TypeStamp (mlit "Geq") 31 3) (write_cons (mlit "Leq") (0, TypeStamp (mlit "Leq") 31 2) (write_cons (mlit "Gt") (0, TypeStamp (mlit "Gt") 31 1) (write_cons (mlit "Lt") (0, TypeStamp (mlit "Lt") 31 0) AstProg_env_8)))
/- HOL4: AstProg_env_10 =
  write_cons «Altcompare» (1,TypeStamp «Altcompare» 32 2)
    (write_cons «Compare» (1,TypeStamp «Compare» 32 1) (write_cons «Equal_1» (0,TypeStamp «Equal_1» 32 0) AstProg_env_9)) -/
def AstProg_env_10 : sem_env v :=
  write_cons (mlit "Altcompare") (1, TypeStamp (mlit "Altcompare") 32 2) (write_cons (mlit "Compare") (1, TypeStamp (mlit "Compare") 32 1) (write_cons (mlit "Equal_1") (0, TypeStamp (mlit "Equal_1") 32 0) AstProg_env_9))
/- HOL4: AstProg_env_11 =
  write_cons «Notevaluated» (0,TypeStamp «Notevaluated» 33 1)
    (write_cons «Evaluated» (0,TypeStamp «Evaluated» 33 0) AstProg_env_10) -/
def AstProg_env_11 : sem_env v :=
  write_cons (mlit "Notevaluated") (0, TypeStamp (mlit "Notevaluated") 33 1) (write_cons (mlit "Evaluated") (0, TypeStamp (mlit "Evaluated") 33 0) AstProg_env_10)
/- HOL4: AstProg_env_12 =
  write_cons «Forcethunk» (0,TypeStamp «Forcethunk» 34 2)
    (write_cons «Updatethunk» (1,TypeStamp «Updatethunk» 34 1)
       (write_cons «Allocthunk» (1,TypeStamp «Allocthunk» 34 0) AstProg_env_11)) -/
def AstProg_env_12 : sem_env v :=
  write_cons (mlit "Forcethunk") (0, TypeStamp (mlit "Forcethunk") 34 2) (write_cons (mlit "Updatethunk") (1, TypeStamp (mlit "Updatethunk") 34 1) (write_cons (mlit "Allocthunk") (1, TypeStamp (mlit "Allocthunk") 34 0) AstProg_env_11))
/- HOL4: AstProg_env_13 =
  write_cons «Env_id» (0,TypeStamp «Env_id» 35 58)
    (write_cons «Eval» (0,TypeStamp «Eval» 35 57)
       (write_cons «Ffi» (1,TypeStamp «Ffi» 35 56)
          (write_cons «Configgc» (0,TypeStamp «Configgc» 35 55)
             (write_cons «Listappend» (0,TypeStamp «Listappend» 35 54)
                (write_cons «Thunkop» (1,TypeStamp «Thunkop» 35 53)
                   (write_cons «Aw8updatebit_unsafe» (0,TypeStamp «Aw8updatebit_unsafe» 35 52)
                      (write_cons «Aw8subbit_unsafe» (0,TypeStamp «Aw8subbit_unsafe» 35 51)
                         (write_cons «Aw8update_unsafe» (0,TypeStamp «Aw8update_unsafe» 35 50)
                            (write_cons «Aw8sub_unsafe» (0,TypeStamp «Aw8sub_unsafe» 35 49)
                               (write_cons «Aupdate_unsafe» (0,TypeStamp «Aupdate_unsafe» 35 48)
                                  (write_cons «Asub_unsafe» (0,TypeStamp «Asub_unsafe» 35 47)
                                     (write_cons «Vsub_unsafe» (0,TypeStamp «Vsub_unsafe» 35 46)
                                        (write_cons «Strsub_unsafe» (0,TypeStamp «Strsub_unsafe» 35 45)
                                           (write_cons «Aupdate» (0,TypeStamp «Aupdate» 35 44)
                                              (write_cons «Alength» (0,TypeStamp «Alength» 35 43)
                                                 (write_cons «Asub» (0,TypeStamp «Asub» 35 42)
                                                    (write_cons «Aallocfixed» (0,TypeStamp «Aallocfixed» 35 41)
                                                       (write_cons «Aallocempty» (0,TypeStamp «Aallocempty» 35 40)
                                                          (write_cons «Aalloc» (0,TypeStamp «Aalloc» 35 39)
                                                             (write_cons «Vlength» (0,TypeStamp «Vlength» 35 38)
                                                                (write_cons «Vsub» (0,TypeStamp «Vsub» 35 37)
                                                                   (write_cons «Vfromlist»
                                                                      (0,TypeStamp «Vfromlist» 35 36)
                                                                      (write_cons «Strcat» (0,TypeStamp «Strcat» 35 35)
                                                                         (write_cons «Strscanneq»
                                                                            (0,TypeStamp «Strscanneq» 35 34)
                                                                            (write_cons «Strscaneq»
                                                                               (0,TypeStamp «Strscaneq» 35 33)
                                                                               (write_cons «Strlen»
                                                                                  (0,TypeStamp «Strlen» 35 32)
                                                                                  (write_cons «Strsub»
                                                                                     (0,TypeStamp «Strsub» 35 31)
                                                                                     (write_cons «Explode»
                                                                                        (0,TypeStamp «Explode» 35 30)
                                                                                        (write_cons «Implode»
                                                                                           (0,TypeStamp «Implode» 35 29)
                                                                                           (write_cons
                                                                                              «Xoraw8str_unsafe»
                                                                                              (0,
                                                                                               TypeStamp
                                                                                                 «Xoraw8str_unsafe» 35
                                                                                                 28)
                                                                                              (write_cons «Copyarrarr»
                                                                                                 (0,
                                                                                                  TypeStamp «Copyarrarr»
                                                                                                    35 27)
                                                                                                 (write_cons
                                                                                                    «Copyarrvec»
                                                                                                    (0,
                                                                                                     TypeStamp
                                                                                                       «Copyarrvec» 35
                                                                                                       26)
                                                                                                    (write_cons
                                                                                                       «Copyvecarr»
                                                                                                       (0,
                                                                                                        TypeStamp
                                                                                                          «Copyvecarr»
                                                                                                          35 25)
                                                                                                       (write_cons
                                                                                                          «Copyvecvec»
                                                                                                          (0,
                                                                                                           TypeStamp
                                                                                                             «Copyvecvec»
                                                                                                             35 24)
                                                                                                          (write_cons
                                                                                                             «Copyaw8aw8»
                                                                                                             (0,
                                                                                                              TypeStamp
                                                                                                                «Copyaw8aw8»
                                                                                                                35 23)
                                                                                                             (write_cons
                                                                                                                «Copyaw8str»
                                                                                                                (0,
                                                                                                                 TypeStamp
                                                                                                                   «Copyaw8str»
                                                                                                                   35 22)
                                                                                                                (write_cons
                                                                                                                   «Copystraw8»
                                                                                                                   (0,
                                                                                                                    TypeStamp
                                                                                                                      «Copystraw8»
                                                                                                                      35
                                                                                                                      21)
                                                                                                                   (write_cons
                                                                                                                      «Copystrstr»
                                                                                                                      (0,
                                                                                                                       TypeStamp
                                                                                                                         «Copystrstr»
                                                                                                                         35
                                                                                                                         20)
                                                                                                                      (write_cons
                                                                                                                         «Aw8updatebit»
                                                                                                                         (0,
                                                                                                                          TypeStamp
                                                                                                                            «Aw8updatebit»
                                                                                                                            35
                                                                                                                            19)
                                                                                                                         (write_cons
                                                                                                                            «Aw8subbit»
                                                                                                                            (0,
                                                                                                                             TypeStamp
                                                                                                                               «Aw8subbit»
                                                                                                                               35
                                                                                                                               18)
                                                                                                                            (write_cons
                                                                                                                               «Aw8update»
                                                                                                                               (0,
                                                                                                                                TypeStamp
                                                                                                                                  «Aw8update»
                                                                                                                                  35
                                                                                                                                  17)
                                                                                                                               (write_cons
                                                                                                                                  «Aw8scanneq»
                                                                                                                                  (0,
                                                                                                                                   TypeStamp
                                                                                                                                     «Aw8scanneq»
                                                                                                                                     35
                                                                                                                                     16)
                                                                                                                                  (write_cons
                                                                                                                                     «Aw8scaneq»
                                                                                                                                     (0,
                                                                                                                                      TypeStamp
                                                                                                                                        «Aw8scaneq»
                                                                                                                                        35
                                                                                                                                        15)
                                                                                                                                     (write_cons
                                                                                                                                        «Aw8length»
                                                                                                                                        (0,
                                                                                                                                         TypeStamp
                                                                                                                                           «Aw8length»
                                                                                                                                           35
                                                                                                                                           14)
                                                                                                                                        (write_cons
                                                                                                                                           «Aw8sub»
                                                                                                                                           (0,
                                                                                                                                            TypeStamp
                                                                                                                                              «Aw8sub»
                                                                                                                                              35
                                                                                                                                              13)
                                                                                                                                           (write_cons
                                                                                                                                              «Aw8alloc»
                                                                                                                                              (0,
                                                                                                                                               TypeStamp
                                                                                                                                                 «Aw8alloc»
                                                                                                                                                 35
                                                                                                                                                 12)
                                                                                                                                              (write_cons
                                                                                                                                                 «Opderef»
                                                                                                                                                 (0,
                                                                                                                                                  TypeStamp
                                                                                                                                                    «Opderef»
                                                                                                                                                    35
                                                                                                                                                    11)
                                                                                                                                                 (write_cons
                                                                                                                                                    «Opref»
                                                                                                                                                    (0,
                                                                                                                                                     TypeStamp
                                                                                                                                                       «Opref»
                                                                                                                                                       35
                                                                                                                                                       10)
                                                                                                                                                    (write_cons
                                                                                                                                                       «Opassign»
                                                                                                                                                       (0,
                                                                                                                                                        TypeStamp
                                                                                                                                                          «Opassign»
                                                                                                                                                          35
                                                                                                                                                          9)
                                                                                                                                                       (write_cons
                                                                                                                                                          «Opapp»
                                                                                                                                                          (0,
                                                                                                                                                           TypeStamp
                                                                                                                                                             «Opapp»
                                                                                                                                                             35
                                                                                                                                                             8)
                                                                                                                                                          (write_cons
                                                                                                                                                             «Test»
                                                                                                                                                             (2,
                                                                                                                                                              TypeStamp
                                                                                                                                                                «Test»
                                                                                                                                                                35
                                                                                                                                                                7)
                                                                                                                                                             (write_cons
                                                                                                                                                                «Ptreq»
                                                                                                                                                                (0,
                                                                                                                                                                 TypeStamp
                                                                                                                                                                   «Ptreq»
                                                                                                                                                                   35
                                                                                                                                                                   6)
                                                                                                                                                                (write_cons
                                                                                                                                                                   «Polycompare»
                                                                                                                                                                   (0,
                                                                                                                                                                    TypeStamp
                                                                                                                                                                      «Polycompare»
                                                                                                                                                                      35
                                                                                                                                                                      5)
                                                                                                                                                                   (write_cons
                                                                                                                                                                      «Equality»
                                                                                                                                                                      (0,
                                                                                                                                                                       TypeStamp
                                                                                                                                                                         «Equality»
                                                                                                                                                                         35
                                                                                                                                                                         4)
                                                                                                                                                                      (write_cons
                                                                                                                                                                         «Fromto»
                                                                                                                                                                         (2,
                                                                                                                                                                          TypeStamp
                                                                                                                                                                            «Fromto»
                                                                                                                                                                            35
                                                                                                                                                                            3)
                                                                                                                                                                         (write_cons
                                                                                                                                                                            «Unsafeindextest»
                                                                                                                                                                            (1,
                                                                                                                                                                             TypeStamp
                                                                                                                                                                               «Unsafeindextest»
                                                                                                                                                                               35
                                                                                                                                                                               2)
                                                                                                                                                                            (write_cons
                                                                                                                                                                               «Unsafeindexarith»
                                                                                                                                                                               (1,
                                                                                                                                                                                TypeStamp
                                                                                                                                                                                  «Unsafeindexarith»
                                                                                                                                                                                  35
                                                                                                                                                                                  1)
                                                                                                                                                                               (write_cons
                                                                                                                                                                                  «Arith»
                                                                                                                                                                                  (2,
                                                                                                                                                                                   TypeStamp
                                                                                                                                                                                     «Arith»
                                                                                                                                                                                     35
                                                                                                                                                                                     0)
                                                                                                                                                                                  AstProg_env_12)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) -/
def AstProg_env_13 : sem_env v :=
  write_cons (mlit "Env_id") (0, TypeStamp (mlit "Env_id") 35 58) (write_cons (mlit "Eval") (0, TypeStamp (mlit "Eval") 35 57) (write_cons (mlit "Ffi") (1, TypeStamp (mlit "Ffi") 35 56) (write_cons (mlit "Configgc") (0, TypeStamp (mlit "Configgc") 35 55) (write_cons (mlit "Listappend") (0, TypeStamp (mlit "Listappend") 35 54) (write_cons (mlit "Thunkop") (1, TypeStamp (mlit "Thunkop") 35 53) (write_cons (mlit "Aw8updatebit_unsafe") (0, TypeStamp (mlit "Aw8updatebit_unsafe") 35 52) (write_cons (mlit "Aw8subbit_unsafe") (0, TypeStamp (mlit "Aw8subbit_unsafe") 35 51) (write_cons (mlit "Aw8update_unsafe") (0, TypeStamp (mlit "Aw8update_unsafe") 35 50) (write_cons (mlit "Aw8sub_unsafe") (0, TypeStamp (mlit "Aw8sub_unsafe") 35 49) (write_cons (mlit "Aupdate_unsafe") (0, TypeStamp (mlit "Aupdate_unsafe") 35 48) (write_cons (mlit "Asub_unsafe") (0, TypeStamp (mlit "Asub_unsafe") 35 47) (write_cons (mlit "Vsub_unsafe") (0, TypeStamp (mlit "Vsub_unsafe") 35 46) (write_cons (mlit "Strsub_unsafe") (0, TypeStamp (mlit "Strsub_unsafe") 35 45) (write_cons (mlit "Aupdate") (0, TypeStamp (mlit "Aupdate") 35 44) (write_cons (mlit "Alength") (0, TypeStamp (mlit "Alength") 35 43) (write_cons (mlit "Asub") (0, TypeStamp (mlit "Asub") 35 42) (write_cons (mlit "Aallocfixed") (0, TypeStamp (mlit "Aallocfixed") 35 41) (write_cons (mlit "Aallocempty") (0, TypeStamp (mlit "Aallocempty") 35 40) (write_cons (mlit "Aalloc") (0, TypeStamp (mlit "Aalloc") 35 39) (write_cons (mlit "Vlength") (0, TypeStamp (mlit "Vlength") 35 38) (write_cons (mlit "Vsub") (0, TypeStamp (mlit "Vsub") 35 37) (write_cons (mlit "Vfromlist") (0, TypeStamp (mlit "Vfromlist") 35 36) (write_cons (mlit "Strcat") (0, TypeStamp (mlit "Strcat") 35 35) (write_cons (mlit "Strscanneq") (0, TypeStamp (mlit "Strscanneq") 35 34) (write_cons (mlit "Strscaneq") (0, TypeStamp (mlit "Strscaneq") 35 33) (write_cons (mlit "Strlen") (0, TypeStamp (mlit "Strlen") 35 32) (write_cons (mlit "Strsub") (0, TypeStamp (mlit "Strsub") 35 31) (write_cons (mlit "Explode") (0, TypeStamp (mlit "Explode") 35 30) (write_cons (mlit "Implode") (0, TypeStamp (mlit "Implode") 35 29) (write_cons (mlit "Xoraw8str_unsafe") (0, TypeStamp (mlit "Xoraw8str_unsafe") 35 28) (write_cons (mlit "Copyarrarr") (0, TypeStamp (mlit "Copyarrarr") 35 27) (write_cons (mlit "Copyarrvec") (0, TypeStamp (mlit "Copyarrvec") 35 26) (write_cons (mlit "Copyvecarr") (0, TypeStamp (mlit "Copyvecarr") 35 25) (write_cons (mlit "Copyvecvec") (0, TypeStamp (mlit "Copyvecvec") 35 24) (write_cons (mlit "Copyaw8aw8") (0, TypeStamp (mlit "Copyaw8aw8") 35 23) (write_cons (mlit "Copyaw8str") (0, TypeStamp (mlit "Copyaw8str") 35 22) (write_cons (mlit "Copystraw8") (0, TypeStamp (mlit "Copystraw8") 35 21) (write_cons (mlit "Copystrstr") (0, TypeStamp (mlit "Copystrstr") 35 20) (write_cons (mlit "Aw8updatebit") (0, TypeStamp (mlit "Aw8updatebit") 35 19) (write_cons (mlit "Aw8subbit") (0, TypeStamp (mlit "Aw8subbit") 35 18) (write_cons (mlit "Aw8update") (0, TypeStamp (mlit "Aw8update") 35 17) (write_cons (mlit "Aw8scanneq") (0, TypeStamp (mlit "Aw8scanneq") 35 16) (write_cons (mlit "Aw8scaneq") (0, TypeStamp (mlit "Aw8scaneq") 35 15) (write_cons (mlit "Aw8length") (0, TypeStamp (mlit "Aw8length") 35 14) (write_cons (mlit "Aw8sub") (0, TypeStamp (mlit "Aw8sub") 35 13) (write_cons (mlit "Aw8alloc") (0, TypeStamp (mlit "Aw8alloc") 35 12) (write_cons (mlit "Opderef") (0, TypeStamp (mlit "Opderef") 35 11) (write_cons (mlit "Opref") (0, TypeStamp (mlit "Opref") 35 10) (write_cons (mlit "Opassign") (0, TypeStamp (mlit "Opassign") 35 9) (write_cons (mlit "Opapp") (0, TypeStamp (mlit "Opapp") 35 8) (write_cons (mlit "Test") (2, TypeStamp (mlit "Test") 35 7) (write_cons (mlit "Ptreq") (0, TypeStamp (mlit "Ptreq") 35 6) (write_cons (mlit "Polycompare") (0, TypeStamp (mlit "Polycompare") 35 5) (write_cons (mlit "Equality") (0, TypeStamp (mlit "Equality") 35 4) (write_cons (mlit "Fromto") (2, TypeStamp (mlit "Fromto") 35 3) (write_cons (mlit "Unsafeindextest") (1, TypeStamp (mlit "Unsafeindextest") 35 2) (write_cons (mlit "Unsafeindexarith") (1, TypeStamp (mlit "Unsafeindexarith") 35 1) (write_cons (mlit "Arith") (2, TypeStamp (mlit "Arith") 35 0) AstProg_env_12))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
/- HOL4: AstProg_env_14 =
  write_cons «Locs» (2,TypeStamp «Locs» 36 1) (write_cons «Nolocs» (0,TypeStamp «Nolocs» 36 0) AstProg_env_13) -/
def AstProg_env_14 : sem_env v :=
  write_cons (mlit "Locs") (2, TypeStamp (mlit "Locs") 36 1) (write_cons (mlit "Nolocs") (0, TypeStamp (mlit "Nolocs") 36 0) AstProg_env_13)
/- HOL4: AstProg_env_15 =
  write_cons «Lista» (1,TypeStamp «Lista» 37 4)
    (write_cons «Tuplea» (1,TypeStamp «Tuplea» 37 3)
       (write_cons «Consa» (1,TypeStamp «Consa» 37 2)
          (write_cons «Prima» (1,TypeStamp «Prima» 37 1) (write_cons «Anya» (0,TypeStamp «Anya» 37 0) AstProg_env_14)))) -/
def AstProg_env_15 : sem_env v :=
  write_cons (mlit "Lista") (1, TypeStamp (mlit "Lista") 37 4) (write_cons (mlit "Tuplea") (1, TypeStamp (mlit "Tuplea") 37 3) (write_cons (mlit "Consa") (1, TypeStamp (mlit "Consa") 37 2) (write_cons (mlit "Prima") (1, TypeStamp (mlit "Prima") 37 1) (write_cons (mlit "Anya") (0, TypeStamp (mlit "Anya") 37 0) AstProg_env_14))))
/- HOL4: AstProg_env_16 =
  write_cons «Assert» (2,TypeStamp «Assert» 38 15)
    (write_cons «Open» (2,TypeStamp «Open» 38 14)
       (write_cons «Lannot» (2,TypeStamp «Lannot» 38 13)
          (write_cons «Tannot» (2,TypeStamp «Tannot» 38 12)
             (write_cons «Letrec» (2,TypeStamp «Letrec» 38 11)
                (write_cons «Let» (3,TypeStamp «Let» 38 10)
                   (write_cons «Mat» (2,TypeStamp «Mat» 38 9)
                      (write_cons «If» (3,TypeStamp «If» 38 8)
                         (write_cons «Log» (3,TypeStamp «Log» 38 7)
                            (write_cons «App» (2,TypeStamp «App» 38 6)
                               (write_cons «Fun» (2,TypeStamp «Fun» 38 5)
                                  (write_cons «Ident» (1,TypeStamp «Ident» 38 4)
                                     (write_cons «Con» (2,TypeStamp «Con» 38 3)
                                        (write_cons «Lit» (1,TypeStamp «Lit» 38 2)
                                           (write_cons «Handle» (2,TypeStamp «Handle» 38 1)
                                              (write_cons «Raise» (1,TypeStamp «Raise» 38 0) AstProg_env_15))))))))))))))) -/
def AstProg_env_16 : sem_env v :=
  write_cons (mlit "Assert") (2, TypeStamp (mlit "Assert") 38 15) (write_cons (mlit "Open") (2, TypeStamp (mlit "Open") 38 14) (write_cons (mlit "Lannot") (2, TypeStamp (mlit "Lannot") 38 13) (write_cons (mlit "Tannot") (2, TypeStamp (mlit "Tannot") 38 12) (write_cons (mlit "Letrec") (2, TypeStamp (mlit "Letrec") 38 11) (write_cons (mlit "Let") (3, TypeStamp (mlit "Let") 38 10) (write_cons (mlit "Mat") (2, TypeStamp (mlit "Mat") 38 9) (write_cons (mlit "If") (3, TypeStamp (mlit "If") 38 8) (write_cons (mlit "Log") (3, TypeStamp (mlit "Log") 38 7) (write_cons (mlit "App") (2, TypeStamp (mlit "App") 38 6) (write_cons (mlit "Fun") (2, TypeStamp (mlit "Fun") 38 5) (write_cons (mlit "Ident") (1, TypeStamp (mlit "Ident") 38 4) (write_cons (mlit "Con") (2, TypeStamp (mlit "Con") 38 3) (write_cons (mlit "Lit") (1, TypeStamp (mlit "Lit") 38 2) (write_cons (mlit "Handle") (2, TypeStamp (mlit "Handle") 38 1) (write_cons (mlit "Raise") (1, TypeStamp (mlit "Raise") 38 0) AstProg_env_15)))))))))))))))
/- HOL4: AstProg_env_17 =
  write_cons «Dopen» (2,TypeStamp «Dopen» 39 8)
    (write_cons «Denv» (1,TypeStamp «Denv» 39 7)
       (write_cons «Dlocal» (2,TypeStamp «Dlocal» 39 6)
          (write_cons «Dmod» (2,TypeStamp «Dmod» 39 5)
             (write_cons «Dexn» (3,TypeStamp «Dexn» 39 4)
                (write_cons «Dtabbrev» (4,TypeStamp «Dtabbrev» 39 3)
                   (write_cons «Dtype» (2,TypeStamp «Dtype» 39 2)
                      (write_cons «Dletrec» (2,TypeStamp «Dletrec» 39 1)
                         (write_cons «Dlet» (3,TypeStamp «Dlet» 39 0) AstProg_env_16)))))))) -/
def AstProg_env_17 : sem_env v :=
  write_cons (mlit "Dopen") (2, TypeStamp (mlit "Dopen") 39 8) (write_cons (mlit "Denv") (1, TypeStamp (mlit "Denv") 39 7) (write_cons (mlit "Dlocal") (2, TypeStamp (mlit "Dlocal") 39 6) (write_cons (mlit "Dmod") (2, TypeStamp (mlit "Dmod") 39 5) (write_cons (mlit "Dexn") (3, TypeStamp (mlit "Dexn") 39 4) (write_cons (mlit "Dtabbrev") (4, TypeStamp (mlit "Dtabbrev") 39 3) (write_cons (mlit "Dtype") (2, TypeStamp (mlit "Dtype") 39 2) (write_cons (mlit "Dletrec") (2, TypeStamp (mlit "Dletrec") 39 1) (write_cons (mlit "Dlet") (3, TypeStamp (mlit "Dlet") 39 0) AstProg_env_16))))))))
/- HOL4: Ast_pp_lit_v =
  Recclosure (merge_env AstProg_env_17 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_lit»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Intlit»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Intlit»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_int»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Char»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Char»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_char»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Strlit»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strlit»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_string»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Word8»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Word8»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_word8»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Word64»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Word64»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_word64»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Float64»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Float64»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_word64»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]])])]
    «pp_lit» -/
def Ast_pp_lit_v : v :=
  Recclosure (merge_env AstProg_env_17 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_lit"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Intlit"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Intlit"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_int")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Char"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Char"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_char")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Strlit"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strlit"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Word8"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Word8"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_word8")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Word64"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Word64"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_word64")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Float64"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Float64"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_word64")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "pp_lit")
/- HOL4: AstProg_env_18 = write «pp_lit» Ast_pp_lit_v AstProg_env_17 -/
def AstProg_env_18 : sem_env v :=
  write (mlit "pp_lit") Ast_pp_lit_v AstProg_env_17
/- HOL4: Ast_pp_id_v =
  Recclosure (merge_env AstProg_env_18 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_id»,«pp_'m»,
      Fun «pp_'n»
        (Fun «x»
           (Mat (Var (Short «x»))
              [(Pcon (SOME (Short «Short»)) [Pvar «x0»],
                App Opapp
                  [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Short»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_'n»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Long»)) [Pvar «x0»; Pvar «x1»],
                App Opapp
                  [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Long»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_'m»); Var (Short «x0»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «pp_id»); Var (Short «pp_'m»)]; Var (Short «pp_'n»)];
                            Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]])])))] «pp_id» -/
def Ast_pp_id_v : v :=
  Recclosure (merge_env AstProg_env_18 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_id"), (mlit "pp_'m"), ast.Fun (mlit "pp_'n") (ast.Fun (mlit "x") (ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Short"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Short"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_'n")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Long"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Long"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_'m")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_id")), ast.Var (Short (mlit "pp_'m"))], ast.Var (Short (mlit "pp_'n"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]])])))] (mlit "pp_id")
/- HOL4: AstProg_env_19 = write «pp_id» Ast_pp_id_v AstProg_env_18 -/
def AstProg_env_19 : sem_env v :=
  write (mlit "pp_id") Ast_pp_id_v AstProg_env_18
/- HOL4: Ast_pp_ast_t_v =
  Recclosure (merge_env AstProg_env_19 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_ast_t»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Atvar»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Atvar»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_string»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Atfun»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Atfun»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_ast_t»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_ast_t»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Attup»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Attup»)];
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_ast_t»)]; Var (Short «x0»)];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Atapp»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Atapp»)];
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_ast_t»)]; Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp [App Opapp [Var (Short «pp_id»); Var (Short «pp_string»)]; Var (Short «pp_string»)];
                      Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]])])] «pp_ast_t» -/
def Ast_pp_ast_t_v : v :=
  Recclosure (merge_env AstProg_env_19 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_ast_t"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Atvar"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Atvar"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Atfun"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Atfun"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_ast_t")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_ast_t")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Attup"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Attup"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_ast_t"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Atapp"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Atapp"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_ast_t"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_id")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]])])] (mlit "pp_ast_t")
/- HOL4: AstProg_env_20 = write «pp_ast_t» Ast_pp_ast_t_v AstProg_env_19 -/
def AstProg_env_20 : sem_env v :=
  write (mlit "pp_ast_t") Ast_pp_ast_t_v AstProg_env_19
/- HOL4: Ast_pp_pat_v =
  Recclosure (merge_env AstProg_env_20 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_pat»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Pany»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Pany»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Pvar»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Pvar»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_string»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Plit»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Plit»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_lit»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Pcon»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Pcon»)];
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp
                     [Var (Short «pp_option»);
                      App Opapp [App Opapp [Var (Short «pp_id»); Var (Short «pp_string»)]; Var (Short «pp_string»)]];
                   Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_pat»)]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Pref»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Pref»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_pat»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Pas»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Pas»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_pat»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_string»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Ptannot»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Ptannot»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_pat»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_ast_t»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]])])] «pp_pat» -/
def Ast_pp_pat_v : v :=
  Recclosure (merge_env AstProg_env_20 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_pat"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Pany"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Pany"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Pvar"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Pvar"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Plit"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Plit"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_lit")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Pcon"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Pcon"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_option")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_id")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "pp_string"))]], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_pat"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Pref"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Pref"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_pat")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Pas"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Pas"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_pat")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Ptannot"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Ptannot"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_pat")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_ast_t")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]])])] (mlit "pp_pat")
/- HOL4: AstProg_env_21 = write «pp_pat» Ast_pp_pat_v AstProg_env_20 -/
def AstProg_env_21 : sem_env v :=
  write (mlit "pp_pat") Ast_pp_pat_v AstProg_env_20
/- HOL4: Ast_pp_lop_v =
  Recclosure (merge_env AstProg_env_21 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_lop»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Andalso»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Andalso»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Orelse»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Orelse»)];
             Con (SOME (Short «[]»)) []])])] «pp_lop» -/
def Ast_pp_lop_v : v :=
  Recclosure (merge_env AstProg_env_21 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_lop"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Andalso"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Andalso"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Orelse"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Orelse"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_lop")
/- HOL4: AstProg_env_22 = write «pp_lop» Ast_pp_lop_v AstProg_env_21 -/
def AstProg_env_22 : sem_env v :=
  write (mlit "pp_lop") Ast_pp_lop_v AstProg_env_21
/- HOL4: Ast_pp_shift_v =
  Recclosure (merge_env AstProg_env_22 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_shift»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Lsl»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Lsl»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Lsr»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Lsr»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Asr»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Asr»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Ror»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Ror»)]; Con (SOME (Short «[]»)) []])])]
    «pp_shift» -/
def Ast_pp_shift_v : v :=
  Recclosure (merge_env AstProg_env_22 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_shift"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Lsl"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Lsl"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Lsr"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Lsr"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Asr"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Asr"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Ror"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Ror"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_shift")
/- HOL4: AstProg_env_23 = write «pp_shift» Ast_pp_shift_v AstProg_env_22 -/
def AstProg_env_23 : sem_env v :=
  write (mlit "pp_shift") Ast_pp_shift_v AstProg_env_22
/- HOL4: Ast_pp_word_size_v =
  Recclosure (merge_env AstProg_env_23 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_word_size»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «W8»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «W8»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «W64»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «W64»)]; Con (SOME (Short «[]»)) []])])]
    «pp_word_size» -/
def Ast_pp_word_size_v : v :=
  Recclosure (merge_env AstProg_env_23 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_word_size"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "W8"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "W8"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "W64"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "W64"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_word_size")
/- HOL4: AstProg_env_24 = write «pp_word_size» Ast_pp_word_size_v AstProg_env_23 -/
def AstProg_env_24 : sem_env v :=
  write (mlit "pp_word_size") Ast_pp_word_size_v AstProg_env_23
/- HOL4: Ast_pp_prim_type_v =
  Recclosure (merge_env AstProg_env_24 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_prim_type»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Boolt»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Boolt»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Intt»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Intt»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Chart»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Chart»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strt»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strt»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Wordt»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Wordt»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_word_size»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Float64t»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Float64t»)];
             Con (SOME (Short «[]»)) []])])] «pp_prim_type» -/
def Ast_pp_prim_type_v : v :=
  Recclosure (merge_env AstProg_env_24 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_prim_type"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Boolt"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Boolt"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Intt"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Intt"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Chart"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Chart"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strt"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strt"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Wordt"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Wordt"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_word_size")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Float64t"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Float64t"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_prim_type")
/- HOL4: AstProg_env_25 = write «pp_prim_type» Ast_pp_prim_type_v AstProg_env_24 -/
def AstProg_env_25 : sem_env v :=
  write (mlit "pp_prim_type") Ast_pp_prim_type_v AstProg_env_24
/- HOL4: Ast_pp_div_round_v =
  Recclosure (merge_env AstProg_env_25 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_div_round»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Towardszero»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Towardszero»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Rounddown»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Rounddown»)];
             Con (SOME (Short «[]»)) []])])] «pp_div_round» -/
def Ast_pp_div_round_v : v :=
  Recclosure (merge_env AstProg_env_25 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_div_round"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Towardszero"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Towardszero"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Rounddown"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Rounddown"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_div_round")
/- HOL4: AstProg_env_26 = write «pp_div_round» Ast_pp_div_round_v AstProg_env_25 -/
def AstProg_env_26 : sem_env v :=
  write (mlit "pp_div_round") Ast_pp_div_round_v AstProg_env_25
/- HOL4: Ast_pp_arith_v =
  Recclosure (merge_env AstProg_env_26 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_arith»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Add»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Add»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Sub»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Sub»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Mul»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Mul»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Div_1»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Div_1»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_div_round»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Mod»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Mod»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_div_round»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Neg»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Neg»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «And»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «And»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Xor»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Xor»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Or»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Or»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Not»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Not»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Absolute»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Absolute»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Sqrt»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Sqrt»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Fma»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Fma»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Shift»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Shift»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_shift»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]])])]
    «pp_arith» -/
def Ast_pp_arith_v : v :=
  Recclosure (merge_env AstProg_env_26 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_arith"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Add"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Add"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Sub"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Sub"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Mul"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Mul"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Div_1"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Div_1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_div_round")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Mod"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Mod"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_div_round")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Neg"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Neg"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "And"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "And"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Xor"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Xor"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Or"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Or"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Not"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Not"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Absolute"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Absolute"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Sqrt"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Sqrt"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Fma"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Fma"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Shift"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Shift"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_shift")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "pp_arith")
/- HOL4: AstProg_env_27 = write «pp_arith» Ast_pp_arith_v AstProg_env_26 -/
def AstProg_env_27 : sem_env v :=
  write (mlit "pp_arith") Ast_pp_arith_v AstProg_env_26
/- HOL4: Ast_pp_opb_v =
  Recclosure (merge_env AstProg_env_27 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_opb»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Lt»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Lt»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Gt»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Gt»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Leq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Leq»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Geq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Geq»)]; Con (SOME (Short «[]»)) []])])]
    «pp_opb» -/
def Ast_pp_opb_v : v :=
  Recclosure (merge_env AstProg_env_27 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_opb"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Lt"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Lt"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Gt"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Gt"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Leq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Leq"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Geq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Geq"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_opb")
/- HOL4: AstProg_env_28 = write «pp_opb» Ast_pp_opb_v AstProg_env_27 -/
def AstProg_env_28 : sem_env v :=
  write (mlit "pp_opb") Ast_pp_opb_v AstProg_env_27
/- HOL4: Ast_pp_test_v =
  Recclosure (merge_env AstProg_env_28 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_test»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Equal_1»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Equal_1»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Compare»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Compare»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_opb»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Altcompare»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Altcompare»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_opb»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]])])]
    «pp_test» -/
def Ast_pp_test_v : v :=
  Recclosure (merge_env AstProg_env_28 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_test"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Equal_1"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Equal_1"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Compare"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Compare"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_opb")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Altcompare"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Altcompare"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_opb")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "pp_test")
/- HOL4: AstProg_env_29 = write «pp_test» Ast_pp_test_v AstProg_env_28 -/
def AstProg_env_29 : sem_env v :=
  write (mlit "pp_test") Ast_pp_test_v AstProg_env_28
/- HOL4: Ast_pp_thunk_mode_v =
  Recclosure (merge_env AstProg_env_29 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_thunk_mode»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Evaluated»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Evaluated»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Notevaluated»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Notevaluated»)];
             Con (SOME (Short «[]»)) []])])] «pp_thunk_mode» -/
def Ast_pp_thunk_mode_v : v :=
  Recclosure (merge_env AstProg_env_29 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_thunk_mode"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Evaluated"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Evaluated"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Notevaluated"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Notevaluated"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_thunk_mode")
/- HOL4: AstProg_env_30 = write «pp_thunk_mode» Ast_pp_thunk_mode_v AstProg_env_29 -/
def AstProg_env_30 : sem_env v :=
  write (mlit "pp_thunk_mode") Ast_pp_thunk_mode_v AstProg_env_29
/- HOL4: Ast_pp_thunk_op_v =
  Recclosure (merge_env AstProg_env_30 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_thunk_op»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Allocthunk»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Allocthunk»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_thunk_mode»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Updatethunk»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Updatethunk»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_thunk_mode»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Forcethunk»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Forcethunk»)];
             Con (SOME (Short «[]»)) []])])] «pp_thunk_op» -/
def Ast_pp_thunk_op_v : v :=
  Recclosure (merge_env AstProg_env_30 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_thunk_op"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Allocthunk"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Allocthunk"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_thunk_mode")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Updatethunk"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Updatethunk"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_thunk_mode")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Forcethunk"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Forcethunk"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_thunk_op")
/- HOL4: AstProg_env_31 = write «pp_thunk_op» Ast_pp_thunk_op_v AstProg_env_30 -/
def AstProg_env_31 : sem_env v :=
  write (mlit "pp_thunk_op") Ast_pp_thunk_op_v AstProg_env_30
/- HOL4: Ast_pp_op_v =
  Recclosure (merge_env AstProg_env_31 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_op»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Arith»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Arith»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_arith»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_prim_type»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Unsafeindexarith»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Unsafeindexarith»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_arith»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Unsafeindextest»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Unsafeindextest»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_test»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Fromto»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Fromto»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_prim_type»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_prim_type»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Equality»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Equality»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Polycompare»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Polycompare»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Ptreq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Ptreq»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Test»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Test»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_test»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_prim_type»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Opapp»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Opapp»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Opassign»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Opassign»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Opref»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Opref»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Opderef»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Opderef»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8alloc»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8alloc»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8sub»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8sub»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8length»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8length»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8scaneq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8scaneq»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8scanneq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8scanneq»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8update»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8update»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8subbit»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8subbit»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8updatebit»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8updatebit»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copystrstr»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copystrstr»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copystraw8»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copystraw8»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copyaw8str»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copyaw8str»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copyaw8aw8»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copyaw8aw8»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copyvecvec»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copyvecvec»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copyvecarr»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copyvecarr»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copyarrvec»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copyarrvec»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Copyarrarr»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Copyarrarr»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Xoraw8str_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Xoraw8str_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Implode»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Implode»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Explode»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Explode»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strsub»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strsub»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strlen»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strlen»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strscaneq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strscaneq»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strscanneq»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strscanneq»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strcat»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strcat»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Vfromlist»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Vfromlist»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Vsub»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Vsub»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Vlength»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Vlength»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aalloc»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aalloc»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aallocempty»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aallocempty»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aallocfixed»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aallocfixed»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Asub»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Asub»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Alength»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Alength»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aupdate»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aupdate»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Strsub_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Strsub_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Vsub_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Vsub_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Asub_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Asub_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aupdate_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aupdate_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8sub_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8sub_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8update_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8update_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8subbit_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8subbit_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Aw8updatebit_unsafe»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Aw8updatebit_unsafe»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Thunkop»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Thunkop»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_thunk_op»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Listappend»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Listappend»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Configgc»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Configgc»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Ffi»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Ffi»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_string»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Eval»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Eval»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Env_id»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Env_id»)];
             Con (SOME (Short «[]»)) []])])] «pp_op» -/
def Ast_pp_op_v : v :=
  Recclosure (merge_env AstProg_env_31 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_op"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Arith"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Arith"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_arith")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_prim_type")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Unsafeindexarith"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Unsafeindexarith"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_arith")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Unsafeindextest"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Unsafeindextest"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_test")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Fromto"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Fromto"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_prim_type")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_prim_type")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Equality"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Equality"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Polycompare"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Polycompare"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Ptreq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Ptreq"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Test"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Test"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_test")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_prim_type")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Opapp"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Opapp"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Opassign"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Opassign"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Opref"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Opref"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Opderef"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Opderef"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8alloc"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8alloc"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8sub"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8sub"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8length"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8length"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8scaneq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8scaneq"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8scanneq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8scanneq"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8update"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8update"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8subbit"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8subbit"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8updatebit"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8updatebit"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copystrstr"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copystrstr"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copystraw8"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copystraw8"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copyaw8str"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copyaw8str"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copyaw8aw8"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copyaw8aw8"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copyvecvec"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copyvecvec"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copyvecarr"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copyvecarr"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copyarrvec"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copyarrvec"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Copyarrarr"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Copyarrarr"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Xoraw8str_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Xoraw8str_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Implode"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Implode"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Explode"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Explode"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strsub"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strsub"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strlen"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strlen"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strscaneq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strscaneq"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strscanneq"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strscanneq"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strcat"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strcat"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Vfromlist"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Vfromlist"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Vsub"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Vsub"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Vlength"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Vlength"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aalloc"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aalloc"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aallocempty"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aallocempty"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aallocfixed"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aallocfixed"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Asub"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Asub"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Alength"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Alength"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aupdate"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aupdate"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Strsub_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Strsub_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Vsub_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Vsub_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Asub_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Asub_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aupdate_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aupdate_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8sub_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8sub_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8update_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8update_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8subbit_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8subbit_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Aw8updatebit_unsafe"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Aw8updatebit_unsafe"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Thunkop"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Thunkop"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_thunk_op")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Listappend"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Listappend"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Configgc"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Configgc"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Ffi"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Ffi"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Eval"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Eval"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Env_id"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Env_id"))], ast.Con (some (Short (mlit "[]"))) []])])] (mlit "pp_op")
/- HOL4: AstProg_env_32 = write «pp_op» Ast_pp_op_v AstProg_env_31 -/
def AstProg_env_32 : sem_env v :=
  write (mlit "pp_op") Ast_pp_op_v AstProg_env_31
/- HOL4: Ast_pp_locs_v =
  Recclosure (merge_env AstProg_env_32 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_locs»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Nolocs»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Nolocs»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Locs»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Locs»)];
             Con (SOME (Short «::»))
               [App Opapp
                  [Fun «x»
                     (App Opapp
                        [Var (Long «PrettyPrinter» (Short «tuple»));
                         Mat (Var (Short «x»))
                           [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                             Con (SOME (Short «::»))
                               [App Opapp [Var (Short «pp_int»); Var (Short «x0»)];
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «pp_int»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]])]]);
                   Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp
                     [Fun «x»
                        (App Opapp
                           [Var (Long «PrettyPrinter» (Short «tuple»));
                            Mat (Var (Short «x»))
                              [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «pp_int»); Var (Short «x0»)];
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «pp_int»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]])]]);
                      Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]])])] «pp_locs» -/
def Ast_pp_locs_v : v :=
  Recclosure (merge_env AstProg_env_32 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_locs"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Nolocs"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Nolocs"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Locs"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Locs"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_int")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_int")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]]), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_int")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_int")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]]), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]])])] (mlit "pp_locs")
/- HOL4: AstProg_env_33 = write «pp_locs» Ast_pp_locs_v AstProg_env_32 -/
def AstProg_env_33 : sem_env v :=
  write (mlit "pp_locs") Ast_pp_locs_v AstProg_env_32
/- HOL4: Ast_pp_shape_assert_v =
  Recclosure (merge_env AstProg_env_33 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_shape_assert»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Anya»)) [],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Anya»)];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Prima»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Prima»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_prim_type»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Consa»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Consa»)];
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp [App Opapp [Var (Short «pp_id»); Var (Short «pp_string»)]; Var (Short «pp_string»)];
                   Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Tuplea»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Tuplea»)];
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_shape_assert»)]; Var (Short «x0»)];
                Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Lista»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Lista»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_shape_assert»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]])])]
    «pp_shape_assert» -/
def Ast_pp_shape_assert_v : v :=
  Recclosure (merge_env AstProg_env_33 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_shape_assert"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Anya"))) [], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Anya"))], ast.Con (some (Short (mlit "[]"))) []]), (ast.Pcon (some (Short (mlit "Prima"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Prima"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_prim_type")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Consa"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Consa"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_id")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Tuplea"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Tuplea"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_shape_assert"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Lista"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Lista"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_shape_assert")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "pp_shape_assert")
/- HOL4: AstProg_env_34 = write «pp_shape_assert» Ast_pp_shape_assert_v AstProg_env_33 -/
def AstProg_env_34 : sem_env v :=
  write (mlit "pp_shape_assert") Ast_pp_shape_assert_v AstProg_env_33
/- HOL4: Ast_pp_exp_v =
  Recclosure (merge_env AstProg_env_34 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_exp»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Raise»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Raise»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Handle»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Handle»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [Var (Short «pp_list»);
                         Fun «x»
                           (App Opapp
                              [Var (Long «PrettyPrinter» (Short «tuple»));
                               Mat (Var (Short «x»))
                                 [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «pp_pat»); Var (Short «x0»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]])]])];
                      Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Lit»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_lit»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Con»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Con»)];
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp
                     [Var (Short «pp_option»);
                      App Opapp [App Opapp [Var (Short «pp_id»); Var (Short «pp_string»)]; Var (Short «pp_string»)]];
                   Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_exp»)]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Ident»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Ident»)];
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp [App Opapp [Var (Short «pp_id»); Var (Short «pp_string»)]; Var (Short «pp_string»)];
                   Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Fun»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Fun»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «App»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «App»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_op»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_exp»)]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Log»)) [Pvar «x0»; Pvar «x1»; Pvar «x2»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Log»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_lop»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_exp»); Var (Short «x2»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «If»)) [Pvar «x0»; Pvar «x1»; Pvar «x2»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «If»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_exp»); Var (Short «x2»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Mat»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Mat»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [Var (Short «pp_list»);
                         Fun «x»
                           (App Opapp
                              [Var (Long «PrettyPrinter» (Short «tuple»));
                               Mat (Var (Short «x»))
                                 [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «pp_pat»); Var (Short «x0»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]])]])];
                      Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Let»)) [Pvar «x0»; Pvar «x1»; Pvar «x2»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Let»)];
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pp_option»); Var (Short «pp_string»)]; Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_exp»); Var (Short «x2»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Letrec»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Letrec»)];
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp
                     [Var (Short «pp_list»);
                      Fun «x»
                        (App Opapp
                           [Var (Long «PrettyPrinter» (Short «tuple»));
                            Mat (Var (Short «x»))
                              [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                Con (SOME (Short «::»))
                                  [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [Fun «x»
                                           (App Opapp
                                              [Var (Long «PrettyPrinter» (Short «tuple»));
                                               Mat (Var (Short «x»))
                                                 [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                                   Con (SOME (Short «::»))
                                                     [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                                                      Con (SOME (Short «::»))
                                                        [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)];
                                                         Con (SOME (Short «[]»)) []]])]]); Var (Short «x1»)];
                                      Con (SOME (Short «[]»)) []]])]])]; Var (Short «x0»)];
                Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Tannot»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Tannot»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_ast_t»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Lannot»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Lannot»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_locs»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Open»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Open»)];
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_string»)]; Var (Short «x0»)];
                Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Assert»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Assert»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_exp»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_shape_assert»); Var (Short «x1»)]; Con (SOME (Short «[]»)) []]]])])]
    «pp_exp» -/
def Ast_pp_exp_v : v :=
  Recclosure (merge_env AstProg_env_34 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_exp"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Raise"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Raise"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Handle"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Handle"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_pat")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]])], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Lit"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Lit"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_lit")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Con"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Con"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_option")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_id")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "pp_string"))]], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_exp"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Ident"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Ident"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_id")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Fun"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Fun"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "App"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "App"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_op")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_exp"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Log"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1"), ast.Pvar (mlit "x2")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Log"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_lop")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x2"))], ast.Con (some (Short (mlit "[]"))) []]]]]), (ast.Pcon (some (Short (mlit "If"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1"), ast.Pvar (mlit "x2")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "If"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x2"))], ast.Con (some (Short (mlit "[]"))) []]]]]), (ast.Pcon (some (Short (mlit "Mat"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Mat"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_pat")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]])], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Let"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1"), ast.Pvar (mlit "x2")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Let"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_option")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x2"))], ast.Con (some (Short (mlit "[]"))) []]]]]), (ast.Pcon (some (Short (mlit "Letrec"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Letrec"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]]), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]])], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Tannot"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Tannot"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_ast_t")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Lannot"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Lannot"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Open"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Open"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Assert"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Assert"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_shape_assert")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]])])] (mlit "pp_exp")
/- HOL4: AstProg_env_35 = write «pp_exp» Ast_pp_exp_v AstProg_env_34 -/
def AstProg_env_35 : sem_env v :=
  write (mlit "pp_exp") Ast_pp_exp_v AstProg_env_34
/- HOL4: Ast_pp_dec_v =
  Recclosure (merge_env AstProg_env_35 (merge_env SocketIOProg_env_43 init_env))
    [(«pp_dec»,«x»,
      Mat (Var (Short «x»))
        [(Pcon (SOME (Short «Dlet»)) [Pvar «x0»; Pvar «x1»; Pvar «x2»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dlet»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_locs»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_pat»); Var (Short «x1»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_exp»); Var (Short «x2»)]; Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Dletrec»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dletrec»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_locs»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [Var (Short «pp_list»);
                         Fun «x»
                           (App Opapp
                              [Var (Long «PrettyPrinter» (Short «tuple»));
                               Mat (Var (Short «x»))
                                 [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                   Con (SOME (Short «::»))
                                     [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [Fun «x»
                                              (App Opapp
                                                 [Var (Long «PrettyPrinter» (Short «tuple»));
                                                  Mat (Var (Short «x»))
                                                    [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                                      Con (SOME (Short «::»))
                                                        [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp [Var (Short «pp_exp»); Var (Short «x1»)];
                                                            Con (SOME (Short «[]»)) []]])]]); Var (Short «x1»)];
                                         Con (SOME (Short «[]»)) []]])]])]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Dtype»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dtype»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_locs»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [Var (Short «pp_list»);
                         Fun «x»
                           (App Opapp
                              [Var (Long «PrettyPrinter» (Short «tuple»));
                               Mat (Var (Short «x»))
                                 [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                   Con (SOME (Short «::»))
                                     [App Opapp
                                        [App Opapp [Var (Short «pp_list»); Var (Short «pp_string»)]; Var (Short «x0»)];
                                      Con (SOME (Short «::»))
                                        [App Opapp
                                           [Fun «x»
                                              (App Opapp
                                                 [Var (Long «PrettyPrinter» (Short «tuple»));
                                                  Mat (Var (Short «x»))
                                                    [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                                      Con (SOME (Short «::»))
                                                        [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                                                         Con (SOME (Short «::»))
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «pp_list»);
                                                                  Fun «x»
                                                                    (App Opapp
                                                                       [Var (Long «PrettyPrinter» (Short «tuple»));
                                                                        Mat (Var (Short «x»))
                                                                          [(Pcon NONE [Pvar «x0»; Pvar «x1»],
                                                                            Con (SOME (Short «::»))
                                                                              [App Opapp
                                                                                 [Var (Short «pp_string»);
                                                                                  Var (Short «x0»)];
                                                                               Con (SOME (Short «::»))
                                                                                 [App Opapp
                                                                                    [App Opapp
                                                                                       [Var (Short «pp_list»);
                                                                                        Var (Short «pp_ast_t»)];
                                                                                     Var (Short «x1»)];
                                                                                  Con (SOME (Short «[]»)) []]])]])];
                                                               Var (Short «x1»)]; Con (SOME (Short «[]»)) []]])]]);
                                            Var (Short «x1»)]; Con (SOME (Short «[]»)) []]])]])]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Dtabbrev»)) [Pvar «x0»; Pvar «x1»; Pvar «x2»; Pvar «x3»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dtabbrev»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_locs»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_string»)]; Var (Short «x1»)];
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «pp_string»); Var (Short «x2»)];
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Short «pp_ast_t»); Var (Short «x3»)]; Con (SOME (Short «[]»)) []]]]]]);
         (Pcon (SOME (Short «Dexn»)) [Pvar «x0»; Pvar «x1»; Pvar «x2»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dexn»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_locs»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «pp_string»); Var (Short «x1»)];
                   Con (SOME (Short «::»))
                     [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_ast_t»)]; Var (Short «x2»)];
                      Con (SOME (Short «[]»)) []]]]]);
         (Pcon (SOME (Short «Dmod»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dmod»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_string»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_dec»)]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Dlocal»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dlocal»)];
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_dec»)]; Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_dec»)]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]]);
         (Pcon (SOME (Short «Denv»)) [Pvar «x0»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Denv»)];
             Con (SOME (Short «::»)) [App Opapp [Var (Short «pp_string»); Var (Short «x0»)]; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Dopen»)) [Pvar «x0»; Pvar «x1»],
          App Opapp
            [App Opapp [Var (Long «PrettyPrinter» (Short «app_block»)); Lit (StrLit «Dopen»)];
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «pp_locs»); Var (Short «x0»)];
                Con (SOME (Short «::»))
                  [App Opapp [App Opapp [Var (Short «pp_list»); Var (Short «pp_string»)]; Var (Short «x1»)];
                   Con (SOME (Short «[]»)) []]]])])] «pp_dec» -/
def Ast_pp_dec_v : v :=
  Recclosure (merge_env AstProg_env_35 (merge_env SocketIOProg_env_43 init_env)) [((mlit "pp_dec"), (mlit "x"), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon (some (Short (mlit "Dlet"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1"), ast.Pvar (mlit "x2")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dlet"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_pat")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x2"))], ast.Con (some (Short (mlit "[]"))) []]]]]), (ast.Pcon (some (Short (mlit "Dletrec"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dletrec"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_exp")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]]), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]])], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Dtype"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dtype"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Fun (mlit "x") (ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "tuple"))), ast.Mat (ast.Var (Short (mlit "x"))) [(ast.Pcon none [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_ast_t"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]])], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]]), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]])]])], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Dtabbrev"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1"), ast.Pvar (mlit "x2"), ast.Pvar (mlit "x3")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dtabbrev"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x2"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_ast_t")), ast.Var (Short (mlit "x3"))], ast.Con (some (Short (mlit "[]"))) []]]]]]), (ast.Pcon (some (Short (mlit "Dexn"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1"), ast.Pvar (mlit "x2")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dexn"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_ast_t"))], ast.Var (Short (mlit "x2"))], ast.Con (some (Short (mlit "[]"))) []]]]]), (ast.Pcon (some (Short (mlit "Dmod"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dmod"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_dec"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Dlocal"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dlocal"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_dec"))], ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_dec"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]]), (ast.Pcon (some (Short (mlit "Denv"))) [ast.Pvar (mlit "x0")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Denv"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_string")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "[]"))) []]]), (ast.Pcon (some (Short (mlit "Dopen"))) [ast.Pvar (mlit "x0"), ast.Pvar (mlit "x1")], ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "PrettyPrinter") (Short (mlit "app_block"))), ast.Lit (ast.StrLit (mlit "Dopen"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.Var (Short (mlit "pp_locs")), ast.Var (Short (mlit "x0"))], ast.Con (some (Short (mlit "::"))) [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "pp_list")), ast.Var (Short (mlit "pp_string"))], ast.Var (Short (mlit "x1"))], ast.Con (some (Short (mlit "[]"))) []]]])])] (mlit "pp_dec")
/- HOL4: AstProg_env_36 = write «pp_dec» Ast_pp_dec_v AstProg_env_35 -/
def AstProg_env_36 : sem_env v :=
  write (mlit "pp_dec") Ast_pp_dec_v AstProg_env_35
/- HOL4: AstProg_env_37 = write_mod «Ast» AstProg_env_36 SocketIOProg_env_43 -/
def AstProg_env_37 : sem_env v :=
  write_mod (mlit "Ast") AstProg_env_36 SocketIOProg_env_43
/- HOL4: ∀ffi po.
    AstProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 22; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 22, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 23; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 23, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 24; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 24, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_2 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 25; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 25, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_3 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 26; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 26, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_4 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 27; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 27, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_5 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 28; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 28, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_6 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 29; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 29, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_7 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 30; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_7 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 30, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_8 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 31; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_8 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 31, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_9 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 32; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_9 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 32, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_10 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 33; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_10 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 33, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_11 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 34; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_11 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 34, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_12 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 35; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_12 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 35, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_13 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 36; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_13 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 36, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_14 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 37; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_14 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 37, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_15 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 38; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_15 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 38, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_16 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 39; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_16 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 39, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    AstProg_st_17 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 40; next_exn_stamp := 11; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def AstProg_st_17 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 40, next_exn_stamp := 11, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

/- HOL4: ast_type_decs =
  [Dtype NoLocs
     [([],«lit»,
       [(«Intlit»,[Atapp [] (Short «int»)]); («Char»,[Atapp [] (Short «char»)]); («Strlit»,[Atapp [] (Short «string»)]);
        («Word8»,[Atapp [] (Short «word8»)]); («Word64»,[Atapp [] (Short «word64»)]);
        («Float64»,[Atapp [] (Short «word64»)])])];
   Dtype NoLocs
     [([«'m»; «'n»],«id»,[(«Short»,[Atvar «'n»]); («Long»,[Atvar «'m»; Atapp [Atvar «'m»; Atvar «'n»] (Short «id»)])])];
   Dtype NoLocs
     [([],«ast_t»,
       [(«Atvar»,[Atapp [] (Short «string»)]); («Atfun»,[Atapp [] (Short «ast_t»); Atapp [] (Short «ast_t»)]);
        («Attup»,[Atapp [Atapp [] (Short «ast_t»)] (Short «list»)]);
        («Atapp»,
         [Atapp [Atapp [] (Short «ast_t»)] (Short «list»);
          Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)])])];
   Dtype NoLocs
     [([],«pat»,
       [(«Pany»,[]); («Pvar»,[Atapp [] (Short «string»)]); («Plit»,[Atapp [] (Short «lit»)]);
        («Pcon»,
         [Atapp [Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)] (Short «option»);
          Atapp [Atapp [] (Short «pat»)] (Short «list»)]); («Pref»,[Atapp [] (Short «pat»)]);
        («Pas»,[Atapp [] (Short «pat»); Atapp [] (Short «string»)]);
        («Ptannot»,[Atapp [] (Short «pat»); Atapp [] (Short «ast_t»)])])];
   Dtype NoLocs [([],«lop»,[(«Andalso»,[]); («Orelse»,[])])];
   Dtype NoLocs [([],«shift»,[(«Lsl»,[]); («Lsr»,[]); («Asr»,[]); («Ror»,[])])];
   Dtype NoLocs [([],«word_size»,[(«W8»,[]); («W64»,[])])];
   Dtype NoLocs
     [([],«prim_type»,
       [(«Boolt»,[]); («Intt»,[]); («Chart»,[]); («Strt»,[]); («Wordt»,[Atapp [] (Short «word_size»)]); («Float64t»,[])])];
   Dtype NoLocs [([],«div_round»,[(«Towardszero»,[]); («Rounddown»,[])])];
   Dtype NoLocs
     [([],«arith»,
       [(«Add»,[]); («Sub»,[]); («Mul»,[]); («Div_1»,[Atapp [] (Short «div_round»)]);
        («Mod»,[Atapp [] (Short «div_round»)]); («Neg»,[]); («And»,[]); («Xor»,[]); («Or»,[]); («Not»,[]);
        («Absolute»,[]); («Sqrt»,[]); («Fma»,[]); («Shift»,[Atapp [] (Short «shift»)])])];
   Dtype NoLocs [([],«opb»,[(«Lt»,[]); («Gt»,[]); («Leq»,[]); («Geq»,[])])];
   Dtype NoLocs
     [([],«test»,[(«Equal_1»,[]); («Compare»,[Atapp [] (Short «opb»)]); («Altcompare»,[Atapp [] (Short «opb»)])])];
   Dtype NoLocs [([],«thunk_mode»,[(«Evaluated»,[]); («Notevaluated»,[])])];
   Dtype NoLocs
     [([],«thunk_op»,
       [(«Allocthunk»,[Atapp [] (Short «thunk_mode»)]); («Updatethunk»,[Atapp [] (Short «thunk_mode»)]);
        («Forcethunk»,[])])];
   Dtype NoLocs
     [([],«op»,
       [(«Arith»,[Atapp [] (Short «arith»); Atapp [] (Short «prim_type»)]);
        («Unsafeindexarith»,[Atapp [] (Short «arith»)]); («Unsafeindextest»,[Atapp [] (Short «test»)]);
        («Fromto»,[Atapp [] (Short «prim_type»); Atapp [] (Short «prim_type»)]); («Equality»,[]); («Polycompare»,[]);
        («Ptreq»,[]); («Test»,[Atapp [] (Short «test»); Atapp [] (Short «prim_type»)]); («Opapp»,[]); («Opassign»,[]);
        («Opref»,[]); («Opderef»,[]); («Aw8alloc»,[]); («Aw8sub»,[]); («Aw8length»,[]); («Aw8scaneq»,[]);
        («Aw8scanneq»,[]); («Aw8update»,[]); («Aw8subbit»,[]); («Aw8updatebit»,[]); («Copystrstr»,[]);
        («Copystraw8»,[]); («Copyaw8str»,[]); («Copyaw8aw8»,[]); («Copyvecvec»,[]); («Copyvecarr»,[]);
        («Copyarrvec»,[]); («Copyarrarr»,[]); («Xoraw8str_unsafe»,[]); («Implode»,[]); («Explode»,[]); («Strsub»,[]);
        («Strlen»,[]); («Strscaneq»,[]); («Strscanneq»,[]); («Strcat»,[]); («Vfromlist»,[]); («Vsub»,[]);
        («Vlength»,[]); («Aalloc»,[]); («Aallocempty»,[]); («Aallocfixed»,[]); («Asub»,[]); («Alength»,[]);
        («Aupdate»,[]); («Strsub_unsafe»,[]); («Vsub_unsafe»,[]); («Asub_unsafe»,[]); («Aupdate_unsafe»,[]);
        («Aw8sub_unsafe»,[]); («Aw8update_unsafe»,[]); («Aw8subbit_unsafe»,[]); («Aw8updatebit_unsafe»,[]);
        («Thunkop»,[Atapp [] (Short «thunk_op»)]); («Listappend»,[]); («Configgc»,[]);
        («Ffi»,[Atapp [] (Short «string»)]); («Eval»,[]); («Env_id»,[])])];
   Dtype NoLocs
     [([],«locs»,
       [(«Nolocs»,[]);
        («Locs»,
         [Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)];
          Attup [Atapp [] (Short «int»); Atapp [] (Short «int»)]])])];
   Dtype NoLocs
     [([],«shape_assert»,
       [(«Anya»,[]); («Prima»,[Atapp [] (Short «prim_type»)]);
        («Consa»,[Atapp [Atapp [] (Short «string»); Atapp [] (Short «string»)] (Short «id»)]);
        («Tuplea»,[Atapp [Atapp [] (Short «shape_assert»)] (Short «list»)]);
        («Lista»,[Atapp [] (Short «shape_assert»)])])];
   Dtype NoLocs
     [([],«exp»,
       [(«Raise»,[Atapp [] (Short «exp»)]);
        («Handle»,
         [Atapp [] (Short «exp»); Atapp [Attup [Atapp [] (Short «pat»); Atapp [] (Short «exp»)]] (Short «list»)]);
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
        («Assert»,[Atapp [] (Short «exp»); Atapp [] (Short «shape_assert»)])])];
   Dtype NoLocs
     [([],«dec»,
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
        («Dopen»,[Atapp [] (Short «locs»); Atapp [Atapp [] (Short «string»)] (Short «list»)])])]] -/
def ast_type_decs : List ast.dec :=
  [ast.Dtype ast.NoLocs [([], (mlit "lit"), [((mlit "Intlit"), [ast.Atapp [] (Short (mlit "int"))]), ((mlit "Char"), [ast.Atapp [] (Short (mlit "char"))]), ((mlit "Strlit"), [ast.Atapp [] (Short (mlit "string"))]), ((mlit "Word8"), [ast.Atapp [] (Short (mlit "word8"))]), ((mlit "Word64"), [ast.Atapp [] (Short (mlit "word64"))]), ((mlit "Float64"), [ast.Atapp [] (Short (mlit "word64"))])])], ast.Dtype ast.NoLocs [([(mlit "'m"), (mlit "'n")], (mlit "id"), [((mlit "Short"), [ast.Atvar (mlit "'n")]), ((mlit "Long"), [ast.Atvar (mlit "'m"), ast.Atapp [ast.Atvar (mlit "'m"), ast.Atvar (mlit "'n")] (Short (mlit "id"))])])], ast.Dtype ast.NoLocs [([], (mlit "ast_t"), [((mlit "Atvar"), [ast.Atapp [] (Short (mlit "string"))]), ((mlit "Atfun"), [ast.Atapp [] (Short (mlit "ast_t")), ast.Atapp [] (Short (mlit "ast_t"))]), ((mlit "Attup"), [ast.Atapp [ast.Atapp [] (Short (mlit "ast_t"))] (Short (mlit "list"))]), ((mlit "Atapp"), [ast.Atapp [ast.Atapp [] (Short (mlit "ast_t"))] (Short (mlit "list")), ast.Atapp [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "string"))] (Short (mlit "id"))])])], ast.Dtype ast.NoLocs [([], (mlit "pat"), [((mlit "Pany"), []), ((mlit "Pvar"), [ast.Atapp [] (Short (mlit "string"))]), ((mlit "Plit"), [ast.Atapp [] (Short (mlit "lit"))]), ((mlit "Pcon"), [ast.Atapp [ast.Atapp [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "string"))] (Short (mlit "id"))] (Short (mlit "option")), ast.Atapp [ast.Atapp [] (Short (mlit "pat"))] (Short (mlit "list"))]), ((mlit "Pref"), [ast.Atapp [] (Short (mlit "pat"))]), ((mlit "Pas"), [ast.Atapp [] (Short (mlit "pat")), ast.Atapp [] (Short (mlit "string"))]), ((mlit "Ptannot"), [ast.Atapp [] (Short (mlit "pat")), ast.Atapp [] (Short (mlit "ast_t"))])])], ast.Dtype ast.NoLocs [([], (mlit "lop"), [((mlit "Andalso"), []), ((mlit "Orelse"), [])])], ast.Dtype ast.NoLocs [([], (mlit "shift"), [((mlit "Lsl"), []), ((mlit "Lsr"), []), ((mlit "Asr"), []), ((mlit "Ror"), [])])], ast.Dtype ast.NoLocs [([], (mlit "word_size"), [((mlit "W8"), []), ((mlit "W64"), [])])], ast.Dtype ast.NoLocs [([], (mlit "prim_type"), [((mlit "Boolt"), []), ((mlit "Intt"), []), ((mlit "Chart"), []), ((mlit "Strt"), []), ((mlit "Wordt"), [ast.Atapp [] (Short (mlit "word_size"))]), ((mlit "Float64t"), [])])], ast.Dtype ast.NoLocs [([], (mlit "div_round"), [((mlit "Towardszero"), []), ((mlit "Rounddown"), [])])], ast.Dtype ast.NoLocs [([], (mlit "arith"), [((mlit "Add"), []), ((mlit "Sub"), []), ((mlit "Mul"), []), ((mlit "Div_1"), [ast.Atapp [] (Short (mlit "div_round"))]), ((mlit "Mod"), [ast.Atapp [] (Short (mlit "div_round"))]), ((mlit "Neg"), []), ((mlit "And"), []), ((mlit "Xor"), []), ((mlit "Or"), []), ((mlit "Not"), []), ((mlit "Absolute"), []), ((mlit "Sqrt"), []), ((mlit "Fma"), []), ((mlit "Shift"), [ast.Atapp [] (Short (mlit "shift"))])])], ast.Dtype ast.NoLocs [([], (mlit "opb"), [((mlit "Lt"), []), ((mlit "Gt"), []), ((mlit "Leq"), []), ((mlit "Geq"), [])])], ast.Dtype ast.NoLocs [([], (mlit "test"), [((mlit "Equal_1"), []), ((mlit "Compare"), [ast.Atapp [] (Short (mlit "opb"))]), ((mlit "Altcompare"), [ast.Atapp [] (Short (mlit "opb"))])])], ast.Dtype ast.NoLocs [([], (mlit "thunk_mode"), [((mlit "Evaluated"), []), ((mlit "Notevaluated"), [])])], ast.Dtype ast.NoLocs [([], (mlit "thunk_op"), [((mlit "Allocthunk"), [ast.Atapp [] (Short (mlit "thunk_mode"))]), ((mlit "Updatethunk"), [ast.Atapp [] (Short (mlit "thunk_mode"))]), ((mlit "Forcethunk"), [])])], ast.Dtype ast.NoLocs [([], (mlit "op"), [((mlit "Arith"), [ast.Atapp [] (Short (mlit "arith")), ast.Atapp [] (Short (mlit "prim_type"))]), ((mlit "Unsafeindexarith"), [ast.Atapp [] (Short (mlit "arith"))]), ((mlit "Unsafeindextest"), [ast.Atapp [] (Short (mlit "test"))]), ((mlit "Fromto"), [ast.Atapp [] (Short (mlit "prim_type")), ast.Atapp [] (Short (mlit "prim_type"))]), ((mlit "Equality"), []), ((mlit "Polycompare"), []), ((mlit "Ptreq"), []), ((mlit "Test"), [ast.Atapp [] (Short (mlit "test")), ast.Atapp [] (Short (mlit "prim_type"))]), ((mlit "Opapp"), []), ((mlit "Opassign"), []), ((mlit "Opref"), []), ((mlit "Opderef"), []), ((mlit "Aw8alloc"), []), ((mlit "Aw8sub"), []), ((mlit "Aw8length"), []), ((mlit "Aw8scaneq"), []), ((mlit "Aw8scanneq"), []), ((mlit "Aw8update"), []), ((mlit "Aw8subbit"), []), ((mlit "Aw8updatebit"), []), ((mlit "Copystrstr"), []), ((mlit "Copystraw8"), []), ((mlit "Copyaw8str"), []), ((mlit "Copyaw8aw8"), []), ((mlit "Copyvecvec"), []), ((mlit "Copyvecarr"), []), ((mlit "Copyarrvec"), []), ((mlit "Copyarrarr"), []), ((mlit "Xoraw8str_unsafe"), []), ((mlit "Implode"), []), ((mlit "Explode"), []), ((mlit "Strsub"), []), ((mlit "Strlen"), []), ((mlit "Strscaneq"), []), ((mlit "Strscanneq"), []), ((mlit "Strcat"), []), ((mlit "Vfromlist"), []), ((mlit "Vsub"), []), ((mlit "Vlength"), []), ((mlit "Aalloc"), []), ((mlit "Aallocempty"), []), ((mlit "Aallocfixed"), []), ((mlit "Asub"), []), ((mlit "Alength"), []), ((mlit "Aupdate"), []), ((mlit "Strsub_unsafe"), []), ((mlit "Vsub_unsafe"), []), ((mlit "Asub_unsafe"), []), ((mlit "Aupdate_unsafe"), []), ((mlit "Aw8sub_unsafe"), []), ((mlit "Aw8update_unsafe"), []), ((mlit "Aw8subbit_unsafe"), []), ((mlit "Aw8updatebit_unsafe"), []), ((mlit "Thunkop"), [ast.Atapp [] (Short (mlit "thunk_op"))]), ((mlit "Listappend"), []), ((mlit "Configgc"), []), ((mlit "Ffi"), [ast.Atapp [] (Short (mlit "string"))]), ((mlit "Eval"), []), ((mlit "Env_id"), [])])], ast.Dtype ast.NoLocs [([], (mlit "locs"), [((mlit "Nolocs"), []), ((mlit "Locs"), [ast.Attup [ast.Atapp [] (Short (mlit "int")), ast.Atapp [] (Short (mlit "int"))], ast.Attup [ast.Atapp [] (Short (mlit "int")), ast.Atapp [] (Short (mlit "int"))]])])], ast.Dtype ast.NoLocs [([], (mlit "shape_assert"), [((mlit "Anya"), []), ((mlit "Prima"), [ast.Atapp [] (Short (mlit "prim_type"))]), ((mlit "Consa"), [ast.Atapp [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "string"))] (Short (mlit "id"))]), ((mlit "Tuplea"), [ast.Atapp [ast.Atapp [] (Short (mlit "shape_assert"))] (Short (mlit "list"))]), ((mlit "Lista"), [ast.Atapp [] (Short (mlit "shape_assert"))])])], ast.Dtype ast.NoLocs [([], (mlit "exp"), [((mlit "Raise"), [ast.Atapp [] (Short (mlit "exp"))]), ((mlit "Handle"), [ast.Atapp [] (Short (mlit "exp")), ast.Atapp [ast.Attup [ast.Atapp [] (Short (mlit "pat")), ast.Atapp [] (Short (mlit "exp"))]] (Short (mlit "list"))]), ((mlit "Lit"), [ast.Atapp [] (Short (mlit "lit"))]), ((mlit "Con"), [ast.Atapp [ast.Atapp [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "string"))] (Short (mlit "id"))] (Short (mlit "option")), ast.Atapp [ast.Atapp [] (Short (mlit "exp"))] (Short (mlit "list"))]), ((mlit "Ident"), [ast.Atapp [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "string"))] (Short (mlit "id"))]), ((mlit "Fun"), [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "App"), [ast.Atapp [] (Short (mlit "op")), ast.Atapp [ast.Atapp [] (Short (mlit "exp"))] (Short (mlit "list"))]), ((mlit "Log"), [ast.Atapp [] (Short (mlit "lop")), ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "If"), [ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "Mat"), [ast.Atapp [] (Short (mlit "exp")), ast.Atapp [ast.Attup [ast.Atapp [] (Short (mlit "pat")), ast.Atapp [] (Short (mlit "exp"))]] (Short (mlit "list"))]), ((mlit "Let"), [ast.Atapp [ast.Atapp [] (Short (mlit "string"))] (Short (mlit "option")), ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "Letrec"), [ast.Atapp [ast.Attup [ast.Atapp [] (Short (mlit "string")), ast.Attup [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "exp"))]]] (Short (mlit "list")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "Tannot"), [ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "ast_t"))]), ((mlit "Lannot"), [ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "locs"))]), ((mlit "Open"), [ast.Atapp [ast.Atapp [] (Short (mlit "string"))] (Short (mlit "list")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "Assert"), [ast.Atapp [] (Short (mlit "exp")), ast.Atapp [] (Short (mlit "shape_assert"))])])], ast.Dtype ast.NoLocs [([], (mlit "dec"), [((mlit "Dlet"), [ast.Atapp [] (Short (mlit "locs")), ast.Atapp [] (Short (mlit "pat")), ast.Atapp [] (Short (mlit "exp"))]), ((mlit "Dletrec"), [ast.Atapp [] (Short (mlit "locs")), ast.Atapp [ast.Attup [ast.Atapp [] (Short (mlit "string")), ast.Attup [ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "exp"))]]] (Short (mlit "list"))]), ((mlit "Dtype"), [ast.Atapp [] (Short (mlit "locs")), ast.Atapp [ast.Attup [ast.Atapp [ast.Atapp [] (Short (mlit "string"))] (Short (mlit "list")), ast.Attup [ast.Atapp [] (Short (mlit "string")), ast.Atapp [ast.Attup [ast.Atapp [] (Short (mlit "string")), ast.Atapp [ast.Atapp [] (Short (mlit "ast_t"))] (Short (mlit "list"))]] (Short (mlit "list"))]]] (Short (mlit "list"))]), ((mlit "Dtabbrev"), [ast.Atapp [] (Short (mlit "locs")), ast.Atapp [ast.Atapp [] (Short (mlit "string"))] (Short (mlit "list")), ast.Atapp [] (Short (mlit "string")), ast.Atapp [] (Short (mlit "ast_t"))]), ((mlit "Dexn"), [ast.Atapp [] (Short (mlit "locs")), ast.Atapp [] (Short (mlit "string")), ast.Atapp [ast.Atapp [] (Short (mlit "ast_t"))] (Short (mlit "list"))]), ((mlit "Dmod"), [ast.Atapp [] (Short (mlit "string")), ast.Atapp [ast.Atapp [] (Short (mlit "dec"))] (Short (mlit "list"))]), ((mlit "Dlocal"), [ast.Atapp [ast.Atapp [] (Short (mlit "dec"))] (Short (mlit "list")), ast.Atapp [ast.Atapp [] (Short (mlit "dec"))] (Short (mlit "list"))]), ((mlit "Denv"), [ast.Atapp [] (Short (mlit "string"))]), ((mlit "Dopen"), [ast.Atapp [] (Short (mlit "locs")), ast.Atapp [ast.Atapp [] (Short (mlit "string"))] (Short (mlit "list"))])])]]

/- HOL4: Definition ast_prefix_prog_def: ast_prefix_prog = ^ast_prefix
   The program is converted from the exported HOL4 term by a script and compared with it token by token (CakeML/Basis/Programs.lean). -/
def ast_prefix_prog : List ast.dec := Aux.Programs.ast_prefix_prog

/- HOL4: Definition ast_pp_decs_def: ast_pp_decs = ^(listSyntax.mk_list (ast_pp_decs, ``:ast$dec``))
   The declarations are converted from the exported HOL4 term by a script and compared with it token by token (CakeML/Basis/Programs.lean). -/
def ast_pp_decs : List ast.dec := Aux.Programs.ast_pp_decs

/- HOL4: Definition ast_prog_def: ast_prog = ^ast_prog_tm
   Saved theorem: ast_prog = ast_prefix_prog ++ [Dmod «Ast» (ast_type_decs ++ ast_pp_decs)] -/
def ast_prog : List ast.dec := ast_prefix_prog ++ [ast.Dmod (mlit "Ast") (ast_type_decs ++ ast_pp_decs)]

/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) ast_prefix_prog SocketIOProg_env_43
    (SocketIOProg_st_6 (ffi,po)) -/
theorem Decls_ast_prefix (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } ast_prefix_prog SocketIOProg_env_43
      (SocketIOProg_st_6 (ffi, po)) := by
  exact Aux.M7PartB.prefix94 ffi po

/- HOL4: ast_prog = ast_prefix_prog ++ [Dmod «Ast» (ast_type_decs ++ ast_pp_decs)] -/
theorem ast_prog_partition :
    ast_prog = ast_prefix_prog ++ [ast.Dmod (mlit "Ast") (ast_type_decs ++ ast_pp_decs)] := by
  rfl

end AstProg

namespace Aux.M7PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog Aux.Programs
open AstProg SocketIOProg
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
variable {φ : Type}

theorem typeSteps (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls (merge_env SocketIOProg_env_43 init_env) (SocketIOProg_st_6 (ffi,po))
      AstProg.ast_type_decs AstProg_env_17 (AstProg_st_17 (ffi,po)) := by
    have g1 := startDecls (merge_env SocketIOProg_env_43 init_env) (SocketIOProg_st_6 (ffi,po))
    have g1 := stepDecl dec_858 AstProg.AstProg_env g1 checked858 rfl rfl
    have g1 := stepDecl dec_859 AstProg.AstProg_env_0 g1 checked859 rfl rfl
    have g1 := stepDecl dec_860 AstProg.AstProg_env_1 g1 checked860 rfl rfl
    have g1 := stepDecl dec_861 AstProg.AstProg_env_2 g1 checked861 rfl rfl
    have g1 := stepDecl dec_862 AstProg.AstProg_env_3 g1 checked862 rfl rfl
    have g1 := stepDecl dec_863 AstProg.AstProg_env_4 g1 checked863 rfl rfl
    have g1 := stepDecl dec_864 AstProg.AstProg_env_5 g1 checked864 rfl rfl
    have g1 := stepDecl dec_865 AstProg.AstProg_env_6 g1 checked865 rfl rfl
    have g1 := stepDecl dec_866 AstProg.AstProg_env_7 g1 checked866 rfl rfl
    have g1 := stepDecl dec_867 AstProg.AstProg_env_8 g1 checked867 rfl rfl
    have g1 := stepDecl dec_868 AstProg.AstProg_env_9 g1 checked868 rfl rfl
    have g1 := stepDecl dec_869 AstProg.AstProg_env_10 g1 checked869 rfl rfl
    have g1 := stepDecl dec_870 AstProg.AstProg_env_11 g1 checked870 rfl rfl
    have g1 := stepDecl dec_871 AstProg.AstProg_env_12 g1 checked871 rfl rfl
    have g1 := stepDecl dec_872 AstProg.AstProg_env_13 g1 checked872 rfl rfl
    have g1 := stepDecl dec_873 AstProg.AstProg_env_14 g1 checked873 rfl rfl
    have g1 := stepDecl dec_874 AstProg.AstProg_env_15 g1 checked874 rfl rfl
    have g1 := stepDecl dec_875 AstProg.AstProg_env_16 g1 checked875 rfl rfl
    have g1 := stepDecl dec_876 AstProg.AstProg_env_17 g1 checked876 rfl rfl
    exact g1

theorem printerSteps (ffi : ffi_state φ) (po : Nat → Nat → Prop) (ds : List dec)
    (g1 : Decls (merge_env SocketIOProg_env_43 init_env) (SocketIOProg_st_6 (ffi,po))
        ds AstProg_env_17 (AstProg_st_17 (ffi,po))) :
    Decls (merge_env SocketIOProg_env_43 init_env) (SocketIOProg_st_6 (ffi,po))
        (ds ++ AstProg.ast_pp_decs) AstProg_env_36 (AstProg_st_17 (ffi,po)) := by
    have g1 := stepDecl dec_839 AstProg.AstProg_env_18 g1 rfl rfl rfl
    have g1 := stepDecl dec_840 AstProg.AstProg_env_19 g1 rfl rfl rfl
    have g1 := stepDecl dec_841 AstProg.AstProg_env_20 g1 rfl rfl rfl
    have g1 := stepDecl dec_842 AstProg.AstProg_env_21 g1 rfl rfl rfl
    have g1 := stepDecl dec_843 AstProg.AstProg_env_22 g1 rfl rfl rfl
    have g1 := stepDecl dec_844 AstProg.AstProg_env_23 g1 rfl rfl rfl
    have g1 := stepDecl dec_845 AstProg.AstProg_env_24 g1 rfl rfl rfl
    have g1 := stepDecl dec_846 AstProg.AstProg_env_25 g1 rfl rfl rfl
    have g1 := stepDecl dec_847 AstProg.AstProg_env_26 g1 rfl rfl rfl
    have g1 := stepDecl dec_848 AstProg.AstProg_env_27 g1 rfl rfl rfl
    have g1 := stepDecl dec_849 AstProg.AstProg_env_28 g1 rfl rfl rfl
    have g1 := stepDecl dec_850 AstProg.AstProg_env_29 g1 rfl rfl rfl
    have g1 := stepDecl dec_851 AstProg.AstProg_env_30 g1 rfl rfl rfl
    have g1 := stepDecl dec_852 AstProg.AstProg_env_31 g1 rfl rfl rfl
    have g1 := stepDecl dec_853 AstProg.AstProg_env_32 g1 rfl rfl rfl
    have g1 := stepDecl dec_854 AstProg.AstProg_env_33 g1 rfl rfl rfl
    have g1 := stepDecl dec_855 AstProg.AstProg_env_34 g1 rfl rfl rfl
    have g1 := stepDecl dec_856 AstProg.AstProg_env_35 g1 rfl rfl rfl
    have g1 := stepDecl dec_857 AstProg.AstProg_env_36 g1 rfl rfl rfl
    simpa only [List.append_assoc, List.cons_append, List.nil_append, AstProg.ast_pp_decs, Aux.Programs.ast_pp_decs] using g1

end Aux.M7PartB

namespace AstProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog SocketIOProg
variable {φ : Type}

/- HOL4: Decls init_env (init_state ffi with ptr_eq_oracle := po) ast_prog AstProg_env_37 (AstProg_st_17 (ffi,po)) -/
theorem Decls_ast_prog (ffi : ffi_state φ) (po : Nat → Nat → Prop) :
    Decls init_env { init_state ffi with ptr_eq_oracle := po } ast_prog AstProg_env_37
      (AstProg_st_17 (ffi, po)) := by
  exact Aux.M7PartB.finishModule AstProg_env_37 (mlit "Ast") (Decls_ast_prefix ffi po)
    (Aux.M7PartB.printerSteps ffi po _ (Aux.M7PartB.typeSteps ffi po)) rfl

end AstProg

