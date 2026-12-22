import CakeML.Translator.MlPmatchDemo

noncomputable section
namespace ml_pmatch_demo

-- ml_translatorLib.abbrev_code names the expression argument of Eval.
-- The exported theory omits these equations. Each field can vary independently.
private structure TemporaryCode where
  temp_variant_code : ast.exp
  temp_trans_code : ast.exp
  temp_is_var_code : ast.exp
  temp_foo_code : ast.exp
  temp_foo1_code : ast.exp
  temp_dest_seq_code : ast.exp
  temp_codomain_code : ast.exp
  temp_balance_black_code : ast.exp
  deriving Nonempty

private def temporaryCode : TemporaryCode := Classical.choice inferInstance

/- HOL4: ml_pmatch_demo$@temp____variant_code____ : exp -/
def temp_variant_code : ast.exp := temporaryCode.temp_variant_code

/- HOL4: ml_pmatch_demo$@temp____trans_code____ : exp -/
def temp_trans_code : ast.exp := temporaryCode.temp_trans_code

/- HOL4: ml_pmatch_demo$@temp____is_var_code____ : exp -/
def temp_is_var_code : ast.exp := temporaryCode.temp_is_var_code

/- HOL4: ml_pmatch_demo$@temp____foo_code____ : exp -/
def temp_foo_code : ast.exp := temporaryCode.temp_foo_code

/- HOL4: ml_pmatch_demo$@temp____foo1_code____ : exp -/
def temp_foo1_code : ast.exp := temporaryCode.temp_foo1_code

/- HOL4: ml_pmatch_demo$@temp____dest_seq_code____ : exp -/
def temp_dest_seq_code : ast.exp := temporaryCode.temp_dest_seq_code

/- HOL4: ml_pmatch_demo$@temp____codomain_code____ : exp -/
def temp_codomain_code : ast.exp := temporaryCode.temp_codomain_code

/- HOL4: ml_pmatch_demo$@temp____balance_black_code____ : exp -/
def temp_balance_black_code : ast.exp := temporaryCode.temp_balance_black_code

end ml_pmatch_demo
