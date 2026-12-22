import CakeML.Translator.MlModuleDemo

noncomputable section
namespace ml_module_demo

-- ml_translatorLib.abbrev_code names the expression argument of Eval.
-- The exported theory omits these equations. Each field can vary independently.
private structure TemporaryCode where
  temp_zero_code : ast.exp
  temp_two_code : ast.exp
  temp_add_code : ast.exp
  deriving Nonempty

private def temporaryCode : TemporaryCode := Classical.choice inferInstance

/- HOL4: ml_module_demo$@temp____zero_code____ : exp -/
def temp_zero_code : ast.exp := temporaryCode.temp_zero_code

/- HOL4: ml_module_demo$@temp____two_code____ : exp -/
def temp_two_code : ast.exp := temporaryCode.temp_two_code

/- HOL4: ml_module_demo$@temp____add_code____ : exp -/
def temp_add_code : ast.exp := temporaryCode.temp_add_code

end ml_module_demo
