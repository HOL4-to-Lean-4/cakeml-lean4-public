import CakeML.Translator.MlTranslatorDemo

noncomputable section
namespace ml_translator_demo

-- ml_translatorLib.abbrev_code names the expression argument of Eval.
-- The exported theory omits these equations. Each field can vary independently.
private structure TemporaryCode where
  temp_partition_code : ast.exp
  deriving Nonempty

private def temporaryCode : TemporaryCode := Classical.choice inferInstance

/- HOL4: ml_translator_demo$@temp____partition_code____ : exp -/
def temp_partition_code : ast.exp := temporaryCode.temp_partition_code

end ml_translator_demo
