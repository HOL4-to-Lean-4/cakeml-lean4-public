import CakeML.Candle.Standard.Monadic.HolKernel
import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace runtime_check
open HOL mlstring ml_translator holKernel



/- HOL4: x = y ⇒ ∀z. x = pure_seq z y -/
theorem pure_seq_intro {α β : Type} [Nonempty α] [Nonempty β] (x y : α) :
    x = y → ∀ z : β, x = pure_seq z y := by
  exact fun h _ => h

end runtime_check
