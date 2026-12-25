import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.SemanticsSizes

namespace backend_common
open HOL

/- HOL4: backend_common$annotation_size x = 0 -/
def annotation_size (_ : annotation) : Nat := 0

/- HOL4: backend_common$metadata_size (Metadata a0 a1) =
    1 + (mlstring_size a0 + list_size annotation_size a1) -/
def metadata_size : metadata → Nat
  | .Metadata a0 a1 => 1 + (mlstring.mlstring_size a0 + HOL.list_size annotation_size a1)

end backend_common
