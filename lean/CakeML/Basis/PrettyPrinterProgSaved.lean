import CakeML.Basis.PrettyPrinterProg
import CakeML.Aux.MCUPartB.PrettyCerts

open Classical
noncomputable section

namespace PrettyPrinterProg

open HOL semanticPrimitives
open ml_translator hiding Eq And
open std_prelude mlprettyprinter

/- HOL4: ⊢ (STRING_TYPE --> PP_DATA_TYPE) rename_pp_string rename_pp_string_v -/
theorem rename_pp_string_v_thm :
    Arrow STRING_TYPE PP_DATA_TYPE rename_pp_string rename_pp_string_v := by
  exact _root_.Aux.MCUPartB.renE _root_.Aux.MCUPartB.c_pp_string fun _ => rfl

/- HOL4: ⊢ ((a --> PP_DATA_TYPE) --> LIST_TYPE a --> PP_DATA_TYPE) rename_pp_list rename_pp_list_v -/
theorem rename_pp_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a PP_DATA_TYPE) (Arrow (LIST_TYPE a) PP_DATA_TYPE) rename_pp_list rename_pp_list_v := by
  exact _root_.Aux.MCUPartB.renE (_root_.Aux.MCUPartB.c_pp_list a) fun _ => rfl

/- HOL4: ⊢ (CHAR --> PP_DATA_TYPE) rename_pp_char rename_pp_char_v -/
theorem rename_pp_char_v_thm :
    Arrow CHAR PP_DATA_TYPE rename_pp_char rename_pp_char_v := by
  exact _root_.Aux.MCUPartB.renE _root_.Aux.MCUPartB.c_pp_char fun _ => rfl

/- HOL4: ⊢ (BOOL --> PP_DATA_TYPE) rename_pp_bool rename_pp_bool_v -/
theorem rename_pp_bool_v_thm :
    Arrow BOOL PP_DATA_TYPE rename_pp_bool rename_pp_bool_v := by
  exact _root_.Aux.MCUPartB.renE _root_.Aux.MCUPartB.c_pp_bool fun _ => rfl

/- HOL4: ⊢ ((a --> PP_DATA_TYPE) --> APP_LIST_TYPE a --> PP_DATA_TYPE) rename_pp_app_list rename_pp_app_list_v -/
theorem rename_pp_app_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a PP_DATA_TYPE) (Arrow (APP_LIST_TYPE a) PP_DATA_TYPE) rename_pp_app_list rename_pp_app_list_v := by
  exact _root_.Aux.MCUPartB.renE (_root_.Aux.MCUPartB.c_pp_app_list a) fun _ => rfl

/- HOL4: ⊢ (a --> PP_DATA_TYPE) pp_word8array pp_word8array_v -/
theorem pp_word8array_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a PP_DATA_TYPE pp_word8array pp_word8array_v := by
  exact _root_.Aux.M7PartE.clA fun _ _ _ => _root_.Aux.MCUPartB.tokenE rfl

/- HOL4: ⊢ (WORD8 --> PP_DATA_TYPE) pp_word8 pp_word8_v -/
theorem pp_word8_v_thm :
    Arrow (WORD (α := Fin 8)) PP_DATA_TYPE pp_word8 pp_word8_v := by
  exact _root_.Aux.MCUPartB.c_pp_word8

/- HOL4: ⊢ (WORD --> PP_DATA_TYPE) pp_word64 pp_word64_v -/
theorem pp_word64_v_thm :
    Arrow (WORD (α := Fin 64)) PP_DATA_TYPE pp_word64 pp_word64_v := by
  exact _root_.Aux.MCUPartB.c_pp_word64

/- HOL4: ⊢ ((a --> PP_DATA_TYPE) --> VECTOR_TYPE a --> PP_DATA_TYPE) pp_vector pp_vector_v -/
theorem pp_vector_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a PP_DATA_TYPE) (Arrow (VECTOR_TYPE a) PP_DATA_TYPE) pp_vector pp_vector_v := by
  exact _root_.Aux.MCUPartB.c_pp_vector a

/- HOL4: ⊢ (STRING_TYPE --> STRING_TYPE --> PP_DATA_TYPE) pp_val_hidden_type pp_val_hidden_type_v -/
theorem pp_val_hidden_type_v_thm :
    Arrow STRING_TYPE (Arrow STRING_TYPE PP_DATA_TYPE) pp_val_hidden_type pp_val_hidden_type_v := by
  exact _root_.Aux.MCUPartB.c_val_hidden_type

/- HOL4: ⊢ (STRING_TYPE --> (a --> PP_DATA_TYPE) --> a --> STRING_TYPE --> PP_DATA_TYPE) pp_val_eq pp_val_eq_v_0 -/
theorem pp_val_eq_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow STRING_TYPE (Arrow (Arrow a PP_DATA_TYPE) (Arrow a (Arrow STRING_TYPE PP_DATA_TYPE)))
      pp_val_eq pp_val_eq_v_0 := by
  exact _root_.Aux.MCUPartB.c_val_eq a

/- HOL4: ⊢ (STRING_TYPE --> PP_DATA_TYPE) pp_unprintable pp_unprintable_v -/
theorem pp_unprintable_v_thm :
    Arrow STRING_TYPE PP_DATA_TYPE pp_unprintable pp_unprintable_v := by
  exact _root_.Aux.MCUPartB.c_unprintable

/- HOL4: ⊢ (a --> PP_DATA_TYPE) pp_unit pp_unit_v -/
theorem pp_unit_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a PP_DATA_TYPE pp_unit pp_unit_v := by
  exact _root_.Aux.M7PartE.clA fun _ _ _ => _root_.Aux.MCUPartB.tokenE rfl

/- HOL4: ⊢ (STRING_TYPE --> PP_DATA_TYPE) pp_token pp_token_v -/
theorem pp_token_v_thm :
    Arrow STRING_TYPE PP_DATA_TYPE pp_token pp_token_v := by
  exact _root_.Aux.MCUPartB.c_token

/- HOL4: ⊢ (STRING_TYPE --> PP_DATA_TYPE) pp_string pp_string_v -/
theorem pp_string_v_thm :
    Arrow STRING_TYPE PP_DATA_TYPE pp_string pp_string_v := by
  exact _root_.Aux.MCUPartB.c_pp_string

/- HOL4: ⊢ (LIST_TYPE PP_DATA_TYPE --> PP_DATA_TYPE) pp_spaced_block pp_spaced_block_v -/
theorem pp_spaced_block_v_thm :
    Arrow (LIST_TYPE PP_DATA_TYPE) PP_DATA_TYPE pp_spaced_block pp_spaced_block_v := by
  exact _root_.Aux.MCUPartB.c_spaced_block

/- HOL4: ⊢ (a --> b --> PP_DATA_TYPE) pp_ref pp_ref_v -/
theorem pp_ref_v_thm
    {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b PP_DATA_TYPE) pp_ref pp_ref_v := by
  exact _root_.Aux.M7PartE.clA fun _ _ _ => _root_.Aux.M7PartE.funA fun _ _ _ =>
    _root_.Aux.MCUPartB.tokenE rfl

/- HOL4: ⊢ (PP_DATA_TYPE --> PP_DATA_TYPE) pp_pp_data pp_pp_data_v -/
theorem pp_pp_data_v_thm :
    Arrow PP_DATA_TYPE PP_DATA_TYPE pp_pp_data pp_pp_data_v := by
  exact _root_.Aux.MCUPartB.c_pp_pp_data

/- HOL4: ⊢ (LIST_TYPE PP_DATA_TYPE --> PP_DATA_TYPE) pp_paren_tuple pp_paren_tuple_v -/
theorem pp_paren_tuple_v_thm :
    Arrow (LIST_TYPE PP_DATA_TYPE) PP_DATA_TYPE pp_paren_tuple pp_paren_tuple_v := by
  exact _root_.Aux.MCUPartB.c_paren_tuple

/- HOL4: ⊢ (PP_DATA_TYPE --> APP_LIST_TYPE STRING_TYPE) pp_paren_contents pp_paren_contents_v -/
theorem pp_paren_contents_v_thm :
    Arrow PP_DATA_TYPE (APP_LIST_TYPE STRING_TYPE) pp_paren_contents pp_paren_contents_v := by
  exact _root_.Aux.MCUPartB.c_paren_contents

/- HOL4: ⊢ (PP_DATA_TYPE --> PP_DATA_TYPE) pp_no_parens pp_no_parens_v -/
theorem pp_no_parens_v_thm :
    Arrow PP_DATA_TYPE PP_DATA_TYPE pp_no_parens pp_no_parens_v := by
  exact _root_.Aux.MCUPartB.c_no_parens

/- HOL4: ⊢ ((a --> PP_DATA_TYPE) --> LIST_TYPE a --> PP_DATA_TYPE) pp_list pp_list_v -/
theorem pp_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a PP_DATA_TYPE) (Arrow (LIST_TYPE a) PP_DATA_TYPE) pp_list pp_list_v := by
  exact _root_.Aux.MCUPartB.c_pp_list a

/- HOL4: ⊢ (INT --> PP_DATA_TYPE) pp_int pp_int_v -/
theorem pp_int_v_thm :
    Arrow INT PP_DATA_TYPE pp_int pp_int_v := by
  exact _root_.Aux.MCUPartB.c_pp_int

/- HOL4: ⊢ PP_DATA_TYPE pp_fun pp_fun_v -/
theorem pp_fun_v_thm :
    PP_DATA_TYPE pp_fun pp_fun_v := by
  exact ⟨_, _, rfl, rfl, _, rfl, _, _, rfl, rfl, rfl⟩

/- HOL4: ⊢ (STRING_TYPE --> PP_DATA_TYPE) pp_failure_message pp_failure_message_v -/
theorem pp_failure_message_v_thm :
    Arrow STRING_TYPE PP_DATA_TYPE pp_failure_message pp_failure_message_v := by
  exact _root_.Aux.MCUPartB.c_failure_message

/- HOL4: ⊢ (a --> PP_DATA_TYPE) pp_exn pp_exn_v -/
theorem pp_exn_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a PP_DATA_TYPE pp_exn pp_exn_v := by
  exact _root_.Aux.M7PartE.clA fun _ _ _ => _root_.Aux.MCUPartB.tokenE rfl

/- HOL4: ⊢ (DEFAULT_TYPE_TYPE --> PP_DATA_TYPE) pp_default_type pp_default_type_v -/
theorem pp_default_type_v_thm :
    Arrow DEFAULT_TYPE_TYPE PP_DATA_TYPE pp_default_type pp_default_type_v := by
  exact _root_.Aux.M7PartE.clA fun _ _ _ => _root_.Aux.MCUPartB.tokenE rfl

/- HOL4: ⊢ (PP_DATA_TYPE --> APP_LIST_TYPE STRING_TYPE) pp_contents pp_contents_v -/
theorem pp_contents_v_thm :
    Arrow PP_DATA_TYPE (APP_LIST_TYPE STRING_TYPE) pp_contents pp_contents_v := by
  exact _root_.Aux.MCUPartB.c_contents

/- HOL4: ⊢ (CHAR --> PP_DATA_TYPE) pp_char pp_char_v -/
theorem pp_char_v_thm :
    Arrow CHAR PP_DATA_TYPE pp_char pp_char_v := by
  exact _root_.Aux.MCUPartB.c_pp_char

/- HOL4: ⊢ (BOOL --> PP_DATA_TYPE) pp_bool pp_bool_v -/
theorem pp_bool_v_thm :
    Arrow BOOL PP_DATA_TYPE pp_bool pp_bool_v := by
  exact _root_.Aux.MCUPartB.c_pp_bool

/- HOL4: ⊢ (a --> b --> PP_DATA_TYPE) pp_array pp_array_v -/
theorem pp_array_v_thm
    {α β : Type} [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop) :
    Arrow a (Arrow b PP_DATA_TYPE) pp_array pp_array_v := by
  exact _root_.Aux.M7PartE.clA fun _ _ _ => _root_.Aux.M7PartE.funA fun _ _ _ =>
    _root_.Aux.MCUPartB.tokenE rfl

/- HOL4: ⊢ ((a --> PP_DATA_TYPE) --> APP_LIST_TYPE a --> PP_DATA_TYPE) pp_app_list pp_app_list_v -/
theorem pp_app_list_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow (Arrow a PP_DATA_TYPE) (Arrow (APP_LIST_TYPE a) PP_DATA_TYPE) pp_app_list pp_app_list_v := by
  exact _root_.Aux.MCUPartB.c_pp_app_list a

/- HOL4: ⊢ (STRING_TYPE --> LIST_TYPE PP_DATA_TYPE --> PP_DATA_TYPE) pp_app_block pp_app_block_v -/
theorem pp_app_block_v_thm :
    Arrow STRING_TYPE (Arrow (LIST_TYPE PP_DATA_TYPE) PP_DATA_TYPE) pp_app_block pp_app_block_v := by
  exact _root_.Aux.MCUPartB.c_app_block

/- HOL4: ⊢ PRECONDITION (v4 ≤ strlen v5) ⇒
(Eq NUM v4 --> Eq STRING_TYPE v5 --> APP_LIST_TYPE STRING_TYPE) escape_str_app_list escape_str_app_list_v -/
theorem escape_str_app_list_v_thm (v4 : Nat) (v5 : mlstring.mlstring) :
    PRECONDITION (v4 ≤ mlstring.strlen v5) →
    Arrow (ml_translator.Eq NUM v4) (Arrow (ml_translator.Eq STRING_TYPE v5) (APP_LIST_TYPE STRING_TYPE))
      escape_str_app_list escape_str_app_list_v := by
  exact fun h => _root_.Aux.MCUPartB.eqArr2 (_root_.Aux.MCUPartB.ap_escape_str v5 v4 h)

/- HOL4: ⊢ (a --> APP_LIST_TYPE a --> a --> APP_LIST_TYPE a) app_list_wrap app_list_wrap_v -/
theorem app_list_wrap_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow (APP_LIST_TYPE a) (Arrow a (APP_LIST_TYPE a))) app_list_wrap app_list_wrap_v := by
  exact _root_.Aux.MCUPartB.c_list_wrap a

/- HOL4: ⊢ (a --> LIST_TYPE (APP_LIST_TYPE a) --> APP_LIST_TYPE a) app_intersperse app_intersperse_v -/
theorem app_intersperse_v_thm {α : Type} [Nonempty α] (a : α → v → Prop) :
    Arrow a (Arrow (LIST_TYPE (APP_LIST_TYPE a)) (APP_LIST_TYPE a)) app_intersperse app_intersperse_v := by
  exact _root_.Aux.MCUPartB.c_intersperse a

end PrettyPrinterProg
