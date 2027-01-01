# Conventions of the Lean translation

This file tells how HOL4 names, types and notation are
written in Lean. `NAMES.tsv` is the machine-readable list of every name. The module docstrings and the
`/- HOL4: ... -/` comment above each declaration give the details.

## 1. Modules, namespaces, opens

* One module per HOL4 theory (see `THEORIES.tsv`). Everything of theory `thy` is in `namespace thy`, so
  HOL4 `thy$name` is Lean `thy.name` unless section 5 says otherwise.
* `namespace` is a Lean keyword. The theory `namespace` is the Lean namespace `«namespace»`.
  `namespace.nsLookup` still parses as a qualified name; to open it, write `open «namespace»`.
* Datatype constructors are `export`ed into the theory namespace (`ast.Lit`, `semanticPrimitives.Conv`,
  `«namespace».Bind`, ...). Exceptions are listed in section 6.
* HOL4 library constants and the HOL4 example theories are in `CakeML/Prelude/*.lean`, all imported by
  `CakeML.lean`:

| Module | Lean namespace | HOL4 theories |
|---|---|---|
| `CakeML.Prelude.Core` | `HOL` | bool, combin, marker, num, arithmetic, prim_rec, While, bit, logroot, option, pair, basicSize, sum, relation |
| `CakeML.Prelude.List` | `HOL` | list, rich_list, indexedLists, sorting, mergesort, list part of ternaryComparisons |
| `CakeML.Prelude.PredSet` | `HOL` | pred_set, bag (what CakeML uses) |
| `CakeML.Prelude.FiniteMap` | `HOL` | finite_map, alist |
| `CakeML.Prelude.Toto` | `HOL` | ternaryComparisons (`ordering`), toto, comparison |
| `CakeML.Prelude.String` | `HOL` | string, numposrep, ASCIInumbers |
| `CakeML.Prelude.Int` | `HOL` | integer |
| `CakeML.Prelude.Words` | `HOL` | fcp, words, integer_word, bitstring, alignment, byte |
| `CakeML.Prelude.Sptree` | type `HOL.spt`, functions in `sptree` | sptree |
| `CakeML.Prelude.Llist` | `HOL` (plus `HOL.llist.fromList`, `HOL.llist.toList`) | llist, lprefix_lub |
| `CakeML.Prelude.SetSep` | `set_sep` | set_sep (hoare-triple example) |
| `CakeML.Prelude.Real` | `HOL` | realax, real (only what binary_ieee needs) |
| `CakeML.Prelude.Ieee` | `HOL` | binary_ieee, machine_ieee (64-bit part) |
| `CakeML.Prelude.Location` | `location` | location (context-free example) |
| `CakeML.Prelude.Grammar` | `grammar` | grammar (context-free example) |

* Each theory module starts with `open Classical` and opens `HOL` and the namespaces of its ancestors:

| Module (namespace) | `open` inside the namespace |
|---|---|
| Misc (`misc`) | `HOL` |
| Mllist (`mllist`), Mlstring (`mlstring`) | `HOL` |
| Namespace (`«namespace»`) | `HOL` |
| Tokens (`tokens`) | `HOL mlstring` |
| Ast (`ast`) | `HOL mlstring «namespace»` |
| Ffi (`ffi`) | `HOL mlstring` |
| FpSem (`fpSem`) | `HOL ast` |
| LexerFun (`lexer_fun`) | `HOL location tokens mlstring` |
| TokenUtils (`tokenUtils`) | `HOL tokens mlstring` |
| NamespaceProps (`namespaceProps`) | `HOL «namespace»` |
| Gram (`gram`) | `HOL tokens mlstring location` |
| SemanticPrimitives (`semanticPrimitives`) | `HOL misc ast «namespace» ffi fpSem mlstring` |
| Evaluate (`evaluate`) | `HOL misc ast «namespace» ffi fpSem mlstring semanticPrimitives` |
| TypeSystem (`typeSystem`) | `HOL ast «namespace» semanticPrimitives mlstring` |
| PrimTypes (`primTypes`) | `HOL ast «namespace» ffi mlstring semanticPrimitives evaluate typeSystem` |
| TypeSoundInvariants (`typeSoundInvariants`) | `HOL ast «namespace» semanticPrimitives typeSystem namespaceProps mlstring` |
| CmlPtreeConversion (`cmlPtreeConversion`) | `HOL tokens mlstring gram tokenUtils ast «namespace»` |
| Semantics (`semantics`) | `HOL tokens mlstring ast ffi gram grammar cmlPtreeConversion evaluate typeSystem primTypes`, then `open semanticPrimitives hiding state` |
| SemanticPrimitivesProps (`semanticPrimitivesProps`) | `HOL mlstring ast «namespace» ffi semanticPrimitives namespaceProps` |
| TypeSysProps (`typeSysProps`) | `HOL mlstring ast «namespace» semanticPrimitives typeSystem typeSoundInvariants` |
| Weakening (`weakening`) | `HOL mlstring ast «namespace» typeSystem typeSysProps` |
| PrimSemEnv (`primSemEnv`) | no definitions (the theory has none) |
| EvaluateProps (`evaluateProps`) | `HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps` |
| TypeSound (`typeSound`) | `HOL` |

  Modules can open more namespaces as needed. Inside `namespace thy`, a name declared in `thy` always wins
  over an opened name with the same last component. Where two opened namespaces declare the same short
  name (section 7), qualify it.
* `namespace Aux` holds only helper lemmas and fuelled helpers used to define something (termination
  measures, `Aux.Lnext_fuel`, `Aux.spts_to_alist_fuel`, `Aux.mkReal`, `Aux.IsCut`). They are not HOL4 constants
  and statements must not use them.
* The tactic macros `hol_decr` (Prelude/List), `eval_decr` (Evaluate) and `next_sym_leaf` (LexerFun) are
  only used in `decreasing_by` blocks.

## 2. Type mapping (the same everywhere)

| HOL4 | Lean |
|---|---|
| `bool` | `Prop` (also in datatype fields and record fields, e.g. the first argument of `Loc`) |
| `T`, `F`, `~`, `/\`, `\/`, `==>`, `<=>`, `!`, `?`, `?!` | `True`, `False`, `¬`, `∧`, `∨`, `→`, `↔` (or `=` on `Prop`), `∀`, `∃`, `∃!` |
| `num` | `Nat` (`SUC n` = `n + 1`, `0`; `-` is truncated subtraction in both; `DIV`/`MOD` are `/`/`%`, and `n DIV 0 = 0`, `n MOD 0 = n` hold in both systems) |
| `int` | `Int`; `&n` is the coercion `(n : Int)` (or `HOL.int_of_num n`); `+ - * < <=` and unary `-` are Lean's |
| int `/`, `%`, `quot`, `rem` | `HOL.int_div`, `HOL.int_mod` (floor), `HOL.int_quot`, `HOL.int_rem` (truncating); by `0` they are unspecified (opaque, section 9) |
| `'a # 'b`, `(x, y)`, `FST`, `SND` | `α × β`, `(x, y)`, `Prod.fst` / `.1`, `Prod.snd` / `.2` |
| `'a list`, `[]`, `h::t`, `++` | `List α`, `[]`, `h :: t`, `++` |
| `'a option`, `SOME`, `NONE` | `Option α`, `some`, `none` |
| `'a + 'b`, `INL`, `INR` | `Sum α β`, `Sum.inl`, `Sum.inr` |
| `one` / `()` | `Unit` / `()` |
| `'a set` | `HOL.set α := α → Prop`; `x ∈ s` (instance) and `HOL.IN x s` both mean `s x` |
| `'a |-> 'b` (finite map) | `HOL.fmap α β`: a structure `look : α → Option β` plus a proof that the support is finite; equality is extensional, as in HOL4 |
| `char` | `HOL.char`: a structure with one field `val : Fin 256`; `ORD c = c.val.val`; `CHR n` for `n < 256` |
| `string` | `HOL.string := List char` |
| `mlstring` | `mlstring.mlstring`, single constructor `mlstring.implode : string → mlstring` (HOL4 `strlit`, `mlstring.strlit` is an abbrev) |
| `'a word` | `HOL.word α := BitVec (dimindex α)` |
| numeric types `:8`, `:32`, `:64` | `Fin 8`, `Fin 32`, `Fin 64` (`dimindex (Fin n) = n` for `n ≥ 1`); `word8 = word (Fin 8)`, `word64 = word (Fin 64)` |
| `('t,'w) float` | `HOL.float τ ω` (structure `Sign Exponent Significand`) |
| `real` | `HOL.real`, Dedekind cuts of `Rat` (section 10) |
| `'a llist` | `HOL.llist α` (`rep : Nat → Option α` with "once none, always none") |
| `'a spt`, `num_map`, `num_set` | `HOL.spt α`, `HOL.num_map α = spt α`, `HOL.num_set = spt Unit` (misc has its own copies, section 7) |
| `ordering` (`cpn`) | `HOL.ordering` with constructors `LESS EQUAL GREATER` (also `HOL.Less`, `HOL.Equal`, `HOL.Greater`) |
| type variables `'a 'ffi ...` | implicit Lean type variables `{α : Type}`, `{ffi : Type}` / `{φ : Type}` ... |

* `if` on a `Prop` condition uses classical decidability: keep `open Classical` in every file.
* All modules are `noncomputable section`.

## 3. Literals and notation

* Number literals of type `num`/`int` are Lean numerals. Word literals `5w` are `(5 : word α)` (BitVec numerals,
  same as `n2w 5`); `n2w n`, `w2n w`, `w2w w` are `HOL.n2w n`, `HOL.w2n w`, `HOL.w2w w`.
* HOL4 string literal `"abc"` (a `string`): `HOL.lit "abc"`. Character `#"a"`: `HOL.chr 'a'`.
  mlstring literal `strlit "abc"` / `«abc»`: `mlstring.mlit "abc"`. These three helpers (ASCII only) are not HOL4
  constants (no NAMES.tsv rows).
* Word bits: `w ' i` is `HOL.fcp_index w i`; `(i :+ b) w` is `HOL.FCP_UPDATE i b w`; word operators are
  `word_add` (`+`), `word_sub`, `word_mul`, `word_2comp` (unary `-`), `word_1comp` (`~`), `word_and` (`&&`),
  `word_or` (`||`), `word_xor` (`??`), `word_lsl` (`<<`), `word_lsr` (`>>>`), `word_asr` (`>>`), `word_ror` (`#>>`),
  `word_rol` (`#<<`); the arithmetic and logic ones are abbrevs of the BitVec operators, so `a + b` also works.
* Sets: `{}` = `HOL.EMPTY`, `UNIV` / `𝕌(:α)` = `HOL.UNIV`, `x INSERT s` / `{x; y}` = `INSERT x (INSERT y EMPTY)`,
  `s ∪ t` = `UNION s t`, `s ∩ t` = `INTER s t`, `s DIFF t` = `DIFF s t`, `s DELETE x`, `COMPL`, `s ⊆ t` = `SUBSET s t`,
  `{f x | P x}` / `{x | P x}` = `fun y => ∃ x, f x = y ∧ P x` / `fun x => P x` (or `GSPEC`), `set l` = `LIST_TO_SET l`,
  `IMAGE`, `BIGUNION`, `DISJOINT`, `FINITE`, `CARD`, `SUM_IMAGE` (`SIGMA`).
* Finite maps: `FEMPTY`, `f ' x` = `FAPPLY f x`, `f |+ (k, v)` = `FUPDATE f (k, v)`, `f |++ l` = `FUPDATE_LIST f l`,
  `FLOOKUP f x` (= `f.look x`), `FDOM f` (a set; `x ∈ FDOM f`), `FRANGE`, `f ⊑ g` = `SUBMAP f g`, `f ⊌ g` = `FUNION f g`,
  `f \\ k` = `fdomsub f k`, `DRESTRICT`, `FDIFF`, `f o_f g` = `o_f f g`, `FEVERY`, `fmap_rel`, `alist_to_fmap`, `ALOOKUP`.
* `(a =+ b) f` = `HOL.UPDATE a b f`; `f o g` = `f ∘ g`; `I`, `K`, `S`, `C`/`flip`, `W` are `HOL.I` etc.
* `@x. P x` = `HOL.SELECT P`; `ARB` = `HOL.ARB` (`opaque`: HOL4 has no definition for it, so nothing can be proved about its value); `some x. P x` = `HOL.option_some P`;
  `LEAST n. P n` = `HOL.LEAST P`; `THE`, `IS_SOME`, `IS_NONE`, `OPTION_MAP`, `OPTION_BIND`, ... are in `HOL`.
* `f ## g` = `HOL.PAIR_MAP f g`; `UNCURRY`, `CURRY`, `LEX`, `pair_size`.
* `R^*` = `HOL.RTC R`, `R^+` = `HOL.TC R`.
* `semanticPrimitives`: `env1 +++ env2` = `extend_dec_env env1 env2` is a scoped infix (`open semanticPrimitives`).
* `case x of ...` and `PMATCH`/`PMATCH_ROW` are Lean `match`. Theory `_CASE` constants (e.g. `exp_CASE`) are not
  translated: write `match` (section 11).
* Record field access `s.clock` is the Lean projection `s.clock`; `s with clock := c` is `{ s with clock := c }`;
  `s with clock updated_by f` is `{ s with clock := f s.clock }`. The `_fupd` constants are not translated.
  HOL4 record types are Lean `structure`s with the HOL4 field names; the record constructor `recordtype.R` is
  `thy.R.mk`, the field `recordtype.R.seldef.f` is `thy.R.f`. The location record of the example theory is
  special: `l.row` = `location.locnrow l`, `l.col` = `location.locncol l` (see Prelude/Location).

## 4. Overloads

Overloads that HOL4 exports are Lean `abbrev`s (or instances) under the overload name:
`mlstring.strlit` (= `implode`), `mlstring.flip_ord`, `<` / `<=` on `mlstring` (instances for `mlstring_lt` /
`mlstring_le`), `misc.LLOOKUP`, `ast.Var` (= `Ident`), `gram.mkNT`, `gram.NN`, `gram.TK`, `grammar.derives`,
`semanticPrimitivesProps.SFV`, `typeSysProps.tmenv_dom`, `semanticPrimitives.+++`, string overloads
`HOL.STRING`, `HOL.CONCAT`, `HOL.STRCAT`, `HOL.STRLEN`, `HOL.char_cmp`, `HOL.string_cmp`, comparison overloads
`HOL.Less/Equal/Greater`, `HOL.PERMUTES`, word overloads `HOL.UINT_MAXw` etc.
Local overloads (`[local]`) are not HOL4 constants and are written out: in cmlPtreeConversion `lift` =
`OPTION_MAP`, `f ' x` = `OPTION_BIND x f`; in mlstring `size_limit` = `2048`; in semanticPrimitives
`w64lit`, `f64lit` are not translated (write their expansion).

## 5. Renamed constants and types (Lean name differs from the default `thy.name`)

| HOL4 | Lean | Module | Why |
|---|---|---|---|
| `fpSem$fp_cmp` (type) | `fpSem.fp_cmp_t` | Semantics/FpSem | the constant `fpSem.fp_cmp` has the same name |
| `semantics$semantics` (type) | `semantics.semantics_t` | Semantics/Semantics | the constant `semantics.semantics` has the same name |
| `misc$Nil`, `misc$List`, `misc$Append` (ctors of `app_list`) | `misc.app_list.Nil`, `misc.app_list.List`, `misc.app_list.Append` | Misc/Misc | not exported (`List` clashes with Lean's `List`) |
| `bool$@` | `HOL.SELECT` | Prelude/Core | binder syntax |
| `option$some` | `HOL.option_some` | Prelude/Core | `some` is the Option constructor |
| `pair$##` | `HOL.PAIR_MAP` | Prelude/Core | infix symbol |
| `realax$real_lte` | `HOL.real_le` | Prelude/Real | |
| `binary_ieee$float_value` (constant) | `HOL.float_value_of` | Prelude/Ieee | the type `HOL.float_value` has the same name |
| `binary_ieee$float_compare` (type) | `HOL.float_compare_t` | Prelude/Ieee | the constant `HOL.float_compare` has the same name |
| HOL4 core constants (`T`, `/\`, `+`, `DIV`, `SUC`, `CONS`, `SOME`, `INL`, `int_add`, ...) | Lean core (`True`, `And`, `HAdd.hAdd`, `HDiv.hDiv`, `Nat.succ`, `List.cons`, `Option.some`, `Sum.inl`, ...) | | `lib` rows at the end of NAMES.tsv |

* `cmlPtreeConversion`: the definition `mpop_anonscope_def` defines the constant `mpopscope`, which is
  `cmlPtreeConversion.mpopscope` (the HOL4 constant name).
* HOL4 `Inductive` rules have no names in the scripts; the Lean constructor names are in section 8.
* Theorem rows of NAMES.tsv keep the default `thy.name`; no theorem name collides with a definition.

## 6. Constructors that need a dot or a qualified name

Some constructors clash with Lean names once their namespace is opened. Write them with dot notation
where the expected type is known (`.Add`, `.Char c`), or qualified:
* `ast`: `Add Sub Mul Div Mod Neg And Or Xor Not Char Equal` (e.g. `ast.Char c`, `.Equal`), and in practice
  also `.Float64 w` in `lit`.
* `semanticPrimitives.store_v.Thunk` (`.Thunk`; Lean has `Thunk`).
* `typeSystem.tenv_val_exp.Empty` (`.Empty`; Lean has `Empty`).
* `tokens.path` constructors `End` and `Mod` (write `.End`, `.Mod m p` or `tokens.path.Mod`; `Mod` is also an
  `ast.arith` constructor and a Lean class).
* Not exported at all: `misc.app_list.{List, Append, Nil}`, `HOL.float_value.{Float, Infinity, NaN}`,
  `HOL.float_compare_t.{LT, EQ, GT, UN}`, constructors of `Aux` types.
* Parse trees: `grammar.Lf`, `grammar.Nd`; grammar symbols `grammar.TOK`, `grammar.NT` (see section 7).

## 7. Same short name in two namespaces

| Short name | Meanings |
|---|---|
| `state` | `semanticPrimitives.state` (record, evaluation state) and `semantics.state` (record of the semantics theory) |
| `thunk_op` | `ast.thunk_op` (type) and `semanticPrimitives.thunk_op` (function) |
| `num_set`, `num_map` | `misc.num_set` / `misc.num_map` and `HOL.num_set` / `HOL.num_map` (same definitions) |
| `symbol` | `lexer_fun.symbol` (lexer symbols) and `grammar.symbol` (TOK/NT) |
| `locs` | `location.locs` (constructor `location.Locs`) and `ast.locs` |
| `collate` | `mllist.collate` and `mlstring.collate` |
| `lit` | `HOL.lit` (string-literal helper) and `ast.lit` (type) |
| `destTOK` | `grammar.destTOK` (on pairs) and `tokenUtils.destTOK` |
| `mapi` | `mllist.mapi` and `sptree.mapi` |
| `num_cmp` (also `int_cmp`, `str_cmp`) | `HOL.num_cmp` (toto) and `semanticPrimitives.num_cmp` |

## 8. Inductive relations

* HOL4 rules `A ∧ B ∧ ... ⇒ concl` are curried: `A → B → ... → concl`; `T ⇒ concl` is just `concl`.
  The rule's universally quantified variables are implicit arguments of the constructor.
* A recursive occurrence under a HOL4 function is unfolded into an equivalent pointwise form (Lean
  rejects nested occurrences under `LIST_REL`/`EVERY`/`nsAll2`):
  * `LIST_REL (R ...) xs ys` ↦ `LENGTH xs = LENGTH ys` and `∀ i, i < LENGTH xs → R ... (EL i xs) (EL i ys)`;
  * `EVERY (λv. R ... v t) vs` ↦ `∀ x, MEM x vs → R ... x t`;
  * `nsAll2 (λi v (tvs,t). type_v tvs ... v t) env.v E` ↦ `nsAll2 (fun _ _ _ => True) env.v E` and
    `∀ i x y, nsLookup env.v i = some x → nsLookup E i = some y → type_v y.1 ... x y.2`.
* `typeSystem.type_e` rules `handle` and `mat`: HOL4's `∀((p,e) :: set pes). ∃bindings. A ∧ B ∧ type_e ...` is
  written with an explicit argument `bs : pat × exp → List (varN × t)` choosing `bindings` for each pair and two
  hypotheses `∀ pe, IN pe (LIST_TO_SET pes) → ...` (equivalent by choice).
* Constructor names, in HOL4 rule order:
  * `typeSystem.type_p`: `pany pvar plit_int plit_char plit_str plit_word8 plit_word64 pcon_some pcon_none pref pas ptannot`;
    `typeSystem.type_ps`: `nil cons` (mutual with `type_p`).
  * `typeSystem.type_e`: `lit_int lit_char lit_str lit_word8 lit_word64 lit_float64 raise handle con_some con_none var fn
    app log «if» mat «let» letrec tannot lannot «open» assert`; `type_es`: `nil cons`; `type_funs`: `nil cons`
    (one mutual block).
  * `typeSystem.type_d`: `dlet_poly dlet_mono dletrec dtype dtabbrev dexn dopen dmod dlocal`; `type_ds`: `nil cons`.
    `type_d`'s first argument (HOL4 `extra_checks : bool`) is a `Prop`.
  * `typeSoundInvariants.type_v`: `lit_int lit_char lit_str lit_word8 lit_word64 lit_float64 conv_some conv_none closure
    recclosure loc_ref loc_w8array loc_varray vectorv`.
  * Prelude: `HOL.RTC` (`refl`, `step`), `HOL.TC` (`base`, `step`), `HOL.FINITE` (`empty`, `insert`), `HOL.LFINITE`
    (`nil`, `cons`), `HOL.llength_rel` (`nil`, `cons`), `HOL.eventually` (`now`, `later`).
* Induction and case-analysis theorems of HOL4 (`type_e_ind`, `type_e_cases`, ...) correspond to Lean's
  `.rec` / `cases`; where needed they are stated as theorems.

## 9. Opaque constants (ALLOW_OPAQUE.txt)

HOL4 leaves some values unspecified (a `new_specification`, a missing pattern of a function that HOL4 does
not complete with a fixed value, or the abstraction function outside the representing set). These are
modelled by an `opaque` constant that the Lean definition uses in exactly that case, so nothing about the
value can be proved, as in HOL4. They are in namespace `HOL`, except theory-level ones such as the four listed after
the table. These are the ones of milestone 1; `ALLOW_OPAQUE.txt` has all of them:

| Opaque | Used for |
|---|---|
| `HD_nil`, `LAST_nil` | `HD []`, `LAST []` (Prelude/List) |
| `SEG_unspec` | `SEG (SUC m) k []` (Prelude/List) |
| `THE_NONE` | `THE NONE` (Prelude/Core) |
| `OUTL_unspec`, `OUTR_unspec` | `OUTL (INR y)`, `OUTR (INL x)` (Prelude/Core) |
| `LEAST_unspec` | `LEAST P` when no number satisfies `P` (Prelude/Core) |
| `LOG_unspec` | `LOG a n` outside `1 < a ∧ 0 < n` (Prelude/Core) |
| `int_div_unspec`, `int_mod_unspec`, `int_quot_unspec`, `int_rem_unspec` | `i / 0`, `i % 0`, `i quot 0`, `i rem 0` (Prelude/Int) |
| `FAPPLY_unspec` | `f ' x` for `x ∉ FDOM f`; it is `OUTL (INR ())`, as in HOL4 (a definition, Prelude/FiniteMap) |
| `FUN_FMAP_unspec` | `FUN_FMAP f P` for infinite `P` (Prelude/FiniteMap) |
| `MAP_KEYS_unspec` | values of `MAP_KEYS f fm` when `f` is not injective on `FDOM fm` (the domain is still `IMAGE f (FDOM fm)`) |
| `CARD_unspec` | `CARD s` for infinite `s` (Prelude/PredSet) |
| `CHR_unspec` | `CHR n` for `n ≥ 256` (Prelude/String) |
| `llist_abs_unspec` | `llist_abs f` for `f` outside the representing set (Prelude/Llist) |
| `finite_index` | the position that `w ' i` reads for `i ≥ dimindex(:α)`: some position below the width, the same for every `w`, as in HOL4 (Prelude/Words) |

Theory-level opaques (missing patterns of a HOL4 function; each takes the actual arguments, so no equation
between two unspecified inputs can be proved): `semanticPrimitivesProps.dest_Refv_unspec` (`dest_Refv` on
non-`Refv`), `semanticPrimitivesProps.FV_Open_unspec` (`FV (Open p e)`), `semanticPrimitivesProps.FV_dec_unspec`
(`FV_dec` on `Dmod`, `Dlocal`, `Denv`, `Dopen`), `typeSysProps.type_def_to_ctMap_unspec` (`type_def_to_ctMap` on
lists of different lengths).

Constants that need an unspecified value carry an instance argument `[Nonempty α]` (`HD`, `LAST`, `EL`-based
functions such as `mllist.nth` and `misc.lookup_vars`, `THE`, `OUTL`, `OUTR`, `FAPPLY` and everything built on it:
`SUBMAP`, `FRANGE`, `FEVERY`, `fmap_rel`, `fmap_size`, `MAP_KEYS`, `LINV`; `ARB`, `SELECT`). In the theory modules:
`semanticPrimitivesProps.dest_Refv [Nonempty α]`, `weakening.weakS [Nonempty β]`, `weakening.weakCT [Nonempty β]`,
`cmlPtreeConversion.ptree_Eliteral [Inhabited γ]`. All CakeML types have instances; `semantics.semantics_init`
builds the instance for `THE` from its `ffi` argument. As `Nonempty` is a `Prop`, the value does not depend on
the instance.

## 10. Other modelling choices

* **ARB for missing patterns.** Where a HOL4 function has no clause for some constructor, the Lean definition
  returns `HOL.ARB` there (HOL4 completes the definition with `ARB`): e.g. `location.locnrow`/`locncol` on
  `UNKNOWNpt`/`EOFpt`. The value is the same `ARB` term as in HOL4. Where HOL4's saved theorems leave such a
  value open and one `ARB` would equate different inputs, an opaque of the arguments is used instead (section 9):
  `semanticPrimitivesProps.FV` on `Open`, `semanticPrimitivesProps.FV_dec` on the declarations without a clause,
  `semanticPrimitivesProps.dest_Refv` on non-`Refv`, `typeSysProps.type_def_to_ctMap` on lists of different lengths.
* **Boolean patterns.** A pattern on a `bool` field such as `Loc F n` becomes a test (`if ¬ b then ...`), and
  `Loc T n` is `Loc True n`.
* **String-literal patterns** (e.g. in `cmlPtreeConversion.maybe_handleRef`) become an equality test against
  `mlit "..."`.
* **Option-monad syntax** (cmlPtreeConversion and others) is written with the constants it stands for:
  `do x <- m; r od` = `OPTION_BIND m (fun x => r)`, `assert b` = `OPTION_IGNORE_BIND (OPTION_GUARD b) r`,
  `return` = `some`, `fail` = `none`, `m1 ++ m2` = `OPTION_CHOICE m1 m2` (left associative),
  `lift` = `OPTION_MAP`, `lift2` = `OPTION_MAP2`.
* **Polymorphism kept.** Parse-tree functions are polymorphic in the location type `γ` where HOL4 is; the
  reference functions (`tokcheck`, `singleSymP`, ...) keep all their HOL4 type variables.
* **Termination.** All recursive definitions are structural or well-founded with proved termination:
  * `evaluate`, `evaluate_match`, `evaluate_decs` (one mutual definition, written with `fix_clock` as in the
    source): lexicographic on `(st.clock, sizeOf list argument)`, using that `fix_clock s x` never has a
    larger clock than `s` (`Aux.fix_clock_le`).
  * EVERY-style recursion through lists (`evaluateProps.no_ptr_eq`, `«namespace».namespaceSET1/2/3`):
    `sizeOf` measure; the recursive call is written under a membership guard `∃ p, ∃ _ : p ∈ l, ...` or
    `∀ x, MEM x l → ...`, which is the same proposition.
  * `namespaceProps.nsSub_compute`: the recursive relation passed to `alistSub` is guarded by `(k, v1) ∈ e1M`.
    `alistSub` only applies it to pairs found by `ALOOKUP` in `e1M`, so the guard is always true there and the
    HOL4 equation holds.
  * `TOKENS`, `FIELDS`, `n2l`, the lexer (`lexer_fun`), `split_top_level_semi`: length measures.
  * Lean's own equation lemmas (`f.eq_1`, `unfold f`) exist for all of them.
* **Functions whose HOL4 recursion is justified by a property of the arguments** are defined by choice over the
  number of unfoldings, which gives the same value whenever the HOL4 recursion stops:
  `misc.Lnext` (defined only under `eventually P ll`, `ARB` otherwise, as in HOL4) and `sptree.spts_to_alist`.
* **CARD / SUM_IMAGE** of a finite set are the length / sum over any duplicate-free list enumerating the set
  (same value as HOL4's `CARD` / `ITSET`-based `SUM_IMAGE`; `SUM_IMAGE` of an infinite set is `ARB`).
* **LEAST**, `LOG`, `Num`, `LLENGTH`, `LINV_OPT`, `option_some`, `sqrt`, IEEE rounding (`round`, `float_round`, ...)
  use `Classical.epsilon` on a predicate with a unique witness, or exactly where HOL4 uses `@`.
* **Words.** `dimindex α = if FINITE UNIV then max 1 (CARD UNIV) else 1` (HOL4 types are nonempty, so `max 1`
  only matters for empty Lean types, which HOL4 does not have). Word operations are the BitVec ones; their
  meaning matches the HOL4 FCP definitions quoted in Prelude/Words.
* **Reals.** `HOL.real` is the type of Dedekind cuts of `Rat` (no reals in core/Batteries). `0 < x`, `+`, `*`,
  `-`, `/`, `inv` (with `inv 0 = 0`, as in HOL4), `abs`, `pow`, `max`, `min`, `sqrt` follow the HOL4 definitions;
  `HOL.real_of_rat` is a helper (not a HOL4 constant). Numerals `(2 : real)` are `real_of_num 2`.
* **Characters.** `char` has exactly 256 values; `ORD (CHR n) = n` for `n < 256`, `CHR (ORD c) = c`.
* **Finite maps** are extensional: `f = g ↔ ∀ x, FLOOKUP f x = FLOOKUP g x` holds, as in HOL4.
* **`semantics.semantics_determ`**: the local variable called `outcome` in HOL4 is `oc` (the type `ffi.outcome`
  has that name).

## 11. Not translated (`-` in NAMES.tsv)

* Constants HOL4 generates for datatypes: `_size`, `_CASE`, `_REP`, `_ABS`, `_CONS`, `num2*`/`*2num`, `*MAP`,
  `*REL`, `*SET*` (except `«namespace».namespaceSET1/2/3`, which statements use and which are translated), and record
  `_fupd` functions. Write `match`, `sizeOf`, or `{ r with f := ... }` instead. If a statement really needs a
  HOL4 `_size` value, the constant has to be added (Lean's `sizeOf` has different values).
* Definitions inside comment blocks of the HOL4 sources (not HOL4 constants): `opn_lookup`, `opb_lookup`,
  `opw8_lookup`, `opw64_lookup` (semanticPrimitives); `weak_decls_only_mods`, `consistent_decls`, `decls_ok`
  (typeSoundInvariants); `do_word_op`, `do_word_to_int`, `do_word_from_int` (semanticPrimitivesProps);
  `weakCT_only_other_mods`, `weak_decls_other_mods` (weakening).
* Local overloads `w64lit`, `f64lit` (semanticPrimitives).
* Library constants that no translated definition or statement uses (for example `float_mul_sub`,
  `integral_round`, `float_to_int` of binary_ieee) are not in the Prelude.

# Milestone 2 (Candle: setSpec, holSyntaxLib, holSyntax, holSyntaxExtra, holSemantics, holSemanticsExtra, holSoundness)

Everything of sections 1-11 still applies. This section only adds what is new.

## M2.1 Modules, namespaces, opens

| HOL4 theory | Lean module | Namespace | Opens inside the module |
|---|---|---|---|
| `setSpec` | `CakeML.Candle.SetTheory.SetSpec` | `setSpec` | `HOL` |
| `holSyntaxLib` | `CakeML.Candle.SyntaxLib.HolSyntaxLib` | `holSyntaxLib` | `HOL mlstring` |
| `holSyntax` | `CakeML.Candle.Standard.Syntax.HolSyntax` | `holSyntax` | `HOL mlstring holSyntaxLib` |
| `holSyntaxExtra` | `CakeML.Candle.Standard.Syntax.HolSyntaxExtra` | `holSyntaxExtra` | `HOL mlstring holSyntaxLib holSyntax` |
| `holSemantics` | `CakeML.Candle.Standard.Semantics.HolSemantics` | `holSemantics` | `HOL mlstring holSyntaxLib holSyntax setSpec` |
| `holSemanticsExtra` | `CakeML.Candle.Standard.Semantics.HolSemanticsExtra` | `holSemanticsExtra` | `HOL mlstring holSyntaxLib holSyntax holSemantics` |
| `holSoundness` | `CakeML.Candle.Standard.Semantics.HolSoundness` | `holSoundness` | all of the above and `holSyntaxExtra holSemanticsExtra setSpec` |

* New Prelude file `CakeML/Prelude/PredSetExtra.lean` (namespace `HOL`): `bool$?!` = `HOL.EXISTS_UNIQUE`,
  `pred_set$CHOICE` = `HOL.CHOICE`, `pred_set$REST` = `HOL.REST`, `list$SET_TO_LIST` = `HOL.SET_TO_LIST`.
* Exported constructors: `holSyntaxLib.result` (`Clash`, `Result`), `holSyntax.type` (`Tyvar`, `Tyapp`),
  `holSyntax.term` (`Var`, `Const`, `Comb`, `Abs`), `holSyntax.update` (`ConstSpec`, `TypeDefn`, `NewType`,
  `NewConst`, `NewAxiom`), `holSyntaxExtra.dbterm_t` (`dbVar`, `dbBound`, `dbConst`, `dbComb`, `dbAbs`).
* holSoundness defines nothing (only theorems).
* Names to write qualified (or with guillemets) when several namespaces are open:
  * `holSyntax.Bool` (the HOL4 overload `Bool`; Lean's `Bool` is also visible). Inside `namespace holSyntax` plain
    `Bool` is the overload.
  * `holSyntaxExtra.insert`, `holSyntaxExtra.union` (Lean core has `insert`; `setSpec.union` is the set-theory union).
  * Keyword names: `setSpec.true`, `setSpec.false`, `holSyntax.extends`, `holSemantics.instance` are declared as
    `«true»`, `«false»`, `«extends»`, `«instance»`; write them qualified (`setSpec.true mem`) or with guillemets.
    NAMES.tsv lists them without guillemets.
  * `holSyntax.RACONV` (relation) and `holSyntaxExtra.RACONV` (HOL4 theorem name) are different declarations.

## M2.2 The membership relation `mem`

setSpec and holSemantics are parameterised in HOL4 by a free variable `mem : 'U -> 'U -> bool` (`^mem`), hidden by
overloads. In Lean every such constant takes `mem : U → U → Prop` as its first explicit argument, and each overload
is the constant applied to `mem`:

| HOL4 (overload) | Lean |
|---|---|
| `x <: s` | `mem x s` |
| `s suchthat P`, `Pow x`, `x + y` (sets), `∅`, `Unit x`, `One`, `Two` / `boolset` | `sub mem s P`, `power mem x`, `upair mem x y`, `empty mem`, `unit mem x`, `one mem`, `two mem` |
| `(x,y)` (set pair), `x ∪ y`, `x × y`, `Relspace`, `Funspace`, `f ' x` | `pair mem x y`, `binary_union mem x y`, `product mem x y`, `relspace mem`, `funspace mem`, `apply mem f x` |
| `True`, `False`, `Boolean b`, `Holds`, `Abstract`, `tuple`, `bigcross` | `setSpec.true mem`, `setSpec.false mem`, `boolean mem b`, `holds mem`, `abstract mem`, `tuple0 mem`, `bigcross0 mem` |
| `inhabited s` | `holSemantics.inhabited mem s` (abbrev, `∃ x, mem x s`) |
| `is_type_assignment`, `is_type_valuation`, `is_term_assignment`, `is_term_valuation`, `is_valuation` | `is_type_assignment0 mem`, `is_type_valuation0 mem`, `is_term_assignment0 mem`, `is_term_valuation0 mem`, `is_valuation0 mem` |
| `termsem`, `satisfies`, `is_interpretation`, `is_std_type_assignment`, `interprets`, `is_std_interpretation`, `models`, `|=`, `is_structure` | `termsem0 mem`, `satisfies0 mem`, `is_interpretation0 mem`, `is_std_type_assignment0 mem`, `interprets0 mem`, `is_std_interpretation0 mem`, `models0 mem`, `entails0 mem`, `is_structure0 mem` |

* `boolean mem b` takes `b : Prop` (HOL4 `bool`).
* `setSpec.is_model` takes the triple `M = (mem, indset, ch)` (HOL4 `^s`) and uses `M.1`, `M.2.1`, `M.2.2`.
* Constants defined with Hilbert choice need `[Nonempty U]` (HOL4 types are non-empty): setSpec `sub`, `power`,
  `union`, `upair`, `apply` and everything built on them (`empty`, `unit`, `one`, `two`, `pair`, `binary_union`,
  `product`, `relspace`, `funspace`, `true`, `false`, `boolean`, `holds`, `abstract`, `tuple0`, `bigcross0`), and
  holSemantics `instance`, `termsem0`, `satisfies0`, `is_std_type_assignment0`, `is_std_interpretation0`, `models0`,
  `entails0`, `is_structure0`. The others (`extensional`, `is_separation`, `is_power`, `is_union`, `is_upair`,
  `is_set_theory`, `is_choice`, `is_infinite`, `is_model`, `typesem`, `is_type_assignment0`, `is_type_valuation0`,
  `is_term_assignment0`, `is_term_valuation0`, `is_valuation0`, `is_interpretation0`, `interprets0`,
  `holSemanticsExtra.equal_on`) have no instance argument.
* Type variables are kept: `interprets0 {U α β}` (`γ : α → List U → β`, HOL4 `'U 'a 'b`),
  `holSemanticsExtra.equal_on {α}`.

## M2.3 Other overloads, type abbreviations and notation (all `abbrev`)

* holSyntax: `Fun s t` = `Tyapp (mlit "fun") [s, t]`, `Bool` = `Tyapp (mlit "bool") []`, `Equal ty`,
  `is_instance ty0 ty`; types `tysig`, `tmsig`, `sig`, `thy`; `tysof`/`tmsof` (on a `sig`), `sigof`/`axsof` (on a
  `thy`). HOL4 overloads one name on several types; the other readings get their own Lean names:

  | HOL4 | on | Lean |
  |---|---|---|
  | `tysof`, `tmsof` | `thy` | `thy_tysof`, `thy_tmsof` |
  | `tysof`, `tmsof`, `sigof`, `axsof` | `update list` | `ctxt_tysof`, `ctxt_tmsof`, `ctxt_sigof`, `ctxt_axsof` |
  | `type_list`, `const_list`, `axexts`, `conexts`, `axioms_of_upd`, `axiom_list`, `thyof` | | same names |

* holSyntaxExtra: `subtype` = `RTC subtype1`, `subterm` = `RTC subterm1`, `ConstDef x t`.
* holSemantics: types `tyass U`, `tyval U`, `tmass U`, `tmval U`, `interpretation U`, `valuation U`; `tyaof`,
  `tmaof` (on an interpretation), `tyvof`, `tmvof` (on a valuation).
* Infixes: `s === t` is `holSyntax.equation s t` (scoped notation `infixr:55 " === "` in `holSyntax`). All other HOL4
  infixes are written prefix: `has_type tm ty`, `proves (thy, h) c` (`(thy,h) |- c`), `updates upd ctxt`,
  `«extends» ctxt2 ctxt1`, `subtype ty1 ty2`, `subterm t1 t2`, `satisfies0 mem i (sig, h, c)`, `models0 mem i thy`,
  `entails0 mem (thy, h) c`, `interprets0 mem γ name vs f` (`γ interprets name on vs as f`).
* `satisfies0` takes the triple `(sig, h, c)` and `entails0` the pair `(thy, h)` as one argument (as in HOL4) and use
  projections.
* Literals: `«fun»` = `mlit "fun"`, `#"'"` = `chr '\''`, `s ^ t` (mlstring) = `strcat s t`, `(k =+ v) f` =
  `UPDATE k v f`.

## M2.4 Renamed (Lean name differs from the default `thy.name`)

| HOL4 | Lean | Why |
|---|---|---|
| `holSyntax$===` | `holSyntax.equation` | symbol (notation `===` is kept) |
| `holSyntax$|-` | `holSyntax.proves` | symbol |
| `holSyntaxExtra$dbterm` (type) | `holSyntaxExtra.dbterm_t` | the constant `holSyntaxExtra.dbterm` has the same name |
| `holSyntaxLib$REV_ASSOCD` (theorem) | `holSyntaxLib.REV_ASSOCD_thm` | the constant `holSyntaxLib.REV_ASSOCD` has the same name |
| `bool$?!` | `HOL.EXISTS_UNIQUE` | binder syntax |

## M2.5 Inductive relations (constructor names, in HOL4 rule order)

* `holSyntax.has_type`: `var const comb abs`; `holSyntax.RACONV`: `var const comb abs`.
* `holSyntax.type_lt`: `tyvar tyvar_tyapp tyapp_name tyapp_args`. The HOL4 third rule has the premise
  `(mlstring_lt LEX LLEX type_lt) (x1,args1) (x2,args2)`, i.e. `mlstring_lt x1 x2 ∨ (x1 = x2 ∧ LLEX type_lt args1 args2)`.
  Lean rejects `type_lt` as an argument of `LLEX` in its own definition, so the rule is split into `tyapp_name`
  (`mlstring_lt x1 x2`) and `tyapp_args` (equal names), and `LLEX type_lt` is the helper relation
  `holSyntax.type_lt_LLEX` (constructors `nil head tail`, the three equations of `LLEX`), defined in one mutual block
  with `type_lt`. `type_lt_LLEX l1 l2 ↔ LLEX type_lt l1 l2` holds; it is not a HOL4 constant.
* `holSyntax.term_lt`: `var_var var_const var_comb var_abs const_const const_comb const_abs comb_fst comb_snd comb_abs
  abs_fst abs_snd`. The rules with `term_lt LEX term_lt` are split into `_fst` (`term_lt s1 t1`) and `_snd`
  (`s1 = t1 ∧ term_lt s2 t2`); the `Var`/`Const` rules keep `LEX mlstring_lt type_lt` (no recursive occurrence).
* `holSyntax.proves`: `ABS ASSUME BETA DEDUCT_ANTISYM EQ_MP INST INST_TYPE MK_COMB REFL axioms` (the HOL4 rule names).
* `holSyntax.updates`: `new_axiom new_constant new_specification new_type new_type_definition` (the comments in the
  HOL4 source).
* `holSyntaxExtra.subtype1`: `rule`; `holSyntaxExtra.subterm1`: `comb1 comb2 abs_body abs_var`.

## M2.6 Opaque constants (appended to ALLOW_OPAQUE.txt)

Each takes all the arguments of the unspecified value, so no equation between two unspecified values can be
proved (as in HOL4).

| Opaque | Used for |
|---|---|
| `HOL.CHOICE_pick s` | `CHOICE s` (a `new_specification`: only `s ≠ {} ⇒ CHOICE s ∈ s` is known). It returns a subtype `{x // s ≠ EMPTY → x ∈ s}`; `CHOICE s` is its value. |
| `holSyntaxLib.RESULT_unspec t` | `RESULT (Clash t)` (no HOL4 clause) |
| `holSyntaxLib.CLASH_unspec t` | `CLASH (Result t)` (no HOL4 clause) |
| `holSyntax.dest_var_unspec tm` | `dest_var tm` for a term that is not a variable (no HOL4 clause) |
| `holSyntaxExtra.fresh_pick s` | `fresh s` (`new_specification`: `FINITE s ⇒ fresh s ∉ s`) |
| `holSyntaxExtra.fresh_term_pick s tm` | `fresh_term s tm` (`new_specification`, see `fresh_term_def`) |
| `holSemantics.instance_unspec tmsig i name ty` | `instance tmsig i name ty` when `ty` is not an instance of the type of `name` in `tmsig` |
| `holSemantics.termsem_unspec mem tmsig i v tm` | `termsem0 mem tmsig i v (Abs t b)` when `t` is not a variable (no HOL4 clause) |

`fresh_pick` and `fresh_term_pick` return a subtype `{x // (∃ y, Spec y) → Spec x}` where `Spec` is the HOL4
specification at that argument; the HOL4 specification theorems (`fresh_def`, `fresh_term_def`) then follow from the
existence of a witness. The specifications do not fix the value, so the value stays unknown.

## M2.7 Other modelling choices

* **`VARIANT_PRIMES`** (a `new_specification`): its specification says the value is the least `n` such that the
  primed name is not free, so it is defined with `HOL.LEAST` (same value).
* **`instance`** (a `new_specification`): when some `ty0`, `tyin` satisfy `FLOOKUP tmsig name = SOME ty0 ∧
  ty = TYPE_SUBST tyin ty0`, the value is the HOL4 right-hand side for chosen `ty0` and `tyin` (`ty0` is determined
  by `FLOOKUP`; the right-hand side is the same for every such `tyin`, since it only uses `tyin` on the type
  variables of `ty0`);
  otherwise `instance_unspec` (section M2.6).
* **`SET_TO_LIST s`**: for a finite set, the HOL4 recursion (`CHOICE s :: SET_TO_LIST (REST s)`) unfolded `CARD s`
  times (`Aux.SET_TO_LIST_fuel`), which is where the HOL4 recursion stops; `ARB` for an infinite set, as in HOL4.
* **Wildcard patterns expanded** where Lean needs all cases: `vfree_in` (`_ => tm = v` for `Var` and `Const`),
  `variant` (`_ => v`), `dest_var`, `RESULT`, `CLASH`, `termsem0` (opaques above). `frees (Var x ty) = [Var x ty]`
  is HOL4's `[tm]`.
* **Pair patterns**: `λ(s',s). ...` is `fun p => ... p.1 ... p.2`; `let (x,ty) = dest_var v` (VSUBST, INST_CORE)
  and `let (s,ids) = sids` (tymatch) use projections; `rename_bvars` keeps Lean `let (a, b) := ...`.
* **`variant`** is written `if h : EXISTS (vfree_in v) avoid then match hv : v with ...` (the names `h`, `hv` are
  only used by the termination proof; the value is the HOL4 `if`/`case`).
* **Termination** (all real proofs; helpers in `namespace Aux`, not HOL4 constants):
  * `holSyntax.term_union`: `LENGTH l1 + LENGTH l2`.
  * `holSyntax.INST_CORE`: `holSyntax.sizeof tm`, using `Aux.sizeof_VSUBST` (substituting variables for variables
    keeps `sizeof`) with `Aux.REV_ASSOCD_cases`, `Aux.mem_FILTER_of`.
  * `holSyntaxExtra.variant`: `Aux.var_len_list avoid + 1 - Aux.var_name_len v` (`Aux.var_len` is the longest
    variable name in a term; lemmas `Aux.vfree_in_var_len`, `Aux.EXISTS_vfree_in_var_len`, `Aux.strlen_mlit_prime`).
  * `holSyntaxExtra.tymatch`, `holSyntaxExtra.arities_match`: `Aux.types_sz` of the first list (`Aux.type_sz`,
    `Aux.types_sz_append`, `Aux.types_sz_lt_cons`).
  * `TYPE_SUBST`, `type_ok`, `typesem`: nested recursion through `MAP`/`EVERY`, `decreasing_by hol_decr`.
  * All others are structural.

## M2.8 Not translated (`-` in NAMES.tsv)

* Datatype-generated constants of `result`, `type`, `term`, `update`, `dbterm` (`_size`, `_CASE`, `_CONS`, `_REP`,
  `_ABS`, `resultMAP`, `resultREL`, `resultSET`), as in section 11.
* Parser and simpset settings of the scripts (`Parse.add_infix`, `temp_delsimps`, `Parse.hide`, ...) declare
  nothing; the ML function `type_rec_tac` of holSemantics is proof tooling.
