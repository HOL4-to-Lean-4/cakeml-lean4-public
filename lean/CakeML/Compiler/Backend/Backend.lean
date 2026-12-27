import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.SourceToSource
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.WordToWord
import CakeML.Compiler.Backend.PresLang
import CakeML.Semantics.PrimTypes
import CakeML.Prelude.BackendRecordSizes
import CakeML.Prelude.TypeDefinition

noncomputable section
namespace backend
open Classical HOL
open asm (asm_config arch_wordsize isa_bits)
open backend_common (metadata metadata_size upper_n2w)
open mlstring (mlstring mlstring_size mlit empty_ffi)

/- HOL4: Datatype:
  config =
  <| source_conf : source_to_flat$config
   ; clos_conf : clos_to_bvl$config
   ; bvl_conf : bvl_to_bvi$config
   ; data_conf : data_to_word$config
   ; word_to_word_conf : word_to_word$config
   ; word_conf : word_to_stack$config
   ; stack_conf : stack_to_lab$config
   ; lab_conf : lab_to_target$config
   ; symbols : (mlstring # num # num) list
   ; tap_conf : tap_config
   ; exported : mlstring list
     (* field for Pancake entry points - empty for CakeML *)
   |>
End -/
structure config where
  source_conf : source_to_flat.config
  clos_conf : clos_to_bvl.config
  bvl_conf : bvl_to_bvi.config
  data_conf : data_to_word.config
  word_to_word_conf : word_to_word.config
  word_conf : word_to_stack.config
  stack_conf : stack_to_lab.config
  lab_conf : lab_to_target.config
  symbols : List (mlstring × Nat × Nat)
  tap_conf : presLang.tap_config
  exported : List mlstring
  deriving Nonempty

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with source_conf updated_by f = config (f c) c0 c1 c2 c3 c4 c5 c6 l t l0 -/
def config.source_conf_fupd (f : source_to_flat.config → source_to_flat.config) (c : config) :=
  { c with source_conf := f c.source_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with clos_conf updated_by f = config c (f c0) c1 c2 c3 c4 c5 c6 l t l0 -/
def config.clos_conf_fupd (f : clos_to_bvl.config → clos_to_bvl.config) (c : config) :=
  { c with clos_conf := f c.clos_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with bvl_conf updated_by f = config c c0 (f c1) c2 c3 c4 c5 c6 l t l0 -/
def config.bvl_conf_fupd (f : bvl_to_bvi.config → bvl_to_bvi.config) (c : config) :=
  { c with bvl_conf := f c.bvl_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with data_conf updated_by f = config c c0 c1 (f c2) c3 c4 c5 c6 l t l0 -/
def config.data_conf_fupd (f : data_to_word.config → data_to_word.config) (c : config) :=
  { c with data_conf := f c.data_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with word_to_word_conf updated_by f = config c c0 c1 c2 (f c3) c4 c5 c6 l t l0 -/
def config.word_to_word_conf_fupd (f : word_to_word.config → word_to_word.config) (c : config) :=
  { c with word_to_word_conf := f c.word_to_word_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with word_conf updated_by f = config c c0 c1 c2 c3 (f c4) c5 c6 l t l0 -/
def config.word_conf_fupd (f : word_to_stack.config → word_to_stack.config) (c : config) :=
  { c with word_conf := f c.word_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with stack_conf updated_by f = config c c0 c1 c2 c3 c4 (f c5) c6 l t l0 -/
def config.stack_conf_fupd (f : stack_to_lab.config → stack_to_lab.config) (c : config) :=
  { c with stack_conf := f c.stack_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with lab_conf updated_by f = config c c0 c1 c2 c3 c4 c5 (f c6) l t l0 -/
def config.lab_conf_fupd (f : lab_to_target.config → lab_to_target.config) (c : config) :=
  { c with lab_conf := f c.lab_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with symbols updated_by f = config c c0 c1 c2 c3 c4 c5 c6 (f l) t l0 -/
def config.symbols_fupd (f : List (mlstring × Nat × Nat) → List (mlstring × Nat × Nat)) (c : config) :=
  { c with symbols := f c.symbols }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with tap_conf updated_by f = config c c0 c1 c2 c3 c4 c5 c6 l (f t) l0 -/
def config.tap_conf_fupd (f : presLang.tap_config → presLang.tap_config) (c : config) :=
  { c with tap_conf := f c.tap_conf }

/- HOL4: config c c0 c1 c2 c3 c4 c5 c6 l t l0 with exported updated_by f = config c c0 c1 c2 c3 c4 c5 c6 l t (f l0) -/
def config.exported_fupd (f : List mlstring → List mlstring) (c : config) :=
  { c with exported := f c.exported }

/- HOL4: config_CASE (config a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 -/
def config_CASE {α : Type} (c : config)
    (f : source_to_flat.config → clos_to_bvl.config → bvl_to_bvi.config → data_to_word.config →
      word_to_word.config → word_to_stack.config → stack_to_lab.config → lab_to_target.config →
      List (mlstring × Nat × Nat) → presLang.tap_config → List mlstring → α) : α :=
  f c.source_conf c.clos_conf c.bvl_conf c.data_conf c.word_to_word_conf c.word_conf
    c.stack_conf c.lab_conf c.symbols c.tap_conf c.exported

/- HOL4: config_size (config a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) =
    1 +
    (config_size a0 +
     (config_size a1 +
      (config_size a2 +
       (config_size a3 +
        (config_size a4 +
         (config_size a5 +
          (config_size a6 +
           (config_size a7 +
            (list_size (pair_size mlstring_size (pair_size (λx. x) (λx. x))) a8 +
             (tap_config_size a9 + list_size mlstring_size a10)))))))))) -/
def config_size (c : config) : Nat :=
  1 + (source_to_flat.config_size c.source_conf +
       (clos_to_bvl.config_size c.clos_conf +
        (bvl_to_bvi.config_size c.bvl_conf +
         (data_to_word.config_size c.data_conf +
          (word_to_word.config_size c.word_to_word_conf +
           (word_to_stack.config_size c.word_conf +
            (stack_to_lab.config_size c.stack_conf +
             (lab_to_target.config_size c.lab_conf +
              (list_size (pair_size mlstring_size (pair_size id id)) c.symbols +
               (presLang.tap_config_size c.tap_conf + list_size mlstring_size c.exported))))))))))

/- HOL4: (∀a. config_ABS (config_REP a) = a) ∧ ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
opaque config_bij : HOL.Aux.DatatypeBijection
    (source_to_flat.config × clos_to_bvl.config × bvl_to_bvi.config × data_to_word.config ×
     word_to_word.config × word_to_stack.config × stack_to_lab.config × lab_to_target.config ×
     List (mlstring × Nat × Nat) × presLang.tap_config × List mlstring) config := {
  abs := fun (s,c,b,d,w,t,a,l,x,p,e) => ⟨s,c,b,d,w,t,a,l,x,p,e⟩
  rep := fun c => (c.source_conf,c.clos_conf,c.bvl_conf,c.data_conf,c.word_to_word_conf,
    c.word_conf,c.stack_conf,c.lab_conf,c.symbols,c.tap_conf,c.exported)
  abs_rep := by intro c; rfl
  rep_abs := by intro r; rfl
}

/- HOL4: ∀a. config_ABS (config_REP a) = a -/
def config_ABS := config_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
def config_REP := config_bij.rep
/- HOL4: config_CONS = config_ABS -/
abbrev config_CONS := config_ABS

/- HOL4:
  (attach_bitmaps c (bm:num list) (SOME (bytes:word8 list, c')) =
    SOME (bytes, bm,
          c with <| lab_conf := c'
                  ; symbols := c'.sec_pos_len
                  |>) ) /\
  (attach_bitmaps c bm NONE = NONE)
-/
def attach_bitmaps (c : config) (bm : List Nat) :
    Option (List word8 × lab_to_target.config) → Option (List word8 × List Nat × config)
  | some (bytes,c') => some (bytes,bm,{ c with lab_conf := c', symbols := c'.sec_pos_len })
  | none => none

/- HOL4:
  compile asm_conf c p =
    let p = source_eval_init$compile_decs p in
    let p = source_to_source$compile p in
    let _ = empty_ffi «finished: source_to_source» in
    let (c',p) = source_to_flat$compile c.source_conf p in
    let _ = empty_ffi «finished: source_to_flat» in
    let c = c with source_conf := c' in
    let p = flat_to_clos$compile_prog p in
    let _ = empty_ffi «finished: flat_to_clos» in
    let (c',p) = clos_to_bvl$compile c.clos_conf p in
    let c = c with clos_conf := c' in
    let _ = empty_ffi «finished: clos_to_bvl» in
    let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
    let c = c with clos_conf updated_by (λc. c with start:=s) in
    let c = c with bvl_conf updated_by (λc. c with
      <| inlines := l; bvi_inlines := bl;
         next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
    let _ = empty_ffi «finished: bvl_to_bvi» in
    let p = bvi_to_data$compile_prog p in
    let _ = empty_ffi «finished: bvi_to_data» in
    let (col,p) = data_to_word$compile c.data_conf c.word_to_word_conf asm_conf p in
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
    let _ = empty_ffi «finished: data_to_word» in
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let c = c with word_conf := c' in
    let _ = empty_ffi «finished: word_to_stack» in
    let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
      c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
      (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
      (asm_conf.addr_offset) p in
    let _ = empty_ffi «finished: stack_to_lab» in
    let res = attach_bitmaps c (bm:num list)
      (lab_to_target$compile asm_conf c.lab_conf (p:labLang$prog)) in
    let _ = empty_ffi «finished: lab_to_target» in
      res
-/
def compile (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    Option (List word8 × List Nat × config) :=
  let p := source_eval_init.compile_decs p
  let p := source_to_source.compile p
  let _ := empty_ffi (mlit "finished: source_to_source")
  let (c',p) := source_to_flat.compile c.source_conf p
  let _ := empty_ffi (mlit "finished: source_to_flat")
  let c := { c with source_conf := c' }
  let p := flat_to_clos.compile_prog p
  let _ := empty_ffi (mlit "finished: flat_to_clos")
  let (c',p) := clos_to_bvl.compile c.clos_conf p
  let c := { c with clos_conf := c' }
  let _ := empty_ffi (mlit "finished: clos_to_bvl")
  let (s,p,l,bl,n1,n2,n3) := bvl_to_bvi.compile c.clos_conf.start c.bvl_conf p
  let c := { c with clos_conf.start := s, bvl_conf := { c.bvl_conf with
    inlines := l, bvi_inlines := bl, next_name1 := n1, next_name2 := n2, next_name3 := n3 } }
  let _ := empty_ffi (mlit "finished: bvl_to_bvi")
  let p := bvi_to_data.compile_prog p
  let _ := empty_ffi (mlit "finished: bvi_to_data")
  let (col,p) := data_to_word.compile c.data_conf c.word_to_word_conf asm_conf p
  let c := { c with word_to_word_conf.col_oracle := col }
  let _ := empty_ffi (mlit "finished: data_to_word")
  let (bm,c',_,p) := word_to_stack.compile asm_conf (decide c.stack_conf.perf_calls) p
  let c := { c with word_conf := c' }
  let _ := empty_ffi (mlit "finished: word_to_stack")
  let p := stack_to_lab.compile (arch_wordsize asm_conf.ISA) c.stack_conf c.data_conf
    (2 * data_to_word.max_heap_limit (isa_bits asm_conf) c.data_conf - 1)
    (asm_conf.reg_count - (asm_conf.avoid_regs.length + 3)) asm_conf.addr_offset p
  let _ := empty_ffi (mlit "finished: stack_to_lab")
  let res := attach_bitmaps c bm (lab_to_target.compile asm_conf c.lab_conf p)
  let _ := empty_ffi (mlit "finished: lab_to_target")
  res

/- HOL4:
  to_flat c p =
    let p = source_eval_init$compile_decs p in
    let p = source_to_source$compile p in
    let (c',p) = source_to_flat$compile c.source_conf p in
    let c = c with source_conf := c' in
    (c,p)
-/
def to_flat (c : config) (p : List ast.dec) :=
  let p := source_eval_init.compile_decs p
  let p := source_to_source.compile p
  let (c',p) := source_to_flat.compile c.source_conf p
  ({ c with source_conf := c' },p)

/- HOL4:
  to_clos c p =
  let (c,p) = to_flat c p in
  let p = flat_to_clos$compile_prog p in
  (c,p)
-/
def to_clos (c : config) (p : List ast.dec) :=
  let (c,p) := to_flat c p
  (c,flat_to_clos.compile_prog p)

/- HOL4:
  to_bvl c p =
  let (c,p) = to_clos c p in
  let (c',p) = clos_to_bvl$compile c.clos_conf p in
  let c = c with clos_conf := c' in
  (c,p)
-/
def to_bvl (c : config) (p : List ast.dec) :=
  let (c,p) := to_clos c p
  let (c',p) := clos_to_bvl.compile c.clos_conf p
  ({ c with clos_conf := c' },p)

/- HOL4:
  to_bvi c p =
  let (c,p) = to_bvl c p in
  let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
  let c = c with clos_conf updated_by (λc. c with start := s) in
  let c = c with bvl_conf updated_by (λc. c with
    <| inlines := l; bvi_inlines := bl;
       next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
  (c,p)
-/
def to_bvi (c : config) (p : List ast.dec) :=
  let (c,p) := to_bvl c p
  let (s,p,l,bl,n1,n2,n3) := bvl_to_bvi.compile c.clos_conf.start c.bvl_conf p
  let c := { c with clos_conf.start := s, bvl_conf := { c.bvl_conf with
    inlines := l, bvi_inlines := bl, next_name1 := n1, next_name2 := n2, next_name3 := n3 } }
  (c,p)

/- HOL4:
  to_data c p =
  let (c,p) = to_bvi c p in
  let p = bvi_to_data$compile_prog p in
  (c,p)
-/
def to_data (c : config) (p : List ast.dec) :=
  let (c,p) := to_bvi c p
  (c,bvi_to_data.compile_prog p)

/- HOL4:
  to_word_0 asm_conf c p =
    let (c,p) = to_data c p in
    let p = data_to_word$compile_0 c.data_conf asm_conf p in
      (c,p)
-/
def to_word_0 (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  let (c,p) := to_data c p
  (c,data_to_word.compile_0 c.data_conf asm_conf p)

/- HOL4:
  to_word asm_conf c p =
  let (c,p) = to_data c p in
  let (col,p) = data_to_word$compile c.data_conf c.word_to_word_conf asm_conf p in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  (c,p)
-/
def to_word (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  let (c,p) := to_data c p
  let (col,p) := data_to_word.compile c.data_conf c.word_to_word_conf asm_conf p
  ({ c with word_to_word_conf.col_oracle := col },p)

/- HOL4:
  to_stack asm_conf c p =
  let (c,p) = to_word asm_conf c p in
  let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
  let c = c with word_conf := c' in
  (bm,c,p)
-/
def to_stack (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  let (c,p) := to_word asm_conf c p
  let (bm,c',_,p) := word_to_stack.compile asm_conf (decide c.stack_conf.perf_calls) p
  (bm,{ c with word_conf := c' },p)

/- HOL4:
  to_lab asm_conf c p =
  let (bm,c,p) = to_stack asm_conf c p in
  let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
    c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
    (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
    (asm_conf.addr_offset) p in
  (bm:num list,c,p:labLang$prog)
-/
def to_lab (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  let (bm,c,p) := to_stack asm_conf c p
  let p := stack_to_lab.compile (arch_wordsize asm_conf.ISA) c.stack_conf c.data_conf
    (2 * data_to_word.max_heap_limit (isa_bits asm_conf) c.data_conf - 1)
    (asm_conf.reg_count - (asm_conf.avoid_regs.length + 3)) asm_conf.addr_offset p
  (bm,c,p)

/- HOL4:
  to_target asm_conf c p =
  let (bm,c,p) = to_lab asm_conf c p in
    attach_bitmaps c bm (
      lab_to_target$compile
        asm_conf c.lab_conf p)
-/
def to_target (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  let (bm,c,p) := to_lab asm_conf c p
  attach_bitmaps c bm (lab_to_target.compile asm_conf c.lab_conf p)

/- HOL4:
  prim_src_config =
    let (_, next, env, _, _) = compile_decs [] 1n empty_config.next empty_env
        ARB prim_types_program in
    (empty_config with <| next := next; mod_env := env |>)
-/
def prim_src_config : source_to_flat.config :=
  let (_,n,env,_,_) := source_to_flat.compile_decs [] 1 source_to_flat.empty_config.next
    source_to_flat.empty_env HOL.ARB primTypes.prim_types_program
  { source_to_flat.empty_config with next := n, mod_env := env }

/- HOL4:
  prim_config =
    FST (to_flat <| source_conf := empty_config |> (prim_types_program))
-/
def prim_config : config :=
  (to_flat { (HOL.ARB : config) with source_conf := source_to_flat.empty_config }
    primTypes.prim_types_program).1

/- HOL4:
  from_lab asm_conf c p bm =
    attach_bitmaps c bm
      (lab_to_target$compile asm_conf c.lab_conf p)
-/
def from_lab (asm_conf : asm_config) (c : config) (p : labLang.prog) (bm : List Nat) :=
  attach_bitmaps c bm (lab_to_target.compile asm_conf c.lab_conf p)

/- HOL4:
  from_stack asm_conf c p (bm:num list) =
  let p = stack_to_lab$compile (arch_wordsize asm_conf.ISA)
    c.stack_conf c.data_conf (&(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1))
    (asm_conf.reg_count - (LENGTH asm_conf.avoid_regs +3))
    (asm_conf.addr_offset) p in
  from_lab asm_conf c (p:labLang$prog) bm
-/
def from_stack (asm_conf : asm_config) (c : config) (p : List (Nat × stackLang.prog × metadata))
    (bm : List Nat) :=
  let p := stack_to_lab.compile (arch_wordsize asm_conf.ISA) c.stack_conf c.data_conf
    (2 * data_to_word.max_heap_limit (isa_bits asm_conf) c.data_conf - 1)
    (asm_conf.reg_count - (asm_conf.avoid_regs.length + 3)) asm_conf.addr_offset p
  from_lab asm_conf c p bm

/- HOL4:
  from_word asm_conf c p =
  let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
  let c = c with word_conf := c' in
  from_stack asm_conf c p bm
-/
def from_word (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × wordLang.prog × metadata)) :=
  let (bm,c',_,p) := word_to_stack.compile asm_conf (decide c.stack_conf.perf_calls) p
  from_stack asm_conf { c with word_conf := c' } p bm

/- HOL4:
  from_word_0 asm_conf c p =
  let (col,prog) = word_to_word$compile c.word_to_word_conf asm_conf p in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  from_word asm_conf c prog
-/
def from_word_0 (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × wordLang.prog × metadata)) :=
  let (col,prog) := word_to_word.compile c.word_to_word_conf asm_conf p
  from_word asm_conf { c with word_to_word_conf.col_oracle := col } prog

/- HOL4:
  from_data asm_conf c p =
  let (col,p) = data_to_word$compile c.data_conf c.word_to_word_conf asm_conf p in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  from_word asm_conf c p
-/
def from_data (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × dataLang.prog × metadata)) :=
  let (col,p) := data_to_word.compile c.data_conf c.word_to_word_conf asm_conf p
  from_word asm_conf { c with word_to_word_conf.col_oracle := col } p

/- HOL4:
  from_bvi asm_conf c p =
  let p = bvi_to_data$compile_prog p in
    from_data asm_conf c p
-/
def from_bvi (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × bvi.exp × metadata)) :=
  from_data asm_conf c (bvi_to_data.compile_prog p)

/- HOL4:
  from_bvl asm_conf c p =
  let (s,p,l,bl,n1,n2,n3) = bvl_to_bvi$compile c.clos_conf.start c.bvl_conf p in
  let c = c with clos_conf updated_by (λc. c with start:=s) in
  let c = c with bvl_conf updated_by (λc. c with
    <| inlines := l; bvi_inlines := bl;
       next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
  from_bvi asm_conf c p
-/
def from_bvl (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × bvl.exp × metadata)) :=
  let (s,p,l,bl,n1,n2,n3) := bvl_to_bvi.compile c.clos_conf.start c.bvl_conf p
  let c := { c with clos_conf.start := s, bvl_conf := { c.bvl_conf with
    inlines := l, bvi_inlines := bl, next_name1 := n1, next_name2 := n2, next_name3 := n3 } }
  from_bvi asm_conf c p

/- HOL4:
  from_clos asm_conf c e =
  let (c',p) = clos_to_bvl$compile c.clos_conf e in
  let c = c with clos_conf := c' in
  from_bvl asm_conf c p
-/
def from_clos (asm_conf : asm_config) (c : config) (e : List closLang.exp) :=
  let (c',p) := clos_to_bvl.compile c.clos_conf e
  from_bvl asm_conf { c with clos_conf := c' } p

/- HOL4:
  from_flat asm_conf c p =
  let p = flat_to_clos$compile_prog p in
  from_clos asm_conf c p
-/
def from_flat (asm_conf : asm_config) (c : config) (p : List flatLang.exp) :=
  from_clos asm_conf c (flat_to_clos.compile_prog p)

/- HOL4:
  from_source asm_conf c p =
  let p = source_eval_init$compile_decs p in
  let p = source_to_source$compile p in
  let (c',p) = source_to_flat$compile c.source_conf p in
  let c = c with source_conf := c' in
  from_flat asm_conf c p
-/
def from_source (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  let p := source_eval_init.compile_decs p
  let p := source_to_source.compile p
  let (c',p) := source_to_flat.compile c.source_conf p
  from_flat asm_conf { c with source_conf := c' } p

/- HOL4:
  to_livesets_0 asm_conf (c:config,p) =
  let word_conf = c.word_to_word_conf in
  let alg = word_conf.reg_alg in
  let p =
    MAP (λ(name_num,arg_count,prog,md).
    let prog = word_simp$compile_exp (isa_bits asm_conf) prog in
    let maxv = max_var (isa_bits asm_conf) prog + 1 in
    let inst_prog = inst_select (isa_bits asm_conf) asm_conf maxv prog in
    let ssa_prog = full_ssa_cc_trans (isa_bits asm_conf) arg_count inst_prog in
    let rm_ssa_prog = remove_dead_prog (isa_bits asm_conf) ssa_prog in
    let cse_prog = word_common_subexp_elim rm_ssa_prog in
    let cp_prog = copy_prop cse_prog in
    let two_prog = three_to_two_reg_prog asm_conf.two_reg_arith cp_prog in
    let unreach_prog = remove_unreach two_prog in
    let rm_prog = remove_dead_prog (isa_bits asm_conf) unreach_prog in
        (name_num,arg_count,rm_prog,md))
      p in
    let data = MAP (\(name_num,arg_count,prog,md).
    let (heu_moves,spillcosts) = get_heuristics alg name_num prog in
    (get_clash_tree (isa_bits asm_conf) prog [],heu_moves,spillcosts,
      get_forced asm_conf prog [],get_stack_only (isa_bits asm_conf) prog)) p
  in
    ((asm_conf.reg_count - (5+LENGTH asm_conf.avoid_regs),data),c,p)
-/
def to_livesets_0 {α : Type} (asm_conf : asm_config)
    (x : config × List (Nat × Nat × wordLang.prog × α)) :=
  let (c,p) := x
  let alg := c.word_to_word_conf.reg_alg
  let bits := isa_bits asm_conf
  let p := p.map fun ((name_num,arg_count,prog,md) : Nat × Nat × wordLang.prog × α) =>
    let prog := word_simp.compile_exp bits prog
    let maxv := wordLang.max_var bits prog + 1
    let inst_prog := word_inst.inst_select bits asm_conf maxv prog
    let ssa_prog := word_alloc.full_ssa_cc_trans bits arg_count inst_prog
    let rm_ssa_prog := word_alloc.remove_dead_prog bits ssa_prog
    let cse_prog := word_cse.word_common_subexp_elim rm_ssa_prog
    let cp_prog := word_copy.copy_prop cse_prog
    let two_prog := word_inst.three_to_two_reg_prog asm_conf.two_reg_arith cp_prog
    let unreach_prog := word_unreach.remove_unreach two_prog
    let rm_prog := word_alloc.remove_dead_prog bits unreach_prog
    (name_num,arg_count,rm_prog,md)
  let data := p.map fun ((name_num,_,prog,_) : Nat × Nat × wordLang.prog × α) =>
    let (heu_moves,spillcosts) := word_alloc.get_heuristics alg name_num prog
    (word_alloc.get_clash_tree bits prog [],heu_moves,spillcosts,
     word_alloc.get_forced asm_conf prog [],word_alloc.get_stack_only bits prog)
  ((asm_conf.reg_count - (5 + asm_conf.avoid_regs.length),data),c,p)

/- HOL4:
  to_livesets asm_conf c p =
    to_livesets_0 asm_conf (to_word_0 asm_conf c p)
-/
def to_livesets (asm_conf : asm_config) (c : config) (p : List ast.dec) :=
  to_livesets_0 asm_conf (to_word_0 asm_conf c p)

/- HOL4: (get_clash_tree (isa_bits asm_conf) prog [],heu_moves,spillcosts,
           get_forced asm_conf prog [],get_stack_only (isa_bits asm_conf) prog) -/
abbrev Aux.LiveInfo := reg_alloc.clash_tree × List (Nat × Nat × Nat) ×
  Option (num_map Nat) × List (Nat × Nat) × num_set

/- HOL4:
  from_livesets asm_conf ((k,data),c,p) =
  let word_conf = c.word_to_word_conf in
  let (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle in
  let alg = word_conf.reg_alg in
  let prog_with_oracles = ZIP (n_oracles,ZIP(data,p)) in
  let p =
    MAP (λ(col_opt,((tree,heu_moves,spillcosts,forced,fs),name_num,arg_count,prog,md)).
      case oracle_colour_ok k col_opt tree prog forced of
        NONE =>
          let cp =
            (case select_reg_alloc alg spillcosts k heu_moves tree forced fs of
              M_success col =>
                (apply_colour (total_colour col) prog)
            | M_failure _ => prog (*cannot happen*)) in
          (name_num,arg_count,remove_must_terminate cp,md)
      | SOME col_prog => (name_num,arg_count,remove_must_terminate col_prog,md)) prog_with_oracles in
  let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
  from_word asm_conf c p
-/
def from_livesets (asm_conf : asm_config)
    (x : (Nat × List Aux.LiveInfo) × config × List (Nat × Nat × wordLang.prog × metadata)) :=
  let ((k,data),c,p) := x
  let word_conf := c.word_to_word_conf
  let (n_oracles,col) := word_to_word.next_n_oracle p.length word_conf.col_oracle
  let alg := word_conf.reg_alg
  let prog_with_oracles := ZIP (n_oracles,ZIP (data,p))
  let p := prog_with_oracles.map fun
      (entry : Option (num_map Nat) × Aux.LiveInfo × Nat × Nat × wordLang.prog × metadata) =>
    let (col_opt,(tree,heu_moves,spillcosts,forced,fs),name_num,arg_count,prog,md) := entry
    let cp :=
      match word_alloc.oracle_colour_ok k col_opt tree prog forced with
      | none =>
        match word_alloc.select_reg_alloc alg spillcosts k heu_moves tree forced fs with
        | .M_success colour => word_alloc.apply_colour (word_alloc.total_colour colour) prog
        | .M_failure _ => prog
      | some col_prog => col_prog
    (name_num,arg_count,word_remove.remove_must_terminate cp,md)
  from_word asm_conf { c with word_to_word_conf.col_oracle := col } p

/- HOL4:
  ensure_fp_conf_ok asm_c c =
  c with <|has_fp_ops := (1 < asm_c.fp_reg_count);
          has_fp_tern := (asm_c.ISA = ARMv7 ∧ 2 < asm_c.fp_reg_count)|>
-/
def ensure_fp_conf_ok (asm_c : asm_config) (c : data_to_word.config) :=
  { c with has_fp_ops := 1 < asm_c.fp_reg_count
           has_fp_tern := asm_c.ISA = asm.ARMv7 ∧ 2 < asm_c.fp_reg_count }

/- HOL4: Datatype:
  backend_progs =
  <| env_id : num # num
   ; source_prog : ast$dec list
   ; flat_prog : flatLang$exp list
   ; clos_prog : closLang$exp list # (num # num # closLang$exp # metadata) list
   ; bvl_prog : (num # num # bvl$exp # metadata) list
   ; bvi_prog : (num # num # bvi$exp # metadata) list
   ; data_prog : (num # num # dataLang$prog # metadata) list
   ; word_prog : (num # num # wordLang$prog # metadata) list
   ; stack_prog : (num # stackLang$prog # metadata) list
   ; cur_bm : num list
   ; lab_prog : sec list
   ; target_prog : (mlstring # num list) option
   |>
End -/
structure backend_progs where
  env_id : Nat × Nat
  source_prog : List ast.dec
  flat_prog : List flatLang.exp
  clos_prog : closLang.clos_prog
  bvl_prog : List (Nat × Nat × bvl.exp × metadata)
  bvi_prog : List (Nat × Nat × bvi.exp × metadata)
  data_prog : List (Nat × Nat × dataLang.prog × metadata)
  word_prog : List (Nat × Nat × wordLang.prog × metadata)
  stack_prog : List (Nat × stackLang.prog × metadata)
  cur_bm : List Nat
  lab_prog : List labLang.sec
  target_prog : Option (mlstring × List Nat)
  deriving Nonempty

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with env_id updated_by f =
    backend_progs (f p) l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o -/
def backend_progs.env_id_fupd (f : Nat × Nat → Nat × Nat) (ps : backend_progs) :=
  { ps with env_id := f ps.env_id }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with source_prog updated_by f =
    backend_progs p (f l) l0 p0 l1 l2 l3 l4 l5 l6 l7 $o -/
def backend_progs.source_prog_fupd (f : List ast.dec → List ast.dec) (ps : backend_progs) :=
  { ps with source_prog := f ps.source_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with flat_prog updated_by f =
    backend_progs p l (f l0) p0 l1 l2 l3 l4 l5 l6 l7 $o -/
def backend_progs.flat_prog_fupd (f : List flatLang.exp → List flatLang.exp) (ps : backend_progs) :=
  { ps with flat_prog := f ps.flat_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with clos_prog updated_by f =
    backend_progs p l l0 (f p0) l1 l2 l3 l4 l5 l6 l7 $o -/
def backend_progs.clos_prog_fupd (f : closLang.clos_prog → closLang.clos_prog) (ps : backend_progs) :=
  { ps with clos_prog := f ps.clos_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with bvl_prog updated_by f =
    backend_progs p l l0 p0 (f l1) l2 l3 l4 l5 l6 l7 $o -/
def backend_progs.bvl_prog_fupd
    (f : List (Nat × Nat × bvl.exp × metadata) → List (Nat × Nat × bvl.exp × metadata))
    (ps : backend_progs) := { ps with bvl_prog := f ps.bvl_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with bvi_prog updated_by f =
    backend_progs p l l0 p0 l1 (f l2) l3 l4 l5 l6 l7 $o -/
def backend_progs.bvi_prog_fupd
    (f : List (Nat × Nat × bvi.exp × metadata) → List (Nat × Nat × bvi.exp × metadata))
    (ps : backend_progs) := { ps with bvi_prog := f ps.bvi_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with data_prog updated_by f =
    backend_progs p l l0 p0 l1 l2 (f l3) l4 l5 l6 l7 $o -/
def backend_progs.data_prog_fupd
    (f : List (Nat × Nat × dataLang.prog × metadata) → List (Nat × Nat × dataLang.prog × metadata))
    (ps : backend_progs) := { ps with data_prog := f ps.data_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with word_prog updated_by f =
    backend_progs p l l0 p0 l1 l2 l3 (f l4) l5 l6 l7 $o -/
def backend_progs.word_prog_fupd
    (f : List (Nat × Nat × wordLang.prog × metadata) → List (Nat × Nat × wordLang.prog × metadata))
    (ps : backend_progs) := { ps with word_prog := f ps.word_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with stack_prog updated_by f =
    backend_progs p l l0 p0 l1 l2 l3 l4 (f l5) l6 l7 $o -/
def backend_progs.stack_prog_fupd
    (f : List (Nat × stackLang.prog × metadata) → List (Nat × stackLang.prog × metadata))
    (ps : backend_progs) := { ps with stack_prog := f ps.stack_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with cur_bm updated_by f =
    backend_progs p l l0 p0 l1 l2 l3 l4 l5 (f l6) l7 $o -/
def backend_progs.cur_bm_fupd (f : List Nat → List Nat) (ps : backend_progs) :=
  { ps with cur_bm := f ps.cur_bm }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with lab_prog updated_by f =
    backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 (f l7) $o -/
def backend_progs.lab_prog_fupd (f : List labLang.sec → List labLang.sec) (ps : backend_progs) :=
  { ps with lab_prog := f ps.lab_prog }

/- HOL4: backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 $o with target_prog updated_by f =
    backend_progs p l l0 p0 l1 l2 l3 l4 l5 l6 l7 (f $o) -/
def backend_progs.target_prog_fupd
    (f : Option (mlstring × List Nat) → Option (mlstring × List Nat)) (ps : backend_progs) :=
  { ps with target_prog := f ps.target_prog }

/- HOL4: backend_progs_CASE (backend_progs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) f =
    f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 -/
def backend_progs_CASE {α : Type} (ps : backend_progs)
    (f : Nat × Nat → List ast.dec → List flatLang.exp → closLang.clos_prog →
      List (Nat × Nat × bvl.exp × metadata) → List (Nat × Nat × bvi.exp × metadata) →
      List (Nat × Nat × dataLang.prog × metadata) → List (Nat × Nat × wordLang.prog × metadata) →
      List (Nat × stackLang.prog × metadata) → List Nat → List labLang.sec →
      Option (mlstring × List Nat) → α) : α :=
  f ps.env_id ps.source_prog ps.flat_prog ps.clos_prog ps.bvl_prog ps.bvi_prog ps.data_prog
    ps.word_prog ps.stack_prog ps.cur_bm ps.lab_prog ps.target_prog

/- HOL4: backend_progs_size (backend_progs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    1 +
    (pair_size (λx. x) (λx. x) a0 +
     (list_size dec_size a1 +
      (list_size exp_size a2 +
       (pair_size (list_size exp_size)
          (list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size exp_size metadata_size)))) a3 +
        (list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size exp_size metadata_size))) a4 +
         (list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size exp_size metadata_size))) a5 +
          (list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size prog_size metadata_size))) a6 +
           (list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size prog_size metadata_size))) a7 +
            (list_size (pair_size (λx. x) (pair_size prog_size metadata_size)) a8 +
             (list_size (λx. x) a9 +
              (list_size sec_size a10 + option_size (pair_size mlstring_size (list_size (λx. x))) a11))))))))))) -/
def backend_progs_size (ps : backend_progs) : Nat :=
  let parts {α : Type} (size : α → Nat) :=
    list_size (pair_size id (pair_size id (pair_size size metadata_size)))
  1 + (pair_size id id ps.env_id +
       (list_size ast.dec_size ps.source_prog +
        (list_size flatLang.exp_size ps.flat_prog +
         (pair_size (list_size closLang.exp_size) (parts closLang.exp_size) ps.clos_prog +
          (parts bvl.exp_size ps.bvl_prog +
           (parts bvi.exp_size ps.bvi_prog +
            (parts dataLang.prog_size ps.data_prog +
             (parts wordLang.prog_size ps.word_prog +
              (list_size (pair_size id (pair_size stackLang.prog_size metadata_size)) ps.stack_prog +
               (list_size id ps.cur_bm +
                (list_size labLang.sec_size ps.lab_prog +
                 option_size (pair_size mlstring_size (list_size id)) ps.target_prog)))))))))))

/- HOL4: (∀a. backend_progs_ABS (backend_progs_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ backend_progs_REP (backend_progs_ABS r) = r -/
opaque backend_progs_bij : HOL.Aux.DatatypeBijection
    ((Nat × Nat) × List ast.dec × List flatLang.exp × closLang.clos_prog ×
     List (Nat × Nat × bvl.exp × metadata) × List (Nat × Nat × bvi.exp × metadata) ×
     List (Nat × Nat × dataLang.prog × metadata) × List (Nat × Nat × wordLang.prog × metadata) ×
     List (Nat × stackLang.prog × metadata) × List Nat × List labLang.sec ×
     Option (mlstring × List Nat)) backend_progs := {
  abs := fun (e,s,f,c,l,i,d,w,t,b,p,r) => ⟨e,s,f,c,l,i,d,w,t,b,p,r⟩
  rep := fun ps => (ps.env_id,ps.source_prog,ps.flat_prog,ps.clos_prog,ps.bvl_prog,ps.bvi_prog,
    ps.data_prog,ps.word_prog,ps.stack_prog,ps.cur_bm,ps.lab_prog,ps.target_prog)
  abs_rep := by intro ps; rfl
  rep_abs := by intro r; rfl
}

/- HOL4: ∀a. backend_progs_ABS (backend_progs_REP a) = a -/
def backend_progs_ABS := backend_progs_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ backend_progs_REP (backend_progs_ABS r) = r -/
def backend_progs_REP := backend_progs_bij.rep
/- HOL4: backend_progs_CONS = backend_progs_ABS -/
abbrev backend_progs_CONS := backend_progs_ABS

/- HOL4:
  empty_progs = <| env_id := (0, 0); source_prog := []; flat_prog := [];
    clos_prog := ([], []); bvl_prog := []; bvi_prog := [];
    data_prog := []; word_prog := []; stack_prog := []; cur_bm := [];
    lab_prog := []; target_prog := SOME («», []) |>
-/
def empty_progs : backend_progs :=
  { env_id := (0,0), source_prog := [], flat_prog := [], clos_prog := ([],[])
    bvl_prog := [], bvi_prog := [], data_prog := [], word_prog := [], stack_prog := []
    cur_bm := [], lab_prog := [], target_prog := some (mlit "",[]) }

/- HOL4: keep_progs k ps = (case k of T => ps | _ => []) -/
def keep_progs {α : Type} (k : Prop) (ps : List α) : List α :=
  if k then ps else []

/- HOL4:
  compile_inc_progs k asm_conf c p_tup =
    let (env_id,p) = p_tup in
    let ps = empty_progs with <| env_id := env_id; source_prog := p |> in
    let p = source_eval_init$inc_compile_decs p in
    let p = source_to_source$inc_compile p in
    let (c',p) = source_to_flat$inc_compile env_id c.source_conf p in
    let ps = ps with <| flat_prog := keep_progs k p |> in
    let c = c with source_conf := c' in
    let p = flat_to_clos_inc_compile p in
    let ps = ps with
      <| clos_prog := (keep_progs k ## keep_progs k) p |> in
    let (c',p) = clos_to_bvl_compile_inc c.clos_conf p in
    let c = c with clos_conf := c' in
    let ps = ps with <| bvl_prog := keep_progs k p |> in
    let (c', p) = bvl_to_bvi_compile_inc_all c.bvl_conf p in
    let c = c with <| bvl_conf := c' |> in
    let ps = ps with <| bvi_prog := keep_progs k p |> in
    let p = bvi_to_data_compile_prog p in
    let ps = ps with <| data_prog := keep_progs k p |> in
    let dc = ensure_fp_conf_ok asm_conf c.data_conf in
    let p = MAP (compile_part dc) p in
    let reg_count1 = asm_conf.reg_count - (5 + LENGTH asm_conf.avoid_regs) in
    let p = MAP (\p. full_compile_single (isa_bits asm_conf) asm_conf.two_reg_arith reg_count1
        c.word_to_word_conf.reg_alg asm_conf (p, NONE)) p in
    let ps = ps with <| word_prog := keep_progs k p |> in
    let bm0 = c.word_conf.bitmaps_length in
    let (p, fs, bm) = compile_word_to_stack asm_conf c.stack_conf.perf_calls reg_count1 p (Nil, bm0) in
    let cur_bm = append (FST bm) in
    let c = c with word_conf := (c.word_conf with bitmaps_length := SND bm) in
    let ps = ps with <| stack_prog := keep_progs k p ; cur_bm := cur_bm |> in
    let reg_count2 = asm_conf.reg_count - (3 + LENGTH asm_conf.avoid_regs) in
    let p = stack_to_lab$compile_no_stubs (arch_wordsize asm_conf.ISA)
        c.stack_conf.reg_names c.stack_conf.jump asm_conf.addr_offset
        reg_count2 p in
    let ps = ps with <| lab_prog := keep_progs k p |> in
    let target = lab_to_target$compile asm_conf c.lab_conf (p:labLang$prog) in
    let ps = ps with <| target_prog := OPTION_MAP
        (\(bytes, _). (implode (ws_to_chars bytes), cur_bm)) target |> in
    let c = c with lab_conf updated_by (case target of NONE => I
        | SOME (_, c') => K c') in
    (c, ps)
-/
def compile_inc_progs (k : Prop) (asm_conf : asm_config) (c : config)
    (p_tup : (Nat × Nat) × List ast.dec) : config × backend_progs :=
  let (env_id,p) := p_tup
  let ps := { empty_progs with env_id := env_id, source_prog := p }
  let p := source_eval_init.inc_compile_decs p
  let p := source_to_source.inc_compile p
  let (c',p) := source_to_flat.inc_compile env_id c.source_conf p
  let ps := { ps with flat_prog := keep_progs k p }
  let c := { c with source_conf := c' }
  let p : closLang.clos_prog := flat_to_clos.inc_compile_decs p
  let ps := { ps with clos_prog := PAIR_MAP (keep_progs k) (keep_progs k) p }
  let (c',p) := clos_to_bvl.clos_to_bvl_compile_inc c.clos_conf p
  let c := { c with clos_conf := c' }
  let ps := { ps with bvl_prog := keep_progs k p }
  let (c',p) := bvl_to_bvi.bvl_to_bvi_compile_inc_all c.bvl_conf p
  let c := { c with bvl_conf := c' }
  let ps := { ps with bvi_prog := keep_progs k p }
  let p := bvi_to_data.compile_prog p
  let ps := { ps with data_prog := keep_progs k p }
  let dc := ensure_fp_conf_ok asm_conf c.data_conf
  let p := p.map (data_to_word.compile_part dc)
  let reg_count1 := asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)
  let p := p.map fun part =>
    word_to_word.full_compile_single (isa_bits asm_conf) asm_conf.two_reg_arith reg_count1
      c.word_to_word_conf.reg_alg asm_conf (part,none)
  let ps := { ps with word_prog := keep_progs k p }
  let bm0 := c.word_conf.bitmaps_length
  let (p,_,bm) := word_to_stack.compile_word_to_stack asm_conf (decide c.stack_conf.perf_calls)
    reg_count1 p (.Nil,bm0)
  let cur_bm := misc.append bm.1
  let c := { c with word_conf.bitmaps_length := bm.2 }
  let ps := { ps with stack_prog := keep_progs k p, cur_bm := cur_bm }
  let reg_count2 := asm_conf.reg_count - (3 + asm_conf.avoid_regs.length)
  let p := stack_to_lab.compile_no_stubs (arch_wordsize asm_conf.ISA)
    c.stack_conf.reg_names c.stack_conf.jump asm_conf.addr_offset reg_count2 p
  let ps := { ps with lab_prog := keep_progs k p }
  let target := lab_to_target.compile asm_conf c.lab_conf p
  let target_prog := OPTION_MAP (fun (x : List word8 × lab_to_target.config) =>
    (mlstring.implode (semanticPrimitives.ws_to_chars x.1),cur_bm)) target
  let ps := { ps with target_prog := target_prog }
  let lab_conf := match target with
    | none => c.lab_conf
    | some (_,c') => c'
  ({ c with lab_conf := lab_conf },ps)

/- HOL4:
  compile_inc_progs_for_eval asm_conf x =
  let (env_id, c', decs) = x in
  let (c'', ps) = compile_inc_progs T asm_conf c' (env_id, decs) in
    OPTION_MAP (\(bs, ws). (c'', bs, MAP (upper_n2w (arch_wordsize asm_conf.ISA)) (ws:num list)))
        ps.target_prog
-/
def compile_inc_progs_for_eval (asm_conf : asm_config)
    (x : (Nat × Nat) × config × List ast.dec) : Option (config × mlstring × List word64) :=
  let (env_id,c',decs) := x
  let (c'',ps) := compile_inc_progs True asm_conf c' (env_id,decs)
  OPTION_MAP (fun ((bs,ws) : mlstring × List Nat) =>
    (c'',bs,ws.map (upper_n2w (arch_wordsize asm_conf.ISA)))) ps.target_prog

/- HOL4:
  (ffinames_to_string_list [] = []) ∧
  (ffinames_to_string_list ((ExtCall s)::rest) =
    s::(ffinames_to_string_list rest)) ∧
  (ffinames_to_string_list ((SharedMem _)::rest) =
    ffinames_to_string_list rest)
-/
def ffinames_to_string_list : List ffi.ffiname → List mlstring
  | [] => []
  | .ExtCall s :: rest => s :: ffinames_to_string_list rest
  | .SharedMem _ :: rest => ffinames_to_string_list rest

/- HOL4:
  set_oracle c oracle =
    c with
    word_to_word_conf := c.word_to_word_conf with col_oracle := oracle
-/
def set_oracle (c : config) (oracle : List (Option (num_map Nat))) : config :=
  { c with word_to_word_conf.col_oracle := oracle }

/- HOL4:
   compile = to_target
-/
theorem compile_eq_to_target : compile = to_target := by
  rfl

/- HOL4:
   compile = from_source
-/
theorem compile_eq_from_source : compile = from_source := by
  rfl

/- HOL4: ∀xs. ZIP (MAP f xs, MAP g xs) = MAP (λx. (f x, g x)) xs -/
theorem ZIP_MAP_MAP {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ xs : List α, ZIP (MAP f xs, MAP g xs) = MAP (fun x => (f x, g x)) xs := by
  intro xs
  induction xs with
  | nil => simp [ZIP, MAP]
  | cons x xs ih =>
    simp only [ZIP, MAP, List.map_cons] at ih ⊢
    rw [ih]

/- HOL4: ∀p q x. x < LENGTH q ∧ x < LENGTH p ⇒ (EL x (ZIP (q, MAP f p))) = (λ(y,x). (x,f y)) (EL x (ZIP (p,q))) -/
theorem EL_ZIP_MAP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (f : α → γ) :
    ∀ (p : List α) (q : List β) (x : Nat), x < LENGTH q ∧ x < LENGTH p →
      EL x (ZIP (q, MAP f p)) = (fun (y, x) => (x, f y)) (EL x (ZIP (p, q))) := by
  intro p
  induction p with
  | nil => intro q x h; exact absurd h.2 (Nat.not_lt_zero _)
  | cons a p ih =>
    intro q x h
    cases q with
    | nil => exact absurd h.1 (Nat.not_lt_zero _)
    | cons b q =>
      cases x with
      | zero => simp [ZIP, MAP, EL, HD]
      | succ x =>
        have h2 := ih q x ⟨Nat.lt_of_succ_lt_succ h.1, Nat.lt_of_succ_lt_succ h.2⟩
        simpa [ZIP, MAP, EL, TL] using h2

/- HOL4:
  compile_inc_progs_for_eval asm_conf (env_id,c,p) =
    let p = source_eval_init$inc_compile_decs p in
    let p = source_to_source$inc_compile p in
    let (c',p) = source_to_flat$inc_compile env_id c.source_conf p in
    let _ = empty_ffi «finished: source_to_flat» in
    let c = c with source_conf := c' in
    let p = flat_to_clos_inc_compile p in
    let _ = empty_ffi «finished: flat_to_clos» in
    let (c',p) = clos_to_bvl_compile_inc c.clos_conf p in
    let _ = empty_ffi «finished: clos_to_bvl» in
    let c = c with clos_conf := c' in
    let (c', p) = bvl_to_bvi_compile_inc_all c.bvl_conf p in
    let _ = empty_ffi «finished: bvl_to_bvi» in
    let c = c with <| bvl_conf := c' |> in
    let p = bvi_to_data_compile_prog p in
    let _ = empty_ffi «finished: bvi_to_data» in
    let dc = ensure_fp_conf_ok asm_conf c.data_conf in
    let p = MAP (compile_part dc) p in
    let reg_count1 = asm_conf.reg_count - (5 + LENGTH asm_conf.avoid_regs) in
    let p = MAP (\p. full_compile_single_for_eval (isa_bits asm_conf) asm_conf.two_reg_arith reg_count1
        c.word_to_word_conf.reg_alg asm_conf (p, NONE)) p in
    let _ = empty_ffi «finished: data_to_word» in
    let bm0 = c.word_conf.bitmaps_length in
    let (p, fs, bm) = compile_word_to_stack asm_conf c.stack_conf.perf_calls reg_count1 p (Nil, bm0) in
    let _ = empty_ffi «finished: word_to_stack» in
    let cur_bm = append (FST bm) in
    let c = c with word_conf := (c.word_conf with bitmaps_length := SND bm) in
    let reg_count2 = asm_conf.reg_count - (3 + LENGTH asm_conf.avoid_regs) in
    let p = stack_to_lab$compile_no_stubs (arch_wordsize asm_conf.ISA)
        c.stack_conf.reg_names c.stack_conf.jump asm_conf.addr_offset
        reg_count2 p in
    let _ = empty_ffi «finished: stack_to_lab» in
    let target = lab_to_target$compile asm_conf c.lab_conf (p:labLang$prog) in
    let _ = empty_ffi «finished: lab_to_target» in
    let c = c with lab_conf updated_by (case target of NONE => I
                                        | SOME (_, c') => K c') in
      OPTION_MAP (λx. (c,implode (ws_to_chars (FST x)),
                      MAP (upper_n2w (arch_wordsize asm_conf.ISA)) (cur_bm:num list))) target
-/
theorem compile_inc_progs_for_eval_eq (asm_conf : asm_config) (env_id : Nat × Nat)
    (c : config) (p : List ast.dec) :
    compile_inc_progs_for_eval asm_conf (env_id,c,p) =
      let p := source_eval_init.inc_compile_decs p
      let p := source_to_source.inc_compile p
      let (c',p) := source_to_flat.inc_compile env_id c.source_conf p
      let _ := empty_ffi (mlit "finished: source_to_flat")
      let c := { c with source_conf := c' }
      let p := flat_to_clos.inc_compile_decs p
      let _ := empty_ffi (mlit "finished: flat_to_clos")
      let (c',p) := clos_to_bvl.clos_to_bvl_compile_inc c.clos_conf p
      let _ := empty_ffi (mlit "finished: clos_to_bvl")
      let c := { c with clos_conf := c' }
      let (c',p) := bvl_to_bvi.bvl_to_bvi_compile_inc_all c.bvl_conf p
      let _ := empty_ffi (mlit "finished: bvl_to_bvi")
      let c := { c with bvl_conf := c' }
      let p := bvi_to_data.compile_prog p
      let _ := empty_ffi (mlit "finished: bvi_to_data")
      let dc := ensure_fp_conf_ok asm_conf c.data_conf
      let p := MAP (data_to_word.compile_part dc) p
      let reg_count1 := asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)
      let p := MAP (fun part =>
        word_to_word.full_compile_single_for_eval (isa_bits asm_conf) asm_conf.two_reg_arith
          reg_count1 c.word_to_word_conf.reg_alg asm_conf (part,none)) p
      let _ := empty_ffi (mlit "finished: data_to_word")
      let bm0 := c.word_conf.bitmaps_length
      let (p,_fs,bm) := word_to_stack.compile_word_to_stack asm_conf
        (decide c.stack_conf.perf_calls) reg_count1 p (.Nil,bm0)
      let _ := empty_ffi (mlit "finished: word_to_stack")
      let cur_bm := misc.append bm.1
      let c := { c with word_conf.bitmaps_length := bm.2 }
      let reg_count2 := asm_conf.reg_count - (3 + asm_conf.avoid_regs.length)
      let p : labLang.prog := stack_to_lab.compile_no_stubs (arch_wordsize asm_conf.ISA)
        c.stack_conf.reg_names c.stack_conf.jump asm_conf.addr_offset reg_count2 p
      let _ := empty_ffi (mlit "finished: stack_to_lab")
      let target := lab_to_target.compile asm_conf c.lab_conf p
      let _ := empty_ffi (mlit "finished: lab_to_target")
      let c := config.lab_conf_fupd (match target with
        | none => id
        | some (_,c') => fun _ => c') c
      OPTION_MAP (fun (x : List word8 × lab_to_target.config) =>
        (c, mlstring.implode (semanticPrimitives.ws_to_chars x.1),
          MAP (upper_n2w (arch_wordsize asm_conf.ISA)) (cur_bm : List Nat))) target := by
  simp only [compile_inc_progs_for_eval, compile_inc_progs, MAP,
    word_to_word.full_compile_single_for_eval]
  split <;> rename_i h <;> simp only [h, OPTION_MAP, config.lab_conf_fupd]

end backend

namespace Aux.M16PartZC

theorem mapOracleZip {α β γ δ ε : Type} (pre : α → β) (info : β → γ)
    (run : δ × γ × β → ε) (xs : List α) (os : List δ) :
    (HOL.ZIP (os, HOL.ZIP ((xs.map pre).map info, xs.map pre))).map run =
      (xs.zip os).map (fun x => run (x.2, info (pre x.1), pre x.1)) := by
  induction xs generalizing os with
  | nil => cases os <;> simp [HOL.ZIP]
  | cons x xs ih =>
    cases os with
    | nil => simp [HOL.ZIP]
    | cons o os => simp [HOL.ZIP, ih, -List.map_map]

end Aux.M16PartZC

/-! ## More theorems of the script -/

namespace backend
open Classical
open HOL
open asm (asm_config)
open ast (dec)
open backend_common (metadata)
open data_to_word (compile_0)
open mlstring (implode mlstring)
open reg_alloc (clash_tree)
open source_to_flat (environment environment_store next_indices var_name)
open word_to_word (compile)

/- HOL4: to_word asm_conf c p =
  (let
     (c,p) = to_word_0 asm_conf c p;
     (col,p) = compile c.word_to_word_conf asm_conf p;
     c = c with word_to_word_conf updated_by (λc. c with col_oracle := col)
   in
     (c,p)) -/
theorem to_word_thm (asm_conf : asm_config) (c : config) (p : List dec) :
    to_word asm_conf c p =
      let (c, p) := to_word_0 asm_conf c p;
      let (col, p) := word_to_word.compile (config.word_to_word_conf c) asm_conf p;
      let c :=
        { c with
          word_to_word_conf :=
            word_to_word.recordtype.config.seldef.col_oracle_fupd (K col) (config.word_to_word_conf c) };
      (c, p) := by
  rfl

theorem prim_src_config_eq :
    prim_src_config =
      { next := { vidx := 0, tidx := 2, eidx := 4 : next_indices },
        mod_env := { c := «namespace».Bind [(implode (lit "::"), 0, some (1, [(0, 0), (0, 2)])), (implode (lit "[]"), 0, some (1, [(0, 0), (0, 2)])), (implode (lit "True"), 1, some (0, [(0, 0), (1, 0)])), (implode (lit "False"), 0, some (0, [(0, 0), (1, 0)])), (implode (lit "Subscript"), 3, none), (implode (lit "Div"), 2, none), (implode (lit "Chr"), 1, none), (implode (lit "Bind"), 0, none)] [], v := «namespace».Bind [] [] : environment },
        pattern_cfg := { pat_heuristic := 0 : flat_pattern.config },
        envs := { next := 0, env_gens := LN : environment_store } : source_to_flat.config } := by
  simp only [prim_src_config, primTypes.prim_types_program, source_to_flat.compile_decs]
  simp [source_to_flat.empty_config, source_to_flat.extend_env, MAPi, FOLDL,
    source_to_flat.alloc_tags, source_to_flat.alloc_tags1, REVERSE, source_to_flat.lookup_inc,
    LENGTH, sptree.lookup, sptree.insert, «namespace».nsMap, «namespace».nsBind,
    «namespace».nsAppend, «namespace».nsSing, «namespace».nsEmpty, mlstring.mlit, flat_pattern.init_config]

theorem prim_config_eq :
    prim_config =
      { (ARB : config) with
        source_conf :=
          { next := { vidx := 1, tidx := 2, eidx := 4 : next_indices },
            mod_env := { c := «namespace».Bind [(implode (lit "::"), 0, some (1, [(0, 0), (0, 2)])), (implode (lit "[]"), 0, some (1, [(0, 0), (0, 2)])), (implode (lit "True"), 1, some (0, [(0, 0), (1, 0)])), (implode (lit "False"), 0, some (0, [(0, 0), (1, 0)])), (implode (lit "Subscript"), 3, none), (implode (lit "Div"), 2, none), (implode (lit "Chr"), 1, none), (implode (lit "Bind"), 0, none)] [], v := «namespace».Bind [] [] : environment },
            pattern_cfg := { pat_heuristic := 0 : flat_pattern.config },
            envs := { next := 1, env_gens := LS LN : environment_store } : source_to_flat.config } } := by
  have front : source_to_source.compile (source_eval_init.compile_decs primTypes.prim_types_program) =
      primTypes.prim_types_program := by
    have dce : source_dce.compile_decs (source_eval_init.compile_decs primTypes.prim_types_program) =
        primTypes.prim_types_program := by
      simp [source_dce.compile_decs, source_eval_init.compile_decs, primTypes.prim_types_program,
        source_eval_init.compile_dec, source_eval_init.prelude, source_dce.open_free_decs,
        source_dce.open_free_dec, source_dce.no_Open, ast.every_exp, source_dce.is_Open,
        source_eval_init.init_body, source_eval_init.eval_body, source_eval_init.eval_fail, EVERY]
      simp [source_dce.dce_decs, source_dce.dce_dec, source_dce.can_remove,
        source_dce.pure_exp, source_dce.pure_exp_list, source_dce.alloc_app, source_dce.alloc_op,
        source_dce.total_pat, source_dce.total_pat_list, source_dce.update_names, source_dce.dec_binds,
        source_dce.delete_names, source_dce.free_vars_dec, source_dce.prune_dec, ast.pat_bindings, ast.pats_bindings,
        EVERY, source_dce.is_used, source_dce.empty_names, FDOM, FEMPTY, misc.SmartAppend,
        misc.append, misc.append_aux, source_dce.has_Denv_decs, source_dce.has_Denv_dec]
    simp only [source_to_source.compile, dce]
    simp [primTypes.prim_types_program, source_let.compile_decs, source_let.lift_lets,
      source_let.lift_let, source_lift_consts.compile_decs, source_lift_consts.compile_dec]
  simp only [prim_config, to_flat, front]
  simp only [source_to_flat.compile, source_to_flat.compile_prog,
    primTypes.prim_types_program, source_to_flat.compile_decs]
  simp [source_to_flat.empty_config, source_to_flat.extend_env, MAPi, FOLDL,
    source_to_flat.alloc_tags, source_to_flat.alloc_tags1, REVERSE, source_to_flat.lookup_inc,
    LENGTH, sptree.lookup, sptree.insert, «namespace».nsMap, «namespace».nsBind,
    «namespace».nsAppend, «namespace».nsSing, «namespace».nsEmpty, mlstring.mlit, flat_pattern.init_config]

/- HOL4: from_data asm_conf c p = (let p = compile_0 c.data_conf asm_conf p in from_word_0 asm_conf c p) -/
theorem from_data_thm (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × dataLang.prog × metadata)) :
    from_data asm_conf c p =
      let p := compile_0 (config.data_conf c) asm_conf p;
      from_word_0 asm_conf c p := by
  rfl

/- HOL4: to_data c p = (c',p') ⇒
  c'.data_conf = c.data_conf ∧ c'.word_conf = c.word_conf ∧ c'.word_to_word_conf = c.word_to_word_conf ∧
  c'.stack_conf = c.stack_conf ∧ c'.lab_conf = c.lab_conf -/
theorem to_data_conf_inv (c : config) (p : List dec) (c' : config) (p' : List (Nat × Nat × dataLang.prog × metadata)) :
    to_data c p = (c', p') →
      config.data_conf c' = config.data_conf c ∧
        config.word_conf c' = config.word_conf c ∧
          config.word_to_word_conf c' = config.word_to_word_conf c ∧
            config.stack_conf c' = config.stack_conf c ∧ config.lab_conf c' = config.lab_conf c := by
  intro h
  have hc := congrArg Prod.fst h
  change (to_data c p).1 = c' at hc
  subst c'
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: from_word_0 asm_conf c p = from_livesets asm_conf (to_livesets_0 asm_conf (c,p)) -/
theorem from_word_0_to_livesets_0 (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × wordLang.prog × metadata)) :
    from_word_0 asm_conf c p = from_livesets asm_conf (to_livesets_0 asm_conf (c, p)) := by
  simp only [from_word_0, word_to_word.compile, from_livesets, to_livesets_0,
    List.length_map, Aux.M16PartZC.mapOracleZip]
  apply congrArg (from_word _ _)
  apply congrArg (fun f => List.map f _)
  funext x
  simp only [word_to_word.full_compile_single, word_to_word.compile_single, word_alloc.word_alloc]
  split <;> rename_i h <;> simp only [h]
  split <;> rename_i h' <;> simp only [h']

/- HOL4: from_livesets asm_conf (to_livesets asm_conf c p) = compile asm_conf c p -/
theorem compile_oracle (asm_conf : asm_config) (c : config) (p : List dec) :
    from_livesets asm_conf (to_livesets asm_conf c p) = compile asm_conf c p := by
  unfold to_livesets
  exact (from_word_0_to_livesets_0 asm_conf (to_word_0 asm_conf c p).1
    (to_word_0 asm_conf c p).2).symm

/- HOL4: compile asm_conf c p = (let (c,p) = to_word_0 asm_conf c p in from_word_0 asm_conf c p) -/
theorem compile_oracle_word_0 (asm_conf : asm_config) (c : config) (p : List dec) :
    compile asm_conf c p =
      let (c, p) := to_word_0 asm_conf c p;
      from_word_0 asm_conf c p := by
  rfl

/- HOL4: to_data c1 prog = (c1',prog') ⇒
  c2.source_conf = c1.source_conf ∧ c2.clos_conf = c1.clos_conf ∧ c2.bvl_conf = c1.bvl_conf ⇒
  to_data c2 prog =
  (c2 with <|source_conf := c1'.source_conf; clos_conf := c1'.clos_conf; bvl_conf := c1'.bvl_conf|>,prog') -/
theorem to_data_change_config (c1 : config) (prog : List dec) (c1' : config) (prog' : List (Nat × Nat × dataLang.prog × metadata)) (c2 : config) :
    to_data c1 prog = (c1', prog') →
      config.source_conf c2 = config.source_conf c1 ∧
          config.clos_conf c2 = config.clos_conf c1 ∧ config.bvl_conf c2 = config.bvl_conf c1 →
        to_data c2 prog =
          ({ c2 with
              source_conf := config.source_conf c1', clos_conf := config.clos_conf c1',
              bvl_conf := config.bvl_conf c1' },
            prog') := by
  rintro h ⟨hs, hc, hb⟩
  have h' : ((to_data c1 prog).1, (to_data c1 prog).2) = (c1', prog') := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
  cases c1
  cases c2
  dsimp only at hs hc hb
  subst_vars
  rfl

/- HOL4: wc.reg_alg = c.word_to_word_conf.reg_alg ⇒
  to_word_0 asm_conf (c with word_to_word_conf := wc) p =
  (let (c,p) = to_word_0 asm_conf c p in (c with word_to_word_conf := wc,p)) -/
theorem to_word_0_invariant (wc : word_to_word.config) (c : config) (asm_conf : asm_config) (p : List dec) :
    word_to_word.recordtype.config.seldef.reg_alg wc =
        word_to_word.recordtype.config.seldef.reg_alg (config.word_to_word_conf c) →
      to_word_0 asm_conf { c with word_to_word_conf := wc } p =
        let (c, p) := to_word_0 asm_conf c p;
        ({ c with word_to_word_conf := wc }, p) := by
  intro _
  rfl

end backend
