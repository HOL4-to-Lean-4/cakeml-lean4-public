import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Prelude.PredSet
import CakeML.Aux.M11PartD.BviRun

open Classical
noncomputable section
namespace bviProps
open HOL bvi bviSem backend_common

/- HOL4: inc_clock n s = s with clock := s.clock + n -/
def inc_clock {κ φ} (n : Nat) (s : state κ φ) : state κ φ := {s with clock := s.clock + n}
mutual
/- HOL4: (get_code_labels (Var _) = {}) ∧
  (get_code_labels (If e1 e2 e3) = get_code_labels e1 ∪ get_code_labels e2 ∪ get_code_labels e3) ∧
  (get_code_labels (Let es e) = BIGUNION (set (MAP get_code_labels es)) ∪ get_code_labels e) ∧
  (get_code_labels (Raise e) = get_code_labels e) ∧ (get_code_labels (Tick e) = get_code_labels e) ∧
  (get_code_labels (Force loc v) = {loc}) ∧
  (get_code_labels (Call _ d es h) = (case d of NONE => {} | SOME n => {n}) ∪
    (case h of NONE => {} | SOME e => get_code_labels e) ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (Op op es) = closLang$assign_get_code_label op ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (Return es) = BIGUNION (set (MAP get_code_labels es))) ∧
  (get_code_labels (LetCall _ _ d es y) = {d} ∪ get_code_labels y ∪ BIGUNION (set (MAP get_code_labels es))) -/
def get_code_labels : bvi.exp → HOL.set Nat
  | .Var _ => HOL.EMPTY
  | .If e1 e2 e3 => HOL.UNION (get_code_labels e1) (HOL.UNION (get_code_labels e2) (get_code_labels e3))
  | .Let es e => HOL.UNION (get_code_labels_list es) (get_code_labels e)
  | .Raise e | .Tick e => get_code_labels e
  | .Force loc _ => HOL.INSERT loc HOL.EMPTY
  | .Call _ d es h =>
      HOL.UNION (match d with | none => HOL.EMPTY | some n => HOL.INSERT n HOL.EMPTY)
        (HOL.UNION (match h with | none => HOL.EMPTY | some e => get_code_labels e) (get_code_labels_list es))
  | .Op op es => HOL.UNION (closLang.assign_get_code_label op) (get_code_labels_list es)
  | .Return es => get_code_labels_list es
  | .LetCall _ _ d es y => HOL.UNION (HOL.INSERT d HOL.EMPTY) (HOL.UNION (get_code_labels y) (get_code_labels_list es))
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega
def get_code_labels_list : List bvi.exp → HOL.set Nat
  | [] => HOL.EMPTY
  | x :: xs => HOL.UNION (get_code_labels x) (get_code_labels_list xs)
termination_by xs => sizeOf xs
decreasing_by all_goals simp_wf <;> omega
end
/- HOL4: good_code_labels p elabs ⇔
    BIGUNION (set (MAP (get_code_labels o FST o SND o SND) p)) ⊆ set (MAP FST p) ∪ elabs -/
def good_code_labels {α β : Type} (p : List (Nat × α × bvi.exp × β)) (elabs : HOL.set Nat) : Prop :=
  ∀ x, (∃ q ∈ p, get_code_labels q.2.2.1 x) → (∃ q ∈ p, q.1 = x) ∨ elabs x
/- HOL4: adj_orac cc f (s:('a,'ffi) bviSem$state) : ('b,'ffi) bviSem$state =
    <| refs := s.refs; clock := s.clock; global := s.global;
       code := s.code; ffi := s.ffi; compile := cc;
       compile_oracle := (f ## I) o s.compile_oracle;
       arch_width := s.arch_width; ptr_eq_oracle := s.ptr_eq_oracle |> -/
def adj_orac {α β φ} (cc : β → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × β))
    (f : α → β) (s : state α φ) : state β φ :=
  {refs := s.refs, clock := s.clock, arch_width := s.arch_width, global := s.global,
   compile := cc, compile_oracle := fun n => let p := s.compile_oracle n; (f p.1,p.2), code := s.code, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle}
/- HOL4: adj_orac_ok cc f (s:('a,'ffi) bviSem$state) ⇔
    ∀n x y. s.compile_oracle n = (x,y) ⇒
      OPTION_MAP (I ## (I ## f)) (s.compile x y) = cc (f x) y -/
def adj_orac_ok {α β φ} (cc : β → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × β))
    (f : α → β) (s : state α φ) : Prop := ∀ n x y, s.compile_oracle n = (x,y) → Option.map (fun z => (z.1, z.2.1, f z.2.2)) (s.compile x y) = cc (f x) y
/- HOL4: adj_orac_rel cc f (s1:('a,'ffi) bviSem$state) (s2:('b,'ffi) bviSem$state) ⇔
    adj_orac_ok cc f s1 ∧ s2 = adj_orac cc f s1 -/
def adj_orac_rel {α β φ} (cc : β → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × β)) (f : α → β) (s1 : state α φ) (s2 : state β φ) : Prop := adj_orac_ok cc f s1 ∧ s2 = adj_orac cc f s1

section Statements
variable {κ φ : Type}
variable (f : ffi.ffi_state φ) (c c1 : HOL.num_map (Nat × bvi.exp × metadata))
variable (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata))
variable (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × κ))
variable (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k k1 : Nat)

/- HOL4: (initial_state f c co cc pe aw k).code = c ∧
   (initial_state f c co cc pe aw k).ffi = f ∧
   (initial_state f c co cc pe aw k).clock = k ∧
   (initial_state f c co cc pe aw k).arch_width = aw ∧
   (initial_state f c co cc pe aw k).compile = cc ∧
   (initial_state f c co cc pe aw k).compile_oracle = co ∧
   (initial_state f c co cc pe aw k).refs = FEMPTY ∧
   (initial_state f c co cc pe aw k).global = NONE ∧
   (initial_state f c co cc pe aw k).ptr_eq_oracle = pe -/
theorem initial_state_simp :
    (initial_state f c co cc pe aw k).code = c ∧
    (initial_state f c co cc pe aw k).ffi = f ∧
    (initial_state f c co cc pe aw k).clock = k ∧
    (initial_state f c co cc pe aw k).arch_width = aw ∧
    (initial_state f c co cc pe aw k).compile = cc ∧
    (initial_state f c co cc pe aw k).compile_oracle = co ∧
    (initial_state f c co cc pe aw k).refs = FEMPTY ∧
    (initial_state f c co cc pe aw k).global = none ∧
    (initial_state f c co cc pe aw k).ptr_eq_oracle = pe := by
  simp [initial_state]

/- HOL4: initial_state f c co cc pe aw k with clock := k1 = initial_state f c co cc pe aw k1 ∧
   initial_state f c co cc pe aw k with code := c1 = initial_state f c1 co cc pe aw k -/
theorem initial_state_with_simp :
    {initial_state f c co cc pe aw k with clock := k1} = initial_state f c co cc pe aw k1 ∧
    {initial_state f c co cc pe aw k with code := c1} = initial_state f c1 co cc pe aw k := by
  constructor <;> simp [initial_state]
end Statements

section Statements
variable {κ φ : Type}
/- HOL4: bvl_to_bvi (bvi_to_bvl s) s = s -/
theorem bvl_to_bvi_id (s : state κ φ) : bvl_to_bvi (bvi_to_bvl s) s = s := by
  cases s <;> rfl
/- HOL4: bvl_to_bvi (x with refs := y) z = bvl_to_bvi x z with <| refs := y |> -/
theorem bvl_to_bvi_with_refs (x : bvlSem.state κ φ) (y) (z : state κ φ) :
    bvl_to_bvi {x with refs := y} z = {bvl_to_bvi x z with refs := y} := by
  cases x <;> rfl
/- HOL4: bvl_to_bvi (x with clock := y) z = bvl_to_bvi x z with <| clock := y |> -/
theorem bvl_to_bvi_with_clock (x : bvlSem.state κ φ) (y) (z : state κ φ) :
    bvl_to_bvi {x with clock := y} z = {bvl_to_bvi x z with clock := y} := by
  cases x <;> rfl
/- HOL4: bvl_to_bvi (x with ffi := y) z = bvl_to_bvi x z with ffi := y -/
theorem bvl_to_bvi_with_ffi (x : bvlSem.state κ φ) (y) (z : state κ φ) :
    bvl_to_bvi {x with ffi := y} z = {bvl_to_bvi x z with ffi := y} := by
  cases x <;> rfl
/- HOL4: (bvl_to_bvi x y).code = y.code -/
theorem bvl_to_bvi_code (x : bvlSem.state κ φ) (y : state κ φ) : (bvl_to_bvi x y).code = y.code := by rfl
/- HOL4: (bvl_to_bvi x y).clock = x.clock -/
theorem bvl_to_bvi_clock (x : bvlSem.state κ φ) (y : state κ φ) : (bvl_to_bvi x y).clock = x.clock := by rfl
/- HOL4: (bvi_to_bvl x).refs = x.refs -/
theorem bvi_to_bvl_refs (x : state κ φ) : (bvi_to_bvl x).refs = x.refs := by rfl
/- HOL4: (bvi_to_bvl x).code = map (K ARB) x.code -/
theorem bvi_to_bvl_code (x : state κ φ) : (bvi_to_bvl x).code = sptree.map (fun _ => HOL.ARB) x.code := by rfl
/- HOL4: (bvi_to_bvl x).clock = x.clock -/
theorem bvi_to_bvl_clock (x : state κ φ) : (bvi_to_bvl x).clock = x.clock := by rfl
/- HOL4: (bvi_to_bvl x).ffi = x.ffi -/
theorem bvi_to_bvl_ffi (x : state κ φ) : (bvi_to_bvl x).ffi = x.ffi := by rfl
/- HOL4: bvl_to_bvi (bvi_to_bvl x with ffi := f) x = x with ffi := f -/
theorem bvi_to_bvl_to_bvi_with_ffi (x : state κ φ) (f) :
    bvl_to_bvi {bvi_to_bvl x with ffi := f} x = {x with ffi := f} := by
  cases x <;> rfl
/- HOL4: domain (bvi_to_bvl s).code = domain s.code -/
theorem domain_bvi_to_bvl_code (s : state κ φ) : sptree.domain (bvi_to_bvl s).code = sptree.domain s.code := by
  rw [bvi_to_bvl_code]
  induction s.code <;> simp [sptree.domain, sptree.map, *]
/- HOL4: pair_CASE p f ⇔ ∃x y. p = (x,y) ∧ f x y -/
theorem pair_case_elim {α β : Type} (p : α × β) (f : α → β → Prop) :
    (match p with | (x,y) => f x y) ↔ ∃ x y, p = (x,y) ∧ f x y := by
  rcases p with ⟨x,y⟩
  constructor
  · intro h
    exact ⟨x,y,rfl,h⟩
  · rintro ⟨a,b,hp,hf⟩
    cases hp
    exact hf

/- HOL4: (pair_CASE p f ⇔ ∃x y. p = (x,y) ∧ f x y) ∧
  (list_CASE x v f ⇔ x = [] ∧ v ∨ ∃h t. x = h::t ∧ f h t) ∧
  (option_CASE x v f ⇔ x = NONE ∧ v ∨ ∃x'. x = SOME x' ∧ f x') ∧
  (result_CASE x f f0 ⇔ (∃a. x = Rval a ∧ f a) ∨ ∃e. x = Rerr e ∧ f0 e) ∧
  (ffi_result_CASE x f f0 ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l) ∨ ∃f'. x = FFI_final f' ∧ f0 f') -/
theorem case_elim_thms {α β φ : Type}
    (p : α × β) (fp : α → β → Prop)
    (xl : List α) (vl : Prop) (fl : α → List α → Prop)
    (xo : Option α) (vo : Prop) (fo : α → Prop)
    (xr : semanticPrimitives.result α β) (fr : α → Prop) (ferr : semanticPrimitives.error_result β → Prop)
    (xf : ffi.ffi_result φ) (ff : ffi.ffi_state φ → List word8 → Prop) (ffinal : ffi.final_event → Prop) :
    ((match p with | (x,y) => fp x y) ↔ ∃ x y, p = (x,y) ∧ fp x y) ∧
    (list_CASE xl vl fl ↔ xl = [] ∧ vl ∨ ∃ h t, xl = h :: t ∧ fl h t) ∧
    (option_CASE xo vo fo ↔ xo = none ∧ vo ∨ ∃ x, xo = some x ∧ fo x) ∧
    (semanticPrimitives.result_CASE xr fr ferr ↔
      (∃ a, xr = semanticPrimitives.Rval a ∧ fr a) ∨ ∃ e, xr = semanticPrimitives.Rerr e ∧ ferr e) ∧
    (ffi.ffi_result_CASE xf ff ffinal ↔
      (∃ f l, xf = ffi.FFI_return f l ∧ ff f l) ∨ ∃ f, xf = ffi.FFI_final f ∧ ffinal f) := by
  constructor
  · exact pair_case_elim p fp
  · constructor
    · cases xl with
      | nil => simp [list_CASE]
      | cons h t =>
          constructor
          · intro hf
            exact Or.inr ⟨h,t,rfl,hf⟩
          · rintro (⟨hnil,hv⟩ | ⟨a,b,heq,hf⟩)
            · simp at hnil
            · cases heq
              exact hf
    · constructor
      · cases xo <;> simp [option_CASE]
      · constructor
        · cases xr <;> simp [semanticPrimitives.result_CASE]
        · cases xf with
          | FFI_return f l =>
              constructor
              · intro hf
                exact Or.inl ⟨f,l,rfl,hf⟩
              · rintro (⟨g,ls,heq,hg⟩ | ⟨g,heq,hg⟩)
                · cases heq
                  exact hg
                · cases heq
          | FFI_final f =>
              constructor
              · intro hf
                exact Or.inr ⟨f,rfl,hf⟩
              · rintro (⟨g,ls,heq,hg⟩ | ⟨g,heq,hg⟩)
                · cases heq
                · cases heq
                  exact hg

/- HOL4: (exp_CASE x f f0 f1 f2 f3 f4 f5 f6 f7 f8 = v ⇔
   (∃n. x = Var n ∧ f n = v) ∨ (∃e e0 e1. x = If e e0 e1 ∧ f0 e e0 e1 = v) ∨ (∃l e. x = Let l e ∧ f1 l e = v) ∨
   (∃e. x = Raise e ∧ f2 e = v) ∨ (∃e. x = Tick e ∧ f3 e = v) ∨ (∃n o0 l o'. x = Call n o0 l o' ∧ f4 n o0 l o' = v) ∨
   (∃n n0. x = Force n n0 ∧ f5 n n0 = v) ∨ (∃o' l. x = Op o' l ∧ f6 o' l = v) ∨
   (∃n1 n0 n l e. x = LetCall n1 n0 n l e ∧ f7 n1 n0 n l e = v) ∨ ∃l. x = Return l ∧ f8 l = v) ∧
  (exn_or_ret_CASE x f f0 = v ⇔ (∃v'. x = Exn v' ∧ f v' = v) ∨ ∃l. x = Ret l ∧ f0 l = v) ∧
  ((if x then t1 else t2) = v ⇔ (x ⇔ T) ∧ t1 = v ∨ (x ⇔ F) ∧ t2 = v) ∧
  (pair_CASE p f = v ⇔ ∃x y. p = (x,y) ∧ f x y = v) ∧
  (cmp_result_CASE x f v = v' ⇔ (∃i. x = Cmp_val i ∧ f i = v') ∨ x = Cmp_type_error ∧ v = v') ∧
  (const_part_CASE x f f0 f1 f2 = v ⇔
   (∃n l. x = Con n l ∧ f n l = v) ∨ (∃i. x = Int i ∧ f0 i = v) ∨ (∃m. x = Str m ∧ f1 m = v) ∨ ∃c. x = W64 c ∧ f2 c = v) ∧
  ((case x of W8 => v0 | W64 => v1) = v ⇔ x = W8 ∧ v0 = v ∨ x = W64 ∧ v1 = v) ∧
  (result_CASE x f f0 = v ⇔ (∃a. x = Rval a ∧ f a = v) ∨ ∃e. x = Rerr e ∧ f0 e = v) ∧
  (error_result_CASE x f f0 = v ⇔ (∃a. x = Rraise a ∧ f a = v) ∨ ∃a. x = Rabort a ∧ f0 a = v) ∧
  (v_CASE x f f0 f1 f2 f3 = v ⇔
   (∃i. x = Number i ∧ f i = v) ∨ (∃c. x = Word64 c ∧ f0 c = v) ∨ (∃n l. x = Block n l ∧ f1 n l = v) ∨
   (∃n. x = CodePtr n ∧ f2 n = v) ∨ ∃b n. x = RefPtr b n ∧ f3 b n = v) ∧
  (ref_CASE x f f0 f1 f2 = v ⇔
   (∃l. x = ValueArray l ∧ f l = v) ∨ (∃b l. x = ByteArray b l ∧ f0 b l = v) ∨ (∃t a. x = Thunk t a ∧ f1 t a = v) ∨
   ∃n b l a l0. x = MutBlock n b l a l0 ∧ f2 n b l a l0 = v) ∧
  (option_CASE x v f = v' ⇔ x = NONE ∧ v = v' ∨ ∃a. x = SOME a ∧ f a = v') ∧
  (list_CASE x v f = v' ⇔ x = [] ∧ v = v' ∨ ∃a l. x = a::l ∧ f a l = v') ∧
  (sum_CASE x f f1 = v ⇔ (∃x'. x = INL x' ∧ f x' = v) ∨ ∃y. x = INR y ∧ f1 y = v) ∧
  (op_CASE x f f0 f1 f2 f3 f4 f5 v f6 = v' ⇔
   (∃n. x = Label n ∧ f n = v') ∨ (∃m. x = FFI m ∧ f0 m = v') ∨ (∃i. x = IntOp i ∧ f1 i = v') ∨
   (∃w. x = WordOp w ∧ f2 w = v') ∨ (∃b. x = BlockOp b ∧ f3 b = v') ∨ (∃g. x = GlobOp g ∧ f4 g = v') ∨
   (∃m. x = MemOp m ∧ f5 m = v') ∨ x = Install ∧ v = v' ∨ ∃t. x = ThunkOp t ∧ f6 t = v') ∧
  (mem_op_CASE x v v0 v1 v2 v3 f v4 f0 v5 v6 v7 v8 v9 f1 f2 v10 v11 v12 v13 f3 v14 v15 v16 f4 f5 v17 v18 v19 = v' ⇔
   x = Ref ∧ v = v' ∨ x = Update ∧ v0 = v' ∨ x = El ∧ v1 = v' ∨ x = Length ∧ v2 = v' ∨ x = LengthByte ∧ v3 = v' ∨
   (∃b. x = RefByte b ∧ f b = v') ∨ x = RefArray ∧ v4 = v' ∨ (∃b. x = ScanByte b ∧ f0 b = v') ∨
   x = DerefByte ∧ v5 = v' ∨ x = UpdateByte ∧ v6 = v' ∨ x = DerefBit ∧ v7 = v' ∨ x = UpdateBit ∧ v8 = v' ∨
   x = ConcatByteVec ∧ v9 = v' ∨ (∃b. x = CopyWord b ∧ f1 b = v') ∨ (∃b. x = CopyByte b ∧ f2 b = v') ∨
   x = FromListByte ∧ v10 = v' ∨ x = ToListByte ∧ v11 = v' ∨ x = LengthByteVec ∧ v12 = v' ∨
   x = DerefByteVec ∧ v13 = v' ∨ (∃b o'. x = StringCmp b o' ∧ f3 b o' = v') ∨ x = XorByte ∧ v14 = v' ∨
   x = BoundsCheckArray ∧ v15 = v' ∨ x = BoundsCheckBit ∧ v16 = v' ∨ (∃b. x = BoundsCheckByte b ∧ f4 b = v') ∨
   (∃n n0. x = MutCons n n0 ∧ f5 n n0 = v') ∨ x = UpdateCons ∧ v17 = v' ∨ x = FinaliseCons ∧ v18 = v' ∨
   x = ConfigGC ∧ v19 = v') ∧
  (int_op_CASE x f v v0 v1 v2 v3 v4 v5 v6 v7 f0 f1 = v' ⇔
   (∃i. x = Const i ∧ f i = v') ∨ x = Add ∧ v = v' ∨ x = Sub ∧ v0 = v' ∨ x = Mult ∧ v1 = v' ∨ x = Div ∧ v2 = v' ∨
   x = Mod ∧ v3 = v' ∨ x = Less ∧ v4 = v' ∨ x = LessEq ∧ v5 = v' ∨ x = Greater ∧ v6 = v' ∨ x = GreaterEq ∧ v7 = v' ∨
   (∃b. x = IsSmallnum b ∧ f0 b = v') ∨ ∃s. x = Smallnum s ∧ f1 s = v') ∧
  (word_op_CASE x f f0 f1 f2 v v0 f3 f4 f5 f6 f7 = v' ⇔
   (∃w o'. x = WordOpw w o' ∧ f w o' = v') ∨ (∃w s n. x = WordShift w s n ∧ f0 w s n = v') ∨
   (∃w s. x = WordShiftVar w s ∧ f1 w s = v') ∨ (∃w t. x = WordTest w t ∧ f2 w t = v') ∨ x = WordFromInt ∧ v = v' ∨
   x = WordToInt ∧ v0 = v' ∨ (∃b. x = WordFromWord b ∧ f3 b = v') ∨ (∃f'. x = FP_cmp f' ∧ f4 f' = v') ∨
   (∃f'. x = FP_uop f' ∧ f5 f' = v') ∨ (∃f'. x = FP_bop f' ∧ f6 f' = v') ∨ ∃f'. x = FP_top f' ∧ f7 f' = v') ∧
  (block_op_CASE x f f0 f1 f2 f3 v f4 v0 v1 f5 f6 v2 f7 v3 v4 v5 f8 f9 = v' ⇔
   (∃n. x = Cons n ∧ f n = v') ∨ (∃n. x = ElemAt n ∧ f0 n = v') ∨ (∃n n0. x = TagLenEq n n0 ∧ f1 n n0 = v') ∨
   (∃n. x = LenEq n ∧ f2 n = v') ∨ (∃n. x = TagEq n ∧ f3 n = v') ∨ x = LengthBlock ∧ v = v' ∨
   (∃t. x = BoolTest t ∧ f4 t = v') ∨ x = BoolNot ∧ v0 = v' ∨ x = BoundsCheckBlock ∧ v1 = v' ∨
   (∃n. x = ConsExtend n ∧ f5 n = v') ∨ (∃n. x = FromList n ∧ f6 n = v') ∨ x = ListAppend ∧ v2 = v' ∨
   (∃c. x = Constant c ∧ f7 c = v') ∨ x = Equal ∧ v3 = v' ∨ x = PolyCompare ∧ v4 = v' ∨ x = PtrEqual ∧ v5 = v' ∨
   (∃c. x = EqualConst c ∧ f8 c = v') ∨ ∃l. x = Build l ∧ f9 l = v') ∧
  (glob_op_CASE x f f0 v v0 v1 = v' ⇔
   (∃n. x = Global n ∧ f n = v') ∨ (∃n. x = SetGlobal n ∧ f0 n = v') ∨ x = AllocGlobal ∧ v = v' ∨
   x = GlobalsPtr ∧ v0 = v' ∨ x = SetGlobalsPtr ∧ v1 = v') ∧
  (ffi_result_CASE x f f0 = v ⇔ (∃f' l. x = FFI_return f' l ∧ f f' l = v) ∨ ∃f'. x = FFI_final f' ∧ f0 f' = v) -/
theorem case_eq_thms {α β γ φ : Type} :
    ∀ (xe : bvi.exp) (fe1 : bvi.exp → bvi.exp → bvi.exp → α)
      (fe2 : List bvi.exp → bvi.exp → α) (fe3 fe4 : bvi.exp → α)
      (fe5 : Nat → Option Nat → List bvi.exp → Option bvi.exp → α)
      (fe7 : closLang.op → List bvi.exp → α)
      (fe8 : Nat → Nat → Nat → List bvi.exp → bvi.exp → α) (fe9 : List bvi.exp → α)
      (xr : bviSem.exn_or_ret) (fr : bvlSem.v → α) (frr : List bvlSem.v → α)
      (x0 : Prop) (t1α : α) (t2α : α) (vα : α) (p : α × β)
      (vγ : γ) (x2 : semanticPrimitives.cmp_result) (v'α : α) (x3 : closLang.const_part) (x4 : ast.word_size)
      (v0α : α) (v1α : α) (x5 : semanticPrimitives.result α β) (x6 : semanticPrimitives.error_result α) (vβ : β)
      (x7 : bvlSem.v) (x8 : bvlSem.ref α) (x9 : Option α) (v'β : β) (x10 : List α)
      (x11 : Sum α β) (x12 : closLang.op) (x13 : closLang.mem_op) (v2α : α) (v3α : α)
      (v4α : α) (v5α : α) (v6α : α) (v7α : α) (v8α : α)
      (v9α : α) (v10α : α) (v11α : α) (v12α : α) (v13α : α)
      (v14α : α) (v15α : α) (v16α : α) (v17α : α) (v18α : α)
      (v19α : α) (x14 : closLang.int_op) (x15 : closLang.word_op) (x16 : closLang.block_op) (x17 : closLang.glob_op)
      (x18 : ffi.ffi_result φ)
      f_pair (f_int : Int → α) f_con f0_int f1_str f2_w64 (f_value : α → γ) (f0_err : semanticPrimitives.error_result β → γ) (f_raise : α → β) (f0_abort : semanticPrimitives.abort → β)
      f0_word f1_block f2_code f3_ptr f_array f0_bytes f1_thunk f2_mut f_cons f1_right
      f_nat f0_ffi f1_intop f2_wordop f3_blockop f4_globop f5_memop f6_thunkop f_bool f0_bool
      f1_bool f2_bool f3_cmp f4_bool f5_mut f1_small f_wordopw f0_shift f1_shiftvar f2_test
      f3_bool f4_fpc f5_fpu f6_fpb f7_fpt f0_nat f1_tag f2_nat f3_nat f4_test
      f5_nat f6_nat f7_const f8_part f9_build (f_return : ffi.ffi_state φ → List word8 → α) (f0_final : ffi.final_event → α),
    (bvi.exp_CASE xe f_nat fe1 fe2 fe3 fe4 fe5 f5_mut fe7 fe8 fe9 = vα ↔
      (∃ n, xe = .Var n ∧ f_nat n = vα) ∨
      (∃ e e0 e1, xe = .If e e0 e1 ∧ fe1 e e0 e1 = vα) ∨
      (∃ l e, xe = .Let l e ∧ fe2 l e = vα) ∨
      (∃ e, xe = .Raise e ∧ fe3 e = vα) ∨
      (∃ e, xe = .Tick e ∧ fe4 e = vα) ∨
      (∃ n n0 l o, xe = .Call n n0 l o ∧ fe5 n n0 l o = vα) ∨
      (∃ n n0, xe = .Force n n0 ∧ f5_mut n n0 = vα) ∨
      (∃ o l, xe = .Op o l ∧ fe7 o l = vα) ∨
      (∃ n1 n0 n l e, xe = .LetCall n1 n0 n l e ∧ fe8 n1 n0 n l e = vα) ∨
      ∃ l, xe = .Return l ∧ fe9 l = vα) ∧
    (bviSem.exn_or_ret_CASE xr fr frr = vα ↔
      (∃ v, xr = .Exn v ∧ fr v = vα) ∨ ∃ l, xr = .Ret l ∧ frr l = vα) ∧
    ((if x0 then t1α else t2α) = vα ↔ (x0 ↔ True) ∧ t1α = vα ∨ (x0 ↔ False) ∧ t2α = vα) ∧
    (pair_CASE p f_pair = vγ ↔ ∃ x y, p = (x,y) ∧ f_pair x y = vγ) ∧
    ((match x2 with | .Cmp_val i => f_int i | .Cmp_type_error => vα) = v'α ↔ (∃ i, x2 = .Cmp_val i ∧ f_int i = v'α) ∨ x2 = .Cmp_type_error ∧ vα = v'α) ∧
    (closLang.const_part_CASE x3 f_con f0_int f1_str f2_w64 = vα ↔
      (∃ n l, x3 = .Con n l ∧ f_con n l = vα) ∨ (∃ i, x3 = .Int i ∧ f0_int i = vα) ∨ (∃ m, x3 = .Str m ∧ f1_str m = vα) ∨ ∃ c, x3 = .W64 c ∧ f2_w64 c = vα) ∧
    ((match x4 with | .W8 => v0α | .W64 => v1α) = vα ↔ x4 = .W8 ∧ v0α = vα ∨ x4 = .W64 ∧ v1α = vα) ∧
    ((match x5 with | .Rval a => f_value a | .Rerr e => f0_err e) = vγ ↔ (∃ a, x5 = .Rval a ∧ f_value a = vγ) ∨ ∃ e, x5 = .Rerr e ∧ f0_err e = vγ) ∧
    ((match x6 with | .Rraise a => f_raise a | .Rabort a => f0_abort a) = vβ ↔ (∃ a, x6 = .Rraise a ∧ f_raise a = vβ) ∨ ∃ a, x6 = .Rabort a ∧ f0_abort a = vβ) ∧
    (bvlSem.v_CASE x7 f_int f0_word f1_block f2_code f3_ptr = vα ↔
      (∃ i, x7 = .Number i ∧ f_int i = vα) ∨ (∃ c, x7 = .Word64 c ∧ f0_word c = vα) ∨ (∃ n l, x7 = .Block n l ∧ f1_block n l = vα) ∨
      (∃ n, x7 = .CodePtr n ∧ f2_code n = vα) ∨ ∃ b n, x7 = .RefPtr b n ∧ f3_ptr b n = vα) ∧
    (bvlSem.ref_CASE x8 f_array f0_bytes f1_thunk f2_mut = vβ ↔
      (∃ l, x8 = .ValueArray l ∧ f_array l = vβ) ∨ (∃ b l, x8 = .ByteArray b l ∧ f0_bytes b l = vβ) ∨ (∃ t a, x8 = .Thunk t a ∧ f1_thunk t a = vβ) ∨
      ∃ n b l a l0, x8 = .MutBlock n b l a l0 ∧ f2_mut n b l a l0 = vβ) ∧
    (option_CASE x9 vβ f_raise = v'β ↔ x9 = none ∧ vβ = v'β ∨ ∃ a, x9 = some a ∧ f_raise a = v'β) ∧
    (list_CASE x10 vβ f_cons = v'β ↔ x10 = [] ∧ vβ = v'β ∨ ∃ a l, x10 = a::l ∧ f_cons a l = v'β) ∧
    (sum_CASE x11 f_value f1_right = vγ ↔ (∃ x', x11 = Sum.inl x' ∧ f_value x' = vγ) ∨ ∃ y, x11 = Sum.inr y ∧ f1_right y = vγ) ∧
    (closLang.op_CASE x12 f_nat f0_ffi f1_intop f2_wordop f3_blockop f4_globop f5_memop vα f6_thunkop = v'α ↔
      (∃ n, x12 = .Label n ∧ f_nat n = v'α) ∨ (∃ m, x12 = .FFI m ∧ f0_ffi m = v'α) ∨ (∃ i, x12 = .IntOp i ∧ f1_intop i = v'α) ∨
      (∃ w, x12 = .WordOp w ∧ f2_wordop w = v'α) ∨ (∃ b, x12 = .BlockOp b ∧ f3_blockop b = v'α) ∨ (∃ g, x12 = .GlobOp g ∧ f4_globop g = v'α) ∨
      (∃ m, x12 = .MemOp m ∧ f5_memop m = v'α) ∨ x12 = .Install ∧ vα = v'α ∨ ∃ t, x12 = .ThunkOp t ∧ f6_thunkop t = v'α) ∧
    (closLang.mem_op_CASE x13 vα v0α v1α v2α v3α f_bool v4α f0_bool v5α v6α v7α v8α v9α f1_bool f2_bool v10α v11α v12α v13α f3_cmp v14α v15α v16α f4_bool f5_mut v17α v18α v19α = v'α ↔
      x13 = .Ref ∧ vα = v'α ∨ x13 = .Update ∧ v0α = v'α ∨ x13 = .El ∧ v1α = v'α ∨ x13 = .Length ∧ v2α = v'α ∨ x13 = .LengthByte ∧ v3α = v'α ∨
      (∃ b, x13 = .RefByte b ∧ f_bool b = v'α) ∨ x13 = .RefArray ∧ v4α = v'α ∨ (∃ b, x13 = .ScanByte b ∧ f0_bool b = v'α) ∨
      x13 = .DerefByte ∧ v5α = v'α ∨ x13 = .UpdateByte ∧ v6α = v'α ∨ x13 = .DerefBit ∧ v7α = v'α ∨ x13 = .UpdateBit ∧ v8α = v'α ∨
      x13 = .ConcatByteVec ∧ v9α = v'α ∨ (∃ b, x13 = .CopyWord b ∧ f1_bool b = v'α) ∨ (∃ b, x13 = .CopyByte b ∧ f2_bool b = v'α) ∨
      x13 = .FromListByte ∧ v10α = v'α ∨ x13 = .ToListByte ∧ v11α = v'α ∨ x13 = .LengthByteVec ∧ v12α = v'α ∨
      x13 = .DerefByteVec ∧ v13α = v'α ∨ (∃ b o', x13 = .StringCmp b o' ∧ f3_cmp b o' = v'α) ∨ x13 = .XorByte ∧ v14α = v'α ∨
      x13 = .BoundsCheckArray ∧ v15α = v'α ∨ x13 = .BoundsCheckBit ∧ v16α = v'α ∨ (∃ b, x13 = .BoundsCheckByte b ∧ f4_bool b = v'α) ∨
      (∃ n n0, x13 = .MutCons n n0 ∧ f5_mut n n0 = v'α) ∨ x13 = .UpdateCons ∧ v17α = v'α ∨ x13 = .FinaliseCons ∧ v18α = v'α ∨
      x13 = .ConfigGC ∧ v19α = v'α) ∧
    (closLang.int_op_CASE x14 f_int vα v0α v1α v2α v3α v4α v5α v6α v7α f0_bool f1_small = v'α ↔
      (∃ i, x14 = .Const i ∧ f_int i = v'α) ∨ x14 = .Add ∧ vα = v'α ∨ x14 = .Sub ∧ v0α = v'α ∨ x14 = .Mult ∧ v1α = v'α ∨ x14 = .Div ∧ v2α = v'α ∨
      x14 = .Mod ∧ v3α = v'α ∨ x14 = .Less ∧ v4α = v'α ∨ x14 = .LessEq ∧ v5α = v'α ∨ x14 = .Greater ∧ v6α = v'α ∨ x14 = .GreaterEq ∧ v7α = v'α ∨
      (∃ b, x14 = .IsSmallnum b ∧ f0_bool b = v'α) ∨ ∃ s, x14 = .Smallnum s ∧ f1_small s = v'α) ∧
    (closLang.word_op_CASE x15 f_wordopw f0_shift f1_shiftvar f2_test vα v0α f3_bool f4_fpc f5_fpu f6_fpb f7_fpt = v'α ↔
      (∃ w o', x15 = .WordOpw w o' ∧ f_wordopw w o' = v'α) ∨ (∃ w s n, x15 = .WordShift w s n ∧ f0_shift w s n = v'α) ∨
      (∃ w s, x15 = .WordShiftVar w s ∧ f1_shiftvar w s = v'α) ∨ (∃ w t, x15 = .WordTest w t ∧ f2_test w t = v'α) ∨ x15 = .WordFromInt ∧ vα = v'α ∨
      x15 = .WordToInt ∧ v0α = v'α ∨ (∃ b, x15 = .WordFromWord b ∧ f3_bool b = v'α) ∨ (∃ f', x15 = .FP_cmp f' ∧ f4_fpc f' = v'α) ∨
      (∃ f', x15 = .FP_uop f' ∧ f5_fpu f' = v'α) ∨ (∃ f', x15 = .FP_bop f' ∧ f6_fpb f' = v'α) ∨ ∃ f', x15 = .FP_top f' ∧ f7_fpt f' = v'α) ∧
    (closLang.block_op_CASE x16 f_nat f0_nat f1_tag f2_nat f3_nat vα f4_test v0α v1α f5_nat f6_nat v2α f7_const v3α v4α v5α f8_part f9_build = v'α ↔
      (∃ n, x16 = .Cons n ∧ f_nat n = v'α) ∨ (∃ n, x16 = .ElemAt n ∧ f0_nat n = v'α) ∨ (∃ n n0, x16 = .TagLenEq n n0 ∧ f1_tag n n0 = v'α) ∨
      (∃ n, x16 = .LenEq n ∧ f2_nat n = v'α) ∨ (∃ n, x16 = .TagEq n ∧ f3_nat n = v'α) ∨ x16 = .LengthBlock ∧ vα = v'α ∨
      (∃ t, x16 = .BoolTest t ∧ f4_test t = v'α) ∨ x16 = .BoolNot ∧ v0α = v'α ∨ x16 = .BoundsCheckBlock ∧ v1α = v'α ∨
      (∃ n, x16 = .ConsExtend n ∧ f5_nat n = v'α) ∨ (∃ n, x16 = .FromList n ∧ f6_nat n = v'α) ∨ x16 = .ListAppend ∧ v2α = v'α ∨
      (∃ c, x16 = .Constant c ∧ f7_const c = v'α) ∨ x16 = .Equal ∧ v3α = v'α ∨ x16 = .PolyCompare ∧ v4α = v'α ∨ x16 = .PtrEqual ∧ v5α = v'α ∨
      (∃ c, x16 = .EqualConst c ∧ f8_part c = v'α) ∨ ∃ l, x16 = .Build l ∧ f9_build l = v'α) ∧
    (closLang.glob_op_CASE x17 f_nat f0_nat vα v0α v1α = v'α ↔
      (∃ n, x17 = .Global n ∧ f_nat n = v'α) ∨ (∃ n, x17 = .SetGlobal n ∧ f0_nat n = v'α) ∨ x17 = .AllocGlobal ∧ vα = v'α ∨
      x17 = .GlobalsPtr ∧ v0α = v'α ∨ x17 = .SetGlobalsPtr ∧ v1α = v'α) ∧
    ((match x18 with | .FFI_return a b => f_return a b | .FFI_final a => f0_final a) = vα ↔ (∃ f' l, x18 = .FFI_return f' l ∧ f_return f' l = vα) ∨ ∃ f', x18 = .FFI_final f' ∧ f0_final f' = vα) := by
  intros
  repeat' apply And.intro
  case left => cases ‹bvi.exp› <;> simp [bvi.exp_CASE, and_assoc, -eq_iff_iff]
  case right.left => cases ‹bviSem.exn_or_ret› <;> simp [bviSem.exn_or_ret_CASE, and_assoc, -eq_iff_iff]
  case right.right.left => by_cases h : ‹Prop› <;> simp [h]
  case right.right.right.left => cases ‹α × β› <;> simp [pair_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.left => cases ‹semanticPrimitives.cmp_result› <;> simp [and_assoc, -eq_iff_iff]
  case right.right.right.right.right.left => cases ‹closLang.const_part› <;> simp [closLang.const_part_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.right.right.left => cases ‹ast.word_size› <;> simp
  case right.right.right.right.right.right.right.left => cases ‹semanticPrimitives.result α β› <;> simp
  case right.right.right.right.right.right.right.right.left => cases ‹semanticPrimitives.error_result α› <;> simp
  case right.right.right.right.right.right.right.right.right.left => cases ‹bvlSem.v› <;> simp [bvlSem.v_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.left => cases ‹bvlSem.ref α› <;> simp [bvlSem.ref_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.left => cases ‹Option α› <;> simp [option_CASE, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹List α› <;> simp [list_CASE, and_assoc, and_left_comm, and_comm, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹Sum α β› <;> simp [sum_CASE, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹closLang.op› <;> simp [closLang.op_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹closLang.mem_op› <;> simp [closLang.mem_op_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹closLang.int_op› <;> simp [closLang.int_op_CASE, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left =>
    cases ‹closLang.word_op› <;> simp [closLang.word_op_CASE, and_assoc, and_left_comm, and_comm, -eq_iff_iff]
    all_goals grind
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹closLang.block_op› <;> simp [closLang.block_op_CASE, and_assoc, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left => cases ‹closLang.glob_op› <;> simp [closLang.glob_op_CASE, -eq_iff_iff]
  case right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right => cases ‹ffi.ffi_result φ› <;> simp [and_assoc, -eq_iff_iff]

/- HOL4: !xs s env. case evaluate (xs,s,env) of
    (Rval res,s1) => (LENGTH xs = LENGTH res) | _ => T -/
theorem evaluate_LENGTH : ∀ xs env (s : state κ φ),
    match evaluate (xs,env,s) with | (.Rval res,_) => xs.length = res.length | _ => True := by
  intro xs env s
  rcases h : evaluate (xs,env,s) with ⟨r,t⟩
  cases r with
  | Rval v => exact Aux.M11PartD.evalLength _ _ _ _ _ h
  | Rerr e => trivial
/- HOL4: (evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res) -/
theorem evaluate_IMP_LENGTH (xs env res) (s s1 : state κ φ) :
    evaluate (xs,env,s) = (semanticPrimitives.Rval res,s1) → xs.length = res.length := by
  intro h
  have hh := evaluate_LENGTH xs env s
  rw [h] at hh
  exact hh
/- HOL4: (evaluate ([x],env,s1) = (Rval vs,s2)) ==> ?w. vs = [w] -/
theorem evaluate_SING_IMP (x env vs) (s1 s2 : state κ φ) :
    evaluate ([x],env,s1) = (semanticPrimitives.Rval vs,s2) → ∃ w, vs = [w] := by
  intro h
  have hl := evaluate_IMP_LENGTH [x] env vs s1 s2 h
  cases vs with
  | nil => simp at hl
  | cons w ws =>
      cases ws with
      | nil => exact ⟨w,rfl⟩
      | cons w' ws' => simp at hl
/- HOL4: evaluate (x::xs,env,s) =
      case evaluate ([x],env,s) of
      | (Rval v,s2) =>
         (case evaluate (xs,env,s2) of
          | (Rval vs,s1) => (Rval (HD v::vs),s1)
          | t => t)
      | t => t -/
theorem evaluate_CONS (x xs env) (s : state κ φ) : evaluate (x::xs,env,s) =
    match evaluate ([x],env,s) with
    | (.Rval v,s2) => match evaluate (xs,env,s2) with
      | (.Rval vs,s1) => (semanticPrimitives.Rval (HD v::vs),s1)
      | t => t
    | t => t := by
  cases xs with
  | cons y ys =>
    have hc := (evaluate_def (κ := κ) (φ := φ)).2.1 y ys x s env
    rw [hc]
    rfl
  | nil =>
    cases he : evaluate ([x],env,s) with
    | mk res s1 =>
      cases res with
      | Rval vs =>
        have hl := evaluate_LENGTH [x] env s
        rw [he] at hl
        cases vs with
        | nil => simp at hl
        | cons v vs =>
          cases vs with
          | nil =>
            have hnil := (evaluate_def (κ := κ) (φ := φ)).1 s1 env
            simp [he, hnil, HD]
          | cons v2 vs => simp at hl
      | Rerr e => simp [he]
/- HOL4: !xs env s x.
      evaluate (SNOC x xs,env,s) =
      case evaluate (xs,env,s) of
      | (Rval vs,s2) =>
         (case evaluate ([x],env,s2) of
          | (Rval v,s1) => (Rval (vs ++ v),s1)
          | t => t)
      | t => t -/
theorem evaluate_SNOC : ∀ xs env (s : state κ φ) x, evaluate (xs ++ [x],env,s) =
    match evaluate (xs,env,s) with
    | (.Rval vs,s2) => match evaluate ([x],env,s2) with
      | (.Rval v,s1) => (semanticPrimitives.Rval (vs ++ v),s1)
      | t => t
    | t => t := by
  intro xs env s y
  induction xs generalizing s with
  | nil =>
      simp only [List.nil_append]
      rw [evaluate]
      cases h : evaluate ([y],env,s) with
      | mk r t => cases r <;> simp [h]
  | cons a xs ih =>
      rw [List.cons_append, evaluate_CONS, evaluate_CONS a xs]
      cases h : evaluate ([a],env,s) with
      | mk r t =>
        cases r <;> simp only
        rw [ih]
        cases h' : evaluate (xs,env,t) with
        | mk r u =>
          cases r <;> simp only
          cases h'' : evaluate ([y],env,u) with
          | mk r w => cases r <;> simp [h'']
/- HOL4: !xs env s ys.
      evaluate (xs ++ ys,env,s) =
      case evaluate (xs,env,s) of
        (Rval vs,s2) =>
          (case evaluate (ys,env,s2) of
             (Rval ws,s1) => (Rval (vs ++ ws),s1)
           | res => res)
      | res => res -/
theorem evaluate_APPEND : ∀ xs env (s : state κ φ) ys, evaluate (xs ++ ys,env,s) =
    match evaluate (xs,env,s) with
    | (.Rval vs,s2) => match evaluate (ys,env,s2) with
      | (.Rval ws,s1) => (semanticPrimitives.Rval (vs ++ ws),s1)
      | res => res
    | res => res := by
  intro xs env s ys
  induction xs generalizing s with
  | nil =>
      rw [List.nil_append, evaluate]
      cases h : evaluate (ys,env,s) with
      | mk r t => cases r <;> simp [h]
  | cons a xs ih =>
      rw [List.cons_append, evaluate_CONS, evaluate_CONS a xs]
      cases h : evaluate ([a],env,s) with
      | mk r t =>
        cases r <;> simp only
        rw [ih]
        cases h' : evaluate (xs,env,t) with
        | mk r u =>
          cases r <;> simp only
          cases h'' : evaluate (ys,env,u) with
          | mk r w => cases r <;> simp [h'']
/- HOL4: !s. inc_clock 0 s = s -/
theorem inc_clock_ZERO : ∀ s : state κ φ, inc_clock 0 s = s := by
  intro s
  cases s <;> simp [inc_clock]
/- HOL4: inc_clock n (inc_clock m s) = inc_clock (n+m) s -/
theorem inc_clock_ADD (n m) (s : state κ φ) : inc_clock n (inc_clock m s) = inc_clock (n+m) s := by
  cases s <;> simp [inc_clock, Nat.add_assoc, Nat.add_comm m n]
/- HOL4: (inc_clock n s).refs = s.refs -/
theorem inc_clock_refs (n) (s : state κ φ) : (inc_clock n s).refs = s.refs := by rfl
/- HOL4: (inc_clock n s).code = s.code -/
theorem inc_clock_code (n) (s : state κ φ) : (inc_clock n s).code = s.code := by rfl
/- HOL4: (inc_clock n s).global = s.global -/
theorem inc_clock_global (n) (s : state κ φ) : (inc_clock n s).global = s.global := by rfl
/- HOL4: (inc_clock n s).ffi = s.ffi -/
theorem inc_clock_ffi (n) (s : state κ φ) : (inc_clock n s).ffi = s.ffi := by rfl
/- HOL4: (inc_clock n s).clock = s.clock + n -/
theorem inc_clock_clock (n) (s : state κ φ) : (inc_clock n s).clock = s.clock + n := by rfl
/- HOL4: (dec_clock n s).global = s.global -/
theorem dec_clock_global (n) (s : state κ φ) : (dec_clock n s).global = s.global := by rfl
/- HOL4: (dec_clock n s).ffi = s.ffi -/
theorem dec_clock_ffi (n) (s : state κ φ) : (dec_clock n s).ffi = s.ffi := by rfl
/- HOL4: (dec_clock n s).refs = s.refs -/
theorem dec_clock_refs (n) (s : state κ φ) : (dec_clock n s).refs = s.refs := by rfl
/- HOL4: bviSem$dec_clock n (s with code := c) = dec_clock n s with code := c -/
theorem dec_clock_with_code (n c) (s : state κ φ) :
    dec_clock n {s with code := c} = {dec_clock n s with code := c} := by
  cases s <;> rfl
/- HOL4: (dec_clock n s).code = s.code -/
theorem dec_clock_code (n) (s : state κ φ) : (dec_clock n s).code = s.code := by rfl
/- HOL4: ¬(t1.clock < ticks + 1) ==>
    (dec_clock (ticks + 1) (inc_clock c t1) = inc_clock c (dec_clock (ticks + 1) t1)) -/
theorem dec_clock_inv_clock (ticks c) (t1 : state κ φ) : ¬(t1.clock < ticks + 1) →
    dec_clock (ticks + 1) (inc_clock c t1) = inc_clock c (dec_clock (ticks + 1) t1) := by
  cases t1 with
  | mk refs clock aw glob comp oracle code ffi pe =>
      simp only [dec_clock, inc_clock]
      intro h
      congr 1
      omega
/- HOL4: t1.clock <> 0 ==>
    (dec_clock 1 (inc_clock c t1) = inc_clock c (dec_clock 1 t1)) -/
theorem dec_clock_inv_clock1 (c) (t1 : state κ φ) : t1.clock ≠ 0 →
    dec_clock 1 (inc_clock c t1) = inc_clock c (dec_clock 1 t1) := by
  cases t1 with
  | mk refs clock aw glob comp oracle code ffi pe =>
      simp only [dec_clock, inc_clock]
      intro h
      congr 1
      omega
/- HOL4: !n (s:('c,'ffi) bviSem$state). dec_clock 0 s = s -/
theorem dec_clock0 {α : Type} : ∀ (_n : α) (s : state κ φ), dec_clock 0 s = s := by
  intro _ s
  cases s <;> simp [dec_clock]
end Statements

section Statements
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
variable {κ φ : Type}
/- HOL4: case do_app op (REVERSE a) s of
    | Rerr e => (do_app op (REVERSE a) (inc_clock n s) = Rerr e)
    | Rval (v,s1) => (do_app op (REVERSE a) (inc_clock n s) = Rval (v,inc_clock n s1)) -/
theorem do_app_inv_clock (op n) (a : List bvlSem.v) (s : state κ φ) :
    match do_app op a.reverse s with
    | .Rerr e => do_app op a.reverse (inc_clock n s) = Rerr e
    | .Rval (v,s1) => do_app op a.reverse (inc_clock n s) = Rval (v,inc_clock n s1) := by
  rcases h : do_app op a.reverse s with ⟨v,s1⟩ | e
  · exact (Aux.M11PartD.appBump n op _ s).1 _ _ h
  · exact (Aux.M11PartD.appBump n op _ s).2 _ h
/- HOL4: (do_app op vs s = Rval (v,s1) ==>
     do_app op vs (inc_clock n s) = Rval (v,inc_clock n s1)) /\
  (do_app op vs s = Rerr e ==> do_app op vs (inc_clock n s) = Rerr e) -/
theorem do_app_inc_clock_IMP (op vs v n e) (s s1 : state κ φ) :
    (do_app op vs s = Rval (v,s1) → do_app op vs (inc_clock n s) = Rval (v,inc_clock n s1)) ∧
    (do_app op vs s = Rerr e → do_app op vs (inc_clock n s) = Rerr e) :=
  ⟨(Aux.M11PartD.appBump n op vs s).1 _ _,(Aux.M11PartD.appBump n op vs s).2 _⟩
/- HOL4: !xs env t1 res t2 n.
      (evaluate (xs,env,t1) = (res,t2)) /\ res <> Rerr(Rabort Rtimeout_error) ==>
      (evaluate (xs,env,inc_clock n t1) = (res,inc_clock n t2)) -/
theorem evaluate_inv_clock : ∀ xs env (t1 : state κ φ) res t2 n,
    evaluate (xs,env,t1) = (res,t2) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
    evaluate (xs,env,inc_clock n t1) = (res,inc_clock n t2) := by
  rintro xs env t1 res t2 n ⟨h,hr⟩
  exact Aux.M11PartD.evalBump n _ _ _ _ _ h hr
/- HOL4: !op s1 s2. (do_app op a s1 = Rval (x0,s2)) /\ op <> Install ==> (s2.code = s1.code) -/
theorem do_app_code (a x0) : ∀ op (s1 s2 : state κ φ),
    do_app op a s1 = Rval (x0,s2) ∧ op ≠ closLang.Install → s2.code = s1.code := by
  rintro op s1 s2 ⟨h,hI⟩
  have hc := congrArg state.code (Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1
  exact hc
/- HOL4: !op s1 s2. (do_app op a s1 = Rval (x0,s2)) /\ op <> Install ==>
    (s2.compile_oracle = s1.compile_oracle) /\ (s2.compile = s1.compile) -/
theorem do_app_oracle (a x0) : ∀ op (s1 s2 : state κ φ),
    do_app op a s1 = Rval (x0,s2) ∧ op ≠ closLang.Install →
    s2.compile_oracle = s1.compile_oracle ∧ s2.compile = s1.compile := by
  rintro op s1 s2 ⟨h,hI⟩
  have hf := (Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1
  have h1 := congrArg state.compile_oracle hf
  have h2 := congrArg state.compile hf
  exact ⟨h1,h2⟩
/- HOL4: !f a b. GENLIST f a ++ GENLIST (\i. f (a + i)) b = GENLIST f (a + b) -/
theorem GENLIST_add_split {α : Type} : ∀ (f : Nat → α) a b,
    GENLIST f a ++ GENLIST (fun i => f (a+i)) b = GENLIST f (a+b) := by
  intro f a b
  induction b with
  | zero => simp [GENLIST]
  | succ b ih =>
      simp only [Nat.add_succ, GENLIST, Aux.SNOC_eq]
      rw [← List.append_assoc, ih]
      rfl
/- HOL4: FOLDL union (FOLDL union c (MAP (fromAList o SND) (GENLIST f a)))
              (MAP (fromAList o SND) (GENLIST (\i. f (i + a)) b)) =
  FOLDL union c (MAP (fromAList o SND) (GENLIST f (a + b))) -/
theorem FOLDL_union_GENLIST_split {α β : Type} (c : HOL.spt β)
    (f : Nat → α × List (Nat × β)) (a b) :
    (GENLIST (fun i => f (i+a)) b |>.map (fun q => sptree.fromAList q.2)).foldl sptree.union
      ((GENLIST f a |>.map (fun q => sptree.fromAList q.2)).foldl sptree.union c) =
    (GENLIST f (a+b) |>.map (fun q => sptree.fromAList q.2)).foldl sptree.union c := by
  have hshift : (fun i => f (i+a)) = (fun i => f (a+i)) := by
    funext i
    congr 1
    omega
  rw [hshift, ← GENLIST_add_split f a b, List.map_append, List.foldl_append]
/- HOL4: !xs env s1 vs s2. (evaluate (xs,env,s1) = (vs,s2)) ==>
     ∃n. s2.compile_oracle = shift_seq n s1.compile_oracle ∧
       s2.code = FOLDL union s1.code (MAP (fromAList o SND) (GENLIST s1.compile_oracle n)) -/
theorem evaluate_code : ∀ xs env (s1 : state κ φ) vs s2,
    evaluate (xs,env,s1) = (vs,s2) → ∃ n,
    s2.compile_oracle = misc.shift_seq n s1.compile_oracle ∧
    s2.code = ((GENLIST s1.compile_oracle n).map (fun q => sptree.fromAList q.2)).foldl sptree.union s1.code :=
  fun _ _ _ _ _ h => Aux.M11PartD.evalCode _ _ _ _ _ h
/- HOL4: !xs env s1 vs s2. (evaluate (xs,env,s1) = (vs,s2)) ==> subspt s1.code s2.code -/
theorem evaluate_code_mono : ∀ xs env (s1 : state κ φ) vs s2,
    evaluate (xs,env,s1) = (vs,s2) → sptree.subspt s1.code s2.code :=
  fun _ _ _ _ _ h => Aux.M11PartD.evalCodeMono _ _ _ _ _ h
/- HOL4: ∀xs env s. IS_SOME s.global ⇒ IS_SOME((SND (evaluate (xs,env,s))).global) -/
theorem evaluate_global_mono_lemma : ∀ xs env (s : state κ φ),
    IS_SOME s.global → IS_SOME (evaluate (xs,env,s)).2.global :=
  fun xs env s => Aux.M11PartD.evalGlobal xs env s _ _ rfl
/- HOL4: ∀xs env s res t. (evaluate (xs,env,s) = (res,t)) ⇒ IS_SOME s.global ⇒ IS_SOME t.global -/
theorem evaluate_global_mono : ∀ xs env (s : state κ φ) res t,
    evaluate (xs,env,s) = (res,t) → IS_SOME s.global → IS_SOME t.global := by
  intro xs env s res t h hg
  have hh := evaluate_global_mono_lemma xs env s hg
  rw [h] at hh
  exact hh
/- HOL4: do_app op vs s = Rerr e ⇒ (e = Rabort Rtype_error) \/
                             (?i x. op = FFI i /\ e = Rabort (Rffi_error x)) -/
theorem do_app_err (op vs e) (s : state κ φ) : do_app op vs s = Rerr e →
    e = Rabort Rtype_error ∨ ∃ i x, op = closLang.FFI i ∧ e = Rabort (Rffi_error x) :=
  fun h => Aux.M11PartD.appErr _ _ _ _ h
/- HOL4: do_app_aux op vs s = SOME (SOME (y,z)) ⇒ z.clock = s.clock -/
theorem do_app_aux_const (op vs y) (s z : state κ φ) :
    do_app_aux op vs s = some (some (y,z)) → z.clock = s.clock := by
  intro h
  have hc := congrArg state.clock (Aux.M11PartD.auxFrame _ _ _ _ _ h).1
  exact hc
/- HOL4: bviSem$do_app op vs s = Rval (r,s') ⇒
   domain s.code ⊆ domain c ∧ op ≠ Install ⇒
   do_app op vs (s with code := c) = Rval (r,s' with code := c) -/
theorem do_app_with_code (op vs r c) (s s' : state κ φ) :
    do_app op vs s = Rval (r,s') → SUBSET (sptree.domain s.code) (sptree.domain c) ∧ op ≠ closLang.Install →
    do_app op vs {s with code := c} = Rval (r,{s' with code := c}) := by
  rintro h ⟨hsub,hI⟩
  rw [(Aux.M11PartD.bviSwap op vs s {s with code := c} hI rfl rfl rfl rfl rfl).1 hsub _ _ h]
  rw [(Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1]
/- HOL4: bviSem$do_app op vs s = Rerr e ⇒
   (domain c ⊆ domain s.code ∨ e ≠ Rabort Rtype_error) ∧ op ≠ Install ⇒
   do_app op vs (s with code := c) = Rerr e -/
theorem do_app_with_code_err (op vs e c) (s : state κ φ) :
    do_app op vs s = Rerr e →
    (SUBSET (sptree.domain c) (sptree.domain s.code) ∨ e ≠ Rabort Rtype_error) ∧ op ≠ closLang.Install →
    do_app op vs {s with code := c} = Rerr e := by
  rintro h ⟨hsub,hI⟩
  exact (Aux.M11PartD.bviSwap op vs s {s with code := c} hI rfl rfl rfl rfl rfl).2 _ h hsub
/- HOL4: do_app_aux op vs (s with clock := c) =
   OPTION_MAP (OPTION_MAP (λ(x,y). (x,y with clock := c))) (do_app_aux op vs s) -/
theorem do_app_aux_with_clock (op vs c) (s : state κ φ) :
    do_app_aux op vs {s with clock := c} =
    Option.map (Option.map (fun (x,y) => (x,{y with clock := c}))) (do_app_aux op vs s) := by
  obtain ⟨h1,h2,h3⟩ := Aux.M11PartD.auxSwap op vs s {s with clock := c} rfl rfl rfl
  rcases h : do_app_aux op vs s with _ | _ | ⟨x,y⟩
  · exact h3 h (fun _ a => a)
  · exact h2 h
  · rw [h1 (fun _ a => a) _ _ h]
    show _ = some (some (x,{y with clock := c}))
    rw [(Aux.M11PartD.auxFrame _ _ _ _ _ h).1]
/- HOL4: (do_app op args s1 = Rval (res,s2)) ==>
   (do_app op args (s1 with clock := ck) = Rval (res,s2 with clock := ck)) -/
theorem do_app_change_clock (op args res ck) (s1 s2 : state κ φ) :
    do_app op args s1 = Rval (res,s2) → do_app op args {s1 with clock := ck} = Rval (res,{s2 with clock := ck}) :=
  (Aux.M11PartD.appClock op args s1 ck).1 _ _
/- HOL4: bviSem$do_app op vs s = Rerr e ⇒ do_app op vs (s with clock := c) = Rerr e -/
theorem do_app_change_clock_err (op vs e c) (s : state κ φ) :
    do_app op vs s = Rerr e → do_app op vs {s with clock := c} = Rerr e :=
  (Aux.M11PartD.appClock op vs s c).2 _
/- HOL4: !exps env s1 res s2.
    evaluate (exps,env,s1) = (res, s2) ∧ res ≠ Rerr(Rabort Rtimeout_error)
    ⇒ !ck. evaluate (exps,env,inc_clock ck s1) = (res, inc_clock ck s2) -/
theorem evaluate_add_clock : ∀ exps env (s1 : state κ φ) res s2,
    evaluate (exps,env,s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
    ∀ ck, evaluate (exps,env,inc_clock ck s1) = (res,inc_clock ck s2) :=
  fun _ _ _ _ _ h ck => evaluate_inv_clock _ _ _ _ _ ck h
/- HOL4: do_app_aux op vs s = SOME (SOME (x,y)) ⇒ s.ffi.io_events ≼ y.ffi.io_events -/
theorem do_app_aux_io_events_mono (op vs x) (s y : state κ φ) :
    do_app_aux op vs s = some (some (x,y)) → isPREFIX s.ffi.io_events y.ffi.io_events := by
  intro h
  rw [congrArg state.ffi (Aux.M11PartD.auxFrame _ _ _ _ _ h).1]
  exact Aux.M11PartD.prefRefl _
/- HOL4: do_app op vs s1 = Rval (x,s2) ⇒ s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem do_app_io_events_mono (op vs x) (s1 s2 : state κ φ) :
    do_app op vs s1 = Rval (x,s2) → isPREFIX s1.ffi.io_events s2.ffi.io_events :=
  fun h => Aux.M11PartD.appIO _ _ _ _ _ h
/- HOL4: !exps env s1 res s2. evaluate (exps,env,s1) = (res, s2) ⇒ s1.ffi.io_events ≼ s2.ffi.io_events -/
theorem evaluate_io_events_mono : ∀ exps env (s1 : state κ φ) res s2,
    evaluate (exps,env,s1) = (res,s2) → isPREFIX s1.ffi.io_events s2.ffi.io_events :=
  fun _ _ _ _ _ h => Aux.M11PartD.evalIO _ _ _ _ _ h
/- HOL4: do_app op vs (inc_clock x y) =
   map_result (λ(v,s). (v,s with clock := x + y.clock)) I (do_app op vs y) -/
theorem do_app_inc_clock (op vs x) (y : state κ φ) :
    do_app op vs (inc_clock x y) =
    (match do_app op vs y with
     | .Rval (v,s) => Rval (v,{s with clock := x + y.clock})
     | .Rerr e => Rerr e) := by
  unfold inc_clock
  rw [Nat.add_comm y.clock x]
  rcases h : do_app op vs y with ⟨v,s⟩ | e
  · exact (Aux.M11PartD.appClock op vs y (x+y.clock)).1 _ _ h
  · exact (Aux.M11PartD.appClock op vs y (x+y.clock)).2 _ h
/- HOL4: x ≠ 0 ⇒ dec_clock 1 (inc_clock x s) = inc_clock (x-1) s -/
theorem dec_clock_1_inc_clock (x) (s : state κ φ) : x ≠ 0 → dec_clock 1 (inc_clock x s) = inc_clock (x-1) s := by
  cases s with
  | mk refs clock aw glob comp oracle code ffi pe =>
      simp only [dec_clock, inc_clock]
      intro hx
      congr 1
      omega
/- HOL4: s.clock ≠ 0 ⇒ dec_clock 1 (inc_clock x s) = inc_clock x (dec_clock 1 s) -/
theorem dec_clock_1_inc_clock2 (x) (s : state κ φ) : s.clock ≠ 0 →
    dec_clock 1 (inc_clock x s) = inc_clock x (dec_clock 1 s) := by
  cases s with
  | mk refs clock aw glob comp oracle code ffi pe =>
      simp only [dec_clock, inc_clock]
      intro hc
      congr 1
      omega
/- HOL4: ¬(s.clock < n) ⇒ dec_clock n (inc_clock x s) = inc_clock x (dec_clock n s) -/
theorem dec_clock_inc_clock (n x) (s : state κ φ) : ¬(s.clock < n) →
    dec_clock n (inc_clock x s) = inc_clock x (dec_clock n s) := by
  cases s with
  | mk refs clock aw glob comp oracle code ffi pe =>
      simp only [dec_clock, inc_clock]
      intro hc
      congr 1
      omega
/- HOL4: (inc_clock extra s).clock = 0 ⇔ s.clock = 0 ∧ extra = 0 -/
theorem inc_clock_eq_0 (extra) (s : state κ φ) : (inc_clock extra s).clock = 0 ↔ s.clock = 0 ∧ extra = 0 := by
  simp [inc_clock]
/- HOL4: ∀exps env s extra.
    (SND(evaluate(exps,env,s))).ffi.io_events ≼
    (SND(evaluate(exps,env,inc_clock extra s))).ffi.io_events -/
theorem evaluate_add_to_clock_io_events_mono : ∀ exps env (s : state κ φ) extra,
    isPREFIX (evaluate (exps,env,s)).2.ffi.io_events
      (evaluate (exps,env,inc_clock extra s)).2.ffi.io_events :=
  fun exps env s extra => Aux.M11PartD.evalIOBump extra exps env s _ _ rfl
/- HOL4: !skip env. skip < LENGTH env ∧ skip + SUC n ≤ LENGTH env ∧ DROP skip env ≠ [] ⇒
    EL skip env::TAKE n (DROP (1 + skip) env) = TAKE (n + 1) (DROP skip env) -/
theorem take_drop_lem {α : Type} [Nonempty α] (n : Nat) : ∀ skip (env : List α),
    skip < env.length ∧ skip + (n+1) ≤ env.length ∧ env.drop skip ≠ [] →
    EL skip env :: (env.drop (1+skip)).take n = (env.drop skip).take (n+1) := by
  intro skip env h
  cases hd : env.drop skip with
  | nil => exact False.elim (h.2.2 hd)
  | cons x xs =>
      have hel : EL skip env = x := by
        apply misc.DROP_IMP_EL
        simpa [DROP] using hd
      have htail : env.drop (1+skip) = xs := by
        rw [Nat.add_comm, ← List.drop_drop]
        simpa [hd]
      rw [hel, htail]
      simpa [hd]
/- HOL4: !skip env n (st:('c,'ffi) bviSem$state). n + skip ≤ LENGTH env ⇒
    evaluate (GENLIST (λarg. Var (arg + skip)) n, env, st) = (Rval (TAKE n (DROP skip env)), st) -/
theorem evaluate_genlist_vars : ∀ skip env n (st : state κ φ), n + skip ≤ env.length →
    evaluate (GENLIST (fun arg => bvi.Var (arg+skip)) n,env,st) = (Rval ((env.drop skip).take n),st) := by
  intro skip env n st h
  have gen (f : Nat → bvi.exp) (k : Nat) :
      GENLIST f (k+1) = f 0 :: GENLIST (fun i => f (i+1)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [GENLIST, ih, SNOC, GENLIST]
  induction n generalizing skip with
  | zero => rw [GENLIST, (evaluate_def (κ := κ) (φ := φ)).1]; rfl
  | succ n ih =>
    have hlt : skip < LENGTH env := by show skip < env.length; omega
    rw [gen, evaluate_CONS, Nat.zero_add,
      (evaluate_def (κ := κ) (φ := φ)).2.2.1, if_pos hlt]
    simp only [Nat.add_assoc, Nat.add_comm 1 skip]
    rw [ih (skip+1) (by omega)]
    have ne : env.drop skip ≠ [] := by
      simp; omega
    rw [← take_drop_lem n skip env ⟨by omega, by omega, ne⟩, Nat.add_comm 1 skip]
    rfl
end Statements

/- HOL4: (∀v0. get_code_labels (Var v0) = ∅) ∧
  (∀e3 e2 e1. get_code_labels (If e1 e2 e3) = get_code_labels e1 ∪ get_code_labels e2 ∪ get_code_labels e3) ∧
  (∀es e. get_code_labels (Let es e) = BIGUNION (set (MAP get_code_labels es)) ∪ get_code_labels e) ∧
  (∀e. get_code_labels (Raise e) = get_code_labels e) ∧ (∀e. get_code_labels (Tick e) = get_code_labels e) ∧
  (∀v loc. get_code_labels (Force loc v) = {loc}) ∧
  (∀v1 h es d. get_code_labels (Call v1 d es h) =
     (case d of NONE => ∅ | SOME n => {n}) ∪ option_CASE h ∅ get_code_labels ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (∀op es. get_code_labels (Op op es) = assign_get_code_label op ∪ BIGUNION (set (MAP get_code_labels es))) ∧
  (∀es. get_code_labels (Return es) = BIGUNION (set (MAP get_code_labels es))) ∧
  ∀y v3 v2 es d. get_code_labels (LetCall v2 v3 d es y) = {d} ∪ get_code_labels y ∪ BIGUNION (set (MAP get_code_labels es)) -/
theorem get_code_labels_def :
    (∀ n, get_code_labels (.Var n) = EMPTY) ∧
    (∀ e3 e2 e1, get_code_labels (.If e1 e2 e3) = UNION (UNION (get_code_labels e1) (get_code_labels e2)) (get_code_labels e3)) ∧
    (∀ es e, get_code_labels (.Let es e) = UNION (BIGUNION (LIST_TO_SET (es.map get_code_labels))) (get_code_labels e)) ∧
    (∀ e, get_code_labels (.Raise e) = get_code_labels e) ∧
    (∀ e, get_code_labels (.Tick e) = get_code_labels e) ∧
    (∀ v loc, get_code_labels (.Force loc v) = INSERT loc EMPTY) ∧
    (∀ ticks h es d, get_code_labels (.Call ticks d es h) =
      UNION (UNION (match d with | none => EMPTY | some n => INSERT n EMPTY)
        (match h with | none => EMPTY | some e => get_code_labels e)) (BIGUNION (LIST_TO_SET (es.map get_code_labels)))) ∧
    (∀ op es, get_code_labels (.Op op es) = UNION (closLang.assign_get_code_label op) (BIGUNION (LIST_TO_SET (es.map get_code_labels)))) ∧
    (∀ es, get_code_labels (.Return es) = BIGUNION (LIST_TO_SET (es.map get_code_labels))) ∧
    (∀ y ticks rets es d, get_code_labels (.LetCall rets ticks d es y) =
      UNION (UNION (INSERT d EMPTY) (get_code_labels y)) (BIGUNION (LIST_TO_SET (es.map get_code_labels)))) := by
  have eq (xs : List bvi.exp) :
      get_code_labels_list xs = BIGUNION (LIST_TO_SET (xs.map get_code_labels)) := by
    induction xs with
    | nil => funext x; simp [get_code_labels_list, EMPTY, BIGUNION, LIST_TO_SET]
    | cons a xs ih =>
      funext x
      rw [get_code_labels_list, ih]
      simp [UNION, BIGUNION, LIST_TO_SET, or_and_right, exists_or]
  have uassoc (a b c : HOL.set Nat) :
      UNION a (UNION b c) = UNION (UNION a b) c := by
    funext x
    simp [UNION, or_assoc]
  have call_eq : ∀ ticks h es d, get_code_labels (.Call ticks d es h) =
      UNION (UNION (match d with | none => EMPTY | some n => INSERT n EMPTY)
        (match h with | none => EMPTY | some e => get_code_labels e))
        (BIGUNION (LIST_TO_SET (es.map get_code_labels))) := by
    intro ticks h es d
    cases d <;> cases h <;> simp [get_code_labels, eq, uassoc]
  simp [get_code_labels, eq, uassoc, call_eq]

section Statements
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
variable {α β φ : Type}
variable (cc : β → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × β))
variable (f : α → β) (s : state α φ)
/- HOL4: (adj_orac cc f s).clock = s.clock ∧
  (adj_orac cc f s).arch_width = s.arch_width ∧
  (adj_orac cc f s).code = s.code ∧ (adj_orac cc f s).refs = s.refs ∧
  (adj_orac cc f s).global = s.global ∧ (adj_orac cc f s).ffi = s.ffi ∧
  dec_clock n (adj_orac cc f s) = adj_orac cc f (dec_clock n s) ∧
  ((adj_orac cc f s) with clock := k) = adj_orac cc f (s with clock := k) ∧
  (adj_orac_ok cc f (dec_clock n s) ⇔ adj_orac_ok cc f s) ∧
  (adj_orac_ok cc f (s with clock := k) ⇔ adj_orac_ok cc f s) -/
theorem adj_orac_simps (n k) :
    (adj_orac cc f s).clock = s.clock ∧
    (adj_orac cc f s).arch_width = s.arch_width ∧
    (adj_orac cc f s).code = s.code ∧ (adj_orac cc f s).refs = s.refs ∧
    (adj_orac cc f s).global = s.global ∧ (adj_orac cc f s).ffi = s.ffi ∧
    dec_clock n (adj_orac cc f s) = adj_orac cc f (dec_clock n s) ∧
    {adj_orac cc f s with clock := k} = adj_orac cc f {s with clock := k} ∧
    (adj_orac_ok cc f (dec_clock n s) ↔ adj_orac_ok cc f s) ∧
    (adj_orac_ok cc f {s with clock := k} ↔ adj_orac_ok cc f s) := by
  cases s <;> simp [adj_orac, dec_clock, adj_orac_ok]
end Statements

section Statements
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error)
variable {α β φ ψ : Type}
/- HOL4: op ≠ Install ⇒
    ((do_app op args s = Rval (value,s1) ∧ domain s.code ⊆ domain t.code ⇒
      do_app op args (t with <| refs := s.refs; clock := s.clock; global := s.global; ffi := s.ffi;
                   arch_width := s.arch_width; ptr_eq_oracle := s.ptr_eq_oracle |>) =
      Rval (value, t with <| refs := s1.refs; clock := s1.clock; global := s1.global; ffi := s1.ffi;
                   arch_width := s1.arch_width; ptr_eq_oracle := s1.ptr_eq_oracle |>)) ∧
     (do_app op args s = Rerr error ∧ (domain t.code ⊆ domain s.code ∨ error ≠ Rabort Rtype_error) ⇒
      do_app op args (t with <| refs := s.refs; clock := s.clock; global := s.global; ffi := s.ffi;
                   arch_width := s.arch_width; ptr_eq_oracle := s.ptr_eq_oracle |>) = Rerr error)) -/
theorem do_app_cfg_swap (op args value error) (s s1 : state α φ) (t : state β ψ) :
    op ≠ closLang.Install →
    (do_app op args s = Rval (value,s1) ∧ SUBSET (sptree.domain s.code) (sptree.domain t.code) →
      do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} =
      Rval (value,{t with refs := s1.refs, clock := s1.clock, global := s1.global, ffi := s1.ffi, arch_width := s1.arch_width, ptr_eq_oracle := s1.ptr_eq_oracle})) ∧
    (do_app op args s = Rerr error ∧ (SUBSET (sptree.domain t.code) (sptree.domain s.code) ∨ error ≠ Rabort Rtype_error) →
      do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} = Rerr error) := by
  intro hI
  obtain ⟨h1,h2⟩ := Aux.M11PartD.bviSwap op args s
    ({t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} : state β φ)
    hI rfl rfl rfl rfl rfl
  constructor
  · rintro ⟨h,hsub⟩
    rw [h1 hsub _ _ h]
    rw [(Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1]
  · rintro ⟨h,hsub⟩
    exact h2 _ h hsub
/- HOL4: ∀op args (s:('a,'ffi) bviSem$state) (s1:('a,'ffi) bviSem$state)
      (t:('b,'ffi) bviSem$state) value.
    op ≠ Install ∧ domain s.code = domain t.code ∧ do_app op args s = Rval (value,s1) ⇒
    do_app op args (t with <| refs := s.refs; clock := s.clock; global := s.global; ffi := s.ffi;
                 arch_width := s.arch_width; ptr_eq_oracle := s.ptr_eq_oracle |>) =
    Rval (value, t with <| refs := s1.refs; clock := s1.clock; global := s1.global; ffi := s1.ffi;
                           arch_width := s1.arch_width; ptr_eq_oracle := s1.ptr_eq_oracle |>) -/
theorem do_app_cfg_swap_Rval : ∀ op args (s s1 : state α φ) (t : state β φ) value,
    op ≠ closLang.Install ∧ sptree.domain s.code = sptree.domain t.code ∧ do_app op args s = Rval (value,s1) →
    do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} =
    Rval (value,{t with refs := s1.refs, clock := s1.clock, global := s1.global, ffi := s1.ffi, arch_width := s1.arch_width, ptr_eq_oracle := s1.ptr_eq_oracle}) := by
  rintro op args s s1 t value ⟨hI,hd,h⟩
  exact (do_app_cfg_swap op args value (Rabort Rtype_error) s s1 t hI).1
    ⟨h,by rw [hd]; exact fun _ a => a⟩
/- HOL4: ∀op args (s:('a,'ffi) bviSem$state) (t:('b,'ffi) bviSem$state) error.
    op ≠ Install ∧ domain s.code = domain t.code ∧ do_app op args s = Rerr error ⇒
    do_app op args (t with <| refs := s.refs; clock := s.clock; global := s.global; ffi := s.ffi;
                 arch_width := s.arch_width; ptr_eq_oracle := s.ptr_eq_oracle |>) = Rerr error -/
theorem do_app_cfg_swap_Rerr : ∀ op args (s : state α φ) (t : state β φ) error,
    op ≠ closLang.Install ∧ sptree.domain s.code = sptree.domain t.code ∧ do_app op args s = Rerr error →
    do_app op args {t with refs := s.refs, clock := s.clock, global := s.global, ffi := s.ffi, arch_width := s.arch_width, ptr_eq_oracle := s.ptr_eq_oracle} = Rerr error := by
  rintro op args s t error ⟨hI,hd,h⟩
  exact (do_app_cfg_swap op args default error s s t hI).2
    ⟨h,Or.inl (by rw [hd]; exact fun _ a => a)⟩
/- HOL4: do_install args s = Rerr e ⇒ e = Rabort Rtype_error -/
theorem do_install_Rerr_type {γ : Type} (args) (s : state α φ) (e : semanticPrimitives.error_result γ) :
    do_install args s = Rerr e → e = Rabort Rtype_error :=
  fun h => Aux.M11PartD.installErr _ _ _ h
end Statements

section Statements
open semanticPrimitives (Rval Rerr Rabort Rtype_error)
variable {α β φ : Type}
/- HOL4: ∀args (s:('a,'ffi) bviSem$state) v t cc (f:'a -> 'b).
    adj_orac_ok cc f s ∧
    (do_install args s : (bvlSem$v # ('a,'ffi) bviSem$state, bviSem$exn_or_ret) result) = Rval (v,t) ⇒
    (do_install args (adj_orac cc f s) : (bvlSem$v # ('b,'ffi) bviSem$state, bviSem$exn_or_ret) result) =
      Rval (v, adj_orac cc f t) ∧ adj_orac_ok cc f t -/
theorem do_install_adj_orac : ∀ args (s : state α φ) v t cc (f : α → β),
    adj_orac_ok cc f s ∧ do_install (α := exn_or_ret) args s = Rval (v,t) →
    do_install (α := exn_or_ret) args (adj_orac cc f s) = Rval (v,adj_orac cc f t) ∧ adj_orac_ok cc f t := by
  rintro args ⟨srefs,sclock,saw,sglob,scomp,sorc,scode,sffi,spe⟩ v t cc f ⟨ho,h⟩
  rcases args with _ | ⟨v1,_ | ⟨v2,_ | ⟨vl2,_ | ⟨w,l⟩⟩⟩⟩ <;>
    unfold do_install at h ⊢ <;> dsimp only [adj_orac] at h ⊢ <;> try (cases h; done)
  revert h
  rcases bvlSem.v_to_mlstring srefs v1 with _ | bytes
  · intro h; cases h
  rcases bvlSem.v_to_words v2 with _ | data
  · intro h; cases h
  intro h
  dsimp only at h ⊢
  by_cases h1 : vl2 ≠ .Number (Int.ofNat data.length)
  · rw [if_pos h1] at h
    cases h
  rw [if_neg h1] at h ⊢
  have hoo := ho 0
  dsimp only at hoo
  rcases ho0 : sorc 0 with ⟨cfg,progs⟩
  have hoo := hoo _ _ ho0
  rw [ho0] at h
  dsimp only at h ⊢
  by_cases h2 : (∀ p ∈ progs, ¬sptree.domain scode p.1) ∧ (progs.map Prod.fst).Nodup
  · rw [if_pos h2] at h ⊢
    rcases hc : scomp cfg progs with _ | ⟨bytes',data',cfg'⟩
    · rw [hc] at h
      cases h
    rw [hc] at h hoo
    rw [← hoo]
    rcases progs with _ | ⟨⟨n,q⟩,ps⟩
    · cases h
    dsimp only [Option.map] at h ⊢
    by_cases h3 : bytes = bytes' ∧ data = data' ∧ (sorc (0+1)).1 = cfg'
    · rw [if_pos h3] at h
      cases h
      rw [if_pos ⟨h3.1,h3.2.1,congrArg f h3.2.2⟩]
      exact ⟨rfl,fun n x y hn => ho (n+1) x y hn⟩
    · rw [if_neg h3] at h
      cases h
  · rw [if_neg h2] at h
    cases h
/- HOL4: adj_orac_ok cc f s ⇒
    (∀v t. do_app op args s = Rval (v,t) ⇒
       do_app op args (adj_orac cc f s) = Rval (v, adj_orac cc f t) ∧ adj_orac_ok cc f t) ∧
    (∀e. do_app op args s = Rerr e ∧ e ≠ Rabort Rtype_error ⇒
       do_app op args (adj_orac cc f s) = Rerr e) -/
theorem do_app_adj_orac (op args cc) (f : α → β) (s : state α φ) : adj_orac_ok cc f s →
    (∀ v t, do_app op args s = Rval (v,t) →
      do_app op args (adj_orac cc f s) = Rval (v,adj_orac cc f t) ∧ adj_orac_ok cc f t) ∧
    (∀ e, do_app op args s = Rerr e ∧ e ≠ Rabort Rtype_error → do_app op args (adj_orac cc f s) = Rerr e) := by
  intro ho
  by_cases hI : op = closLang.Install
  · subst hI
    rw [Aux.M11PartD.doAppInstall, Aux.M11PartD.doAppInstall]
    constructor
    · intro v t h
      exact do_install_adj_orac _ _ _ _ _ _ ⟨ho,h⟩
    · rintro e ⟨h,he⟩
      exact absurd (do_install_Rerr_type _ _ _ h) he
  · obtain ⟨h1,h2⟩ := Aux.M11PartD.bviSwap op args s (adj_orac cc f s) hI rfl rfl rfl rfl rfl
    constructor
    · intro v t h
      have hf := (Aux.M11PartD.bviFrame _ _ _ _ _ hI h).1
      rw [h1 (fun _ a => a) _ _ h]
      constructor
      · rw [hf]
        rfl
      · rw [hf]
        exact ho
    · rintro e ⟨h,he⟩
      exact h2 _ h (Or.inr he)
/- HOL4: ∀xs env (s:('a,'ffi) bviSem$state).
    ∀res t1 cc f (s2:('b,'ffi) bviSem$state).
      evaluate (xs,env,s) = (res,t1) ∧ res ≠ Rerr (Rabort Rtype_error) ∧ adj_orac_rel cc f s s2 ⇒
      ∃t2. evaluate (xs,env,s2) = (res,t2) ∧ adj_orac_rel cc f t1 t2 -/
theorem evaluate_adj_orac_rel : ∀ xs env (s : state α φ) res t1 cc f (s2 : state β φ),
    evaluate (xs,env,s) = (res,t1) ∧ res ≠ Rerr (Rabort Rtype_error) ∧ adj_orac_rel cc f s s2 →
    ∃ t2, evaluate (xs,env,s2) = (res,t2) ∧ adj_orac_rel cc f t1 t2 := by
  rintro xs env s res t1 cc f s2 ⟨h,hr,hrel⟩
  have := Aux.M11PartD.evalSim False True (adj_orac_rel cc f)
    (by rintro s _ ⟨_,rfl⟩; rfl)
    (by rintro s _ ⟨_,rfl⟩; exact ⟨Nat.le_refl _,fun _ => rfl⟩)
    (by rintro s _ ⟨_,rfl⟩ d vs; exact ⟨fun _ h => h,False.elim⟩)
    (by rintro s _ n ⟨ho,rfl⟩ _; exact ⟨ho,rfl⟩)
    (by rintro s _ _ ⟨ho,rfl⟩; exact ⟨ho,rfl⟩)
    (by
      rintro s _ op vs x s' ⟨ho,rfl⟩ h
      obtain ⟨a,b⟩ := (do_app_adj_orac op vs cc f s ho).1 _ _ h
      exact ⟨_,a,b,rfl⟩)
    (by
      rintro s _ op vs e ⟨ho,rfl⟩ h he
      exact (do_app_adj_orac op vs cc f s ho).2 _ ⟨h,he⟩)
    xs env s [] (fun _ => rfl) res t1 s2 h hrel ⟨hr,fun _ => trivial⟩
  rw [List.append_nil] at this
  exact this
/- HOL4: evaluate (xs,env,(s:('a,'ffi) bviSem$state)) = (res,t1) ∧
  res ≠ Rerr (Rabort Rtype_error) ∧ adj_orac_ok cc (f:'a -> 'b) s ⇒
  evaluate (xs,env,adj_orac cc f s) = (res, adj_orac cc f t1) ∧ adj_orac_ok cc f t1 -/
theorem evaluate_adj_orac (xs env res t1 cc) (f : α → β) (s : state α φ) :
    evaluate (xs,env,s) = (res,t1) ∧ res ≠ Rerr (Rabort Rtype_error) ∧ adj_orac_ok cc f s →
    evaluate (xs,env,adj_orac cc f s) = (res,adj_orac cc f t1) ∧ adj_orac_ok cc f t1 := by
  rintro ⟨h,hr,ho⟩
  obtain ⟨t2,h2,ho2,rfl⟩ := evaluate_adj_orac_rel xs env s res t1 cc f _ ⟨h,hr,ho,rfl⟩
  exact ⟨h2,ho2⟩

variable (io : ffi.ffi_state φ) (code : HOL.num_map (Nat × bvi.exp × metadata))
variable (co : Nat → (α × β) × List (Nat × Nat × bvi.exp × metadata))
variable (cc : β → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × β))
variable (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k : Nat)
/- HOL4: adj_orac cc SND (initial_state ffi code co (state_cc (CURRY I) cc) pe aw k) =
  initial_state ffi code (state_co (CURRY I) co) cc pe aw k -/
theorem adj_orac_initial_state :
    adj_orac cc Prod.snd (initial_state io code co (backendProps.state_cc (fun x y => (x,y)) cc) pe aw k) =
    initial_state io code (backendProps.state_co (fun x y => (x,y)) co) cc pe aw k := by rfl
/- HOL4: adj_orac_ok cc SND (initial_state ffi code co (state_cc (CURRY I) cc) pe aw k) -/
theorem adj_orac_ok_initial_state :
    adj_orac_ok cc Prod.snd (initial_state io code co (backendProps.state_cc (fun x y => (x,y)) cc) pe aw k) := by
  rintro n ⟨x1,x2⟩ y _
  simp only [initial_state, backendProps.state_cc]
  rcases cc x2 y with _ | ⟨a,b,c⟩ <;> rfl
/- HOL4: evaluate (es,env,initial_state ffi code co (state_cc (CURRY I) cc) pe aw k) = (r,s) ∧
  r ≠ Rerr (Rabort Rtype_error) ⇒ ∃s2.
    evaluate (es,env,initial_state ffi code (state_co (CURRY I) co) cc pe aw k) = (r,s2) ∧ s2.ffi = s.ffi -/
theorem evaluate_CURRY_I (es env r s) :
    evaluate (es,env,initial_state io code co (backendProps.state_cc (fun x y => (x,y)) cc) pe aw k) = (r,s) ∧
    r ≠ Rerr (Rabort Rtype_error) → ∃ s2,
    evaluate (es,env,initial_state io code (backendProps.state_co (fun x y => (x,y)) co) cc pe aw k) = (r,s2) ∧ s2.ffi = s.ffi := by
  rintro ⟨h,hr⟩
  have := (evaluate_adj_orac es env r s cc Prod.snd _
    ⟨h,hr,adj_orac_ok_initial_state io code co cc pe aw k⟩).1
  rw [adj_orac_initial_state] at this
  exact ⟨_,this,rfl⟩
/- HOL4: semantics ffi code co (state_cc (CURRY I) cc) pe aw start ≠ ffi$Fail ⇒
  semantics ffi code co (state_cc (CURRY I) cc) pe aw start =
  semantics ffi code (state_co (CURRY I) co) cc pe aw start -/
theorem semantics_CURRY_I (start) :
    semantics io code co (backendProps.state_cc (fun x y => (x,y)) cc) pe aw start ≠ ffi.Fail →
    semantics io code co (backendProps.state_cc (fun x y => (x,y)) cc) pe aw start =
    semantics io code (backendProps.state_co (fun x y => (x,y)) co) cc pe aw start := by
  intro hf
  refine Aux.M11PartD.semEq _ _ _ _ _ _ _ _ _ _ _ _ (fun k => ?_)
  rcases h : evaluate ([bvi.exp.Call 0 (some start) [] none],[],
    initial_state io code co (backendProps.state_cc (fun x y => (x,y)) cc) pe aw k) with ⟨r,s⟩
  have hr : r ≠ Rerr (Rabort Rtype_error) := by
    rintro rfl
    apply hf
    unfold semantics
    exact if_pos ⟨k,_,congrArg Prod.fst h,nofun,nofun⟩
  obtain ⟨s2,h2,h3⟩ := evaluate_CURRY_I io code co cc pe aw k _ _ _ _ ⟨h,hr⟩
  rw [h2]
  exact ⟨rfl,by rw [h3]⟩
end Statements

end bviProps
