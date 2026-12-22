import CakeML.Aux.PartB.PrimitiveCases

open Classical HOL ast mlstring «namespace» ffi semanticPrimitives
noncomputable section
namespace Aux

structure PrimitiveValues (R : v → v → Prop) (S : List (store_v v) → List (store_v v) → Prop) : Prop where
  lit {l y} : R (Litv l) y ↔ y = Litv l
  loc {b n y} : R (Loc b n) y ↔ y = Loc b n
  con {st xs y} : R (Conv st xs) y ↔ ∃ ys, y = Conv st ys ∧ LIST_REL R xs ys
  vec {xs y} : R (Vectorv xs) y ↔ ∃ ys, y = Vectorv ys ∧ LIST_REL R xs ys
  env {e i y} : R (Env e i) y → ∃ e', y = Env e' i
  boolArg {x y} (b) : R x y → (x = Boolv b ↔ y = Boolv b)
  eqv {x y z w} : R x y → R z w → do_eq y w = do_eq x z
  compare {x y z w} : R x y → R z w → do_compare y w = do_compare x z
  test {x y z w} (tst ty) : R x y → R z w → do_test tst ty y w = do_test tst ty x z
  readList {x y xs} : R x y → v_to_list x = some xs → ∃ ys, v_to_list y = some ys ∧ LIST_REL R xs ys
  readChars {x y} : R x y → v_to_char_list y = v_to_char_list x
  readString {xs ys} : LIST_REL R xs ys → vs_to_string ys = vs_to_string xs
  checked {x y ty} : R x y → check_type ty x → y = x
  arithResult {a ty xs z} : do_arith a ty xs = some z → (match z with | Sum.inl x | Sum.inr x => R x x)
  conversionResult {x ty ty' z} : do_conversion x ty ty' = some z → (match z with | Sum.inl y | Sum.inr y => R y y)
  indexArith {s t xs ys} (a) : S s t → LIST_REL R xs ys → do_unsafe_index_arith t a ys = do_unsafe_index_arith s a xs
  indexTest {s t xs ys} (tst) : S s t → LIST_REL R xs ys → do_unsafe_index_test t tst ys = do_unsafe_index_test s tst xs
  indexedResult {s : List (store_v v)} {a xs z} : do_unsafe_index_arith s a xs = some z →
    (match z with | Sum.inl x | Sum.inr x => R x x)

structure PrimitiveTransport (R : v → v → Prop) (S : List (store_v v) → List (store_v v) → Prop)
    (T : result v v → result v v → Prop) : Prop extends PrimitiveValues R S where
  ret {x y} : R x y → T (Rval x) (Rval y)
  raise {x y} : R x y → T (Rerr (Rraise x)) (Rerr (Rraise y))
  abort (a) : T (Rerr (Rabort a)) (Rerr (Rabort a))
  lengths {s t} : S s t → LENGTH s = LENGTH t
  getBytes {s t n ws} : S s t → store_lookup n s = some (W8array ws) → store_lookup n t = some (W8array ws)
  getArray {s t n xs} : S s t → store_lookup n s = some (Varray xs) →
    ∃ ys, store_lookup n t = some (Varray ys) ∧ LIST_REL R xs ys
  getRef {s t n x} : S s t → store_lookup n s = some (Refv x) →
    ∃ y, store_lookup n t = some (Refv y) ∧ R x y
  setBytes {s t n ws s'} : S s t → store_assign n (W8array ws) s = some s' →
    ∃ t', store_assign n (W8array ws) t = some t' ∧ S s' t'
  setArray {s t n xs ys s'} : S s t → LIST_REL R xs ys → store_assign n (Varray xs) s = some s' →
    ∃ t', store_assign n (Varray ys) t = some t' ∧ S s' t'
  setRef {s t n x y s'} : S s t → R x y → store_assign n (Refv x) s = some s' →
    ∃ t', store_assign n (Refv y) t = some t' ∧ S s' t'
  allocBytes {s t} (ws) : S s t → S (s ++ [W8array ws]) (t ++ [W8array ws])
  allocArray {s t xs ys} : S s t → LIST_REL R xs ys → S (s ++ [Varray xs]) (t ++ [Varray ys])
  allocRef {s t x y} : S s t → R x y → S (s ++ [Refv x]) (t ++ [Refv y])
  copy {xs ys} (off len) {d d'} : LIST_REL R xs ys →
    OPTREL (fun (a b : List v × Int) => a.2 = b.2 ∧ LIST_REL R a.1 b.1) d d' →
    OPTREL (LIST_REL R) (copy_array (xs, off) len d) (copy_array (ys, off) len d')
  index {xs ys} (n) : LIST_REL R xs ys → n < LENGTH xs → R (EL n xs) (EL n ys)
  update {xs ys x y} (n) : LIST_REL R xs ys → R x y → LIST_REL R (LUPDATE x n xs) (LUPDATE y n ys)

theorem consRelated {α β : Type} {R : α → β → Prop} {x xs ys} (h : LIST_REL R (x::xs) ys) :
    ∃ y zs, ys = y::zs ∧ R x y ∧ LIST_REL R xs zs := by
  cases ys with
  | nil => exact h.elim
  | cons y zs => exact ⟨y, zs, rfl, h⟩

theorem nilRelated {α β : Type} {R : α → β → Prop} {ys : List β} (h : LIST_REL R [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons _ _ => exact h.elim

theorem transportLength {R : v → v → Prop} : ∀ {xs ys}, LIST_REL R xs ys → LENGTH xs = LENGTH ys
  | [], [], _ => rfl
  | _::xs, _::ys, h => congrArg Nat.succ (transportLength h.2)
  | [], _::_, h | _::_, [], h => h.elim

theorem relatedReplicate {R : v → v → Prop} {x y} (h : R x y) :
    ∀ n, LIST_REL R (REPLICATE n x) (REPLICATE n y)
  | 0 => trivial
  | n+1 => ⟨h, relatedReplicate h n⟩

variable {R : v → v → Prop} {S : List (store_v v) → List (store_v v) → Prop}
  {T : result v v → result v v → Prop}

theorem relatedNullary (p : PrimitiveTransport R S T) (st) : R (Conv st []) (Conv st []) :=
  p.con.mpr ⟨[], rfl, trivial⟩

theorem relatedBool (p : PrimitiveTransport R S T) (b) : R (Boolv b) (Boolv b) := by
  unfold Boolv
  split <;> apply relatedNullary p


theorem checkedArguments (p : PrimitiveTransport R S T) {ty} :
    ∀ {xs ys}, LIST_REL R xs ys → EVERY (check_type ty) xs → ys = xs
  | [], ys, hr, _ => nilRelated hr
  | x::xs, ys, hr, he => by
    obtain ⟨y, ys, rfl, hxy, hr⟩ := consRelated hr
    rw [p.checked hxy he.1, checkedArguments p hr he.2]

theorem relatedListValue (p : PrimitiveTransport R S T) :
    ∀ {xs ys}, LIST_REL R xs ys → R (list_to_v xs) (list_to_v ys)
  | [], [], _ => relatedNullary p _
  | _::_, _::_, hr => p.con.mpr ⟨_, rfl, hr.1, relatedListValue p hr.2, trivial⟩
  | [], _::_, hr | _::_, [], hr => hr.elim

theorem relatedAppend {α : Type} {r : α → α → Prop} {u w} (hw : LIST_REL r u w) :
    ∀ {xs ys}, LIST_REL r xs ys → LIST_REL r (xs ++ u) (ys ++ w)
  | [], [], _ => hw
  | _::_, _::_, hr => ⟨hr.1, relatedAppend hw hr.2⟩
  | [], _::_, hr | _::_, [], hr => hr.elim

theorem relatedChars (p : PrimitiveTransport R S T) (cs : List char) :
    LIST_REL R (MAP (fun c => Litv (.Char c)) cs) (MAP (fun c => Litv (.Char c)) cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨p.lit.mpr rfl, ih⟩

def TransportsApp (φ : Type) (R : v → v → Prop) (S : List (store_v v) → List (store_v v) → Prop)
    (T : result v v → result v v → Prop) (o : op) : Prop :=
  ∀ {s t xs ys s'} {f f' : ffi_state φ} {r}, S s t → LIST_REL R xs ys →
    do_app (s, f) o xs = some ((s', f'), r) →
    ∃ t' q, do_app (t, f) o ys = some ((t', f'), q) ∧ S s' t' ∧ T r q

local macro "finishTransport" p:ident hs:ident hh:ident : tactic => `(tactic| (
  repeat' split at $hh:ident
  all_goals try contradiction
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at $hh:ident
  all_goals (obtain ⟨⟨heS, heF⟩, heR⟩ := $hh; cases heS; cases heF; cases heR)
  all_goals try (rename_i h; guard_hyp h : store_assign _ (W8array _) _ = some _; obtain ⟨_, ht', _⟩ := PrimitiveTransport.setBytes $p $hs h; rw [ht'])
  all_goals try (rename_i h; guard_hyp h : store_assign _ (Varray _) _ = some _; obtain ⟨_, ht', _⟩ := PrimitiveTransport.setArray $p $hs (by assumption) h; rw [ht'])
  all_goals try (rename_i h; guard_hyp h : store_assign _ (Refv _) _ = some _; obtain ⟨_, ht', _⟩ := PrimitiveTransport.setRef $p $hs (by assumption) h; rw [ht'])
  all_goals try simp_all only [if_true, if_false, ↓reduceIte]
  all_goals refine ⟨_, _, rfl, ?_, ?_⟩
  all_goals first
    | assumption | exact (PrimitiveTransport.allocBytes $p) _ $hs | exact (PrimitiveTransport.allocRef $p) $hs (by assumption)
    | exact (PrimitiveTransport.allocArray $p) $hs (by assumption) | exact (PrimitiveTransport.allocArray $p) $hs (relatedReplicate (by assumption) _)
    | exact (PrimitiveTransport.allocArray $p) $hs trivial
    | exact (PrimitiveTransport.abort $p) _ | exact (PrimitiveTransport.raise $p) (relatedNullary $p _) | exact (PrimitiveTransport.raise $p) (by assumption) | apply (PrimitiveTransport.ret $p)
  all_goals first
    | assumption | exact (PrimitiveTransport.toPrimitiveValues $p).lit.mpr rfl | exact (PrimitiveTransport.toPrimitiveValues $p).loc.mpr rfl | exact relatedBool $p _
    | exact relatedNullary $p _ | exact (PrimitiveTransport.toPrimitiveValues $p).vec.mpr ⟨_, rfl, by assumption⟩
    | exact relatedListValue $p (relatedChars $p _) | exact relatedListValue $p (by assumption)
    | exact (PrimitiveTransport.index $p) _ (by assumption) (by omega)))

theorem transportListAppend {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (ListAppend) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x1, x2, zs0, zs1, _, rfl, he0, he1, _, _⟩ := (caseListAppend s f xs (s', f') r).mp hh
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := nilRelated tail2
  obtain ⟨ws0, hf0, hr0⟩ := p.readList h0 he0
  obtain ⟨ws1, hf1, hr1⟩ := p.readList h1 he1
  have hl := relatedAppend hr1 hr0
  dsimp only [do_app] at hh ⊢
  simp only [he0, hf0, he1, hf1] at hh ⊢
  finishTransport p hs hh

theorem transportEquality {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Equality) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨v1, v2, rfl⟩ : ∃ v1 v2, xs = [v1, v2] := by
    have h := (caseEquality s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [p.eqv h0 h1] at hh ⊢
  finishTransport p hs hh

theorem transportPolyCompare {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (PolyCompare) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨v1, v2, rfl⟩ : ∃ v1 v2, xs = [v1, v2] := by
    have h := (casePolyCompare s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [p.compare h0 h1] at hh ⊢
  finishTransport p hs hh

theorem transportOpassign {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Opassign) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, x, rfl⟩ : ∃ b0 lnum x, xs = [Loc b0 lnum, x] := by
    have h := (caseOpassign s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportOpref {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Opref) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x, rfl⟩ : ∃ x, xs = [x] := by
    have h := (caseOpref s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  simp only [store_alloc, ← p.lengths hs] at hh ⊢
  finishTransport p hs hh

theorem transportOpderef {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Opderef) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, n, data0, rfl, look0⟩ : ∃ b0 n data0, xs = [Loc b0 n] ∧ store_lookup n s = some (Refv data0) := by
    have h := (caseOpderef s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain rfl := nilRelated tail1
  obtain ⟨dst0, next0, hvdata0⟩ := p.getRef hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8alloc {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8alloc) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨n, w, rfl⟩ : ∃ n w, xs = [Litv (IntLit n), Litv (Word8 w)] := by
    have h := (caseAw8alloc s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [store_alloc, ← p.lengths hs] at hh ⊢
  finishTransport p hs hh

theorem transportAw8sub {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8sub) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, data0, rfl, look0⟩ : ∃ b0 lnum i data0, xs = [Loc b0 lnum, Litv (IntLit i)] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8sub s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8sub_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8sub_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, data0, rfl, look0⟩ : ∃ b0 lnum i data0, xs = [Loc b0 lnum, Litv (IntLit i)] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8sub_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8ScanEq {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8ScanEq) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨start, «end», w, b3, lnum, data0, rfl, look0⟩ : ∃ start «end» w b3 lnum data0, xs = [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc b3 lnum] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8ScanEq s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.loc.mp h3
  obtain rfl := nilRelated tail4
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8ScanNeq {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8ScanNeq) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨start, «end», w, b3, lnum, data0, rfl, look0⟩ : ∃ start «end» w b3 lnum data0, xs = [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc b3 lnum] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8ScanNeq s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.loc.mp h3
  obtain rfl := nilRelated tail4
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8length {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8length) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, n, data0, rfl, look0⟩ : ∃ b0 n data0, xs = [Loc b0 n] ∧ store_lookup n s = some (W8array data0) := by
    have h := (caseAw8length s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain rfl := nilRelated tail1
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8update {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8update) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, w, data0, rfl, look0⟩ : ∃ b0 lnum i w data0, xs = [Loc b0 lnum, Litv (IntLit i), Litv (Word8 w)] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8update s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain rfl := nilRelated tail3
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8update_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8update_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, w, data0, rfl, look0⟩ : ∃ b0 lnum i w data0, xs = [Loc b0 lnum, Litv (IntLit i), Litv (Word8 w)] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8update_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain rfl := nilRelated tail3
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8subBit {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8subBit) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, data0, rfl, look0⟩ : ∃ b0 lnum i data0, xs = [Loc b0 lnum, Litv (IntLit i)] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8subBit s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8updateBit {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8updateBit) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, x, data0, rfl, look0⟩ : ∃ b0 lnum i x data0, xs = [Loc b0 lnum, Litv (IntLit i), x] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8updateBit s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := nilRelated tail3
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0, ← p.boolArg True h2, ← p.boolArg False h2] at hh ⊢
  finishTransport p hs hh

theorem transportAw8subBit_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8subBit_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, data0, rfl, look0⟩ : ∃ b0 lnum i data0, xs = [Loc b0 lnum, Litv (IntLit i)] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8subBit_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAw8updateBit_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aw8updateBit_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, x, data0, rfl, look0⟩ : ∃ b0 lnum i x data0, xs = [Loc b0 lnum, Litv (IntLit i), x] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseAw8updateBit_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := nilRelated tail3
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0, ← p.boolArg True h2, ← p.boolArg False h2] at hh ⊢
  finishTransport p hs hh

theorem transportCopyStrStr {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyStrStr) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨str, off, len, rfl⟩ : ∃ str off len, xs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] := by
    have h := (caseCopyStrStr s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain rfl := nilRelated tail3
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportCopyStrAw8 {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyStrAw8) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨str, off, len, b3, dst, dstoff, data0, rfl, look0⟩ : ∃ str off len b3 dst dstoff data0, xs = [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len), Loc b3 dst, Litv (IntLit dstoff)] ∧ store_lookup dst s = some (W8array data0) := by
    have h := (caseCopyStrAw8 s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.loc.mp h3
  obtain ⟨y4, _, rfl, h4, tail5⟩ := consRelated tail4
  obtain rfl := p.lit.mp h4
  obtain rfl := nilRelated tail5
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportCopyAw8Str {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyAw8Str) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, src, off, len, data0, rfl, look0⟩ : ∃ b0 src off len data0, xs = [Loc b0 src, Litv (IntLit off), Litv (IntLit len)] ∧ store_lookup src s = some (W8array data0) := by
    have h := (caseCopyAw8Str s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain rfl := nilRelated tail3
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportCopyAw8Aw8 {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyAw8Aw8) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, src, off, len, b3, dst, dstoff, data0, data1, rfl, look0, look1⟩ : ∃ b0 src off len b3 dst dstoff data0 data1, xs = [Loc b0 src, Litv (IntLit off), Litv (IntLit len), Loc b3 dst, Litv (IntLit dstoff)] ∧ store_lookup src s = some (W8array data0) ∧ store_lookup dst s = some (W8array data1) := by
    have h := (caseCopyAw8Aw8 s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.loc.mp h3
  obtain ⟨y4, _, rfl, h4, tail5⟩ := consRelated tail4
  obtain rfl := p.lit.mp h4
  obtain rfl := nilRelated tail5
  have next0 := p.getBytes hs look0
  have next1 := p.getBytes hs look1
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0, look1, next1] at hh ⊢
  finishTransport p hs hh

theorem transportCopyVecVec {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyVecVec) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨vs, off, len, rfl⟩ : ∃ vs off len, xs = [Vectorv vs, Litv (IntLit off), Litv (IntLit len)] := by
    have h := (caseCopyVecVec s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨ws0, rfl, hv0⟩ := p.vec.mp h0
  have len0 := transportLength hv0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain rfl := nilRelated tail3
  dsimp only [do_app] at hh ⊢
  have cp := p.copy off len (d := none) (d' := none) hv0 trivial
  cases he : copy_array (vs, off) len none <;> cases hf : copy_array (ws0, off) len none <;>
    simp only [he, hf, OPTREL] at cp <;> try contradiction
  all_goals simp only [he, hf] at hh ⊢
  all_goals finishTransport p hs hh

theorem transportCopyVecArr {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyVecArr) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨vs, off, len, b3, dst, dstoff, data0, rfl, look0⟩ : ∃ vs off len b3 dst dstoff data0, xs = [Vectorv vs, Litv (IntLit off), Litv (IntLit len), Loc b3 dst, Litv (IntLit dstoff)] ∧ store_lookup dst s = some (Varray data0) := by
    have h := (caseCopyVecArr s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨ws0, rfl, hv0⟩ := p.vec.mp h0
  have len0 := transportLength hv0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.loc.mp h3
  obtain ⟨y4, _, rfl, h4, tail5⟩ := consRelated tail4
  obtain rfl := p.lit.mp h4
  obtain rfl := nilRelated tail5
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  dsimp only [do_app] at hh ⊢
  simp only [← len0, ← dlen0, look0, next0] at hh ⊢
  have cp := p.copy off len (d := (some (data0, dstoff))) (d' := (some (dst0, dstoff))) hv0 ⟨rfl, hvdata0⟩
  cases he : copy_array (vs, off) len (some (data0, dstoff)) <;> cases hf : copy_array (ws0, off) len (some (dst0, dstoff)) <;>
    simp only [he, hf, OPTREL] at cp <;> try contradiction
  all_goals simp only [he, hf] at hh ⊢
  all_goals finishTransport p hs hh

theorem transportCopyArrVec {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyArrVec) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, src, off, len, data0, rfl, look0⟩ : ∃ b0 src off len data0, xs = [Loc b0 src, Litv (IntLit off), Litv (IntLit len)] ∧ store_lookup src s = some (Varray data0) := by
    have h := (caseCopyArrVec s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain rfl := nilRelated tail3
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0] at hh ⊢
  have cp := p.copy off len (d := none) (d' := none) hvdata0 trivial
  cases he : copy_array (data0, off) len none <;> cases hf : copy_array (dst0, off) len none <;>
    simp only [he, hf, OPTREL] at cp <;> try contradiction
  all_goals simp only [he, hf] at hh ⊢
  all_goals finishTransport p hs hh

theorem transportCopyArrArr {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (CopyArrArr) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, src, off, len, b3, dst, dstoff, data0, data1, rfl, look0, look1⟩ : ∃ b0 src off len b3 dst dstoff data0 data1, xs = [Loc b0 src, Litv (IntLit off), Litv (IntLit len), Loc b3 dst, Litv (IntLit dstoff)] ∧ store_lookup src s = some (Varray data0) ∧ store_lookup dst s = some (Varray data1) := by
    have h := (caseCopyArrArr s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.loc.mp h3
  obtain ⟨y4, _, rfl, h4, tail5⟩ := consRelated tail4
  obtain rfl := p.lit.mp h4
  obtain rfl := nilRelated tail5
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  obtain ⟨dst1, next1, hvdata1⟩ := p.getArray hs look1
  have dlen1 := transportLength hvdata1
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0, ← dlen1, look1, next1] at hh ⊢
  have cp := p.copy off len (d := (some (data1, dstoff))) (d' := (some (dst1, dstoff))) hvdata0 ⟨rfl, hvdata1⟩
  cases he : copy_array (data0, off) len (some (data1, dstoff)) <;> cases hf : copy_array (dst0, off) len (some (dst1, dstoff)) <;>
    simp only [he, hf, OPTREL] at cp <;> try contradiction
  all_goals simp only [he, hf] at hh ⊢
  all_goals finishTransport p hs hh

theorem transportXorAw8Str_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (XorAw8Str_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, dst, strb1arg, data0, rfl, look0⟩ : ∃ b0 dst strb1arg data0, xs = [Loc b0 dst, Litv (StrLit strb1arg)] ∧ store_lookup dst s = some (W8array data0) := by
    have h := (caseXorAw8Str_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportImplode {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Implode) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x, rfl⟩ : ∃ x, xs = [x] := by
    have h := (caseImplode s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  simp only [p.readChars h0] at hh ⊢
  finishTransport p hs hh

theorem transportExplode {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Explode) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨str, rfl⟩ : ∃ str, xs = [Litv (StrLit str)] := by
    have h := (caseExplode s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportStrsub {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Strsub) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨str, i, rfl⟩ : ∃ str i, xs = [Litv (StrLit str), Litv (IntLit i)] := by
    have h := (caseStrsub s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportStrsub_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Strsub_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨str, i, rfl⟩ : ∃ str i, xs = [Litv (StrLit str), Litv (IntLit i)] := by
    have h := (caseStrsub_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportStrScanEq {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (StrScanEq) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨start, «end», c, str, rfl⟩ : ∃ start «end» c str, xs = [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] := by
    have h := (caseStrScanEq s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.lit.mp h3
  obtain rfl := nilRelated tail4
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportStrScanNeq {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (StrScanNeq) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨start, «end», c, str, rfl⟩ : ∃ start «end» c str, xs = [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] := by
    have h := (caseStrScanNeq s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := p.lit.mp h2
  obtain ⟨y3, _, rfl, h3, tail4⟩ := consRelated tail3
  obtain rfl := p.lit.mp h3
  obtain rfl := nilRelated tail4
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportStrlen {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Strlen) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨str, rfl⟩ : ∃ str, xs = [Litv (StrLit str)] := by
    have h := (caseStrlen s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportStrcat {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Strcat) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x, zs0, str, _, rfl, he0, hstr, _, _⟩ := (caseStrcat s f xs (s', f') r).mp hh
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := nilRelated tail1
  obtain ⟨ws0, hf0, hr0⟩ := p.readList h0 he0
  dsimp only [do_app] at hh ⊢
  simp only [he0, hf0, p.readString hr0] at hh ⊢
  finishTransport p hs hh

theorem transportVfromList {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (VfromList) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x, zs0, _, rfl, he0, _, _⟩ := (caseVfromList s f xs (s', f') r).mp hh
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := nilRelated tail1
  obtain ⟨ws0, hf0, hr0⟩ := p.readList h0 he0
  dsimp only [do_app] at hh ⊢
  simp only [he0, hf0] at hh ⊢
  finishTransport p hs hh

theorem transportVsub_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Vsub_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨vs, i, rfl⟩ : ∃ vs i, xs = [Vectorv vs, Litv (IntLit i)] := by
    have h := (caseVsub_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨ws0, rfl, hv0⟩ := p.vec.mp h0
  have len0 := transportLength hv0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [← len0] at hh ⊢
  finishTransport p hs hh

theorem transportVsub {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Vsub) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨vs, i, rfl⟩ : ∃ vs i, xs = [Vectorv vs, Litv (IntLit i)] := by
    have h := (caseVsub s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨ws0, rfl, hv0⟩ := p.vec.mp h0
  have len0 := transportLength hv0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [← len0] at hh ⊢
  finishTransport p hs hh

theorem transportVlength {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Vlength) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨vs, rfl⟩ : ∃ vs, xs = [Vectorv vs] := by
    have h := (caseVlength s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨ws0, rfl, hv0⟩ := p.vec.mp h0
  have len0 := transportLength hv0
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  simp only [← len0] at hh ⊢
  finishTransport p hs hh

theorem transportAalloc {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aalloc) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨n, x, rfl⟩ : ∃ n x, xs = [Litv (IntLit n), x] := by
    have h := (caseAalloc s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [store_alloc, ← p.lengths hs] at hh ⊢
  finishTransport p hs hh

theorem transportAallocEmpty {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (AallocEmpty) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain rfl : xs = [Conv none []] := by
    have h := (caseAallocEmpty s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨zs, rfl, hz⟩ := p.con.mp h0
  obtain rfl := nilRelated hz
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  simp only [store_alloc, ← p.lengths hs] at hh ⊢
  finishTransport p hs hh

theorem transportAsub {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Asub) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, data0, rfl, look0⟩ : ∃ b0 lnum i data0, xs = [Loc b0 lnum, Litv (IntLit i)] ∧ store_lookup lnum s = some (Varray data0) := by
    have h := (caseAsub s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAsub_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Asub_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, data0, rfl, look0⟩ : ∃ b0 lnum i data0, xs = [Loc b0 lnum, Litv (IntLit i)] ∧ store_lookup lnum s = some (Varray data0) := by
    have h := (caseAsub_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAlength {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Alength) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, n, data0, rfl, look0⟩ : ∃ b0 n data0, xs = [Loc b0 n] ∧ store_lookup n s = some (Varray data0) := by
    have h := (caseAlength s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain rfl := nilRelated tail1
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAupdate {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aupdate) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, x, data0, rfl, look0⟩ : ∃ b0 lnum i x data0, xs = [Loc b0 lnum, Litv (IntLit i), x] ∧ store_lookup lnum s = some (Varray data0) := by
    have h := (caseAupdate s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := nilRelated tail3
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  have hu := p.update (Num (ABS (I i))) hvdata0 h2
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportAupdate_unsafe {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Aupdate_unsafe) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, lnum, i, x, data0, rfl, look0⟩ : ∃ b0 lnum i x data0, xs = [Loc b0 lnum, Litv (IntLit i), x] ∧ store_lookup lnum s = some (Varray data0) := by
    have h := (caseAupdate_unsafe s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.loc.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain ⟨y2, _, rfl, h2, tail3⟩ := consRelated tail2
  obtain rfl := nilRelated tail3
  obtain ⟨dst0, next0, hvdata0⟩ := p.getArray hs look0
  have dlen0 := transportLength hvdata0
  have hu := p.update (Num (ABS (I i))) hvdata0 h2
  dsimp only [do_app] at hh ⊢
  simp only [← dlen0, look0, next0] at hh ⊢
  finishTransport p hs hh

theorem transportConfigGC {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (ConfigGC) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, xs = [Litv (IntLit b0), Litv (IntLit b1)] := by
    have h := (caseConfigGC s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.lit.mp h1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  finishTransport p hs hh

theorem transportFFI {φ : Type} (p : PrimitiveTransport R S T) {n} :
    TransportsApp φ R S T (FFI n) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨conf, b1, lnum, data0, rfl, look0⟩ : ∃ conf b1 lnum data0, xs = [Litv (StrLit conf), Loc b1 lnum] ∧ store_lookup lnum s = some (W8array data0) := by
    have h := (caseFFI s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := p.lit.mp h0
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := p.loc.mp h1
  obtain rfl := nilRelated tail2
  have next0 := p.getBytes hs look0
  dsimp only [do_app] at hh ⊢
  simp only [look0, next0] at hh ⊢
  cases he : call_FFI f (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) data0 with
  | FFI_final outcome =>
    simp only [he] at hh ⊢
    finishTransport p hs hh
  | FFI_return f2 ws =>
    cases hu : store_assign lnum (W8array ws) s with
    | none => simp [he, hu] at hh
    | some s2 =>
      obtain ⟨t2, ht, hst⟩ := p.setBytes hs hu
      simp only [he, hu, ht] at hh ⊢
      finishTransport p hs hh

theorem transportFromTo {φ : Type} (p : PrimitiveTransport R S T) {ty1 ty2} :
    TransportsApp φ R S T (FromTo ty1 ty2) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x, rfl⟩ : ∃ x, xs = [x] := by
    have h := (caseFromTo s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain rfl := nilRelated tail1
  dsimp only [do_app] at hh ⊢
  split at hh <;> try contradiction
  rename_i hc
  have heq := p.checked h0 hc
  subst y0
  rw [if_pos hc]
  cases he : do_conversion x ty1 ty2 with
  | none => simp [he] at hh
  | some z =>
    have hz := p.conversionResult he
    cases z <;> simp only [he] at hh ⊢ <;> finishTransport p hs hh

theorem transportTest {φ : Type} (p : PrimitiveTransport R S T) {tst test_ty} :
    TransportsApp φ R S T (Test tst test_ty) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨v1, v2, rfl⟩ : ∃ v1 v2, xs = [v1, v2] := by
    have h := (caseTest s f xs (s', f') r).mp hh
    grind
  obtain ⟨y0, _, rfl, h0, tail1⟩ := consRelated hr
  obtain ⟨y1, _, rfl, h1, tail2⟩ := consRelated tail1
  obtain rfl := nilRelated tail2
  dsimp only [do_app] at hh ⊢
  simp only [p.test tst test_ty h0 h1] at hh ⊢
  finishTransport p hs hh

theorem transportAallocFixed {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (AallocFixed) := by
  intro s t xs ys s' f f' r hs hr hh
  change some ((s ++ [Varray xs], f), Rval (Loc True (LENGTH s))) = _ at hh
  change ∃ t' q, some ((t ++ [Varray ys], f), Rval (Loc True (LENGTH t))) = some ((t', f'), q) ∧ _
  rw [← p.lengths hs]
  finishTransport p hs hh

theorem transportArith {φ : Type} (p : PrimitiveTransport R S T) {a ty} :
    TransportsApp φ R S T (Arith a ty) := by
  intro s t xs ys s' f f' r hs hr hh
  dsimp only [do_app] at hh ⊢
  split at hh <;> try contradiction
  rename_i hc
  have heq := checkedArguments p hr hc
  subst ys
  rw [if_pos hc]
  cases he : do_arith a ty xs with
  | none => simp [he] at hh
  | some z =>
    have hz := p.arithResult he
    cases z <;> simp only [he] at hh ⊢ <;> finishTransport p hs hh

theorem transportUnsafeIndexArith {φ : Type} (p : PrimitiveTransport R S T) {a} :
    TransportsApp φ R S T (UnsafeIndexArith a) := by
  intro s t xs ys s' f f' r hs hr hh
  dsimp only [do_app] at hh ⊢
  rw [p.indexArith a hs hr]
  cases he : do_unsafe_index_arith s a xs with
  | none => simp [he] at hh
  | some z =>
    have hz := p.indexedResult he
    cases z <;> simp only [he] at hh ⊢ <;> finishTransport p hs hh

theorem transportUnsafeIndexTest {φ : Type} (p : PrimitiveTransport R S T) {tst} :
    TransportsApp φ R S T (UnsafeIndexTest tst) := by
  intro s t xs ys s' f f' r hs hr hh
  dsimp only [do_app] at hh ⊢
  rw [p.indexTest tst hs hr]
  finishTransport p hs hh

theorem transportEnv_id {φ : Type} (p : PrimitiveTransport R S T) :
    TransportsApp φ R S T (Env_id) := by
  intro s t xs ys s' f f' r hs hr hh
  obtain ⟨x, _, rfl, hconv | henv⟩ := (caseEnv_id s f xs (s', f') r).mp hh
  · obtain ⟨y, _, rfl, h, hnil⟩ := consRelated hr
    obtain rfl := nilRelated hnil
    obtain ⟨a, b, rfl, _, _⟩ := hconv
    obtain ⟨ys, rfl, hys⟩ := p.con.mp h
    obtain ⟨a', _, rfl, ha, htail⟩ := consRelated hys
    obtain ⟨b', _, rfl, hb, hnil⟩ := consRelated htail
    obtain rfl := nilRelated hnil
    dsimp only [do_app] at hh ⊢
    finishTransport p hs hh
  · obtain ⟨e, g, i, rfl, _, _⟩ := henv
    obtain ⟨y, _, rfl, h, hnil⟩ := consRelated hr
    obtain rfl := nilRelated hnil
    obtain ⟨e', rfl⟩ := p.env h
    have hv : R (Conv none [nat_to_v g, nat_to_v i]) (Conv none [nat_to_v g, nat_to_v i]) :=
      p.con.mpr ⟨_, rfl, p.lit.mpr rfl, p.lit.mpr rfl, trivial⟩
    dsimp only [do_app] at hh ⊢
    finishTransport p hs hh

theorem transportPrimitives {φ : Type} (p : PrimitiveTransport R S T)
    (thunks : ∀ th, TransportsApp φ R S T (ThunkOp th)) (o : op) : TransportsApp φ R S T o := by
  cases o with
  | ListAppend => exact transportListAppend p
  | Equality => exact transportEquality p
  | PolyCompare => exact transportPolyCompare p
  | Opassign => exact transportOpassign p
  | Opref => exact transportOpref p
  | Opderef => exact transportOpderef p
  | Aw8alloc => exact transportAw8alloc p
  | Aw8sub => exact transportAw8sub p
  | Aw8sub_unsafe => exact transportAw8sub_unsafe p
  | Aw8ScanEq => exact transportAw8ScanEq p
  | Aw8ScanNeq => exact transportAw8ScanNeq p
  | Aw8length => exact transportAw8length p
  | Aw8update => exact transportAw8update p
  | Aw8update_unsafe => exact transportAw8update_unsafe p
  | Aw8subBit => exact transportAw8subBit p
  | Aw8updateBit => exact transportAw8updateBit p
  | Aw8subBit_unsafe => exact transportAw8subBit_unsafe p
  | Aw8updateBit_unsafe => exact transportAw8updateBit_unsafe p
  | CopyStrStr => exact transportCopyStrStr p
  | CopyStrAw8 => exact transportCopyStrAw8 p
  | CopyAw8Str => exact transportCopyAw8Str p
  | CopyAw8Aw8 => exact transportCopyAw8Aw8 p
  | CopyVecVec => exact transportCopyVecVec p
  | CopyVecArr => exact transportCopyVecArr p
  | CopyArrVec => exact transportCopyArrVec p
  | CopyArrArr => exact transportCopyArrArr p
  | XorAw8Str_unsafe => exact transportXorAw8Str_unsafe p
  | Implode => exact transportImplode p
  | Explode => exact transportExplode p
  | Strsub => exact transportStrsub p
  | Strsub_unsafe => exact transportStrsub_unsafe p
  | StrScanEq => exact transportStrScanEq p
  | StrScanNeq => exact transportStrScanNeq p
  | Strlen => exact transportStrlen p
  | Strcat => exact transportStrcat p
  | VfromList => exact transportVfromList p
  | Vsub_unsafe => exact transportVsub_unsafe p
  | Vsub => exact transportVsub p
  | Vlength => exact transportVlength p
  | Aalloc => exact transportAalloc p
  | AallocEmpty => exact transportAallocEmpty p
  | Asub => exact transportAsub p
  | Asub_unsafe => exact transportAsub_unsafe p
  | Alength => exact transportAlength p
  | Aupdate => exact transportAupdate p
  | Aupdate_unsafe => exact transportAupdate_unsafe p
  | ConfigGC => exact transportConfigGC p
  | FFI _ => exact transportFFI p
  | FromTo _ _ => exact transportFromTo p
  | Test _ _ => exact transportTest p
  | AallocFixed => exact transportAallocFixed p
  | Arith _ _ => exact transportArith p
  | UnsafeIndexArith _ => exact transportUnsafeIndexArith p
  | UnsafeIndexTest _ => exact transportUnsafeIndexTest p
  | Env_id => exact transportEnv_id p
  | ThunkOp th => exact thunks th
  | _ => intro _ _ _ _ _ _ _ _ _ _ h; contradiction

end Aux
