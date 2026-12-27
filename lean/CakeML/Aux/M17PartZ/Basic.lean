import CakeML.Aux.M17PartT.Trees

noncomputable section
namespace Aux.M17PartZ
open HOL Classical sptree semanticPrimitives

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def conv (f : dataSem.v → bvlSem.v) : bvlSem.ref dataSem.v → bvlSem.ref bvlSem.v
  | .ValueArray xs => .ValueArray (xs.map f)
  | .ByteArray b bs => .ByteArray b bs
  | .Thunk m x => .Thunk m (f x)
  | .MutBlock tag b l x u => .MutBlock tag b (l.map f) (f x) (u.map f)

def Refs (f : dataSem.v → bvlSem.v) (r : fmap Nat (bvlSem.ref bvlSem.v))
    (t : spt (bvlSem.ref dataSem.v)) :=
  ∀ n, FLOOKUP r n = OPTION_MAP (conv f) (lookup n t)

def Rel {α β : Type} (f : dataSem.v → bvlSem.v) (r : bviSem.state α β)
    (t : dataSem.state α β) : Prop :=
  r.clock = t.clock ∧ r.arch_width = t.arch_width ∧
    (wf r.code ∧ wf t.code ∧ domain r.code = domain t.code ∧
      ∀ n e a md, lookup n r.code = some (a, e, md) →
        lookup n t.code = some (a, bvi_to_data.compile_exp a e, md)) ∧
    t.compile_oracle = PAIR_MAP I bvi_to_data.compile_prog ∘ r.compile_oracle ∧
    (r.compile = fun cfg prog => t.compile cfg (bvi_to_data.compile_prog prog)) ∧
    (∀ n, FLOOKUP r.refs n = lookup n (map (conv f) t.refs)) ∧
    r.ffi = t.ffi ∧ r.global = t.global ∧ t.ptr_eq_oracle = r.ptr_eq_oracle

class Laws (f : dataSem.v → bvlSem.v) : Prop where
  num : ∀ i, f (.Number i) = .Number i
  word : ∀ w, f (.Word64 w) = .Word64 w
  code : ∀ n, f (.CodePtr n) = .CodePtr n
  ptr : ∀ b p, f (.RefPtr b p) = .RefPtr b p
  block : ∀ s n xs, f (.Block s n xs) = .Block n (xs.map f)
  bool : ∀ b, f (dataSem.Boolv b) = bvlSem.Boolv b
  unit : f dataSem.Unit = bvlSem.Unit
  least : ∀ r t, (∀ n, FLOOKUP r n = lookup n (map (conv f) t)) →
    (LEAST fun p => ¬ IN p (FDOM r)) = LEAST fun p => ¬ IN p (domain t)

variable {α β : Type} {f : dataSem.v → bvlSem.v} [Laws f]
  {r : bviSem.state α β} {t : dataSem.state α β}

def Sim {α β : Type} (f : dataSem.v → bvlSem.v) (r : bviSem.state α β)
    (t : dataSem.state α β) (op : closLang.op) : Prop :=
  ∀ z res s, bviSem.do_app op (z.map f) r = Rval (res, s) →
    ∃ u v, dataSem.do_app_aux op z t = Rval (v, u) ∧ res = f v ∧ Rel f s u

theorem refs (h : Rel f r t) : Refs f r.refs t.refs := by
  intro n
  rw [h.2.2.2.2.2.1, Aux.lookup_map, M17PartT.omap]

theorem upd (h : Rel f r t) (p : Nat) (x : bvlSem.ref dataSem.v) :
    Rel f {r with refs := FUPDATE r.refs (p, conv f x)}
      {t with refs := sptree.insert p x t.refs} := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  intro n
  rw [Aux.lookup_map, ← M17PartT.omap]
  exact M17PartT.update (refs h) p x n

theorem getMap (xs : List dataSem.v) (i : Nat) (hi : i < xs.length) :
    EL i (xs.map f) = f (EL i xs) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [EL, HD] at *
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs => exact ih xs (Nat.lt_of_succ_lt_succ hi)

theorem updateMap (xs : List dataSem.v) (x : dataSem.v) (i : Nat) :
    LUPDATE (f x) i (xs.map f) = (LUPDATE x i xs).map f := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [LUPDATE, ih]

theorem label (h : Rel f r t) (n : Nat) : Sim f r t (.Label n) := by
  intro z res s e
  cases z <;> by_cases hd : domain r.code n <;>
    simp [bviSem.do_app, bviSem.do_app_aux, hd] at e
  rcases e with ⟨rfl, rfl⟩
  rw [h.2.2.1.2.2.1] at hd
  exact ⟨t, .CodePtr n, by simp [dataSem.do_app_aux, IN, hd], (Laws.code n).symm, h⟩

end Aux.M17PartZ
