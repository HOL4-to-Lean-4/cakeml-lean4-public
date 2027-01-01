import CakeML.Aux.PartA.PrefixLub
import CakeML.Aux.M9PartA.Globals
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.Semantics.FlatProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Prelude.PrefixLub
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Misc.Misc
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Proofs.SourceEvalOracleProof
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.Semantics.FlatSem
import CakeML.Compiler.Backend.Proofs.FlatTicksProof
import CakeML.Compiler.Backend.Proofs.FlatPatternProof
import CakeML.Prelude.BagImage

/-!Translation of CakeML `compiler/backend/proofs/source_to_flatProofScript.sml`: definitions and theorems.
Source and flatLang/flatSem names clash: they are written qualified or with dot notation. The source state is
`evalSem.state`, the target state is `flatSem.state`. -/

open Classical
noncomputable section
namespace Aux.M9PartA
open HOL «namespace»

theorem submap {α β : Type} [Nonempty β] {f g : fmap α β} :
    SUBMAP f g ↔ ∀ k v, FLOOKUP f k = some v → FLOOKUP g k = some v := by
  constructor
  · intro h k v hv
    unfold FLOOKUP at *
    have e := h k (by simp [FDOM, hv])
    cases hg : g.look k <;> simp_all [FDOM, FAPPLY]
  · intro h k hk
    cases hf : f.look k with
    | none => simp [FDOM, hf] at hk
    | some v =>
      have he := h k v hf
      unfold FLOOKUP at he
      simp [FDOM, FAPPLY, hf, he]

theorem rel_el {α β : Type} [Nonempty α] [Nonempty β] {R : α → β → Prop}
    {xs : List α} {ys : List β} :
    LIST_REL R xs ys ↔ LENGTH xs = LENGTH ys ∧ ∀ i, i < LENGTH xs → R (EL i xs) (EL i ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL, LENGTH]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL, LENGTH]
    | cons y ys =>
      rw [LIST_REL, ih]
      constructor
      · rintro ⟨h, hl, he⟩
        refine ⟨by simp_all [LENGTH], ?_⟩
        intro i hi
        cases i with
        | zero => exact h
        | succ i => exact he i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hl, he⟩
        exact ⟨he 0 (Nat.zero_lt_succ _), by simpa [LENGTH] using hl,
          fun i hi => he (i+1) (Nat.succ_lt_succ hi)⟩

theorem below {α : Type} [Nonempty α] {xs : List α} {i : Nat} (h : i < LENGTH xs)
    (ys : List α) : EL i (xs ++ ys) = EL i xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem after {α : Type} [Nonempty α] (xs ys : List α) (i : Nat) :
    EL (LENGTH xs + i) (xs ++ ys) = EL i ys := by
  induction xs <;> simp_all [EL, LENGTH, TL, Nat.succ_add]

theorem filter_id {α : Type} {P : α → Prop} {xs : List α} :
    FILTER P xs = xs ↔ EVERY P xs := by
  have len (ys : List α) : (FILTER P ys).length ≤ ys.length := by
    induction ys with
    | nil => simp [FILTER]
    | cons y ys ih => by_cases h : P y <;> simp [FILTER,h] <;> omega
  induction xs with
  | nil => simp [EVERY, FILTER]
  | cons x xs ih =>
    by_cases h : P x
    · simp [EVERY, FILTER, h, ih]
    · simp [EVERY, FILTER, h]
      intro he
      have hl := len xs
      rw [he, List.length_cons] at hl
      omega

end Aux.M9PartA

namespace source_to_flatProof
open Aux.M9PartA
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)

/- HOL4: LENGTH (compile_exps t m es) = LENGTH es -/
theorem compile_exps_length {t : List mlstring} {m : environment} {es : List ast.exp} :
    LENGTH (compile_exps t m es) = LENGTH es := by
  induction es <;> simp_all [LENGTH, compile_exps]

/- HOL4: !f g l. MAPi f (MAP g l) = MAPi (\i x. f i (g x)) l -/
theorem mapi_map {α β γ : Type} :
    ∀ (f : Nat → α → β) (g : γ → α) (l : List γ),
      MAPi f (MAP g l) = MAPi (fun i x => f i (g x)) l := by
  intro f g l
  induction l generalizing f <;> simp_all [MAP, MAPi]

/- HOL4: (λ(p1,p1',p2). p1) = FST -/
theorem fst_lem {α β γ : Type} :
    (fun (p1, _, _) => p1 : α × β × γ → α) = Prod.fst := by
  rfl

/- HOL4: FUNION x y SUBMAP z ∧ DISJOINT (FDOM x) (FDOM y) ⇒ y SUBMAP z -/
theorem funion_submap {α β : Type} [Nonempty β] {x y z : fmap α β} :
    SUBMAP (FUNION x y) z ∧ DISJOINT (FDOM x) (FDOM y) → SUBMAP y z := by
  rw [submap, submap]
  rintro ⟨h,d⟩ k v hv
  apply h
  unfold DISJOINT at d
  have hd := congrFun d k
  unfold FLOOKUP at *
  cases e : x.look k <;> simp_all [FUNION, INTER, EMPTY, FDOM]

/- HOL4: (x ⊌ y) SUBMAP z ∧
   FLOOKUP (x ⊌ y) k = SOME v
   ⇒
   FLOOKUP z k = SOME v -/
theorem flookup_funion_submap {α β : Type} [Nonempty β] {x y z : fmap α β} {k : α} {v : β} :
    SUBMAP (FUNION x y) z ∧ FLOOKUP (FUNION x y) k = some v → FLOOKUP z k = some v := by
  exact fun h => submap.mp h.1 _ _ h.2

/- HOL4: ∀ls f. FILTER P (MAPi f ls) = MAPi f ls ⇔
   (∀n. n < LENGTH ls ⇒ P (f n (EL n ls))) -/
theorem FILTER_MAPi_ID {α β : Type} [Nonempty α] {P : β → Prop} :
    ∀ (ls : List α) (f : Nat → α → β),
      FILTER P (MAPi f ls) = MAPi f ls ↔ (∀ n, n < LENGTH ls → P (f n (EL n ls))) := by
  intro ls f
  rw [filter_id]
  induction ls generalizing f with
  | nil => simp [MAPi, EVERY, LENGTH]
  | cons a ls ih =>
    simp only [MAPi, EVERY]
    rw [ih]
    constructor
    · rintro ⟨h, hs⟩ (_|n) hn
      · exact h
      · exact hs n (Nat.lt_of_succ_lt_succ hn)
    · intro h
      exact ⟨h 0 (Nat.zero_lt_succ _), fun n hn => h (n+1) (Nat.succ_lt_succ hn)⟩

/- HOL4: bind_locals ts locals comp_map =
    nsBindList (MAP2 (\t x. (x, Local t x)) ts locals) comp_map -/
def bind_locals {μ : Type} (ts : List backend_common.tra) (locals : List mlstring)
    (comp_map : «namespace» μ mlstring var_name) : «namespace» μ mlstring var_name :=
  nsBindList (MAP2 (fun t x => (x, Local t x)) ts locals) comp_map

/- HOL4: ∀funs.
  nsAppend (alist_to_ns (MAP (λx. (x,Local t x)) (MAP FST funs))) (bind_locals ts locals comp_map) =
  bind_locals (REPLICATE (LENGTH funs) t ++ ts) (MAP FST funs ++ locals) comp_map -/
theorem nsAppend_bind_locals {μ β : Type} {t : backend_common.tra} {ts : List backend_common.tra}
    {locals : List mlstring} {comp_map : «namespace» μ mlstring var_name} :
    ∀ funs : List (mlstring × β),
      nsAppend (alist_to_ns (MAP (fun x => (x, Local t x)) (MAP Prod.fst funs)))
          (bind_locals ts locals comp_map) =
        bind_locals (REPLICATE (LENGTH funs) t ++ ts) (MAP Prod.fst funs ++ locals) comp_map := by
  intro funs
  induction funs with
  | nil =>
    simp only [MAP, List.map_nil, LENGTH, List.length_nil, REPLICATE, List.nil_append]
    cases bind_locals ts locals comp_map
    rfl
  | cons a xs ih =>
    simp only [MAP, List.map_cons, LENGTH, List.length_cons, REPLICATE, List.cons_append]
    change _ = nsBind a.1 (Local t a.1) (bind_locals _ _ comp_map)
    rw [← ih]
    cases bind_locals ts locals comp_map
    rfl

/- HOL4: ∀ls.
  ∃tss.
  nsBindList (pat_tups t ls) (bind_locals ts locals comp_map) =
  bind_locals (tss ++ ts) (ls ++ locals) comp_map ∧
  LENGTH tss = LENGTH ls -/
theorem nsBindList_pat_tups_bind_locals {μ : Type} {t : backend_common.tra}
    {ts : List backend_common.tra} {locals : List mlstring}
    {comp_map : «namespace» μ mlstring var_name} :
    ∀ ls : List mlstring, ∃ tss : List backend_common.tra,
      nsBindList (pat_tups t ls) (bind_locals ts locals comp_map) =
        bind_locals (tss ++ ts) (ls ++ locals) comp_map ∧
      LENGTH tss = LENGTH ls := by
  intro ls
  induction ls with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨ts', he, hl⟩ := ih
    refine ⟨mk_cons t (LENGTH xs + 1) :: ts', ?_, by simp_all [LENGTH]⟩
    exact congrArg (nsBind a (Local (mk_cons t (LENGTH xs + 1)) a)) he

/- HOL4: x ∉ FDOM f ==>
  (f |+ (x,y) ⊑ g <=> FLOOKUP g x = SOME y /\ f ⊑ g) -/
theorem submap_distinct_fupdate_flookup {α β : Type} [Nonempty β] {f g : fmap α β} {x : α} {y : β} :
    ¬ x ∈ FDOM f →
    (SUBMAP (FUPDATE f (x, y)) g ↔ FLOOKUP g x = some y ∧ SUBMAP f g) := by
  intro hx
  change ¬ FDOM f x at hx
  rw [submap, submap]
  constructor
  · intro h
    refine ⟨h x y (by simp [FLOOKUP,FUPDATE]), ?_⟩
    intro k v hv
    apply h
    by_cases e : k = x
    · subst k; unfold FLOOKUP at hv; simp [FDOM,hv] at hx
    · simpa [FLOOKUP, FUPDATE,e] using hv
  · rintro ⟨h,hs⟩ k v hv
    by_cases e : k = x
    · subst k; simp [FLOOKUP,FUPDATE] at hv; exact hv ▸ h
    · exact hs k v (by simpa [FLOOKUP,FUPDATE,e] using hv)

/- HOL4: (f |+ (x,y) ⊑ g <=> FLOOKUP g x = SOME y /\ f \\ x ⊑ g) -/
theorem submap_fupdate_flookup {α β : Type} [Nonempty β] {f g : fmap α β} {x : α} {y : β} :
    SUBMAP (FUPDATE f (x, y)) g ↔ FLOOKUP g x = some y ∧ SUBMAP (fdomsub f x) g := by
  rw [submap, submap]
  constructor
  · intro h
    refine ⟨h x y (by simp [FLOOKUP,FUPDATE]), ?_⟩
    intro k v hv
    apply h
    by_cases e : k = x <;> simp_all [FLOOKUP,FUPDATE,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY]
  · rintro ⟨h,hs⟩ k v hv
    by_cases e : k = x
    · subst k; simp [FLOOKUP,FUPDATE] at hv; exact hv ▸ h
    · apply hs
      simpa [FLOOKUP,FUPDATE,e,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY] using hv

/- HOL4: Datatype:
  global_env =
    <| v : flatSem$v option list; c : (ctor_id # type_id) # num |-> stamp;
        tys : num |-> (ctor_id # num) list |> -/
structure global_env where
  v : List (Option flatSem.v)
  c : fmap ((ctor_id × type_id) × Nat) stamp
  tys : fmap Nat (List (ctor_id × Nat))

instance : Inhabited global_env := ⟨⟨[], FEMPTY, FEMPTY⟩⟩

/- HOL4: has_bools genv ⇔
    FLOOKUP genv ((true_tag, SOME bool_id), 0n) = SOME (TypeStamp «True» bool_type_num 1) ∧
    FLOOKUP genv ((false_tag, SOME bool_id), 0n) = SOME (TypeStamp «False» bool_type_num 0) -/
def has_bools (genv : fmap ((ctor_id × type_id) × Nat) stamp) : Prop :=
  FLOOKUP genv ((true_tag, some bool_id), 0) = some (TypeStamp (mlit "True") bool_type_num 1) ∧
  FLOOKUP genv ((false_tag, some bool_id), 0) = some (TypeStamp (mlit "False") bool_type_num 0)

/- HOL4: has_lists genv ⇔
    FLOOKUP genv ((cons_tag, SOME list_id), 2n) = SOME (TypeStamp «::» list_type_num 1) ∧
    FLOOKUP genv ((nil_tag, SOME list_id), 0n) = SOME (TypeStamp «[]» list_type_num 0) -/
def has_lists (genv : fmap ((ctor_id × type_id) × Nat) stamp) : Prop :=
  FLOOKUP genv ((cons_tag, some list_id), 2) = some (TypeStamp (mlit "::") list_type_num 1) ∧
  FLOOKUP genv ((nil_tag, some list_id), 0) = some (TypeStamp (mlit "[]") list_type_num 0)

/- HOL4: has_exns genv ⇔
    FLOOKUP genv ((div_tag, NONE), 0n) = SOME div_stamp ∧
    FLOOKUP genv ((chr_tag, NONE), 0n) = SOME chr_stamp ∧
    FLOOKUP genv ((subscript_tag, NONE), 0n) = SOME subscript_stamp ∧
    FLOOKUP genv ((bind_tag, NONE), 0n) = SOME bind_stamp

The type parameter is the type of the type identifier (HOL4 leaves it general). -/
def has_exns {τ : Type} (genv : fmap ((Nat × Option τ) × Nat) stamp) : Prop :=
  FLOOKUP genv ((div_tag, none), 0) = some div_stamp ∧
  FLOOKUP genv ((chr_tag, none), 0) = some chr_stamp ∧
  FLOOKUP genv ((subscript_tag, none), 0) = some subscript_stamp ∧
  FLOOKUP genv ((bind_tag, none), 0) = some bind_stamp

/- HOL4: genv_c_order_ok genv_c ⇔
    !tag1 tag2 tid arity1 arity2 name1 name2 ty pos1 pos2.
      FLOOKUP genv_c ((tag1,SOME tid),arity1) = SOME (TypeStamp name1 ty pos1) ∧
      FLOOKUP genv_c ((tag2,SOME tid),arity2) = SOME (TypeStamp name2 ty pos2) ∧
      (arity1 = 0n ⇔ arity2 = 0n) ⇒
      [HOL4 proof text removed]
      (pos1 = pos2 ⇒ name1 = name2 ∧ arity1 = arity2) -/
def genv_c_order_ok {τ : Type} (genv_c : fmap ((Nat × Option τ) × Nat) stamp) : Prop :=
  ∀ (tag1 tag2 : Nat) (tid : τ) (arity1 arity2 : Nat) (name1 name2 : mlstring) (ty pos1 pos2 : Nat),
    FLOOKUP genv_c ((tag1, some tid), arity1) = some (TypeStamp name1 ty pos1) ∧
    FLOOKUP genv_c ((tag2, some tid), arity2) = some (TypeStamp name2 ty pos2) ∧
    (arity1 = 0 ↔ arity2 = 0) →
    compare_int (Int.ofNat tag1) (Int.ofNat tag2) = compare_int (Int.ofNat pos1) (Int.ofNat pos2) ∧
    (pos1 = pos2 → name1 = name2 ∧ arity1 = arity2)

/- HOL4: genv_c_ok genv_c ⇔
    has_bools genv_c ∧
    has_exns genv_c ∧
    has_lists genv_c ∧
    genv_c_order_ok genv_c ∧
    (!cn1 cn2 l1 l2 stamp1 stamp2.
      FLOOKUP genv_c (cn1,l1) = SOME stamp1 ∧
      FLOOKUP genv_c (cn2,l2) = SOME stamp2
      ⇒
      (ctor_same_type (SOME stamp1) (SOME stamp2) ⇔ ctor_same_type (SOME cn1) (SOME cn2))) ∧
    (!cn1 cn2 l1 l2 stamp.
      FLOOKUP genv_c (cn1,l1) = SOME stamp ∧
      FLOOKUP genv_c (cn2,l2) = SOME stamp
      ⇒
      cn1 = cn2 ∧ l1 = l2) -/
def genv_c_ok (genv_c : fmap ((ctor_id × type_id) × Nat) stamp) : Prop :=
  has_bools genv_c ∧ has_exns genv_c ∧ has_lists genv_c ∧ genv_c_order_ok genv_c ∧
  (∀ cn1 cn2 l1 l2 stamp1 stamp2,
    FLOOKUP genv_c (cn1, l1) = some stamp1 ∧ FLOOKUP genv_c (cn2, l2) = some stamp2 →
    (semanticPrimitives.ctor_same_type (some stamp1) (some stamp2) ↔
      flatSem.ctor_same_type (some cn1) (some cn2))) ∧
  (∀ cn1 cn2 l1 l2 stamp,
    FLOOKUP genv_c (cn1, l1) = some stamp ∧ FLOOKUP genv_c (cn2, l2) = some stamp →
    cn1 = cn2 ∧ l1 = l2)

/- HOL4: genv_c_ok c ∧ FLOOKUP c (cn1,arity1) = SOME stamp1 ∧
  FLOOKUP c (cn2,arity2) = SOME stamp2 ⇒
  (ctor_same_type (SOME stamp1) (SOME stamp2) ⇔
   [HOL4 proof text removed]
  (stamp1 = stamp2 ⇔ cn1 = cn2 ∧ arity1 = arity2) -/
theorem genv_c_ok_lookup {c : fmap ((ctor_id × type_id) × Nat) stamp} {cn1 cn2 : ctor_id × type_id}
    {arity1 arity2 : Nat} {stamp1 stamp2 : stamp} :
    genv_c_ok c ∧ FLOOKUP c (cn1, arity1) = some stamp1 ∧ FLOOKUP c (cn2, arity2) = some stamp2 →
    (semanticPrimitives.ctor_same_type (some stamp1) (some stamp2) ↔
      flatSem.ctor_same_type (some cn1) (some cn2)) ∧
    (stamp1 = stamp2 ↔ cn1 = cn2 ∧ arity1 = arity2) := by
  rintro ⟨⟨_,_,_,_,h,hi⟩,a,b⟩
  refine ⟨h _ _ _ _ _ _ ⟨a,b⟩, ?_, ?_⟩
  · rintro rfl
    exact hi _ _ _ _ _ ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩
    exact Option.some.inj (a.symm.trans b)

/- HOL4: genv_c_ok c ∧ FLOOKUP c (cn,arity) = SOME stamp ⇒
  (same_type (ExnStamp 0) stamp ⇔ SND cn = NONE) -/
theorem genv_c_ok_exn {c : fmap ((ctor_id × type_id) × Nat) stamp} {cn : ctor_id × type_id}
    {arity : Nat} {stamp : stamp} :
    genv_c_ok c ∧ FLOOKUP c (cn, arity) = some stamp →
    (semanticPrimitives.same_type (ExnStamp 0) stamp ↔ cn.2 = none) := by
  rintro ⟨h,he⟩
  have ht := (genv_c_ok_lookup ⟨h,h.2.1.1,he⟩).1
  cases stamp <;> simpa [semanticPrimitives.ctor_same_type, semanticPrimitives.same_type, div_stamp, flatSem.ctor_same_type, eq_comm] using ht

/- HOL4: genv_c_tys_ok genv_c genv_tys ⇔
  !cn ty_id arity.
    ((cn, SOME ty_id), arity) IN FDOM genv_c ⇒
      ?ctors. FLOOKUP genv_tys ty_id = SOME ctors ∧
      MEM (cn, arity) ctors -/
def genv_c_tys_ok {α τ β γ : Type} (genv_c : fmap ((α × Option τ) × β) γ)
    (genv_tys : fmap τ (List (α × β))) : Prop :=
  ∀ cn ty_id arity, ((cn, some ty_id), arity) ∈ FDOM genv_c →
    ∃ ctors, FLOOKUP genv_tys ty_id = some ctors ∧ MEM (cn, arity) ctors

/- HOL4: glob_info_rel NoInfo (v:semanticPrimitives$v) = T ∧
  glob_info_rel (InfoLit l) v = (v = Litv l) ∧
  glob_info_rel (InfoPrim n op) v =
    (inline_op op ∧
     ((n = 1 ∧ ∃env x. v = Closure env x (App op [Var (Short x)])) ∨
      (n = 2 ∧ ∃env x y. x ≠ y ∧
         v = Closure env x (Fun y (App op [Var (Short x); Var (Short y)]))) ∨
      (n = 3 ∧ ∃env x y z. ALL_DISTINCT [x; y; z] ∧
         v = Closure env x (Fun y (Fun z
               (App op [Var (Short x); Var (Short y); Var (Short z)])))))) -/
def glob_info_rel : glob_info → semanticPrimitives.v → Prop
  | NoInfo, _ => True
  | InfoLit l, v => v = .Litv l
  | InfoPrim n op, v =>
    inline_op op ∧
    ((n = 1 ∧ ∃ env x, v = .Closure env x (.App op [.Ident (.Short x)])) ∨
     (n = 2 ∧ ∃ env x y, x ≠ y ∧
        v = .Closure env x (.Fun y (.App op [.Ident (.Short x), .Ident (.Short y)]))) ∨
     (n = 3 ∧ ∃ env x y z, ALL_DISTINCT [x, y, z] ∧
        v = .Closure env x (.Fun y (.Fun z
              (.App op [.Ident (.Short x), .Ident (.Short y), .Ident (.Short z)])))))

/- HOL4: lookup_var_rel R globals locals id value name ⇔
    case name of
    | Glob t n k =>
        n < LENGTH globals ∧ glob_info_rel k value ∧
        ∃value'. EL n globals = SOME value' ∧ R value value'
    | Local t n =>
        id = Short n ∧
        ∃value'. ALOOKUP locals n = SOME value' ∧ R value value' -/
def lookup_var_rel {β μ : Type} (R : semanticPrimitives.v → β → Prop) (globals : List (Option β))
    (locals : List (mlstring × β)) (id : id μ mlstring) (value : semanticPrimitives.v)
    (name : var_name) : Prop :=
  match name with
  | Glob _ n k =>
    n < LENGTH globals ∧ glob_info_rel k value ∧ ∃ value', EL n globals = some value' ∧ R value value'
  | Local _ n => id = .Short n ∧ ∃ value', ALOOKUP locals n = some value' ∧ R value value'

/- HOL4: lookup_env_rel R (genv:global_env) (comp_map:source_to_flat$environment)
      (env:semanticPrimitives$v sem_env) locals ⇔
    nsAll2 (lookup_var_rel R genv.v locals) env.v comp_map.v ∧
    nsAll2 (λid (arity,stamp) (cn,ty_gp).
      FLOOKUP genv.c ((cn, OPTION_MAP FST ty_gp), arity) = SOME stamp ∧
      ∀ty_id ctors. ty_gp = SOME (ty_id,ctors) ⇒
        FLOOKUP genv.tys ty_id = SOME ctors) env.c comp_map.c -/
def lookup_env_rel (R : semanticPrimitives.v → flatSem.v → Prop) (genv : global_env)
    (comp_map : environment) (env : sem_env semanticPrimitives.v) (locals : List (varN × flatSem.v)) : Prop :=
  nsAll2 (lookup_var_rel R genv.v locals) env.v comp_map.v ∧
  nsAll2 (fun _ p q =>
    FLOOKUP genv.c ((q.1, OPTION_MAP Prod.fst q.2), p.1) = some p.2 ∧
    ∀ ty_id ctors, q.2 = some (ty_id, ctors) → FLOOKUP genv.tys ty_id = some ctors) env.c comp_map.c

/- HOL4: (∀value value'. R1 value value' ⇒ R2 value value') ⇒
  lookup_var_rel R1 globals locals id value name ⇒
  lookup_var_rel R2 globals locals id value name -/
theorem lookup_var_rel_mono {β μ : Type} {R1 R2 : semanticPrimitives.v → β → Prop}
    {globals : List (Option β)} {locals : List (mlstring × β)} {id : id μ mlstring}
    {value : semanticPrimitives.v} {name : var_name} :
    (∀ value value', R1 value value' → R2 value value') →
    lookup_var_rel R1 globals locals id value name →
    lookup_var_rel R2 globals locals id value name := by
  intro hr h
  cases name <;> simp only [lookup_var_rel] at * <;> grind

/- HOL4: (∀value value'. R1 value value' ⇒ R2 value value') ⇒
  lookup_env_rel R1 genv comp_map env locals ⇒
  lookup_env_rel R2 genv comp_map env locals -/
theorem lookup_env_rel_mono {R1 R2 : semanticPrimitives.v → flatSem.v → Prop} {genv : global_env}
    {comp_map : environment} {env : sem_env semanticPrimitives.v} {locals : List (varN × flatSem.v)} :
    (∀ value value', R1 value value' → R2 value value') →
    lookup_env_rel R1 genv comp_map env locals →
    lookup_env_rel R2 genv comp_map env locals := by
  rintro h ⟨hv,hc⟩
  exact ⟨namespaceProps.nsAll2_mono _ _ _ _ (fun _ _ _ => lookup_var_rel_mono h) hv,hc⟩

/- HOL4: lookup_env_rel R genv comp_map env locals ∧
  open_dec_env path env = SOME opened ⇒
  ∃opened_map.
    open_compile_env path comp_map = SOME opened_map ∧
    lookup_env_rel R genv opened_map opened locals -/
theorem lookup_env_rel_open {R : semanticPrimitives.v → flatSem.v → Prop} {genv : global_env}
    {comp_map : environment} {env opened : sem_env semanticPrimitives.v}
    {locals : List (varN × flatSem.v)} {path : List modN} :
    lookup_env_rel R genv comp_map env locals ∧
      semanticPrimitives.open_dec_env path env = some opened →
    ∃ opened_map, open_compile_env path comp_map = some opened_map ∧
      lookup_env_rel R genv opened_map opened locals := by
  rintro ⟨⟨hv,hc⟩,ho⟩
  unfold semanticPrimitives.open_dec_env at ho
  split at ho <;> try contradiction
  rename_i vs he
  split at ho <;> try contradiction
  rename_i cs hf
  obtain ⟨vs',hvs,hr⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ _ ⟨hv, he⟩
  obtain ⟨cs',hcs,hs⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ _ ⟨hc, hf⟩
  injection ho with eq
  subst opened
  refine ⟨⟨cs',vs'⟩, by simp [open_compile_env,hvs,hcs], ?_, hs⟩
  apply namespaceProps.nsAll2_mono _ _ _ _ _ hr
  intro i a b h
  cases b <;> simp only [lookup_var_rel] at *
  · exact h
  · cases path <;> cases i <;> simp_all [mk_id,id_to_mods,id_to_n]

/- HOL4: lookup_env_rel R genv map1 env1 locals ∧
  lookup_env_rel R genv map2 env2 locals ⇒
  lookup_env_rel R genv (extend_env map1 map2)
    (extend_dec_env env1 env2) locals -/
theorem lookup_env_rel_extend {R : semanticPrimitives.v → flatSem.v → Prop} {genv : global_env}
    {map1 map2 : environment} {env1 env2 : sem_env semanticPrimitives.v}
    {locals : List (varN × flatSem.v)} :
    lookup_env_rel R genv map1 env1 locals ∧ lookup_env_rel R genv map2 env2 locals →
    lookup_env_rel R genv (extend_env map1 map2)
      (semanticPrimitives.extend_dec_env env1 env2) locals := by
  rintro ⟨⟨a,b⟩,c,d⟩
  exact ⟨namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨a,c⟩, namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨b,d⟩⟩

/- HOL4: lookup_env_rel R genv comp_map env locals ∧ R value value' ⇒
  lookup_env_rel R genv
    (comp_map with v := nsBind name (Local trace name) comp_map.v)
    (env with v := nsBind name value env.v) ((name,value')::locals) -/
theorem lookup_env_rel_bind {R : semanticPrimitives.v → flatSem.v → Prop} {genv : global_env}
    {comp_map : environment} {env : sem_env semanticPrimitives.v} {locals : List (varN × flatSem.v)}
    {value : semanticPrimitives.v} {value' : flatSem.v} {name : varN} {trace : backend_common.tra} :
    lookup_env_rel R genv comp_map env locals ∧ R value value' →
    lookup_env_rel R genv
      { comp_map with v := nsBind name (Local trace name) comp_map.v }
      { env with v := nsBind name value env.v } ((name, value') :: locals) := by
  rintro ⟨⟨⟨⟨h1,m1⟩,h2,m2⟩,hc⟩,hr⟩
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,hc⟩
  · intro i a ha
    rw [namespaceProps.Aux.nsLookup_nsBind_eq] at ha
    rw [namespaceProps.Aux.nsLookup_nsBind_eq]
    split at ha
    · subst i; cases ha
      exact ⟨_, if_pos rfl, rfl, value', by simp [ALOOKUP], hr⟩
    · rename_i hn
      obtain ⟨b,hb,h⟩ := h1 _ _ ha
      refine ⟨b, by rw [if_neg hn,hb], ?_⟩
      cases b <;> simp only [lookup_var_rel, ALOOKUP] at *
      · exact h
      · obtain ⟨rfl,h⟩ := h; simp_all [eq_comm]
  · intro path; by_cases hp : path = [] <;> simp [namespaceProps.Aux.nsLookupMod_nsBind,hp] <;> exact m1 path
  · intro i b hb
    rw [namespaceProps.Aux.nsLookup_nsBind_eq] at hb
    rw [namespaceProps.Aux.nsLookup_nsBind_eq]
    split at hb
    · subst i; cases hb
      exact ⟨_, if_pos rfl, rfl, value', by simp [ALOOKUP], hr⟩
    · rename_i hn
      obtain ⟨a,ha,h⟩ := h2 _ _ hb
      refine ⟨a, by rw [if_neg hn,ha], ?_⟩
      cases b <;> simp only [lookup_var_rel, ALOOKUP] at *
      · exact h
      · obtain ⟨rfl,h⟩ := h; simp_all [eq_comm]
  · intro path; by_cases hp : path = [] <;> simp [namespaceProps.Aux.nsLookupMod_nsBind,hp] <;> exact m2 path

/- HOL4: (!genv lit.
    v_rel genv ((Litv lit):semanticPrimitives$v) ((Litv lit):flatSem$v)) ∧
  (!genv cn cn' vs vs'.
    LIST_REL (v_rel genv) vs vs' ∧
    FLOOKUP genv.c (cn', LENGTH vs) = SOME cn
    ⇒
    v_rel genv (Conv (SOME cn) vs) (Conv (SOME cn') vs')) ∧
  (!genv vs vs'.
    LIST_REL (v_rel genv) vs vs'
    ⇒
    v_rel genv (Conv NONE vs) (Conv NONE vs')) ∧
  (!genv comp_map env x e flat_env t arg_trace.
    lookup_env_rel (v_rel genv) genv comp_map env flat_env.v
    ⇒
    v_rel genv
      (Closure env x e)
      (Closure flat_env x
        (compile_exp t
          (comp_map with v := nsBind x (Local arg_trace x) comp_map.v)
          e))) ∧
  (* For expression level let recs *)
  (!genv comp_map env funs x flat_env t ts.
    lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧
    LENGTH ts = LENGTH funs
    ⇒
    v_rel genv
      (Recclosure env funs x)
      (Recclosure flat_env
        (compile_funs t
          (comp_map with v := bind_locals ts (MAP FST funs) comp_map.v) funs)
          x)) ∧
  (* For top-level let recs *)
  (!genv comp_map env funs flat_env x y e new_vars t1 t2.
    MAP FST new_vars = MAP FST (REVERSE funs) ∧
    lookup_env_rel (v_rel genv) genv comp_map env [] ∧
    flat_env.v = [] ∧
    find_recfun x funs = SOME (y, e) ∧
    (!x. x ∈ set (MAP FST funs) ⇒
       ?n y e t1 t2 t3.
         ALOOKUP new_vars x = SOME (Glob t1 n NoInfo) ∧
         n < LENGTH genv.v ∧
         find_recfun x funs = SOME (y,e) ∧
         EL n genv.v =
           SOME (Closure flat_env y
                  (compile_exp t2 (comp_map with v := nsBindList ((y, Local t3 y)::new_vars) comp_map.v) e)))
    ⇒
    v_rel genv
      (Recclosure env funs x)
      (Closure flat_env y
        (compile_exp t1
          (comp_map with v := nsBindList ((y, Local t2 y)::new_vars) comp_map.v)
          e))) ∧
  (!genv loc b.
    v_rel genv (Loc b loc) (Loc b (loc + 1))) ∧
  (!genv vs vs'.
    LIST_REL (v_rel genv) vs vs'
    ⇒
    v_rel genv (Vectorv vs) (Vectorv vs'))

`v_rel`, `env_rel` and `global_env_inv` are one HOL4 `Inductive`. Lean needs the recursive occurrences outside
other relations, so `LIST_REL (v_rel genv)` is written with `EL`, and `lookup_env_rel (v_rel genv) genv m env l`
as three premises: the same relation with the trivial `R`, and `v_rel` on the values found through a `Glob`
entry (`EL n genv.v`) and through a `Local` entry (`ALOOKUP l n`). Both lookups are functions, so the three
premises together are equivalent to the HOL4 premise. For the empty list of locals the third one is void. -/
mutual
inductive v_rel (genv : global_env) : semanticPrimitives.v → flatSem.v → Prop where
  | litv {lit : ast.lit} : v_rel genv (.Litv lit) (.Litv lit)
  | conv_some {cn cn' vs vs'} : LENGTH vs = LENGTH vs' →
      (∀ i, i < LENGTH vs → v_rel genv (EL i vs) (EL i vs')) →
      FLOOKUP genv.c (cn', LENGTH vs) = some cn →
      v_rel genv (.Conv (some cn) vs) (.Conv (some cn') vs')
  | conv_none {vs vs'} : LENGTH vs = LENGTH vs' →
      (∀ i, i < LENGTH vs → v_rel genv (EL i vs) (EL i vs')) →
      v_rel genv (.Conv none vs) (.Conv none vs')
  | closure {comp_map : environment} {env : sem_env semanticPrimitives.v} {x : varN} {e : ast.exp}
      {flat_env : flatSem.environment flatSem.v} {t : List mlstring} {arg_trace : backend_common.tra} :
      lookup_env_rel (fun _ _ => True) genv comp_map env flat_env.v →
      (∀ i value t n k value', nsLookup env.v i = some value → nsLookup comp_map.v i = some (Glob t n k) →
        EL n genv.v = some value' → v_rel genv value value') →
      (∀ i value t n value', nsLookup env.v i = some value → nsLookup comp_map.v i = some (Local t n) →
        ALOOKUP flat_env.v n = some value' → v_rel genv value value') →
      v_rel genv (.Closure env x e)
        (.Closure flat_env x
          (compile_exp t { comp_map with v := nsBind x (Local arg_trace x) comp_map.v } e))
  | recclosure {comp_map : environment} {env : sem_env semanticPrimitives.v}
      {funs : List (varN × varN × ast.exp)} {x : varN} {flat_env : flatSem.environment flatSem.v}
      {t : List mlstring} {ts : List backend_common.tra} :
      lookup_env_rel (fun _ _ => True) genv comp_map env flat_env.v →
      (∀ i value t n k value', nsLookup env.v i = some value → nsLookup comp_map.v i = some (Glob t n k) →
        EL n genv.v = some value' → v_rel genv value value') →
      (∀ i value t n value', nsLookup env.v i = some value → nsLookup comp_map.v i = some (Local t n) →
        ALOOKUP flat_env.v n = some value' → v_rel genv value value') →
      LENGTH ts = LENGTH funs →
      v_rel genv (.Recclosure env funs x)
        (.Recclosure flat_env
          (compile_funs t { comp_map with v := bind_locals ts (MAP Prod.fst funs) comp_map.v } funs) x)
  | recclosure_top {comp_map : environment} {env : sem_env semanticPrimitives.v}
      {funs : List (varN × varN × ast.exp)} {flat_env : flatSem.environment flatSem.v} {x y : varN}
      {e : ast.exp} {new_vars : List (varN × var_name)} {t1 : List mlstring} {t2 : backend_common.tra} :
      MAP Prod.fst new_vars = MAP Prod.fst (REVERSE funs) →
      lookup_env_rel (fun _ _ => True) genv comp_map env [] →
      (∀ i value t n k value', nsLookup env.v i = some value → nsLookup comp_map.v i = some (Glob t n k) →
        EL n genv.v = some value' → v_rel genv value value') →
      flat_env.v = [] →
      find_recfun x funs = some (y, e) →
      (∀ x, MEM x (MAP Prod.fst funs) →
        ∃ (n : Nat) (y : varN) (e : ast.exp) (t1 : backend_common.tra) (t2 : List mlstring)
          (t3 : backend_common.tra),
          ALOOKUP new_vars x = some (Glob t1 n NoInfo) ∧ n < LENGTH genv.v ∧
          find_recfun x funs = some (y, e) ∧
          EL n genv.v =
            some (.Closure flat_env y
              (compile_exp t2
                { comp_map with v := nsBindList ((y, Local t3 y) :: new_vars) comp_map.v } e))) →
      v_rel genv (.Recclosure env funs x)
        (.Closure flat_env y
          (compile_exp t1 { comp_map with v := nsBindList ((y, Local t2 y) :: new_vars) comp_map.v } e))
  | loc {loc : Nat} {b : Prop} : v_rel genv (.Loc b loc) (.Loc b (loc + 1))
  | vectorv {vs vs'} : LENGTH vs = LENGTH vs' →
      (∀ i, i < LENGTH vs → v_rel genv (EL i vs) (EL i vs')) →
      v_rel genv (.Vectorv vs) (.Vectorv vs')

/- HOL4: (!genv.
    env_rel genv (nsEmpty : (modN,varN,semanticPrimitives$v) namespace) []) ∧
  (!genv x v env env' v'.
    env_rel genv env env' ∧
    v_rel genv v v'
    ⇒
    env_rel genv (nsBind x v env) ((x,v')::env')) -/
inductive env_rel (genv : global_env) :
    «namespace» modN varN semanticPrimitives.v → List (varN × flatSem.v) → Prop where
  | empty : env_rel genv nsEmpty []
  | bind {x v env env' v'} : env_rel genv env env' → v_rel genv v v' →
      env_rel genv (nsBind x v env) ((x, v') :: env')

/- HOL4: (!genv comp_map shadowers env.
    (!x v.
       x ∉ IMAGE Short shadowers ∧
       nsLookup env.v x = SOME v
       ⇒
       ?n v' t k.
         nsLookup comp_map.v x = SOME (Glob t n k) ∧
         n < LENGTH genv.v ∧
         EL n genv.v = SOME v' ∧
         v_rel genv v v' ∧ glob_info_rel k v) ∧
    (!x arity stamp.
      nsLookup env.c x = SOME (arity, stamp) ⇒
      ∃cn ty_gp. nsLookup comp_map.c x = SOME (cn, ty_gp) ∧
        FLOOKUP genv.c ((cn, OPTION_MAP FST ty_gp), arity) = SOME stamp ∧
        (! ty_id ctors. ty_gp = SOME (ty_id, ctors) ⇒
            FLOOKUP genv.tys ty_id = SOME ctors)
    )
    ⇒
    global_env_inv genv comp_map shadowers env)

The conjunct `v_rel genv v v'` under the existential is the second premise: `n`, `v'`, `t` and `k` are
determined by `x`. -/
inductive global_env_inv (genv : global_env) :
    environment → set varN → sem_env semanticPrimitives.v → Prop where
  | intro {comp_map : environment} {shadowers : set varN} {env : sem_env semanticPrimitives.v} :
      (∀ x v, ¬ x ∈ IMAGE id.Short shadowers ∧ nsLookup env.v x = some v →
        ∃ n v' t k, nsLookup comp_map.v x = some (Glob t n k) ∧ n < LENGTH genv.v ∧
          EL n genv.v = some v' ∧ glob_info_rel k v) →
      (∀ x v n v' t k, ¬ x ∈ IMAGE id.Short shadowers → nsLookup env.v x = some v →
        nsLookup comp_map.v x = some (Glob t n k) → EL n genv.v = some v' → v_rel genv v v') →
      (∀ x arity stamp, nsLookup env.c x = some (arity, stamp) →
        ∃ cn ty_gp, nsLookup comp_map.c x = some (cn, ty_gp) ∧
          FLOOKUP genv.c ((cn, OPTION_MAP Prod.fst ty_gp), arity) = some stamp ∧
          ∀ ty_id ctors, ty_gp = some (ty_id, ctors) → FLOOKUP genv.tys ty_id = some ctors) →
      global_env_inv genv comp_map shadowers env
end

/- HOL4: (∀v l genv. v_rel genv (Litv l) v ⇔ v = Litv l) ∧
  (∀vs v genv cn.
     v_rel genv (Conv cn vs) v ⇔
     (∃cn' cn'' vs''.
        cn = SOME cn' ∧ v = Conv (SOME cn'') vs'' ∧ LIST_REL (v_rel genv) vs vs'' ∧
        FLOOKUP genv.c (cn'',LENGTH vs) = SOME cn') ∨
     ∃vs''. cn = NONE ∧ v = Conv NONE vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
  (∀v l genv b. v_rel genv (Loc b l) v ⇔ v = Loc b (l + 1)) ∧
  (∀vs v genv. v_rel genv (Vectorv vs) v ⇔ ∃vs''. v = Vectorv vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
  (∀genv env'. env_rel genv nsEmpty env' ⇔ env' = []) ∧
  (∀x v genv env' env.
     env_rel genv (nsBind x v env) env' ⇔
     ∃env'³' v''. env' = (x,v'')::env'³' ∧ env_rel genv env env'³' ∧ v_rel genv v v'') ∧
  ∀v id genv e. v_rel genv (Env e id) v ⇔ F

The script computes this theorem from the rules of `v_rel`. The text above is the first conjunct of the saved
theorem `v_rel_more_eqns`, which contains it. -/
theorem v_rel_eqns :
    (∀ (v : flatSem.v) (l : ast.lit) (genv : global_env), v_rel genv (.Litv l) v ↔ v = .Litv l) ∧
    (∀ (vs : List semanticPrimitives.v) (v : flatSem.v) (genv : global_env) (cn : Option stamp),
      v_rel genv (.Conv cn vs) v ↔
        (∃ cn' cn'' vs'', cn = some cn' ∧ v = .Conv (some cn'') vs'' ∧ LIST_REL (v_rel genv) vs vs'' ∧
          FLOOKUP genv.c (cn'', LENGTH vs) = some cn') ∨
        ∃ vs'', cn = none ∧ v = .Conv none vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
    (∀ (v : flatSem.v) (l : Nat) (genv : global_env) (b : Prop),
      v_rel genv (.Loc b l) v ↔ v = .Loc b (l + 1)) ∧
    (∀ (vs : List semanticPrimitives.v) (v : flatSem.v) (genv : global_env),
      v_rel genv (.Vectorv vs) v ↔ ∃ vs'', v = .Vectorv vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
    (∀ (genv : global_env) (env' : List (varN × flatSem.v)), env_rel genv nsEmpty env' ↔ env' = []) ∧
    (∀ (x : varN) (v : semanticPrimitives.v) (genv : global_env) (env' : List (varN × flatSem.v))
        (env : «namespace» modN varN semanticPrimitives.v),
      env_rel genv (nsBind x v env) env' ↔
        ∃ env''' v'', env' = (x, v'') :: env''' ∧ env_rel genv env env''' ∧ v_rel genv v v'') ∧
    (∀ (v : flatSem.v) (id : Nat × Nat) (genv : global_env) (e : sem_env semanticPrimitives.v),
      v_rel genv (.Env e id) v ↔ False) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v l g
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .litv
  · intro vs v g cn
    simp only [rel_el]
    constructor
    · intro h
      cases h with
      | conv_some hl he hf => exact .inl ⟨_,_,_,rfl,rfl,⟨hl,he⟩,hf⟩
      | conv_none hl he => exact .inr ⟨_,rfl,rfl,hl,he⟩
    · rintro (⟨_,_,_,rfl,rfl,⟨hl,he⟩,hf⟩|⟨_,rfl,rfl,hl,he⟩)
      · exact .conv_some hl he hf
      · exact .conv_none hl he
  · intro v l g b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .loc
  · intro vs v g
    simp only [rel_el]
    constructor
    · intro h; cases h with | vectorv hl he => exact ⟨_,rfl,hl,he⟩
    · rintro ⟨_,rfl,hl,he⟩; exact .vectorv hl he
  · intro g xs
    constructor
    · intro h
      generalize e : nsEmpty = env at h
      cases h with
      | empty => rfl
      | @bind x v env => cases env; simp [nsBind, nsEmpty] at e
    · rintro rfl; exact .empty
  · intro x v g xs env
    constructor
    · intro h
      generalize e : nsBind x v env = ns at h
      cases h with
      | empty => cases env; simp [nsBind, nsEmpty] at e
      | @bind y w ns ys z h r =>
        cases env; cases ns
        simp [nsBind] at e
        obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := e
        exact ⟨_,_,rfl,h,r⟩
    · rintro ⟨_,_,rfl,h,r⟩; exact .bind h r
  · intro v i g e
    constructor <;> intro h <;> cases h

/- HOL4: ((∀v l genv. v_rel genv (Litv l) v ⇔ v = Litv l) ∧
   (∀vs v genv cn.
      v_rel genv (Conv cn vs) v ⇔
      (∃cn' cn'' vs''.
         cn = SOME cn' ∧ v = Conv (SOME cn'') vs'' ∧ LIST_REL (v_rel genv) vs vs'' ∧
         FLOOKUP genv.c (cn'',LENGTH vs) = SOME cn') ∨
      ∃vs''. cn = NONE ∧ v = Conv NONE vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
   (∀v l genv b. v_rel genv (Loc b l) v ⇔ v = Loc b (l + 1)) ∧
   (∀vs v genv. v_rel genv (Vectorv vs) v ⇔ ∃vs''. v = Vectorv vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
   (∀genv env'. env_rel genv nsEmpty env' ⇔ env' = []) ∧
   (∀x v genv env' env.
      env_rel genv (nsBind x v env) env' ⇔
      ∃env'³' v''. env' = (x,v'')::env'³' ∧ env_rel genv env env'³' ∧ v_rel genv v v'') ∧
   ∀v id genv e. v_rel genv (Env e id) v ⇔ F) ∧
  (∀v nm genv exp env.
     v_rel genv (Closure env nm exp) v ⇔
     ∃comp_map flat_env t arg_trace.
       v = Closure flat_env nm (compile_exp t (comp_map with v := nsBind nm (Local arg_trace nm) comp_map.v) exp) ∧
       lookup_env_rel (v_rel genv) genv comp_map env flat_env.v) ∧
  ∀x v genv funs env.
    v_rel genv (Recclosure env funs x) v ⇔
    (∃comp_map flat_env t ts.
       v = Recclosure flat_env (compile_funs t (comp_map with v := bind_locals ts (MAP FST funs) comp_map.v) funs) x ∧
       lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧ LENGTH ts = LENGTH funs) ∨
    ∃comp_map flat_env y e new_vars t1 t2.
      v = Closure flat_env y (compile_exp t1 (comp_map with v := nsBindList ((y,Local t2 y)::new_vars) comp_map.v) e) ∧
      MAP FST new_vars = MAP FST (REVERSE funs) ∧ lookup_env_rel (v_rel genv) genv comp_map env [] ∧ flat_env.v = [] ∧
      find_recfun x funs = SOME (y,e) ∧
      ∀x. MEM x (MAP FST funs) ⇒
          ∃n y e t1 t2 t3.
            ALOOKUP new_vars x = SOME (Glob t1 n NoInfo) ∧ n < LENGTH genv.v ∧ find_recfun x funs = SOME (y,e) ∧
            EL n genv.v =
            SOME
              (Closure flat_env y
                 (compile_exp t2 (comp_map with v := nsBindList ((y,Local t3 y)::new_vars) comp_map.v) e))

The script computes this theorem. The text is the saved statement. -/
theorem v_rel_more_eqns :
    ((∀ (v : flatSem.v) (l : ast.lit) (genv : global_env), v_rel genv (.Litv l) v ↔ v = .Litv l) ∧
     (∀ (vs : List semanticPrimitives.v) (v : flatSem.v) (genv : global_env) (cn : Option stamp),
       v_rel genv (.Conv cn vs) v ↔
         (∃ cn' cn'' vs'', cn = some cn' ∧ v = .Conv (some cn'') vs'' ∧ LIST_REL (v_rel genv) vs vs'' ∧
           FLOOKUP genv.c (cn'', LENGTH vs) = some cn') ∨
         ∃ vs'', cn = none ∧ v = .Conv none vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
     (∀ (v : flatSem.v) (l : Nat) (genv : global_env) (b : Prop),
       v_rel genv (.Loc b l) v ↔ v = .Loc b (l + 1)) ∧
     (∀ (vs : List semanticPrimitives.v) (v : flatSem.v) (genv : global_env),
       v_rel genv (.Vectorv vs) v ↔ ∃ vs'', v = .Vectorv vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
     (∀ (genv : global_env) (env' : List (varN × flatSem.v)), env_rel genv nsEmpty env' ↔ env' = []) ∧
     (∀ (x : varN) (v : semanticPrimitives.v) (genv : global_env) (env' : List (varN × flatSem.v))
         (env : «namespace» modN varN semanticPrimitives.v),
       env_rel genv (nsBind x v env) env' ↔
         ∃ env''' v'', env' = (x, v'') :: env''' ∧ env_rel genv env env''' ∧ v_rel genv v v'') ∧
     (∀ (v : flatSem.v) (id : Nat × Nat) (genv : global_env) (e : sem_env semanticPrimitives.v),
       v_rel genv (.Env e id) v ↔ False)) ∧
    (∀ (v : flatSem.v) (nm : varN) (genv : global_env) (exp : ast.exp) (env : sem_env semanticPrimitives.v),
      v_rel genv (.Closure env nm exp) v ↔
        ∃ (comp_map : environment) (flat_env : flatSem.environment flatSem.v) (t : List mlstring)
          (arg_trace : backend_common.tra),
          v = .Closure flat_env nm
            (compile_exp t { comp_map with v := nsBind nm (Local arg_trace nm) comp_map.v } exp) ∧
          lookup_env_rel (v_rel genv) genv comp_map env flat_env.v) ∧
    (∀ (x : varN) (v : flatSem.v) (genv : global_env) (funs : List (varN × varN × ast.exp))
        (env : sem_env semanticPrimitives.v),
      v_rel genv (.Recclosure env funs x) v ↔
        (∃ (comp_map : environment) (flat_env : flatSem.environment flatSem.v) (t : List mlstring)
          (ts : List backend_common.tra),
          v = .Recclosure flat_env
            (compile_funs t { comp_map with v := bind_locals ts (MAP Prod.fst funs) comp_map.v } funs) x ∧
          lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧ LENGTH ts = LENGTH funs) ∨
        ∃ (comp_map : environment) (flat_env : flatSem.environment flatSem.v) (y : varN) (e : ast.exp)
          (new_vars : List (varN × var_name)) (t1 : List mlstring) (t2 : backend_common.tra),
          v = .Closure flat_env y
            (compile_exp t1 { comp_map with v := nsBindList ((y, Local t2 y) :: new_vars) comp_map.v } e) ∧
          MAP Prod.fst new_vars = MAP Prod.fst (REVERSE funs) ∧
          lookup_env_rel (v_rel genv) genv comp_map env [] ∧ flat_env.v = [] ∧
          find_recfun x funs = some (y, e) ∧
          ∀ x, MEM x (MAP Prod.fst funs) →
            ∃ (n : Nat) (y : varN) (e : ast.exp) (t1 : backend_common.tra) (t2 : List mlstring)
              (t3 : backend_common.tra),
              ALOOKUP new_vars x = some (Glob t1 n NoInfo) ∧ n < LENGTH genv.v ∧
              find_recfun x funs = some (y, e) ∧
              EL n genv.v =
                some (.Closure flat_env y
                  (compile_exp t2
                    { comp_map with v := nsBindList ((y, Local t3 y) :: new_vars) comp_map.v } e))) := by
  have splitR (g : global_env) (m : environment) (e : sem_env semanticPrimitives.v)
      (vs : List (varN × flatSem.v)) :
      lookup_env_rel (v_rel g) g m e vs ↔
      lookup_env_rel (fun _ _ => True) g m e vs ∧
      (∀ i a t n k b, nsLookup e.v i = some a → nsLookup m.v i = some (Glob t n k) →
        EL n g.v = some b → v_rel g a b) ∧
      (∀ i a t n b, nsLookup e.v i = some a → nsLookup m.v i = some (Local t n) →
        ALOOKUP vs n = some b → v_rel g a b) := by
    constructor
    · intro h
      refine ⟨lookup_env_rel_mono (fun _ _ _ => trivial) h, ?_, ?_⟩
      · intro i a t n k b ha hn hb
        obtain ⟨c,hc,hr⟩ := h.1.1.1 i a ha
        rw [hn] at hc; cases hc
        simpa [lookup_var_rel,hb] using hr.2.2
      · intro i a t n b ha hn hb
        obtain ⟨c,hc,hr⟩ := h.1.1.1 i a ha
        rw [hn] at hc; cases hc
        simpa [lookup_var_rel,hb] using hr.2
    · rintro ⟨⟨⟨⟨h1,m1⟩,h2,m2⟩,hc⟩,hg,hl⟩
      have up (i a b) (ha : nsLookup e.v i = some a) (hb : nsLookup m.v i = some b)
          (hr : lookup_var_rel (fun _ _ => True) g.v vs i a b) :
          lookup_var_rel (v_rel g) g.v vs i a b := by
        cases b with
        | Glob t n k =>
          obtain ⟨hn,hk,c,hc,_⟩ := hr
          exact ⟨hn,hk,c,hc,hg _ _ _ _ _ _ ha hb hc⟩
        | Local t n =>
          obtain ⟨hi,c,hc,_⟩ := hr
          exact ⟨hi,c,hc,hl _ _ _ _ _ ha hb hc⟩
      refine ⟨⟨⟨?_,m1⟩,?_,m2⟩,hc⟩
      · intro i a ha
        obtain ⟨b,hb,hr⟩ := h1 _ _ ha
        exact ⟨b,hb,up i a b ha hb hr⟩
      · intro i b hb
        obtain ⟨a,ha,hr⟩ := h2 _ _ hb
        exact ⟨a,ha,up i a b ha hb hr⟩
  refine ⟨v_rel_eqns, ?_, ?_⟩
  · intro v nm g exp env
    simp only [splitR]
    constructor
    · intro h
      cases h with
      | closure a b c => exact ⟨_,_,_,_,rfl,a,b,c⟩
    · rintro ⟨_,_,_,_,rfl,a,b,c⟩; exact .closure a b c
  · intro x v g funs env
    simp only [splitR]
    constructor
    · intro h
      cases h with
      | recclosure a b c d => exact .inl ⟨_,_,_,_,rfl,⟨a,b,c⟩,d⟩
      | recclosure_top a b c d f h =>
        exact .inr ⟨_,_,_,_,_,_,_,rfl,a,⟨b,c,by simp [ALOOKUP]⟩,d,f,h⟩
    · rintro (⟨_,_,_,_,rfl,⟨a,b,c⟩,d⟩|⟨_,_,_,_,_,_,_,rfl,a,⟨b,c,_⟩,d,f,h⟩)
      · exact .recclosure a b c d
      · exact .recclosure_top a b c d f h

/- HOL4: global_env_inv genv comp_map shadowers env ⇔
  (∀x v.
     (∀x'. x ≠ Short x' ∨ x' ∉ shadowers) ∧ nsLookup env.v x = SOME v ⇒
     ∃n v' t k.
       nsLookup comp_map.v x = SOME (Glob t n k) ∧ n < LENGTH genv.v ∧ EL n genv.v = SOME v' ∧ v_rel genv v v' ∧
       glob_info_rel k v) ∧
  ∀x arity stamp.
    nsLookup env.c x = SOME (arity,stamp) ⇒
    ∃cn ty_gp.
      nsLookup comp_map.c x = SOME (cn,ty_gp) ∧ FLOOKUP genv.c ((cn,OPTION_MAP FST ty_gp),arity) = SOME stamp ∧
      ∀ty_id ctors. ty_gp = SOME (ty_id,ctors) ⇒ FLOOKUP genv.tys ty_id = SOME ctors

The script computes this theorem. The text is the saved statement. -/
theorem v_rel_global_eqn {genv : global_env} {comp_map : environment} {shadowers : set varN}
    {env : sem_env semanticPrimitives.v} :
    global_env_inv genv comp_map shadowers env ↔
      (∀ x v,
        (∀ x', x ≠ id.Short x' ∨ ¬ x' ∈ shadowers) ∧ nsLookup env.v x = some v →
        ∃ n v' t k, nsLookup comp_map.v x = some (Glob t n k) ∧ n < LENGTH genv.v ∧
          EL n genv.v = some v' ∧ v_rel genv v v' ∧ glob_info_rel k v) ∧
      (∀ x arity stamp, nsLookup env.c x = some (arity, stamp) →
        ∃ cn ty_gp, nsLookup comp_map.c x = some (cn, ty_gp) ∧
          FLOOKUP genv.c ((cn, OPTION_MAP Prod.fst ty_gp), arity) = some stamp ∧
          ∀ ty_id ctors, ty_gp = some (ty_id, ctors) → FLOOKUP genv.tys ty_id = some ctors) := by
  have eq (x : id modN varN) :
      (∀ x', x ≠ id.Short x' ∨ ¬ x' ∈ shadowers) ↔ ¬ x ∈ IMAGE id.Short shadowers := by
    change _ ↔ ¬ ∃ y, x = id.Short y ∧ y ∈ shadowers
    grind
  simp only [eq]
  constructor
  · intro h
    cases h with
    | intro h r c =>
      refine ⟨?_,c⟩
      intro x v hv
      obtain ⟨n,b,t,k,he,hn,hb,hk⟩ := h _ _ hv
      exact ⟨n,b,t,k,he,hn,hb,r _ _ _ _ _ _ hv.1 hv.2 he hb,hk⟩
  · rintro ⟨h,c⟩
    refine .intro ?_ ?_ c
    · intro x v hv
      obtain ⟨n,b,t,k,he,hn,hb,_,hk⟩ := h _ _ hv
      exact ⟨n,b,t,k,he,hn,hb,hk⟩
    · intro x v n b t k hx hv he hb
      obtain ⟨m,w,s,j,hs,_,hw,r,_⟩ := h _ _ ⟨hx,hv⟩
      rw [he] at hs; cases hs; rw [hb] at hw; cases hw; exact r

/- [HOL4 proof text removed]
  [HOL4 proof text removed] -/
theorem env_rel_LIST_REL {genv : global_env} :
    ∀ (xs : List (varN × semanticPrimitives.v)) (ys : List (varN × flatSem.v)),
      env_rel genv (alist_to_ns xs) ys ↔
        LIST_REL (fun x y => x.1 = y.1 ∧ v_rel genv x.2 y.2) xs ys := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    change env_rel genv nsEmpty ys ↔ _
    rw [v_rel_eqns.2.2.2.2.1]
    cases ys <;> simp [LIST_REL]
  | cons a xs ih =>
    obtain ⟨x,v⟩ := a
    change env_rel genv (nsBind x v (alist_to_ns xs)) ys ↔ _
    rw [v_rel_eqns.2.2.2.2.2.1]
    rcases ys with _|⟨⟨y,w⟩,ys⟩ <;> simp [LIST_REL, ih] <;> grind

/- HOL4: !genv env env'.
    env_rel genv env env'
    ⇒
    ?l. env = alist_to_ns l ∧ MAP FST l = MAP FST env' -/
theorem env_rel_dom :
    ∀ (genv : global_env) (env : «namespace» modN varN semanticPrimitives.v)
      (env' : List (varN × flatSem.v)),
      env_rel genv env env' → ∃ l, env = alist_to_ns l ∧ MAP Prod.fst l = MAP Prod.fst env' := by
  intro g env xs h
  induction h using env_rel.rec (motive_1 := fun _ _ _ => True)
      (motive_3 := fun _ _ _ _ => True) <;> try trivial
  · exact ⟨[],rfl,rfl⟩
  · rename_i x v env xs w h r ih _
    obtain ⟨l,rfl,hl⟩ := ih
    exact ⟨(x,v)::l,rfl,congrArg (List.cons x) hl⟩

/- HOL4: !genv env x v env'.
    ALOOKUP env x = SOME v ∧
    env_rel genv (alist_to_ns env) env'
    ⇒
    ?v'.
      v_rel genv v v' ∧
      ALOOKUP env' x = SOME v' -/
theorem env_rel_lookup :
    ∀ (genv : global_env) (env : List (varN × semanticPrimitives.v)) (x : varN) (v : semanticPrimitives.v)
      (env' : List (varN × flatSem.v)),
      ALOOKUP env x = some v ∧ env_rel genv (alist_to_ns env) env' →
      ∃ v', v_rel genv v v' ∧ ALOOKUP env' x = some v' := by
  intro g env x v ys
  rw [env_rel_LIST_REL]
  induction env generalizing ys with
  | nil => simp [ALOOKUP]
  | cons a xs ih =>
    obtain ⟨k,w⟩ := a
    rcases ys with _|⟨⟨j,b⟩,ys⟩
    · simp [LIST_REL]
    rintro ⟨hl,⟨rfl,hr⟩,ht⟩
    by_cases h : k = x
    · simp [ALOOKUP,h] at hl ⊢; exact hl ▸ hr
    · simp [ALOOKUP,h] at hl ⊢; exact ih _ ⟨hl,ht⟩

/- HOL4: !genv env1 env2 env1' env2'.
    env_rel genv env1 env1' ∧
    env_rel genv env2 env2'
    ⇒
    env_rel genv (nsAppend env1 env2) (env1'++env2') -/
theorem env_rel_append :
    ∀ (genv : global_env) (env1 env2 : «namespace» modN varN semanticPrimitives.v)
      (env1' env2' : List (varN × flatSem.v)),
      env_rel genv env1 env1' ∧ env_rel genv env2 env2' →
      env_rel genv (nsAppend env1 env2) (env1' ++ env2') := by
  rintro g e f xs ys ⟨a,b⟩
  obtain ⟨l,rfl,hmap⟩ := env_rel_dom _ _ _ a
  clear hmap
  rw [env_rel_LIST_REL] at a
  induction l generalizing xs with
  | nil =>
    cases xs <;> simp [LIST_REL] at a
    cases f; exact b
  | cons p l ih =>
    rcases xs with _|⟨q,xs⟩
    · contradiction
    obtain ⟨⟨he,hr⟩,ht⟩ := a
    obtain ⟨x,v⟩ := p; obtain ⟨y,w⟩ := q
    change x = y at he; subst y
    specialize ih _ ht
    cases f
    exact env_rel.bind ih hr

/- HOL4: env_rel genv (nsBind a b nsEmpty) xs <=>
  ?v. xs = [(a, v)] /\ v_rel genv b v -/
theorem env_rel_one {genv : global_env} {a : varN} {b : semanticPrimitives.v}
    {xs : List (varN × flatSem.v)} :
    env_rel genv (nsBind a b nsEmpty) xs ↔ ∃ v, xs = [(a, v)] ∧ v_rel genv b v := by
  simp [v_rel_eqns.2.2.2.2.2.1, v_rel_eqns.2.2.2.2.1] <;> grind

/- HOL4: ∀genv env2 d c b env2'. v_rel genv b d ∧ env_rel genv env2 env2' ⇒ env_rel genv (nsBind c b env2) ((c,d)::env2')

The script derives this theorem from `env_rel_append`. The text is the saved statement. -/
theorem env_rel_bind_one :
    ∀ (genv : global_env) (env2 : «namespace» modN varN semanticPrimitives.v) (d : flatSem.v) (c : varN)
      (b : semanticPrimitives.v) (env2' : List (varN × flatSem.v)),
      v_rel genv b d ∧ env_rel genv env2 env2' → env_rel genv (nsBind c b env2) ((c, d) :: env2') := by
  exact fun _ _ _ _ _ _ h => .bind h.2 h.1

/- HOL4: !genv env env_i1.
    env_rel genv (alist_to_ns env) env_i1 ⇔
    LENGTH env = LENGTH env_i1 ∧
    !n. n < LENGTH env ⇒
        (FST (EL n env) = FST (EL n env_i1)) ∧
        v_rel genv (SND (EL n env)) (SND (EL n env_i1)) -/
theorem env_rel_el :
    ∀ (genv : global_env) (env : List (varN × semanticPrimitives.v)) (env_i1 : List (varN × flatSem.v)),
      env_rel genv (alist_to_ns env) env_i1 ↔
        LENGTH env = LENGTH env_i1 ∧
        ∀ n, n < LENGTH env →
          (EL n env).1 = (EL n env_i1).1 ∧ v_rel genv (EL n env).2 (EL n env_i1).2 := by
  intro g xs ys
  rw [env_rel_LIST_REL, rel_el]

/- HOL4: ∀bindings flat_bindings traces comp_map env locals.
    env_rel genv (alist_to_ns bindings) flat_bindings ∧
    lookup_env_rel (v_rel genv) genv comp_map env locals ∧
    LENGTH traces = LENGTH flat_bindings ⇒
    lookup_env_rel (v_rel genv) genv
      (comp_map with v := bind_locals traces (MAP FST flat_bindings) comp_map.v)
      (env with v := nsAppend (alist_to_ns bindings) env.v)
      (flat_bindings ++ locals) -/
theorem lookup_env_rel_bind_locals {genv : global_env} :
    ∀ (bindings : List (varN × semanticPrimitives.v)) (flat_bindings : List (varN × flatSem.v))
      (traces : List backend_common.tra) (comp_map : environment) (env : sem_env semanticPrimitives.v)
      (locals : List (varN × flatSem.v)),
      env_rel genv (alist_to_ns bindings) flat_bindings ∧
        lookup_env_rel (v_rel genv) genv comp_map env locals ∧
        LENGTH traces = LENGTH flat_bindings →
      lookup_env_rel (v_rel genv) genv
        { comp_map with v := bind_locals traces (MAP Prod.fst flat_bindings) comp_map.v }
        { env with v := nsAppend (alist_to_ns bindings) env.v }
        (flat_bindings ++ locals) := by
  intro bs fs ts m env ls
  rw [env_rel_LIST_REL]
  induction bs generalizing fs ts with
  | nil =>
    cases fs <;> cases ts <;> simp [LIST_REL, LENGTH]
    intro h
    cases env; rename_i v c; cases v; exact h
  | cons a bs ih =>
    rcases fs with _|⟨b,fs⟩ <;> cases ts <;> simp [LENGTH, LIST_REL]
    rename_i t ts
    intro he hr ht h hl
    obtain ⟨x,v⟩ := a; obtain ⟨y,w⟩ := b
    change x = y at he; subst y
    have h' := lookup_env_rel_bind (trace := t) (name := x) ⟨ih fs ts ⟨ht,h,hl⟩,hr⟩
    cases env; rename_i vs cs; cases vs; exact h'

/- HOL4: subglobals g1 g2 ⇔
    LENGTH g1 ≤ LENGTH g2 ∧
    !n. n < LENGTH g1 ∧ IS_SOME (EL n g1) ⇒ EL n g1 = EL n g2 -/
def subglobals {α : Type} (g1 g2 : List (Option α)) : Prop :=
  LENGTH g1 ≤ LENGTH g2 ∧ ∀ n, n < LENGTH g1 ∧ IS_SOME (EL n g1) → EL n g1 = EL n g2

/- HOL4: !g. subglobals g g -/
theorem subglobals_refl {α : Type} : ∀ g : List (Option α), subglobals g g := by
  intro g; simp [subglobals]

/- HOL4: !g1 g2 g3. subglobals g1 g2 ∧ subglobals g2 g3 ⇒ subglobals g1 g3 -/
theorem subglobals_trans {α : Type} :
    ∀ g1 g2 g3 : List (Option α), subglobals g1 g2 ∧ subglobals g2 g3 → subglobals g1 g3 := by
  rintro a b c ⟨⟨hl,h⟩,hk,k⟩
  refine ⟨Nat.le_trans hl hk, ?_⟩
  intro i hi
  exact (h i hi).trans (k i ⟨Nat.lt_of_lt_of_le hi.1 hl, (h i hi) ▸ hi.2⟩)

/- HOL4: !g1 g2 g3.
    subglobals (g1 ++ g2) (g1 ++ g3) = subglobals g2 g3 ∧
    (LENGTH g2 = LENGTH g3 ⇒ subglobals (g2 ++ g1) (g3 ++ g1) = subglobals g2 g3) -/
theorem subglobals_refl_append {α : Type} :
    ∀ g1 g2 g3 : List (Option α),
      (subglobals (g1 ++ g2) (g1 ++ g3) = subglobals g2 g3) ∧
      (LENGTH g2 = LENGTH g3 → subglobals (g2 ++ g1) (g3 ++ g1) = subglobals g2 g3) := by
  intro a b c
  constructor
  · apply propext
    constructor
    · rintro ⟨hl,h⟩
      refine ⟨by simpa [LENGTH] using hl, ?_⟩
      rintro i ⟨hi,he⟩
      simpa only [after] using h (LENGTH a + i) ⟨by simpa [LENGTH] using hi,by rwa [after]⟩
    · rintro ⟨hl,h⟩
      refine ⟨by simpa [LENGTH] using hl, ?_⟩
      rintro i ⟨hi,he⟩
      by_cases e : i < LENGTH a
      · rw [below e,below e]
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
        rw [after] at he
        rw [after,after]
        exact h _ ⟨by simpa [LENGTH] using hi,he⟩
  · intro len
    apply propext
    constructor
    · rintro ⟨_,h⟩
      refine ⟨Nat.le_of_eq len,?_⟩
      rintro i ⟨hi,he⟩
      have hc : i < LENGTH c := len ▸ hi
      simpa only [below hi,below hc] using h i ⟨by simp [LENGTH] at *; omega,by rwa [below hi]⟩
    · rintro ⟨_,h⟩
      refine ⟨by simp_all [LENGTH],?_⟩
      rintro i ⟨_,he⟩
      by_cases e : i < LENGTH b
      · rw [below e] at he
        rw [below e,below (show i < LENGTH c from len ▸ e)]
        exact h _ ⟨e,he⟩
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
        rw [after,len,after]

/- HOL4: subglobals genv.v genv'.v ∧ genv.c ⊑ genv'.c ∧
  genv.tys ⊑ genv'.tys ∧
  (∀value value'. R1 value value' ⇒ R2 value value') ∧
  lookup_env_rel R1 genv comp_map env locals ⇒
  lookup_env_rel R2 genv' comp_map env locals -/
theorem lookup_env_rel_weak {genv genv' : global_env} {R1 R2 : semanticPrimitives.v → flatSem.v → Prop}
    {comp_map : environment} {env : sem_env semanticPrimitives.v} {locals : List (varN × flatSem.v)} :
    subglobals genv.v genv'.v ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧
      (∀ value value', R1 value value' → R2 value value') ∧
      lookup_env_rel R1 genv comp_map env locals →
    lookup_env_rel R2 genv' comp_map env locals := by
  rintro ⟨hs,hc,ht,hr,h⟩
  obtain ⟨hv,hn⟩ := lookup_env_rel_mono hr h
  constructor
  · apply namespaceProps.nsAll2_mono _ _ _ _ _ hv
    intro i a b hb
    cases b with
    | Local => exact hb
    | Glob t n k =>
      obtain ⟨hl,hk,v,he,r⟩ := hb
      exact ⟨Nat.lt_of_lt_of_le hl hs.1,hk,v,(hs.2 n ⟨hl,by simp [he,IS_SOME]⟩).symm.trans he,r⟩
  · apply namespaceProps.nsAll2_mono _ _ _ _ _ hn
    rintro i a b ⟨hf,hg⟩
    exact ⟨submap.mp hc _ _ hf, fun j l e => submap.mp ht _ _ (hg j l e)⟩

/- HOL4: (!genv v v'.
    v_rel genv v v'
    ⇒
    !genv'. genv.c = genv'.c ∧ genv.tys = genv'.tys ∧
        subglobals genv.v genv'.v ⇒ v_rel genv' v v') ∧
   (!genv env env'.
    env_rel genv env env'
    ⇒
    !genv'. genv.c = genv'.c ∧ genv.tys = genv'.tys ∧
        subglobals genv.v genv'.v ⇒ env_rel genv' env env') ∧
   (!genv comp_map shadowers env.
    global_env_inv genv comp_map shadowers env
    ⇒
    !genv'. genv.c = genv'.c ∧ genv.tys = genv'.tys ∧
        subglobals genv.v genv'.v ⇒ global_env_inv genv' comp_map shadowers env) -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL «namespace» source_to_flatProof source_to_flat

theorem weaken {g g' : global_env} (hc : SUBMAP g.c g'.c) (ht : SUBMAP g.tys g'.tys)
    (hs : subglobals g.v g'.v) :
    (∀ v w, v_rel g v w → v_rel g' v w) ∧
    (∀ e l, env_rel g e l → env_rel g' e l) ∧
    (∀ m s e, global_env_inv g m s e → global_env_inv g' m s e) := by
  have keep {n b} (hn : n < LENGTH g.v) (he : EL n g.v = some b) :
      n < LENGTH g'.v ∧ EL n g'.v = some b :=
    ⟨Nat.lt_of_lt_of_le hn hs.1, (hs.2 n ⟨hn,by simp [he,IS_SOME]⟩).symm.trans he⟩
  have lift {m e l} (h : lookup_env_rel (fun _ _ => True) g m e l) :=
    lookup_env_rel_weak (R2 := fun _ _ => True) ⟨hs,hc,ht,fun _ _ _ => trivial,h⟩
  have old {m e l} (h : lookup_env_rel (fun _ _ => True) g m e l)
      {i a t n k b} (ha : nsLookup e.v i = some a) (hv : nsLookup m.v i = some (Glob t n k))
      (hb : EL n g'.v = some b) : EL n g.v = some b := by
    obtain ⟨_,hx,hr⟩ := h.1.1.1 _ _ ha
    rw [hv] at hx; cases hx
    obtain ⟨hn,_,c,he,_⟩ := hr
    exact he.trans ((keep hn he).2.symm.trans hb)
  have vr : ∀ v w, v_rel g v w → v_rel g' v w := by
    intro v w h
    induction h using v_rel.rec (motive_2 := fun _ _ _ => True)
        (motive_3 := fun _ _ _ _ => True) with
    | litv => exact .litv
    | loc => exact .loc
    | conv_some hl _ hf ih => exact .conv_some hl ih (submap.mp hc _ _ hf)
    | conv_none hl _ ih => exact .conv_none hl ih
    | vectorv hl _ ih => exact .vectorv hl ih
    | closure h _ _ ih il =>
      exact .closure (lift h) (fun _ _ _ _ _ _ a b c => ih _ _ _ _ _ _ a b (old h a b c)) il
    | recclosure h _ _ len ih il =>
      exact .recclosure (lift h) (fun _ _ _ _ _ _ a b c => ih _ _ _ _ _ _ a b (old h a b c)) il len
    | recclosure_top hm h _ he hf hh ih =>
      refine .recclosure_top hm (lift h) (fun _ _ _ _ _ _ a b c => ih _ _ _ _ _ _ a b (old h a b c)) he hf ?_
      intro x hx
      obtain ⟨n,y,e,t,u,s,ha,hn,hf,he⟩ := hh x hx
      exact ⟨n,y,e,t,u,s,ha,(keep hn he).1,hf,(keep hn he).2⟩
    | _ => trivial
  refine ⟨vr,?_,?_⟩
  · intro e l h
    obtain ⟨xs,rfl,_⟩ := env_rel_dom _ _ _ h
    rw [env_rel_el] at h ⊢
    exact ⟨h.1, fun i hi => ⟨(h.2 i hi).1, vr _ _ (h.2 i hi).2⟩⟩
  · intro m s e
    rw [v_rel_global_eqn,v_rel_global_eqn]
    rintro ⟨hv,hc'⟩
    constructor
    · intro i a h
      obtain ⟨n,b,t,k,hn,hl,he,hr,hk⟩ := hv i a h
      exact ⟨n,b,t,k,hn,(keep hl he).1,(keep hl he).2,vr _ _ hr,hk⟩
    · intro i a b h
      obtain ⟨c,t,hn,hf,hg⟩ := hc' i a b h
      exact ⟨c,t,hn,submap.mp hc _ _ hf,fun j l e => submap.mp ht _ _ (hg j l e)⟩

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem v_rel_weakening :
    (∀ genv v v', v_rel genv v v' →
      ∀ genv' : global_env, genv.c = genv'.c ∧ genv.tys = genv'.tys ∧ subglobals genv.v genv'.v →
        v_rel genv' v v') ∧
    (∀ genv env env', env_rel genv env env' →
      ∀ genv' : global_env, genv.c = genv'.c ∧ genv.tys = genv'.tys ∧ subglobals genv.v genv'.v →
        env_rel genv' env env') ∧
    (∀ genv comp_map shadowers env, global_env_inv genv comp_map shadowers env →
      ∀ genv' : global_env, genv.c = genv'.c ∧ genv.tys = genv'.tys ∧ subglobals genv.v genv'.v →
        global_env_inv genv' comp_map shadowers env) := by
  have go {g g' : global_env} (h : g.c = g'.c ∧ g.tys = g'.tys ∧ subglobals g.v g'.v) :=
    weaken (g := g) (g' := g') (by rw [h.1,submap]; simp) (by rw [h.2.1,submap]; simp) h.2.2
  exact ⟨fun _ _ _ a _ h => (go h).1 _ _ a,fun _ _ _ a _ h => (go h).2.1 _ _ a,
    fun _ _ _ _ a _ h => (go h).2.2 _ _ _ a⟩

/- HOL4: (!genv v v'.
    v_rel genv v v'
    ⇒
    ∀gc. genv.c ⊑ genv'.c ∧ genv.tys ⊑ genv'.tys ∧ genv.v = genv'.v ⇒
    v_rel genv' v v') ∧
   (!genv env env'.
    env_rel genv env env'
    ⇒
    ∀gc. genv.c ⊑ genv'.c ∧ genv.tys ⊑ genv'.tys ∧ genv.v = genv'.v ⇒
    env_rel genv' env env') ∧
   (!genv comp_map shadowers env.
    global_env_inv genv comp_map shadowers env
    ⇒
    ∀gc. genv.c ⊑ genv'.c ∧ genv.tys ⊑ genv'.tys ∧ genv.v = genv'.v ⇒
    global_env_inv genv' comp_map shadowers env)

The variable `gc` does not occur in its scope, so its type is a separate type variable in each conjunct. -/
theorem v_rel_weakening2 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] {genv' : global_env} :
    (∀ (genv : global_env) v v', v_rel genv v v' →
      ∀ _gc : α, SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧ genv.v = genv'.v →
        v_rel genv' v v') ∧
    (∀ (genv : global_env) env env', env_rel genv env env' →
      ∀ _gc : β, SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧ genv.v = genv'.v →
        env_rel genv' env env') ∧
    (∀ (genv : global_env) comp_map shadowers env, global_env_inv genv comp_map shadowers env →
      ∀ _gc : γ, SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧ genv.v = genv'.v →
        global_env_inv genv' comp_map shadowers env) := by
  have go {g : global_env} (h : SUBMAP g.c genv'.c ∧ SUBMAP g.tys genv'.tys ∧ g.v = genv'.v) :=
    weaken (g := g) (g' := genv') h.1 h.2.1 (by rw [h.2.2]; apply subglobals_refl)
  exact ⟨fun _ _ _ a _ h => (go h).1 _ _ a,fun _ _ _ a _ h => (go h).2.1 _ _ a,
    fun _ _ _ _ a _ h => (go h).2.2 _ _ _ a⟩

/- HOL4: f1 SUBMAP f2 ⇒ DRESTRICT f2 (COMPL (FDOM f1)) ⊌ f1 = f2 -/
theorem drestrict_lem {α β : Type} [Nonempty β] {f1 f2 : fmap α β} :
    SUBMAP f1 f2 → FUNION (DRESTRICT f2 (COMPL (FDOM f1))) f1 = f2 := by
  intro h
  have e : (FUNION (DRESTRICT f2 (COMPL (FDOM f1))) f1).look = f2.look := by
    funext k
    cases he : f1.look k with
    | none => cases hf : f2.look k <;> simp [FUNION,DRESTRICT,COMPL,FDOM,he,hf]
    | some v =>
      have hf := submap.mp h k v he
      unfold FLOOKUP at hf
      simp [FUNION,DRESTRICT,COMPL,FDOM,he,hf]
  exact fmap.mk.injEq .. |>.mpr e

/- HOL4: !genv v v' genv'.
   v_rel genv v v' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   v_rel genv' v v' -/
theorem v_rel_weak :
    ∀ (genv : global_env) (v : semanticPrimitives.v) (v' : flatSem.v) (genv' : global_env),
      v_rel genv v v' ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧ subglobals genv.v genv'.v →
      v_rel genv' v v' := by
  rintro g v w g' ⟨a,b,c,d⟩
  exact (weaken (g := g) (g' := g') b c d).1 _ _ a

/- HOL4: !genv env env' genv'.
   env_rel genv env env' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   env_rel genv' env env' -/
theorem env_rel_weak :
    ∀ (genv : global_env) (env : «namespace» modN varN semanticPrimitives.v)
      (env' : List (varN × flatSem.v)) (genv' : global_env),
      env_rel genv env env' ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧
        subglobals genv.v genv'.v →
      env_rel genv' env env' := by
  rintro g v w g' ⟨a,b,c,d⟩
  exact (weaken (g := g) (g' := g') b c d).2.1 _ _ a

/- HOL4: !genv comp_map shadowers env genv'.
   global_env_inv genv comp_map shadowers env ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   global_env_inv genv' comp_map shadowers env -/
theorem global_env_inv_weak :
    ∀ (genv : global_env) (comp_map : environment) (shadowers : set varN)
      (env : sem_env semanticPrimitives.v) (genv' : global_env),
      global_env_inv genv comp_map shadowers env ∧ SUBMAP genv.c genv'.c ∧
        SUBMAP genv.tys genv'.tys ∧ subglobals genv.v genv'.v →
      global_env_inv genv' comp_map shadowers env := by
  rintro g v w e g' ⟨a,b,c,d⟩
  exact (weaken (g := g) (g' := g') b c d).2.2 _ _ _ a

/- HOL4: (∀genv v v'.
    f genv v v'
    ⇒
    result_rel f genv (Rval v) (Rval v')) ∧
  (∀genv v v'.
    v_rel genv v v'
    ⇒
    result_rel f genv (Rerr (Rraise v)) (Rerr (Rraise v'))) ∧
  (!genv a.
    result_rel f genv (Rerr (Rabort a)) (Rerr (Rabort a))) -/
inductive result_rel {α β : Type} (f : global_env → α → β → Prop) (genv : global_env) :
    result α semanticPrimitives.v → result β flatSem.v → Prop where
  | rval {v v'} : f genv v v' → result_rel f genv (.Rval v) (.Rval v')
  | rraise {v v'} : v_rel genv v v' → result_rel f genv (.Rerr (.Rraise v)) (.Rerr (.Rraise v'))
  | rabort {a} : result_rel f genv (.Rerr (.Rabort a)) (.Rerr (.Rabort a))

/- HOL4: (!genv v r.
    result_rel f genv (Rval v) r ⇔
      ?v'. f genv v v' ∧ r = Rval v') ∧
   (!genv v r.
    result_rel f genv (Rerr (Rraise v)) r ⇔
      ?v'. v_rel genv v v' ∧ r = Rerr (Rraise v')) ∧
   (!genv v r a.
    result_rel f genv (Rerr (Rabort a)) r ⇔
      r = Rerr (Rabort a))

The variable `v` of the third conjunct does not occur in its scope, so its type is a separate type variable. -/
theorem result_rel_eqns {α β γ : Type} [Nonempty γ] {f : global_env → α → β → Prop} :
    (∀ (genv : global_env) (v : α) (r : result β flatSem.v),
      result_rel f genv (.Rval v) r ↔ ∃ v', f genv v v' ∧ r = .Rval v') ∧
    (∀ (genv : global_env) (v : semanticPrimitives.v) (r : result β flatSem.v),
      result_rel f genv (.Rerr (.Rraise v)) r ↔ ∃ v', v_rel genv v v' ∧ r = .Rerr (.Rraise v')) ∧
    (∀ (genv : global_env) (_v : γ) (r : result β flatSem.v) (a : semanticPrimitives.abort),
      result_rel f genv (.Rerr (.Rabort a)) r ↔ r = .Rerr (.Rabort a)) := by
  refine ⟨?_,?_,?_⟩
  · intro g v r
    constructor
    · intro h; cases h; exact ⟨_,by assumption,rfl⟩
    · rintro ⟨_,h,rfl⟩; exact .rval h
  · intro g v r
    constructor
    · intro h; cases h; exact ⟨_,by assumption,rfl⟩
    · rintro ⟨_,h,rfl⟩; exact .rraise h
  · intro g v r a
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .rabort

/- HOL4: (!genv v v'.
    v_rel genv v v'
    ⇒
    sv_rel genv (Refv v) (Refv v')) ∧
  (!genv w.
    sv_rel genv (W8array w) (W8array w)) ∧
  (!genv vs vs'.
    LIST_REL (v_rel genv) vs vs'
    ⇒
    sv_rel genv (Varray vs) (Varray vs')) ∧
  (!genv m v v'.
    v_rel genv v v'
    ⇒
    sv_rel genv (Thunk m v) (Thunk m v')) -/
inductive sv_rel (genv : global_env) : store_v semanticPrimitives.v → store_v flatSem.v → Prop where
  | refv {v v'} : v_rel genv v v' → sv_rel genv (.Refv v) (.Refv v')
  | w8array {w} : sv_rel genv (.W8array w) (.W8array w)
  | varray {vs vs'} : LIST_REL (v_rel genv) vs vs' → sv_rel genv (.Varray vs) (.Varray vs')
  | thunk {m v v'} : v_rel genv v v' → sv_rel genv (.Thunk m v) (.Thunk m v')

/- HOL4: !genv sv sv' genv'.
   sv_rel genv sv sv' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   sv_rel genv' sv sv' -/
theorem sv_rel_weak :
    ∀ (genv : global_env) (sv : store_v semanticPrimitives.v) (sv' : store_v flatSem.v)
      (genv' : global_env),
      sv_rel genv sv sv' ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧
        subglobals genv.v genv'.v →
      sv_rel genv' sv sv' := by
  rintro g a b g' ⟨h,hc,ht,hs⟩
  have vr := (weaken (g := g) (g' := g') hc ht hs).1
  cases h with
  | refv h => exact .refv (vr _ _ h)
  | thunk h => exact .thunk (vr _ _ h)
  | w8array => exact .w8array
  | varray h =>
    rw [rel_el] at h
    exact .varray (rel_el.mpr ⟨h.1, fun i hi => vr _ _ (h.2 i hi)⟩)

/- HOL4: (!genv s s'.
    ~ NULL s'.refs ∧
    LIST_REL (sv_rel genv) s.refs (TL s'.refs) ∧
    s.clock = s'.clock ∧
    s.ffi = s'.ffi ∧
    s.ptr_eq_oracle = s'.ptr_eq_oracle
    ⇒
    s_rel genv s s') -/
inductive s_rel {κ φ : Type} (genv : global_env) : evalSem.state φ → flatSem.state κ φ → Prop where
  | intro {s : evalSem.state φ} {s' : flatSem.state κ φ} :
      ¬ NULL s'.refs → LIST_REL (sv_rel genv) s.refs (TL s'.refs) → s.clock = s'.clock →
      s.ffi = s'.ffi → s.ptr_eq_oracle = s'.ptr_eq_oracle → s_rel genv s s'

/- HOL4: (!genv map env (env':flatSem$v flatSem$environment).
    lookup_env_rel (v_rel genv) genv map env env'.v
    ⇒
    env_all_rel genv map env env') -/
inductive env_all_rel (genv : global_env) :
    environment → sem_env semanticPrimitives.v → flatSem.environment flatSem.v → Prop where
  | intro {map : environment} {env : sem_env semanticPrimitives.v} {env' : flatSem.environment flatSem.v} :
      lookup_env_rel (v_rel genv) genv map env env'.v → env_all_rel genv map env env'

/- HOL4: !genv map env env' genv'.
   env_all_rel genv map env env' ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   env_all_rel genv' map env env' -/
theorem env_all_rel_weak :
    ∀ (genv : global_env) (map : environment) (env : sem_env semanticPrimitives.v)
      (env' : flatSem.environment flatSem.v) (genv' : global_env),
      env_all_rel genv map env env' ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧
        subglobals genv.v genv'.v →
      env_all_rel genv' map env env' := by
  rintro g m e f g' ⟨⟨h⟩,hc,ht,hs⟩
  exact .intro (lookup_env_rel_weak ⟨hs,hc,ht,fun _ _ r => v_rel_weak _ _ _ _ ⟨r,hc,ht,hs⟩,h⟩)

/- HOL4: (match_result_rel genv env' (Match env) (Match env_i1) =
     ?env''. env = env'' ++ env' ∧ env_rel genv (alist_to_ns env'') env_i1) ∧
   (match_result_rel genv env' No_match No_match = T) ∧
   (match_result_rel genv env' Match_type_error _ = T) ∧
   (match_result_rel genv env' _ _ = F) -/
def match_result_rel (genv : global_env) (env' : List (varN × semanticPrimitives.v)) :
    match_result (List (varN × semanticPrimitives.v)) → match_result (List (varN × flatSem.v)) → Prop
  | .Match env, .Match env_i1 => ∃ env'', env = env'' ++ env' ∧ env_rel genv (alist_to_ns env'') env_i1
  | .No_match, .No_match => True
  | .Match_type_error, _ => True
  | _, _ => False

/- HOL4: match_result_rel genv env m1 m2 ==>
  (m1 = Match_type_error \/ (m1 = No_match /\ m2 = No_match)
    \/ (?env1 env2. m1 = Match env1 /\ m2 = Match env2)) -/
theorem match_result_rel_imp {genv : global_env} {env : List (varN × semanticPrimitives.v)}
    {m1 : match_result (List (varN × semanticPrimitives.v))}
    {m2 : match_result (List (varN × flatSem.v))} :
    match_result_rel genv env m1 m2 →
    (m1 = .Match_type_error ∨ (m1 = .No_match ∧ m2 = .No_match) ∨
      (∃ env1 env2, m1 = .Match env1 ∧ m2 = .Match env2)) := by
  cases m1 <;> cases m2 <;> simp [match_result_rel]

/- HOL4: genv_c_ok c ∧
  FLOOKUP c (cn1,LENGTH xs) = SOME stamp1 ∧
  FLOOKUP c (cn2,LENGTH ys) = SOME stamp2 ∧
  LENGTH xs = LENGTH xs' ∧ LENGTH ys = LENGTH ys' ∧
  (stamp1 = stamp2 ⇒ do_cmp_list xs' ys' = do_compare_list xs ys) ⇒
  do_cmp (Conv (SOME cn1) xs') (Conv (SOME cn2) ys') =
  do_compare (Conv (SOME stamp1) xs) (Conv (SOME stamp2) ys) -/
theorem do_cmp_Conv {c : fmap ((ctor_id × type_id) × Nat) stamp} {cn1 cn2 : ctor_id × type_id}
    {stamp1 stamp2 : stamp} {xs ys : List semanticPrimitives.v} {xs' ys' : List flatSem.v} :
    genv_c_ok c ∧ FLOOKUP c (cn1, LENGTH xs) = some stamp1 ∧
      FLOOKUP c (cn2, LENGTH ys) = some stamp2 ∧
      LENGTH xs = LENGTH xs' ∧ LENGTH ys = LENGTH ys' ∧
      (stamp1 = stamp2 → flatSem.do_cmp_list xs' ys' = semanticPrimitives.do_compare_list xs ys) →
    flatSem.do_cmp (.Conv (some cn1) xs') (.Conv (some cn2) ys') =
      semanticPrimitives.do_compare (.Conv (some stamp1) xs) (.Conv (some stamp2) ys) := by
  rintro ⟨hg,ha,hb,hx,hy,ih⟩
  obtain ⟨ht,hs⟩ := genv_c_ok_lookup ⟨hg,ha,hb⟩
  have hx' : NULL xs' ↔ LENGTH xs = 0 := by rw [hx]; cases xs' <;> simp [NULL,LENGTH]
  have hy' : NULL ys' ↔ LENGTH ys = 0 := by rw [hy]; cases ys' <;> simp [NULL,LENGTH]
  have hz {α : Type} (l : List α) : NULL l ↔ LENGTH l = 0 := by cases l <;> simp [NULL,LENGTH]
  rw [flatSem.do_cmp,semanticPrimitives.do_compare,← hx,← hy,← ht]
  by_cases h : semanticPrimitives.ctor_same_type (some stamp1) (some stamp2)
  case neg => simp [h]
  by_cases e : stamp1 = stamp2
  · obtain ⟨e1,e2⟩ := hs.mp e
    simp [e,e1,e2,ih e]
  have he := genv_c_ok_exn ⟨hg,ha⟩
  have hn := mt hs.mpr e
  simp only [if_false,Option.some.injEq,e,hn,flatSem.ctor_same_type,
    semanticPrimitives.ctor_same_type,hx',hy',hz]
  have hm := ht.mp h
  change cn1.2 = cn2.2 at hm
  rcases cn1 with ⟨a,_|t⟩ <;> rcases cn2 with ⟨b,_|u⟩ <;> simp at hm <;> try contradiction
  · cases stamp1 <;> simp_all [semanticPrimitives.same_type]
  · subst u
    cases stamp1 <;> cases stamp2 <;> simp [semanticPrimitives.same_type,semanticPrimitives.ctor_same_type] at h he
    rename_i x i m y j n
    subst j
    simp only [semanticPrimitives.same_type,semanticPrimitives.compare_stamp,ne_eq,not_true_eq_false,if_false]
    by_cases hl : LENGTH xs = 0 ↔ LENGTH ys = 0
    · obtain ⟨hc,hd⟩ := hg.2.2.2.1 _ _ _ _ _ _ _ _ _ _ ⟨ha,hb,hl⟩
      have hmn : m ≠ n := by
        intro eq
        obtain ⟨rfl,_⟩ := hd eq
        exact e (by rw [eq])
      have hab : a ≠ b := by
        intro eq
        simp [eq,compare_int] at hc
        have ne := (semanticPrimitives.compare_int_eq_zero (Int.ofNat m) (Int.ofNat n)).mp
        apply hmn
        apply Int.ofNat_inj.mp
        apply ne
        rw [← hg.2.2.2.1 _ _ _ _ _ _ _ _ _ _ ⟨ha,hb,hl⟩ |>.1]
        simp [eq,compare_int]
      simp [hab,hmn,hl]; exact hc
    · by_cases l : LENGTH xs = 0 <;> by_cases r : LENGTH ys = 0 <;>
        simp [l,r] at hl ⊢ <;> intro _ <;> simp [compare_int] <;> repeat' first | split | omega
      intro hy; subst ys; simp [LENGTH] at r

/- HOL4: !genv. genv_c_ok genv.c ⇒
   (!v1 v2 r v1_i1 v2_i1.
    do_compare v1 v2 = r ∧
    v_rel genv v1 v1_i1 ∧ v_rel genv v2 v2_i1 ⇒
    do_cmp v1_i1 v2_i1 = r) ∧
   (!vs1 vs2 r vs1_i1 vs2_i1.
    do_compare_list vs1 vs2 = r ∧
    LIST_REL (v_rel genv) vs1 vs1_i1 ∧
    LIST_REL (v_rel genv) vs2 vs2_i1 ⇒
    do_cmp_list vs1_i1 vs2_i1 = r) -/
theorem do_compare :
    ∀ genv : global_env, genv_c_ok genv.c →
      (∀ v1 v2 r v1_i1 v2_i1,
        semanticPrimitives.do_compare v1 v2 = r ∧ v_rel genv v1 v1_i1 ∧ v_rel genv v2 v2_i1 →
        flatSem.do_cmp v1_i1 v2_i1 = r) ∧
      (∀ vs1 vs2 r vs1_i1 vs2_i1,
        semanticPrimitives.do_compare_list vs1 vs2 = r ∧ LIST_REL (v_rel genv) vs1 vs1_i1 ∧
          LIST_REL (v_rel genv) vs2 vs2_i1 →
        flatSem.do_cmp_list vs1_i1 vs2_i1 = r) := by
  intro g hg
  let P := fun a => ∀ b x y, v_rel g a x → v_rel g b y → flatSem.do_cmp x y = semanticPrimitives.do_compare a b
  have ls (as bs xs ys) (h : LIST_REL (v_rel g) as xs) (k : LIST_REL (v_rel g) bs ys)
      (ih : ∀ a ∈ as, P a) : flatSem.do_cmp_list xs ys = semanticPrimitives.do_compare_list as bs := by
    induction as generalizing xs bs ys with
    | nil => cases xs <;> cases bs <;> cases ys <;> simp_all [LIST_REL,flatSem.do_cmp_list,semanticPrimitives.do_compare_list]
    | cons a as ind =>
      cases xs <;> cases bs <;> cases ys <;> simp only [LIST_REL] at h k <;> try contradiction
      · rw [flatSem.do_cmp_list,semanticPrimitives.do_compare_list]
      · rw [flatSem.do_cmp_list,semanticPrimitives.do_compare_list,ih a (by simp) _ _ _ h.1 k.1,
          ind _ _ _ h.2 k.2 (fun a ha => ih a (by simp [ha]))]
        split <;> rename_i e <;> rw [e]
  have allP (a : semanticPrimitives.v) : P a := by
    suffices ∀ n, ∀ a : semanticPrimitives.v, sizeOf a < n → P a from this _ a (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a ha b x y h k
      have helper (as bs xs ys) (h : LIST_REL (v_rel g) as xs) (k : LIST_REL (v_rel g) bs ys)
          (hl : sizeOf as ≤ n) := ls _ _ _ _ h k (fun a h => ih a (Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem h) hl))
      cases h <;> cases k <;> first
        | apply do_cmp_Conv (c := g.c)
          rename_i hl he hf _ _ _ _ kl ke kf
          exact ⟨hg,hf,kf,hl,kl,fun _ => helper _ _ _ _ (rel_el.mpr ⟨hl,he⟩)
            (rel_el.mpr ⟨kl,ke⟩) (by simp at ha; omega)⟩
        | simp [flatSem.do_cmp,semanticPrimitives.do_compare,flatSem.ctor_same_type,semanticPrimitives.ctor_same_type]
      all_goals
        rename_i hl he _ _ kl ke
        have eq := helper _ _ _ _ (rel_el.mpr ⟨hl,he⟩) (rel_el.mpr ⟨kl,ke⟩) (by simp at ha; omega)
        simp [eq,hl,kl]
  exact ⟨fun a b _ x y h => (allP a b x y h.2.1 h.2.2).trans h.1,
    fun as bs _ xs ys h => (ls _ _ _ _ h.2.1 h.2.2 (fun a _ => allP a)).trans h.1⟩

/- HOL4: !genv. genv_c_ok genv.c ⇒
   (!v1 v2 r v1_i1 v2_i1.
    do_eq v1 v2 = r ∧
    v_rel genv v1 v1_i1 ∧ v_rel genv v2 v2_i1 ⇒
    (case do_cmp v1_i1 v2_i1 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = r) ∧
   (!vs1 vs2 r vs1_i1 vs2_i1.
    do_eq_list vs1 vs2 = r ∧
    LIST_REL (v_rel genv) vs1 vs1_i1 ∧
    LIST_REL (v_rel genv) vs2 vs2_i1 ⇒
    (case do_cmp_list vs1_i1 vs2_i1 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = r) -/
theorem do_eq :
    ∀ genv : global_env, genv_c_ok genv.c →
      (∀ v1 v2 r v1_i1 v2_i1,
        semanticPrimitives.do_eq v1 v2 = r ∧ v_rel genv v1 v1_i1 ∧ v_rel genv v2 v2_i1 →
        (match flatSem.do_cmp v1_i1 v2_i1 with
          | .Cmp_val n => semanticPrimitives.eq_result.Eq_val (n = 0)
          | .Cmp_type_error => .Eq_type_error) = r) ∧
      (∀ vs1 vs2 r vs1_i1 vs2_i1,
        semanticPrimitives.do_eq_list vs1 vs2 = r ∧ LIST_REL (v_rel genv) vs1 vs1_i1 ∧
          LIST_REL (v_rel genv) vs2 vs2_i1 →
        (match flatSem.do_cmp_list vs1_i1 vs2_i1 with
          | .Cmp_val n => semanticPrimitives.eq_result.Eq_val (n = 0)
          | .Cmp_type_error => .Eq_type_error) = r) := by
  intro g h
  constructor
  · rintro a b _ x y ⟨rfl,hx,hy⟩
    rw [(do_compare g h).1 _ _ _ x y ⟨rfl,hx,hy⟩]
    exact semanticPrimitives.do_compare_eq.1 a b
  · rintro a b _ x y ⟨rfl,hx,hy⟩
    rw [(do_compare g h).2 _ _ _ x y ⟨rfl,hx,hy⟩]
    exact semanticPrimitives.do_compare_eq.2 a b

/- HOL4: genv_c_ok genv_c ==>
  (FLOOKUP genv_c cn = SOME (TypeStamp «[]» list_type_num 0)
  <=> cn = ((nil_tag, SOME list_id), 0)) -/
theorem genv_lookup_nil {genv_c : fmap ((ctor_id × type_id) × Nat) stamp}
    {cn : (ctor_id × type_id) × Nat} :
    genv_c_ok genv_c →
    (FLOOKUP genv_c cn = some (TypeStamp (mlit "[]") list_type_num 0) ↔
      cn = ((nil_tag, some list_id), 0)) := by
  intro h
  have e := h.2.2.1.2
  constructor
  · intro a
    obtain ⟨c,k⟩ := cn
    exact Prod.ext ((genv_c_ok_lookup ⟨h,a,e⟩).2.mp rfl).1 ((genv_c_ok_lookup ⟨h,a,e⟩).2.mp rfl).2
  · rintro rfl; exact e

/- HOL4: genv_c_ok genv_c ==>
  (FLOOKUP genv_c cn = SOME (TypeStamp «::» list_type_num 1)
  <=> cn = ((cons_tag, SOME list_id), 2)) -/
theorem genv_lookup_cons {genv_c : fmap ((ctor_id × type_id) × Nat) stamp}
    {cn : (ctor_id × type_id) × Nat} :
    genv_c_ok genv_c →
    (FLOOKUP genv_c cn = some (TypeStamp (mlit "::") list_type_num 1) ↔
      cn = ((cons_tag, some list_id), 2)) := by
  intro h
  have e := h.2.2.1.1
  constructor
  · intro a
    obtain ⟨c,k⟩ := cn
    exact Prod.ext ((genv_c_ok_lookup ⟨h,a,e⟩).2.mp rfl).1 ((genv_c_ok_lookup ⟨h,a,e⟩).2.mp rfl).2
  · rintro rfl; exact e

/- HOL4: !genv. genv_c_ok genv.c ⇒
   !v1 v2 vs1.
    v_rel genv v1 v2 ∧
    v_to_char_list v1 = SOME vs1
    ⇒
    v_to_char_list v2 = SOME vs1 -/
theorem v_to_char_list :
    ∀ genv : global_env, genv_c_ok genv.c →
      ∀ v1 v2 vs1, v_rel genv v1 v2 ∧ semanticPrimitives.v_to_char_list v1 = some vs1 →
        flatSem.v_to_char_list v2 = some vs1 := by
  intro g hg x
  induction x using semanticPrimitives.v_to_char_list.induct <;> rintro y vs ⟨h,he⟩
  case case1 =>
    cases h with
    | conv_some hl _ hf =>
      have hc := congrArg Prod.fst ((genv_lookup_nil hg).mp hf)
      simp only at hc
      simp [LENGTH] at hl
      rw [hc,List.eq_nil_of_length_eq_zero hl.symm]
      simp [semanticPrimitives.v_to_char_list] at he
      subst vs
      simp [flatSem.v_to_char_list]; rfl
  case case4 a b xs hx ih =>
    cases h with
    | @conv_some _ cn _ ys hl hr hf =>
      have hc : cn = _ := congrArg Prod.fst ((genv_lookup_cons hg).mp hf)
      subst cn
      have ht := rel_el.mpr ⟨hl,hr⟩
      rcases ys with _|⟨u,_|⟨v,_|⟨w,t⟩⟩⟩ <;> try simp [LENGTH] at hl
      have hh := ih v xs ⟨ht.2.1,hx⟩
      rw [(v_rel_eqns.1 _ _ _).mp ht.1]
      simp [semanticPrimitives.v_to_char_list,hx] at he
      subst vs
      simp [flatSem.v_to_char_list,hh,OPTION_MAP,STRING]
  all_goals rw [semanticPrimitives.v_to_char_list] at he <;> simp_all

/- HOL4: !genv. genv_c_ok genv.c ⇒
   !v1 v2 vs1.
    v_rel genv v1 v2 ∧
    v_to_list v1 = SOME vs1
    ⇒
    ?vs2.
      v_to_list v2 = SOME vs2 ∧
      LIST_REL (v_rel genv) vs1 vs2 -/
theorem v_to_list :
    ∀ genv : global_env, genv_c_ok genv.c →
      ∀ v1 v2 vs1, v_rel genv v1 v2 ∧ semanticPrimitives.v_to_list v1 = some vs1 →
        ∃ vs2, flatSem.v_to_list v2 = some vs2 ∧ LIST_REL (v_rel genv) vs1 vs2 := by
  intro g hg x
  induction x using semanticPrimitives.v_to_list.induct <;> rintro y vs ⟨h,he⟩
  case case1 =>
    cases h with
    | conv_some hl _ hf =>
      have hc := congrArg Prod.fst ((genv_lookup_nil hg).mp hf)
      simp only at hc
      simp [semanticPrimitives.v_to_list] at he
      simp [LENGTH] at hl
      simp [hc,List.eq_nil_of_length_eq_zero hl.symm,flatSem.v_to_list,he,LIST_REL]
  case case4 a b xs hx ih =>
    cases h with
    | @conv_some _ cn _ ys hl hr hf =>
      have hc : cn = _ := congrArg Prod.fst ((genv_lookup_cons hg).mp hf)
      subst cn
      have ht := rel_el.mpr ⟨hl,hr⟩
      rcases ys with _|⟨u,_|⟨v,_|⟨w,t⟩⟩⟩ <;> try simp [LENGTH] at hl
      obtain ⟨l,hh,r⟩ := ih v xs ⟨ht.2.1,hx⟩
      simp [semanticPrimitives.v_to_list,hx] at he
      subst vs
      exact ⟨u::l,by simp [flatSem.v_to_list,hh,OPTION_MAP],ht.1,r⟩
  all_goals rw [semanticPrimitives.v_to_list] at he <;> simp_all

/- HOL4: ∀v1 v2 s.
    LIST_REL (v_rel genv) v1 v2 ⇒
    vs_to_string v1 = SOME s ⇒
    vs_to_string v2 = SOME s -/
theorem vs_to_string {genv : global_env} :
    ∀ v1 v2 s, LIST_REL (v_rel genv) v1 v2 → semanticPrimitives.vs_to_string v1 = some s →
      flatSem.vs_to_string v2 = some s := by
  intro xs ys s h
  induction xs generalizing ys s with
  | nil => cases ys <;> simp_all [LIST_REL,semanticPrimitives.vs_to_string,flatSem.vs_to_string]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hr,ht⟩ := h
      cases x <;> try simp [semanticPrimitives.vs_to_string]
      rename_i l
      rw [v_rel_eqns.1] at hr; subst y
      cases l <;> simp [semanticPrimitives.vs_to_string,flatSem.vs_to_string]
      cases he : semanticPrimitives.vs_to_string xs with
      | none => simp
      | some t => simp [ih _ _ ht he]

/- HOL4: !genv. genv_c_ok genv.c ⇒
    (!b. v_rel genv (Boolv b) (Boolv b)) ∧
    v_rel genv div_exn_v div_exn_v ∧
    v_rel genv chr_exn_v chr_exn_v ∧
    v_rel genv bind_exn_v bind_exn_v ∧
    v_rel genv sub_exn_v subscript_exn_v -/
theorem v_rel_lems :
    ∀ genv : global_env, genv_c_ok genv.c →
      (∀ b : Prop, v_rel genv (semanticPrimitives.Boolv b) (flatSem.Boolv b)) ∧
      v_rel genv semanticPrimitives.div_exn_v flatSem.div_exn_v ∧
      v_rel genv semanticPrimitives.chr_exn_v flatSem.chr_exn_v ∧
      v_rel genv semanticPrimitives.bind_exn_v flatSem.bind_exn_v ∧
      v_rel genv semanticPrimitives.sub_exn_v flatSem.subscript_exn_v := by
  rintro g ⟨⟨ht,hf⟩,⟨hd,hc,hs,hb⟩,_⟩
  refine ⟨?_,.conv_some rfl (by simp [LENGTH]) hd,.conv_some rfl (by simp [LENGTH]) hc,
    .conv_some rfl (by simp [LENGTH]) hb,.conv_some rfl (by simp [LENGTH]) hs⟩
  intro b
  by_cases h : b
  · simp [semanticPrimitives.Boolv,flatSem.Boolv,h]; exact .conv_some rfl (by simp [LENGTH]) ht
  · simp [semanticPrimitives.Boolv,flatSem.Boolv,h]; exact .conv_some rfl (by simp [LENGTH]) hf

/- HOL4: !xs ys.
     has_lists genv.c ∧ LIST_REL (v_rel genv) xs ys ⇒
       v_rel genv (list_to_v xs) (list_to_v ys) -/
theorem list_to_v_v_rel {genv : global_env} :
    ∀ xs ys, has_lists genv.c ∧ LIST_REL (v_rel genv) xs ys →
      v_rel genv (semanticPrimitives.list_to_v xs) (flatSem.list_to_v ys) := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp only [LIST_REL, and_true, and_false, false_implies]
    intro h; exact .conv_some rfl (by simp [LENGTH]) h.2
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      rintro ⟨h,hr,ht⟩
      refine .conv_some rfl ?_ h.1
      exact (rel_el.mp (show LIST_REL (v_rel genv) [x,semanticPrimitives.list_to_v xs]
        [y,flatSem.list_to_v ys] from ⟨hr,ih _ ⟨h,ht⟩,trivial⟩)).2

/- HOL4: !P xs ys. LIST_REL P xs ys ==> !i. i < LENGTH ys ==> P (EL i xs) (EL i ys) -/
theorem LIST_REL_IMP_EL2 {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (P : α → β → Prop) (xs : List α) (ys : List β),
      LIST_REL P xs ys → ∀ i, i < LENGTH ys → P (EL i xs) (EL i ys) := by
  intro P xs ys h i hi
  exact (rel_el.mp h).2 i (by rwa [(rel_el.mp h).1])

/- HOL4: !P xs ys. LIST_REL P xs ys ==> !i. i < LENGTH xs ==> P (EL i xs) (EL i ys) -/
theorem LIST_REL_IMP_EL {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ (P : α → β → Prop) (xs : List α) (ys : List β),
      LIST_REL P xs ys → ∀ i, i < LENGTH xs → P (EL i xs) (EL i ys) := by
  exact fun _ _ _ h => (rel_el.mp h).2

/- HOL4: (~ NULL xs) = (?y ys. xs = CONS y ys) -/
theorem NOT_NULL_EQ {α : Type} {xs : List α} : (¬ NULL xs) = (∃ y ys, xs = y :: ys) := by
  cases xs <;> simp [NULL]

/- HOL4: v_rel genv v1 w1 ∧ genv_c_ok genv.c ∧ check_type ty v1 ⇒ check_type ty w1 -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof

theorem bool_rel {genv : global_env} {b : Prop} {v : flatSem.v} :
    genv_c_ok genv.c → (v_rel genv (semanticPrimitives.Boolv b) v ↔ v = flatSem.Boolv b) := by
  intro h
  constructor
  · intro hr
    have inv {cn} (hh : v_rel genv (.Conv (some cn) []) v) {c}
        (he : FLOOKUP genv.c (c,0) = some cn) : v = .Conv (some c) [] := by
      cases hh with
      | conv_some hl _ hf =>
        have hc := ((genv_c_ok_lookup ⟨h,hf,he⟩).2.mp rfl).1
        simp [LENGTH] at hl
        simp [hc,List.eq_nil_of_length_eq_zero hl.symm]
    by_cases hb : b
    · simp [semanticPrimitives.Boolv,hb] at hr
      simp [flatSem.Boolv,hb]; exact inv hr h.1.1
    · simp [semanticPrimitives.Boolv,hb] at hr
      simp [flatSem.Boolv,hb]; exact inv hr h.1.2
  · rintro rfl; exact (v_rel_lems _ h).1 b

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem v_rel_check_type {genv : global_env} {v1 : semanticPrimitives.v} {w1 : flatSem.v}
    {ty : ast.prim_type} :
    v_rel genv v1 w1 ∧ genv_c_ok genv.c ∧ semanticPrimitives.check_type ty v1 →
    flatSem.check_type ty w1 := by
  rintro ⟨hr,hg,ht⟩
  rcases semanticPrimitivesProps.prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [semanticPrimitives.check_type, flatSem.check_type] at * <;> first
    | obtain ⟨x,rfl⟩ := ht; rw [v_rel_eqns.1] at hr; exact ⟨x,hr⟩
    | rcases ht with rfl|rfl <;> rw [bool_rel hg] at hr <;> simp [hr]

/- HOL4: do_test test ty v1 v2 = Eq_val b ∧
  genv_c_ok genv.c ∧
  v_rel genv v1 w1 ∧ v_rel genv v2 w2 ⇒
  do_test test ty w1 w2 = Eq_val b -/
theorem do_test_lemma {test : ast.test} {ty : ast.prim_type} {v1 v2 : semanticPrimitives.v} {b : Prop}
    {genv : global_env} {w1 w2 : flatSem.v} :
    semanticPrimitives.do_test test ty v1 v2 = .Eq_val b ∧ genv_c_ok genv.c ∧
      v_rel genv v1 w1 ∧ v_rel genv v2 w2 →
    flatSem.do_test test ty w1 w2 = .Eq_val b := by
  rintro ⟨h,hg,hr,hs⟩
  have get {a w} (r : v_rel genv a w) : flatSem.dest_Litv w = semanticPrimitives.dest_Litv a := by
    cases r <;> rfl
  cases test with
  | Equal =>
    rw [semanticPrimitives.do_test] at h
    rw [flatSem.do_test]
    split at h <;> try contradiction
    rename_i ht
    rw [if_pos ⟨v_rel_check_type ⟨hr,hg,ht.1⟩,v_rel_check_type ⟨hs,hg,ht.2⟩⟩]
    split at h
    · subst ty
      obtain ⟨⟨a,rfl⟩,c,rfl⟩ := ht
      rw [v_rel_eqns.1] at hr hs
      subst w1 w2
      rw [if_pos rfl]; exact h
    · rename_i hn
      rw [if_neg hn]
      have hc := (do_compare genv hg).1 v1 v2 _ w1 w2 ⟨rfl,hr,hs⟩
      rw [hc]
      have he := semanticPrimitives.do_compare_eq.1 v1 v2
      rw [h] at he
      cases e : semanticPrimitives.do_compare v1 v2 <;> simp [e] at he ⊢ <;> assumption
  | Compare cmp | AltCompare cmp =>
    rw [flatSem.do_test.eq_def]
    simp only [get hr, get hs]
    exact h

/- HOL4: check_type ty v ∧ genv_c_ok genv.c ⇒ v_rel genv v (v_to_flat v) -/
theorem check_type_IMP_v_rel {ty : ast.prim_type} {v : semanticPrimitives.v} {genv : global_env} :
    semanticPrimitives.check_type ty v ∧ genv_c_ok genv.c → v_rel genv v (flatSem.v_to_flat v) := by
  rintro ⟨ht,hg⟩
  rcases semanticPrimitivesProps.prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [semanticPrimitives.check_type] at * <;> first
    | obtain ⟨x,rfl⟩ := ht; exact v_rel.litv
    | rcases ht with rfl|rfl <;> rw [bool_rel hg] <;>
        simp [flatSem.v_to_flat,semanticPrimitives.Boolv]

/- HOL4: check_type ty v ∧ v_rel genv v y ∧ genv_c_ok genv.c ⇒ flat_to_v y = v -/
theorem check_type_v_rel_flat_to_v {ty : ast.prim_type} {v : semanticPrimitives.v} {genv : global_env}
    {y : flatSem.v} :
    semanticPrimitives.check_type ty v ∧ v_rel genv v y ∧ genv_c_ok genv.c →
    flatSem.flat_to_v y = v := by
  rintro ⟨ht,hr,hg⟩
  rcases semanticPrimitivesProps.prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [semanticPrimitives.check_type] at * <;> first
    | obtain ⟨x,rfl⟩ := ht; rw [v_rel_eqns.1] at hr; subst y; rfl
    | rcases ht with rfl|rfl <;> rw [bool_rel hg] at hr <;> subst y <;>
        simp [flatSem.flat_to_v,flatSem.Boolv,true_tag,false_tag]

/- HOL4: ∀v y.
    EVERY (check_type ty) v ∧ LIST_REL (v_rel genv) v y ∧ genv_c_ok genv.c ⇒
    MAP flat_to_v y = v -/
theorem check_type_v_rel_MAP_flat_to_v {ty : ast.prim_type} {genv : global_env} :
    ∀ v y, EVERY (semanticPrimitives.check_type ty) v ∧ LIST_REL (v_rel genv) v y ∧ genv_c_ok genv.c →
      MAP flatSem.flat_to_v y = v := by
  intro xs ys
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL,MAP]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL]
    | cons y ys =>
      rintro ⟨⟨hx,hxs⟩,⟨hr,hrs⟩,hg⟩
      simp [MAP,check_type_v_rel_flat_to_v ⟨hx,hr,hg⟩, show ys.map flatSem.flat_to_v = xs from ih _ ⟨hxs,hrs,hg⟩]

/- HOL4: EVERY (check_type ty) vs ∧ genv_c_ok genv.c ∧
  LIST_REL (v_rel genv) vs vs_i1 ∧
  do_arith a ty vs = SOME (INL exn) ⇒
  exn = div_exn_v ∧
  EVERY (check_type ty) (MAP flat_to_v vs_i1) ∧
  ∃e. do_arith a ty (MAP flat_to_v vs_i1) = SOME (INL e) -/
theorem do_arith_INL {ty : ast.prim_type} {vs : List semanticPrimitives.v} {genv : global_env}
    {vs_i1 : List flatSem.v} {a : ast.arith} {exn : semanticPrimitives.v} :
    EVERY (semanticPrimitives.check_type ty) vs ∧ genv_c_ok genv.c ∧ LIST_REL (v_rel genv) vs vs_i1 ∧
      semanticPrimitives.do_arith a ty vs = some (Sum.inl exn) →
    exn = semanticPrimitives.div_exn_v ∧
    EVERY (semanticPrimitives.check_type ty) (MAP flatSem.flat_to_v vs_i1) ∧
    ∃ e, semanticPrimitives.do_arith a ty (MAP flatSem.flat_to_v vs_i1) = some (Sum.inl e) := by
  rintro ⟨ht,hg,hr,h⟩
  rw [check_type_v_rel_MAP_flat_to_v _ _ ⟨ht,hr,hg⟩]
  refine ⟨?_,ht,exn,h⟩
  rcases semanticPrimitivesProps.prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [semanticPrimitives.do_arith] at h <;>
    (try split at h) <;> (try split at h) <;> simp_all

/- HOL4: EVERY (check_type ty) vs ∧ genv_c_ok genv.c ∧
  LIST_REL (v_rel genv) vs vs_i1 ∧
  do_arith a ty vs = SOME (INR r) ⇒
  EVERY (check_type ty) (MAP flat_to_v vs_i1) ∧
  ∃r'. do_arith a ty (MAP flat_to_v vs_i1) = SOME (INR r') ∧
       v_rel genv r (v_to_flat r') -/
theorem do_arith_INR {ty : ast.prim_type} {vs : List semanticPrimitives.v} {genv : global_env}
    {vs_i1 : List flatSem.v} {a : ast.arith} {r : semanticPrimitives.v} :
    EVERY (semanticPrimitives.check_type ty) vs ∧ genv_c_ok genv.c ∧ LIST_REL (v_rel genv) vs vs_i1 ∧
      semanticPrimitives.do_arith a ty vs = some (Sum.inr r) →
    EVERY (semanticPrimitives.check_type ty) (MAP flatSem.flat_to_v vs_i1) ∧
    ∃ r', semanticPrimitives.do_arith a ty (MAP flatSem.flat_to_v vs_i1) = some (Sum.inr r') ∧
      v_rel genv r (flatSem.v_to_flat r') := by
  rintro ⟨ht,hg,hr,h⟩
  rw [check_type_v_rel_MAP_flat_to_v _ _ ⟨ht,hr,hg⟩]
  exact ⟨ht,r,h,check_type_IMP_v_rel ⟨semanticPrimitivesProps.do_arith_check_type _ _ _ _ h,hg⟩⟩

/- HOL4: check_type ty1 v ∧ genv_c_ok genv.c ∧
  v_rel genv v v_i1 ∧
  do_conversion v ty1 ty2 = SOME (INL exn) ⇒
  exn = chr_exn_v ∧
  check_type ty1 (flat_to_v v_i1) ∧
  ∃e. do_conversion (flat_to_v v_i1) ty1 ty2 = SOME (INL e) -/
theorem do_conversion_INL {ty1 ty2 : ast.prim_type} {v : semanticPrimitives.v} {genv : global_env}
    {v_i1 : flatSem.v} {exn : semanticPrimitives.v} :
    semanticPrimitives.check_type ty1 v ∧ genv_c_ok genv.c ∧ v_rel genv v v_i1 ∧
      semanticPrimitives.do_conversion v ty1 ty2 = some (Sum.inl exn) →
    exn = semanticPrimitives.chr_exn_v ∧
    semanticPrimitives.check_type ty1 (flatSem.flat_to_v v_i1) ∧
    ∃ e, semanticPrimitives.do_conversion (flatSem.flat_to_v v_i1) ty1 ty2 = some (Sum.inl e) := by
  rintro ⟨ht,hg,hr,h⟩
  rw [check_type_v_rel_flat_to_v ⟨ht,hr,hg⟩]
  refine ⟨?_,ht,exn,h⟩
  unfold semanticPrimitives.do_conversion at h
  split at h <;> simp at h
  split at h <;> simp_all

/- HOL4: check_type ty1 v ∧ genv_c_ok genv.c ∧
  v_rel genv v v_i1 ∧
  do_conversion v ty1 ty2 = SOME (INR r) ⇒
  check_type ty1 (flat_to_v v_i1) ∧
  ∃r'. do_conversion (flat_to_v v_i1) ty1 ty2 = SOME (INR r') ∧
       v_rel genv r (v_to_flat r') -/
theorem do_conversion_INR {ty1 ty2 : ast.prim_type} {v : semanticPrimitives.v} {genv : global_env}
    {v_i1 : flatSem.v} {r : semanticPrimitives.v} :
    semanticPrimitives.check_type ty1 v ∧ genv_c_ok genv.c ∧ v_rel genv v v_i1 ∧
      semanticPrimitives.do_conversion v ty1 ty2 = some (Sum.inr r) →
    semanticPrimitives.check_type ty1 (flatSem.flat_to_v v_i1) ∧
    ∃ r', semanticPrimitives.do_conversion (flatSem.flat_to_v v_i1) ty1 ty2 = some (Sum.inr r') ∧
      v_rel genv r (flatSem.v_to_flat r') := by
  rintro ⟨ht,hg,hr,h⟩
  rw [check_type_v_rel_flat_to_v ⟨ht,hr,hg⟩]
  exact ⟨ht,r,h,check_type_IMP_v_rel ⟨semanticPrimitivesProps.do_conversion_check_type _ _ _ _ h,hg⟩⟩

/- HOL4: genv_c_ok genv.c ==> (v_rel genv (Boolv b) v <=> (v = Boolv b)) -/
theorem v_rel_Bool_eqn {genv : global_env} {b : Prop} {v : flatSem.v} :
    genv_c_ok genv.c → (v_rel genv (semanticPrimitives.Boolv b) v ↔ v = flatSem.Boolv b) := by
  exact bool_rel

/- HOL4: !genv refs refs' v v' n.
    genv_c_ok genv.c /\ ~NULL refs' /\
    LIST_REL (sv_rel genv) refs (TL refs') /\
    v_rel genv v v' /\
    semanticPrimitives$index_witness_length refs v = SOME n
    ==>
    flatSem$index_witness_length refs' v' = SOME n -/
theorem index_witness_length_rel :
    ∀ (genv : global_env) (refs : List (store_v semanticPrimitives.v)) (refs' : List (store_v flatSem.v))
      (v : semanticPrimitives.v) (v' : flatSem.v) (n : Nat),
      genv_c_ok genv.c ∧ ¬ NULL refs' ∧ LIST_REL (sv_rel genv) refs (TL refs') ∧ v_rel genv v v' ∧
        semanticPrimitives.index_witness_length refs v = some n →
      flatSem.index_witness_length refs' v' = some n := by
  rintro g refs rs v w n ⟨_,hn,hl,hv,h⟩
  cases hv <;> try simp [semanticPrimitives.index_witness_length] at h
  case litv l => cases l <;> simp_all [flatSem.index_witness_length]
  case vectorv he _ => simpa [flatSem.index_witness_length,← he] using h
  case loc i b =>
    cases rs with
    | nil => exact (hn trivial).elim
    | cons a rs =>
      obtain ⟨he,hr⟩ := rel_el.mp hl
      change LENGTH refs = LENGTH rs at he
      by_cases hi : i < LENGTH refs
      case neg => simp [semanticPrimitives.store_lookup,hi] at h
      rw [semanticPrimitives.store_lookup,if_pos hi] at h
      have hi' : i+1 < LENGTH (a::rs) := Nat.succ_lt_succ (show i < LENGTH rs by rwa [← he])
      rw [flatSem.index_witness_length,semanticPrimitives.store_lookup,if_pos hi',Aux.EL_succ]
      specialize hr i hi
      simp only [TL] at hr
      generalize EL i refs = u at hr h
      generalize EL i rs = w at hr ⊢
      cases hr <;> simp_all [rel_el]

/- HOL4: genv_c_ok genv.c /\ ~NULL refs' /\
  LIST_REL (sv_rel genv) refs (TL refs') /\
  LIST_REL (v_rel genv) witnesses witnesses' /\
  semanticPrimitives$unsafe_index_bound refs witnesses = SOME bound
  ==>
  backendProps$unsafe_index_bound
    (flatSem$index_witness_length refs') witnesses' = SOME bound -/
theorem unsafe_index_bound_rel {genv : global_env} {refs : List (store_v semanticPrimitives.v)}
    {refs' : List (store_v flatSem.v)} {witnesses : List semanticPrimitives.v}
    {witnesses' : List flatSem.v} {bound : Option Nat} :
    genv_c_ok genv.c ∧ ¬ NULL refs' ∧ LIST_REL (sv_rel genv) refs (TL refs') ∧
      LIST_REL (v_rel genv) witnesses witnesses' ∧
      semanticPrimitives.unsafe_index_bound refs witnesses = some bound →
    backendProps.unsafe_index_bound (flatSem.index_witness_length refs') witnesses' = some bound := by
  rintro ⟨hg,hn,hr,hl,h⟩
  rcases witnesses with _|⟨w,_|⟨u,xs⟩⟩
  · cases witnesses' <;> simp_all [LIST_REL,semanticPrimitives.unsafe_index_bound,backendProps.unsafe_index_bound]
  · rcases witnesses' with _|⟨v,_|⟨a,ys⟩⟩ <;> try simp [LIST_REL] at hl
    cases he : semanticPrimitives.index_witness_length refs w with
    | none => simp [semanticPrimitives.unsafe_index_bound,he,OPTION_MAP] at h
    | some n =>
      have he' := index_witness_length_rel _ _ _ _ _ _ ⟨hg,hn,hr,hl,he⟩
      simpa [semanticPrimitives.unsafe_index_bound,backendProps.unsafe_index_bound,he,he'] using h
  · contradiction

/- HOL4: genv_c_ok genv.c /\
  LIST_REL (sv_rel genv) refs target_refs /\
  LIST_REL (v_rel genv) witnesses witnesses' /\
  semanticPrimitives$unsafe_index_bound refs witnesses = SOME bound
  ==>
  backendProps$unsafe_index_bound
    (flatSem$index_witness_length (head::target_refs)) witnesses' = SOME bound -/
theorem unsafe_index_bound_rel_cons {genv : global_env} {refs : List (store_v semanticPrimitives.v)}
    {target_refs : List (store_v flatSem.v)} {head : store_v flatSem.v}
    {witnesses : List semanticPrimitives.v} {witnesses' : List flatSem.v} {bound : Option Nat} :
    genv_c_ok genv.c ∧ LIST_REL (sv_rel genv) refs target_refs ∧
      LIST_REL (v_rel genv) witnesses witnesses' ∧
      semanticPrimitives.unsafe_index_bound refs witnesses = some bound →
    backendProps.unsafe_index_bound (flatSem.index_witness_length (head :: target_refs)) witnesses' =
      some bound := by
  rintro ⟨hg,hr,hl,h⟩
  exact unsafe_index_bound_rel ⟨hg,by simp [NULL],hr,hl,h⟩

end source_to_flatProof

namespace Aux.M9PartA
open Classical HOL source_to_flatProof source_to_flat semanticPrimitives ffi

variable {κ φ : Type} {g : global_env} {s : List (store_v v)} {t : flatSem.state κ φ}

def AppSim (g : global_env) (t : flatSem.state κ φ)
    (a : Option ((List (store_v v) × ffi_state φ) × result v v))
    (b : Option (flatSem.state κ φ × result flatSem.v flatSem.v)) : Prop :=
  ∀ s' r, a = some (s',r) →
    ∃ (r' : result flatSem.v flatSem.v) (t' : flatSem.state κ φ), LIST_REL (sv_rel g) s'.1 (TL t'.refs) ∧ ¬ NULL t'.refs ∧ s'.2 = t'.ffi ∧
      t.globals = t'.globals ∧ TAKE 1 t.refs = TAKE 1 t'.refs ∧
      result_rel v_rel g r r' ∧ b = some (t',r')

theorem skipApp {b} : AppSim g t none b := by
  intro _ _ h; contradiction

theorem doneApp {r r'} (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs)
    (hr : result_rel v_rel g r r') : AppSim g t (some ((s,t.ffi),r)) (some (t,r')) := by
  rintro _ _ e
  cases e
  exact ⟨_,_,h,hn,rfl,rfl,rfl,hr,rfl⟩

theorem appUnit : v_rel g (.Conv none []) flatSem.Unitv :=
  .conv_none rfl (by simp [LENGTH])

theorem argsCons {a xs ys} (h : LIST_REL (v_rel g) (a::xs) ys) :
    ∃ b bs, ys = b :: bs ∧ v_rel g a b ∧ LIST_REL (v_rel g) xs bs := by
  cases ys with
  | nil => contradiction
  | cons b bs => exact ⟨b,bs,rfl,h⟩

theorem argsNil {ys} (h : LIST_REL (v_rel g) [] ys) : ys = [] := by
  cases ys <;> first | rfl | contradiction

theorem readApp (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs) (i : Nat) :
    (store_lookup i s = none ∧ store_lookup (i+1) t.refs = none) ∨
    ∃ a b, store_lookup i s = some a ∧ store_lookup (i+1) t.refs = some b ∧ sv_rel g a b := by
  cases e : t.refs with
  | nil => simp [e,NULL] at hn
  | cons x xs =>
    rw [e] at h
    change LIST_REL _ s xs at h
    obtain ⟨len,hr⟩ := rel_el.mp h
    by_cases lt : i < LENGTH s
    · refine .inr ⟨_,_,if_pos lt,?_,hr _ lt⟩
      exact if_pos (Nat.succ_lt_succ (show i < LENGTH xs from len ▸ lt))
    · exact .inl ⟨if_neg lt,if_neg (fun h => lt (by rw [len]; exact Nat.lt_of_succ_lt_succ h))⟩

theorem updateRel {α β : Type} {R : α → β → Prop} {as bs a b} (h : LIST_REL R as bs)
    (hab : R a b) (n : Nat) : LIST_REL R (LUPDATE a n as) (LUPDATE b n bs) := by
  induction as generalizing n bs with
  | nil => cases bs <;> cases n <;> first | exact trivial | contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons y ys =>
      cases n
      · exact ⟨hab,h.2⟩
      · exact ⟨h.1,ih h.2 _⟩

theorem writeApp {i : Nat} {a b} (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs)
    (ha : sv_rel g a b) :
    store_assign i a s = none ∨ ∃ s' rs, store_assign i a s = some s' ∧
      store_assign (i+1) b t.refs = some rs ∧ LIST_REL (sv_rel g) s' (TL rs) ∧
      ¬ NULL rs ∧ TAKE 1 t.refs = TAKE 1 rs := by
  cases e : t.refs with
  | nil => simp [e,NULL] at hn
  | cons x xs =>
    rw [e] at h
    change LIST_REL _ s xs at h
    obtain ⟨len,hr⟩ := rel_el.mp h
    by_cases ok : i < LENGTH s ∧ store_v_same_type (EL i s) a
    case neg => exact .inl (if_neg ok)
    have same : store_v_same_type (EL i xs) b := by
      have hv := hr i ok.1
      replace ok := ok.2
      generalize EL i s = v at hv ok
      generalize EL i xs = w at hv ⊢
      cases hv <;> cases ha <;> simp_all only [store_v_same_type]
      rename_i m _ _ _ _ _ _ _
      cases m <;> exact ok
    exact .inr ⟨_,_,if_pos ok,if_pos (show i+1 < LENGTH (x::xs) ∧ store_v_same_type (EL (i+1) (x::xs)) b from ⟨Nat.succ_lt_succ (show i < LENGTH xs from len ▸ ok.1),same⟩),
      updateRel h ha i,by simp [LUPDATE,NULL],rfl⟩

theorem changedApp {s' rs} {io : ffi_state φ}
    (h : LIST_REL (sv_rel g) s' (TL rs)) (hn : ¬ NULL rs) (ht : TAKE 1 t.refs = TAKE 1 rs) :
    AppSim g t (some ((s',io),.Rval (.Conv none [])))
      (some ({t with refs := rs,ffi := io},.Rval flatSem.Unitv)) := by
  rintro _ _ e; cases e
  exact ⟨_,{t with refs := rs,ffi := io},h,hn,rfl,rfl,ht,.rval appUnit,rfl⟩

theorem allocApp {a b} {flag : Prop}
    (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs)
    (ha : sv_rel g a b) :
    AppSim g t (some ((s ++ [a],t.ffi),.Rval (.Loc flag (LENGTH s))))
      (some ({t with refs := t.refs ++ [b]},.Rval (.Loc flag (LENGTH t.refs)))) := by
  rintro _ _ e; cases e
  refine ⟨_,{t with refs := t.refs ++ [b]},?_,?_,rfl,rfl,?_,.rval ?_,rfl⟩
  all_goals
    cases er : t.refs <;> simp [er,TL,NULL,TAKE,LENGTH] at hn h ⊢
  · exact (Aux.LIST_REL_snoc _ _ _ _ _).mpr ⟨h,ha⟩
  · rw [Aux.LIST_REL_length _ _ _ h]
    exact .loc

theorem writeHit {i : Nat} {a b s'} (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs)
    (e : store_assign i a s = some s') (ha : sv_rel g a b) :
    ∃ rs, store_assign (i+1) b t.refs = some rs ∧ LIST_REL (sv_rel g) s' (TL rs) ∧
      ¬ NULL rs ∧ TAKE 1 t.refs = TAKE 1 rs := by
  rcases writeApp (i := i) h hn ha with he|⟨_,rs,he,hr⟩
  · rw [he] at e; contradiction
  · rw [e] at he; cases he; exact ⟨_,hr⟩

theorem listPlus {α β : Type} {R : α → β → Prop} {a b c d}
    (h : LIST_REL R a b) (k : LIST_REL R c d) : LIST_REL R (a ++ c) (b ++ d) := by
  induction a generalizing b with
  | nil => cases b <;> first | exact k | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys => exact ⟨h.1,ih h.2⟩

theorem listRep {α β : Type} {R : α → β → Prop} {a b}
    (h : R a b) {n : Nat} : LIST_REL R (REPLICATE n a) (REPLICATE n b) := by
  induction n with
  | zero => exact trivial
  | succ _ ih => exact ⟨h,ih⟩

theorem listTake {α β : Type} {R : α → β → Prop} {xs ys}
    (h : LIST_REL R xs ys) {n : Nat} : LIST_REL R (TAKE n xs) (TAKE n ys) := by
  induction n generalizing xs ys with
  | zero => simp [TAKE,LIST_REL]
  | succ n ih =>
    cases xs <;> cases ys <;> try contradiction
    · exact trivial
    · exact ⟨h.1,ih h.2⟩

theorem listDrop {α β : Type} {R : α → β → Prop} {xs ys}
    (h : LIST_REL R xs ys) {n : Nat} : LIST_REL R (DROP n xs) (DROP n ys) := by
  induction n generalizing xs ys with
  | zero => simpa [DROP] using h
  | succ n ih =>
    cases xs <;> cases ys <;> try contradiction
    · exact trivial
    · exact ih h.2

theorem appThunk {a b} (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs)
    (hr : v_rel g a b) (m : ast.thunk_mode) :
    bad_thunk_update m a s ↔ flatSem.bad_thunk_update m b t.refs := by
  cases hr <;> simp [bad_thunk_update,flatSem.bad_thunk_update,dest_thunk,flatSem.dest_thunk]
  rename_i i flag
  rcases readApp h hn i with ⟨ha,hb⟩|⟨a,b,ha,hb,hr⟩
  · simp [ha,hb]
  · cases hr <;> simp [ha,hb]
    rename_i mode _ _ _
    cases mode <;> by_cases hf : flag <;> simp [hf]

theorem appVec {x y} (h : LIST_REL (v_rel g) x y) :
    v_rel g (.Vectorv x) (.Vectorv y) := .vectorv (rel_el.mp h).1 (rel_el.mp h).2

theorem copyNone {a b} (h : LIST_REL (v_rel g) a b) (off len : Int) :
    (copy_array (a,off) len none = none ∧ copy_array (b,off) len none = none) ∨
    ∃ x y, copy_array (a,off) len none = some x ∧ copy_array (b,off) len none = some y ∧
      LIST_REL (v_rel g) x y := by
  rw [copy_array,copy_array,(rel_el.mp h).1]
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨_,_,rfl,rfl,listTake (listDrop h)⟩

theorem copySome {a b d e} (h : LIST_REL (v_rel g) a b) (k : LIST_REL (v_rel g) d e) (off len dst : Int) :
    (copy_array (a,off) len (some (d,dst)) = none ∧ copy_array (b,off) len (some (e,dst)) = none) ∨
    ∃ x y, copy_array (a,off) len (some (d,dst)) = some x ∧
      copy_array (b,off) len (some (e,dst)) = some y ∧ LIST_REL (v_rel g) x y := by
  rw [copy_array,copy_array,(rel_el.mp h).1]
  split
  · exact .inl ⟨rfl,rfl⟩
  · dsimp only
    rw [(rel_el.mp k).1]
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨_,_,rfl,rfl,listPlus (listPlus (listTake k) (listTake (listDrop h))) (listDrop k)⟩

theorem appArith (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs)
    (ok : genv_c_ok g.c) (a ty) {xs ys} (hv : LIST_REL (v_rel g) xs ys) :
    AppSim g t (semanticPrimitives.do_app (s,t.ffi) (.Arith a ty) xs)
      (flatSem.do_app t (.Src (.Arith a ty)) ys) := by
  delta semanticPrimitives.do_app flatSem.do_app
  dsimp only
  by_cases he : EVERY (check_type ty) xs
  case neg => rw [if_neg he]; exact skipApp
  rw [if_pos he,check_type_v_rel_MAP_flat_to_v _ _ ⟨he,hv,ok⟩,if_pos he]
  cases hd : do_arith a ty xs with
  | none => exact skipApp
  | some r =>
    cases r with
    | inl ex =>
      obtain ⟨rfl,_⟩ := source_to_flatProof.do_arith_INL ⟨he,ok,hv,hd⟩
      exact doneApp h hn (.rraise (v_rel_lems _ ok).2.1)
    | inr r =>
      obtain ⟨_,r',hr,hv'⟩ := source_to_flatProof.do_arith_INR ⟨he,ok,hv,hd⟩
      rw [check_type_v_rel_MAP_flat_to_v _ _ ⟨he,hv,ok⟩,hd] at hr
      cases hr
      exact doneApp h hn (.rval hv')

set_option Elab.async false in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem primSim (op : ast.op) (xs : List v) (ys : List flatSem.v)
    (h : LIST_REL (sv_rel g) s (TL t.refs)) (hn : ¬ NULL t.refs) (ok : genv_c_ok g.c)
    (hv : LIST_REL (v_rel g) xs ys) (ha : op ≠ .AallocEmpty) (he : op ≠ .Env_id) :
    AppSim g t (semanticPrimitives.do_app (s,t.ffi) op xs) (flatSem.do_app t (astOp_to_flatOp op) ys) := by
  have lit (l : ast.lit) := doneApp h hn (.rval (v_rel.litv (lit := l)))
  have unit := doneApp h hn (.rval appUnit)
  have sub := doneApp h hn (.rraise (v_rel_lems _ ok).2.2.2.2)
  have bool (p : Prop) := doneApp h hn (.rval ((v_rel_lems _ ok).1 p))
  cases op
  case' ThunkOp m => cases m
  all_goals try contradiction
  all_goals try exact skipApp
  case Arith a ty => exact appArith h hn ok a ty hv
  -- Reduce each argument to the form required by its primitive. All other forms fail.
  case' ListAppend | Equality | PolyCompare | Opref | Implode | Strcat | VfromList | FromTo | Test
       | AllocThunk =>
    cases xs <;> try exact skipApp
    rename_i x0 xs
    replace hv := argsCons hv
    obtain ⟨y0,ys,rfl,h0,hv⟩ := hv
  case' Opassign | Opderef | Aw8sub | Aw8sub_unsafe | Aw8length | Aw8update | Aw8update_unsafe
       | Aw8subBit | Aw8updateBit | Aw8subBit_unsafe | Aw8updateBit_unsafe | CopyAw8Str
       | CopyAw8Aw8 | CopyArrVec | CopyArrArr | XorAw8Str_unsafe | Asub | Asub_unsafe | Alength
       | Aupdate | Aupdate_unsafe | UpdateThunk =>
    cases xs <;> try exact skipApp
    rename_i x0 xs
    cases x0 <;> try exact skipApp
    rename_i flag0 p0
    replace hv := argsCons hv
    obtain ⟨y0,ys,rfl,h0,hv⟩ := hv
    rw [v_rel_eqns.2.2.1] at h0
    subst y0
  case' Aw8alloc | Aw8ScanEq | Aw8ScanNeq | CopyStrStr | CopyStrAw8 | Strsub | Strsub_unsafe
       | StrScanEq | StrScanNeq | Strlen | Aalloc | ConfigGC | FFI | UnsafeIndexArith
       | UnsafeIndexTest =>
    cases xs <;> try exact skipApp
    rename_i x0 xs
    cases x0 <;> try exact skipApp
    rename_i l0
    cases l0 <;> try exact skipApp
    rename_i p0
    replace hv := argsCons hv
    obtain ⟨y0,ys,rfl,h0,hv⟩ := hv
    rw [v_rel_eqns.1] at h0
    subst y0
  case' CopyVecVec | CopyVecArr | Vsub_unsafe | Vsub | Vlength =>
    cases xs <;> try exact skipApp
    rename_i x0 xs
    cases x0 <;> try exact skipApp
    rename_i p0
    replace hv := argsCons hv
    obtain ⟨y0,ys,rfl,h0,hv⟩ := hv
    obtain ⟨q0,rfl,r0⟩ := (v_rel_eqns.2.2.2.1 _ _ _).mp h0
  case' ListAppend | Equality | PolyCompare | Opassign | Aalloc | Test | UpdateThunk =>
    cases xs <;> try exact skipApp
    rename_i x1 xs
    replace hv := argsCons hv
    obtain ⟨y1,ys,rfl,h1,hv⟩ := hv
  case' Aw8alloc | Aw8sub | Aw8sub_unsafe | Aw8ScanEq | Aw8ScanNeq | Aw8update | Aw8update_unsafe
       | Aw8subBit | Aw8updateBit | Aw8subBit_unsafe | Aw8updateBit_unsafe | CopyStrStr
       | CopyStrAw8 | CopyAw8Str | CopyAw8Aw8 | CopyVecVec | CopyVecArr | CopyArrVec
       | CopyArrArr | XorAw8Str_unsafe | Strsub | Strsub_unsafe | StrScanEq | StrScanNeq
       | Vsub_unsafe | Vsub | Asub | Asub_unsafe | Aupdate | Aupdate_unsafe | ConfigGC
       | UnsafeIndexArith | UnsafeIndexTest =>
    cases xs <;> try exact skipApp
    rename_i x1 xs
    cases x1 <;> try exact skipApp
    rename_i l1
    cases l1 <;> try exact skipApp
    rename_i p1
    replace hv := argsCons hv
    obtain ⟨y1,ys,rfl,h1,hv⟩ := hv
    rw [v_rel_eqns.1] at h1
    subst y1
  case' FFI =>
    cases xs <;> try exact skipApp
    rename_i x1 xs
    cases x1 <;> try exact skipApp
    rename_i flag1 p1
    replace hv := argsCons hv
    obtain ⟨y1,ys,rfl,h1,hv⟩ := hv
    rw [v_rel_eqns.2.2.1] at h1
    subst y1
  case' Aw8ScanEq | Aw8ScanNeq | Aw8update | Aw8update_unsafe | CopyStrStr | CopyStrAw8 | CopyAw8Str
       | CopyAw8Aw8 | CopyVecVec | CopyVecArr | CopyArrVec | CopyArrArr | StrScanEq
       | StrScanNeq =>
    cases xs <;> try exact skipApp
    rename_i x2 xs
    cases x2 <;> try exact skipApp
    rename_i l2
    cases l2 <;> try exact skipApp
    rename_i p2
    replace hv := argsCons hv
    obtain ⟨y2,ys,rfl,h2,hv⟩ := hv
    rw [v_rel_eqns.1] at h2
    subst y2
  case' Aw8updateBit | Aw8updateBit_unsafe | Aupdate | Aupdate_unsafe =>
    cases xs <;> try exact skipApp
    rename_i x2 xs
    replace hv := argsCons hv
    obtain ⟨y2,ys,rfl,h2,hv⟩ := hv
  case' Aw8ScanEq | Aw8ScanNeq | CopyStrAw8 | CopyAw8Aw8 | CopyVecArr | CopyArrArr =>
    cases xs <;> try exact skipApp
    rename_i x3 xs
    cases x3 <;> try exact skipApp
    rename_i flag3 p3
    replace hv := argsCons hv
    obtain ⟨y3,ys,rfl,h3,hv⟩ := hv
    rw [v_rel_eqns.2.2.1] at h3
    subst y3
  case' StrScanEq | StrScanNeq =>
    cases xs <;> try exact skipApp
    rename_i x3 xs
    cases x3 <;> try exact skipApp
    rename_i l3
    cases l3 <;> try exact skipApp
    rename_i p3
    replace hv := argsCons hv
    obtain ⟨y3,ys,rfl,h3,hv⟩ := hv
    rw [v_rel_eqns.1] at h3
    subst y3
  case' CopyStrAw8 | CopyAw8Aw8 | CopyVecArr | CopyArrArr =>
    cases xs <;> try exact skipApp
    rename_i x4 xs
    cases x4 <;> try exact skipApp
    rename_i l4
    cases l4 <;> try exact skipApp
    rename_i p4
    replace hv := argsCons hv
    obtain ⟨y4,ys,rfl,h4,hv⟩ := hv
    rw [v_rel_eqns.1] at h4
    subst y4
  case' AallocFixed => exact allocApp h hn (.varray hv)
  case UnsafeIndexArith a =>
    simp only [astOp_to_flatOp]
    delta semanticPrimitives.do_app flatSem.do_app
    try dsimp only
    rw [semanticPrimitives.do_unsafe_index_arith]
    cases e : semanticPrimitives.unsafe_index_bound s xs with
    | none => exact skipApp
    | some n =>
      rw [unsafe_index_bound_rel ⟨ok,hn,h,hv,e⟩]
      simp only
      by_cases hb : index_in_bounds n p0 ∧ index_in_bounds n p1
      case neg => rw [if_neg hb]; exact skipApp
      simp only [hb]
      cases ha' : do_arith a .IntT [.Litv (.IntLit p0),.Litv (.IntLit p1)] with
      | none => exact skipApp
      | some r =>
        cases r with
        | inl ex =>
          have ht : EVERY (check_type .IntT) [.Litv (.IntLit p0),.Litv (.IntLit p1)] := ⟨⟨_,rfl⟩,⟨_,rfl⟩,trivial⟩
          have hr : LIST_REL (v_rel g) [.Litv (.IntLit p0),.Litv (.IntLit p1)]
              [.Litv (.IntLit p0),.Litv (.IntLit p1)] := ⟨.litv,.litv,trivial⟩
          obtain ⟨rfl,_⟩ := source_to_flatProof.do_arith_INL ⟨ht,ok,hr,ha'⟩
          exact doneApp h hn (.rraise (v_rel_lems _ ok).2.1)
        | inr r =>
          cases r <;> try exact skipApp
          rename_i l
          cases l <;> try exact skipApp
          rename_i z
          by_cases hz : index_in_bounds n z <;> simp [hz] <;> first | exact skipApp | exact lit _
  case UnsafeIndexTest tst =>
    simp only [astOp_to_flatOp]
    delta semanticPrimitives.do_app flatSem.do_app
    try dsimp only
    rw [semanticPrimitives.do_unsafe_index_test]
    cases e : semanticPrimitives.unsafe_index_bound s xs with
    | none => exact skipApp
    | some n =>
      rw [unsafe_index_bound_rel ⟨ok,hn,h,hv,e⟩]
      simp only
      by_cases hb : index_in_bounds n p0 ∧ index_in_bounds n p1
      case neg => rw [if_neg hb]; exact skipApp
      simp only [hb]
      cases semanticPrimitives.do_test tst .IntT (.Litv (.IntLit p0)) (.Litv (.IntLit p1)) <;>
        first | exact skipApp | exact bool _
  case Explode =>
    cases xs <;> try exact skipApp
    rename_i x0 xs
    cases xs <;> try exact skipApp
    cases x0 <;> try exact skipApp
    rename_i l0
    cases l0 <;> try exact skipApp
    rename_i p0
    replace hv := argsCons hv
    obtain ⟨y0,ys,rfl,h0,hv⟩ := hv
    rw [v_rel_eqns.1] at h0
    subst y0
    have hy := argsNil hv
    subst ys
    simp only [astOp_to_flatOp]
    delta semanticPrimitives.do_app flatSem.do_app
    try dsimp only
    apply doneApp h hn
    apply result_rel.rval
    apply list_to_v_v_rel
    refine ⟨ok.2.2.1,?_⟩
    induction mlstring.explode p0 with
    | nil => exact trivial
    | cons _ _ ih => exact ⟨.litv,ih⟩
  all_goals
    cases xs <;> try exact skipApp
    have hy := argsNil hv
    subst ys
    simp only [astOp_to_flatOp]
    delta semanticPrimitives.do_app flatSem.do_app
    try dsimp only
  -- Compare successful operations, including their effects on the store.
  case ListAppend =>
    cases l : semanticPrimitives.v_to_list x0 with
    | none => exact skipApp
    | some a =>
      cases r : semanticPrimitives.v_to_list x1 with
      | none => exact skipApp
      | some b =>
        obtain ⟨a',ha',ra⟩ := source_to_flatProof.v_to_list _ ok _ _ _ ⟨h0,l⟩
        obtain ⟨b',hb',rb⟩ := source_to_flatProof.v_to_list _ ok _ _ _ ⟨h1,r⟩
        rw [ha',hb']
        exact doneApp h hn (.rval (list_to_v_v_rel _ _ ⟨ok.2.2.1,listPlus ra rb⟩))
  case Equality =>
    rw [← (source_to_flatProof.do_eq _ ok).1 _ _ _ _ _ ⟨rfl,h0,h1⟩]
    cases flatSem.do_cmp y0 y1 <;> first | exact skipApp | exact bool _
  case PolyCompare =>
    rw [(source_to_flatProof.do_compare _ ok).1 _ _ _ _ _ ⟨rfl,h0,h1⟩]
    cases semanticPrimitives.do_compare x0 x1 <;> first | exact skipApp | exact lit _
  case Opassign =>
    rcases writeApp (i := p0) h hn (.refv h1) with miss|⟨_,_,e,f,hs,hn',ht⟩
    · rw [miss]; exact skipApp
    · rw [e,f]
      exact changedApp hs hn' ht
  case Opref =>
    exact allocApp h hn (.refv h0)
  case Opderef =>
    simp only [ne_eq,not_true_eq_false,if_false]
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i z z' hz
    try dsimp only
    exact doneApp h hn (.rval hz)
  case Aw8alloc =>
    split <;> first | exact sub | exact allocApp h hn .w8array
  case Aw8sub | Aw8sub_unsafe | Aw8subBit | Aw8subBit_unsafe | Aw8length =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    repeat' first | exact skipApp | exact sub | exact lit _ | exact bool _ | split
  case Aw8ScanEq | Aw8ScanNeq =>
    rcases readApp h hn p3 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    repeat' first | exact skipApp | exact sub | exact lit _ | exact bool _ | split
  case Aw8update | Aw8update_unsafe =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    split <;> first | exact skipApp | exact sub | skip
    split <;> first | exact skipApp | exact sub | skip
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
    rw [e']
    exact changedApp hs hn' ht
  case Aw8updateBit =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    by_cases hb : x2 = Boolv True ∨ x2 = Boolv False
    case neg =>
      simp only [hb,not_false_eq_true,if_true]
      exact skipApp
    have be (p : Prop) : x2 = Boolv p ↔ y2 = flatSem.Boolv p := by
      rcases hb with rfl|rfl <;> rw [(v_rel_Bool_eqn ok).mp h2] <;>
        by_cases hp : p <;> simp [hp,Boolv,flatSem.Boolv,backend_common.true_tag,backend_common.false_tag]
    simp only [be]
    split <;> first | exact skipApp | exact sub | skip
    split <;> first | exact skipApp | exact sub | skip
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
    rw [e']
    exact changedApp hs hn' ht
  case Aw8updateBit_unsafe =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    by_cases hb : x2 = Boolv True ∨ x2 = Boolv False
    case neg =>
      simp only [hb,and_false,if_false]
      exact skipApp
    have be (p : Prop) : x2 = Boolv p ↔ y2 = flatSem.Boolv p := by
      rcases hb with rfl|rfl <;> rw [(v_rel_Bool_eqn ok).mp h2] <;>
        by_cases hp : p <;> simp [hp,Boolv,flatSem.Boolv,backend_common.true_tag,backend_common.false_tag]
    simp only [be]
    split <;> first | exact skipApp | exact sub | skip
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
    rw [e']
    exact changedApp hs hn' ht
  case CopyStrStr =>
    split <;> rename_i e <;> rw [e] <;> first | exact sub | exact lit _
  case CopyStrAw8 =>
    rcases readApp h hn p3 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    split <;> rename_i e <;> rw [e] <;> try dsimp only
    all_goals try exact skipApp
    all_goals try exact sub
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
    rw [e']
    exact changedApp hs hn' ht
  case CopyAw8Str =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    split <;> rename_i e <;> rw [e] <;> first | exact sub | exact lit _
  case CopyAw8Aw8 =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    rcases readApp h hn p3 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    split <;> rename_i e <;> rw [e] <;> try dsimp only
    all_goals try exact skipApp
    all_goals try exact sub
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
    rw [e']
    exact changedApp hs hn' ht
  case CopyVecVec =>
    rcases copyNone r0 p1 p2 with ⟨e,f⟩|⟨a,b,ea,eb,r⟩
    · rw [e,f]; exact sub
    · rw [ea,eb]; exact doneApp h hn (.rval (appVec r))
  case CopyVecArr =>
    rcases readApp h hn p3 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs3 ws3 r3
    try dsimp only
    rcases copySome r0 r3 p1 p2 p4 with ⟨miss,miss2⟩|⟨a,b,ea,eb,r⟩
    · rw [miss,miss2]; exact sub
    rw [ea,eb]
    dsimp only
    rcases writeApp (i := p3) h hn (.varray r) with miss|⟨_,_,e,f,hs,hn',ht⟩
    · rw [miss]; exact skipApp
    · rw [e,f]
      exact changedApp hs hn' ht
  case CopyArrVec =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs0 ws0 r0
    try dsimp only
    rcases copyNone r0 p1 p2 with ⟨e,f⟩|⟨a,b,ea,eb,r⟩
    · rw [e,f]; exact sub
    · rw [ea,eb]; exact doneApp h hn (.rval (appVec r))
  case CopyArrArr =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs0 ws0 r0
    try dsimp only
    rcases readApp h hn p3 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs3 ws3 r3
    try dsimp only
    rcases copySome r0 r3 p1 p2 p4 with ⟨miss,miss2⟩|⟨a,b,ea,eb,r⟩
    · rw [miss,miss2]; exact sub
    rw [ea,eb]
    dsimp only
    rcases writeApp (i := p3) h hn (.varray r) with miss|⟨_,_,e,f,hs,hn',ht⟩
    · rw [miss]; exact skipApp
    · rw [e,f]
      exact changedApp hs hn' ht
  case XorAw8Str_unsafe =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    split <;> rename_i e <;> rw [e] <;> try dsimp only
    all_goals try exact skipApp
    all_goals try exact sub
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
    rw [e']
    exact changedApp hs hn' ht
  case Implode =>
    cases e : semanticPrimitives.v_to_char_list x0 with
    | none => exact skipApp
    | some cs =>
      rw [source_to_flatProof.v_to_char_list _ ok _ _ _ ⟨h0,e⟩]
      exact lit _
  case Strsub | Strsub_unsafe =>
    cases p0
    rw [mlstring.explode_thm]
    repeat' first | exact skipApp | exact sub | exact lit _ | exact bool _ | split
  case StrScanEq | StrScanNeq =>
    repeat' first | exact skipApp | exact sub | exact lit _ | exact bool _ | split
  case Strlen =>
    exact lit _
  case Strcat =>
    cases e : semanticPrimitives.v_to_list x0 with
    | none => exact skipApp
    | some vs =>
      obtain ⟨ws,ew,hw⟩ := source_to_flatProof.v_to_list _ ok _ _ _ ⟨h0,e⟩
      rw [ew]
      dsimp only
      cases es : semanticPrimitives.vs_to_string vs with
      | none => exact skipApp
      | some str =>
        rw [source_to_flatProof.vs_to_string _ _ _ hw es]
        exact lit _
  case VfromList =>
    cases e : semanticPrimitives.v_to_list x0 with
    | none => exact skipApp
    | some vs =>
      obtain ⟨ws,ew,hw⟩ := source_to_flatProof.v_to_list _ ok _ _ _ ⟨h0,e⟩
      rw [ew]
      exact doneApp h hn (.rval (appVec hw))
  case Vsub_unsafe | Vsub =>
    rw [← (rel_el.mp r0).1]
    repeat' first
      | exact skipApp
      | exact sub
      | exact doneApp h hn (.rval ((rel_el.mp r0).2 _ (by omega)))
      | split
  case Vlength =>
    rw [(rel_el.mp r0).1]
    exact lit _
  case Aalloc =>
    split <;> first | exact sub | exact allocApp h hn (.varray (listRep h1))
  case Asub | Asub_unsafe =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs0 ws0 r0
    try dsimp only
    rw [← (rel_el.mp r0).1]
    repeat' first
      | exact skipApp
      | exact sub
      | exact doneApp h hn (.rval ((rel_el.mp r0).2 _ (by omega)))
      | split
  case Alength =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs0 ws0 r0
    try dsimp only
    rw [(rel_el.mp r0).1]
    exact lit _
  case Aupdate | Aupdate_unsafe =>
    rcases readApp h hn p0 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    rename_i vs0 ws0 r0
    try dsimp only
    rw [← (rel_el.mp r0).1]
    split <;> first | exact skipApp | exact sub | skip
    split <;> first | exact skipApp | exact sub | skip
    split <;> try exact skipApp
    rename_i heq
    obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq (.varray (updateRel r0 h2 _))
    rw [e']
    exact changedApp hs hn' ht
  case ConfigGC =>
    exact unit
  case FFI name =>
    rcases readApp h hn p1 with ⟨miss,_⟩|⟨a,b,ea,eb,r⟩
    · rw [miss]; exact skipApp
    rw [ea,eb]
    cases r <;> try exact skipApp
    try dsimp only
    split
    · rename_i io ws e
      rw [e]
      dsimp only
      split
      · rename_i heq
        obtain ⟨rs,e',hs,hn',ht⟩ := writeHit h hn heq .w8array
        rw [e']
        exact changedApp hs hn' ht
      · exact skipApp
    · rename_i ev e
      rw [e]
      exact doneApp h hn .rabort
  case FromTo ty1 ty2 =>
    by_cases ht : check_type ty1 x0
    case neg => rw [if_neg ht]; exact skipApp
    rw [if_pos ht]
    cases hd : do_conversion x0 ty1 ty2 with
    | none => exact skipApp
    | some r =>
      cases r with
      | inl ex =>
        obtain ⟨rfl,ht',_,hd'⟩ := do_conversion_INL ⟨ht,ok,h0,hd⟩
        rw [if_pos ht',hd']
        exact doneApp h hn (.rraise (v_rel_lems _ ok).2.2.1)
      | inr r =>
        obtain ⟨ht',_,hd',hv'⟩ := do_conversion_INR ⟨ht,ok,h0,hd⟩
        rw [if_pos ht',hd']
        exact doneApp h hn (.rval hv')
  case Test tst ty =>
    cases heq : semanticPrimitives.do_test tst ty x0 x1 with
    | Eq_type_error => exact skipApp
    | Eq_val p =>
      rw [do_test_lemma ⟨heq,ok,h0,h1⟩]
      exact bool _
  case ThunkOp.AllocThunk m =>
    rw [semanticPrimitives.thunk_op]
    simp only [appThunk h hn h0 m]
    split <;> first | exact skipApp | exact allocApp h hn (.thunk h0)
  case ThunkOp.UpdateThunk m =>
    rw [semanticPrimitives.thunk_op]
    simp only [appThunk h hn h1 m]
    by_cases bad : flag0 ∨ flatSem.bad_thunk_update m y1 t.refs
    · rcases bad with bad|bad <;> simp [bad] <;> first | exact skipApp | split <;> exact skipApp
    simp [not_or] at bad
    simp only [bad.1,bad.2,or_self,if_false]
    rcases writeApp (i := p0) h hn (.thunk (m := m) h1) with miss|⟨_,_,e,f,hs,hn',ht⟩
    · rw [miss]; exact skipApp
    · rw [e,f]
      exact changedApp hs hn' ht

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA


/- HOL4: ∀genv s1 s2 op vs r ^s1_i1 vs_i1.
    do_app s1 op vs = SOME (s2, r) ∧
    LIST_REL (sv_rel genv) (FST s1) (TL s1_i1.refs) ∧
    ~ NULL s1_i1.refs ∧
    LIST_REL (v_rel genv) vs vs_i1 ∧
    SND s1 = s1_i1.ffi ∧
    genv_c_ok genv.c ∧
    op ≠ AallocEmpty ∧
    op ≠ Env_id
    ⇒
     ∃r_i1 s2_i1.
       LIST_REL (sv_rel genv) (FST s2) (TL s2_i1.refs) ∧
       ~ NULL s2_i1.refs ∧
       SND s2 = s2_i1.ffi ∧
       s1_i1.globals = s2_i1.globals ∧
       TAKE 1 s1_i1.refs = TAKE 1 s2_i1.refs ∧
       result_rel v_rel genv r r_i1 ∧
       do_app s1_i1 (astOp_to_flatOp op) vs_i1 = SOME (s2_i1, r_i1)

The antiquoted `s1_i1` is a variable of type `('f_orac_st, 'ffi) flatSem$state`. -/
theorem do_app {κ φ : Type} :
    ∀ (genv : global_env) (s1 s2 : List (store_v semanticPrimitives.v) × ffi.ffi_state φ) (op : ast.op)
      (vs : List semanticPrimitives.v) (r : result semanticPrimitives.v semanticPrimitives.v)
      (s1_i1 : flatSem.state κ φ) (vs_i1 : List flatSem.v),
      semanticPrimitives.do_app s1 op vs = some (s2, r) ∧
        LIST_REL (sv_rel genv) s1.1 (TL s1_i1.refs) ∧ ¬ NULL s1_i1.refs ∧
        LIST_REL (v_rel genv) vs vs_i1 ∧ s1.2 = s1_i1.ffi ∧ genv_c_ok genv.c ∧
        op ≠ .AallocEmpty ∧ op ≠ .Env_id →
      ∃ (r_i1 : result flatSem.v flatSem.v) (s2_i1 : flatSem.state κ φ),
        LIST_REL (sv_rel genv) s2.1 (TL s2_i1.refs) ∧ ¬ NULL s2_i1.refs ∧ s2.2 = s2_i1.ffi ∧
        s1_i1.globals = s2_i1.globals ∧ TAKE 1 s1_i1.refs = TAKE 1 s2_i1.refs ∧
        result_rel v_rel genv r r_i1 ∧
        flatSem.do_app s1_i1 (astOp_to_flatOp op) vs_i1 = some (s2_i1, r_i1) := by
  rintro g ⟨s,io⟩ s' op xs r t ys ⟨he,h,hn,hv,hio,ok,ha,hb⟩
  change io = t.ffi at hio
  subst io
  exact primSim op xs ys h hn ok hv ha hb s' r he

/- HOL4: !x funs e comp_map y t.
    find_recfun x funs = SOME (y,e)
    ⇒
    find_recfun x (compile_funs t comp_map funs) =
      SOME (y, compile_exp (x::t) (comp_map with v := nsBind y (Local None y) comp_map.v) e) -/
theorem find_recfun :
    ∀ (x : varN) (funs : List (varN × varN × ast.exp)) (e : ast.exp) (comp_map : environment) (y : varN)
      (t : List mlstring),
      semanticPrimitives.find_recfun x funs = some (y, e) →
      semanticPrimitives.find_recfun x (compile_funs t comp_map funs) =
        some (y, compile_exp (x :: t) { comp_map with v := nsBind y (Local .None y) comp_map.v } e) := by
  intro x fs e m y t
  induction fs with
  | nil => simp [semanticPrimitives.find_recfun]
  | cons a fs ih =>
    obtain ⟨f,z,b⟩ := a
    by_cases h : f = x <;> simp [compile_funs,semanticPrimitives.find_recfun,h]
    · rintro rfl rfl; exact ⟨rfl,rfl⟩
    · exact ih

/- HOL4: !genv comp_map env flat_env funs t.
    lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧
    LENGTH ts = LENGTH funs'
    ⇒
     env_rel genv
       (alist_to_ns
          (MAP
             (λ(f,n,e).
                (f,
                 Recclosure env funs' f)) funs))
       (MAP
          (λ(fn,n,e).
             (fn,
              Recclosure flat_env
                (compile_funs t
                   (comp_map with v :=
                     bind_locals ts (MAP FST funs') comp_map.v) funs')
                fn))
          (compile_funs t
             (comp_map with v :=
               bind_locals ts (MAP FST funs') comp_map.v) funs)) -/
theorem do_app_rec_help {ts : List backend_common.tra} {funs' : List (varN × varN × ast.exp)} :
    ∀ (genv : global_env) (comp_map : environment) (env : sem_env semanticPrimitives.v)
      (flat_env : flatSem.environment flatSem.v) (funs : List (varN × varN × ast.exp))
      (t : List mlstring),
      lookup_env_rel (v_rel genv) genv comp_map env flat_env.v ∧ LENGTH ts = LENGTH funs' →
      env_rel genv
        (alist_to_ns
          (MAP (fun p : varN × varN × ast.exp => (p.1, semanticPrimitives.v.Recclosure env funs' p.1)) funs))
        (MAP
          (fun p : varN × varN × flatLang.exp =>
            (p.1,
              flatSem.v.Recclosure flat_env
                (compile_funs t
                  { comp_map with v := bind_locals ts (MAP Prod.fst funs') comp_map.v } funs')
                p.1))
          (compile_funs t
            { comp_map with v := bind_locals ts (MAP Prod.fst funs') comp_map.v } funs)) := by
  rintro g m e f fs t ⟨h,hl⟩
  rw [env_rel_LIST_REL]
  induction fs with
  | nil => simp [compile_funs, MAP, LIST_REL]
  | cons a fs ih =>
    obtain ⟨x,y,b⟩ := a
    rw [compile_funs]
    exact ⟨⟨rfl,(v_rel_more_eqns.2.2 _ _ _ _ _).mpr (.inl ⟨m,f,t,ts,rfl,h,hl⟩)⟩,ih⟩

/- HOL4: !genv comp_map locals1 locals2 env.
    global_env_inv genv comp_map locals1 env
    ⇒
    global_env_inv genv comp_map (locals2 ∪ locals1) env -/
theorem global_env_inv_add_locals :
    ∀ (genv : global_env) (comp_map : environment) (locals1 locals2 : set varN)
      (env : sem_env semanticPrimitives.v),
      global_env_inv genv comp_map locals1 env →
      global_env_inv genv comp_map (UNION locals2 locals1) env := by
  intro g m l s e
  rw [v_rel_global_eqn,v_rel_global_eqn]
  rintro ⟨h,c⟩
  refine ⟨?_,c⟩
  rintro i a ⟨hi,ha⟩
  apply h _ _ ⟨?_,ha⟩
  intro x
  exact (hi x).imp_right (fun hn hl => hn (Or.inr hl))

/- HOL4: !genv comp_map env new_vars env' locals env_c.
    set (MAP (Short o FST) new_vars) = nsDom env' ∧
    global_env_inv genv comp_map locals env ∧
    global_env_inv genv (comp_map with v := alist_to_ns new_vars) locals <| v := env'; c := env_c |>
    ⇒
    global_env_inv genv (comp_map with v := nsBindList new_vars comp_map.v) locals
        (env with v := nsAppend env' env.v) -/
theorem global_env_inv_extend2 :
    ∀ (genv : global_env) (comp_map : environment) (env : sem_env semanticPrimitives.v)
      (new_vars : List (varN × var_name)) (env' : «namespace» modN varN semanticPrimitives.v)
      (locals : set varN) (env_c : «namespace» modN ast.conN (Nat × stamp)),
      LIST_TO_SET (MAP ((id.Short : varN → id modN varN) ∘ Prod.fst) new_vars) = nsDom env' ∧
        global_env_inv genv comp_map locals env ∧
        global_env_inv genv { comp_map with v := alist_to_ns new_vars } locals { v := env', c := env_c } →
      global_env_inv genv { comp_map with v := nsBindList new_vars comp_map.v } locals
        { env with v := nsAppend env' env.v } := by
  rintro g m e vars f s c ⟨hd,h,k⟩
  rw [v_rel_global_eqn] at h k ⊢
  refine ⟨?_,h.2⟩
  rintro i a ⟨hi,ha⟩
  dsimp only at ha ⊢
  rw [← namespaceProps.nsAppend_to_nsBindList]
  rcases (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mp ha with he|⟨hn,he,_⟩
  · obtain ⟨n,v,t,l,ht,hv⟩ := k.1 i a ⟨hi,he⟩
    exact ⟨n,v,t,l,(namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr (.inl ht),hv⟩
  · obtain ⟨n,v,t,l,ht,hv⟩ := h.1 i a ⟨hi,he⟩
    have hnone : nsLookup (alist_to_ns (m := modN) vars) i = none := by
      cases hx : nsLookup (alist_to_ns (m := modN) vars) i with
      | none => rfl
      | some x =>
        have hm : nsDom (alist_to_ns (m := modN) vars) i := ⟨x,hx⟩
        rw [namespaceProps.nsDom_alist_to_ns,hd] at hm
        simp [nsDom,hn] at hm
    refine ⟨n,v,t,l,(namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr (.inr ⟨hnone,ht,?_⟩),hv⟩
    rintro (_|⟨p,ps⟩) q ⟨hp,_⟩
    · contradiction
    · simp [alist_to_ns,nsLookupMod,ALOOKUP]

/- HOL4: !(env:'a sem_env) x. (env with v := x) = <| v := x; c := env.c |> -/
theorem sem_env_eq_lemma {α : Type} :
    ∀ (env : sem_env α) (x : «namespace» modN varN α),
      { env with v := x } = ({ v := x, c := env.c } : sem_env α) := by
  intros; rfl

/- HOL4: ∀xs env funs.
    MAP (λ(f,n,e). (f,semanticPrimitives$Recclosure env funs f)) xs =
    MAP (λname. (name,semanticPrimitives$Recclosure env funs name))
      (MAP FST xs) -/
theorem map_rec_env_names {β γ : Type} :
    ∀ (xs : List (varN × β × γ)) (env : sem_env semanticPrimitives.v)
      (funs : List (varN × varN × ast.exp)),
      MAP (fun p : varN × β × γ => (p.1, semanticPrimitives.v.Recclosure env funs p.1)) xs =
        MAP (fun name : varN => (name, semanticPrimitives.v.Recclosure env funs name))
          (MAP Prod.fst xs) := by
  intros; simp [MAP, Function.comp_def]

/- HOL4: !genv vs vs_i1 env e.
    semanticPrimitives$do_opapp vs = SOME (env, e) ∧
    LIST_REL (v_rel genv) vs vs_i1
    ⇒
     ∃comp_map env_i1 t.
       env_all_rel genv comp_map env env_i1 ∧
       flatSem$do_opapp vs_i1 = SOME (env_i1, compile_exp t comp_map e) -/
theorem do_opapp :
    ∀ (genv : global_env) (vs : List semanticPrimitives.v) (vs_i1 : List flatSem.v)
      (env : sem_env semanticPrimitives.v) (e : ast.exp),
      semanticPrimitives.do_opapp vs = some (env, e) ∧ LIST_REL (v_rel genv) vs vs_i1 →
      ∃ comp_map env_i1 t, env_all_rel genv comp_map env env_i1 ∧
        flatSem.do_opapp vs_i1 = some (env_i1, compile_exp t comp_map e) := by
  rintro g vs ws env e ⟨h,hr⟩
  unfold semanticPrimitives.do_opapp at h
  split at h <;> try contradiction
  · rename_i cl x body arg
    cases h
    rcases ws with _|⟨f,_|⟨v,_|⟨w,tail⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hf,hv⟩ := hr
    obtain ⟨m,u,t,tr,rfl,hm⟩ := (v_rel_more_eqns.2.1 _ _ _ _ _).mp hf
    refine ⟨_,⟨(x,v)::u.v⟩,t,.intro (lookup_env_rel_bind (trace := tr) ⟨hm,hv⟩),?_⟩
    rw [flatSem.do_opapp]
  · rename_i cl fs name arg
    split at h <;> try contradiction
    rename_i hd
    split at h <;> try contradiction
    rename_i y body hy
    cases h
    rcases ws with _|⟨f,_|⟨v,_|⟨w,tail⟩⟩⟩ <;> simp [LIST_REL] at hr
    obtain ⟨hf,hv⟩ := hr
    let bs := MAP (fun p : varN × varN × ast.exp => (p.1,semanticPrimitives.v.Recclosure cl fs p.1)) fs
    have hb : semanticPrimitives.build_rec_env fs cl cl.v = nsAppend (alist_to_ns bs) cl.v := by
      rw [namespaceProps.nsAppend_to_nsBindList]
      simp [bs,semanticPrimitives.build_rec_env,nsBindList,MAP,FOLDR,List.foldr_map]
    rw [hb]
    rcases (v_rel_more_eqns.2.2 _ _ _ _ _).mp hf with ⟨m,u,t,ts,rfl,hm,hl⟩ | ⟨m,u,y',b,vars,t,tr,rfl,hdom,hm,hu,hb',hall⟩
    · let m' := {m with v := bind_locals ts (MAP Prod.fst fs) m.v}
      let fs' := compile_funs t m' fs
      let rs := MAP (fun p : varN × varN × flatLang.exp => (p.1,flatSem.v.Recclosure u fs' p.1)) fs'
      have names : MAP Prod.fst fs' = MAP Prod.fst fs := by
        unfold fs'
        generalize m' = mm
        suffices h : ∀ xs, MAP Prod.fst (compile_funs t mm xs) = MAP Prod.fst xs from h fs
        intro fs
        induction fs with
        | nil => simp [compile_funs,MAP]
        | cons a fs ih =>
          obtain ⟨i,j,b⟩ := a
          rw [compile_funs]
          exact congrArg (List.cons i) ih
      have dom : MAP Prod.fst rs = MAP Prod.fst fs := by
        simpa [rs,MAP,Function.comp_def] using names
      have len : LENGTH ts = LENGTH rs := by
        have l := congrArg List.length dom
        simp [MAP] at l
        exact hl.trans l.symm
      have hrel : env_rel g (alist_to_ns bs) rs := do_app_rec_help _ _ _ _ fs t ⟨hm,hl⟩
      have ext := lookup_env_rel_bind_locals bs rs ts m cl u.v ⟨hrel,hm,len⟩
      rw [dom] at ext
      refine ⟨_,⟨(y,v)::(rs ++ u.v)⟩,name::t,.intro (lookup_env_rel_bind (trace := .None) ⟨ext,hv⟩),?_⟩
      change flatSem.do_opapp [.Recclosure u fs' name,v] = _
      rw [flatSem.do_opapp,if_pos (by rw [names]; exact hd)]
      have ff := find_recfun name fs _ m' y t hy
      unfold fs'
      rw [ff]
      have rb : flatSem.build_rec_env fs' u u.v = rs ++ u.v := by
        simp [flatSem.build_rec_env,rs,MAP,FOLDR]
      rw [rb]
    · rw [hy] at hb'
      cases hb'
      let R := lookup_var_rel (μ := modN) (v_rel g) g.v []
      have lookup (x : varN) (hx : x ∈ MAP Prod.fst fs) :
          ∃ a b, ALOOKUP bs x = some a ∧ ALOOKUP vars x = some b ∧ R (.Short x) a b := by
        obtain ⟨n,i,b,t1,t2,t3,hn,lt,ff,he⟩ := hall x hx
        have mem : x ∈ bs.map Prod.fst := by simpa [bs,MAP,Function.comp_def] using hx
        have la : ALOOKUP bs x = some (.Recclosure cl fs x) := by
          cases eq : ALOOKUP bs x with
          | none => exact ((Aux.ALOOKUP_none_iff _ _).mp eq mem).elim
          | some a =>
            obtain ⟨p,_,hp⟩ := List.mem_map.mp (Aux.ALOOKUP_some_mem _ _ _ eq)
            cases hp
            rfl
        refine ⟨_,_,la,hn,lt,trivial,_,he,?_⟩
        exact (v_rel_more_eqns.2.2 _ _ _ _ _).mpr (.inr ⟨m,u,i,b,vars,t2,t3,rfl,hdom,hm,hu,ff,hall⟩)
      have rel : nsAll2 R (alist_to_ns bs) (alist_to_ns vars) := by
        refine ⟨⟨?_,?_⟩,?_,?_⟩
        · rintro (x|_) a ha <;> simp [nsLookup,alist_to_ns,ALOOKUP] at ha ⊢
          have mem := Aux.ALOOKUP_some_mem _ _ _ ha
          have hx : x ∈ bs.map Prod.fst := List.mem_map.mpr ⟨_,mem,rfl⟩
          obtain ⟨_,z,hx,hz,hr⟩ := lookup x (by simpa [bs,MAP,Function.comp_def] using hx)
          rw [ha] at hx
          cases hx
          exact ⟨z,hz,hr⟩
        · rintro (_|_) <;> simp [nsLookupMod,alist_to_ns,ALOOKUP]
        · rintro (x|_) a ha <;> simp [nsLookup,alist_to_ns,ALOOKUP] at ha ⊢
          have mem := Aux.ALOOKUP_some_mem _ _ _ ha
          have hx : x ∈ MAP Prod.fst vars := List.mem_map.mpr ⟨_,mem,rfl⟩
          rw [hdom] at hx
          obtain ⟨z,_,hz,hx,hr⟩ := lookup x (by simpa [MAP,REVERSE] using hx)
          rw [ha] at hx
          cases hx
          exact ⟨z,hz,hr⟩
        · rintro (_|_) <;> simp [nsLookupMod,alist_to_ns,ALOOKUP]
      have ext : lookup_env_rel (v_rel g) g {m with v := nsBindList vars m.v}
          {cl with v := nsAppend (alist_to_ns bs) cl.v} [] := by
        rw [← namespaceProps.nsAppend_to_nsBindList]
        exact ⟨namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨rel,hm.1⟩,hm.2⟩
      refine ⟨_,⟨(y,v)::[]⟩,t,.intro (lookup_env_rel_bind (trace := tr) ⟨ext,hv⟩),?_⟩
      rw [flatSem.do_opapp,hu]
      rfl

/- HOL4: !comp_map (p:ast$pat). pat_bindings (compile_pat comp_map p) = pat_bindings p -/
theorem pat_bindings_compile_pat :
    ∀ (comp_map : environment) (p : ast.pat),
      flatLang.pat_bindings (compile_pat comp_map p) = ast.pat_bindings p := by
  intro m p
  induction p using ast.pat.rec (motive_2 := fun ps =>
      flatLang.pats_bindings (MAP (compile_pat m) ps) = ast.pats_bindings ps) <;>
    simp_all [ast.pat_bindings,ast.pats_bindings,flatLang.pat_bindings,flatLang.pats_bindings,compile_pat,MAP]

/- HOL4: !f x. (\y. f x y) = f x -/
theorem eta2 {α β γ : Type} : ∀ (f : α → β → γ) (x : α), (fun y => f x y) = f x := by
  intros; rfl

/- HOL4: ctor_same_type x x -/
theorem ctor_same_type_refl {α β : Type} {x : Option (α × β)} : flatSem.ctor_same_type x x := by
  cases x <;> simp [flatSem.ctor_same_type]

/- HOL4: ctor_same_type (SOME x) (SOME y) = (SND x = SND y) -/
theorem ctor_same_type_SND {α β γ : Type} {x : α × γ} {y : β × γ} :
    flatSem.ctor_same_type (some x) (some y) = (x.2 = y.2) := by
  rfl

/- HOL4: s_rel genv s t /\
  nsLookup comp_map_c nm = SOME (flat_cn, ty_gp) /\
  same_type src_stamp src_stamp' /\
  genv_c_ok genv.c /\
  genv_c_tys_ok genv.c genv.tys /\
  FLOOKUP genv.c ((flat_cn, OPTION_MAP FST ty_gp), l) = SOME src_stamp /\
  FLOOKUP genv.c (flat_stamp', l') = SOME src_stamp' /\
  (!ty_id ctors. ty_gp = SOME (ty_id, ctors) ==>
    FLOOKUP genv.tys ty_id = SOME ctors)
  ==>
  pmatch_stamps_ok (SOME (flat_cn, ty_gp)) (SOME flat_stamp') l l' -/
theorem genv_c_ok_pmatch_stamps_ok {κ φ μ ν : Type} {genv : global_env} {s : evalSem.state φ}
    {t : flatSem.state κ φ} {comp_map_c : «namespace» μ ν (ctor_id × Option (Nat × List (ctor_id × Nat)))}
    {nm : id μ ν} {flat_cn : ctor_id} {ty_gp : Option (Nat × List (ctor_id × Nat))}
    {src_stamp src_stamp' : stamp} {l l' : Nat} {flat_stamp' : ctor_id × type_id} :
    s_rel genv s t ∧ nsLookup comp_map_c nm = some (flat_cn, ty_gp) ∧
      semanticPrimitives.same_type src_stamp src_stamp' ∧ genv_c_ok genv.c ∧
      genv_c_tys_ok genv.c genv.tys ∧
      FLOOKUP genv.c ((flat_cn, OPTION_MAP Prod.fst ty_gp), l) = some src_stamp ∧
      FLOOKUP genv.c (flat_stamp', l') = some src_stamp' ∧
      (∀ ty_id ctors, ty_gp = some (ty_id, ctors) → FLOOKUP genv.tys ty_id = some ctors) →
    flatSem.pmatch_stamps_ok (some (flat_cn, ty_gp)) (some flat_stamp') l l' := by
  rintro ⟨_,_,hs,hg,ht,ha,hb,hc⟩
  have he := (genv_c_ok_lookup ⟨hg,ha,hb⟩).1.mp hs
  obtain ⟨d,u⟩ := flat_stamp'
  change OPTION_MAP Prod.fst ty_gp = u at he
  subst u
  rcases ty_gp with _|⟨ty,cs⟩
  · exact .exn
  · have hd := hc ty cs rfl
    have mem (c n s) (h : FLOOKUP genv.c ((c,some ty),n) = some s) : MEM (c,n) cs := by
      have h' : FDOM genv.c ((c,some ty),n) := by unfold FLOOKUP at h; simp [FDOM,h]
      obtain ⟨xs,he,hm⟩ := ht c ty n h'
      rw [hd] at he; cases he; exact hm
    exact .ctor rfl (mem _ _ _ ha) (mem _ _ _ hb)

/- HOL4: FST ((I ## f) x) = FST x -/
theorem FST_PAIR_MAP_I {α β γ : Type} {f : β → γ} {x : α × β} :
    (PAIR_MAP I f x).1 = x.1 := by
  rfl

/- HOL4: genv_c_ok genv_c ∧
  FLOOKUP genv_c (cn1, l1) = SOME stamp1 ∧
  FLOOKUP genv_c (cn2, l2) = SOME stamp2 ∧
  same_type stamp1 stamp2 ∧
  FST cn1 = FST cn2 ∧ l1 = l2 ⇒
  same_ctor stamp1 stamp2 -/
theorem genv_c_ok_same_type_FST_eq_imp_same_ctor {genv_c : fmap ((ctor_id × type_id) × Nat) stamp}
    {cn1 cn2 : ctor_id × type_id} {l1 l2 : Nat} {stamp1 stamp2 : stamp} :
    genv_c_ok genv_c ∧ FLOOKUP genv_c (cn1, l1) = some stamp1 ∧ FLOOKUP genv_c (cn2, l2) = some stamp2 ∧
      semanticPrimitives.same_type stamp1 stamp2 ∧ cn1.1 = cn2.1 ∧ l1 = l2 →
    semanticPrimitives.same_ctor stamp1 stamp2 := by
  rintro ⟨hg,ha,hb,hs,hf,hl⟩
  obtain ⟨ht,he⟩ := genv_c_ok_lookup ⟨hg,ha,hb⟩
  exact he.mpr ⟨Prod.ext hf (ht.mp hs),hl⟩

/- HOL4: (!cenv s p v env r env' env'' env_i1 ^s_i1 v_i1 st'.
   semanticPrimitives$pmatch cenv s p v env = r ∧
   s_rel genv st' s_i1 ∧
   global_env_inv genv comp_map2 shadowers senv ∧
   genv_c_ok genv.c ∧
   genv_c_tys_ok genv.c genv.tys ∧
   cenv = senv.c ∧
   comp_map2.c = comp_map.c ∧
   env = env' ++ env'' ∧
   s_i1.globals = genv.v ∧
   s = st'.refs ∧
   v_rel genv v v_i1 ∧
   env_rel genv (alist_to_ns env') env_i1
   ⇒
   ?r_i1.
     flatSem$pmatch s_i1 (compile_pat comp_map p) v_i1 env_i1 = r_i1 ∧
     match_result_rel genv env'' r r_i1) ∧
  (!cenv s ps vs env r env' env'' env_i1 ^s_i1 vs_i1 st'.
   pmatch_list cenv s ps vs env = r ∧
   global_env_inv genv comp_map2 shadowers senv ∧
   genv_c_ok genv.c ∧
   genv_c_tys_ok genv.c genv.tys ∧
   cenv = senv.c ∧
   comp_map2.c = comp_map.c ∧
   env = env' ++ env'' ∧
   s_i1.globals = genv.v ∧
   s_rel genv st' s_i1 ∧
   s = st'.refs ∧
   LIST_REL (v_rel genv) vs vs_i1 ∧
   env_rel genv (alist_to_ns env') env_i1
   ⇒
   ?r_i1.
     pmatch_list s_i1 (MAP (compile_pat comp_map) ps) vs_i1 env_i1 = r_i1 ∧
     match_result_rel genv env'' r r_i1)

The antiquoted `s_i1` is a variable of type `('f_orac_st, 'ffi) flatSem$state`. -/
theorem pmatch {κ φ : Type} {genv : global_env} {comp_map comp_map2 : environment} {shadowers : set varN}
    {senv : sem_env semanticPrimitives.v} :
    (∀ (cenv : «namespace» modN ast.conN (Nat × stamp)) (s : List (store_v semanticPrimitives.v))
        (p : ast.pat) (v : semanticPrimitives.v) (env : List (varN × semanticPrimitives.v))
        (r : match_result (List (varN × semanticPrimitives.v)))
        (env' env'' : List (varN × semanticPrimitives.v)) (env_i1 : List (varN × flatSem.v))
        (s_i1 : flatSem.state κ φ) (v_i1 : flatSem.v) (st' : evalSem.state φ),
      semanticPrimitives.pmatch cenv s p v env = r ∧ s_rel genv st' s_i1 ∧
        global_env_inv genv comp_map2 shadowers senv ∧ genv_c_ok genv.c ∧
        genv_c_tys_ok genv.c genv.tys ∧ cenv = senv.c ∧ comp_map2.c = comp_map.c ∧
        env = env' ++ env'' ∧ s_i1.globals = genv.v ∧ s = st'.refs ∧ v_rel genv v v_i1 ∧
        env_rel genv (alist_to_ns env') env_i1 →
      ∃ r_i1, flatSem.pmatch s_i1 (compile_pat comp_map p) v_i1 env_i1 = r_i1 ∧
        match_result_rel genv env'' r r_i1) ∧
    (∀ (cenv : «namespace» modN ast.conN (Nat × stamp)) (s : List (store_v semanticPrimitives.v))
        (ps : List ast.pat) (vs : List semanticPrimitives.v) (env : List (varN × semanticPrimitives.v))
        (r : match_result (List (varN × semanticPrimitives.v)))
        (env' env'' : List (varN × semanticPrimitives.v)) (env_i1 : List (varN × flatSem.v))
        (s_i1 : flatSem.state κ φ) (vs_i1 : List flatSem.v) (st' : evalSem.state φ),
      semanticPrimitives.pmatch_list cenv s ps vs env = r ∧
        global_env_inv genv comp_map2 shadowers senv ∧ genv_c_ok genv.c ∧
        genv_c_tys_ok genv.c genv.tys ∧ cenv = senv.c ∧ comp_map2.c = comp_map.c ∧
        env = env' ++ env'' ∧ s_i1.globals = genv.v ∧ s_rel genv st' s_i1 ∧ s = st'.refs ∧
        LIST_REL (v_rel genv) vs vs_i1 ∧ env_rel genv (alist_to_ns env') env_i1 →
      ∃ r_i1, flatSem.pmatch_list s_i1 (MAP (compile_pat comp_map) ps) vs_i1 env_i1 = r_i1 ∧
        match_result_rel genv env'' r r_i1) := by
  have core (st : evalSem.state φ) (s : flatSem.state κ φ)
      (hs : s_rel genv st s) (hg : global_env_inv genv comp_map2 shadowers senv)
      (hc : genv_c_ok genv.c) (ht : genv_c_tys_ok genv.c genv.tys) (he : comp_map2.c = comp_map.c) :
      (∀ p a b x y z, v_rel genv a b → env_rel genv (alist_to_ns x) y →
        match_result_rel genv z (semanticPrimitives.pmatch senv.c st.refs p a (x ++ z))
          (flatSem.pmatch s (compile_pat comp_map p) b y)) ∧
      (∀ ps as bs x y z, LIST_REL (v_rel genv) as bs → env_rel genv (alist_to_ns x) y →
        match_result_rel genv z (semanticPrimitives.pmatch_list senv.c st.refs ps as (x ++ z))
          (flatSem.pmatch_list s (MAP (compile_pat comp_map) ps) bs y)) := by
    let P := fun p => ∀ a b x y z, v_rel genv a b → env_rel genv (alist_to_ns x) y →
      match_result_rel genv z (semanticPrimitives.pmatch senv.c st.refs p a (x ++ z))
        (flatSem.pmatch s (compile_pat comp_map p) b y)
    let Q := fun ps => ∀ as bs x y z, LIST_REL (v_rel genv) as bs → env_rel genv (alist_to_ns x) y →
      match_result_rel genv z (semanticPrimitives.pmatch_list senv.c st.refs ps as (x ++ z))
        (flatSem.pmatch_list s (MAP (compile_pat comp_map) ps) bs y)
    have nilQ : Q [] := by
      intro as bs x y z r h
      cases as <;> cases bs <;> simp [LIST_REL] at r <;>
        simp [semanticPrimitives.pmatch_list,flatSem.pmatch_list,MAP,match_result_rel,h]
    have step (p ps) (hp : P p) (ih : Q ps) : Q (p::ps) := by
      intro as bs x y z r h
      rcases as with _|⟨a,as⟩
      · simp [semanticPrimitives.pmatch_list,match_result_rel]
      rcases bs with _|⟨b,bs⟩
      · contradiction
      obtain ⟨hr,rt⟩ := r
      have e := hp a b x y z hr h
      simp only [MAP,List.map_cons,semanticPrimitives.pmatch_list,flatSem.pmatch_list]
      cases h1 : semanticPrimitives.pmatch senv.c st.refs p a (x ++ z) <;>
        cases h2 : flatSem.pmatch s (compile_pat comp_map p) b y <;>
        rw [h1,h2] at e <;> simp only [match_result_rel] at e <;> try contradiction
      all_goals try exact trivial
      · have f := ih as bs x y z rt h
        unfold MAP at f
        cases h3 : semanticPrimitives.pmatch_list senv.c st.refs ps as (x ++ z) <;>
          cases h4 : flatSem.pmatch_list s (List.map (compile_pat comp_map) ps) bs y <;>
          rw [h3,h4] at f <;> simp_all only [match_result_rel]
      · obtain ⟨l,rfl,hl⟩ := e
        exact ih _ _ _ _ _ rt hl
    suffices allP : ∀ p, P p by
      refine ⟨allP,?_⟩
      intro ps
      change Q ps
      induction ps with
      | nil => exact nilQ
      | cons p ps ih => exact step p ps (allP p) ih
    intro p
    induction p using ast.pat.rec (motive_2 := Q) with
    | nil => exact nilQ
    | cons p ps hp ih => exact step p ps hp ih
    | Pany =>
      intro a b x y z r h
      rw [compile_pat,semanticPrimitives.pmatch,flatSem.pmatch]
      exact ⟨x,rfl,h⟩
    | Pvar i =>
      intro a b x y z r h
      rw [compile_pat,semanticPrimitives.pmatch,flatSem.pmatch]
      exact ⟨(i,a)::x,rfl,.bind h r⟩
    | Pas p i ih =>
      intro a b x y z r h
      rw [compile_pat,semanticPrimitives.pmatch,flatSem.pmatch]
      exact ih a b ((i,a)::x) ((i,b)::y) z r (.bind h r)
    | Ptannot p t ih =>
      intro a b x y z r h
      rw [compile_pat,semanticPrimitives.pmatch]
      exact ih a b x y z r h
    | Plit l =>
      intro a b x y z r h
      cases r <;> simp [semanticPrimitives.pmatch,flatSem.pmatch,compile_pat,match_result_rel]
      rename_i l'
      by_cases h1 : l = l' <;> by_cases h2 : semanticPrimitives.lit_same_type l l' <;> simp [h1,h2,h]
    | Pref p ih =>
      intro a b x y z r h
      cases r <;> simp [semanticPrimitives.pmatch,compile_pat,match_result_rel]
      rename_i i flag
      cases hs with
      | intro hn hr _ _ _ =>
        have len := (rel_el.mp hr).1
        by_cases hi : i < LENGTH st.refs
        case neg => simp [semanticPrimitives.store_lookup,hi]
        have hl : i+1 < LENGTH s.refs := by
          rw [len] at hi
          cases e : s.refs <;> simp [e,LENGTH,TL] at hi ⊢ <;> omega
        rw [flatSem.pmatch,semanticPrimitives.store_lookup,if_pos hi,semanticPrimitives.store_lookup,if_pos hl]
        have hv := (rel_el.mp hr).2 i hi
        rw [EL]
        generalize EL i st.refs = v at hv ⊢
        generalize EL i (TL s.refs) = w at hv ⊢
        cases hv <;> simp
        exact ih _ _ x y z (by assumption) h
    | Pcon cn ps ih =>
      intro a b x y z r h
      cases cn <;> cases r <;> simp only [semanticPrimitives.pmatch,compile_pat,OPTION_MAP,OPTION_JOIN] <;> try exact trivial
      · rename_i vs ws hl hr
        by_cases e : LENGTH ps = LENGTH vs
        case neg => simp [e,match_result_rel]
        have ok : flatSem.pmatch_stamps_ok (α := ctor_id) (β := Nat) none none
            (LENGTH (MAP (compile_pat comp_map) ps)) (LENGTH ws) :=
          .tuple (by simpa [LENGTH,MAP] using e.trans hl)
        rw [flatSem.pmatch,if_neg (not_not_intro ok)]
        rw [if_pos e,if_pos ⟨rfl,by simpa [MAP,LENGTH] using e.trans hl⟩]
        exact ih _ _ _ _ _ (rel_el.mpr ⟨hl,hr⟩) h
      · rename_i nm stamp cn' vs ws hl hr hf
        cases hn : nsLookup senv.c nm with
        | none => trivial
        | some a =>
          obtain ⟨l,t⟩ := a
          by_cases ok : semanticPrimitives.same_type t stamp ∧ LENGTH ps = l
          case neg => simp [ok,match_result_rel]
          obtain ⟨c,g,hm,hu,hg'⟩ := (v_rel_global_eqn.mp hg).2 _ _ _ hn
          rw [he] at hm
          have hok := genv_c_ok_pmatch_stamps_ok ⟨hs,hm,ok.1,hc,ht,hu,hf,hg'⟩
          have ee : LENGTH (MAP (compile_pat comp_map) ps) = l := by simpa [MAP,LENGTH] using ok.2
          rw [hm,flatSem.pmatch,ee,← hl,if_neg (not_not_intro hok)]
          simp only [ok,OPTION_MAP,semanticPrimitives.same_ctor]
          by_cases eq : t = stamp
          · obtain ⟨e1,e2⟩ := (genv_c_ok_lookup ⟨hc,hu,hf⟩).2.mp eq
            rw [eq,← e1,← e2]
            simp only [↓reduceIte,and_self]
            exact ih _ _ _ _ _ (rel_el.mpr ⟨hl,hr⟩) h
          · have ne : ¬ (some c = some cn'.1 ∧ l = LENGTH vs) := by
              rintro ⟨h1,h2⟩
              exact eq (genv_c_ok_same_type_FST_eq_imp_same_ctor ⟨hc,hu,hf,ok.1,Option.some.inj h1,h2⟩)
            rw [if_neg eq,if_neg ne]
            trivial
  constructor
  · rintro _ _ p a _ _ x z y s b st ⟨rfl,hs,hg,hc,ht,rfl,he,rfl,_,rfl,hr,h⟩
    exact ⟨_,rfl,(core st s hs hg hc ht he).1 p a b x y z hr h⟩
  · rintro _ _ ps as _ _ x z y s bs st ⟨rfl,hg,hc,ht,rfl,he,rfl,_,hs,rfl,hr,h⟩
    exact ⟨_,rfl,(core st s hs hg hc ht he).2 ps as bs x y z hr h⟩

/- HOL4: opt_bind NONE = \x y.y -/
theorem opt_bind_lem {α β : Type} :
    misc.opt_bind (none : Option α) = fun (_x : β) (y : List (α × β)) => y := by
  rfl

/- HOL4: env with v updated_by (λy. y) = (env : 'a flatSem$environment) -/
theorem env_updated_lem {α : Type} {env : flatSem.environment α} :
    { env with v := (fun y => y) env.v } = env := by
  rfl

/- HOL4: !env s s' exps e x.
    flatSem$evaluate env s exps = (s', Rerr x)
    ⇒
    evaluate env s [FOLDR (Let t NONE) e exps] = (s', Rerr x) -/
theorem evaluate_foldr_let_err {κ φ : Type} {t : backend_common.tra} :
    ∀ (env : flatSem.environment flatSem.v) (s s' : flatSem.state κ φ) (exps : List flatLang.exp)
      (e : flatLang.exp) (x : semanticPrimitives.error_result flatSem.v),
      flatSem.evaluate env s exps = (s', .Rerr x) →
      flatSem.evaluate env s [FOLDR (flatLang.exp.Let t none) e exps] = (s', .Rerr x) := by
  intro env s s' es e x
  induction es generalizing s with
  | nil => simp [flatSem.evaluate]
  | cons a es ih =>
    simp only [FOLDR,List.foldr_cons] at *
    intro he
    rw [flatSem.evaluate,(flatSem.fix_clock_evaluate _ _ _ e []).1]
    cases es with
    | nil => rw [he]
    | cons b bs =>
      rw [flatSem.evaluate,(flatSem.fix_clock_evaluate _ _ _ e []).1] at he
      generalize flatSem.evaluate env s [a] = r at he ⊢
      rcases r with ⟨u,vs|err⟩
      · apply ih u
        simp only at he
        generalize flatSem.evaluate env u (b :: bs) = v at he ⊢
        rcases v with ⟨w,vs|err⟩ <;> simp_all
      · exact he

/- HOL4: env_domain_eq (var_map : source_to_flat$environment) (env : 'a sem_env)⇔
    nsDom var_map.v = nsDom env.v ∧
    nsDomMod var_map.v = nsDomMod env.v ∧
    nsDom var_map.c = nsDom env.c ∧
    nsDomMod var_map.c = nsDomMod env.c -/
def env_domain_eq {α : Type} (var_map : environment) (env : sem_env α) : Prop :=
  nsDom var_map.v = nsDom env.v ∧ nsDomMod var_map.v = nsDomMod env.v ∧
  nsDom var_map.c = nsDom env.c ∧ nsDomMod var_map.c = nsDomMod env.c

/- HOL4: nsDom comp_ns = nsDom env ∧ nsDomMod comp_ns = nsDomMod env ∧
  (∀id value. nsLookup env id = SOME value ⇒
    ∃compiled. nsLookup comp_ns id = SOME compiled ∧ R id value compiled) ⇒
  nsAll2 R env comp_ns -/
theorem nsAll2_from_lookup_domains {μ ν α β : Type} {comp_ns : «namespace» μ ν β}
    {env : «namespace» μ ν α} {R : id μ ν → α → β → Prop} :
    nsDom comp_ns = nsDom env ∧ nsDomMod comp_ns = nsDomMod env ∧
      (∀ id value, nsLookup env id = some value →
        ∃ compiled, nsLookup comp_ns id = some compiled ∧ R id value compiled) →
    nsAll2 R env comp_ns := by
  rintro ⟨hd,hm,h⟩
  have hmod (p) : nsLookupMod comp_ns p = none ↔ nsLookupMod env p = none := by
    have e := congrFun hm p
    unfold nsDomMod at e
    cases a : nsLookupMod comp_ns p <;> cases b : nsLookupMod env p <;> simp_all
  refine ⟨⟨h,fun p => (hmod p).mp⟩,?_,fun p => (hmod p).mpr⟩
  intro i b hb
  have hi : nsDom env i := by rw [← hd]; exact ⟨b,hb⟩
  obtain ⟨a,ha⟩ := hi
  obtain ⟨_,hc,hr⟩ := h _ _ ha
  rw [hb] at hc; cases hc; exact ⟨a,ha,hr⟩

/- HOL4: global_env_inv genv comp_map {} env ∧ env_domain_eq comp_map env ⇒
  lookup_env_rel (v_rel genv) genv comp_map env [] -/
theorem global_env_inv_lookup_env_rel {genv : global_env} {comp_map : environment}
    {env : sem_env semanticPrimitives.v} :
    global_env_inv genv comp_map EMPTY env ∧ env_domain_eq comp_map env →
    lookup_env_rel (v_rel genv) genv comp_map env [] := by
  rw [v_rel_global_eqn]
  rintro ⟨⟨hv,hc⟩,a,b,c,d⟩
  constructor
  · refine nsAll2_from_lookup_domains ⟨a,b,?_⟩
    intro i v h
    obtain ⟨n,w,t,k,he,hl,hw,hr,hk⟩ := hv i v ⟨fun _ => .inr id,h⟩
    exact ⟨_,he,hl,hk,w,hw,hr⟩
  · refine nsAll2_from_lookup_domains ⟨c,d,?_⟩
    rintro i ⟨l,s⟩ h
    obtain ⟨n,t,he,hr⟩ := hc _ _ _ h
    exact ⟨_,he,hr⟩

/- HOL4: nsDomMod env1 = nsDomMod env2 ⇒
  ∀path. nsLookupMod env1 path = NONE ⇔ nsLookupMod env2 path = NONE -/
theorem nsDomMod_eq_lookup_none {μ ν₁ ν₂ α β : Type} {env1 : «namespace» μ ν₁ α}
    {env2 : «namespace» μ ν₂ β} :
    nsDomMod env1 = nsDomMod env2 →
    ∀ path, nsLookupMod env1 path = none ↔ nsLookupMod env2 path = none := by
  intro he p
  have e := congrFun he p
  unfold nsDomMod at e
  cases h : nsLookupMod env1 p <;> cases k : nsLookupMod env2 p <;> simp_all

/- HOL4: nsDom env1 = nsDom env2 ∧
  nsDomMod env1 = nsDomMod env2 ∧
  nsOpen path env1 = SOME opened1 ∧
  nsOpen path env2 = SOME opened2 ⇒
  nsDom opened1 = nsDom opened2 ∧
  nsDomMod opened1 = nsDomMod opened2 -/
theorem nsOpen_domain_eq {μ ν α β : Type} {env1 opened1 : «namespace» μ ν α}
    {env2 opened2 : «namespace» μ ν β} {path : List μ} :
    nsDom env1 = nsDom env2 ∧ nsDomMod env1 = nsDomMod env2 ∧ nsOpen path env1 = some opened1 ∧
      nsOpen path env2 = some opened2 →
    nsDom opened1 = nsDom opened2 ∧ nsDomMod opened1 = nsDomMod opened2 := by
  rintro ⟨hd,hm,h,k⟩
  constructor
  · funext i
    unfold nsDom at *
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ h,namespaceProps.nsLookup_after_nsOpen _ _ _ _ k]
    exact congrFun hd _
  · funext p
    unfold nsDomMod at *
    rw [namespaceProps.nsLookupMod_after_nsOpen _ _ _ _ h,namespaceProps.nsLookupMod_after_nsOpen _ _ _ _ k]
    exact congrFun hm _

/- HOL4: env_domain_eq comp_map env ∧
  global_env_inv genv comp_map {} env ∧
  open_dec_env path env = SOME opened ⇒
  ∃opened_map.
    open_compile_env path comp_map = SOME opened_map ∧
    env_domain_eq opened_map opened ∧
    global_env_inv genv opened_map {} opened -/
theorem open_env_invs {comp_map : environment} {env opened : sem_env semanticPrimitives.v}
    {genv : global_env} {path : List modN} :
    env_domain_eq comp_map env ∧ global_env_inv genv comp_map EMPTY env ∧
      semanticPrimitives.open_dec_env path env = some opened →
    ∃ opened_map, open_compile_env path comp_map = some opened_map ∧ env_domain_eq opened_map opened ∧
      global_env_inv genv opened_map EMPTY opened := by
  rintro ⟨hd,hg,ho⟩
  obtain ⟨m,hm,_⟩ := lookup_env_rel_open ⟨global_env_inv_lookup_env_rel ⟨hg,hd⟩,ho⟩
  refine ⟨m,hm,?_⟩
  unfold semanticPrimitives.open_dec_env at ho
  unfold open_compile_env at hm
  split at ho <;> try contradiction
  rename_i v hv
  split at ho <;> try contradiction
  rename_i c hc
  split at hm <;> try contradiction
  rename_i w hw
  split at hm <;> try contradiction
  rename_i d hd'
  cases ho; cases hm
  obtain ⟨a,b⟩ := nsOpen_domain_eq ⟨hd.1,hd.2.1,hw,hv⟩
  refine ⟨⟨a,b,nsOpen_domain_eq ⟨hd.2.2.1,hd.2.2.2,hd',hc⟩⟩,?_⟩
  rw [v_rel_global_eqn] at hg ⊢
  dsimp only
  constructor
  · rintro i x ⟨_,he⟩
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ hv] at he
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ hw]
    exact hg.1 _ _ ⟨fun _ => Or.inr id,he⟩
  · intro i ar s he
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ hc] at he
    rw [namespaceProps.nsLookup_after_nsOpen _ _ _ _ hd']
    exact hg.2 _ _ _ he

/- HOL4: env_domain_eq env1 env1' ∧
   env_domain_eq env2 env2'
   ⇒
   env_domain_eq (extend_env env1 env2) (extend_dec_env env1' env2') -/
theorem env_domain_eq_append {env1 env2 : environment} {env1' env2' : sem_env semanticPrimitives.v} :
    env_domain_eq env1 env1' ∧ env_domain_eq env2 env2' →
    env_domain_eq (extend_env env1 env2) (semanticPrimitives.extend_dec_env env1' env2') := by
  rintro ⟨⟨a,b,c,d⟩,e,f,g,h⟩
  obtain ⟨u,v⟩ := namespaceProps.nsDom_nsAppend_equal _ _ _ _ ⟨a,e,b,f⟩
  exact ⟨u,v,namespaceProps.nsDom_nsAppend_equal _ _ _ _ ⟨c,g,d,h⟩⟩

/- HOL4: !genv var_map1 var_map2 env1 env2.
    env_domain_eq var_map1 env1 ∧
    global_env_inv genv var_map1 {} env1 ∧
    global_env_inv genv var_map2 {} env2
    ⇒
    global_env_inv genv (extend_env var_map1 var_map2) {} (extend_dec_env env1 env2) -/
theorem global_env_inv_append :
    ∀ (genv : global_env) (var_map1 var_map2 : environment) (env1 env2 : sem_env semanticPrimitives.v),
      env_domain_eq var_map1 env1 ∧ global_env_inv genv var_map1 EMPTY env1 ∧
        global_env_inv genv var_map2 EMPTY env2 →
      global_env_inv genv (extend_env var_map1 var_map2) EMPTY
        (semanticPrimitives.extend_dec_env env1 env2) := by
  intro g m n e f
  simp only [v_rel_global_eqn,env_domain_eq]
  rintro ⟨⟨a,b,c,d⟩,⟨h1,k1⟩,h2,k2⟩
  have other {α β varN : Type} (x : «namespace» modN varN α) (y : «namespace» modN varN β)
      (hd : nsDom x = nsDom y) (i : id modN varN) (he : nsLookup y i = none) : nsLookup x i = none := by
    cases h : nsLookup x i with
    | none => rfl
    | some v =>
      have hi : nsDom x i := ⟨_,h⟩
      rw [hd] at hi
      simp [nsDom,he] at hi
  constructor
  · rintro i v ⟨hi,h⟩
    rcases (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mp h with h|⟨hn,h,hp⟩
    · obtain ⟨u,w,t,l,he,hr⟩ := h1 _ _ ⟨hi,h⟩
      exact ⟨u,w,t,l,(namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr (.inl he),hr⟩
    · obtain ⟨u,w,t,l,he,hr⟩ := h2 _ _ ⟨hi,h⟩
      exact ⟨u,w,t,l,(namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr
        (.inr ⟨other _ _ a i hn,he,fun p q hx => (nsDomMod_eq_lookup_none b p).mpr (hp p q hx)⟩),hr⟩
  · intro i ar st h
    rcases (namespaceProps.nsLookup_nsAppend_some _ _ _ _).mp h with h|⟨hn,h,hp⟩
    · obtain ⟨u,t,he,hr⟩ := k1 _ _ _ h
      exact ⟨u,t,(namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr (.inl he),hr⟩
    · obtain ⟨u,t,he,hr⟩ := k2 _ _ _ h
      exact ⟨u,t,(namespaceProps.nsLookup_nsAppend_some _ _ _ _).mpr
        (.inr ⟨other _ _ c i hn,he,fun p q hx => (nsDomMod_eq_lookup_none d p).mpr (hp p q hx)⟩),hr⟩

/- HOL4: idx_prev idx idx2 <=>
  idx.vidx <= idx2.vidx /\ idx.tidx <= idx2.tidx /\ idx.eidx <= idx2.eidx -/
def idx_prev (idx idx2 : next_indices) : Prop :=
  idx.vidx ≤ idx2.vidx ∧ idx.tidx ≤ idx2.tidx ∧ idx.eidx ≤ idx2.eidx

/- HOL4: idx_prev idx idx -/
theorem idx_prev_refl {idx : next_indices} : idx_prev idx idx := by
  simp [idx_prev]

/- HOL4: idx_prev idx idx2 /\ idx_prev idx2 idx3 ==> idx_prev idx idx3 -/
theorem idx_prev_trans {idx idx2 idx3 : next_indices} :
    idx_prev idx idx2 ∧ idx_prev idx2 idx3 → idx_prev idx idx3 := by
  simp only [idx_prev]; omega

/- HOL4: Datatype:
  idx_types =
  Idx_Var | Idx_Type | Idx_Exn -/
inductive idx_types where
  | Idx_Var | Idx_Type | Idx_Exn
  deriving Inhabited
export idx_types (Idx_Var Idx_Type Idx_Exn)

/- HOL4: (!x. P x) = (P Idx_Var ∧ P Idx_Type ∧ P Idx_Exn) -/
theorem idx_types_FORALL {P : idx_types → Prop} :
    (∀ x, P x) = (P Idx_Var ∧ P Idx_Type ∧ P Idx_Exn) := by
  apply propext
  constructor
  · exact fun h => ⟨h _,h _,h _⟩
  · rintro ⟨a,b,c⟩ x; cases x <;> assumption

/- HOL4: ALL_DISJOINT xs ⇔
  ∀i j. i < LENGTH xs ∧ j < LENGTH xs ∧ i ≠ j ⇒ EL i xs ∩ EL j xs = ∅ -/
def ALL_DISJOINT {α : Type} (xs : List (set α)) : Prop :=
  ∀ i j, i < LENGTH xs ∧ j < LENGTH xs ∧ i ≠ j → INTER (EL i xs) (EL j xs) = EMPTY

/- HOL4: (ALL_DISJOINT [x] = T) ∧
  (ALL_DISJOINT (x :: y :: zs) = (DISJOINT x y ∧ ALL_DISJOINT (x ∪ y :: zs))) -/
theorem ALL_DISJOINT_CONS {α : Type} {x y : set α} {zs : List (set α)} :
    (ALL_DISJOINT [x] = True) ∧
    (ALL_DISJOINT (x :: y :: zs) = (DISJOINT x y ∧ ALL_DISJOINT (UNION x y :: zs))) := by
  have char (xs : List (set α)) :
      ALL_DISJOINT xs ↔ ∀ (a : α) i j, i < LENGTH xs → j < LENGTH xs →
        EL i xs a → EL j xs a → i = j := by
    constructor
    · intro h a i j hi hj ha hb
      by_cases e : i = j
      · exact e
      · exact False.elim (Eq.mp (congrFun (h i j ⟨hi,hj,e⟩) a) ⟨ha,hb⟩)
    · rintro h i j ⟨hi,hj,hne⟩
      funext a; apply propext
      exact iff_of_false (fun hab => hne (h a _ _ hi hj hab.1 hab.2)) id
  have cons (s : set α) (xs : List (set α)) :
      ALL_DISJOINT (s::xs) ↔ ALL_DISJOINT xs ∧ ∀ a i, i < LENGTH xs → s a → ¬ EL i xs a := by
    rw [char,char]
    constructor
    · intro h
      exact ⟨fun a i j hi hj ha hb => Nat.succ.inj (h a (i+1) (j+1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) ha hb),fun a i hi ha hb =>
        Nat.zero_ne_add_one i (h a 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi) ha hb)⟩
    · rintro ⟨h,k⟩ a (_|i) (_|j) hi hj ha hb
      · rfl
      · exact (k a j (Nat.lt_of_succ_lt_succ hj) ha hb).elim
      · exact (k a i (Nat.lt_of_succ_lt_succ hi) hb ha).elim
      · exact congrArg Nat.succ (h a i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) ha hb)
  constructor
  · simp [cons,char,LENGTH]
  · rw [cons,cons,cons]
    apply propext
    constructor
    · rintro ⟨⟨h,k⟩,l⟩
      refine ⟨?_,h,?_⟩
      · funext a; apply propext
        exact iff_of_false (fun e => l a 0 (Nat.zero_lt_succ _) e.1 e.2) id
      · rintro a i hi (hx|hy)
        · exact l a (i+1) (Nat.succ_lt_succ hi) hx
        · exact k a i hi hy
    · rintro ⟨h,k,l⟩
      refine ⟨⟨k,fun a i hi ha => l a i hi (Or.inr ha)⟩,?_⟩
      rintro a (_|i) hi ha hb
      · exact Eq.mp (congrFun h a) ⟨ha,hb⟩
      · exact l a i (Nat.lt_of_succ_lt_succ hi) (Or.inl ha) hb

/- HOL4: idx_block start_idx end_idx =
  {(i, Idx_Var) | start_idx.vidx ≤ i ∧ i < end_idx.vidx} ∪
  {(i, Idx_Type) | start_idx.tidx ≤ i ∧ i < end_idx.tidx} ∪
  {(i, Idx_Exn) | start_idx.eidx ≤ i ∧ i < end_idx.eidx} -/
def idx_block (start_idx end_idx : next_indices) : set (Nat × idx_types) :=
  UNION (UNION
    (fun p => ∃ i, p = (i, Idx_Var) ∧ start_idx.vidx ≤ i ∧ i < end_idx.vidx)
    (fun p => ∃ i, p = (i, Idx_Type) ∧ start_idx.tidx ≤ i ∧ i < end_idx.tidx))
    (fun p => ∃ i, p = (i, Idx_Exn) ∧ start_idx.eidx ≤ i ∧ i < end_idx.eidx)

/- HOL4: idx_final_block start_idx =
  {(i, Idx_Var) | start_idx.vidx ≤ i} ∪
  {(i, Idx_Type) | start_idx.tidx ≤ i} ∪
  {(i, Idx_Exn) | start_idx.eidx ≤ i} -/
def idx_final_block (start_idx : next_indices) : set (Nat × idx_types) :=
  UNION (UNION
    (fun p => ∃ i, p = (i, Idx_Var) ∧ start_idx.vidx ≤ i)
    (fun p => ∃ i, p = (i, Idx_Type) ∧ start_idx.tidx ≤ i))
    (fun p => ∃ i, p = (i, Idx_Exn) ∧ start_idx.eidx ≤ i)

/- HOL4: genv_allocated_idxs genv =
     {(i, Idx_Var) | i < LENGTH genv.v ∧ EL i genv.v <> NONE} ∪
        {(i, Idx_Type) | ?cn a. ((cn, SOME i), a) ∈ FDOM genv.c} ∪
        {(i, Idx_Type) | i ∈ FDOM genv.tys} ∪
        {(i, Idx_Exn) | ?a. ((i, NONE), a) ∈ FDOM genv.c} -/
def genv_allocated_idxs (genv : global_env) : set (Nat × idx_types) :=
  UNION (UNION (UNION
    (fun p => ∃ i, p = (i, Idx_Var) ∧ i < LENGTH genv.v ∧ EL i genv.v ≠ none)
    (fun p => ∃ i, p = (i, Idx_Type) ∧ ∃ cn a, ((cn, some i), a) ∈ FDOM genv.c))
    (fun p => ∃ i, p = (i, Idx_Type) ∧ i ∈ FDOM genv.tys))
    (fun p => ∃ i, p = (i, Idx_Exn) ∧ ∃ a, ((i, none), a) ∈ FDOM genv.c)

/- HOL4: env_gen_inv (e : environment_generation_store) =
    (domain e.envs ⊆ count e.next) -/
def env_gen_inv (e : environment_generation_store) : Prop :=
  SUBSET (sptree.domain e.envs) (count e.next)

/- HOL4: env_store_inv (e : environment_store) =
    (domain e.env_gens ⊆ count e.next) -/
def env_store_inv (e : environment_store) : Prop :=
  SUBSET (sptree.domain e.env_gens) (count e.next)

/- HOL4: inc_compile_prog env_id c p = (c', p') /\
  env_store_inv c.envs ==>
  env_store_inv c'.envs /\
  subspt c.envs.env_gens c'.envs.env_gens -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat sptree

theorem sub_iff {α : Type} {s t : spt α} :
    subspt s t ↔ ∀ k v, sptree.lookup k s = some v → sptree.lookup k t = some v := by
  constructor
  · exact fun h k v => Aux.subspt_lookup _ _ k v h
  · intro h
    induction s generalizing t with
    | LN => trivial
    | LS a => simpa [subspt,Aux.lookup_zero_center] using h 0 a (by rw [Aux.lookup_zero_center]; rfl)
    | BN l r il ir =>
      refine ⟨il ?_,ir ?_⟩
      · intro k v hv
        simpa [Aux.lookup_even_left] using h (2*k+2) v (by rw [Aux.lookup_even_left]; exact hv)
      · intro k v hv
        simpa [Aux.lookup_odd_right] using h (2*k+1) v (by rw [Aux.lookup_odd_right]; exact hv)
    | BS l a r il ir =>
      refine ⟨?_,il ?_,ir ?_⟩
      · simpa [Aux.lookup_zero_center] using h 0 a (by rw [Aux.lookup_zero_center]; rfl)
      · intro k v hv
        simpa [Aux.lookup_even_left] using h (2*k+2) v (by rw [Aux.lookup_even_left]; exact hv)
      · intro k v hv
        simpa [Aux.lookup_odd_right] using h (2*k+1) v (by rw [Aux.lookup_odd_right]; exact hv)

theorem sub_trans {α : Type} {a b c : spt α} (h : subspt a b) (k : subspt b c) :
    subspt a c := sub_iff.mpr fun i v e => sub_iff.mp k i v (sub_iff.mp h i v e)

theorem fresh {α : Type} {s : spt α} {i : Nat} (x : α) (h : SUBSET (domain s) (count i)) :
    SUBSET (domain (insert i x s)) (count (i+1)) ∧ subspt s (insert i x s) := by
  constructor
  · intro k hk
    rw [Aux.domain_iff, Aux.lookup_insert] at hk
    by_cases e : k = i
    · subst k; exact Nat.lt_succ_self _
    · rw [if_neg e] at hk
      exact Nat.lt_succ_of_lt (h k ((Aux.domain_iff _ _).mpr hk))
  · apply sub_iff.mpr
    intro k v hv
    have hk : k < i := h k ((Aux.domain_iff _ _).mpr ⟨_,hv⟩)
    rwa [Aux.lookup_insert,if_neg (Nat.ne_of_lt hk)]

theorem dec_progress (t n next env envs ds) :
    let r := compile_decs t n next env envs ds
    idx_prev next r.2.1 ∧ r.2.2.2.1.generation = envs.generation ∧
    (env_gen_inv envs → env_gen_inv r.2.2.2.1 ∧ subspt envs.envs r.2.2.2.1.envs) := by
  fun_induction compile_decs t n next env envs ds
  all_goals simp_all only
  case case11 | case14 =>
    rename_i ih₁ ih₂
    obtain ⟨ha,he,hf⟩ := ih₁
    obtain ⟨hb,hg,hh⟩ := ih₂
    refine ⟨idx_prev_trans ⟨ha,hb⟩,trivial,?_⟩
    intro h
    obtain ⟨h1,h2⟩ := hf h
    obtain ⟨h3,h4⟩ := hh h1
    exact ⟨trivial,sub_trans h2 h4⟩
  all_goals first
    | assumption
    | exact ⟨trivial,trivial,fun _ => ⟨trivial,trivial⟩⟩
    | exact ⟨by simp [idx_prev],trivial,fun h => fresh _ h⟩
    | exact ⟨by simp [idx_prev],trivial,fun _ => ⟨trivial,sub_iff.mpr (fun _ _ e => e)⟩⟩

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem inc_compile_prog_env_submap {env_id : Nat × Nat} {c c' : config} {p : List ast.dec}
    {p' : List flatLang.exp} :
    inc_compile_prog env_id c p = (c', p') ∧ env_store_inv c.envs →
    env_store_inv c'.envs ∧ sptree.subspt c.envs.env_gens c'.envs.env_gens := by
  unfold inc_compile_prog
  dsimp only
  
  rintro ⟨he,h⟩
  cases he
  exact fresh _ h

/- HOL4: src_orac_step_invs ci (g : ast$dec list -> ast$dec list) eval_state =
  (case (ci, eval_state) of
    | (NONE, NONE) => T
    | (SOME dec, SOME (EvalOracle s)) => (
    (!k env_id state_v decs. s.oracle k = (env_id, state_v, decs) ==>
        ?c x. dec state_v = SOME (c, x)) /\
    let c_orac = FST o THE o dec o FST o SND o s.oracle in
    (!k env_id state_v decs. s.oracle k = (env_id, state_v, decs) ==>
        c_orac (SUC k) = FST (inc_compile_prog env_id (c_orac k) (g decs))))
    | _ => F
  ) -/
def src_orac_step_invs {κ : Type} [Nonempty κ] (ci : Option (semanticPrimitives.v → Option (config × κ)))
    (g : List ast.dec → List ast.dec) (eval_state : Option eval_state) : Prop :=
  match ci, eval_state with
  | none, none => True
  | some dec, some (EvalOracle s) =>
    (∀ k env_id state_v decs, s.oracle k = (env_id, state_v, decs) → ∃ c x, dec state_v = some (c, x)) ∧
    let c_orac : Nat → config := Prod.fst ∘ THE ∘ dec ∘ Prod.fst ∘ Prod.snd ∘ s.oracle
    ∀ k env_id state_v decs, s.oracle k = (env_id, state_v, decs) →
      c_orac (k + 1) = (inc_compile_prog env_id (c_orac k) (g decs)).1
  | _, _ => False

/- HOL4: orac_rel_inner dec s (s_compiler : compiler_fun)
        (g : ast$dec list -> ast$dec list) c <=>
    !k env_id state_v decs. s.oracle k = (env_id, state_v, decs) ==>
        let x = THE (dec state_v) in
        let f_decs = SND (inc_compile_prog env_id (FST x) (g decs)) in
        c.compile_oracle k = (SND x, f_decs) /\
        (s_compiler (env_id, state_v, decs) <> NONE ==>
            ?bytes words f_st st_v2.
            c.compile (SND x) f_decs = SOME (bytes, words, f_st) /\
            s_compiler (env_id, state_v, decs) = SOME (st_v2, bytes, words) /\
            (!x2. dec st_v2 = SOME x2 ==> SND x2 = f_st)) -/
def orac_rel_inner {κ : Type} [Nonempty κ] (dec : semanticPrimitives.v → Option (config × κ))
    (s : eval_oracle_state) (s_compiler : compiler_fun) (g : List ast.dec → List ast.dec)
    (c : flatSem.install_config κ) : Prop :=
  ∀ k env_id state_v decs, s.oracle k = (env_id, state_v, decs) →
    let x := THE (dec state_v)
    let f_decs := (inc_compile_prog env_id x.1 (g decs)).2
    c.compile_oracle k = (x.2, f_decs) ∧
    (s_compiler (env_id, state_v, decs) ≠ none →
      ∃ bytes words f_st st_v2,
        c.compile x.2 f_decs = some (bytes, words, f_st) ∧
        s_compiler (env_id, state_v, decs) = some (st_v2, bytes, words) ∧
        ∀ x2, dec st_v2 = some x2 → x2.2 = f_st)

/- HOL4: orac_rel interp g src_eval flat_eval <=> (case (interp, src_eval) of
    | (_, NONE) => T
    | (SOME dec, SOME (EvalOracle s)) => (
    ? s_compiler.
    s.custom_do_eval = source_eval_oracleProof$do_eval_oracle s_compiler g /\
    orac_rel_inner dec s s_compiler g flat_eval
      )
    | _ => F) -/
def orac_rel {κ : Type} [Nonempty κ] (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (g : List ast.dec → List ast.dec) (src_eval : Option eval_state)
    (flat_eval : flatSem.install_config κ) : Prop :=
  match interp, src_eval with
  | _, none => True
  | some dec, some (EvalOracle s) =>
    ∃ s_compiler, s.custom_do_eval = source_eval_oracleProof.do_eval_oracle s_compiler g ∧
      orac_rel_inner dec s s_compiler g flat_eval
  | _, _ => False

/- HOL4: orac_rel interp g (SOME eval_state) flat_eval ==>
  ? dec orac_st.
  interp = SOME dec /\ eval_state = EvalOracle orac_st -/
theorem orac_rel_SOME_eval {κ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {eval_state : eval_state} {flat_eval : flatSem.install_config κ} :
    orac_rel interp g (some eval_state) flat_eval →
    ∃ dec orac_st, interp = some dec ∧ eval_state = EvalOracle orac_st := by
  cases interp <;> cases eval_state <;> simp [orac_rel]

/- HOL4: src_orac_next_cfg_inner interp orac_0 = case (interp, orac_0) of
    | (SOME dec, (env_id, state_v, decs)) =>
      (case dec state_v of
        | SOME (c, x) => SOME c
        | _ => NONE
      )
    | _ => NONE -/
def src_orac_next_cfg_inner {α β γ δ ε : Type} (interp : Option (α → Option (β × γ)))
    (orac_0 : δ × α × ε) : Option β :=
  match interp, orac_0 with
  | some dec, (_, state_v, _) =>
    match dec state_v with
    | some (c, _) => some c
    | none => none
  | none, _ => none

/- HOL4: src_orac_next_cfg interp eval_state = case eval_state of
    | SOME (EvalOracle s) => src_orac_next_cfg_inner interp (s.oracle 0)
    | _ => NONE -/
def src_orac_next_cfg {β γ : Type} (interp : Option (semanticPrimitives.v → Option (β × γ)))
    (eval_state : Option eval_state) : Option β :=
  match eval_state with
  | some (EvalOracle s) => src_orac_next_cfg_inner interp (s.oracle 0)
  | _ => none

/- HOL4: src_orac_env_invs interp genv eval_state = (case eval_state of
    | NONE => T
    | SOME (EvalOracle s) =>
    (?c. src_orac_next_cfg interp eval_state = SOME c /\
      env_store_inv c.envs /\
      c.envs.next = LENGTH s.envs /\
      (!g_id id. g_id < LENGTH s.envs /\ id < LENGTH (EL g_id s.envs) ==>
        ?comp_map_gen comp_map.
        lookup g_id c.envs.env_gens = SOME comp_map_gen /\
        lookup id comp_map_gen = SOME comp_map /\
        global_env_inv genv comp_map {} (EL id (EL g_id s.envs)) /\
        env_domain_eq comp_map (EL id (EL g_id s.envs))
    ))
    | _ => F
  ) -/
def src_orac_env_invs {κ : Type} (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (genv : global_env) (eval_state : Option eval_state) : Prop :=
  match eval_state with
  | none => True
  | some (EvalOracle s) =>
    ∃ c, src_orac_next_cfg interp eval_state = some c ∧ env_store_inv c.envs ∧
      c.envs.next = LENGTH s.envs ∧
      ∀ g_id i, g_id < LENGTH s.envs ∧ i < LENGTH (EL g_id s.envs) →
        ∃ comp_map_gen comp_map, sptree.lookup g_id c.envs.env_gens = some comp_map_gen ∧
          sptree.lookup i comp_map_gen = some comp_map ∧
          global_env_inv genv comp_map EMPTY (EL i (EL g_id s.envs)) ∧
          env_domain_eq comp_map (EL i (EL g_id s.envs))
  | _ => False

/- HOL4: src_orac_gen_inv eval_state = (case eval_state of
    | NONE => T
    | SOME (EvalOracle s) =>
    s.generation < LENGTH s.envs
  )

The saved definition has `ARB` for the three missing constructors of `eval_state`. -/
def src_orac_gen_inv (eval_state : Option eval_state) : Prop :=
  match eval_state with
  | none => True
  | some (EvalDecs _) => ARB
  | some (EvalOracle s) => s.generation < LENGTH s.envs
  | some (EvalRun _) => ARB
  | some (EvalPending _) => ARB

/- HOL4: src_orac_invs interp g genv eval_state <=>
  src_orac_step_invs interp g eval_state /\
  src_orac_env_invs interp genv eval_state /\
  src_orac_gen_inv eval_state -/
def src_orac_invs {κ : Type} [Nonempty κ] (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (g : List ast.dec → List ast.dec) (genv : global_env) (eval_state : Option eval_state) : Prop :=
  src_orac_step_invs interp g eval_state ∧ src_orac_env_invs interp genv eval_state ∧
  src_orac_gen_inv eval_state

/- HOL4: src_orac_invs interp g genv src_eval ∧
   genv.c ⊑ genv'.c ∧
   genv.tys ⊑ genv'.tys ∧
   subglobals genv.v genv'.v
   ⇒
   src_orac_invs interp g genv' src_eval -/
theorem src_orac_invs_weak {κ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {genv genv' : global_env} {src_eval : Option eval_state} :
    src_orac_invs interp g genv src_eval ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧
      subglobals genv.v genv'.v →
    src_orac_invs interp g genv' src_eval := by
  rintro ⟨⟨a,b,c⟩,hc,ht,hs⟩
  refine ⟨a,?_,c⟩
  rcases src_eval with _|s
  · trivial
  cases s <;> try contradiction
  obtain ⟨x,he,hi,hl,h⟩ := b
  refine ⟨x,he,hi,hl,?_⟩
  intro i j hij
  obtain ⟨u,m,h1,h2,h3,h4⟩ := h i j hij
  exact ⟨u,m,h1,h2,global_env_inv_weak _ _ _ _ _ ⟨h3,hc,ht,hs⟩,h4⟩

/- HOL4: env_gen_rel gen eval_state = (case eval_state of
    | NONE => T
    | SOME (EvalOracle s) =>
        gen.generation = s.generation ∧
        s.generation < LENGTH s.envs ∧
        gen.next = LENGTH (EL s.generation s.envs)
    | _ => F
  ) -/
def env_gen_rel (gen : environment_generation_store) (eval_state : Option eval_state) : Prop :=
  match eval_state with
  | none => True
  | some (EvalOracle s) =>
    gen.generation = s.generation ∧ s.generation < LENGTH s.envs ∧
    gen.next = LENGTH (EL s.generation s.envs)
  | _ => False

/- HOL4: env_gen_future_rel interp gen eval_state =
    (case src_orac_next_cfg interp eval_state of
      | SOME c => ? gen_final.
        lookup gen.generation c.envs.env_gens = SOME gen_final /\
        subspt gen.envs gen_final
      | NONE => T) -/
def env_gen_future_rel {κ : Type} (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (gen : environment_generation_store) (eval_state : Option eval_state) : Prop :=
  match src_orac_next_cfg interp eval_state with
  | some c => ∃ gen_final, sptree.lookup gen.generation c.envs.env_gens = some gen_final ∧
      sptree.subspt gen.envs gen_final
  | none => True

/- HOL4: idx_range_rel interp genv s_n_ts s_n_en s_eval idxs ⇔
    ?idx end_idx fin_idx other_blocks.
    idxs = (idx, end_idx, other_blocks) ∧
    (case src_orac_next_cfg interp s_eval of NONE => T
        | SOME c => fin_idx = c.next) ∧
    idx_prev end_idx fin_idx ∧
    ALL_DISJOINT [idx_block idx end_idx; idx_final_block fin_idx; other_blocks;
        genv_allocated_idxs genv] ∧
    (!cn t pos. t ≥ s_n_ts ⇒ TypeStamp cn t pos ∉ FRANGE genv.c) ∧
    (!cn. cn ≥ s_n_en ⇒ ExnStamp cn ∉ FRANGE genv.c) -/
def idx_range_rel {κ : Type} (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (genv : global_env) (s_n_ts s_n_en : Nat) (s_eval : Option eval_state)
    (idxs : next_indices × next_indices × set (Nat × idx_types)) : Prop :=
  ∃ idx end_idx fin_idx other_blocks,
    idxs = (idx, end_idx, other_blocks) ∧
    (match src_orac_next_cfg interp s_eval with
      | none => True
      | some c => fin_idx = c.next) ∧
    idx_prev end_idx fin_idx ∧
    ALL_DISJOINT [idx_block idx end_idx, idx_final_block fin_idx, other_blocks,
      genv_allocated_idxs genv] ∧
    (∀ cn t pos, t ≥ s_n_ts → ¬ TypeStamp cn t pos ∈ FRANGE genv.c) ∧
    (∀ cn, cn ≥ s_n_en → ¬ ExnStamp cn ∈ FRANGE genv.c)

/- HOL4: fin_idx_match len end_idx next_cfg = (case next_cfg of
    | NONE => end_idx.vidx <= len
    | SOME c => c.next.vidx = len) -/
def fin_idx_match (len : Nat) (end_idx : next_indices) (next_cfg : Option config) : Prop :=
  match next_cfg with
  | none => end_idx.vidx ≤ len
  | some c => c.next.vidx = len

/- HOL4: eval_ref_inv first_global first_ref <=>
  first_global = [SOME (Loc T 0)] /\
  ?v. first_ref = [Refv v] -/
def eval_ref_inv {α : Type} (first_global : List (Option flatSem.v)) (first_ref : List (store_v α)) : Prop :=
  first_global = [some (.Loc True 0)] ∧ ∃ v, first_ref = [.Refv v]

/- HOL4: invariant interp g gen genv idxs s s_i1 ⇔
    genv_c_ok genv.c ∧
    genv_c_tys_ok genv.c genv.tys ∧
    s_rel genv s s_i1 ∧
    idx_range_rel interp genv s.next_type_stamp
         s.next_exn_stamp s.eval_state idxs ∧
    src_orac_invs interp g genv s.eval_state ∧
    orac_rel interp g s.eval_state s_i1.eval_config ∧
    genv.v = s_i1.globals ∧
    eval_ref_inv (TAKE 1 s_i1.globals) (TAKE 1 s_i1.refs) ∧
    env_gen_inv gen ∧
    fin_idx_match (LENGTH s_i1.globals) (FST (SND idxs))
        (src_orac_next_cfg interp s.eval_state) -/
def invariant {κ φ : Type} [Nonempty κ] (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (g : List ast.dec → List ast.dec) (gen : environment_generation_store) (genv : global_env)
    (idxs : next_indices × next_indices × set (Nat × idx_types)) (s : evalSem.state φ)
    (s_i1 : flatSem.state κ φ) : Prop :=
  genv_c_ok genv.c ∧ genv_c_tys_ok genv.c genv.tys ∧ s_rel genv s s_i1 ∧
  idx_range_rel interp genv s.next_type_stamp s.next_exn_stamp s.eval_state idxs ∧
  src_orac_invs interp g genv s.eval_state ∧ orac_rel interp g s.eval_state s_i1.eval_config ∧
  genv.v = s_i1.globals ∧ eval_ref_inv (TAKE 1 s_i1.globals) (TAKE 1 s_i1.refs) ∧ env_gen_inv gen ∧
  fin_idx_match (LENGTH s_i1.globals) idxs.2.1 (src_orac_next_cfg interp s.eval_state)

/- HOL4: orac_config_envs_subspt interp es1 es2 ⇔
    OPTREL (\c c'.  subspt c.envs.env_gens c'.envs.env_gens)
    (src_orac_next_cfg interp es1)
    (src_orac_next_cfg interp es2) -/
def orac_config_envs_subspt {κ : Type} (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (es1 es2 : Option eval_state) : Prop :=
  OPTREL (fun c c' : config => sptree.subspt c.envs.env_gens c'.envs.env_gens)
    (src_orac_next_cfg interp es1) (src_orac_next_cfg interp es2)

/- HOL4: orac_config_envs_subspt interp es1 es2 ∧
  orac_config_envs_subspt interp es2 es3 ⇒
  orac_config_envs_subspt interp es1 es3 -/
theorem orac_config_envs_subspt_trans {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {es1 es2 es3 : Option eval_state} :
    orac_config_envs_subspt interp es1 es2 ∧ orac_config_envs_subspt interp es2 es3 →
    orac_config_envs_subspt interp es1 es3 := by
  unfold orac_config_envs_subspt
  cases src_orac_next_cfg interp es1 <;> cases src_orac_next_cfg interp es2 <;>
    cases src_orac_next_cfg interp es3 <;> simp [OPTREL]
  exact fun h k => sub_trans h k

/- HOL4: orac_config_envs_subspt interp es1 es1 -/
theorem orac_config_envs_subspt_refl {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {es1 : Option eval_state} :
    orac_config_envs_subspt interp es1 es1 := by
  unfold orac_config_envs_subspt
  cases src_orac_next_cfg interp es1 <;> simp [OPTREL,sub_iff]

/- HOL4: eval_state_call_rel es1 es2 ⇔
    (case es1 of
      | SOME (EvalOracle s1) => ?s2. es2 = SOME (EvalOracle s2) /\
        s2.generation = s1.generation /\
        LENGTH s1.envs <= LENGTH s2.envs /\
        (!i. i < s1.generation ==> EL i s2.envs = EL i s1.envs)
      | _ => T) -/
def eval_state_call_rel (es1 es2 : Option eval_state) : Prop :=
  match es1 with
  | some (EvalOracle s1) =>
    ∃ s2, es2 = some (EvalOracle s2) ∧ s2.generation = s1.generation ∧
      LENGTH s1.envs ≤ LENGTH s2.envs ∧ ∀ i, i < s1.generation → EL i s2.envs = EL i s1.envs
  | _ => True

/- HOL4: eval_state_call_rel es1 es2 /\ eval_state_call_rel es2 es3 ==>
  eval_state_call_rel es1 es3 -/
theorem eval_state_call_rel_trans {es1 es2 es3 : Option eval_state} :
    eval_state_call_rel es1 es2 ∧ eval_state_call_rel es2 es3 → eval_state_call_rel es1 es3 := by
  rcases es1 with _|s
  · exact fun _ => trivial
  cases s <;> try exact fun _ => trivial
  rintro ⟨⟨a,rfl,ha,la,ea⟩,h⟩
  obtain ⟨b,rfl,hb,lb,eb⟩ := h
  exact ⟨b,rfl,hb.trans ha,Nat.le_trans la lb, fun i hi => (eb i (by rwa [ha])).trans (ea i hi)⟩

/- HOL4: eval_state_call_rel es1 es1 -/
theorem eval_state_call_rel_refl {es1 : Option eval_state} : eval_state_call_rel es1 es1 := by
  rcases es1 with _|s
  · trivial
  · cases s <;> simp [eval_state_call_rel]

/- HOL4: orac_forward_rel interp es1 es2 <=>
  orac_config_envs_subspt interp es1 es2 /\
  eval_state_call_rel es1 es2 -/
def orac_forward_rel {κ : Type} (interp : Option (semanticPrimitives.v → Option (config × κ)))
    (es1 es2 : Option eval_state) : Prop :=
  orac_config_envs_subspt interp es1 es2 ∧ eval_state_call_rel es1 es2

/- HOL4: orac_forward_rel interp es1 es2 /\ orac_forward_rel interp es2 es3 ==>
  orac_forward_rel interp es1 es3 -/
theorem orac_forward_rel_trans {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {es1 es2 es3 : Option eval_state} :
    orac_forward_rel interp es1 es2 ∧ orac_forward_rel interp es2 es3 →
    orac_forward_rel interp es1 es3 := by
  rintro ⟨⟨a,b⟩,c,d⟩
  exact ⟨orac_config_envs_subspt_trans ⟨a,c⟩,eval_state_call_rel_trans ⟨b,d⟩⟩

/- HOL4: orac_forward_rel interp es1 es1 -/
theorem orac_forward_rel_refl {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {es1 : Option eval_state} :
    orac_forward_rel interp es1 es1 := by
  exact ⟨orac_config_envs_subspt_refl,eval_state_call_rel_refl⟩

/- HOL4: env_all_rel genv comp_map env flat_env ⇒
  global_env_inv genv comp_map UNIV env -/
theorem env_all_rel_global_env_inv {genv : global_env} {comp_map : environment}
    {env : sem_env semanticPrimitives.v} {flat_env : flatSem.environment flatSem.v} :
    env_all_rel genv comp_map env flat_env → global_env_inv genv comp_map UNIV env := by
  rintro ⟨⟨hv,hc⟩⟩
  rw [v_rel_global_eqn]
  constructor
  · rintro i a ⟨hi,ha⟩
    obtain ⟨b,hb,hr⟩ := hv.1.1 _ _ ha
    cases b with
    | Glob t n k =>
      obtain ⟨hn,hk,c,he,r⟩ := hr
      exact ⟨n,c,t,k,hb,hn,he,r,hk⟩
    | Local t n => exact ((hi n).elim (fun h => h hr.1) (fun h => h trivial)).elim
  · intro i a b h
    obtain ⟨⟨c,t⟩,he,r⟩ := hc.1.1 _ _ h
    exact ⟨c,t,he,r⟩

/- HOL4: can_pmatch_all env.c st.refs (MAP FST pes) v /\
  invariant interp g gen genv idxs st s_i1 /\
  env_all_rel genv comp_map env env_i1 /\
  v_rel genv v v' ==>
  pmatch_rows
    (compile_pes t comp_map pes)
    s_i1 v' ≠ Match_type_error -/
theorem can_pmatch_all_IMP_pmatch_rows {κ φ : Type} [Nonempty κ] {env : sem_env semanticPrimitives.v}
    {st : evalSem.state φ} {pes : List (ast.pat × ast.exp)} {v : semanticPrimitives.v}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {s_i1 : flatSem.state κ φ}
    {comp_map : environment} {env_i1 : flatSem.environment flatSem.v} {v' : flatSem.v}
    {t : List mlstring} :
    semanticPrimitives.can_pmatch_all env.c st.refs (MAP Prod.fst pes) v ∧
      invariant interp g gen genv idxs st s_i1 ∧ env_all_rel genv comp_map env env_i1 ∧
      v_rel genv v v' →
    flatSem.pmatch_rows (compile_pes t comp_map pes) s_i1 v' ≠ .Match_type_error := by
  rintro ⟨hp,h,ha,hr⟩
  induction pes with
  | nil => simp [compile_pes,flatSem.pmatch_rows]
  | cons a pes ih =>
    obtain ⟨p,e⟩ := a
    simp only [MAP,List.map_cons,semanticPrimitives.can_pmatch_all] at hp
    split at hp <;> try contradiction
    specialize ih hp
    obtain ⟨r,he,hrel⟩ := (pmatch (comp_map := comp_map)).1 env.c st.refs p v [] _ [] [] [] s_i1 v' st
      ⟨rfl,h.2.2.1,env_all_rel_global_env_inv ha,h.1,h.2.1,rfl,rfl,rfl,h.2.2.2.2.2.2.1.symm,rfl,hr,.empty⟩
    rw [compile_pes,flatSem.pmatch_rows,he]
    have hn := match_result_rel_imp hrel
    cases r <;> cases ht : flatSem.pmatch_rows (compile_pes t comp_map pes) s_i1 v' <;> simp_all <;> grind

/- HOL4: invariant interp g gen genv idxs s s_i1 ==> s_i1.globals = genv.v -/
theorem invariant_globals {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {s : evalSem.state φ}
    {s_i1 : flatSem.state κ φ} :
    invariant interp g gen genv idxs s s_i1 → s_i1.globals = genv.v := by
  exact fun h => h.2.2.2.2.2.2.1.symm

/- HOL4: invariant interp g gen genv idxs s s_i1 ==> genv_c_ok genv.c -/
theorem invariant_genv_c_ok {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {s : evalSem.state φ}
    {s_i1 : flatSem.state κ φ} :
    invariant interp g gen genv idxs s s_i1 → genv_c_ok genv.c := by
  exact fun h => h.1

/- HOL4: invariant interp g gen genv env st1 st2 ⇒
   invariant interp g gen genv env (st1 with clock := k) (st2 with clock := k) -/
theorem invariant_change_clock {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {env : next_indices × next_indices × set (Nat × idx_types)} {st1 : evalSem.state φ}
    {st2 : flatSem.state κ φ} {k : Nat} :
    invariant interp g gen genv env st1 st2 →
    invariant interp g gen genv env { st1 with clock := k } { st2 with clock := k } := by
  rintro ⟨a,b,⟨c,d,_,e,f⟩,h⟩
  exact ⟨a,b,.intro c d rfl e f,h⟩

/- HOL4: invariant interp g gen genv env st1 st2 ⇒
   st1.clock = st2.clock ∧
   invariant interp g gen genv env (dec_clock st1) (dec_clock st2) -/
theorem invariant_dec_clock {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {env : next_indices × next_indices × set (Nat × idx_types)} {st1 : evalSem.state φ}
    {st2 : flatSem.state κ φ} :
    invariant interp g gen genv env st1 st2 →
    st1.clock = st2.clock ∧
      invariant interp g gen genv env (evalSem.dec_clock st1) (flatSem.dec_clock st2) := by
  intro h
  have he : st1.clock = st2.clock := by cases h.2.2.1; assumption
  refine ⟨he,?_⟩
  unfold flatSem.dec_clock evalSem.dec_clock
  rw [← he]
  exact invariant_change_clock h

/- HOL4: s_rel genv s s' ∧ genv_c_ok genv.c ==>
  evaluate env s' [Bool t b] = (s', Rval [Boolv b]) -/
theorem evaluate_Bool {κ φ : Type} {genv : global_env} {s : evalSem.state φ} {s' : flatSem.state κ φ}
    {env : flatSem.environment flatSem.v} {t : backend_common.tra} {b : Prop} :
    s_rel genv s s' ∧ genv_c_ok genv.c →
    flatSem.evaluate env s' [flatLang.Bool t b] = (s', .Rval [flatSem.Boolv b]) := by
  intro _
  simp [flatLang.Bool,flatSem.evaluate,flatSem.Boolv,bool_to_tag,REVERSE]

/- HOL4: (Boolv b = Boolv b') = (b = b')

`Boolv` is the one of `flatSem`, the last ancestor of the script that has the name. -/
theorem Boolv_11 {b b' : Prop} : (flatSem.Boolv b = flatSem.Boolv b') = (b = b') := by
  by_cases h : b <;> by_cases k : b' <;> simp [flatSem.Boolv,h,k,true_tag,false_tag]

/- HOL4: option_CASE opt nc scc <=> (opt = NONE /\ nc) \/ (?x. opt = SOME x /\ scc x) -/
theorem opt_case_bool_eq {α : Type} {opt : Option α} {nc : Prop} {scc : α → Prop} :
    (match opt with
      | none => nc
      | some x => scc x) ↔ (opt = none ∧ nc) ∨ (∃ x, opt = some x ∧ scc x) := by
  cases opt <;> simp

/- HOL4: nsBind nm (Local t nm) (bind_locals ts locals v_map) =
  bind_locals (t :: ts) (nm :: locals) v_map -/
theorem bind_locals_fold_nsBind {μ : Type} {nm : mlstring} {t : backend_common.tra}
    {ts : List backend_common.tra} {locals : List mlstring} {v_map : «namespace» μ mlstring var_name} :
    nsBind nm (Local t nm) (bind_locals ts locals v_map) =
      bind_locals (t :: ts) (nm :: locals) v_map := by
  rfl

/- HOL4: !t n next env envs ds n' next' env' envs' ds_i1.
    compile_decs t n next env envs ds = (n', next', env', envs', ds_i1)
    ⇒
    idx_prev next next' -/
theorem compile_decs_idx_prev :
    ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
      (envs : environment_generation_store) (ds : List ast.dec) (n' : Nat) (next' : next_indices)
      (env' : environment) (envs' : environment_generation_store) (ds_i1 : List flatLang.exp),
      compile_decs t n next env envs ds = (n', next', env', envs', ds_i1) → idx_prev next next' := by
  intro t n i e s ds _ _ _ _ _ h
  have a := dec_progress t n i e s ds
  rw [h] at a
  exact a.1

/- HOL4: inc_compile_prog env_id c0 decs = (c1, fdecs) ==>
  idx_prev c0.next c1.next -/
theorem inc_compile_prog_idx_prev {env_id : Nat × Nat} {c0 c1 : config} {decs : List ast.dec}
    {fdecs : List flatLang.exp} :
    inc_compile_prog env_id c0 decs = (c1, fdecs) → idx_prev c0.next c1.next := by
  unfold inc_compile_prog
  dsimp only
  intro he; cases he
  exact (dec_progress [] 1 c0.next (lookup_env_id env_id c0.envs)
    { next := 0, generation := c0.envs.next, envs := .LN } decs).1

/- HOL4: !t n next env envs ds n' next' env' envs' ds_i1.
    compile_decs t n next env envs ds = (n', next', env', envs', ds_i1)
    ⇒
    envs'.generation = envs.generation -/
theorem compile_decs_generation :
    ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
      (envs : environment_generation_store) (ds : List ast.dec) (n' : Nat) (next' : next_indices)
      (env' : environment) (envs' : environment_generation_store) (ds_i1 : List flatLang.exp),
      compile_decs t n next env envs ds = (n', next', env', envs', ds_i1) →
      envs'.generation = envs.generation := by
  intro t n i e s ds _ _ _ _ _ h
  have a := dec_progress t n i e s ds
  rw [h] at a
  exact a.2.1

/- HOL4: !t n next env envs ds n' next' env' envs' ds_i1.
    compile_decs t n next env envs ds = (n', next', env', envs', ds_i1) ∧
    env_gen_inv envs
    ⇒
    env_gen_inv envs' ∧
    subspt envs.envs envs'.envs -/
theorem compile_decs_env_gen_inv :
    ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
      (envs : environment_generation_store) (ds : List ast.dec) (n' : Nat) (next' : next_indices)
      (env' : environment) (envs' : environment_generation_store) (ds_i1 : List flatLang.exp),
      compile_decs t n next env envs ds = (n', next', env', envs', ds_i1) ∧ env_gen_inv envs →
      env_gen_inv envs' ∧ sptree.subspt envs.envs envs'.envs := by
  rintro t n i e s ds _ _ _ _ _ ⟨h,hg⟩
  have a := dec_progress t n i e s ds
  rw [h] at a
  exact a.2.2 hg

/- HOL4: (∀v l genv. v_rel genv (Litv l) v ⇔ v = Litv l) ∧
  (∀vs v genv cn.
     v_rel genv (Conv cn vs) v ⇔
     (∃cn' cn'' vs''.
        cn = SOME cn' ∧ v = Conv (SOME cn'') vs'' ∧ LIST_REL (v_rel genv) vs vs'' ∧
        FLOOKUP genv.c (cn'',LENGTH vs) = SOME cn') ∨
     ∃vs''. cn = NONE ∧ v = Conv NONE vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
  (∀v l genv b. v_rel genv (Loc b l) v ⇔ v = Loc b (l + 1)) ∧
  (∀vs v genv. v_rel genv (Vectorv vs) v ⇔ ∃vs''. v = Vectorv vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
  (∀genv env'. env_rel genv nsEmpty env' ⇔ env' = []) ∧
  (∀x v genv env' env.
     env_rel genv (nsBind x v env) env' ⇔
     ∃env'³' v''. env' = (x,v'')::env'³' ∧ env_rel genv env env'³' ∧ v_rel genv v v'') ∧
  ∀v id genv e. v_rel genv (Env e id) v ⇔ F

The script computes this theorem: the conjuncts of `v_rel_eqns` that do not mention `global_env_inv`. No conjunct
mentions it, so the statement is that of `v_rel_eqns`. -/
theorem v_rel_eqns_non_global :
    (∀ (v : flatSem.v) (l : ast.lit) (genv : global_env), v_rel genv (.Litv l) v ↔ v = .Litv l) ∧
    (∀ (vs : List semanticPrimitives.v) (v : flatSem.v) (genv : global_env) (cn : Option stamp),
      v_rel genv (.Conv cn vs) v ↔
        (∃ cn' cn'' vs'', cn = some cn' ∧ v = .Conv (some cn'') vs'' ∧ LIST_REL (v_rel genv) vs vs'' ∧
          FLOOKUP genv.c (cn'', LENGTH vs) = some cn') ∨
        ∃ vs'', cn = none ∧ v = .Conv none vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
    (∀ (v : flatSem.v) (l : Nat) (genv : global_env) (b : Prop),
      v_rel genv (.Loc b l) v ↔ v = .Loc b (l + 1)) ∧
    (∀ (vs : List semanticPrimitives.v) (v : flatSem.v) (genv : global_env),
      v_rel genv (.Vectorv vs) v ↔ ∃ vs'', v = .Vectorv vs'' ∧ LIST_REL (v_rel genv) vs vs'') ∧
    (∀ (genv : global_env) (env' : List (varN × flatSem.v)), env_rel genv nsEmpty env' ↔ env' = []) ∧
    (∀ (x : varN) (v : semanticPrimitives.v) (genv : global_env) (env' : List (varN × flatSem.v))
        (env : «namespace» modN varN semanticPrimitives.v),
      env_rel genv (nsBind x v env) env' ↔
        ∃ env''' v'', env' = (x, v'') :: env''' ∧ env_rel genv env env''' ∧ v_rel genv v v'') ∧
    (∀ (v : flatSem.v) (id : Nat × Nat) (genv : global_env) (e : sem_env semanticPrimitives.v),
      v_rel genv (.Env e id) v ↔ False) := by
  exact v_rel_eqns

/- HOL4: !xs ys. ALL_DISJOINT xs ∧ LIST_REL (\x y. y ⊆ x) xs ys ⇒
  ALL_DISJOINT ys -/
theorem ALL_DISJOINT_SUBSETS {α : Type} :
    ∀ xs ys : List (set α),
      ALL_DISJOINT xs ∧ LIST_REL (fun x y => SUBSET y x) xs ys → ALL_DISJOINT ys := by
  rintro xs ys ⟨hd,hr⟩ i j ⟨hi,hj,hne⟩
  obtain ⟨hl,h⟩ := rel_el.mp hr
  rw [← hl] at hi hj
  funext x
  apply propext
  refine iff_of_false ?_ id
  rintro ⟨a,b⟩
  have e := congrFun (hd i j ⟨hi,hj,hne⟩) x
  exact Eq.mp e ⟨h _ hi _ a,h _ hj _ b⟩

/- HOL4: ! i j mv_set xs ys. ALL_DISJOINT xs ∧
  ys = LUPDATE (EL i xs DIFF mv_set) i (LUPDATE (EL j xs UNION mv_set) j xs) ∧
  mv_set ⊆ EL i xs ∧
  i < LENGTH xs ∧
  j < LENGTH xs
  ⇒
  ALL_DISJOINT ys -/
theorem ALL_DISJOINT_MOVE {α : Type} :
    ∀ (i j : Nat) (mv_set : set α) (xs ys : List (set α)),
      ALL_DISJOINT xs ∧
        ys = LUPDATE (DIFF (EL i xs) mv_set) i (LUPDATE (UNION (EL j xs) mv_set) j xs) ∧
        SUBSET mv_set (EL i xs) ∧ i < LENGTH xs ∧ j < LENGTH xs →
      ALL_DISJOINT ys := by
  rintro i j s xs _ ⟨h,rfl,hs,hi,hj⟩ a b ⟨ha,hb,hne⟩
  simp only [LENGTH,Aux.LUPDATE_eq,List.length_set] at ha hb ⊢
  have dis (m n : Nat) (hm : m < xs.length) (hn : n < xs.length) (hne : m ≠ n)
      (x : α) (u : EL m xs x) (v : EL n xs x) : False :=
    Eq.mp (congrFun (h _ _ ⟨hm,hn,hne⟩) x) ⟨u,v⟩
  funext x
  apply propext
  refine iff_of_false ?_ id
  simp only [INTER]
  rw [Aux.EL_eq a _ (by simpa using ha),Aux.EL_eq b _ (by simpa using hb)]
  simp only [List.getElem_set]
  simp only [← Aux.EL_eq]
  have ab := dis a b ha hb hne x
  have ai := fun hne => dis a i ha hi hne x
  have ib := fun hne => dis i b hi hb hne x
  specialize hs x
  grind [DIFF, UNION]

/- HOL4: idx_range_rel i genv nts nes eval_config (l_idx, r_idx, etc) ∧
  idx_prev l_idx l_idx' ∧ idx_prev l_idx' r_idx
  ⇒
  idx_range_rel i genv nts nes eval_config (l_idx', r_idx, etc) -/
theorem idx_range_shrink {κ : Type} {i : Option (semanticPrimitives.v → Option (config × κ))}
    {genv : global_env} {nts nes : Nat} {eval_config : Option eval_state}
    {l_idx l_idx' r_idx : next_indices} {etc : set (Nat × idx_types)} :
    idx_range_rel i genv nts nes eval_config (l_idx, r_idx, etc) ∧ idx_prev l_idx l_idx' ∧
      idx_prev l_idx' r_idx →
    idx_range_rel i genv nts nes eval_config (l_idx', r_idx, etc) := by
  rintro ⟨⟨a,b,c,d,he,hc,hp,hd,ht⟩,h,_⟩
  cases he
  refine ⟨_,_,c,_,rfl,hc,hp,ALL_DISJOINT_SUBSETS _ _ ⟨hd,?_⟩,ht⟩
  simp only [LIST_REL,SUBSET]
  refine ⟨?_,fun _ x => x,fun _ x => x,fun _ x => x,trivial⟩
  intro p
  unfold idx_block UNION
  unfold idx_prev at h
  grind

/- HOL4: invariant interp g gen genv (l_idx, r_idx, etc) st st' ∧
  idx_prev l_idx l_idx' ∧ idx_prev l_idx' r_idx
  ⇒
  invariant interp g gen genv (l_idx', r_idx, etc) st st' -/
theorem invariant_idx_range_shrink {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env} {l_idx l_idx' r_idx : next_indices}
    {etc : set (Nat × idx_types)} {st : evalSem.state φ} {st' : flatSem.state κ φ} :
    invariant interp g gen genv (l_idx, r_idx, etc) st st' ∧ idx_prev l_idx l_idx' ∧
      idx_prev l_idx' r_idx →
    invariant interp g gen genv (l_idx', r_idx, etc) st st' := by
  rintro ⟨⟨a,b,c,d,e⟩,h⟩
  exact ⟨a,b,c,idx_range_shrink ⟨d,h⟩,e⟩

/- HOL4: invariant interp g gen genv (l_idx, r_idx, etc) st st' ∧
  idx_prev l_idx l_idx' ∧ idx_prev l_idx' r_idx ∧
  (env_gen_inv gen ⇒ env_gen_inv gen')
  ⇒
  invariant interp g gen' genv (l_idx', r_idx, etc) st st' -/
theorem invariant_idx_range_shrink_gen {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen gen' : environment_generation_store} {genv : global_env} {l_idx l_idx' r_idx : next_indices}
    {etc : set (Nat × idx_types)} {st : evalSem.state φ} {st' : flatSem.state κ φ} :
    invariant interp g gen genv (l_idx, r_idx, etc) st st' ∧ idx_prev l_idx l_idx' ∧
      idx_prev l_idx' r_idx ∧ (env_gen_inv gen → env_gen_inv gen') →
    invariant interp g gen' genv (l_idx', r_idx, etc) st st' := by
  rintro ⟨h,i,j,k⟩
  obtain ⟨a,b,c,d,e,f,g,h,u,v⟩ := invariant_idx_range_shrink ⟨h,i,j⟩
  exact ⟨a,b,c,d,e,f,g,h,k u,v⟩

/- HOL4: invariant interp g gen genv idxs st st' ∧
  env_all_rel genv comp_map2 env env' ∧
  comp_map2.c = comp_map.c ∧
  v_rel genv v v' ⇒
  match_result_rel genv [] (pmatch env.c st.refs p v [])
    (pmatch st' (compile_pat comp_map p) v' []) -/
theorem pmatch_invariant {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {st : evalSem.state φ}
    {st' : flatSem.state κ φ} {comp_map comp_map2 : environment} {env : sem_env semanticPrimitives.v}
    {env' : flatSem.environment flatSem.v} {v : semanticPrimitives.v} {v' : flatSem.v} {p : ast.pat} :
    invariant interp g gen genv idxs st st' ∧ env_all_rel genv comp_map2 env env' ∧
      comp_map2.c = comp_map.c ∧ v_rel genv v v' →
    match_result_rel genv [] (semanticPrimitives.pmatch env.c st.refs p v [])
      (flatSem.pmatch st' (compile_pat comp_map p) v' []) := by
  rintro ⟨h,ha,he,hr⟩
  obtain ⟨r,e,ht⟩ := (pmatch (comp_map := comp_map)).1 env.c st.refs p v [] _ [] [] [] st' v' st
    ⟨rfl,h.2.2.1,env_all_rel_global_env_inv ha,h.1,h.2.1,rfl,he,rfl,invariant_globals h,rfl,hr,.empty⟩
  exact e.symm ▸ ht

/- HOL4: !n t idx vars g g' s env vals len.
    s.globals = g ++ REPLICATE len NONE ++ g' ∧
    LENGTH g = idx ∧
    LENGTH vals = LENGTH vars ∧
    len = LENGTH vars ∧
    (!n. n < LENGTH vals ⇒ ALOOKUP env.v (EL n vars) = SOME (EL n vals))
    ⇒
    flatSem$evaluate env s [make_varls n t idx vars] =
    (s with globals := g ++ MAP SOME vals ++ g', Rval [flatSem$Conv NONE []]) -/
set_option maxHeartbeats 1200000 in
theorem evaluate_make_varls {κ φ : Type} :
    ∀ (n : Nat) (t : backend_common.tra) (idx : Nat) (vars : List varN) (g g' : List (Option flatSem.v))
      (s : flatSem.state κ φ) (env : flatSem.environment flatSem.v) (vals : List flatSem.v) (len : Nat),
      s.globals = g ++ REPLICATE len none ++ g' ∧ LENGTH g = idx ∧ LENGTH vals = LENGTH vars ∧
        len = LENGTH vars ∧
        (∀ n, n < LENGTH vals → ALOOKUP env.v (EL n vars) = some (EL n vals)) →
      flatSem.evaluate env s [make_varls n t idx vars] =
        ({ s with globals := g ++ MAP some vals ++ g' }, .Rval [.Conv none []]) := by
  intro n t idx vars g g' s env vals len
  have init (u : flatSem.state κ φ) (pre tail : List (Option flatSem.v)) (x : varN) (v : flatSem.v)
      (hg : u.globals = pre ++ none :: tail) (hx : ALOOKUP env.v x = some v) :
      flatSem.evaluate env u [.App .None (.GlobalVarInit (LENGTH pre)) [.Var_local .None x]] =
        ({ u with globals := pre ++ some v :: tail }, .Rval [.Conv none []]) := by
    have h1 : EL (LENGTH pre) (pre ++ none :: tail) = none := by
      simpa [EL,HD] using after pre (none :: tail) 0
    have h2 : LUPDATE (some v) (LENGTH pre) (pre ++ none :: tail) = pre ++ some v :: tail := by
      clear hg h1
      induction pre with
      | nil => rfl
      | cons a pre ih => simp [LENGTH,LUPDATE] at ih ⊢; exact ih

    have app : flatSem.do_app u (.GlobalVarInit (LENGTH pre)) [v] =
        some ({u with globals := pre ++ some v :: tail},.Rval flatSem.Unitv) := by
      change (if LENGTH pre < LENGTH u.globals ∧ IS_NONE (EL (LENGTH pre) u.globals) then
        some ({u with globals := LUPDATE (some v) (LENGTH pre) u.globals},semanticPrimitives.Rval flatSem.Unitv)
        else none) = _
      simp [hg,h1,h2,IS_NONE]
    rw [flatSem.evaluate,(flatSem.fix_clock_evaluate _ _ _ (.Con .None none []) []).1]
    rw [show REVERSE [flatLang.exp.Var_local .None x] = [flatLang.exp.Var_local .None x] from rfl,
      flatSem.evaluate,hx]
    simp [REVERSE,app]
    rfl
  rintro ⟨hg,rfl,hl,rfl,h⟩
  induction vars generalizing n t g vals s with
  | nil =>
    cases vals <;> simp [LENGTH] at hl
    simp [make_varls,flatSem.evaluate,REVERSE,MAP,LENGTH,REPLICATE] at hg ⊢
    rw [← hg]
  | cons x xs ih =>
    cases vals with
    | nil => simp [LENGTH] at hl
    | cons v vs =>
      have hx : ALOOKUP env.v x = some v := h 0 (by simp [LENGTH])
      have he := init s g (REPLICATE (LENGTH xs) none ++ g') x v
        (by simpa [LENGTH,REPLICATE] using hg) hx
      cases xs with
      | nil =>
        cases vs <;> simp [LENGTH] at hl
        simpa [make_varls,MAP,LENGTH,REPLICATE] using he
      | cons y ys =>
        rw [make_varls,flatSem.evaluate,(flatSem.fix_clock_evaluate _ _ _ (.Con .None none []) []).1,he]
        have res := ih (n+1) .None (g ++ [some v])
          {s with globals := g ++ some v :: (REPLICATE (LENGTH (y::ys)) none ++ g')} vs
          (by simpa [LENGTH] using hl)
          (fun i hi => h (i+1) (by simpa [LENGTH] using hi)) (by simp)
        simpa [MAP,LENGTH] using res

/- HOL4: EL i (xs ++ ys) = if i < LENGTH xs then EL i xs else EL (i - LENGTH xs) ys -/
theorem EL_APPEND_IF {α : Type} [Nonempty α] {i : Nat} {xs ys : List α} :
    EL i (xs ++ ys) = if i < LENGTH xs then EL i xs else EL (i - LENGTH xs) ys := by
  split
  · exact below (by assumption) ys
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    simp [after]

/- HOL4: !x i. ALL_DISJOINT xs ∧
  i < LENGTH xs ∧
  x ∈ EL i xs ⇒
  EVERY I (MAPi (\j y. j = i ∨ x ∉ y) xs) -/
theorem ALL_DISJOINT_elem {α : Type} {xs : List (set α)} :
    ∀ (x : α) (i : Nat),
      ALL_DISJOINT xs ∧ i < LENGTH xs ∧ x ∈ EL i xs →
      EVERY HOL.I (MAPi (fun j y => j = i ∨ ¬ x ∈ y) xs) := by
  rintro x i ⟨h,hi,hx⟩
  rw [Aux.EVERY_iff,Aux.MAPi_eq]
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_mapIdx.mp hb
  by_cases e : j = i
  · exact Or.inl e
  · apply Or.inr
    rw [← Aux.EL_eq j xs hj]
    intro he
    exact Eq.mp (congrFun (h j i ⟨hj,hi,e⟩) x) ⟨he,hx⟩

/- HOL4: subglobals (REPLICATE n NONE) g <=> n <= LENGTH g -/
theorem subglobals_NONE {α : Type} {n : Nat} {g : List (Option α)} :
    subglobals (REPLICATE n none) g ↔ n ≤ LENGTH g := by
  simp only [subglobals,Aux.REPLICATE_eq,LENGTH,List.length_replicate]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rintro i ⟨hi,he⟩
  rw [Aux.EL_eq i _ (by simpa using hi),List.getElem_replicate] at he
  contradiction

/- HOL4: EL i (pre ++ MAP SOME xs ++ post) <> NONE <=>
  (EL i (pre ++ REPLICATE (LENGTH xs) NONE ++ post) <> NONE ∨
    (LENGTH pre <= i ∧ i < LENGTH pre + LENGTH xs)) -/
theorem EL_add_SOME_SOME {α : Type} {i : Nat} {pre post : List (Option α)} {xs : List α} :
    EL i (pre ++ MAP some xs ++ post) ≠ none ↔
      (EL i (pre ++ REPLICATE (LENGTH xs) none ++ post) ≠ none ∨
        (LENGTH pre ≤ i ∧ i < LENGTH pre + LENGTH xs)) := by
  simp only [List.append_assoc,EL_APPEND_IF,Aux.REPLICATE_eq,MAP,LENGTH,
    List.length_map,List.length_replicate]
  by_cases hi : i < pre.length
  · simp [hi,Nat.not_le.mpr hi]
  simp only [if_neg hi]
  by_cases hj : i - pre.length < xs.length
  · rw [if_pos hj,if_pos hj, Aux.EL_eq _ _ (by simpa using hj),List.getElem_map]
    simp; exact .inr (by omega)
  · have hn : ¬ i < pre.length + xs.length := by omega
    simp [hj,hn]

/- HOL4: !funs l n m.
    ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧
    n < LENGTH funs
    ⇒
    ∃tt.
    ALOOKUP (alloc_defs m l (MAP FST (REVERSE funs))) (EL n (MAP FST funs)) =
      SOME (Glob tt (l + LENGTH funs − (n + 1)) NoInfo) -/
theorem ALOOKUP_alloc_defs_EL {α β γ : Type} [Nonempty α] :
    ∀ (funs : List (α × β × γ)) (l n m : Nat),
      ALL_DISTINCT (MAP (fun (x, _, _) => x) funs) ∧ n < LENGTH funs →
      ∃ tt, ALOOKUP (alloc_defs m l (MAP Prod.fst (REVERSE funs))) (EL n (MAP Prod.fst funs)) =
        some (Glob tt (l + LENGTH funs - (n + 1)) NoInfo) := by
  intro fs l n m
  simp only [Aux.ALL_DISTINCT_iff,MAP,REVERSE,LENGTH, List.map_reverse]
  rintro ⟨hd,hn⟩
  have aux (xs : List α) (j l m : Nat) (h : xs.Nodup) (hj : j < xs.length) :
      ALOOKUP (alloc_defs m l xs) xs[j] = some (Glob om_tra (l+j) NoInfo) := by
    induction xs generalizing j l m with
    | nil => contradiction
    | cons a xs ih =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
      cases j with
      | zero => simp [alloc_defs,ALOOKUP]
      | succ j =>
        have h' := Nat.lt_of_succ_lt_succ hj
        have ne : a ≠ xs[j] := fun e => ha (e.symm ▸ List.getElem_mem h')
        simp [alloc_defs,ALOOKUP,ne,ih j (l+1) (m+1) ht h',Nat.add_comm,Nat.add_left_comm]
  have hv := aux (fs.map Prod.fst).reverse (fs.length-(n+1)) l m (List.pairwise_reverse.mpr (hd.imp (fun h => Ne.symm h))) (by simp; omega)
  rw [List.getElem_reverse] at hv
  have he : (fs.map Prod.fst).length - 1 - (fs.length - (n+1)) = n := by simp; omega
  simp only [he] at hv
  refine ⟨om_tra,?_⟩
  rw [Aux.EL_eq _ _ (by simpa using hn),show l + fs.length - (n+1) = l + (fs.length - (n+1)) by omega]
  exact hv

/- HOL4: !env x v l tt.
    ALOOKUP (REVERSE env) x = SOME v
    ⇒
    ∃n t.
      ALOOKUP (alloc_defs tt l (MAP FST (REVERSE env))) x = SOME (Glob t (l + n) NoInfo) ∧
      n < LENGTH (MAP FST env) ∧
      EL n (REVERSE (MAP SOME (MAP SND env))) = SOME v -/
theorem ALOOKUP_alloc_defs {α β : Type} :
    ∀ (env : List (α × β)) (x : α) (v : β) (l tt : Nat),
      ALOOKUP (REVERSE env) x = some v →
      ∃ n t, ALOOKUP (alloc_defs tt l (MAP Prod.fst (REVERSE env))) x = some (Glob t (l + n) NoInfo) ∧
        n < LENGTH (MAP Prod.fst env) ∧ EL n (REVERSE (MAP some (MAP Prod.snd env))) = some v := by
  intro env x v l tt
  simp only [MAP,REVERSE,← List.map_reverse, List.length_map]
  rw [← List.length_reverse (as := env)]
  generalize env.reverse = xs
  induction xs generalizing l tt with
  | nil => simp [ALOOKUP]
  | cons a xs ih =>
    obtain ⟨k,b⟩ := a
    by_cases h : k = x
    · subst k
      intro he
      simp [ALOOKUP] at he
      subst v
      exact ⟨0,om_tra,by simp [alloc_defs,ALOOKUP],by simp,rfl⟩
    · intro he
      obtain ⟨n,t,hn,hl,hv⟩ := ih (l+1) (tt+1) (by simpa [ALOOKUP,h] using he)
      exact ⟨n+1,t,by simpa [alloc_defs,ALOOKUP,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hn,
        Nat.succ_lt_succ hl,hv⟩

/- HOL4: !pat_env genv pat_env' tt g1 g2.
    env_rel genv (alist_to_ns pat_env) pat_env' ∧
    genv.v = g1 ⧺ MAP SOME (REVERSE (MAP SND pat_env')) ⧺ g2 ∧
    ALL_DISTINCT (MAP FST pat_env)
    ⇒
    global_env_inv genv
      <|c := nsEmpty;
        v := alist_to_ns (alloc_defs tt (LENGTH g1) (REVERSE (MAP FST pat_env')))|>
      ∅
      <|v := alist_to_ns pat_env; c := nsEmpty|> -/
theorem global_env_inv_extend :
    ∀ (pat_env : List (varN × semanticPrimitives.v)) (genv : global_env)
      (pat_env' : List (varN × flatSem.v)) (tt : Nat) (g1 g2 : List (Option flatSem.v)),
      env_rel genv (alist_to_ns pat_env) pat_env' ∧
        genv.v = g1 ++ MAP some (REVERSE (MAP Prod.snd pat_env')) ++ g2 ∧
        ALL_DISTINCT (MAP Prod.fst pat_env) →
      global_env_inv genv
        { c := nsEmpty, v := alist_to_ns (alloc_defs tt (LENGTH g1) (REVERSE (MAP Prod.fst pat_env'))) }
        EMPTY { v := alist_to_ns pat_env, c := nsEmpty } := by
  rintro xs g ys tt pre post ⟨hr,he,hd⟩
  rw [v_rel_global_eqn]
  constructor
  · rintro i v ⟨_,hv⟩
    cases i with
    | Long => simp [alist_to_ns,nsLookup,ALOOKUP] at hv
    | Short x =>
      obtain ⟨w,hw,hy⟩ := env_rel_lookup _ _ _ _ _ ⟨hv,hr⟩
      have dom := env_rel_dom _ _ _ hr
      obtain ⟨l,hl,hm⟩ := dom
      simp [alist_to_ns] at hl
      subst l
      rw [hm,MAP,Aux.ALL_DISTINCT_iff] at hd
      have rev : ALOOKUP ys.reverse x = some w := by
        have mem := Aux.ALOOKUP_some_mem _ _ _ hy
        clear hr he hm hv hy hw
        induction ys with
        | nil => contradiction
        | cons a ys ih =>
          obtain ⟨k,b⟩ := a
          rw [List.reverse_cons,Aux.ALOOKUP_append]
          simp [List.nodup_cons] at hd
          rcases List.mem_cons.mp mem with h|h
          · cases h
            have hn := (Aux.ALOOKUP_none_iff ys.reverse x).mpr (by simp_all)
            simp [hn,ALOOKUP]
          · rw [ih hd.2 h]; rfl
      obtain ⟨n,t,hn,hl,hv⟩ := ALOOKUP_alloc_defs ys x w (LENGTH pre) tt (by simpa [REVERSE] using rev)
      refine ⟨LENGTH pre+n,w,t,NoInfo,?_,?_,?_,hw,trivial⟩
      · simpa [MAP,REVERSE,nsLookup,alist_to_ns] using hn
      · simp [MAP,LENGTH] at hl
        simp [he,LENGTH,MAP,REVERSE]; omega
      · rw [he,List.append_assoc,after]
        rw [below (xs := MAP some (REVERSE (MAP Prod.snd ys))) (i := n) (by simpa [MAP,LENGTH,REVERSE] using hl)]
        simpa [MAP,REVERSE] using hv
  · simp [namespaceProps.nsLookup_nsEmpty]

/- HOL4: LIST_REL (sv_rel genv) vs vs' ∧
  subglobals genv.v genv'.v ∧
  genv.c ⊑ genv'.c ∧
  genv.tys ⊑ genv'.tys ⇒
  LIST_REL (sv_rel genv') vs vs' -/
theorem LIST_REL_sv_rel_weak {genv genv' : global_env} {vs : List (store_v semanticPrimitives.v)}
    {vs' : List (store_v flatSem.v)} :
    LIST_REL (sv_rel genv) vs vs' ∧ subglobals genv.v genv'.v ∧ SUBMAP genv.c genv'.c ∧
      SUBMAP genv.tys genv'.tys →
    LIST_REL (sv_rel genv') vs vs' := by
  rintro ⟨h,hs,hc,ht⟩
  rw [rel_el] at h ⊢
  exact ⟨h.1,fun i hi => sv_rel_weak _ _ _ _ ⟨h.2 i hi,hc,ht,hs⟩⟩

/- HOL4: idx_range_rel interp genv nts nes eval_state (idx, end_idx, others) ∧
  fin_idx_match (LENGTH genv.v) end_idx
        (src_orac_next_cfg interp eval_state) ∧
  n + idx.vidx <= end_idx.vidx
  ==>
  ?pre post. genv.v = pre ++ REPLICATE n NONE ++ post ∧
    LENGTH pre = idx.vidx -/
theorem idx_range_rel_v_REPLICATE_NONE {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {genv : global_env} {nts nes : Nat}
    {eval_state : Option eval_state} {idx end_idx : next_indices} {others : set (Nat × idx_types)}
    {n : Nat} :
    idx_range_rel interp genv nts nes eval_state (idx, end_idx, others) ∧
      fin_idx_match (LENGTH genv.v) end_idx (src_orac_next_cfg interp eval_state) ∧
      n + idx.vidx ≤ end_idx.vidx →
    ∃ pre post, genv.v = pre ++ REPLICATE n none ++ post ∧ LENGTH pre = idx.vidx := by
  rintro ⟨⟨a,b,c,d,he,hf,hp,hd,_⟩,hl,hn⟩
  cases he
  have len : end_idx.vidx ≤ LENGTH genv.v := by
    unfold fin_idx_match at hl
    split at hf <;> simp_all [idx_prev] <;> omega
  have blank (j : Nat) (hj : idx.vidx ≤ j) (hk : j < end_idx.vidx) : EL j genv.v = none := by
    by_cases h : EL j genv.v = none
    · exact h
    have h0 := hd 0 3 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    apply False.elim
    refine Eq.mp (congrFun h0 (j,Idx_Var)) ⟨?_,?_⟩
    · exact Or.inl (Or.inl ⟨j,rfl,hj,hk⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨j,rfl,Nat.lt_of_lt_of_le hk len,h⟩))
  refine ⟨genv.v.take idx.vidx,(genv.v.drop idx.vidx).drop n,?_,?_⟩
  · rw [List.append_assoc,Aux.REPLICATE_eq]
    have e : (genv.v.drop idx.vidx).take n = List.replicate n none := by
      apply List.ext_getElem
      · simp [LENGTH] at *; omega
      · intro j hj hk
        simp at hj hk
        rw [List.getElem_take,List.getElem_drop,List.getElem_replicate,← Aux.EL_eq]
        apply blank <;> omega
    rw [← e,List.take_append_drop,List.take_append_drop]
  · simp [LENGTH] at *; omega

/- HOL4: invariant interp g gen genv (idx, end_idx, others) st st' ∧
  idx.vidx = vidx ∧
  idx.vidx + LENGTH vars <= end_idx.vidx ∧
  vars = REVERSE (MAP FST env.v) ∧
  ALL_DISTINCT (MAP FST env.v)
  ⇒
  ?genv' st''.
  evaluate env st' [make_varls n t vidx vars] = (st'', Rval [Unitv]) ∧
  invariant interp g gen genv' (idx with vidx := idx.vidx + LENGTH vars, end_idx, others)
    st st'' ∧
  genv'.c = genv.c ∧
  genv'.tys = genv.tys ∧
  subglobals genv.v genv'.v ∧
  (!env1 tt. env_rel genv' (alist_to_ns env1) env.v ⇒
    global_env_inv genv'
      <|c := nsEmpty;
        v := alist_to_ns (alloc_defs tt vidx (REVERSE (MAP FST env.v)))|>
      ∅
      <|v := alist_to_ns env1; c := nsEmpty|>
  ) -/
set_option maxHeartbeats 1000000 in
theorem invariant_make_varls {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env} {idx end_idx : next_indices}
    {others : set (Nat × idx_types)} {st : evalSem.state φ} {st' : flatSem.state κ φ} {vidx : Nat}
    {vars : List varN} {env : flatSem.environment flatSem.v} {n : Nat} {t : backend_common.tra} :
    invariant interp g gen genv (idx, end_idx, others) st st' ∧ idx.vidx = vidx ∧
      idx.vidx + LENGTH vars ≤ end_idx.vidx ∧ vars = REVERSE (MAP Prod.fst env.v) ∧
      ALL_DISTINCT (MAP Prod.fst env.v) →
    ∃ (genv' : global_env) (st'' : flatSem.state κ φ),
      flatSem.evaluate env st' [make_varls n t vidx vars] = (st'', .Rval [flatSem.Unitv]) ∧
      invariant interp g gen genv' ({ idx with vidx := idx.vidx + LENGTH vars }, end_idx, others) st st'' ∧
      genv'.c = genv.c ∧ genv'.tys = genv.tys ∧ subglobals genv.v genv'.v ∧
      (∀ (env1 : List (varN × semanticPrimitives.v)) (tt : Nat),
        env_rel genv' (alist_to_ns env1) env.v →
        global_env_inv genv'
          { c := nsEmpty, v := alist_to_ns (alloc_defs tt vidx (REVERSE (MAP Prod.fst env.v))) }
          EMPTY { v := alist_to_ns env1, c := nsEmpty }) := by
  rintro ⟨⟨hc,ht,hs,hi,ho,hr,hg,href,hgen,hfin⟩,rfl,hn,rfl,hd⟩
  let names := REVERSE (MAP Prod.fst env.v)
  let vals := REVERSE (MAP Prod.snd env.v)
  have len : LENGTH vals = LENGTH names := by simp [vals,names,REVERSE,MAP,LENGTH]
  change idx.vidx + LENGTH names ≤ end_idx.vidx at hn
  rw [← hg] at hfin href
  obtain ⟨pre,post,hpre,hp⟩ := idx_range_rel_v_REPLICATE_NONE (n := LENGTH names)
    ⟨hi,hfin,by omega⟩
  let new := pre ++ MAP some vals ++ post
  let genv' := {genv with v := new}
  have lnew : LENGTH new = LENGTH genv.v := by
    rw [hpre]
    simp [new,LENGTH,Aux.REPLICATE_eq,vals,names,MAP,REVERSE]
  have sg : subglobals genv.v new := by
    rw [hpre]
    unfold new
    rw [(subglobals_refl_append post _ _).2 (by simp [LENGTH,Aux.REPLICATE_eq,vals,names,MAP,REVERSE])]
    rw [(subglobals_refl_append pre _ _).1,subglobals_NONE]
    simpa [LENGTH,MAP] using Nat.le_of_eq len.symm
  refine ⟨genv',{st' with globals := new},?_,?_,rfl,rfl,sg,?_⟩
  · apply evaluate_make_varls n t idx.vidx names pre post st' env vals (LENGTH names)
    refine ⟨hg.symm.trans hpre,hp,len,rfl,?_⟩
    have lk (xs : List (varN × flatSem.v)) (d : (xs.map Prod.fst).Nodup)
        (p : varN × flatSem.v) (hm : p ∈ xs) : ALOOKUP xs p.1 = some p.2 := by
      induction xs with
      | nil => contradiction
      | cons a xs ih =>
        obtain ⟨x,v⟩ := a
        simp only [List.map_cons,List.nodup_cons] at d
        rcases List.mem_cons.mp hm with rfl|h
        · simp [ALOOKUP]
        · have ne : x ≠ p.1 := by
            rintro rfl
            exact d.1 (List.mem_map.mpr ⟨_,h,rfl⟩)
          simp [ALOOKUP,ne,ih d.2 h]
    intro i h
    simp [vals,names,LENGTH,← List.map_reverse] at h ⊢
    rw [Aux.EL_eq _ _ (by simpa using h),Aux.EL_eq _ _ (by simpa using h),
      List.getElem_map,List.getElem_map]
    exact lk _ ((Aux.ALL_DISTINCT_iff _).mp hd) _ (List.mem_reverse.mp (List.getElem_mem _))
  · refine ⟨hc,ht,?_,?_,src_orac_invs_weak ⟨ho,fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩,sg⟩,hr,rfl,
      ⟨?_,href.2⟩,hgen,?_⟩
    · cases hs with
      | intro h1 h2 h3 h4 h5 =>
        exact .intro h1 (LIST_REL_sv_rel_weak ⟨h2,sg,fun _ h => ⟨h,rfl⟩,fun _ h => ⟨h,rfl⟩⟩) h3 h4 h5
    · obtain ⟨a,b,fin,other,he,hf,hl,hdj,hty,hex⟩ := hi
      cases he
      refine ⟨_,_,fin,_,rfl,hf,hl,?_,hty,hex⟩
      let mv : set (Nat × idx_types) := fun p => ∃ i, p = (i,Idx_Var) ∧ idx.vidx ≤ i ∧ i < idx.vidx + LENGTH names
      have sub : SUBSET mv (idx_block idx end_idx) := by
        rintro _ ⟨i,rfl,h1,h2⟩
        exact Or.inl (Or.inl ⟨i,rfl,h1,by omega⟩)
      have hm := ALL_DISJOINT_MOVE 0 3 mv _ _ ⟨hdj,rfl,sub,by simp [LENGTH],by simp [LENGTH]⟩
      refine ALL_DISJOINT_SUBSETS _ _ ⟨hm,?_,fun _ h => h,fun _ h => h,?_,trivial⟩
      · rintro ⟨i,k⟩
        change idx_block _ _ _ → DIFF (idx_block idx end_idx) mv _
        cases k <;> simp [idx_block,DIFF,UNION,mv,names,LENGTH,REVERSE,MAP] <;> omega
      · intro p h
        change UNION (genv_allocated_idxs genv) mv p
        rcases h with ((h|h)|h)|h
        · obtain ⟨i,rfl,hlt,hne⟩ := h
          change i < LENGTH new at hlt
          change EL i new ≠ none at hne
          rw [lnew] at hlt
          by_cases mid : idx.vidx ≤ i ∧ i < idx.vidx + LENGTH names
          · exact .inr ⟨i,rfl,mid⟩
          refine .inl (.inl (.inl (.inl ⟨i,rfl,hlt,?_⟩)))
          rw [hpre,List.append_assoc]
          unfold new at hne
          rw [List.append_assoc] at hne
          by_cases small : i < LENGTH pre
          · rwa [below small] at hne ⊢
          obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
          rw [after] at hne ⊢
          have le : LENGTH names ≤ j := by omega
          obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
          have e1 : LENGTH (MAP some vals) = LENGTH names := by simpa [LENGTH,MAP] using len
          have e2 : LENGTH (REPLICATE (LENGTH names) (none : Option flatSem.v)) = LENGTH names :=
            by simp [Aux.REPLICATE_eq,LENGTH]
          rw [← e1,after] at hne
          have big := after (REPLICATE (LENGTH names) (none : Option flatSem.v)) post k
          rw [e2] at big
          rwa [big]
        · exact .inl (.inl (.inl (.inr h)))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
    · change TAKE 1 new = _
      have old := href.1
      cases he : genv.v with
      | nil => simp [he,TAKE] at old
      | cons a xs =>
        simp [he,TAKE] at old
        rw [he] at sg
        have eq := sg.2 0 ⟨by simp [LENGTH],by simp [EL,HD,old,IS_SOME]⟩
        cases hn : new <;> simp [hn,EL,HD,TAKE,old] at eq ⊢
        · simp [hn,LENGTH] at lnew
          simp [he] at lnew
        · exact eq.symm
    · change fin_idx_match (LENGTH new) _ _
      rwa [lnew]
  · intro xs tt h
    obtain ⟨l,hl,hm⟩ := env_rel_dom _ _ _ h
    simp [alist_to_ns] at hl
    subst l
    rw [← hp]
    exact global_env_inv_extend xs genv' env.v tt pre post ⟨h,rfl,by rwa [hm]⟩

/- HOL4: MAP FST (compile_funs t env funs) = MAP FST funs -/
theorem compile_funs_dom2 {t : List mlstring} {env : environment}
    {funs : List (varN × varN × ast.exp)} :
    MAP Prod.fst (compile_funs t env funs) = MAP Prod.fst funs := by
  simp [compile_funs_map,MAP,Function.comp_def]

/- HOL4: genv_c_order_ok c ∧ genv_c_order_ok c_ext ∧
  (!cn arity stamp cn' arity' stamp'.
    FLOOKUP c_ext (cn,arity) = SOME stamp ∧
    FLOOKUP c (cn',arity') = SOME stamp' ∧ SND cn ≠ NONE ⇒
    SND cn ≠ SND cn') ⇒
  genv_c_order_ok (FUNION c c_ext) -/
theorem genv_c_order_ok_extend {τ : Type} {c c_ext : fmap ((Nat × Option τ) × Nat) stamp} :
    genv_c_order_ok c ∧ genv_c_order_ok c_ext ∧
      (∀ (cn : Nat × Option τ) (arity : Nat) (stamp : stamp) (cn' : Nat × Option τ) (arity' : Nat)
        (stamp' : semanticPrimitives.stamp),
        FLOOKUP c_ext (cn, arity) = some stamp ∧ FLOOKUP c (cn', arity') = some stamp' ∧ cn.2 ≠ none →
        cn.2 ≠ cn'.2) →
    genv_c_order_ok (FUNION c c_ext) := by
  rintro ⟨h,k,d⟩ a b i l m s t n p q ⟨ha,hb,hl⟩
  have alt (x y) (e : FLOOKUP (FUNION c c_ext) x = some y) :
      FLOOKUP c x = some y ∨ FLOOKUP c_ext x = some y := by
    simp only [FLOOKUP,FUNION] at e ⊢
    split at e <;> simp_all
  rcases alt _ _ ha with ha|ha <;> rcases alt _ _ hb with hb|hb
  · exact h _ _ _ _ _ _ _ _ _ _ ⟨ha,hb,hl⟩
  · exact (d _ _ _ _ _ _ ⟨hb,ha,by simp⟩ rfl).elim
  · exact (d _ _ _ _ _ _ ⟨ha,hb,by simp⟩ rfl).elim
  · exact k _ _ _ _ _ _ _ _ _ _ ⟨ha,hb,hl⟩

/- HOL4: genv_c_ok c ∧ genv_c_order_ok c_ext ∧
  (! cn arity stamp. FLOOKUP c_ext (cn, arity) = SOME stamp ⇒
    (same_type (ExnStamp 0) stamp <=> SND cn = NONE) ∧
    (! cn' arity' stamp'. FLOOKUP c_ext (cn', arity') = SOME stamp' ⇒
      (same_type stamp stamp' <=> ctor_same_type (SOME cn) (SOME cn')) ∧
      (stamp = stamp' ⇒ (cn = cn' ∧ arity = arity'))) ∧
    (! cn' arity' stamp'. FLOOKUP c (cn', arity') = SOME stamp' ⇒
      stamp <> stamp' ∧
      (SND cn <> NONE ⇒ SND cn <> SND cn') ∧
      (! s s' n pos pos'. stamp = TypeStamp s n pos ⇒
        stamp' <> TypeStamp s' n pos')))
  ⇒
  genv_c_ok (FUNION c c_ext) -/
theorem genv_c_ok_extend {c c_ext : fmap ((ctor_id × type_id) × Nat) stamp} :
    genv_c_ok c ∧ genv_c_order_ok c_ext ∧
      (∀ (cn : ctor_id × type_id) (arity : Nat) (stamp : stamp), FLOOKUP c_ext (cn, arity) = some stamp →
        (semanticPrimitives.same_type (ExnStamp 0) stamp ↔ cn.2 = none) ∧
        (∀ (cn' : ctor_id × type_id) (arity' : Nat) (stamp' : semanticPrimitives.stamp),
          FLOOKUP c_ext (cn', arity') = some stamp' →
          (semanticPrimitives.same_type stamp stamp' ↔ flatSem.ctor_same_type (some cn) (some cn')) ∧
          (stamp = stamp' → (cn = cn' ∧ arity = arity'))) ∧
        (∀ (cn' : ctor_id × type_id) (arity' : Nat) (stamp' : semanticPrimitives.stamp),
          FLOOKUP c (cn', arity') = some stamp' →
          stamp ≠ stamp' ∧ (cn.2 ≠ none → cn.2 ≠ cn'.2) ∧
          (∀ s s' n pos pos', stamp = TypeStamp s n pos → stamp' ≠ TypeStamp s' n pos'))) →
    genv_c_ok (FUNION c c_ext) := by
  rintro ⟨h,k,d⟩
  have alt (x y) (e : FLOOKUP (FUNION c c_ext) x = some y) :
      FLOOKUP c x = some y ∨ FLOOKUP c_ext x = some y := by
    simp only [FLOOKUP,FUNION] at e ⊢
    split at e <;> simp_all
  have keep (x y) (e : FLOOKUP c x = some y) : FLOOKUP (FUNION c c_ext) x = some y := by
    unfold FLOOKUP at *
    simp [FUNION,e]
  have cross (a b i j s t) (ha : FLOOKUP c_ext (a,i) = some s) (hb : FLOOKUP c (b,j) = some t) :
      semanticPrimitives.same_type s t ↔ a.2 = b.2 := by
    have h1 := (d _ _ _ ha).1
    have h2 := genv_c_ok_exn ⟨h,hb⟩
    obtain ⟨_,hne,hd⟩ := (d _ _ _ ha).2.2 _ _ _ hb
    cases s <;> cases t <;> simp only [semanticPrimitives.same_type] at * <;> grind
  refine ⟨⟨keep _ _ h.1.1,keep _ _ h.1.2⟩,
    ⟨keep _ _ h.2.1.1,keep _ _ h.2.1.2.1,keep _ _ h.2.1.2.2.1,keep _ _ h.2.1.2.2.2⟩,
    ⟨keep _ _ h.2.2.1.1,keep _ _ h.2.2.1.2⟩,genv_c_order_ok_extend ⟨h.2.2.2.1,k,?_⟩,?_,?_⟩
  · rintro a i s b j t ⟨ha,hb,hne⟩
    exact ((d _ _ _ ha).2.2 _ _ _ hb).2.1 hne
  · rintro a b i j s t ⟨ha,hb⟩
    rcases alt _ _ ha with ha|ha <;> rcases alt _ _ hb with hb|hb
    · exact (genv_c_ok_lookup ⟨h,ha,hb⟩).1
    · have e := cross _ _ _ _ _ _ hb ha
      cases s <;> cases t <;> simpa [semanticPrimitives.ctor_same_type,semanticPrimitives.same_type,
        flatSem.ctor_same_type,eq_comm] using e
    · exact cross _ _ _ _ _ _ ha hb
    · exact ((d _ _ _ ha).2.1 _ _ _ hb).1
  · rintro a b i j s ⟨ha,hb⟩
    rcases alt _ _ ha with ha|ha <;> rcases alt _ _ hb with hb|hb
    · exact (genv_c_ok_lookup ⟨h,ha,hb⟩).2.mp rfl
    · exact (((d _ _ _ hb).2.2 _ _ _ ha).1 rfl).elim
    · exact (((d _ _ _ ha).2.2 _ _ _ hb).1 rfl).elim
    · exact ((d _ _ _ ha).2.1 _ _ _ hb).2 rfl

/- HOL4: genv_c_tys_ok c tys ∧
  genv_c_tys_ok c_ext tys_ext ∧
  DISJOINT (FDOM tys) (FDOM tys_ext)
  ⇒
  genv_c_tys_ok (FUNION c c_ext) (FUNION tys tys_ext) -/
theorem genv_c_tys_ok_extend {α τ β γ : Type} {c c_ext : fmap ((α × Option τ) × β) γ}
    {tys tys_ext : fmap τ (List (α × β))} :
    genv_c_tys_ok c tys ∧ genv_c_tys_ok c_ext tys_ext ∧ DISJOINT (FDOM tys) (FDOM tys_ext) →
    genv_c_tys_ok (FUNION c c_ext) (FUNION tys tys_ext) := by
  rintro ⟨h,k,d⟩ a t l he
  change FDOM (FUNION c c_ext) _ at he
  cases e : c.look ((a,some t),l) with
  | some v =>
    obtain ⟨cs,hc,hm⟩ := h a t l (show FDOM c _ by simp [FDOM,e])
    exact ⟨cs,by unfold FLOOKUP at hc; simp [FLOOKUP,FUNION,hc],hm⟩
  | none =>
    obtain ⟨cs,hc,hm⟩ := k a t l (show FDOM c_ext _ by simpa [FDOM,FUNION,e] using he)
    refine ⟨cs,?_,hm⟩
    unfold DISJOINT at d
    have hd := congrFun d t
    unfold FLOOKUP at hc
    cases ht : tys.look t <;> simp_all [FLOOKUP,FUNION,INTER,FDOM,EMPTY]

/- HOL4: !xs ys. maybe_all_list xs = SOME ys ==> xs = MAP SOME ys -/
theorem maybe_all_list_SOME {α : Type} :
    ∀ (xs : List (Option α)) (ys : List α),
      semanticPrimitives.maybe_all_list xs = some ys → xs = MAP some ys := by
  intro xs ys
  induction xs generalizing ys with
  | nil => simp [semanticPrimitives.maybe_all_list]
  | cons x xs ih =>
    cases x with
    | none => simp [semanticPrimitives.maybe_all_list]
    | some x =>
      cases he : semanticPrimitives.maybe_all_list xs with
      | none => simp [semanticPrimitives.maybe_all_list,he]
      | some zs =>
        simp only [semanticPrimitives.maybe_all_list,he,Option.some.injEq]
        rintro rfl; rw [ih _ he]; rfl

/- HOL4: INJ f UNIV UNIV /\ y = f x
  ==>
  (some x. y = f x) = SOME x -/
theorem some_f_inj_eq {α β : Type} {f : α → β} {x : α} {y : β} :
    INJ f UNIV UNIV ∧ y = f x → option_some (fun x => y = f x) = some x := by
  rintro ⟨h,rfl⟩
  unfold option_some
  split
  · rename_i he
    letI : Nonempty α := ⟨x⟩
    exact congrArg some (h.2 _ _ trivial trivial (Classical.epsilon_spec he).symm)
  · rename_i hn; exact (hn ⟨x,rfl⟩).elim

/- HOL4: semanticPrimitives$v_to_mlstring bytes_v = SOME bytes /\
  v_rel genv bytes_v v' /\
  genv_c_ok genv.c ==>
  flatSem$v_to_mlstring v' = SOME bytes -/
theorem v_to_mlstring_rel {bytes_v : semanticPrimitives.v} {bytes : mlstring} {genv : global_env}
    {v' : flatSem.v} :
    semanticPrimitives.v_to_mlstring bytes_v = some bytes ∧ v_rel genv bytes_v v' ∧ genv_c_ok genv.c →
    flatSem.v_to_mlstring v' = some bytes := by
  rintro ⟨h,hr,_⟩
  unfold semanticPrimitives.v_to_mlstring at h
  split at h <;> try contradiction
  rw [v_rel_eqns.1] at hr
  subst v'; cases h; rfl

/- HOL4: v_to_word64_list words_v = SOME words /\
  v_rel genv words_v v' /\
  genv_c_ok genv.c ==>
  v_to_words v' = SOME words -/
theorem v_to_word64_list_rel {words_v : semanticPrimitives.v} {words : List word64} {genv : global_env}
    {v' : flatSem.v} :
    semanticPrimitives.v_to_word64_list words_v = some words ∧ v_rel genv words_v v' ∧
      genv_c_ok genv.c →
    flatSem.v_to_words v' = some words := by
  rintro ⟨h,hr,hg⟩
  unfold semanticPrimitives.v_to_word64_list at h
  split at h <;> try contradiction
  rename_i xs hx
  obtain ⟨ys,he,hy⟩ := v_to_list _ hg _ _ _ ⟨hr,hx⟩
  unfold flatSem.v_to_words
  apply some_f_inj_eq (f := fun l : List word64 => some (MAP (flatSem.v.Litv ∘ ast.lit.Word64) l))
  constructor
  · refine ⟨fun _ _ => trivial,?_⟩
    intro a b _ _ hab
    have inj : Function.Injective (flatSem.v.Litv ∘ ast.lit.Word64) := by intro x y; simp
    have heq := Option.some.inj hab
    clear hab
    induction a generalizing b with
    | nil => cases b <;> simp_all [MAP]
    | cons x xs ih =>
      cases b with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨h1,h2⟩ := List.cons.inj heq
        rw [inj h1,ih ys trivial trivial h2]
  · rw [he]
    have heq := maybe_all_list_SOME _ _ h
    clear he hx h hr hg
    induction xs generalizing ys words with
    | nil => cases ys <;> cases words <;> simp_all [LIST_REL,MAP]
    | cons x xs ih =>
      cases ys <;> cases words <;> simp [LIST_REL,MAP] at hy heq ⊢
      rename_i y ys w ws
      obtain ⟨hw,ht⟩ := heq
      unfold semanticPrimitives.v_to_word64 at hw
      split at hw <;> try contradiction
      cases hw
      exact ⟨(v_rel_eqns.1 _ _ _).mp hy.1,Option.some.inj (ih ys hy.2 ht)⟩

/- HOL4: inc_compile_prog env_id st decs = (st', fdecs) ==> fdecs ≠ [] -/
theorem inc_compile_prog_nonempty {env_id : Nat × Nat} {st st' : config} {decs : List ast.dec}
    {fdecs : List flatLang.exp} :
    inc_compile_prog env_id st decs = (st', fdecs) → fdecs ≠ [] := by
  unfold inc_compile_prog
  dsimp only
  intro h; cases h; simp

/- HOL4: lookup_env es env_id = SOME env /\
  src_orac_env_invs interp genv (SOME (EvalOracle es)) /\
  es.oracle 0 = (env_id,st_v,decs)
  ==>
  ? c x gen comp_map.
  (THE interp) st_v = SOME (c, x) /\
  lookup (FST env_id) c.envs.env_gens = SOME gen /\
  lookup (SND env_id) gen = SOME comp_map /\
  global_env_inv genv comp_map {} env /\
  env_domain_eq comp_map env -/
theorem src_orac_env_invs_lookup_env {κ : Type} {es : eval_oracle_state} {env_id : Nat × Nat}
    {env : sem_env semanticPrimitives.v} {interp : Option (semanticPrimitives.v → Option (config × κ))}
    {genv : global_env} {st_v : semanticPrimitives.v} {decs : List ast.dec} :
    evalSem.lookup_env es env_id = some env ∧ src_orac_env_invs interp genv (some (EvalOracle es)) ∧
      es.oracle 0 = (env_id, st_v, decs) →
    ∃ c x gen comp_map, (THE interp) st_v = some (c, x) ∧
      sptree.lookup env_id.1 c.envs.env_gens = some gen ∧ sptree.lookup env_id.2 gen = some comp_map ∧
      global_env_inv genv comp_map EMPTY env ∧ env_domain_eq comp_map env := by
  rintro ⟨he,h,ho⟩
  obtain ⟨c,hc,_,_,hi⟩ := h
  simp [src_orac_next_cfg,ho,src_orac_next_cfg_inner] at hc
  unfold evalSem.lookup_env at he
  simp only [Aux.oEL_eq] at he
  split at he <;> try contradiction
  rename_i xs hx
  obtain ⟨h1,e1⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨h2,e2⟩ := List.getElem?_eq_some_iff.mp he
  subst xs; subst env
  obtain ⟨gen,m,hg,hm,hr⟩ := hi _ env_id.2 ⟨h1,by rwa [Aux.EL_eq _ _ h1]⟩
  rw [Aux.EL_eq _ _ h1,Aux.EL_eq _ _ h2] at hr
  cases interp with
  | none => contradiction
  | some f =>
    cases hb : f st_v with
    | none => simp [hb] at hc
    | some r =>
      obtain ⟨b,x⟩ := r
      simp [hb] at hc
      subst b
      exact ⟨c,x,gen,m,hb,hg,hm,hr⟩

/- HOL4: FST = (\ (a, b). a) /\ SND = (\ (a, b). b) -/
theorem FST_SND_EQ_CASE {α β γ δ : Type} :
    (Prod.fst : α × β → α) = (fun (a, _) => a) ∧ (Prod.snd : γ × δ → δ) = (fun (_, b) => b) := by
  exact ⟨rfl,rfl⟩

/- HOL4: src_orac_step_invs interp g (SOME (EvalOracle es)) ==>
  ? i_f env_id0 st_v0 decs0 fdecs0 c0 x0 env_id1 st_v1 decs1 c1 x1.
  interp = SOME i_f /\
  es.oracle 0 = (env_id0, st_v0, decs0) /\
  es.oracle 1 = (env_id1, st_v1, decs1) /\
  i_f st_v0 = SOME (c0, x0) /\
  i_f st_v1 = SOME (c1, x1) /\
  inc_compile_prog env_id0 c0 (g decs0) = (c1, fdecs0) /\
  src_orac_next_cfg (SOME i_f) (SOME (EvalOracle es)) = SOME c0 -/
theorem step_1 {κ : Type} [Nonempty κ] {interp : Option (semanticPrimitives.v → Option (config × κ))}
    {g : List ast.dec → List ast.dec} {es : eval_oracle_state} :
    src_orac_step_invs interp g (some (EvalOracle es)) →
    ∃ i_f env_id0 st_v0 decs0 fdecs0 c0 x0 env_id1 st_v1 decs1 c1 x1,
      interp = some i_f ∧ es.oracle 0 = (env_id0, st_v0, decs0) ∧ es.oracle 1 = (env_id1, st_v1, decs1) ∧
      i_f st_v0 = some (c0, x0) ∧ i_f st_v1 = some (c1, x1) ∧
      inc_compile_prog env_id0 c0 (g decs0) = (c1, fdecs0) ∧
      src_orac_next_cfg (some i_f) (some (EvalOracle es)) = some c0 := by
  cases interp with
  | none => simp [src_orac_step_invs]
  | some f =>
    rintro ⟨h,k⟩
    obtain ⟨i,v,d,he⟩ : ∃ i v d, es.oracle 0 = (i,v,d) := ⟨_,_,_,rfl⟩
    obtain ⟨j,w,e,hf⟩ : ∃ j w e, es.oracle 1 = (j,w,e) := ⟨_,_,_,rfl⟩
    obtain ⟨c,x,hx⟩ := h _ _ _ _ he
    obtain ⟨b,y,hy⟩ := h _ _ _ _ hf
    specialize k _ _ _ _ he
    simp [he,hf,hx,hy,THE] at k
    refine ⟨f,i,v,d,(inc_compile_prog i c (g d)).2,c,x,j,w,e,b,y,rfl,he,hf,hx,hy,?_,by simp [src_orac_next_cfg,he,src_orac_next_cfg_inner,hx]⟩
    exact Prod.ext k.symm rfl

/- HOL4: subglobals gs (gs ++ REPLICATE n NONE) -/
theorem subglobals_add_NONE {α : Type} {gs : List (Option α)} {n : Nat} :
    subglobals gs (gs ++ REPLICATE n none) := by
  exact ⟨by simp [LENGTH],fun _ h => (below h.1 _).symm⟩

/- HOL4: !vs'.
  do_eval vs s.eval_state = SOME (env, decs, eval_state) /\
  invariant interp g gen genv idxs s t /\
  LIST_REL (v_rel genv) vs vs'
  ==>
  ?genv' env_id c decs' eval_config' c' idx end_idx fin_idx other.
  idxs = (idx, end_idx, other) /\
  do_eval (DROP 4 vs') t.eval_config = SOME (decs', eval_config', Unitv) /\
  LENGTH vs' = 6 /\
  inc_compile_prog env_id c decs = (c', decs') /\
  decs' <> [] /\
  invariant interp g <|next := 0; generation := c.envs.next; envs := LN|> genv'
    (c.next, c'.next, idx_block idx end_idx ∪ other)
    (s with <| eval_state := eval_state;
        ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>)
    (t with <| eval_config := eval_config';
        globals := t.globals ++ REPLICATE (c'.next.vidx - c.next.vidx) NONE;
        ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle |>)
  /\
  env_gen_rel <|next := 0; generation := c.envs.next; envs := LN|> eval_state /\
  (let (_, _, _, gen, _) = compile_decs [] 1 c.next
    (lookup_env_id env_id c.envs)
    <|next := 0; generation := c.envs.next; envs := LN|> decs in
    env_gen_future_rel interp gen eval_state) /\
  global_env_inv genv' (lookup_env_id env_id c.envs) ∅ env /\
  env_domain_eq (lookup_env_id env_id c.envs) env /\
  src_orac_next_cfg interp eval_state = SOME c' /\
  idx_prev end_idx c'.next /\
  genv.c ⊑ genv'.c /\
  genv.tys ⊑ genv'.tys /\
  subglobals genv.v genv'.v /\
  orac_config_envs_subspt interp s.eval_state eval_state ∧
  (case s.eval_state of SOME (EvalOracle s) =>
    ?s'. eval_state = SOME (EvalOracle s') /\
    s'.envs = (add_env_generation s).envs /\
    s'.generation = (add_env_generation s).generation
    | _ => F
  )

The bound variable `fin_idx` does not occur in its scope, so its type is a separate type variable (`γ`). -/
set_option maxHeartbeats 2000000 in
theorem do_eval {κ φ γ : Type} [Nonempty κ] [Nonempty γ] {vs : List semanticPrimitives.v}
    {s : evalSem.state φ} {env : sem_env semanticPrimitives.v} {decs : List ast.dec}
    {eval_state : Option eval_state} {interp : Option (semanticPrimitives.v → Option (config × κ))}
    {g : List ast.dec → List ast.dec} {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {t : flatSem.state κ φ} :
    ∀ vs' : List flatSem.v,
      evalSem.do_eval vs s.eval_state = some (env, decs, eval_state) ∧
        invariant interp g gen genv idxs s t ∧ LIST_REL (v_rel genv) vs vs' →
      ∃ (genv' : global_env) (env_id : Nat × Nat) (c : config) (decs' : List flatLang.exp)
        (eval_config' : flatSem.install_config κ) (c' : config) (idx end_idx : next_indices) (_fin_idx : γ)
        (other : set (Nat × idx_types)),
        idxs = (idx, end_idx, other) ∧
        flatSem.do_eval (DROP 4 vs') t.eval_config = some (decs', eval_config', flatSem.Unitv) ∧
        LENGTH vs' = 6 ∧ inc_compile_prog env_id c decs = (c', decs') ∧ decs' ≠ [] ∧
        invariant interp g { next := 0, generation := c.envs.next, envs := .LN } genv'
          (c.next, c'.next, UNION (idx_block idx end_idx) other)
          { s with eval_state := eval_state, ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle }
          { t with
            eval_config := eval_config'
            globals := t.globals ++ REPLICATE (c'.next.vidx - c.next.vidx) none
            ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle } ∧
        env_gen_rel { next := 0, generation := c.envs.next, envs := .LN } eval_state ∧
        (match compile_decs [] 1 c.next (lookup_env_id env_id c.envs)
            { next := 0, generation := c.envs.next, envs := .LN } decs with
          | (_, _, _, gen, _) => env_gen_future_rel interp gen eval_state) ∧
        global_env_inv genv' (lookup_env_id env_id c.envs) EMPTY env ∧
        env_domain_eq (lookup_env_id env_id c.envs) env ∧ src_orac_next_cfg interp eval_state = some c' ∧
        idx_prev end_idx c'.next ∧ SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧
        subglobals genv.v genv'.v ∧ orac_config_envs_subspt interp s.eval_state eval_state ∧
        (match s.eval_state with
          | some (EvalOracle s) =>
            ∃ s', eval_state = some (EvalOracle s') ∧ s'.envs = (evalSem.add_env_generation s).envs ∧
              s'.generation = (evalSem.add_env_generation s).generation
          | _ => False) := by
  rintro ws ⟨he,⟨hc,ht,hs,hi,⟨step,envs,hgen⟩,rel,hg,href,_,hfin⟩,hv⟩
  obtain ⟨d,u,rfl,hu⟩ : ∃ d u, interp = some d ∧ s.eval_state = some (EvalOracle u) := by
    cases e : s.eval_state with
    | none => simp [e,evalSem.do_eval] at he
    | some ev =>
      rw [e] at rel
      obtain ⟨d,u,h1,h2⟩ := orac_rel_SOME_eval rel
      exact ⟨d,u,h1,by rw [h2]⟩
  rw [hu] at he hi step envs rel hfin ⊢
  obtain ⟨f,hcustom,comp⟩ := rel
  obtain ⟨id,st,ds,h0⟩ : ∃ i a b, u.oracle 0 = (i,a,b) := ⟨_,_,_,rfl⟩
  obtain ⟨id1,st1,ds1,h1⟩ : ∃ i a b, u.oracle 1 = (i,a,b) := ⟨_,_,_,rfl⟩
  have six : ∃ a b c e bv wv, vs = [a,b,c,e,bv,wv] := by
    by_cases six : ∃ a b c e bv wv, vs = [a,b,c,e,bv,wv]
    · exact six
    have miss : source_eval_oracleProof.do_eval_oracle f g vs u.oracle = none := by
      unfold source_eval_oracleProof.do_eval_oracle
      split
      · exact (six ⟨_,_,_,_,_,_,rfl⟩).elim
      · rfl
    simp [evalSem.do_eval,hcustom,miss] at he
  obtain ⟨a,b,junk,e,bv,wv,rfl⟩ := six
  simp only [evalSem.do_eval,hcustom,source_eval_oracleProof.do_eval_oracle,h0,h1] at he
  generalize hf : f (id,st,ds) = rf at he
  generalize hb : semanticPrimitives.v_to_mlstring bv = rb at he
  generalize hw : semanticPrimitives.v_to_word64_list wv = rw' at he
  rcases rf with _|⟨st2,bs,words⟩ <;> rcases rb with _|bs' <;> rcases rw' with _|words' <;> simp only [reduceCtorEq] at he
  by_cases test : bs' = bs ∧ words' = words ∧ st2 = st1
  case neg => simp [test] at he
  rw [if_pos test] at he
  obtain ⟨rfl,rfl,rfl⟩ := test
  cases hlookup : evalSem.lookup_env u id
  · simp [hlookup] at he
  simp only [hlookup,← hcustom,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨c,x,gen0,m,hx,lookup1,lookup2,hge,hdom⟩ := src_orac_env_invs_lookup_env ⟨hlookup,envs,h0⟩
  change d st = some (c,x) at hx
  have hmap : lookup_env_id id c.envs = m := by simp [lookup_env_id,lookup1,lookup2]
  obtain ⟨c0,ec,store,n,all⟩ := envs
  have eqc : c0 = c := by simpa [src_orac_next_cfg,src_orac_next_cfg_inner,h0,hx] using ec.symm
  subst c0
  obtain ⟨toCfg,advance⟩ := step
  obtain ⟨c',x',hx'⟩ := toCfg 1 _ _ _ h1
  have hadv := advance 0 _ _ _ h0
  simp [Function.comp_def,h0,h1,hx,hx',THE] at hadv
  let es := (inc_compile_prog id c (g ds)).2
  have inc : inc_compile_prog id c (g ds) = (c',es) := by rw [hadv]
  have ne := inc_compile_prog_nonempty inc
  have prev := inc_compile_prog_idx_prev inc
  obtain ⟨store',sub⟩ := inc_compile_prog_env_submap ⟨inc,store⟩
  have hnext : c'.envs.next = c.envs.next + 1 := by
    rw [hadv]
    simp [inc_compile_prog]
  let u' := evalSem.add_env_generation {u with oracle := misc.shift_seq 1 u.oracle}
  let t' := {t.eval_config with compile_oracle := misc.shift_seq 1 t.eval_config.compile_oracle}
  have ec' : src_orac_next_cfg (some d) (some (EvalOracle u')) = some c' := by
    simp [src_orac_next_cfg,u',evalSem.add_env_generation,misc.shift_seq,src_orac_next_cfg_inner,h1,hx']
  have len : LENGTH ws = 6 := (rel_el.mp hv).1.symm
  obtain ⟨a',b',c'',e',v',w',rfl⟩ : ∃ i j k l v w, ws = [i,j,k,l,v,w] := by
    simp only [LENGTH] at len
    rcases ws with _|⟨i,_|⟨j,_|⟨k,_|⟨l,_|⟨v,_|⟨w,_|rest⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;> first | omega | exact ⟨_,_,_,_,_,_,rfl⟩
  have hbytes := v_to_mlstring_rel ⟨hb,hv.2.2.2.2.1,hc⟩
  have hwords := v_to_word64_list_rel ⟨hw,hv.2.2.2.2.2.1,hc⟩
  have comp0 := comp 0 _ _ _ h0
  have comp1 := (comp 1 _ _ _ h1).1
  simp only [hx,hx',THE] at comp0 comp1
  obtain ⟨byts,wrds,newst,res,hflat,hsrc,hsame⟩ := comp0.2 (by rw [hf]; simp)
  rw [hf] at hsrc
  cases hsrc
  have same := hsame _ hx'
  have flat : flatSem.do_eval [v',w'] t.eval_config = some (es,t',flatSem.Unitv) := by
    rw [flatSem.do_eval,hbytes,hwords]
    simp [comp0.1,hflat,misc.shift_seq,comp1,ne,es,t']
    exact same
  obtain ⟨i,j,fin,o,rfl,hf',hp,dis,ty,ex⟩ := hi
  rw [ec] at hf' hfin
  change fin = c.next at hf'
  subst fin
  change c.next.vidx = LENGTH t.globals at hfin
  let blanks := REPLICATE (c'.next.vidx - c.next.vidx) (none : Option flatSem.v)
  let G : global_env := {genv with v := genv.v ++ blanks}
  have sg : subglobals genv.v G.v := subglobals_add_NONE
  have sc : SUBMAP genv.c G.c := fun _ h => ⟨h,rfl⟩
  have sty : SUBMAP genv.tys G.tys := fun _ h => ⟨h,rfl⟩
  have ge : G.v = t.globals ++ blanks := by simp [G,hg]
  have large : LENGTH (t.globals ++ blanks) = c'.next.vidx := by
    have p := prev.1
    simp [LENGTH] at hfin
    simp [blanks,LENGTH,Aux.REPLICATE_eq]
    omega
  refine ⟨G,id,c,es,t',c',i,j,Classical.ofNonempty,o,rfl,flat,rfl,inc,ne,
    ⟨hc,ht,?_,⟨_,_,c'.next,_,rfl,?_,idx_prev_refl,?_,ty,ex⟩,
      ⟨?_,?_,?_⟩,?_,ge,⟨?_,href.2⟩,?_,?_⟩,?_,?_,?_,?_,ec',idx_prev_trans ⟨hp,prev⟩,
    sc,sty,sg,?_,⟨u',rfl,rfl,rfl⟩⟩
  · cases hs with
    | intro a b c d e =>
      exact .intro a (LIST_REL_sv_rel_weak ⟨b,sg,sc,sty⟩) c d (congrArg (misc.shift_seq 1) e)
  · change (match src_orac_next_cfg (some d) (some (EvalOracle u')) with
      | none => True | some cfg => c'.next = cfg.next)
    rw [ec']

  · have same : genv_allocated_idxs G = genv_allocated_idxs genv := by
      have eq (k : Nat) : (k < LENGTH G.v ∧ EL k G.v ≠ none) ↔
          (k < LENGTH genv.v ∧ EL k genv.v ≠ none) := by
        by_cases small : k < LENGTH genv.v
        · simp only [G,below small,small,show k < LENGTH (genv.v ++ blanks) from Nat.lt_of_lt_of_le small sg.1]
        · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
          change (_ < LENGTH (genv.v ++ blanks) ∧ EL _ (genv.v ++ blanks) ≠ none) ↔ _
          rw [after]
          simp only [small,false_and,iff_false,not_and,not_not]
          intro hl
          have hlt : l < LENGTH blanks := by simpa [LENGTH] using hl
          unfold blanks at *
          rw [Aux.REPLICATE_eq] at hlt ⊢
          rw [Aux.EL_eq _ _ hlt,List.getElem_replicate]
      unfold genv_allocated_idxs
      simp only [eq]
      rfl
    rw [same]
    rw [ALL_DISJOINT_CONS.2,ALL_DISJOINT_CONS.2,ALL_DISJOINT_CONS.2,
      (ALL_DISJOINT_CONS (y := EMPTY) (zs := [])).1] at dis ⊢
    have cover : UNION (idx_block c.next c'.next) (idx_final_block c'.next) = idx_final_block c.next := by
      funext p
      obtain ⟨a,b⟩ := p
      cases b <;> simp [UNION,idx_block,idx_final_block] <;> unfold idx_prev at prev <;> omega
    rw [cover]
    simp only [Aux.DISJOINT_iff,UNION] at dis ⊢
    refine ⟨?_,?_,?_,trivial⟩
    · rintro ⟨k,l⟩
      cases l <;> simp [idx_block,idx_final_block,UNION] <;> omega
    · grind
    · grind
  · refine ⟨?_,?_⟩
    · intro k
      exact toCfg (k+1)
    · intro _ k
      exact advance (k+1)
  · refine ⟨c',ec',store',?_,?_⟩
    · change _ = LENGTH (u.envs ++ [[]])
      simp [hnext,n,LENGTH]
    · intro k l
      change k < LENGTH (u.envs ++ [[]]) ∧ l < LENGTH (EL k (u.envs ++ [[]])) → _
      rintro ⟨hk,hl⟩
      have small : k < LENGTH u.envs := by
        apply Classical.byContradiction
        intro bad
        have eq : k = LENGTH u.envs := by simp [LENGTH] at *; omega
        rw [eq,show EL (LENGTH u.envs) (u.envs ++ [[]]) = [] from after u.envs [[]] 0] at hl
        contradiction
      rw [below small] at hl
      obtain ⟨a,b,ha,hb,hc,hd⟩ := all _ _ ⟨small,hl⟩
      refine ⟨a,b,sub_iff.mp sub _ _ ha,hb,?_,?_⟩
      · simpa only [u',evalSem.add_env_generation,below small] using global_env_inv_weak _ _ _ _ G ⟨hc,sc,sty,sg⟩
      · simpa only [u',evalSem.add_env_generation,below small] using hd
  · simp [src_orac_gen_inv,evalSem.add_env_generation,LENGTH]
  · exact ⟨f,hcustom,fun k => comp (k+1)⟩
  · have h := href.1
    change TAKE 1 (t.globals ++ blanks) = _
    cases eq : t.globals <;> simp [eq,TAKE] at h ⊢
    exact h
  · intro a ha
    rw [Aux.domain_iff] at ha
    simp [Aux.lookup_LN] at ha
  · change fin_idx_match (LENGTH (t.globals ++ blanks)) c'.next (src_orac_next_cfg (some d) (some (EvalOracle u')))
    rw [ec',large]
    rfl
  · simp [env_gen_rel,n,evalSem.add_env_generation,LENGTH,show EL u.envs.length (u.envs ++ [[]]) = [] from after u.envs [[]] 0]
  · generalize hdec : compile_decs _ _ _ _ _ _ = pack
    obtain ⟨n,i,m,gen,ds'⟩ := pack
    have hg' := compile_decs_generation _ _ _ _ _ _ _ _ _ _ _ hdec
    have genok := (compile_decs_env_gen_inv _ _ _ _ _ _ _ _ _ _ _ ⟨hdec,by
      intro k hk
      rw [Aux.domain_iff] at hk
      simp [Aux.lookup_LN] at hk⟩).1
    change env_gen_future_rel (some d) gen (some (EvalOracle u'))
    unfold env_gen_future_rel
    rw [ec']
    rw [inc_compile_prog] at inc
    simp only [hdec,Prod.mk.injEq] at inc
    rw [← inc.1]
    simp only [hg',Aux.lookup_insert_same,Option.some.injEq]
    exact ⟨_,rfl,(fresh _ genok).2⟩
  · rw [hmap]
    exact global_env_inv_weak _ _ _ _ _ ⟨hge,sc,sty,sg⟩
  · rw [hmap]
    exact hdom
  · unfold orac_config_envs_subspt
    rw [ec]
    change OPTREL _ _ (src_orac_next_cfg (some d) (some (EvalOracle u')))
    rw [ec']
    exact sub

/- HOL4: invariant interp g gen' genv (x, end_idx1, idx_block idx end_idx ∪ other) st st' ∧
  invariant interp g gen prev_genv (idx, end_idx, other) prev_st prev_st' ∧
  orac_forward_rel interp begin_eval_state st.eval_state ∧
  idx_prev end_idx end_idx1 ∧
  orac_config_envs_subspt interp prev_st.eval_state begin_eval_state ∧
  (case prev_st.eval_state of SOME (EvalOracle s) =>
    ?s'. begin_eval_state = SOME (EvalOracle s') ∧
    s'.envs = (add_env_generation s).envs ∧
    s'.generation = (add_env_generation s).generation
    | _ => F
  )
  ⇒
  invariant interp g gen genv (idx, end_idx, other) (st with
        eval_state := reset_env_generation prev_st.eval_state st.eval_state)
    st' ∧
  orac_forward_rel interp prev_st.eval_state
    (reset_env_generation prev_st.eval_state st.eval_state) ∧
  (env_gen_rel gen prev_st.eval_state ⇒
    env_gen_rel gen (reset_env_generation prev_st.eval_state st.eval_state)) -/
theorem invariant_end_eval {κ φ ψ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen gen' : environment_generation_store} {genv prev_genv : global_env}
    {x idx end_idx end_idx1 : next_indices} {other : set (Nat × idx_types)} {st : evalSem.state φ}
    {st' : flatSem.state κ φ} {prev_st : evalSem.state ψ} {prev_st' : flatSem.state κ ψ}
    {begin_eval_state : Option eval_state} :
    invariant interp g gen' genv (x, end_idx1, UNION (idx_block idx end_idx) other) st st' ∧
      invariant interp g gen prev_genv (idx, end_idx, other) prev_st prev_st' ∧
      orac_forward_rel interp begin_eval_state st.eval_state ∧ idx_prev end_idx end_idx1 ∧
      orac_config_envs_subspt interp prev_st.eval_state begin_eval_state ∧
      (match prev_st.eval_state with
        | some (EvalOracle s) =>
          ∃ s', begin_eval_state = some (EvalOracle s') ∧ s'.envs = (evalSem.add_env_generation s).envs ∧
            s'.generation = (evalSem.add_env_generation s).generation
        | _ => False) →
    invariant interp g gen genv (idx, end_idx, other)
        { st with eval_state := evalSem.reset_env_generation prev_st.eval_state st.eval_state } st' ∧
      orac_forward_rel interp prev_st.eval_state
        (evalSem.reset_env_generation prev_st.eval_state st.eval_state) ∧
      (env_gen_rel gen prev_st.eval_state →
        env_gen_rel gen (evalSem.reset_env_generation prev_st.eval_state st.eval_state)) := by
  rintro ⟨⟨hc,ht,hs,hi,⟨step,envs,_⟩,rel,hg,hr,_,hf⟩,
    ⟨_,_,_,old,⟨_,_,prev⟩,_,_,_,inv,_⟩,⟨hsub,call⟩,hidx,hpre,ha⟩
  obtain ⟨p,hp⟩ : ∃ p, prev_st.eval_state = some (EvalOracle p) := by
    cases e : prev_st.eval_state with
    | none => rw [e] at ha; contradiction
    | some s => rw [e] at ha; cases s <;> first | contradiction | exact ⟨_,rfl⟩
  rw [hp] at prev hpre ha ⊢
  obtain ⟨b,rfl,hen,hge⟩ := ha
  obtain ⟨u,hu,_,hl,hu'⟩ := call
  rw [hu] at step envs rel hi hf hsub ⊢
  change p.generation < LENGTH p.envs at prev
  change b.envs = p.envs ++ [[]] at hen
  change b.generation = LENGTH p.envs at hge
  rw [hge] at hu'
  rw [hen] at hl hu'
  have bound : LENGTH p.envs ≤ LENGTH u.envs := by simp [LENGTH] at hl ⊢; omega
  have same (i) (hi : i < LENGTH p.envs) : EL i u.envs = EL i p.envs :=
    (hu' i hi).trans (below hi _)
  rw [evalSem.reset_env_generation]
  refine ⟨⟨hc,ht,?_,?_,⟨?_,?_,Nat.lt_of_lt_of_le prev bound⟩,?_,hg,hr,inv,?_⟩,
    ⟨?_,⟨_,rfl,rfl,bound,fun i hi => same i (Nat.lt_trans hi prev)⟩⟩,?_⟩
  · cases hs with
    | intro a b c d e => exact .intro a b c d e
  · obtain ⟨a,c,fin,o,e,hf',hp',d,t,x'⟩ := hi
    cases e
    obtain ⟨a,c,fin',o,e,_,_,d',_⟩ := old
    cases e
    refine ⟨idx,end_idx,fin,other,rfl,hf',idx_prev_trans ⟨hidx,hp'⟩,?_,t,x'⟩
    have dis1 : DISJOINT (idx_block idx end_idx) other := d' 0 2 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    have dis2 : DISJOINT (idx_final_block fin) (UNION (idx_block idx end_idx) other) :=
      d 1 2 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    have dis3 : DISJOINT (idx_final_block fin) (genv_allocated_idxs genv) :=
      d 1 3 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    have dis4 : DISJOINT (UNION (idx_block idx end_idx) other) (genv_allocated_idxs genv) :=
      d 2 3 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    have apart (A B : set (Nat × idx_types)) (h : DISJOINT A B) (z) (a : A z) (b : B z) : False :=
      Eq.mp (congrFun h z) ⟨a,b⟩
    rw [ALL_DISJOINT_CONS.2,ALL_DISJOINT_CONS.2,ALL_DISJOINT_CONS.2,
      (ALL_DISJOINT_CONS (y := EMPTY) (zs := [])).1]
    refine ⟨?_,?_,?_,trivial⟩
    · funext z
      apply propext
      exact iff_of_false (fun h => apart _ _ dis2 z h.2 (.inl h.1)) id
    · funext z
      apply propext
      refine iff_of_false ?_ id
      rintro ⟨a|a,b⟩
      · exact apart _ _ dis1 z a b
      · exact apart _ _ dis2 z a (.inr b)
    · funext z
      apply propext
      refine iff_of_false ?_ id
      rintro ⟨(a|a)|a,b⟩
      · exact apart _ _ dis4 z (.inl a) b
      · exact apart _ _ dis3 z a b
      · exact apart _ _ dis4 z (.inr a) b
  · cases interp <;> exact step
  · exact envs
  · cases interp <;> exact rel
  · change fin_idx_match _ end_idx (src_orac_next_cfg interp (some (EvalOracle u)))
    unfold fin_idx_match at hf ⊢
    split at hf <;> simp_all only
    exact Nat.le_trans hidx.1 hf
  · exact orac_config_envs_subspt_trans ⟨hpre,hsub⟩
  · rintro ⟨h,_,e⟩
    exact ⟨h,Nat.lt_of_lt_of_le prev bound,by simpa only [same _ prev] using e⟩

/- HOL4: ! ctors ns spt tag_list.
  alloc_tags1 ctors = (ns, spt, tag_list) ∧
  ALL_DISTINCT (MAP FST ctors) ==>
  ? cn_tags.
  ns = alist_to_ns (MAP (\ (cn, tag, arity). (cn, tag)) cn_tags) ∧
  set (MAP (\(tag,arity). (tag,if arity = 0 then 0 else 1))
    (MAP SND cn_tags)) = {(tag, cls) |
    ∃max. lookup cls spt = SOME max ∧ tag < max} ∧
  tag_list = MAP SND cn_tags ∧
  ALL_DISTINCT tag_list ∧
  LIST_REL (\ (cn, ts) (cn', _, arity). cn = cn' ∧ arity = LENGTH ts)
    ctors cn_tags ∧
  MAP FST ctors = MAP FST cn_tags -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat sptree

def arity_class (a : Nat) : Nat := if a = 0 then 0 else 1

theorem tag_bound {tags : List (Nat × Nat)} {tree : spt Nat}
    (cov : LIST_TO_SET (MAP (fun p => (p.1,arity_class p.2)) tags) =
      (fun p => ∃ i c, (i,c) = p ∧ ∃ n, sptree.lookup c tree = some n ∧ i < n))
    {a b : Nat} (h : (a,b) ∈ tags) : a < (lookup_inc (arity_class b) tree).1 := by
  have hm : LIST_TO_SET (MAP (fun p => (p.1,arity_class p.2)) tags) (a,arity_class b) :=
    List.mem_map.mpr ⟨_,h,rfl⟩
  rw [cov] at hm
  obtain ⟨_,_,he,n,hn,hl⟩ := hm
  cases he
  simpa [lookup_inc,hn] using hl

theorem tag_next {tags : List (Nat × Nat)} {tree : spt Nat}
    (cov : LIST_TO_SET (MAP (fun p => (p.1,arity_class p.2)) tags) =
      (fun p => ∃ i c, (i,c) = p ∧ ∃ n, sptree.lookup c tree = some n ∧ i < n)) (b : Nat) :
    LIST_TO_SET (MAP (fun p => (p.1,arity_class p.2)) (((lookup_inc (arity_class b) tree).1,b)::tags)) =
      (fun p => ∃ i c, (i,c) = p ∧ ∃ n,
        sptree.lookup c (lookup_inc (arity_class b) tree).2 = some n ∧ i < n) := by
  funext p
  obtain ⟨a,c⟩ := p
  change ((a,c) ∈ _ :: _) = _
  rw [List.mem_cons]
  change (_ ∨ LIST_TO_SET (MAP (fun p => (p.1,arity_class p.2)) tags) (a,c)) = _
  rw [cov]
  simp only [Prod.mk.injEq,and_assoc]
  by_cases hc : c = arity_class b
  · subst c
    cases he : sptree.lookup (arity_class b) tree <;>
      simp [lookup_inc,he,Aux.lookup_insert] <;> omega
  · cases he : sptree.lookup (arity_class b) tree <;>
      simp [lookup_inc,he,Aux.lookup_insert,hc]

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem alloc_tags1_imp {μ β γ : Type} :
    ∀ (ctors : List (β × List γ)) (ns : «namespace» μ β Nat) (spt : spt Nat) (tag_list : List (Nat × Nat)),
      alloc_tags1 ctors = (ns, spt, tag_list) ∧ ALL_DISTINCT (MAP Prod.fst ctors) →
      ∃ cn_tags : List (β × Nat × Nat),
        ns = alist_to_ns (MAP (fun (cn, tag, _) => (cn, tag)) cn_tags) ∧
        LIST_TO_SET (MAP (fun ((tag, arity) : Nat × Nat) => (tag, if arity = 0 then 0 else 1))
            (MAP Prod.snd cn_tags)) =
          (fun p : Nat × Nat => ∃ tag cls, (tag, cls) = p ∧
            ∃ max, sptree.lookup cls spt = some max ∧ tag < max) ∧
        tag_list = MAP Prod.snd cn_tags ∧ ALL_DISTINCT tag_list ∧
        LIST_REL (fun ((cn, ts) : β × List γ) ((cn', _, arity) : β × Nat × Nat) =>
          cn = cn' ∧ arity = LENGTH ts) ctors cn_tags ∧
        MAP Prod.fst ctors = MAP Prod.fst cn_tags := by
  intro cs
  induction cs with
  | nil =>
    rintro ns tree tags ⟨he,_⟩
    simp [alloc_tags1] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact ⟨[],rfl,by funext p; simp [LIST_TO_SET,MAP,Aux.lookup_LN],rfl,by simp [Aux.ALL_DISTINCT_iff],trivial,rfl⟩
  | cons a cs ih =>
    obtain ⟨cn,ts⟩ := a
    rintro ns tree tags ⟨he,hd⟩
    obtain ⟨ns',tree',tags',hr⟩ : ∃ (u : «namespace» μ β Nat), ∃ v w, alloc_tags1 cs = (u,v,w) :=
      ⟨_,_,_,rfl⟩
    simp only [alloc_tags1,hr,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    have hd' : ALL_DISTINCT (MAP Prod.fst cs) := by
      simp [MAP,Aux.ALL_DISTINCT_iff] at hd ⊢
      exact hd.2
    obtain ⟨xs,hns,hcov,ht,had,hrel,hmap⟩ := ih _ _ _ ⟨hr,hd'⟩
    subst ns' tags'
    let n := (lookup_inc (arity_class (LENGTH ts)) tree').1
    refine ⟨(cn,n,LENGTH ts)::xs,rfl,tag_next hcov _,rfl,?_,⟨⟨rfl,rfl⟩,hrel⟩,?_⟩
    · rw [Aux.ALL_DISTINCT_iff,List.nodup_cons]
      exact ⟨fun h => Nat.lt_irrefl n (tag_bound hcov h),(Aux.ALL_DISTINCT_iff _).mp had⟩
    · unfold MAP at *
      simp only [List.map_cons,hmap]

/- HOL4: !ctors ns spt tags.
    alloc_tags1 ctors = (ns,spt,tags) ∧ ALL_DISTINCT (MAP FST ctors) ⇒
    !i j. i < j ∧ j < LENGTH tags ∧
      (SND (EL i tags) = 0 ⇔ SND (EL j tags) = 0) ⇒
      FST (EL j tags) < FST (EL i tags) -/
theorem alloc_tags1_order {μ β γ : Type} :
    ∀ (ctors : List (β × List γ)) (ns : «namespace» μ β Nat) (spt : spt Nat) (tags : List (Nat × Nat)),
      alloc_tags1 ctors = (ns, spt, tags) ∧ ALL_DISTINCT (MAP Prod.fst ctors) →
      ∀ i j, i < j ∧ j < LENGTH tags ∧ ((EL i tags).2 = 0 ↔ (EL j tags).2 = 0) →
        (EL j tags).1 < (EL i tags).1 := by
  intro cs
  induction cs with
  | nil =>
    rintro ns tree tags ⟨he,_⟩
    simp [alloc_tags1] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simp [LENGTH]
  | cons a cs ih =>
    obtain ⟨cn,ts⟩ := a
    rintro ns tree tags ⟨he,hd⟩
    obtain ⟨ns',tree',tags',hr⟩ : ∃ (u : «namespace» μ β Nat), ∃ v w, alloc_tags1 cs = (u,v,w) :=
      ⟨_,_,_,rfl⟩
    simp only [alloc_tags1,hr,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    have hd' : ALL_DISTINCT (MAP Prod.fst cs) := by
      simp [MAP,Aux.ALL_DISTINCT_iff] at hd ⊢
      exact hd.2
    rintro i j ⟨hij,hj,hcls⟩
    cases j with
    | zero => omega
    | succ j =>
      have hj' := Nat.lt_of_succ_lt_succ hj
      cases i with
      | succ i => exact ih _ _ _ ⟨hr,hd'⟩ i j ⟨Nat.lt_of_succ_lt_succ hij,hj',hcls⟩
      | zero =>
        obtain ⟨xs,_,cov,ht,_⟩ := alloc_tags1_imp cs _ _ _ ⟨hr,hd'⟩
        rw [← ht] at cov
        change LENGTH ts = 0 ↔ (EL j tags').2 = 0 at hcls
        have mem : ((EL j tags').1,(EL j tags').2) ∈ tags' := by
          rw [Aux.EL_eq _ _ hj']
          exact List.getElem_mem _
        have h := tag_bound cov mem
        rw [show arity_class (EL j tags').2 = arity_class (LENGTH ts) from by simp [arity_class,hcls]] at h
        exact h

/- HOL4: (!x. MEM x xs ==> FST (f x) = FST x) ==>
  ALOOKUP (MAP f xs) x = OPTION_MAP (\y. SND (f (x, y))) (ALOOKUP xs x) -/
theorem ALOOKUP_MAP_3 {α β γ : Type} {xs : List (α × β)} {f : α × β → α × γ} {x : α} :
    (∀ x, MEM x xs → (f x).1 = x.1) →
    ALOOKUP (MAP f xs) x = OPTION_MAP (fun y => (f (x, y)).2) (ALOOKUP xs x) := by
  intro h
  induction xs with
  | nil => simp [ALOOKUP,MAP,OPTION_MAP]
  | cons a xs ih =>
    obtain ⟨k,b⟩ := a
    have he := h (k,b) (by simp [MEM])
    specialize ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    cases e : f (k,b) with
    | mk j c =>
      simp [e] at he
      subst j
      by_cases hk : k = x
      · subst k; simp [MAP,ALOOKUP,e,OPTION_MAP]
      · simpa [MAP,ALOOKUP,e,hk] using ih

/- HOL4: alloc_tags idx.tidx (ctors : (mlstring # ast_t list) list) = (ns, cids) ∧
  invariant interp g gen genv (idx, end_idx, os) st st' ∧
  global_env_inv genv comp_map {} env ∧
  ALL_DISTINCT (MAP FST ctors) ∧
  idx.tidx + 1 <= end_idx.tidx
  ⇒
  ?genv'.
  genv.c ⊑ genv'.c ∧
  genv.tys ⊑ genv'.tys ∧
  genv'.v = genv.v ∧
  invariant interp g gen genv' (idx with tidx := idx.tidx + 1, end_idx, os)
    (st with next_type_stamp := st.next_type_stamp + 1) st' ∧
  (let build_env = <| c := alist_to_ns
        (REVERSE (build_constrs st.next_type_stamp ctors)); v := nsEmpty |> in
   global_env_inv genv' <| c := ns; v := nsEmpty |> {} build_env ∧
   env_domain_eq <|c := ns; v := nsEmpty|> build_env) -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat «namespace»

theorem row_map {α β : Type} (n : Nat) (key : Nat → α) (val : Nat → β)
    (inj : ∀ i j, i < n → j < n → key i = key j → i = j) :
    ∃ m : fmap α β, ∀ k v, FLOOKUP m k = some v ↔ ∃ i, i < n ∧ k = key i ∧ v = val i := by
  classical
  let P := fun k i => i < n ∧ k = key i
  let f := fun k => if h : ∃ i, P k i then some (val h.choose) else none
  have fin : ∃ l : List α, ∀ x, (f x).isSome → x ∈ l := by
    refine ⟨(List.range n).map key,?_⟩
    intro k h
    unfold f at h
    split at h
    · rename_i h'
      obtain ⟨i,hi,rfl⟩ := h'
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    · contradiction
  refine ⟨⟨f,fin⟩,?_⟩
  intro k v
  change f k = some v ↔ _
  unfold f
  split
  · rename_i h
    obtain ⟨hi,hk⟩ := h.choose_spec
    constructor
    · intro hv
      exact ⟨_,hi,hk,(Option.some.inj hv).symm⟩
    · rintro ⟨j,hj,hk',rfl⟩
      rw [inj _ _ hi hj (hk.symm.trans hk')]
  · rename_i h
    exact iff_of_false (by simp) (fun ⟨j,hj,hk,_⟩ => h ⟨j,hj,hk⟩)

theorem ran {α β : Type} [Nonempty β] {m : fmap α β} {b : β} :
    b ∈ FRANGE m ↔ ∃ k, FLOOKUP m k = some b := by
  change (∃ k, FDOM m k ∧ FAPPLY m k = b) ↔ _
  apply exists_congr
  intro k
  cases e : m.look k <;> simp [FDOM,FAPPLY,FLOOKUP,e]

theorem list_ns {α β γ δ : Type} {R : id α β → γ → δ → Prop} {xs : List (β × γ)}
    {ys : List (β × δ)}
    (h : LIST_REL (fun x y => x.1 = y.1 ∧ R (.Short x.1) x.2 y.2) xs ys) :
    nsAll2 R (alist_to_ns xs) (alist_to_ns ys) := by
  have he (l : List (β × γ)) : (alist_to_ns l : «namespace» α β γ) = nsBindList l nsEmpty := by
    rw [← namespaceProps.nsAppend_to_nsBindList]
    simp [nsAppend,alist_to_ns,nsEmpty]
  have he' (l : List (β × δ)) : (alist_to_ns l : «namespace» α β δ) = nsBindList l nsEmpty := by
    rw [← namespaceProps.nsAppend_to_nsBindList]
    simp [nsAppend,alist_to_ns,nsEmpty]
  rw [he,he']
  apply namespaceProps.nsAll2_nsBindList
  refine ⟨h,⟨?_,?_⟩,?_,?_⟩
  · simp [namespaceProps.nsLookup_nsEmpty]
  · rintro (_|_) <;> simp [nsLookupMod,nsEmpty,ALOOKUP]
  · simp [namespaceProps.nsLookup_nsEmpty]
  · rintro (_|_) <;> simp [nsLookupMod,nsEmpty,ALOOKUP]

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

set_option maxHeartbeats 2500000 in
theorem alloc_tags_invariant {κ φ : Type} [Nonempty κ]
    {idx end_idx : next_indices} {ctors : List (mlstring × List ast.ast_t)}
    {ns : «namespace» modN ast.conN (ctor_id × flatLang.type_group_id)} {cids : spt Nat}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env} {os : set (Nat × idx_types)}
    {st : evalSem.state φ} {st' : flatSem.state κ φ} {comp_map : environment}
    {env : sem_env semanticPrimitives.v} :
    alloc_tags idx.tidx ctors = (ns, cids) ∧ invariant interp g gen genv (idx, end_idx, os) st st' ∧
      global_env_inv genv comp_map EMPTY env ∧ ALL_DISTINCT (MAP Prod.fst ctors) ∧
      idx.tidx + 1 ≤ end_idx.tidx →
    ∃ genv' : global_env,
      SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧ genv'.v = genv.v ∧
      invariant interp g gen genv' ({ idx with tidx := idx.tidx + 1 }, end_idx, os)
        { st with next_type_stamp := st.next_type_stamp + 1 } st' ∧
      (let build_env : sem_env semanticPrimitives.v :=
          { c := alist_to_ns (REVERSE (semanticPrimitives.build_constrs st.next_type_stamp ctors))
            v := nsEmpty };
        global_env_inv genv' { c := ns, v := nsEmpty } EMPTY build_env ∧
        env_domain_eq { c := ns, v := nsEmpty } build_env) := by
  rintro ⟨ha,⟨hc,ht,hs,hi,ho,hr,hg,href,hgen,hfin⟩,_,hd,hbound⟩
  unfold alloc_tags at ha
  generalize he : alloc_tags1 (μ := modN) (REVERSE ctors) = pack at ha
  obtain ⟨base,tree,tags⟩ := pack
  cases ha
  have dr : ALL_DISTINCT (MAP Prod.fst (REVERSE ctors)) := by
    rw [Aux.ALL_DISTINCT_iff,MAP,REVERSE,List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr ((Aux.ALL_DISTINCT_iff _).mp hd)
  have order := alloc_tags1_order _ _ _ _ ⟨he,dr⟩
  obtain ⟨cs,hbase,_,htags,_,hl,_⟩ := alloc_tags1_imp _ _ _ _ ⟨he,dr⟩
  subst base
  let N := LENGTH tags
  let key := fun i => (((EL i tags).1,some idx.tidx),(EL i tags).2)
  let stampAt := fun i => TypeStamp (EL i cs).1 st.next_type_stamp (N-1-i)
  have inj (i j) (hi : i < N) (hj : j < N) (h : key i = key j) : i = j := by
    simp [key] at h
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have ord := order i j ⟨lt,hj,by rw [h.2]⟩
      omega
    · exact eq
    · have ord := order j i ⟨gt,hi,by rw [h.2]⟩
      omega
  obtain ⟨ext,look⟩ := row_map N key stampAt inj
  let ty := FUPDATE FEMPTY (idx.tidx,REVERSE tags)
  let G : global_env := {genv with c := FUNION genv.c ext, tys := FUNION genv.tys ty}
  obtain ⟨a,b,fin,o,e,hf,hp,dis,tyfresh,exfresh⟩ := hi
  cases e
  have fresh : ¬genv_allocated_idxs genv (idx.tidx,Idx_Type) := by
    intro hm
    have d := dis 0 3 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    exact Eq.mp (congrFun d (idx.tidx,Idx_Type))
      ⟨Or.inl (Or.inr ⟨_,rfl,Nat.le_refl _,hbound⟩),hm⟩
  have free (cn ar) : genv.c.look ((cn,some idx.tidx),ar) = none := by
    cases eq : genv.c.look ((cn,some idx.tidx),ar) with
    | none => rfl
    | some s => exact (fresh (.inl (.inl (.inr ⟨_,rfl,cn,ar,show FDOM genv.c _ by simp [FDOM,eq]⟩)))).elim
  have empty : genv.tys.look idx.tidx = none := by
    cases eq : genv.tys.look idx.tidx with
    | none => rfl
    | some s => exact (fresh (.inl (.inr ⟨_,rfl,show FDOM genv.tys _ by simp [FDOM,eq]⟩))).elim
  have subc : SUBMAP genv.c G.c := by
    rw [submap]
    intro k v h
    unfold FLOOKUP at h
    simp [G,FLOOKUP,FUNION,h]
  have subt : SUBMAP genv.tys G.tys := by
    rw [submap]
    intro k v h
    unfold FLOOKUP at h
    simp [G,FLOOKUP,FUNION,h]
  have lext (i) (h : i < N) : FLOOKUP G.c (key i) = some (stampAt i) := by
    have eq := (look _ _).mpr ⟨i,h,rfl,rfl⟩
    simpa [G,FLOOKUP,FUNION,key,free] using eq
  have lty : FLOOKUP G.tys idx.tidx = some (REVERSE tags) := by
    simp [G,ty,FLOOKUP,FUNION,FUPDATE,empty]
  have alt (k v) (h : FLOOKUP G.c k = some v) :
      FLOOKUP genv.c k = some v ∨ ∃ i, i < N ∧ k = key i ∧ v = stampAt i := by
    rw [← look]
    simp only [G,FLOOKUP,FUNION] at h ⊢
    split at h <;> simp_all only <;> grind
  refine ⟨G,subc,subt,rfl,⟨?_,?_,?_,⟨_,_,fin,_,rfl,hf,hp,?_,?_,?_⟩,
    src_orac_invs_weak ⟨ho,subc,subt,subglobals_refl _⟩,hr,hg,href,hgen,hfin⟩,?_⟩
  · refine genv_c_ok_extend ⟨hc,?_,?_⟩
    · rintro u v t l m a b s p q ⟨h1,h2,cls⟩
      obtain ⟨i,hi,e1,e2⟩ := (look _ _).mp h1
      obtain ⟨j,hj,e3,e4⟩ := (look _ _).mp h2
      simp [key,stampAt] at e1 e2 e3 e4
      have eq : (EL i tags).2 = 0 ↔ (EL j tags).2 = 0 := by rwa [← e1.2,← e3.2]
      rcases Nat.lt_trichotomy i j with h|rfl|h
      · have ord := order i j ⟨h,hj,eq⟩
        rw [e1.1.1,e3.1.1,e2.2.2,e4.2.2]
        simp [compare_int]
        split <;> split <;> omega
      · simp_all only [compare_int] <;> grind
      · have ord := order j i ⟨h,hi,eq.symm⟩
        rw [e1.1.1,e3.1.1,e2.2.2,e4.2.2]
        simp [compare_int]
        split <;> split <;> omega
    · intro a l s h
      obtain ⟨i,hi,e1,rfl⟩ := (look _ _).mp h
      simp only [key,Prod.mk.injEq] at e1
      obtain ⟨rfl,rfl⟩ := e1
      refine ⟨by simp [stampAt,semanticPrimitives.same_type],?_,?_⟩
      · intro b m t h'
        obtain ⟨j,hj,e2,rfl⟩ := (look _ _).mp h'
        simp only [key,Prod.mk.injEq] at e2
        obtain ⟨rfl,rfl⟩ := e2
        refine ⟨by simp [stampAt,semanticPrimitives.same_type,flatSem.ctor_same_type],?_⟩
        intro eq
        simp [stampAt] at eq
        have : i = j := by omega
        rw [this]
        exact ⟨rfl,rfl⟩
      · rintro ⟨c,t⟩ ar s hs
        have no (a p) : s ≠ TypeStamp a st.next_type_stamp p := by
          rintro rfl
          exact tyfresh _ _ _ (Nat.le_refl _) (ran.mpr ⟨_,hs⟩)
        refine ⟨Ne.symm (no _ _),?_,?_⟩
        · intro _ eq
          change some idx.tidx = t at eq
          subst t
          unfold FLOOKUP at hs
          rw [free] at hs
          contradiction
        · intro a b n p q eq
          cases eq
          exact no _ _
  · intro c t ar h
    change (G.c.look ((c,some t),ar)).isSome = true at h
    cases eq : G.c.look ((c,some t),ar) with
    | none => simp [eq] at h
    | some v =>
      rcases alt _ _ eq with h|⟨i,hi,ek,_⟩
      · unfold FLOOKUP at h
        obtain ⟨xs,he,hm⟩ := ht c t ar (show FDOM genv.c _ by simp [FDOM,h])
        exact ⟨xs,(submap.mp subt) _ _ he,hm⟩
      · simp [key] at ek
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ek
        refine ⟨_,lty,?_⟩
        rw [Aux.EL_eq i _ hi]
        exact List.mem_reverse.mpr (List.getElem_mem _)
  · cases hs with
    | intro a b c d e => exact .intro a (LIST_REL_sv_rel_weak ⟨b,subglobals_refl _,subc,subt⟩) c d e
  · let mv : set (Nat × idx_types) := fun p => p = (idx.tidx,Idx_Type)
    have sub : SUBSET mv (idx_block idx end_idx) := by
      intro p h
      change p = _ at h
      subst p
      exact .inl (.inr ⟨_,rfl,Nat.le_refl _,hbound⟩)
    have hm := ALL_DISJOINT_MOVE 0 3 mv _ _ ⟨dis,rfl,sub,by simp [LENGTH],by simp [LENGTH]⟩
    refine ALL_DISJOINT_SUBSETS _ _ ⟨hm,?_,fun _ h => h,fun _ h => h,?_,trivial⟩
    · rintro ⟨i,k⟩
      change idx_block _ _ _ → DIFF (idx_block idx end_idx) mv _
      cases k <;> simp [idx_block,DIFF,UNION,mv] <;> omega
    · intro p h
      change UNION (genv_allocated_idxs genv) mv p
      rcases h with ((h|⟨i,rfl,c,l,h⟩)|⟨i,rfl,h⟩)|⟨i,rfl,l,h⟩
      · exact .inl (.inl (.inl (.inl h)))
      · by_cases eq : i = idx.tidx
        · exact .inr (by simp [mv,eq])
        · refine .inl (.inl (.inl (.inr ⟨i,rfl,c,l,?_⟩)))
          change FDOM G.c _ at h
          cases e : G.c.look ((c,some i),l) with
          | none => simp [FDOM,e] at h
          | some v =>
            rcases alt _ _ e with h|⟨j,_,hj,_⟩
            · unfold FLOOKUP at h
              exact show FDOM genv.c _ by simp [FDOM,h]
            · simp [key,eq] at hj
      · by_cases eq : i = idx.tidx
        · exact .inr (by simp [mv,eq])
        · refine .inl (.inl (.inr ⟨i,rfl,?_⟩))
          change FDOM G.tys i at h
          change FDOM genv.tys i
          cases e : genv.tys.look i <;> simp [FDOM,G,FUNION,ty,FUPDATE,FEMPTY,eq,e] at h ⊢
      · refine .inl (.inr ⟨i,rfl,l,?_⟩)
        change FDOM G.c _ at h
        cases e : G.c.look ((i,none),l) with
        | none => simp [FDOM,e] at h
        | some v =>
          rcases alt _ _ e with h|⟨j,_,hj,_⟩
          · unfold FLOOKUP at h
            exact show FDOM genv.c _ by simp [FDOM,h]
          · simp [key] at hj
  · intro c t p h hm
    change st.next_type_stamp + 1 ≤ t at h
    obtain ⟨k,hk⟩ := ran.mp hm
    rcases alt _ _ hk with h'|⟨j,_,_,e⟩
    · exact tyfresh _ _ _ (by omega) (ran.mpr ⟨_,h'⟩)
    · simp [stampAt] at e
      omega
  · intro c h hm
    obtain ⟨k,hk⟩ := ran.mp hm
    rcases alt _ _ hk with h'|⟨j,_,_,e⟩
    · exact exfresh _ h (ran.mpr ⟨_,h'⟩)
    · contradiction
  · dsimp only
    rw [namespaceProps.nsMap_alist_to_ns]
    let xs := REVERSE (semanticPrimitives.build_constrs st.next_type_stamp ctors)
    let ys := MAP (fun p : mlstring × Nat × Nat => (p.1,p.2.1,some (idx.tidx,REVERSE tags))) cs
    let R := fun (_ : id modN ast.conN) (p : Nat × stamp) (q : ctor_id × flatLang.type_group_id) =>
      FLOOKUP G.c ((q.1,OPTION_MAP Prod.fst q.2),p.1) = some p.2 ∧
      ∀ t ct, q.2 = some (t,ct) → FLOOKUP G.tys t = some ct
    have eq : MAP (fun (k,v) => (k,v,some (idx.tidx,REVERSE tags)))
        (MAP (fun (k,v,_) => (k,v)) cs) = ys := by simp [MAP,ys,Function.comp_def]
    rw [eq]
    obtain ⟨hln,hels⟩ := rel_el.mp hl
    have lx : LENGTH xs = N := by
      simp [xs,N,htags,LENGTH,MAP,REVERSE,semanticPrimitives.build_constrs,Aux.MAPi_eq] at hln ⊢
      exact hln
    have ly : LENGTH ys = N := by simp [ys,N,htags,LENGTH,MAP]
    have hn : nsAll2 R (alist_to_ns xs) (alist_to_ns ys) := by
      apply list_ns
      rw [rel_el]
      refine ⟨lx.trans ly.symm,?_⟩
      intro i hi
      rw [lx] at hi
      have h1 : i < LENGTH (REVERSE ctors) := by
        rw [hln]
        simpa [N,htags,MAP,LENGTH] using hi
      have h2 := hels i h1
      have h3 := lext i hi
      have h4 : i < cs.length := by simpa [N,htags,LENGTH,MAP] using hi
      have h5 : i < ctors.length := by simpa [REVERSE,LENGTH] using h1
      simp [key,stampAt,htags,MAP,Aux.EL_eq _ _ h4,Aux.EL_eq i (cs.map Prod.snd) (by simpa using h4)] at h3
      rw [Aux.EL_eq _ _ h1,Aux.EL_eq _ _ h4] at h2
      rw [Aux.EL_eq _ _ (lx.symm ▸ hi : i < LENGTH xs),Aux.EL_eq _ _ (ly.symm ▸ hi : i < LENGTH ys)]
      simp [xs,ys,semanticPrimitives.build_constrs,Aux.MAPi_eq,MAP,REVERSE,List.getElem_reverse,R,OPTION_MAP] at h2 ⊢
      have len : N = ctors.length := by simpa [xs,LENGTH,REVERSE,semanticPrimitives.build_constrs,Aux.MAPi_eq] using lx.symm
      rw [len] at h3
      exact ⟨h2.1,by rw [← h2.2, h2.1]; exact h3,by intros; exact lty⟩
    constructor
    · rw [v_rel_global_eqn]
      refine ⟨by simp [namespaceProps.nsLookup_nsEmpty],?_⟩
      intro i l s hi
      obtain ⟨⟨c,t⟩,he,hr⟩ := hn.1.1 _ _ hi
      exact ⟨c,t,he,hr⟩
    · refine ⟨?_,?_,?_,?_⟩
      · funext k
        simp [nsDom,namespaceProps.nsLookup_nsEmpty]
      · funext k
        cases k <;> simp [nsDomMod,nsEmpty,nsLookupMod,ALOOKUP]
      · funext i
        apply propext
        constructor
        · rintro ⟨a,ha⟩
          obtain ⟨b,hb,_⟩ := hn.2.1 _ _ ha
          exact ⟨b,hb⟩
        · rintro ⟨a,ha⟩
          obtain ⟨b,hb,_⟩ := hn.1.1 _ _ ha
          exact ⟨b,hb⟩
      · simp [namespaceProps.nsDomMod_alist_to_ns]

/- HOL4: !l ns ns'.
   nsAppend (FOLDL (λns (l,cids). nsAppend l ns) ns' l) ns
   =
   FOLDL (λns (l,cids). nsAppend l ns) (nsAppend ns' ns) l -/
theorem nsAppend_foldl' {μ ν α γ : Type} :
    ∀ (l : List («namespace» μ ν α × γ)) (ns ns' : «namespace» μ ν α),
      nsAppend (FOLDL (fun ns ((l, _) : «namespace» μ ν α × γ) => nsAppend l ns) ns' l) ns =
        FOLDL (fun ns ((l, _) : «namespace» μ ν α × γ) => nsAppend l ns) (nsAppend ns' ns) l := by
  intro l ns ns'
  induction l generalizing ns' <;> simp_all [FOLDL,← namespaceProps.nsAppend_assoc]

/- HOL4: !l ns.
   FOLDL (λns (l,cids). nsAppend l ns) ns l
   =
   nsAppend (FOLDL (λns (l,cids). nsAppend l ns) nsEmpty l) ns -/
theorem nsAppend_foldl {μ ν α γ : Type} :
    ∀ (l : List («namespace» μ ν α × γ)) (ns : «namespace» μ ν α),
      FOLDL (fun ns ((l, _) : «namespace» μ ν α × γ) => nsAppend l ns) ns l =
        nsAppend (FOLDL (fun ns ((l, _) : «namespace» μ ν α × γ) => nsAppend l ns) nsEmpty l) ns := by
  intro l ns
  rw [nsAppend_foldl', (namespaceProps.nsAppend_nsEmpty ns).2]

/- HOL4: !idx tdefs. nsDomMod (build_tdefs idx tdefs) = {[]} -/
theorem build_tdefs_no_mod :
    ∀ (idx : Nat) (tdefs : List (List ast.tvarN × mlstring × List (mlstring × List ast.ast_t))),
      nsDomMod (semanticPrimitives.build_tdefs idx tdefs) = INSERT [] EMPTY := by
  intro idx ds
  suffices ∃ xs, semanticPrimitives.build_tdefs idx ds = alist_to_ns xs by
    obtain ⟨xs,he⟩ := this; rw [he,namespaceProps.nsDomMod_alist_to_ns]
  induction ds generalizing idx with
  | nil => exact ⟨[],rfl⟩
  | cons a ds ih =>
    obtain ⟨v,n,c⟩ := a
    obtain ⟨xs,h⟩ := ih (idx+1)
    rw [semanticPrimitives.build_tdefs,h]
    exact ⟨xs ++ _,rfl⟩

/- HOL4: nsLookup (nsBind n v e) nm = (if nm = Short n then SOME v else nsLookup e nm) -/
theorem nsLookup_nsBind_If {μ ν α : Type} {n : ν} {v : α} {e : «namespace» μ ν α}
    {nm : «namespace».id μ ν} :
    nsLookup (nsBind n v e) nm = (if nm = .Short n then some v else nsLookup e nm) := by
  exact namespaceProps.Aux.nsLookup_nsBind_eq _ _ _ _

/- HOL4: invariant interp g gen genv idx st st' ==> s_rel genv st st' -/
theorem invariant_IMP_s_rel {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idx : next_indices × next_indices × set (Nat × idx_types)} {st : evalSem.state φ}
    {st' : flatSem.state κ φ} :
    invariant interp g gen genv idx st st' → s_rel genv st st' := by
  exact fun h => h.2.2.1

/- HOL4: abort r <=> (case r of Rerr (Rabort a) => T
    | _ => F) -/
def abort {α β : Type} (r : result α β) : Prop :=
  match r with
  | .Rerr (.Rabort _) => True
  | _ => False

/- HOL4: (~ abort r ==> P) ==>
  ((?a. r = Rerr (Rabort a)) \/ (~ abort r /\ P)) -/
theorem not_abort_IMP_cases {α β : Type} {r : result α β} {P : Prop} :
    (¬ abort r → P) → ((∃ a, r = .Rerr (.Rabort a)) ∨ (¬ abort r ∧ P)) := by
  rcases r with _|(_|_) <;> simp [abort]

/- HOL4: abort (Rerr (Rabort a)) = T /\
  abort (Rerr (Rraise e)) = F /\
  abort (Rval v) = F -/
theorem abort_simps {α β γ δ ε ζ : Type} {a : semanticPrimitives.abort} {e : δ} {v : ε} :
    abort (.Rerr (.Rabort a) : result α β) = True ∧ abort (.Rerr (.Rraise e) : result γ δ) = False ∧
      abort (.Rval v : result ε ζ) = False := by
  exact ⟨rfl,rfl,rfl⟩

/- HOL4: ∀n env s e.
    flatSem$evaluate env s [tick_n n e] =
      case evaluate env s [e] of
      | (s1, Rval vs) =>
          if s1.clock < n then (s1 with clock := 0, Rerr (Rabort Rtimeout_error))
          else (s1 with clock := s1.clock - n, Rval vs)
      | res => res -/
theorem evaluate_tick_n {κ φ : Type} :
    ∀ (n : Nat) (env : flatSem.environment flatSem.v) (s : flatSem.state κ φ) (e : flatLang.exp),
      flatSem.evaluate env s [tick_n n e] =
        match flatSem.evaluate env s [e] with
        | (s1, .Rval vs) =>
          if s1.clock < n then ({ s1 with clock := 0 }, .Rerr (.Rabort .Rtimeout_error))
          else ({ s1 with clock := s1.clock - n }, .Rval vs)
        | res => res := by
  intro n env s e
  induction n with
  | zero =>
    rw [tick_n]
    generalize flatSem.evaluate env s [e] = r
    rcases r with ⟨u,r|r⟩ <;> simp
  | succ n ih =>
    rw [tick_n,flatSem.evaluate,ih]
    generalize flatSem.evaluate env s [e] = r
    rcases r with ⟨u,r|r⟩
    · by_cases h : u.clock < n
      · simp [h,show u.clock < n+1 by omega]
      · by_cases he : u.clock = n
        · simp [he]
        · simp [h,show ¬u.clock < n+1 by omega,show u.clock-n ≠ 0 by omega,flatSem.dec_clock,Nat.sub_sub]
    · rfl

/- HOL4: flatSem$do_app s op vs = SOME (s', r) ⇒ subglobals s.globals s'.globals -/
theorem do_app_subglobals {κ φ : Type} {s s' : flatSem.state κ φ} {op : flatLang.op}
    {vs : List flatSem.v} {r : result flatSem.v flatSem.v} :
    flatSem.do_app s op vs = some (s', r) → subglobals s.globals s'.globals := by
  have upd (g : List (Option flatSem.v)) (n : Nat) (v : flatSem.v)
      (hn : n < LENGTH g ∧ IS_NONE (EL n g)) : subglobals g (LUPDATE (some v) n g) := by
    rw [Aux.LUPDATE_eq]
    refine ⟨by simp [LENGTH],?_⟩
    rintro i ⟨hi,hv⟩
    have hne : i ≠ n := by
      rintro rfl
      cases e : EL i g <;> simp [e,IS_NONE,IS_SOME] at hn hv
    simp only [LENGTH] at hi
    rw [Aux.EL_eq _ _ hi,Aux.EL_eq _ _ (by simpa using hi),List.getElem_set_ne (Ne.symm hne)]
  exact Aux.M9PartA.prim_globals (subglobals s.globals) (subglobals_refl _) (fun _ => subglobals_add_NONE)
    (upd s.globals)

/- HOL4: (∀env (s:('c,'ffi) flatSem$state) es s' r.
     flatSem$evaluate env s es = (s',r) ⇒
     subglobals s.globals s'.globals) ∧
  (∀(s:('c,'ffi) flatSem$state) d s' r. flatSem$evaluate_dec s d = (s',r) ⇒
     subglobals s.globals s'.globals) ∧
  (∀(s:('c,'ffi) flatSem$state) ds s' r. flatSem$evaluate_decs s ds = (s',r) ⇒
     subglobals s.globals s'.globals) -/
theorem evaluate_subglobals {κ φ : Type} :
    (∀ (env : flatSem.environment flatSem.v) (s : flatSem.state κ φ) (es : List flatLang.exp)
        (s' : flatSem.state κ φ) (r : result (List flatSem.v) flatSem.v),
      flatSem.evaluate env s es = (s', r) → subglobals s.globals s'.globals) ∧
    (∀ (s : flatSem.state κ φ) (d : flatLang.exp) (s' : flatSem.state κ φ)
        (r : Option (semanticPrimitives.error_result flatSem.v)),
      flatSem.evaluate_dec s d = (s', r) → subglobals s.globals s'.globals) ∧
    (∀ (s : flatSem.state κ φ) (ds : List flatLang.exp) (s' : flatSem.state κ φ)
        (r : Option (semanticPrimitives.error_result flatSem.v)),
      flatSem.evaluate_decs s ds = (s', r) → subglobals s.globals s'.globals) := by
  suffices bound :
      (∀ env (s : flatSem.state κ φ) es, subglobals s.globals (flatSem.evaluate env s es).1.globals) ∧
      (∀ (s : flatSem.state κ φ) ds, subglobals s.globals (flatSem.evaluate_decs s ds).1.globals) ∧
      (∀ (s : flatSem.state κ φ) e, subglobals s.globals (flatSem.evaluate_dec s e).1.globals) by
    refine ⟨?_,?_,?_⟩
    · intro env s es t r h
      simpa only [h] using bound.1 env s es
    · intro s e t r h
      simpa only [h] using bound.2.2 s e
    · intro s ds t r h
      simpa only [h] using bound.2.1 s ds
  have chain (a b c : List (Option flatSem.v)) (h : subglobals a b) (k : subglobals b c) :=
    subglobals_trans a b c ⟨h,k⟩
  have fix (env : flatSem.environment flatSem.v) (s : flatSem.state κ φ) es :=
    (flatSem.fix_clock_evaluate s env es (.Con .None none []) []).1
  have fixD (s : flatSem.state κ φ) e :=
    (flatSem.fix_clock_evaluate s ⟨[]⟩ [] e []).2.1
  apply flatSem.evaluate.mutual_induct
    (fun env s es => subglobals s.globals (flatSem.evaluate env s es).1.globals)
    (fun s ds => subglobals s.globals (flatSem.evaluate_decs s ds).1.globals)
    (fun s e => subglobals s.globals (flatSem.evaluate_dec s e).1.globals)
  all_goals
    intros
    first | rw [flatSem.evaluate] | rw [flatSem.evaluate_decs] | rw [flatSem.evaluate_dec]
    try simp only [*, ↓reduceIte, flatSem.dec_clock] at *
    try exact subglobals_refl _
    try assumption
  all_goals split
  all_goals
    try simp only [fix,fixD] at *
    try simp_all only [Prod.mk.injEq, result.Rval.injEq, result.Rerr.injEq,
      semanticPrimitives.error_result.Rraise.injEq, ↓reduceIte, ↓reduceDIte, reduceCtorEq]
    try exact subglobals_refl _
    try assumption
    try simp [MAP,List.attach_map_val (f := @Prod.fst varN (varN × flatLang.exp))] at *
    try contradiction
    try assumption
    try exact chain _ _ _ (by assumption) (by assumption)
    try exact chain _ _ _ (by assumption) (do_app_subglobals (by assumption))
    try grind only [flatSem.dec_clock]

/- HOL4: i < LENGTH s.globals ∧
  EL i s.globals =
    SOME (Closure cenv x (Fun tr y (App t3 fop [Var_local t4 x; Var_local t5 y]))) ∧
  x ≠ y ∧ fop ≠ Src Opapp ∧ fop ≠ Src Eval ∧ fop ≠ Src (ThunkOp ForceThunk) ⇒
  flatSem$evaluate env s [App t0 fop [tick_n 2 e1; e2]] =
  evaluate env s
    [App t1 (Src Opapp) [App t2 (Src Opapp) [App t6 (GlobalVarLookup i) []; e1]; e2]] -/
theorem evaluate_inline_Prim2 {κ φ : Type} {i : Nat} {s : flatSem.state κ φ}
    {cenv env : flatSem.environment flatSem.v} {tr x y : varN} {t0 t1 t2 t3 t4 t5 t6 : backend_common.tra}
    {fop : flatLang.op} {e1 e2 : flatLang.exp} :
    i < LENGTH s.globals ∧
      EL i s.globals = some (.Closure cenv x (.Fun tr y (.App t3 fop [.Var_local t4 x, .Var_local t5 y]))) ∧
      x ≠ y ∧ fop ≠ .Src .Opapp ∧ fop ≠ .Src .Eval ∧ fop ≠ .Src (.ThunkOp .ForceThunk) →
    flatSem.evaluate env s [.App t0 fop [tick_n 2 e1, e2]] =
      flatSem.evaluate env s
        [.App t1 (.Src .Opapp) [.App t2 (.Src .Opapp) [.App t6 (.GlobalVarLookup i) [], e1], e2]] := by
  rintro ⟨hi,hg,hd,h1,h2,h3⟩
  have hy := Ne.symm hd
  obtain ⟨u2,r2,he2⟩ : ∃ u r, flatSem.evaluate env s [e2] = (u,r) := ⟨_,_,rfl⟩
  rcases r2 with vs|err
  case Rerr => simp [flatSem.evaluate_def,tick_n,REVERSE,he2]
  obtain ⟨v2,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ he2
  have sg2 := evaluate_subglobals.1 _ _ _ _ _ he2
  obtain ⟨u1,r1,he1⟩ : ∃ u r, flatSem.evaluate env u2 [e1] = (u,r) := ⟨_,_,rfl⟩
  rcases r1 with vs|err
  case Rerr => simp [flatSem.evaluate_def,tick_n,REVERSE,he2,he1]
  obtain ⟨v1,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ he1
  have sg1 := evaluate_subglobals.1 _ _ _ _ _ he1
  have gl1 := subglobals_trans _ _ _ ⟨sg2,sg1⟩
  let w : flatSem.v := .Closure cenv x (.Fun tr y (.App t3 fop [.Var_local t4 x, .Var_local t5 y]))
  have ok : subglobals s.globals u1.globals := gl1
  have hu : EL i u1.globals = some w := (ok.2 i ⟨hi,by simp [hg,IS_SOME]⟩).symm.trans hg
  have hl := Nat.lt_of_lt_of_le hi ok.1
  have app : flatSem.do_app u1 (.GlobalVarLookup i) [] = some (u1,.Rval w) := by
    change (if i < LENGTH u1.globals ∧ IS_SOME (EL i u1.globals) then
      some (u1,semanticPrimitives.Rval (THE (EL i u1.globals))) else none) = _
    simp [hl,hu,IS_SOME,THE]
  rcases hc : u1.clock with _|_|k <;>
    simp [hc,flatSem.dec_clock,flatSem.evaluate_def,tick_n,REVERSE,he2,he1,h1,h2,h3,app,evaluate.list_result,w,HD,flatSem.do_opapp,ALOOKUP,hy]

/- HOL4: i < LENGTH s.globals ∧
  EL i s.globals = SOME (Closure cenv x (App t3 fop [Var_local t4 x])) ∧
  fop ≠ Src Opapp ∧ fop ≠ Src Eval ∧ fop ≠ Src (ThunkOp ForceThunk) ⇒
  flatSem$evaluate env s [App t0 fop [tick_n 1 e1]] =
  evaluate env s [App t1 (Src Opapp) [App t6 (GlobalVarLookup i) []; e1]] -/
theorem evaluate_inline_Prim1 {κ φ : Type} {i : Nat} {s : flatSem.state κ φ}
    {cenv env : flatSem.environment flatSem.v} {x : varN} {t0 t1 t3 t4 t6 : backend_common.tra}
    {fop : flatLang.op} {e1 : flatLang.exp} :
    i < LENGTH s.globals ∧
      EL i s.globals = some (.Closure cenv x (.App t3 fop [.Var_local t4 x])) ∧
      fop ≠ .Src .Opapp ∧ fop ≠ .Src .Eval ∧ fop ≠ .Src (.ThunkOp .ForceThunk) →
    flatSem.evaluate env s [.App t0 fop [tick_n 1 e1]] =
      flatSem.evaluate env s [.App t1 (.Src .Opapp) [.App t6 (.GlobalVarLookup i) [], e1]] := by
  rintro ⟨hi,hg,h1,h2,h3⟩
  obtain ⟨u1,r1,he1⟩ : ∃ u r, flatSem.evaluate env s [e1] = (u,r) := ⟨_,_,rfl⟩
  rcases r1 with vs|err
  case Rerr => simp [flatSem.evaluate_def,tick_n,REVERSE,he1]
  obtain ⟨v1,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ he1
  have sg1 := evaluate_subglobals.1 _ _ _ _ _ he1
  let w : flatSem.v := .Closure cenv x (.App t3 fop [.Var_local t4 x])
  have ok : subglobals s.globals u1.globals := sg1
  have hu : EL i u1.globals = some w := (ok.2 i ⟨hi,by simp [hg,IS_SOME]⟩).symm.trans hg
  have hl := Nat.lt_of_lt_of_le hi ok.1
  have app : flatSem.do_app u1 (.GlobalVarLookup i) [] = some (u1,.Rval w) := by
    change (if i < LENGTH u1.globals ∧ IS_SOME (EL i u1.globals) then
      some (u1,semanticPrimitives.Rval (THE (EL i u1.globals))) else none) = _
    simp [hl,hu,IS_SOME,THE]
  simp [flatSem.evaluate_def,tick_n,REVERSE,he1,h1,h2,h3,app,evaluate.list_result,w,HD,flatSem.do_opapp,ALOOKUP]
  by_cases hc : u1.clock = 0 <;> simp [hc]

/- HOL4: i < LENGTH s.globals ∧
  EL i s.globals =
    SOME (Closure cenv x (Fun tr y (Fun tr2 z
      (App t3 fop [Var_local t4 x; Var_local t5 y; Var_local t7 z])))) ∧
  ALL_DISTINCT [x; y; z] ∧
  fop ≠ Src Opapp ∧ fop ≠ Src Eval ∧ fop ≠ Src (ThunkOp ForceThunk) ⇒
  flatSem$evaluate env s [App t0 fop [tick_n 3 e1; e2; e3]] =
  evaluate env s
    [App t1 (Src Opapp)
       [App t2 (Src Opapp)
          [App t8 (Src Opapp) [App t6 (GlobalVarLookup i) []; e1]; e2]; e3]] -/
theorem evaluate_inline_Prim3 {κ φ : Type} {i : Nat} {s : flatSem.state κ φ}
    {cenv env : flatSem.environment flatSem.v} {tr tr2 x y z : varN}
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 : backend_common.tra} {fop : flatLang.op}
    {e1 e2 e3 : flatLang.exp} :
    i < LENGTH s.globals ∧
      EL i s.globals =
        some (.Closure cenv x (.Fun tr y (.Fun tr2 z
          (.App t3 fop [.Var_local t4 x, .Var_local t5 y, .Var_local t7 z])))) ∧
      ALL_DISTINCT [x, y, z] ∧ fop ≠ .Src .Opapp ∧ fop ≠ .Src .Eval ∧ fop ≠ .Src (.ThunkOp .ForceThunk) →
    flatSem.evaluate env s [.App t0 fop [tick_n 3 e1, e2, e3]] =
      flatSem.evaluate env s
        [.App t1 (.Src .Opapp)
          [.App t2 (.Src .Opapp)
            [.App t8 (.Src .Opapp) [.App t6 (.GlobalVarLookup i) [], e1], e2], e3]] := by
  rintro ⟨hi,hg,hd,h1,h2,h3⟩
  simp [Aux.ALL_DISTINCT_iff] at hd
  have hy : y ≠ x := by grind
  have hz : z ≠ x := by grind
  have hw : z ≠ y := by grind
  obtain ⟨u3,r3,he3⟩ : ∃ u r, flatSem.evaluate env s [e3] = (u,r) := ⟨_,_,rfl⟩
  rcases r3 with vs|err
  case Rerr => simp [flatSem.evaluate_def,tick_n,REVERSE,he3]
  obtain ⟨v3,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ he3
  have sg3 := evaluate_subglobals.1 _ _ _ _ _ he3
  obtain ⟨u2,r2,he2⟩ : ∃ u r, flatSem.evaluate env u3 [e2] = (u,r) := ⟨_,_,rfl⟩
  rcases r2 with vs|err
  case Rerr => simp [flatSem.evaluate_def,tick_n,REVERSE,he3,he2]
  obtain ⟨v2,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ he2
  have sg2 := evaluate_subglobals.1 _ _ _ _ _ he2
  obtain ⟨u1,r1,he1⟩ : ∃ u r, flatSem.evaluate env u2 [e1] = (u,r) := ⟨_,_,rfl⟩
  rcases r1 with vs|err
  case Rerr => simp [flatSem.evaluate_def,tick_n,REVERSE,he3,he2,he1]
  obtain ⟨v1,rfl⟩ := flatProps.evaluate_sing _ _ _ _ _ he1
  have sg1 := evaluate_subglobals.1 _ _ _ _ _ he1
  have gl2 := subglobals_trans _ _ _ ⟨sg3,sg2⟩
  have gl1 := subglobals_trans _ _ _ ⟨gl2,sg1⟩
  let w : flatSem.v := .Closure cenv x (.Fun tr y (.Fun tr2 z (.App t3 fop [.Var_local t4 x, .Var_local t5 y, .Var_local t7 z])))
  have ok : subglobals s.globals u1.globals := gl1
  have hu : EL i u1.globals = some w := (ok.2 i ⟨hi,by simp [hg,IS_SOME]⟩).symm.trans hg
  have hl := Nat.lt_of_lt_of_le hi ok.1
  have app : flatSem.do_app u1 (.GlobalVarLookup i) [] = some (u1,.Rval w) := by
    change (if i < LENGTH u1.globals ∧ IS_SOME (EL i u1.globals) then
      some (u1,semanticPrimitives.Rval (THE (EL i u1.globals))) else none) = _
    simp [hl,hu,IS_SOME,THE]
  rcases hc : u1.clock with _|_|_|k <;>
    simp [hc,flatSem.dec_clock,flatSem.evaluate_def,tick_n,REVERSE,he3,he2,he1,h1,h2,h3,app,evaluate.list_result,w,HD,flatSem.do_opapp,ALOOKUP,hy,hz,hw]

/- HOL4: inline_op p ⇒
  p ≠ Opapp ∧ p ≠ Eval ∧ p ≠ AallocEmpty ∧ p ≠ Env_id ∧
  astOp_to_flatOp p ≠ Src Opapp ∧ astOp_to_flatOp p ≠ Src Eval ∧
  astOp_to_flatOp p ≠ Src (ThunkOp ForceThunk) -/
theorem inline_op_props {p : ast.op} :
    inline_op p →
    p ≠ .Opapp ∧ p ≠ .Eval ∧ p ≠ .AallocEmpty ∧ p ≠ .Env_id ∧ astOp_to_flatOp p ≠ .Src .Opapp ∧
      astOp_to_flatOp p ≠ .Src .Eval ∧ astOp_to_flatOp p ≠ .Src (.ThunkOp .ForceThunk) := by
  cases p <;> simp [inline_op,astOp_to_flatOp]

/- HOL4: dest_inline comp_map op es = SOME (p, k) ⇒
  op = Opapp ∧ ∃f t n.
    nsLookup comp_map.v f = SOME (Glob t n (InfoPrim k p)) ∧
    ((∃e1. es = [Var f; e1] ∧ k = 1) ∨
     (∃e1 e2. es = [App Opapp [Var f; e1]; e2] ∧ k = 2) ∨
     (∃e1 e2 e3. es = [App Opapp [App Opapp [Var f; e1]; e2]; e3] ∧ k = 3)) -/
theorem dest_inline_SOME {comp_map : environment} {op : ast.op} {es : List ast.exp} {p : ast.op} {k : Nat} :
    dest_inline comp_map op es = some (p, k) →
    op = .Opapp ∧ ∃ f t n,
      nsLookup comp_map.v f = some (Glob t n (InfoPrim k p)) ∧
      ((∃ e1, es = [ast.Var f, e1] ∧ k = 1) ∨
        (∃ e1 e2, es = [.App .Opapp [ast.Var f, e1], e2] ∧ k = 2) ∨
        (∃ e1 e2 e3, es = [.App .Opapp [.App .Opapp [ast.Var f, e1], e2], e3] ∧ k = 3)) := by
  intro h
  unfold dest_inline at h
  split at h <;> try contradiction
  rename_i ho
  refine ⟨ho,?_⟩
  split at h <;> try contradiction
  have one (i : Nat) (e : ast.exp) (h : dest_prim_call comp_map i e = some (p,k)) :
      (∃ f t n, e = ast.Var f ∧ nsLookup comp_map.v f = some (Glob t n (InfoPrim k p)) ∧ k = i) ∨
      (∃ a b, e = .App .Opapp [a,b] ∧ i < 3 ∧ dest_prim_call comp_map (i+1) a = some (p,k)) := by
    unfold dest_prim_call at h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      split at h <;> try contradiction
      cases h
      exact .inl ⟨_,_,_,rfl,by assumption,by assumption⟩
    · split at h <;> try contradiction
      rename_i h'
      exact .inr ⟨_,_,by rw [h'.1],h'.2,h⟩
  rcases one _ _ h with ⟨f,t,n,rfl,hf,hk⟩|⟨a,b,rfl,_,ha⟩
  · exact ⟨f,t,n,hf,.inl ⟨_,rfl,hk⟩⟩
  rcases one _ _ ha with ⟨f,t,n,rfl,hf,hk⟩|⟨c,d,rfl,_,hc⟩
  · exact ⟨f,t,n,hf,.inr (.inl ⟨_,_,rfl,hk⟩)⟩
  rcases one _ _ hc with ⟨f,t,n,rfl,hf,hk⟩|⟨_,_,_,hl,_⟩
  · exact ⟨f,t,n,hf,.inr (.inr ⟨_,_,_,rfl,hk⟩)⟩
  · omega

/- HOL4: env_all_rel genv comp_map env env_i1 ∧ s_i1.globals = genv.v ∧
  dest_inline comp_map op es = SOME (p, k) ⇒
  flatSem$evaluate env_i1 s_i1 [inline_app p k (compile_exps t comp_map es)] =
  evaluate env_i1 s_i1 [App None (Src Opapp) (compile_exps t comp_map es)] -/
theorem evaluate_compile_App_inline {κ φ : Type} {genv : global_env} {comp_map : environment}
    {env : sem_env semanticPrimitives.v} {env_i1 : flatSem.environment flatSem.v}
    {s_i1 : flatSem.state κ φ} {op : ast.op} {es : List ast.exp} {p : ast.op} {k : Nat}
    {t : List mlstring} :
    env_all_rel genv comp_map env env_i1 ∧ s_i1.globals = genv.v ∧
      dest_inline comp_map op es = some (p, k) →
    flatSem.evaluate env_i1 s_i1 [inline_app p k (compile_exps t comp_map es)] =
      flatSem.evaluate env_i1 s_i1 [.App .None (.Src .Opapp) (compile_exps t comp_map es)] := by
  rintro ⟨⟨⟨hv,_⟩⟩,hg,hd⟩
  obtain ⟨rfl,f,tr,i,hf,hargs⟩ := dest_inline_SOME hd
  obtain ⟨a,_,ha⟩ := hv.2.1 _ _ hf
  obtain ⟨hi,⟨hp,hshape⟩,b,hb,hr⟩ := ha
  rw [← hg] at hi hb
  obtain ⟨ho,he,ha,hn,hop⟩ := inline_op_props hp
  rcases hargs with ⟨a,rfl,rfl⟩|⟨a,b',rfl,rfl⟩|⟨a,b',c,rfl,rfl⟩
  · simp at hshape
    obtain ⟨e,x,rfl⟩ := hshape
    obtain ⟨m,u,l,t',rfl,_⟩ := (v_rel_more_eqns.2.1 _ _ _ _ _).mp hr
    rw [compile_exp.eq_def] at hb
    simp [compile_exp,compile_exps,compile_var,dest_inline,namespaceProps.Aux.nsLookup_nsBind_eq,ho,he,ha,hn] at hb
    simp [compile_exps,compile_exp,compile_var,hf,inline_app]
    exact evaluate_inline_Prim1 ⟨hi,hb,hop⟩
  · simp at hshape
    obtain ⟨e,x,y,hxy,rfl⟩ := hshape
    obtain ⟨m,u,l,t',rfl,_⟩ := (v_rel_more_eqns.2.1 _ _ _ _ _).mp hr
    simp [compile_exp,compile_exps,compile_var,dest_inline,namespaceProps.Aux.nsLookup_nsBind_eq,ho,he,ha,hn,hxy] at hb
    simp [compile_exps,compile_exp,compile_var,hf,inline_app,dest_inline,dest_prim_call,dest_call,astOp_to_flatOp]
    exact evaluate_inline_Prim2 ⟨hi,hb,hxy,hop⟩
  · simp at hshape
    obtain ⟨e,x,y,z,hxyz,rfl⟩ := hshape
    have d := hxyz
    simp [Aux.ALL_DISTINCT_iff] at d
    obtain ⟨m,u,l,t',rfl,_⟩ := (v_rel_more_eqns.2.1 _ _ _ _ _).mp hr
    simp [compile_exp,compile_exps,compile_var,dest_inline,namespaceProps.Aux.nsLookup_nsBind_eq,ho,he,ha,hn,d] at hb
    simp [compile_exps,compile_exp,compile_var,hf,inline_app,dest_inline,dest_prim_call,dest_call,astOp_to_flatOp]
    exact evaluate_inline_Prim3 ⟨hi,hb,hxyz,hop⟩

/- HOL4: env_all_rel genv comp_map env env_i1 ⇒
  invariant interp g gen genv idxs s s_i1 ⇒
  ∀op es B t.
    (op = Opapp ⇒ B = App None (Src Opapp) (compile_exps t comp_map es)) ⇒
    flatSem$evaluate env_i1 s_i1
      [case dest_inline comp_map op es of
       | SOME (p, n) => inline_app p n (compile_exps t comp_map es)
       | NONE => B] =
    evaluate env_i1 s_i1 [B] -/
theorem evaluate_App_inline_case {κ φ : Type} [Nonempty κ] {genv : global_env} {comp_map : environment}
    {env : sem_env semanticPrimitives.v} {env_i1 : flatSem.environment flatSem.v}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {idxs : next_indices × next_indices × set (Nat × idx_types)}
    {s : evalSem.state φ} {s_i1 : flatSem.state κ φ} :
    env_all_rel genv comp_map env env_i1 →
    invariant interp g gen genv idxs s s_i1 →
    ∀ (op : ast.op) (es : List ast.exp) (B : flatLang.exp) (t : List mlstring),
      (op = .Opapp → B = .App .None (.Src .Opapp) (compile_exps t comp_map es)) →
      flatSem.evaluate env_i1 s_i1
          [match dest_inline comp_map op es with
            | some (p, n) => inline_app p n (compile_exps t comp_map es)
            | none => B] =
        flatSem.evaluate env_i1 s_i1 [B] := by
  intro hr h op es B t hb
  split
  · rename_i p k he
    rw [hb (dest_inline_SOME he).1]
    exact evaluate_compile_App_inline ⟨hr,invariant_globals h,he⟩
  · rfl

/- HOL4: evaluate s env [e] = (s', Rval [x]) ⇒ glob_info_rel (exp_info e) x -/
theorem evaluate_exp_info {φ : Type} {s s' : evalSem.state φ} {env : sem_env semanticPrimitives.v}
    {e : ast.exp} {x : semanticPrimitives.v} :
    evalSem.evaluate s env [e] = (s', .Rval [x]) → glob_info_rel (exp_info e) x := by
  intro he
  unfold exp_info
  split <;> try exact trivial
  all_goals simp only [evalSem.evaluate,Prod.mk.injEq,semanticPrimitives.result.Rval.injEq,List.cons.injEq] at he
  all_goals try split
  all_goals try exact trivial
  all_goals simp_all [glob_info_rel] <;> grind

end source_to_flatProof

/-! ### Simulation of the source semantics, used for `compile_correct` -/

namespace Aux.M9PartA
set_option linter.unusedSectionVars false
open HOL «namespace» backend_common source_to_flat source_to_flatProof
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open evalSem (eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)

section
variable {κ φ : Type} [Nonempty κ]
  (interp : Option (semanticPrimitives.v → Option (config × κ))) (g : List ast.dec → List ast.dec)

/-- Relation between the states before and after a step that does not abort. -/
structure Fwd (gen : environment_generation_store)
    (idxs : next_indices × next_indices × set (Nat × idx_types)) (genv genv' : global_env)
    (s s' : evalSem.state φ) (t' : flatSem.state κ φ) : Prop where
  inv : invariant interp g gen genv' idxs s' t'
  gen : env_gen_rel gen s'.eval_state
  orac : orac_forward_rel interp s.eval_state s'.eval_state
  c : SUBMAP genv.c genv'.c
  tys : SUBMAP genv.tys genv'.tys
  v : subglobals genv.v genv'.v

/-- Conclusion of the expression simulation for the pair `x` of a target state and a result. -/
def Out (gen : environment_generation_store)
    (idxs : next_indices × next_indices × set (Nat × idx_types)) (genv : global_env)
    (s s' : evalSem.state φ) (r : result (List semanticPrimitives.v) semanticPrimitives.v)
    (x : flatSem.state κ φ × result (List flatSem.v) flatSem.v) : Prop :=
  ∃ genv', result_rel (LIST_REL ∘ v_rel) genv' r x.2 ∧ s_rel genv' s' x.1 ∧
    (¬ abort r → Fwd interp g gen idxs genv genv' s s' x.1)

/-- Hypotheses of the expression simulation. -/
structure Pre (gen : environment_generation_store)
    (idxs : next_indices × next_indices × set (Nat × idx_types)) (genv : global_env)
    (s : evalSem.state φ) (t : flatSem.state κ φ) (m : environment) (env : sem_env semanticPrimitives.v)
    (e : flatSem.environment flatSem.v) : Prop where
  inv : invariant interp g gen genv idxs s t
  env : env_all_rel genv m env e
  gen : env_gen_rel gen s.eval_state

/-- Simulation of `evaluate`. -/
def SimE (s : evalSem.state φ) (env : sem_env semanticPrimitives.v) (es : List ast.exp) : Prop :=
  ∀ s' r genv m e (t : flatSem.state κ φ) tr gen idxs,
    evalSem.evaluate s env es = (s', r) → Pre interp g gen idxs genv s t m env e →
    r ≠ .Rerr (.Rabort .Rtype_error) →
    Out interp g gen idxs genv s s' r (flatSem.evaluate e t (compile_exps tr m es))

/-- Simulation of `evaluate_match`. -/
def SimM (s : evalSem.state φ) (env : sem_env semanticPrimitives.v) (pes : List (ast.pat × ast.exp)) : Prop :=
  ∀ v err s' r genv m e (t : flatSem.state κ φ) v' err' tr gen idxs,
    evalSem.evaluate_match s env v pes err = (s', r) → Pre interp g gen idxs genv s t m env e →
    v_rel genv v v' → v_rel genv err err' →
    flatSem.pmatch_rows (compile_pes tr m pes) t v' ≠ .Match_type_error →
    r ≠ .Rerr (.Rabort .Rtype_error) →
    Out interp g gen idxs genv s s' r (flatProps.evaluate_match e t v' (compile_pes tr m pes) err')
end

section
variable {κ φ : Type} [Nonempty κ]
  {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
  {gen : environment_generation_store}
  {idxs : next_indices × next_indices × set (Nat × idx_types)} {genv genv' : global_env}
  {s s' s'' : evalSem.state φ} {t t' : flatSem.state κ φ} {m : environment}
  {env : sem_env semanticPrimitives.v} {e : flatSem.environment flatSem.v}

theorem sub_refl {α β : Type} [Nonempty β] (f : fmap α β) : SUBMAP f f := submap.mpr fun _ _ h => h

theorem sub_tr {α β : Type} [Nonempty β] {a b c : fmap α β} (h : SUBMAP a b) (k : SUBMAP b c) :
    SUBMAP a c := submap.mpr fun _ _ x => submap.mp k _ _ (submap.mp h _ _ x)

theorem Fwd.refl (h : invariant interp g gen genv idxs s t) (hg : env_gen_rel gen s.eval_state) :
    Fwd interp g gen idxs genv genv s s t :=
  ⟨h,hg,orac_forward_rel_refl,sub_refl _,sub_refl _,subglobals_refl _⟩

theorem Fwd.trans (h : Fwd interp g gen idxs genv genv' s s' t) {genv''}
    (k : Fwd interp g gen idxs genv' genv'' s' s'' t') : Fwd interp g gen idxs genv genv'' s s'' t' :=
  ⟨k.inv,k.gen,orac_forward_rel_trans ⟨h.orac,k.orac⟩,sub_tr h.c k.c,sub_tr h.tys k.tys,
    subglobals_trans _ _ _ ⟨h.v,k.v⟩⟩

theorem Fwd.val (h : Fwd interp g gen idxs genv genv' s s' t) {a b} (k : v_rel genv a b) :
    v_rel genv' a b := v_rel_weak _ _ _ _ ⟨k,h.c,h.tys,h.v⟩

theorem Fwd.vals (h : Fwd interp g gen idxs genv genv' s s' t) {a b} (k : LIST_REL (v_rel genv) a b) :
    LIST_REL (v_rel genv') a b := by
  rw [rel_el] at *
  exact ⟨k.1,fun i hi => h.val (k.2 i hi)⟩

theorem Pre.step (p : Pre interp g gen idxs genv s t m env e) (h : Fwd interp g gen idxs genv genv' s s' t') :
    Pre interp g gen idxs genv' s' t' m env e :=
  ⟨h.inv,env_all_rel_weak _ _ _ _ _ ⟨p.env,h.c,h.tys,h.v⟩,h.gen⟩

theorem Pre.fwd (p : Pre interp g gen idxs genv s t m env e) : Fwd interp g gen idxs genv genv s s t :=
  .refl p.inv p.gen

theorem Out.of (h : Fwd interp g gen idxs genv genv' s s' t') {r r'}
    (k : result_rel (LIST_REL ∘ v_rel) genv' r r') : Out interp g gen idxs genv s s' r (t',r') :=
  ⟨genv',k,h.inv.2.2.1,fun _ => h⟩

theorem Out.after (h : Fwd interp g gen idxs genv genv' s s' t) {r x}
    (k : Out interp g gen idxs genv' s' s'' r x) : Out interp g gen idxs genv s s'' r x := by
  obtain ⟨a,b,c,d⟩ := k
  exact ⟨a,b,c,fun n => h.trans (d n)⟩

theorem Out.val {vs x} (h : Out interp g gen idxs genv s s' (.Rval vs) x) :
    ∃ genv' t' vs', x = (t',.Rval vs') ∧ LIST_REL (v_rel genv') vs vs' ∧
      Fwd interp g gen idxs genv genv' s s' t' := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨t',r⟩ := x
  cases b with | rval b => exact ⟨a,_,_,rfl,b,d (by simp [abort])⟩

theorem Out.err {er x} (h : Out interp g gen idxs genv s s' (.Rerr er) x) :
    ∃ t' er', x = (t',.Rerr er') := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨t',r⟩ := x
  cases b <;> exact ⟨_,_,rfl⟩

theorem Out.raise {v x} (h : Out interp g gen idxs genv s s' (.Rerr (.Rraise v)) x) :
    ∃ genv' t' v', x = (t',.Rerr (.Rraise v')) ∧ v_rel genv' v v' ∧
      Fwd interp g gen idxs genv genv' s s' t' := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨t',r⟩ := x
  cases b with | rraise b => exact ⟨a,_,_,rfl,b,d (by simp [abort])⟩

theorem Out.abort {a x} (h : Out interp g gen idxs genv s s' (.Rerr (.Rabort a)) x) :
    ∃ genv' t', x = (t',.Rerr (.Rabort a)) ∧ s_rel genv' s' t' := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨t',r⟩ := x
  cases b; exact ⟨a,_,rfl,c⟩

theorem Out.ofAbort {a} (h : s_rel genv' s' t') :
    Out interp g gen idxs genv s s' (.Rerr (.Rabort a)) (t',.Rerr (.Rabort a)) :=
  ⟨genv',.rabort,h,fun n => (n trivial).elim⟩

theorem Pre.vals1 {vs vs'} (h : LIST_REL (v_rel genv) vs vs') {a} (hv : vs = [a]) :
    ∃ b, vs' = [b] ∧ v_rel genv a b := by
  subst hv
  cases vs' with
  | nil => simp [LIST_REL] at h
  | cons b bs => cases bs <;> simp_all [LIST_REL]

theorem rel_one {a b} (h : v_rel genv a b) : LIST_REL (v_rel genv) [a] [b] := by simp [LIST_REL,h]

theorem exps_one (tr m x) : compile_exps tr m [x] = [compile_exp tr m x] := by simp [compile_exps]

/-! ### Expressions -/

theorem simNil : SimE (κ := κ) interp g s env [] := by
  intro s' r genv m e t tr gen idxs h p _
  rw [evalSem.evaluate] at h; cases h
  rw [compile_exps,flatSem.evaluate_def.1]
  exact .of p.fwd (.rval (by simp [LIST_REL]))

theorem simCons {a b es} (h1 : SimE (κ := κ) interp g s env [a])
    (h2 : ∀ s1 : evalSem.state φ, s1.clock ≤ s.clock → SimE (κ := κ) interp g s1 env (b :: es)) :
    SimE (κ := κ) interp g s env (a :: b :: es) := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepCons] at h
  rw [show compile_exps tr m (a :: b :: es) = compile_exp tr m a :: compile_exp tr m b :: compile_exps tr m es
    by simp [compile_exps],flatSem.evaluate_def.2.1,
    show compile_exp tr m b :: compile_exps tr m es = compile_exps tr m (b :: es) by simp [compile_exps],
    ← exps_one tr m a]
  rcases ha : evalSem.evaluate s env [a] with ⟨s1,vs|er⟩
  · rw [ha] at h
    obtain ⟨g1,t1,vs1,e1,r1,f1⟩ := (h1 _ _ _ _ _ _ tr _ _ ha p (by simp)).val
    obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ ha
    obtain ⟨y,rfl,hy⟩ := Pre.vals1 r1 rfl
    rw [e1]
    rcases hb : evalSem.evaluate s1 env (b :: es) with ⟨s2,ws|er⟩ <;> simp only [hb] at h <;> cases h
    · obtain ⟨g2,t2,vs2,e2,r2,f2⟩ := (h2 s1 (Aux.M8PartC.evalClock ha) _ _ _ _ _ _ tr _ _ hb (p.step f1) (by simp)).val
      simp only [e2]
      exact .of (f1.trans f2) (.rval ⟨f2.val hy,r2⟩)
    · have o := h2 s1 (Aux.M8PartC.evalClock ha) _ _ _ _ _ _ tr _ _ hb (p.step f1) (by simpa using hr)
      obtain ⟨t2,er',e2⟩ := o.err
      simp only [e2]
      exact .after f1 (e2 ▸ o)
  · rw [ha] at h; cases h
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simpa using hr)
    obtain ⟨t2,er',e2⟩ := o.err
    simp only [e2]
    exact e2 ▸ o

/-- First evaluate a list of expressions, then continue. -/
theorem bindL {es ces tr}
    {K' : evalSem.state φ → List semanticPrimitives.v →
      evalSem.state φ × result (List semanticPrimitives.v) semanticPrimitives.v}
    {K : flatSem.state κ φ → List flatSem.v → flatSem.state κ φ × result (List flatSem.v) flatSem.v} {r}
    (h1 : SimE (κ := κ) interp g s env es) (p : Pre interp g gen idxs genv s t m env e)
    (h : (match evalSem.evaluate s env es with
      | (u,.Rval vs) => K' u vs
      | (u,.Rerr er) => (u,.Rerr er)) = (s',r)) (hr : r ≠ .Rerr (.Rabort .Rtype_error))
    (hc : compile_exps tr m es = ces)
    (hk : ∀ genv1 s1 t1 vs vs', evalSem.evaluate s env es = (s1,.Rval vs) → K' s1 vs = (s',r) →
      LIST_REL (v_rel genv1) vs vs' → Fwd interp g gen idxs genv genv1 s s1 t1 →
      Pre interp g gen idxs genv1 s1 t1 m env e → Out interp g gen idxs genv1 s1 s' r (K t1 vs')) :
    Out interp g gen idxs genv s s' r
      (match flatSem.evaluate e t ces with
      | (u,.Rval vs) => K u vs
      | (u,.Rerr er) => (u,.Rerr er)) := by
  subst hc
  rcases ha : evalSem.evaluate s env es with ⟨s1,vs|er⟩
  · rw [ha] at h
    obtain ⟨g1,t1,vs1,e1,r1,f1⟩ := (h1 _ _ _ _ _ _ tr _ _ ha p (by simp)).val
    simp only [e1]
    exact .after f1 (hk _ _ _ _ _ ha h r1 f1 (p.step f1))
  · rw [ha] at h; cases h
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simpa using hr)
    obtain ⟨t2,er',e2⟩ := o.err
    simp only [e2]
    exact e2 ▸ o

/-- As `bindL` for one expression. -/
theorem bindE {a ca tr}
    {K' : evalSem.state φ → List semanticPrimitives.v →
      evalSem.state φ × result (List semanticPrimitives.v) semanticPrimitives.v}
    {K : flatSem.state κ φ → List flatSem.v → flatSem.state κ φ × result (List flatSem.v) flatSem.v} {r}
    (h1 : SimE (κ := κ) interp g s env [a]) (p : Pre interp g gen idxs genv s t m env e)
    (h : (match evalSem.evaluate s env [a] with
      | (u,.Rval vs) => K' u vs
      | (u,.Rerr er) => (u,.Rerr er)) = (s',r)) (hr : r ≠ .Rerr (.Rabort .Rtype_error))
    (hc : compile_exp tr m a = ca)
    (hk : ∀ genv1 s1 t1 x y, evalSem.evaluate s env [a] = (s1,.Rval [x]) → s1.clock ≤ s.clock →
      K' s1 [x] = (s',r) → v_rel genv1 x y → Fwd interp g gen idxs genv genv1 s s1 t1 →
      Pre interp g gen idxs genv1 s1 t1 m env e → Out interp g gen idxs genv1 s1 s' r (K t1 [y])) :
    Out interp g gen idxs genv s s' r
      (match flatSem.evaluate e t [ca] with
      | (u,.Rval vs) => K u vs
      | (u,.Rerr er) => (u,.Rerr er)) := by
  refine bindL h1 p h hr (by rw [exps_one,hc]) ?_
  intro g1 s1 t1 vs vs' ha hk' hv hf hp
  obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ ha
  obtain ⟨y,rfl,hy⟩ := Pre.vals1 hv rfl
  exact hk _ _ _ _ _ ha (Aux.M8PartC.evalClock ha) hk' hy hf hp

theorem fCon (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr cn es) :
    flatSem.evaluate e t [.Con tr cn es] =
      match flatSem.evaluate e t (REVERSE es) with
      | (u,.Rval vs) => (u,.Rval [.Conv cn (REVERSE vs)])
      | (u,.Rerr er) => (u,.Rerr er) := by
  cases cn
  · exact flatSem.evaluate_def.2.2.2.2.2.1 _ _ _ _
  · exact flatSem.evaluate_def.2.2.2.2.2.2.1 _ _ _ _ _

theorem fMat (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr a pes) :
    flatSem.evaluate e t [.Mat tr a pes] =
      match flatSem.evaluate e t [a] with
      | (u,.Rval vs) => if flatSem.pmatch_rows pes u (HD vs) ≠ .Match_type_error
          then flatProps.evaluate_match e u (HD vs) pes flatSem.bind_exn_v
          else (u,.Rerr (.Rabort .Rtype_error))
      | (u,.Rerr er) => (u,.Rerr er) := by
  rw [flatProps.evaluate_Mat]
  rcases flatSem.evaluate e t [a] with ⟨u,_|_⟩ <;> rfl

theorem rel_rev {vs vs'} (h : LIST_REL (v_rel genv) vs vs') :
    LIST_REL (v_rel genv) (REVERSE vs) (REVERSE vs') := by
  have gen : ∀ (xs : List semanticPrimitives.v) ys us ws, LIST_REL (v_rel genv) xs ys →
      LIST_REL (v_rel genv) us ws → LIST_REL (v_rel genv) (xs ++ us) (ys ++ ws) := by
    intro xs
    induction xs with
    | nil => intro ys us ws h k; cases ys <;> simp_all [LIST_REL]
    | cons x xs ih =>
      intro ys us ws h k
      cases ys <;> simp_all [LIST_REL]
  induction vs generalizing vs' with
  | nil => cases vs' <;> simp_all [LIST_REL,REVERSE]
  | cons x xs ih =>
    cases vs' with
    | nil => simp [LIST_REL] at h
    | cons y ys =>
      simp only [LIST_REL] at h
      simpa [REVERSE] using gen _ _ _ _ (ih h.2) (rel_one h.1)

theorem rel_length {vs vs'} (h : LIST_REL (v_rel genv) vs vs') : LENGTH vs = LENGTH vs' := (rel_el.mp h).1

theorem v_conv {vs vs'} (h : LIST_REL (v_rel genv) vs vs') : v_rel genv (.Conv none vs) (.Conv none vs') :=
  .conv_none (rel_el.mp h).1 (rel_el.mp h).2

theorem simLit {l} : SimE (κ := κ) interp g s env [.Lit l] := by
  intro s' r genv m e t tr gen idxs h p _
  rw [evalSem.evaluate] at h; cases h
  rw [exps_one,compile_exp,flatSem.evaluate_def.2.2.1]
  exact .of p.fwd (.rval (rel_one .litv))

theorem simRaise {a} (h1 : SimE (κ := κ) interp g s env [a]) : SimE (κ := κ) interp g s env [.Raise a] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  rw [exps_one,compile_exp,flatSem.evaluate_def.2.2.2.1]
  refine bindE h1 p h hr rfl ?_
  intro g1 s1 t1 x y _ _ hk hv hf hp
  cases hk
  exact .of hp.fwd (.rraise hv)

theorem simHandle {a pes} (h1 : SimE (κ := κ) interp g s env [a])
    (h2 : ∀ s1 : evalSem.state φ, s1.clock ≤ s.clock → SimM (κ := κ) interp g s1 env pes) :
    SimE (κ := κ) interp g s env [.Handle a pes] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepHandle] at h
  rw [exps_one,compile_exp,flatProps.evaluate_Handle,← exps_one]
  rcases ha : evalSem.evaluate s env [a] with ⟨s1,vs|x|ab⟩
  · rw [ha] at h; cases h
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simp)
    obtain ⟨g1,t1,vs1,e1,r1,f1⟩ := o.val
    simp only [e1]
    exact e1 ▸ o
  · rw [ha] at h
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simp)
    obtain ⟨g1,t1,y,e1,r1,f1⟩ := o.raise
    simp only [e1]
    dsimp only at h
    split at h
    · rename_i hc
      have hn := can_pmatch_all_IMP_pmatch_rows (t := tr) ⟨hc,f1.inv,(p.step f1).env,r1⟩
      rw [if_pos hn]
      exact .after f1 (h2 s1 (Aux.M8PartC.evalClock ha) _ _ _ _ _ _ _ _ _ _ tr _ _ h (p.step f1) r1 r1 hn hr)
    · cases h; simp at hr
  · rw [ha] at h; cases h
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simpa using hr)
    obtain ⟨g1,t1,e1,r1⟩ := o.abort
    simp only [e1]
    exact e1 ▸ o

theorem simCon {cn es} (h1 : SimE (κ := κ) interp g s env (REVERSE es)) :
    SimE (κ := κ) interp g s env [.Con cn es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  rw [exps_one,compile_exp,fCon]
  split at h
  · rename_i hc
    refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
    intro g1 s1 t1 vs vs' ha hk hv hf hp
    have hl := evalSemProps.evaluate_length.1 _ _ _ _ _ ha
    have hv' := rel_rev hv
    cases cn with
    | none =>
      simp only [semanticPrimitives.build_conv] at hk
      cases hk
      exact .of hp.fwd (.rval (rel_one (v_conv hv')))
    | some i =>
      simp only [semanticPrimitives.build_conv,semanticPrimitives.do_con_check] at hk hc
      cases he : nsLookup env.c i with
      | none => simp [he] at hc
      | some b =>
        obtain ⟨ar,st⟩ := b
        simp only [he] at hk hc
        cases hk
        obtain ⟨hm⟩ := hp.env
        obtain ⟨⟨c,ty⟩,hb,hf1,_⟩ := hm.2.1.1 _ _ he
        have hty : OPTION_JOIN (OPTION_MAP (type_group_id_type ∘ nsLookup m.c) (some i)) =
            some (c,OPTION_MAP Prod.fst ty) := by
          rcases ty with _|⟨ty,_⟩ <;> simp [OPTION_JOIN,OPTION_MAP,hb,type_group_id_type]
        rw [hty]
        refine .of hp.fwd (.rval (rel_one (.conv_some (rel_length hv') (rel_el.mp hv').2 ?_)))
        have : LENGTH (REVERSE vs) = ar := by simpa [REVERSE,LENGTH,hc] using hl
        rw [this]; exact hf1
  · cases h; simp at hr

theorem fGlob (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) {tr n v} (hn : n < LENGTH t.globals)
    (hv : EL n t.globals = some v) :
    flatSem.evaluate e t [.App tr (.GlobalVarLookup n) []] = (t,.Rval [v]) := by
  have app : flatSem.do_app t (.GlobalVarLookup n) [] = some (t,.Rval v) := by
    change (if n < LENGTH t.globals ∧ IS_SOME (EL n t.globals) then
      some (t,semanticPrimitives.Rval (THE (EL n t.globals))) else none) = _
    simp [hn,hv,IS_SOME,THE]
  simp [flatSem.evaluate_def,REVERSE,app,evaluate.list_result]

theorem simIdent {i} : SimE (κ := κ) interp g s env [.Ident i] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  rw [exps_one,compile_exp]
  cases he : nsLookup env.v i with
  | none => rw [he] at h; cases h; simp at hr
  | some x =>
    rw [he] at h; cases h
    obtain ⟨hm⟩ := p.env
    obtain ⟨b,hb,hl⟩ := hm.1.1.1 _ _ he
    have hg := invariant_globals p.inv
    rw [hb]
    cases b with
    | Local tr n =>
      obtain ⟨_,y,hy,hr⟩ := hl
      simp only [compile_var]
      rw [flatSem.evaluate_def.2.2.2.2.2.2.2.1,hy]
      exact .of p.fwd (.rval (rel_one hr))
    | Glob tr n k =>
      obtain ⟨hn,hk,y,hy,hr⟩ := hl
      rw [← hg] at hn hy
      cases k with
      | InfoLit l =>
        dsimp only
        rw [flatSem.evaluate_def.2.2.1]
        rw [show x = .Litv l from hk]
        exact .of p.fwd (.rval (rel_one .litv))
      | _ =>
        simp only [compile_var]
        rw [fGlob _ _ hn hy]
        exact .of p.fwd (.rval (rel_one hr))

theorem simFun {x a} : SimE (κ := κ) interp g s env [.Fun x a] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h; cases h
  rw [exps_one,compile_exp,flatSem.evaluate_def.2.2.2.2.2.2.2.2.1]
  obtain ⟨hm⟩ := p.env
  exact .of p.fwd (.rval (rel_one ((v_rel_more_eqns.2.1 _ _ _ _ _).mpr ⟨_,_,_,_,rfl,hm⟩)))

theorem Pre.boolT (p : Pre interp g gen idxs genv s t m env e) {b : Prop} {y}
    (h : v_rel genv (semanticPrimitives.Boolv b) y) : y = flatSem.Boolv b := by
  exact (v_rel_Bool_eqn p.inv.1).mp h

theorem Pre.withEnv {m' env' e'} (p : Pre interp g gen idxs genv s t m env e)
    (h : lookup_env_rel (v_rel genv) genv m' env' (flatSem.environment.v e')) :
    Pre interp g gen idxs genv s t m' env' e' := ⟨p.inv,.intro h,p.gen⟩

theorem Pre.look (p : Pre interp g gen idxs genv s t m env e) :
    lookup_env_rel (v_rel genv) genv m env e.v := by
  obtain ⟨h⟩ := p.env; exact h

theorem fBool (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) {tr b} :
    flatSem.evaluate e t [flatLang.Bool tr b] = (t,.Rval [flatSem.Boolv b]) := by
  simp [flatLang.Bool,flatSem.evaluate,flatSem.Boolv,bool_to_tag,REVERSE]

theorem doIfT {α : Type} (a b : α) : flatSem.do_if (flatSem.Boolv True) a b = some a := by
  simp [flatSem.do_if]
theorem doIfF {α : Type} (a b : α) : flatSem.do_if (flatSem.Boolv False) a b = some b := by
  have : flatSem.Boolv False ≠ flatSem.Boolv True := by rw [Ne,Boolv_11]; simp
  simp [flatSem.do_if,this]

theorem fIf (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr a b c) :
    flatSem.evaluate e t [.If tr a b c] =
      match flatSem.evaluate e t [a] with
      | (u,.Rval vs) => (match flatSem.do_if (HD vs) b c with
          | none => (u,.Rerr (.Rabort .Rtype_error))
          | some x => flatSem.evaluate e u [x])
      | (u,.Rerr er) => (u,.Rerr er) := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _

theorem simIf {a b c} (h1 : SimE (κ := κ) interp g s env [a])
    (h2 : ∀ s1 : evalSem.state φ, s1.clock ≤ s.clock → SimE (κ := κ) interp g s1 env [b])
    (h3 : ∀ s1 : evalSem.state φ, s1.clock ≤ s.clock → SimE (κ := κ) interp g s1 env [c]) :
    SimE (κ := κ) interp g s env [.If a b c] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepIf] at h
  rw [exps_one,compile_exp,fIf]
  refine bindE h1 p h hr rfl ?_
  intro g1 s1 t1 x y _ hc hk hv hf hp
  simp only [HD,semanticPrimitives.do_if] at hk ⊢
  split at hk
  · rename_i hn; split at hn
    · cases hn
    · split at hn
      · cases hn
      · cases hk; simp at hr
  · rename_i ex hn; split at hn
    · rename_i hx; cases hn; subst hx
      rw [hp.boolT hv,doIfT]
      simpa only [exps_one] using h2 _ hc _ _ _ _ _ _ tr _ _ hk hp hr
    · split at hn
      · rename_i hx; cases hn; subst hx
        rw [hp.boolT hv,doIfF]
        simpa only [exps_one] using h3 _ hc _ _ _ _ _ _ tr _ _ hk hp hr
      · cases hn

theorem simLog {l a b} (h1 : SimE (κ := κ) interp g s env [a])
    (h2 : ∀ s1 : evalSem.state φ, s1.clock ≤ s.clock → SimE (κ := κ) interp g s1 env [b]) :
    SimE (κ := κ) interp g s env [.Log l a b] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepLog] at h
  have tf : semanticPrimitives.Boolv False ≠ semanticPrimitives.Boolv True := by
    simp [semanticPrimitives.Boolv]
  have boolv (genv1 : global_env) (hg : genv_c_ok genv1.c) (b : Prop) :
      v_rel genv1 (semanticPrimitives.Boolv b) (flatSem.Boolv b) := (v_rel_Bool_eqn hg).mpr rfl
  cases l
  all_goals
    rw [exps_one,compile_exp,fIf]
    refine bindE h1 p h hr rfl ?_
    intro g1 s1 t1 x y _ hc hk hv hf hp
    simp only [HD,semanticPrimitives.do_log] at hk ⊢
    by_cases ht : x = semanticPrimitives.Boolv True
    · subst ht
      rw [hp.boolT hv,doIfT]
      simp only [tf.symm,and_true,and_false,or_false,false_or,if_true,if_false,reduceCtorEq] at hk
      first
        | (cases hk; dsimp only; rw [fBool]; exact .of hp.fwd (.rval (rel_one (boolv _ hp.inv.1 _))))
        | simpa only [exps_one] using h2 _ hc _ _ _ _ _ _ tr _ _ hk hp hr
    · by_cases ht' : x = semanticPrimitives.Boolv False
      · subst ht'
        rw [hp.boolT hv,doIfF]
        simp only [tf,and_true,and_false,or_false,false_or,if_true,if_false,reduceCtorEq] at hk
        first
          | (cases hk; dsimp only; rw [fBool]; exact .of hp.fwd (.rval (rel_one (boolv _ hp.inv.1 _))))
          | simpa only [exps_one] using h2 _ hc _ _ _ _ _ _ tr _ _ hk hp hr
      · simp only [ht,ht',and_false,or_false,if_false] at hk
        cases hk; simp at hr

theorem simMat {a pes} (h1 : SimE (κ := κ) interp g s env [a])
    (h2 : ∀ s1 : evalSem.state φ, s1.clock ≤ s.clock → SimM (κ := κ) interp g s1 env pes) :
    SimE (κ := κ) interp g s env [.Mat a pes] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepMat] at h
  rw [exps_one,compile_exp,fMat]
  refine bindE h1 p h hr rfl ?_
  intro g1 s1 t1 x y _ hc hk hv hf hp
  simp only [HD] at hk ⊢
  split at hk
  · rename_i hcp
    have hn := can_pmatch_all_IMP_pmatch_rows (t := tr) ⟨hcp,hp.inv,hp.env,hv⟩
    rw [if_pos hn]
    exact h2 s1 hc _ _ _ _ _ _ _ _ _ _ tr _ _ hk hp hv ((v_rel_lems _ hp.inv.1).2.2.2.1) hn hr
  · cases hk; simp at hr

theorem fLet (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr n a b) :
    flatSem.evaluate e t [.Let tr n a b] =
      match flatSem.evaluate e t [a] with
      | (u,.Rval vs) => flatSem.evaluate {e with v := misc.opt_bind n (HD vs) e.v} u [b]
      | (u,.Rerr er) => (u,.Rerr er) := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _

theorem simLet {xo a b} (h1 : SimE (κ := κ) interp g s env [a])
    (h2 : ∀ (s1 : evalSem.state φ) en, s1.clock ≤ s.clock → SimE (κ := κ) interp g s1 en [b]) :
    SimE (κ := κ) interp g s env [.Let xo a b] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepLet] at h
  cases xo with
  | none =>
    rw [exps_one,compile_exp,fLet]
    refine bindE h1 p h hr rfl ?_
    intro g1 s1 t1 x y _ hc hk hv hf hp
    rw [← exps_one]
    exact h2 _ _ hc _ _ _ _ _ _ tr _ _ hk hp hr
  | some n =>
    rw [exps_one,compile_exp,fLet]
    refine bindE h1 p h hr rfl ?_
    intro g1 s1 t1 x y _ hc hk hv hf hp
    rw [← exps_one]
    exact h2 _ _ hc _ _ _ _ _ _ tr _ _ hk (hp.withEnv (lookup_env_rel_bind ⟨hp.look,hv⟩)) hr

/-- The closures that a list of recursive functions makes on the two sides. -/
theorem recRel {genv m env ls} {fs : List (varN × varN × ast.exp)} (tr : List mlstring)
    (h : lookup_env_rel (v_rel genv) genv m env ls) :
    let m' : environment := {m with v := nsBindList (MAP (fun x => (x,Local .None x)) (MAP Prod.fst fs)) m.v}
    ∃ bs rs, (∀ e0, semanticPrimitives.build_rec_env fs env e0 = nsAppend (alist_to_ns bs) e0) ∧
      (∀ l0, flatSem.build_rec_env (compile_funs tr m' fs) ⟨ls⟩ l0 = rs ++ l0) ∧
      MAP Prod.fst rs = MAP Prod.fst fs ∧ env_rel genv (alist_to_ns bs) rs ∧
      ∃ ts : List backend_common.tra, LENGTH ts = LENGTH rs ∧
        m' = {m with v := bind_locals ts (MAP Prod.fst fs) m.v} := by
  intro m'
  let ts : List backend_common.tra := REPLICATE (LENGTH fs) .None
  have hm : m' = {m with v := bind_locals ts (MAP Prod.fst fs) m.v} := by
    have := nsAppend_bind_locals (t := .None) (ts := []) (locals := []) (comp_map := m.v) fs
    rw [namespaceProps.nsAppend_to_nsBindList] at this
    simp only [List.append_nil] at this
    exact congrArg (fun w => ({m with v := w} : environment)) this
  let bs := MAP (fun p : varN × varN × ast.exp => (p.1,semanticPrimitives.v.Recclosure env fs p.1)) fs
  have hb (e0) : semanticPrimitives.build_rec_env fs env e0 = nsAppend (alist_to_ns bs) e0 := by
    rw [namespaceProps.nsAppend_to_nsBindList]
    simp [bs,semanticPrimitives.build_rec_env,nsBindList,MAP,FOLDR,List.foldr_map]
  let fs' := compile_funs tr m' fs
  let rs := MAP (fun p : varN × varN × flatLang.exp => (p.1,flatSem.v.Recclosure ⟨ls⟩ fs' p.1)) fs'
  have dom : MAP Prod.fst rs = MAP Prod.fst fs := by
    have : MAP Prod.fst fs' = MAP Prod.fst fs := compile_funs_dom2
    simpa [rs,MAP,Function.comp_def] using this
  have hl : LENGTH ts = LENGTH fs := by simp [ts,Aux.REPLICATE_eq,LENGTH]
  have len : LENGTH ts = LENGTH rs := by
    have l := congrArg List.length dom
    simp [MAP] at l
    exact hl.trans l.symm
  have hrel : env_rel genv (alist_to_ns bs) rs := by
    have := do_app_rec_help (ts := ts) (funs' := fs) genv m env ⟨ls⟩ fs tr ⟨h,hl⟩
    rw [← hm] at this; exact this
  refine ⟨bs,rs,hb,?_,dom,hrel,ts,len,hm⟩
  intro l0
  change flatSem.build_rec_env fs' ⟨ls⟩ l0 = rs ++ l0
  simp [flatSem.build_rec_env,rs,MAP,FOLDR]

theorem simLetrec {fs a} (h1 : ∀ en, SimE (κ := κ) interp g s en [a]) :
    SimE (κ := κ) interp g s env [.Letrec fs a] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  split at h
  · rename_i hd
    rw [exps_one,compile_exp]
    rw [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1,compile_funs_dom2,if_pos hd,← exps_one]
    obtain ⟨bs,rs,hb,rb,dom,hrel,ts,len,hm⟩ := recRel (fs := fs) tr p.look
    have ext := lookup_env_rel_bind_locals bs rs ts m env e.v ⟨hrel,p.look,len⟩
    rw [dom,← hm,← hb,← rb] at ext
    exact h1 _ _ _ _ _ _ _ tr _ _ h (p.withEnv ext) hr
  · cases h; simp at hr

theorem simTannot {a ty} (h1 : SimE (κ := κ) interp g s env [a]) : SimE (κ := κ) interp g s env [.Tannot a ty] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  rw [exps_one,compile_exp,← exps_one]
  exact h1 _ _ _ _ _ _ _ _ _ h p hr

theorem simLannot {a l} (h1 : SimE (κ := κ) interp g s env [a]) : SimE (κ := κ) interp g s env [.Lannot a l] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  rw [exps_one,compile_exp,← exps_one]
  exact h1 _ _ _ _ _ _ _ _ _ h p hr

theorem simAssert {a sa} (h1 : SimE (κ := κ) interp g s env [a]) : SimE (κ := κ) interp g s env [.Assert a sa] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  rw [exps_one,compile_exp,← exps_one]
  rcases ha : evalSem.evaluate s env [a] with ⟨s1,vs|er⟩
  · simp only [ha] at h
    split at h
    · cases h; exact h1 _ _ _ _ _ _ _ _ _ ha p hr
    · cases h; simp at hr
  · simp only [ha] at h; cases h
    exact h1 _ _ _ _ _ _ _ _ _ ha p hr

theorem simOpen {path a} (h1 : ∀ en, SimE (κ := κ) interp g s en [a]) :
    SimE (κ := κ) interp g s env [.Open path a] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [evalSem.evaluate] at h
  split at h
  · cases h; simp at hr
  · rename_i o ho
    obtain ⟨mo,hm,hl⟩ := lookup_env_rel_open ⟨p.look,ho⟩
    rw [exps_one,compile_exp,hm]
    dsimp only
    rw [← exps_one]
    exact h1 _ _ _ _ _ _ _ _ _ _ h (p.withEnv (lookup_env_rel_extend ⟨hl,p.look⟩)) hr

theorem simMnil : SimM (κ := κ) interp g s env [] := by
  intro v err s' r genv m e t v' err' tr gen idxs h p hv he _ hr
  rw [evalSem.evaluate_match] at h; cases h
  rw [compile_pes,flatProps.evaluate_match_NIL]
  exact .of p.fwd (.rraise he)

theorem simMcons {p0 a pes} (h1 : ∀ en, SimE (κ := κ) interp g s en [a]) (h2 : SimM (κ := κ) interp g s env pes) :
    SimM (κ := κ) interp g s env ((p0,a) :: pes) := by
  intro v err s' r genv m e t v' err' tr gen idxs h p hv he hn hr
  rw [evalSem.evaluate_match] at h
  rw [compile_pes] at hn ⊢
  split at h
  · rename_i hd
    have hm := pmatch_invariant (p := p0) (comp_map := m) ⟨p.inv,p.env,rfl,hv⟩
    rw [flatProps.evaluate_match_CONS]
    rw [flatSem.pmatch_rows] at hn
    split at h
    · rename_i hs
      rw [hs] at hm
      cases hf : flatSem.pmatch t (compile_pat m p0) v' [] with
      | No_match =>
        rw [hf] at hn
        exact h2 _ _ _ _ _ _ _ _ _ _ _ _ _ h p hv he hn hr
      | Match_type_error => rw [hf] at hn; simp at hn
      | Match b => rw [hf] at hm; exact hm.elim
    · cases h; simp at hr
    · rename_i bs hs
      rw [hs] at hm
      cases hf : flatSem.pmatch t (compile_pat m p0) v' [] with
      | No_match => rw [hf] at hm; exact hm.elim
      | Match_type_error => rw [hf] at hn; simp at hn
      | Match b =>
        rw [hf] at hm hn
        obtain ⟨bs',hb,hrel⟩ := hm
        simp only [List.append_nil] at hb
        subst hb
        have hn' : flatSem.pmatch_rows (compile_pes tr m pes) t v' ≠ .Match_type_error := by
          intro hz; rw [hz] at hn; simp at hn
        dsimp only
        rw [if_pos ⟨by rw [pat_bindings_compile_pat]; exact hd,hn'⟩,← exps_one]
        obtain ⟨tss,ht,hl⟩ := nsBindList_pat_tups_bind_locals (t := .None) (ts := []) (locals := [])
          (comp_map := m.v) (ast.pat_bindings p0)
        have hdom := flatProps.pmatch_bindings.1 _ _ _ _ _ hf
        rw [pat_bindings_compile_pat] at hdom
        simp only [List.append_nil,MAP,List.map_nil] at ht hdom
        have hlen : LENGTH tss = LENGTH b := by
          rw [hl,← hdom]; simp [LENGTH]
        have ext := lookup_env_rel_bind_locals bs b tss m env e.v ⟨hrel,p.look,hlen⟩
        rw [show MAP Prod.fst b = ast.pat_bindings p0 from hdom,← ht] at ext
        exact h1 _ _ _ _ _ _ _ _ _ _ h (p.withEnv ext) hr
  · cases h; simp at hr

/-! ### Primitive operations -/

theorem Fwd.same (h : invariant interp g gen genv idxs s t) (hg : env_gen_rel gen s.eval_state)
    (hs : s_rel genv s' t') (h1 : s'.eval_state = s.eval_state) (h2 : s'.next_type_stamp = s.next_type_stamp)
    (h3 : s'.next_exn_stamp = s.next_exn_stamp) (h4 : t'.globals = t.globals)
    (h5 : t'.eval_config = t.eval_config) (h6 : TAKE 1 t'.refs = TAKE 1 t.refs) :
    Fwd interp g gen idxs genv genv s s' t' := by
  obtain ⟨a,b,c,d,e,f,i,j,k⟩ := h
  refine ⟨⟨a,b,hs,?_,?_,?_,?_,?_,?_⟩,?_,?_,sub_refl _,sub_refl _,subglobals_refl _⟩
  · rw [h1,h2,h3]; exact d
  · rw [h1]; exact e
  · rw [h1,h5]; exact f
  · rw [h4]; exact i
  · rw [h4,h6]; exact j
  · rw [h4,h1]; exact k
  · rw [h1]; exact hg
  · rw [h1]; exact orac_forward_rel_refl

theorem Fwd.dec (h : invariant interp g gen genv idxs s t) (hg : env_gen_rel gen s.eval_state) :
    Fwd interp g gen idxs genv genv s (evalSem.dec_clock s) (flatSem.dec_clock t) :=
  .same h hg (invariant_dec_clock h).2.2.2.1 rfl rfl rfl rfl rfl rfl

theorem fApp (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr es) {o : flatLang.op}
    (h1 : o ≠ .Src .Opapp) (h2 : o ≠ .Src .Eval) (h3 : o ≠ .Src (.ThunkOp .ForceThunk)) :
    flatSem.evaluate e t [.App tr o es] =
      match flatSem.evaluate e t (REVERSE es) with
      | (u,.Rval vs) => (match flatSem.do_app u o (REVERSE vs) with
          | none => (u,.Rerr (.Rabort .Rtype_error))
          | some (w,r) => (w,evaluate.list_result r))
      | (u,.Rerr er) => (u,.Rerr er) := by
  have := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1 tr t o es e
  simpa only [h1,h2,h3,if_false] using this

theorem fOpapp (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr es) :
    flatSem.evaluate e t [.App tr (.Src .Opapp) es] =
      match flatSem.evaluate e t (REVERSE es) with
      | (u,.Rval vs) => (match flatSem.do_opapp (REVERSE vs) with
          | none => (u,.Rerr (.Rabort .Rtype_error))
          | some (e',b) => if u.clock = 0 then (u,.Rerr (.Rabort .Rtimeout_error))
              else flatSem.evaluate e' (flatSem.dec_clock u) [b])
      | (u,.Rerr er) => (u,.Rerr er) := by
  have := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1 tr t (.Src .Opapp) es e
  simpa only [if_true] using this

theorem fForce (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (tr es) :
    flatSem.evaluate e t [.App tr (.Src (.ThunkOp .ForceThunk)) es] =
      match flatSem.evaluate e t (REVERSE es) with
      | (u,.Rval vs) => (match flatSem.dest_thunk vs u.refs with
            | .BadRef => (u, .Rerr (.Rabort .Rtype_error))
            | .NotThunk => (u, .Rerr (.Rabort .Rtype_error))
            | .IsThunk .Evaluated x => (u, .Rval [x])
            | .IsThunk .NotEvaluated x =>
              match flatSem.evaluate ⟨[(mlit "f", x)]⟩ u [flatSem.AppUnit (.Var_local .None (mlit "f"))] with
              | (w, .Rval vs2) =>
                (match flatSem.update_thunk vs w.refs vs2 with
                | none => (w, .Rerr (.Rabort .Rtype_error))
                | some refs => ({ w with refs := refs }, .Rval vs2))
              | (w, .Rerr err) => (w, .Rerr err))
      | (u,.Rerr er) => (u,.Rerr er) := by
  have := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1 tr t (.Src (.ThunkOp .ForceThunk)) es e
  simpa only [if_true,if_false,reduceCtorEq,flatLang.op.Src.injEq] using this

theorem fAppUnit {x : flatSem.v} :
    flatSem.evaluate ⟨[(mlit "f", x)]⟩ t [flatSem.AppUnit (.Var_local .None (mlit "f"))] =
      match flatSem.do_opapp [x,.Conv none []] with
      | none => (t,.Rerr (.Rabort .Rtype_error))
      | some (e',b) => if t.clock = 0 then (t,.Rerr (.Rabort .Rtimeout_error))
              else flatSem.evaluate e' (flatSem.dec_clock t) [b] := by
  rw [flatSem.AppUnit,fOpapp]
  simp [flatSem.evaluate_def,REVERSE,ALOOKUP,HD]

theorem inline_step (p : Pre interp g gen idxs genv s t m env e) (op es tr)
    {B : flatLang.exp} (hb : op = .Opapp → B = .App .None (.Src .Opapp) (compile_exps tr m es))
    (hc : compile_exp tr m (.App op es) = match dest_inline m op es with
            | some (p, n) => inline_app p n (compile_exps tr m es)
            | none => B) :
    flatSem.evaluate e t (compile_exps tr m [.App op es]) = flatSem.evaluate e t [B] := by
  rw [exps_one,hc]
  exact evaluate_App_inline_case p.env p.inv op es B tr hb

theorem rel_nil {vs'} (h : LIST_REL (v_rel genv) [] vs') : vs' = [] := by
  cases vs' <;> simp_all [LIST_REL]

theorem simOpapp {es} (h1 : SimE (κ := κ) interp g s env (REVERSE es))
    (h2 : ∀ (s1 : evalSem.state φ) en xs, s1.clock < s.clock → SimE (κ := κ) interp g s1 en xs) :
    SimE (κ := κ) interp g s env [.App .Opapp es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  rw [inline_step p .Opapp es tr (B := .App .None (.Src .Opapp) (compile_exps tr m es)) (fun _ => rfl)
    (by rw [compile_exp.eq_def]; simp only [reduceCtorEq,if_false]; rfl),fOpapp]
  refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
  intro g1 s1 t1 vs vs' ha hk hv hf hp
  have hc := Aux.M8PartC.evalClock ha
  simp only [Aux.M8PartC.applyOp,if_true] at hk
  split at hk
  · rename_i en b ho
    obtain ⟨m',e',tr',he,hfo⟩ := do_opapp _ _ _ _ _ ⟨ho,rel_rev hv⟩
    obtain ⟨hck,_⟩ := invariant_dec_clock hp.inv
    rw [hfo]
    dsimp only
    rw [← hck]
    split at hk
    · rename_i hz; cases hk
      rw [if_pos hz]
      exact .ofAbort hp.inv.2.2.1
    · rename_i hz
      rw [if_neg hz,← exps_one]
      have hd := Fwd.dec hp.inv hp.gen
      exact .after hd (h2 _ _ _ (by simp only [evalSem.dec_clock]; omega) _ _ _ _ _ _ _ _ _ hk
        ⟨hd.inv,he,hd.gen⟩ hr)
  · cases hk; simp at hr

theorem listRes {r r'} (h : result_rel v_rel genv r r') :
    result_rel (LIST_REL ∘ v_rel) genv (evaluate.list_result r) (evaluate.list_result r') := by
  cases h with
  | rval h => exact .rval (rel_one h)
  | rraise h => exact .rraise h
  | rabort => exact .rabort

theorem simOther {op es} (h1 : SimE (κ := κ) interp g s env (REVERSE es))
    (n1 : op ≠ .Opapp) (n2 : op ≠ .ThunkOp .ForceThunk) (n3 : op ≠ .Eval) (n4 : op ≠ .PtrEq)
    (n5 : op ≠ .AallocEmpty) (n6 : op ≠ .Env_id) :
    SimE (κ := κ) interp g s env [.App op es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  rw [inline_step p op es tr (B := .App .None (astOp_to_flatOp op) (compile_exps tr m es)) (fun h => (n1 h).elim)
    (by rw [compile_exp.eq_def]; simp only [n3,n5,n6,if_false]; rfl),
    fApp _ _ _ _ (by cases op <;> simp_all [astOp_to_flatOp]) (by cases op <;> simp_all [astOp_to_flatOp])
      (by cases op <;> simp_all [astOp_to_flatOp])]
  refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
  intro g1 s1 t1 vs vs' ha hk hv hf hp
  simp only [Aux.M8PartC.applyOp,n1,n2,n3,n4,if_false] at hk
  split at hk
  · cases hk; simp at hr
  · rename_i refs f r0 hd
    cases hk
    obtain ⟨nn,sr,ck,io,pe⟩ := hp.inv.2.2.1
    obtain ⟨r1,t2,h1,h2,h3,h4,h5,h6,h7⟩ := do_app g1 _ _ _ _ _ t1 _ ⟨hd,sr,nn,rel_rev hv,io,hp.inv.1,n5,n6⟩
    rw [h7]
    have k1 := flatProps.do_app_state_unchanged (0 : Nat) _ _ _ _ _ h7
    have k2 := flatProps.do_app_ptr_eq_oracle _ _ _ _ _ ⟨h7,by cases op <;> simp_all [astOp_to_flatOp]⟩
    have k3 := flatSem.do_app_const _ _ _ _ _ h7
    dsimp only
    refine .of ?_ (listRes h6)
    exact .same hp.inv hp.gen (.intro h2 h1 (ck.trans k3) h3 (pe.trans k2.symm)) rfl rfl rfl h4.symm k1 h5.symm

theorem simPtrEq {es} (h1 : SimE (κ := κ) interp g s env (REVERSE es)) :
    SimE (κ := κ) interp g s env [.App .PtrEq es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  rw [inline_step p .PtrEq es tr (B := .App .None (.Src .PtrEq) (compile_exps tr m es)) (fun h => by cases h)
    (by rw [compile_exp.eq_def]; simp only [reduceCtorEq,if_false]; rfl),
    fApp _ _ _ _ (by simp) (by simp) (by simp)]
  refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
  intro g1 s1 t1 vs vs' ha hk hv hf hp
  have hv := rel_rev hv
  simp only [Aux.M8PartC.applyOp,if_true,if_false,reduceCtorEq] at hk
  generalize REVERSE vs = ws at hk hv
  generalize REVERSE vs' = ws' at hv ⊢
  split at hk
  · rename_i a b
    rcases ws' with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩ <;> simp only [LIST_REL,and_false,and_true] at hv
    have hd := (do_eq _ hp.inv.1).1 a b _ x y ⟨rfl,hv.1,hv.2⟩
    obtain ⟨nn,sr,ck,io,pe⟩ := hp.inv.2.2.1
    split at hk
    · cases hk; simp at hr
    · rename_i q hq
      cases hk
      rw [hq] at hd
      cases hc : flatSem.do_cmp x y with
      | Cmp_type_error => rw [hc] at hd; cases hd
      | Cmp_val n =>
        rw [hc] at hd
        injection hd with hd
        have : flatSem.do_app t1 (.Src .PtrEq) [x,y] =
            some ({t1 with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t1.ptr_eq_oracle 0)) t1.ptr_eq_oracle},
              .Rval (flatSem.Boolv (n = 0 ∧ t1.ptr_eq_oracle 0 0))) := by
          unfold flatSem.do_app
          dsimp only
          rw [hc]
        rw [this]
        dsimp only
        refine .of (genv' := g1) ?_ (.rval (rel_one ?_))
        · exact .same hp.inv hp.gen (.intro nn sr ck io (by dsimp only; rw [pe])) rfl rfl rfl rfl rfl rfl
        · rw [pe,← hd]; exact (v_rel_lems _ hp.inv.1).1 _
  · cases hk; simp at hr

theorem fFold (e : flatSem.environment flatSem.v) (b) : ∀ (es : List flatLang.exp) (t : flatSem.state κ φ),
    flatSem.evaluate e t [FOLDR (.Let .None none) b es] =
      match flatSem.evaluate e t es with
      | (u,.Rval _) => flatSem.evaluate e u [b]
      | (u,.Rerr er) => (u,.Rerr er) := by
  intro es
  induction es with
  | nil => intro t; rw [flatSem.evaluate_def.1]; rfl
  | cons a es ih =>
    intro t
    change flatSem.evaluate e t [.Let .None none a (FOLDR (.Let .None none) b es)] = _
    rw [fLet]
    cases es with
    | nil => rcases flatSem.evaluate e t [a] with ⟨u,_|_⟩ <;> rfl
    | cons c es =>
      rw [flatSem.evaluate_def.2.1]
      rcases flatSem.evaluate e t [a] with ⟨u,vs|er⟩
      · refine (ih u).trans ?_
        dsimp only
        rcases flatSem.evaluate e u (c :: es) with ⟨w,_|_⟩ <;> rfl
      · rfl

theorem simAalloc {es} (h1 : SimE (κ := κ) interp g s env (REVERSE es)) :
    SimE (κ := κ) interp g s env [.App .AallocEmpty es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  rw [inline_step p .AallocEmpty es tr (B := FOLDR (.Let .None none)
          (.App .None (.Src .Aalloc) [.Lit .None (.IntLit 0), .Lit .None (.IntLit 0)])
          (REVERSE (compile_exps tr m es))) (fun h => by cases h)
    (by rw [compile_exp.eq_def]; simp only [if_true]; rfl),fFold]
  refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
  intro g1 s1 t1 vs vs' ha hk hv hf hp
  simp only [Aux.M8PartC.applyOp,if_false,reduceCtorEq] at hk
  split at hk
  · cases hk; simp at hr
  · rename_i refs f r0 hd
    cases hk
    have hd : refs = s1.refs ++ [.Varray []] ∧ f = s1.ffi ∧ r0 = .Rval (.Loc True (LENGTH s1.refs)) := by
      obtain ⟨_,_,_,_,h1,h2,h3⟩ := (_root_.Aux.caseAallocEmpty _ _ _ _ _).mp hd
      cases h1; cases h2; cases h3; exact ⟨rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := hd
    obtain ⟨nn,sr,ck,io,pe⟩ := hp.inv.2.2.1
    have : flatSem.evaluate e t1 [.App .None (.Src .Aalloc) [.Lit .None (.IntLit 0), .Lit .None (.IntLit 0)]] =
        ({t1 with refs := t1.refs ++ [.Varray []]},.Rval [.Loc True (LENGTH t1.refs)]) := by
      rw [fApp _ _ _ _ (by simp) (by simp) (by simp)]
      have args : flatSem.evaluate e t1 (REVERSE [.Lit .None (.IntLit 0), .Lit .None (.IntLit 0)]) =
          (t1,.Rval [.Litv (.IntLit 0),.Litv (.IntLit 0)]) := by simp [flatSem.evaluate_def,REVERSE,HD]
      have app : flatSem.do_app t1 (.Src .Aalloc) [.Litv (.IntLit 0),.Litv (.IntLit 0)] =
          some ({t1 with refs := t1.refs ++ [.Varray []]},.Rval (.Loc True (LENGTH t1.refs))) := by
        delta flatSem.do_app
        dsimp only
        have z : Num (ABS (I (0 : Int))) = 0 := by
          have := Classical.epsilon_spec (p := fun n : Nat => (0 : Int) = ↑n) ⟨0,rfl⟩
          simp only [Num,ABS,I]
          exact Int.natCast_eq_zero.mp this.symm
        rw [if_neg (by decide),z]
        rfl
      have app' : flatSem.do_app t1 (.Src .Aalloc) (REVERSE [.Litv (.IntLit 0),.Litv (.IntLit 0)]) = _ := app
      rw [args]
      simp only [app']; rfl
    rw [this]
    cases hrf : t1.refs with
    | nil => simp [hrf,NULL] at nn
    | cons a as =>
      rw [hrf] at sr
      change LIST_REL _ _ as at sr
      have hl : LENGTH s1.refs = LENGTH as := (rel_el.mp sr).1
      suffices hs : s_rel g1 {s1 with refs := s1.refs ++ [.Varray []]}
          {t1 with refs := a :: as ++ [.Varray []]} ∧ TAKE 1 (a :: as ++ [.Varray []]) = TAKE 1 t1.refs ∧
          v_rel g1 (.Loc True (LENGTH s1.refs)) (.Loc True (LENGTH (a :: as))) by
        refine .of ?_ (.rval (rel_one hs.2.2))
        exact .same hp.inv hp.gen hs.1 rfl rfl rfl rfl rfl hs.2.1
      refine ⟨.intro ?_ ?_ ck io pe,?_,?_⟩
      · simp [NULL]
      · change LIST_REL _ _ (as ++ [.Varray []])
        have app : ∀ (xs : List (store_v semanticPrimitives.v)) ys, LIST_REL (sv_rel g1) xs ys →
            LIST_REL (sv_rel g1) (xs ++ [.Varray []]) (ys ++ [.Varray []]) := by
          intro xs
          induction xs with
          | nil => intro ys h; cases ys <;> simp_all [LIST_REL]; exact .varray (by simp [LIST_REL])
          | cons x xs ih => intro ys h; cases ys <;> simp_all [LIST_REL]
        exact app _ _ sr
      · simp [hrf,TAKE]
      · rw [show LENGTH (a :: as) = LENGTH s1.refs + 1 by rw [hl]; rfl]
        exact (v_rel_more_eqns.1.2.2.1 _ _ _ _).mpr rfl

theorem simEnvId {es} (h1 : SimE (κ := κ) interp g s env (REVERSE es)) :
    SimE (κ := κ) interp g s env [.App .Env_id es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  have post : ∀ (s1 : evalSem.state φ) vs, evalSem.evaluate s env (REVERSE es) = (s1,.Rval vs) →
      Aux.M8PartC.applyOp .Env_id (REVERSE vs) s1 = (s',r) →
      ∃ a, es = [a] ∧ s' = s1 ∧
        ((∃ x y, vs = [.Conv none [x,y]] ∧ r = .Rval [.Conv none [x,y]]) ∨ ∃ en id, vs = [.Env en id]) := by
    intro s1 vs ha hk
    have hl := evalSemProps.evaluate_length.1 _ _ _ _ _ ha
    simp only [Aux.M8PartC.applyOp,if_false,reduceCtorEq] at hk
    split at hk
    · cases hk; simp at hr
    · rename_i refs f r0 hd
      cases hk
      have one : ∀ x, REVERSE vs = [x] → vs = [x] ∧ ∃ a, es = [a] := by
        intro x hx
        have : vs = [x] := by simpa [REVERSE] using congrArg List.reverse hx
        subst this
        rcases es with _|⟨a,_|⟨b,es⟩⟩ <;> simp [REVERSE,LENGTH] at hl ⊢
      obtain ⟨x,_,hw,h⟩ := (_root_.Aux.caseEnv_id _ _ _ _ _).mp hd
      obtain ⟨hv,a,ha⟩ := one _ hw
      rcases h with ⟨_,_,rfl,h1,h2⟩|⟨_,_,_,rfl,h1,h2⟩
      · cases h1; cases h2
        exact ⟨a,ha,rfl,.inl ⟨_,_,hv,rfl⟩⟩
      · cases h1; cases h2
        exact ⟨a,ha,rfl,.inr ⟨_,_,hv⟩⟩
  have comp (a) (he : es = [a]) : flatSem.evaluate e t (compile_exps tr m [.App .Env_id es]) =
      flatSem.evaluate e t (compile_exps tr m (REVERSE es)) := by
    subst he
    rw [inline_step p .Env_id [a] tr (B := compile_exp tr m a) (fun h => by cases h)
      (by rw [compile_exp.eq_def]; simp only [reduceCtorEq,if_false,if_true,exps_one]; rfl)]
    rw [show REVERSE [a] = [a] from rfl,exps_one]
  rcases ha : evalSem.evaluate s env (REVERSE es) with ⟨s1,vs|er⟩
  · rw [ha] at h
    obtain ⟨a,he,rfl,hs⟩ := post _ _ ha h
    rw [comp a he]
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simp)
    rcases hs with ⟨x,y,rfl,rfl⟩|⟨en,id,rfl⟩
    · exact o
    · obtain ⟨g1,t1,vs1,e1,r1,f1⟩ := o.val
      obtain ⟨b,_,hb⟩ := Pre.vals1 r1 rfl
      exact ((v_rel_more_eqns.1.2.2.2.2.2.2 _ _ _ _).mp hb).elim
  · rw [ha] at h; cases h
    have o := h1 _ _ _ _ _ _ tr _ _ ha p (by simpa using hr)
    by_cases he : ∃ a, es = [a]
    · obtain ⟨a,he⟩ := he
      rw [comp a he]; exact o
    · rw [inline_step p .Env_id es tr (B := .App .None (.El 0) (compile_exps tr m es)) (fun h => by cases h)
        (by
          rw [compile_exp.eq_def]; simp only [reduceCtorEq,if_false,if_true]
          rcases es with _|⟨a,_|⟨b,es⟩⟩
          · rfl
          · exact (he ⟨a,rfl⟩).elim
          · rfl),
        fApp _ _ _ _ (by simp) (by simp) (by simp),← compile_exps_reverse]
      obtain ⟨t2,er',e2⟩ := o.err
      simp only [e2]
      exact e2 ▸ o

theorem thunkRel {vs vs'} (h : s_rel genv s t) (hv : LIST_REL (v_rel genv) vs vs') :
    (semanticPrimitives.dest_thunk vs s.refs = .NotThunk ∧ flatSem.dest_thunk vs' t.refs = .NotThunk) ∨
    (semanticPrimitives.dest_thunk vs s.refs = .BadRef ∧ flatSem.dest_thunk vs' t.refs = .BadRef) ∨
    ∃ md f f' n, vs = [.Loc False n] ∧ vs' = [.Loc False (n+1)] ∧ v_rel genv f f' ∧
      semanticPrimitives.dest_thunk vs s.refs = .IsThunk md f ∧
      flatSem.dest_thunk vs' t.refs = .IsThunk md f' := by
  obtain ⟨nn,sr,ck,io,pe⟩ := h
  rcases vs with _|⟨a,_|⟨b,vs⟩⟩
  · cases rel_nil hv; exact .inl ⟨rfl,rfl⟩
  · obtain ⟨b,rfl,hb⟩ := Pre.vals1 hv rfl
    cases hb <;> try exact .inl ⟨rfl,rfl⟩
    rename_i i fl
    simp only [semanticPrimitives.dest_thunk,flatSem.dest_thunk]
    rcases readApp sr nn i with ⟨ha,hb⟩|⟨a,b,ha,hb,hr⟩
    · rw [ha,hb]; exact .inr (.inl ⟨rfl,rfl⟩)
    · rw [ha,hb]
      cases hr with
      | thunk hr =>
        rename_i md f f'
        by_cases hf : fl
        · cases md <;> simp [hf]
        · have : fl = False := by simp [hf]
          subst this
          refine .inr (.inr ⟨md,f,f',i,rfl,rfl,hr,?_⟩)
          cases md <;> simp
      | _ => exact .inl ⟨rfl,rfl⟩
  · rcases vs' with _|⟨x,_|⟨y,l⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    exact .inl ⟨by cases a <;> rfl,by cases x <;> rfl⟩

theorem simForce {es} (h1 : SimE (κ := κ) interp g s env (REVERSE es))
    (h2 : ∀ (s1 : evalSem.state φ) en xs, s1.clock < s.clock → SimE (κ := κ) interp g s1 en xs) :
    SimE (κ := κ) interp g s env [.App (.ThunkOp .ForceThunk) es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  rw [inline_step p (.ThunkOp .ForceThunk) es tr (B := .App .None (.Src (.ThunkOp .ForceThunk)) (compile_exps tr m es))
    (fun h => by cases h) (by rw [compile_exp.eq_def]; simp only [reduceCtorEq,if_false]; rfl),fForce]
  refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
  intro g1 s1 t1 vs vs' ha hk hv hf hp
  have hc := Aux.M8PartC.evalClock ha
  simp only [Aux.M8PartC.applyOp,if_true,if_false,reduceCtorEq] at hk
  rcases thunkRel hp.inv.2.2.1 (rel_rev hv) with ⟨a,_⟩|⟨a,_⟩|⟨md,f,f',n,hvs,hvs',hff,a,b⟩
  · rw [a] at hk; cases hk; simp at hr
  · rw [a] at hk; cases hk; simp at hr
  rw [a] at hk
  have hvs1 : vs' = [.Loc False (n+1)] := by simpa [REVERSE] using congrArg List.reverse hvs'
  rw [hvs'] at b
  rw [hvs] at hk
  subst hvs1
  rw [b]
  cases md with
  | Evaluated => cases hk; exact .of hp.fwd (.rval (rel_one hff))
  | NotEvaluated =>
    dsimp only at hk ⊢
    rw [fAppUnit]
    split at hk
    · rename_i en bd ho
      obtain ⟨m',e',tr',he,hfo⟩ := do_opapp g1 _ [f',.Conv none []] _ _ ⟨ho,by
        simp only [LIST_REL,and_true]; exact ⟨hff,v_conv (by simp [LIST_REL])⟩⟩
      obtain ⟨hck,_⟩ := invariant_dec_clock hp.inv
      rw [hfo]
      dsimp only
      rw [← hck]
      split at hk
      · rename_i hz; cases hk
        rw [if_pos hz]
        exact .ofAbort hp.inv.2.2.1
      · rename_i hz
        rw [if_neg hz,← exps_one]
        have hd := Fwd.dec hp.inv hp.gen
        have ih := h2 (evalSem.dec_clock s1) en [bd] (by simp only [evalSem.dec_clock]; omega)
        refine .after hd ?_
        rcases hb : evalSem.evaluate (evalSem.dec_clock s1) en [bd] with ⟨s2,xs|er⟩
        · rw [hb] at hk
          obtain ⟨g2,t2,xs',e2,r2,f2⟩ := (ih _ _ _ _ _ _ tr' _ _ hb ⟨hd.inv,he,hd.gen⟩ (by simp)).val
          simp only [e2]
          dsimp only at hk
          obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ hb
          obtain ⟨y,rfl,hy⟩ := Pre.vals1 r2 rfl
          simp only [semanticPrimitives.update_thunk,flatSem.update_thunk,if_false] at hk ⊢
          have hsr := f2.inv.2.2.1
          rcases thunkRel hsr r2 with ⟨a',b'⟩|⟨a',b'⟩|⟨_,_,_,_,_,_,_,a',b'⟩ <;> rw [a'] at hk
          · rw [b']
            dsimp only at hk ⊢
            obtain ⟨nn,sr,ck,io,pe⟩ := hsr
            split at hk
            · cases hk; simp at hr
            · rename_i rf hw
              cases hk
              obtain ⟨rs,q1,q2,q3,q4⟩ := writeHit sr nn hw (.thunk hy)
              rw [q1]
              refine .after f2 (.of ?_ (.rval r2))
              exact .same f2.inv f2.gen (.intro q3 q2 ck io pe) rfl rfl rfl rfl rfl q4.symm
          · cases hk; simp at hr
          · cases hk; simp at hr
        · rw [hb] at hk; cases hk
          have o := ih _ _ _ _ _ _ tr' _ _ hb ⟨hd.inv,he,hd.gen⟩ (by simpa using hr)
          obtain ⟨t2,er',e2⟩ := o.err
          simp only [e2]
          exact e2 ▸ o
    · cases hk; simp at hr

end

/-! ### `Eval`

The next six lemmas are also stated after `compile_correct`, where the original theory has them. -/

theorem declare_env_store_env_id {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {st : evalSem.state φ}
    {s_i1 : flatSem.state κ φ} {env : sem_env semanticPrimitives.v} {x : semanticPrimitives.v}
    {es2 : Option eval_state} {gen_id id : Nat} :
    evalSem.declare_env st.eval_state env = some (x, es2) ∧ invariant interp g gen genv idxs st s_i1 ∧
      env_gen_rel gen st.eval_state ∧ gen_id = gen.generation ∧ id = gen.next ∧
      (match src_orac_next_cfg interp st.eval_state with
        | none => True
        | some c =>
          match sptree.lookup gen_id c.envs.env_gens with
          | none => False
          | some gen' =>
            match sptree.lookup id gen' with
            | none => False
            | some e => global_env_inv genv e EMPTY env ∧ env_domain_eq e env) →
    ∃ y : flatSem.v,
      flatSem.evaluate_decs s_i1 [store_env_id gen_id id] =
        ({ s_i1 with refs := .Refv y :: TL s_i1.refs }, none) ∧
      invariant interp g { gen with next := gen.next + 1 } genv idxs { st with eval_state := es2 } s_i1 ∧
      (∃ xs, s_i1.globals = some (.Loc True 0) :: xs) ∧ v_rel genv x y ∧
      orac_forward_rel interp st.eval_state es2 := by
  rintro ⟨he,⟨hc,ht,hs,hi,⟨step,hen,hgen⟩,rel,hg,href,hin,hfin⟩,hr,rfl,rfl,hcomp⟩
  obtain ⟨u,hu⟩ : ∃ u, st.eval_state = some (EvalOracle u) := by
    cases e : st.eval_state with
    | none => simp [e,evalSem.declare_env] at he
    | some ev =>
      rw [e] at hr
      cases ev <;> first | contradiction | exact ⟨_,rfl⟩
  rw [hu] at he hi step hen hgen rel hfin hr hcomp ⊢
  obtain ⟨hgid,hlt,hid⟩ := hr
  let xs := EL u.generation u.envs
  have hxs : oEL u.generation u.envs = some xs := by
    rw [Aux.oEL_eq,List.getElem?_eq_getElem hlt]
    exact congrArg some (Aux.EL_eq _ _ hlt).symm
  simp only [evalSem.declare_env,hxs,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  let us := LUPDATE (xs ++ [env]) u.generation u.envs
  have len : LENGTH us = LENGTH u.envs := by simp [us,LENGTH,Aux.LUPDATE_eq]
  have old (i : Nat) (hl : i < LENGTH u.envs) (hne : i ≠ u.generation) :
      EL i us = EL i u.envs := by
    rw [Aux.EL_eq _ _ (show i < LENGTH us by rwa [len]),Aux.EL_eq _ _ hl]
    simp [us,Aux.LUPDATE_eq,hne.symm]
  have new : EL u.generation us = xs ++ [env] := by
    rw [Aux.EL_eq _ _ (show u.generation < LENGTH us by rwa [len])]
    simp [us,Aux.LUPDATE_eq]
  let y := flatSem.v.Conv none [.Litv (.IntLit (Int.ofNat gen.generation)),.Litv (.IntLit (Int.ofNat gen.next))]
  obtain ⟨gs,hgs⟩ : ∃ gs, s_i1.globals = some (.Loc True 0) :: gs := by
    have hh := href.1
    cases eg : s_i1.globals <;> simp [eg,TAKE] at hh ⊢
    exact hh
  refine ⟨y,?_,⟨hc,ht,?_,hi,⟨?_,?_,?_⟩,?_,hg,href,?_,hfin⟩,⟨_,hgs⟩,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := href.2
    obtain ⟨rs,hrs⟩ : ∃ rs, s_i1.refs = .Refv z :: rs := by
      cases er : s_i1.refs <;> simp [er,TAKE] at hz ⊢
      exact hz
    have look : flatSem.do_app s_i1 (.GlobalVarLookup 0) [] = some (s_i1,.Rval (.Loc True 0)) := by
      change (if 0 < LENGTH s_i1.globals ∧ IS_SOME (EL 0 s_i1.globals) then
        some (s_i1,semanticPrimitives.Rval (THE (EL 0 s_i1.globals))) else none) = _
      simp [hgs,IS_SOME,EL,HD,THE,LENGTH]
    have assign : flatSem.do_app s_i1 (.Src .Opassign) [.Loc True 0,y] =
        some ({s_i1 with refs := .Refv y :: rs},.Rval flatSem.Unitv) := by
      change (match semanticPrimitives.store_assign 0 (.Refv y) s_i1.refs with
        | some r => some ({s_i1 with refs := r},semanticPrimitives.Rval flatSem.Unitv)
        | none => none ) = _
      simp [hrs,semanticPrimitives.store_assign,semanticPrimitives.store_v_same_type,EL,HD,LUPDATE,LENGTH]
    simp [y] at assign
    simp [store_env_id,env_id_tuple,flatSem.evaluate_def,REVERSE,look,evaluate.list_result,
      HD,ALOOKUP,misc.opt_bind,hrs,TL,y]
    rw [assign]
    simp
  · cases hs with
    | intro a b c d e => exact .intro a b c d e
  · cases interp <;> exact step
  · obtain ⟨c,ec,ok,n,all⟩ := hen
    refine ⟨c,ec,ok,n.trans len.symm,?_⟩
    intro i j
    change i < LENGTH us ∧ j < LENGTH (EL i us) → _
    rw [len]
    rintro ⟨hl,hj⟩
    change ∃ a b, sptree.lookup i c.envs.env_gens = some a ∧ sptree.lookup j a = some b ∧
      global_env_inv genv b EMPTY (EL j (EL i us)) ∧ env_domain_eq b (EL j (EL i us))
    by_cases h : i = u.generation
    · subst i
      rw [new] at hj ⊢
      by_cases lt : j < LENGTH xs
      · rw [below lt]
        exact all _ _ ⟨hl,lt⟩
      have eq : j = LENGTH xs := by simp [LENGTH] at hj lt ⊢; omega
      rw [eq,show EL (LENGTH xs) (xs ++ [env]) = env from after xs [env] 0]
      simp only [ec,hgid,hid] at hcomp
      split at hcomp <;> try contradiction
      split at hcomp <;> try contradiction
      rename_i e' he'
      refine ⟨_,e',?_,he',hcomp⟩
      assumption
    · rw [old i hl h] at hj ⊢
      exact all i j ⟨hl,hj⟩
  · change u.generation < LENGTH us
    rwa [len]
  · cases interp <;> exact rel
  · intro i h
    exact Nat.lt_succ_of_lt (hin i h)
  · unfold y
    rw [hgid,hid]
    apply (v_rel_eqns.2.1 _ _ _ _).mpr
    exact .inr ⟨_,rfl,rfl,⟨(v_rel_eqns.1 _ _ _).mpr rfl,(v_rel_eqns.1 _ _ _).mpr rfl,trivial⟩⟩
  · exact orac_config_envs_subspt_refl (interp := interp) (es1 := some (EvalOracle u))
  · exact ⟨_,rfl,rfl,Nat.le_of_eq len.symm,fun i h => old i (Nat.lt_trans h hlt) (Nat.ne_of_lt h)⟩

theorem pmatch_rows_drop_4 {κ φ α : Type} {vs : List flatSem.v} {b w : varN} {exp : α}
    {st : flatSem.state κ φ} :
    LENGTH vs = 6 →
    flatSem.pmatch_rows [(.Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar b, .Pvar w], exp)] st
        (.Conv none vs) =
      .Match ([(w, LAST vs), (b, EL 4 vs)],
        .Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar b, .Pvar w], exp) := by
  rcases vs with _|⟨a,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨z,t⟩⟩⟩⟩⟩⟩⟩ <;> simp [LENGTH]
  have h : flatSem.pmatch_stamps_ok (α := flatLang.ctor_id) (β := Nat) none none 6 6 := .tuple rfl
  simp [flatSem.pmatch_rows,flatSem.pmatch,flatSem.pmatch_list,LENGTH,h,OPTION_MAP,LAST,EL,HD,TL]

theorem drop_4_via_el {α : Type} [Nonempty α] {vs : List α} :
    LENGTH vs = 6 → [EL 4 vs, LAST vs] = DROP 4 vs := by
  rcases vs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;> simp [LENGTH] <;> exact ⟨rfl,rfl⟩

theorem invariant_env_gen_inv {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env} {idx end_idx : next_indices}
    {os : set (Nat × idx_types)} {s : evalSem.state φ} {s_i1 : flatSem.state κ φ} :
    invariant interp g gen genv (idx, end_idx, os) s s_i1 → env_gen_inv gen := by
  exact fun h => h.2.2.2.2.2.2.2.2.1

theorem compile_decs_future_rel {κ : Type} {interp : Option (semanticPrimitives.v → Option (config × κ))}
    {t : List mlstring} {n n2 : Nat} {next next2 : next_indices} {env env2 : environment}
    {envs envs2 : environment_generation_store} {ds : List ast.dec} {ds2 : List flatLang.exp}
    {eval_state : Option eval_state} :
    compile_decs t n next env envs ds = (n2, next2, env2, envs2, ds2) ∧
      env_gen_future_rel interp envs2 eval_state ∧ env_gen_inv envs →
    env_gen_future_rel interp envs eval_state := by
  rintro ⟨h,hf,hi⟩
  have he := compile_decs_generation _ _ _ _ _ _ _ _ _ _ _ h
  have hs := (compile_decs_env_gen_inv _ _ _ _ _ _ _ _ _ _ _ ⟨h,hi⟩).2
  unfold env_gen_future_rel at *
  split at hf <;> simp_all
  obtain ⟨t,ht,hu⟩ := hf
  exact ⟨t,ht,sub_trans hs hu⟩

theorem env_gen_future_rel_forward {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {envs : environment_generation_store}
    {eval_state eval_state2 : Option evalSem.eval_state} :
    env_gen_future_rel interp envs eval_state ∧ orac_forward_rel interp eval_state eval_state2 →
    env_gen_future_rel interp envs eval_state2 := by
  rintro ⟨h,hs,_⟩
  unfold env_gen_future_rel at *
  unfold orac_config_envs_subspt at hs
  cases he : src_orac_next_cfg interp eval_state <;> cases hf : src_orac_next_cfg interp eval_state2 <;>
    simp_all [OPTREL]
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t,sub_iff.mp hs _ _ ht,hu⟩

section
variable {κ φ : Type} [Nonempty κ]
  (interp : Option (semanticPrimitives.v → Option (config × κ))) (g : List ast.dec → List ast.dec)

/-- State part of the declaration simulation, for results that do not abort. -/
structure FwdD (gen' : environment_generation_store)
    (idxs' : next_indices × next_indices × set (Nat × idx_types)) (genv genv' : global_env)
    (s s' : evalSem.state φ) (t' : flatSem.state κ φ) : Prop where
  inv : invariant interp g gen' genv' idxs' s' t'
  orac : orac_forward_rel interp s.eval_state s'.eval_state
  c : SUBMAP genv.c genv'.c
  tys : SUBMAP genv.tys genv'.tys
  v : subglobals genv.v genv'.v

/-- Conclusion of the declaration simulation. -/
def OutD (gen' : environment_generation_store)
    (idxs' : next_indices × next_indices × set (Nat × idx_types)) (genv : global_env) (m' : environment)
    (s s' : evalSem.state φ) (r : result (sem_env semanticPrimitives.v) semanticPrimitives.v)
    (x : flatSem.state κ φ × Option (semanticPrimitives.error_result flatSem.v)) : Prop :=
  ∃ genv', s_rel genv' s' x.1 ∧ (¬ abort r → FwdD interp g gen' idxs' genv genv' s s' x.1) ∧
    (∀ env', r = .Rval env' → x.2 = none ∧ env_domain_eq m' env' ∧ env_gen_rel gen' s'.eval_state ∧
      global_env_inv genv' m' EMPTY env') ∧
    ∀ er, r = .Rerr er → ∃ er', x.2 = some er' ∧
      result_rel (fun (_ : global_env) (_ _ : Unit) => True) genv' (.Rerr er) (.Rerr er')

/-- Simulation of `evaluate_decs`. -/
def SimD (s : evalSem.state φ) (env : sem_env semanticPrimitives.v) (ds : List ast.dec) : Prop :=
  ∀ s' r path n idx end_idx os m (t : flatSem.state κ φ) idx' m' ds' n' genv gen gen',
    evalSem.evaluate_decs s env ds = (s', r) → invariant interp g gen genv (idx, end_idx, os) s t →
    compile_decs path n idx m gen ds = (n', idx', m', gen', ds') →
    global_env_inv genv m EMPTY env → env_domain_eq m env → r ≠ .Rerr (.Rabort .Rtype_error) →
    env_gen_rel gen s.eval_state → env_gen_future_rel interp gen' s.eval_state → idx_prev idx' end_idx →
    OutD interp g gen' (idx', end_idx, os) genv m' s s' r (flatSem.evaluate_decs t ds')
end

section
variable {κ φ : Type} [Nonempty κ]
  {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
  {gen : environment_generation_store}
  {idxs : next_indices × next_indices × set (Nat × idx_types)} {genv genv' : global_env}
  {s s' s'' : evalSem.state φ} {t t' : flatSem.state κ φ} {m : environment}
  {env : sem_env semanticPrimitives.v} {e : flatSem.environment flatSem.v}

theorem fDecsNil : flatSem.evaluate_decs t [] = (t,none) := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _

theorem fDecsCons {d ds} : flatSem.evaluate_decs t (d :: ds) =
    match flatSem.evaluate_dec t d with
    | (u,none) => flatSem.evaluate_decs u ds
    | (u,some er) => (u,some er) := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _

theorem fDecsApp {ds2} : ∀ (ds : List flatLang.exp) (t : flatSem.state κ φ),
    flatSem.evaluate_decs t (ds ++ ds2) =
    match flatSem.evaluate_decs t ds with
    | (u,none) => flatSem.evaluate_decs u ds2
    | (u,some er) => (u,some er) := by
  intro ds
  induction ds with
  | nil => intro t; rw [fDecsNil]; rfl
  | cons d ds ih =>
    intro t
    rw [List.cons_append,fDecsCons,fDecsCons]
    rcases flatSem.evaluate_dec t d with ⟨u,_|_⟩
    · exact ih u
    · rfl

theorem fAlloc (idx : next_indices) (c : config) :
    flatSem.evaluate_dec t (glob_alloc idx c) =
      ({t with globals := t.globals ++ REPLICATE (idx.vidx - c.next.vidx) none},none) := by
  have alloc : flatSem.do_app t (.GlobalVarAlloc (idx.vidx - c.next.vidx)) [] =
      some ({t with globals := t.globals ++ REPLICATE (idx.vidx - c.next.vidx) none},.Rval flatSem.Unitv) := rfl
  simp [glob_alloc,flatSem.evaluate_def,REVERSE,alloc,evaluate.list_result,flatSem.Unitv]

theorem changeRef {st : evalSem.state φ} {st' : flatSem.state κ φ} {y : flatSem.v}
    (h : invariant interp g gen genv idxs st st') :
    invariant interp g gen genv idxs st { st' with refs := .Refv y :: TL st'.refs } := by
  obtain ⟨a,b,⟨_,c,d,e,f⟩,h,i,j,k,⟨l,_⟩,m⟩ := h
  exact ⟨a,b,.intro (by simp [NULL]) c d e f,h,i,j,k,⟨l,y,rfl⟩,m⟩

theorem bytes_words : mlit "bytes" ≠ mlit "words" := by intro h; cases h

/-- The body of the compiled `Eval`, after its arguments. -/
theorem fEvalRow (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (ces : List flatLang.exp) :
    flatSem.evaluate e t [.Mat .None (.Con .None none ces)
          [(.Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar (mlit "bytes"), .Pvar (mlit "words")],
            .Let .None none
              (.App .None (.Src .Eval) (MAP (.Var_local .None) [mlit "bytes", mlit "words"]))
              (.Let .None (some (mlit "r")) (.App .None (.GlobalVarLookup 0) [])
                (.App .None (.El 0) [.Var_local .None (mlit "r")])))]] =
      match flatSem.evaluate e t (REVERSE ces) with
      | (u,.Rval vs) =>
        if LENGTH vs = 6 then
          flatSem.evaluate {e with v := [(mlit "words",LAST (REVERSE vs)),(mlit "bytes",EL 4 (REVERSE vs))] ++ e.v} u
            [.Let .None none
              (.App .None (.Src .Eval) (MAP (.Var_local .None) [mlit "bytes", mlit "words"]))
              (.Let .None (some (mlit "r")) (.App .None (.GlobalVarLookup 0) [])
                (.App .None (.El 0) [.Var_local .None (mlit "r")]))]
        else (flatSem.evaluate e t [.Mat .None (.Con .None none ces)
          [(.Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar (mlit "bytes"), .Pvar (mlit "words")],
            .Let .None none
              (.App .None (.Src .Eval) (MAP (.Var_local .None) [mlit "bytes", mlit "words"]))
              (.Let .None (some (mlit "r")) (.App .None (.GlobalVarLookup 0) [])
                (.App .None (.El 0) [.Var_local .None (mlit "r")])))]])
      | (u,.Rerr er) => (u,.Rerr er) := by
  rcases h : flatSem.evaluate e t (REVERSE ces) with ⟨u,vs|er⟩
  · dsimp only
    split
    · rename_i hl
      rw [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,fCon,h]
      dsimp only
      rw [show HD [flatSem.v.Conv none (REVERSE vs)] = .Conv none (REVERSE vs) from rfl,
        pmatch_rows_drop_4 (by simpa [REVERSE,LENGTH] using hl)]
      dsimp only
      rw [if_pos (by
        simp only [flatLang.pat_bindings,flatLang.pats_bindings,Aux.ALL_DISTINCT_iff]
        simp [Ne.symm bytes_words])]
    · rfl
  · dsimp only
    rw [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1,fCon,h]

theorem fEvalApp (e : flatSem.environment flatSem.v) (t : flatSem.state κ φ) (a b : flatSem.v)
    (hw : ALOOKUP e.v (mlit "words") = some b) (hb : ALOOKUP e.v (mlit "bytes") = some a) :
    flatSem.evaluate e t [.App .None (.Src .Eval) (MAP (.Var_local .None) [mlit "bytes", mlit "words"])] =
      match flatSem.do_eval [a,b] t.eval_config with
      | none => (t,.Rerr (.Rabort .Rtype_error))
      | some (ds,ec,rv) =>
        if t.clock = 0 then ({t with eval_config := ec, ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle},
          .Rerr (.Rabort .Rtimeout_error))
        else match flatSem.evaluate_decs (flatSem.dec_clock
            {t with eval_config := ec, ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle}) ds with
          | (u,none) => (u,.Rval [rv])
          | (u,some er) => (u,.Rerr er) := by
  have h := flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.1 .None t (.Src .Eval)
    (MAP (.Var_local .None) [mlit "bytes", mlit "words"]) e
  rw [h]
  have args : flatSem.evaluate e t (REVERSE (MAP (flatLang.exp.Var_local .None) [mlit "bytes", mlit "words"])) =
      (t,.Rval [b,a]) := by
    simp [MAP,REVERSE,flatSem.evaluate_def,hw,hb,HD]
  rw [args]
  simp only [reduceCtorEq,flatLang.op.Src.injEq,if_false,if_true]
  rfl

/-- Source side of `Eval`, when the evaluation state is an oracle. -/
theorem srcEval {vs : List semanticPrimitives.v} {u} (hu : s.eval_state = some (EvalOracle u)) :
    Aux.M8PartC.applyOp .Eval vs s =
      match evalSem.do_eval vs s.eval_state with
      | none => (s,.Rerr (.Rabort .Rtype_error))
      | some (en,ds,es) =>
        if s.clock = 0 then ({s with eval_state := es, ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle},
          .Rerr (.Rabort .Rtimeout_error))
        else
          match evalSem.evaluate_decs (evalSem.dec_clock
            {s with eval_state := es, ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle}) en ds with
            | (w, .Rval en') =>
              match evalSem.declare_env w.eval_state (semanticPrimitives.extend_dec_env en' en) with
              | some (x, es) =>
                ({ w with eval_state := evalSem.reset_env_generation s.eval_state es }, .Rval [x])
              | none => (w, .Rerr (.Rabort .Rtype_error))
            | (w, .Rerr (.Rabort a)) => (w, .Rerr (.Rabort a))
            | (w, .Rerr (.Rraise x)) =>
              ({ w with eval_state := evalSem.reset_env_generation s.eval_state w.eval_state }, .Rerr (.Rraise x)) := by
  have h1 : evalSem.do_eval_init vs s.eval_state (itself.the_value : itself φ) = none := by rw [hu]; rfl
  have h2 : evalSem.do_eval_fail vs s.eval_state = none := by rw [hu]; rfl
  have h3 : ∀ x, evalSem.eval_result s.eval_state x = x := by rw [hu]; intro x; rfl
  simp only [Aux.M8PartC.applyOp,if_true,if_false,reduceCtorEq,h1,h2,h3,evalSem.do_eval_res]
  rcases evalSem.do_eval vs s.eval_state with _|⟨en,ds,es⟩
  · rw [hu]
  · rfl

theorem fEl {tr} {x : flatSem.v} {b : Prop} {rs xs} (hx : ALOOKUP e.v (mlit "r") = some (.Loc b 0))
    (hr : t.refs = .Refv x :: rs) (_ : xs = [flatLang.exp.Var_local tr (mlit "r")]) :
    flatSem.evaluate e t [.App tr (.El 0) xs] = (t,.Rval [x]) := by
  subst xs
  have app : flatSem.do_app t (.El 0) [.Loc b 0] = some (t,.Rval x) := by
    change (if (0 : Nat) ≠ 0 then none else
      match semanticPrimitives.store_lookup 0 t.refs with
      | some (.Refv x) => some (t,semanticPrimitives.result.Rval x)
      | _ => none) = _
    rw [hr]
    simp [semanticPrimitives.store_lookup,LENGTH,EL,HD]
  simp [flatSem.evaluate_def,REVERSE,hx,app,evaluate.list_result]

set_option maxHeartbeats 1000000 in
theorem simEval {es} (h1 : SimE (κ := κ) interp g s env (REVERSE es))
    (h2 : ∀ (s1 : evalSem.state φ) en ds, s1.clock < s.clock → SimD (κ := κ) interp g s1 en ds) :
    SimE (κ := κ) interp g s env [.App .Eval es] := by
  intro s' r genv m e t tr gen idxs h p hr
  rw [Aux.M8PartC.stepApp] at h
  rw [inline_step p .Eval es tr (B := .Mat .None (.Con .None none (compile_exps tr m es))
          [(.Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar (mlit "bytes"), .Pvar (mlit "words")],
            .Let .None none
              (.App .None (.Src .Eval) (MAP (.Var_local .None) [mlit "bytes", mlit "words"]))
              (.Let .None (some (mlit "r")) (.App .None (.GlobalVarLookup 0) [])
                (.App .None (.El 0) [.Var_local .None (mlit "r")])))]) (fun h => by cases h)
    (by rw [compile_exp.eq_def]; simp only [reduceCtorEq,if_false,if_true]; rfl),fEvalRow]
  refine bindL h1 p h hr (compile_exps_reverse _ _) ?_
  intro g1 s1 t1 vs vs' ha hk hv hf hp
  have hc := Aux.M8PartC.evalClock ha
  have hw := rel_rev hv
  obtain ⟨u,hu⟩ : ∃ u, s1.eval_state = some (EvalOracle u) := by
    cases hs : s1.eval_state with
    | none =>
      exfalso
      simp [Aux.M8PartC.applyOp,hs,evalSem.do_eval_init,evalSem.do_eval_fail,evalSem.do_eval_res,
        evalSem.do_eval] at hk
      exact hr hk.2.symm
    | some ev =>
      have orc := hp.inv.2.2.2.2.2.1
      rw [hs] at orc
      obtain ⟨_,u,_,h⟩ := orac_rel_SOME_eval orc
      exact ⟨u,by rw [h]⟩
  rw [srcEval hu] at hk
  rcases hd : evalSem.do_eval (REVERSE vs) s1.eval_state with _|⟨en,ds,es0⟩
  · rw [hd] at hk; cases hk; simp at hr
  rw [hd] at hk
  dsimp only at hk
  obtain ⟨g2,eid,c,decs',ec,c',idx,end_idx,_,other,hix,h4,h6,hinc,_,inv2,gr,fut,gi,gd,nc,ip,sc,st,sg,sub,call⟩ :=
    do_eval (γ := Unit) _ ⟨hd,hp.inv,hw⟩
  subst hix
  rw [if_pos (by simpa [REVERSE,LENGTH] using h6),fLet,
    fEvalApp _ _ (EL 4 (REVERSE vs')) (LAST (REVERSE vs')) (by simp [ALOOKUP])
      (by simp [ALOOKUP,Ne.symm bytes_words]),
    drop_4_via_el h6,h4]
  dsimp only
  have ck : s1.clock = t1.clock := by cases hp.inv.2.2.1; assumption
  by_cases hz : s1.clock = 0
  · rw [if_pos hz] at hk
    rw [if_pos (ck ▸ hz)]
    cases hk
    obtain ⟨a1,a2,a3,a4,a5⟩ := hp.inv.2.2.1
    exact .ofAbort (genv' := g1) (s_rel.intro (s' := {t1 with eval_config := ec
                                                              ptr_eq_oracle := misc.shift_seq 1 t1.ptr_eq_oracle})
      a1 a2 ck a4 (by dsimp only; rw [a5]))
  rw [if_neg hz] at hk
  rw [if_neg (by rwa [← ck])]
  rcases hcd : compile_decs [] 1 c.next (lookup_env_id eid c.envs)
      { next := 0, generation := c.envs.next, envs := .LN } ds with ⟨n1,nx,m1,gen1,p1⟩
  rw [hcd] at fut
  simp only [inc_compile_prog,hcd,Prod.mk.injEq] at hinc
  obtain ⟨hc',rfl⟩ := hinc
  subst hc'
  rw [List.cons_append,fDecsCons,fAlloc]
  dsimp only
  rw [fDecsApp]
  rcases hev : evalSem.evaluate_decs (evalSem.dec_clock
      {s1 with eval_state := es0, ptr_eq_oracle := misc.shift_seq 1 s1.ptr_eq_oracle}) en ds with ⟨w,res⟩
  rw [hev] at hk
  have hres : res ≠ .Rerr (.Rabort .Rtype_error) := by
    rintro rfl
    dsimp only at hk
    cases hk; simp at hr
  obtain ⟨g3,sr3,fwd3,val3,err3⟩ := h2 (evalSem.dec_clock
      {s1 with eval_state := es0, ptr_eq_oracle := misc.shift_seq 1 s1.ptr_eq_oracle}) en ds
    (by simp only [evalSem.dec_clock]; omega) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hev
    (invariant_dec_clock inv2).2 hcd gi gd hres gr fut idx_prev_refl
  have link : ∀ {w' : evalSem.state φ} {u' : flatSem.state κ φ} {gn},
      invariant interp g gn g3 (nx,nx,UNION (idx_block idx end_idx) other) w' u' →
      orac_forward_rel interp es0 w'.eval_state →
      SUBMAP g2.c g3.c → SUBMAP g2.tys g3.tys → subglobals g2.v g3.v → ∀ y,
      Fwd interp g gen (idx,end_idx,other) g1 g3 s1
        {w' with eval_state := evalSem.reset_env_generation s1.eval_state w'.eval_state}
        {u' with refs := .Refv y :: TL u'.refs} ∧
      Fwd interp g gen (idx,end_idx,other) g1 g3 s1
        {w' with eval_state := evalSem.reset_env_generation s1.eval_state w'.eval_state} u' := by
    intro w' u' gn i o a b d y
    obtain ⟨e1,e2,e3⟩ := invariant_end_eval ⟨i,hp.inv,o,ip,sub,call⟩
    exact ⟨⟨changeRef e1,e3 hp.gen,e2,sub_tr sc a,sub_tr st b,subglobals_trans _ _ _ ⟨sg,d⟩⟩,
      ⟨e1,e3 hp.gen,e2,sub_tr sc a,sub_tr st b,subglobals_trans _ _ _ ⟨sg,d⟩⟩⟩
  simp only [flatSem.dec_clock] at sr3 fwd3 val3 err3 ⊢
  generalize hx : flatSem.evaluate_decs _ p1 = x at sr3 fwd3 val3 err3 ⊢
  obtain ⟨u1,xo⟩ := x
  dsimp only at sr3 fwd3 val3 err3 ⊢
  rcases res with en'|er
  · obtain ⟨rfl,dom3,gr3,gi3⟩ := val3 _ rfl
    have F := fwd3 (by simp [abort])
    dsimp only at hk ⊢
    rcases hde : evalSem.declare_env w.eval_state (semanticPrimitives.extend_dec_env en' en) with _|⟨x,es2⟩
    · rw [hde] at hk; cases hk; simp at hr
    rw [hde] at hk
    cases hk
    have hgen := compile_decs_generation _ _ _ _ _ _ _ _ _ _ _ hcd
    dsimp only at hgen
    obtain ⟨y,hy,inv4,⟨xs,hglob⟩,hxy,ofr⟩ := declare_env_store_env_id ⟨hde,F.inv,gr3,rfl,rfl,by
      have o := F.orac.1
      change orac_config_envs_subspt interp es0 w.eval_state at o
      unfold orac_config_envs_subspt at o
      rw [nc] at o
      cases hs : src_orac_next_cfg interp w.eval_state with
      | none => trivial
      | some c2 =>
        rw [hs] at o
        simp only [OPTREL] at o
        have o : sptree.subspt (sptree.insert c.envs.next
          (sptree.insert gen1.next (extend_env m1 (lookup_env_id eid c.envs)) gen1.envs) c.envs.env_gens)
          c2.envs.env_gens := by simpa using o
        have l := sub_iff.mp o _ _ (Aux.lookup_insert_same _ _ _)
        rw [← hgen] at l
        simp only [l,Aux.lookup_insert_same]
        exact ⟨global_env_inv_append _ _ _ _ _ ⟨dom3,gi3,global_env_inv_weak _ _ _ _ _ ⟨gi,F.c,F.tys,F.v⟩⟩,
          env_domain_eq_append ⟨dom3,gd⟩⟩⟩
    rw [hy]
    dsimp only
    rw [fLet,fGlob _ _ (v := .Loc True 0) (by simp [hglob,LENGTH]) (by simp [hglob,EL,HD])]
    dsimp only
    rw [fEl (b := True) (x := y) (by simp [misc.opt_bind,ALOOKUP,HD]) rfl rfl]
    exact .of (link inv4 (orac_forward_rel_trans ⟨F.orac,ofr⟩) F.c F.tys F.v y).1 (.rval (rel_one hxy))
  · obtain ⟨er',rfl,hrr⟩ := err3 _ rfl
    cases er with
    | Rabort a =>
      cases hrr; cases hk
      exact .ofAbort sr3
    | Rraise v =>
      cases hrr with | rraise hvv =>
      cases hk
      have F := fwd3 (by simp [abort])
      exact .of (link F.inv F.orac F.c F.tys F.v (.Loc True 0)).2 (.rraise hvv)

end

/-! ### Declarations -/

section
variable {κ φ : Type} [Nonempty κ]
  {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
  {gen gen' gen1 : environment_generation_store}
  {idxs idxs' : next_indices × next_indices × set (Nat × idx_types)} {genv genv' : global_env}
  {s s' s'' : evalSem.state φ} {t t' : flatSem.state κ φ} {m m' : environment}
  {env : sem_env semanticPrimitives.v} {e : flatSem.environment flatSem.v}

theorem emptyDom : env_domain_eq empty_env ({v := nsEmpty, c := nsEmpty} : sem_env semanticPrimitives.v) := by
  simp [env_domain_eq,empty_env,namespaceProps.nsDom_nsEmpty,namespaceProps.nsDomMod_nsEmpty]

theorem emptyInv : global_env_inv genv empty_env EMPTY {v := nsEmpty, c := nsEmpty} := by
  rw [v_rel_global_eqn]
  simp [namespaceProps.nsLookup_nsEmpty]

theorem FwdD.trans (h : FwdD interp g gen1 idxs genv genv' s s' t) {genv'' : global_env}
    (k : FwdD interp g gen' idxs' genv' genv'' s' s'' t') : FwdD interp g gen' idxs' genv genv'' s s'' t' :=
  ⟨k.inv,orac_forward_rel_trans ⟨h.orac,k.orac⟩,sub_tr h.c k.c,sub_tr h.tys k.tys,
    subglobals_trans _ _ _ ⟨h.v,k.v⟩⟩

theorem FwdD.refl (h : invariant interp g gen genv idxs s t) : FwdD interp g gen idxs genv genv s s t :=
  ⟨h,orac_forward_rel_refl,sub_refl _,sub_refl _,subglobals_refl _⟩

theorem OutD.val {env'} (h : FwdD interp g gen' idxs' genv genv' s s' t') (hg : env_gen_rel gen' s'.eval_state)
    (hd : env_domain_eq m' env') (hi : global_env_inv genv' m' EMPTY env') :
    OutD interp g gen' idxs' genv m' s s' (.Rval env') (t',none) :=
  ⟨genv',h.inv.2.2.1,fun _ => h,fun _ e => by cases e; exact ⟨rfl,hd,hg,hi⟩,fun _ e => by cases e⟩

theorem OutD.ofAbort {a} (h : s_rel genv' s' t') :
    OutD interp g gen' idxs' genv m' s s' (.Rerr (.Rabort a)) (t',some (.Rabort a)) :=
  ⟨genv',h,fun n => (n trivial).elim,fun _ e => by (cases e),fun _ e => by cases e; exact ⟨_,rfl,.rabort⟩⟩

theorem OutD.raise {x y} (h : FwdD interp g gen' idxs' genv genv' s s' t') (hv : v_rel genv' x y) :
    OutD interp g gen' idxs' genv m' s s' (.Rerr (.Rraise x)) (t',some (.Rraise y)) :=
  ⟨genv',h.inv.2.2.1,fun _ => h,fun _ e => by (cases e),fun _ e => by cases e; exact ⟨_,rfl,.rraise hv⟩⟩

theorem OutD.after {r x} (h : FwdD interp g gen1 idxs genv genv' s s' t)
    (k : OutD interp g gen' idxs' genv' m' s' s'' r x) : OutD interp g gen' idxs' genv m' s s'' r x := by
  obtain ⟨a,b,c,d⟩ := k
  exact ⟨a,b,fun n => h.trans (c n),d⟩

/-- Change the index range, the generation store and the map in the conclusion for an error. -/
theorem OutD.shrink {l l' rr os er x} (h : OutD interp g gen1 (l,rr,os) genv m s s' (.Rerr er) x)
    (h1 : idx_prev l l') (h2 : idx_prev l' rr) (h3 : env_gen_inv gen1 → env_gen_inv gen') :
    OutD interp g gen' (l',rr,os) genv m' s s' (.Rerr er) x := by
  obtain ⟨a,b,c,d,k⟩ := h
  refine ⟨a,b,fun n => ?_,fun _ e => by (cases e),k⟩
  obtain ⟨i,o,p,q,v⟩ := c n
  exact ⟨invariant_idx_range_shrink_gen ⟨i,h1,h2,h3⟩,o,p,q,v⟩

/-- Two groups of declarations one after the other. -/
theorem simSeq {xs ys r path n n1 n2 idx idx1 idx2 end_idx os m1 m2 d1 d2 gen2}
    {F : sem_env semanticPrimitives.v → sem_env semanticPrimitives.v → sem_env semanticPrimitives.v}
    (h1 : SimD (κ := κ) interp g s env xs)
    (h2 : ∀ (t : evalSem.state φ) en, t.clock ≤ s.clock → SimD (κ := κ) interp g t en ys)
    (h : (match evalSem.evaluate_decs s env xs with
      | (u,.Rval x) =>
        match evalSem.evaluate_decs u (semanticPrimitives.extend_dec_env x env) ys with
        | (w,.Rval y) => (w,.Rval (F x y))
        | (w,.Rerr er) => (w,.Rerr er)
      | (u,.Rerr er) => (u,.Rerr er)) = (s',r))
    (hi : invariant interp g gen genv (idx,end_idx,os) s t)
    (c1 : compile_decs path n idx m gen xs = (n1,idx1,m1,gen1,d1))
    (c2 : compile_decs path n1 idx1 (extend_env m1 m) gen1 ys = (n2,idx2,m2,gen2,d2))
    (hge : global_env_inv genv m EMPTY env) (hd : env_domain_eq m env)
    (hr : r ≠ .Rerr (.Rabort .Rtype_error)) (hg : env_gen_rel gen s.eval_state)
    (hf : env_gen_future_rel interp gen2 s.eval_state) (hx : idx_prev idx2 end_idx)
    (hF : ∀ gv x y, env_domain_eq m1 x → env_domain_eq m2 y → global_env_inv gv m1 EMPTY x →
      global_env_inv gv m2 EMPTY y → env_domain_eq m' (F x y) ∧ global_env_inv gv m' EMPTY (F x y)) :
    OutD interp g gen2 (idx2,end_idx,os) genv m' s s' r (flatSem.evaluate_decs t (d1 ++ d2)) := by
  have gi1 := (compile_decs_env_gen_inv _ _ _ _ _ _ _ _ _ _ _ ⟨c1,invariant_env_gen_inv hi⟩).1
  have gi2 := fun h => (compile_decs_env_gen_inv _ _ _ _ _ _ _ _ _ _ _ ⟨c2,h⟩).1
  have p2 := compile_decs_idx_prev _ _ _ _ _ _ _ _ _ _ _ c2
  have f1 := compile_decs_future_rel ⟨c2,hf,gi1⟩
  rcases a : evalSem.evaluate_decs s env xs with ⟨u,x|er⟩
  · rw [a] at h
    obtain ⟨g1,s1,f,v,_⟩ := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hi c1 hge hd (by simp) hg f1
      (idx_prev_trans ⟨p2,hx⟩)
    obtain ⟨n0,e1,e2,e3⟩ := v _ rfl
    have f := f (by simp [abort])
    rw [fDecsApp]
    rcases b : flatSem.evaluate_decs t d1 with ⟨t1,o⟩
    rw [b] at n0 f
    dsimp only at n0 f h ⊢
    subst n0
    dsimp only
    have ck := Aux.M8PartC.decsClock a
    refine .after f ?_
    have ge' := global_env_inv_append _ _ _ _ _ ⟨e1,e3,global_env_inv_weak _ _ _ _ _ ⟨hge,f.c,f.tys,f.v⟩⟩
    have run := fun s2 r2 b hr2 => h2 u (semanticPrimitives.extend_dec_env x env) ck s2 r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ b f.inv c2
      ge' (env_domain_eq_append ⟨e1,hd⟩) hr2 e2 (env_gen_future_rel_forward ⟨hf,f.orac⟩) hx
    rcases b : evalSem.evaluate_decs u (semanticPrimitives.extend_dec_env x env) ys with ⟨w,y|er⟩
    · rw [b] at h; cases h
      obtain ⟨g2,k1,k2,k3,k4⟩ := run _ _ b (by simp)
      refine ⟨g2,k1,k2,fun _ e => ?_,fun _ e => by (cases e)⟩
      cases e
      obtain ⟨q1,q2,q3,q4⟩ := k3 _ rfl
      have k2 := k2 (by simp [abort])
      obtain ⟨z1,z2⟩ := hF g2 x y e1 q2 (global_env_inv_weak _ _ _ _ _ ⟨e3,k2.c,k2.tys,k2.v⟩) q4
      exact ⟨q1,z1,q3,z2⟩
    · rw [b] at h; cases h
      obtain ⟨g2,k1,k2,k3,k4⟩ := run _ _ b (by simpa using hr)
      exact ⟨g2,k1,k2,fun _ e => by (cases e),k4⟩
  · rw [a] at h; cases h
    have o := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hi c1 hge hd hr hg f1 (idx_prev_trans ⟨p2,hx⟩)
    obtain ⟨er',he,_⟩ := o.choose_spec.2.2.2 _ rfl
    rw [fDecsApp]
    rcases b : flatSem.evaluate_decs t d1 with ⟨t1,o1⟩
    rw [b] at he o
    dsimp only at he
    subst he
    exact o.shrink p2 hx gi2

theorem simDnil : SimD (κ := κ) interp g s env [] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h; cases h
  rw [compile_decs] at hc; cases hc
  rw [fDecsNil]
  exact .val (.refl hi) hg emptyDom emptyInv

theorem simDcons {a b ds} (h1 : SimD (κ := κ) interp g s env [a])
    (h2 : ∀ (t : evalSem.state φ) en, t.clock ≤ s.clock → SimD (κ := κ) interp g t en (b :: ds)) :
    SimD (κ := κ) interp g s env (a :: b :: ds) := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [Aux.M8PartC.stepDecs] at h
  rw [compile_decs] at hc
  rcases c1 : compile_decs path n idx m gen [a] with ⟨n1,idx1,m1,gen1,d1⟩
  rcases c2 : compile_decs path n1 idx1 (extend_env m1 m) gen1 (b :: ds) with ⟨n2,idx2,m2,gen2,d2⟩
  simp only [c1,c2] at hc
  cases hc
  refine simSeq (F := fun x y => semanticPrimitives.extend_dec_env y x) h1 h2 ?_ hi c1 c2 hge hd hr hg hf hx ?_
  · rw [← h]
    rcases evalSem.evaluate_decs s env [a] with ⟨u,x|er⟩
    · dsimp only
      rcases evalSem.evaluate_decs u (semanticPrimitives.extend_dec_env x env) (b :: ds) with ⟨w,y|er⟩ <;> rfl
    · rfl
  · intro gv x y e1 e2 i1 i2
    exact ⟨env_domain_eq_append ⟨e2,e1⟩,global_env_inv_append _ _ _ _ _ ⟨e2,i2,i1⟩⟩

theorem simDlocal {xs ys} (h1 : SimD (κ := κ) interp g s env xs)
    (h2 : ∀ (t : evalSem.state φ) en, t.clock ≤ s.clock → SimD (κ := κ) interp g t en ys) :
    SimD (κ := κ) interp g s env [.Dlocal xs ys] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [Aux.M8PartC.stepLocal] at h
  rw [compile_decs] at hc
  rcases c1 : compile_decs path n idx m gen xs with ⟨n1,idx1,m1,gen1,d1⟩
  rcases c2 : compile_decs path n1 idx1 (extend_env m1 m) gen1 ys with ⟨n2,idx2,m2,gen2,d2⟩
  simp only [c1,c2] at hc
  cases hc
  refine simSeq (F := fun _ y => y) h1 h2 ?_ hi c1 c2 hge hd hr hg hf hx ?_
  · rw [← h]
    rcases evalSem.evaluate_decs s env xs with ⟨u,x|er⟩
    · dsimp only
      rcases evalSem.evaluate_decs u (semanticPrimitives.extend_dec_env x env) ys with ⟨w,y|er⟩ <;> rfl
    · rfl
  · intro gv x y e1 e2 i1 i2
    exact ⟨e2,i2⟩

theorem simDtab {l tvs tn ty} : SimD (κ := κ) interp g s env [.Dtabbrev l tvs tn ty] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h; cases h
  rw [compile_decs] at hc; cases hc
  rw [fDecsNil]
  exact .val (.refl hi) hg emptyDom emptyInv

theorem simDopen {l path0} : SimD (κ := κ) interp g s env [.Dopen l path0] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h
  rw [compile_decs] at hc
  split at h
  · cases h; simp at hr
  · rename_i o ho
    cases h
    obtain ⟨m1,h1,h2,h3⟩ := open_env_invs ⟨hd,hge,ho⟩
    rw [h1] at hc; cases hc
    rw [fDecsNil]
    exact .val (.refl hi) hg h2 h3

theorem liftDom {mn} {x : sem_env semanticPrimitives.v} (h : env_domain_eq m x) :
    env_domain_eq (lift_env mn m) {v := nsLift mn x.v, c := nsLift mn x.c} := by
  obtain ⟨a,b,c,d⟩ := h
  simp only [env_domain_eq,lift_env,namespaceProps.nsDom_nsLift,namespaceProps.nsDomMod_nsLift,a,b,c,d,and_self]

theorem liftInv {mn} {x : sem_env semanticPrimitives.v} (h : global_env_inv genv m EMPTY x) :
    global_env_inv genv (lift_env mn m) EMPTY {v := nsLift mn x.v, c := nsLift mn x.c} := by
  rw [v_rel_global_eqn] at *
  obtain ⟨h1,h2⟩ := h
  constructor
  · rintro i v ⟨_,hv⟩
    dsimp only [lift_env] at hv ⊢
    rw [namespaceProps.nsLookup_nsLift] at hv ⊢
    cases i with
    | Short k => simp at hv
    | Long k i =>
      dsimp only at hv ⊢
      split at hv
      · rename_i he
        rw [if_pos he]
        exact h1 i v ⟨fun _ => .inr id,hv⟩
      · cases hv
  · intro i a st hv
    dsimp only [lift_env] at hv ⊢
    rw [namespaceProps.nsLookup_nsLift] at hv ⊢
    cases i with
    | Short k => simp at hv
    | Long k i =>
      dsimp only at hv ⊢
      split at hv
      · rename_i he
        rw [if_pos he]
        exact h2 i a st hv
      · cases hv

theorem simDmod {mn ds} (h1 : SimD (κ := κ) interp g s env ds) :
    SimD (κ := κ) interp g s env [.Dmod mn ds] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h
  rw [compile_decs] at hc
  rcases c1 : compile_decs (mn :: path) n idx m gen ds with ⟨n1,idx1,m1,gen1,d1⟩
  rw [c1] at hc; cases hc
  rcases a : evalSem.evaluate_decs s env ds with ⟨u,x|er⟩
  · rw [a] at h; cases h
    obtain ⟨g1,k1,k2,k3,k4⟩ := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hi c1 hge hd (by simp) hg hf hx
    obtain ⟨q1,q2,q3,q4⟩ := k3 _ rfl
    exact ⟨g1,k1,fun _ => k2 (by simp [abort]),fun _ e => by cases e; exact ⟨q1,liftDom q2,q3,liftInv q4⟩,
      fun _ e => by (cases e)⟩
  · rw [a] at h; cases h
    obtain ⟨g1,k1,k2,k3,k4⟩ := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a hi c1 hge hd (by simpa using hr) hg hf hx
    exact ⟨g1,k1,k2,fun _ e => by (cases e),k4⟩

theorem dupCtors {a : List ast.tvarN × mlstring × List (mlstring × List ast.ast_t)}
    (h : semanticPrimitives.check_dup_ctors a) : ALL_DISTINCT (MAP Prod.fst a.2.2) := by
  obtain ⟨v,n,c⟩ := a
  have e : FOLDR (fun (p : mlstring × List ast.ast_t) x2 => if True then p.1 :: x2 else x2) [] c = MAP Prod.fst c := by
    clear h
    induction c with
    | nil => rfl
    | cons x c ih => simp [FOLDR,MAP]
  change ALL_DISTINCT (FOLDR (fun (p : mlstring × List ast.ast_t) x2 => if True then p.1 :: x2 else x2) [] c) at h
  rwa [e] at h

/-- The constructor map that `compile_decs` makes for `Dtype`. -/
def typesMap (n : Nat) (tds : List (List ast.tvarN × mlstring × List (mlstring × List ast.ast_t))) :
    environment :=
  let xs := MAPi (fun tid q => alloc_tags (n + tid) q.2.2) tds
  {v := nsEmpty, c := FOLDL (fun ns p => nsAppend p.1 ns) nsEmpty xs}

theorem typesInv {end_idx : next_indices} {os : set (Nat × idx_types)} :
    ∀ (tds : List (List ast.tvarN × mlstring × List (mlstring × List ast.ast_t))) (idx : next_indices)
      (s : evalSem.state φ) (genv : global_env),
      invariant interp g gen genv (idx,end_idx,os) s t → (∀ q ∈ tds, semanticPrimitives.check_dup_ctors q) →
      idx.tidx + LENGTH tds ≤ end_idx.tidx →
      ∃ genv' : global_env, SUBMAP genv.c genv'.c ∧ SUBMAP genv.tys genv'.tys ∧ genv'.v = genv.v ∧
        invariant interp g gen genv' ({idx with tidx := idx.tidx + LENGTH tds},end_idx,os)
          {s with next_type_stamp := s.next_type_stamp + LENGTH tds} t ∧
        env_domain_eq (typesMap idx.tidx tds)
          ({v := nsEmpty, c := semanticPrimitives.build_tdefs s.next_type_stamp tds} : sem_env semanticPrimitives.v) ∧
        global_env_inv genv' (typesMap idx.tidx tds) EMPTY
          {v := nsEmpty, c := semanticPrimitives.build_tdefs s.next_type_stamp tds} := by
  intro tds
  induction tds with
  | nil =>
    intro idx s genv h _ _
    exact ⟨genv,sub_refl _,sub_refl _,rfl,h,emptyDom,emptyInv⟩
  | cons a tds ih =>
    intro idx s genv h hd hl
    simp only [LENGTH,List.length_cons] at hl
    rcases ha : alloc_tags (μ := modN) idx.tidx a.2.2 with ⟨ns,cids⟩
    obtain ⟨g1,c1,t1,v1,i1,q1,q2⟩ := alloc_tags_invariant ⟨ha,h,emptyInv,dupCtors (hd a (by simp)),by omega⟩
    obtain ⟨g2,c2,t2,v2,i2,q3,q4⟩ := ih _ _ g1 i1 (fun q hq => hd q (by simp [hq])) (by
      simp only [LENGTH]; omega)
    refine ⟨g2,sub_tr c1 c2,sub_tr t1 t2,v2.trans v1,?_,?_⟩
    · have e1 : idx.tidx + LENGTH (a :: tds) = idx.tidx + 1 + LENGTH tds := by simp [LENGTH]; omega
      have e2 : s.next_type_stamp + LENGTH (a :: tds) = s.next_type_stamp + 1 + LENGTH tds := by
        simp [LENGTH]; omega
      rw [e1,e2]
      exact i2
    have q1' := global_env_inv_weak _ _ _ _ _ ⟨q1,c2,t2,v2 ▸ subglobals_refl _⟩
    have a1 := env_domain_eq_append ⟨q3,q2⟩
    have a2 := global_env_inv_append _ _ _ _ _ ⟨q3,q4,q1'⟩
    have e1 : typesMap idx.tidx (a :: tds) =
        extend_env (typesMap (idx.tidx + 1) tds) {v := nsEmpty, c := ns} := by
      have e0 : (fun (n : Nat) (q : List ast.tvarN × mlstring × List (mlstring × List ast.ast_t)) =>
          alloc_tags (μ := modN) (idx.tidx + (n + 1)) q.2.2) =
          fun tid q => alloc_tags (idx.tidx + 1 + tid) q.2.2 := by
        funext n q
        rw [show idx.tidx + (n + 1) = idx.tidx + 1 + n by omega]
      rw [typesMap,MAPi,e0,Nat.add_zero,ha]
      refine congrArg (fun c => ({v := nsEmpty, c := c} : environment)) ?_
      change FOLDL _ (nsAppend ns nsEmpty) _ = _
      rw [(namespaceProps.nsAppend_nsEmpty ns).1]
      exact nsAppend_foldl _ _
    rw [e1]
    exact ⟨a1,a2⟩

theorem simDtype {l tds} : SimD (κ := κ) interp g s env [.Dtype l tds] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h
  rw [compile_decs] at hc; cases hc
  split at h
  · rename_i hdup
    cases h
    obtain ⟨g1,c1,t1,v1,i1,q1,q2⟩ := typesInv tds _ _ _ hi (fun q hq => (Aux.EVERY_iff _ _).mp hdup q hq) hx.2.1
    rw [fDecsNil]
    exact .val ⟨i1,orac_forward_rel_refl,c1,t1,v1 ▸ subglobals_refl _⟩ hg q1 q2
  · cases h; simp at hr

set_option maxHeartbeats 1000000 in
theorem simDexn {l cn ts} : SimD (κ := κ) interp g s env [.Dexn l cn ts] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h; cases h
  rw [compile_decs] at hc; cases hc
  rw [fDecsNil]
  have hbound : idx.eidx < end_idx.eidx := hx.2.2
  obtain ⟨hc,ht,hs,⟨a,b,fin,o,e,hfin,hp,dis,tyfresh,exfresh⟩,ho,hrel,hglob,href,hgen,hmatch⟩ := hi
  cases e
  let key : (ctor_id × type_id) × Nat := ((idx.eidx,none),LENGTH ts)
  let st := ExnStamp s.next_exn_stamp
  let ext : fmap ((ctor_id × type_id) × Nat) stamp := FUPDATE FEMPTY (key,st)
  have look (k v) : FLOOKUP ext k = some v ↔ k = key ∧ v = st := by
    simp only [ext,FLOOKUP,FUPDATE,FEMPTY]
    split <;> simp_all [eq_comm]
  have fresh : ¬genv_allocated_idxs genv (idx.eidx,Idx_Exn) := by
    intro hm
    have d := dis 0 3 ⟨by simp [LENGTH],by simp [LENGTH],by decide⟩
    exact Eq.mp (congrFun d (idx.eidx,Idx_Exn)) ⟨Or.inr ⟨_,rfl,Nat.le_refl _,hbound⟩,hm⟩
  have free (ar) : genv.c.look ((idx.eidx,none),ar) = none := by
    cases eq : genv.c.look ((idx.eidx,none),ar) with
    | none => rfl
    | some s => exact (fresh (.inr ⟨_,rfl,ar,show FDOM genv.c _ by simp [FDOM,eq]⟩)).elim
  let G : global_env := {genv with c := FUNION genv.c ext}
  have subc : SUBMAP genv.c G.c := by
    rw [submap]
    intro k v h
    unfold FLOOKUP at h
    simp [G,FLOOKUP,FUNION,h]
  have lk : FLOOKUP G.c key = some st := by
    have eq := (look key st).mpr ⟨rfl,rfl⟩
    simpa [G,FLOOKUP,FUNION,key,free] using eq
  have alt (k v) (h : FLOOKUP G.c k = some v) : FLOOKUP genv.c k = some v ∨ k = key ∧ v = st := by
    rw [← look]
    simp only [G,FLOOKUP,FUNION] at h ⊢
    split at h <;> simp_all
  refine .val (genv' := G) ⟨⟨?_,?_,?_,⟨_,_,fin,_,rfl,hfin,hp,?_,?_,?_⟩,
    src_orac_invs_weak ⟨ho,subc,sub_refl _,subglobals_refl _⟩,hrel,hglob,href,hgen,hmatch⟩,
    orac_forward_rel_refl,subc,sub_refl _,subglobals_refl _⟩ hg ?_ ?_
  · refine genv_c_ok_extend ⟨hc,?_,?_⟩
    · rintro u v t l m a b s p q ⟨h1,_,_⟩
      have := ((look _ _).mp h1).1
      simp [key] at this
    · intro a l' s1 h
      obtain ⟨e1,rfl⟩ := (look _ _).mp h
      simp only [key,Prod.mk.injEq] at e1
      obtain ⟨rfl,rfl⟩ := e1
      refine ⟨by simp [st,semanticPrimitives.same_type],?_,?_⟩
      · intro b m t h'
        obtain ⟨e2,rfl⟩ := (look _ _).mp h'
        simp only [key,Prod.mk.injEq] at e2
        obtain ⟨rfl,rfl⟩ := e2
        exact ⟨by simp [st,semanticPrimitives.same_type,flatSem.ctor_same_type],fun _ => ⟨rfl,rfl⟩⟩
      · intro c ar s2 hs
        refine ⟨?_,fun h => (h rfl).elim,fun _ _ _ _ _ h => by simp [st] at h⟩
        rintro rfl
        exact exfresh _ (Nat.le_refl _) (ran.mpr ⟨_,hs⟩)
  · intro c t ar h
    change (G.c.look ((c,some t),ar)).isSome = true at h
    cases eq : G.c.look ((c,some t),ar) with
    | none => simp [eq] at h
    | some v =>
      rcases alt _ _ eq with h|⟨ek,_⟩
      · unfold FLOOKUP at h
        exact ht c t ar (show FDOM genv.c _ by simp [FDOM,h])
      · simp [key] at ek
  · cases hs with
    | intro a b c d e => exact .intro a (LIST_REL_sv_rel_weak ⟨b,subglobals_refl _,subc,sub_refl _⟩) c d e
  · let mv : set (Nat × idx_types) := fun p => p = (idx.eidx,Idx_Exn)
    have sub : SUBSET mv (idx_block idx end_idx) := by
      intro p h
      change p = _ at h
      subst p
      exact .inr ⟨_,rfl,Nat.le_refl _,hbound⟩
    have hm := ALL_DISJOINT_MOVE 0 3 mv _ _ ⟨dis,rfl,sub,by simp [LENGTH],by simp [LENGTH]⟩
    refine ALL_DISJOINT_SUBSETS _ _ ⟨hm,?_,fun _ h => h,fun _ h => h,?_,trivial⟩
    · rintro ⟨i,k⟩
      change idx_block _ _ _ → DIFF (idx_block idx end_idx) mv _
      cases k <;> simp [idx_block,DIFF,UNION,mv] <;> omega
    · intro p h
      change UNION (genv_allocated_idxs genv) mv p
      rcases h with ((h|⟨i,rfl,c,l,h⟩)|h)|⟨i,rfl,l,h⟩
      · exact .inl (.inl (.inl (.inl h)))
      · refine .inl (.inl (.inl (.inr ⟨i,rfl,c,l,?_⟩)))
        change FDOM G.c _ at h
        cases e : G.c.look ((c,some i),l) with
        | none => simp [FDOM,e] at h
        | some v =>
          rcases alt _ _ e with h|⟨hj,_⟩
          · unfold FLOOKUP at h
            exact show FDOM genv.c _ by simp [FDOM,h]
          · simp [key] at hj
      · exact .inl (.inl (.inr h))
      · change FDOM G.c _ at h
        cases e : G.c.look ((i,none),l) with
        | none => simp [FDOM,e] at h
        | some v =>
          rcases alt _ _ e with h|⟨hj,_⟩
          · unfold FLOOKUP at h
            exact .inl (.inr ⟨i,rfl,l,show FDOM genv.c _ by simp [FDOM,h]⟩)
          · simp only [key,Prod.mk.injEq] at hj
            exact .inr (by simp [mv,hj.1.1])
  · intro c t p h hm
    obtain ⟨k,hk⟩ := ran.mp hm
    rcases alt _ _ hk with h'|⟨_,e⟩
    · exact tyfresh _ _ _ h (ran.mpr ⟨_,h'⟩)
    · simp [st] at e
  · intro c h hm
    change s.next_exn_stamp + 1 ≤ c at h
    obtain ⟨k,hk⟩ := ran.mp hm
    rcases alt _ _ hk with h'|⟨_,e⟩
    · exact exfresh _ (show s.next_exn_stamp ≤ c by omega) (ran.mpr ⟨_,h'⟩)
    · simp [st] at e
      omega
  · simp [env_domain_eq,namespaceProps.nsDom_nsEmpty,namespaceProps.nsDomMod_nsEmpty,
      namespaceProps.nsDom_nsSing,namespaceProps.nsDomMod_nsSing]
  · rw [v_rel_global_eqn]
    refine ⟨by simp [namespaceProps.nsLookup_nsEmpty],?_⟩
    intro x ar st' hx
    dsimp only at hx ⊢
    rw [namespaceProps.nsLookup_nsSing] at hx ⊢
    split at hx
    · rename_i he
      cases hx
      rw [if_pos he]
      exact ⟨_,_,rfl,lk,fun _ _ h => by cases h⟩
    · cases hx

theorem fDecsOne {d} : flatSem.evaluate_decs t [d] =
    match flatSem.evaluate ⟨[]⟩ t [d] with
    | (u,.Rval xs) => if xs = [flatSem.Unitv] then (u,none) else (u,some (.Rabort .Rtype_error))
    | (u,.Rerr er) => (u,some er) := by
  rw [fDecsCons,flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rcases flatSem.evaluate ⟨[]⟩ t [d] with ⟨u,xs|er⟩
  · dsimp only
    by_cases hx : xs = [flatSem.Unitv]
    · simp only [if_pos hx]; exact fDecsNil
    · simp only [if_neg hx]
  · rfl

theorem OutD.ofExp {er er'} (h : Out interp g gen idxs genv s s' (.Rerr er) (t',.Rerr er')) :
    OutD interp g gen idxs genv m' s s' (.Rerr er) (t',some er') := by
  obtain ⟨g1,h1,h2,h3⟩ := h
  refine ⟨g1,h2,fun n => ?_,fun _ e => by (cases e),fun _ e => ?_⟩
  · have f := h3 (by cases er <;> simp_all [abort])
    exact ⟨f.inv,f.orac,f.c,f.tys,f.v⟩
  · cases e
    refine ⟨_,rfl,?_⟩
    cases h1 with
    | rraise h => exact .rraise h
    | rabort => exact .rabort

/-- Storing the variables of an environment in the global variables. -/
theorem varlsD {idx end_idx os bs rs n tr} (hi : invariant interp g gen genv (idx,end_idx,os) s t)
    (hrel : env_rel genv (alist_to_ns bs) rs) (hd : ALL_DISTINCT (MAP Prod.fst rs))
    (hb : idx.vidx + LENGTH (REVERSE (MAP Prod.fst rs)) ≤ end_idx.vidx) :
    ∃ genv' t', flatSem.evaluate ⟨rs⟩ t [make_varls n tr idx.vidx (REVERSE (MAP Prod.fst rs))] =
        (t',.Rval [flatSem.Unitv]) ∧
      FwdD interp g gen ({idx with vidx := idx.vidx + LENGTH (REVERSE (MAP Prod.fst rs))},end_idx,os)
        genv genv' s s t' ∧
      ∀ tt, env_domain_eq ({v := alist_to_ns (alloc_defs tt idx.vidx (REVERSE (MAP Prod.fst rs))), c := nsEmpty} : environment)
          ({v := alist_to_ns bs, c := nsEmpty} : sem_env semanticPrimitives.v) ∧
        global_env_inv genv' {v := alist_to_ns (alloc_defs tt idx.vidx (REVERSE (MAP Prod.fst rs))), c := nsEmpty} EMPTY
          {v := alist_to_ns bs, c := nsEmpty} := by
  obtain ⟨g1,t1,h1,h2,h3,h4,h5,h6⟩ := invariant_make_varls (env := ⟨rs⟩) (n := n) (t := tr)
    ⟨hi,rfl,hb,rfl,hd⟩
  have sc : SUBMAP genv.c g1.c := h3 ▸ sub_refl _
  have st : SUBMAP genv.tys g1.tys := h4 ▸ sub_refl _
  refine ⟨g1,t1,h1,⟨h2,orac_forward_rel_refl,sc,st,h5⟩,fun tt => ⟨?_,?_⟩⟩
  · obtain ⟨l,hl,hm⟩ := env_rel_dom _ _ _ hrel
    simp [alist_to_ns] at hl
    subst l
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only
      rw [namespaceProps.nsDom_alist_to_ns,namespaceProps.nsDom_alist_to_ns]
      have e1 (α : Type) (l : List (varN × α)) : MAP (id.Short (m := modN) ∘ Prod.fst) l = MAP id.Short (MAP Prod.fst l) := by
        simp [MAP]
      rw [e1,e1,fst_alloc_defs,hm]
      funext i
      apply propext
      change i ∈ MAP _ (REVERSE _) ↔ i ∈ MAP _ _
      simp [MAP,REVERSE]
    · dsimp only
      rw [namespaceProps.nsDomMod_alist_to_ns,namespaceProps.nsDomMod_alist_to_ns]
    · dsimp only
      rw [namespaceProps.nsDom_nsEmpty,namespaceProps.nsDom_nsEmpty]
    · dsimp only
      rw [namespaceProps.nsDomMod_nsEmpty,namespaceProps.nsDomMod_nsEmpty]
  · exact h6 bs tt (env_rel_weak _ _ _ _ ⟨hrel,sc,st,h5⟩)

theorem simpleInv {p e pv v} (h : simple_dlet p e = some (pv,v)) : p = .Pvar pv ∧ e = .Ident v := by
  unfold simple_dlet at h
  split at h
  · split at h
    · cases h; exact ⟨rfl,rfl⟩
    · cases h
  · cases h

/-- A map with one variable that has more information. -/
theorem oneVar {w tr tr' i k k'} {x : semanticPrimitives.v}
    (h : global_env_inv genv {v := alist_to_ns [(w,Glob tr i k)], c := nsEmpty} EMPTY
      {v := alist_to_ns [(w,x)], c := nsEmpty}) (hk : glob_info_rel k' x) :
    global_env_inv genv {v := alist_to_ns [(w,Glob tr' i k')], c := nsEmpty} EMPTY
      {v := alist_to_ns [(w,x)], c := nsEmpty} := by
  rw [v_rel_global_eqn] at *
  refine ⟨?_,h.2⟩
  obtain ⟨n,v',t1,k1,h1,h2,h3,h4,_⟩ := h.1 (.Short w) x ⟨fun _ => .inr id,by simp [nsLookup,alist_to_ns,ALOOKUP]⟩
  simp [nsLookup,alist_to_ns,ALOOKUP] at h1
  obtain ⟨_,rfl,_⟩ := h1
  rintro y v ⟨_,hv⟩
  cases y with
  | Long => simp [nsLookup,alist_to_ns,ALOOKUP] at hv
  | Short z =>
    simp only [nsLookup,alist_to_ns,ALOOKUP] at hv ⊢
    split at hv
    · rename_i hz
      cases hv
      rw [if_pos hz]
      exact ⟨_,_,_,_,rfl,h2,h3,h4,hk⟩
    · cases hv

theorem oneDom {w} {a : var_name} {x : semanticPrimitives.v} :
    env_domain_eq ({v := alist_to_ns [(w,a)], c := nsEmpty} : environment)
      ({v := alist_to_ns [(w,x)], c := nsEmpty} : sem_env semanticPrimitives.v) := by
  simp [env_domain_eq,namespaceProps.nsDom_nsEmpty,namespaceProps.nsDomMod_nsEmpty,
    namespaceProps.nsDom_alist_to_ns,namespaceProps.nsDomMod_alist_to_ns,MAP]

/-- The map that `compile_decs` makes for `Dlet`. -/
def letMap (p : ast.pat) (e : ast.exp) (defs : List (varN × var_name)) : List (varN × var_name) :=
  match p, defs with
  | .Pvar _, [(x, Glob t i _)] => [(x, Glob t i (exp_info e))]
  | _, defs => defs

theorem letMapInv {p e i n bs x} {u : evalSem.state φ} {re : List (store_v semanticPrimitives.v)}
    (he : evalSem.evaluate s env [e] = (u,.Rval [x]))
    (hp : semanticPrimitives.pmatch env.c re p x [] = .Match bs)
    (h1 : env_domain_eq ({v := alist_to_ns (alloc_defs n i (REVERSE (ast.pat_bindings p))), c := nsEmpty} : environment)
      ({v := alist_to_ns bs, c := nsEmpty} : sem_env semanticPrimitives.v))
    (h2 : global_env_inv genv {v := alist_to_ns (alloc_defs n i (REVERSE (ast.pat_bindings p))), c := nsEmpty} EMPTY
      {v := alist_to_ns bs, c := nsEmpty}) :
    let mm : environment := {v := alist_to_ns (letMap p e (alloc_defs n i (REVERSE (ast.pat_bindings p)))), c := nsEmpty}
    env_domain_eq mm ({v := alist_to_ns bs, c := nsEmpty} : sem_env semanticPrimitives.v) ∧
    global_env_inv genv mm EMPTY {v := alist_to_ns bs, c := nsEmpty} := by
  cases p with
  | Pvar w =>
    rw [semanticPrimitives.pmatch] at hp
    cases hp
    exact ⟨oneDom,oneVar h2 (evaluate_exp_info he)⟩
  | _ => exact ⟨h1,h2⟩

set_option maxHeartbeats 1000000 in
theorem simDlet {l p a} (h1 : SimE (κ := κ) interp g s env [a]) :
    SimD (κ := κ) interp g s env [.Dlet l p a] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h
  rw [compile_decs] at hc
  split at h
  case isFalse => cases h; simp at hr
  rename_i hcond
  cases hsimple : simple_dlet p a with
  | some q =>
    obtain ⟨pv,v⟩ := q
    obtain ⟨rfl,rfl⟩ := simpleInv hsimple
    rw [evalSem.evaluate] at h
    rw [hsimple] at hc
    dsimp only at hc
    cases hl : nsLookup env.v v with
    | none => rw [hl] at h; cases h; simp at hr
    | some x =>
      obtain ⟨i,y,tr,k,e1,e2,e3,e4,e5⟩ := (v_rel_global_eqn.mp hge).1 v x ⟨fun _ => .inr id,hl⟩
      rw [hl] at h
      rw [e1] at hc
      simp only [semanticPrimitives.pmatch,HD] at h
      cases h; cases hc
      rw [fDecsNil]
      refine .val (.refl hi) hg oneDom ?_
      rw [v_rel_global_eqn]
      refine ⟨?_,by simp [namespaceProps.nsLookup_nsEmpty]⟩
      rintro z w ⟨_,hv⟩
      cases z with
      | Long => simp [nsLookup,alist_to_ns,ALOOKUP] at hv
      | Short z =>
        simp only [nsLookup,alist_to_ns,ALOOKUP] at hv ⊢
        split at hv
        · rename_i hz
          cases hv
          rw [if_pos hz]
          exact ⟨_,_,_,_,rfl,e2,e3,e4,e5⟩
        · cases hv
  | none =>
    rw [hsimple] at hc
    dsimp only at hc
    cases hc
    have pre : Pre interp g gen (idx,end_idx,os) genv s t m env ⟨[]⟩ :=
      ⟨hi,.intro (global_env_inv_lookup_env_rel ⟨hge,hd⟩),hg⟩
    have up : idx_prev idx {idx with vidx := idx.vidx + LENGTH (REVERSE (ast.pat_bindings p))} := by
      simp [idx_prev]
    rw [fDecsOne,fMat]
    rcases ha : evalSem.evaluate s env [a] with ⟨u,vs|er⟩
    · obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ ha
      obtain ⟨g1,t1,vs1,q1,q2,f1⟩ := (h1 _ _ _ _ _ _ (REVERSE (ast.pat_bindings p) ++ path) _ _ ha pre (by simp)).val
      obtain ⟨y,rfl,hv⟩ := Pre.vals1 q2 rfl
      have pr := pre.step f1
      have f2 : FwdD interp g gen (idx,end_idx,os) genv g1 s u t1 := ⟨f1.inv,f1.orac,f1.c,f1.tys,f1.v⟩
      rw [exps_one] at q1
      rw [q1]
      rw [ha] at h
      simp only [HD] at h ⊢
      have hm := pmatch_invariant (p := p) (comp_map := m) ⟨pr.inv,pr.env,rfl,hv⟩
      simp only [flatSem.pmatch_rows,flatProps.evaluate_match_CONS]
      cases hs : semanticPrimitives.pmatch env.c u.refs p x [] with
      | No_match =>
        rw [hs] at hm h
        dsimp only at h
        cases h
        cases hf : flatSem.pmatch t1 (compile_pat m p) y [] with
        | No_match =>
          simp only [ne_eq,reduceCtorEq,not_false_eq_true,if_true]
          rw [flatProps.evaluate_match_NIL]
          exact (OutD.raise (m' := m) f2 ((v_rel_lems _ pr.inv.1).2.2.2.1)).shrink up hx id
        | Match_type_error => rw [hf] at hm; exact hm.elim
        | Match b => rw [hf] at hm; exact hm.elim
      | Match_type_error => rw [hs] at h; cases h; simp at hr
      | Match bs =>
        rw [hs] at hm h
        dsimp only at h
        cases h
        cases hf : flatSem.pmatch t1 (compile_pat m p) y [] with
        | No_match => rw [hf] at hm; exact hm.elim
        | Match_type_error => rw [hf] at hm; exact hm.elim
        | Match b =>
          rw [hf] at hm
          obtain ⟨bs',hb,hrel⟩ := hm
          simp only [List.append_nil] at hb
          subst hb
          have hdom := flatProps.pmatch_bindings.1 _ _ _ _ _ hf
          rw [pat_bindings_compile_pat] at hdom
          simp only [List.append_nil,MAP,List.map_nil] at hdom
          have hdom : MAP Prod.fst b = ast.pat_bindings p := hdom
          have hbd : idx.vidx + LENGTH (REVERSE (MAP Prod.fst b)) ≤ end_idx.vidx := by rw [hdom]; exact hx.1
          obtain ⟨g2,t2,k1,k2,k3⟩ := varlsD (n := 0) (tr := .None) f2.inv hrel (by rw [hdom]; exact hcond.1) hbd
          rw [hdom] at k1 k2 k3
          simp only [ne_eq,reduceCtorEq,not_false_eq_true,if_true,List.append_nil,pat_bindings_compile_pat,
            hcond.1,and_self]
          rw [k1]
          simp only [if_true]
          obtain ⟨z1,z2⟩ := letMapInv ha hs (k3 (n + 4)).1 (k3 (n + 4)).2
          exact .val (f2.trans k2) f1.gen z1 z2
    · rw [ha] at h; cases h
      have o := h1 _ _ _ _ _ _ (REVERSE (ast.pat_bindings p) ++ path) _ _ ha pre (by simpa using hr)
      obtain ⟨t2,er',e2⟩ := o.err
      rw [e2] at o
      rw [exps_one] at e2
      rw [e2]
      exact (OutD.ofExp (m' := m) o).shrink up hx id

theorem simDletrec {l fs} : SimD (κ := κ) interp g s env [.Dletrec l fs] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  rw [evalSem.evaluate_decs] at h
  rw [compile_decs] at hc
  cases hc
  split at h
  case isFalse => cases h; simp at hr
  rename_i hcond
  cases h
  have len : LENGTH (REVERSE (MAP Prod.fst fs)) = LENGTH fs := by simp [LENGTH,REVERSE,MAP]
  obtain ⟨bs,rs,hb,rb,q3,q4,_⟩ := recRel path (global_env_inv_lookup_env_rel ⟨hge,hd⟩) (fs := fs)
  have q1 := (hb nsEmpty).trans (namespaceProps.nsAppend_nsEmpty (alist_to_ns bs)).1
  have q2 := (rb []).trans (List.append_nil rs)
  obtain ⟨g2,t2,k1,k2,k3⟩ := varlsD (n := 0) (tr := .None) hi q4 (by rw [q3]; exact hcond.1)
    (by rw [q3,len]; exact hx.1)
  rw [q3] at k1 k2 k3
  rw [len] at k2
  rw [fDecsOne]
  rw [flatSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.1,compile_funs_dom2,if_pos hcond.1]
  dsimp only
  rw [q2,k1]
  dsimp only
  rw [if_pos rfl,q1]
  exact .val k2 hg (k3 (n + 1)).1 (k3 (n + 1)).2

/-- `declare_env` in the source, when the compiler has recorded the environment. -/
theorem declInv {x es} (he : evalSem.declare_env s.eval_state env = some (x,es))
    (hi : invariant interp g gen genv idxs s t) (hr : env_gen_rel gen s.eval_state)
    (hg : gen'.generation = gen.generation) (hn : gen'.next = gen.next + 1)
    (hl : sptree.lookup gen.next gen'.envs = some m)
    (hs : env_gen_inv gen') (hf : env_gen_future_rel interp gen' s.eval_state)
    (hge : global_env_inv genv m EMPTY env) (hd : env_domain_eq m env) :
    invariant interp g gen' genv idxs {s with eval_state := es} t ∧ env_gen_rel gen' es ∧
      orac_forward_rel interp s.eval_state es ∧
      v_rel genv x (.Conv none [.Litv (.IntLit (Int.ofNat gen.generation)),.Litv (.IntLit (Int.ofNat gen.next))]) := by
  obtain ⟨hc,ht,hsr,hi,⟨step,hen,hgen⟩,rel,hglob,href,hin,hfin⟩ := hi
  obtain ⟨u,hu⟩ : ∃ u, s.eval_state = some (EvalOracle u) := by
    cases e : s.eval_state with
    | none => simp [e,evalSem.declare_env] at he
    | some ev =>
      rw [e] at hr
      cases ev <;> first | contradiction | exact ⟨_,rfl⟩
  rw [hu] at he hi step hen hgen rel hfin hr hf ⊢
  obtain ⟨hgid,hlt,hid⟩ := hr
  let xs := EL u.generation u.envs
  have hxs : oEL u.generation u.envs = some xs := by
    rw [Aux.oEL_eq,List.getElem?_eq_getElem hlt]
    exact congrArg some (Aux.EL_eq _ _ hlt).symm
  simp only [evalSem.declare_env,hxs,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  let us := LUPDATE (xs ++ [env]) u.generation u.envs
  have len : LENGTH us = LENGTH u.envs := by simp [us,LENGTH,Aux.LUPDATE_eq]
  have old (i : Nat) (hl : i < LENGTH u.envs) (hne : i ≠ u.generation) :
      EL i us = EL i u.envs := by
    rw [Aux.EL_eq _ _ (show i < LENGTH us by rwa [len]),Aux.EL_eq _ _ hl]
    simp [us,Aux.LUPDATE_eq,hne.symm]
  have new : EL u.generation us = xs ++ [env] := by
    rw [Aux.EL_eq _ _ (show u.generation < LENGTH us by rwa [len])]
    simp [us,Aux.LUPDATE_eq]
  refine ⟨⟨hc,ht,?_,hi,⟨?_,?_,?_⟩,?_,hglob,href,hs,hfin⟩,?_,?_,?_⟩
  · cases hsr with
    | intro a b c d e => exact .intro a b c d e
  · cases interp <;> exact step
  · obtain ⟨c,ec,ok,n,all⟩ := hen
    refine ⟨c,ec,ok,n.trans len.symm,?_⟩
    intro i j
    change i < LENGTH us ∧ j < LENGTH (EL i us) → _
    rw [len]
    rintro ⟨hl',hj⟩
    change ∃ a b, sptree.lookup i c.envs.env_gens = some a ∧ sptree.lookup j a = some b ∧
      global_env_inv genv b EMPTY (EL j (EL i us)) ∧ env_domain_eq b (EL j (EL i us))
    by_cases h : i = u.generation
    · subst i
      rw [new] at hj ⊢
      by_cases lt : j < LENGTH xs
      · rw [below lt]
        exact all _ _ ⟨hl',lt⟩
      have eq : j = LENGTH xs := by simp [LENGTH] at hj lt ⊢; omega
      rw [eq,show EL (LENGTH xs) (xs ++ [env]) = env from after xs [env] 0]
      simp only [env_gen_future_rel,ec] at hf
      obtain ⟨fin,hf1,hf2⟩ := hf
      rw [hg,hgid] at hf1
      exact ⟨fin,m,hf1,sub_iff.mp hf2 _ _ (hid ▸ hl),hge,hd⟩
    · rw [old i hl' h] at hj ⊢
      exact all i j ⟨hl',hj⟩
  · change u.generation < LENGTH us
    rwa [len]
  · cases interp <;> exact rel
  · refine ⟨hg.trans hgid,?_,?_⟩
    · change u.generation < LENGTH us
      rwa [len]
    · change gen'.next = LENGTH (EL u.generation us)
      rw [new,hn,hid]
      simp [LENGTH,xs]
  · exact ⟨orac_config_envs_subspt_refl (interp := interp) (es1 := some (EvalOracle u)),
      ⟨_,rfl,rfl,Nat.le_of_eq len.symm,fun i h => old i (Nat.lt_trans h hlt) (Nat.ne_of_lt h)⟩⟩
  · rw [hgid,hid]
    apply (v_rel_eqns.2.1 _ _ _ _).mpr
    exact .inr ⟨_,rfl,rfl,⟨(v_rel_eqns.1 _ _ _).mpr rfl,(v_rel_eqns.1 _ _ _).mpr rfl,trivial⟩⟩

theorem simDenv {n0} : SimD (κ := κ) interp g s env [.Denv n0] := by
  intro s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' h hi hc hge hd hr hg hf hx
  have gi := (compile_decs_env_gen_inv _ _ _ _ _ _ _ _ _ _ _ ⟨hc,invariant_env_gen_inv hi⟩).1
  rw [evalSem.evaluate_decs] at h
  rw [compile_decs] at hc
  cases hc
  split at h
  · cases h; simp at hr
  rename_i x es he
  cases h
  obtain ⟨i1,k1,k2,k3⟩ := declInv
    (gen' := {gen with next := gen.next + 1, envs := sptree.insert gen.next m gen.envs})
    he hi hg rfl rfl (Aux.lookup_insert_same _ _ _) gi hf hge hd
  obtain ⟨g2,t2,q1,q2,q3⟩ := varlsD (n := 0) (tr := .None) (bs := [(n0,x)])
    (rs := [(n0,.Conv none [.Litv (.IntLit (Int.ofNat gen.generation)),.Litv (.IntLit (Int.ofNat gen.next))])]) i1
    ((env_rel_LIST_REL _ _).mpr ⟨⟨rfl,k3⟩,trivial⟩) (by simp [Aux.ALL_DISTINCT_iff,MAP]) hx.1
  have eq : flatSem.evaluate ⟨[]⟩ t [.App .None (.GlobalVarInit idx.vidx) [env_id_tuple gen.generation gen.next]] =
      flatSem.evaluate ⟨[(n0,.Conv none [.Litv (.IntLit (Int.ofNat gen.generation)),.Litv (.IntLit (Int.ofNat gen.next))])]⟩
        t [make_varls 0 .None idx.vidx (REVERSE (MAP Prod.fst [(n0,flatSem.v.Conv none
          [.Litv (.IntLit (Int.ofNat gen.generation)),.Litv (.IntLit (Int.ofNat gen.next))])]))] := by
    simp [make_varls,env_id_tuple,flatSem.evaluate_def,REVERSE,MAP,HD,ALOOKUP]
  rw [fDecsOne,eq,q1]
  dsimp only
  rw [if_pos rfl]
  have h0 := (q3 0).2
  exact .val ⟨q2.inv,k2,q2.c,q2.tys,q2.v⟩ k1 oneDom (oneVar h0 trivial)

end

/-- The three simulations, by induction on the runs of the source semantics. -/
theorem simAll {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec} :
    (∀ (s : evalSem.state φ) env es, SimE (κ := κ) interp g s env es) ∧
    (∀ (s : evalSem.state φ) env (_ : semanticPrimitives.v) pes (_ : semanticPrimitives.v),
      SimM (κ := κ) interp g s env pes) ∧
    (∀ (s : evalSem.state φ) env ds, SimD (κ := κ) interp g s env ds) := by
  refine Aux.M8PartC.runInd evalSem.state.clock (SimE (κ := κ) interp g)
    (fun s env _ pes _ => SimM (κ := κ) interp g s env pes) (SimD (κ := κ) interp g)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; exact simNil
  · intro s env a b es h1 h2; exact simCons h1 h2
  · intros; exact simLit
  · intro s env a h1; exact simRaise h1
  · intro s env a pes h1 h2; exact simHandle h1 (fun s1 h => h2 s1 (.Litv (.IntLit 0)) (.Litv (.IntLit 0)) h)
  · intro s env cn es h1; exact simCon h1
  · intros; exact simIdent
  · intros; exact simFun
  · intro s env o es h1 h2 h3
    by_cases n1 : o = .Opapp
    · subst n1; exact simOpapp h1 h2
    by_cases n2 : o = .ThunkOp .ForceThunk
    · subst n2; exact simForce h1 h2
    by_cases n3 : o = .Eval
    · subst n3; exact simEval h1 h3
    by_cases n4 : o = .PtrEq
    · subst n4; exact simPtrEq h1
    by_cases n5 : o = .AallocEmpty
    · subst n5; exact simAalloc h1
    by_cases n6 : o = .Env_id
    · subst n6; exact simEnvId h1
    exact simOther h1 n1 n2 n3 n4 n5 n6
  · intro s env l a b h1 h2; exact simLog h1 h2
  · intro s env a b c h1 h2 h3; exact simIf h1 h2 h3
  · intro s env a pes h1 h2; exact simMat h1 (fun s1 h => h2 s1 (.Litv (.IntLit 0)) (.Litv (.IntLit 0)) h)
  · intro s env xo a b h1 h2; exact simLet h1 h2
  · intro s env fs a h1; exact simLetrec h1
  · intro s env a ty h1; exact simTannot h1
  · intro s env a l h1; exact simLannot h1
  · intro s env p a h1; exact simOpen h1
  · intro s env a sa h1; exact simAssert h1
  · intros; exact simMnil
  · intro s env x p a pes err h1 h2; exact simMcons h1 h2
  · intros; exact simDnil
  · intro s env a b ds h1 h2; exact simDcons h1 h2
  · intro s env l p a h1; exact simDlet h1
  · intros; exact simDletrec
  · intros; exact simDtype
  · intros; exact simDtab
  · intros; exact simDenv
  · intros; exact simDexn
  · intros; exact simDopen
  · intro s env mn ds h1; exact simDmod h1
  · intro s env xs ys h1 h2; exact simDlocal h1 h2

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

/- HOL4: (∀ ^s env es s' r genv comp_map env_i1 ^s_i1 es_i1 t gen idxs.
    evalSem$evaluate s env es = (s', r) ∧
    invariant interp g gen genv idxs s s_i1 ∧
    env_all_rel genv comp_map env env_i1 ∧
    env_gen_rel gen s.eval_state ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    es_i1 = compile_exps t comp_map es
    ⇒
    ?s'_i1 r_i1 genv'.
    flatSem$evaluate env_i1 s_i1 es_i1 = (s'_i1, r_i1) ∧
    result_rel (LIST_REL o v_rel) genv' r r_i1 ∧
    s_rel genv' s' s'_i1 ∧
    (~ abort r ⇒
      invariant interp g gen genv' idxs s' s'_i1 ∧
      env_gen_rel gen s'.eval_state ∧
      orac_forward_rel interp s.eval_state s'.eval_state ∧
      genv.c ⊑ genv'.c ∧
      genv.tys ⊑ genv'.tys ∧
      subglobals genv.v genv'.v)
  ) ∧
  (∀ ^s env v pes err_v genv comp_map s' r env_i1 ^s_i1 v_i1 pes_i1
         err_v_i1 t gen idxs.
    evalSem$evaluate_match s env v pes err_v = (s', r) ∧
    invariant interp g gen genv idxs s s_i1 ∧
    env_all_rel genv comp_map env env_i1 ∧
    v_rel genv v v_i1 ∧
    env_gen_rel gen s.eval_state ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    pes_i1 = compile_pes t comp_map pes ∧
    pmatch_rows pes_i1 s_i1 v_i1 <> Match_type_error ∧
    v_rel genv err_v err_v_i1
    ⇒
    ?s'_i1 r_i1 genv'.
    flatProps$evaluate_match env_i1 s_i1 v_i1 pes_i1 err_v_i1 = (s'_i1, r_i1) ∧
    result_rel (LIST_REL o v_rel) genv' r r_i1 ∧
    s_rel genv' s' s'_i1 ∧
    (~ abort r ⇒
      invariant interp g gen genv' idxs s' s'_i1 ∧
      env_gen_rel gen s'.eval_state ∧
      orac_forward_rel interp s.eval_state s'.eval_state ∧
      genv.c ⊑ genv'.c ∧
      genv.tys ⊑ genv'.tys ∧
      subglobals genv.v genv'.v)
  ) ∧
  (∀ ^s env ds s' r path t idx end_idx os comp_map ^s_i1 idx'
        comp_map' ds_i1 t' genv gen gen'.
    evalSem$evaluate_decs s env ds = (s',r) ∧
    invariant interp g gen genv (idx, end_idx, os) s s_i1 ∧
    source_to_flat$compile_decs path t idx comp_map gen ds =
        (t', idx', comp_map', gen', ds_i1) ∧
    global_env_inv genv comp_map {} env ∧
    env_domain_eq comp_map env ∧
    r ≠ Rerr (Rabort Rtype_error) ∧
    env_gen_rel gen s.eval_state ∧
    env_gen_future_rel interp gen' s.eval_state ∧
    idx_prev idx' end_idx
    ⇒
    ? ^s1_i1 genv' r_i1.
    flatSem$evaluate_decs s_i1 ds_i1 = (s1_i1,r_i1) ∧
    s_rel genv' s' s1_i1 ∧
    (~ abort r ⇒
      invariant interp g gen' genv' (idx', end_idx, os) s' s1_i1 ∧
      orac_forward_rel interp s.eval_state s'.eval_state ∧
      genv.c ⊑ genv'.c ∧
      genv.tys ⊑ genv'.tys ∧
      subglobals genv.v genv'.v
    ) ∧
    (!env'.
      r = Rval env'
      ⇒
      r_i1 = NONE ∧
      env_domain_eq comp_map' env' ∧
      env_gen_rel gen' s'.eval_state ∧
      global_env_inv genv' comp_map' {} env') ∧
    (!err.
      r = Rerr err
      ⇒
      ?err_i1.
        r_i1 = SOME err_i1 ∧
        result_rel (\a b (c:'a). T) genv' (Rerr err) (Rerr err_i1))
  )

The types of `b` and `c` in the last conjunct are the type variables `β` and `γ`. -/
theorem compile_correct {κ φ β γ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec} :
    (∀ (s : evalSem.state φ) (env : sem_env semanticPrimitives.v) (es : List ast.exp)
        (s' : evalSem.state φ) (r : result (List semanticPrimitives.v) semanticPrimitives.v)
        (genv : global_env) (comp_map : environment) (env_i1 : flatSem.environment flatSem.v)
        (s_i1 : flatSem.state κ φ) (es_i1 : List flatLang.exp) (t : List mlstring)
        (gen : environment_generation_store)
        (idxs : next_indices × next_indices × set (Nat × idx_types)),
      evalSem.evaluate s env es = (s', r) ∧ invariant interp g gen genv idxs s s_i1 ∧
        env_all_rel genv comp_map env env_i1 ∧ env_gen_rel gen s.eval_state ∧
        r ≠ .Rerr (.Rabort .Rtype_error) ∧ es_i1 = compile_exps t comp_map es →
      ∃ (s'_i1 : flatSem.state κ φ) (r_i1 : result (List flatSem.v) flatSem.v) (genv' : global_env),
        flatSem.evaluate env_i1 s_i1 es_i1 = (s'_i1, r_i1) ∧ result_rel (LIST_REL ∘ v_rel) genv' r r_i1 ∧
        s_rel genv' s' s'_i1 ∧
        (¬ abort r →
          invariant interp g gen genv' idxs s' s'_i1 ∧ env_gen_rel gen s'.eval_state ∧
          orac_forward_rel interp s.eval_state s'.eval_state ∧ SUBMAP genv.c genv'.c ∧
          SUBMAP genv.tys genv'.tys ∧ subglobals genv.v genv'.v)) ∧
    (∀ (s : evalSem.state φ) (env : sem_env semanticPrimitives.v) (v : semanticPrimitives.v)
        (pes : List (ast.pat × ast.exp)) (err_v : semanticPrimitives.v) (genv : global_env)
        (comp_map : environment) (s' : evalSem.state φ)
        (r : result (List semanticPrimitives.v) semanticPrimitives.v)
        (env_i1 : flatSem.environment flatSem.v) (s_i1 : flatSem.state κ φ) (v_i1 : flatSem.v)
        (pes_i1 : List (flatLang.pat × flatLang.exp)) (err_v_i1 : flatSem.v) (t : List mlstring)
        (gen : environment_generation_store)
        (idxs : next_indices × next_indices × set (Nat × idx_types)),
      evalSem.evaluate_match s env v pes err_v = (s', r) ∧ invariant interp g gen genv idxs s s_i1 ∧
        env_all_rel genv comp_map env env_i1 ∧ v_rel genv v v_i1 ∧ env_gen_rel gen s.eval_state ∧
        r ≠ .Rerr (.Rabort .Rtype_error) ∧ pes_i1 = compile_pes t comp_map pes ∧
        flatSem.pmatch_rows pes_i1 s_i1 v_i1 ≠ .Match_type_error ∧ v_rel genv err_v err_v_i1 →
      ∃ (s'_i1 : flatSem.state κ φ) (r_i1 : result (List flatSem.v) flatSem.v) (genv' : global_env),
        flatProps.evaluate_match env_i1 s_i1 v_i1 pes_i1 err_v_i1 = (s'_i1, r_i1) ∧
        result_rel (LIST_REL ∘ v_rel) genv' r r_i1 ∧ s_rel genv' s' s'_i1 ∧
        (¬ abort r →
          invariant interp g gen genv' idxs s' s'_i1 ∧ env_gen_rel gen s'.eval_state ∧
          orac_forward_rel interp s.eval_state s'.eval_state ∧ SUBMAP genv.c genv'.c ∧
          SUBMAP genv.tys genv'.tys ∧ subglobals genv.v genv'.v)) ∧
    (∀ (s : evalSem.state φ) (env : sem_env semanticPrimitives.v) (ds : List ast.dec)
        (s' : evalSem.state φ) (r : result (sem_env semanticPrimitives.v) semanticPrimitives.v)
        (path : List mlstring) (t : Nat) (idx end_idx : next_indices) (os : set (Nat × idx_types))
        (comp_map : environment) (s_i1 : flatSem.state κ φ) (idx' : next_indices) (comp_map' : environment)
        (ds_i1 : List flatLang.exp) (t' : Nat) (genv : global_env) (gen gen' : environment_generation_store),
      evalSem.evaluate_decs s env ds = (s', r) ∧ invariant interp g gen genv (idx, end_idx, os) s s_i1 ∧
        compile_decs path t idx comp_map gen ds = (t', idx', comp_map', gen', ds_i1) ∧
        global_env_inv genv comp_map EMPTY env ∧ env_domain_eq comp_map env ∧
        r ≠ .Rerr (.Rabort .Rtype_error) ∧ env_gen_rel gen s.eval_state ∧
        env_gen_future_rel interp gen' s.eval_state ∧ idx_prev idx' end_idx →
      ∃ (s1_i1 : flatSem.state κ φ) (genv' : global_env)
        (r_i1 : Option (semanticPrimitives.error_result flatSem.v)),
        flatSem.evaluate_decs s_i1 ds_i1 = (s1_i1, r_i1) ∧ s_rel genv' s' s1_i1 ∧
        (¬ abort r →
          invariant interp g gen' genv' (idx', end_idx, os) s' s1_i1 ∧
          orac_forward_rel interp s.eval_state s'.eval_state ∧ SUBMAP genv.c genv'.c ∧
          SUBMAP genv.tys genv'.tys ∧ subglobals genv.v genv'.v) ∧
        (∀ env', r = .Rval env' →
          r_i1 = none ∧ env_domain_eq comp_map' env' ∧ env_gen_rel gen' s'.eval_state ∧
          global_env_inv genv' comp_map' EMPTY env') ∧
        (∀ err, r = .Rerr err →
          ∃ err_i1, r_i1 = some err_i1 ∧
            result_rel (fun (_ : global_env) (_ : β) (_ : γ) => True) genv' (.Rerr err) (.Rerr err_i1))) := by
  refine ⟨?_,?_,?_⟩
  · rintro s env es s' r genv m e t _ tr gen idxs ⟨h,hi,he,hg,hr,rfl⟩
    obtain ⟨g1,h1,h2,h3⟩ := simAll.1 s env es s' r genv m e t tr gen idxs h ⟨hi,he,hg⟩ hr
    refine ⟨_,_,g1,rfl,h1,h2,fun n => ?_⟩
    obtain ⟨a,b,c,d,x,y⟩ := h3 n
    exact ⟨a,b,c,d,x,y⟩
  · rintro s env v pes err genv m s' r e t v' _ err' tr gen idxs ⟨h,hi,he,hv,hg,hr,rfl,hn,hw⟩
    obtain ⟨g1,h1,h2,h3⟩ := simAll.2.1 s env v pes err v err s' r genv m e t v' err' tr gen idxs h ⟨hi,he,hg⟩
      hv hw hn hr
    refine ⟨_,_,g1,rfl,h1,h2,fun n => ?_⟩
    obtain ⟨a,b,c,d,x,y⟩ := h3 n
    exact ⟨a,b,c,d,x,y⟩
  · rintro s env ds s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen' ⟨h,hi,hc,hge,hd,hr,hg,hf,hx⟩
    obtain ⟨g1,h1,h2,h3,h4⟩ := simAll.2.2 s env ds s' r path n idx end_idx os m t idx' m' ds' n' genv gen gen'
      h hi hc hge hd hr hg hf hx
    refine ⟨_,g1,_,rfl,h1,fun n => ?_,h3,fun er he => ?_⟩
    · obtain ⟨a,c,d,x,y⟩ := h2 n
      exact ⟨a,c,d,x,y⟩
    · obtain ⟨er',k1,k2⟩ := h4 er he
      refine ⟨er',k1,?_⟩
      cases k2 with
      | rraise h => exact .rraise h
      | rabort => exact .rabort

/- HOL4: invariant interp g gen genv idxs st st'
  ==>
  invariant interp g gen genv idxs st
    (st' with refs := Refv y :: TL st'.refs) -/
theorem invariant_change_eval_ref {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {st : evalSem.state φ}
    {st' : flatSem.state κ φ} {y : flatSem.v} :
    invariant interp g gen genv idxs st st' →
    invariant interp g gen genv idxs st { st' with refs := .Refv y :: TL st'.refs } := by
  rintro ⟨a,b,⟨_,c,d,e,f⟩,h,i,j,k,⟨l,_⟩,m⟩
  exact ⟨a,b,.intro (by simp [NULL]) c d e f,h,i,j,k,⟨l,y,rfl⟩,m⟩

/- HOL4: declare_env st.eval_state env = SOME (x, es2) /\
  invariant interp g gen genv idxs st ^s_i1 /\
  env_gen_rel gen st.eval_state /\
  gen_id = gen.generation /\
  id = gen.next /\
  (case src_orac_next_cfg interp st.eval_state of
    | NONE => T
    | SOME c => (case lookup gen_id c.envs.env_gens of
      | NONE => F
      | SOME gen' => (case lookup id gen' of
        | NONE => F
        | SOME e => global_env_inv genv e {} env /\ env_domain_eq e env)))
  ==>
  ?y.
  evaluate_decs s_i1 [store_env_id gen_id id] =
    (s_i1 with refs := Refv y :: TL s_i1.refs, NONE) /\
  invariant interp g (gen with next := gen.next + 1) genv idxs
    (st with eval_state := es2) s_i1
  /\
  (?xs. s_i1.globals = SOME (Loc T 0) :: xs) /\
  v_rel genv x y /\
  orac_forward_rel interp st.eval_state es2 -/
theorem declare_env_store_env_id {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env}
    {idxs : next_indices × next_indices × set (Nat × idx_types)} {st : evalSem.state φ}
    {s_i1 : flatSem.state κ φ} {env : sem_env semanticPrimitives.v} {x : semanticPrimitives.v}
    {es2 : Option eval_state} {gen_id id : Nat} :
    evalSem.declare_env st.eval_state env = some (x, es2) ∧ invariant interp g gen genv idxs st s_i1 ∧
      env_gen_rel gen st.eval_state ∧ gen_id = gen.generation ∧ id = gen.next ∧
      (match src_orac_next_cfg interp st.eval_state with
        | none => True
        | some c =>
          match sptree.lookup gen_id c.envs.env_gens with
          | none => False
          | some gen' =>
            match sptree.lookup id gen' with
            | none => False
            | some e => global_env_inv genv e EMPTY env ∧ env_domain_eq e env) →
    ∃ y : flatSem.v,
      flatSem.evaluate_decs s_i1 [store_env_id gen_id id] =
        ({ s_i1 with refs := .Refv y :: TL s_i1.refs }, none) ∧
      invariant interp g { gen with next := gen.next + 1 } genv idxs { st with eval_state := es2 } s_i1 ∧
      (∃ xs, s_i1.globals = some (.Loc True 0) :: xs) ∧ v_rel genv x y ∧
      orac_forward_rel interp st.eval_state es2 := by
  rintro ⟨he,⟨hc,ht,hs,hi,⟨step,hen,hgen⟩,rel,hg,href,hin,hfin⟩,hr,rfl,rfl,hcomp⟩
  obtain ⟨u,hu⟩ : ∃ u, st.eval_state = some (EvalOracle u) := by
    cases e : st.eval_state with
    | none => simp [e,evalSem.declare_env] at he
    | some ev =>
      rw [e] at hr
      cases ev <;> first | contradiction | exact ⟨_,rfl⟩
  rw [hu] at he hi step hen hgen rel hfin hr hcomp ⊢
  obtain ⟨hgid,hlt,hid⟩ := hr
  let xs := EL u.generation u.envs
  have hxs : oEL u.generation u.envs = some xs := by
    rw [Aux.oEL_eq,List.getElem?_eq_getElem hlt]
    exact congrArg some (Aux.EL_eq _ _ hlt).symm
  simp only [evalSem.declare_env,hxs,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  let us := LUPDATE (xs ++ [env]) u.generation u.envs
  have len : LENGTH us = LENGTH u.envs := by simp [us,LENGTH,Aux.LUPDATE_eq]
  have old (i : Nat) (hl : i < LENGTH u.envs) (hne : i ≠ u.generation) :
      EL i us = EL i u.envs := by
    rw [Aux.EL_eq _ _ (show i < LENGTH us by rwa [len]),Aux.EL_eq _ _ hl]
    simp [us,Aux.LUPDATE_eq,hne.symm]
  have new : EL u.generation us = xs ++ [env] := by
    rw [Aux.EL_eq _ _ (show u.generation < LENGTH us by rwa [len])]
    simp [us,Aux.LUPDATE_eq]
  let y := flatSem.v.Conv none [.Litv (.IntLit (Int.ofNat gen.generation)),.Litv (.IntLit (Int.ofNat gen.next))]
  obtain ⟨gs,hgs⟩ : ∃ gs, s_i1.globals = some (.Loc True 0) :: gs := by
    have hh := href.1
    cases eg : s_i1.globals <;> simp [eg,TAKE] at hh ⊢
    exact hh
  refine ⟨y,?_,⟨hc,ht,?_,hi,⟨?_,?_,?_⟩,?_,hg,href,?_,hfin⟩,⟨_,hgs⟩,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := href.2
    obtain ⟨rs,hrs⟩ : ∃ rs, s_i1.refs = .Refv z :: rs := by
      cases er : s_i1.refs <;> simp [er,TAKE] at hz ⊢
      exact hz
    have look : flatSem.do_app s_i1 (.GlobalVarLookup 0) [] = some (s_i1,.Rval (.Loc True 0)) := by
      change (if 0 < LENGTH s_i1.globals ∧ IS_SOME (EL 0 s_i1.globals) then
        some (s_i1,semanticPrimitives.Rval (THE (EL 0 s_i1.globals))) else none) = _
      simp [hgs,IS_SOME,EL,HD,THE,LENGTH]
    have assign : flatSem.do_app s_i1 (.Src .Opassign) [.Loc True 0,y] =
        some ({s_i1 with refs := .Refv y :: rs},.Rval flatSem.Unitv) := by
      change (match semanticPrimitives.store_assign 0 (.Refv y) s_i1.refs with
        | some r => some ({s_i1 with refs := r},semanticPrimitives.Rval flatSem.Unitv)
        | none => none ) = _
      simp [hrs,semanticPrimitives.store_assign,semanticPrimitives.store_v_same_type,EL,HD,LUPDATE,LENGTH]
    simp [y] at assign
    simp [store_env_id,env_id_tuple,flatSem.evaluate_def,REVERSE,look,evaluate.list_result,
      HD,ALOOKUP,misc.opt_bind,hrs,TL,y]
    rw [assign]
    simp
  · cases hs with
    | intro a b c d e => exact .intro a b c d e
  · cases interp <;> exact step
  · obtain ⟨c,ec,ok,n,all⟩ := hen
    refine ⟨c,ec,ok,n.trans len.symm,?_⟩
    intro i j
    change i < LENGTH us ∧ j < LENGTH (EL i us) → _
    rw [len]
    rintro ⟨hl,hj⟩
    change ∃ a b, sptree.lookup i c.envs.env_gens = some a ∧ sptree.lookup j a = some b ∧
      global_env_inv genv b EMPTY (EL j (EL i us)) ∧ env_domain_eq b (EL j (EL i us))
    by_cases h : i = u.generation
    · subst i
      rw [new] at hj ⊢
      by_cases lt : j < LENGTH xs
      · rw [below lt]
        exact all _ _ ⟨hl,lt⟩
      have eq : j = LENGTH xs := by simp [LENGTH] at hj lt ⊢; omega
      rw [eq,show EL (LENGTH xs) (xs ++ [env]) = env from after xs [env] 0]
      simp only [ec,hgid,hid] at hcomp
      split at hcomp <;> try contradiction
      split at hcomp <;> try contradiction
      rename_i e' he'
      refine ⟨_,e',?_,he',hcomp⟩
      assumption
    · rw [old i hl h] at hj ⊢
      exact all i j ⟨hl,hj⟩
  · change u.generation < LENGTH us
    rwa [len]
  · cases interp <;> exact rel
  · intro i h
    exact Nat.lt_succ_of_lt (hin i h)
  · unfold y
    rw [hgid,hid]
    apply (v_rel_eqns.2.1 _ _ _ _).mpr
    exact .inr ⟨_,rfl,rfl,⟨(v_rel_eqns.1 _ _ _).mpr rfl,(v_rel_eqns.1 _ _ _).mpr rfl,trivial⟩⟩
  · exact orac_config_envs_subspt_refl (interp := interp) (es1 := some (EvalOracle u))
  · exact ⟨_,rfl,rfl,Nat.le_of_eq len.symm,fun i h => old i (Nat.lt_trans h hlt) (Nat.ne_of_lt h)⟩

/- HOL4: LENGTH vs = 6 ==>
  pmatch_rows [(Pcon NONE [Pany; Pany; Pany; Pany; Pvar b; Pvar w], exp)]
    st (Conv NONE vs) =
  Match ([(w, LAST vs); (b, EL 4 vs)],
    Pcon NONE [Pany; Pany; Pany; Pany; Pvar b; Pvar w], exp) -/
theorem pmatch_rows_drop_4 {κ φ α : Type} {vs : List flatSem.v} {b w : varN} {exp : α}
    {st : flatSem.state κ φ} :
    LENGTH vs = 6 →
    flatSem.pmatch_rows [(.Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar b, .Pvar w], exp)] st
        (.Conv none vs) =
      .Match ([(w, LAST vs), (b, EL 4 vs)],
        .Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar b, .Pvar w], exp) := by
  rcases vs with _|⟨a,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨z,t⟩⟩⟩⟩⟩⟩⟩ <;> simp [LENGTH]
  have h : flatSem.pmatch_stamps_ok (α := flatLang.ctor_id) (β := Nat) none none 6 6 := .tuple rfl
  simp [flatSem.pmatch_rows,flatSem.pmatch,flatSem.pmatch_list,LENGTH,h,OPTION_MAP,LAST,EL,HD,TL]

/- HOL4: LENGTH vs = 6 ==> [EL 4 vs; LAST vs] = DROP 4 vs -/
theorem drop_4_via_el {α : Type} [Nonempty α] {vs : List α} :
    LENGTH vs = 6 → [EL 4 vs, LAST vs] = DROP 4 vs := by
  rcases vs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;> simp [LENGTH] <;> exact ⟨rfl,rfl⟩

/- HOL4: abort (combine_dec_result env r) = abort r -/
theorem abort_compile_dec_result {α : Type} {env : sem_env semanticPrimitives.v}
    {r : result (sem_env semanticPrimitives.v) α} :
    abort (semanticPrimitives.combine_dec_result env r) = abort r := by
  cases r <;> rfl

/- HOL4: invariant interp g gen genv (idx,end_idx,os) s s_i1
  ==>
  env_gen_inv gen -/
theorem invariant_env_gen_inv {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {gen : environment_generation_store} {genv : global_env} {idx end_idx : next_indices}
    {os : set (Nat × idx_types)} {s : evalSem.state φ} {s_i1 : flatSem.state κ φ} :
    invariant interp g gen genv (idx, end_idx, os) s s_i1 → env_gen_inv gen := by
  exact fun h => h.2.2.2.2.2.2.2.2.1

/- HOL4: compile_decs t n next env envs ds = (n2, next2, env2, envs2, ds2) /\
  env_gen_future_rel interp envs2 eval_state /\
  env_gen_inv envs ==>
  env_gen_future_rel interp envs eval_state -/
theorem compile_decs_future_rel {κ : Type} {interp : Option (semanticPrimitives.v → Option (config × κ))}
    {t : List mlstring} {n n2 : Nat} {next next2 : next_indices} {env env2 : environment}
    {envs envs2 : environment_generation_store} {ds : List ast.dec} {ds2 : List flatLang.exp}
    {eval_state : Option eval_state} :
    compile_decs t n next env envs ds = (n2, next2, env2, envs2, ds2) ∧
      env_gen_future_rel interp envs2 eval_state ∧ env_gen_inv envs →
    env_gen_future_rel interp envs eval_state := by
  rintro ⟨h,hf,hi⟩
  have he := compile_decs_generation _ _ _ _ _ _ _ _ _ _ _ h
  have hs := (compile_decs_env_gen_inv _ _ _ _ _ _ _ _ _ _ _ ⟨h,hi⟩).2
  unfold env_gen_future_rel at *
  split at hf <;> simp_all
  obtain ⟨t,ht,hu⟩ := hf
  exact ⟨t,ht,sub_trans hs hu⟩

/- HOL4: env_gen_future_rel interp envs eval_state /\
  orac_forward_rel interp eval_state eval_state2 ==>
  env_gen_future_rel interp envs eval_state2 -/
theorem env_gen_future_rel_forward {κ : Type}
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {envs : environment_generation_store}
    {eval_state eval_state2 : Option evalSem.eval_state} :
    env_gen_future_rel interp envs eval_state ∧ orac_forward_rel interp eval_state eval_state2 →
    env_gen_future_rel interp envs eval_state2 := by
  rintro ⟨h,hs,_⟩
  unfold env_gen_future_rel at *
  unfold orac_config_envs_subspt at hs
  cases he : src_orac_next_cfg interp eval_state <;> cases hf : src_orac_next_cfg interp eval_state2 <;>
    simp_all [OPTREL]
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t,sub_iff.mp hs _ _ ht,hu⟩

/- HOL4: (init_eval_state_ok NONE = T) /\
  (init_eval_state_ok (SOME (EvalDecs _)) = F) /\
  (init_eval_state_ok (SOME (EvalRun _)) = F) /\
  (init_eval_state_ok (SOME (EvalPending _)) = F) /\
  (init_eval_state_ok (SOME (EvalOracle s)) <=>
    s.generation = 0 /\ s.envs = [[]]) -/
def init_eval_state_ok : Option eval_state → Prop
  | none => True
  | some (EvalDecs _) => False
  | some (EvalRun _) => False
  | some (EvalPending _) => False
  | some (EvalOracle s) => s.generation = 0 ∧ s.envs = [[]]

/- HOL4: init_genv_ty_els = [
    (bool_id, [(false_tag, 0n, TypeStamp «False» bool_type_num 0);
        (true_tag, 0n, TypeStamp «True» bool_type_num 1)]);
    (list_id, REVERSE [(cons_tag, 2n, TypeStamp «::» list_type_num 1);
        (nil_tag, 0n, TypeStamp «[]» list_type_num 0)])] -/
def init_genv_ty_els : List (Nat × List (Nat × Nat × stamp)) :=
  [(bool_id, [(false_tag, 0, TypeStamp (mlit "False") bool_type_num 0),
      (true_tag, 0, TypeStamp (mlit "True") bool_type_num 1)]),
   (list_id, REVERSE [(cons_tag, 2, TypeStamp (mlit "::") list_type_num 1),
      (nil_tag, 0, TypeStamp (mlit "[]") list_type_num 0)])]

/- HOL4: init_genv_els = FLAT (MAP (\(id, xs).
        MAP (\(tag, arity, stamp). (((tag, SOME id), arity), stamp)) xs)
    init_genv_ty_els) ++ [
    (((div_tag, NONE), 0n), div_stamp);
    (((chr_tag, NONE), 0n), chr_stamp);
    (((subscript_tag, NONE), 0n), subscript_stamp);
    (((bind_tag, NONE), 0n), bind_stamp)] -/
def init_genv_els : List (((Nat × Option Nat) × Nat) × stamp) :=
  FLAT (MAP (fun p : Nat × List (Nat × Nat × stamp) =>
      MAP (fun q : Nat × Nat × stamp => (((q.1, some p.1), q.2.1), q.2.2)) p.2) init_genv_ty_els) ++
    [(((div_tag, none), 0), div_stamp),
     (((chr_tag, none), 0), chr_stamp),
     (((subscript_tag, none), 0), subscript_stamp),
     (((bind_tag, none), 0), bind_stamp)]

/- HOL4: init_genv = <| v := []; c := FEMPTY |++ init_genv_els;
    tys := FEMPTY |++ MAP (I ## MAP (I ## FST)) init_genv_ty_els |> -/
def init_genv : global_env :=
  { v := []
    c := FUPDATE_LIST FEMPTY init_genv_els
    tys := FUPDATE_LIST FEMPTY
      (MAP (fun p : Nat × List (Nat × Nat × stamp) =>
        (p.1, MAP (fun q : Nat × Nat × stamp => (q.1, q.2.1)) p.2)) init_genv_ty_els) }

/- HOL4: genv_c_ok init_genv.c -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat semanticPrimitives

theorem init_mem {k : (Nat × Option Nat) × Nat} {s : semanticPrimitives.stamp}
    (hf : FLOOKUP init_genv.c k = some s) : (k,s) ∈ init_genv_els := by
    have aux (xs : List (((Nat × Option Nat) × Nat) × stamp)) (m : fmap ((Nat × Option Nat) × Nat) stamp)
        (hl : (FUPDATE_LIST m xs).look k = some s) : m.look k = some s ∨ (k,s) ∈ xs := by
      induction xs generalizing m with
      | nil => exact .inl hl
      | cons a xs ih =>
        rcases ih (FUPDATE m a) hl with e|e
        · obtain ⟨x,v⟩ := a
          simp [FUPDATE] at e
          split at e <;> simp_all
        · exact .inr (List.mem_cons_of_mem _ e)
    exact (aux init_genv_els FEMPTY hf).resolve_left (by simp [FEMPTY])

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

set_option maxHeartbeats 1500000 in
theorem init_genv_ok : genv_c_ok init_genv.c := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [has_bools,init_genv,FLOOKUP,FUPDATE_LIST,FUPDATE,init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num]
  · simp [has_exns,init_genv,FLOOKUP,FUPDATE_LIST,FUPDATE,init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num]
  · simp [has_lists,init_genv,FLOOKUP,FUPDATE_LIST,FUPDATE,init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num]
  · rintro a b t i j u v n p q ⟨ha,hb,hij⟩
    have h := init_mem ha
    have k := init_mem hb
    simp [init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num] at h k
    grind [compare_int]
  · rintro a b i j s t ⟨ha,hb⟩
    have h := init_mem ha
    have k := init_mem hb
    simp [init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num] at h k
    rcases h with h|h|h|h|h|h|h|h <;> rcases k with k|k|k|k|k|k|k|k <;>
      simp [h.1.1,k.1.1,h.2,k.2,semanticPrimitives.ctor_same_type,semanticPrimitives.same_type,
        flatSem.ctor_same_type]
  · rintro a b i j s ⟨ha,hb⟩
    have h := init_mem ha
    have k := init_mem hb
    simp [init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num] at h k
    rcases h with h|h|h|h|h|h|h|h <;> grind

/- HOL4: genv_c_tys_ok init_genv.c init_genv.tys -/
theorem init_genv_tys_ok : genv_c_tys_ok init_genv.c init_genv.tys := by
  intro a t i h
  change (init_genv.c.look ((a,some t),i)).isSome = true at h
  cases e : init_genv.c.look ((a,some t),i) with
  | none => simp [e] at h
  | some s =>
    have k := init_mem (k := ((a,some t),i)) (s := s) e
    simp [init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id,
      false_tag,true_tag,cons_tag,nil_tag,div_tag,chr_tag,subscript_tag,bind_tag,div_stamp,
      chr_stamp,subscript_stamp,bind_stamp,bool_type_num,list_type_num] at k
    rcases k with k|k|k|k <;>
      simp [k.1.1.1,k.1.1.2,k.1.2,init_genv,init_genv_ty_els,FLOOKUP,FUPDATE_LIST,FUPDATE,
        MAP,REVERSE,bool_id,list_id,false_tag,true_tag,cons_tag,nil_tag,MEM]

/- HOL4: init_genv_next = <|
    vidx := 0;
    tidx := SUC (MAX_LIST (MAP (\v. case SND v of TypeStamp _ i _ => i | _ => 0) init_genv_els));
    eidx := SUC (MAX_LIST (MAP (\v. case SND v of ExnStamp i => i | _ => 0) init_genv_els))
  |> -/
def init_genv_next : next_indices :=
  { vidx := 0
    tidx := MAX_LIST (MAP (fun v : ((Nat × Option Nat) × Nat) × stamp =>
      match v.2 with | TypeStamp _ i _ => i | _ => 0) init_genv_els) + 1
    eidx := MAX_LIST (MAP (fun v : ((Nat × Option Nat) × Nat) × stamp =>
      match v.2 with | ExnStamp i => i | _ => 0) init_genv_els) + 1 }

/- HOL4: init_global_env_inv genv comp_map env <=>
  env.v = nsEmpty /\
  (case env.c of Bind ns ms => ms = [] /\
    EVERY (\(x, (arity, stamp)). case nsLookup comp_map.c (Short x) of
      NONE => F
    | SOME (cn, ty_gp) =>
        FLOOKUP genv.c ((cn, OPTION_MAP FST ty_gp), arity) = SOME stamp ∧
        (case ty_gp of NONE => T | SOME (ty_id, ctors) =>
            FLOOKUP genv.tys ty_id = SOME ctors)
    ) ns) /\
  env_domain_eq comp_map env -/
def init_global_env_inv {α : Type} (genv : global_env) (comp_map : environment) (env : sem_env α) : Prop :=
  env.v = nsEmpty ∧
  (match env.c with
    | .Bind ns ms => ms = [] ∧
      EVERY (fun p : ast.conN × Nat × stamp =>
        match nsLookup comp_map.c (.Short p.1) with
        | none => False
        | some (cn, ty_gp) =>
          FLOOKUP genv.c ((cn, OPTION_MAP Prod.fst ty_gp), p.2.1) = some p.2.2 ∧
          (match ty_gp with
            | none => True
            | some (ty_id, ctors) => FLOOKUP genv.tys ty_id = some ctors)) ns) ∧
  env_domain_eq comp_map env

/- HOL4: init_global_env_inv genv comp_map env ==>
  global_env_inv genv comp_map {} env -/
theorem init_global_env_inv_imp {genv : global_env} {comp_map : environment}
    {env : sem_env semanticPrimitives.v} :
    init_global_env_inv genv comp_map env → global_env_inv genv comp_map EMPTY env := by
  rintro ⟨hv,hc,_⟩
  rw [v_rel_global_eqn]
  constructor
  · simp [hv,namespaceProps.nsLookup_nsEmpty]
  · cases e : env.c with
    | Bind xs ms =>
      rw [e] at hc
      obtain ⟨rfl,ha⟩ := hc
      intro i a b h
      cases i with
      | Long => simp [nsLookup,ALOOKUP] at h
      | Short x =>
        rw [nsLookup] at h
        have h1 := (Aux.EVERY_iff _ _).mp ha _ (Aux.ALOOKUP_some_mem _ _ _ h)
        dsimp only at h1
        split at h1 <;> try contradiction
        rename_i n t ht
        refine ⟨n,t,ht,h1.1,?_⟩
        rintro j cs rfl
        exact h1.2

/- HOL4: precondition1 interp g s1 env1 conf eval_conf prog ⇔
  src_orac_step_invs interp g s1.eval_state ∧
  orac_rel interp g s1.eval_state eval_conf ∧
  (case src_orac_next_cfg interp s1.eval_state of
    | NONE => T
    | SOME cfg => cfg = FST (compile_prog conf prog)) ∧
  conf.next.vidx = 0 ∧
  s1.refs = [] ∧
  init_global_env_inv init_genv conf.mod_env env1 ∧
  init_eval_state_ok s1.eval_state ∧
  idx_prev init_genv_next conf.next ∧
  EVERY (\(_, stamp). case stamp of TypeStamp cn t _ => t < s1.next_type_stamp
    | ExnStamp cn => cn < s1.next_exn_stamp) init_genv_els ∧
  conf.envs = empty_config.envs -/
def precondition1 {κ φ α : Type} [Nonempty κ]
    (interp : Option (semanticPrimitives.v → Option (config × κ))) (g : List ast.dec → List ast.dec)
    (s1 : evalSem.state φ) (env1 : sem_env α) (conf : config) (eval_conf : flatSem.install_config κ)
    (prog : List ast.dec) : Prop :=
  src_orac_step_invs interp g s1.eval_state ∧ orac_rel interp g s1.eval_state eval_conf ∧
  (match src_orac_next_cfg interp s1.eval_state with
    | none => True
    | some cfg => cfg = (compile_prog conf prog).1) ∧
  conf.next.vidx = 0 ∧ s1.refs = [] ∧ init_global_env_inv init_genv conf.mod_env env1 ∧
  init_eval_state_ok s1.eval_state ∧ idx_prev init_genv_next conf.next ∧
  EVERY (fun p : ((Nat × Option Nat) × Nat) × stamp =>
    match p.2 with
    | TypeStamp _ t _ => t < s1.next_type_stamp
    | ExnStamp cn => cn < s1.next_exn_stamp) init_genv_els ∧
  conf.envs = empty_config.envs

/- HOL4: precondition1 interp g s1 env1 conf eval_conf prog ⇒
   precondition1 interp g (s1 with clock := k) env1 conf eval_conf prog -/
theorem precondition1_change_clock {κ φ α : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {s1 : evalSem.state φ} {env1 : sem_env α} {conf : config} {eval_conf : flatSem.install_config κ}
    {prog : List ast.dec} {k : Nat} :
    precondition1 interp g s1 env1 conf eval_conf prog →
    precondition1 interp g { s1 with clock := k } env1 conf eval_conf prog := by
  exact fun h => h

/- HOL4: idx_prev idx idx' ==>
  idx_block idx idx' ∪ idx_final_block idx' = idx_final_block idx -/
theorem idx_block_union_final {idx idx' : next_indices} :
    idx_prev idx idx' → UNION (idx_block idx idx') (idx_final_block idx') = idx_final_block idx := by
  intro h
  funext p
  obtain ⟨n,t⟩ := p
  cases t <;> simp [UNION,idx_block,idx_final_block] <;> unfold idx_prev at h <;> omega

/- HOL4: EVERY (\(_, stamp). case stamp of TypeStamp cn t _ => t < type_stamp
    | ExnStamp cn => cn < exn_stamp) init_genv_els ==>
  (∀cn t pos. t ≥ type_stamp ==> TypeStamp cn t pos ∉ FRANGE init_genv.c) ∧
  (∀cn. cn ≥ exn_stamp ==> ExnStamp cn ∉ FRANGE init_genv.c) -/
theorem precondition_stamp_helper {type_stamp exn_stamp : Nat} :
    EVERY (fun p : ((Nat × Option Nat) × Nat) × stamp =>
      match p.2 with
      | TypeStamp _ t _ => t < type_stamp
      | ExnStamp cn => cn < exn_stamp) init_genv_els →
    (∀ cn t pos, t ≥ type_stamp → ¬ TypeStamp cn t pos ∈ FRANGE init_genv.c) ∧
      (∀ cn, cn ≥ exn_stamp → ¬ ExnStamp cn ∈ FRANGE init_genv.c) := by
  intro h
  have mem (s : stamp) (hs : s ∈ FRANGE init_genv.c) : ∃ k, (k,s) ∈ init_genv_els := by
    obtain ⟨k,hk,he⟩ := hs
    refine ⟨k,?_⟩
    have hf : init_genv.c.look k = some s := by
      unfold FAPPLY at he
      unfold FDOM at hk
      cases e : init_genv.c.look k <;> simp_all
    change (FUPDATE_LIST FEMPTY init_genv_els).look k = some s at hf
    have aux (xs : List (((Nat × Option Nat) × Nat) × stamp)) (m : fmap ((Nat × Option Nat) × Nat) stamp)
        (hl : (FUPDATE_LIST m xs).look k = some s) : m.look k = some s ∨ (k,s) ∈ xs := by
      induction xs generalizing m with
      | nil => exact .inl hl
      | cons a xs ih =>
        rcases ih (FUPDATE m a) hl with e|e
        · obtain ⟨x,v⟩ := a
          simp [FUPDATE] at e
          split at e <;> simp_all
        · exact .inr (List.mem_cons_of_mem _ e)
    exact (aux _ _ hf).resolve_left (by simp [FEMPTY])
  rw [Aux.EVERY_iff] at h
  constructor
  · intro cn t pos ht hs
    obtain ⟨k,hk⟩ := mem _ hs
    exact Nat.not_lt_of_ge ht (h _ hk)
  · intro cn hn hs
    obtain ⟨k,hk⟩ := mem _ hs
    exact Nat.not_lt_of_ge hn (h _ hk)

/- HOL4: precondition1 interp g s1 env1 cfg eval_conf prog /\
  cfg' = FST (compile_prog cfg prog) /\
  init_globs = SOME (Loc T 0) :: REPLICATE (cfg'.next.vidx - 1) NONE ==>
  invariant interp g
    <|next := 0; generation := cfg.envs.next; envs := LN|>
    (init_genv with v := init_globs)
    (cfg.next with vidx := 1, cfg'.next, {})
    s1
    (initial_state s1.ffi s1.clock eval_conf s1.ptr_eq_oracle with
               <|refs := [Refv (Conv NONE [])]; globals := init_globs |>) -/
set_option maxHeartbeats 1000000 in
theorem invariant_begin_alloc_blanks {κ φ α : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {s1 : evalSem.state φ} {env1 : sem_env α} {cfg cfg' : config} {eval_conf : flatSem.install_config κ}
    {prog : List ast.dec} {init_globs : List (Option flatSem.v)} :
    precondition1 interp g s1 env1 cfg eval_conf prog ∧ cfg' = (compile_prog cfg prog).1 ∧
      init_globs = some (.Loc True 0) :: REPLICATE (cfg'.next.vidx - 1) none →
    invariant interp g { next := 0, generation := cfg.envs.next, envs := .LN }
      { init_genv with v := init_globs } ({ cfg.next with vidx := 1 }, cfg'.next, EMPTY) s1
      { flatSem.initial_state s1.ffi s1.clock eval_conf s1.ptr_eq_oracle with
        refs := [.Refv (.Conv none [])], globals := init_globs } := by
  rintro ⟨⟨step,rel,next,hv,href,_,hi,prev,stamps,hc⟩,rfl,rfl⟩
  let out := (compile_prog cfg prog).1
  let start : next_indices := {cfg.next with vidx := 1}
  have data : idx_prev start out.next ∧ env_store_inv out.envs ∧ out.envs.next = 1 := by
    unfold out
    rw [compile_prog]
    simp only [hv,Nat.zero_add]
    generalize he : compile_decs _ _ _ _ _ _ = r
    obtain ⟨n,i,e,gen,ds⟩ := r
    refine ⟨compile_decs_idx_prev _ _ _ _ _ _ _ _ _ _ _ he,?_,?_⟩
    · intro k hk
      rw [Aux.domain_iff] at hk
      obtain ⟨v,hk⟩ := hk
      simp [hc,empty_config,Aux.lookup_insert,Aux.lookup_LN] at hk
      simp [count,hc,empty_config,hk.1]
    · simp [hc,empty_config]
  have pos : 1 ≤ out.next.vidx := data.1.1
  let gs : List (Option flatSem.v) := some (.Loc True 0) :: REPLICATE (out.next.vidx - 1) none
  have len : LENGTH gs = out.next.vidx := by
    simp [gs,LENGTH,Aux.REPLICATE_eq]
    omega
  have dis : DISJOINT (idx_final_block start) (genv_allocated_idxs {init_genv with v := gs}) := by
    have ht : 2 ≤ cfg.next.tidx := prev.2.1
    have he : 4 ≤ cfg.next.eidx := prev.2.2
    funext p
    apply propext
    refine iff_of_false ?_ id
    rintro ⟨h,hg⟩
    rcases hg with ((⟨i,rfl,hi,hne⟩|⟨i,rfl,cn,a,hm⟩)|⟨i,rfl,hm⟩)|⟨i,rfl,a,hm⟩
    · simp [idx_final_block,UNION,start] at h
      cases i with
      | zero => omega
      | succ i =>
        change i+1 < LENGTH gs at hi
        change EL (i+1) gs ≠ none at hne
        simp [gs,LENGTH,Aux.REPLICATE_eq] at hi
        change EL i (REPLICATE (out.next.vidx - 1) (none : Option flatSem.v)) ≠ none at hne
        rw [Aux.REPLICATE_eq,Aux.EL_eq _ _ (by simpa using hi),List.getElem_replicate] at hne
        contradiction
    · simp [idx_final_block,UNION,start] at h
      change (init_genv.c.look ((cn,some i),a)).isSome = true at hm
      cases eq : init_genv.c.look ((cn,some i),a) with
      | none => simp [eq] at hm
      | some s =>
        have mem := init_mem (k := ((cn,some i),a)) (s := s) eq
        simp [init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,bool_id,list_id] at mem
        grind
    · simp [idx_final_block,UNION,start] at h
      change (init_genv.tys.look i).isSome = true at hm
      simp [init_genv,init_genv_ty_els,FUPDATE_LIST,FUPDATE,MAP,FEMPTY,bool_id,list_id,
        show i ≠ 1 by omega,show i ≠ 0 by omega] at hm
    · simp [idx_final_block,UNION,start] at h
      change (init_genv.c.look ((i,none),a)).isSome = true at hm
      cases eq : init_genv.c.look ((i,none),a) with
      | none => simp [eq] at hm
      | some s =>
        have mem := init_mem (k := ((i,none),a)) (s := s) eq
        simp [init_genv_els,init_genv_ty_els,FLAT,MAP,REVERSE,div_tag,chr_tag,subscript_tag,bind_tag] at mem
        grind
  refine ⟨init_genv_ok,init_genv_tys_ok,.intro (by simp [NULL]) (by rw [href]; trivial) rfl rfl rfl,
    ⟨start,out.next,out.next,EMPTY,rfl,?_,idx_prev_refl,?_,precondition_stamp_helper stamps⟩,
    ⟨step,?_⟩,rel,rfl,⟨rfl,_,rfl⟩,?_,?_⟩
  · split at next <;> simp_all only
    rfl
  · rw [ALL_DISJOINT_CONS.2,idx_block_union_final data.1,ALL_DISJOINT_CONS.2,ALL_DISJOINT_CONS.2,
      (ALL_DISJOINT_CONS (y := EMPTY) (zs := [])).1]
    refine ⟨?_,?_,?_,?_⟩
    · funext p
      obtain ⟨i,k⟩ := p
      cases k <;> simp [INTER,EMPTY,idx_block,idx_final_block,UNION] <;> omega
    · funext p; apply propext; exact iff_of_false (fun e => e.2) id
    · rw [show UNION (idx_final_block start) EMPTY = idx_final_block start by funext p; simp [UNION,EMPTY]]
      exact dis
    · trivial
  · cases es : s1.eval_state with
    | none => exact ⟨trivial,trivial⟩
    | some ev =>
      rw [es] at hi next step
      cases ev <;> try contradiction
      rename_i ev
      obtain ⟨hz,hen⟩ := hi
      have hn : src_orac_next_cfg interp (some (EvalOracle ev)) = some out := by
        cases interp with
        | none => contradiction
        | some dec =>
          obtain ⟨c,x,hx⟩ := step.1 0 _ _ _ rfl
          have eq : src_orac_next_cfg (some dec) (some (EvalOracle ev)) = some c := by
            simp [src_orac_next_cfg,src_orac_next_cfg_inner,hx]
          rw [eq] at next
          exact eq.trans (congrArg some next)
      refine ⟨⟨out,hn,data.2.1,by simp [data.2.2,hen,LENGTH],?_⟩,by simp [src_orac_gen_inv,hz,hen,LENGTH]⟩
      rintro i j ⟨hi,hj⟩
      simp [hen,LENGTH] at hi
      have : i = 0 := by omega
      simp [this,hen,EL,HD,LENGTH] at hj
  · intro i h
    rw [Aux.domain_iff] at h
    simp [Aux.lookup_LN] at h
  · change fin_idx_match (LENGTH gs) out.next _
    rw [len]
    unfold fin_idx_match
    split at next <;> simp_all only [Nat.le_refl] <;> rfl

/- HOL4: precondition1 interp g s env cfg eval_conf ds ∧
  compile_prog cfg ds = (cfg', ds') ∧
  evaluate_decs s env ds = (s', r) ∧
  r <> Rerr (Rabort Rtype_error)
  ⇒
  ? s_i1 s_i1' genv' r_i1.
  s_i1 = initial_state s.ffi s.clock eval_conf s.ptr_eq_oracle ∧
  evaluate_decs s_i1 ds' = (s_i1', r_i1) ∧
  s_rel genv' s' s_i1' ∧
  (! res. r = Rval res ⇒ r_i1 = NONE) ∧
  (! err. r = Rerr err ⇒ ? err'. r_i1 = SOME err' ∧ err' <> Rabort Rtype_error
        ∧ result_rel (\a (b : unit) (c : unit). T) genv' (Rerr err) (Rerr err')) -/
theorem compile_prog_correct {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {s s' : evalSem.state φ} {env : sem_env semanticPrimitives.v} {cfg cfg' : config}
    {eval_conf : flatSem.install_config κ} {ds : List ast.dec} {ds' : List flatLang.exp}
    {r : result (sem_env semanticPrimitives.v) semanticPrimitives.v} :
    precondition1 interp g s env cfg eval_conf ds ∧ compile_prog cfg ds = (cfg', ds') ∧
      evalSem.evaluate_decs s env ds = (s', r) ∧ r ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ (s_i1 s_i1' : flatSem.state κ φ) (genv' : global_env)
      (r_i1 : Option (semanticPrimitives.error_result flatSem.v)),
      s_i1 = flatSem.initial_state s.ffi s.clock eval_conf s.ptr_eq_oracle ∧
      flatSem.evaluate_decs s_i1 ds' = (s_i1', r_i1) ∧ s_rel genv' s' s_i1' ∧
      (∀ res, r = .Rval res → r_i1 = none) ∧
      (∀ err, r = .Rerr err →
        ∃ err', r_i1 = some err' ∧ err' ≠ .Rabort .Rtype_error ∧
          result_rel (fun (_ : global_env) (_ : Unit) (_ : Unit) => True) genv' (.Rerr err) (.Rerr err')) := by
  rintro ⟨hp,hc,he,hn⟩
  have hv := hp.2.2.2.1
  have next := hp.2.2.1
  have hi := hp.2.2.2.2.2.2.1
  have henv := hp.2.2.2.2.2.1
  have empty := hp.2.2.2.2.2.2.2.2.2
  have inv := invariant_begin_alloc_blanks (init_globs := some (.Loc True 0) ::
    REPLICATE (cfg'.next.vidx - 1) none) ⟨hp,by rw [hc],rfl⟩
  rw [hc] at next
  let start := {cfg.next with vidx := 1}
  let gen : environment_generation_store := ⟨0,cfg.envs.next,.LN⟩
  rw [compile_prog] at hc
  simp only [hv,Nat.zero_add] at hc
  generalize hd : compile_decs _ _ _ _ _ _ = pack at hc
  obtain ⟨n,idx,m,gen',body⟩ := pack
  cases hc
  have pos : 1 ≤ idx.vidx := (compile_decs_idx_prev _ _ _ _ _ _ _ _ _ _ _ hd).1
  have generation := compile_decs_generation _ _ _ _ _ _ _ _ _ _ _ hd
  have hgen : env_gen_rel gen s.eval_state := by
    cases es : s.eval_state with
    | none => trivial
    | some ev =>
      rw [es] at hi
      cases ev <;> try contradiction
      obtain ⟨hz,hls⟩ := hi
      simp [env_gen_rel,gen,hz,hls,empty,empty_config,LENGTH,EL,HD]
  have hf : env_gen_future_rel interp gen' s.eval_state := by
    unfold env_gen_future_rel
    split at next <;> simp_all only
    refine ⟨gen'.envs,?_,by simp [sub_iff]⟩

    exact Aux.lookup_insert_same _ _ _
  let init := flatSem.initial_state s.ffi s.clock eval_conf s.ptr_eq_oracle
  let tail : List (Option flatSem.v) := REPLICATE (idx.vidx - 1) none
  let gs := some (flatSem.v.Loc True 0) :: tail
  let w := {init with globals := gs, refs := [.Refv flatSem.Unitv]}
  have hglobal : global_env_inv {init_genv with v := gs} cfg.mod_env EMPTY env :=
    init_global_env_inv_imp henv
  obtain ⟨u,g',r',hu,hs,_,hval,herr⟩ :=
    (compile_correct (interp := interp) (g := g) (β := Unit) (γ := Unit)).2.2
      s env ds s' r [] 1 start idx EMPTY cfg.mod_env w idx m body n {init_genv with v := gs} gen gen'
        ⟨he,inv,hd,hglobal,henv.2.2,hn,hgen,hf,idx_prev_refl⟩
  refine ⟨init,u,g',r',rfl,?_,hs,fun x hx => (hval x hx).1,?_⟩
  · let a := {init with globals := none :: tail}
    let b := {a with refs := [.Refv flatSem.Unitv]}
    have alloc : flatSem.do_app init (.GlobalVarAlloc (idx.vidx - cfg.next.vidx)) [] =
        some (a,.Rval flatSem.Unitv) := by
      rw [hv,Nat.sub_zero]
      have eq : REPLICATE idx.vidx (none : Option flatSem.v) = none :: tail := by
        unfold tail
        cases hvid : idx.vidx with
        | zero => omega
        | succ n => rfl
      change some ({init with globals := REPLICATE idx.vidx none},semanticPrimitives.Rval flatSem.Unitv) = _
      rw [eq]
    have ref : flatSem.do_app a (.Src .Opref) [flatSem.Unitv] =
        some (b,.Rval (.Loc True 0)) := by rfl
    have store : flatSem.do_app b (.GlobalVarInit 0) [.Loc True 0] = some (w,.Rval flatSem.Unitv) := by
      change (if 0 < LENGTH b.globals ∧ IS_NONE (EL 0 b.globals) then
        some (w,semanticPrimitives.Rval flatSem.Unitv) else none) = _
      exact if_pos ⟨Nat.zero_lt_succ _,trivial⟩
    have h1 : flatSem.evaluate_dec init (glob_alloc idx cfg) = (a,none) := by
      simp [glob_alloc,flatSem.evaluate_def,REVERSE,alloc,evaluate.list_result,flatSem.Unitv]
    have h2 : flatSem.evaluate_dec a alloc_env_ref = (w,none) := by
      change flatSem.do_app a (.Src .Opref) [.Conv none []] = _ at ref
      simp [alloc_env_ref,flatSem.evaluate_def,REVERSE,ref,evaluate.list_result,store,flatSem.Unitv]
    rw [flatSem.evaluate_decs,(flatSem.fix_clock_evaluate _ ⟨[]⟩ [] _ []).2.1,h1]
    simp only
    rw [flatSem.evaluate_decs,(flatSem.fix_clock_evaluate _ ⟨[]⟩ [] _ []).2.1,h2]
    exact hu
  · intro err he'
    obtain ⟨err',hr,hrel⟩ := herr err he'
    refine ⟨err',hr,?_,hrel⟩
    rintro rfl
    cases hrel
    exact hn he'

/- HOL4: SND x = y ⇔ ∃a. x = (a,y) -/
theorem SND_eq {α β : Type} {x : α × β} {y : β} : x.2 = y ↔ ∃ a, x = (a, y) := by
  cases x; simp

/- HOL4: precondition1 interp g s1 env1 conf eval_conf prog ⇒
   ¬semantics_determ s1 env1 prog Fail ⇒
   semantics_determ s1 env1 prog
      (semantics eval_conf s1.ffi s1.ptr_eq_oracle
          (SND (compile_prog conf prog))) -/
theorem compile_prog_semantics {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {g : List ast.dec → List ast.dec}
    {s1 : evalSem.state φ} {env1 : sem_env semanticPrimitives.v} {conf : config}
    {eval_conf : flatSem.install_config κ} {prog : List ast.dec} :
    precondition1 interp g s1 env1 conf eval_conf prog →
    ¬ evalSem.semantics_determ s1 env1 prog .Fail →
    evalSem.semantics_determ s1 env1 prog
      (flatSem.semantics eval_conf s1.ffi s1.ptr_eq_oracle (compile_prog conf prog).2) := by
  intro h hf
  let src := fun k => evalSem.evaluate_prog_with_clock s1 env1 k prog
  let tgt := fun k => flatSem.evaluate_decs
    (flatSem.initial_state s1.ffi k eval_conf s1.ptr_eq_oracle) (compile_prog conf prog).2
  have sim (k : Nat) : (src k).1 = (tgt k).1.ffi ∧
      ∀ a, (src k).2 = .Rerr (.Rabort a) ↔ (tgt k).2 = some (.Rabort a) := by
    obtain ⟨u,r,he⟩ : ∃ u r, evalSem.evaluate_decs {s1 with clock := k} env1 prog = (u,r) :=
      ⟨_,_,rfl⟩
    have hs : src k = (u.ffi,r) := by simp [src,evalSem.evaluate_prog_with_clock,he]
    have hn : r ≠ .Rerr (.Rabort .Rtype_error) := by
      intro e
      exact hf (show ∃ j, (src j).2 = .Rerr (.Rabort .Rtype_error) from ⟨k,by rw [hs]; exact e⟩)
    obtain ⟨_,w,g',b,rfl,ht,hr,hv,herr⟩ := compile_prog_correct
      (cfg := conf) (cfg' := (compile_prog conf prog).1) (ds' := (compile_prog conf prog).2)
      (s := {s1 with clock := k}) (env := env1) (eval_conf := eval_conf) (g := g) (interp := interp)
      ⟨h,rfl,he,hn⟩
    change tgt k = (w,b) at ht
    rw [hs,ht]
    cases hr with
    | intro _ _ _ hffi _ =>
      refine ⟨hffi,?_⟩
      cases r with
      | Rval v => simp [hv v rfl]
      | Rerr e =>
        obtain ⟨e',rfl,_,hr⟩ := herr e rfl
        cases hr <;> simp
  have good (k : Nat) : (tgt k).2 ≠ some (.Rabort .Rtype_error) := by
    intro he
    exact hf (show ∃ j, (src j).2 = .Rerr (.Rabort .Rtype_error) from ⟨k,(sim k).2 _ |>.mpr he⟩)
  let P : ffi.behaviour → Prop := fun res => ∃ k u r oc,
    tgt k = (u,r) ∧
      (match r with
       | some (.Rabort (.Rffi_error e)) => oc = ffi.FFI_outcome e
       | some (.Rabort _) => False
       | _ => oc = ffi.Success) ∧ res = ffi.Terminate oc u.ffi.io_events
  unfold flatSem.semantics
  rw [if_neg (show ¬∃ k, (tgt k).2 = some (.Rabort .Rtype_error) from fun ⟨k,hk⟩ => good k hk)]
  change evalSem.semantics_determ s1 env1 prog
    (match option_some P with
     | some res => res
     | none => ffi.Diverge (build_lprefix_lub (IMAGE (fun k => llist.fromList (tgt k).1.ffi.io_events) UNIV)))
  by_cases ex : ∃ b, P b
  · rw [option_some,dif_pos ex]
    have hit : P (@Classical.epsilon _ ⟨Classical.choose ex⟩ P) := Classical.epsilon_spec ex
    obtain ⟨k,u,r,oc,he,ho,hb⟩ := hit
    rw [hb,evalSem.semantics_determ]
    have a := (sim k).2
    have e := (sim k).1
    rw [he] at a e
    refine ⟨k,(src k).1,(src k).2,rfl,?_,by rw [e],fun h => good k ((sim k).2 _ |>.mp h)⟩
    cases hs : (src k).2 with
    | Rval v =>
      rcases r with _|(_|x)
      · exact ⟨by simp,ho⟩
      · exact ⟨by simp,ho⟩
      · have hm := (a x).mpr rfl
        rw [hs] at hm
        contradiction
    | Rerr err =>
      cases err with
      | Rraise v =>
        rcases r with _|(_|x)
        · exact ⟨by simp,ho⟩
        · exact ⟨by simp,ho⟩
        · have hm := (a x).mpr rfl
          rw [hs] at hm
          cases hm
      | Rabort b =>
        have eq := (a b).mp hs
        change r = _ at eq
        subst r
        cases b <;> simp at ho ⊢ <;> exact ho
  · rw [option_some,dif_neg ex]
    rw [evalSem.semantics_determ]
    constructor
    · intro k
      have timeout : (tgt k).2 = some (.Rabort .Rtimeout_error) := by
        have hn := good k
        obtain ⟨u,r,he⟩ : ∃ u r, tgt k = (u,r) := ⟨_,_,rfl⟩
        rw [he] at hn ⊢
        cases r with
        | none => exact (ex ⟨_,k,u,none,ffi.Success,he,rfl,rfl⟩).elim
        | some err =>
          cases err with
          | Rraise v => exact (ex ⟨_,k,u,_,ffi.Success,he,rfl,rfl⟩).elim
          | Rabort a =>
            cases a with
            | Rtype_error => exact (hn rfl).elim
            | Rtimeout_error => rfl
            | Rffi_error e => exact (ex ⟨_,k,u,_,ffi.FFI_outcome e,he,rfl,rfl⟩).elim
      exact ⟨(src k).1,Prod.ext rfl ((sim k).2 _ |>.mpr timeout)⟩
    · have eq : (fun k => llist.fromList (tgt k).1.ffi.io_events) =
          (fun k => llist.fromList (src k).1.io_events) := by
        funext k
        rw [(sim k).1]
      change lprefix_lub (IMAGE (fun k => llist.fromList (src k).1.io_events) UNIV)
        (build_lprefix_lub (IMAGE (fun k => llist.fromList (tgt k).1.ffi.io_events) UNIV))
      rw [eq]
      exact _root_.Aux.PrefixLub.build_lprefix_lub_thm
        (evalSemProps.evaluate_prog_io_events_chain s1 env1 prog)

/- HOL4: flat_ticksProof$install_conf_rel ec1 ec /\
   flat_patternProof$install_conf_rel cfg ec ec2 /\
   semantics ec1 ffi pe prog <> Fail
   ==>
   semantics ec1 ffi pe prog =
   semantics ec2 ffi pe (compile_flat cfg prog) -/
theorem compile_flat_correct {κ φ : Type} {ec1 ec ec2 : flatSem.install_config κ}
    {cfg : flat_pattern.config} {ffi : ffi.ffi_state φ} {pe : Nat → Nat → Prop}
    {prog : List flatLang.exp} :
    flat_ticksProof.install_conf_rel ec1 ec ∧ flat_patternProof.install_conf_rel cfg ec ec2 ∧
      flatSem.semantics ec1 ffi pe prog ≠ .Fail →
    flatSem.semantics ec1 ffi pe prog = flatSem.semantics ec2 ffi pe (compile_flat cfg prog) := by
  rintro ⟨a,b,h⟩
  have e := flat_ticksProof.remove_ticks_decs_semantics _ _ ffi pe prog a
  exact e.symm.trans (flat_patternProof.compile_decs_semantics cfg cfg _ _ _ _ _ ⟨b,by rwa [e]⟩)

/- HOL4: precondition interp s env cfg ec prog <=>
  ?ec1 ec2 g. precondition1 interp g s env cfg ec1 prog /\
    flat_ticksProof$install_conf_rel ec1 ec2 /\
    flat_patternProof$install_conf_rel cfg.pattern_cfg ec2 ec -/
def precondition {κ φ α : Type} [Nonempty κ]
    (interp : Option (semanticPrimitives.v → Option (config × κ))) (s : evalSem.state φ) (env : sem_env α)
    (cfg : config) (ec : flatSem.install_config κ) (prog : List ast.dec) : Prop :=
  ∃ ec1 ec2 g, precondition1 interp g s env cfg ec1 prog ∧ flat_ticksProof.install_conf_rel ec1 ec2 ∧
    flat_patternProof.install_conf_rel cfg.pattern_cfg ec2 ec

/- HOL4: precondition interp s env cfg ec prog
 ⇒
   ¬semantics_determ s env prog Fail ⇒
   semantics_determ s env prog
      (semantics ec s.ffi s.ptr_eq_oracle (SND (compile cfg prog))) -/
theorem compile_semantics {κ φ : Type} [Nonempty κ]
    {interp : Option (semanticPrimitives.v → Option (config × κ))} {s : evalSem.state φ}
    {env : sem_env semanticPrimitives.v} {cfg : config} {ec : flatSem.install_config κ}
    {prog : List ast.dec} :
    precondition interp s env cfg ec prog →
    ¬ evalSem.semantics_determ s env prog .Fail →
    evalSem.semantics_determ s env prog
      (flatSem.semantics ec s.ffi s.ptr_eq_oracle (compile cfg prog).2) := by
  rintro ⟨e1,e2,g,h,ht,hp⟩ hf
  have he := compile_prog_semantics h hf
  have hn : flatSem.semantics e1 s.ffi s.ptr_eq_oracle (compile_prog cfg prog).2 ≠ .Fail :=
    fun e => hf (e ▸ he)
  have hc := compile_flat_correct ⟨ht,hp,hn⟩
  rw [hc] at he
  exact he

/- HOL4: op_gbag (astOp_to_flatOp op) = {||} -/
theorem op_gbag_astOp_to_flatOp {op : ast.op} : flatProps.op_gbag (astOp_to_flatOp op) = EMPTY_BAG := by
  cases op <;> rfl

/- HOL4: ∀n e. set_globals (tick_n n e) = set_globals e ∧
        (esgc_free (tick_n n e) ⇔ esgc_free e) -/
theorem tick_n_esgc_free :
    ∀ (n : Nat) (e : flatLang.exp),
      flatProps.set_globals (tick_n n e) = flatProps.set_globals e ∧
      (flatProps.esgc_free (tick_n n e) ↔ flatProps.esgc_free e) := by
  intro n e
  induction n <;> simp_all [tick_n,flatProps.set_globals,flatProps.esgc_free]

/- HOL4: EVERY esgc_free xs ∧ elist_globals xs = {||} ⇒
  esgc_free (inline_app p n xs) ∧ set_globals (inline_app p n xs) = {||} -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat flatLang flatProps

theorem zero_union {a b : bag Nat} : BAG_UNION a b = EMPTY_BAG ↔ a = EMPTY_BAG ∧ b = EMPTY_BAG := by
  constructor
  · intro h
    constructor <;> funext x <;> have hx := congrFun h x <;>
      simp [BAG_UNION,EMPTY_BAG] at hx ⊢ <;> omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem no_sets {xs : List exp} :
    elist_globals xs = EMPTY_BAG ↔ ∀ x ∈ xs, set_globals x = EMPTY_BAG := by
  induction xs <;> simp_all [elist_globals,zero_union]

theorem clean_call {e f x : exp} (h : dest_call e = some (f,x))
    (a : esgc_free e) (b : set_globals e = EMPTY_BAG) :
    (esgc_free f ∧ esgc_free x) ∧ set_globals f = EMPTY_BAG ∧ set_globals x = EMPTY_BAG := by
  unfold dest_call at h
  split at h <;> try contradiction
  cases h
  simp [esgc_free,set_globals,zero_union,no_sets] at *
  exact ⟨a,b.1⟩

theorem clean_fold {xs : List exp} {e : exp} (a : ∀ x ∈ xs, esgc_free x)
    (b : ∀ x ∈ xs, set_globals x = EMPTY_BAG) (c : esgc_free e) (d : set_globals e = EMPTY_BAG) :
    esgc_free (FOLDR (Let .None none) e xs) ∧ set_globals (FOLDR (Let .None none) e xs) = EMPTY_BAG := by
  induction xs <;> simp_all [FOLDR,esgc_free,set_globals,zero_union]

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem inline_app_esgc_free {xs : List flatLang.exp} {p : ast.op} {n : Nat} :
    EVERY flatProps.esgc_free xs ∧ flatProps.elist_globals xs = EMPTY_BAG →
    flatProps.esgc_free (inline_app p n xs) ∧ flatProps.set_globals (inline_app p n xs) = EMPTY_BAG := by
  simp only [Aux.EVERY_iff,no_sets]
  rintro ⟨a,b⟩
  unfold inline_app
  split
  · rename_i c x
    simp at a b
    split
    · simp [flatProps.esgc_free,flatProps.set_globals,zero_union,no_sets,tick_n_esgc_free,
        op_gbag_astOp_to_flatOp,a,b]
    split
    · simp [flatProps.esgc_free,flatProps.set_globals,zero_union,no_sets,flatProps.op_gbag,a,b]
    rename_i c1 y h
    obtain ⟨u,v,w⟩ := clean_call h a.1 b.1
    split
    · simp [flatProps.esgc_free,flatProps.set_globals,zero_union,no_sets,tick_n_esgc_free,
        op_gbag_astOp_to_flatOp,a,b,u,w]
    split
    · simp [flatProps.esgc_free,flatProps.set_globals,zero_union,no_sets,flatProps.op_gbag,a,b]
    rename_i c2 z k
    obtain ⟨u',_,w'⟩ := clean_call k u.1 v
    simp [flatProps.esgc_free,flatProps.set_globals,zero_union,no_sets,tick_n_esgc_free,
      op_gbag_astOp_to_flatOp,a,b,u,w,u',w']
  · simpa only [flatProps.esgc_free,flatProps.set_globals,zero_union,no_sets,flatProps.op_gbag,and_true]
      using And.intro a b

/- HOL4: (!tra env exp.
      esgc_free (compile_exp tra env exp) /\
      set_globals (compile_exp tra env exp) = {||}) /\
   (!tra env exps.
      EVERY esgc_free (compile_exps tra env exps) /\
      elist_globals (compile_exps tra env exps) = {||}) /\
   (!tra env pes.
      EVERY esgc_free (MAP SND (compile_pes tra env pes)) /\
      elist_globals (MAP SND (compile_pes tra env pes)) = {||}) /\
   (!tra env funs.
      EVERY esgc_free (MAP (SND o SND) (compile_funs tra env funs)) /\
      elist_globals (MAP (SND o SND) (compile_funs tra env funs)) = {||}) -/
theorem compile_exp_esgc_free :
    (∀ (tra : List mlstring) (env : environment) (exp : ast.exp),
      flatProps.esgc_free (compile_exp tra env exp) ∧
      flatProps.set_globals (compile_exp tra env exp) = EMPTY_BAG) ∧
    (∀ (tra : List mlstring) (env : environment) (exps : List ast.exp),
      EVERY flatProps.esgc_free (compile_exps tra env exps) ∧
      flatProps.elist_globals (compile_exps tra env exps) = EMPTY_BAG) ∧
    (∀ (tra : List mlstring) (env : environment) (pes : List (ast.pat × ast.exp)),
      EVERY flatProps.esgc_free (MAP Prod.snd (compile_pes tra env pes)) ∧
      flatProps.elist_globals (MAP Prod.snd (compile_pes tra env pes)) = EMPTY_BAG) ∧
    (∀ (tra : List mlstring) (env : environment) (funs : List (varN × varN × ast.exp)),
      EVERY flatProps.esgc_free (MAP (Prod.snd ∘ Prod.snd) (compile_funs tra env funs)) ∧
      flatProps.elist_globals (MAP (Prod.snd ∘ Prod.snd) (compile_funs tra env funs)) = EMPTY_BAG) := by
  let E := fun e => flatProps.esgc_free e ∧ flatProps.set_globals e = EMPTY_BAG
  let L := fun es => EVERY flatProps.esgc_free es ∧ flatProps.elist_globals es = EMPTY_BAG
  suffices (∀ t m e, E (compile_exp t m e)) ∧
      (∀ t m fs, L (MAP (Prod.snd ∘ Prod.snd) (compile_funs t m fs))) ∧
      (∀ t m es, L (compile_exps t m es)) ∧
      (∀ t m ps, L (MAP Prod.snd (compile_pes t m ps))) from
    ⟨this.1,this.2.2.1,this.2.2.2,this.2.1⟩
  apply compile_exp.mutual_induct (fun t m e => E (compile_exp t m e))
    (fun t m fs => L (MAP (Prod.snd ∘ Prod.snd) (compile_funs t m fs)))
    (fun t m es => L (compile_exps t m es))
    (fun t m ps => L (MAP Prod.snd (compile_pes t m ps)))
  case case9 =>
    intro t m o es p n h ih
    unfold E
    rw [compile_exp.eq_def]; simp only [h]
    exact inline_app_esgc_free ih
  case case10 =>
    intro t m es h ih
    unfold E
    rw [compile_exp.eq_def]; simp only [h]
    simp only [↓reduceIte]
    apply clean_fold <;> simp_all [L,Aux.EVERY_iff,no_sets,REVERSE,flatProps.esgc_free,
      flatProps.set_globals,flatProps.op_gbag,zero_union]
  case case7 =>
    intro t m x v h he
    cases v with
    | Local => simp [E,compile_exp,he,compile_var,flatProps.esgc_free,flatProps.set_globals]
    | Glob t n k => cases k <;> simp [E,compile_exp,he,compile_var,flatProps.esgc_free,
        flatProps.set_globals,zero_union,no_sets,flatProps.op_gbag]
  case case14 =>
    intro t m es h _ _ a b ih
    unfold E
    rw [compile_exp] <;> try assumption
    simp_all [L,Aux.EVERY_iff,no_sets,flatProps.esgc_free,flatProps.set_globals,
      flatProps.op_gbag,zero_union]
  case case11 | case12 | case15 =>
    intros
    unfold E
    rw [compile_exp.eq_def]
    simp_all [L,Aux.EVERY_iff,no_sets,flatProps.esgc_free,flatProps.set_globals,MAP,
      flatProps.op_gbag,zero_union] <;> exact op_gbag_astOp_to_flatOp
  case case22 =>
    intro t m fs e
    have he : fs.attach.map (fun x => (x.val.1, Local .None x.val.1)) =
        fs.map (fun x => (x.1,Local .None x.1)) := by
      have e : fs.attach.map Subtype.val = fs := by apply List.ext_getElem <;> simp
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (fun x : varN × varN × ast.exp => (x.1,Local .None x.1))) e
    intros
    simp_all +zetaDelta [compile_exp,flatProps.esgc_free,flatProps.set_globals,zero_union,MAP,Function.comp_def]
  all_goals intros
  all_goals simp_all +zetaDelta [compile_exp,compile_funs,compile_exps,compile_pes,flatProps.esgc_free,
    flatProps.set_globals,zero_union,no_sets,Aux.EVERY_iff,
    flatLang.Bool,MAP,Function.comp_def] <;> try grind

/- HOL4: ∀a b c d. flatProps$set_globals (make_varls a b c d) =
             LIST_TO_BAG (MAP ((+)c) (COUNT_LIST (LENGTH d))) -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat flatLang flatProps

def intervalBag (c n : Nat) := LIST_TO_BAG (MAP (fun x => c+x) (COUNT_LIST n))

theorem interval_count (c n i : Nat) : intervalBag c n i = if c ≤ i ∧ i < c+n then 1 else 0 := by
  induction n generalizing c i with
  | zero => simp [intervalBag,COUNT_LIST,MAP,LIST_TO_BAG,EMPTY_BAG]
  | succ n ih =>
    have e : intervalBag c (n+1) = BAG_INSERT c (intervalBag (c+1) n) := by
      simp [intervalBag,COUNT_LIST,MAP,LIST_TO_BAG,Function.comp_def,Nat.add_comm,Nat.add_left_comm]
    rw [e]
    simp only [BAG_INSERT,ih]
    split <;> split <;> split <;> omega

theorem bag_cat (xs ys : List exp) : elist_globals (xs ++ ys) =
    BAG_UNION (elist_globals xs) (elist_globals ys) := by
  induction xs with
  | nil => funext i; simp [elist_globals,BAG_UNION,EMPTY_BAG]
  | cons x xs ih =>
    funext i; simp [elist_globals,ih,BAG_UNION,Nat.add_assoc]

theorem bag_zero (b : bag Nat) : BAG_UNION b EMPTY_BAG = b := by rfl

theorem zero_bag (b : bag Nat) : BAG_UNION EMPTY_BAG b = b := by
  funext i; simp [BAG_UNION,EMPTY_BAG]

theorem interval_append (c n m : Nat) :
    BAG_UNION (intervalBag c n) (intervalBag (c+n) m) = intervalBag c (n+m) := by
  funext i
  simp only [BAG_UNION, interval_count]
  split <;> split <;> split <;> omega

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem set_globals_make_varls :
    ∀ (a : Nat) (b : backend_common.tra) (c : Nat) (d : List varN),
      flatProps.set_globals (make_varls a b c d) =
        LIST_TO_BAG (MAP (fun x => c + x) (COUNT_LIST (LENGTH d))) := by
  intro a b c d
  change _ = intervalBag c (LENGTH d)
  fun_induction make_varls a b c d
  · simp [flatProps.set_globals,flatProps.elist_globals,intervalBag,COUNT_LIST,LENGTH,LIST_TO_BAG,MAP]
  · funext i
    simp [flatProps.set_globals,flatProps.elist_globals,flatProps.op_gbag,BAG_UNION,
      BAG_INSERT,EMPTY_BAG,interval_count,LENGTH]
    split <;> split <;> omega
  · rename_i ih
    funext i
    simp only [flatProps.set_globals,flatProps.elist_globals,flatProps.op_gbag,ih,
      BAG_UNION,BAG_INSERT,EMPTY_BAG,interval_count,LENGTH,List.length_cons]
    split <;> split <;> split <;> omega

/- HOL4: !n t idx xs.
     esgc_free (make_varls n t idx xs) -/
theorem make_varls_esgc_free :
    ∀ (n : Nat) (t : backend_common.tra) (idx : Nat) (xs : List varN),
      flatProps.esgc_free (make_varls n t idx xs) := by
  intro n t idx xs
  fun_induction make_varls n t idx xs <;> simp_all [flatProps.esgc_free]

/- HOL4: nsAll P e1.v /\ nsAll P e2.v ==> nsAll P (extend_env e1 e2).v -/
theorem nsAll_extend_env {P : «namespace».id modN varN → var_name → Prop} {e1 e2 : environment} :
    nsAll P e1.v ∧ nsAll P e2.v → nsAll P (extend_env e1 e2).v := by
  exact namespaceProps.nsAll_nsAppend _ _ _

/- HOL4: !t n next env envs decs n' next' env' envs' decs'.
    compile_decs t n next env envs decs = (n', next', env', envs', decs')
     ==>
     EVERY esgc_free decs' -/
theorem compile_decs_esgc_free :
    ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
      (envs : environment_generation_store) (decs : List ast.dec) (n' : Nat) (next' : next_indices)
      (env' : environment) (envs' : environment_generation_store) (decs' : List flatLang.exp),
      compile_decs t n next env envs decs = (n', next', env', envs', decs') →
      EVERY flatProps.esgc_free decs' := by
  intro t n i m s ds
  suffices EVERY flatProps.esgc_free (compile_decs t n i m s ds).2.2.2.2 by
    intro _ _ _ _ _ h; rw [h] at this; exact this
  fun_induction compile_decs t n i m s ds
  all_goals simp_all [Aux.EVERY_iff,flatProps.esgc_free,make_varls_esgc_free,
    (compile_exp_esgc_free.2.2.2 _ _ _).2,env_id_tuple] <;> first | exact (compile_exp_esgc_free.1 _ _ _).1 | grind

/- HOL4: compile_prog c p = (c1, p1)
   ==>
   EVERY esgc_free p1 -/
theorem compile_prog_esgc_free {c c1 : config} {p : List ast.dec} {p1 : List flatLang.exp} :
    compile_prog c p = (c1, p1) → EVERY flatProps.esgc_free p1 := by
  intro h
  have aux (t n i m s ds) : EVERY flatProps.esgc_free (compile_decs t n i m s ds).2.2.2.2 :=
    compile_decs_esgc_free t n i m s ds _ _ _ _ _ rfl
  unfold compile_prog at h
  dsimp only at h
  cases h
  simp [EVERY,glob_alloc,alloc_env_ref,flatProps.esgc_free,aux]

/- HOL4: compile_flat cfg ds = ds' /\
   EVERY esgc_free ds
   ==>
   EVERY esgc_free ds' -/
theorem compile_flat_esgc_free {cfg : flat_pattern.config} {ds ds' : List flatLang.exp} :
    compile_flat cfg ds = ds' ∧ EVERY flatProps.esgc_free ds → EVERY flatProps.esgc_free ds' := by
  rintro ⟨rfl,h⟩
  exact flat_patternProof.compile_decs_esgc_free _ _ ((flat_ticksProof.remove_ticks_decs_esgc_free _).mpr h)

/- HOL4: EVERY esgc_free (SND (compile c p)) -/
theorem compile_esgc_free {c : config} {p : List ast.dec} :
    EVERY flatProps.esgc_free (compile c p).2 := by
  exact compile_flat_esgc_free ⟨rfl,compile_prog_esgc_free (c := c) (p := p) rfl⟩

/- HOL4: EVERY esgc_free (SND (inc_compile_prog env_id c p)) -/
theorem inc_compile_prog_esgc_free {env_id : Nat × Nat} {c : config} {p : List ast.dec} :
    EVERY flatProps.esgc_free (inc_compile_prog env_id c p).2 := by
  have aux (t n i m s ds) : EVERY flatProps.esgc_free (compile_decs t n i m s ds).2.2.2.2 :=
    compile_decs_esgc_free t n i m s ds _ _ _ _ _ rfl
  unfold inc_compile_prog
  dsimp only
  rw [Aux.EVERY_iff]
  have ha := (Aux.EVERY_iff _ _).mp (aux [] 1 c.next (lookup_env_id env_id c.envs)
    { next := 0, generation := c.envs.next, envs := .LN } p)
  simp [glob_alloc,store_env_id,env_id_tuple,flatProps.esgc_free]
  grind [flatProps.esgc_free]

/- HOL4: EVERY esgc_free (SND (inc_compile env_id c p)) -/
theorem inc_compile_esgc_free {env_id : Nat × Nat} {c : config} {p : List ast.dec} :
    EVERY flatProps.esgc_free (inc_compile env_id c p).2 := by
  exact compile_flat_esgc_free ⟨rfl,inc_compile_prog_esgc_free⟩

/- HOL4: no_Mat_decs (SND (compile c prog)) -/
theorem compile_no_Mat {c : config} {prog : List ast.dec} :
    flatProps.no_Mat_decs (compile c prog).2 := by
  exact flat_patternProof.compile_decs_no_Mat _ _

/- HOL4: no_Mat_decs (SND (inc_compile env_id c prog)) -/
theorem inc_compile_no_Mat {env_id : Nat × Nat} {c : config} {prog : List ast.dec} :
    flatProps.no_Mat_decs (inc_compile env_id c prog).2 := by
  exact flat_patternProof.compile_decs_no_Mat _ _

/- HOL4: (num_bindings (Dlet _ p e) =
     case simple_dlet p e of SOME _ => 0 | _ => LENGTH (pat_bindings p)) ∧
   (num_bindings (Dletrec _ f) = LENGTH f) ∧
   (num_bindings (Dmod _ ds) = SUM (MAP num_bindings ds)) ∧
   (num_bindings (Dlocal lds ds) = SUM (MAP num_bindings lds)
        + SUM (MAP num_bindings ds)) ∧
   (num_bindings (Denv _) = 1) ∧
   (num_bindings _ = 0) -/
def num_bindings : ast.dec → Nat
  | .Dlet _ p e =>
    match simple_dlet p e with
    | some _ => 0
    | none => LENGTH (ast.pat_bindings p)
  | .Dletrec _ f => LENGTH f
  | .Dmod _ ds => SUM (MAP num_bindings ds)
  | .Dlocal lds ds => SUM (MAP num_bindings lds) + SUM (MAP num_bindings ds)
  | .Denv _ => 1
  | _ => 0

/- HOL4: !t n next env envs decs n' next' env' envs' decs'.
    compile_decs t n next env envs decs = (n', next', env', envs', decs') ⇒
     next.vidx ≤ next'.vidx ∧
     SUM (MAP num_bindings decs) = next'.vidx - next.vidx -/
theorem compile_decs_num_bindings :
    ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
      (envs : environment_generation_store) (decs : List ast.dec) (n' : Nat) (next' : next_indices)
      (env' : environment) (envs' : environment_generation_store) (decs' : List flatLang.exp),
      compile_decs t n next env envs decs = (n', next', env', envs', decs') →
      next.vidx ≤ next'.vidx ∧ SUM (MAP num_bindings decs) = next'.vidx - next.vidx := by
  intro t n i m s ds
  suffices i.vidx + SUM (MAP num_bindings ds) = (compile_decs t n i m s ds).2.1.vidx by
    intro _ _ _ _ _ h; rw [h] at this; dsimp only at this; omega
  fun_induction compile_decs t n i m s ds
  all_goals simp_all +zetaDelta [num_bindings,MAP,LENGTH,SUM] <;> omega

/- HOL4: !xs x f. MAPi f (SNOC x xs) = SNOC (f (LENGTH xs) x) (MAPi f xs) -/
theorem MAPi_SNOC {α β : Type} :
    ∀ (xs : List α) (x : α) (f : Nat → α → β),
      MAPi f (SNOC x xs) = SNOC (f (LENGTH xs) x) (MAPi f xs) := by
  intro xs x f
  induction xs generalizing f <;> simp_all [MAPi,SNOC,LENGTH]

/- HOL4: !t n next env envs decs n' next' env' envs' decs'.
    compile_decs t n next env envs decs = (n', next', env', envs', decs') ⇒
    elist_globals decs' =
      LIST_TO_BAG (MAP ((+) next.vidx) (COUNT_LIST (SUM (MAP num_bindings decs)))) -/
theorem compile_decs_elist_globals :
    ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
      (envs : environment_generation_store) (decs : List ast.dec) (n' : Nat) (next' : next_indices)
      (env' : environment) (envs' : environment_generation_store) (decs' : List flatLang.exp),
      compile_decs t n next env envs decs = (n', next', env', envs', decs') →
      flatProps.elist_globals decs' =
        LIST_TO_BAG (MAP (fun x => next.vidx + x) (COUNT_LIST (SUM (MAP num_bindings decs)))) := by
  intro t n i m s ds
  suffices flatProps.elist_globals (compile_decs t n i m s ds).2.2.2.2 =
      intervalBag i.vidx (SUM (MAP num_bindings ds)) by
    intro _ _ _ _ _ h; rw [h] at this; exact this
  have hm (t n i m s ds) :
      (compile_decs t n i m s ds).2.1.vidx = i.vidx + SUM (MAP num_bindings ds) := by
    have h := compile_decs_num_bindings t n i m s ds _ _ _ _ _ rfl
    rw [h.2,Nat.add_sub_of_le h.1]
  fun_induction compile_decs t n i m s ds
  case case11 | case14 =>
    rename_i n1 i1 m1 s1 l1 h1 n2 i2 m2 s2 l2 h2 ih jh
    have e : i1.vidx = _ := (congrArg (fun r => r.2.1.vidx) h1).symm.trans (hm _ _ _ _ _ _)
    rw [h1] at ih
    rw [h2] at jh
    dsimp only at ih jh ⊢
    rw [bag_cat,ih,jh,e,interval_append]
    simp [MAP,num_bindings,SUM]
  all_goals simp_all +zetaDelta [MAP,num_bindings,SUM,flatProps.elist_globals,
    flatProps.set_globals,flatProps.op_gbag,env_id_tuple,zero_bag,bag_zero,
    (compile_exp_esgc_free.1 _ _ _).2,(compile_exp_esgc_free.2.2.2 _ _ _).2,
    set_globals_make_varls,REVERSE,LENGTH,intervalBag] <;> rfl

/- HOL4: elist_globals (compile_flat cfg p) <=
  elist_globals p -/
theorem compile_flat_sub_bag {cfg : flat_pattern.config} {p : List flatLang.exp} :
    SUB_BAG (flatProps.elist_globals (compile_flat cfg p)) (flatProps.elist_globals p) := by
  have h := flat_patternProof.compile_decs_elist_globals cfg (flat_ticks.remove_ticks_decs p)
  rwa [flat_ticksProof.remove_ticks_decs_elist_globals] at h

/- HOL4: BAG_ALL_DISTINCT (elist_globals p) ==>
  BAG_ALL_DISTINCT (elist_globals (compile_flat cfg p))

The script computes this theorem from `compile_flat_sub_bag` and the library theorem `BAG_ALL_DISTINCT_SUB_BAG`;
the statement above is the result. -/
theorem compile_flat_BAG_ALL_DISTINCT {cfg : flat_pattern.config} {p : List flatLang.exp} :
    BAG_ALL_DISTINCT (flatProps.elist_globals p) →
    BAG_ALL_DISTINCT (flatProps.elist_globals (compile_flat cfg p)) := by
  intro h e
  exact Nat.le_trans (compile_flat_sub_bag (cfg := cfg) (p := p) e _ (Nat.le_refl _)) (h e)

/- HOL4: BAG_ALL_DISTINCT (elist_globals (SND (compile c prog))) -/
end source_to_flatProof

namespace Aux.M9PartA
open HOL source_to_flatProof source_to_flat flatProps

theorem compiled_decs_range (t n i m s ds) (x : Nat) :
    elist_globals (compile_decs t n i m s ds).2.2.2.2 x =
      if i.vidx ≤ x ∧ x < (compile_decs t n i m s ds).2.1.vidx then 1 else 0 := by
  have h := compile_decs_elist_globals t n i m s ds _ _ _ _ _ rfl
  have p := compile_decs_num_bindings t n i m s ds _ _ _ _ _ rfl
  rw [h, p.2]
  exact (interval_count _ _ _).trans (by rw [Nat.add_sub_of_le p.1])

theorem prog_range (c : config) (ds : List ast.dec) (x : Nat) :
    elist_globals (compile_prog c ds).2 x =
      (if x = 0 then 1 else 0) +
      (if c.next.vidx + 1 ≤ x ∧ x < (compile_prog c ds).1.next.vidx then 1 else 0) := by
  simp [compile_prog,glob_alloc,alloc_env_ref,elist_globals,set_globals,op_gbag,
    BAG_UNION,BAG_INSERT,EMPTY_BAG,compiled_decs_range]

theorem inc_range (id : Nat × Nat) (c : config) (ds : List ast.dec) (x : Nat) :
    elist_globals (inc_compile_prog id c ds).2 x =
      if c.next.vidx ≤ x ∧ x < (inc_compile_prog id c ds).1.next.vidx then 1 else 0 := by
  simp [inc_compile_prog,glob_alloc,store_env_id,env_id_tuple,bag_cat,elist_globals,set_globals,op_gbag,
    BAG_UNION,EMPTY_BAG,compiled_decs_range]

end Aux.M9PartA

namespace source_to_flatProof
open HOL «namespace» backend_common source_to_flat
open mlstring (mlstring mlit)
open ast (modN varN)
open semanticPrimitives (sem_env stamp TypeStamp ExnStamp bool_type_num list_type_num div_stamp chr_stamp
  subscript_stamp bind_stamp compare_int find_recfun result store_v match_result)
open flatLang (ctor_id type_id bool_id)
open flatSem (list_id)
open evalSem (compiler_fun eval_state eval_oracle_state EvalDecs EvalOracle EvalRun EvalPending)
open Aux.M9PartA

theorem compile_globals_BAG_ALL_DISTINCT {c : config} {prog : List ast.dec} :
    BAG_ALL_DISTINCT (flatProps.elist_globals (compile c prog).2) := by
  apply compile_flat_BAG_ALL_DISTINCT
  intro x
  change flatProps.elist_globals (compile_prog c prog).2 x ≤ 1
  rw [prog_range]
  split <;> split <;> omega

/- HOL4: BAG_ALL_DISTINCT (elist_globals (SND (inc_compile env_id c prog))) -/
theorem inc_compile_globals_BAG_ALL_DISTINCT {env_id : Nat × Nat} {c : config} {prog : List ast.dec} :
    BAG_ALL_DISTINCT (flatProps.elist_globals (inc_compile env_id c prog).2) := by
  apply compile_flat_BAG_ALL_DISTINCT
  intro x
  change flatProps.elist_globals (inc_compile_prog env_id c prog).2 x ≤ 1
  rw [inc_range]
  split <;> omega

/- HOL4: (B1 <= B2) ==> x ⋲ B1 ==> x ⋲ B2 -/
theorem SUB_BAG_IMP {α : Type} {B1 B2 : bag α} {x : α} :
    SUB_BAG B1 B2 → BAG_IN x B1 → BAG_IN x B2 := by
  exact fun h => h x 1

/- HOL4: compile conf prog = (conf',p) ∧ FST (FST (orac 0)) = conf' ∧
  is_state_oracle (\c (env_id, decs). inc_compile env_id c (f decs)) orac ⇒
  oracle_monotonic
    (IMAGE SUC ∘ SET_OF_BAG ∘ elist_globals ∘ SND) $<
    (0 INSERT IMAGE SUC (SET_OF_BAG (elist_globals p)))
    (state_co (\c (env_id, decs). inc_compile env_id c (f decs)) orac) -/
theorem monotonic_globals_state_co_compile {α ρ : Type} {conf conf' : config} {prog : List ast.dec}
    {p : List flatLang.exp} {f : α → List ast.dec} {orac : Nat → (config × ρ) × ((Nat × Nat) × α)} :
    compile conf prog = (conf', p) ∧ (orac 0).1.1 = conf' ∧
      backendProps.is_state_oracle
        (fun (c : config) ((env_id, decs) : (Nat × Nat) × α) => inc_compile env_id c (f decs)) orac →
    backendProps.oracle_monotonic
      (IMAGE Nat.succ ∘ SET_OF_BAG ∘ flatProps.elist_globals ∘ Prod.snd) (fun m n : Nat => m < n)
      (INSERT 0 (IMAGE Nat.succ (SET_OF_BAG (flatProps.elist_globals p))))
      (backendProps.state_co
        (fun (c : config) ((env_id, decs) : (Nat × Nat) × α) => inc_compile env_id c (f decs)) orac) := by
  rintro ⟨he,h0,hco⟩
  let v := fun i => (orac i).1.1.next.vidx
  have step (i : Nat) : v (i+1) = (inc_compile_prog (orac i).2.1 (orac i).1.1 (f (orac i).2.2)).1.next.vidx := by
    unfold v
    rw [hco i]
    rfl
  have mono (i j : Nat) (h : i ≤ j) : v i ≤ v j := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      rw [step]
      exact Nat.le_trans ih (inc_compile_prog_idx_prev (env_id := (orac j).2.1)
        (c0 := (orac j).1.1) (decs := f (orac j).2.2) rfl).1
  have bound (i x : Nat) (hx : BAG_IN x (flatProps.elist_globals
      (inc_compile (orac i).2.1 (orac i).1.1 (f (orac i).2.2)).2)) : v i ≤ x ∧ x < v (i+1) := by
    have h := SUB_BAG_IMP compile_flat_sub_bag hx
    unfold BAG_IN at h
    change flatProps.elist_globals (inc_compile_prog (orac i).2.1 (orac i).1.1 (f (orac i).2.2)).2 x ≥ 1 at h
    rw [inc_range] at h
    rw [step]
    split at h <;> first | assumption | contradiction
  constructor
  · rintro i j _ _ ⟨h,⟨x,rfl,hx⟩,y,rfl,hy⟩
    have a := (bound i x hx).2
    have b := (bound j y hy).1
    have c := mono (i+1) j h
    exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le a (Nat.le_trans c b))
  · rintro i x _ ⟨ha,y,rfl,hy⟩
    rcases ha with rfl|⟨z,rfl,hz⟩
    · exact Nat.succ_pos _
    · cases he
      have h := SUB_BAG_IMP compile_flat_sub_bag hz
      unfold BAG_IN at h
      change flatProps.elist_globals (compile_prog conf prog).2 z ≥ 1 at h
      rw [prog_range] at h
      apply Nat.succ_lt_succ
      have a := (bound i y hy).1
      have b := mono 0 i (Nat.zero_le _)
      have c : v 0 = (compile_prog conf prog).1.next.vidx := by unfold v; rw [h0]; rfl
      have d := (compile_decs_idx_prev [] 1 {conf.next with vidx := conf.next.vidx+1}
        conf.mod_env {next := 0,generation := conf.envs.next,envs := .LN} prog _ _ _ _ _ rfl).1
      change conf.next.vidx+1 ≤ (compile_prog conf prog).1.next.vidx at d
      split at h <;> split at h <;> omega

end source_to_flatProof
