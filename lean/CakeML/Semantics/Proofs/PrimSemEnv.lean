/-
  Translation of CakeML `semantics/proofs/primSemEnvScript.sml` (milestone 1).
  The HOL4 theory `primSemEnv` has no definitions (only theorems).
  Ancestors: ast evaluate semanticPrimitives semantics semanticPrimitivesProps primTypes
  typeSystem typeSoundInvariants namespace namespaceProps typeSysProps.
-/
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Semantics
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.Namespace
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Proofs.TypeSysProps
open Classical

noncomputable section

namespace primSemEnv
open HOL mlstring ast «namespace» ffi semanticPrimitives typeSystem primTypes typeSoundInvariants

theorem Aux.eval_dexn {φ : Type} (st : semanticPrimitives.state φ) (env : sem_env semanticPrimitives.v)
    (l : locs) (cn : conN) (ts : List ast_t) :
    evaluate.evaluate_decs st env [Dexn l cn ts] =
      ({ st with next_exn_stamp := st.next_exn_stamp + 1 },
       Rval { v := nsEmpty, c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) }) := by
  rw [evaluate.evaluate_decs]

theorem Aux.eval_dtype {φ : Type} (st : semanticPrimitives.state φ) (env : sem_env semanticPrimitives.v)
    (l : locs) tds :
    evaluate.evaluate_decs st env [Dtype l tds] =
      if EVERY check_dup_ctors tds then
      ({ st with next_type_stamp := st.next_type_stamp + LENGTH tds },
       Rval { v := nsEmpty, c := build_tdefs st.next_type_stamp tds })
      else (st, Rerr (Rabort Rtype_error)) := by
  rw [evaluate.evaluate_decs]

theorem Aux.eval_cons {φ : Type} (st : semanticPrimitives.state φ) (env : sem_env semanticPrimitives.v)
    (d1 d2 : dec) (ds : List dec) (st1 : semanticPrimitives.state φ) (env1 : sem_env semanticPrimitives.v)
    (h : evaluate.evaluate_decs st env [d1] = (st1, Rval env1)) (hc : st1.clock = st.clock) :
    evaluate.evaluate_decs st env (d1 :: d2 :: ds) =
      match evaluate.evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
      | (st2, r) => (st2, combine_dec_result env1 r) := by
  rw [evaluate.evaluate_decs]
  have : evaluate.fix_clock st (evaluate.evaluate_decs st env [d1]) = (st1, Rval env1) := by
    rw [h, evaluate.fix_clock]
    have e : (if st1.clock ≤ st.clock then st1.clock else st.clock) = st1.clock := by rw [hc]; simp
    rw [e]
  split
  · next st1' env1' h' => rw [this] at h'; cases h'; rfl
  · next st1' e h' => rw [this] at h'; cases h'

theorem Aux.eval_cons_dexn {φ : Type} (st : semanticPrimitives.state φ)
    (env : sem_env semanticPrimitives.v) (l : locs) (cn : conN) (ts : List ast_t) (d2 : dec)
    (ds : List dec) :
    evaluate.evaluate_decs st env (Dexn l cn ts :: d2 :: ds) =
      match evaluate.evaluate_decs { st with next_exn_stamp := st.next_exn_stamp + 1 }
          (extend_dec_env { v := nsEmpty, c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) } env)
          (d2 :: ds) with
      | (st2, r) =>
        (st2, combine_dec_result { v := nsEmpty, c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) } r) :=
  Aux.eval_cons _ _ _ _ _ _ _ (Aux.eval_dexn _ _ _ _ _) rfl

theorem Aux.eval_cons_dtype {φ : Type} (st : semanticPrimitives.state φ)
    (env : sem_env semanticPrimitives.v) (l : locs) tds (d2 : dec) (ds : List dec)
    (hc : EVERY check_dup_ctors tds) :
    evaluate.evaluate_decs st env (Dtype l tds :: d2 :: ds) =
      match evaluate.evaluate_decs { st with next_type_stamp := st.next_type_stamp + LENGTH tds }
          (extend_dec_env { v := nsEmpty, c := build_tdefs st.next_type_stamp tds } env)
          (d2 :: ds) with
      | (st2, r) =>
        (st2, combine_dec_result { v := nsEmpty, c := build_tdefs st.next_type_stamp tds } r) :=
  Aux.eval_cons _ _ _ _ _ _ _ (by rw [Aux.eval_dtype, if_pos hc]) rfl

theorem Aux.mlit_ne_FT : mlit "False" ≠ mlit "True" := by
  intro h
  have e1 : "False".toList = ['F', 'a', 'l', 's', 'e'] := rfl
  have e2 : "True".toList = ['T', 'r', 'u', 'e'] := rfl
  simp only [mlit, HOL.lit, e1, e2, mlstring.implode.injEq, List.map_cons, List.cons.injEq] at h
  have h1 := h.1
  have n1 : 'F'.toNat = 70 := rfl
  have n2 : 'T'.toNat = 84 := rfl
  rw [n1, n2] at h1
  simp [HOL.CHR] at h1

theorem Aux.mlit_ne_nc : mlit "[]" ≠ mlit "::" := by
  intro h
  have e1 : "[]".toList = ['[', ']'] := rfl
  have e2 : "::".toList = [':', ':'] := rfl
  simp only [mlit, HOL.lit, e1, e2, mlstring.implode.injEq, List.map_cons, List.cons.injEq] at h
  have h1 := h.1
  have n1 : '['.toNat = 91 := rfl
  have n2 : ':'.toNat = 58 := rfl
  rw [n1, n2] at h1
  simp [HOL.CHR] at h1

/- HOL4: Theorem prim_sem_env_eq (derived in the source by evaluating prim_sem_env ffi; the
  derivation is not quoted here). The stored theorem, as HOL4 prints it:
  prim_sem_env ffi =
  SOME
    (<|clock := 0; refs := []; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4; eval_state := NONE;
       ptr_eq_oracle := K (K F); eval_oracle := K (F,K (K (K 0)))|>,
     <|v := Bind [] [];
       c :=
         Bind
           [(«::»,2,TypeStamp «::» 1 1); («[]»,0,TypeStamp «[]» 1 0); («True»,0,TypeStamp «True» 0 1);
            («False»,0,TypeStamp «False» 0 0); («Subscript»,0,ExnStamp 3); («Div»,0,ExnStamp 2); («Chr»,0,ExnStamp 1);
            («Bind»,0,ExnStamp 0)] []|>) -/
theorem prim_sem_env_eq {φ : Type} (f : ffi_state φ) :
    prim_sem_env f =
      some
        ({ clock := 0, refs := [], ffi := f, next_type_stamp := 2, next_exn_stamp := 4,
           eval_state := none, ptr_eq_oracle := K (K False),
           eval_oracle := K (False, K (K (K 0))) },
         { v := Bind [] [],
           c := Bind
             [(mlit "::", 2, TypeStamp (mlit "::") 1 1), (mlit "[]", 0, TypeStamp (mlit "[]") 1 0),
              (mlit "True", 0, TypeStamp (mlit "True") 0 1), (mlit "False", 0, TypeStamp (mlit "False") 0 0),
              (mlit "Subscript", 0, ExnStamp 3), (mlit "Div", 0, ExnStamp 2), (mlit "Chr", 0, ExnStamp 1),
              (mlit "Bind", 0, ExnStamp 0)] [] }) := by
  simp only [prim_sem_env, add_to_sem_env, prim_types_program]
  have hc1 : EVERY check_dup_ctors [([], mlit "bool", [(mlit "False", ([] : List ast_t)), (mlit "True", [])])] := by
    simp [EVERY, check_dup_ctors, FOLDR, ALL_DISTINCT, Aux.mlit_ne_FT]
  have hc2 : EVERY check_dup_ctors [([mlit "'a"], mlit "list",
       [(mlit "[]", []), (mlit "::", [Atvar (mlit "'a"), Atapp [Atvar (mlit "'a")] (Short (mlit "list"))])])] := by
    simp [EVERY, check_dup_ctors, FOLDR, ALL_DISTINCT, Aux.mlit_ne_nc]
  rw [Aux.eval_cons_dexn, Aux.eval_cons_dexn, Aux.eval_cons_dexn, Aux.eval_cons_dexn,
    Aux.eval_cons_dtype _ _ _ _ _ _ hc1, Aux.eval_dtype, if_pos hc2]
  simp [extend_dec_env, combine_dec_result, nsSing, nsAppend, nsEmpty, alist_to_ns, build_tdefs,
    build_constrs, MAPi, REVERSE, LENGTH]

def Aux.primTable : List (stamp × (List tvarN × List t × type_ident)) :=
  [(ExnStamp 0, [], [], Texn_num),
   (ExnStamp 1, [], [], Texn_num),
   (ExnStamp 2, [], [], Texn_num),
   (ExnStamp 3, [], [], Texn_num),
   (TypeStamp (mlit "False") 0 0, [], [], Tbool_num),
   (TypeStamp (mlit "True") 0 1, [], [], Tbool_num),
   (TypeStamp (mlit "[]") 1 0, [mlit "'a"], [], Tlist_num),
   (TypeStamp (mlit "::") 1 1, [mlit "'a"], [Tvar (mlit "'a"), Tlist (Tvar (mlit "'a"))], Tlist_num)]

theorem Aux.prim_lookup (k : stamp) (y : List tvarN × List t × type_ident) :
    FLOOKUP (alist_to_fmap Aux.primTable) k = some y ↔ (k, y) ∈ Aux.primTable := by
  simp only [Aux.primTable, alist_to_fmap, List.foldr_cons, List.foldr_nil,
    FLOOKUP, FUPDATE, FEMPTY, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  repeat' split
  all_goals simp_all <;> exact eq_comm

theorem Aux.prim_range {i : type_ident}
    (h : FRANGE (o_f (Prod.snd ∘ Prod.snd) (alist_to_fmap Aux.primTable)) i) :
    i = Tlist_num ∨ i = Tbool_num ∨ i = Texn_num := by
  obtain ⟨k, hdom, he⟩ := h
  simp only [FDOM, FAPPLY, o_f] at hdom he
  generalize h : (alist_to_fmap Aux.primTable).look k = z at he hdom
  cases z with
  | none => cases hdom
  | some y =>
    have hm := (Aux.prim_lookup k y).mp h
    simp only [Aux.primTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    simp only [Option.map_some, Function.comp_apply] at he
    grind

theorem Aux.prim_tenv_ok : tenv_ok prim_tenv := by
  refine ⟨namespaceProps.nsAll_nsEmpty _, ?_, ?_⟩
  all_goals apply namespaceProps.nsAll_alist_to_ns
  all_goals simp [REVERSE, EVERY, check_freevars, Tlist]

theorem Aux.prim_good : good_ctMap (alist_to_fmap Aux.primTable) := by
  let cm := alist_to_fmap Aux.primTable
  have lookup := Aux.prim_lookup
  have nok : ∀ k, FLOOKUP cm k = none ↔ ∀ y, (k, y) ∉ Aux.primTable := by
    intro k
    cases h : FLOOKUP cm k with
    | none =>
      refine ⟨fun _ y hy => ?_, fun _ => rfl⟩
      have he := (lookup k y).mpr hy
      change FLOOKUP cm k = some y at he
      rw [h] at he
      cases he
    | some y =>
      constructor
      · intro h'; cases h'
      · intro h'; exact False.elim (h' y ((lookup k y).mp h))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k hd
    simp only [FDOM, FAPPLY] at hd ⊢
    generalize h : (alist_to_fmap Aux.primTable).look k = z at hd ⊢
    cases z with
    | none => cases hd
    | some y =>
      have hm := (lookup k y).mp h
      simp only [Aux.primTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with h | h | h | h | h | h | h | h <;> rw [h.2] <;> simp [EVERY, check_freevars, Tlist]
  · intro ex tvs ts ti hh
    simp [↓Aux.prim_lookup, Aux.primTable] at hh
    grind
  · intro cn x pos tvs ts ti hh
    simp [↓Aux.prim_lookup, Aux.primTable] at hh
    have hb : ¬ MEM Tbool_num prim_type_nums := by decide
    have hl : ¬ MEM Tlist_num prim_type_nums := by decide
    grind
  · intro s1 tv1 ts1 ti s2 tv2 ts2 ⟨h1, h2⟩
    simp only [↓Aux.prim_lookup, Aux.primTable, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h1 h2
    have hb : Tbool_num ≠ Tlist_num := by decide
    have hx : Texn_num ≠ Tlist_num := by decide
    have he : Texn_num ≠ Tbool_num := by decide
    grind [same_type]
  · change ctMap_has_bools cm
    simp [ctMap_has_bools, ↓nok, cm, ↓Aux.prim_lookup, Aux.primTable, bool_type_num]
    grind
  · simp [ctMap_has_exns, ↓Aux.prim_lookup, Aux.primTable, bind_stamp, chr_stamp, div_stamp, subscript_stamp]
  · change ctMap_has_lists cm
    simp [ctMap_has_lists, ↓nok, cm, ↓Aux.prim_lookup, Aux.primTable, list_type_num]
    grind

/- HOL4: Theorem prim_type_sound_invariants:
  ∀type_ids sem_st prim_env.
    (sem_st,prim_env) = THE (prim_sem_env ffi) ∧
    DISJOINT type_ids {Tlist_num; Tbool_num; Texn_num}
    ⇒
    ?ctMap.
      type_sound_invariant sem_st prim_env ctMap FEMPTY type_ids prim_tenv ∧
      FRANGE ((SND o SND) o_f ctMap) ⊆ prim_type_ids
  Lean: `THE` needs a nonempty type; as in semantics.semantics_init the instance is built from
  `f` (a Prop, so the value of THE does not depend on it). -/
theorem prim_type_sound_invariants {φ : Type} (f : ffi_state φ) :
    haveI : Nonempty (semanticPrimitives.state φ × sem_env semanticPrimitives.v) :=
      ⟨({ clock := 0, ffi := f, refs := [], next_type_stamp := 0, next_exn_stamp := 0,
          eval_state := none, ptr_eq_oracle := K (K False),
          eval_oracle := K (False, K (K (K 0))) }, default)⟩
    ∀ (type_ids : set type_ident) (sem_st : semanticPrimitives.state φ)
      (prim_env : sem_env semanticPrimitives.v),
      (sem_st, prim_env) = THE (prim_sem_env f) ∧
          DISJOINT type_ids (INSERT Tlist_num (INSERT Tbool_num (INSERT Texn_num EMPTY))) →
        ∃ (ctMap : typeSoundInvariants.ctMap),
          type_sound_invariant sem_st prim_env ctMap FEMPTY type_ids prim_tenv ∧
            SUBSET (FRANGE (o_f (Prod.snd ∘ Prod.snd) ctMap)) prim_type_ids := by
  intro ids st env ⟨h, hd⟩
  rw [prim_sem_env_eq] at h
  change (st, env) = (_, _) at h
  cases h
  refine ⟨alist_to_fmap Aux.primTable, ⟨Aux.prim_tenv_ok, Aux.prim_good, ⟨?_, ?_⟩, ⟨?_, namespaceProps.nsAll2_nsEmpty _⟩, ?_⟩, ?_⟩
  · funext i
    apply propext
    refine ⟨fun iffGoal => ?_, False.elim⟩
    have hi := Aux.prim_range iffGoal.2
    have hdis := congrFun hd i
    change (ids i ∧ (i = Tlist_num ∨ i = Tbool_num ∨ i = Texn_num ∨ False)) = False at hdis
    exact Eq.mp hdis ⟨iffGoal.1, by grind⟩
  · intro cn i pos
    constructor <;> intro hm
    all_goals
      change (FLOOKUP (alist_to_fmap Aux.primTable) _).isSome = true at hm
      generalize hh : FLOOKUP (alist_to_fmap Aux.primTable) _ = z at hm
      cases z with
      | none => cases hm
      | some y =>
        have h := (Aux.prim_lookup _ y).mp hh
        simp [Aux.primTable] at h
        grind
  · apply namespaceProps.nsAll2_alist_to_ns
    simp [REVERSE, LIST_REL, type_ctor, ↓Aux.prim_lookup, Aux.primTable]
  · simp [type_s, FLOOKUP, FEMPTY, store_lookup]
  · intro i hi
    rcases Aux.prim_range hi with rfl | rfl | rfl <;> simp [prim_type_ids, LIST_TO_SET, prim_type_nums]

end primSemEnv

end
