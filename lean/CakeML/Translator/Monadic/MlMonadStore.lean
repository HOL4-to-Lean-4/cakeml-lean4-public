import CakeML.Translator.Monadic.MlMonadTranslatorBase

noncomputable section
open Classical
namespace ml_monadStore
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfApp cfStore ml_monad_translatorBase



/- HOL4: ((&A * H) s ⇔ A ∧ H s) ∧ ((H * &A) s ⇔ H s ∧ A) ∧ ((H * &A * H') s ⇔ (H * H') s ∧ A) -/
end ml_monadStore

namespace Aux.M5PartB
open HOL semanticPrimitives set_sep cfHeapsBase cfStore

theorem rangeStore (xs : store v) (i : Nat) (p : heap_part) (h : store2heap_aux i xs p) :
    ∃ (j : Nat) (x : store_v v), p = Mem j x ∧ i ≤ j ∧ j < i + xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rw [store2heap_aux] at h
    rw [List.length_cons]
    rcases h with rfl | h
    · exact ⟨i,x,rfl,Nat.le_refl _,by omega⟩
    · obtain ⟨j,y,e,l,r⟩ := ih _ h
      exact ⟨j,y,e,by omega,by omega⟩

theorem joinStore (xs ys : store v) (i : Nat) :
    UNION (store2heap_aux i xs) (store2heap_aux (i + xs.length) ys) =
      store2heap_aux i (xs ++ ys) := by
  induction xs generalizing i with
  | nil => simp [store2heap_aux,emptyL]
  | cons x xs ih =>
    rw [List.cons_append,store2heap_aux,store2heap_aux,List.length_cons,
        show i + (xs.length + 1) = i + 1 + xs.length by omega,← ih]
    funext p
    simp [UNION,INSERT,or_assoc]

end Aux.M5PartB

namespace ml_monadStore
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps set_sep cfHeapsBase cfHeaps cf cfApp cfStore ml_monad_translatorBase Aux.M5PartB

theorem HCOND_EXTRACT {α : Type} (A : Prop) (H H' : set (set α)) (s : set α) :
    (STAR (set_sep.cond A) H s ↔ A ∧ H s) ∧
    (STAR H (set_sep.cond A) s ↔ H s ∧ A) ∧
    (STAR (STAR H (set_sep.cond A)) H' s ↔ STAR H H' s ∧ A) := by
  have e (t : set α) : STAR H (set_sep.cond A) t ↔ H t ∧ A := by
    constructor
    · rintro ⟨u,v,sp,hu,rfl,h⟩
      exact ⟨(SPLIT_emp2 _ _).mp sp ▸ hu,h⟩
    · exact fun h => ⟨t,EMPTY,(SPLIT_emp2 _ _).mpr rfl,h.1,rfl,h.2⟩
  rw [starComm (set_sep.cond A),e]
  refine ⟨and_comm,Iff.rfl,?_⟩
  constructor
  · rintro ⟨u,v,sp,hu,hv⟩
    exact ⟨⟨u,v,sp,((e u).mp hu).1,hv⟩,((e u).mp hu).2⟩
  · rintro ⟨⟨u,v,sp,hu,hv⟩,h⟩
    exact ⟨u,v,sp,(e u).mpr ⟨hu,h⟩,hv⟩

/- HOL4: ∀q p. (SEP_EXISTS v. p v * q) = (SEP_EXISTS v. p v) * q -/
theorem SEP_EXISTS_SEPARATE {α β : Type} :
    ∀ (q : set (set α)) (p : β → set (set α)),
      SEP_EXISTS (fun x => STAR (p x) q) = STAR (SEP_EXISTS p) q := by
  intro q p
  funext s
  apply propext
  constructor
  · rintro ⟨x,u,v,h,a,b⟩
    exact ⟨u,v,h,⟨x,a⟩,b⟩
  · rintro ⟨u,v,h,⟨x,a⟩,b⟩
    exact ⟨x,u,v,h,a,b⟩

/- HOL4: ∀q p. (SEP_EXISTS v. q * p v) = q * SEP_EXISTS v. p v -/
theorem SEP_EXISTS_INWARD {α β : Type} :
    ∀ (q : set (set α)) (p : β → set (set α)),
      SEP_EXISTS (fun x => STAR q (p x)) = STAR q (SEP_EXISTS p) := by
  intro q p
  rw [starComm,← SEP_EXISTS_SEPARATE]
  exact congrArg SEP_EXISTS (funext fun x => starComm _ _)

/- HOL4: !env s n xname xv.
    (nsLookup env.v (Short xname) = SOME xv) ==>
    eval_rel s env (App Aalloc [Lit (IntLit &n); Var (Short xname)])
      (s with refs := s.refs ++ [Varray (REPLICATE n xv)])
      (Loc T (LENGTH s.refs)) -/
theorem ALLOCATE_ARRAY_evaluate {φ : Type} :
    ∀ (env : sem_env v) (s : state φ) (n : Nat) xname xv,
      nsLookup env.v (Short xname) = some xv →
      ml_prog.eval_rel s env (App Aalloc [Lit (IntLit (n : Int)), Var (Short xname)])
        { s with refs := s.refs ++ [Varray (REPLICATE n xv)] } (Loc True (LENGTH s.refs)) := by
  intro env s n name x hx
  refine ⟨rfl,0,0,?_⟩
  rw [evaluate,Aux.fix_clock_eval]
  have rev {α : Type} (a b : α) : REVERSE [a,b] = [b,a] := rfl
  rw [rev, evaluate, Aux.fix_clock_eval, ast.Var, evaluate, hx]
  simp only [reduceCtorEq,if_false]
  rw [evaluate]
  simp only [HD,rev]
  have number : Num (ABS (n : Int)) = n := by
    have hn : ABS (n : Int) = (n : Int) := by unfold ABS; split <;> omega
    rw [hn]
    exact Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (n : Int) = k) ⟨n,rfl⟩).symm
  have h : do_app (s.refs,s.ffi) Aalloc [Litv (IntLit ↑n), x] =
      some ((s.refs ++ [Varray (REPLICATE n x)],s.ffi),Rval (Loc True s.refs.length)) := by
    apply (Aux.caseAalloc _ _ _ _ _).mpr
    exact ⟨x, [], ↑n, rfl, rfl, .inl (by omega), .inr ⟨_,_,rfl,rfl,by rw [number],rfl⟩⟩
  rw [h]
  rfl

/- HOL4: !env s n xname xv w.
    (nsLookup env.v (Short xname) = SOME xv) ==>
    ml_translator$WORD (w:word8) xv ==>
    eval_rel s env (App Aw8alloc [Lit (IntLit &n); Var (Short xname)])
      (s with refs := s.refs ++ [W8array (REPLICATE n w)])
      (Loc T (LENGTH s.refs)) -/
theorem ALLOCATE_W8ARRAY_evaluate {φ : Type} :
    ∀ (env : sem_env v) (s : state φ) (n : Nat) xname xv (w : word8),
      nsLookup env.v (Short xname) = some xv →
      ml_translator.WORD (α := Fin 8) w xv →
      ml_prog.eval_rel s env (App Aw8alloc [Lit (IntLit (n : Int)), Var (Short xname)])
        { s with refs := s.refs ++ [W8array (REPLICATE n w)] } (Loc True (LENGTH s.refs)) := by
  intro env s n name x w hx
  rintro ⟨_,rfl⟩
  have ew : ml_translator.WORD_v w = Litv (Word8 w) := by
    unfold ml_translator.WORD_v
    rw [if_pos (by rw [Aux.dimindex_8]; decide),show 8 - dimindex (Fin 8) = 0 by rw [Aux.dimindex_8]]
    simp [w2w,w2n,n2w]
  rw [ew] at hx
  refine ⟨rfl,0,0,?_⟩
  rw [evaluate,Aux.fix_clock_eval]
  have rev {α : Type} (a b : α) : REVERSE [a,b] = [b,a] := rfl
  rw [rev, evaluate, Aux.fix_clock_eval, ast.Var, evaluate, hx]
  simp only [reduceCtorEq,if_false]
  rw [evaluate]
  simp only [HD,rev]
  have number : Num (ABS (n : Int)) = n := by
    have hn : ABS (n : Int) = (n : Int) := by unfold ABS; split <;> omega
    rw [hn]
    exact Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (n : Int) = k) ⟨n,rfl⟩).symm
  have h : do_app (s.refs,s.ffi) Aw8alloc [Litv (IntLit ↑n), Litv (Word8 w)] =
      some ((s.refs ++ [W8array (REPLICATE n w)],s.ffi),Rval (Loc True s.refs.length)) := by
    apply (Aux.caseAw8alloc _ _ _ _ _).mpr
    exact ⟨[], w, ↑n, rfl, rfl, .inl (by omega), .inr ⟨_,_,rfl,rfl,by rw [number],rfl⟩⟩
  rw [h]
  rfl

/- HOL4: !env s n.
    eval_rel s env (App Aw8alloc [Lit (IntLit &n); Lit (Word8 0w)])
      (s with refs := s.refs ++ [W8array (REPLICATE n 0w)])
      (Loc T (LENGTH s.refs)) -/
theorem ALLOCATE_BITARRAY_evaluate {φ : Type} :
    ∀ env (s : state φ) (n : Nat),
      ml_prog.eval_rel s env (App Aw8alloc [Lit (IntLit (n : Int)), Lit (Word8 0)])
        { s with refs := s.refs ++ [W8array (REPLICATE n 0)] } (Loc True (LENGTH s.refs)) := by
  intro env s n
  refine ⟨rfl,0,0,?_⟩
  rw [evaluate,Aux.fix_clock_eval]
  have rev {α : Type} (a b : α) : REVERSE [a,b] = [b,a] := rfl
  rw [rev, evaluate, Aux.fix_clock_eval, evaluate]
  simp only [reduceCtorEq,if_false]
  rw [evaluate]
  simp only [HD,rev]
  have number : Num (ABS (n : Int)) = n := by
    have hn : ABS (n : Int) = (n : Int) := by unfold ABS; split <;> omega
    rw [hn]
    exact Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => (n : Int) = k) ⟨n,rfl⟩).symm
  have h : do_app (s.refs,s.ffi) Aw8alloc [Litv (IntLit ↑n), Litv (Word8 0)] =
      some ((s.refs ++ [W8array (REPLICATE n 0)],s.ffi),Rval (Loc True s.refs.length)) := by
    apply (Aux.caseAw8alloc _ _ _ _ _).mpr
    exact ⟨[], 0, ↑n, rfl, rfl, .inl (by omega), .inr ⟨_,_,rfl,rfl,by rw [number],rfl⟩⟩
  rw [h]
  rfl

/- HOL4: !env s.
     eval_rel s env (App Opref [App AallocEmpty [Con NONE []]])
       (s with refs := s.refs ++ [Varray []] ++ [Refv (Loc T (LENGTH s.refs))])
       (Loc T (LENGTH s.refs + 1)) -/
theorem ALLOCATE_EMPTY_RARRAY_evaluate {φ : Type} :
    ∀ env (s : state φ),
      ml_prog.eval_rel s env (App Opref [App AallocEmpty [Con none []]])
        { s with refs := (s.refs ++ [Varray []]) ++ [Refv (Loc True (LENGTH s.refs))] }
        (Loc True (LENGTH s.refs + 1)) := by
  intro env s
  let a : store_v v := Varray []
  have inner : evaluate {s with clock := 0} env [App AallocEmpty [Con none []]] =
      ({s with clock := 0, refs := s.refs ++ [a]}, Rval [Loc True s.refs.length]) := by
    have h : do_app (s.refs,s.ffi) AallocEmpty [Conv none []] =
        some ((s.refs ++ [a],s.ffi),Rval (Loc True s.refs.length)) :=
      (Aux.caseAallocEmpty _ _ _ _ _).mpr ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩
    rw [evaluate,Aux.fix_clock_eval]
    have one {α : Type} (x : α) : REVERSE [x] = [x] := rfl
    rw [one,evaluate]
    simp only [do_con_check, if_true, reduceCtorEq,if_false]
    rw [show REVERSE ([] : List exp) = [] from rfl,evaluate]
    simp [build_conv,one,h,list_result]
    rw [if_pos trivial]
    simp [one,h,list_result]
  have outer : do_app (s.refs ++ [a],s.ffi) Opref [Loc True s.refs.length] =
      some (((s.refs ++ [a]) ++ [Refv (Loc True s.refs.length)],s.ffi),Rval (Loc True (s.refs.length+1))) := by
    apply (Aux.caseOpref _ _ _ _ _).mpr
    exact ⟨_,_,_,rfl,rfl,rfl,rfl,by simp [LENGTH]⟩
  refine ⟨rfl,0,0,?_⟩
  have one {α : Type} (x : α) : REVERSE [x] = [x] := rfl
  rw [evaluate,Aux.fix_clock_eval,one,inner]
  simp only [reduceCtorEq,if_false,one,outer]
  rfl

/- HOL4: !env s.
     eval_rel s env (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
       (s with refs := s.refs ++ [W8array []] ++ [Refv (Loc T (LENGTH s.refs))])
       (Loc T (LENGTH s.refs + 1)) -/
theorem ALLOCATE_EMPTY_RW8ARRAY_evaluate {φ : Type} :
    ∀ env (s : state φ),
      ml_prog.eval_rel s env (App Opref [App Aw8alloc [Lit (IntLit 0), Lit (Word8 0)]])
        { s with refs := (s.refs ++ [W8array []]) ++ [Refv (Loc True (LENGTH s.refs))] }
        (Loc True (LENGTH s.refs + 1)) := by
  intro env s
  let a : store_v v := W8array []
  have inner : evaluate {s with clock := 0} env [App Aw8alloc [Lit (IntLit 0), Lit (Word8 0)]] =
      ({s with clock := 0, refs := s.refs ++ [a]}, Rval [Loc True s.refs.length]) := by
    rw [evaluate,Aux.fix_clock_eval]
    have rev {α : Type} (a b : α) : REVERSE [a,b] = [b,a] := rfl
    rw [rev, evaluate, Aux.fix_clock_eval, evaluate]
    simp only [reduceCtorEq,if_false]
    rw [evaluate]
    simp only [HD,rev]
    have number : Num (ABS ((0 : Nat) : Int)) = (0 : Nat) := by
      have hn : ABS ((0 : Nat) : Int) = ((0 : Nat) : Int) := by unfold ABS; split <;> omega
      rw [hn]
      exact Int.ofNat_inj.mp (Classical.epsilon_spec (p := fun k : Nat => ((0 : Nat) : Int) = k) ⟨(0 : Nat),rfl⟩).symm
    have h : do_app (s.refs,s.ffi) Aw8alloc [Litv (IntLit ↑(0 : Nat)), Litv (Word8 0)] =
        some ((s.refs ++ [W8array (REPLICATE (0 : Nat) 0)],s.ffi),Rval (Loc True s.refs.length)) := by
      apply (Aux.caseAw8alloc _ _ _ _ _).mpr
      exact ⟨[], 0, ↑(0 : Nat), rfl, rfl, .inl (by omega), .inr ⟨_,_,rfl,rfl,by rw [number],rfl⟩⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl] at h
    rw [h]
    rfl
  have outer : do_app (s.refs ++ [a],s.ffi) Opref [Loc True s.refs.length] =
      some (((s.refs ++ [a]) ++ [Refv (Loc True s.refs.length)],s.ffi),Rval (Loc True (s.refs.length+1))) := by
    apply (Aux.caseOpref _ _ _ _ _).mpr
    exact ⟨_,_,_,rfl,rfl,rfl,rfl,by simp [LENGTH]⟩
  refine ⟨rfl,0,0,?_⟩
  have one {α : Type} (x : α) : REVERSE [x] = [x] := rfl
  rw [evaluate,Aux.fix_clock_eval,one,inner]
  simp only [reduceCtorEq,if_false,one,outer]
  rfl

/- HOL4: !n TYPE x v. TYPE x v ==> LIST_REL TYPE (REPLICATE n x) (REPLICATE n v) -/
theorem LIST_REL_REPLICATE {α β : Type} :
    ∀ n (TYPE : α → β → Prop) x u, TYPE x u → LIST_REL TYPE (REPLICATE n x) (REPLICATE n u) := by
  intro n T x u h
  induction n <;> simp_all [REPLICATE,LIST_REL]

/- HOL4: GC * A = A * GC -/
theorem GC_INWARDS (A : hprop) : STAR GC A = STAR A GC := by
  exact starComm _ _

/- HOL4: H * GC = H * GC * GC -/
theorem GC_DUPLICATE_0 (H : hprop) : STAR H GC = STAR (STAR H GC) GC := by
  rw [starAssoc,GC_STAR_GC]

/- HOL4: A * (B * GC * C) = A * GC * (B * GC * C) -/
theorem GC_DUPLICATE_1 (A B C : hprop) :
    STAR A (STAR (STAR B GC) C) = STAR (STAR A GC) (STAR (STAR B GC) C) := by
  rw [starAssoc A GC,← starAssoc GC,starComm GC (STAR B GC),← GC_DUPLICATE_0]

/- HOL4: A * (B * GC) = A * GC * (B * GC) -/
theorem GC_DUPLICATE_2 (A B : hprop) : STAR A (STAR B GC) = STAR (STAR A GC) (STAR B GC) := by
  rw [starAssoc A GC,starComm GC (STAR B GC),← GC_DUPLICATE_0]

/- HOL4: A * GC * B = GC * (A * GC * B) -/
theorem GC_DUPLICATE_3 (A B : hprop) : STAR (STAR A GC) B = STAR GC (STAR (STAR A GC) B) := by
  rw [← starAssoc GC,starComm GC (STAR A GC),← GC_DUPLICATE_0]

/- HOL4: A (store2heap_aux n a) ==>
  B (store2heap_aux (n + LENGTH a) b) ==>
  (A * B) (store2heap_aux n (a ++ b)) -/
theorem store2heap_aux_decompose_store1 (A B : hprop) (n : Nat) (a b : store v) :
    A (store2heap_aux n a) → B (store2heap_aux (n + LENGTH a) b) →
      STAR A B (store2heap_aux n (a ++ b)) := by
  intro ha hb
  refine ⟨_,_,⟨joinStore a b n, (disjointIff _ _).mpr ?_⟩,ha,hb⟩
  intro p h k
  obtain ⟨i,x,rfl,_,l⟩ := rangeStore _ _ _ h
  obtain ⟨j,y,e,r,_⟩ := rangeStore _ _ _ k
  injection e with eq
  subst j
  exact Nat.not_le_of_lt l r

/- HOL4: A (store2heap_aux n [a]) ==>
  B (store2heap_aux (n + 1) b) ==>
  (A * B) (store2heap_aux n (a::b)) -/
theorem store2heap_aux_decompose_store2 (A B : hprop) (n : Nat) (a : store_v v) (b : store v) :
    A (store2heap_aux n [a]) → B (store2heap_aux (n + 1) b) →
      STAR A B (store2heap_aux n (a :: b)) := by
  exact store2heap_aux_decompose_store1 A B n [a] b

/- HOL4: a::b::c = [a; b]++c -/
theorem cons_to_append {α : Type} (a b : α) (c : List α) : a :: b :: c = [a, b] ++ c := by
  rfl

/- HOL4: a = a ++ [] -/
theorem append_empty {α : Type} (a : List α) : a = a ++ [] := by
  simp

/- HOL4: H s ==> (H * GC) s -/
theorem H_STAR_GC_SAT_IMP (H : hprop) (s : heap) : H s → STAR H GC s := by
  exact fun h => ⟨s,EMPTY,(SPLIT_emp2 _ _).mpr rfl,h,gcAll _⟩

/- HOL4: ((Loc T l) ~~> v) (store2heap_aux l [Refv v]) -/
theorem store2heap_REF_SAT (l : Nat) (x : v) : REF (Loc True l) x (store2heap_aux l [Refv x]) := by
  exact ⟨l,EMPTY,_,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,by rfl⟩

/- HOL4: H (store2heap s.refs) ==> (GC * H) (st2heap (p:'ffi ffi_proj) s) -/
theorem store2heap_eliminate_ffi_thm {φ : Type} (H : hprop) (s : state φ) (p : ffi_proj φ) :
    H (store2heap s.refs) → STAR GC H (st2heap p s) := by
  intro h
  rw [starComm]
  refine ⟨_,_,⟨rfl,(disjointIff _ _).mpr ?_⟩,h,gcAll _⟩
  intro p hp
  obtain ⟨i,x,rfl,_⟩ := rangeStore s.refs 0 p hp
  change ¬ ffi2heap p s.ffi (Mem i x)
  unfold ffi2heap
  split <;> simp [INSERT,EMPTY]

/- HOL4: ((l = l' + 1) /\ (n = l')) ==>
  RARRAY (Loc T l) av (store2heap_aux n [Varray av; Refv (Loc T l')]) -/
theorem rarray_exact_thm (l l' n : Nat) (av : List v) :
    l = l' + 1 ∧ n = l' →
      RARRAY (Loc True l) av (store2heap_aux n [Varray av, Refv (Loc True l')]) := by
  rintro ⟨rfl,rfl⟩
  refine ⟨Loc True n,?_⟩
  dsimp only
  rw [starComm]
  apply store2heap_aux_decompose_store2
  · exact ⟨n,EMPTY,_,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,by rfl⟩
  · exact store2heap_REF_SAT _ _

/- HOL4: ((l = l' + 1) /\ (n = l')) ==>
  RW8ARRAY (Loc T l) av (store2heap_aux n [W8array av; Refv (Loc T l')]) -/
theorem rw8array_exact_thm (l l' n : Nat) (av : List word8) :
    l = l' + 1 ∧ n = l' →
      RW8ARRAY (Loc True l) av (store2heap_aux n [W8array av, Refv (Loc True l')]) := by
  rintro ⟨rfl,rfl⟩
  refine ⟨Loc True n,?_⟩
  dsimp only
  rw [starComm]
  apply store2heap_aux_decompose_store2
  · exact ⟨n,EMPTY,_,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,by rfl⟩
  · exact store2heap_REF_SAT _ _

/- HOL4: (n = l) ==>
  ARRAY (Loc T l) av (store2heap_aux n [Varray av]) -/
theorem farray_exact_thm (n l : Nat) (av : List v) :
    n = l → ARRAY (Loc True l) av (store2heap_aux n [Varray av]) := by
  rintro rfl
  exact ⟨n,EMPTY,_,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,by rfl⟩

/- HOL4: (n = l) ==>
  W8ARRAY (Loc T l) av (store2heap_aux n [W8array av]) -/
theorem w8array_exact_thm (n l : Nat) (av : List word8) :
    n = l → W8ARRAY (Loc True l) av (store2heap_aux n [W8array av]) := by
  rintro rfl
  exact ⟨n,EMPTY,_,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,by rfl⟩

/- HOL4: !a b. H (store2heap_aux (LENGTH a) b) ==>
  (GC * H) (store2heap_aux 0 (a++b)) -/
theorem eliminate_inherited_references_thm (H : hprop) :
    ∀ a b : store v, H (store2heap_aux (LENGTH a) b) → STAR GC H (store2heap_aux 0 (a ++ b)) := by
  intro a b h
  exact store2heap_aux_decompose_store1 GC H 0 a b (gcAll _) (by simpa using h)

/- HOL4: (H1 * GC * H2) (store2heap_aux (n + LENGTH a) b) ==>
  (H1 * GC * H2) (store2heap_aux n (a++b)) -/
theorem eliminate_substore_thm (H1 H2 : hprop) (n : Nat) (a b : store v) :
    STAR (STAR H1 GC) H2 (store2heap_aux (n + LENGTH a) b) →
      STAR (STAR H1 GC) H2 (store2heap_aux n (a ++ b)) := by
  intro h
  rw [GC_DUPLICATE_3]
  exact store2heap_aux_decompose_store1 _ _ n a b (gcAll _) h

/- HOL4: (H1 * GC * H2) (store2heap_aux (n + 1) b) ==>
  (H1 * GC * H2) (store2heap_aux n (a::b)) -/
theorem eliminate_store_elem_thm (H1 H2 : hprop) (n : Nat) (a : store_v v) (b : store v) :
    STAR (STAR H1 GC) H2 (store2heap_aux (n + 1) b) →
      STAR (STAR H1 GC) H2 (store2heap_aux n (a :: b)) := by
  exact eliminate_substore_thm H1 H2 n [a] b

/- HOL4: H * emp = H -/
theorem H_STAR_empty {α : Type} (H : set (set α)) : STAR H emp = H := by
  funext s
  apply propext
  constructor
  · rintro ⟨u,v,h,hu,hv⟩
    change v = EMPTY at hv
    subst v
    rwa [← (SPLIT_emp2 _ _).mp h]
  · exact fun hh => ⟨s,EMPTY,(SPLIT_emp2 _ _).mpr rfl,hh,rfl⟩

/- HOL4: (H * &T = H) /\ (&T * H = H) -/
theorem H_STAR_TRUE {α : Type} (H : set (set α)) :
    STAR H (set_sep.cond True) = H ∧ STAR (set_sep.cond True) H = H := by
  have e : @set_sep.cond α True = emp := by funext s; simp [set_sep.cond,emp]
  rw [e,starComm emp,H_STAR_empty]
  exact ⟨rfl,rfl⟩

end ml_monadStore
