import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Characteristic.CfApp
namespace Aux.M6PartA
open HOL mlstring ast «namespace» semanticPrimitives ml_prog cfHeapsBase cfStore cfApp set_sep evaluate ml_monad_translatorBase
open ml_translator hiding Eq And
open Classical
set_option maxHeartbeats 1000000
variable {φ : Type}


theorem fix {s t : state φ} {env : sem_env v} {es : List exp} {r}
    (he : evaluate s env es = (t,r)) : fix_clock s (evaluate s env es) = (t,r) := by
  rw [he]
  simp [fix_clock, evaluate_clock.1 _ _ _ _ _ he]

theorem runPure {env : sem_env v} {e : exp} {P : v → Prop} (h : ml_translator.Eval env e P) (s : state φ) :
    ∃ x j po k, evaluate {s with clock := k} env [e] =
       ({s with refs := s.refs ++ j,ptr_eq_oracle := po},Rval [x]) ∧ P x := by
  obtain ⟨x,j,po,he,hx⟩ := h s.refs s.ptr_eq_oracle
  obtain ⟨_,k,i,ht⟩ := evaluate_empty_state_IMP s _ _ _ _ _ he
  obtain ⟨k',hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨ht,by simp⟩ s.clock
  exact ⟨x,j,po,k',hk,hx⟩

theorem unique {s t u : state φ} {env : sem_env v} {e : exp} {k i : Nat} {x y : v}
    (h : evaluate {s with clock := k} env [e] = (t,Rval [x]))
    (g : evaluate {s with clock := i} env [e] = (u,Rval [y])) : x = y := by
  apply (eval_rel_11 s {t with clock := s.clock} {u with clock := s.clock} env e x y _).2
  exact ⟨⟨rfl,k,t.clock,h⟩,rfl,i,u.clock,g⟩

theorem frame {σ : Type} (ro : Prop) (H : (σ → hprop) × ffi_proj φ) (st : σ)
    (s : state φ) (j : store v) (po : Nat → Nat → Prop) :
    REFS_PRED_FRAME ro H (st,s) (st,{s with refs := s.refs ++ j,ptr_eq_oracle := po}) :=
  (REFS_PRED_FRAME_refs_ptr_eq_oracle _ _ _ _ _ _ _ _).mpr (REFS_PRED_FRAME_append _ _ _ _ _)

theorem evVar {n : mlstring} {env : sem_env v} {x : v} (h : LOOKUP_VAR n env x) (s : state φ) :
    evaluate s env [Var (Short n)] = (s,Rval [x]) := by
  unfold LOOKUP_VAR lookup_var at h
  unfold Var
  rw [evaluate.eq_7,h]

theorem evLet {env : sem_env v} {e e' : exp} {s t u : state φ} {x : v} {r} {n : Option mlstring} {k i : Nat}
    (h : evaluate {s with clock := k} env [e] = (t,Rval [x]))
    (g : evaluate {t with clock := i} ⟨nsOptBind n x env.v,env.c⟩ [e'] = (u,r)) :
    ∃ j, evaluate {s with clock := j} env [Let n e e'] = (u,r) := by
  obtain ⟨j,hj⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ i
  refine ⟨j,?_⟩
  rw [evaluate.eq_13,fix hj]
  exact g


theorem evApp {env env' : sem_env v} {e e' body : exp} {s t u z : state φ} {x y : v} {r} {k i j : Nat}
    (h : evaluate {s with clock := k} env [e'] = (t,Rval [x]))
    (g : evaluate {t with clock := i} env [e] = (u,Rval [y]))
    (hop : do_opapp [y,x] = some (env',body))
    (f : evaluate {u with clock := j} env' [body] = (z,r)) :
    ∃ l, evaluate {s with clock := l} env [App Opapp [e,e']] = (z,r) := by
  obtain ⟨i',hi⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨g,by simp⟩ (j+1)
  obtain ⟨k',hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ i'
  have hargs : evaluate {s with clock := k'} env [e',e] = ({u with clock := j+1},Rval [x,y]) := by
    rw [evaluate.eq_2,fix hk]
    simp only [hi]
    rfl
  refine ⟨k',?_⟩
  rw [evaluate.eq_9, show REVERSE [e,e'] = [e',e] by simp [REVERSE],fix hargs]
  simp [REVERSE,hop,dec_clock]
  exact f


theorem unary {s : state φ} {env : sem_env v} {e} {x y : v} {o : op}
    (h : evaluate s env [e] = (s,Rval [x]))
    (g : do_app (s.refs,s.ffi) o [x] = some ((s.refs,s.ffi),Rval y))
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq) :
    evaluate s env [App o [e]] = (s,Rval [y]) := by
  rw [evaluate.eq_9,show REVERSE [e] = [e] by simp [REVERSE],fix h]
  simp [ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,REVERSE,g,list_result]

theorem binary {s t : state φ} {env : sem_env v} {e e'} {x y : v} {o : op} {r} {rs}
    (h : evaluate s env [e'] = (t,Rval [y]))
    (h' : evaluate t env [e] = (t,Rval [x]))
    (g : do_app (t.refs,t.ffi) o [x,y] = some ((rs,t.ffi),r))
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq) :
    evaluate s env [App o [e,e']] = ({t with refs := rs},list_result r) := by
  have hv : evaluate s env [e',e] = (t,Rval [y,x]) := by
    rw [evaluate.eq_2,fix h]
    simp only [h']
    rfl
  rw [evaluate.eq_9,show REVERSE [e,e'] = [e',e] by simp [REVERSE],fix hv]
  simp [ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,REVERSE,g]

theorem relationLength {α β : Type} {T : α → β → Prop} {xs ys} (h : LIST_REL T xs ys) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih => cases ys <;> simp [LIST_REL] at h ⊢; exact ih h.2


open ml_monadBase
theorem subOk {α β γ : Type} [Nonempty β] {T : α → β → Prop} {xs ys}
    (h : LIST_REL T xs ys) (e : γ) (n : Nat) (hn : n < LENGTH ys) :
    ∃ x, Msub e n xs = M_success x ∧ T x (EL n ys) := by
  induction xs generalizing n ys with
  | nil => cases ys <;> simp_all [LENGTH, LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LENGTH] at hn
    | cons y ys =>
      rw [LIST_REL] at h
      cases n with
      | zero => exact ⟨x,rfl,h.1⟩
      | succ n => exact ih h.2 n (by simpa [LENGTH] using hn)

theorem subBad {α γ : Type} (xs : List α) (e : γ) (n : Nat) (hn : ¬ n < LENGTH xs) :
    Msub e n xs = M_failure e := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp [LENGTH] at hn
    | succ n => exact ih n (by simpa [LENGTH] using hn)

theorem selfRel {α : Type} (xs : List α) : LIST_REL (fun x y => x = y) xs xs := by
  induction xs <;> simp_all [LIST_REL]


theorem catchSub {s t u : state φ} {env : sem_env v} {e e' : exp} {y : v} {k i : Nat}
    (hc : lookup_cons (Short (mlit "Subscript")) env = some (0,subscript_stamp))
    (h : evaluate {s with clock := k} env [e] = (t,Rerr (Rraise sub_exn_v)))
    (g : evaluate {t with clock := i} env [e'] = (u,Rval [y])) :
    ∃ j, evaluate {s with clock := j} env [Handle e [(Pcon (some (Short (mlit "Subscript"))) [],Raise e')]] =
      (u,Rerr (Rraise y)) := by
  obtain ⟨j,hj⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ i
  refine ⟨j,?_⟩
  unfold lookup_cons at hc
  have hp (rs : store v) : pmatch env.c rs (Pcon (some (Short (mlit "Subscript"))) []) sub_exn_v [] = Match [] := by
    simp [pmatch,sub_exn_v,hc,pmatch_list,same_type,subscript_stamp,same_ctor]
  have ha : nsAppend (alist_to_ns ([] : List (mlstring × v))) env.v = env.v := by cases env.v; rfl
  rw [evaluate.eq_5,fix hj]
  simp [MAP,can_pmatch_all,hp,evaluate_match.eq_2,ALL_DISTINCT,pat_bindings, pats_bindings,ha]
  rw [evaluate.eq_4,g]
  rfl


theorem update {α β : Type} (x : α) (e : β) (n : Nat) (xs : List α) :
    Mupdate e x n xs = if n < LENGTH xs then M_success (LUPDATE x n xs) else M_failure e := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [LENGTH,Mupdate,LUPDATE]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [Mupdate,ih]
      simp [LENGTH,LUPDATE]
      by_cases h : n < ys.length <;> simp [h]

theorem updateRel {α β : Type} {T : α → β → Prop} {xs ys x y}
    (h : LIST_REL T xs ys) (hx : T x y) (n : Nat) :
    LIST_REL T (LUPDATE x n xs) (LUPDATE y n ys) := by
  induction n generalizing xs ys with
  | zero => cases xs <;> cases ys <;> simp_all [LUPDATE,LIST_REL]
  | succ n ih =>
    cases xs <;> cases ys <;> simp [LUPDATE,LIST_REL] at h ⊢
    exact ⟨h.1,ih h.2⟩

theorem luAppend {α : Type} {xs : List α} {n : Nat} (x : α) (ys : List α) (h : n < LENGTH xs) :
    LUPDATE x n (xs ++ ys) = LUPDATE x n xs ++ ys := by
  induction n generalizing xs with
  | zero => cases xs <;> simp_all [LENGTH,LUPDATE]
  | succ n ih =>
    cases xs with
    | nil => simp [LENGTH] at h
    | cons a xs =>
      simp only [List.cons_append,LUPDATE]
      rw [ih (by simpa [LENGTH] using h)]

theorem ternary {s t u : state φ} {env : sem_env v} {a b c} {x y z : v} {o : op} {r} {rs} {k i : Nat}
    (h : evaluate {s with clock := k} env [c] = (t,Rval [z]))
    (g : evaluate {t with clock := i} env [b] = (u,Rval [y]))
    (f : evaluate u env [a] = (u,Rval [x]))
    (hd : do_app (u.refs,u.ffi) o [x,y,z] = some ((rs,u.ffi),r))
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq) :
    ∃ j, evaluate {s with clock := j} env [App o [a,b,c]] = ({u with refs := rs},list_result r) := by
  obtain ⟨j,hj⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨h,by simp⟩ i
  have hv : evaluate {t with clock := i} env [b,a] = (u,Rval [y,x]) := by
    rw [evaluate.eq_2,fix g]
    simp only [f]
    rfl
  have hw : evaluate {s with clock := j} env [c,b,a] = (u,Rval [z,y,x]) := by
    rw [evaluate.eq_2,fix hj]
    simp only [hv]
    rfl
  refine ⟨j,?_⟩
  rw [evaluate.eq_9,show REVERSE [a,b,c] = [c,b,a] by simp [REVERSE],fix hw]
  simp [ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,REVERSE,hd]


theorem AupdateResult {s : state φ} {l : Nat} {ws : List v} (n : Nat) (y : v)
    (h : store_lookup l s.refs = some (Varray ws)) :
    do_app (s.refs,s.ffi) Aupdate [Loc True l,Litv (IntLit (int_of_num n)),y] =
      if n < LENGTH ws then some ((LUPDATE (Varray (LUPDATE y n ws)) l s.refs,s.ffi),Rval (Conv none []))
      else some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v)) := by
  have hl : l < LENGTH s.refs ∧ EL l s.refs = Varray ws := by
    unfold store_lookup at h
    split at h <;> simp_all
  have hnum : Num (n : Int) = n := by
    have h' : (n : Int) = ↑(Num (n : Int)) := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
    omega
  let i := int_of_num n
  change (match store_lookup l s.refs with
    | some (Varray xs) =>
      if i < 0 then some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
      else if Num (ABS i) ≥ LENGTH xs then some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
      else
        match store_assign l (Varray (LUPDATE y (Num (ABS i)) xs)) s.refs with
        | none => none
        | some rs => some ((rs,s.ffi),Rval (Conv none []))
      
    | _ => none) = _
  rw [h]
  have hneg : ¬ i < 0 := by unfold i int_of_num; omega
  have ha : Num (ABS i) = n := by rw [ABS,if_neg hneg]; exact hnum
  simp [hneg,ha,ge_iff_le,← Nat.not_lt,store_assign,hl,store_v_same_type]


theorem Aw8updateResult {s : state φ} {l : Nat} {ws : List word8} (n : Nat) (y : word8)
    (h : store_lookup l s.refs = some (W8array ws)) :
    do_app (s.refs,s.ffi) Aw8update [Loc True l,Litv (IntLit (int_of_num n)),Litv (Word8 y)] =
      if n < LENGTH ws then some ((LUPDATE (W8array (LUPDATE y n ws)) l s.refs,s.ffi),Rval (Conv none []))
      else some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v)) := by
  have hl : l < LENGTH s.refs ∧ EL l s.refs = W8array ws := by
    unfold store_lookup at h
    split at h <;> simp_all
  have hnum : Num (n : Int) = n := by
    have h' : (n : Int) = ↑(Num (n : Int)) := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
    omega
  let i := int_of_num n
  change (match store_lookup l s.refs with
    | some (W8array xs) =>
      if i < 0 then some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
      else if Num (ABS i) ≥ LENGTH xs then some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
      else
        match store_assign l (W8array (LUPDATE y (Num (ABS i)) xs)) s.refs with
        | none => none
        | some rs => some ((rs,s.ffi),Rval (Conv none []))
      
    | _ => none) = _
  rw [h]
  have hneg : ¬ i < 0 := by unfold i int_of_num; omega
  have ha : Num (ABS i) = n := by rw [ABS,if_neg hneg]; exact hnum
  simp [hneg,ha,ge_iff_le,← Nat.not_lt,store_assign,hl,store_v_same_type]


theorem Aw8updateBitResult {s : state φ} {l : Nat} {ws : List word8} (n : Nat) (y : Prop)
    (h : store_lookup l s.refs = some (W8array ws)) :
    do_app (s.refs,s.ffi) Aw8updateBit [Loc True l,Litv (IntLit (int_of_num n)),Boolv y] =
      if n < 8 * LENGTH ws then some ((LUPDATE (W8array (LUPDATE (FCP_UPDATE (n % 8) y (EL (n / 8) ws)) (n / 8) ws)) l s.refs,s.ffi),Rval (Conv none []))
      else some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v)) := by
  have hl : l < LENGTH s.refs ∧ EL l s.refs = W8array ws := by
    unfold store_lookup at h
    split at h <;> simp_all
  have hnum : Num (n : Int) = n := by
    have h' : (n : Int) = ↑(Num (n : Int)) := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
    omega
  let i := int_of_num n
  change (match store_lookup l s.refs with
    | some (W8array xs) =>
      if ¬ (Boolv y = Boolv True ∨ Boolv y = Boolv False) then none
      else if 0 ≤ i ∧ i < 8 * (LENGTH xs : Int) then
        match store_assign l (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (Boolv y = Boolv True) (EL (Num i / 8) xs)) (Num i / 8) xs)) s.refs with
        | none => none
        | some rs => some ((rs,s.ffi),Rval (Conv none []))
      else some ((s.refs,s.ffi),Rerr (Rraise sub_exn_v))
    | _ => none) = _
  rw [h]
  have he : ((n : Int) < 8 * (LENGTH ws : Int)) ↔ n < 8 * LENGTH ws := by omega
  by_cases hy : y <;> simp [i,int_of_num,he,Boolv,hy,hnum,store_assign,hl,store_v_same_type]


theorem alloc {s : state φ} {env : sem_env v} {e} {x : v} {t : state φ} {o : op} {rs} {y : v}
    (h : evaluate s env [e] = (t,Rval [x]))
    (g : do_app (t.refs,t.ffi) o [x] = some ((rs,t.ffi),Rval y))
    (ho : o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧ o ≠ ast.Eval ∧ o ≠ PtrEq) :
    evaluate s env [App o [e]] = ({t with refs := rs},Rval [y]) := by
  rw [evaluate.eq_9,show REVERSE [e] = [e] by simp [REVERSE],fix h]
  simp [ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,REVERSE,g,list_result]

theorem replicateRel {α β : Type} {T : α → β → Prop} {x y} (h : T x y) (n : Nat) :
    LIST_REL T (REPLICATE n x) (REPLICATE n y) := by
  induction n <;> simp_all [REPLICATE,List.replicate_succ,LIST_REL]

theorem assignResult {s : state φ} {l : Nat} {x : v} (y : v)
    (h : store_lookup l s.refs = some (Refv x)) :
    do_app (s.refs,s.ffi) Opassign [Loc True l,y] =
      some ((LUPDATE (Refv y) l s.refs,s.ffi),Rval (Conv none [])) := by
  have hl : l < LENGTH s.refs ∧ EL l s.refs = Refv x := by
    unfold store_lookup at h
    split at h <;> simp_all
  change (match store_assign l (Refv y) s.refs with
    | some rs => some ((rs,s.ffi), Rval (Conv none []))
    | none => none) = _
  simp [store_assign,hl,store_v_same_type]


theorem allocArray (s : state φ) (env : sem_env v) (n : Nat) (ne xe : exp) (P : v → Prop)
    (hn : ml_translator.Eval env ne (NUM n)) (hx : ml_translator.Eval env xe P) :
    ∃ x j po k, P x ∧ evaluate {s with clock := k} env [App Aalloc [ne,xe]] =
      ({s with refs := s.refs ++ j ++ [Varray (REPLICATE n x)], ptr_eq_oracle := po},Rval [Loc True (LENGTH (s.refs ++ j))]) := by
  obtain ⟨x,j₁,po₁,k₁,he₁,hz⟩ := runPure hx s
  obtain ⟨m,j₂,po,i,he,hm⟩ := runPure hn {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  let t := {s with refs := s.refs ++ j,ptr_eq_oracle := po}
  have hd : do_app (t.refs,t.ffi) Aalloc [Litv (IntLit (int_of_num n)),x] =
      some ((t.refs ++ [Varray (REPLICATE n x)],t.ffi),Rval (Loc True (LENGTH t.refs))) := by
    have hn' : Num (int_of_num n) = n := by
      have h' : (n : Int) = ↑(Num (n : Int)) := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
      unfold int_of_num
      omega
    have hneg : ¬ int_of_num n < 0 := by unfold int_of_num; omega
    change (if int_of_num n < 0 then some ((t.refs,t.ffi),Rerr (Rraise sub_exn_v))
      else some ((t.refs ++ [Varray (REPLICATE (Num (ABS (int_of_num n))) x)],t.ffi),Rval (Loc True (LENGTH t.refs)))) = _
    rw [if_neg hneg, ABS,if_neg hneg,hn']
  obtain ⟨k,hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he₁,by simp⟩ i
  have hv : evaluate {s with clock := k} env [xe,ne] = (t,Rval [x,Litv (IntLit (int_of_num n))]) := by
    rw [evaluate.eq_2,fix hk]
    simp only [he]
    rfl
  refine ⟨x,j,po,k,hz,?_⟩
  rw [evaluate.eq_9,show REVERSE [ne,xe] = [xe,ne] by simp [REVERSE],fix hv]
  simp [REVERSE,hd,list_result]
  <;> simp [t,LENGTH]


theorem allocByte (s : state φ) (env : sem_env v) (n : Nat) (ne xe : exp) (x : word8)
    (hn : ml_translator.Eval env ne (NUM n)) (hx : ml_translator.Eval env xe (fun v => v = Litv (Word8 x))) :
    ∃ j po k, evaluate {s with clock := k} env [App Aw8alloc [ne,xe]] =
      ({s with refs := s.refs ++ j ++ [W8array (REPLICATE n x)], ptr_eq_oracle := po},Rval [Loc True (LENGTH (s.refs ++ j))]) := by
  obtain ⟨z,j₁,po₁,k₁,he₁,hz⟩ := runPure hx s
  subst z
  obtain ⟨m,j₂,po,i,he,hm⟩ := runPure hn {s with refs := s.refs ++ j₁,ptr_eq_oracle := po₁}
  change m = Litv (IntLit (int_of_num n)) at hm
  subst m
  dsimp only at he
  rw [List.append_assoc] at he
  let j := j₁ ++ j₂
  let t := {s with refs := s.refs ++ j,ptr_eq_oracle := po}
  have hd : do_app (t.refs,t.ffi) Aw8alloc [Litv (IntLit (int_of_num n)),Litv (Word8 x)] =
      some ((t.refs ++ [W8array (REPLICATE n x)],t.ffi),Rval (Loc True (LENGTH t.refs))) := by
    have hn' : Num (int_of_num n) = n := by
      have h' : (n : Int) = ↑(Num (n : Int)) := Classical.epsilon_spec (p := fun m : Nat => (n : Int) = ↑m) ⟨n,rfl⟩
      unfold int_of_num
      omega
    have hneg : ¬ int_of_num n < 0 := by unfold int_of_num; omega
    change (if int_of_num n < 0 then some ((t.refs,t.ffi),Rerr (Rraise sub_exn_v))
      else some ((t.refs ++ [W8array (REPLICATE (Num (ABS (int_of_num n))) x)],t.ffi),Rval (Loc True (LENGTH t.refs)))) = _
    rw [if_neg hneg, ABS,if_neg hneg,hn']
  obtain ⟨k,hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he₁,by simp⟩ i
  have hv : evaluate {s with clock := k} env [xe,ne] = (t,Rval [Litv (Word8 x),Litv (IntLit (int_of_num n))]) := by
    rw [evaluate.eq_2,fix hk]
    simp only [he]
    rfl
  refine ⟨j,po,k,?_⟩
  rw [evaluate.eq_9,show REVERSE [ne,xe] = [xe,ne] by simp [REVERSE],fix hv]
  simp [REVERSE,hd,list_result]
  <;> simp [t,LENGTH]


theorem revRel {α β : Type} {T : α → β → Prop} {xs ys}
    (h : LIST_REL T xs ys) : LIST_REL T xs.reverse ys.reverse := by
  have snoc (x : α) (y : β) (hxy : T x y) (as' bs) (hab : LIST_REL T as' bs) :
      LIST_REL T (as' ++ [x]) (bs ++ [y]) := by
    induction as' generalizing bs with
    | nil => cases bs <;> simp_all [LIST_REL]
    | cons a as' ih =>
      cases bs <;> simp [LIST_REL] at hab ⊢
      exact ⟨hab.1,ih _ hab.2⟩
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys <;> simp [LIST_REL] at h ⊢
    exact snoc _ _ h.1 _ _ (ih h.2)


theorem everyMem {α : Type} {P : α → Prop} {xs : List α} (h : EVERY P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [EVERY] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h'
    · exact h.1
    · exact ih h.2 z h'

theorem casesMatch (s : state φ) (env : sem_env v) (ps : List («namespace».id modN conN × List varN × exp × stamp))
    (name : «namespace».id modN conN) (ns : List varN) (body : exp) (t : stamp) (vs : List v)
    (hd : ALL_DISTINCT (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) ps))
    (hg : good_cons_env ps env) (hm : (name,ns,body,t) ∈ ps) (hl : LENGTH vs = LENGTH ns) :
    can_pmatch_all env.c s.refs (MAP Prod.fst (Mat_cases (.inr ps))) (Conv (some t) vs) ∧
    evaluate_match s env (Conv (some t) vs) (Mat_cases (.inr ps)) bind_exn_v =
      evaluate s (ml_translator.write_list (ZIP (ns,vs)) env) [body] := by
  have info (c xs e u) (h : (c,xs,e,u) ∈ ps) :
      ALL_DISTINCT (pats_bindings (MAP Pvar xs)) ∧ nsLookup env.c c = some (xs.length,u) ∧ same_type u t := by
    have h₁ := everyMem hg.1 _ h
    have h₂ : same_type (HD ps).2.2.2 u := everyMem hg.2 _ h
    have h₃ : same_type (HD ps).2.2.2 t := everyMem hg.2 _ hm
    refine ⟨h₁.1,h₁.2,?_⟩
    generalize (HD ps).2.2.2 = v at h₂ h₃
    cases v <;> cases u <;> cases t <;> simp_all [same_type]
  have miss (c xs e u) (h : (c,xs,e,u) ∈ ps) (hne : u ≠ t) :
      pmatch env.c s.refs (Pcon (some c) (MAP Pvar xs)) (Conv (some t) vs) [] = No_match := by
    obtain ⟨_,hc,hu⟩ := info _ _ _ _ h
    rw [pmatch]
    simp [hc,hu,same_ctor,hne,Ne.symm hne,LENGTH,MAP]
  have hit : pmatch env.c s.refs (Pcon (some name) (MAP Pvar ns)) (Conv (some t) vs) [] =
      Match (REVERSE (ZIP (ns,vs))) := by
    obtain ⟨_,hc,hu⟩ := info _ _ _ _ hm
    rw [pmatch]
    simp [hc,hu,same_ctor,pmatch_list_MAP_Pvar _ _ _ _ _ hl.symm,show LENGTH (MAP Pvar ns) = ns.length by simp [LENGTH,MAP],show LENGTH vs = ns.length from hl]
  have unique (qs : List («namespace».id modN conN × List varN × exp × stamp))
      (hu : ALL_DISTINCT (MAP (Prod.snd ∘ Prod.snd ∘ Prod.snd) qs))
      (hm' : (name,ns,body,t) ∈ qs) (c xs e) (h : (c,xs,e,t) ∈ qs) :
      (c,xs,e,t) = (name,ns,body,t) := by
    induction qs with
    | nil => simp at h
    | cons q qs ih =>
      simp only [MAP,List.map_cons,ALL_DISTINCT] at hu
      rcases List.mem_cons.mp hm' with h₁|h₁ <;> rcases List.mem_cons.mp h with h₂|h₂
      · exact h₂.trans h₁.symm
      · subst q;exact False.elim (hu.1 (List.mem_map.mpr ⟨_,h₂,rfl⟩))
      · subst q;exact False.elim (hu.1 (List.mem_map.mpr ⟨_,h₁,rfl⟩))
      · exact ih hu.2 h₁ h₂
  constructor
  · suffices ∀ qs, (∀ q ∈ qs, q ∈ ps) →
        can_pmatch_all env.c s.refs (MAP Prod.fst (Mat_cases (.inr qs))) (Conv (some t) vs) from
      this ps (fun _ h => h)
    intro qs
    induction qs with
    | nil => intro;trivial
    | cons q qs ih =>
      rcases q with ⟨c,xs,e,u⟩
      intro sub
      have h := sub _ List.mem_cons_self
      have hne : pmatch env.c s.refs (Pcon (some c) (MAP Pvar xs)) (Conv (some t) vs) [] ≠ Match_type_error := by
        by_cases eq : u = t
        · subst u
          cases unique ps hd hm _ _ _ h
          rw [hit];simp
        · rw [miss _ _ _ _ h eq];simp
      rw [show MAP Prod.fst (Mat_cases (.inr ((c,xs,e,u)::qs))) =
        Pcon (some c) (MAP Pvar xs) :: MAP Prod.fst (Mat_cases (.inr qs)) from rfl,can_pmatch_all,if_neg hne]
      exact ih (fun q h => sub q (List.mem_cons_of_mem _ h))
  · suffices ∀ qs, (∀ q ∈ qs, q ∈ ps) → (name,ns,body,t) ∈ qs →
        evaluate_match s env (Conv (some t) vs) (Mat_cases (.inr qs)) bind_exn_v =
        evaluate s (ml_translator.write_list (ZIP (ns,vs)) env) [body] from this ps (fun _ h => h) hm
    intro qs
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rcases q with ⟨c,xs,e,u⟩
      intro sub mem
      have h := sub _ List.mem_cons_self
      rw [show Mat_cases (.inr ((c,xs,e,u)::qs)) =
        (Pcon (some c) (MAP Pvar xs),e)::Mat_cases (.inr qs) from rfl,
        evaluate_match.eq_2,pat_bindings,if_pos (info _ _ _ _ h).1]
      by_cases eq : u = t
      · subst u
        cases unique ps hd hm _ _ _ h
        rw [hit,write_list_thm]
      · rw [miss _ _ _ _ h eq]
        apply ih (fun q h => sub q (List.mem_cons_of_mem _ h))
        rcases List.mem_cons.mp mem with h'|h'
        · cases h';contradiction
        · exact h'

end Aux.M6PartA
